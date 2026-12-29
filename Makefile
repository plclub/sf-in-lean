# Makefile for sf-in-lean
#
# Each volume is built in three symmetric variants:
#   student    full prose, solutions elided   → _out/<vol>/student/{html,lean}
#   solutions  full prose, solutions shown    → _out/<vol>/solutions/{html,lean}
#   terse      lecture prose, solutions elided → _out/<vol>/terse/{html,lean}
#   grading    full prose, solutions show (with grading attributes) → _out/<vol>/grading/{html,lean}
#
# To add a new volume (e.g., plf), define its targets with:
#   $(eval $(call VOLUME_template,plf))
# and add it to the `all` target below.

default: all

# Expanded lazily after `book-build` has compiled the stamp executable and cached by Make
BUILD_STAMP = $(eval BUILD_STAMP := $(shell lake env .lake/build/bin/sfl-build-stamp))$(BUILD_STAMP)

# ── Volume target template ────────────────────────────────────────────────────
# Usage: $(eval $(call VOLUME_template,slug))
#   slug   lowercase short name used in make targets and CLI args, e.g. lf
#          Each volume has its own executable, called as:
#          lake env .lake/build/bin/sfl-<slug> <mode>
define VOLUME_template

.PHONY: $(1) $(1)-student $(1)-solutions $(1)-terse $(1)-grading

$(1)-student: book-build
	SFL_BUILD_STAMP="$$(BUILD_STAMP)" lake env .lake/build/bin/sfl-$(1) student
	$$(call web-exercises,$(1),student)
	$$(call copy-devcontainer,_out/$(1)/student/lean)

$(1)-solutions: book-build
	SFL_BUILD_STAMP="$$(BUILD_STAMP)" lake env .lake/build/bin/sfl-$(1) solutions
	$$(call web-exercises,$(1),solutions)
	$$(call copy-devcontainer,_out/$(1)/solutions/lean)

$(1)-terse: book-build
	SFL_BUILD_STAMP="$$(BUILD_STAMP)" lake env .lake/build/bin/sfl-$(1) terse
	$$(call web-exercises,$(1),terse)
	$$(call copy-devcontainer,_out/$(1)/terse/lean)

$(1)-grading: book-build
	SFL_BUILD_STAMP="$$(BUILD_STAMP)" lake env .lake/build/bin/sfl-$(1) grading
	$$(call web-exercises,$(1),grading)
	$$(call copy-devcontainer,_out/$(1)/grading/lean)

$(1): $(1)-student $(1)-solutions $(1)-terse $(1)-grading

endef

# Copy the repo's top-level .devcontainer into a generated lean/ output so it
# can be opened on its own (e.g. as a Codespace) with the Lean toolchain
# preconfigured. Re-copied on every run so it can't go stale.
define copy-devcontainer
	rm -rf $(1)/.devcontainer
	cp -r .devcontainer $(1)/.devcontainer
endef

# Generate the in-browser exercise editor's per-chapter data only when
# SFL_WEB_LEAN is 1/true/on — the same switch SFLMeta.Run's
# WebLeanSettings.fromEnv reads to include the editor's script tags and assets
# in the HTML itself. A plain build (the default) skips this entirely.
define web-exercises
	case "$$(printf '%s' "$$SFL_WEB_LEAN" | tr 'A-Z' 'a-z')" in 1|true|on) python3 scripts/web_exercises.py $(1) $(2) ;; esac
endef

# ── Volume definitions ────────────────────────────────────────────────────────

$(eval $(call VOLUME_template,lf))
$(eval $(call VOLUME_template,hl))
$(eval $(call VOLUME_template,ts))

# ── Top-level targets ─────────────────────────────────────────────────────────

.PHONY: all student solutions terse grading grading-tools grading-check-only grading-check serve serve-web clean ensure-build-symlink book-build style style-check style-checklist release

# Compile all volume executables once before any generator starts.  A single
# Lake frontend avoids races on the shared `.lake/build` directory.
book-build: ensure-build-symlink
	lake build sfl-build-stamp sfl-lf sfl-hl sfl-ts

all: lf hl ts

# Build a single variant across every volume.
student: lf-student hl-student ts-student

solutions: lf-solutions hl-solutions ts-solutions

terse: lf-terse hl-terse ts-terse

grading: lf-grading hl-grading ts-grading

grading-tools:
	lake build lean4export comparatorautograder

# Check existing generated roots without generating books or building tools.
grading-check-only:
	python3 scripts/grading_check.py --volumes LF HL TS --variants student solutions --stats --no-make --no-build

# Local convenience target. Run these documented targets separately in CI.
grading-check:
	$(MAKE) all
	$(MAKE) grading-tools
	$(MAKE) grading-check-only

# Mechanical conformance checks for the style guides — STYLE-CODE.md and
# STYLE-WRITING.md (auto checks fail the run; assisted ones are advisory).
# `style-checklist` prints the audit checklist for the judgement-based
# conventions. See scripts/style_check.py.
style:
	python3 scripts/style_check.py

# Kept as the older name for `style`.
style-check: style

style-checklist:
	@python3 scripts/style_check.py --checklist

# In this devcontainer /workspaces/l is a slow host bind mount, so the Lake
# build cache is relocated to the container-native fs and `.lake/build` is a
# symlink to it (see scripts/relocate-lake-build.sh).  `lake clean` deletes that
# symlink and Lake would otherwise recreate a real (slow) dir, so every target
# that invokes `lake` first re-establishes the symlink.  The script is idempotent
# and near-instant when the symlink is already correct.  Outside a container
# (e.g. `make` on the macOS host) it is a no-op.
ensure-build-symlink:
	@scripts/relocate-lake-build.sh

serve: all
	python3 -m http.server 8000 -d _out/

# Serve one built variant with the headers in-browser Lean needs, and with a
# local Lean WebAssembly runtime mounted at sfl-lean/runtime/ (see
# scripts/serve_web.py). The variant must itself have been built with
# SFL_WEB_LEAN=1 (the editor is left out of a plain build), e.g.
#   SFL_WEB_LEAN=1 make lf-student
#   make serve-web VARIANT=lf/student LEAN_RUNTIME=~/lean4-wasm/public/lean-wasm
serve-web:
	python3 scripts/serve_web.py _out/$(VARIANT)/html $(LEAN_RUNTIME)

# Headless end-to-end smoke test of the in-browser exercise editor, in a
# real (headless) Chromium with a real Lean WebAssembly runtime: see
# scripts/web-smoke-test/smoke.mjs and scripts/README.md for what it checks
# and why it is not run in CI. Needs Node.js and the same kind of local Lean
# WebAssembly runtime directory as serve-web above (LEAN_RUNTIME).
#
#   make web-smoke-test-install                             # once: Node
#                                                            # deps + Chromium
#   make web-smoke-test LEAN_RUNTIME=~/lean4-wasm/public/lean-wasm
#   make web-smoke-test VOL=hl CHAPTER=Imp EXERCISE=some_exercise \
#        LEAN_RUNTIME=~/lean4-wasm/public/lean-wasm
VOL ?= lf
CHAPTER ?= Basics
EXERCISE ?= nand
PORT ?= 8765

web-smoke-test-install:
	cd scripts/web-smoke-test && npm install && npx playwright install chromium

# Forces the editor on for this target's own build, regardless of the
# ambient SFL_WEB_LEAN, since testing it is the whole point; a target-specific
# export also covers the prerequisite builds below.
web-smoke-test: export SFL_WEB_LEAN := 1
web-smoke-test: $(VOL)-student $(VOL)-solutions
	@test -n "$(LEAN_RUNTIME)" || { echo "usage: make web-smoke-test LEAN_RUNTIME=<dir> [VOL=... CHAPTER=... EXERCISE=...]" >&2; exit 1; }
	python3 scripts/serve_web.py _out/$(VOL)/student/html $(LEAN_RUNTIME) $(PORT) & \
	server=$$!; \
	trap 'kill $$server 2>/dev/null' EXIT; \
	sleep 1; \
	node scripts/web-smoke-test/smoke.mjs http://127.0.0.1:$(PORT) $(CHAPTER) $(EXERCISE) \
	  _out/$(VOL)/solutions/html/sfl-lean/data/$(CHAPTER).json

# Package a local release (student html/ + lean/ per volume) for the course
# webpage. scripts/release_chapters.json controls everything: which volumes
# get released (an omitted volume is skipped) and, per volume, which chapters
# are included. Pass extra flags via ARGS to override, e.g.:
#   make release ARGS="--keep-lake"
release: ensure-build-symlink
	@lake build sfl-build-stamp
	SFL_BUILD_STAMP="$$(lake env .lake/build/bin/sfl-build-stamp)" python3 scripts/package_release.py $(ARGS)

clean:
	lake clean
	rm -rf _out/
	@scripts/relocate-lake-build.sh
