The scripts in this directory are largely AI-generated.

## Testing the in-browser exercise editor

`web_exercises.py` writes the data (`_out/<vol>/<variant>/html/sfl-lean/data/*.json`)
that drives the in-browser exercise editor (`web/sfl-lean/`): for each
exercise, the context it builds on and the student's or solution's own code,
split out of each chapter's generated Lean source. Getting that splitting
wrong is easy to miss just by reading the code — a boundary one line off can
still produce something that happens to compile — so three complementary
checks cover it from different angles:

* **`check_web_exercises.py`** reconstructs, in Python, exactly the file the
  in-browser editor's own `compose()`/`playgroundFile()`
  (`web/sfl-lean/sfl-lean.js`) build from that data, and checks it with the
  real, native Lean toolchain (`lake env lean`) instead of the browser's
  WebAssembly one. For every exercise, it checks that the real solution
  (from a `solutions` build) elaborates with no error, and that the
  `sorry`-stubbed starting point (from a `student` build) elaborates with no
  error *other than* the `sorry` itself. Run `make <vol>-student` and `make
  <vol>-solutions` first, then `python3 scripts/check_web_exercises.py
  <vol>`.

* **`check_web_exercises_golden.py`** catches a kind of mistake the check
  above cannot: two different exercise/context boundaries can both
  independently type-check, while one of them is wrong (an extra chapter's
  proof included, a block silently dropped, …). It diffs the exact JSON
  `web_exercises.py` writes for a handful of representative chapters
  (`GOLDEN_CHAPTERS` in the script) against a snapshot committed under
  `scripts/golden/`, so any change shows up as an ordinary reviewable diff.
  If a change is intended, rerun with `--update` and commit the new
  snapshot(s).

  Both of the above run in CI on every build (`.github/workflows/ci.yml`),
  right after `make all`, which already builds the data they need.

* **`web-smoke-test/smoke.mjs`** is the one check that actually exercises
  `web/sfl-lean/{sfl-lean,lean-worker}.js` and the WebAssembly runtime
  itself, via a real (headless) Chromium: it opens an exercise, types the
  real solution, and confirms Lean accepts it; then types a deliberately
  wrong answer and confirms it's rejected. This is **not** wired into CI —
  it needs a real Lean WebAssembly runtime (100+ MB) and a Chromium
  download (also sizable), neither of which belongs in every CI run — so run
  it by hand after a change to `web/sfl-lean/` or `scripts/serve_web.py`.

  Dependencies: Node.js, the `playwright` npm package, and the Chromium
  binary `playwright install` downloads (a separate step from `npm
  install`). `make web-smoke-test-install` does both, once; then `make
  web-smoke-test LEAN_RUNTIME=<a Lean WebAssembly runtime dir>` builds the
  book, serves it, and runs the check (see the `web-smoke-test` targets in
  the Makefile for the `VOL`/`CHAPTER`/`EXERCISE` overrides, and
  `../web/README.md`'s "Getting the Lean WebAssembly runtime" for how to
  build or obtain a runtime directory).

* **`web-smoke-test/sweep.mjs`** runs `smoke.mjs`'s same real/wrong-answer
  check over every exercise in a whole volume (or one chapter), against a
  served HTML build and a volume's `web_exercises.py` solutions data
  (`_out/<vol>/solutions/html/sfl-lean/data/`). It isolates a failing
  exercise on a fresh page before recording it as a real bug, since one
  exercise hitting a WASM-level bug can leave the rest of that page's shared
  worker corrupted (see the script's own header comment). Usage:
  `node sweep.mjs <base-url> <solutions-data-dir> [chapter-filter]
  [report.json]`. Good for validating a whole book (or a whole release
  build) against a runtime before trusting it, beyond the single
  chapter/exercise `smoke.mjs` checks.

## Releasing with the in-browser exercise editor

`package_release.py` reads a `"_web_lean"` entry from its config
(`scripts/release_chapters.json`) to decide whether the release it packages
includes the in-browser exercise editor, and if so where its built HTML
should expect to find the Lean WebAssembly runtime. By default there's no
active `"runtime"` key, so a release is packaged without the editor — the
same opt-in posture as the book's own build. **The editor is experimental**
— validate a runtime build against a few chapters (see `web/README.md`'s
"Validate it" step) before releasing with it enabled. The real course-site
path is kept on hand as a disabled default:

```json
"_web_lean": { "_runtime_default": "/~cis5000/current/lean/" }
```

To release with the editor, rename `_runtime_default` to `runtime`:

```json
"_web_lean": { "runtime": "/~cis5000/current/lean/" }
```

`runtime` is a URL path (resolved client-side against the book's own page),
not a local filesystem path — it must be where the *deployed* site will
itself serve `lean.js`, `lean.wasm`, `lean-lib-files.json` and `lean-lib/`,
which the packager does not build or copy; deploy them there separately —
see `../web/README.md`'s "Getting the Lean WebAssembly runtime" for how to
build or obtain that runtime directory, and "Putting a copy on your own
server" for deploying it. **Keep the trailing slash**: `lean-worker.js`
builds every runtime URL by plain string concatenation (`runtimeBase +
'lean.wasm' + …`), not relative URL resolution, so a missing trailing slash
silently produces a wrong, concatenated path (`…leanlean.wasm`) instead of a
404 you'd notice. (`web/cloudflare/` has the Cloudflare-specific
build-and-upload setup on top of that.)
