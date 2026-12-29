import VersoManual
-- Import the full `SFLMeta` aggregate (not just `Save`/`Theme`): `manualMain`'s
-- default `extension_impls%` collects the registered block/inline extensions
-- from *this* module's environment, so every `block_extension` (`:::instructors`,
-- `:::hide`, `:::gradeTheorem`, …) must be in scope here or HTML rendering panics
-- with "No block traversal implementation found".  (This module is deliberately
-- *not* part of the `SFLMeta` aggregate, so importing it back is not a cycle.)
import SFLMeta

open Verso Genre Manual

namespace SFLMeta

/-- Where the in-browser exercise editor (`web/sfl-lean/sfl-lean.js`) finds Lean,
read from the environment at build time so one book build can point at any
host.  Each value becomes a `data-` attribute of the editor's script tag; an
unset value is left out and the script's default applies. -/
structure WebLeanSettings where
  /-- Whether to include the editor at all.  Defaults to `false`, a plain
  build with no in-browser proof-checking UI and nothing extra to set up; set
  `SFL_WEB_LEAN` to `1`/`true`/`on` to include it (see `web/README.md` for
  what that needs: a Lean WebAssembly runtime, hosted somewhere, and the two
  cross-origin-isolation response headers it requires). -/
  enabled : Bool
  /-- Base URL of `lean.js`, `lean.wasm`, `lean-lib-files.json` and `lean-lib/`;
  by default `sfl-lean/runtime/`, next to the script. -/
  runtime : Option String
  /-- The runtime's build id, appended to its URLs as `?v=`. -/
  version : Option String
  /-- URL prefix for each exercise's "View source" link. -/
  source : String

def WebLeanSettings.fromEnv : IO WebLeanSettings := do
  let get name := return (← IO.getEnv name).filter (!·.isEmpty)
  let enabled := match ← get "SFL_WEB_LEAN" with
    | some v => ["1", "true", "on"].contains v.toLower
    | none => false
  return {
    enabled
    runtime := ← get "SFL_LEAN_RUNTIME"
    version := ← get "SFL_LEAN_VERSION"
    source := (← get "SFL_SOURCE_URL").getD "https://github.com/plclub/sf-in-lean/blob/main/"
  }

/-- The `<head>` elements that load the exercise editor on every page, or none
if `s.enabled` is `false`. -/
def webLeanHead (s : WebLeanSettings) : Array Verso.Output.Html :=
  if !s.enabled then #[] else
  let data := [("data-runtime", s.runtime), ("data-version", s.version), ("data-source", some s.source)].filterMap
    fun (k, v) => v.map (k, ·)
  #[.tag "link" #[("rel", "stylesheet"), ("href", "sfl-lean/sfl-lean.css")] .empty,
    .tag "script" #[("src", "sfl-lean/lz-string.min.js"), ("defer", "defer")] .empty,
    .tag "script" (#[("src", "sfl-lean/sfl-lean.js"), ("defer", "defer")] ++ data.toArray) .empty]

/-- The `web/`-relative files every page needs for the editor, or none if
`s.enabled` is `false`. -/
def webLeanFiles (s : WebLeanSettings) : List (System.FilePath × String) :=
  if !s.enabled then [] else
  -- The isolation service worker must sit at the root of the HTML output for
  -- its scope to cover every chapter page.
  [("web/sfl-lean", "sfl-lean"), ("web/sfl-lean-isolation.js", "sfl-lean-isolation.js")]

/-- Render configuration for a single volume/mode build.  `vol` is the lowercase
volume slug (`lf`/`hl`/`ts`); `mode` is
`student`/`solutions`/`terse`/`grading`; `stamp` is the source-provenance stamp,
which `extraContents` puts at the foot of every page and the saver repeats as a
comment at the end of every generated `.lean` file. -/
def mkConfig (vol mode stamp : String) (web : WebLeanSettings) : RenderConfig where
  emitTeX := false
  emitHtmlSingle := .no
  emitHtmlMulti := .immediately
  htmlDepth := 2
  extraCss := {SFLMeta.sfTheme}
  extraContents := #[buildStampHtml stamp]
  extraHead := webLeanHead web
  extraFilesHtml := webLeanFiles web
  destination := s!"_out/{vol}/{mode}"

/-- Verso hardwires the multi-page HTML output directory to `html-multi/`.  SFL
only ever emits the multi-page form, so the qualifier buys nothing and the
directory is renamed to plain `html/` once the build has finished. -/
def renameHtmlDir (dest : System.FilePath) : IO Unit := do
  let multi := dest.join "html-multi"
  let html := dest.join "html"
  if ← multi.pathExists then
    if ← html.pathExists then
      IO.FS.removeDirAll html
    IO.FS.rename multi html

/-- Build one volume in one mode.  Each per-volume executable (`sfl-lf`,
`sfl-hl`, `sfl-ts`) calls this with its own `%doc` so that no single module ever
imports two volume roots — that keeps chapters shared across volumes (a symlinked
`HL/Slang.lean` ↔ `TS/Slang.lean`) from colliding on their `namespace`
declarations.

`crossVol` lists any prerequisite chapters from *earlier* volumes that this
volume's chapters `import` (e.g. `HL.Imp` imports `LF.Typeclasses`).  They must
go through the same Verso → Lean transformation as the volume's own chapters when
their standalone `.lean` is extracted, so they are handed to the saver as
`(volume-prefix, chapter-part)` pairs rather than bundled verbatim. -/
def runVolume (vol : String) (doc : Verso.Doc.Part Manual)
    (crossVol : List (String × Verso.Doc.Part Manual) := []) (args : List String) : IO UInt32 := do
  match args with
  | mode :: rest => do
    let some variant := Variant.fromString? mode
      | IO.eprintln s!"invalid mode: {mode}"
        IO.eprintln "mode must be student, solutions, terse, or grading"
        return 1
    setCurrVariant variant
    -- Use one inherited source snapshot for every output in a whole-book build;
    -- direct executable invocations compute an equivalent snapshot here.
    let stamp ← buildStamp
    let extraStep := match variant with
      | .student => Save.emitSavedStudent vol.toUpper stamp crossVol
      | .solutions => Save.emitSavedSolutions vol.toUpper stamp crossVol
      | .terse => Save.emitSavedTerse vol.toUpper stamp crossVol
      | .grading => Save.emitSavedGrading vol.toUpper stamp crossVol
    let config := mkConfig vol mode stamp (← WebLeanSettings.fromEnv)
    let rc ← manualMain doc (options := rest) (config := config) (extraSteps := [extraStep])
    if rc == 0 then
      renameHtmlDir config.destination
    return rc
  | _ =>
    IO.eprintln "usage: sfl-<vol> <mode>  (mode: student | solutions | terse | grading)"
    return 1

end SFLMeta
