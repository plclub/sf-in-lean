import VersoManual

import SFLMeta.Variant

open Lean Elab
open Verso ArgParse Doc Elab Genre.Manual
open Verso.Output.Html

namespace SFLMeta

/-!
`Block.terse` wraps content that appears only in terse (lecture/live-coding)
builds. During traversal of the student or solutions variants it is replaced
with an empty block. -/
block_extension Block.terse where
  data := Json.null
  traverse _ _ _ := do
    if (← getCurrVariant).isTerse then
      -- keep terse blocks in terse variant
      return none
    else
      return some (.concat #[])
  toHtml :=
    some fun _ goB _ _ contents =>
      Verso.Output.Html.seq <$> contents.mapM goB
  toTeX := none

/-!
`Block.full` wraps content that appears only in full (reading/HTML) builds.
During traversal of the terse variant it is replaced with an empty block; it is
retained in the student and solutions variants. -/
block_extension Block.full where
  data := Json.null
  traverse _ _ _ := do
    if (← getCurrVariant).isTerse then
      -- drop the full block in terse variant
      return some (.concat #[])
    else
      return none
  toHtml :=
    some fun _ goB _ _ contents =>
      Verso.Output.Html.seq <$> contents.mapM goB
  toTeX := none

/-!
`Block.suppressPreviousHeaderWhenTerse` marks the section heading immediately
before it as full-only. A heading cannot sit inside a `:::full` directive
(headings create document parts; directives hold blocks), so a heading that the
source scopes to the full build stays at part level and this empty sibling
marker carries the intent instead. During traversal of the student or solutions
variants the marker disappears (the heading shows normally); in the terse
variant it survives, and its consumers suppress the heading: `walkSection` in
`SFLMeta.Save.Extract` omits the heading comment from the generated terse
`.lean`, and the marker's HTML (an empty
`<div class="suppress-previous-header-when-terse">`) lets the theme CSS hide
the rendered heading. -/
block_extension Block.suppressPreviousHeaderWhenTerse where
  data := Json.null
  traverse _ _ _ := do
    if (← getCurrVariant).isTerse then
      -- Keep the marker in terse variant
      return none
    else
      return some (.concat #[])
  toHtml :=
    some fun _ _ _ _ _ =>
      pure html%{<div class="suppress-previous-header-when-terse"></div>}
  toTeX := none

@[directive]
def terse : IncrementalDirectiveExpanderOf Unit
  | (), contents =>
    return Incremental.elabChildrenThen contents fun blocks =>
      ``(Verso.Doc.Block.other SFLMeta.Block.terse $blocks)

@[directive]
def full : IncrementalDirectiveExpanderOf Unit
  | (), contents =>
    return Incremental.elabChildrenThen contents fun blocks =>
      ``(Verso.Doc.Block.other SFLMeta.Block.full $blocks)

@[directive]
def suppressPreviousHeaderWhenTerse : DirectiveExpanderOf Unit
  | (), _ =>
    ``(Verso.Doc.Block.other SFLMeta.Block.suppressPreviousHeaderWhenTerse #[])

end SFLMeta
