module

/-!
This is a hack to make the book's text keep working in the updated Lean.
-/

public section

macro_rules
  | `(tactic| lia) => `(tactic| lia -filterFacts +splitMatch)

end
