/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public meta import Lean

/-!
# The `tasep_schubert` tag attribute

Records on a declaration the reference label of the definition or result it formalizes. It is
written as the attribute name followed by the label in quotes, on the line above the declaration.
-/

public meta section

open Lean

/-- Attaches a reference label to a declaration: the attribute name, then the label in quotes. -/
syntax (name := tasep_schubert) "tasep_schubert " str : attr

initialize Lean.registerBuiltinAttribute {
  name  := `tasep_schubert
  descr := "marks a declaration with the label of the result it formalizes"
  add   := fun _ _ _ => pure ()
}

end
