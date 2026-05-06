import Mathlib

set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.style.induction false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.style.commandStart false
set_option linter.deprecated false
set_option linter.style.cdot false
set_option linter.flexible false
set_option linter.style.emptyLine false
set_option linter.style.nativeDecide false
set_option linter.style.setOption false
set_option linter.style.nameCheck false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedRCasesPattern false

theorem perm_three_into_two_false {α : Type} (σ : Equiv.Perm α) (a b x y z : α)
  (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
  (hx : σ x = a ∨ σ x = b) (hy : σ y = a ∨ σ y = b) (hz : σ z = a ∨ σ z = b) : False := by
    classical
    rcases hx with hx | hx <;>
    rcases hy with hy | hy <;>
    rcases hz with hz | hz
    all_goals
      first
        | exact hxy (σ.injective (by simpa [hx, hy]))
        | exact hxz (σ.injective (by simpa [hx, hz]))
        | exact hyz (σ.injective (by simpa [hy, hz]))
  
