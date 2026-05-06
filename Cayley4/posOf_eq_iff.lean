import Mathlib
import Cayley4.posOf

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

theorem posOf_eq_iff (n : ℕ) (ρ : Equiv.Perm (Fin n)) (x y : Fin n) : posOf n ρ x = y ↔ x = ρ y := by
    simp [posOf, Equiv.symm_apply_eq]
