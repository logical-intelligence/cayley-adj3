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

theorem posOf_mul (n : ℕ) (ρ σ : Equiv.Perm (Fin n)) (x : Fin n) :
  posOf n (ρ * σ) x = σ.symm (posOf n ρ x) := by
    simpa [posOf, Equiv.Perm.mul_def] using (Equiv.symm_trans_apply (f := σ) (g := ρ) x)
