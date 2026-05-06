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

noncomputable def badBase (n : ℕ) (hn2 : 2 ≤ n) : Equiv.Perm (Fin n) := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  let p : Fin n := (⟨n - 2, by omega⟩ : Fin n)
  let q : Fin n := (⟨n - 1, by omega⟩ : Fin n)
  exact Equiv.swap p q * Equiv.addRight (-(2 : Fin n))
