import Mathlib
import Cayley4.Basic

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

theorem Fin_ofNat'_eq_mk_of_lt {m : ℕ} [NeZero m] (k : ℕ) (hk : k < m) :
  (Fin.ofNat' m k) = (⟨k, hk⟩ : Fin m) := by
    apply Fin.ext
    -- compare underlying natural numbers
    simp [Fin.ofNat', Nat.mod_eq_of_lt hk]
