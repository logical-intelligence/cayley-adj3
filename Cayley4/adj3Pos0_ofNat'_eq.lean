import Mathlib
import Cayley4.Basic
import Cayley4.Fin_ofNat'_eq_mk_of_lt
import Cayley4.adj3Pos0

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

theorem adj3Pos0_ofNat'_eq {n : ℕ} [NeZero (n - 2)] (hn3 : 3 ≤ n) (k : ℕ) (hk : k < n - 2) :
  adj3Pos0 n hn3 (Fin.ofNat' (n - 2) k) = (⟨k, by omega⟩ : Fin n) := by
    -- Rewrite `Fin.ofNat'` as a constructor
    rw [Fin_ofNat'_eq_mk_of_lt (m := n - 2) k hk]
    -- Unfold the definition of `adj3Pos0`
    unfold adj3Pos0
    -- Two `Fin` values are equal if their underlying naturals are equal
    apply Fin.ext
    rfl
  
