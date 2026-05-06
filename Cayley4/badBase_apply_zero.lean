import Mathlib
import Cayley4.badBase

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

theorem badBase_apply_zero (n : ℕ) (hn2 : 2 ≤ n) :
  badBase n hn2 (⟨0, by omega⟩ : Fin n) = (⟨n - 1, by omega⟩ : Fin n) := by
    classical
    haveI : NeZero n := ⟨by omega⟩
  
    have hneg2 : (-2 : Fin n) = (⟨n - 2, by omega⟩ : Fin n) := by
      ext
      simp [Fin.neg_def]
      rcases lt_or_eq_of_le hn2 with hnlt | hEq
      · have h2mod : 2 % n = 2 := Nat.mod_eq_of_lt hnlt
        have hnsub : n - 2 < n := by omega
        simp [h2mod, Nat.mod_eq_of_lt hnsub]
      · cases hEq
        simp
  
    -- unfold `badBase` and compute
    simp [badBase, Equiv.Perm.mul_apply, Equiv.swap_apply_def, hneg2]
  
