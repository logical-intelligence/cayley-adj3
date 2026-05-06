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

theorem badBase_apply_one (n : ℕ) (hn2 : 2 ≤ n) :
  badBase n hn2 (⟨1, by omega⟩ : Fin n) = (⟨n - 2, by omega⟩ : Fin n) := by
    classical
    haveI : NeZero n := ⟨by omega⟩
    have hsum : (⟨1, by omega⟩ : Fin n) + (-2 : Fin n) = (⟨n - 1, by omega⟩ : Fin n) := by
      ext
      -- reduce to a Nat/mod goal
      simp [Fin.add_def, Fin.neg_def]
      by_cases h : n = 2
      · subst h
        simp
      · have h2lt : 2 < n := by omega
        have hmod : 2 % n = 2 := Nat.mod_eq_of_lt h2lt
        have hcalc : 1 + (n - 2) = n - 1 := by omega
        have hn1lt : n - 1 < n := by omega
        simp [hmod, hcalc, Nat.mod_eq_of_lt hn1lt]
    simpa [badBase, Equiv.Perm.mul_apply, hsum]
