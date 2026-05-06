import Mathlib
import Cayley4.tail2_dFormula
import Cayley4.tail2_s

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

theorem tail2_dFormula_pair20_eq (n : ℕ) (hn5 : 5 ≤ n) (hOdd : n % 2 = 1) :
  tail2_dFormula n (⟨2, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin n) = n - 2 := by
    classical
    have hn1 : 1 ≤ n := by omega
    have hmod : (n - 1) % 2 = 0 := by
      have : (n - 1 + 1) % 2 = 1 := by
        simpa [Nat.sub_add_cancel hn1] using hOdd
      exact (Nat.succ_mod_two_eq_one_iff (m := n - 1)).1 this
    have hm : n - 1 + (n - 1 - 2) = 2 * (n - 2) := by
      omega
    have hnotOddm : ¬ Odd (n - 1 + (n - 1 - 2)) := by
      have hEvenm : Even (n - 1 + (n - 1 - 2)) := by
        refine ⟨n - 2, ?_⟩
        -- `Even` is defined as `∃ k, n = k + k`.
        simpa [two_mul] using hm
      exact (Nat.not_odd_iff_even).2 hEvenm
    have hcond : ¬ (Odd (n - 1 + (n - 1 - 2)) ∨ ¬0 = (n - 1) % 2) := by
      intro h
      rcases h with h | h
      · exact hnotOddm h
      · exact h (by simpa [hmod])
    have hdiv2 : (2 * (n - 2) + 1) / 2 = n - 2 := by
      have h : Nat.div2 (2 * (n - 2) + 1) = n - 2 := Nat.div2_bit1 (n - 2)
      -- convert `Nat.div2` to `/ 2` without letting `simp` rewrite the equality away
      rw [Nat.div2_val] at h
      exact h
    have hdiv : (n - 1 + (n - 1 - 2) + 1) / 2 = n - 2 := by
      -- rewrite with `hm`, then use `hdiv2`
      simpa [Nat.add_assoc, hm] using hdiv2
    simp [tail2_dFormula, tail2_s, hcond, hdiv]
