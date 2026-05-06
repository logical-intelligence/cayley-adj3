import Mathlib
import Cayley4.two_mul_div_two_add_two_le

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

theorem seg1_len_bound_lt (n c : ℕ) (hn5 : 5 ≤ n) (hc : c ≤ n - 4) : 2 * (c / 2 + 1) < n := by
    have h₁ : 2 * (c / 2 + 1) ≤ c + 2 := two_mul_div_two_add_two_le c
    have hn4 : 4 ≤ n := le_trans (by decide : 4 ≤ 5) hn5
    have hn2eq : (n - 4) + 2 = n - 2 := by
      calc
        (n - 4) + 2 = (n - 4) + (4 - 2) := by simp
        _ = ((n - 4) + 4) - 2 := by
          simpa using
            (Nat.add_sub_assoc (m := 4) (k := 2) (n := n - 4) (by decide : 2 ≤ 4)).symm
        _ = n - 2 := by
          -- `n - 4 + 4 = n` since `4 ≤ n`
          simpa [Nat.sub_add_cancel hn4, Nat.add_assoc]
    have h₂ : c + 2 ≤ n - 2 := by
      have : c + 2 ≤ (n - 4) + 2 := Nat.add_le_add_right hc 2
      simpa [hn2eq] using this
    have hle : 2 * (c / 2 + 1) ≤ n - 2 := le_trans h₁ h₂
    have hnpos : 0 < n := lt_of_lt_of_le (by decide : 0 < 5) hn5
    have hlt : n - 2 < n := tsub_lt_self hnpos (by decide : 0 < (2 : ℕ))
    exact lt_of_le_of_lt hle hlt
