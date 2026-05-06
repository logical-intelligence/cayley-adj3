import Mathlib
import Cayley4.two_mul_div_two_le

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

theorem seg1_odd_len_bound_lt (n c : ℕ) (hn5 : 5 ≤ n) (hc : c ≤ n - 4) (hcpos : 1 ≤ c) :
  1 + 2 * ((c - 1) / 2) < n := by
    -- Bound the odd-length expression by `c`
    have hle_c : 1 + 2 * ((c - 1) / 2) ≤ c := by
      have hmul : 2 * ((c - 1) / 2) ≤ c - 1 := by
        simpa using (two_mul_div_two_le (c - 1))
      have h' : 1 + 2 * ((c - 1) / 2) ≤ 1 + (c - 1) :=
        Nat.add_le_add_left hmul 1
      have hR : 1 + (c - 1) = c := by
        calc
          1 + (c - 1) = (c - 1) + 1 := by
            ac_rfl
          _ = c := Nat.sub_add_cancel hcpos
      simpa [hR] using h'
  
    -- From `c ≤ n - 4` and `5 ≤ n`, get `c < n`
    have h4n : 4 ≤ n := le_trans (by decide : 4 ≤ 5) hn5
    have hsub : n - 4 < n := by
      exact Nat.sub_lt_self (by decide : 0 < 4) h4n
    have hc_lt_n : c < n := lt_of_le_of_lt hc hsub
  
    exact lt_of_le_of_lt hle_c hc_lt_n
