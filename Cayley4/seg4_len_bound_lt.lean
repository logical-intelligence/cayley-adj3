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

theorem seg4_len_bound_lt (n c : ℕ) (hc : c + 1 ≤ n - 3) :
  (c + 1) + 2 * ((n - 3 - (c + 1)) / 2 + 1) < n := by
    classical
    set m : ℕ := n - 3 - (c + 1)
  
    have hmle : 2 * (m / 2 + 1) ≤ m + 2 := two_mul_div_two_add_two_le m
    have hle1 : (c + 1) + 2 * (m / 2 + 1) ≤ (c + 1) + (m + 2) := by
      exact Nat.add_le_add_left hmle (c + 1)
  
    have hcm : (c + 1) + m = n - 3 := by
      simpa [m] using (add_tsub_cancel_of_le hc)
  
    have hrhs : (c + 1) + (m + 2) = (n - 3) + 2 := by
      calc
        (c + 1) + (m + 2) = ((c + 1) + m) + 2 := by
          simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        _ = (n - 3) + 2 := by simpa [hcm]
  
    have hle2 : (c + 1) + 2 * (m / 2 + 1) ≤ (n - 3) + 2 := by
      simpa [hrhs] using hle1
  
    have h1 : 1 ≤ n - 3 := by
      exact le_trans (Nat.succ_le_succ (Nat.zero_le c)) hc
    have hpos : 0 < n - 3 := by
      exact lt_of_lt_of_le Nat.zero_lt_one h1
    have h3lt : 3 < n := (tsub_pos_iff_lt).1 hpos
    have h3le : 3 ≤ n := le_of_lt h3lt
  
    have hlt' : (n - 3) + 2 < (n - 3) + 3 := by
      exact Nat.add_lt_add_left (by decide : (2 : ℕ) < 3) (n - 3)
    have hEq : (n - 3) + 3 = n := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using (Nat.sub_add_cancel h3le)
    have hlt2 : (n - 3) + 2 < n := lt_of_lt_of_eq hlt' hEq
  
    have hle2' : (c + 1) + 2 * ((n - 3 - (c + 1)) / 2 + 1) ≤ (n - 3) + 2 := by
      simpa [m] using hle2
  
    exact lt_of_le_of_lt hle2' hlt2
