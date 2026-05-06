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

theorem gadget_len4_end_eq_nm1_even (n c : ℕ) (hnEven : n % 2 = 0) (hcEven : Even c) (hc1 : c + 1 ≤ n - 3) :
  let len4 : ℕ := (n - 3 - (c + 1)) / 2 + 1
  (c + 1) + 2 * len4 = n - 1 := by
    classical
    dsimp
    set d : ℕ := n - 3 - (c + 1) with hd
    have hsum : (c + 1) + d = n - 3 := by
      -- cancellation using the assumption `hc1 : c + 1 ≤ n - 3`
      simpa [d, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using (add_tsub_cancel_of_le hc1)
    have hnEven' : Even n := (Nat.even_iff).2 hnEven
    have hOdd3 : Odd (3 : ℕ) := by decide
    have h1le : 1 ≤ c + 1 := by
      simpa using (Nat.succ_le_succ (Nat.zero_le c))
    have h1 : 1 ≤ n - 3 := le_trans h1le hc1
    have hn3pos : 0 < n - 3 := lt_of_lt_of_le (Nat.zero_lt_succ 0) h1
    have h3le : 3 ≤ n := le_of_lt ((tsub_pos_iff_lt).1 hn3pos)
    have hnOdd : Odd (n - 3) := by
      exact Nat.Even.sub_odd h3le hnEven' hOdd3
    have hcOdd : Odd (c + 1) := by
      simpa using hcEven.add_one
    have hdEven : Even d := by
      simpa [d] using (Nat.Odd.sub_odd hnOdd hcOdd)
    have htwo : 2 * (d / 2) = d := Nat.two_mul_div_two_of_even hdEven
    calc
      (c + 1) + 2 * (d / 2 + 1)
          = (c + 1) + (2 * (d / 2) + 2 * 1) := by
              simp [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      _ = (c + 1) + (2 * (d / 2) + 2) := by simp
      _ = (c + 1) + 2 * (d / 2) + 2 := by
              simp [Nat.add_assoc]
      _ = (c + 1) + d + 2 := by
              simp [htwo, Nat.add_assoc]
      _ = (n - 3) + 2 := by
              simp [Nat.add_assoc, hsum]
      _ = n - 1 := by
              omega
    
