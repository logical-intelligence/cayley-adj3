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

theorem gadget_len2_end_eq_nm1_odd (n c : ℕ) (hnOdd : n % 2 = 1) (hcOdd : Odd c) (hc1 : c + 1 ≤ n - 3) :
  let len2 : ℕ := (n - 3 - (c + 1)) / 2 + 1
  (c + 1) + 2 * len2 = n - 1 := by
    classical
    dsimp
    have hn : Odd n := (Nat.odd_iff.2 hnOdd)
    have hEven_n3 : Even (n - 3) := Nat.Odd.sub_odd hn (by decide : Odd (3 : ℕ))
    have hEven_c1 : Even (c + 1) := hcOdd.add_one
    have hEven_d : Even (n - 3 - (c + 1)) := Even.tsub hEven_n3 hEven_c1
    have hmul : 2 * ((n - 3 - (c + 1)) / 2) = (n - 3 - (c + 1)) :=
      Nat.two_mul_div_two_of_even hEven_d
    have hsum : (c + 1) + (n - 3 - (c + 1)) = n - 3 := Nat.add_sub_of_le hc1
    have hcpos : 1 ≤ c + 1 := by
      simpa using (Nat.succ_le_succ (Nat.zero_le c))
    have h1 : 1 ≤ n - 3 := le_trans hcpos hc1
    have hpos : 0 < n - 3 := lt_of_lt_of_le Nat.zero_lt_one h1
    have hn_gt3 : 3 < n := (Nat.sub_pos_iff_lt).1 hpos
    have hn_ge4 : 4 ≤ n := Nat.succ_le_of_lt hn_gt3
    have hn_ge3 : 3 ≤ n := le_trans (by decide : 3 ≤ 4) hn_ge4
    have hn_ge1 : 1 ≤ n := le_trans (by decide : 1 ≤ 4) hn_ge4
    have hshift : (n - 3) + 2 = n - 1 := by
      have h' : (n - 3) + 2 + 1 = (n - 1) + 1 := by
        calc
          (n - 3) + 2 + 1 = (n - 3) + 3 := by
            simp [Nat.add_assoc]
          _ = n := by
            simpa [Nat.add_assoc] using (Nat.sub_add_cancel hn_ge3)
          _ = (n - 1) + 1 := by
            symm
            simpa [Nat.add_assoc] using (Nat.sub_add_cancel hn_ge1)
      exact Nat.add_right_cancel h'
    calc
      (c + 1) + 2 * ((n - 3 - (c + 1)) / 2 + 1)
          = (c + 1) + (2 * ((n - 3 - (c + 1)) / 2) + 2) := by
            rw [Nat.mul_add]
      _ = (c + 1) + ((n - 3 - (c + 1)) + 2) := by
            simp [hmul, Nat.add_assoc]
      _ = ((c + 1) + (n - 3 - (c + 1))) + 2 := by
            simp [Nat.add_assoc]
      _ = (n - 3) + 2 := by
            simp [hsum]
      _ = n - 1 := by
            simpa using hshift
