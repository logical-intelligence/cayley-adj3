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

theorem gadget_c_even_le (n : ℕ) (hn5 : 5 ≤ n) (hnEven : n % 2 = 0) (s : Fin (n - 3)) :
  (let c : ℕ := if s.1 % 2 = 0 then s.1 else s.1 + 1
   c) ≤ n - 4 := by
    dsimp
    have hslt : (s.1 : ℕ) < n - 3 := s.2
    have hn3 : 3 ≤ n := le_trans (by decide : 3 ≤ 5) hn5
    rcases Nat.mod_two_eq_zero_or_one (s.1 : ℕ) with hs0 | hs1
    · simp [hs0]
      have hle : (s.1 : ℕ) ≤ (n - 3) - 1 := by
        exact Order.le_sub_one_of_lt hslt
      simpa [Nat.sub_sub] using hle
    · simp [hs1]
      have hsOdd : Odd (s.1 : ℕ) := (Nat.odd_iff).2 hs1
      have hEvenN : Even n := (Nat.even_iff).2 hnEven
      have hOdd_n3 : Odd (n - 3) := by
        exact Nat.Even.sub_odd hn3 hEvenN (by decide : Odd (3 : ℕ))
      have hEven_s1_1 : Even ((s.1 : ℕ) + 1) := by
        have hOdd1 : Odd (1 : ℕ) := by decide
        simpa [Nat.add_comm] using (Odd.add_odd hsOdd hOdd1)
      have hs1le : (s.1 : ℕ) + 1 ≤ n - 3 := Nat.succ_le_of_lt hslt
      have hs1ne : (s.1 : ℕ) + 1 ≠ n - 3 := by
        intro hEq
        have hEven_n3 : Even (n - 3) := by
          simpa [hEq] using hEven_s1_1
        have hNotEven_n3 : ¬ Even (n - 3) := (Nat.not_even_iff_odd).2 hOdd_n3
        exact hNotEven_n3 hEven_n3
      have hs1lt : (s.1 : ℕ) + 1 < n - 3 := lt_of_le_of_ne hs1le hs1ne
      have hle : (s.1 : ℕ) + 1 ≤ (n - 3) - 1 := by
        exact Order.le_sub_one_of_lt hs1lt
      simpa [Nat.sub_sub] using hle
