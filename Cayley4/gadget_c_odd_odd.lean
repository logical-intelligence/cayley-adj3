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

theorem gadget_c_odd_odd (n : ℕ) (hn5 : 5 ≤ n) (hnOdd : n % 2 = 1) (s : Fin (n - 3)) :
  let c : ℕ := if s.1 % 2 = 0 then s.1 + 1 else s.1
  Odd c := by
    classical
    by_cases hs : s.1 % 2 = 0
    · have hEven : Even s.1 := (Nat.even_iff).2 hs
      simpa [hs] using hEven.add_one
    · have hneven : ¬Even s.1 := by
        intro hE
        exact hs ((Nat.even_iff).1 hE)
      have hOdd : Odd s.1 := (Nat.not_even_iff_odd).1 hneven
      simpa [hs] using hOdd
