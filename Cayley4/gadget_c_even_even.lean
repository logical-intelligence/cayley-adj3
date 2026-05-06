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

theorem gadget_c_even_even (n : ℕ) (hn5 : 5 ≤ n) (hnEven : n % 2 = 0) (s : Fin (n - 3)) :
  let c : ℕ := if s.1 % 2 = 0 then s.1 else s.1 + 1
  Even c := by
    classical
    by_cases hs : s.1 % 2 = 0
    · -- even case
      simpa [hs] using (Nat.even_iff.2 hs)
    · -- odd case
      have hs1 : s.1 % 2 = 1 := (Nat.mod_two_eq_zero_or_one s.1).resolve_left hs
      have hodd : Odd s.1 := (Nat.odd_iff.2 hs1)
      have heven : Even (s.1 + 1) := hodd.add_one
      simpa [hs] using heven
