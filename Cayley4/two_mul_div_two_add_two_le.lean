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

theorem two_mul_div_two_add_two_le (m : ℕ) : 2 * (m / 2 + 1) ≤ m + 2 := by
    -- rewrite and use the given inequality, then add 2
    have h := two_mul_div_two_le m
    -- expand the left-hand side
    -- 2 * (m / 2 + 1) = 2 * (m / 2) + 2
    have h' : 2 * (m / 2 + 1) = 2 * (m / 2) + 2 := by
      simp [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    -- use h' to rewrite goal
    -- it suffices to show 2 * (m / 2) + 2 ≤ m + 2
    simpa [h'] using Nat.add_le_add_right h 2
  
