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

theorem add_two_mul_succ_sub_one (start len : ℕ) : start + 2 * Nat.succ len - 1 = start + 1 + 2 * len := by
    -- Expand `Nat.succ` and distribute the multiplication.
    simp [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    -- Now rewrite `2` as `1 + 1` so we can cancel the final `- 1`.
    have h : start + (2 + 2 * len) = start + (1 + 2 * len) + 1 := by
      ring
    rw [h]
    -- Cancel the last `+ 1 - 1`.
    simpa [Nat.add_assoc] using (Nat.add_sub_cancel (start + (1 + 2 * len)) 1)
  
