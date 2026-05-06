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

theorem sub_one_add_one_eq_of_pos (s : ℕ) (hs : 0 < s) : s - 1 + 1 = s := by
    -- Use Nat.sub_add_cancel with the fact that 1 ≤ s
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (Nat.sub_add_cancel (Nat.succ_le_of_lt hs))
