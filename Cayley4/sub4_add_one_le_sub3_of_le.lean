import Mathlib
import Cayley4.sub4_add_one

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

theorem sub4_add_one_le_sub3_of_le (n : ℕ) (hn4 : 4 ≤ n) (m : ℕ) (hm : m ≤ n - 4) : m + 1 ≤ n - 3 := by
    have h1 : m + 1 ≤ n - 4 + 1 := by
      -- add 1 to both sides of hm
      exact Nat.add_le_add_right hm 1
    -- rewrite the right-hand side using the axiom
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, sub4_add_one n hn4] using h1
  
