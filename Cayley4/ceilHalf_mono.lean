import Mathlib
import Cayley4.ceilHalf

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

theorem ceilHalf_mono {a b : ℕ} (hab : a ≤ b) : ceilHalf a ≤ ceilHalf b := by
    unfold ceilHalf
    exact Nat.div_le_div_right (Nat.add_le_add_right hab 1)
  
