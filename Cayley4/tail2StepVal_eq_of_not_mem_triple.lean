import Mathlib
import Cayley4.tail2StepVal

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

theorem tail2StepVal_eq_of_not_mem_triple (i x : ℕ) (hx0 : x ≠ i) (hx1 : x ≠ i + 1) (hx2 : x ≠ i + 2) : tail2StepVal i x = x := by
    simp [tail2StepVal, hx0, hx1, hx2]
