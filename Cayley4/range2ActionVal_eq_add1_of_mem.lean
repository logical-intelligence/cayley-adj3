import Mathlib
import Cayley4.range2ActionVal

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

theorem range2ActionVal_eq_add1_of_mem (start len t : ℕ) (h : start ≤ t ∧ t < start + 2 * len) (hne : t ≠ start + 2 * len) :
  range2ActionVal start len t = t + 1 := by
    simp [range2ActionVal, hne, h]
