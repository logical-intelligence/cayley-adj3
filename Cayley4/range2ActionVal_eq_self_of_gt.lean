import Mathlib
import Cayley4.range2ActionVal
import Cayley4.range2ActionVal_eq_self_of_lt_or_gt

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

theorem range2ActionVal_eq_self_of_gt (start len t : ℕ) (h : start + 2 * len < t) : range2ActionVal start len t = t := by
    simpa using range2ActionVal_eq_self_of_lt_or_gt start len t (Or.inr h)
  
