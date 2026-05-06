import Mathlib
import Cayley4.flatMapPairsActionVal
import Cayley4.flatMapPairsActionVal_eq_self_of_lt_or_gt2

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

theorem flatMapPairsActionVal_eq_self_of_lt (start len t : ℕ) (h : t < start - 1) : flatMapPairsActionVal start len t = t := by
    simpa [flatMapPairsActionVal_eq_self_of_lt_or_gt2] using
      (flatMapPairsActionVal_eq_self_of_lt_or_gt2 start len t (Or.inl h))
