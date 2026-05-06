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

theorem range2ActionVal_zero (start t : ℕ) : range2ActionVal start 0 t = t := by
    by_cases h : t = start
    · subst h
      simp [range2ActionVal]
    · have hfalse : ¬ (start ≤ t ∧ t < start) := by
        intro ht
        exact (not_lt_of_ge ht.1) ht.2
      simp [range2ActionVal, h, hfalse]
