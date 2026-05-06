import Mathlib
import Cayley4.two_mul_div_two_add_two_eq_of_even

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

theorem zero_add_two_mul_div_two_add_two_lt_of_even (c t : ℕ) (hc : Even c) (h : c + 2 < t) : 0 + 2 * (c / 2 + 1) < t := by
    -- rewrite using the given axiom and finish
    simpa [two_mul_div_two_add_two_eq_of_even c hc] using h
