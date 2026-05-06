import Mathlib
import Cayley4.two_mul_div_two_le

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

theorem two_mul_div_two_add_two_eq_of_even (c : ℕ) (hc : Even c) : 2 * (c / 2 + 1) = c + 2 := by
    have h : 2 * (c / 2) = c := Nat.two_mul_div_two_of_even hc
    calc
      2 * (c / 2 + 1) = 2 * (c / 2) + 2 := by
        simpa [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
      _ = c + 2 := by
        simpa [h]
