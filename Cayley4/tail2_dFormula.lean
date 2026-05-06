import Mathlib
import Cayley4.tail2_s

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

def tail2_dFormula (n : ℕ) (a b : Fin n) : ℕ :=
  let s := tail2_s n a b
  (s + 1) / 2 + (if decide (Odd s ∨ b.1 % 2 ≠ (n - 1) % 2) then 1 else 0)
