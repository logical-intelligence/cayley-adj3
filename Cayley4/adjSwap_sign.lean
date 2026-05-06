import Mathlib
import Cayley4.adjSwap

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

theorem adjSwap_sign (n : ℕ) (hn2 : 2 ≤ n) (s : Fin (n - 1)) :
  Equiv.Perm.sign (adjSwap n hn2 s) = -1 := by
    classical
    simp [adjSwap]
