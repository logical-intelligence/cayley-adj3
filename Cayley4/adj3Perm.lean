import Mathlib
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2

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

def adj3Perm (n : ℕ) (hn : 3 ≤ n) (i : Fin (n - 2)) : Equiv.Perm (Fin n) := by
  classical
  let a : Fin n := adj3Pos0 n hn i
  let b : Fin n := adj3Pos1 n hn i
  let c : Fin n := adj3Pos2 n hn i
  exact Equiv.swap a c * Equiv.swap a b
