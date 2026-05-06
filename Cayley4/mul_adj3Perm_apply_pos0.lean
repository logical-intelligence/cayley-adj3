import Mathlib
import Cayley4.adj3Perm
import Cayley4.adj3Perm_apply_pos0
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

theorem mul_adj3Perm_apply_pos0 (n : ℕ) (hn : 3 ≤ n) (ρ : Equiv.Perm (Fin n)) (i : Fin (n - 2)) :
  (ρ * adj3Perm n hn i) (adj3Pos0 n hn i) = ρ (adj3Pos1 n hn i) := by
    simpa [Equiv.Perm.mul_apply] using congrArg ρ (adj3Perm_apply_pos0 n hn i)
  
