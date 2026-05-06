import Mathlib
import Cayley4.adj3Perm
import Cayley4.adj3Perm_apply_pos2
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

theorem adj3Perm_symm_pos0 (n : ℕ) (hn : 3 ≤ n) (i : Fin (n - 2)) :
  (adj3Perm n hn i).symm (adj3Pos0 n hn i) = adj3Pos2 n hn i := by
    have h :=
      congrArg (fun x => (adj3Perm n hn i).symm x) (adj3Perm_apply_pos2 n hn i)
    have h' : adj3Pos2 n hn i = (adj3Perm n hn i).symm (adj3Pos0 n hn i) := by
      simpa using h
    simpa using h'.symm
