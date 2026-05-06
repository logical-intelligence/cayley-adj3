import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_cons
import Cayley4.Adj3Eval_nil
import Cayley4.Adj3Eval_singleton
import Cayley4.Adj3Word
import Cayley4.adj3Perm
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

theorem Adj3Eval_pair (n : ℕ) (hn : 3 ≤ n) (i j : Fin (n - 2)) :
  Adj3Eval n hn [i, j] = adj3Perm n hn i * adj3Perm n hn j := by
    rw [Adj3Eval_cons n hn i [j]]
    rw [Adj3Eval_singleton n hn j]
  
