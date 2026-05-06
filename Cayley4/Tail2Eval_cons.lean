import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_append
import Cayley4.Adj3Eval_cons
import Cayley4.Adj3Eval_singleton
import Cayley4.Adj3Word
import Cayley4.Tail2Eval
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

theorem Tail2Eval_cons (n : ℕ) (hn3 : 3 ≤ n) (i : Fin (n - 2)) (w : Adj3Word n) (a b : Fin n) :
  Tail2Eval n hn3 (i :: w) a b =
    Tail2Eval n hn3 w ((adj3Perm n hn3 i).symm a) ((adj3Perm n hn3 i).symm b) := by
    classical
    unfold Tail2Eval
    -- simplify the evaluation of a cons word and the inverse of a product of permutations
    simp [Adj3Eval_cons, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
