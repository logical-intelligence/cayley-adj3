import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_singleton
import Cayley4.Adj3Word
import Cayley4.Tail2Eval
import Cayley4.Tail2Step
import Cayley4.adj3Perm
import Cayley4.adj3Perm_symm_val
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.tail2StepVal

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

theorem Tail2Step_snd_val (n : ℕ) (hn3 : 3 ≤ n) (i : Fin (n - 2)) (a b : Fin n) :
  (Tail2Step n hn3 i (a,b)).2.1 = tail2StepVal i.1 b.1 := by
    classical
    -- Expand the definitions and use the singleton-evaluation and value lemmas.
    simp [Tail2Step, Tail2Eval, Adj3Eval_singleton, adj3Perm_symm_val]
