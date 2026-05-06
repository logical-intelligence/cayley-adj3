import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.RouteOfExists
import Cayley4.Tail2Eval
import Cayley4.Tail2Target3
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

theorem RouteOfExists_eval (n : ℕ) (hn3 : 3 ≤ n) (a b : Fin n)
  (h : ∃ w : Adj3Word n,
    Tail2Eval n hn3 w a b = Tail2Target3 n hn3 ∧ w.length ≤ n - 1) :
  Tail2Eval n hn3 (RouteOfExists n hn3 a b h) a b = Tail2Target3 n hn3 := by
    classical
    simp [RouteOfExists] at *
    exact (Classical.choose_spec h).1
