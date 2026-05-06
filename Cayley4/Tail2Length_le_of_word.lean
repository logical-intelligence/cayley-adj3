import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.Tail2Eval
import Cayley4.Tail2Length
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

theorem Tail2Length_le_of_word (n : ℕ) (hn3 : 3 ≤ n) (a b : Fin n) (w : Adj3Word n)
  (hw : Tail2Eval n hn3 w a b = Tail2Target3 n hn3) :
  Tail2Length n hn3 a b ≤ w.length := by
    unfold Tail2Length
    refine Nat.sInf_le ?_
    refine ⟨w, ?_, hw⟩
    rfl
  
