import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.FixesLastTwo
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.extendSub2Hom
import Cayley4.extendSub2Hom_Adj3Eval
import Cayley4.extendSub2Hom_fixesLastTwo
import Cayley4.liftIdxSub2
import Cayley4.liftWordSub2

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

theorem liftWordSub2_fixesLastTwo (n : ℕ) (hn3 : 3 ≤ n) (hn3' : 3 ≤ n - 2) (w : Adj3Word (n - 2)) :
  FixesLastTwo n (Adj3Eval n hn3 (liftWordSub2 n w)) := by
    classical
    have h := extendSub2Hom_Adj3Eval n hn3 hn3' w
    simpa [h] using (extendSub2Hom_fixesLastTwo n (Adj3Eval (n - 2) hn3' w))
