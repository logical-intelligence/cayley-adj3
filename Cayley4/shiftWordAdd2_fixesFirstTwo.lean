import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.FixesFirstTwo
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.extendAdd2Hom
import Cayley4.extendAdd2Hom_Adj3Eval
import Cayley4.extendAdd2Hom_adj3Perm
import Cayley4.extendAdd2Hom_fixesFirstTwo
import Cayley4.shiftIdxAdd2
import Cayley4.shiftWordAdd2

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

theorem shiftWordAdd2_fixesFirstTwo (n : ℕ) (hn5 : 5 ≤ n) (hn3 : 3 ≤ n) (hn3' : 3 ≤ n - 2) (w : Adj3Word (n - 2)) :
  FixesFirstTwo n (Adj3Eval n hn3 (shiftWordAdd2 n w)) := by
    classical
    have hf : FixesFirstTwo n (extendAdd2Hom n (Adj3Eval (n - 2) hn3' w)) :=
      extendAdd2Hom_fixesFirstTwo n (Adj3Eval (n - 2) hn3' w)
    simpa [extendAdd2Hom_Adj3Eval n hn5 hn3 hn3' w] using hf
  
