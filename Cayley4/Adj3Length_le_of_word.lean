import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Length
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

theorem Adj3Length_le_of_word (n : ℕ) (hn : 3 ≤ n) (g : Equiv.Perm (Fin n)) (w : Adj3Word n)
  (hw : Adj3Eval n hn w = g) : Adj3Length n hn g ≤ w.length := by
    classical
    unfold Adj3Length
    refine Nat.sInf_le ?_
    exact ⟨w, rfl, hw⟩
  
