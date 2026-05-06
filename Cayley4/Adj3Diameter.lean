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

noncomputable def Adj3Diameter (n : ℕ) (hn : 3 ≤ n) : ℕ :=
  Finset.sup (Finset.univ : Finset (alternatingGroup (Fin n)))
    (fun g => Adj3Length n hn (g : Equiv.Perm (Fin n)))
