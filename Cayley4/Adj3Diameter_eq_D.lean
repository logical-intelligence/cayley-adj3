import Mathlib
import Cayley4.Adj3Diameter
import Cayley4.Adj3Diameter_ge_D_via_potential
import Cayley4.Adj3Diameter_le_D_via_sort
import Cayley4.Adj3Eval
import Cayley4.Adj3Length
import Cayley4.Adj3Word
import Cayley4.D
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

theorem Adj3Diameter_eq_D (n : ℕ) (hn3 : 3 ≤ n) : Adj3Diameter n hn3 = D n := by
    -- combine the two inequalities
    apply le_antisymm
    · exact Adj3Diameter_le_D_via_sort n hn3
    · exact Adj3Diameter_ge_D_via_potential n hn3
