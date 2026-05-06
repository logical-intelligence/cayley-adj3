import Mathlib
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

theorem adj3Pos1_ne_adj3Pos2 (n : ℕ) (hn3 : 3 ≤ n) (i : Fin (n - 2)) : adj3Pos1 n hn3 i ≠ adj3Pos2 n hn3 i := by
    classical
    intro h
    -- compare values in `Fin n`
    have h' : (adj3Pos1 n hn3 i).1 = (adj3Pos2 n hn3 i).1 := by
      simpa using congrArg Fin.val h
    -- but the underlying natural numbers differ
    -- unfold the definitions to see the values
    simp [adj3Pos1, adj3Pos2] at h'
