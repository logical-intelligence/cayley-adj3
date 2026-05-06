import Mathlib
import Cayley4.adj3Pos0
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

theorem adj3Pos0_ne_adj3Pos2 (n : ℕ) (hn3 : 3 ≤ n) (i : Fin (n - 2)) : adj3Pos0 n hn3 i ≠ adj3Pos2 n hn3 i := by
    intro h
    have hv : i.1 = i.1 + 2 := by
      simpa [adj3Pos0, adj3Pos2] using congrArg Fin.val h
    have hlt : i.1 < i.1 + 2 := by
      simpa using Nat.lt_add_of_pos_right i.1 (by decide : 0 < 2)
    exact (Nat.ne_of_lt hlt) hv
  
