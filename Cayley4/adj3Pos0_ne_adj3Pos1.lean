import Mathlib
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1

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

theorem adj3Pos0_ne_adj3Pos1 (n : ℕ) (hn3 : 3 ≤ n) (i : Fin (n - 2)) : adj3Pos0 n hn3 i ≠ adj3Pos1 n hn3 i := by
    intro h
    have hv : (adj3Pos0 n hn3 i).val = (adj3Pos1 n hn3 i).val := by
      exact congrArg Fin.val h
    have hEq : i.1 = i.1 + 1 := by
      simpa [adj3Pos0, adj3Pos1] using hv
    have hne : i.1 ≠ i.1 + 1 := by
      exact ne_of_lt (Nat.lt_succ_self i.1)
    exact hne hEq
