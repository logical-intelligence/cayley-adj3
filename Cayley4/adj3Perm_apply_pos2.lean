import Mathlib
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

theorem adj3Perm_apply_pos2 (n : ℕ) (hn : 3 ≤ n) (i : Fin (n - 2)) :
  adj3Perm n hn i (adj3Pos2 n hn i) = adj3Pos0 n hn i := by
    classical
    have hca : adj3Pos2 n hn i ≠ adj3Pos0 n hn i := by
      intro h
      have hv : i.1 + 2 = i.1 := by
        simpa [adj3Pos2, adj3Pos0] using congrArg Fin.val h
      have hlt : i.1 < i.1 + 2 := Nat.lt_add_of_pos_right (by decide : 0 < 2)
      have : i.1 < i.1 := by
        simpa [hv] using hlt
      exact Nat.lt_irrefl _ this
    have hcb : adj3Pos2 n hn i ≠ adj3Pos1 n hn i := by
      intro h
      have hv : i.1 + 2 = i.1 + 1 := by
        simpa [adj3Pos2, adj3Pos1] using congrArg Fin.val h
      have hlt : i.1 + 1 < i.1 + 2 := Nat.lt_succ_self (i.1 + 1)
      have : i.1 + 1 < i.1 + 1 := by
        simpa [hv] using hlt
      exact Nat.lt_irrefl _ this
    simp [adj3Perm, Equiv.swap_apply_of_ne_of_ne, hca, hcb]
