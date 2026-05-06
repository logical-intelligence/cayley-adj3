import Mathlib
import Cayley4.adj3Perm
import Cayley4.adj3Perm_apply_of_ne
import Cayley4.adj3Perm_apply_pos0
import Cayley4.adj3Perm_apply_pos1
import Cayley4.adj3Perm_apply_pos2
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

theorem adj3Perm_apply_val (n : ℕ) (hn3 : 3 ≤ n) (i : Fin (n - 2)) (x : Fin n) :
  (adj3Perm n hn3 i x).1 =
    if x = adj3Pos0 n hn3 i then (adj3Pos1 n hn3 i).1
    else if x = adj3Pos1 n hn3 i then (adj3Pos2 n hn3 i).1
    else if x = adj3Pos2 n hn3 i then (adj3Pos0 n hn3 i).1
    else x.1 := by
    classical
    by_cases hx0 : x = adj3Pos0 n hn3 i
    · subst hx0
      simp [adj3Perm_apply_pos0]
    · by_cases hx1 : x = adj3Pos1 n hn3 i
      · subst hx1
        simp [hx0, adj3Perm_apply_pos1]
      · by_cases hx2 : x = adj3Pos2 n hn3 i
        · subst hx2
          simp [hx0, hx1, adj3Perm_apply_pos2]
        · have hfix : adj3Perm n hn3 i x = x :=
            adj3Perm_apply_of_ne n hn3 i x hx0 hx1 hx2
          simp [hx0, hx1, hx2, hfix]
