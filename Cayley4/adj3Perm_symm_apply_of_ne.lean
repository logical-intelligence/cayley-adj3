import Mathlib
import Cayley4.adj3Perm
import Cayley4.adj3Perm_apply_of_ne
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

theorem adj3Perm_symm_apply_of_ne (n : ℕ) (hn : 3 ≤ n) (i : Fin (n - 2)) (x : Fin n)
  (hx0 : x ≠ adj3Pos0 n hn i) (hx1 : x ≠ adj3Pos1 n hn i) (hx2 : x ≠ adj3Pos2 n hn i) :
  (adj3Perm n hn i).symm x = x := by
    have hx : adj3Perm n hn i x = x :=
      adj3Perm_apply_of_ne n hn i x hx0 hx1 hx2
    -- `Equiv.symm_apply_eq` : e.symm x = y ↔ x = e y
    exact (Equiv.symm_apply_eq (adj3Perm n hn i)).2 hx.symm
  
