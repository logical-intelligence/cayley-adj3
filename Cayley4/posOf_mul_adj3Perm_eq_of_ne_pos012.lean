import Mathlib
import Cayley4.adj3Perm
import Cayley4.adj3Perm_symm_apply_of_ne
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.posOf
import Cayley4.posOf_mul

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

theorem posOf_mul_adj3Perm_eq_of_ne_pos012 (n : ℕ) (hn3 : 3 ≤ n) (ρ : Equiv.Perm (Fin n)) (i : Fin (n - 2)) (x : Fin n)
  (hx0 : posOf n ρ x ≠ adj3Pos0 n hn3 i)
  (hx1 : posOf n ρ x ≠ adj3Pos1 n hn3 i)
  (hx2 : posOf n ρ x ≠ adj3Pos2 n hn3 i) :
  posOf n (ρ * adj3Perm n hn3 i) x = posOf n ρ x := by
    rw [posOf_mul]
    exact adj3Perm_symm_apply_of_ne n hn3 i (posOf n ρ x) hx0 hx1 hx2
  
