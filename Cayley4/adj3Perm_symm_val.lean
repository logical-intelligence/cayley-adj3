import Mathlib
import Cayley4.adj3Perm
import Cayley4.adj3Perm_symm_apply_of_ne
import Cayley4.adj3Perm_symm_pos0
import Cayley4.adj3Perm_symm_pos1
import Cayley4.adj3Perm_symm_pos2
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.tail2StepVal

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

theorem adj3Perm_symm_val (n : ℕ) (hn3 : 3 ≤ n) (i : Fin (n - 2)) (x : Fin n) :
  ((adj3Perm n hn3 i).symm x).1 = tail2StepVal i.1 x.1 := by
    classical
    by_cases hx0 : x = adj3Pos0 n hn3 i
    · subst hx0
      -- x = pos0
      rw [adj3Perm_symm_pos0 n hn3 i]
      simp [tail2StepVal, adj3Pos0, adj3Pos2]
    · by_cases hx1 : x = adj3Pos1 n hn3 i
      · subst hx1
        rw [adj3Perm_symm_pos1 n hn3 i]
        have h0 : i.1 + 1 ≠ i.1 := by
          omega
        simp [tail2StepVal, adj3Pos0, adj3Pos1, h0]
      · by_cases hx2 : x = adj3Pos2 n hn3 i
        · subst hx2
          rw [adj3Perm_symm_pos2 n hn3 i]
          have h0 : i.1 + 2 ≠ i.1 := by
            omega
          have h1 : i.1 + 2 ≠ i.1 + 1 := by
            omega
          simp [tail2StepVal, adj3Pos1, adj3Pos2, h0, h1]
        ·
          have hx0' : x.1 ≠ i.1 := by
            intro h
            apply hx0
            ext
            simpa [adj3Pos0] using h
          have hx1' : x.1 ≠ i.1 + 1 := by
            intro h
            apply hx1
            ext
            -- unfold adj3Pos1 to see the value
            simpa [adj3Pos1] using h
          have hx2' : x.1 ≠ i.1 + 2 := by
            intro h
            apply hx2
            ext
            simpa [adj3Pos2] using h
          have hsymm : (adj3Perm n hn3 i).symm x = x :=
            adj3Perm_symm_apply_of_ne n hn3 i x hx0 hx1 hx2
          simpa [hsymm, tail2StepVal, hx0', hx1', hx2']
