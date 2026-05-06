import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.Tail2Eval
import Cayley4.Tail2Step
import Cayley4.Tail2Step_fst_val
import Cayley4.Tail2Step_snd_val
import Cayley4.Tail2Target3
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.tail2StepVal
import Cayley4.tail2_dFormula
import Cayley4.tail2_dFormula_decrease_exists_of_b_eq_n1
import Cayley4.tail2_dFormula_decrease_exists_of_b_eq_n2
import Cayley4.tail2_dFormula_decrease_exists_of_b_le_n3
import Cayley4.tail2_s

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

theorem tail2_dFormula_decrease_exists (n : ℕ) (hn4 : 4 ≤ n) (hn3 : 3 ≤ n) (a b : Fin n) (hab : a ≠ b)
  (hne : (a, b) ≠ Tail2Target3 n hn3) :
  ∃ i : Fin (n - 2),
    tail2_dFormula n ((Tail2Step n hn3 i (a, b)).1) ((Tail2Step n hn3 i (a, b)).2) < tail2_dFormula n a b := by
    classical
    by_cases hb1 : b.1 = n - 1
    · -- b = n-1
      exact tail2_dFormula_decrease_exists_of_b_eq_n1 n hn4 hn3 a b hab hb1 hne
    · -- b ≠ n-1
      by_cases hb2 : b.1 = n - 2
      · -- b = n-2
        exact tail2_dFormula_decrease_exists_of_b_eq_n2 n hn4 hn3 a b hab hb2 hne
      · -- b ≤ n-3
        have hbLe : b.1 ≤ n - 3 := by
          omega
        exact tail2_dFormula_decrease_exists_of_b_le_n3 n hn4 hn3 a b hab hbLe hne
