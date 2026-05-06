import Mathlib
import Cayley4.Adj3Diameter
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_append
import Cayley4.Adj3Length
import Cayley4.Adj3Length_le_of_word
import Cayley4.Adj3Word
import Cayley4.D
import Cayley4.D'
import Cayley4.EvenSort_exists
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.adjSwap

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

theorem Adj3Diameter_le_D_via_sort (n : ℕ) (hn3 : 3 ≤ n) : Adj3Diameter n hn3 ≤ D n := by
    classical
    unfold Adj3Diameter
    refine Finset.sup_le ?_
    intro g hg
    -- bound Adj3Length for each g
    rcases EvenSort_exists n hn3 (g⁻¹) with ⟨w, hwEq, hwLen⟩
    have hwEval : Adj3Eval n hn3 w = (g : Equiv.Perm (Fin n)) := by
      have hwEq' := congrArg (fun x => (g : Equiv.Perm (Fin n)) * x) hwEq
      -- simplify
      simpa [mul_assoc] using hwEq'
    have hL : Adj3Length n hn3 (g : Equiv.Perm (Fin n)) ≤ w.length :=
      Adj3Length_le_of_word n hn3 (g : Equiv.Perm (Fin n)) w hwEval
    exact le_trans hL hwLen
