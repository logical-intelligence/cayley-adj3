import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.Tail2Eval
import Cayley4.Tail2Target3
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.tail2_dFormula
import Cayley4.tail2_dFormula_exists_word_le_target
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

theorem Tail2Reachable (n : ℕ) (hn4 : 4 ≤ n) (a b : Fin n) (hab : a ≠ b) :
  ∃ w : Adj3Word n,
    Tail2Eval n (by omega) w a b = Tail2Target3 n (by omega) := by
    classical
    have hn3 : 3 ≤ n := by omega
    rcases tail2_dFormula_exists_word_le_target n hn4 hn3 a b hab with ⟨w, hwlen, hw⟩
    refine ⟨w, ?_⟩
    have hhn : (by omega : 3 ≤ n) = hn3 := Subsingleton.elim _ _
    simpa [hhn] using hw
