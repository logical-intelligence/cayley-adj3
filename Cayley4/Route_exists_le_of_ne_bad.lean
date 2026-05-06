import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.Tail2Eval
import Cayley4.Tail2Length
import Cayley4.Tail2Length_attained
import Cayley4.Tail2Length_le_pred_of_ne_bad
import Cayley4.Tail2Reachable
import Cayley4.Tail2Target3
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

theorem Route_exists_le_of_ne_bad (n : ℕ) (hn4 : 4 ≤ n) (a b : Fin n) (hab : a ≠ b)
  (hne : (a, b) ≠ ((⟨1, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n))) :
  ∃ w : Adj3Word n,
    Tail2Eval n (by omega) w a b = Tail2Target3 n (by omega) ∧
    w.length ≤ n - 1 := by
    classical
    -- Existence of a route to the target
    have hreach : ∃ w : Adj3Word n, Tail2Eval n (by omega) w a b = Tail2Target3 n (by omega) := by
      simpa using (Tail2Reachable n hn4 a b hab)
    -- Choose a route attaining the minimal length
    rcases Tail2Length_attained n (by omega) a b hreach with ⟨w, hwlen, hweval⟩
    have hlen : Tail2Length n (by omega) a b ≤ n - 1 :=
      Tail2Length_le_pred_of_ne_bad n hn4 a b hab hne
    have hwle : w.length ≤ n - 1 := by
      simpa [hwlen] using hlen
    refine ⟨w, ?_, hwle⟩
    exact hweval
