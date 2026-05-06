import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.Tail2Eval
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.posOf
import Cayley4.posOf_mul
import Cayley4.tail2State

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

theorem tail2State_mul_Adj3Eval (n : ℕ) (hn2 : 2 ≤ n) (hn3 : 3 ≤ n) (π : Equiv.Perm (Fin n)) (w : Adj3Word n) :
  tail2State n hn2 (π * Adj3Eval n hn3 w) =
    Tail2Eval n hn3 w (tail2State n hn2 π).1 (tail2State n hn2 π).2 := by
    classical
    refine Prod.ext ?_ ?_
    ·
      -- first component
      simpa [tail2State, Tail2Eval] using
        (posOf_mul n π (Adj3Eval n hn3 w) (⟨n - 2, by omega⟩ : Fin n))
    ·
      -- second component
      simpa [tail2State, Tail2Eval] using
        (posOf_mul n π (Adj3Eval n hn3 w) (⟨n - 1, by omega⟩ : Fin n))
