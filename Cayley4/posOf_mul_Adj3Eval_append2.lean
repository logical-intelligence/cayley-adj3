import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_append
import Cayley4.Adj3Word
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.mul_Adj3Eval_append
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

theorem posOf_mul_Adj3Eval_append2 (n : ℕ) (hn3 : 3 ≤ n) (ρ : Equiv.Perm (Fin n)) (w1 w2 : Adj3Word n) (x : Fin n) :
  posOf n (ρ * Adj3Eval n hn3 (w1 ++ w2)) x =
    (Adj3Eval n hn3 w2).symm (posOf n (ρ * Adj3Eval n hn3 w1) x) := by
    -- rewrite the product using the append rule
    rw [show ρ * Adj3Eval n hn3 (w1 ++ w2) = (ρ * Adj3Eval n hn3 w1) * Adj3Eval n hn3 w2 from by
      simpa using (mul_Adj3Eval_append n hn3 ρ w1 w2)]
    -- now apply the multiplication rule for `posOf`
    simpa using
      (posOf_mul n (ρ * Adj3Eval n hn3 w1) (Adj3Eval n hn3 w2) x)
