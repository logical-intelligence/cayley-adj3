import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_append
import Cayley4.Adj3Length
import Cayley4.Adj3Length_attained
import Cayley4.Adj3Length_le_of_word
import Cayley4.Adj3Word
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

theorem Adj3Length_mul_le (n : ℕ) (hn : 3 ≤ n) (u : Adj3Word n) (g : Equiv.Perm (Fin n))
  (hg : ∃ w : Adj3Word n, Adj3Eval n hn w = g) :
  Adj3Length n hn (Adj3Eval n hn u * g) ≤ u.length + Adj3Length n hn g := by
    classical
    rcases Adj3Length_attained n hn g hg with ⟨w, hwlen, hweval⟩
    have hprod : Adj3Eval n hn (u ++ w) = Adj3Eval n hn u * g := by
      -- expand evaluation on append and rewrite
      simpa [Adj3Eval_append, hweval] using (Adj3Eval_append n hn u w)
    have hle : Adj3Length n hn (Adj3Eval n hn u * g) ≤ (u ++ w).length := by
      exact Adj3Length_le_of_word n hn (Adj3Eval n hn u * g) (u ++ w) hprod
    -- rewrite length of append and use hwlen
    have hlen : (u ++ w).length = u.length + Adj3Length n hn g := by
      simpa [List.length_append, hwlen]
    exact le_trans hle (by simpa [hlen])
