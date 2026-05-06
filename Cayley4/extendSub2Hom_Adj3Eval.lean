import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.extendSub2Hom
import Cayley4.extendSub2Hom_adj3Perm
import Cayley4.liftIdxSub2
import Cayley4.liftWordSub2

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

theorem extendSub2Hom_Adj3Eval (n : ℕ) (hn : 3 ≤ n) (hn' : 3 ≤ (n - 2)) (w : Adj3Word (n - 2)) :
  extendSub2Hom n (Adj3Eval (n - 2) hn' w) = Adj3Eval n hn (liftWordSub2 n w) := by
    classical
    -- We prove a more general statement about `foldl` with an arbitrary accumulator.
    have hfold :
        ∀ (w : Adj3Word (n - 2)) (g : Equiv.Perm (Fin (n - 2))),
          extendSub2Hom n
              (w.foldl (fun g i => g * adj3Perm (n - 2) hn' i) g)
            = (liftWordSub2 n w).foldl (fun g i => g * adj3Perm n hn i)
                (extendSub2Hom n g) := by
      intro w
      induction w with
      | nil =>
          intro g
          simp [liftWordSub2]
      | cons i w ih =>
          intro g
          -- unfold one step of `foldl` on both sides, and use the compatibility axiom for `adj3Perm`.
          simp [liftWordSub2, List.foldl, ih, MonoidHom.map_mul, mul_assoc,
            extendSub2Hom_adj3Perm n hn hn' i]
    -- Apply the generalized lemma to the accumulator `1`.
    simpa [Adj3Eval] using (hfold w 1)
  
