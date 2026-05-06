import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Length
import Cayley4.Adj3Length_attained
import Cayley4.Adj3Length_le_of_word
import Cayley4.Adj3Word
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.extendSub2Hom
import Cayley4.extendSub2Hom_Adj3Eval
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

theorem Adj3Length_extendSub2Hom_le (n : ℕ) (hn : 3 ≤ n) (hn' : 3 ≤ (n - 2)) (σ : Equiv.Perm (Fin (n - 2)))
  (hσ : ∃ w : Adj3Word (n - 2), Adj3Eval (n - 2) hn' w = σ) :
  Adj3Length n hn (extendSub2Hom n σ) ≤ Adj3Length (n - 2) hn' σ := by
    classical
    obtain ⟨wmin, hwlen, hweval⟩ :=
      Adj3Length_attained (n := n - 2) (hn := hn') (g := σ) hσ
    let wbig : Adj3Word n := liftWordSub2 n wmin
    have hbig_eval : Adj3Eval n hn wbig = extendSub2Hom n σ := by
      have h :=
        extendSub2Hom_Adj3Eval (n := n) (hn := hn) (hn' := hn') (w := wmin)
      have h' : extendSub2Hom n σ = Adj3Eval n hn (liftWordSub2 n wmin) := by
        simpa [hweval] using h
      simpa [wbig] using h'.symm
    have hbound : Adj3Length n hn (extendSub2Hom n σ) ≤ wbig.length :=
      Adj3Length_le_of_word n hn (extendSub2Hom n σ) wbig hbig_eval
    have hbound' : Adj3Length n hn (extendSub2Hom n σ) ≤ wmin.length := by
      simpa [wbig, liftWordSub2] using hbound
    simpa [hwlen] using hbound'
