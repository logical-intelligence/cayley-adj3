import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Length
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

theorem Adj3Length_attained (n : ℕ) (hn : 3 ≤ n) (g : Equiv.Perm (Fin n))
  (hg : ∃ w : Adj3Word n, Adj3Eval n hn w = g) :
  ∃ w : Adj3Word n, w.length = Adj3Length n hn g ∧ Adj3Eval n hn w = g := by
    classical
    -- Let S be the set of attainable lengths of words evaluating to g.
    have hS : ({k : ℕ | ∃ w : Adj3Word n, w.length = k ∧ Adj3Eval n hn w = g} : Set ℕ).Nonempty := by
      rcases hg with ⟨w, hw⟩
      refine ⟨w.length, ?_⟩
      exact ⟨w, rfl, hw⟩
    -- The infimum of a nonempty set of naturals is attained.
    have hsInf : sInf ({k : ℕ | ∃ w : Adj3Word n, w.length = k ∧ Adj3Eval n hn w = g} : Set ℕ)
        ∈ ({k : ℕ | ∃ w : Adj3Word n, w.length = k ∧ Adj3Eval n hn w = g} : Set ℕ) :=
      Nat.sInf_mem hS
    rcases hsInf with ⟨w, hwlen, hweval⟩
    refine ⟨w, ?_, hweval⟩
    simpa [Adj3Length] using hwlen
