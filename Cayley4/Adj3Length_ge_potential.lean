import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Length
import Cayley4.Adj3Word
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.ceilHalf
import Cayley4.leftInvCount
import Cayley4.potential
import Cayley4.potential_eval_le_length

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

theorem Adj3Length_ge_potential (n : ℕ) (hn : 3 ≤ n) (g : Equiv.Perm (Fin n))
  (hg : ∃ w : Adj3Word n, Adj3Eval n hn w = g) :
  potential n g ≤ Adj3Length n hn g := by
    classical
    let S : Set ℕ := {k : ℕ | ∃ w : Adj3Word n, w.length = k ∧ Adj3Eval n hn w = g}
    have hSne : S.Nonempty := by
      rcases hg with ⟨w, hw⟩
      refine ⟨w.length, ?_⟩
      exact ⟨w, rfl, hw⟩
    have hLower : ∀ k ∈ S, potential n g ≤ k := by
      intro k hk
      rcases hk with ⟨w, hwlen, hweval⟩
      have hpot' : potential n (Adj3Eval n hn w) ≤ w.length := potential_eval_le_length n hn w
      have : potential n g ≤ w.length := by
        simpa [hweval] using hpot'
      simpa [hwlen] using this
    have : potential n g ≤ sInf S := by
      exact le_csInf hSne hLower
    simpa [Adj3Length, S] using this
