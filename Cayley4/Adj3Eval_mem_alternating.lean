import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.adj3Perm
import Cayley4.adj3Perm_mem_alternating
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

theorem Adj3Eval_mem_alternating (n : ℕ) (hn : 3 ≤ n) (w : Adj3Word n) : Adj3Eval n hn w ∈ alternatingGroup (Fin n) := by
    classical
    -- Strengthen the statement: `foldl` preserves membership in the alternating group
    have hfold : ∀ (w : Adj3Word n) (σ : Equiv.Perm (Fin n)),
        σ ∈ alternatingGroup (Fin n) →
          w.foldl (fun g i => g * adj3Perm n hn i) σ ∈ alternatingGroup (Fin n) := by
      intro w
      induction w with
      | nil =>
          intro σ hσ
          simpa using hσ
      | cons i w ih =>
          intro σ hσ
          have hσ' : σ * adj3Perm n hn i ∈ alternatingGroup (Fin n) := by
            exact (alternatingGroup (Fin n)).mul_mem hσ (adj3Perm_mem_alternating n hn i)
          -- unfold `List.foldl` for the cons case
          simpa [List.foldl] using ih (σ * adj3Perm n hn i) hσ'
    -- apply the strengthened statement to the identity accumulator
    simpa [Adj3Eval] using hfold w 1 (alternatingGroup (Fin n)).one_mem
