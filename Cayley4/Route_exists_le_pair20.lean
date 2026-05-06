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
import Cayley4.tail2_dFormula_pair20_eq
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

theorem Route_exists_le_pair20 (n : ℕ) (hn5 : 5 ≤ n) (hOdd : n % 2 = 1) :
  ∃ w : Adj3Word n,
    Tail2Eval n (by omega) w (⟨2, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin n) = Tail2Target3 n (by omega) ∧
    w.length ≤ n - 2 := by
    classical
    have hab : (⟨2, by omega⟩ : Fin n) ≠ (⟨0, by omega⟩ : Fin n) := by
      intro h
      have : (2 : ℕ) = 0 := by
        simpa using congrArg Fin.val h
      omega
    rcases
        tail2_dFormula_exists_word_le_target n (by omega) (by omega) (⟨2, by omega⟩ : Fin n)
          (⟨0, by omega⟩ : Fin n) hab with
      ⟨w, hwlen, htarget⟩
    refine ⟨w, ?_, ?_⟩
    · exact htarget
    ·
      have hform :
          tail2_dFormula n (⟨2, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin n) = n - 2 :=
        tail2_dFormula_pair20_eq n hn5 hOdd
      simpa [hform] using hwlen
  
