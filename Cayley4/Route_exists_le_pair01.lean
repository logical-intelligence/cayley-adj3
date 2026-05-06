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
import Cayley4.tail2_dFormula_pair01_eq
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

theorem Route_exists_le_pair01 (n : ℕ) (hn5 : 5 ≤ n) (hEven : n % 2 = 0) :
  ∃ w : Adj3Word n,
    Tail2Eval n (by omega) w (⟨0, by omega⟩ : Fin n) (⟨1, by omega⟩ : Fin n) = Tail2Target3 n (by omega) ∧
    w.length ≤ n - 2 := by
    classical
    have hn3 : 3 ≤ n := by omega
    have hn4 : 4 ≤ n := by omega
    let a : Fin n := (⟨0, by omega⟩ : Fin n)
    let b : Fin n := (⟨1, by omega⟩ : Fin n)
    have hab : a ≠ b := by
      intro h
      have : (0 : ℕ) = 1 := by
        simpa [a, b] using congrArg Fin.val h
      omega
    rcases tail2_dFormula_exists_word_le_target n hn4 hn3 a b hab with ⟨w, hwlen, hwtarget⟩
    refine ⟨w, ?_, ?_⟩
    · have hhn : hn3 = (by omega : 3 ≤ n) := by
        apply Subsingleton.elim
      simpa [a, b, hhn] using hwtarget
    · have hdf : tail2_dFormula n a b = n - 2 := by
        simpa [a, b] using (tail2_dFormula_pair01_eq n hn5 hEven)
      simpa [hdf] using hwlen
