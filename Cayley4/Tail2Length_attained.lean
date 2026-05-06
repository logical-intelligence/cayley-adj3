import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.Tail2Eval
import Cayley4.Tail2Length
import Cayley4.Tail2Target3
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

theorem Tail2Length_attained (n : ℕ) (hn3 : 3 ≤ n) (a b : Fin n)
  (h : ∃ w : Adj3Word n, Tail2Eval n hn3 w a b = Tail2Target3 n hn3) :
  ∃ w : Adj3Word n,
    w.length = Tail2Length n hn3 a b ∧
      Tail2Eval n hn3 w a b = Tail2Target3 n hn3 := by
    classical
    let S : Set ℕ :=
      {k : ℕ |
        ∃ w : Adj3Word n,
          w.length = k ∧ Tail2Eval n hn3 w a b = Tail2Target3 n hn3}
    have hS : S.Nonempty := by
      rcases h with ⟨w, hw⟩
      refine ⟨w.length, ?_⟩
      exact ⟨w, rfl, hw⟩
    have hs : sInf S ∈ S := by
      simpa using Nat.sInf_mem hS
    rcases hs with ⟨w, hwlen, hweq⟩
    refine ⟨w, ?_, hweq⟩
    simpa [Tail2Length, S] using hwlen
