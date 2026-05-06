import Mathlib
import Cayley4.FixesLastTwo
import Cayley4.FixesLastTwo_iff_lastTwo
import Cayley4.Tail2Target3
import Cayley4.posOf
import Cayley4.posOf_eq_iff
import Cayley4.tail2State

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

theorem FixesLastTwo_of_tail2State_eq_target (n : ℕ) (hn3 : 3 ≤ n) (π : Equiv.Perm (Fin n))
  (h : tail2State n (by omega) π = Tail2Target3 n hn3) : FixesLastTwo n π := by
    classical
    have hfst : posOf n π (⟨n - 2, by omega⟩ : Fin n) = (⟨n - 2, by omega⟩ : Fin n) := by
      have := congrArg Prod.fst h
      simpa [tail2State, Tail2Target3] using this
    have hsnd : posOf n π (⟨n - 1, by omega⟩ : Fin n) = (⟨n - 1, by omega⟩ : Fin n) := by
      have := congrArg Prod.snd h
      simpa [tail2State, Tail2Target3] using this
    have hfix2 : π (⟨n - 2, by omega⟩ : Fin n) = (⟨n - 2, by omega⟩ : Fin n) := by
      have : (⟨n - 2, by omega⟩ : Fin n) = π (⟨n - 2, by omega⟩ : Fin n) :=
        (posOf_eq_iff n π (⟨n - 2, by omega⟩ : Fin n) (⟨n - 2, by omega⟩ : Fin n)).1 hfst
      simpa using this.symm
    have hfix1 : π (⟨n - 1, by omega⟩ : Fin n) = (⟨n - 1, by omega⟩ : Fin n) := by
      have : (⟨n - 1, by omega⟩ : Fin n) = π (⟨n - 1, by omega⟩ : Fin n) :=
        (posOf_eq_iff n π (⟨n - 1, by omega⟩ : Fin n) (⟨n - 1, by omega⟩ : Fin n)).1 hsnd
      simpa using this.symm
    refine (FixesLastTwo_iff_lastTwo n (by omega) π).2 ?_
    exact ⟨hfix2, hfix1⟩
