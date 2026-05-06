import Mathlib
import Cayley4.adjSwap
import Cayley4.posOf
import Cayley4.posOf_mul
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

theorem tail2State_mul_adjSwap1_of_bad (n : ℕ) (hn4 : 4 ≤ n) (τ : Equiv.Perm (Fin n))
  (hbad : tail2State n (by omega) τ = ((⟨1, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n))) :
  tail2State n (by omega) (τ * adjSwap n (by omega) (⟨1, by omega⟩ : Fin (n - 1))) =
    ((⟨2, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n)) := by
    classical
    have hpos_n2 : posOf n τ (⟨n - 2, by omega⟩ : Fin n) = (⟨1, by omega⟩ : Fin n) := by
      have := congrArg Prod.fst hbad
      simpa [tail2State] using this
    have hpos_n1 : posOf n τ (⟨n - 1, by omega⟩ : Fin n) = (⟨0, by omega⟩ : Fin n) := by
      have := congrArg Prod.snd hbad
      simpa [tail2State] using this
  
    have hσ1 :
        (adjSwap n (by omega) (⟨1, by omega⟩ : Fin (n - 1))).symm (⟨1, by omega⟩ : Fin n)
          = (⟨2, by omega⟩ : Fin n) := by
      classical
      simp [adjSwap, Equiv.symm_swap]
  
    have hσ0 :
        (adjSwap n (by omega) (⟨1, by omega⟩ : Fin (n - 1))).symm (⟨0, by omega⟩ : Fin n)
          = (⟨0, by omega⟩ : Fin n) := by
      classical
      simp [adjSwap, Equiv.symm_swap]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h
        have : (0 : ℕ) = 1 := by
          simpa using congrArg Fin.val h
        exact Nat.zero_ne_one this
      · intro h
        have : (0 : ℕ) = 2 := by
          simpa using congrArg Fin.val h
        exact (Nat.ne_of_lt (by decide : (0 : ℕ) < 2)) this
  
    ext <;> simp [tail2State, posOf_mul, hpos_n2, hpos_n1, hσ1, hσ0]
  
