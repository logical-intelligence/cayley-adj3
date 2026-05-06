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

theorem tail2State_mul_adjSwap0_of_bad (n : ℕ) (hn3 : 3 ≤ n) (τ : Equiv.Perm (Fin n))
  (hbad : tail2State n (by omega) τ = ((⟨1, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n))) :
  tail2State n (by omega) (τ * adjSwap n (by omega) (⟨0, by omega⟩ : Fin (n - 1))) =
    ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)) := by
    classical
    have hfst : posOf n τ (⟨n - 2, by omega⟩ : Fin n) = (⟨1, by omega⟩ : Fin n) := by
      simpa [tail2State] using congrArg Prod.fst hbad
    have hsnd : posOf n τ (⟨n - 1, by omega⟩ : Fin n) = (⟨0, by omega⟩ : Fin n) := by
      simpa [tail2State] using congrArg Prod.snd hbad
    ext <;>
      simp [tail2State, posOf_mul, adjSwap, hfst, hsnd]
