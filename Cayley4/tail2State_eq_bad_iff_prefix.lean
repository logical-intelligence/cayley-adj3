import Mathlib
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

theorem tail2State_eq_bad_iff_prefix (n : ℕ) (hn2 : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
  tail2State n hn2 π = ((⟨1, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n)) ↔
    π (⟨0, by omega⟩ : Fin n) = (⟨n - 1, by omega⟩ : Fin n) ∧
    π (⟨1, by omega⟩ : Fin n) = (⟨n - 2, by omega⟩ : Fin n) := by
    constructor
    · intro h
      have h' :
          (⟨n - 2, by omega⟩ : Fin n) = π (⟨1, by omega⟩ : Fin n) ∧
            (⟨n - 1, by omega⟩ : Fin n) = π (⟨0, by omega⟩ : Fin n) := by
        have h'' :
            posOf n π (⟨n - 2, by omega⟩ : Fin n) = (⟨1, by omega⟩ : Fin n) ∧
              posOf n π (⟨n - 1, by omega⟩ : Fin n) = (⟨0, by omega⟩ : Fin n) := by
          have h_unfold :
              (posOf n π (⟨n - 2, by omega⟩ : Fin n), posOf n π (⟨n - 1, by omega⟩ : Fin n)) =
                ((⟨1, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n)) := by
            simpa [tail2State] using h
          exact (Prod.mk_inj).1 h_unfold
        refine ⟨(posOf_eq_iff n π _ _).1 h''.1, (posOf_eq_iff n π _ _).1 h''.2⟩
      exact ⟨h'.2.symm, h'.1.symm⟩
    · rintro ⟨h0, h1⟩
      have h' :
          posOf n π (⟨n - 2, by omega⟩ : Fin n) = (⟨1, by omega⟩ : Fin n) ∧
            posOf n π (⟨n - 1, by omega⟩ : Fin n) = (⟨0, by omega⟩ : Fin n) := by
        constructor
        · apply (posOf_eq_iff n π _ _).2
          simpa using h1.symm
        · apply (posOf_eq_iff n π _ _).2
          simpa using h0.symm
      have hpair :
          (posOf n π (⟨n - 2, by omega⟩ : Fin n), posOf n π (⟨n - 1, by omega⟩ : Fin n)) =
            ((⟨1, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n)) := by
        exact (Prod.mk_inj).2 h'
      simpa [tail2State] using hpair
