import Mathlib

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

theorem twoBig_pair_or (n : ℕ) (hn2 : 2 ≤ n) (σ : Equiv.Perm (Fin n)) (x y : Fin n) (hxy : x ≠ y)
  (hx : σ x = (⟨n - 2, by omega⟩ : Fin n) ∨ σ x = (⟨n - 1, by omega⟩ : Fin n))
  (hy : σ y = (⟨n - 2, by omega⟩ : Fin n) ∨ σ y = (⟨n - 1, by omega⟩ : Fin n)) :
  (σ x = (⟨n - 2, by omega⟩ : Fin n) ∧ σ y = (⟨n - 1, by omega⟩ : Fin n)) ∨
  (σ x = (⟨n - 1, by omega⟩ : Fin n) ∧ σ y = (⟨n - 2, by omega⟩ : Fin n)) := by
    classical
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · have hσ : σ x = σ y := by
        apply Fin.ext
        simp [hx, hy]
      have hxy' : x = y := σ.injective hσ
      exact (hxy hxy').elim
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
    · have hσ : σ x = σ y := by
        apply Fin.ext
        simp [hx, hy]
      have hxy' : x = y := σ.injective hσ
      exact (hxy hxy').elim
  
