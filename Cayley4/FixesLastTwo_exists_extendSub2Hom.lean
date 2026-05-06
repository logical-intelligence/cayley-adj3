import Mathlib
import Cayley4.FixesLastTwo
import Cayley4.extendSub2Hom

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

theorem FixesLastTwo_exists_extendSub2Hom (n : ℕ) (π : Equiv.Perm (Fin n)) (hπ : FixesLastTwo n π) :
  ∃ σ : Equiv.Perm (Fin (n - 2)), extendSub2Hom n σ = π := by
    classical
    let p : Fin n → Prop := fun j => (j : ℕ) < n - 2
    have hfix : ∀ j : Fin n, ¬ p j → π j = j := by
      intro j hj
      apply hπ j
      exact (Nat.not_lt).1 hj
    have hp1 : ∀ x : Fin n, p (π x) ↔ p x := by
      intro x
      constructor
      · intro hx
        by_contra hpx
        have hxfix : π x = x := hfix x hpx
        exact hpx (by simpa [p, hxfix] using hx)
      · intro hx
        by_contra hpx
        have hfix' : π (π x) = π x := hfix (π x) hpx
        have hxfix : π x = x := by
          have := congrArg π.symm hfix'
          simpa using this
        exact hpx (by simpa [p, hxfix] using hx)
    have hp2 : ∀ x : Fin n, π x ≠ x → p x := by
      intro x hx
      by_contra hpx
      exact hx (hfix x hpx)
    let f : Fin (n - 2) ≃ { j : Fin n // (j : ℕ) < n - 2 } :=
      Fin.castLEquiv (Nat.sub_le n 2)
    let σsub : Equiv.Perm { j : Fin n // (j : ℕ) < n - 2 } :=
      π.subtypePerm (p := p) hp1
    refine ⟨f.permCongrHom.symm σsub, ?_⟩
    have h_ofSubtype : Equiv.Perm.ofSubtype σsub = π := by
      simpa [σsub] using
        (Equiv.Perm.ofSubtype_subtypePerm (f := π) (p := p) hp1 hp2)
    have hcongr : f.permCongr (f.symm.permCongr σsub) = σsub := by
      simpa [Equiv.permCongr_symm] using (f.permCongr.apply_symm_apply σsub)
    simp [extendSub2Hom, f, σsub, h_ofSubtype, hcongr]
