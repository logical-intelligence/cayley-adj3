import Mathlib
import Cayley4.FixesFirstTwo
import Cayley4.extendAdd2Hom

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

theorem FixesFirstTwo_exists_extendAdd2Hom (n : ℕ) (π : Equiv.Perm (Fin n)) (hπ : FixesFirstTwo n π) :
  ∃ σ : Equiv.Perm (Fin (n - 2)), extendAdd2Hom n σ = π := by
    classical
    by_cases hn2 : 2 ≤ n
    ·
      have hp : ∀ x : Fin n, (2 ≤ (π x : ℕ)) ↔ (2 ≤ (x : ℕ)) := by
        intro x
        constructor
        · intro hpx
          by_contra hx
          have hxlt : (x : ℕ) < 2 := Nat.lt_of_not_ge hx
          have hfix : π x = x := hπ x hxlt
          have : (π x : ℕ) < 2 := by simpa [hfix] using hxlt
          exact (not_lt_of_ge hpx) this
        · intro hx
          by_contra hpx
          have hpxlt : (π x : ℕ) < 2 := Nat.lt_of_not_ge hpx
          have hxeq : π x = x := by
            have := congrArg π.symm (hπ (π x) hpxlt)
            simpa using this
          have : (x : ℕ) < 2 := by simpa [hxeq] using hpxlt
          exact (not_lt_of_ge hx) this
  
      have hmoved : ∀ x : Fin n, π x ≠ x → 2 ≤ (x : ℕ) := by
        intro x hx
        by_contra hx2
        have hxlt : (x : ℕ) < 2 := Nat.lt_of_not_ge hx2
        exact hx (hπ x hxlt)
  
      have hperm : ∀ {α β : Type} (e : α ≃ β) (p : Equiv.Perm β), e.permCongr (e.symm.permCongr p) = p := by
        intro α β e p
        ext y
        simp [Equiv.permCongr_apply]
  
      let f : Fin (n - 2) ≃ { j : Fin n // 2 ≤ (j : ℕ) } := by
        refine
          { toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }
        · intro i
          refine ⟨⟨i.1 + 2, ?_⟩, ?_⟩
          ·
            have h : i.1 + 2 < (n - 2) + 2 := Nat.add_lt_add_right i.isLt 2
            simpa [Nat.sub_add_cancel hn2] using h
          ·
            simpa [Nat.add_comm] using (Nat.le_add_left 2 i.1)
        · intro j
          refine ⟨j.1.1 - 2, ?_⟩
          have hjlt : j.1.1 < n := j.1.2
          have hjge : 2 ≤ j.1.1 := j.2
          have : j.1.1 - 2 < n - 2 := by omega
          exact this
        · intro i
          apply Fin.ext
          simpa [Nat.add_comm] using (Nat.add_sub_cancel_left 2 i.1)
        · intro j
          apply Subtype.ext
          apply Fin.ext
          exact Nat.sub_add_cancel j.2
  
      let σsub : Equiv.Perm { j : Fin n // 2 ≤ (j : ℕ) } := π.subtypePerm hp
      let σ : Equiv.Perm (Fin (n - 2)) := f.symm.permCongr σsub
  
      refine ⟨σ, ?_⟩
  
      have hrec : Equiv.Perm.ofSubtype (π.subtypePerm hp) = π :=
        Equiv.Perm.ofSubtype_subtypePerm hp hmoved
  
      -- unfold the definition of `extendAdd2Hom` and use `hperm` and `hrec`
      simpa [extendAdd2Hom, hn2, σ, σsub, f, MonoidHom.comp_apply, hperm, hrec]
  
    ·
      refine ⟨1, ?_⟩
      have hnlt2 : n < 2 := Nat.lt_of_not_ge hn2
      have hpi : π = 1 := by
        ext j
        have hjlt2 : (j : ℕ) < 2 := lt_trans j.isLt hnlt2
        simpa using congrArg Fin.val (hπ j hjlt2)
      simpa [extendAdd2Hom, hn2, hpi]
