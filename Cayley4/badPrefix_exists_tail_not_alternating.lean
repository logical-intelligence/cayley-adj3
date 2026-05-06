import Mathlib
import Cayley4.FixesFirstTwo
import Cayley4.FixesFirstTwo_exists_extendAdd2Hom
import Cayley4.badBase
import Cayley4.badBase_apply_one
import Cayley4.badBase_apply_zero
import Cayley4.badBase_sign
import Cayley4.extendAdd2Hom
import Cayley4.posOf
import Cayley4.posOf_eq_iff
import Cayley4.sign_extendAdd2Hom
import Cayley4.tail2State
import Cayley4.tail2State_eq_bad_iff_prefix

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

theorem badPrefix_exists_tail_not_alternating (n : ℕ) (hn5 : 5 ≤ n) (π : alternatingGroup (Fin n))
  (hbad : tail2State n (by omega) (π : Equiv.Perm (Fin n)) =
    ((⟨1, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n))) :
  ∃ τ : Equiv.Perm (Fin (n - 2)),
    τ ∉ alternatingGroup (Fin (n - 2)) ∧
    (π : Equiv.Perm (Fin n)) = badBase n (by omega) * extendAdd2Hom n τ := by
    classical
    have hn2 : 2 ≤ n := by omega
  
    have hprefix :=
        (tail2State_eq_bad_iff_prefix n hn2 (π : Equiv.Perm (Fin n))).1 (by
          -- `hn2` is unused in the definition of `tail2State`, so `simpa` works
          simpa using hbad)
  
    -- constants in `Fin n`
    let f0 : Fin n := ⟨0, by omega⟩
    let f1 : Fin n := ⟨1, by omega⟩
    let flast : Fin n := ⟨n - 1, by omega⟩
    let fpen : Fin n := ⟨n - 2, by omega⟩
  
    have hπ0 : (π : Equiv.Perm (Fin n)) f0 = flast := by
      simpa [f0, flast] using hprefix.1
    have hπ1 : (π : Equiv.Perm (Fin n)) f1 = fpen := by
      simpa [f1, fpen] using hprefix.2
  
    set b : Equiv.Perm (Fin n) := badBase n hn2 with hb
    set π0 : Equiv.Perm (Fin n) := b.symm * (π : Equiv.Perm (Fin n)) with hπ0def
  
    have hb0 : b f0 = flast := by
      simpa [hb, f0, flast] using badBase_apply_zero n hn2
    have hb1 : b f1 = fpen := by
      simpa [hb, f1, fpen] using badBase_apply_one n hn2
    have hb0' : b.symm flast = f0 := by
      have := congrArg b.symm hb0
      simpa using this.symm
    have hb1' : b.symm fpen = f1 := by
      have := congrArg b.symm hb1
      simpa using this.symm
  
    have hfix : FixesFirstTwo n π0 := by
      intro j hj
      have hj01 : j.1 = 0 ∨ j.1 = 1 := by omega
      cases hj01 with
      | inl hj0 =>
          have hj' : j = f0 := by
            apply Fin.ext
            simpa [f0, hj0]
          have : π0 f0 = f0 := by
            simp [hπ0def, π0, hπ0, hb0']
          simpa [hj'] using this
      | inr hj1 =>
          have hj' : j = f1 := by
            apply Fin.ext
            simpa [f1, hj1]
          have : π0 f1 = f1 := by
            simp [hπ0def, π0, hπ1, hb1']
          simpa [hj'] using this
  
    rcases FixesFirstTwo_exists_extendAdd2Hom n π0 hfix with ⟨τ, hτ⟩
  
    have hdecomp : (π : Equiv.Perm (Fin n)) = b * extendAdd2Hom n τ := by
      have hbmul : b * π0 = (π : Equiv.Perm (Fin n)) := by
        -- unfold π0 and cancel
        rw [hπ0def]
        rw [← mul_assoc]
        simp
      calc
        (π : Equiv.Perm (Fin n)) = b * π0 := by simpa using hbmul.symm
        _ = b * extendAdd2Hom n τ := by simpa [hτ]
  
    refine ⟨τ, ?_, ?_⟩
    · intro hτalt
      have hsigntau : Equiv.Perm.sign τ = 1 :=
        (Equiv.Perm.mem_alternatingGroup (f := τ)).1 hτalt
      have hsignπ : Equiv.Perm.sign (π : Equiv.Perm (Fin n)) = 1 :=
        (Equiv.Perm.mem_alternatingGroup (f := (π : Equiv.Perm (Fin n)))).1 π.property
      have hsignb : Equiv.Perm.sign b = -1 := by
        simpa [hb] using badBase_sign n hn2
  
      have hsignDecomp : Equiv.Perm.sign (b * extendAdd2Hom n τ) = 1 := by
        simpa [hdecomp] using hsignπ
  
      have hEq0 :
          Equiv.Perm.sign b * Equiv.Perm.sign (extendAdd2Hom n τ) = 1 := by
        have hmul := Equiv.Perm.sign_mul b (extendAdd2Hom n τ)
        -- hmul : sign (b * ext) = sign b * sign ext
        -- rewrite `sign (b * ext)` using `hsignDecomp`
        have : (1 : ℤˣ) = Equiv.Perm.sign b * Equiv.Perm.sign (extendAdd2Hom n τ) := by
          simpa [hsignDecomp] using hmul
        exact this.symm
  
      have hsignExt : Equiv.Perm.sign (extendAdd2Hom n τ) = Equiv.Perm.sign τ := by
        simpa using sign_extendAdd2Hom n τ
  
      have hminus1 : (-1 : ℤˣ) = 1 := by
        -- rewrite `hEq0` using sign information
        have : Equiv.Perm.sign b * Equiv.Perm.sign τ = 1 := by
          simpa [hsignExt] using hEq0
        simpa [hsignb, hsigntau] using this
  
      have hne : (-1 : ℤˣ) ≠ (1 : ℤˣ) := by decide
      exact hne hminus1
  
    · -- rewrite `b` to match the statement
      have hb' : b = badBase n (by omega) := by
        have hpr : hn2 = (by omega : 2 ≤ n) := by
          apply Subsingleton.elim
        simpa [hb, hpr]
      simpa [hb'] using hdecomp
