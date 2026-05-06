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

theorem bothBig_at_n3_n2_implies_last_not_big (n : ℕ) (hn6 : 6 ≤ n) (σ : Equiv.Perm (Fin n))
  (hbig3 :
    σ (⟨n - 3, by omega⟩ : Fin n) = (⟨n - 2, by omega⟩ : Fin n) ∨
    σ (⟨n - 3, by omega⟩ : Fin n) = (⟨n - 1, by omega⟩ : Fin n))
  (hbig2 :
    σ (⟨n - 2, by omega⟩ : Fin n) = (⟨n - 2, by omega⟩ : Fin n) ∨
    σ (⟨n - 2, by omega⟩ : Fin n) = (⟨n - 1, by omega⟩ : Fin n)) :
  σ (⟨n - 1, by omega⟩ : Fin n) ≠ (⟨n - 2, by omega⟩ : Fin n) ∧
  σ (⟨n - 1, by omega⟩ : Fin n) ≠ (⟨n - 1, by omega⟩ : Fin n) := by
    classical
    let i3 : Fin n := ⟨n - 3, by omega⟩
    let i2 : Fin n := ⟨n - 2, by omega⟩
    let il : Fin n := ⟨n - 1, by omega⟩
    have hbig3' : σ i3 = i2 ∨ σ i3 = il := by
      simpa [i3, i2, il] using hbig3
    have hbig2' : σ i2 = i2 ∨ σ i2 = il := by
      simpa [i2, il] using hbig2
    have hi3_ne_i2 : i3 ≠ i2 := by
      intro h
      have : (n - 3) = (n - 2) := by
        simpa [i3, i2] using congrArg Fin.val h
      omega
    have hi3_ne_il : i3 ≠ il := by
      intro h
      have : (n - 3) = (n - 1) := by
        simpa [i3, il] using congrArg Fin.val h
      omega
    have hi2_ne_il : i2 ≠ il := by
      intro h
      have : (n - 2) = (n - 1) := by
        simpa [i2, il] using congrArg Fin.val h
      omega
    have hinj : Function.Injective σ := σ.injective
    constructor
    · intro hσil
      cases hbig3' with
      | inl hi3 =>
          cases hbig2' with
          | inl hi2 =>
              have : i3 = i2 :=
                hinj (by
                  -- σ i3 = σ i2
                  simpa [hi3, hi2])
              exact hi3_ne_i2 this
          | inr hi2 =>
              have : il = i3 :=
                hinj (by
                  -- σ il = σ i3
                  simpa [hσil, hi3])
              exact hi3_ne_il this.symm
      | inr hi3 =>
          cases hbig2' with
          | inl hi2 =>
              have : il = i2 :=
                hinj (by
                  -- σ il = σ i2
                  simpa [hσil, hi2])
              exact hi2_ne_il this.symm
          | inr hi2 =>
              have : i3 = i2 :=
                hinj (by
                  -- σ i3 = σ i2
                  simpa [hi3, hi2])
              exact hi3_ne_i2 this
    · intro hσil
      cases hbig3' with
      | inl hi3 =>
          cases hbig2' with
          | inl hi2 =>
              have : i3 = i2 :=
                hinj (by
                  simpa [hi3, hi2])
              exact hi3_ne_i2 this
          | inr hi2 =>
              have : il = i2 :=
                hinj (by
                  -- σ il = σ i2
                  simpa [hσil, hi2])
              exact hi2_ne_il this.symm
      | inr hi3 =>
          cases hbig2' with
          | inl hi2 =>
              have : il = i3 :=
                hinj (by
                  -- σ il = σ i3
                  simpa [hσil, hi3])
              exact hi3_ne_il this.symm
          | inr hi2 =>
              have : i3 = i2 :=
                hinj (by
                  simpa [hi3, hi2])
              exact hi3_ne_i2 this
