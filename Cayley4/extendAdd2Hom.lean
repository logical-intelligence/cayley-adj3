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

noncomputable def extendAdd2Hom (n : ℕ) : Equiv.Perm (Fin (n - 2)) →* Equiv.Perm (Fin n) := by
  classical
  by_cases hn2 : 2 ≤ n
  ·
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
        -- (i+2)-2 = i
        simpa [Nat.add_comm] using (Nat.add_sub_cancel_left 2 i.1)
      · intro j
        apply Subtype.ext
        apply Fin.ext
        exact Nat.sub_add_cancel j.2

    exact (Equiv.Perm.ofSubtype : Equiv.Perm { j : Fin n // 2 ≤ (j : ℕ) } →* Equiv.Perm (Fin n)).comp
      (f.permCongrHom.toMonoidHom)
  ·
    exact 1
