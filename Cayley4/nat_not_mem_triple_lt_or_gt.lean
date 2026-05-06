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

theorem nat_not_mem_triple_lt_or_gt (x i : ℕ) (hx0 : x ≠ i) (hx1 : x ≠ i + 1) (hx2 : x ≠ i + 2) : x < i ∨ i + 2 < x := by
    by_cases hxi : x < i
    · exact Or.inl hxi
    · have hle0 : i ≤ x := le_of_not_gt hxi
      have hne0 : i ≠ x := by
        intro h
        exact hx0 h.symm
      have hlt0 : i < x := Nat.lt_of_le_of_ne hle0 hne0
      have hle1 : i + 1 ≤ x := by
        simpa [Nat.succ_eq_add_one] using (Nat.succ_le_iff.2 hlt0)
      have hne1 : i + 1 ≠ x := by
        intro h
        exact hx1 h.symm
      have hlt1 : i + 1 < x := Nat.lt_of_le_of_ne hle1 hne1
      have hle2 : i + 2 ≤ x := by
        simpa [Nat.succ_eq_add_one, Nat.add_assoc] using (Nat.succ_le_iff.2 hlt1)
      have hne2 : i + 2 ≠ x := by
        intro h
        exact hx2 h.symm
      have hlt2 : i + 2 < x := Nat.lt_of_le_of_ne hle2 hne2
      exact Or.inr hlt2
