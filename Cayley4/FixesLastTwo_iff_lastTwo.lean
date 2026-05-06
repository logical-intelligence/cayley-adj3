import Mathlib
import Cayley4.FixesLastTwo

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

theorem FixesLastTwo_iff_lastTwo (n : ℕ) (hn2 : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
  FixesLastTwo n π ↔
    π (⟨n - 2, by omega⟩ : Fin n) = (⟨n - 2, by omega⟩ : Fin n) ∧
    π (⟨n - 1, by omega⟩ : Fin n) = (⟨n - 1, by omega⟩ : Fin n) := by
    constructor
    · intro hFix
      unfold FixesLastTwo at hFix
      constructor
      ·
        have hle : n - 2 ≤ (⟨n - 2, by omega⟩ : Fin n).1 := by
          simp
        simpa using hFix (⟨n - 2, by omega⟩ : Fin n) hle
      ·
        have hle : n - 2 ≤ (⟨n - 1, by omega⟩ : Fin n).1 := by
          -- this is just `n - 2 ≤ n - 1`
          simpa using (tsub_le_tsub_left (a := (1 : ℕ)) (b := 2) (c := n) (by decide))
        simpa using hFix (⟨n - 1, by omega⟩ : Fin n) hle
    · rintro ⟨hNm2, hNm1⟩
      unfold FixesLastTwo
      intro j hj
      have hjlt : (j.1 : ℕ) < n := j.isLt
      have hcases : j.1 = n - 2 ∨ j.1 = n - 1 := by
        omega
      cases hcases with
      | inl hEq =>
          have hjfin : j = (⟨n - 2, by omega⟩ : Fin n) := by
            ext
            exact hEq
          simpa [hjfin] using hNm2
      | inr hEq =>
          have hjfin : j = (⟨n - 1, by omega⟩ : Fin n) := by
            ext
            exact hEq
          simpa [hjfin] using hNm1
