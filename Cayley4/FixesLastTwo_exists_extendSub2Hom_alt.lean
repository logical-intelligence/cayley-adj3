import Mathlib
import Cayley4.FixesLastTwo
import Cayley4.FixesLastTwo_exists_extendSub2Hom
import Cayley4.extendSub2Hom
import Cayley4.sign_extendSub2Hom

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

theorem FixesLastTwo_exists_extendSub2Hom_alt (n : ℕ) (hn : 3 ≤ n) (π : alternatingGroup (Fin n)) (hπ : FixesLastTwo n (π : Equiv.Perm (Fin n))) :
  ∃ σ : alternatingGroup (Fin (n - 2)), extendSub2Hom n (σ : Equiv.Perm (Fin (n - 2))) = (π : Equiv.Perm (Fin n)) := by
    classical
    rcases FixesLastTwo_exists_extendSub2Hom n (π : Equiv.Perm (Fin n)) hπ with ⟨σ, hσ⟩
    have hπsign : Equiv.Perm.sign (π : Equiv.Perm (Fin n)) = 1 := by
      -- unpack membership in alternating group
      exact (Equiv.Perm.mem_alternatingGroup).1 π.property
    have hσsign : Equiv.Perm.sign σ = 1 := by
      calc
        Equiv.Perm.sign σ = Equiv.Perm.sign (extendSub2Hom n σ) := by
          simpa using (sign_extendSub2Hom n σ).symm
        _ = Equiv.Perm.sign (π : Equiv.Perm (Fin n)) := by
          simpa [hσ]
        _ = 1 := hπsign
    refine ⟨⟨σ, ?_⟩, ?_⟩
    · exact (Equiv.Perm.mem_alternatingGroup).2 hσsign
    · simpa using hσ
