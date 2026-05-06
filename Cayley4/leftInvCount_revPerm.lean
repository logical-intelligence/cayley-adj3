import Mathlib
import Cayley4.leftInvCount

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

theorem leftInvCount_revPerm (n : ℕ) (j : Fin n) : leftInvCount n (Fin.revPerm : Equiv.Perm (Fin n)) j = j.1 := by
    classical
    unfold leftInvCount
    -- simplify the predicate using strict antitonicity of `Fin.revPerm`
    have hrev : StrictAnti (fun i : Fin n => (Fin.revPerm : Equiv.Perm (Fin n)) i) := by
      simpa using (Fin.rev_strictAnti (n := n))
    have hfilter : (Finset.univ.filter (fun i : Fin n => i < j ∧ (Fin.revPerm : Equiv.Perm (Fin n)) i > (Fin.revPerm : Equiv.Perm (Fin n)) j))
        = Finset.univ.filter (fun i : Fin n => i < j) := by
      ext i
      constructor
      · intro hi
        have : i < j := by
          simpa using (Finset.mem_filter.1 hi).2.1
        exact Finset.mem_filter.2 ⟨Finset.mem_univ i, this⟩
      · intro hi
        have hij : i < j := (Finset.mem_filter.1 hi).2
        have hgt : (Fin.revPerm : Equiv.Perm (Fin n)) i > (Fin.revPerm : Equiv.Perm (Fin n)) j := hrev hij
        exact Finset.mem_filter.2 ⟨Finset.mem_univ i, ⟨hij, hgt⟩⟩
    -- convert to `Iio j` and count
    have huniv : Finset.univ.filter (fun i : Fin n => i < j) = Finset.Iio j := by
      ext i
      simp [Finset.mem_Iio]
    -- finish
    simp [hfilter, huniv, Fin.card_Iio]
