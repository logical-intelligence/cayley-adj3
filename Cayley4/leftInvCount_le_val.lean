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

theorem leftInvCount_le_val (n : ℕ) (π : Equiv.Perm (Fin n)) (j : Fin n) : leftInvCount n π j ≤ j.1 := by
    classical
    unfold leftInvCount
    have hsub :
        Finset.univ.filter (fun i : Fin n => i < j ∧ π i > π j) ⊆ Finset.Iio j := by
      intro i hi
      have hij : i < j := (Finset.mem_filter.mp hi).2.1
      simpa [Finset.mem_Iio] using hij
    have hcard :
        (Finset.univ.filter (fun i : Fin n => i < j ∧ π i > π j)).card ≤ (Finset.Iio j).card :=
      Finset.card_le_card hsub
    have hIio : (Finset.Iio j).card = j.1 := by
      simpa using (Fin.card_Iio (b := j))
    exact hcard.trans (le_of_eq hIio)
  
