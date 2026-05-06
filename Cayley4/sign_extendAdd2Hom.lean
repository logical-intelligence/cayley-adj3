import Mathlib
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

theorem sign_extendAdd2Hom (n : ℕ) (σ : Equiv.Perm (Fin (n - 2))) :
  Equiv.Perm.sign (extendAdd2Hom n σ) = Equiv.Perm.sign σ := by
    classical
    by_cases hn2 : 2 ≤ n
    ·
      simp [extendAdd2Hom, hn2, Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr]
    ·
      have hn0 : n - 2 = 0 := by
        omega
      haveI : Subsingleton (Fin (n - 2)) := by
        simpa [hn0] using (subsingleton_fin_zero : Subsingleton (Fin 0))
      have hσ : σ = 1 := by
        exact Subsingleton.elim σ 1
      simp [extendAdd2Hom, hn2, hσ]
