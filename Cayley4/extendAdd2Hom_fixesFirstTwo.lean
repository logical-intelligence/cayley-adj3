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

theorem extendAdd2Hom_fixesFirstTwo (n : ℕ) (σ : Equiv.Perm (Fin (n - 2))) : FixesFirstTwo n (extendAdd2Hom n σ) := by
    classical
    unfold FixesFirstTwo
    intro j hj
    by_cases hn2 : 2 ≤ n
    ·
      have hjnot : ¬ 2 ≤ (j : ℕ) := Nat.not_le_of_gt hj
      -- outside the subtype {j // 2 ≤ j}, `Equiv.Perm.ofSubtype` is the identity
      simp [extendAdd2Hom, hn2, hjnot, Equiv.Perm.ofSubtype_apply_of_not_mem]
    ·
      -- `extendAdd2Hom n` is the constant-one hom, so its value is the identity permutation
      simp [extendAdd2Hom, hn2]
  
