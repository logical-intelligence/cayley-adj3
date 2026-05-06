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

theorem FixesLastTwo_mul_right_iff (n : ℕ) (π τ : Equiv.Perm (Fin n)) (hτ : FixesLastTwo n τ) :
  FixesLastTwo n (π * τ) ↔ FixesLastTwo n π := by
    classical
    unfold FixesLastTwo
    constructor
    · intro h j hj
      have ht : τ j = j := hτ j hj
      have h' : (π * τ) j = j := h j hj
      simpa [Equiv.Perm.mul_apply, ht] using h'
    · intro h j hj
      have ht : τ j = j := hτ j hj
      -- goal: (π * τ) j = j
      -- rewrite multiplication as composition and use ht
      simpa [Equiv.Perm.mul_apply, ht] using h j hj
  
