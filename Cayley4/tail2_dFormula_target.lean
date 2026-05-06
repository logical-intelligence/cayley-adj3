import Mathlib
import Cayley4.tail2_dFormula
import Cayley4.tail2_s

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

theorem tail2_dFormula_target (n : ℕ) (hn3 : 3 ≤ n) :
  tail2_dFormula n (⟨n - 2, by omega⟩ : Fin n) (⟨n - 1, by omega⟩ : Fin n) = 0 := by
    classical
    -- abbreviate the two `Fin n` points
    set a : Fin n := (⟨n - 2, by omega⟩ : Fin n)
    set b : Fin n := (⟨n - 1, by omega⟩ : Fin n)
    have hlt : ¬ (a.1 > b.1) := by
      -- `n-2` is not greater than `n-1`
      simp [a, b]
      omega
    have hsub : n - 1 - (n - 2) = 1 := by
      omega
    have hs : tail2_s n a b = 0 := by
      -- compute `tail2_s` at the target points
      simp [tail2_s, a, b, hlt, hsub]
    -- now evaluate `tail2_dFormula`
    simp [tail2_dFormula, hs, a, b]
  
