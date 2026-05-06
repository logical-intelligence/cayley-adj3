import Mathlib
import Cayley4.flatMapPairsActionVal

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

theorem flatMapPairsActionVal_zero (start t : ℕ) : flatMapPairsActionVal start 0 t = t := by
    by_cases h1 : t = start
    · simp [flatMapPairsActionVal, h1]
    · by_cases h2 : t = start - 1
      · simp [flatMapPairsActionVal, h1, h2]
        intro hs
        simpa using hs.symm
      · have ht : ¬ (start - 1 ≤ t ∧ t < start - 1) := by
          intro h
          exact (not_lt_of_ge h.1) h.2
        simp [flatMapPairsActionVal, h1, h2, ht]
