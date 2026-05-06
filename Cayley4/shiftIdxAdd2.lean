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

def shiftIdxAdd2 (n : ℕ) : Fin ((n - 2) - 2) → Fin (n - 2) := by
  classical
  by_cases hn4 : 4 ≤ n
  · intro i
    refine ⟨i.1 + 2, ?_⟩
    have hn2' : 2 ≤ n - 2 := by omega
    have h : i.1 + 2 < ((n - 2) - 2) + 2 := Nat.add_lt_add_right i.isLt 2
    simpa [Nat.sub_add_cancel hn2'] using h
  · intro i
    have h0 : (n - 2) - 2 = 0 := by omega
    have : False := by
      have hi0 : i.1 < 0 := by simpa [h0] using i.isLt
      exact (Nat.not_lt_zero _ hi0)
    exact False.elim this
