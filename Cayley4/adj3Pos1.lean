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

def adj3Pos1 (n : ℕ) (hn : 3 ≤ n) (i : Fin (n - 2)) : Fin n := by
  refine ⟨i.1 + 1, ?_⟩
  have h2 : i.1 + 2 < n := by
    have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 3) hn
    have h : i.1 + 2 < (n - 2) + 2 := Nat.add_lt_add_right i.isLt 2
    simpa [Nat.sub_add_cancel hn2] using h
  exact lt_trans (Nat.lt_succ_self (i.1 + 1)) h2
