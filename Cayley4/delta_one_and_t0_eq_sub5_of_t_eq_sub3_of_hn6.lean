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

theorem delta_one_and_t0_eq_sub5_of_t_eq_sub3_of_hn6 (n t0 : ℕ) (hn6 : 6 ≤ n) (δ : Fin 2) (ht0 : t0 ≤ n - 5)
  (ht : t0 + 1 + δ.1 = n - 3) :
  δ.1 = 1 ∧ t0 = n - 5 := by
    classical
    fin_cases δ <;> omega
