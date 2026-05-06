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

theorem gadget_x_even_eq (s : ℕ) :
  (let c : ℕ := if s % 2 = 0 then s else s + 1
   let x : ℕ := if s % 2 = 1 then c else c + 1
   x) = s + 1 := by
    classical
    by_cases hs : s % 2 = 0
    · simp [hs]
    ·
      have h1 : s % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
        · exfalso
          exact hs h0
        · exact h1
      simp [h1]
