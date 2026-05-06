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

theorem flatMapPairsActionVal_eq_self_of_lt_or_gt2 (start len t : ℕ)
  (h : t < start - 1 ∨ start + 2 * len < t) :
  flatMapPairsActionVal start len t = t := by
    unfold flatMapPairsActionVal
    cases h with
    | inl htlt =>
        have hne1 : t ≠ start + 2 * len := by
          intro ht
          subst ht
          have hlt' : start + 2 * len < start :=
            lt_of_lt_of_le htlt (Nat.sub_le start 1)
          exact (Nat.not_lt_of_ge (Nat.le_add_right start (2 * len))) hlt'
        have hne2 : t ≠ start + 2 * len - 1 := by
          intro ht
          subst ht
          have hge : start - 1 ≤ start + 2 * len - 1 :=
            Nat.sub_le_sub_right (Nat.le_add_right start (2 * len)) 1
          exact (Nat.not_lt_of_ge hge) htlt
        have hcond : ¬ (start - 1 ≤ t ∧ t < start + 2 * len - 1) := by
          intro hcond
          exact (Nat.not_le_of_gt htlt) hcond.1
        rw [if_neg hne1, if_neg hne2, if_neg hcond]
    | inr htgt =>
        have hne1 : t ≠ start + 2 * len := by
          intro ht
          subst ht
          exact (Nat.lt_irrefl (start + 2 * len)) htgt
        have hne2 : t ≠ start + 2 * len - 1 := by
          intro ht
          subst ht
          have hle : start + 2 * len - 1 ≤ start + 2 * len :=
            Nat.sub_le (start + 2 * len) 1
          have hlt' : start + 2 * len < start + 2 * len := lt_of_lt_of_le htgt hle
          exact (Nat.lt_irrefl (start + 2 * len)) hlt'
        have hcond : ¬ (start - 1 ≤ t ∧ t < start + 2 * len - 1) := by
          intro hcond
          have hlt' : t < start + 2 * len :=
            lt_of_lt_of_le hcond.2 (Nat.sub_le (start + 2 * len) 1)
          exact lt_asymm htgt hlt'
        rw [if_neg hne1, if_neg hne2, if_neg hcond]
