import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2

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

theorem Adj3Eval_append (n : ℕ) (hn : 3 ≤ n) (w1 w2 : Adj3Word n) :
  Adj3Eval n hn (List.append w1 w2) = Adj3Eval n hn w1 * Adj3Eval n hn w2 := by
    classical
    unfold Adj3Eval
    let f : Equiv.Perm (Fin n) → Fin (n - 2) → Equiv.Perm (Fin n) :=
      fun g i => g * adj3Perm n hn i
    change (w1 ++ w2).foldl f 1 = w1.foldl f 1 * w2.foldl f 1
    have hmul : ∀ (g : Equiv.Perm (Fin n)) (w : List (Fin (n - 2))),
        w.foldl f g = g * w.foldl f 1 := by
      intro g w
      induction w generalizing g with
      | nil =>
          simp
      | cons i w ih =>
          -- unfold one step of `foldl` on both sides
          simp [List.foldl, f] at *
          -- use the induction hypothesis on the two occurrences of `w.foldl f _`
          rw [ih (g * adj3Perm n hn i)]
          rw [ih (adj3Perm n hn i)]
          -- reassociate
          simp [mul_assoc]
    -- fold over an append
    rw [List.foldl_append]
    -- pull out the accumulated left factor
    simpa using (hmul (w1.foldl f 1) w2)
