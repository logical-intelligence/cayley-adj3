import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_cons
import Cayley4.Adj3Eval_singleton
import Cayley4.Adj3Word
import Cayley4.adj3Perm
import Cayley4.adj3Perm_apply_of_ne
import Cayley4.adj3Pos0
import Cayley4.adj3Pos0_at_n5
import Cayley4.adj3Pos0_at_n6
import Cayley4.adj3Pos1
import Cayley4.adj3Pos1_at_n5
import Cayley4.adj3Pos1_at_n6
import Cayley4.adj3Pos2
import Cayley4.adj3Pos2_at_n5
import Cayley4.adj3Pos2_at_n6
import Cayley4.lt_ne_adj3Pos012_of_lt_of_le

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

theorem Adj3Eval_last2m1_apply_of_lt_n6 (n : ℕ) (hn7 : 7 ≤ n) (hn3 : 3 ≤ n)
  (j : Fin n) (hj : j.1 < n - 6) :
  let i0 : Fin (n - 2) := (⟨n - 6, by omega⟩ : Fin (n - 2))
  let i1 : Fin (n - 2) := (⟨n - 5, by omega⟩ : Fin (n - 2))
  (Adj3Eval n hn3 [i1, i0]) j = j := by
    classical
    -- Unfold the local let-bindings in the statement.
    dsimp
    -- Name the two Fin values in the word (using the same proofs as in the statement).
    generalize h0 : (⟨n - 6, by omega⟩ : Fin (n - 2)) = i0
    generalize h1 : (⟨n - 5, by omega⟩ : Fin (n - 2)) = i1
    -- Unfold evaluation of a 2-letter word.
    rw [Adj3Eval_cons]
    rw [Adj3Eval_singleton]
    -- Compute the relevant inequalities on indices.
    have hi0 : (i0 : ℕ) = n - 6 := by
      simpa using (congrArg (fun x : Fin (n - 2) => (x : ℕ)) h0).symm
    have hi1 : (i1 : ℕ) = n - 5 := by
      simpa using (congrArg (fun x : Fin (n - 2) => (x : ℕ)) h1).symm
    have ht0 : n - 6 ≤ (i0 : ℕ) := by
      simpa [hi0]
    have ht1 : n - 6 ≤ (i1 : ℕ) := by
      have : n - 6 ≤ n - 5 := by omega
      simpa [hi1] using this
    -- Use the provided lemma to show j avoids the three moved positions.
    have hne0 : j ≠ adj3Pos0 n hn3 i0 ∧ j ≠ adj3Pos1 n hn3 i0 ∧ j ≠ adj3Pos2 n hn3 i0 :=
      lt_ne_adj3Pos012_of_lt_of_le n hn3 i0 (n - 6) j hj ht0
    have hne1 : j ≠ adj3Pos0 n hn3 i1 ∧ j ≠ adj3Pos1 n hn3 i1 ∧ j ≠ adj3Pos2 n hn3 i1 :=
      lt_ne_adj3Pos012_of_lt_of_le n hn3 i1 (n - 6) j hj ht1
    rcases hne0 with ⟨hj00, hj01, hj02⟩
    rcases hne1 with ⟨hj10, hj11, hj12⟩
    have hfix0 : adj3Perm n hn3 i0 j = j :=
      adj3Perm_apply_of_ne n hn3 i0 j hj00 hj01 hj02
    have hfix1 : adj3Perm n hn3 i1 j = j :=
      adj3Perm_apply_of_ne n hn3 i1 j hj10 hj11 hj12
    -- Evaluate the product on j.
    simp [Equiv.Perm.mul_apply, hfix0, hfix1]
