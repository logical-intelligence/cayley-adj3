import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_append
import Cayley4.Adj3Eval_cons
import Cayley4.Adj3Eval_nil
import Cayley4.Adj3Eval_singleton
import Cayley4.Adj3Word
import Cayley4.GadgetGWord
import Cayley4.GadgetGWordNat
import Cayley4.GadgetGWord_action_lt
import Cayley4.GadgetGWord_action_n1
import Cayley4.GadgetGWord_action_n2
import Cayley4.GadgetGWord_length
import Cayley4.adj3Perm
import Cayley4.adj3Perm_apply_of_ne
import Cayley4.adj3Perm_apply_pos0
import Cayley4.adj3Perm_apply_pos1
import Cayley4.adj3Perm_apply_pos2
import Cayley4.adj3Perm_gadget4
import Cayley4.adj3Perm_gadget4_rev
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.gadgetIdx
import Cayley4.gadgetIdxVal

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

def _h41432_s0_5 : Fin (5 - 3) := ⟨0, by decide⟩

def _h41432_s1_5 : Fin (5 - 3) := _h41432_s0_5

noncomputable def _h41432_cand5R : Adj3Word 5 := GadgetGWord 5 (by decide) _h41432_s0_5

lemma _h41432__h41432_cand5R_s0_ok :
    _h41432_cand5R.length = 5 ∧
      (∀ j : Fin 5, ∀ hj : j.1 < 5 - 2,
        (Adj3Eval 5 (by omega) _h41432_cand5R) j = gadgetIdx 5 (by decide) _h41432_s0_5 j hj) ∧
      (Adj3Eval 5 (by omega) _h41432_cand5R) (⟨5 - 2, by omega⟩ : Fin 5) = (⟨1, by omega⟩ : Fin 5) ∧
      (Adj3Eval 5 (by omega) _h41432_cand5R) (⟨5 - 1, by omega⟩ : Fin 5) = (⟨0, by omega⟩ : Fin 5) := by
    classical
    constructor
    · simpa [_h41432_cand5R] using (GadgetGWord_length 5 (by decide) _h41432_s0_5)
    · constructor
      · intro j hj
        simpa [_h41432_cand5R] using (GadgetGWord_action_lt 5 (by decide) _h41432_s0_5 j hj)
      · constructor
        · simpa [_h41432_cand5R] using (GadgetGWord_action_n2 5 (by decide) _h41432_s0_5)
        · simpa [_h41432_cand5R] using (GadgetGWord_action_n1 5 (by decide) _h41432_s0_5)

lemma _h41432__h41432_cand5R_s1_ok :
    _h41432_cand5R.length = 5 ∧
      (∀ j : Fin 5, ∀ hj : j.1 < 5 - 2,
        (Adj3Eval 5 (by omega) _h41432_cand5R) j = gadgetIdx 5 (by decide) _h41432_s1_5 j hj) ∧
      (Adj3Eval 5 (by omega) _h41432_cand5R) (⟨5 - 2, by omega⟩ : Fin 5) = (⟨1, by omega⟩ : Fin 5) ∧
      (Adj3Eval 5 (by omega) _h41432_cand5R) (⟨5 - 1, by omega⟩ : Fin 5) = (⟨0, by omega⟩ : Fin 5) := by
    classical
    simpa [_h41432_s1_5] using _h41432__h41432_cand5R_s0_ok

def _h41432_s0_6 : Fin (6 - 3) := ⟨0, by decide⟩

noncomputable def _h41432_cand6R : Adj3Word 6 := GadgetGWord 6 (by decide) _h41432_s0_6

lemma _h41432__h41432_cand6R_s0_ok :
    _h41432_cand6R.length = 6 ∧
      (∀ j : Fin 6, ∀ hj : j.1 < 6 - 2,
        (Adj3Eval 6 (by omega) _h41432_cand6R) j = gadgetIdx 6 (by decide) _h41432_s0_6 j hj) ∧
      (Adj3Eval 6 (by omega) _h41432_cand6R) (⟨6 - 2, by omega⟩ : Fin 6) = (⟨1, by omega⟩ : Fin 6) ∧
      (Adj3Eval 6 (by omega) _h41432_cand6R) (⟨6 - 1, by omega⟩ : Fin 6) = (⟨0, by omega⟩ : Fin 6) := by
    classical
    constructor
    · simpa [_h41432_cand6R] using (GadgetGWord_length 6 (by decide) _h41432_s0_6)
    · constructor
      · intro j hj
        simpa [_h41432_cand6R] using (GadgetGWord_action_lt 6 (by decide) _h41432_s0_6 j hj)
      · constructor
        · simpa [_h41432_cand6R] using (GadgetGWord_action_n2 6 (by decide) _h41432_s0_6)
        · simpa [_h41432_cand6R] using (GadgetGWord_action_n1 6 (by decide) _h41432_s0_6)

theorem GadgetG_exists (n : ℕ) (hn5 : 5 ≤ n) (s : Fin (n - 3)) :
  ∃ g : Adj3Word n,
    g.length = n ∧
    (∀ j : Fin n, ∀ hj : j.1 < n - 2,
      (Adj3Eval n (by omega) g) j = gadgetIdx n hn5 s j hj) ∧
    (Adj3Eval n (by omega) g) (⟨n - 2, by omega⟩ : Fin n) = (⟨1, by omega⟩ : Fin n) ∧
    (Adj3Eval n (by omega) g) (⟨n - 1, by omega⟩ : Fin n) = (⟨0, by omega⟩ : Fin n) := by
    classical
    refine ⟨GadgetGWord n hn5 s, ?_⟩
    refine ⟨GadgetGWord_length n hn5 s, ?_⟩
    refine ⟨?_, ?_⟩
    · intro j hj
      simpa using (GadgetGWord_action_lt n hn5 s j hj)
    · refine ⟨?_, ?_⟩
      · simpa using (GadgetGWord_action_n2 n hn5 s)
      · simpa using (GadgetGWord_action_n1 n hn5 s)
  
