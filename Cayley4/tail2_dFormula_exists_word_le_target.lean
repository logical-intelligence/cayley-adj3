import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_append
import Cayley4.Adj3Eval_cons
import Cayley4.Adj3Eval_singleton
import Cayley4.Adj3Word
import Cayley4.Tail2Eval
import Cayley4.Tail2Eval_cons
import Cayley4.Tail2Step
import Cayley4.Tail2Target3
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.tail2_dFormula
import Cayley4.tail2_dFormula_decrease_exists
import Cayley4.tail2_dFormula_eq_zero_iff_eq_target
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

theorem tail2_dFormula_exists_word_le_target (n : ℕ) (hn4 : 4 ≤ n) (hn3 : 3 ≤ n) (a b : Fin n) (hab : a ≠ b) :
  ∃ w : Adj3Word n,
    w.length ≤ tail2_dFormula n a b ∧
    Tail2Eval n hn3 w a b = Tail2Target3 n hn3 := by
    classical
    -- Strong induction on d = tail2_dFormula
    let P : ℕ → Prop := fun d =>
      ∀ a b : Fin n,
        a ≠ b →
        tail2_dFormula n a b = d →
          ∃ w : Adj3Word n,
            w.length ≤ d ∧ Tail2Eval n hn3 w a b = Tail2Target3 n hn3
  
    have hP : ∀ d : ℕ, P d := by
      intro d
      refine Nat.strong_induction_on d ?_
      intro d ih a b hab hd
      by_cases hd0 : d = 0
      · subst hd0
        have hzero : tail2_dFormula n a b = 0 := by simpa using hd
        have hpair : (a, b) = Tail2Target3 n hn3 :=
          (tail2_dFormula_eq_zero_iff_eq_target n hn4 hn3 a b hab).1 hzero
        refine ⟨[], ?_, ?_⟩
        · simp
        · simpa [Tail2Eval, Adj3Eval] using hpair
      · have hne : (a, b) ≠ Tail2Target3 n hn3 := by
          intro hpair
          have hzero : tail2_dFormula n a b = 0 :=
            (tail2_dFormula_eq_zero_iff_eq_target n hn4 hn3 a b hab).2 hpair
          exact hd0 (by simpa [hd] using hzero)
  
        rcases tail2_dFormula_decrease_exists n hn4 hn3 a b hab hne with ⟨i, hlt⟩
        let p : Fin n × Fin n := Tail2Step n hn3 i (a, b)
        let m : ℕ := tail2_dFormula n p.1 p.2
        have hm_lt_d : m < d := by
          -- rewrite right side using hd
          have : tail2_dFormula n p.1 p.2 < d := by
            simpa [p, Tail2Step, hd] using hlt
          simpa [m] using this
  
        have habp : p.1 ≠ p.2 := by
          intro hpEq
          apply hab
          have := congrArg (Adj3Eval n hn3 [i]) hpEq
          simpa [p, Tail2Step, Tail2Eval] using this
  
        rcases (ih m hm_lt_d) p.1 p.2 habp rfl with ⟨w, hwlen, hwEval⟩
        refine ⟨i :: w, ?_, ?_⟩
        · have h1 : w.length.succ ≤ m.succ := Nat.succ_le_succ hwlen
          have h2 : m.succ ≤ d := Nat.succ_le_of_lt hm_lt_d
          have : w.length.succ ≤ d := le_trans h1 h2
          simpa using this
        · have hwEval' :
            Tail2Eval n hn3 w ((adj3Perm n hn3 i).symm a) ((adj3Perm n hn3 i).symm b) =
              Tail2Target3 n hn3 := by
            simpa [p, Tail2Step, Tail2Eval, Adj3Eval_singleton] using hwEval
          calc
            Tail2Eval n hn3 (i :: w) a b
                = Tail2Eval n hn3 w ((adj3Perm n hn3 i).symm a) ((adj3Perm n hn3 i).symm b) := by
                    simpa using (Tail2Eval_cons n hn3 i w a b)
            _ = Tail2Target3 n hn3 := hwEval'
  
    -- apply the induction result at d = tail2_dFormula n a b
    simpa [P] using (hP (tail2_dFormula n a b) a b hab rfl)
  
