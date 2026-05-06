import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.Tail2Eval
import Cayley4.Tail2Step
import Cayley4.Tail2Step_fst_val
import Cayley4.Tail2Step_snd_val
import Cayley4.Tail2Target3
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.tail2StepVal
import Cayley4.tail2_dFormula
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

def _h29837_tail2_g (s : ℕ) : ℕ := (s + 1) / 2 + (if decide (Odd s) then 1 else 0)

lemma _h29837_two_mul_add_one_div_two (k : ℕ) : (2 * k + 1) / 2 = k := by
  simpa [Nat.bit_true_apply] using (Nat.bit_div_two true k)

lemma _h29837__h29837_tail2_g_even (k : ℕ) : _h29837_tail2_g (2 * k) = k := by
  have hOdd : ¬ Odd (2 * k) := (Nat.not_odd_iff_even).2 (even_two_mul k)
  have hdiv : (1 + 2 * k) / 2 = k := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using _h29837_two_mul_add_one_div_two k
  simp [_h29837_tail2_g, hOdd, hdiv, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

lemma _h29837__h29837__h29837_tail2_g_even_succ (k : ℕ) : _h29837_tail2_g (2 * Nat.succ k) = Nat.succ k := by
  have hOdd : ¬ Odd (2 * Nat.succ k) := (Nat.not_odd_iff_even).2 (even_two_mul (Nat.succ k))
  have hdiv : (1 + 2 * Nat.succ k) / 2 = Nat.succ k := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using _h29837_two_mul_add_one_div_two (Nat.succ k)
  simp [_h29837_tail2_g, hOdd, hdiv, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

lemma _h29837__h29837_tail2_g_odd (k : ℕ) : _h29837_tail2_g (2 * k + 1) = k + 2 := by
  have hOdd : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hmul : 2 * (k + 1) = 2 * k + 2 := by
    simp [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hdiv0 : (2 * k + 2) / 2 = k + 1 := by
    rw [← hmul]
    simp
  have hnum : 1 + (1 + 2 * k) = 2 * k + 2 := by omega
  have hdiv : (1 + (1 + 2 * k)) / 2 = k + 1 := by
    have : (1 + (1 + 2 * k)) / 2 = (2 * k + 2) / 2 := by simpa [hnum]
    exact this.trans hdiv0
  have hform : _h29837_tail2_g (2 * k + 1) = (1 + (1 + 2 * k)) / 2 + 1 := by
    simp [_h29837_tail2_g, hOdd, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  calc
    _h29837_tail2_g (2 * k + 1) = (1 + (1 + 2 * k)) / 2 + 1 := hform
    _ = (k + 1) + 1 := by simp [hdiv]
    _ = k + 2 := by simp [Nat.add_assoc]

lemma _h29837__h29837_tail2_g_sub2_lt (s : ℕ) (hs : 2 ≤ s) : _h29837_tail2_g (s - 2) < _h29837_tail2_g s := by
  classical
  rcases Nat.even_or_odd s with hsE | hsO
  · rcases (even_iff_exists_two_mul.mp hsE) with ⟨k, rfl⟩
    cases k with
    | zero =>
        have : False := by omega
        exact this.elim
    | succ k =>
        have hs1 : 2 * Nat.succ k - 2 = 2 * k := by
          simp [Nat.succ_eq_add_one, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        have hgR : _h29837_tail2_g (2 * Nat.succ k) = Nat.succ k := _h29837__h29837__h29837_tail2_g_even_succ k
        have hgL : _h29837_tail2_g (2 * Nat.succ k - 2) = k := by simpa [hs1] using _h29837__h29837_tail2_g_even k
        simpa [hgL, hgR] using (Nat.lt_succ_self k)
  · rcases (odd_iff_exists_bit1.mp hsO) with ⟨k, rfl⟩
    cases k with
    | zero =>
        have : False := by omega
        exact this.elim
    | succ k =>
        have hs1 : (2 * Nat.succ k + 1) - 2 = 2 * k + 1 := by
          have hrew : 2 * Nat.succ k + 1 = (2 * k + 1) + 2 := by
            simp [Nat.succ_eq_add_one, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          simpa [hrew, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (Nat.add_sub_cancel_right (2 * k + 1) 2)
        have hgR : _h29837_tail2_g (2 * Nat.succ k + 1) = k + 3 := by
          simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using _h29837__h29837_tail2_g_odd (Nat.succ k)
        have hgL : _h29837_tail2_g ((2 * Nat.succ k + 1) - 2) = k + 2 := by
          simpa [hs1] using _h29837__h29837_tail2_g_odd k
        rw [hgL, hgR]
        exact Nat.lt_succ_self (k + 2)


theorem tail2_dFormula_decrease_exists_of_b_eq_n1 (n : ℕ) (hn4 : 4 ≤ n) (hn3 : 3 ≤ n) (a b : Fin n) (hab : a ≠ b)
  (hb : b.1 = n - 1)
  (hne : (a, b) ≠ Tail2Target3 n hn3) :
  ∃ i : Fin (n - 2),
    tail2_dFormula n ((Tail2Step n hn3 i (a, b)).1) ((Tail2Step n hn3 i (a, b)).2) < tail2_dFormula n a b := by
    classical
    rcases Nat.exists_eq_add_of_le hn4 with ⟨m, rfl⟩
    have hsub1 : (4 + m) - 1 = m + 3 := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (Nat.add_sub_cancel 1 (m + 3))
    have hsub2 : (4 + m) - 2 = m + 2 := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (Nat.add_sub_cancel 2 (m + 2))
    have hb1 : b.1 = m + 3 := by simpa [hsub1] using hb
  
    have ha_ne_m2 : a.1 ≠ m + 2 := by
      intro h
      apply hne
      ext <;> simp [Tail2Target3, hsub1, hsub2, hb, hb1, h]
    have ha_ne_m3 : a.1 ≠ m + 3 := by
      intro h
      apply hab
      ext <;> simp [hb1, h]
  
    by_cases haeq : a.1 = m + 1
    ·
      have him : m < (4 + m) - 2 := by
        have : m < m + 2 := by omega
        simpa [hsub2] using this
      let i : Fin ((4 + m) - 2) := ⟨m, him⟩
      refine ⟨i, ?_⟩
      have hstepa : tail2StepVal i.1 a.1 = m := by
        have h0 : a.1 ≠ i.1 := by simpa [haeq, i]
        have h1 : a.1 = i.1 + 1 := by
          simpa [haeq, i, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        simp [tail2StepVal, h0, h1, i]
      have hstepb : tail2StepVal i.1 b.1 = b.1 := by
        have hbne0 : b.1 ≠ i.1 := by simpa [hb1, i]
        have hbne1 : b.1 ≠ i.1 + 1 := by simpa [hb1, i, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        have hbne2 : b.1 ≠ i.1 + 2 := by simpa [hb1, i, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        simp [tail2StepVal, hbne0, hbne1, hbne2]
  
      have hgt : ¬a.1 > b.1 := by omega
      have hs' : tail2_s (4 + m) a b = (m + 3 - a.1) - 1 := by
        unfold tail2_s
        simp [hsub1]
        have hlt : ¬ b < a := by
          intro hba
          have hval : (b : ℕ) < (a : ℕ) := (Fin.val_fin_lt).2 hba
          exact hgt hval
        rw [if_neg hlt]
        simp [hb1, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  
      have ht : (m + 3 - a.1) - 1 = (m + 2) - a.1 := by
        calc
          (m + 3 - a.1) - 1 = (m + 3) - (a.1 + 1) := by
            simpa [Nat.sub_sub, Nat.add_assoc]
          _ = (m + 2) - a.1 := by
            simpa [Nat.add_assoc] using (Nat.add_sub_add_right (m + 2) a.1 1)
  
      have hs_before : tail2_s (4 + m) a b = 1 := by
        have : (m + 2) - (m + 1) = 1 := by omega
        have hs_formula : tail2_s (4 + m) a b = (m + 2) - a.1 := by
          simpa [hs', ht]
        simpa [hs_formula, haeq, this]
  
      have hb2 : (Tail2Step (4 + m) hn3 i (a, b)).2.1 = m + 3 := by
        calc
          (Tail2Step (4 + m) hn3 i (a, b)).2.1 = tail2StepVal i.1 b.1 := by
            simpa using (Tail2Step_snd_val (4 + m) hn3 i a b)
          _ = b.1 := by simpa using hstepb
          _ = m + 3 := hb1
      have ha2 : (Tail2Step (4 + m) hn3 i (a, b)).1.1 = m := by
        calc
          (Tail2Step (4 + m) hn3 i (a, b)).1.1 = tail2StepVal i.1 a.1 := by
            simpa using (Tail2Step_fst_val (4 + m) hn3 i a b)
          _ = m := by simpa using hstepa
  
      have hs_after : tail2_s (4 + m)
          (Tail2Step (4 + m) hn3 i (a, b)).1 (Tail2Step (4 + m) hn3 i (a, b)).2 = 2 := by
        have ht2 : (m + 3 - m) - 1 = 2 := by omega
        unfold tail2_s
        simp [hsub1]
        have hlt : ¬ (Tail2Step (4 + m) hn3 i (a, b)).2 < (Tail2Step (4 + m) hn3 i (a, b)).1 := by
          intro hltFin
          have hnat : ((Tail2Step (4 + m) hn3 i (a, b)).2 : ℕ) < ((Tail2Step (4 + m) hn3 i (a, b)).1 : ℕ) :=
            (Fin.val_fin_lt).2 hltFin
          have : m + 3 < m := by simpa [hb2, ha2] using hnat
          omega
        rw [if_neg hlt]
        simp [hb2, ha2, ht2]
  
      have hd_before : tail2_dFormula (4 + m) a b = _h29837_tail2_g 1 := by
        simp [tail2_dFormula, _h29837_tail2_g, hb, hs_before]
      have hd_after : tail2_dFormula (4 + m)
          (Tail2Step (4 + m) hn3 i (a, b)).1 (Tail2Step (4 + m) hn3 i (a, b)).2 = _h29837_tail2_g 2 := by
        have hb_after : (Tail2Step (4 + m) hn3 i (a, b)).2.1 = (4 + m) - 1 := by
          simpa [hsub1] using hb2
        simp [tail2_dFormula, _h29837_tail2_g, hb_after, hs_after]
  
      rw [hd_after, hd_before]
      decide
  
    ·
      have ha_le_m : a.1 ≤ m := by
        have ha_lt : a.1 < m + 4 := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using a.isLt
        omega
  
      have haiLt : a.1 < (4 + m) - 2 := by
        have : a.1 < m + 2 := by omega
        simpa [hsub2] using this
      let i : Fin ((4 + m) - 2) := ⟨a.1, haiLt⟩
      refine ⟨i, ?_⟩
  
      have hstepa : tail2StepVal i.1 a.1 = a.1 + 2 := by
        simp [i, tail2StepVal]
      have hstepb : tail2StepVal i.1 b.1 = b.1 := by
        have hi_le_m : i.1 ≤ m := by simpa [i] using ha_le_m
        have hi2_lt : i.1 + 2 < m + 3 := by omega
        have hi1_lt : i.1 + 1 < m + 3 := by omega
        have hi0_lt : i.1 < m + 3 := by omega
        have hbne0 : b.1 ≠ i.1 := by
          intro h
          have : i.1 = m + 3 := by simpa [hb1] using h.symm
          exact (ne_of_lt hi0_lt) this
        have hbne1 : b.1 ≠ i.1 + 1 := by
          intro h
          have : i.1 + 1 = m + 3 := by simpa [hb1] using h.symm
          exact (ne_of_lt hi1_lt) this
        have hbne2 : b.1 ≠ i.1 + 2 := by
          intro h
          have : i.1 + 2 = m + 3 := by simpa [hb1] using h.symm
          exact (ne_of_lt hi2_lt) this
        simp [tail2StepVal, hbne0, hbne1, hbne2]
  
      have hgt0 : ¬a.1 > b.1 := by omega
      have hs0' : tail2_s (4 + m) a b = (m + 3 - a.1) - 1 := by
        unfold tail2_s
        simp [hsub1]
        have hlt : ¬ b < a := by
          intro hba
          have hval : (b : ℕ) < (a : ℕ) := (Fin.val_fin_lt).2 hba
          exact hgt0 hval
        rw [if_neg hlt]
        simp [hb1]
      have ht0 : (m + 3 - a.1) - 1 = (m + 2) - a.1 := by
        calc
          (m + 3 - a.1) - 1 = (m + 3) - (a.1 + 1) := by
            simpa [Nat.sub_sub, Nat.add_assoc]
          _ = (m + 2) - a.1 := by
            simpa [Nat.add_assoc] using (Nat.add_sub_add_right (m + 2) a.1 1)
      have hs0 : tail2_s (4 + m) a b = (m + 2) - a.1 := by
        simpa [hs0', ht0]
  
      have hb1' : (Tail2Step (4 + m) hn3 i (a, b)).2.1 = m + 3 := by
        calc
          (Tail2Step (4 + m) hn3 i (a, b)).2.1 = tail2StepVal i.1 b.1 := by
            simpa using (Tail2Step_snd_val (4 + m) hn3 i a b)
          _ = b.1 := by simpa using hstepb
          _ = m + 3 := hb1
      have ha1' : (Tail2Step (4 + m) hn3 i (a, b)).1.1 = a.1 + 2 := by
        calc
          (Tail2Step (4 + m) hn3 i (a, b)).1.1 = tail2StepVal i.1 a.1 := by
            simpa using (Tail2Step_fst_val (4 + m) hn3 i a b)
          _ = a.1 + 2 := by simpa using hstepa
  
      have hs1' : tail2_s (4 + m)
          (Tail2Step (4 + m) hn3 i (a, b)).1 (Tail2Step (4 + m) hn3 i (a, b)).2
          = (m + 3 - (a.1 + 2)) - 1 := by
        have hlt : ¬ (Tail2Step (4 + m) hn3 i (a, b)).2 < (Tail2Step (4 + m) hn3 i (a, b)).1 := by
          intro hltFin
          have hnat : ((Tail2Step (4 + m) hn3 i (a, b)).2 : ℕ) < ((Tail2Step (4 + m) hn3 i (a, b)).1 : ℕ) :=
            (Fin.val_fin_lt).2 hltFin
          have : m + 3 < a.1 + 2 := by simpa [hb1', ha1'] using hnat
          omega
        unfold tail2_s
        simp [hsub1]
        rw [if_neg hlt]
        simp [hb1', ha1']
  
      have ht1 : (m + 3 - (a.1 + 2)) - 1 = m - a.1 := by
        calc
          (m + 3 - (a.1 + 2)) - 1 = (m + 3) - ((a.1 + 2) + 1) := by
            simpa [Nat.sub_sub, Nat.add_assoc]
          _ = (m + 2) - (a.1 + 2) := by
            simpa [Nat.add_assoc] using (Nat.add_sub_add_right (m + 2) (a.1 + 2) 1)
          _ = m - a.1 := by
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (Nat.add_sub_add_right m a.1 2)
  
      have hs1 : tail2_s (4 + m)
          (Tail2Step (4 + m) hn3 i (a, b)).1 (Tail2Step (4 + m) hn3 i (a, b)).2 = m - a.1 := by
        calc
          tail2_s (4 + m) (Tail2Step (4 + m) hn3 i (a, b)).1 (Tail2Step (4 + m) hn3 i (a, b)).2
              = (m + 3 - (a.1 + 2)) - 1 := hs1'
          _ = m - a.1 := ht1
  
      have hd0 : tail2_dFormula (4 + m) a b = _h29837_tail2_g ((m + 2) - a.1) := by
        simp [tail2_dFormula, _h29837_tail2_g, hb, hs0]
      have hd1 : tail2_dFormula (4 + m)
          (Tail2Step (4 + m) hn3 i (a, b)).1 (Tail2Step (4 + m) hn3 i (a, b)).2 = _h29837_tail2_g (m - a.1) := by
        have hb_after : (Tail2Step (4 + m) hn3 i (a, b)).2.1 = (4 + m) - 1 := by
          simpa [hsub1] using hb1'
        simp [tail2_dFormula, _h29837_tail2_g, hb_after, hs1]
  
      have hs_ge : 2 ≤ (m + 2) - a.1 := by omega
      have hsub : ((m + 2) - a.1) - 2 = m - a.1 := by
        calc
          ((m + 2) - a.1) - 2 = (m + 2) - (a.1 + 2) := by
            simpa [Nat.sub_sub, Nat.add_assoc]
          _ = m - a.1 := by
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (Nat.add_sub_add_right m a.1 2)
  
      have : _h29837_tail2_g (((m + 2) - a.1) - 2) < _h29837_tail2_g ((m + 2) - a.1) := _h29837__h29837_tail2_g_sub2_lt ((m + 2) - a.1) hs_ge
      simpa [hd0, hd1, hsub] using this
