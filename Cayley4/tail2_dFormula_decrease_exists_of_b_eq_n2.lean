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

lemma _h66879_mod_two_ne_succ (m : ℕ) : m % 2 ≠ (m + 1) % 2 := by
  intro hEq
  have hm_lt : m % 2 < 2 := Nat.mod_lt m (by decide : 0 < (2 : ℕ))
  cases h : m % 2 with
  | zero =>
      have hs : (m + 1) % 2 = 1 := (Nat.succ_mod_two_eq_one_iff (m := m)).2 (by simpa using h)
      have : (0 : ℕ) = 1 := by simpa [h, hs] using hEq
      omega
  | succ r =>
      cases r with
      | zero =>
          have hs : (m + 1) % 2 = 0 := (Nat.succ_mod_two_eq_zero_iff (m := m)).2 (by simpa using h)
          have : (1 : ℕ) = 0 := by simpa [h, hs] using hEq
          omega
      | succ r2 =>
          have : Nat.succ (Nat.succ r2) < 2 := by simpa [h] using hm_lt
          omega

lemma _h66879_mod_two_ne_pred (n : ℕ) (hn : 2 ≤ n) : (n - 2) % 2 ≠ (n - 1) % 2 := by
  have h : n - 1 = (n - 2) + 1 := by omega
  simpa [h] using _h66879_mod_two_ne_succ (n - 2)

lemma _h66879_mod_two_eq_add_two (m : ℕ) : (m + 2) % 2 = m % 2 := by
  simp [Nat.add_mod]

lemma _h66879_mod_two_eq_sub_two (n : ℕ) (hn : 3 ≤ n) : (n - 3) % 2 = (n - 1) % 2 := by
  have h : n - 1 = (n - 3) + 2 := by omega
  simpa [h, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using (_h66879_mod_two_eq_add_two (n - 3)).symm

lemma _h66879_div_sub_two_add_one (m : ℕ) (hm : 2 ≤ m) : (m - 2) / 2 + 1 = m / 2 := by
  have h1le : 1 ≤ m / 2 := by
    have hmz : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have : ((1 : ℤ) * 2) ≤ m := by simpa using hmz
    exact (Nat.le_div_two_iff_mul_two_le (n := m) (m := 1)).2 this
  have hdiv : (m - 2) / 2 = m / 2 - 1 := by
    simpa [Nat.mul_one] using (Nat.sub_mul_div m 2 1)
  calc
    (m - 2) / 2 + 1 = (m / 2 - 1) + 1 := by simpa [hdiv]
    _ = m / 2 := by simpa [Nat.sub_add_cancel h1le]

theorem tail2_dFormula_decrease_exists_of_b_eq_n2 (n : ℕ) (hn4 : 4 ≤ n) (hn3 : 3 ≤ n) (a b : Fin n) (hab : a ≠ b)
  (hb : b.1 = n - 2)
  (hne : (a, b) ≠ Tail2Target3 n hn3) :
  ∃ i : Fin (n - 2),
    tail2_dFormula n ((Tail2Step n hn3 i (a, b)).1) ((Tail2Step n hn3 i (a, b)).2) < tail2_dFormula n a b := by
    classical
    have ha_ne_n2 : a.1 ≠ n - 2 := by
      intro h
      apply hab
      apply Fin.ext
      simpa [hb] using h
  
    have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 4) hn4
    have hmod_ne : (n - 2) % 2 ≠ (n - 1) % 2 := _h66879_mod_two_ne_pred n hn2
    have hmod_eq : (n - 3) % 2 = (n - 1) % 2 :=
      _h66879_mod_two_eq_sub_two n (le_trans (by decide : 3 ≤ 4) hn4)
  
    by_cases ha_n1 : a.1 = n - 1
    ·
      let i : Fin (n - 2) := ⟨n - 4, by omega⟩
      refine ⟨i, ?_⟩
      have ha_step' : (Tail2Step n hn3 i (a, b)).1.1 = n - 1 := by
        have h := Tail2Step_fst_val n hn3 i a b
        have h0 : (n - 1 : ℕ) ≠ n - 4 := by omega
        have h1 : (n - 1 : ℕ) ≠ n - 4 + 1 := by omega
        have h2 : (n - 1 : ℕ) ≠ n - 4 + 2 := by omega
        simpa [i, ha_n1, tail2StepVal, h0, h1, h2] using h
      have hb_step' : (Tail2Step n hn3 i (a, b)).2.1 = n - 3 := by
        have h := Tail2Step_snd_val n hn3 i a b
        have hb_ne0 : (n - 2 : ℕ) ≠ n - 4 := by omega
        have hb_ne1 : (n - 2 : ℕ) ≠ n - 4 + 1 := by omega
        have hb_eq2 : (n - 2 : ℕ) = n - 4 + 2 := by omega
        have h' : (Tail2Step n hn3 i (a, b)).2.1 = (n - 4) + 1 := by
          simpa [i, hb, tail2StepVal, hb_ne0, hb_ne1, hb_eq2] using h
        have h43 : (n - 4) + 1 = n - 3 := by omega
        exact h'.trans h43
      have hab_new : (n - 1 : ℕ) > (n - 3 : ℕ) := by omega
      have hs_new : n - 1 - (n - 3) = 2 := by omega
      have hab_old : a.1 > b.1 := by
        have : (n - 1 : ℕ) > (n - 2 : ℕ) := by omega
        simpa [ha_n1, hb] using this
      have hs_old : n - 1 - (n - 2) = 1 := by omega
      have hlt_old : n - 2 < n - 1 := by omega
      simp [tail2_dFormula, tail2_s, ha_n1, hb, ha_step', hb_step', hab_new, hs_new,
        hab_old, hs_old, hlt_old, hmod_ne, hmod_eq]
      decide
  
    ·
      by_cases ha_n4 : a.1 = n - 4
      ·
        let i : Fin (n - 2) := ⟨n - 3, by omega⟩
        refine ⟨i, ?_⟩
        have ha_step' : (Tail2Step n hn3 i (a, b)).1.1 = n - 4 := by
          have h := Tail2Step_fst_val n hn3 i a b
          have h0 : (n - 4 : ℕ) ≠ n - 3 := by omega
          have h1 : (n - 4 : ℕ) ≠ n - 3 + 1 := by omega
          have h2 : (n - 4 : ℕ) ≠ n - 3 + 2 := by omega
          simpa [i, ha_n4, tail2StepVal, h0, h1, h2] using h
        have hb_step' : (Tail2Step n hn3 i (a, b)).2.1 = n - 3 := by
          have h := Tail2Step_snd_val n hn3 i a b
          have hb_ne0 : (n - 2 : ℕ) ≠ n - 3 := by omega
          have hb_eq1 : (n - 2 : ℕ) = n - 3 + 1 := by omega
          simpa [i, hb, tail2StepVal, hb_ne0, hb_eq1] using h
        have hab_new : ¬((n - 4 : ℕ) > (n - 3 : ℕ)) := by omega
        have hs1 : n - 1 - (n - 3) = 2 := by omega
        have hs2 : n - 1 - (n - 4) = 3 := by omega
        have hab_old : ¬(a.1 > b.1) := by
          have : ¬((n - 4 : ℕ) > (n - 2 : ℕ)) := by omega
          simpa [ha_n4, hb] using this
        have hlt_old : ¬(n - 2 < n - 4) := by omega
        have hs_old1 : n - 1 - (n - 2) = 1 := by omega
        have hs_old2 : n - 1 - (n - 4) = 3 := by omega
        simp [tail2_dFormula, tail2_s, ha_step', hb_step', hab_new, hs1, hs2, hmod_eq,
          ha_n4, hb, hab_old, hlt_old, hs_old1, hs_old2, hmod_ne]
        decide
  
      ·
        by_cases ha_n3 : a.1 = n - 3
        ·
          let i : Fin (n - 2) := ⟨n - 3, by omega⟩
          refine ⟨i, ?_⟩
          have ha_step' : (Tail2Step n hn3 i (a, b)).1.1 = n - 1 := by
            have h := Tail2Step_fst_val n hn3 i a b
            have h' : (Tail2Step n hn3 i (a, b)).1.1 = (n - 3) + 2 := by
              simpa [i, ha_n3, tail2StepVal] using h
            have h31 : (n - 3) + 2 = n - 1 := by omega
            exact h'.trans h31
          have hb_step' : (Tail2Step n hn3 i (a, b)).2.1 = n - 3 := by
            have h := Tail2Step_snd_val n hn3 i a b
            have hb_ne0 : (n - 2 : ℕ) ≠ n - 3 := by omega
            have hb_eq1 : (n - 2 : ℕ) = n - 3 + 1 := by omega
            simpa [i, hb, tail2StepVal, hb_ne0, hb_eq1] using h
          have hab_new : (n - 1 : ℕ) > (n - 3 : ℕ) := by omega
          have hs_new : n - 1 - (n - 3) = 2 := by omega
          have hab_old : ¬(a.1 > b.1) := by
            have : ¬((n - 3 : ℕ) > (n - 2 : ℕ)) := by omega
            simpa [ha_n3, hb] using this
          have hlt_old : ¬(n - 2 < n - 3) := by omega
          have hs_old1 : n - 1 - (n - 2) = 1 := by omega
          have hs_old2 : n - 1 - (n - 3) = 2 := by omega
          simp [tail2_dFormula, tail2_s, ha_step', hb_step', hab_new, hs_new, hmod_eq,
            ha_n3, hb, hab_old, hlt_old, hs_old1, hs_old2, hmod_ne]
          decide
  
        ·
          have ha_le_n1 : a.1 ≤ n - 1 := Nat.le_pred_of_lt a.isLt
          have ha_lt_n1 : a.1 < n - 1 := lt_of_le_of_ne ha_le_n1 ha_n1
          have ha_le_n2 : a.1 ≤ n - 2 := Nat.le_pred_of_lt ha_lt_n1
          have ha_lt_n2 : a.1 < n - 2 := lt_of_le_of_ne ha_le_n2 ha_ne_n2
          let i : Fin (n - 2) := ⟨a.1, ha_lt_n2⟩
          refine ⟨i, ?_⟩
          have ha_le_n3 : a.1 ≤ n - 3 := Nat.le_pred_of_lt ha_lt_n2
          have ha_lt_n3 : a.1 < n - 3 := lt_of_le_of_ne ha_le_n3 ha_n3
          have ha_le_n4 : a.1 ≤ n - 4 := Nat.le_pred_of_lt ha_lt_n3
          have ha_lt_n4 : a.1 < n - 4 := lt_of_le_of_ne ha_le_n4 ha_n4
          have ha_le_n5 : a.1 ≤ n - 5 := Nat.le_pred_of_lt ha_lt_n4
  
          have hb_neA : (n - 2 : ℕ) ≠ a.1 := by omega
          have hb_neA1 : (n - 2 : ℕ) ≠ a.1 + 1 := by omega
          have hb_neA2 : (n - 2 : ℕ) ≠ a.1 + 2 := by omega
  
          have hlt_old : ¬(n - 2 < a.1) := by omega
          have hlt_new : ¬(n - 2 < a.1 + 2) := by omega
  
          have hm2 : 2 ≤ n - a.1 := by omega
          have hdiv : (n - a.1 - 2) / 2 + 1 = (n - a.1) / 2 := by
            have : n - a.1 - 2 = (n - a.1) - 2 := by omega
            simpa [this] using _h66879_div_sub_two_add_one (n - a.1) hm2
  
          have hlt_div : (n - a.1 - 2) / 2 < (n - a.1) / 2 := by
            have hx : (n - a.1 - 2) / 2 < (n - a.1 - 2) / 2 + 1 := Nat.lt_succ_self _
            simpa [hdiv] using hx
  
          have hnum_left : n - 1 - (n - 2) + (n - 1 - (a.1 + 2)) - 1 + 1 = n - a.1 - 2 := by omega
          have hnum_right : n - 1 - (n - 2) + (n - 1 - a.1) - 1 + 1 = n - a.1 := by omega
  
          simpa [i, tail2_dFormula, tail2_s, Tail2Step_fst_val, Tail2Step_snd_val, hb, tail2StepVal,
            hb_neA, hb_neA1, hb_neA2, hmod_ne, hlt_old, hlt_new, hnum_left, hnum_right] using hlt_div
