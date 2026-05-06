import Mathlib
import Cayley4.Basic
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_pair
import Cayley4.Adj3Word
import Cayley4.Fin_ofNat'_eq_mk_of_lt
import Cayley4.adj3Perm
import Cayley4.adj3Perm_apply_of_ne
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

theorem Adj3Eval_pair_ofNat_fix_of_lt_or_gt {n : ℕ} [NeZero (n - 2)] (hn5 : 5 ≤ n) (hn3 : 3 ≤ n)
  (start t : ℕ) (hstart : 1 ≤ start) (hx : start + 2 < n) (ht : t < n)
  (h : t < start - 1 ∨ start + 2 < t) :
  let i0 : Fin (n - 2) := Fin.ofNat' (n - 2) (start - 1)
  let i1 : Fin (n - 2) := Fin.ofNat' (n - 2) start
  (Adj3Eval n hn3 [i1, i0]) (⟨t, ht⟩ : Fin n) = (⟨t, ht⟩ : Fin n) := by
    classical
    -- eliminate the `let`-bindings in the statement
    simp (config := { zeta := true })
    -- rewrite the evaluation of the two-letter word
    rw [Adj3Eval_pair (n := n) (hn := hn3)
      (i := Fin.ofNat' (n - 2) start) (j := Fin.ofNat' (n - 2) (start - 1))]
    -- expand the action of the product of permutations
    simp [Equiv.Perm.mul_apply]
    
    have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 3) hn3
    have hx' : start + 2 < (n - 2) + 2 := by
      simpa [Nat.sub_add_cancel hn2] using hx
    have hk1 : start < n - 2 := Nat.lt_of_add_lt_add_right hx'
    have hk0 : start - 1 < n - 2 := lt_of_le_of_lt (Nat.sub_le start 1) hk1
  
    have hi0 : (Fin.ofNat' (n - 2) (start - 1)) = (⟨start - 1, hk0⟩ : Fin (n - 2)) :=
      Fin_ofNat'_eq_mk_of_lt (m := n - 2) (k := start - 1) hk0
    have hi1 : (Fin.ofNat' (n - 2) start) = (⟨start, hk1⟩ : Fin (n - 2)) :=
      Fin_ofNat'_eq_mk_of_lt (m := n - 2) (k := start) hk1
  
    have ht_ne_sm1 : t ≠ start - 1 := by
      cases h with
      | inl hlt =>
          exact ne_of_lt hlt
      | inr hgt =>
          have hle : start - 1 ≤ start + 2 := by
            omega
          exact ne_of_gt (lt_of_le_of_lt hle hgt)
  
    have ht_ne_s : t ≠ start := by
      cases h with
      | inl hlt =>
          have htlt : t < start := lt_of_lt_of_le hlt (Nat.sub_le start 1)
          exact ne_of_lt htlt
      | inr hgt =>
          have hle : start ≤ start + 2 := by
            omega
          exact ne_of_gt (lt_of_le_of_lt hle hgt)
  
    have ht_ne_s1 : t ≠ start + 1 := by
      cases h with
      | inl hlt =>
          have hle : start - 1 ≤ start + 1 := by
            omega
          have htlt : t < start + 1 := lt_of_lt_of_le hlt hle
          exact ne_of_lt htlt
      | inr hgt =>
          have hle : start + 1 ≤ start + 2 := by
            omega
          exact ne_of_gt (lt_of_le_of_lt hle hgt)
  
    have ht_ne_s2 : t ≠ start + 2 := by
      cases h with
      | inl hlt =>
          have hle : start - 1 ≤ start + 2 := by
            omega
          have htlt : t < start + 2 := lt_of_lt_of_le hlt hle
          exact ne_of_lt htlt
      | inr hgt =>
          exact ne_of_gt hgt
  
    have hs2 : start - 1 + 2 = start + 1 := by
      have hs1 : start - 1 + 1 = start := Nat.sub_add_cancel hstart
      have := congrArg (fun x => x + 1) hs1
      simpa [Nat.add_assoc] using this
  
    have hj00 : (⟨t, ht⟩ : Fin n) ≠ adj3Pos0 n hn3 (Fin.ofNat' (n - 2) (start - 1)) := by
      intro hEq
      have hEq' : (⟨t, ht⟩ : Fin n) = adj3Pos0 n hn3 (⟨start - 1, hk0⟩ : Fin (n - 2)) := by
        simpa [hi0] using hEq
      have hval : t = start - 1 := by
        have hv := congrArg Fin.val hEq'
        simpa [adj3Pos0] using hv
      exact ht_ne_sm1 hval
  
    have hj01 : (⟨t, ht⟩ : Fin n) ≠ adj3Pos1 n hn3 (Fin.ofNat' (n - 2) (start - 1)) := by
      intro hEq
      have hEq' : (⟨t, ht⟩ : Fin n) = adj3Pos1 n hn3 (⟨start - 1, hk0⟩ : Fin (n - 2)) := by
        simpa [hi0] using hEq
      have hval : t = start := by
        have hv := congrArg Fin.val hEq'
        have hv' : t = start - 1 + 1 := by
          simpa [adj3Pos1] using hv
        simpa [Nat.sub_add_cancel hstart] using hv'
      exact ht_ne_s hval
  
    have hj02 : (⟨t, ht⟩ : Fin n) ≠ adj3Pos2 n hn3 (Fin.ofNat' (n - 2) (start - 1)) := by
      intro hEq
      have hEq' : (⟨t, ht⟩ : Fin n) = adj3Pos2 n hn3 (⟨start - 1, hk0⟩ : Fin (n - 2)) := by
        simpa [hi0] using hEq
      have hval : t = start + 1 := by
        have hv := congrArg Fin.val hEq'
        have hv' : t = start - 1 + 2 := by
          simpa [adj3Pos2] using hv
        simpa [hs2] using hv'
      exact ht_ne_s1 hval
  
    have hj10 : (⟨t, ht⟩ : Fin n) ≠ adj3Pos0 n hn3 (Fin.ofNat' (n - 2) start) := by
      intro hEq
      have hEq' : (⟨t, ht⟩ : Fin n) = adj3Pos0 n hn3 (⟨start, hk1⟩ : Fin (n - 2)) := by
        simpa [hi1] using hEq
      have hval : t = start := by
        have hv := congrArg Fin.val hEq'
        simpa [adj3Pos0] using hv
      exact ht_ne_s hval
  
    have hj11 : (⟨t, ht⟩ : Fin n) ≠ adj3Pos1 n hn3 (Fin.ofNat' (n - 2) start) := by
      intro hEq
      have hEq' : (⟨t, ht⟩ : Fin n) = adj3Pos1 n hn3 (⟨start, hk1⟩ : Fin (n - 2)) := by
        simpa [hi1] using hEq
      have hval : t = start + 1 := by
        have hv := congrArg Fin.val hEq'
        simpa [adj3Pos1] using hv
      exact ht_ne_s1 hval
  
    have hj12 : (⟨t, ht⟩ : Fin n) ≠ adj3Pos2 n hn3 (Fin.ofNat' (n - 2) start) := by
      intro hEq
      have hEq' : (⟨t, ht⟩ : Fin n) = adj3Pos2 n hn3 (⟨start, hk1⟩ : Fin (n - 2)) := by
        simpa [hi1] using hEq
      have hval : t = start + 2 := by
        have hv := congrArg Fin.val hEq'
        simpa [adj3Pos2] using hv
      exact ht_ne_s2 hval
  
    have hfix0 : adj3Perm n hn3 (Fin.ofNat' (n - 2) (start - 1)) (⟨t, ht⟩ : Fin n) = (⟨t, ht⟩ : Fin n) :=
      adj3Perm_apply_of_ne n hn3 (Fin.ofNat' (n - 2) (start - 1)) (⟨t, ht⟩ : Fin n) hj00 hj01 hj02
  
    have hfix1 : adj3Perm n hn3 (Fin.ofNat' (n - 2) start) (⟨t, ht⟩ : Fin n) = (⟨t, ht⟩ : Fin n) :=
      adj3Perm_apply_of_ne n hn3 (Fin.ofNat' (n - 2) start) (⟨t, ht⟩ : Fin n) hj10 hj11 hj12
  
    -- finish
    rw [hfix0]
    exact hfix1
    
