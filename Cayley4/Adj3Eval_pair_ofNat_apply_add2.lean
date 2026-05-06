import Mathlib
import Cayley4.Basic
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.Fin_ofNat'_eq_mk_of_lt
import Cayley4.adj3Perm
import Cayley4.adj3Perm_gadget4_rev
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

theorem Adj3Eval_pair_ofNat_apply_add2 {n : ℕ} [NeZero (n - 2)] (hn5 : 5 ≤ n) (hn3 : 3 ≤ n)
  (start : ℕ) (hstart : 1 ≤ start) (hx : start + 2 < n) :
  let i0 : Fin (n - 2) := Fin.ofNat' (n - 2) (start - 1)
  let i1 : Fin (n - 2) := Fin.ofNat' (n - 2) start
  (Adj3Eval n hn3 [i1, i0]) (⟨start + 2, hx⟩ : Fin n) =
    (⟨start, lt_of_le_of_lt (Nat.le_add_right start 2) hx⟩ : Fin n) := by
    classical
    dsimp
  
    have hi_lt : start - 1 < n - 3 := by
      omega
    let i : Fin (n - 3) := ⟨start - 1, hi_lt⟩
  
    let i0' : Fin (n - 2) := ⟨i.1, by
      have : i.1 < n - 3 := i.isLt
      omega⟩
    let i1' : Fin (n - 2) := ⟨i.1 + 1, by
      have : i.1 < n - 3 := i.isLt
      omega⟩
  
    let p0 : Fin n := adj3Pos0 n hn3 i0'
    let p1 : Fin n := adj3Pos1 n hn3 i0'
    let p2 : Fin n := adj3Pos2 n hn3 i0'
    let p3 : Fin n := adj3Pos2 n hn3 i1'
  
    have hi0 : (Fin.ofNat' (n - 2) (start - 1)) = i0' := by
      have hk : start - 1 < n - 2 := by
        omega
      -- this rewrite already closes the goal (proof irrelevance in the `isLt` field)
      rw [Fin_ofNat'_eq_mk_of_lt (m := n - 2) (k := start - 1) hk]
  
    have hi1 : (Fin.ofNat' (n - 2) start) = i1' := by
      have hk : start < n - 2 := by
        omega
      rw [Fin_ofNat'_eq_mk_of_lt (m := n - 2) (k := start) hk]
      apply Fin.ext
      simp [i1', i, Nat.sub_add_cancel hstart, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  
    have hrev : Adj3Eval n hn3 [i1', i0'] = Equiv.swap p0 p2 * Equiv.swap p1 p3 := by
      simpa [i0', i1', p0, p1, p2, p3] using (adj3Perm_gadget4_rev n hn3 hn5 i)
  
    -- rewrite the indices into the gadget form
    simp [hi0, hi1]
    rw [hrev]
  
    have hx_p3 : (⟨start + 2, hx⟩ : Fin n) = p3 := by
      apply Fin.ext
      simp [p3, adj3Pos2, i1', i, Nat.sub_add_cancel hstart, Nat.add_assoc, Nat.add_left_comm,
        Nat.add_comm]
  
    have hp1_ne_p0 : p1 ≠ p0 := by
      intro h
      have hval : (p1 : ℕ) = p0 := congrArg Fin.val h
      have hst : start = start - 1 := by
        simpa [p1, p0, adj3Pos1, adj3Pos0, i0', i, Nat.sub_add_cancel hstart, Nat.add_assoc,
          Nat.add_left_comm, Nat.add_comm] using hval
      have hlt : start - 1 < start := by
        omega
      exact (ne_of_lt hlt) hst.symm
  
    have hp1_ne_p2 : p1 ≠ p2 := by
      intro h
      have hval : (p1 : ℕ) = p2 := congrArg Fin.val h
      have hst : start = start - 1 + 2 := by
        simpa [p1, p2, adj3Pos1, adj3Pos2, i0', i, Nat.sub_add_cancel hstart, Nat.add_assoc,
          Nat.add_left_comm, Nat.add_comm] using hval
      have hlt : start < start - 1 + 2 := by
        omega
      exact (ne_of_lt hlt) hst
  
    have hcalc : (Equiv.swap p0 p2 * Equiv.swap p1 p3) p3 = p1 := by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, hp1_ne_p0,
        hp1_ne_p2]
  
    have hcalc' : (Equiv.swap p0 p2 * Equiv.swap p1 p3) (⟨start + 2, hx⟩ : Fin n) = p1 := by
      simpa [hx_p3] using hcalc
  
    have hp1_eq : p1 = (⟨start, lt_of_le_of_lt (Nat.le_add_right start 2) hx⟩ : Fin n) := by
      apply Fin.ext
      simp [p1, adj3Pos1, i0', i, Nat.sub_add_cancel hstart, Nat.add_assoc, Nat.add_left_comm,
        Nat.add_comm]
  
    simpa [hp1_eq] using hcalc'
