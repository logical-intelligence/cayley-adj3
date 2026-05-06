import Mathlib
import Cayley4.Basic
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.Fin_ofNat'_eq_mk_of_lt
import Cayley4.adj3Perm
import Cayley4.adj3Perm_gadget4_rev_ofNat
import Cayley4.adj3Pos0
import Cayley4.adj3Pos0_ofNat'_eq
import Cayley4.adj3Pos1
import Cayley4.adj3Pos1_ofNat'_eq
import Cayley4.adj3Pos2
import Cayley4.adj3Pos2_ofNat'_eq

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

theorem Adj3Eval_pair_ofNat_eq_swaps {n : ℕ} [NeZero (n - 2)] (hn5 : 5 ≤ n) (hn3 : 3 ≤ n)
  (start : ℕ) (hstart : 1 ≤ start) (hx : start + 2 < n) :
  let i0 : Fin (n - 2) := Fin.ofNat' (n - 2) (start - 1)
  let i1 : Fin (n - 2) := Fin.ofNat' (n - 2) start
  Adj3Eval n hn3 [i1, i0] =
    Equiv.swap (⟨start - 1, by omega⟩ : Fin n) (⟨start + 1, by omega⟩ : Fin n) *
    Equiv.swap (⟨start, by omega⟩ : Fin n) (⟨start + 2, by omega⟩ : Fin n) := by
    classical
    have hk0 : start - 1 < n - 2 := by
      omega
    have hk1 : start < n - 2 := by
      omega
    have hsub1 : start - 1 + 1 = start := Nat.sub_add_cancel hstart
    have hsub2 : start - 1 + 2 = start + 1 := by
      -- `simp` computes `a + 2 = (a + 1) + 1` definitionally
      calc
        start - 1 + 2 = (start - 1 + 1) + 1 := by
          simp [Nat.add_assoc]
        _ = start + 1 := by
          simp [hsub1, Nat.add_assoc]
    -- main gadget lemma, then rewrite the positions
    simpa [
        adj3Pos0_ofNat'_eq (n := n) (hn3 := hn3) (k := start - 1) (hk := hk0),
        adj3Pos1_ofNat'_eq (n := n) (hn3 := hn3) (k := start - 1) (hk := hk0),
        adj3Pos2_ofNat'_eq (n := n) (hn3 := hn3) (k := start - 1) (hk := hk0),
        adj3Pos2_ofNat'_eq (n := n) (hn3 := hn3) (k := start) (hk := hk1),
        hsub1, hsub2
      ] using
      (adj3Perm_gadget4_rev_ofNat (n := n) (hn5 := hn5) (hn3 := hn3)
        (start := start) (hstart := hstart) (hx := hx))
