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

theorem adj3Perm_gadget4_rev_ofNat {n : ℕ} [NeZero (n - 2)] (hn5 : 5 ≤ n) (hn3 : 3 ≤ n)
  (start : ℕ) (hstart : 1 ≤ start) (hx : start + 2 < n) :
  let i0 : Fin (n - 2) := Fin.ofNat' (n - 2) (start - 1)
  let i1 : Fin (n - 2) := Fin.ofNat' (n - 2) start
  let p0 : Fin n := adj3Pos0 n hn3 i0
  let p1 : Fin n := adj3Pos1 n hn3 i0
  let p2 : Fin n := adj3Pos2 n hn3 i0
  let p3 : Fin n := adj3Pos2 n hn3 i1
  Adj3Eval n hn3 [i1, i0] = Equiv.swap p0 p2 * Equiv.swap p1 p3 := by
    classical
    have hi : start - 1 < n - 3 := by
      omega
    let i : Fin (n - 3) := ⟨start - 1, hi⟩
    have hk0 : start - 1 < n - 2 := by
      have : start - 1 < n - 3 := hi
      omega
    have hk1 : start < n - 2 := by
      have : start - 1 < n - 3 := hi
      omega
    have eq0 : (Fin.ofNat' (n - 2) (start - 1)) = (⟨start - 1, hk0⟩ : Fin (n - 2)) := by
      simpa using (Fin_ofNat'_eq_mk_of_lt (m := n - 2) (k := start - 1) hk0)
    have eq1 : (Fin.ofNat' (n - 2) start) = (⟨start, hk1⟩ : Fin (n - 2)) := by
      simpa using (Fin_ofNat'_eq_mk_of_lt (m := n - 2) (k := start) hk1)
    have h := adj3Perm_gadget4_rev n hn3 hn5 i
    simpa [eq0, eq1, i, Nat.sub_add_cancel hstart] using h
