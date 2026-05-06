import Mathlib
import Cayley4.Basic
import Cayley4.Fin_ofNat'_eq_mk_of_lt
import Cayley4.adj3Perm
import Cayley4.adj3Perm_apply_pos2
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

theorem adj3Perm_ofNat_apply_add2 {n : ℕ} [NeZero (n - 2)] (hn3 : 3 ≤ n) (start : ℕ) (hx : start + 2 < n) :
  let i : Fin (n - 2) := Fin.ofNat' (n - 2) start
  adj3Perm n hn3 i (⟨start + 2, hx⟩ : Fin n) =
    (⟨start, lt_of_le_of_lt (Nat.le_add_right start 2) hx⟩ : Fin n) := by
    classical
    dsimp
    have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 3) hn3
    have hstart : start < n - 2 := by
      have hx' : start + 2 < (n - 2) + 2 := by
        simpa [Nat.sub_add_cancel hn2] using hx
      exact (Nat.add_lt_add_iff_right).1 hx'
    have hi : (Fin.ofNat' (n - 2) start) = (⟨start, hstart⟩ : Fin (n - 2)) := by
      simpa using (Fin_ofNat'_eq_mk_of_lt (m := n - 2) start hstart)
    rw [hi]
    have hpos2 : (⟨start + 2, hx⟩ : Fin n) = adj3Pos2 n hn3 (⟨start, hstart⟩ : Fin (n - 2)) := by
      ext
      simp [adj3Pos2]
    have hpos0 : (⟨start, lt_of_le_of_lt (Nat.le_add_right start 2) hx⟩ : Fin n) =
        adj3Pos0 n hn3 (⟨start, hstart⟩ : Fin (n - 2)) := by
      ext
      simp [adj3Pos0]
    rw [hpos2, hpos0]
    simpa using (adj3Perm_apply_pos2 n hn3 (⟨start, hstart⟩ : Fin (n - 2)))
