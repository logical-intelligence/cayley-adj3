import Mathlib
import Cayley4.Basic
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_append
import Cayley4.Adj3Eval_append_apply
import Cayley4.Adj3Eval_cons
import Cayley4.Adj3Eval_nil
import Cayley4.Adj3Eval_singleton
import Cayley4.Adj3Word
import Cayley4.Fin_ofNat'_eq_mk_of_lt
import Cayley4.adj3Perm
import Cayley4.adj3Perm_apply_of_ne
import Cayley4.adj3Perm_ofNat_apply_add2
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

theorem Adj3Eval_range2_transport {n : ℕ} [NeZero (n - 2)] (hn3 : 3 ≤ n) (start len : ℕ)
  (hx : start + 2 * len < n) :
  let w : Adj3Word n := (List.range' start len 2).map (fun j => Fin.ofNat' (n - 2) j)
  (Adj3Eval n hn3 w) (⟨start + 2 * len, hx⟩ : Fin n) =
    (⟨start, lt_of_le_of_lt (Nat.le_add_right start (2 * len)) hx⟩ : Fin n) := by
    classical
    revert start
    induction len with
    | zero =>
        intro start hx
        dsimp
        -- `range' start 0 2 = []` and `Adj3Eval` of `[]` is `1`
        apply Fin.ext
        simp [Adj3Eval_nil]
    | succ k ih =>
        intro start hx
        dsimp
        -- define the tail word
        let wtail : Adj3Word n :=
          (List.range' (start + 2) k 2).map (fun j => Fin.ofNat' (n - 2) j)
        have hx' : (start + 2) + 2 * k < n := by
          simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hx
        have htail :
            (Adj3Eval n hn3 wtail) (⟨(start + 2) + 2 * k, hx'⟩ : Fin n)
              =
              (⟨start + 2,
                  lt_of_le_of_lt (Nat.le_add_right (start + 2) (2 * k)) hx'⟩ : Fin n) := by
          simpa [wtail] using (ih (start := start + 2) (hx := hx'))
        have hw :
            (List.range' start (Nat.succ k) 2).map (fun j => Fin.ofNat' (n - 2) j)
              = (Fin.ofNat' (n - 2) start) :: wtail := by
          simp [wtail, List.range'_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        have hfin :
            (⟨start + 2 * Nat.succ k, hx⟩ : Fin n) = (⟨(start + 2) + 2 * k, hx'⟩ : Fin n) := by
          ext
          simp [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        have htail' :
            (Adj3Eval n hn3 wtail) (⟨start + 2 * Nat.succ k, hx⟩ : Fin n)
              =
              (⟨start + 2,
                  lt_of_le_of_lt (Nat.le_add_right (start + 2) (2 * k)) hx'⟩ : Fin n) := by
          calc
            (Adj3Eval n hn3 wtail) (⟨start + 2 * Nat.succ k, hx⟩ : Fin n)
                = (Adj3Eval n hn3 wtail) (⟨(start + 2) + 2 * k, hx'⟩ : Fin n) := by
                    simpa using congrArg (fun z => (Adj3Eval n hn3 wtail) z) hfin
            _ = _ := htail
        -- evaluate the whole word
        rw [hw]
        simp [Adj3Eval_cons, Equiv.Perm.mul_apply]
        -- substitute the tail evaluation
        rw [htail']
        -- deduce `start + 2 < n` from `hx`
        have hle2 : 2 ≤ 2 * Nat.succ k := by
          have h1 : 1 ≤ Nat.succ k := Nat.succ_le_succ (Nat.zero_le k)
          simpa using (Nat.mul_le_mul_left 2 h1)
        have hle : start + 2 ≤ start + 2 * Nat.succ k := Nat.add_le_add_left hle2 start
        have h2 : start + 2 < n := lt_of_le_of_lt hle hx
        have hhead :
            adj3Perm n hn3 (Fin.ofNat' (n - 2) start) (⟨start + 2, h2⟩ : Fin n)
              = (⟨start, lt_of_le_of_lt (Nat.le_add_right start 2) h2⟩ : Fin n) := by
          simpa using
            (adj3Perm_ofNat_apply_add2 (n := n) (hn3 := hn3) (start := start) (hx := h2))
        -- finish by proof-irrelevance of `Fin`
        apply Fin.ext
        have jEq :
            (⟨start + 2,
                  lt_of_le_of_lt (Nat.le_add_right (start + 2) (2 * k)) hx'⟩ : Fin n)
              = (⟨start + 2, h2⟩ : Fin n) := by
          ext
          rfl
        -- reduce to the underlying `Nat` equality provided by `hhead`
        simpa [jEq] using congrArg Fin.val hhead
