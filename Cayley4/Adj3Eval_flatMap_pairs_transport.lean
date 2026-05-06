import Mathlib
import Cayley4.Basic
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_append
import Cayley4.Adj3Eval_append_apply
import Cayley4.Adj3Eval_cons
import Cayley4.Adj3Eval_flatMap_pairs_actionVal
import Cayley4.Adj3Eval_nil
import Cayley4.Adj3Eval_pair
import Cayley4.Adj3Eval_pair_ofNat_apply_add2
import Cayley4.Adj3Word
import Cayley4.Fin_ofNat'_eq_mk_of_lt
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.flatMapPairsActionVal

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

theorem Adj3Eval_flatMap_pairs_transport {n : ℕ} [NeZero (n - 2)] (hn5 : 5 ≤ n) (hn3 : 3 ≤ n) (start len : ℕ)
  (hstart : 1 ≤ start) (hx : start + 2 * len < n) :
  let wNat : List ℕ := (List.range' start len 2).flatMap (fun e => [e, e - 1])
  let w : Adj3Word n := wNat.map (fun j => Fin.ofNat' (n - 2) j)
  (Adj3Eval n hn3 w) (⟨start + 2 * len, hx⟩ : Fin n) =
    (⟨start, lt_of_le_of_lt (Nat.le_add_right start (2 * len)) hx⟩ : Fin n) := by
    classical
    -- reduce to equality of values
    ext
    -- use the actionVal computation at t = start + 2*len
    have hact :=
      Adj3Eval_flatMap_pairs_actionVal (n := n) (hn5 := hn5) (hn3 := hn3)
        (start := start) (len := len) (t := start + 2 * len)
        (hstart := hstart) (hx := hx) (ht := hx)
    -- hact gives the value of the permutation on the underlying Nat
    -- now simplify the defining `if` of `flatMapPairsActionVal`
    simpa [flatMapPairsActionVal] using hact
