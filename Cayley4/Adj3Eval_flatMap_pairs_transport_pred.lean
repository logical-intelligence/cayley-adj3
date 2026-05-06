import Mathlib
import Cayley4.Basic
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_flatMap_pairs_transport_pred_val
import Cayley4.Adj3Word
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

theorem Adj3Eval_flatMap_pairs_transport_pred {n : ℕ} [NeZero (n - 2)] (hn5 : 5 ≤ n) (hn3 : 3 ≤ n) (start len : ℕ)
  (hstart : 1 ≤ start) (hx : start + 2 * len < n) :
  let wNat : List ℕ := (List.range' start len 2).flatMap (fun e => [e, e - 1])
  let w : Adj3Word n := wNat.map (fun j => Fin.ofNat' (n - 2) j)
  (Adj3Eval n hn3 w) (⟨start + 2 * len - 1, by omega⟩ : Fin n) = (⟨start - 1, by omega⟩ : Fin n) := by
    classical
    dsimp
    apply Fin.ext
    have hxpred : start + 2 * len - 1 < n := by
      omega
    -- reduce RHS value
    simp
    -- use axiom for the Nat value
    simpa using
      (Adj3Eval_flatMap_pairs_transport_pred_val (n := n) (hn5 := hn5) (hn3 := hn3)
        (start := start) (len := len) (hstart := hstart) (hx := hx) (hxpred := hxpred))
