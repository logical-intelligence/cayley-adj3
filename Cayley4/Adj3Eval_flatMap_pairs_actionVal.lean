import Mathlib
import Cayley4.Basic
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_append
import Cayley4.Adj3Eval_append_apply
import Cayley4.Adj3Eval_cons
import Cayley4.Adj3Eval_nil
import Cayley4.Adj3Eval_pair
import Cayley4.Adj3Eval_pair_ofNat_actionVal
import Cayley4.Adj3Eval_pair_ofNat_apply_add1
import Cayley4.Adj3Eval_pair_ofNat_apply_add2
import Cayley4.Adj3Eval_pair_ofNat_apply_start
import Cayley4.Adj3Eval_pair_ofNat_apply_startm1
import Cayley4.Adj3Eval_pair_ofNat_fix_of_lt_or_gt
import Cayley4.Adj3Word
import Cayley4.Fin_ofNat'_eq_mk_of_lt
import Cayley4.adj3Perm
import Cayley4.adj3Perm_apply_of_ne
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.flatMapPairsActionVal
import Cayley4.flatMapPairsActionVal_succ
import Cayley4.flatMapPairsActionVal_zero
import Cayley4.pairActionVal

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

theorem Adj3Eval_flatMap_pairs_actionVal {n : ℕ} [NeZero (n - 2)] (hn5 : 5 ≤ n) (hn3 : 3 ≤ n) (start len t : ℕ)
  (hstart : 1 ≤ start) (hx : start + 2 * len < n) (ht : t < n) :
  let wNat : List ℕ := (List.range' start len 2).flatMap (fun e => [e, e - 1])
  let w : Adj3Word n := wNat.map (fun j => Fin.ofNat' (n - 2) j)
  ((Adj3Eval n hn3 w) (⟨t, ht⟩ : Fin n)).1 = flatMapPairsActionVal start len t := by
    classical
    induction len generalizing start t with
    | zero =>
        simp [flatMapPairsActionVal_zero, Adj3Eval_nil]
    | succ len ih =>
        -- unfold the let-bindings defining the word, and simplify the `range'` step
        simp [List.range'_succ, List.flatMap, List.map_append, List.append_assoc]
  
        -- name the tail word (corresponding to `(start+2, len)`)
        set wTail : Adj3Word n :=
          (List.map ((List.map fun j => Fin.ofNat' (n - 2) j) ∘ fun e => [e, e - 1])
              (List.range' (start + 2) len 2)).flatten with hwTail
  
        -- rewrite the word as a prefix-append for applying `Adj3Eval_append_apply`
        change
            ((Adj3Eval n hn3
                  ([Fin.ofNat' (n - 2) start, Fin.ofNat' (n - 2) (start - 1)] ++ wTail))
                (⟨t, ht⟩ : Fin n)).1 =
              flatMapPairsActionVal start (len + 1) t
  
        -- inductive hypothesis for the tail
        have hstartTail : 1 ≤ start + 2 := le_trans hstart (Nat.le_add_right start 2)
        have hxTail : (start + 2) + 2 * len < n := by
          omega
        have htail : ((Adj3Eval n hn3 wTail) (⟨t, ht⟩ : Fin n)).1 = flatMapPairsActionVal (start + 2) len t := by
          -- instantiate the IH at `start+2` and unfold `List.flatMap` to match `wTail`
          simpa [hwTail, List.flatMap] using (ih (start := start + 2) (t := t) hstartTail hxTail ht)
  
        -- abbreviate `y = tail-action`
        set y : Fin n := (Adj3Eval n hn3 wTail) (⟨t, ht⟩ : Fin n) with hy
        have hy1 : y.1 = flatMapPairsActionVal (start + 2) len t := by
          simpa [y] using htail
  
        -- compute the action of the prefix using the given axiom
        have hxstart2 : start + 2 < n := by
          omega
  
        have hprefix :
            ((Adj3Eval n hn3 [Fin.ofNat' (n - 2) start, Fin.ofNat' (n - 2) (start - 1)]) y).1 =
              pairActionVal start y.1 := by
          simpa [Fin.eta] using
            (Adj3Eval_pair_ofNat_actionVal (n := n) (hn5 := hn5) (hn3 := hn3)
              (start := start) (t := y.1) (hstart := hstart) (hx := hxstart2) (ht := y.isLt))
  
        -- apply append evaluation, then substitute the IH and close with `flatMapPairsActionVal_succ`
        have happly :
            ((Adj3Eval n hn3
                  ([Fin.ofNat' (n - 2) start, Fin.ofNat' (n - 2) (start - 1)] ++ wTail))
                (⟨t, ht⟩ : Fin n)).1 =
              ((Adj3Eval n hn3 [Fin.ofNat' (n - 2) start, Fin.ofNat' (n - 2) (start - 1)])
                ((Adj3Eval n hn3 wTail) (⟨t, ht⟩ : Fin n))).1 := by
          simpa using
            congrArg Fin.val
              (Adj3Eval_append_apply (n := n) (hn3 := hn3)
                (w1 := [Fin.ofNat' (n - 2) start, Fin.ofNat' (n - 2) (start - 1)])
                (w2 := wTail) (x := (⟨t, ht⟩ : Fin n)))
  
        calc
          ((Adj3Eval n hn3
                ([Fin.ofNat' (n - 2) start, Fin.ofNat' (n - 2) (start - 1)] ++ wTail))
              (⟨t, ht⟩ : Fin n)).1
              = ((Adj3Eval n hn3 [Fin.ofNat' (n - 2) start, Fin.ofNat' (n - 2) (start - 1)]) y).1 := by
                  simpa [hy] using happly
          _ = pairActionVal start y.1 := hprefix
          _ = pairActionVal start (flatMapPairsActionVal (start + 2) len t) := by
                simpa [hy1]
          _ = flatMapPairsActionVal start (Nat.succ len) t := by
                simpa using (flatMapPairsActionVal_succ start len t hstart).symm
