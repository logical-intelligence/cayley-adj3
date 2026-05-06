import Mathlib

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

def GadgetGWordNat (n : ℕ) (hn5 : 5 ≤ n) (s : Fin (n - 3)) : List ℕ :=
  if hnEven : n % 2 = 0 then
    let c : ℕ := if s.1 % 2 = 0 then s.1 else s.1 + 1
    let x : ℕ := if s.1 % 2 = 1 then c else c + 1
    let seg1 : List ℕ := List.range' 0 (c / 2 + 1) 2
    let seg3 : List ℕ := List.range' 0 (c / 2) 2
    let len4 : ℕ := if h : c + 1 ≤ n - 3 then (n - 3 - (c + 1)) / 2 + 1 else 0
    let jList : List ℕ := List.range' (c + 1) len4 2
    let seg4 : List ℕ := jList.flatMap (fun j => [j, j - 1])
    seg1 ++ (x :: seg3) ++ seg4
  else
    let c : ℕ := if s.1 % 2 = 0 then s.1 + 1 else s.1
    let x : ℕ := if s.1 % 2 = 0 then c else c + 1
    let len1 : ℕ := (c - 1) / 2
    let kList : List ℕ := List.range' 1 len1 2
    let seg1 : List ℕ := kList.flatMap (fun k => [k, k - 1])
    let len2 : ℕ := if h : c + 1 ≤ n - 3 then (n - 3 - (c + 1)) / 2 + 1 else 0
    let eList : List ℕ := List.range' (c + 1) len2 2
    let seg5 : List ℕ := eList.flatMap (fun e => [e, e - 1])
    seg1 ++ [c, x, c - 1] ++ seg5
