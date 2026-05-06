import Mathlib
import Cayley4.Basic
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_pair_ofNat_actionVal
import Cayley4.Adj3Word
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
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

theorem Adj3Eval_pair_ofNat_apply_start {n : ℕ} [NeZero (n - 2)] (hn5 : 5 ≤ n) (hn3 : 3 ≤ n)
  (start : ℕ) (hstart : 1 ≤ start) (hx : start + 2 < n) :
  let i0 : Fin (n - 2) := Fin.ofNat' (n - 2) (start - 1)
  let i1 : Fin (n - 2) := Fin.ofNat' (n - 2) start
  (Adj3Eval n hn3 [i1, i0]) (⟨start, by omega⟩ : Fin n) = (⟨start + 2, hx⟩ : Fin n) := by
    classical
    dsimp
    have ht : start < n := by
      omega
    have hinput : (⟨start, by omega⟩ : Fin n) = (⟨start, ht⟩ : Fin n) := by
      ext
      rfl
    have hax :
        ((Adj3Eval n hn3 [Fin.ofNat' (n - 2) start, Fin.ofNat' (n - 2) (start - 1)])
            (⟨start, ht⟩ : Fin n)).1 = pairActionVal start start := by
      simpa [ht] using
        (Adj3Eval_pair_ofNat_actionVal (n := n) (hn5 := hn5) (hn3 := hn3)
          start start hstart hx ht)
    have hpa : pairActionVal start start = start + 2 := by
      have hne2 : (start : ℕ) ≠ start + 2 := by
        omega
      have hne1 : (start : ℕ) ≠ start + 1 := by
        omega
      simp [pairActionVal, hne2, hne1]
    apply Fin.ext
    calc
      ((Adj3Eval n hn3 [Fin.ofNat' (n - 2) start, Fin.ofNat' (n - 2) (start - 1)])
          (⟨start, by omega⟩ : Fin n)).1
          = pairActionVal start start := by
              simpa [hinput] using hax
      _ = start + 2 := hpa
  
