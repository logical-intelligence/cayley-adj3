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

theorem Adj3Eval_pair_ofNat_apply_startm1 {n : ℕ} [NeZero (n - 2)] (hn5 : 5 ≤ n) (hn3 : 3 ≤ n)
  (start : ℕ) (hstart : 1 ≤ start) (hx : start + 2 < n) :
  let i0 : Fin (n - 2) := Fin.ofNat' (n - 2) (start - 1)
  let i1 : Fin (n - 2) := Fin.ofNat' (n - 2) start
  (Adj3Eval n hn3 [i1, i0]) (⟨start - 1, by omega⟩ : Fin n) = (⟨start + 1, by omega⟩ : Fin n) := by
    classical
    dsimp
    apply Fin.ext
    have ht : start - 1 < n := by
      omega
    have hact :=
        (Adj3Eval_pair_ofNat_actionVal (n := n) (hn5 := hn5) (hn3 := hn3)
          (start := start) (t := start - 1) hstart hx ht)
    dsimp at hact
    have hin : (⟨start - 1, by omega⟩ : Fin n) = ⟨start - 1, ht⟩ := by
      ext
      rfl
    -- rewrite the input `Fin` to match `hact`
    rw [hin]
    have hpa : pairActionVal start (start - 1) = start + 1 := by
      have h1 : start - 1 ≠ start + 2 := by omega
      have h2 : start - 1 ≠ start + 1 := by omega
      have h3 : start - 1 ≠ start := by omega
      simp [pairActionVal, h1, h2, h3]
    -- finish using the action-value computation
    simpa [hpa] using hact
