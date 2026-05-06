import Mathlib
import Cayley4.Adj3Diameter
import Cayley4.Adj3Eval
import Cayley4.Adj3Length
import Cayley4.Adj3Length_ge_potential
import Cayley4.Adj3Word
import Cayley4.D
import Cayley4.EvenSort_exists
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.ceilHalf
import Cayley4.exists_alt_potential_eq_floor
import Cayley4.leftInvCount
import Cayley4.potential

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

theorem Adj3Diameter_ge_D_via_potential (n : ℕ) (hn3 : 3 ≤ n) : D n ≤ Adj3Diameter n hn3 := by
    classical
    -- pick an even permutation attaining potential = D n
    rcases exists_alt_potential_eq_floor n hn3 with ⟨g, hgpot⟩
    -- use EvenSort_exists on g⁻¹ to get a word evaluating to g
    rcases EvenSort_exists n hn3 (g⁻¹) with ⟨w, hw1, hwlen⟩
    have hwEval : Adj3Eval n hn3 w = (g : Equiv.Perm (Fin n)) := by
      have := congrArg (fun x => (g : Equiv.Perm (Fin n)) * x) hw1
      simpa [mul_assoc] using this
    have hreach : ∃ w' : Adj3Word n, Adj3Eval n hn3 w' = (g : Equiv.Perm (Fin n)) := by
      exact ⟨w, hwEval⟩
    have hpot_le :
        potential n (g : Equiv.Perm (Fin n)) ≤ Adj3Length n hn3 (g : Equiv.Perm (Fin n)) :=
      Adj3Length_ge_potential n hn3 (g : Equiv.Perm (Fin n)) hreach
    have hD_le_len : D n ≤ Adj3Length n hn3 (g : Equiv.Perm (Fin n)) := by
      simpa [D, hgpot] using hpot_le
    have hlen_le_diam : Adj3Length n hn3 (g : Equiv.Perm (Fin n)) ≤ Adj3Diameter n hn3 := by
      -- g belongs to the finset over which we take the supremum
      simpa [Adj3Diameter] using
        (Finset.le_sup (s := (Finset.univ : Finset (alternatingGroup (Fin n))))
          (f := fun x => Adj3Length n hn3 (x : Equiv.Perm (Fin n))) (b := g) (by simp))
    exact le_trans hD_le_len hlen_le_diam
