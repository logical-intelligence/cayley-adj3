import Mathlib
import Cayley4.badBase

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

theorem badBase_apply_of_ge_two (n : ℕ) (hn3 : 3 ≤ n) (j : Fin n) (hj : 2 ≤ j.1) :
  (badBase n (by omega) j).1 = j.1 - 2 := by
    classical
    have hn2 : 2 ≤ n := by omega
    haveI : NeZero n := ⟨by omega⟩
    -- unfold and simplify to the explicit formula
    simp [badBase, hn2, Equiv.Perm.mul_apply]
    -- name the swapped points
    set p : Fin n := ⟨n - 2, by omega⟩
    set q : Fin n := ⟨n - 1, by omega⟩
    change ((Equiv.swap p q) (j + (-2 : Fin n))).val = j.val - 2
    -- abbreviate the shifted point
    set x : Fin n := j + (-2 : Fin n)
  
    have h2n : (2 : ℕ) < n := by omega
    have hmod : (2 % n) = 2 := Nat.mod_eq_of_lt h2n
  
    have htwo_le : (2 : Fin n) ≤ j := by
      refine (Fin.le_iff_val_le_val).2 ?_
      -- goal is `((2 : Fin n).val) ≤ j.val`, but this is `2 % n ≤ j.val`
      simpa [Fin.val_natCast, hmod] using hj
  
    have hxval : x.val = j.val - 2 := by
      have hsub : (j - (2 : Fin n)).val = j.val - 2 := by
        -- no wrap since `2 ≤ j`
        simpa [Fin.val_natCast, hmod] using (Fin.sub_val_of_le htwo_le)
      -- rewrite `x = j + (-2)` as `j - 2`
      simpa [x, sub_eq_add_neg] using hsub
  
    have hxle : x.val ≤ n - 3 := by
      have : j.val - 2 ≤ n - 3 := by omega
      simpa [hxval] using this
  
    have hxp : x ≠ p := by
      intro h
      have hv : x.val = p.val := congrArg Fin.val h
      have hv' : x.val = n - 2 := by simpa [p] using hv
      have hxlt : x.val < n - 2 := by omega
      exact (ne_of_lt hxlt) hv'
  
    have hxq : x ≠ q := by
      intro h
      have hv : x.val = q.val := congrArg Fin.val h
      have hv' : x.val = n - 1 := by simpa [q] using hv
      have hxlt : x.val < n - 1 := by omega
      exact (ne_of_lt hxlt) hv'
  
    have hswap : Equiv.swap p q x = x :=
      Equiv.swap_apply_of_ne_of_ne hxp hxq
  
    -- the swap does nothing, so we just read off the value of the shift
    calc
      ((Equiv.swap p q) x).val = x.val := by simpa [hswap]
      _ = j.val - 2 := hxval
