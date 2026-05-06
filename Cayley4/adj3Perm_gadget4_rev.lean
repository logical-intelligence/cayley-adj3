import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_cons
import Cayley4.Adj3Eval_nil
import Cayley4.Adj3Eval_singleton
import Cayley4.Adj3Word
import Cayley4.adj3Perm
import Cayley4.adj3Perm_apply_of_ne
import Cayley4.adj3Perm_apply_pos0
import Cayley4.adj3Perm_apply_pos1
import Cayley4.adj3Perm_apply_pos2
import Cayley4.adj3Pos0
import Cayley4.adj3Pos0_ne_adj3Pos1
import Cayley4.adj3Pos0_ne_adj3Pos2
import Cayley4.adj3Pos1
import Cayley4.adj3Pos1_ne_adj3Pos2
import Cayley4.adj3Pos2
import Cayley4.adj3Pos_succ_eq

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

theorem adj3Perm_gadget4_rev (n : ℕ) (hn : 3 ≤ n) (hn5 : 5 ≤ n) (i : Fin (n - 3)) :
  let i0 : Fin (n - 2) := ⟨i.1, by
    have : i.1 < n - 3 := i.isLt
    omega⟩
  let i1 : Fin (n - 2) := ⟨i.1 + 1, by
    have : i.1 < n - 3 := i.isLt
    omega⟩
  let p0 : Fin n := adj3Pos0 n hn i0
  let p1 : Fin n := adj3Pos1 n hn i0
  let p2 : Fin n := adj3Pos2 n hn i0
  let p3 : Fin n := adj3Pos2 n hn i1
  Adj3Eval n hn [i1, i0] = Equiv.swap p0 p2 * Equiv.swap p1 p3 := by
    classical
    -- evaluate the word of length 2
    simp [Adj3Eval_cons, Adj3Eval_singleton, Adj3Eval_nil, mul_assoc]
  
    -- introduce names for the two adjacent indices and the four key positions
    set i0 : Fin (n - 2) := ⟨i.1, by
      have : i.1 < n - 3 := i.isLt
      omega⟩ with hi0
    set i1 : Fin (n - 2) := ⟨i.1 + 1, by
      have : i.1 < n - 3 := i.isLt
      omega⟩ with hi1
    set p0 : Fin n := adj3Pos0 n hn i0 with hp0
    set p1 : Fin n := adj3Pos1 n hn i0 with hp1
    set p2 : Fin n := adj3Pos2 n hn i0 with hp2
    set p3 : Fin n := adj3Pos2 n hn i1 with hp3
  
    -- relate the overlapping positions of the two adjacent gadgets
    have hsucc : adj3Pos1 n hn i0 = adj3Pos0 n hn i1 ∧ adj3Pos2 n hn i0 = adj3Pos1 n hn i1 := by
      simpa [hi0, hi1] using (adj3Pos_succ_eq n hn5 hn i)
    have hp1i1 : p1 = adj3Pos0 n hn i1 := hp1.trans hsucc.1
    have hp2i1 : p2 = adj3Pos1 n hn i1 := hp2.trans hsucc.2
  
    -- distinctness relations we will need
    have hp0p1 : p0 ≠ p1 := by
      simpa [hp0, hp1] using (adj3Pos0_ne_adj3Pos1 n hn i0)
    have hp0p2 : p0 ≠ p2 := by
      simpa [hp0, hp2] using (adj3Pos0_ne_adj3Pos2 n hn i0)
    have hp1p2 : p1 ≠ p2 := by
      simpa [hp1, hp2] using (adj3Pos1_ne_adj3Pos2 n hn i0)
  
    have hp1p3 : p1 ≠ p3 := by
      have h := adj3Pos0_ne_adj3Pos2 n hn i1
      simpa [hp1i1.symm, hp3.symm] using h
    have hp2p3 : p2 ≠ p3 := by
      have h := adj3Pos1_ne_adj3Pos2 n hn i1
      simpa [hp2i1.symm, hp3.symm] using h
  
    -- the remaining non-overlap: p0 ≠ p3
    have hp0p3 : p0 ≠ p3 := by
      intro h
      have hnat : (p0 : ℕ) = (p3 : ℕ) := congrArg (fun x : Fin n => (x : ℕ)) h
      have hEq : i.1 = i.1 + 1 + 2 := by
        -- unfold to underlying naturals
        simpa [hp0, hp3, adj3Pos0, adj3Pos2, hi0, hi1, Nat.add_assoc] using hnat
      have hlt : i.1 < i.1 + 1 + 2 := by omega
      exact (Nat.ne_of_lt hlt) hEq
  
    -- compute the action of the relevant permutations on the four special points
    have h_i0_p0 : adj3Perm n hn i0 p0 = p1 := by
      simpa [hp0, hp1] using (adj3Perm_apply_pos0 n hn i0)
    have h_i0_p1 : adj3Perm n hn i0 p1 = p2 := by
      simpa [hp1, hp2] using (adj3Perm_apply_pos1 n hn i0)
    have h_i0_p2 : adj3Perm n hn i0 p2 = p0 := by
      simpa [hp2, hp0] using (adj3Perm_apply_pos2 n hn i0)
  
    have h_i1_p1 : adj3Perm n hn i1 p1 = p2 := by
      simpa [hp1i1.symm, hp2i1.symm] using (adj3Perm_apply_pos0 n hn i1)
    have h_i1_p2 : adj3Perm n hn i1 p2 = p3 := by
      simpa [hp2i1.symm, hp3.symm] using (adj3Perm_apply_pos1 n hn i1)
    have h_i1_p3 : adj3Perm n hn i1 p3 = p1 := by
      simpa [hp3.symm, hp1i1.symm] using (adj3Perm_apply_pos2 n hn i1)
  
    have h_i1_p0 : adj3Perm n hn i1 p0 = p0 := by
      refine adj3Perm_apply_of_ne n hn i1 p0 ?_ ?_ ?_
      · simpa [hp1i1.symm] using hp0p1
      · simpa [hp2i1.symm] using hp0p2
      · simpa [hp3.symm] using hp0p3
  
    have h_i0_p3 : adj3Perm n hn i0 p3 = p3 := by
      refine adj3Perm_apply_of_ne n hn i0 p3 ?_ ?_ ?_
      · simpa [hp0] using hp0p3.symm
      · simpa [hp1] using hp1p3.symm
      · simpa [hp2] using hp2p3.symm
  
    -- now compare pointwise
    ext j
    by_cases hj0 : j = p0
    · subst hj0
      simp [Equiv.Perm.mul_apply, h_i0_p0, h_i1_p1, Equiv.swap_apply_of_ne_of_ne, hp0p1, hp0p3,
        hp0p2]
    · by_cases hj2 : j = p2
      · subst hj2
        simp [Equiv.Perm.mul_apply, h_i0_p2, h_i1_p0, Equiv.swap_apply_of_ne_of_ne, hp1p2.symm,
          hp2p3, hp0p2]
      · by_cases hj1 : j = p1
        · subst hj1
          simp [Equiv.Perm.mul_apply, h_i0_p1, h_i1_p2, Equiv.swap_apply_of_ne_of_ne, hp0p3.symm,
            hp2p3.symm, hp0p2, hp0p1]
        · by_cases hj3 : j = p3
          · subst hj3
            simp [Equiv.Perm.mul_apply, h_i0_p3, h_i1_p3, Equiv.swap_apply_of_ne_of_ne, hp0p1.symm,
              hp1p2, hp0p2]
          ·
            have hj0' : j ≠ adj3Pos0 n hn i0 := by simpa [hp0] using hj0
            have hj1' : j ≠ adj3Pos1 n hn i0 := by simpa [hp1] using hj1
            have hj2' : j ≠ adj3Pos2 n hn i0 := by simpa [hp2] using hj2
            have hfix0 : adj3Perm n hn i0 j = j :=
              adj3Perm_apply_of_ne n hn i0 j hj0' hj1' hj2'
  
            have hj0i1 : j ≠ adj3Pos0 n hn i1 := by simpa [hp1i1] using hj1
            have hj1i1 : j ≠ adj3Pos1 n hn i1 := by simpa [hp2i1] using hj2
            have hj2i1 : j ≠ adj3Pos2 n hn i1 := by simpa [hp3] using hj3
            have hfix1 : adj3Perm n hn i1 j = j :=
              adj3Perm_apply_of_ne n hn i1 j hj0i1 hj1i1 hj2i1
  
            have hswap13 : Equiv.swap p1 p3 j = j :=
              Equiv.swap_apply_of_ne_of_ne hj1 hj3
            have hswap02 : Equiv.swap p0 p2 j = j :=
              Equiv.swap_apply_of_ne_of_ne hj0 hj2
  
            simp [Equiv.Perm.mul_apply, hfix0, hfix1, hswap13, hswap02]
