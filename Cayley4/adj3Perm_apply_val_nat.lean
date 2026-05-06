import Mathlib
import Cayley4.adj3Perm
import Cayley4.adj3Perm_apply_val
import Cayley4.adj3Pos0
import Cayley4.adj3Pos0_val
import Cayley4.adj3Pos1
import Cayley4.adj3Pos1_val
import Cayley4.adj3Pos2
import Cayley4.adj3Pos2_val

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

theorem adj3Perm_apply_val_nat (n : ℕ) (hn3 : 3 ≤ n) (k : ℕ) (hk : k < n - 2) (u : ℕ) (hu : u < n) :
  let i : Fin (n - 2) := (⟨k, hk⟩ : Fin (n - 2))
  (adj3Perm n hn3 i (⟨u, hu⟩ : Fin n)).1 =
    (if u = k then k + 1 else if u = k + 1 then k + 2 else if u = k + 2 then k else u) := by
    classical
    -- eliminate the `let i := ⟨k,hk⟩` from the statement
    simp (config := {zeta := true})
  
    let i : Fin (n - 2) := (⟨k, hk⟩ : Fin (n - 2))
  
    have hperm := adj3Perm_apply_val n hn3 i (⟨u, hu⟩ : Fin n)
  
    -- the three positions are distinct (proved by comparing `.val`)
    have h10 : adj3Pos1 n hn3 i ≠ adj3Pos0 n hn3 i := by
      intro h
      have hval := congrArg Fin.val h
      have : k + 1 = k := by
        simpa [i, adj3Pos1_val, adj3Pos0_val] using hval
      have : Nat.succ k = k := by
        simpa [Nat.succ_eq_add_one] using this
      exact (Nat.succ_ne_self k) this
    have h20 : adj3Pos2 n hn3 i ≠ adj3Pos0 n hn3 i := by
      intro h
      have hval := congrArg Fin.val h
      have hk2 : k + 2 = k := by
        simpa [i, adj3Pos2_val, adj3Pos0_val] using hval
      have hlt : k < k + 2 := Nat.lt_add_of_pos_right (by decide : 0 < 2)
      have : k < k := by simpa [hk2] using hlt
      exact (Nat.lt_irrefl k) this
    have h21 : adj3Pos2 n hn3 i ≠ adj3Pos1 n hn3 i := by
      intro h
      have hval := congrArg Fin.val h
      have hk2 : k + 2 = k + 1 := by
        simpa [i, adj3Pos2_val, adj3Pos1_val] using hval
      have hlt : k + 1 < k + 2 := by
        -- (k+1) < (k+1)+1 = k+2
        simpa [Nat.succ_eq_add_one, Nat.add_assoc] using Nat.lt_succ_self (k + 1)
      have : k + 1 < k + 1 := by simpa [hk2] using hlt
      exact (Nat.lt_irrefl (k + 1)) this
  
    by_cases h0 : u = k
    · have hx0 : (⟨u, hu⟩ : Fin n) = adj3Pos0 n hn3 i := by
        apply Fin.ext
        simpa [i, adj3Pos0_val, h0]
      rw [hperm]
      simp [hx0, adj3Pos0_val, adj3Pos1_val, adj3Pos2_val, i]
      simp [h0]
    · by_cases h1 : u = k + 1
      · have hx0 : (⟨u, hu⟩ : Fin n) ≠ adj3Pos0 n hn3 i := by
          intro hx
          have : u = k := by
            have hval := congrArg Fin.val hx
            simpa [i, adj3Pos0_val] using hval
          exact h0 this
        have hx1 : (⟨u, hu⟩ : Fin n) = adj3Pos1 n hn3 i := by
          apply Fin.ext
          simpa [i, adj3Pos1_val, h1]
        rw [hperm]
        simp [hx0, hx1, h10, h20, h21, adj3Pos0_val, adj3Pos1_val, adj3Pos2_val, i]
        simp [h0, h1]
      · by_cases h2 : u = k + 2
        · have hx0 : (⟨u, hu⟩ : Fin n) ≠ adj3Pos0 n hn3 i := by
            intro hx
            have : u = k := by
              have hval := congrArg Fin.val hx
              simpa [i, adj3Pos0_val] using hval
            exact h0 this
          have hx1 : (⟨u, hu⟩ : Fin n) ≠ adj3Pos1 n hn3 i := by
            intro hx
            have : u = k + 1 := by
              have hval := congrArg Fin.val hx
              simpa [i, adj3Pos1_val] using hval
            exact h1 this
          have hx2 : (⟨u, hu⟩ : Fin n) = adj3Pos2 n hn3 i := by
            apply Fin.ext
            simpa [i, adj3Pos2_val, h2]
          rw [hperm]
          simp [hx0, hx1, hx2, h10, h20, h21, adj3Pos0_val, adj3Pos1_val, adj3Pos2_val, i]
          simp [h0, h1, h2]
        · have hx0 : (⟨u, hu⟩ : Fin n) ≠ adj3Pos0 n hn3 i := by
            intro hx
            have : u = k := by
              have hval := congrArg Fin.val hx
              simpa [i, adj3Pos0_val] using hval
            exact h0 this
          have hx1 : (⟨u, hu⟩ : Fin n) ≠ adj3Pos1 n hn3 i := by
            intro hx
            have : u = k + 1 := by
              have hval := congrArg Fin.val hx
              simpa [i, adj3Pos1_val] using hval
            exact h1 this
          have hx2 : (⟨u, hu⟩ : Fin n) ≠ adj3Pos2 n hn3 i := by
            intro hx
            have : u = k + 2 := by
              have hval := congrArg Fin.val hx
              simpa [i, adj3Pos2_val] using hval
            exact h2 this
          rw [hperm]
          simp [hx0, hx1, hx2]
          simp [h0, h1, h2]
