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

theorem gadget_c_odd_le (n : ℕ) (hn5 : 5 ≤ n) (hnOdd : n % 2 = 1) (s : Fin (n - 3)) :
  (let c : ℕ := if s.1 % 2 = 0 then s.1 + 1 else s.1
   c) ≤ n - 4 := by
    classical
    dsimp
    by_cases hs0 : s.1 % 2 = 0
    · -- even case
      have hn4 : 4 ≤ n := le_trans (by decide : 4 ≤ 5) hn5
      have hn3 : 3 ≤ n := le_trans (by decide : 3 ≤ 5) hn5
      have hsle : s.1 ≤ n - 4 := by
        -- convert `s.1 < n - 3` to `s.1 ≤ n - 4`
        have : s.1 < n - 3 := s.2
        -- rewrite `n - 3` as `(n - 4) + 1`
        have hrewrite : n - 3 = n - 4 + 1 := by
          -- should hold since 4 ≤ n
          omega
        --
        have : s.1 < n - 4 + 1 := by simpa [hrewrite] using s.2
        exact Nat.lt_succ_iff.mp this
      have hn4mod : (n - 4) % 2 = 1 := by
        have hn4modEq : (n - 4) % 2 = n % 2 := by
          have h := congrArg (fun t : ℕ => t % 2) (Nat.sub_add_cancel hn4)
          -- h : (n - 4 + 4) % 2 = n % 2
          -- simplify left side
          --
          simpa [Nat.add_mod, Nat.mod_mod] using h
        simpa [hn4modEq] using hnOdd
      have hsne : s.1 ≠ n - 4 := by
        intro hEq
        have : (n - 4) % 2 = 0 := by simpa [hEq] using hs0
        exact by
          -- contradiction between 0 and 1
          cases Nat.one_ne_zero (by simpa [hn4mod] using this.symm)
      have hslt : s.1 < n - 4 := lt_of_le_of_ne hsle hsne
      have hsucc : s.1 + 1 ≤ n - 4 := by
        -- succ_le_of_lt
        simpa [Nat.succ_eq_add_one] using (Nat.succ_le_of_lt hslt)
      simpa [hs0, if_pos hs0] using hsucc
    · -- odd case
      have hn4 : 4 ≤ n := le_trans (by decide : 4 ≤ 5) hn5
      have hsle : s.1 ≤ n - 4 := by
        have hrewrite : n - 3 = n - 4 + 1 := by
          omega
        have : s.1 < n - 4 + 1 := by simpa [hrewrite] using s.2
        exact Nat.lt_succ_iff.mp this
      simpa [hs0, if_neg hs0] using hsle
