import Mathlib
import Cayley4.GadgetGWordNat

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

lemma _h10209_mem_range'_iff {a len step k : ℕ} : k ∈ List.range' a len step ↔ ∃ i : ℕ, i < len ∧ k = a + i * step := by
  induction len generalizing a k with
  | zero =>
      simp [List.range']
  | succ len ih =>
      constructor
      · intro hk
        simp [List.range'] at hk
        rcases hk with rfl | hk
        · exact ⟨0, by omega, by simp⟩
        · rcases (ih.mp hk) with ⟨i, hi, rfl⟩
          refine ⟨i + 1, by omega, ?_⟩
          simp [Nat.add_assoc, Nat.succ_mul, Nat.add_left_comm, Nat.add_comm]
      · rintro ⟨i, hi, rfl⟩
        cases i with
        | zero =>
            simp [List.range']
        | succ i =>
            have hi' : i < len := by omega
            have ht : a + step + i * step ∈ List.range' (a + step) len step := by
              refine (ih.mpr ?_)
              refine ⟨i, hi', ?_⟩
              simp [Nat.add_assoc]
            have hEq : a + (i + 1) * step = a + step + i * step := by
              simp [Nat.add_assoc, Nat.succ_mul, Nat.add_left_comm, Nat.add_comm]
            have ht' : a + (i + 1) * step ∈ List.range' (a + step) len step := by
              simpa [hEq] using ht
            exact List.mem_cons_of_mem a ht'

theorem GadgetGWordNat_mem_lt (n : ℕ) (hn5 : 5 ≤ n) (s : Fin (n - 3)) :
  ∀ k : ℕ, k ∈ GadgetGWordNat n hn5 s → k < n - 2 := by
    classical
    intro k hk
    have hslt : (s.1 : ℕ) < n - 3 := s.isLt
    have hs1le : (s.1 : ℕ) + 1 ≤ n - 3 := Nat.succ_le_of_lt hslt
    by_cases hnEven : n % 2 = 0
    · have hs01 : (s.1 : ℕ) % 2 = 0 ∨ (s.1 : ℕ) % 2 = 1 := by
        simpa using (Nat.mod_two_eq_zero_or_one (s.1 : ℕ))
      cases hs01 with
      | inl hs0 =>
          have hk' : k ∈
              (List.range' 0 ((s.1 : ℕ) / 2 + 1) 2 ++
                (((s.1 : ℕ) + 1) :: List.range' 0 ((s.1 : ℕ) / 2) 2) ++
                  (List.range' ((s.1 : ℕ) + 1)
                      ((n - 3 - ((s.1 : ℕ) + 1)) / 2 + 1) 2).flatMap (fun j => [j, j - 1])) := by
            simpa [GadgetGWordNat, hnEven, hs0, hs1le] using hk
          rcases List.mem_append.mp hk' with hk12 | hk4
          · rcases List.mem_append.mp hk12 with hk1 | hk23
            · rcases (_h10209_mem_range'_iff.mp hk1) with ⟨i, hi, rfl⟩
              have hi' : i ≤ (s.1 : ℕ) / 2 := by omega
              have hmul : i * 2 ≤ ((s.1 : ℕ) / 2) * 2 := Nat.mul_le_mul_right 2 hi'
              have hdiv : ((s.1 : ℕ) / 2) * 2 ≤ (s.1 : ℕ) := by
                simpa [Nat.mul_comm] using (Nat.div_mul_le_self (s.1 : ℕ) 2)
              have : i * 2 < n - 2 := by
                have : i * 2 ≤ (s.1 : ℕ) := le_trans hmul hdiv
                omega
              simpa [Nat.zero_add] using this
            · rcases List.mem_cons.mp hk23 with rfl | hk3
              · have : (s.1 : ℕ) + 1 < n - 2 := by omega
                simpa using this
              · rcases (_h10209_mem_range'_iff.mp hk3) with ⟨i, hi, rfl⟩
                have hi' : i ≤ (s.1 : ℕ) / 2 := Nat.le_of_lt hi
                have hmul : i * 2 ≤ ((s.1 : ℕ) / 2) * 2 := Nat.mul_le_mul_right 2 hi'
                have hdiv : ((s.1 : ℕ) / 2) * 2 ≤ (s.1 : ℕ) := by
                  simpa [Nat.mul_comm] using (Nat.div_mul_le_self (s.1 : ℕ) 2)
                have : i * 2 < n - 2 := by
                  have : i * 2 ≤ (s.1 : ℕ) := le_trans hmul hdiv
                  omega
                simpa [Nat.zero_add] using this
          · rcases List.mem_flatMap.mp hk4 with ⟨j, hj, hkj⟩
            rcases (_h10209_mem_range'_iff.mp hj) with ⟨i, hi, rfl⟩
            have hi' : i ≤ (n - 3 - ((s.1 : ℕ) + 1)) / 2 := by omega
            have hmul : i * 2 ≤ ((n - 3 - ((s.1 : ℕ) + 1)) / 2) * 2 := Nat.mul_le_mul_right 2 hi'
            have hdiv : ((n - 3 - ((s.1 : ℕ) + 1)) / 2) * 2 ≤ (n - 3 - ((s.1 : ℕ) + 1)) := by
              simpa [Nat.mul_comm] using (Nat.div_mul_le_self (n - 3 - ((s.1 : ℕ) + 1)) 2)
            have hle : (s.1 : ℕ) + 1 + i * 2 ≤ n - 3 := by
              have h1 : (s.1 : ℕ) + 1 + i * 2 ≤ (s.1 : ℕ) + 1 + (n - 3 - ((s.1 : ℕ) + 1)) :=
                le_trans (Nat.add_le_add_left hmul ((s.1 : ℕ) + 1))
                  (Nat.add_le_add_left hdiv ((s.1 : ℕ) + 1))
              simpa [Nat.add_sub_of_le hs1le, Nat.add_assoc] using h1
            have hkj' : k = (s.1 : ℕ) + 1 + i * 2 ∨ k = (s.1 : ℕ) + 1 + i * 2 - 1 := by
              simpa using hkj
            rcases hkj' with rfl | rfl
            · have : (s.1 : ℕ) + 1 + i * 2 < n - 2 := by omega
              exact this
            · have hk_le : (s.1 : ℕ) + 1 + i * 2 - 1 ≤ (s.1 : ℕ) + 1 + i * 2 := Nat.sub_le _ _
              have : (s.1 : ℕ) + 1 + i * 2 - 1 < n - 2 := by
                have : (s.1 : ℕ) + 1 + i * 2 < n - 2 := by omega
                exact lt_of_le_of_lt hk_le this
              exact this
      | inr hs1 =>
          by_cases h : (s.1 : ℕ) + 2 ≤ n - 3
          · have hk' : k ∈
              (List.range' 0 (((s.1 : ℕ) + 1) / 2 + 1) 2 ++
                (((s.1 : ℕ) + 1) :: List.range' 0 (((s.1 : ℕ) + 1) / 2) 2) ++
                  (List.range' ((s.1 : ℕ) + 2)
                      ((n - 3 - ((s.1 : ℕ) + 2)) / 2 + 1) 2).flatMap (fun j => [j, j - 1])) := by
              simpa [GadgetGWordNat, hnEven, hs1, h] using hk
            rcases List.mem_append.mp hk' with hk12 | hk4
            · rcases List.mem_append.mp hk12 with hk1 | hk23
              · rcases (_h10209_mem_range'_iff.mp hk1) with ⟨i, hi, rfl⟩
                have hi' : i ≤ ((s.1 : ℕ) + 1) / 2 := by omega
                have hmul : i * 2 ≤ (((s.1 : ℕ) + 1) / 2) * 2 := Nat.mul_le_mul_right 2 hi'
                have hdiv : (((s.1 : ℕ) + 1) / 2) * 2 ≤ (s.1 : ℕ) + 1 := by
                  simpa [Nat.mul_comm] using (Nat.div_mul_le_self ((s.1 : ℕ) + 1) 2)
                have : i * 2 < n - 2 := by
                  have : i * 2 ≤ (s.1 : ℕ) + 1 := le_trans hmul hdiv
                  omega
                simpa [Nat.zero_add] using this
              · rcases List.mem_cons.mp hk23 with rfl | hk3
                · have : (s.1 : ℕ) + 1 < n - 2 := by omega
                  simpa using this
                · rcases (_h10209_mem_range'_iff.mp hk3) with ⟨i, hi, rfl⟩
                  have hi' : i ≤ ((s.1 : ℕ) + 1) / 2 := Nat.le_of_lt hi
                  have hmul : i * 2 ≤ (((s.1 : ℕ) + 1) / 2) * 2 := Nat.mul_le_mul_right 2 hi'
                  have hdiv : (((s.1 : ℕ) + 1) / 2) * 2 ≤ (s.1 : ℕ) + 1 := by
                    simpa [Nat.mul_comm] using (Nat.div_mul_le_self ((s.1 : ℕ) + 1) 2)
                  have : i * 2 < n - 2 := by
                    have : i * 2 ≤ (s.1 : ℕ) + 1 := le_trans hmul hdiv
                    omega
                  simpa [Nat.zero_add] using this
            · rcases List.mem_flatMap.mp hk4 with ⟨j, hj, hkj⟩
              rcases (_h10209_mem_range'_iff.mp hj) with ⟨i, hi, rfl⟩
              have hi' : i ≤ (n - 3 - ((s.1 : ℕ) + 2)) / 2 := by omega
              have hmul : i * 2 ≤ ((n - 3 - ((s.1 : ℕ) + 2)) / 2) * 2 := Nat.mul_le_mul_right 2 hi'
              have hdiv : ((n - 3 - ((s.1 : ℕ) + 2)) / 2) * 2 ≤ (n - 3 - ((s.1 : ℕ) + 2)) := by
                simpa [Nat.mul_comm] using (Nat.div_mul_le_self (n - 3 - ((s.1 : ℕ) + 2)) 2)
              have hle : (s.1 : ℕ) + 2 + i * 2 ≤ n - 3 := by
                have h1 : (s.1 : ℕ) + 2 + i * 2 ≤ (s.1 : ℕ) + 2 + (n - 3 - ((s.1 : ℕ) + 2)) :=
                  le_trans (Nat.add_le_add_left hmul ((s.1 : ℕ) + 2))
                    (Nat.add_le_add_left hdiv ((s.1 : ℕ) + 2))
                simpa [Nat.add_sub_of_le h, Nat.add_assoc] using h1
              have hkj' : k = (s.1 : ℕ) + 2 + i * 2 ∨ k = (s.1 : ℕ) + 2 + i * 2 - 1 := by
                simpa using hkj
              rcases hkj' with rfl | rfl
              · have : (s.1 : ℕ) + 2 + i * 2 < n - 2 := by omega
                exact this
              · have hk_le : (s.1 : ℕ) + 2 + i * 2 - 1 ≤ (s.1 : ℕ) + 2 + i * 2 := Nat.sub_le _ _
                have : (s.1 : ℕ) + 2 + i * 2 - 1 < n - 2 := by
                  have : (s.1 : ℕ) + 2 + i * 2 < n - 2 := by omega
                  exact lt_of_le_of_lt hk_le this
                exact this
          · have hk' : k ∈
              (List.range' 0 (((s.1 : ℕ) + 1) / 2 + 1) 2 ++
                (((s.1 : ℕ) + 1) :: List.range' 0 (((s.1 : ℕ) + 1) / 2) 2) ++
                  ([] : List ℕ)) := by
              simpa [GadgetGWordNat, hnEven, hs1, h] using hk
            rcases List.mem_append.mp hk' with hk12 | hk4
            · rcases List.mem_append.mp hk12 with hk1 | hk23
              · rcases (_h10209_mem_range'_iff.mp hk1) with ⟨i, hi, rfl⟩
                have hi' : i ≤ ((s.1 : ℕ) + 1) / 2 := by omega
                have hmul : i * 2 ≤ (((s.1 : ℕ) + 1) / 2) * 2 := Nat.mul_le_mul_right 2 hi'
                have hdiv : (((s.1 : ℕ) + 1) / 2) * 2 ≤ (s.1 : ℕ) + 1 := by
                  simpa [Nat.mul_comm] using (Nat.div_mul_le_self ((s.1 : ℕ) + 1) 2)
                have : i * 2 < n - 2 := by
                  have : i * 2 ≤ (s.1 : ℕ) + 1 := le_trans hmul hdiv
                  omega
                simpa [Nat.zero_add] using this
              · rcases List.mem_cons.mp hk23 with rfl | hk3
                · have : (s.1 : ℕ) + 1 < n - 2 := by omega
                  simpa using this
                · rcases (_h10209_mem_range'_iff.mp hk3) with ⟨i, hi, rfl⟩
                  have hi' : i ≤ ((s.1 : ℕ) + 1) / 2 := Nat.le_of_lt hi
                  have hmul : i * 2 ≤ (((s.1 : ℕ) + 1) / 2) * 2 := Nat.mul_le_mul_right 2 hi'
                  have hdiv : (((s.1 : ℕ) + 1) / 2) * 2 ≤ (s.1 : ℕ) + 1 := by
                    simpa [Nat.mul_comm] using (Nat.div_mul_le_self ((s.1 : ℕ) + 1) 2)
                  have : i * 2 < n - 2 := by
                    have : i * 2 ≤ (s.1 : ℕ) + 1 := le_trans hmul hdiv
                    omega
                  simpa [Nat.zero_add] using this
            · simpa using hk4
    · -- odd n
      have hs01 : (s.1 : ℕ) % 2 = 0 ∨ (s.1 : ℕ) % 2 = 1 := by
        simpa using (Nat.mod_two_eq_zero_or_one (s.1 : ℕ))
      cases hs01 with
      | inl hs0 =>
          by_cases h : (s.1 : ℕ) + 2 ≤ n - 3
          · have hk' : k ∈
                ((List.range' 1 (((s.1 : ℕ) + 1 - 1) / 2) 2).flatMap (fun t => [t, t - 1]) ++
                  [((s.1 : ℕ) + 1), ((s.1 : ℕ) + 1), ((s.1 : ℕ) + 1 - 1)] ++
                    (List.range' ((s.1 : ℕ) + 2)
                        ((n - 3 - ((s.1 : ℕ) + 2)) / 2 + 1) 2).flatMap (fun e => [e, e - 1])) := by
              simpa [GadgetGWordNat, hnEven, hs0, h] using hk
            rcases List.mem_append.mp hk' with hk12 | hk5
            · rcases List.mem_append.mp hk12 with hk1 | hkMid
              · rcases List.mem_flatMap.mp hk1 with ⟨t, ht, hkt⟩
                have ht' : t ∈ List.range' 1 ((s.1 : ℕ) / 2) 2 := by
                  simpa [Nat.add_sub_cancel] using ht
                rcases (_h10209_mem_range'_iff.mp ht') with ⟨i, hi, rfl⟩
                have hi_mul : i * 2 < ((s.1 : ℕ) / 2) * 2 := by
                  exact Nat.mul_lt_mul_of_pos_right hi (by decide)
                have hdiv : ((s.1 : ℕ) / 2) * 2 ≤ (s.1 : ℕ) := by
                  simpa [Nat.mul_comm] using (Nat.div_mul_le_self (s.1 : ℕ) 2)
                have hi2lt : i * 2 < (s.1 : ℕ) := lt_of_lt_of_le hi_mul hdiv
                have htlt : 1 + i * 2 < (s.1 : ℕ) + 1 := by omega
                have hkt' : k = 1 + i * 2 ∨ k = 1 + i * 2 - 1 := by
                  simpa using hkt
                rcases hkt' with rfl | rfl
                · have : 1 + i * 2 < n - 2 := by omega
                  exact this
                · have hk_le : 1 + i * 2 - 1 ≤ 1 + i * 2 := Nat.sub_le _ _
                  have : 1 + i * 2 - 1 < n - 2 := by
                    have : 1 + i * 2 < n - 2 := by omega
                    exact lt_of_le_of_lt hk_le this
                  exact this
              · have hkMid' : k = (s.1 : ℕ) + 1 ∨ k = (s.1 : ℕ) + 1 ∨ k = (s.1 : ℕ) := by
                  simpa [Nat.add_sub_cancel] using hkMid
                rcases hkMid' with rfl | hkMid'
                · have : (s.1 : ℕ) + 1 < n - 2 := by omega
                  exact this
                · rcases hkMid' with rfl | rfl
                  · have : (s.1 : ℕ) + 1 < n - 2 := by omega
                    exact this
                  · have : (s.1 : ℕ) < n - 2 := by omega
                    exact this
            · rcases List.mem_flatMap.mp hk5 with ⟨e, he, hke⟩
              rcases (_h10209_mem_range'_iff.mp he) with ⟨i, hi, rfl⟩
              have hi' : i ≤ (n - 3 - ((s.1 : ℕ) + 2)) / 2 := by omega
              have hmul : i * 2 ≤ ((n - 3 - ((s.1 : ℕ) + 2)) / 2) * 2 := Nat.mul_le_mul_right 2 hi'
              have hdiv : ((n - 3 - ((s.1 : ℕ) + 2)) / 2) * 2 ≤ (n - 3 - ((s.1 : ℕ) + 2)) := by
                simpa [Nat.mul_comm] using (Nat.div_mul_le_self (n - 3 - ((s.1 : ℕ) + 2)) 2)
              have hele : (s.1 : ℕ) + 2 + i * 2 ≤ n - 3 := by
                have h1 : (s.1 : ℕ) + 2 + i * 2 ≤ (s.1 : ℕ) + 2 + (n - 3 - ((s.1 : ℕ) + 2)) :=
                  le_trans (Nat.add_le_add_left hmul ((s.1 : ℕ) + 2))
                    (Nat.add_le_add_left hdiv ((s.1 : ℕ) + 2))
                simpa [Nat.add_sub_of_le h, Nat.add_assoc] using h1
              have hke' : k = (s.1 : ℕ) + 2 + i * 2 ∨ k = (s.1 : ℕ) + 2 + i * 2 - 1 := by
                simpa using hke
              rcases hke' with rfl | rfl
              · have : (s.1 : ℕ) + 2 + i * 2 < n - 2 := by omega
                exact this
              · have hk_le : (s.1 : ℕ) + 2 + i * 2 - 1 ≤ (s.1 : ℕ) + 2 + i * 2 := Nat.sub_le _ _
                have : (s.1 : ℕ) + 2 + i * 2 - 1 < n - 2 := by
                  have : (s.1 : ℕ) + 2 + i * 2 < n - 2 := by omega
                  exact lt_of_le_of_lt hk_le this
                exact this
          · have hk' : k ∈
                ((List.range' 1 (((s.1 : ℕ) + 1 - 1) / 2) 2).flatMap (fun t => [t, t - 1]) ++
                  [((s.1 : ℕ) + 1), ((s.1 : ℕ) + 1), ((s.1 : ℕ) + 1 - 1)] ++
                    ([] : List ℕ)) := by
              simpa [GadgetGWordNat, hnEven, hs0, h] using hk
            rcases List.mem_append.mp hk' with hk12 | hk5
            · rcases List.mem_append.mp hk12 with hk1 | hkMid
              · rcases List.mem_flatMap.mp hk1 with ⟨t, ht, hkt⟩
                have ht' : t ∈ List.range' 1 ((s.1 : ℕ) / 2) 2 := by
                  simpa [Nat.add_sub_cancel] using ht
                rcases (_h10209_mem_range'_iff.mp ht') with ⟨i, hi, rfl⟩
                have hi_mul : i * 2 < ((s.1 : ℕ) / 2) * 2 := by
                  exact Nat.mul_lt_mul_of_pos_right hi (by decide)
                have hdiv : ((s.1 : ℕ) / 2) * 2 ≤ (s.1 : ℕ) := by
                  simpa [Nat.mul_comm] using (Nat.div_mul_le_self (s.1 : ℕ) 2)
                have hi2lt : i * 2 < (s.1 : ℕ) := lt_of_lt_of_le hi_mul hdiv
                have htlt : 1 + i * 2 < (s.1 : ℕ) + 1 := by omega
                have hkt' : k = 1 + i * 2 ∨ k = 1 + i * 2 - 1 := by
                  simpa using hkt
                rcases hkt' with rfl | rfl
                · have : 1 + i * 2 < n - 2 := by omega
                  exact this
                · have hk_le : 1 + i * 2 - 1 ≤ 1 + i * 2 := Nat.sub_le _ _
                  have : 1 + i * 2 - 1 < n - 2 := by
                    have : 1 + i * 2 < n - 2 := by omega
                    exact lt_of_le_of_lt hk_le this
                  exact this
              · have hkMid' : k = (s.1 : ℕ) + 1 ∨ k = (s.1 : ℕ) + 1 ∨ k = (s.1 : ℕ) := by
                  simpa [Nat.add_sub_cancel] using hkMid
                rcases hkMid' with rfl | hkMid'
                · have : (s.1 : ℕ) + 1 < n - 2 := by omega
                  exact this
                · rcases hkMid' with rfl | rfl
                  · have : (s.1 : ℕ) + 1 < n - 2 := by omega
                    exact this
                  · have : (s.1 : ℕ) < n - 2 := by omega
                    exact this
            · simpa using hk5
      | inr hs1 =>
          have hk' : k ∈
              ((List.range' 1 (((s.1 : ℕ) - 1) / 2) 2).flatMap (fun t => [t, t - 1]) ++
                [(s.1 : ℕ), ((s.1 : ℕ) + 1), ((s.1 : ℕ) - 1)] ++
                  (List.range' ((s.1 : ℕ) + 1)
                      ((n - 3 - ((s.1 : ℕ) + 1)) / 2 + 1) 2).flatMap (fun e => [e, e - 1])) := by
            simpa [GadgetGWordNat, hnEven, hs1, hs1le] using hk
          rcases List.mem_append.mp hk' with hk12 | hk5
          · rcases List.mem_append.mp hk12 with hk1 | hkMid
            · rcases List.mem_flatMap.mp hk1 with ⟨t, ht, hkt⟩
              have ht' : t ∈ List.range' 1 (((s.1 : ℕ) - 1) / 2) 2 := ht
              rcases (_h10209_mem_range'_iff.mp ht') with ⟨i, hi, rfl⟩
              have hi_mul : i * 2 < (((s.1 : ℕ) - 1) / 2) * 2 := by
                exact Nat.mul_lt_mul_of_pos_right hi (by decide)
              have hdiv : (((s.1 : ℕ) - 1) / 2) * 2 ≤ (s.1 : ℕ) - 1 := by
                simpa [Nat.mul_comm] using (Nat.div_mul_le_self ((s.1 : ℕ) - 1) 2)
              have hi2lt : i * 2 < (s.1 : ℕ) - 1 := lt_of_lt_of_le hi_mul hdiv
              have htlt : 1 + i * 2 < (s.1 : ℕ) := by omega
              have hkt' : k = 1 + i * 2 ∨ k = 1 + i * 2 - 1 := by
                simpa using hkt
              rcases hkt' with rfl | rfl
              · have : 1 + i * 2 < n - 2 := by omega
                exact this
              · have hk_le : 1 + i * 2 - 1 ≤ 1 + i * 2 := Nat.sub_le _ _
                have : 1 + i * 2 - 1 < n - 2 := by
                  have : 1 + i * 2 < n - 2 := by omega
                  exact lt_of_le_of_lt hk_le this
                exact this
            · have hkMid' : k = (s.1 : ℕ) ∨ k = (s.1 : ℕ) + 1 ∨ k = (s.1 : ℕ) - 1 := by
                simpa using hkMid
              rcases hkMid' with rfl | hkMid'
              · have : (s.1 : ℕ) < n - 2 := by omega
                exact this
              · rcases hkMid' with rfl | rfl
                · have : (s.1 : ℕ) + 1 < n - 2 := by omega
                  exact this
                · have : (s.1 : ℕ) - 1 < n - 2 := by omega
                  exact this
          · rcases List.mem_flatMap.mp hk5 with ⟨e, he, hke⟩
            rcases (_h10209_mem_range'_iff.mp he) with ⟨i, hi, rfl⟩
            have hi' : i ≤ (n - 3 - ((s.1 : ℕ) + 1)) / 2 := by omega
            have hmul : i * 2 ≤ ((n - 3 - ((s.1 : ℕ) + 1)) / 2) * 2 := Nat.mul_le_mul_right 2 hi'
            have hdiv : ((n - 3 - ((s.1 : ℕ) + 1)) / 2) * 2 ≤ (n - 3 - ((s.1 : ℕ) + 1)) := by
              simpa [Nat.mul_comm] using (Nat.div_mul_le_self (n - 3 - ((s.1 : ℕ) + 1)) 2)
            have hele : (s.1 : ℕ) + 1 + i * 2 ≤ n - 3 := by
              have h1 : (s.1 : ℕ) + 1 + i * 2 ≤ (s.1 : ℕ) + 1 + (n - 3 - ((s.1 : ℕ) + 1)) :=
                le_trans (Nat.add_le_add_left hmul ((s.1 : ℕ) + 1))
                  (Nat.add_le_add_left hdiv ((s.1 : ℕ) + 1))
              simpa [Nat.add_sub_of_le hs1le, Nat.add_assoc] using h1
            have hke' : k = (s.1 : ℕ) + 1 + i * 2 ∨ k = (s.1 : ℕ) + 1 + i * 2 - 1 := by
              simpa using hke
            rcases hke' with rfl | rfl
            · have : (s.1 : ℕ) + 1 + i * 2 < n - 2 := by omega
              exact this
            · have hk_le : (s.1 : ℕ) + 1 + i * 2 - 1 ≤ (s.1 : ℕ) + 1 + i * 2 := Nat.sub_le _ _
              have : (s.1 : ℕ) + 1 + i * 2 - 1 < n - 2 := by
                have : (s.1 : ℕ) + 1 + i * 2 < n - 2 := by omega
                exact lt_of_le_of_lt hk_le this
              exact this
  
