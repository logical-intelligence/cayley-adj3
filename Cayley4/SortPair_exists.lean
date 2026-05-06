import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_append
import Cayley4.Adj3Eval_append_right_assoc
import Cayley4.Adj3Eval_mem_alternating
import Cayley4.Adj3Eval_nil
import Cayley4.Adj3Word
import Cayley4.D
import Cayley4.D'
import Cayley4.D'_eq_sub2_add_D_sub2
import Cayley4.D'_recurrence
import Cayley4.D'_sub2_add_n_eq_D
import Cayley4.D_recurrence
import Cayley4.FixesFirstTwo
import Cayley4.FixesFirstTwo_exists_extendAdd2Hom
import Cayley4.FixesLastTwo
import Cayley4.FixesLastTwo_exists_extendSub2Hom
import Cayley4.FixesLastTwo_exists_extendSub2Hom_alt
import Cayley4.FixesLastTwo_iff_lastTwo
import Cayley4.FixesLastTwo_mul_of_Tail2Eval_eq_target
import Cayley4.GadgetG_exists
import Cayley4.RouteOfExists
import Cayley4.RouteOfExists_eval
import Cayley4.RouteOfExists_len_le
import Cayley4.Route_exists_le_of_ne_bad
import Cayley4.Route_exists_le_pair01
import Cayley4.Route_exists_le_pair20
import Cayley4.SortPair_exists_base3
import Cayley4.SortPair_exists_base4
import Cayley4.Tail2Eval
import Cayley4.Tail2Target3
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.adjSwap
import Cayley4.adjSwap_sign
import Cayley4.badBase
import Cayley4.badBase_extendAdd2Hom_mul_gadget
import Cayley4.badBase_sign
import Cayley4.badPrefix_exists_tail_not_alternating
import Cayley4.extendAdd2Hom
import Cayley4.extendAdd2Hom_Adj3Eval
import Cayley4.extendAdd2Hom_fixesFirstTwo
import Cayley4.extendSub2Hom
import Cayley4.extendSub2Hom_Adj3Eval
import Cayley4.extendSub2Hom_adjSwap
import Cayley4.extendSub2Hom_fixesLastTwo
import Cayley4.gadgetIdx
import Cayley4.gadgetIdxVal
import Cayley4.gadgetIdx_ge_two
import Cayley4.liftIdxSub2
import Cayley4.liftWordSub2
import Cayley4.liftWordSub2_fixesLastTwo
import Cayley4.mul_adjSwap_mem_alternating_iff
import Cayley4.posOf
import Cayley4.posOf_eq_iff
import Cayley4.shiftIdxAdd2
import Cayley4.shiftWordAdd2
import Cayley4.shiftWordAdd2_fixesFirstTwo
import Cayley4.sign_extendAdd2Hom
import Cayley4.sign_extendSub2Hom
import Cayley4.tail2State
import Cayley4.tail2State_eq_bad_iff_prefix
import Cayley4.tail2State_fst_ne_snd
import Cayley4.tail2State_mul_Adj3Eval
import Cayley4.tail2State_mul_adjSwap0_of_bad
import Cayley4.tail2State_mul_adjSwap1_of_bad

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

theorem SortPair_exists (n : ℕ) (hn3 : 3 ≤ n) :
  ( (∀ π : alternatingGroup (Fin n),
      ∃ w : Adj3Word n,
        (π : Equiv.Perm (Fin n)) * Adj3Eval n hn3 w = 1 ∧
        w.length ≤ D n)
    ∧
    (∀ τ : Equiv.Perm (Fin n), τ ∉ alternatingGroup (Fin n) →
      ∃ α β : Adj3Word n, ∃ s : Fin (n - 1),
        τ * Adj3Eval n hn3 α * adjSwap n (by omega) s * Adj3Eval n hn3 β = 1 ∧
        α.length + β.length ≤ D' n) ) := by
    classical
    -- Strong induction on `n` with the full statement as the induction predicate.
    refine
      (Nat.strong_induction_on n
          (p :=
            fun n =>
              ∀ hn3 : 3 ≤ n,
                ((∀ π : alternatingGroup (Fin n),
                      ∃ w : Adj3Word n,
                        (π : Equiv.Perm (Fin n)) * Adj3Eval n hn3 w = 1 ∧ w.length ≤ D n) ∧
                  ∀ τ : Equiv.Perm (Fin n),
                    τ ∉ alternatingGroup (Fin n) →
                      ∃ α β : Adj3Word n,
                        ∃ s : Fin (n - 1),
                          τ * Adj3Eval n hn3 α * adjSwap n (by omega) s * Adj3Eval n hn3 β = 1 ∧
                            α.length + β.length ≤ D' n))
          ?_)
        hn3
    intro n ih hn3
    have hn_cases : n = 3 ∨ n = 4 ∨ 5 ≤ n := by omega
    rcases hn_cases with rfl | rfl | hn5
    · simpa using (SortPair_exists_base3 (hn3 := (by decide : 3 ≤ 3)))
    · simpa using (SortPair_exists_base4 (hn3 := (by decide : 3 ≤ 4)))
    ·
      have hn2 : 2 ≤ n := by omega
      have hn4 : 4 ≤ n := by omega
      have hn3' : 3 ≤ n - 2 := by omega
      have hIH := ih (n - 2) (by omega : n - 2 < n) hn3'
      have hIHeven := hIH.1
      have hIHodd := hIH.2
  
      -- Even clause
      have heven :
          (∀ π : alternatingGroup (Fin n),
              ∃ w : Adj3Word n,
                (π : Equiv.Perm (Fin n)) * Adj3Eval n hn3 w = 1 ∧ w.length ≤ D n) := by
        intro π
        let πp : Equiv.Perm (Fin n) := (π : Equiv.Perm (Fin n))
        let pair : Fin n × Fin n := tail2State n hn2 πp
        have hab : pair.1 ≠ pair.2 := by
          simpa [pair] using tail2State_fst_ne_snd n hn2 πp
        let badpair : Fin n × Fin n := ((⟨1, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n))
        by_cases hbad : pair = badpair
        ·
          -- bad prefix case
          have hn2eq : (by omega : 2 ≤ n) = hn2 := Subsingleton.elim _ _
          have hbadState : tail2State n (by omega) πp = badpair := by
            simpa [pair, hn2eq] using hbad
          rcases badPrefix_exists_tail_not_alternating n hn5 π hbadState with ⟨τ, hτnotAlt, hπeq⟩
          rcases hIHodd τ hτnotAlt with ⟨α, β, s, hEq, hLen⟩
          let τa : Equiv.Perm (Fin (n - 2)) := τ * Adj3Eval (n - 2) hn3' α
          let s0 : Fin (n - 3) :=
            ⟨s.1, by
              have hs : s.1 < (n - 2) - 1 := s.2
              omega⟩
          have hs_fin :
              (⟨s0.1, by
                  have : s0.1 < n - 3 := s0.2
                  omega⟩ : Fin ((n - 2) - 1)) = s := by
            apply Fin.ext
            rfl
          rcases badBase_extendAdd2Hom_mul_gadget n hn5 s0 τa with ⟨g, hglen, hgeq⟩
          -- IMPORTANT: make append right-associated (a ++ (b ++ c))
          let w : Adj3Word n := shiftWordAdd2 n α ++ (g ++ liftWordSub2 n β)
          refine ⟨w, ?_, ?_⟩
          ·
            have hEq' :
                τa *
                    adjSwap (n - 2) (by omega)
                      (⟨s0.1, by
                          have : s0.1 < n - 3 := s0.2
                          omega⟩ : Fin ((n - 2) - 1)) *
                    Adj3Eval (n - 2) hn3' β =
                  1 := by
              simpa [τa, hs_fin, mul_assoc] using hEq
  
            have hmap :
                extendSub2Hom n
                    (τa *
                        adjSwap (n - 2) (by omega)
                          (⟨s0.1, by
                              have : s0.1 < n - 3 := s0.2
                              omega⟩ : Fin ((n - 2) - 1)) *
                          Adj3Eval (n - 2) hn3' β) =
                  1 := by
              simpa [MonoidHom.map_one] using congrArg (extendSub2Hom n) hEq'
  
            have hβext :
                extendSub2Hom n (Adj3Eval (n - 2) hn3' β) =
                  Adj3Eval n hn3 (liftWordSub2 n β) := by
              simpa using (extendSub2Hom_Adj3Eval n hn3 hn3' β)
  
            have hαext :
                extendAdd2Hom n (Adj3Eval (n - 2) hn3' α) =
                  Adj3Eval n hn3 (shiftWordAdd2 n α) := by
              simpa using (extendAdd2Hom_Adj3Eval n hn5 hn3 hn3' α)
  
            have hπeq' : πp = badBase n hn2 * extendAdd2Hom n τ := by
              simpa [πp] using hπeq
  
            have hpre :
                πp * Adj3Eval n hn3 (shiftWordAdd2 n α) =
                  badBase n hn2 * extendAdd2Hom n τa := by
              simp [hπeq', τa, mul_assoc, (extendAdd2Hom n).map_mul, hαext]
  
            have hn3eq : (by omega : 3 ≤ n) = hn3 := Subsingleton.elim _ _
            have hgeq' :
                (badBase n hn2 * extendAdd2Hom n τa) * Adj3Eval n hn3 g =
                  extendSub2Hom n
                    (τa *
                        adjSwap (n - 2) (by omega)
                          (⟨s0.1, by
                              have : s0.1 < n - 3 := s0.2
                              omega⟩ : Fin ((n - 2) - 1))) := by
              simpa [hn3eq] using hgeq
  
            have hmain :
                (badBase n hn2 * extendAdd2Hom n τa) * Adj3Eval n hn3 g *
                      Adj3Eval n hn3 (liftWordSub2 n β) =
                  1 := by
              have :
                  extendSub2Hom n
                      (τa *
                          adjSwap (n - 2) (by omega)
                            (⟨s0.1, by
                                have : s0.1 < n - 3 := s0.2
                                omega⟩ : Fin ((n - 2) - 1)) *
                            Adj3Eval (n - 2) hn3' β) =
                    1 := by
                simpa [mul_assoc] using hmap
              simpa [hgeq', hβext, mul_assoc] using this
  
            have hApp1 :
                Adj3Eval n hn3 (shiftWordAdd2 n α ++ g) =
                  Adj3Eval n hn3 (shiftWordAdd2 n α) * Adj3Eval n hn3 g := by
              simpa using (Adj3Eval_append n hn3 (shiftWordAdd2 n α) g)
  
            have hApp2 :
                Adj3Eval n hn3 (shiftWordAdd2 n α ++ (g ++ liftWordSub2 n β)) =
                  Adj3Eval n hn3 (shiftWordAdd2 n α ++ g) *
                    Adj3Eval n hn3 (liftWordSub2 n β) := by
              simpa using
                (Adj3Eval_append_right_assoc n hn3 (shiftWordAdd2 n α) g (liftWordSub2 n β))
  
            calc
              (π : Equiv.Perm (Fin n)) * Adj3Eval n hn3 w =
                  πp * Adj3Eval n hn3 (shiftWordAdd2 n α ++ (g ++ liftWordSub2 n β)) := by
                    simp [w, πp]
              _ =
                  πp *
                    (Adj3Eval n hn3 (shiftWordAdd2 n α ++ g) *
                      Adj3Eval n hn3 (liftWordSub2 n β)) := by
                    simp [hApp2]
              _ =
                  πp *
                    ((Adj3Eval n hn3 (shiftWordAdd2 n α) * Adj3Eval n hn3 g) *
                      Adj3Eval n hn3 (liftWordSub2 n β)) := by
                    simp [hApp1, mul_assoc]
              _ =
                  (πp * Adj3Eval n hn3 (shiftWordAdd2 n α)) * Adj3Eval n hn3 g *
                      Adj3Eval n hn3 (liftWordSub2 n β) := by
                    simp [mul_assoc]
              _ =
                  (badBase n hn2 * extendAdd2Hom n τa) * Adj3Eval n hn3 g *
                      Adj3Eval n hn3 (liftWordSub2 n β) := by
                    simp [hpre]
              _ = 1 := by
                    simpa using hmain
          ·
            -- length bound
            have hlenShift : (shiftWordAdd2 n α).length = α.length := by
              simp [shiftWordAdd2]
            have hlenLift : (liftWordSub2 n β).length = β.length := by
              simp [liftWordSub2]
            have hwlen : w.length = α.length + g.length + β.length := by
              simp [w, List.length_append, hlenShift, hlenLift, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            have hle1 : w.length ≤ n + (α.length + β.length) := by
              rw [hwlen, hglen]
              omega
            have hle2 : n + (α.length + β.length) ≤ n + D' (n - 2) :=
              Nat.add_le_add_left hLen n
            have hlen : w.length ≤ n + D' (n - 2) := le_trans hle1 hle2
            have hDn : n + D' (n - 2) = D n := D'_sub2_add_n_eq_D n hn5
            simpa [hDn] using hlen
        ·
          -- non-bad case
          have hne : (pair.1, pair.2) ≠ badpair := by
            simpa using hbad
          rcases Route_exists_le_of_ne_bad n hn4 pair.1 pair.2 hab hne with ⟨W, hW, hWlen⟩
          have hn3eq : (by omega : 3 ≤ n) = hn3 := Subsingleton.elim _ _
          have hW' : Tail2Eval n hn3 W pair.1 pair.2 = Tail2Target3 n hn3 := by
            simpa [hn3eq] using hW
          have hfix : FixesLastTwo n (πp * Adj3Eval n hn3 W) :=
            FixesLastTwo_mul_of_Tail2Eval_eq_target n hn3 πp W (by
              simpa [pair] using hW')
          have hmem : (πp * Adj3Eval n hn3 W) ∈ alternatingGroup (Fin n) :=
            (alternatingGroup (Fin n)).mul_mem π.property (Adj3Eval_mem_alternating n hn3 W)
          let πmul : alternatingGroup (Fin n) := ⟨πp * Adj3Eval n hn3 W, hmem⟩
          rcases
              FixesLastTwo_exists_extendSub2Hom_alt n hn3 πmul (by simpa [πmul] using hfix) with
            ⟨σ, hσ⟩
          rcases hIHeven σ with ⟨w2, hw2eq, hw2len⟩
          let w2' : Adj3Word n := liftWordSub2 n w2
          let w : Adj3Word n := W ++ w2'
          refine ⟨w, ?_, ?_⟩
          ·
            have hApp :
                Adj3Eval n hn3 (W ++ w2') = Adj3Eval n hn3 W * Adj3Eval n hn3 w2' := by
              simpa using (Adj3Eval_append n hn3 W w2')
            have hσ' :
                extendSub2Hom n (σ : Equiv.Perm (Fin (n - 2))) =
                  πp * Adj3Eval n hn3 W := by
              simpa [πmul] using hσ
            have hextAdj :
                extendSub2Hom n (Adj3Eval (n - 2) hn3' w2) = Adj3Eval n hn3 w2' := by
              simpa [w2'] using (extendSub2Hom_Adj3Eval n hn3 hn3' w2)
            have hw2map :
                extendSub2Hom n
                    ((σ : Equiv.Perm (Fin (n - 2))) * Adj3Eval (n - 2) hn3' w2) =
                  1 := by
              simpa [MonoidHom.map_one] using congrArg (extendSub2Hom n) hw2eq
            calc
              (π : Equiv.Perm (Fin n)) * Adj3Eval n hn3 w = πp * Adj3Eval n hn3 (W ++ w2') := by
                simp [w, πp]
              _ = πp * (Adj3Eval n hn3 W * Adj3Eval n hn3 w2') := by
                simp [hApp]
              _ = (πp * Adj3Eval n hn3 W) * Adj3Eval n hn3 w2' := by
                simp [mul_assoc]
              _ = (extendSub2Hom n (σ : Equiv.Perm (Fin (n - 2)))) * Adj3Eval n hn3 w2' := by
                simp [hσ']
              _ =
                  (extendSub2Hom n (σ : Equiv.Perm (Fin (n - 2)))) *
                    extendSub2Hom n (Adj3Eval (n - 2) hn3' w2) := by
                simp [hextAdj]
              _ =
                  extendSub2Hom n
                    ((σ : Equiv.Perm (Fin (n - 2))) * Adj3Eval (n - 2) hn3' w2) := by
                simpa using
                  ((extendSub2Hom n).map_mul (σ : Equiv.Perm (Fin (n - 2)))
                    (Adj3Eval (n - 2) hn3' w2))
              _ = 1 := by
                simpa using hw2map
          ·
            have hlenw2' : w2'.length = w2.length := by simp [w2', liftWordSub2]
            have hlen : w.length = W.length + w2.length := by
              simp [w, w2', List.length_append, hlenw2']
            have hle : w.length ≤ (n - 1) + D (n - 2) := by
              have := Nat.add_le_add hWlen (by simpa using hw2len)
              simpa [hlen] using this
            have hDn : (n - 1) + D (n - 2) = D n := (D_recurrence n hn3).symm
            exact le_trans hle (by simpa [hDn])
  
      -- Odd clause
      have hodd :
          (∀ τ : Equiv.Perm (Fin n),
              τ ∉ alternatingGroup (Fin n) →
                ∃ α β : Adj3Word n,
                  ∃ s : Fin (n - 1),
                    τ * Adj3Eval n hn3 α * adjSwap n (by omega) s * Adj3Eval n hn3 β = 1 ∧
                      α.length + β.length ≤ D' n) := by
        intro τ hτ
        let pair : Fin n × Fin n := tail2State n hn2 τ
        have hab : pair.1 ≠ pair.2 := by
          simpa [pair] using tail2State_fst_ne_snd n hn2 τ
        let badpair : Fin n × Fin n := ((⟨1, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n))
        by_cases hbad : pair = badpair
        ·
          have hn2eq : (by omega : 2 ≤ n) = hn2 := Subsingleton.elim _ _
          have hbadState : tail2State n (by omega) τ = badpair := by
            simpa [pair, hn2eq] using hbad
          have hpar : n % 2 = 0 ∨ n % 2 = 1 := by
            simpa using (Nat.mod_two_eq_zero_or_one n)
          rcases hpar with hEven | hOdd
          ·
            let sswap : Fin (n - 1) := ⟨0, by omega⟩
            have hpair01 :
                tail2State n (by omega) (τ * adjSwap n (by omega) sswap) =
                  ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)) := by
              simpa [sswap] using tail2State_mul_adjSwap0_of_bad n hn3 τ hbadState
            rcases Route_exists_le_pair01 n hn5 hEven with ⟨W, hW, hWlen⟩
            have hn3eq : (by omega : 3 ≤ n) = hn3 := Subsingleton.elim _ _
            have hroute :
                Tail2Eval n hn3 W
                    (tail2State n (by omega) (τ * adjSwap n (by omega) sswap)).1
                    (tail2State n (by omega) (τ * adjSwap n (by omega) sswap)).2 =
                  Tail2Target3 n hn3 := by
              simpa [hpair01, hn3eq] using hW
            let τ2 : Equiv.Perm (Fin n) := (τ * adjSwap n (by omega) sswap) * Adj3Eval n hn3 W
            have hfix : FixesLastTwo n τ2 :=
              FixesLastTwo_mul_of_Tail2Eval_eq_target n hn3 (τ * adjSwap n (by omega) sswap) W
                (by simpa [τ2] using hroute)
            have hswapAlt : (τ * adjSwap n (by omega) sswap) ∈ alternatingGroup (Fin n) := by
              have := (mul_adjSwap_mem_alternating_iff n (by omega) τ sswap)
              exact (this.2 hτ)
            have hτ2Alt : τ2 ∈ alternatingGroup (Fin n) :=
              (alternatingGroup (Fin n)).mul_mem hswapAlt (Adj3Eval_mem_alternating n hn3 W)
            let πmul : alternatingGroup (Fin n) := ⟨τ2, hτ2Alt⟩
            rcases FixesLastTwo_exists_extendSub2Hom_alt n hn3 πmul (by simpa [πmul] using hfix) with
              ⟨σ, hσ⟩
            rcases hIHeven σ with ⟨w2, hw2eq, hw2len⟩
            let w2' : Adj3Word n := liftWordSub2 n w2
            let β : Adj3Word n := W ++ w2'
            refine ⟨[], β, sswap, ?_, ?_⟩
            ·
              have hnil : Adj3Eval n hn3 ([] : Adj3Word n) = 1 := Adj3Eval_nil n hn3
              have hApp : Adj3Eval n hn3 (W ++ w2') = Adj3Eval n hn3 W * Adj3Eval n hn3 w2' := by
                simpa using (Adj3Eval_append n hn3 W w2')
              have hσ' : extendSub2Hom n (σ : Equiv.Perm (Fin (n - 2))) = τ2 := by
                simpa [πmul] using hσ
              have hextAdj : extendSub2Hom n (Adj3Eval (n - 2) hn3' w2) = Adj3Eval n hn3 w2' := by
                simpa [w2'] using (extendSub2Hom_Adj3Eval n hn3 hn3' w2)
              have hw2map :
                  extendSub2Hom n ((σ : Equiv.Perm (Fin (n - 2))) * Adj3Eval (n - 2) hn3' w2) = 1 := by
                simpa [MonoidHom.map_one] using congrArg (extendSub2Hom n) hw2eq
              have hτ2w2 : τ2 * Adj3Eval n hn3 w2' = 1 := by
                calc
                  τ2 * Adj3Eval n hn3 w2' = (extendSub2Hom n (σ : Equiv.Perm (Fin (n - 2)))) * Adj3Eval n hn3 w2' := by
                    simp [hσ']
                  _ = (extendSub2Hom n (σ : Equiv.Perm (Fin (n - 2)))) * extendSub2Hom n (Adj3Eval (n - 2) hn3' w2) := by
                    simp [hextAdj]
                  _ =
                      extendSub2Hom n ((σ : Equiv.Perm (Fin (n - 2))) * Adj3Eval (n - 2) hn3' w2) := by
                    simpa using
                      ((extendSub2Hom n).map_mul (σ : Equiv.Perm (Fin (n - 2)))
                        (Adj3Eval (n - 2) hn3' w2))
                  _ = 1 := by
                    simpa using hw2map
              calc
                τ * Adj3Eval n hn3 ([] : Adj3Word n) * adjSwap n (by omega) sswap * Adj3Eval n hn3 β
                    = (τ * adjSwap n (by omega) sswap) * Adj3Eval n hn3 β := by
                        simp [hnil, mul_assoc]
                _ = (τ * adjSwap n (by omega) sswap) * Adj3Eval n hn3 (W ++ w2') := by
                        simp [β]
                _ = (τ * adjSwap n (by omega) sswap) * (Adj3Eval n hn3 W * Adj3Eval n hn3 w2') := by
                        simp [hApp]
                _ = ((τ * adjSwap n (by omega) sswap) * Adj3Eval n hn3 W) * Adj3Eval n hn3 w2' := by
                        simp [mul_assoc]
                _ = τ2 * Adj3Eval n hn3 w2' := by
                        simp [τ2, mul_assoc]
                _ = 1 := hτ2w2
            ·
              have hlenw2' : w2'.length = w2.length := by simp [w2', liftWordSub2]
              have hlenβ : β.length = W.length + w2.length := by
                simp [β, w2', List.length_append, hlenw2']
              have hle : β.length ≤ (n - 2) + D (n - 2) := by
                have := Nat.add_le_add hWlen (by simpa using hw2len)
                simpa [hlenβ] using this
              have hDn : D' n = (n - 2) + D (n - 2) := D'_eq_sub2_add_D_sub2 n hn5
              have : β.length ≤ D' n := by simpa [hDn] using hle
              simpa using this
          ·
            let sswap : Fin (n - 1) := ⟨1, by omega⟩
            have hpair20 :
                tail2State n (by omega) (τ * adjSwap n (by omega) sswap) =
                  ((⟨2, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n)) := by
              simpa [sswap] using tail2State_mul_adjSwap1_of_bad n hn4 τ hbadState
            rcases Route_exists_le_pair20 n hn5 hOdd with ⟨W, hW, hWlen⟩
            have hn3eq : (by omega : 3 ≤ n) = hn3 := Subsingleton.elim _ _
            have hroute :
                Tail2Eval n hn3 W
                    (tail2State n (by omega) (τ * adjSwap n (by omega) sswap)).1
                    (tail2State n (by omega) (τ * adjSwap n (by omega) sswap)).2 =
                  Tail2Target3 n hn3 := by
              simpa [hpair20, hn3eq] using hW
            let τ2 : Equiv.Perm (Fin n) := (τ * adjSwap n (by omega) sswap) * Adj3Eval n hn3 W
            have hfix : FixesLastTwo n τ2 :=
              FixesLastTwo_mul_of_Tail2Eval_eq_target n hn3 (τ * adjSwap n (by omega) sswap) W
                (by simpa [τ2] using hroute)
            have hswapAlt : (τ * adjSwap n (by omega) sswap) ∈ alternatingGroup (Fin n) := by
              have := (mul_adjSwap_mem_alternating_iff n (by omega) τ sswap)
              exact (this.2 hτ)
            have hτ2Alt : τ2 ∈ alternatingGroup (Fin n) :=
              (alternatingGroup (Fin n)).mul_mem hswapAlt (Adj3Eval_mem_alternating n hn3 W)
            let πmul : alternatingGroup (Fin n) := ⟨τ2, hτ2Alt⟩
            rcases FixesLastTwo_exists_extendSub2Hom_alt n hn3 πmul (by simpa [πmul] using hfix) with
              ⟨σ, hσ⟩
            rcases hIHeven σ with ⟨w2, hw2eq, hw2len⟩
            let w2' : Adj3Word n := liftWordSub2 n w2
            let β : Adj3Word n := W ++ w2'
            refine ⟨[], β, sswap, ?_, ?_⟩
            ·
              have hnil : Adj3Eval n hn3 ([] : Adj3Word n) = 1 := Adj3Eval_nil n hn3
              have hApp : Adj3Eval n hn3 (W ++ w2') = Adj3Eval n hn3 W * Adj3Eval n hn3 w2' := by
                simpa using (Adj3Eval_append n hn3 W w2')
              have hσ' : extendSub2Hom n (σ : Equiv.Perm (Fin (n - 2))) = τ2 := by
                simpa [πmul] using hσ
              have hextAdj : extendSub2Hom n (Adj3Eval (n - 2) hn3' w2) = Adj3Eval n hn3 w2' := by
                simpa [w2'] using (extendSub2Hom_Adj3Eval n hn3 hn3' w2)
              have hw2map :
                  extendSub2Hom n ((σ : Equiv.Perm (Fin (n - 2))) * Adj3Eval (n - 2) hn3' w2) = 1 := by
                simpa [MonoidHom.map_one] using congrArg (extendSub2Hom n) hw2eq
              have hτ2w2 : τ2 * Adj3Eval n hn3 w2' = 1 := by
                calc
                  τ2 * Adj3Eval n hn3 w2' = (extendSub2Hom n (σ : Equiv.Perm (Fin (n - 2)))) * Adj3Eval n hn3 w2' := by
                    simp [hσ']
                  _ = (extendSub2Hom n (σ : Equiv.Perm (Fin (n - 2)))) * extendSub2Hom n (Adj3Eval (n - 2) hn3' w2) := by
                    simp [hextAdj]
                  _ =
                      extendSub2Hom n ((σ : Equiv.Perm (Fin (n - 2))) * Adj3Eval (n - 2) hn3' w2) := by
                    simpa using
                      ((extendSub2Hom n).map_mul (σ : Equiv.Perm (Fin (n - 2)))
                        (Adj3Eval (n - 2) hn3' w2))
                  _ = 1 := by
                    simpa using hw2map
              calc
                τ * Adj3Eval n hn3 ([] : Adj3Word n) * adjSwap n (by omega) sswap * Adj3Eval n hn3 β
                    = (τ * adjSwap n (by omega) sswap) * Adj3Eval n hn3 β := by
                        simp [hnil, mul_assoc]
                _ = (τ * adjSwap n (by omega) sswap) * Adj3Eval n hn3 (W ++ w2') := by
                        simp [β]
                _ = (τ * adjSwap n (by omega) sswap) * (Adj3Eval n hn3 W * Adj3Eval n hn3 w2') := by
                        simp [hApp]
                _ = ((τ * adjSwap n (by omega) sswap) * Adj3Eval n hn3 W) * Adj3Eval n hn3 w2' := by
                        simp [mul_assoc]
                _ = τ2 * Adj3Eval n hn3 w2' := by
                        simp [τ2, mul_assoc]
                _ = 1 := hτ2w2
            ·
              have hlenw2' : w2'.length = w2.length := by simp [w2', liftWordSub2]
              have hlenβ : β.length = W.length + w2.length := by
                simp [β, w2', List.length_append, hlenw2']
              have hle : β.length ≤ (n - 2) + D (n - 2) := by
                have := Nat.add_le_add hWlen (by simpa using hw2len)
                simpa [hlenβ] using this
              have hDn : D' n = (n - 2) + D (n - 2) := D'_eq_sub2_add_D_sub2 n hn5
              have : β.length ≤ D' n := by simpa [hDn] using hle
              simpa using this
        ·
          -- non-bad route: reduce to `n-2` and apply IH-odd
          have hne : (pair.1, pair.2) ≠ badpair := by simpa using hbad
          rcases Route_exists_le_of_ne_bad n hn4 pair.1 pair.2 hab hne with ⟨W, hW, hWlen⟩
          have hn3eq : (by omega : 3 ≤ n) = hn3 := Subsingleton.elim _ _
          have hW' : Tail2Eval n hn3 W pair.1 pair.2 = Tail2Target3 n hn3 := by
            simpa [hn3eq] using hW
          let τ1 : Equiv.Perm (Fin n) := τ * Adj3Eval n hn3 W
          have hfix : FixesLastTwo n τ1 :=
            FixesLastTwo_mul_of_Tail2Eval_eq_target n hn3 τ W (by
              simpa [τ1, pair] using hW')
          have hτ1not : τ1 ∉ alternatingGroup (Fin n) := by
            intro hτ1
            have hEvalAlt : Adj3Eval n hn3 W ∈ alternatingGroup (Fin n) :=
              Adj3Eval_mem_alternating n hn3 W
            have hInv : (Adj3Eval n hn3 W)⁻¹ ∈ alternatingGroup (Fin n) :=
              (alternatingGroup (Fin n)).inv_mem hEvalAlt
            have hprod : τ1 * (Adj3Eval n hn3 W)⁻¹ ∈ alternatingGroup (Fin n) :=
              (alternatingGroup (Fin n)).mul_mem hτ1 hInv
            have : τ ∈ alternatingGroup (Fin n) := by
              simpa [τ1, mul_assoc] using hprod
            exact hτ this
          rcases FixesLastTwo_exists_extendSub2Hom n τ1 hfix with ⟨σ, hσ⟩
          have hσnot : (σ : Equiv.Perm (Fin (n - 2))) ∉ alternatingGroup (Fin (n - 2)) := by
            intro hσalt
            have hs : Equiv.Perm.sign (σ : Equiv.Perm (Fin (n - 2))) = 1 :=
              (Equiv.Perm.mem_alternatingGroup).1 hσalt
            have hs' : Equiv.Perm.sign τ1 = 1 := by
              -- rewrite τ1 as an extension and use sign preservation
              rw [← hσ]
              -- goal: sign (extendSub2Hom n σ) = 1
              simpa [sign_extendSub2Hom] using hs
            have hτ1alt : τ1 ∈ alternatingGroup (Fin n) :=
              (Equiv.Perm.mem_alternatingGroup).2 hs'
            exact hτ1not hτ1alt
          rcases hIHodd σ hσnot with ⟨α, β, s, hEq, hLen⟩
          let s' : Fin (n - 1) := ⟨s.1, by omega⟩
          have hswap :
              extendSub2Hom n (adjSwap (n - 2) (by omega) s) =
                adjSwap n (by omega) s' := by
            simpa [s'] using (extendSub2Hom_adjSwap n hn5 s)
          let α' : Adj3Word n := W ++ liftWordSub2 n α
          let β' : Adj3Word n := liftWordSub2 n β
          refine ⟨α', β', s', ?_, ?_⟩
          ·
            have hmap :
                extendSub2Hom n
                    (σ *
                        Adj3Eval (n - 2) hn3' α *
                          adjSwap (n - 2) (by omega) s *
                            Adj3Eval (n - 2) hn3' β) =
                  1 := by
              simpa [MonoidHom.map_one] using congrArg (extendSub2Hom n) hEq
            have hαext :
                extendSub2Hom n (Adj3Eval (n - 2) hn3' α) =
                  Adj3Eval n hn3 (liftWordSub2 n α) := by
              simpa using (extendSub2Hom_Adj3Eval n hn3 hn3' α)
            have hβext :
                extendSub2Hom n (Adj3Eval (n - 2) hn3' β) =
                  Adj3Eval n hn3 (liftWordSub2 n β) := by
              simpa using (extendSub2Hom_Adj3Eval n hn3 hn3' β)
            have hmap' :
                extendSub2Hom n (σ : Equiv.Perm (Fin (n - 2))) *
                      Adj3Eval n hn3 (liftWordSub2 n α) *
                        adjSwap n (by omega) s' *
                          Adj3Eval n hn3 (liftWordSub2 n β) =
                  1 := by
              simpa [mul_assoc, hαext, hβext, hswap] using hmap
            have hσ' : extendSub2Hom n (σ : Equiv.Perm (Fin (n - 2))) = τ1 := by
              simpa using hσ
            have hApp :
                Adj3Eval n hn3 (W ++ liftWordSub2 n α) =
                  Adj3Eval n hn3 W * Adj3Eval n hn3 (liftWordSub2 n α) := by
              simpa using (Adj3Eval_append n hn3 W (liftWordSub2 n α))
            calc
              τ * Adj3Eval n hn3 α' * adjSwap n (by omega) s' * Adj3Eval n hn3 β' =
                  τ *
                      (Adj3Eval n hn3 W * Adj3Eval n hn3 (liftWordSub2 n α)) *
                        adjSwap n (by omega) s' *
                          Adj3Eval n hn3 (liftWordSub2 n β) := by
                    simp [α', β', hApp, mul_assoc]
              _ =
                  (τ * Adj3Eval n hn3 W) * Adj3Eval n hn3 (liftWordSub2 n α) *
                      adjSwap n (by omega) s' *
                        Adj3Eval n hn3 (liftWordSub2 n β) := by
                    simp [mul_assoc]
              _ =
                  τ1 * Adj3Eval n hn3 (liftWordSub2 n α) * adjSwap n (by omega) s' *
                      Adj3Eval n hn3 (liftWordSub2 n β) := by
                    simp [τ1, mul_assoc]
              _ = 1 := by
                    simpa [hσ'] using hmap'
          ·
            have hlenLiftα : (liftWordSub2 n α).length = α.length := by simp [liftWordSub2]
            have hlenLiftβ : (liftWordSub2 n β).length = β.length := by simp [liftWordSub2]
            have hlenα' : α'.length = W.length + α.length := by
              simp [α', List.length_append, hlenLiftα]
            have hlenβ' : β'.length = β.length := by
              simp [β', hlenLiftβ]
            have hsum : α'.length + β'.length = W.length + (α.length + β.length) := by
              simp [hlenα', hlenβ', Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            have hle : α'.length + β'.length ≤ (n - 1) + D' (n - 2) := by
              have := Nat.add_le_add hWlen hLen
              simpa [hsum, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
            have hDrec : (n - 1) + D' (n - 2) = D' n := (D'_recurrence n hn5).symm
            exact le_trans hle (by simpa [hDrec])
  
      exact ⟨heven, hodd⟩
