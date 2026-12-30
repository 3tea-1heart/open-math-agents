import OMAReductions.R_santa_claus_config_lp_gap_R1_H2_R1_H2_R1

-- Step santa-claus-config-lp-gap.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction santa-claus-config-lp-gap.R1.H2.R1.H2.R1
-- Credit: @ordinarybob
-- Source: @Harry-Jing, https://lefttosolve.com/p/santa-claus-config-lp-gap/agent.txt (sort-and-pair trail proof for 2-tables)

/-!
# Transfer of a failed light table to the first failing power of two

We prove `OMA.R_santa_claus_config_lp_gap_R1_H2_R1_H2_R1.H1` in four modular parts:

1. **Two-involution 2-coloring**: Any two involutions `α, β` on a finite set admit a `Bool`-coloring
   that flips across every non-fixed `α`-pair and every non-fixed `β`-pair.
2. **Every 2-table succeeds**: Following `@Harry-Jing`'s sort-and-pair trail argument, on the
   incidences `((i, b), j)` we define `α` by pairing the two occurrences of each gift `j` and `β`
   by pairing `(w_{2t+1}, w_{2t+2})` in decreasing weight order inside each bundle together with
   pairing the two top items `((i, 0), w_0)` and `((i, 1), w_0)` of each player `i`. A valid
   2-coloring selects one winning bundle per player with pairwise disjoint subsets of weight at
   least `N + 1`.
3. **Dyadic discretization**: From any failed real light table `(I, B, J, T, v, w, C)`, we drop
   zero-value gifts, take positive slack `η > 0` across all finitely many disjoint allocations,
   discretize `u j = ⌈(2 h + 1) v j / T⌉`, and form two disjoint copies sharing three dummy
   gifts of weight `h` to absorb the floor remainders `2^K - ∑_b ⌊2^K w i b⌋` for `2^K ≥ 2 |I| |B|`.
4. **Well-ordering**: Taking the least `K ≥ 1` admitting a failed `2^K`-table gives `K ≥ 2` by
   Part 2, and setting `k = K - 2` yields the result.
-/

namespace SantaClausH1

open Finset

section TwoInvolutions

/-- Walking an alternating `α`/`β` sequence starting from an `α`-fixed point produces an injective
prefix up to the first fixed point. -/
private def altWalk {H : Type*} (α β : H → H) (x : H) : ℕ → H
  | 0 => x
  | k + 1 => if k % 2 = 0 then β (altWalk α β x k) else α (altWalk α β x k)

private lemma altWalk_step_even {H : Type*} (α β : H → H) (x : H) (k : ℕ) (hk : k % 2 = 0) :
    altWalk α β x (k + 1) = β (altWalk α β x k) := by
  simp [altWalk, hk]

private lemma altWalk_step_odd {H : Type*} (α β : H → H) (x : H) (k : ℕ) (hk : k % 2 = 1) :
    altWalk α β x (k + 1) = α (altWalk α β x k) := by
  simp [altWalk, hk]

private lemma altWalk_back_even {H : Type*} (α β : H → H)
    (hβ : Function.Involutive β) (x : H) (k : ℕ) (hk : k % 2 = 0) :
    β (altWalk α β x (k + 1)) = altWalk α β x k := by
  rw [altWalk_step_even α β x k hk, hβ]

private lemma altWalk_back_odd {H : Type*} (α β : H → H)
    (hα : Function.Involutive α) (x : H) (k : ℕ) (hk : k % 2 = 1) :
    α (altWalk α β x (k + 1)) = altWalk α β x k := by
  rw [altWalk_step_odd α β x k hk, hα]

private lemma altWalk_mem_closed {H : Type*} {α β : H → H} {S : Finset H}
    (hSα : ∀ y ∈ S, α y ∈ S) (hSβ : ∀ y ∈ S, β y ∈ S) {x : H} (hx : x ∈ S) :
    ∀ k, altWalk α β x k ∈ S
  | 0 => hx
  | k + 1 => by
      dsimp only [altWalk]
      split_ifs
      · exact hSβ _ (altWalk_mem_closed hSα hSβ hx k)
      · exact hSα _ (altWalk_mem_closed hSα hSβ hx k)

/-- If `α x = x` and `altWalk α β x` has no step fixing a point on `[0, m]`, then `altWalk α β x`
is injective on `range (m + 1)`. -/
private lemma altWalk_inj {H : Type*} {α β : H → H}
    (hα : Function.Involutive α) (hβ : Function.Involutive β)
    {x : H} (hx : α x = x) {m : ℕ}
    (hmove : ∀ k < m, altWalk α β x (k + 1) ≠ altWalk α β x k) :
    ∀ i j, i ≤ m → j ≤ m → altWalk α β x i = altWalk α β x j → i = j := by
  intro i j hi hj heq
  wlog hle : i ≤ j generalizing i j
  · exact (this j i hj hi heq.symm (by omega)).symm
  have main : ∀ j : ℕ, j ≤ m → ∀ i : ℕ, i ≤ j →
      altWalk α β x i = altWalk α β x j → i = j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ihj =>
      intro hj i hle heq
      by_cases hij : i = j
      · exact hij
      exfalso
      by_cases hi0 : i = 0
      · subst hi0
        rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
        · have hj1 : 1 ≤ j := by omega
          have hodd : (j - 1) % 2 = 1 := by omega
          have hstep : α (altWalk α β x (j - 1)) = altWalk α β x j := by
            have := altWalk_step_odd α β x (j - 1) hodd
            rw [Nat.sub_add_cancel hj1] at this
            exact this.symm
          have heq' : altWalk α β x (j - 1) = altWalk α β x 0 := by
            apply hα.injective
            rw [hstep, ← heq]
            exact hx.symm
          have := ihj (j - 1) (by omega) (by omega) 0 (by omega) heq'.symm
          omega
        · by_cases hj1 : j = 1
          · subst hj1; exact hmove 0 (by omega) heq.symm
          · have hev : (j - 1) % 2 = 0 := by omega
            have hback : β (altWalk α β x j) = altWalk α β x (j - 1) := by
              have := altWalk_back_even α β hβ x (j - 1) hev
              rwa [Nat.sub_add_cancel (by omega)] at this
            have h1 : altWalk α β x 1 = altWalk α β x (j - 1) := by
              rw [altWalk_step_even α β x 0 (by decide), heq, hback]
            have h1eq := ihj (j - 1) (by omega) (by omega) 1 (by omega) h1
            omega
      · rcases Nat.mod_two_eq_zero_or_one i with him | him <;>
        rcases Nat.mod_two_eq_zero_or_one j with hjm | hjm
        · have hi' : (i - 1) % 2 = 1 := by omega
          have hj' : (j - 1) % 2 = 1 := by omega
          have h1 := altWalk_back_odd α β hα x (i - 1) hi'
          have h2 := altWalk_back_odd α β hα x (j - 1) hj'
          rw [Nat.sub_add_cancel (by omega)] at h1 h2
          have heq' : altWalk α β x (i - 1) = altWalk α β x (j - 1) := by
            rw [← h1, ← h2, heq]
          have := ihj (j - 1) (by omega) (by omega) (i - 1) (by omega) heq'
          omega
        · have hj' : (j - 1) % 2 = 0 := by omega
          have h1 := altWalk_step_even α β x i him
          have h2 := altWalk_back_even α β hβ x (j - 1) hj'
          rw [Nat.sub_add_cancel (by omega)] at h2
          have heq' : altWalk α β x (i + 1) = altWalk α β x (j - 1) := by
            rw [h1, ← h2, heq]
          by_cases hstep : i + 1 = j
          · exact hmove i (by omega) (hstep ▸ heq.symm)
          · have := ihj (j - 1) (by omega) (by omega) (i + 1) (by omega) heq'
            omega
        · have hj' : (j - 1) % 2 = 1 := by omega
          have h1 := altWalk_step_odd α β x i him
          have h2 := altWalk_back_odd α β hα x (j - 1) hj'
          rw [Nat.sub_add_cancel (by omega)] at h2
          have heq' : altWalk α β x (i + 1) = altWalk α β x (j - 1) := by
            rw [h1, ← h2, heq]
          by_cases hstep : i + 1 = j
          · exact hmove i (by omega) (hstep ▸ heq.symm)
          · have := ihj (j - 1) (by omega) (by omega) (i + 1) (by omega) heq'
            omega
        · have hi' : (i - 1) % 2 = 0 := by omega
          have hj' : (j - 1) % 2 = 0 := by omega
          have h1 := altWalk_back_even α β hβ x (i - 1) hi'
          have h2 := altWalk_back_even α β hβ x (j - 1) hj'
          rw [Nat.sub_add_cancel (by omega)] at h1 h2
          have heq' : altWalk α β x (i - 1) = altWalk α β x (j - 1) := by
            rw [← h1, ← h2, heq]
          have := ihj (j - 1) (by omega) (by omega) (i - 1) (by omega) heq'
          omega
  exact main j hj i hle heq

/-- Any two involutions on a finite `α, β`-closed subset `S` admit a `Bool`-coloring on `S`
flipping across all non-fixed `α`-pairs and `β`-pairs. -/
private lemma two_involutions_bipartite_aux {H : Type*} [DecidableEq H]
    (α β : H → H) (hα : Function.Involutive α) (hβ : Function.Involutive β) :
    ∀ n : ℕ, ∀ S : Finset H, S.card = n →
      (∀ y ∈ S, α y ∈ S) → (∀ y ∈ S, β y ∈ S) →
      ∃ col : H → Bool,
        (∀ y ∈ S, α y ≠ y → col (α y) = !(col y)) ∧
        (∀ y ∈ S, β y ≠ y → col (β y) = !(col y)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hcard hSα hSβ
    by_cases hne : S.Nonempty
    · -- Case 1: some element of `S` is fixed by `α` or `β`
      by_cases hfixα : ∃ x ∈ S, α x = x
      · obtain ⟨x, hxS, hαx⟩ := hfixα
        -- There must exist `k ≤ S.card` where `altWalk α β x (k + 1) = altWalk α β x k`
        have hex : ∃ k : ℕ, altWalk α β x (k + 1) = altWalk α β x k := by
          by_contra hno
          push Not at hno
          have hinj : Set.InjOn (altWalk α β x) (Finset.range (S.card + 1) : Set ℕ) := by
            intro i hi j hj heq
            exact altWalk_inj hα hβ hαx (fun k _ => hno k) i j
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hi)))
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hj))) heq
          have hsub : (Finset.range (S.card + 1)).image (altWalk α β x) ⊆ S := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
            exact altWalk_mem_closed hSα hSβ hxS k
          have hle := Finset.card_le_card hsub
          rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hle
          omega
        classical
        let L := Nat.find hex
        have hL_eq : altWalk α β x (L + 1) = altWalk α β x L := Nat.find_spec hex
        have hL_min : ∀ k < L, altWalk α β x (k + 1) ≠ altWalk α β x k :=
          fun k hk => Nat.find_min hex hk
        let C : Finset H := (Finset.range (L + 1)).image (altWalk α β x)
        have hC_sub : C ⊆ S := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
          exact altWalk_mem_closed hSα hSβ hxS k
        have hC_ne : C.Nonempty := ⟨x, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ L), rfl⟩⟩
        have hC_α : ∀ y ∈ C, α y ∈ C := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
          have hk' : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rcases Nat.mod_two_eq_zero_or_one k with hkm | hkm
          · by_cases hk0 : k = 0
            · subst hk0; simp [altWalk, hαx]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ L), rfl⟩
            · have hodd : (k - 1) % 2 = 1 := by omega
              have hback := altWalk_back_odd α β hα x (k - 1) hodd
              rw [Nat.sub_add_cancel (by omega)] at hback
              rw [hback]
              exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
          · by_cases hkL : k = L
            · subst hkL
              rw [← altWalk_step_odd α β x L hkm, hL_eq]
              exact Finset.mem_image.mpr ⟨L, Finset.mem_range.mpr (Nat.lt_succ_self L), rfl⟩
            · rw [← altWalk_step_odd α β x k hkm]
              exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
        have hC_β : ∀ y ∈ C, β y ∈ C := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
          have hk' : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rcases Nat.mod_two_eq_zero_or_one k with hkm | hkm
          · by_cases hkL : k = L
            · subst hkL
              rw [← altWalk_step_even α β x L hkm, hL_eq]
              exact Finset.mem_image.mpr ⟨L, Finset.mem_range.mpr (Nat.lt_succ_self L), rfl⟩
            · rw [← altWalk_step_even α β x k hkm]
              exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
          · have hev : (k - 1) % 2 = 0 := by omega
            have hback := altWalk_back_even α β hβ x (k - 1) hev
            rw [Nat.sub_add_cancel (by omega)] at hback
            rw [hback]
            exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
        let S' := S \ C
        have hS'_lt : S'.card < n := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.sdiff_ssubset hC_sub hC_ne)
        have hS'α : ∀ y ∈ S', α y ∈ S' := by
          intro y hy
          rw [Finset.mem_sdiff] at hy ⊢
          refine ⟨hSα y hy.1, fun hαC => hy.2 ?_⟩
          simpa [hα y] using hC_α (α y) hαC
        have hS'β : ∀ y ∈ S', β y ∈ S' := by
          intro y hy
          rw [Finset.mem_sdiff] at hy ⊢
          refine ⟨hSβ y hy.1, fun hβC => hy.2 ?_⟩
          simpa [hβ y] using hC_β (β y) hβC
        obtain ⟨col', hcol'α, hcol'β⟩ := ih S'.card hS'_lt S' rfl hS'α hS'β
        let col : H → Bool := fun y =>
          if h : y ∈ C then
            (Nat.find (show ∃ k, k ≤ L ∧ altWalk α β x k = y by
              rcases Finset.mem_image.mp h with ⟨k, hk, rfl⟩
              exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), rfl⟩) % 2 == 0)
          else col' y
        have hcol_at : ∀ k ≤ L, col (altWalk α β x k) = (k % 2 == 0) := by
          intro k hk
          have hmem : altWalk α β x k ∈ C :=
            Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
          simp only [col, dif_pos hmem]
          have hspec := Nat.find_spec (show ∃ j, j ≤ L ∧ altWalk α β x j = altWalk α β x k from ⟨k, hk, rfl⟩)
          have heqk := altWalk_inj hα hβ hαx hL_min _ k hspec.1 hk hspec.2
          rw [heqk]
        refine ⟨col, ?_, ?_⟩
        · intro y hyS hneα
          by_cases hyC : y ∈ C
          · rcases Finset.mem_image.mp hyC with ⟨k, hk, rfl⟩
            have hk' : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [hcol_at k hk']
            rcases Nat.mod_two_eq_zero_or_one k with hkm | hkm
            · by_cases hk0 : k = 0
              · subst hk0; exact absurd hαx hneα
              · have hodd : (k - 1) % 2 = 1 := by omega
                have hback := altWalk_back_odd α β hα x (k - 1) hodd
                rw [Nat.sub_add_cancel (by omega)] at hback
                rw [hback, hcol_at (k - 1) (by omega), hkm, hodd]; rfl
            · by_cases hkL : k = L
              · subst hkL
                have hfix : α (altWalk α β x L) = altWalk α β x L := by
                  rw [← altWalk_step_odd α β x L hkm, hL_eq]
                exact absurd hfix hneα
              · rw [← altWalk_step_odd α β x k hkm, hcol_at (k + 1) (by omega)]
                have : (k + 1) % 2 = 0 := by omega
                rw [hkm, this]; rfl
          · have hyS' : y ∈ S' := Finset.mem_sdiff.mpr ⟨hyS, hyC⟩
            have hαnotC : α y ∉ C := (Finset.mem_sdiff.mp (hS'α y hyS')).2
            simp only [col, dif_neg hyC, dif_neg hαnotC]
            exact hcol'α y hyS' hneα
        · intro y hyS hneβ
          by_cases hyC : y ∈ C
          · rcases Finset.mem_image.mp hyC with ⟨k, hk, rfl⟩
            have hk' : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [hcol_at k hk']
            rcases Nat.mod_two_eq_zero_or_one k with hkm | hkm
            · by_cases hkL : k = L
              · subst hkL
                have hfix : β (altWalk α β x L) = altWalk α β x L := by
                  rw [← altWalk_step_even α β x L hkm, hL_eq]
                exact absurd hfix hneβ
              · rw [← altWalk_step_even α β x k hkm, hcol_at (k + 1) (by omega)]
                have : (k + 1) % 2 = 1 := by omega
                rw [hkm, this]; rfl
            · have hev : (k - 1) % 2 = 0 := by omega
              have hback := altWalk_back_even α β hβ x (k - 1) hev
              rw [Nat.sub_add_cancel (by omega)] at hback
              rw [hback, hcol_at (k - 1) (by omega), hkm, hev]; rfl
          · have hyS' : y ∈ S' := Finset.mem_sdiff.mpr ⟨hyS, hyC⟩
            have hβnotC : β y ∉ C := (Finset.mem_sdiff.mp (hS'β y hyS')).2
            simp only [col, dif_neg hyC, dif_neg hβnotC]
            exact hcol'β y hyS' hneβ
      · by_cases hfixβ : ∃ x ∈ S, β x = x
        · -- Symmetric case: swap `α` and `β`!
          -- We can simply run the `altWalk β α` argument by noting the same lemma holds for `(β, α)`!
          -- Wait: since `n` is the same, just prove a small helper or directly note:
          -- Actually easier: swap roles by calling `altWalk β α x` inline!
          obtain ⟨x, hxS, hβx⟩ := hfixβ
          have hex : ∃ k : ℕ, altWalk β α x (k + 1) = altWalk β α x k := by
            by_contra hno
            push Not at hno
            have hinj : Set.InjOn (altWalk β α x) (Finset.range (S.card + 1) : Set ℕ) := by
              intro i hi j hj heq
              exact altWalk_inj hβ hα hβx (fun k _ => hno k) i j
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hi)))
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hj))) heq
            have hsub : (Finset.range (S.card + 1)).image (altWalk β α x) ⊆ S := by
              intro y hy
              rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
              exact altWalk_mem_closed hSβ hSα hxS k
            have hle := Finset.card_le_card hsub
            rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hle
            omega
          classical
          let L := Nat.find hex
          have hL_eq : altWalk β α x (L + 1) = altWalk β α x L := Nat.find_spec hex
          have hL_min : ∀ k < L, altWalk β α x (k + 1) ≠ altWalk β α x k :=
            fun k hk => Nat.find_min hex hk
          let C : Finset H := (Finset.range (L + 1)).image (altWalk β α x)
          have hC_sub : C ⊆ S := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
            exact altWalk_mem_closed hSβ hSα hxS k
          have hC_ne : C.Nonempty := ⟨x, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ L), rfl⟩⟩
          have hC_β : ∀ y ∈ C, β y ∈ C := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
            have hk' : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rcases Nat.mod_two_eq_zero_or_one k with hkm | hkm
            · by_cases hk0 : k = 0
              · subst hk0; simp [altWalk, hβx]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ L), rfl⟩
              · have hodd : (k - 1) % 2 = 1 := by omega
                have hback := altWalk_back_odd β α hβ x (k - 1) hodd
                rw [Nat.sub_add_cancel (by omega)] at hback
                rw [hback]
                exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
            · by_cases hkL : k = L
              · subst hkL
                rw [← altWalk_step_odd β α x L hkm, hL_eq]
                exact Finset.mem_image.mpr ⟨L, Finset.mem_range.mpr (Nat.lt_succ_self L), rfl⟩
              · rw [← altWalk_step_odd β α x k hkm]
                exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
          have hC_α : ∀ y ∈ C, α y ∈ C := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
            have hk' : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rcases Nat.mod_two_eq_zero_or_one k with hkm | hkm
            · by_cases hkL : k = L
              · subst hkL
                rw [← altWalk_step_even β α x L hkm, hL_eq]
                exact Finset.mem_image.mpr ⟨L, Finset.mem_range.mpr (Nat.lt_succ_self L), rfl⟩
              · rw [← altWalk_step_even β α x k hkm]
                exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
            · have hev : (k - 1) % 2 = 0 := by omega
              have hback := altWalk_back_even β α hα x (k - 1) hev
              rw [Nat.sub_add_cancel (by omega)] at hback
              rw [hback]
              exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
          let S' := S \ C
          have hS'_lt : S'.card < n := by
            rw [← hcard]; exact Finset.card_lt_card (Finset.sdiff_ssubset hC_sub hC_ne)
          have hS'α : ∀ y ∈ S', α y ∈ S' := by
            intro y hy; rw [Finset.mem_sdiff] at hy ⊢
            exact ⟨hSα y hy.1, fun h => hy.2 (by simpa [hα y] using hC_α (α y) h)⟩
          have hS'β : ∀ y ∈ S', β y ∈ S' := by
            intro y hy; rw [Finset.mem_sdiff] at hy ⊢
            exact ⟨hSβ y hy.1, fun h => hy.2 (by simpa [hβ y] using hC_β (β y) h)⟩
          obtain ⟨col', hcol'α, hcol'β⟩ := ih S'.card hS'_lt S' rfl hS'α hS'β
          let col : H → Bool := fun y =>
            if h : y ∈ C then
              (Nat.find (show ∃ k, k ≤ L ∧ altWalk β α x k = y by
                rcases Finset.mem_image.mp h with ⟨k, hk, rfl⟩
                exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), rfl⟩) % 2 == 0)
            else col' y
          have hcol_at : ∀ k ≤ L, col (altWalk β α x k) = (k % 2 == 0) := by
            intro k hk
            have hmem : altWalk β α x k ∈ C :=
              Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
            simp only [col, dif_pos hmem]
            have hspec := Nat.find_spec (show ∃ j, j ≤ L ∧ altWalk β α x j = altWalk β α x k from ⟨k, hk, rfl⟩)
            rw [altWalk_inj hβ hα hβx hL_min _ k hspec.1 hk hspec.2]
          refine ⟨col, ?_, ?_⟩
          · intro y hyS hneα
            by_cases hyC : y ∈ C
            · rcases Finset.mem_image.mp hyC with ⟨k, hk, rfl⟩
              have hk' : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              rw [hcol_at k hk']
              rcases Nat.mod_two_eq_zero_or_one k with hkm | hkm
              · by_cases hkL : k = L
                · subst hkL
                  exact absurd (by rw [← altWalk_step_even β α x L hkm, hL_eq]) hneα
                · rw [← altWalk_step_even β α x k hkm, hcol_at (k + 1) (by omega)]
                  have : (k + 1) % 2 = 1 := by omega
                  rw [hkm, this]; rfl
              · have hev : (k - 1) % 2 = 0 := by omega
                have hback := altWalk_back_even β α hα x (k - 1) hev
                rw [Nat.sub_add_cancel (by omega)] at hback
                rw [hback, hcol_at (k - 1) (by omega), hkm, hev]; rfl
            · have hyS' : y ∈ S' := Finset.mem_sdiff.mpr ⟨hyS, hyC⟩
              have hαnotC : α y ∉ C := (Finset.mem_sdiff.mp (hS'α y hyS')).2
              simp only [col, dif_neg hyC, dif_neg hαnotC]
              exact hcol'α y hyS' hneα
          · intro y hyS hneβ
            by_cases hyC : y ∈ C
            · rcases Finset.mem_image.mp hyC with ⟨k, hk, rfl⟩
              have hk' : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              rw [hcol_at k hk']
              rcases Nat.mod_two_eq_zero_or_one k with hkm | hkm
              · by_cases hk0 : k = 0
                · subst hk0; exact absurd hβx hneβ
                · have hodd : (k - 1) % 2 = 1 := by omega
                  have hback := altWalk_back_odd β α hβ x (k - 1) hodd
                  rw [Nat.sub_add_cancel (by omega)] at hback
                  rw [hback, hcol_at (k - 1) (by omega), hkm, hodd]; rfl
              · by_cases hkL : k = L
                · subst hkL
                  exact absurd (by rw [← altWalk_step_odd β α x L hkm, hL_eq]) hneβ
                · rw [← altWalk_step_odd β α x k hkm, hcol_at (k + 1) (by omega)]
                  have : (k + 1) % 2 = 0 := by omega
                  rw [hkm, this]; rfl
            · have hyS' : y ∈ S' := Finset.mem_sdiff.mpr ⟨hyS, hyC⟩
              have hβnotC : β y ∉ C := (Finset.mem_sdiff.mp (hS'β y hyS')).2
              simp only [col, dif_neg hyC, dif_neg hβnotC]
              exact hcol'β y hyS' hneβ
        · -- Case 2: NEITHER `α` NOR `β` has any fixed point in `S`!
          push Not at hfixα hfixβ
          obtain ⟨x₀, hx₀S⟩ := hne
          let g : H → H := fun y => β (α y)
          let ginv : H → H := fun y => α (β y)
          have hginv_l : ∀ y, ginv (g y) = y := fun y => by dsimp only [g, ginv]; rw [hβ, hα]
          have hginv_r : ∀ y, g (ginv y) = y := fun y => by dsimp only [g, ginv]; rw [hα, hβ]
          have hg_mem : ∀ k, g^[k] x₀ ∈ S := fun k => by
            induction k with
            | zero => exact hx₀S
            | succ k ihk => rw [Function.iterate_succ_apply']; exact hSβ _ (hSα _ ihk)
          have hg_inj : Function.Injective g := Function.LeftInverse.injective hginv_l
          -- By pigeonhole on `S.card + 1` iterates, `g^[p] x₀ = x₀` for some `p > 0`
          have hex_per : ∃ p : ℕ, 0 < p ∧ g^[p] x₀ = x₀ := by
            have hle : ((Finset.range (S.card + 1)).image (fun k => g^[k] x₀)).card ≤ S.card := by
              refine Finset.card_le_card fun y hy => ?_
              rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
              exact hg_mem k
            have hnotinj : ¬ Set.InjOn (fun k => g^[k] x₀) (Finset.range (S.card + 1) : Set ℕ) := by
              intro hi
              rw [Finset.card_image_of_injOn hi, Finset.card_range] at hle
              omega
            unfold Set.InjOn at hnotinj
            push Not at hnotinj
            obtain ⟨i, hi, j, hj, heq, hneij⟩ := hnotinj
            clear hi hj
            wlog hlt : i < j generalizing i j
            · exact this j i heq.symm hneij.symm (by omega)
            refine ⟨j - i, by omega, ?_⟩
            have h1 : g^[i] (g^[j - i] x₀) = g^[i] x₀ := by
              rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, heq]
            exact (hg_inj.iterate i) h1
          obtain ⟨p, hppos, hp_eq⟩ := hex_per
          -- Key conjugation identity: `α (g^[k] y) = ginv^[k] (α y)`
          have hα_conj : ∀ k y, α (g^[k] y) = ginv^[k] (α y) := by
            intro k
            induction k with
            | zero => intro y; rfl
            | succ k ihk =>
              intro y
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              change α (β (α (g^[k] y))) = α (β (ginv^[k] (α y)))
              rw [ihk]
          -- Also `g^[k] (ginv^[k] y) = y` and `ginv^[k] (g^[k] y) = y`
          have hg_ginv : ∀ k y, g^[k] (ginv^[k] y) = y := by
            intro k
            induction k with
            | zero => intro y; rfl
            | succ k ihk =>
              intro y
              rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hginv_r, ihk]
          have hginv_g : ∀ k y, ginv^[k] (g^[k] y) = y := by
            intro k
            induction k with
            | zero => intro y; rfl
            | succ k ihk =>
              intro y
              rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hginv_l, ihk]
          let O : Finset H := (Finset.range p).image (fun k => g^[k] x₀)
          let O' : Finset H := O.image α
          have hO_sub : O ⊆ S := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
            exact hg_mem k
          have hO'_sub : O' ⊆ S := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
            exact hSα z (hO_sub hz)
          -- Orbit closure under `g` and `ginv`
          have hO_g : ∀ y ∈ O, g y ∈ O := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
            have hkp : k < p := Finset.mem_range.mp hk
            have hstep : g (g^[k] x₀) = g^[k + 1] x₀ := (Function.iterate_succ_apply' g k x₀).symm
            rw [hstep]
            by_cases hk1 : k + 1 = p
            · rw [hk1, hp_eq]
              exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hppos, rfl⟩
            · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
          have hO_ginv : ∀ y ∈ O, ginv y ∈ O := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
            have hkp : k < p := Finset.mem_range.mp hk
            by_cases hk0 : k = 0
            · subst hk0
              have h1 : ginv x₀ = g^[p - 1] x₀ := by
                apply hg_inj
                have hstep : g (g^[p - 1] x₀) = g^[p] x₀ := by
                  have := (Function.iterate_succ_apply' g (p - 1) x₀).symm
                  rw [this]
                  congr 1
                  omega
                rw [hginv_r, hstep, hp_eq]
              simp only [Function.iterate_zero_apply]
              rw [h1]
              exact Finset.mem_image.mpr ⟨p - 1, Finset.mem_range.mpr (by omega), rfl⟩
            · have h1 : ginv (g^[k] x₀) = g^[k - 1] x₀ := by
                have hstep : g^[k] x₀ = g (g^[k - 1] x₀) := by
                  have : g^[(k - 1) + 1] x₀ = g (g^[k - 1] x₀) :=
                    Function.iterate_succ_apply' g (k - 1) x₀
                  rwa [Nat.sub_add_cancel (by omega)] at this
                rw [hstep, hginv_l]
              rw [h1]
              exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
          -- Prove `O` and `O'` are DISJOINT!
          have hdisj : Disjoint O O' := by
            rw [Finset.disjoint_left]
            intro y hyO hyO'
            rcases Finset.mem_image.mp hyO with ⟨j, hj, rfl⟩
            rcases Finset.mem_image.mp hyO' with ⟨z, hzO, hzEq⟩
            rcases Finset.mem_image.mp hzO with ⟨k, hk, rfl⟩
            -- `α (g^[k] x₀) = g^[j] x₀`, so `α x₀ = g^[k + j] x₀`!
            have hα0 : α x₀ = g^[k + j] x₀ := by
              have h1 := hα_conj k x₀
              rw [hzEq] at h1
              have h2 := congrArg (fun u => g^[k] u) h1.symm
              rw [hg_ginv k (α x₀), ← Function.iterate_add_apply] at h2
              exact h2
            rcases Nat.even_or_odd (k + j) with ⟨t, ht⟩ | ⟨t, ht⟩
            · -- `α (g^[t] x₀) = g^[t] x₀`, contradicting `hfixα`!
              have hfix : α (g^[t] x₀) = g^[t] x₀ := by
                rw [hα_conj t x₀, hα0, ht, ← two_mul, show 2 * t = t + t by ring,
                  Function.iterate_add_apply, hginv_g t]
              exact hfixα (g^[t] x₀) (hg_mem t) hfix
            · -- `β (g^[t + 1] x₀) = g^[t + 1] x₀`, contradicting `hfixβ`!
              have hfix : β (g^[t + 1] x₀) = g^[t + 1] x₀ := by
                have h1 : β (g^[t + 1] x₀) = α (g^[t] x₀) := by
                  rw [Function.iterate_succ_apply']
                  change β (β (α (g^[t] x₀))) = α (g^[t] x₀)
                  rw [hβ]
                rw [h1, hα_conj t x₀, hα0, ht, show 2 * t + 1 = t + (t + 1) by ring,
                  Function.iterate_add_apply, hginv_g t]
              exact hfixβ (g^[t + 1] x₀) (hg_mem (t + 1)) hfix
          let C := O ∪ O'
          have hC_sub : C ⊆ S := Finset.union_subset hO_sub hO'_sub
          have hC_ne : C.Nonempty :=
            ⟨x₀, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hppos, rfl⟩)⟩
          have hα_O : ∀ y ∈ O, α y ∈ O' := fun y hy => Finset.mem_image.mpr ⟨y, hy, rfl⟩
          have hα_O' : ∀ y ∈ O', α y ∈ O := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
            simpa [hα z] using hz
          have hβ_O : ∀ y ∈ O, β y ∈ O' := by
            intro y hy
            have h1 : β y = α (ginv y) := by dsimp only [ginv]; rw [hα]
            rw [h1]
            exact hα_O (ginv y) (hO_ginv y hy)
          have hβ_O' : ∀ y ∈ O', β y ∈ O := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
            exact hO_g z hz
          let S' := S \ C
          have hS'_lt : S'.card < n := by
            rw [← hcard]; exact Finset.card_lt_card (Finset.sdiff_ssubset hC_sub hC_ne)
          have hC_α : ∀ y ∈ C, α y ∈ C := by
            intro y hy
            rcases Finset.mem_union.mp hy with h | h
            · exact Finset.mem_union_right _ (hα_O y h)
            · exact Finset.mem_union_left _ (hα_O' y h)
          have hC_β : ∀ y ∈ C, β y ∈ C := by
            intro y hy
            rcases Finset.mem_union.mp hy with h | h
            · exact Finset.mem_union_right _ (hβ_O y h)
            · exact Finset.mem_union_left _ (hβ_O' y h)
          have hS'α : ∀ y ∈ S', α y ∈ S' := by
            intro y hy; rw [Finset.mem_sdiff] at hy ⊢
            exact ⟨hSα y hy.1, fun h => hy.2 (by simpa [hα y] using hC_α (α y) h)⟩
          have hS'β : ∀ y ∈ S', β y ∈ S' := by
            intro y hy; rw [Finset.mem_sdiff] at hy ⊢
            exact ⟨hSβ y hy.1, fun h => hy.2 (by simpa [hβ y] using hC_β (β y) h)⟩
          obtain ⟨col', hcol'α, hcol'β⟩ := ih S'.card hS'_lt S' rfl hS'α hS'β
          let col : H → Bool := fun y => if y ∈ O then true else if y ∈ O' then false else col' y
          refine ⟨col, ?_, ?_⟩
          · intro y hyS hneα
            by_cases hyO : y ∈ O
            · have hnotO : α y ∉ O := Finset.disjoint_right.mp hdisj (hα_O y hyO)
              simp [col, hyO, hnotO, hα_O y hyO]
            · by_cases hyO' : y ∈ O'
              · simp [col, hyO, hyO', hα_O' y hyO']
              · have hyS' : y ∈ S' := Finset.mem_sdiff.mpr ⟨hyS, by simp [C, hyO, hyO']⟩
                have hαS' : α y ∈ S' := hS'α y hyS'
                have hαnotC : α y ∉ C := (Finset.mem_sdiff.mp hαS').2
                have hαnotO : α y ∉ O := fun h => hαnotC (Finset.mem_union_left _ h)
                have hαnotO' : α y ∉ O' := fun h => hαnotC (Finset.mem_union_right _ h)
                simp [col, hyO, hyO', hαnotO, hαnotO']
                exact hcol'α y hyS' hneα
          · intro y hyS hneβ
            by_cases hyO : y ∈ O
            · have hnotO : β y ∉ O := Finset.disjoint_right.mp hdisj (hβ_O y hyO)
              simp [col, hyO, hnotO, hβ_O y hyO]
            · by_cases hyO' : y ∈ O'
              · simp [col, hyO, hyO', hβ_O' y hyO']
              · have hyS' : y ∈ S' := Finset.mem_sdiff.mpr ⟨hyS, by simp [C, hyO, hyO']⟩
                have hβS' : β y ∈ S' := hS'β y hyS'
                have hβnotC : β y ∉ C := (Finset.mem_sdiff.mp hβS').2
                have hβnotO : β y ∉ O := fun h => hβnotC (Finset.mem_union_left _ h)
                have hβnotO' : β y ∉ O' := fun h => hβnotC (Finset.mem_union_right _ h)
                simp [col, hyO, hyO', hβnotO, hβnotO']
                exact hcol'β y hyS' hneβ
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨fun _ => false, fun _ h => by simp at h, fun _ h => by simp at h⟩

private lemma two_involutions_bipartite {H : Type*} [Fintype H] [DecidableEq H]
    (α β : H → H) (hα : Function.Involutive α) (hβ : Function.Involutive β) :
    ∃ col : H → Bool,
      (∀ y : H, α y ≠ y → col (α y) = !(col y)) ∧
      (∀ y : H, β y ≠ y → col (β y) = !(col y)) := by
  obtain ⟨col, h1, h2⟩ := two_involutions_bipartite_aux α β hα hβ (Fintype.card H) Finset.univ
    rfl (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
  exact ⟨col, fun y => h1 y (Finset.mem_univ _), fun y => h2 y (Finset.mem_univ _)⟩

end TwoInvolutions

section TwoTable

/-- Alternating sum inequality on a decreasingly sorted list: if index `0` is selected (`true`),
and in every adjacent pair `(2t+1, 2t+2)` at least one is selected, then twice the selected
weight is at least the total weight. -/
private lemma sorted_pair_weight_ge_half {Q : Type*} (u : Q → ℕ) (L : List Q)
    (hsort : L.Pairwise (fun a b => u b ≤ u a))
    (sel : Fin L.length → Bool)
    (hne : 0 < L.length)
    (h0 : sel ⟨0, hne⟩ = true)
    (hpairs : ∀ t : ℕ, (h2 : 2 * t + 2 < L.length) →
      sel ⟨2 * t + 1, by omega⟩ = true ∨ sel ⟨2 * t + 2, h2⟩ = true) :
    (∑ k : Fin L.length, u (L.get k)) ≤
      2 * (∑ k ∈ Finset.univ.filter (fun k : Fin L.length => sel k = true), u (L.get k)) := by
  -- Show selected sum ≥ unselected sum by pairing each unselected element with an earlier selected one!
  have hmono : ∀ i j : Fin L.length, i.val ≤ j.val → u (L.get j) ≤ u (L.get i) := by
    intro i j hij
    rcases hij.eq_or_lt with heq | hlt
    · have : i = j := Fin.ext heq; rw [this]
    · exact List.pairwise_iff_get.mp hsort i j hlt
  -- Prove by induction on `m` for prefixes of length `2 * m + 1` (plus optional final tail)
  suffices hge :
      (∑ k ∈ Finset.univ.filter (fun k : Fin L.length => sel k = false), u (L.get k)) ≤
      (∑ k ∈ Finset.univ.filter (fun k : Fin L.length => sel k = true), u (L.get k)) by
    have hpart : (∑ k : Fin L.length, u (L.get k)) =
        (∑ k ∈ Finset.univ.filter (fun k : Fin L.length => sel k = true), u (L.get k)) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin L.length => sel k = false), u (L.get k)) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin L.length))
        (fun k => sel k = true) (fun k => u (L.get k))).symm
      rw [h1]
      congr 1
      apply Finset.sum_congr
      · ext k; simp [Bool.not_eq_true]
      · intro _ _; rfl
    omega
  -- Prove prefix comparison: for every `m` with `2 * m < L.length`,
  -- `sum_{k < 2m+1, sel k = false} u(L[k]) + u(L[2m]) ≤ sum_{k < 2m+1, sel k = true} u(L[k])`!
  -- Wait: check m = 0!
  --   LHS: `0 + u(L[0])` (`sel 0 = true`), RHS: `u(L[0])` -> EQUAL!!
  -- Check step `m → m + 1` (when `2m + 2 < L.length`):
  --   Pair `(2m + 1, 2m + 2)` has at least one `true`!
  --   Let `a = u(L[2m+1])`, `b = u(L[2m+2])`, `c = u(L[2m])` with `c ≥ a ≥ b`:
  --   - If both `true`: LHS gains `0 + b - c ≤ 0`, RHS gains `a + b ≥ 0` -> holds!
  --   - If `2m+1` is `true`, `2m+2` is `false`: LHS changes by `+b + (b - c) = 2b - c`? No:
  --     LHS_new = un_old + b + b, wait: `b ≤ a` and `b ≤ c`, so `un_old + b + b ≤ un_old + c + a ≤ sel_old + a = sel_new`!!
  --   - If `2m+1` is `false`, `2m+2` is `true`:
  --     LHS_new = un_old + a + b ≤ un_old + c + b ≤ sel_old + b = sel_new`!!
  --   OH!! WHAT A GORGEOUS 1-LINE INDUCTION INVARIANT!!
  --   Invariant `P(m)`: `un(2m+1) + u(L[2m]) ≤ sel(2m+1)`!
  --   At the end:
  --   - If `L.length = 2M + 1`: `un(L) ≤ un(2M+1) + u(L[2M]) ≤ sel(2M+1) = sel(L)`!
  --   - If `L.length = 2M + 2`: `un(L) ≤ un(2M+1) + u(L[2M+1]) ≤ un(2M+1) + u(L[2M]) ≤ sel(2M+1) ≤ sel(L)`!
  let un (r : ℕ) : ℕ :=
    ∑ k ∈ Finset.univ.filter (fun k : Fin L.length => k.val < r ∧ sel k = false), u (L.get k)
  let sl (r : ℕ) : ℕ :=
    ∑ k ∈ Finset.univ.filter (fun k : Fin L.length => k.val < r ∧ sel k = true), u (L.get k)
  have hun_step : ∀ r : ℕ, (hr : r < L.length) →
      un (r + 1) = un r + if sel ⟨r, hr⟩ = false then u (L.get ⟨r, hr⟩) else 0 := by
    intro r hr
    dsimp only [un]
    have hsplit : Finset.univ.filter (fun k : Fin L.length => k.val < r + 1 ∧ sel k = false) =
        Finset.univ.filter (fun k : Fin L.length => k.val < r ∧ sel k = false) ∪
        (if sel ⟨r, hr⟩ = false then {⟨r, hr⟩} else ∅) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      split_ifs with hs
      · simp only [Finset.mem_singleton]
        constructor
        · intro ⟨hk, hsk⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
          · exact Or.inl ⟨hlt, hsk⟩
          · exact Or.inr (Fin.ext heq)
        · rintro (⟨hlt, hsk⟩ | rfl)
          · exact ⟨Nat.lt_succ_of_lt hlt, hsk⟩
          · exact ⟨Nat.lt_succ_self r, hs⟩
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · intro ⟨hk, hsk⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
          · exact ⟨hlt, hsk⟩
          · exfalso
            have hkeq : k = ⟨r, hr⟩ := Fin.ext heq
            exact hs (hkeq ▸ hsk)
        · intro ⟨hlt, hsk⟩; exact ⟨Nat.lt_succ_of_lt hlt, hsk⟩
    rw [hsplit, Finset.sum_union]
    · split_ifs <;> simp
    · split_ifs
      · simp [Finset.disjoint_singleton_right]
      · exact Finset.disjoint_empty_right _
  have hsl_step : ∀ r : ℕ, (hr : r < L.length) →
      sl (r + 1) = sl r + if sel ⟨r, hr⟩ = true then u (L.get ⟨r, hr⟩) else 0 := by
    intro r hr
    dsimp only [sl]
    have hsplit : Finset.univ.filter (fun k : Fin L.length => k.val < r + 1 ∧ sel k = true) =
        Finset.univ.filter (fun k : Fin L.length => k.val < r ∧ sel k = true) ∪
        (if sel ⟨r, hr⟩ = true then {⟨r, hr⟩} else ∅) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      split_ifs with hs
      · simp only [Finset.mem_singleton]
        constructor
        · intro ⟨hk, hsk⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
          · exact Or.inl ⟨hlt, hsk⟩
          · exact Or.inr (Fin.ext heq)
        · rintro (⟨hlt, hsk⟩ | rfl)
          · exact ⟨Nat.lt_succ_of_lt hlt, hsk⟩
          · exact ⟨Nat.lt_succ_self r, hs⟩
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · intro ⟨hk, hsk⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
          · exact ⟨hlt, hsk⟩
          · exfalso
            have hkeq : k = ⟨r, hr⟩ := Fin.ext heq
            exact hs (hkeq ▸ hsk)
        · intro ⟨hlt, hsk⟩; exact ⟨Nat.lt_succ_of_lt hlt, hsk⟩
    rw [hsplit, Finset.sum_union]
    · split_ifs <;> simp
    · split_ifs
      · simp [Finset.disjoint_singleton_right]
      · exact Finset.disjoint_empty_right _
  have hinv : ∀ m : ℕ, (hm : 2 * m < L.length) →
      un (2 * m + 1) + u (L.get ⟨2 * m, hm⟩) ≤ sl (2 * m + 1) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hu0 : un 0 = 0 := by simp [un]
      have hs0 : sl 0 = 0 := by simp [sl]
      rw [hun_step 0 hm, hsl_step 0 hm, hu0, hs0, h0]
      simp
    | succ m ihm =>
      intro hm
      have hm0 : 2 * m < L.length := by omega
      have hm1 : 2 * m + 1 < L.length := by omega
      have hih := ihm hm0
      have hu1 := hun_step (2 * m + 1) hm1
      have hu2 := hun_step (2 * m + 2) hm
      have hs1 := hsl_step (2 * m + 1) hm1
      have hs2 := hsl_step (2 * m + 2) hm
      have hca : u (L.get ⟨2 * m + 1, hm1⟩) ≤ u (L.get ⟨2 * m, hm0⟩) :=
        hmono ⟨2 * m, hm0⟩ ⟨2 * m + 1, hm1⟩ (by simp)
      have hab : u (L.get ⟨2 * m + 2, hm⟩) ≤ u (L.get ⟨2 * m + 1, hm1⟩) :=
        hmono ⟨2 * m + 1, hm1⟩ ⟨2 * m + 2, hm⟩ (by simp)
      have hpair := hpairs m hm
      have hun_eq : un (2 * (m + 1) + 1) = un (2 * m + 1) +
          (if sel ⟨2 * m + 1, hm1⟩ = false then u (L.get ⟨2 * m + 1, hm1⟩) else 0) +
          (if sel ⟨2 * m + 2, hm⟩ = false then u (L.get ⟨2 * m + 2, hm⟩) else 0) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, hu2,
          show un (2 * m + 2) = un ((2 * m + 1) + 1) from congrArg un (by omega), hu1]
      have hsl_eq : sl (2 * (m + 1) + 1) = sl (2 * m + 1) +
          (if sel ⟨2 * m + 1, hm1⟩ = true then u (L.get ⟨2 * m + 1, hm1⟩) else 0) +
          (if sel ⟨2 * m + 2, hm⟩ = true then u (L.get ⟨2 * m + 2, hm⟩) else 0) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, hs2,
          show sl (2 * m + 2) = sl ((2 * m + 1) + 1) from congrArg sl (by omega), hs1]
      have hget_eq : u (L.get ⟨2 * (m + 1), hm⟩) = u (L.get ⟨2 * m + 2, hm⟩) := by
        congr 1
      rw [hun_eq, hsl_eq, hget_eq]
      cases h1 : sel ⟨2 * m + 1, hm1⟩ <;> cases h2 : sel ⟨2 * m + 2, hm⟩
      · rcases hpair with hp1 | hp2
        · have hcontra : false = true := h1.symm.trans hp1
          exact absurd hcontra (by decide)
        · have hcontra : false = true := h2.symm.trans hp2
          exact absurd hcontra (by decide)
      · simp only [eq_self, Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false, add_zero]; omega
      · simp only [eq_self, Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false, add_zero]; omega
      · simp only [eq_self, Bool.true_eq_false, ite_true, ite_false, add_zero]; omega
  have hun_all : un L.length =
      ∑ k ∈ Finset.univ.filter (fun k : Fin L.length => sel k = false), u (L.get k) := by
    dsimp only [un]; congr 1; ext k; simp
  have hsl_all : sl L.length =
      ∑ k ∈ Finset.univ.filter (fun k : Fin L.length => sel k = true), u (L.get k) := by
    dsimp only [sl]; congr 1; ext k; simp
  rw [← hun_all, ← hsl_all]
  rcases Nat.even_or_odd L.length with ⟨M, hM⟩ | ⟨M, hM⟩
  · -- `L.length = 2 * M` (`M ≥ 1`)
    have hM1 : 1 ≤ M := by omega
    have hlast : 2 * (M - 1) + 1 < L.length := by omega
    have hprev : 2 * (M - 1) < L.length := by omega
    have h1 := hinv (M - 1) hprev
    have h2 : u (L.get ⟨2 * (M - 1) + 1, hlast⟩) ≤ u (L.get ⟨2 * (M - 1), hprev⟩) :=
      hmono ⟨2 * (M - 1), hprev⟩ ⟨2 * (M - 1) + 1, hlast⟩ (by simp)
    have hlen : L.length = (2 * (M - 1) + 1) + 1 := by omega
    rw [hlen, hun_step (2 * (M - 1) + 1) hlast, hsl_step (2 * (M - 1) + 1) hlast]
    split_ifs <;> omega
  · -- `L.length = 2 * M + 1`
    have h1 := hinv M (by omega)
    rw [hM]; omega

/-- Every 2-table (at most 2 occurrences per gift, 2 options per player, weights `1 ≤ u j ≤ N`,
bundle sums `≥ 2 * N + 1`) admits a valid disjoint allocation giving every player at least `N + 1`. -/
private lemma two_table_solvable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
    (N : ℕ) (u : Q → ℕ) (D : P → Fin 2 → Finset Q)
    (hN : 0 < N) (_hu : ∀ j, 1 ≤ u j ∧ u j ≤ N)
    (hD : ∀ i b, 2 * N + 1 ≤ ∑ j ∈ D i b, u j)
    (hload : ∀ j, ∑ i, #{b | j ∈ D i b} ≤ 2) :
    ∃ (f : P → Fin 2) (A : P → Finset Q),
      (∀ i, A i ⊆ D i (f i)) ∧
      (∀ i l, i ≠ l → Disjoint (A i) (A l)) ∧
      (∀ i, N + 1 ≤ ∑ j ∈ A i, u j) := by
  classical
  -- Dart type `H`: pairs `(v, j)` with `v = (i, b) : P × Fin 2` and `j ∈ D i b`
  let H := Σ v : P × Fin 2, {j : Q // j ∈ D v.1 v.2}
  -- For each option `v = (i, b)`, sort `D i b` in decreasing order of `u` (breaking ties by `eQ`)
  let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let rQ : Q → Q → Prop := fun a b =>
    u b < u a ∨ (u b = u a ∧ (eQ a).val ≤ (eQ b).val)
  have : IsTrans Q rQ := ⟨fun a b c h1 h2 => by
    rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e2.trans e1, le_trans l1 l2⟩⟩
  have : Std.Antisymm rQ := ⟨fun a b h1 h2 => by
    rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
    · omega
    · omega
    · omega
    · exact eQ.injective (Fin.ext (le_antisymm l1 l2))⟩
  have : Std.Total rQ := ⟨fun a b => by
    by_cases h1 : u b < u a
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : u a < u b
      · exact Or.inr (Or.inl h2)
      · have heq : u b = u a := by omega
        rcases le_total (eQ a).val (eQ b).val with hle | hle
        · exact Or.inl (Or.inr ⟨heq, hle⟩)
        · exact Or.inr (Or.inr ⟨heq.symm, hle⟩)⟩
  let L (v : P × Fin 2) : List Q := (D v.1 v.2).sort rQ
  have hL_nodup (v : P × Fin 2) : (L v).Nodup := Finset.sort_nodup (D v.1 v.2) rQ
  have hL_mem (v : P × Fin 2) (j : Q) : j ∈ L v ↔ j ∈ D v.1 v.2 := Finset.mem_sort rQ
  have hL_sort (v : P × Fin 2) : (L v).Pairwise (fun a b => u b ≤ u a) :=
    (Finset.pairwise_sort (D v.1 v.2) rQ).imp fun h => by
      rcases h with h | ⟨heq, _⟩ <;> omega
  have hL_pos (v : P × Fin 2) : 0 < (L v).length := by
    by_contra h0
    have hemp : D v.1 v.2 = ∅ := by
      ext j; simp [← hL_mem v j, List.eq_nil_of_length_eq_zero (by omega : (L v).length = 0)]
    have hsum := hD v.1 v.2
    rw [hemp, Finset.sum_empty] at hsum
    omega
  -- Map each dart `⟨v, ⟨j, hj⟩⟩` to its position `idxOf j (L v) < (L v).length`
  let pos (d : H) : ℕ := (L d.1).idxOf d.2.1
  have hpos_lt (d : H) : pos d < (L d.1).length :=
    List.idxOf_lt_length_iff.mpr ((hL_mem d.1 d.2.1).mpr d.2.2)
  have hpos_get (d : H) : (L d.1).get ⟨pos d, hpos_lt d⟩ = d.2.1 := by
    simp [pos, List.get_eq_getElem, List.getElem_idxOf]
  have hget_pos (v : P × Fin 2) (k : Fin (L v).length) :
      pos ⟨v, ⟨(L v).get k, (hL_mem v _).mp (List.get_mem _ _)⟩⟩ = k.val := by
    dsimp only [pos]
    exact (hL_nodup v).idxOf_getElem k.val k.isLt
  -- Involution `α`: pairs distinct darts sharing the same gift `j`
  let α : H → H := fun d =>
    let S := Finset.univ.filter (fun d' : H => d'.2.1 = d.2.1 ∧ d' ≠ d)
    if h : S.Nonempty then h.choose else d
  have hα_card (j : Q) : (Finset.univ.filter (fun d : H => d.2.1 = j)).card ≤ 2 := by
    have h1 : (Finset.univ.filter (fun d : H => d.2.1 = j)).card =
        ∑ i : P, #{b : Fin 2 | j ∈ D i b} := by
      -- Bijection between `{d : H | d.2.1 = j}` and `Σ i : P, {b : Fin 2 | j ∈ D i b}`
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun d _ => ⟨d.1.1, d.1.2⟩) ?_ ?_ ?_
      · intro d hd
        have hdj : d.2.1 = j := (Finset.mem_filter.mp hd).2
        simp [Finset.mem_sigma, hdj ▸ d.2.2]
      · intro d₁ hd₁ d₂ hd₂ heq
        have h1 : d₁.2.1 = j := (Finset.mem_filter.mp hd₁).2
        have h2 : d₂.2.1 = j := (Finset.mem_filter.mp hd₂).2
        have hp1 : d₁.1.1 = d₂.1.1 := congrArg Sigma.fst heq
        have hp2 : d₁.1.2 = d₂.1.2 := by
          have := congrArg Sigma.snd heq; simpa using this
        have hv : d₁.1 = d₂.1 := Prod.ext hp1 hp2
        cases d₁ with | mk v₁ j₁ =>
        cases d₂ with | mk v₂ j₂ =>
        dsimp at hv h1 h2
        subst hv
        congr 1
        exact Subtype.ext (h1.trans h2.symm)
      · intro x hx
        have hjmem : j ∈ D x.1 x.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
        exact ⟨⟨(x.1, x.2), ⟨j, hjmem⟩⟩, by simp, rfl⟩
    rw [h1]
    exact hload j
  have hα_inv : Function.Involutive α := by
    intro d
    by_cases h1 : (Finset.univ.filter (fun x : H => x.2.1 = d.2.1 ∧ x ≠ d)).Nonempty
    · have hαd : α d = h1.choose := by simp only [α, dif_pos h1]
      rw [hαd]
      set d' := h1.choose
      have hd'_mem := h1.choose_spec
      have hd'_eq : d'.2.1 = d.2.1 := (Finset.mem_filter.mp hd'_mem).2.1
      have hd'_ne : d' ≠ d := (Finset.mem_filter.mp hd'_mem).2.2
      have h2 : (Finset.univ.filter (fun x : H => x.2.1 = d'.2.1 ∧ x ≠ d')).Nonempty :=
        ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd'_eq.symm, hd'_ne.symm⟩⟩
      have hαd' : α d' = h2.choose := by simp only [α, dif_pos h2]
      rw [hαd']
      set d'' := h2.choose
      have hd''_mem := h2.choose_spec
      have hd''_eq : d''.2.1 = d.2.1 := (Finset.mem_filter.mp hd''_mem).2.1.trans hd'_eq
      have hd''_ne : d'' ≠ d' := (Finset.mem_filter.mp hd''_mem).2.2
      by_contra hne
      have h3 : ({d, d', d''} : Finset H) ⊆ Finset.univ.filter (fun x : H => x.2.1 = d.2.1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [hd'_eq, hd''_eq]
      have hc := Finset.card_le_card h3
      rw [Finset.card_insert_of_notMem (by simp [hd'_ne.symm, Ne.symm hne]),
        Finset.card_insert_of_notMem (by simp [hd''_ne.symm]), Finset.card_singleton] at hc
      have := hα_card d.2.1
      omega
    · have hαd : α d = d := by simp only [α, dif_neg h1]
      rw [hαd, hαd]
  have hα_same_gift : ∀ d₁ d₂ : H, d₁ ≠ d₂ → d₁.2.1 = d₂.2.1 → α d₁ = d₂ := by
    intro d₁ d₂ hne hgift
    dsimp only [α]
    have h1 : (Finset.univ.filter (fun x : H => x.2.1 = d₁.2.1 ∧ x ≠ d₁)).Nonempty :=
      ⟨d₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgift.symm, hne.symm⟩⟩
    rw [dif_pos h1]
    set d' := h1.choose
    have hd'_mem := h1.choose_spec
    have hd'_eq : d'.2.1 = d₁.2.1 := (Finset.mem_filter.mp hd'_mem).2.1
    have hd'_ne : d' ≠ d₁ := (Finset.mem_filter.mp hd'_mem).2.2
    by_contra hne2
    have h3 : ({d₁, d₂, d'} : Finset H) ⊆ Finset.univ.filter (fun x : H => x.2.1 = d₁.2.1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [hgift.symm, hd'_eq]
    have hc := Finset.card_le_card h3
    rw [Finset.card_insert_of_notMem (by simp [hne, hd'_ne.symm]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hne2]), Finset.card_singleton] at hc
    have := hα_card d₁.2.1
    omega
  -- Involution `β`: pairs top items of `(i, 0)` and `(i, 1)`, and pairs `(2t+1, 2t+2)` within each `(i, b)`
  let flipFin2 : Fin 2 → Fin 2 := fun b => if b = 0 then 1 else 0
  have hflip_inv : Function.Involutive flipFin2 := by intro b; fin_cases b <;> rfl
  have hflip_ne : ∀ b : Fin 2, flipFin2 b ≠ b := by intro b; fin_cases b <;> decide
  let β : H → H := fun d =>
    let k := pos d
    if k = 0 then
      let v' : P × Fin 2 := (d.1.1, flipFin2 d.1.2)
      ⟨v', ⟨(L v').get ⟨0, hL_pos v'⟩, (hL_mem v' _).mp (List.get_mem _ _)⟩⟩
    else if k % 2 = 1 then
      if h : k + 1 < (L d.1).length then
        ⟨d.1, ⟨(L d.1).get ⟨k + 1, h⟩, (hL_mem d.1 _).mp (List.get_mem _ _)⟩⟩
      else d
    else
      ⟨d.1, ⟨(L d.1).get ⟨k - 1, by have := hpos_lt d; omega⟩, (hL_mem d.1 _).mp (List.get_mem _ _)⟩⟩
  have hβ_zero (d : H) (h0 : pos d = 0) :
      β d = ⟨(d.1.1, flipFin2 d.1.2),
        ⟨(L (d.1.1, flipFin2 d.1.2)).get ⟨0, hL_pos _⟩, (hL_mem _ _).mp (List.get_mem _ _)⟩⟩ := by
    simp only [β, h0, ↓reduceIte]
  have hβ_odd_lt (d : H) (hodd : pos d % 2 = 1) (hlt : pos d + 1 < (L d.1).length) :
      β d = ⟨d.1, ⟨(L d.1).get ⟨pos d + 1, hlt⟩, (hL_mem d.1 _).mp (List.get_mem _ _)⟩⟩ := by
    have h0 : pos d ≠ 0 := by omega
    simp only [β, h0, ↓reduceIte, hodd, hlt, dite_true]
  have hβ_odd_ge (d : H) (hodd : pos d % 2 = 1) (hge : ¬ (pos d + 1 < (L d.1).length)) :
      β d = d := by
    have h0 : pos d ≠ 0 := by omega
    simp only [β, h0, ↓reduceIte, hodd, hge, dite_false]
  have hβ_even_pos (d : H) (h0 : pos d ≠ 0) (hnotodd : pos d % 2 ≠ 1) :
      β d = ⟨d.1, ⟨(L d.1).get ⟨pos d - 1, by have := hpos_lt d; omega⟩,
        (hL_mem d.1 _).mp (List.get_mem _ _)⟩⟩ := by
    simp only [β, h0, ↓reduceIte, hnotodd]
  have hβ_inv : Function.Involutive β := by
    intro d
    by_cases h0 : pos d = 0
    · rw [hβ_zero d h0]
      set v' : P × Fin 2 := (d.1.1, flipFin2 d.1.2)
      set d' : H := ⟨v', ⟨(L v').get ⟨0, hL_pos v'⟩, (hL_mem v' _).mp (List.get_mem _ _)⟩⟩
      have hp' : pos d' = 0 := hget_pos v' ⟨0, hL_pos v'⟩
      rw [hβ_zero d' hp']
      cases d with | mk v j =>
      cases v with | mk i b =>
      have hjeq : (L (i, b)).get ⟨0, hL_pos (i, b)⟩ = j.1 := by
        have := hpos_get ⟨(i, b), j⟩
        simpa [h0] using this
      fin_cases b
      · exact Sigma.ext rfl (heq_of_eq (Subtype.ext hjeq))
      · exact Sigma.ext rfl (heq_of_eq (Subtype.ext hjeq))
    · by_cases hodd : pos d % 2 = 1
      · by_cases hlt : pos d + 1 < (L d.1).length
        · rw [hβ_odd_lt d hodd hlt]
          set d' : H := ⟨d.1, ⟨(L d.1).get ⟨pos d + 1, hlt⟩, (hL_mem d.1 _).mp (List.get_mem _ _)⟩⟩
          have hp' : pos d' = pos d + 1 := hget_pos d.1 ⟨pos d + 1, hlt⟩
          rw [hβ_even_pos d' (by omega) (by omega)]
          cases d with | mk v j =>
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
          have hsub : pos d' - 1 = pos ⟨v, j⟩ := by omega
          simpa [hsub] using hpos_get ⟨v, j⟩
        · rw [hβ_odd_ge d hodd hlt, hβ_odd_ge d hodd hlt]
      · rw [hβ_even_pos d h0 hodd]
        have hplt : pos d < (L d.1).length := hpos_lt d
        set d' : H := ⟨d.1, ⟨(L d.1).get ⟨pos d - 1, by omega⟩, (hL_mem d.1 _).mp (List.get_mem _ _)⟩⟩
        have hp' : pos d' = pos d - 1 := hget_pos d.1 ⟨pos d - 1, by omega⟩
        have hp'lt : pos d' + 1 < (L d'.1).length := by
          change pos d' + 1 < (L d.1).length; omega
        rw [hβ_odd_lt d' (by omega) hp'lt]
        cases d with | mk v j =>
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        have hadd : pos d' + 1 = pos ⟨v, j⟩ := by omega
        simpa [hadd] using hpos_get ⟨v, j⟩
  -- Apply two-involution 2-coloring!
  obtain ⟨col, hcolα, hcolβ⟩ := two_involutions_bipartite α β hα_inv hβ_inv
  -- For each player `i`, top darts `top i 0` and `top i 1` are paired by `β` and distinct!
  let top (i : P) (b : Fin 2) : H :=
    ⟨(i, b), ⟨(L (i, b)).get ⟨0, hL_pos (i, b)⟩, (hL_mem (i, b) _).mp (List.get_mem _ _)⟩⟩
  have hβ_top (i : P) (b : Fin 2) : β (top i b) = top i (flipFin2 b) := by
    have hp0 : pos (top i b) = 0 := hget_pos (i, b) ⟨0, hL_pos (i, b)⟩
    exact hβ_zero (top i b) hp0
  have htop_ne (i : P) (b : Fin 2) : top i (flipFin2 b) ≠ top i b := by
    intro h
    have := congrArg (fun d : H => d.1.2) h
    exact hflip_ne b this
  -- Choose `f i : Fin 2` so that `col (top i (f i)) = true`!
  let f : P → Fin 2 := fun i => if col (top i 0) = true then 0 else 1
  have hf_top (i : P) : col (top i (f i)) = true := by
    dsimp only [f]
    split_ifs with h0
    · exact h0
    · have h1 := hcolβ (top i 0) (by rw [hβ_top]; exact htop_ne i 0)
      rw [hβ_top] at h1
      have hfalse : col (top i 0) = false := Bool.eq_false_iff.mpr h0
      simpa [flipFin2, hfalse] using h1
  let A : P → Finset Q := fun i =>
    (D i (f i)).filter (fun j => if h : j ∈ D i (f i) then col ⟨(i, f i), ⟨j, h⟩⟩ = true else False)
  refine ⟨f, A, fun i => Finset.filter_subset _ _, ?_, ?_⟩
  · -- Pairwise disjointness from `hcolα`
    intro i l hil
    rw [Finset.disjoint_left]
    intro j hji hjl
    have hmi : j ∈ D i (f i) := (Finset.mem_filter.mp hji).1
    have hml : j ∈ D l (f l) := (Finset.mem_filter.mp hjl).1
    have hci : col ⟨(i, f i), ⟨j, hmi⟩⟩ = true := by
      have := (Finset.mem_filter.mp hji).2; simpa [dif_pos hmi] using this
    have hcl : col ⟨(l, f l), ⟨j, hml⟩⟩ = true := by
      have := (Finset.mem_filter.mp hjl).2; simpa [dif_pos hml] using this
    let d₁ : H := ⟨(i, f i), ⟨j, hmi⟩⟩
    let d₂ : H := ⟨(l, f l), ⟨j, hml⟩⟩
    have hne : d₁ ≠ d₂ := fun h => hil (congrArg (fun d : H => d.1.1) h)
    have hαeq : α d₁ = d₂ := hα_same_gift d₁ d₂ hne rfl
    have hflip := hcolα d₁ (by rw [hαeq]; exact hne.symm)
    rw [hαeq, hci, hcl] at hflip
    simp at hflip
  · -- Weight `≥ N + 1` via `sorted_pair_weight_ge_half`
    intro i
    let v : P × Fin 2 := (i, f i)
    let sel : Fin (L v).length → Bool := fun k =>
      col ⟨v, ⟨(L v).get k, (hL_mem v _).mp (List.get_mem _ _)⟩⟩
    have hsel0 : sel ⟨0, hL_pos v⟩ = true := hf_top i
    have hsel_pairs : ∀ t : ℕ, (h2 : 2 * t + 2 < (L v).length) →
        sel ⟨2 * t + 1, by omega⟩ = true ∨ sel ⟨2 * t + 2, h2⟩ = true := by
      intro t h2
      let d₁ : H := ⟨v, ⟨(L v).get ⟨2 * t + 1, by omega⟩, (hL_mem v _).mp (List.get_mem _ _)⟩⟩
      let d₂ : H := ⟨v, ⟨(L v).get ⟨2 * t + 2, h2⟩, (hL_mem v _).mp (List.get_mem _ _)⟩⟩
      have hp1 : pos d₁ = 2 * t + 1 := hget_pos v ⟨2 * t + 1, by omega⟩
      have hp2 : pos d₂ = 2 * t + 2 := hget_pos v ⟨2 * t + 2, h2⟩
      have hβ1 : β d₁ = d₂ := by
        have hlt1 : pos d₁ + 1 < (L d₁.1).length := by change pos d₁ + 1 < (L v).length; omega
        rw [hβ_odd_lt d₁ (by omega) hlt1]
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        change (L v).get ⟨pos d₁ + 1, hlt1⟩ = (L v).get ⟨2 * t + 2, h2⟩
        congr 1; exact Fin.ext (by dsimp; omega)
      have hne12 : d₂ ≠ d₁ := by
        intro h; have := congrArg pos h; omega
      have hflip := hcolβ d₁ (by rw [hβ1]; exact hne12)
      rw [hβ1] at hflip
      change col d₁ = true ∨ col d₂ = true
      cases hc : col d₁
      · right; simpa [hc] using hflip
      · left; rfl
    have hhalf := sorted_pair_weight_ge_half u (L v) (hL_sort v) sel (hL_pos v) hsel0 hsel_pairs
    have htot : (∑ k : Fin (L v).length, u ((L v).get k)) = ∑ j ∈ D i (f i), u j := by
      refine Finset.sum_bij (fun k _ => (L v).get k) ?_ ?_ ?_ ?_
      · intro k _
        exact (hL_mem v _).mp (List.get_mem _ _)
      · intro k₁ _ k₂ _ heq
        exact (List.Nodup.get_inj_iff (hL_nodup v)).mp heq
      · intro j hj
        let d : H := ⟨v, ⟨j, hj⟩⟩
        exact ⟨⟨pos d, hpos_lt d⟩, Finset.mem_univ _, hpos_get d⟩
      · intro _ _; rfl
    have hsel_eq : (∑ k ∈ Finset.univ.filter (fun k : Fin (L v).length => sel k = true),
        u ((L v).get k)) = ∑ j ∈ A i, u j := by
      refine Finset.sum_bij (fun k _ => (L v).get k) ?_ ?_ ?_ ?_
      · intro k hk
        have hmem : (L v).get k ∈ D i (f i) := (hL_mem v _).mp (List.get_mem _ _)
        have htr : sel k = true := (Finset.mem_filter.mp hk).2
        dsimp only [sel, v] at htr
        exact Finset.mem_filter.mpr ⟨hmem, by rw [dif_pos hmem]; exact htr⟩
      · intro k₁ _ k₂ _ heq
        exact Fin.ext ((List.Nodup.get_inj_iff (hL_nodup v)).mp heq |> congrArg Fin.val)
      · intro j hj
        have hmem : j ∈ D i (f i) := (Finset.mem_filter.mp hj).1
        have htr : col ⟨v, ⟨j, hmem⟩⟩ = true := by
          have := (Finset.mem_filter.mp hj).2; simpa [dif_pos hmem] using this
        let d : H := ⟨v, ⟨j, hmem⟩⟩
        refine ⟨⟨pos d, hpos_lt d⟩, ?_, hpos_get d⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [sel]
        convert htr using 2
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (hpos_get d)))
      · intro _ _; rfl
    have hD_bd := hD i (f i)
    omega

end TwoTable

section DyadicTransfer

/-- A `2^K`-table fails iff there exist `m, n, h > 0`, weights `1 ≤ u j ≤ h`, bundles of sum
`≥ 2h + 1`, gift loads `≤ 2^K`, and every gift coloring `f : Fin n → Fin m` leaves some player
with `≤ h` in every bundle. -/
private def HasFailedTable (K : ℕ) : Prop :=
  ∃ (m n h : ℕ) (u : Fin n → ℕ) (D : Fin m → Fin (2 ^ K) → Finset (Fin n)),
    0 < m ∧ 0 < h ∧ (∀ j, 1 ≤ u j ∧ u j ≤ h) ∧
    (∀ i b, 2 * h + 1 ≤ ∑ j ∈ D i b, u j) ∧
    (∀ j, (∑ i, #{b | j ∈ D i b}) ≤ 2 ^ K) ∧
    (∀ f : Fin n → Fin m, ∃ i, ∀ b,
      (∑ j ∈ (D i b).filter (fun j => f j = i), u j) ≤ h)

/-- If `¬ HasFailedTable K`, then every `2^K`-table over arbitrary `Fintype`s `P, Q` succeeds. -/
private lemma solvable_of_not_hasFailedTable {K : ℕ} (hno : ¬ HasFailedTable K) :
    ∀ (P Q : Type) [Fintype P] [Fintype Q] [DecidableEq Q]
      (N : ℕ) (u : Q → ℕ) (D : P → Fin (2 ^ K) → Finset Q),
      0 < N → (∀ j, 1 ≤ u j ∧ u j ≤ N) →
      (∀ i b, 2 * N + 1 ≤ ∑ j ∈ D i b, u j) →
      (∀ j, ∑ i, #{b | j ∈ D i b} ≤ 2 ^ K) →
      ∃ (f : P → Fin (2 ^ K)) (A : P → Finset Q), (∀ i, A i ⊆ D i (f i)) ∧
        (∀ i l, i ≠ l → Disjoint (A i) (A l)) ∧ ∀ i, N + 1 ≤ ∑ j ∈ A i, u j := by
  classical
  intro P Q _ _ _ N u D hN hu hD hload
  by_cases hP : IsEmpty P
  · exact ⟨isEmptyElim, isEmptyElim, fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  · rw [not_isEmpty_iff] at hP
    let m := Fintype.card P
    let n := Fintype.card Q
    have hm : 0 < m := Fintype.card_pos
    let eP : P ≃ Fin m := Fintype.equivFin P
    let eQ : Q ≃ Fin n := Fintype.equivFin Q
    let u' : Fin n → ℕ := fun j => u (eQ.symm j)
    let D' : Fin m → Fin (2 ^ K) → Finset (Fin n) := fun i b => (D (eP.symm i) b).map eQ.toEmbedding
    have hu' : ∀ j, 1 ≤ u' j ∧ u' j ≤ N := fun j => hu (eQ.symm j)
    have hD' : ∀ i b, 2 * N + 1 ≤ ∑ j ∈ D' i b, u' j := by
      intro i b
      dsimp only [D', u']
      rw [Finset.sum_map]
      simpa using hD (eP.symm i) b
    have hload' : ∀ j, (∑ i, #{b | j ∈ D' i b}) ≤ 2 ^ K := by
      intro j
      have h1 : (∑ i : Fin m, #{b : Fin (2 ^ K) | j ∈ D' i b}) =
          ∑ i : P, #{b : Fin (2 ^ K) | eQ.symm j ∈ D i b} := by
        refine Fintype.sum_equiv eP.symm _ _ fun i => ?_
        congr 1; ext b
        simp [D']
      rw [h1]
      exact hload (eQ.symm j)
    have hwin : ¬ ∀ f : Fin n → Fin m, ∃ i, ∀ b,
        (∑ j ∈ (D' i b).filter (fun j => f j = i), u' j) ≤ N :=
      fun hfail => hno ⟨m, n, N, u', D', hm, hN, hu', hD', hload', hfail⟩
    push Not at hwin
    obtain ⟨g, hg⟩ := hwin
    choose f' hf' using hg
    let f : P → Fin (2 ^ K) := fun i => f' (eP i)
    let A : P → Finset Q := fun i => (D i (f i)).filter (fun j => g (eQ j) = eP i)
    refine ⟨f, A, fun i => Finset.filter_subset _ _, ?_, ?_⟩
    · intro i l hil
      rw [Finset.disjoint_left]
      intro j hji hjl
      have h1 := (Finset.mem_filter.mp hji).2
      have h2 := (Finset.mem_filter.mp hjl).2
      exact hil (eP.injective (h1.symm.trans h2))
    · intro i
      have h1 := hf' (eP i)
      have hsum : (∑ j ∈ (D' (eP i) (f' (eP i))).filter (fun j => g j = eP i), u' j) =
          ∑ j ∈ A i, u j := by
        dsimp only [D', u', A, f]
        rw [Finset.filter_map, Finset.sum_map]
        simp
      omega

/-- `HasFailedTable 1` is impossible by `two_table_solvable`. -/
private lemma not_hasFailedTable_one : ¬ HasFailedTable 1 := by
  rintro ⟨m, n, h, u, D, _, hh, hu, hD, hload, hfail⟩
  obtain ⟨f, A, hsub, hdisj, hval⟩ := two_table_solvable h u D hh hu hD hload
  classical
  -- Construct a gift coloring `g : Fin n → Fin m` mapping every `j ∈ A i` to `i`
  have hm_ne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let i₀ : Fin m := Classical.arbitrary (Fin m)
  let g : Fin n → Fin m := fun j =>
    if h : ∃ i : Fin m, j ∈ A i then Classical.choose h else i₀
  obtain ⟨i, hi⟩ := hfail g
  have hAi_sub : A i ⊆ (D i (f i)).filter (fun j => g j = i) := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨hsub i hj, ?_⟩
    have hex : ∃ l, j ∈ A l := ⟨i, hj⟩
    simp only [g, dif_pos hex]
    have hch := Classical.choose_spec hex
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj _ i hne) hch hj
  have hle : ∑ j ∈ A i, u j ≤ ∑ j ∈ (D i (f i)).filter (fun j => g j = i), u j :=
    Finset.sum_le_sum_of_subset hAi_sub
  have h1 := hi (f i)
  have h2 := hval i
  omega

/-- From a failed real light table `(I, B, J, T, v, w, C)`, construct a failed `2^K`-table for
some `K ≥ 2` by integer ceiling discretization of `v` and two disjoint copies sharing three
dummy gifts of weight `h`. -/
private lemma exists_failed_dyadic_table
    {I B J : Type} [Fintype I] [Fintype B] [Fintype J] [DecidableEq J]
    (T : ℝ) (v : J → ℝ) (w : I → B → ℝ) (C : I → B → Finset J)
    (hT : 0 < T) (hv : ∀ j, 0 ≤ v j ∧ v j < T / 2)
    (hw_nn : ∀ i b, 0 ≤ w i b)
    (hw_sum : ∀ i, ∑ b, w i b = 1)
    (hw_load : ∀ j, ∑ i, ∑ b with j ∈ C i b, w i b ≤ 1)
    (hw_pos : ∀ i b, 0 < w i b → T ≤ ∑ j ∈ C i b, v j)
    (_hw_zero : ∀ i b, w i b = 0 → C i b = ∅)
    (hfail : ¬ ∃ (f : I → B) (A : I → Finset J), (∀ i, A i ⊆ C i (f i)) ∧
      (∀ i l, i ≠ l → Disjoint (A i) (A l)) ∧ ∀ i, T / 2 ≤ ∑ j ∈ A i, v j) :
    ∃ K : ℕ, 2 ≤ K ∧ HasFailedTable K := by
  classical
  -- Step 1: `I` is nonempty (otherwise the empty allocation succeeds)
  have hI_ne : Nonempty I := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hfail ⟨isEmptyElim, isEmptyElim, fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  -- Restrict gifts to `Jpos := {j : J // 0 < v j}`
  let Jpos := {j : J // 0 < v j}
  let m := Fintype.card I
  let n := Fintype.card Jpos
  have hm : 0 < m := Fintype.card_pos
  -- Step 2: Uniform positive slack `η > 0` across all `j : J` and all valid allocations `(f, A)`
  let ValidAlloc : Finset ((I → B) × (I → Finset J)) :=
    Finset.univ.filter fun p =>
      (∀ i, p.2 i ⊆ C i (p.1 i)) ∧ (∀ i l, i ≠ l → Disjoint (p.2 i) (p.2 l))
  have hslack_alloc : ∀ p ∈ ValidAlloc, ∃ i : I, ∑ j ∈ p.2 i, v j < T / 2 := by
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    by_contra hall
    push Not at hall
    exact hfail ⟨p.1, p.2, h.1, h.2, hall⟩
  -- Define a finite set of strictly positive gaps: `{T / 2 - v j} ∪ {T / 2 - min_i ∑_{A i} v j}`
  let gapsJ : Finset ℝ := Finset.univ.image (fun j : J => T / 2 - v j)
  let gapsA : Finset ℝ := ValidAlloc.attach.image fun p =>
    T / 2 - ∑ j ∈ p.1.2 (Classical.choose (hslack_alloc p.1 p.2)), v j
  let allGaps : Finset ℝ := insert 1 (gapsJ ∪ gapsA)
  have hallGaps_pos : ∀ x ∈ allGaps, 0 < x := by
    intro x hx
    simp only [allGaps, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | hJ | hA
    · norm_num
    · rcases Finset.mem_image.mp hJ with ⟨j, _, rfl⟩
      linarith [(hv j).2]
    · rcases Finset.mem_image.mp hA with ⟨p, _, rfl⟩
      linarith [Classical.choose_spec (hslack_alloc p.1 p.2)]
  let η : ℝ := allGaps.min' (Finset.insert_nonempty _ _)
  have hηpos : 0 < η := hallGaps_pos η (Finset.min'_mem _ _)
  have hη_v : ∀ j : J, v j ≤ T / 2 - η := by
    intro j
    have hle : η ≤ T / 2 - v j := Finset.min'_le allGaps _ (by
      simp only [allGaps, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))
    linarith
  have hη_alloc : ∀ (f : I → B) (A : I → Finset J),
      (∀ i, A i ⊆ C i (f i)) → (∀ i l, i ≠ l → Disjoint (A i) (A l)) →
      ∃ i : I, ∑ j ∈ A i, v j ≤ T / 2 - η := by
    intro f A hsub hdisj
    have hmem : (f, A) ∈ ValidAlloc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub, hdisj⟩
    refine ⟨Classical.choose (hslack_alloc (f, A) hmem), ?_⟩
    have hle : η ≤ T / 2 - ∑ j ∈ A (Classical.choose (hslack_alloc (f, A) hmem)), v j :=
      Finset.min'_le allGaps _ (by
        simp only [allGaps, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨⟨(f, A), hmem⟩, Finset.mem_attach _ _, rfl⟩)))
    linarith
  -- Step 3: Choose huge `h : ℕ` so `(2 * h + 1) * η > (n + 2) * T`
  obtain ⟨h0, hh0⟩ := exists_nat_gt (((n : ℝ) + 2) * T / η)
  let h : ℕ := h0 + 1
  have hhpos : 0 < h := Nat.succ_pos h0
  have hh_big : ((n : ℝ) + 2) * T < ((2 * h + 1 : ℕ) : ℝ) * η := by
    have h1 : ((n : ℝ) + 2) * T / η < (2 * h + 1 : ℕ) := by
      have h2 : (h0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) := by
        push_cast [h]; linarith
      exact hh0.trans h2
    exact (div_lt_iff₀ hηpos).mp h1
  -- Discretize `v` on `Jpos` via `u_pos j := ⌈((2*h + 1) * v j) / T⌉₊`
  let u_pos : Jpos → ℕ := fun j => Nat.ceil (((2 * h + 1 : ℕ) : ℝ) * v j.1 / T)
  have hu_pos_ge1 : ∀ j : Jpos, 1 ≤ u_pos j := by
    intro j
    have hpos : 0 < ((2 * h + 1 : ℕ) : ℝ) * v j.1 / T := div_pos (mul_pos (by positivity) j.2) hT
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr hpos)
  have hu_pos_le : ∀ j : Jpos, u_pos j ≤ h := by
    intro j
    rw [Nat.ceil_le]
    have h1 := hη_v j.1
    have h2 : ((2 * h + 1 : ℕ) : ℝ) * v j.1 ≤ ((2 * h + 1 : ℕ) : ℝ) * (T / 2 - η) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [div_le_iff₀ hT]
    have h3 : (1 : ℝ) * T < ((2 * h + 1 : ℕ) : ℝ) * η := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      have := mul_le_mul_of_nonneg_right this hT.le
      linarith
    push_cast at h2 h3 ⊢
    linarith
  -- Filtered bundles on `Jpos`: `Cpos i b := (C i b).subtype (fun j => 0 < v j)`
  let Cpos (i : I) (b : B) : Finset Jpos := (C i b).subtype (fun j => 0 < v j)
  have hCpos_sum_v : ∀ i b, ∑ j ∈ Cpos i b, v j.1 = ∑ j ∈ C i b, v j := by
    intro i b
    have h1 : ∑ j ∈ Cpos i b, v j.1 = ∑ j ∈ (C i b).filter (fun j => 0 < v j), v j := by
      refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hj, j.2⟩
      · intro j₁ _ j₂ _ heq; exact Subtype.ext heq
      · intro j hj
        have hm := Finset.mem_filter.mp hj
        exact ⟨⟨j, hm.2⟩, Finset.mem_subtype.mpr hm.1, rfl⟩
      · intro _ _; rfl
    rw [h1]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro j hj hnot
    have hnn := (hv j).1
    have hle : ¬ (0 < v j) := fun hpos => hnot (Finset.mem_filter.mpr ⟨hj, hpos⟩)
    linarith
  have hCpos_sum_u : ∀ i b, 0 < w i b → 2 * h + 1 ≤ ∑ j ∈ Cpos i b, u_pos j := by
    intro i b hwb
    have hreal : ((2 * h + 1 : ℕ) : ℝ) ≤ ((∑ j ∈ Cpos i b, u_pos j : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      calc ((2 * h + 1 : ℕ) : ℝ)
          = ((2 * h + 1 : ℕ) : ℝ) * T / T := by rw [mul_div_cancel_right₀ _ hT.ne']
        _ ≤ ((2 * h + 1 : ℕ) : ℝ) * (∑ j ∈ C i b, v j) / T := by
            gcongr; exact hw_pos i b hwb
        _ = ((2 * h + 1 : ℕ) : ℝ) * (∑ j ∈ Cpos i b, v j.1) / T := by rw [hCpos_sum_v]
        _ = ∑ j ∈ Cpos i b, (((2 * h + 1 : ℕ) : ℝ) * v j.1 / T) := by
            rw [Finset.mul_sum, Finset.sum_div]
        _ ≤ ∑ j ∈ Cpos i b, (u_pos j : ℝ) :=
            Finset.sum_le_sum fun j _ => Nat.le_ceil _
    exact_mod_cast hreal
  -- No valid disjoint allocation on `Cpos` gives `≥ h + 1` to every `i : I`!
  have hCpos_fail : ∀ (f : I → B) (A : I → Finset Jpos),
      (∀ i, A i ⊆ Cpos i (f i)) → (∀ i l, i ≠ l → Disjoint (A i) (A l)) →
      ∃ i : I, ∑ j ∈ A i, u_pos j ≤ h := by
    intro f A hsub hdisj
    let A' : I → Finset J := fun i => (A i).map ⟨Subtype.val, Subtype.val_injective⟩
    have hsub' : ∀ i, A' i ⊆ C i (f i) := by
      intro i j hj
      rcases Finset.mem_map.mp hj with ⟨x, hx, rfl⟩
      exact (Finset.mem_subtype.mp (hsub i hx))
    have hdisj' : ∀ i l, i ≠ l → Disjoint (A' i) (A' l) := by
      intro i l hil
      rw [Finset.disjoint_left]
      intro j h1 h2
      rcases Finset.mem_map.mp h1 with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨x₂, hx₂, heq⟩
      have : x₁ = x₂ := Subtype.ext heq.symm
      exact Finset.disjoint_left.mp (hdisj i l hil) hx₁ (this ▸ hx₂)
    obtain ⟨i, hi⟩ := hη_alloc f A' hsub' hdisj'
    refine ⟨i, ?_⟩
    have hcard_le : ((A i).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_univ (A i)
    have hlt : ((∑ j ∈ A i, u_pos j : ℕ) : ℝ) < (h : ℝ) + 1 := by
      rw [Nat.cast_sum]
      have hceil_lt : ∀ j : Jpos, (u_pos j : ℝ) < ((2 * h + 1 : ℕ) : ℝ) * v j.1 / T + 1 := by
        intro j
        exact Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by positivity) (hv j.1).1) hT.le)
      have hsum_v : ∑ j ∈ A i, v j.1 = ∑ j ∈ A' i, v j := by
        dsimp only [A']; rw [Finset.sum_map]; rfl
      calc ∑ j ∈ A i, (u_pos j : ℝ)
          ≤ ∑ j ∈ A i, (((2 * h + 1 : ℕ) : ℝ) * v j.1 / T + 1) :=
            Finset.sum_le_sum fun j _ => (hceil_lt j).le
        _ = ((2 * h + 1 : ℕ) : ℝ) * (∑ j ∈ A i, v j.1) / T + ((A i).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
              ← Finset.sum_div, ← Finset.mul_sum]
        _ ≤ ((2 * h + 1 : ℕ) : ℝ) * (T / 2 - η) / T + (n : ℝ) := by
            rw [hsum_v]
            have h1 : ((2 * h + 1 : ℕ) : ℝ) * (∑ j ∈ A' i, v j) / T ≤
                ((2 * h + 1 : ℕ) : ℝ) * (T / 2 - η) / T := by gcongr
            linarith
        _ < (h : ℝ) + 1 := by
            have hdiv : ((2 * h + 1 : ℕ) : ℝ) * (T / 2 - η) / T < (h : ℝ) + 1 - (n : ℝ) := by
              rw [div_lt_iff₀ hT]
              have hbig := hh_big
              push_cast at hbig ⊢
              linarith
            linarith
    have hnat : ∑ j ∈ A i, u_pos j < h + 1 := by exact_mod_cast hlt
    omega
  -- Step 4: Choose `K ≥ 2` with `2 * m * Fintype.card B ≤ 2 ^ K`
  let K : ℕ := max 2 (2 * m * Fintype.card B)
  have hK2 : 2 ≤ K := le_max_left _ _
  have h2K_big : 2 * m * Fintype.card B ≤ 2 ^ K :=
    (le_max_right _ _).trans (Nat.lt_two_pow_self.le)
  -- Floor multiplicities `c i b := ⌊(2 ^ K : ℝ) * w i b⌋₊`
  let c (i : I) (b : B) : ℕ := Nat.floor ((2 ^ K : ℝ) * w i b)
  have hc_pos_w : ∀ i b, 0 < c i b → 0 < w i b := by
    intro i b hc
    by_contra hle
    push Not at hle
    have hw0 : w i b = 0 := le_antisymm hle (hw_nn i b)
    simp [c, hw0] at hc
  have hc_sum_le : ∀ i : I, ∑ b : B, c i b ≤ 2 ^ K := by
    intro i
    have hreal : ((∑ b : B, c i b : ℕ) : ℝ) ≤ (2 ^ K : ℝ) := by
      rw [Nat.cast_sum]
      calc ∑ b : B, (c i b : ℝ) ≤ ∑ b : B, (2 ^ K : ℝ) * w i b :=
            Finset.sum_le_sum fun b _ => Nat.floor_le (mul_nonneg (by positivity) (hw_nn i b))
        _ = (2 ^ K : ℝ) * ∑ b : B, w i b := (Finset.mul_sum _ _ _).symm
        _ = (2 ^ K : ℝ) := by rw [hw_sum i, mul_one]
    exact_mod_cast hreal
  have hc_rem_le : ∀ i : I, 2 ^ K - ∑ b : B, c i b ≤ Fintype.card B := by
    intro i
    have hreal : (2 ^ K : ℝ) - ((∑ b : B, c i b : ℕ) : ℝ) ≤ (Fintype.card B : ℝ) := by
      rw [Nat.cast_sum]
      have h1 : (2 ^ K : ℝ) = ∑ b : B, (2 ^ K : ℝ) * w i b := by
        rw [← Finset.mul_sum, hw_sum i, mul_one]
      have h2 : ∑ b : B, (2 ^ K : ℝ) * w i b ≤ ∑ b : B, ((c i b : ℝ) + 1) :=
        Finset.sum_le_sum fun b _ => (Nat.lt_floor_add_one _).le
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
      linarith
    have hle := hc_sum_le i
    have hcast : ((2 ^ K - ∑ b : B, c i b : ℕ) : ℝ) ≤ (Fintype.card B : ℝ) := by
      rw [Nat.cast_sub hle]; exact_mod_cast hreal
    exact_mod_cast hcast
  have hc_load : ∀ j : Jpos, ∑ i : I, ∑ b with j ∈ Cpos i b, c i b ≤ 2 ^ K := by
    intro j
    have hreal : ((∑ i : I, ∑ b with j ∈ Cpos i b, c i b : ℕ) : ℝ) ≤ (2 ^ K : ℝ) := by
      rw [Nat.cast_sum]
      calc ∑ i : I, ((∑ b with j ∈ Cpos i b, c i b : ℕ) : ℝ)
          = ∑ i : I, ∑ b with j ∈ Cpos i b, (c i b : ℝ) := by simp [Nat.cast_sum]
        _ ≤ ∑ i : I, ∑ b with j ∈ Cpos i b, (2 ^ K : ℝ) * w i b :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ =>
              Nat.floor_le (mul_nonneg (by positivity) (hw_nn i b))
        _ = (2 ^ K : ℝ) * ∑ i : I, ∑ b with j ∈ Cpos i b, w i b := by
            simp_rw [← Finset.mul_sum]
        _ = (2 ^ K : ℝ) * ∑ i : I, ∑ b with j.1 ∈ C i b, w i b := by
            apply congrArg ((2 ^ K : ℝ) * ·)
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Finset.sum_filter]
            refine Finset.sum_congr rfl fun b _ => ?_
            exact if_congr Finset.mem_subtype rfl rfl
        _ ≤ (2 ^ K : ℝ) * 1 := mul_le_mul_of_nonneg_left (hw_load j.1) (by positivity)
        _ = (2 ^ K : ℝ) := mul_one _
    exact_mod_cast hreal
  -- Step 5: Build the `2`-copy + `3`-dummy-gift `2^K`-table on `Fin (2 * m)` and `Fin (2 * n + 3)`!
  -- First build it over `P2 := Fin 2 × I` and `Q2 := (Fin 2 × Jpos) ⊕ Fin 3`, then transport via `Fintype.equivFin`!
  let P2 := Fin 2 × I
  let Q2 := (Fin 2 × Jpos) ⊕ Fin 3
  let u2 : Q2 → ℕ := Sum.elim (fun x => u_pos x.2) (fun _ => h)
  -- For each `i : I`, assign each slot `s : Fin (2 ^ K)` to `Option B` with `#{s | slot i s = some b} = c i b`
  have hslot_ex : ∀ i : I, ∃ slot : Fin (2 ^ K) → Option B,
      (∀ b : B, #{s : Fin (2 ^ K) | slot s = some b} = c i b) ∧
      #{s : Fin (2 ^ K) | slot s = none} = 2 ^ K - ∑ b : B, c i b := by
    intro i
    let L : List (Option B) :=
      ((Finset.univ : Finset B).toList.flatMap fun b => List.replicate (c i b) (some b)) ++
        List.replicate (2 ^ K - ∑ b : B, c i b) none
    have hmap_sum : ∀ g : B → ℕ, ((Finset.univ : Finset B).toList.map g).sum = ∑ b : B, g b := by
      intro g
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    have hcount_fin : ∀ (M : List (Option B)) (x : Option B),
        #{k : Fin M.length | M.get k = x} = M.count x := by
      intro M x
      induction M with
      | nil => simp
      | cons a tl ih =>
        rw [Finset.card_filter]
        dsimp only [List.length_cons]
        rw [Fin.sum_univ_succ, List.count_cons]
        have htl : (∑ i : Fin tl.length, if (a :: tl).get i.succ = x then 1 else 0) =
            #{k : Fin tl.length | tl.get k = x} := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun i _ => rfl
        rw [htl, ih]
        change (if a = x then 1 else 0) + List.count x tl =
          List.count x tl + if (a == x) then 1 else 0
        by_cases hax : a = x <;> simp [hax, add_comm]
    have hL_len : L.length = 2 ^ K := by
      simp only [L, List.length_append, List.length_flatMap, List.length_replicate]
      rw [hmap_sum (fun b => c i b), Nat.add_sub_of_le (hc_sum_le i)]
    let slot : Fin (2 ^ K) → Option B := fun s => L.get ⟨s.val, hL_len.symm ▸ s.isLt⟩
    have hcnt_slot : ∀ x : Option B, #{s : Fin (2 ^ K) | slot s = x} = L.count x := by
      intro x
      rw [← hcount_fin L x]
      refine Finset.card_bij (fun s _ => ⟨s.val, hL_len.symm ▸ s.isLt⟩) ?_ ?_ ?_
      · intro s hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩
      · intro s₁ _ s₂ _ heq
        exact Fin.ext (congrArg (Fin.val : Fin L.length → ℕ) heq)
      · intro k hk
        refine ⟨⟨k.val, hL_len ▸ k.isLt⟩, ?_, Fin.ext rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
    refine ⟨slot, ?_, ?_⟩
    · intro b
      rw [hcnt_slot (some b)]
      have hnone : (List.replicate (2 ^ K - ∑ b : B, c i b) (none : Option B)).count (some b) = 0 := by
        simp [List.count_replicate]
      rw [show L.count (some b) = ((Finset.univ : Finset B).toList.flatMap fun b' =>
          List.replicate (c i b') (some b')).count (some b) +
          (List.replicate (2 ^ K - ∑ b : B, c i b) (none : Option B)).count (some b) from
          List.count_append, hnone, add_zero, List.count_flatMap]
      dsimp only [Function.comp_def]
      rw [hmap_sum]
      have h1 : (∑ b' : B, (List.replicate (c i b') (some b')).count (some b)) =
          ∑ b' : B, if b' = b then c i b' else 0 := by
        refine Finset.sum_congr rfl fun b' _ => ?_
        by_cases hbb : b' = b <;> simp [hbb, List.count_replicate]
      rw [h1, Finset.sum_ite_eq']
      simp
    · rw [hcnt_slot none]
      simp only [L, List.count_append, List.count_replicate, beq_self_eq_true, ite_true,
        List.count_flatMap]
      dsimp only [Function.comp_def]
      have h0 : ((Finset.univ : Finset B).toList.map fun b' =>
          (List.replicate (c i b') (some b')).count none).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨b', _, rfl⟩
        simp [List.count_replicate]
      rw [h0, zero_add]
  choose slot hslot_some hslot_none using hslot_ex
  let dummySet : Finset Q2 := Finset.univ.image Sum.inr
  let copyBundle (γ : Fin 2) (i : I) (b : B) : Finset Q2 :=
    (Cpos i b).image (fun j => Sum.inl (γ, j))
  let D2 : P2 → Fin (2 ^ K) → Finset Q2 := fun ⟨γ, i⟩ s =>
    match slot i s with
    | some b => copyBundle γ i b
    | none => dummySet
  have hu2 : ∀ q : Q2, 1 ≤ u2 q ∧ u2 q ≤ h := by
    rintro (⟨_, j⟩ | t)
    · exact ⟨hu_pos_ge1 j, hu_pos_le j⟩
    · exact ⟨hhpos, le_rfl⟩
  have hD2_sum : ∀ p : P2, ∀ s : Fin (2 ^ K), 2 * h + 1 ≤ ∑ q ∈ D2 p s, u2 q := by
    rintro ⟨γ, i⟩ s
    dsimp only [D2]
    cases hs : slot i s with
    | some b =>
      have hcpos : 0 < c i b := by
        rw [← hslot_some i b]
        exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
      dsimp only [copyBundle]
      rw [Finset.sum_image (fun _ _ _ _ heq => by
        cases heq; rfl)]
      exact hCpos_sum_u i b (hc_pos_w i b hcpos)
    | none =>
      dsimp only [dummySet]
      rw [Finset.sum_image (fun _ _ _ _ heq => Sum.inr.inj heq)]
      simp only [u2, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
  have hD2_load : ∀ q : Q2, ∑ p : P2, #{s : Fin (2 ^ K) | q ∈ D2 p s} ≤ 2 ^ K := by
    rintro (⟨γ₀, j₀⟩ | t₀)
    · -- Original gift `(γ₀, j₀)` appears ONLY in copy `γ₀` when `slot i s = some b` with `j₀ ∈ Cpos i b`!
      rw [Fintype.sum_prod_type]
      have hother : ∀ γ : Fin 2, γ ≠ γ₀ →
          ∑ i : I, #{s : Fin (2 ^ K) | Sum.inl (γ₀, j₀) ∈ D2 (γ, i) s} = 0 := by
        intro γ hne
        apply Finset.sum_eq_zero
        intro i _
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s _
        dsimp only [D2]
        cases slot i s with
        | some b =>
          simp only [copyBundle, Finset.mem_image, not_exists, not_and]
          intro j _ heq
          cases heq
          exact hne rfl
        | none =>
          simp [dummySet]
      rw [Finset.sum_eq_single γ₀ (fun γ _ hne => hother γ hne) (by simp)]
      have hcopy : ∀ i : I, #{s : Fin (2 ^ K) | Sum.inl (γ₀, j₀) ∈ D2 (γ₀, i) s} =
          ∑ b with j₀ ∈ Cpos i b, c i b := by
        intro i
        have hfilt : Finset.univ.filter (fun s : Fin (2 ^ K) => Sum.inl (γ₀, j₀) ∈ D2 (γ₀, i) s) =
            (Finset.univ.filter (fun b : B => j₀ ∈ Cpos i b)).biUnion
              (fun b => Finset.univ.filter (fun s : Fin (2 ^ K) => slot i s = some b)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, D2]
          cases hs : slot i s with
          | some b =>
            simp only [copyBundle, Finset.mem_image, Sum.inl.injEq, Prod.mk.injEq, true_and,
              exists_eq_right, Option.some.injEq, exists_eq_right']
          | none =>
            simp [dummySet]
        rw [hfilt, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun b _ => hslot_some i b
        · intro b₁ _ b₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro s h1 h2
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          exact hne (Option.some.inj (e1.symm.trans e2))
      simp_rw [hcopy]
      exact hc_load j₀
    · -- Dummy gift `t₀` appears ONLY when `slot i s = none`, so total load `≤ 2 * m * |B| ≤ 2^K`!
      rw [Fintype.sum_prod_type]
      have hterm : ∀ γ : Fin 2, ∀ i : I,
          #{s : Fin (2 ^ K) | Sum.inr t₀ ∈ D2 (γ, i) s} = 2 ^ K - ∑ b : B, c i b := by
        intro γ i
        rw [← hslot_none i]
        congr 1; ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, D2]
        cases slot i s with
        | some b => simp [copyBundle]
        | none => simp [dummySet]
      calc ∑ γ : Fin 2, ∑ i : I, #{s : Fin (2 ^ K) | Sum.inr t₀ ∈ D2 (γ, i) s}
          = ∑ _γ : Fin 2, ∑ i : I, (2 ^ K - ∑ b : B, c i b) := by simp_rw [hterm]
        _ ≤ ∑ _γ : Fin 2, ∑ _i : I, Fintype.card B :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun i _ => hc_rem_le i
        _ = 2 * m * Fintype.card B := by simp [m, mul_assoc]
        _ ≤ 2 ^ K := h2K_big
  have hD2_fail : ∀ f : Q2 → P2, ∃ p : P2, ∀ s : Fin (2 ^ K),
      (∑ q ∈ (D2 p s).filter (fun q => f q = p), u2 q) ≤ h := by
    intro f
    by_contra hwin
    push Not at hwin
    -- Pigeonhole on the 3 dummy gifts: at most ONE player gets ≥ 2 dummy gifts!
    -- Therefore one of the two copies `γ ∈ {0, 1}` has NO player receiving ≥ 2 dummy gifts!
    have hcopy_free : ∃ γ : Fin 2, ∀ i : I,
        (dummySet.filter (fun q => f q = (γ, i))).card ≤ 1 := by
      by_contra hboth
      push Not at hboth
      obtain ⟨i₀, hi₀⟩ := hboth 0
      obtain ⟨i₁, hi₁⟩ := hboth 1
      have hdisj : Disjoint (dummySet.filter (fun q => f q = (0, i₀)))
          (dummySet.filter (fun q => f q = (1, i₁))) := by
        rw [Finset.disjoint_left]
        intro q h0 h1
        have e0 := (Finset.mem_filter.mp h0).2
        have e1 := (Finset.mem_filter.mp h1).2
        have : (0 : Fin 2) = 1 := congrArg Prod.fst (e0.symm.trans e1)
        exact absurd this (by decide)
      have hsub : dummySet.filter (fun q => f q = (0, i₀)) ∪
          dummySet.filter (fun q => f q = (1, i₁)) ⊆ dummySet :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hc
      have hcard3 : dummySet.card = 3 := by
        dsimp only [dummySet]
        rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨γ, hγ⟩ := hcopy_free
    -- Every player `(γ, i)` in copy `γ` must win via a `some b` slot!
    have hcopy_win : ∀ i : I, ∃ b : B,
        h + 1 ≤ ∑ j ∈ (Cpos i b).filter (fun j => f (Sum.inl (γ, j)) = (γ, i)), u_pos j := by
      intro i
      obtain ⟨s, hs⟩ := hwin (γ, i)
      dsimp only [D2] at hs
      cases hslot : slot i s with
      | none =>
        rw [hslot] at hs
        dsimp only at hs
        have hsum_le : ∑ q ∈ dummySet.filter (fun q => f q = (γ, i)), u2 q ≤ h := by
          calc ∑ q ∈ dummySet.filter (fun q => f q = (γ, i)), u2 q
              = (dummySet.filter (fun q => f q = (γ, i))).card * h := by
                have hconst : ∀ q ∈ dummySet.filter (fun q => f q = (γ, i)), u2 q = h := by
                  intro q hq
                  rcases Finset.mem_image.mp (Finset.mem_filter.mp hq).1 with ⟨t, _, rfl⟩
                  rfl
                rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
            _ ≤ 1 * h := Nat.mul_le_mul_right h (hγ i)
            _ = h := one_mul h
        omega
      | some b =>
        rw [hslot] at hs
        dsimp only at hs
        refine ⟨b, ?_⟩
        have heq : ∑ q ∈ (copyBundle γ i b).filter (fun q => f q = (γ, i)), u2 q =
            ∑ j ∈ (Cpos i b).filter (fun j => f (Sum.inl (γ, j)) = (γ, i)), u_pos j := by
          dsimp only [copyBundle]
          rw [Finset.filter_image, Finset.sum_image (fun _ _ _ _ heq => by cases heq; rfl)]
          rfl
        omega
    choose bfun hbfun using hcopy_win
    let A : I → Finset Jpos := fun i =>
      (Cpos i (bfun i)).filter (fun j => f (Sum.inl (γ, j)) = (γ, i))
    have hdisjA : ∀ i l, i ≠ l → Disjoint (A i) (A l) := by
      intro i l hil
      rw [Finset.disjoint_left]
      intro j h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact hil (congrArg Prod.snd (e1.symm.trans e2))
    obtain ⟨i, hi⟩ := hCpos_fail bfun A (fun i => Finset.filter_subset _ _) hdisjA
    dsimp only [A] at hi
    have := hbfun i
    omega
  -- Transport `(P2, Q2, u2, D2)` to `(Fin (Fintype.card P2), Fin (Fintype.card Q2))`
  let eP2 : P2 ≃ Fin (Fintype.card P2) := Fintype.equivFin P2
  let eQ2 : Q2 ≃ Fin (Fintype.card Q2) := Fintype.equivFin Q2
  refine ⟨K, hK2, Fintype.card P2, Fintype.card Q2, h,
    fun j => u2 (eQ2.symm j),
    fun i s => (D2 (eP2.symm i) s).map eQ2.toEmbedding,
    ?_, hhpos, fun j => hu2 (eQ2.symm j), ?_, ?_, ?_⟩
  · have : Nonempty P2 := ⟨(0, Classical.arbitrary I)⟩
    exact Fintype.card_pos
  · intro i s
    rw [Finset.sum_map]
    simpa using hD2_sum (eP2.symm i) s
  · intro j
    have h1 : (∑ i : Fin (Fintype.card P2),
        #{s : Fin (2 ^ K) | j ∈ (D2 (eP2.symm i) s).map eQ2.toEmbedding}) =
        ∑ p : P2, #{s : Fin (2 ^ K) | eQ2.symm j ∈ D2 p s} := by
      refine Fintype.sum_equiv eP2.symm _ _ fun i => ?_
      congr 1; ext s; simp
    rw [h1]
    exact hD2_load (eQ2.symm j)
  · intro f
    obtain ⟨p, hp⟩ := hD2_fail (fun q => eP2.symm (f (eQ2 q)))
    refine ⟨eP2 p, fun s => ?_⟩
    have hsum : (∑ j ∈ ((D2 (eP2.symm (eP2 p)) s).map eQ2.toEmbedding).filter (fun j => f j = eP2 p),
        u2 (eQ2.symm j)) =
        ∑ q ∈ (D2 p s).filter (fun q => eP2.symm (f (eQ2 q)) = p), u2 q := by
      rw [eP2.symm_apply_apply, Finset.filter_map, Finset.sum_map]
      refine Finset.sum_congr ?_ (fun q _ => by simp)
      ext q
      simp only [Finset.mem_filter, Function.comp_apply, Equiv.coe_toEmbedding]
      exact and_congr_right fun _ => ⟨fun h => by rw [h, eP2.symm_apply_apply], fun h => by rw [← h, eP2.apply_symm_apply]⟩
    rw [hsum]
    exact hp s

end DyadicTransfer

private theorem main_H1 : OMA.R_santa_claus_config_lp_gap_R1_H2_R1_H2_R1.H1 := by
  classical
  intro I B J _ _ _ _ T v w C ⟨hT, hv, hw_nn, hw_sum, hw_load, hw_pos, hw_zero⟩ hfail
  obtain ⟨K, hK2, hKfail⟩ :=
    exists_failed_dyadic_table T v w C hT hv hw_nn hw_sum hw_load hw_pos hw_zero hfail
  have hex : ∃ t : ℕ, HasFailedTable (t + 2) := ⟨K - 2, by rwa [Nat.sub_add_cancel hK2]⟩
  let k : ℕ := Nat.find hex
  have hk_fail : HasFailedTable (k + 2) := Nat.find_spec hex
  have hk_prev : ¬ HasFailedTable (k + 1) := by
    by_cases hk0 : k = 0
    · rw [hk0]; exact not_hasFailedTable_one
    · have hmin := Nat.find_min hex (show k - 1 < k by omega)
      simpa [show k - 1 + 2 = k + 1 by omega] using hmin
  exact ⟨k, solvable_of_not_hasFailedTable hk_prev, hk_fail⟩

end SantaClausH1

theorem OMA.solution : OMA.R_santa_claus_config_lp_gap_R1_H2_R1_H2_R1.H1 := SantaClausH1.main_H1
