import OMAReductions.R_arxiv_2103_04040_R1_H2_R1_H3_R1

namespace Arxiv2103Small

open Subgroup

variable {G : Type} [Group G] [Finite G]

lemma psolv {p : ℕ} [Fact p.Prime] (h : IsPGroup p G) : Group.IsSolvable G := by
  have := h.isNilpotent
  infer_instance

lemma powsolv {p a : ℕ} (hp : p.Prime) (h : Nat.card G ∣ p ^ a) : Group.IsSolvable G := by
  have : Fact p.Prime := ⟨hp⟩
  exact psolv (IsPGroup.of_card_dvd_pow h)

lemma ext_solv (N : Subgroup G) [N.Normal] (h1 : Group.IsSolvable N)
    (h2 : Group.IsSolvable (G ⧸ N)) : Group.IsSolvable G :=
  (Group.isSolvable_iff_subgroup_quotient N).mpr ⟨h1, h2⟩

lemma core_dvd (H : Subgroup G) : Nat.card (G ⧸ H.normalCore) ∣ H.index.factorial := by
  rw [← index_eq_card, normalCore_eq_ker, index_ker, index_eq_card, ← Nat.card_perm]
  exact card_subgroup_dvd_card (MulAction.toPermHom G (G ⧸ H)).range

lemma core_le_dvd (H : Subgroup G) : Nat.card H.normalCore ∣ Nat.card H :=
  card_dvd_of_le H.normalCore_le

lemma syl {p a m : ℕ} [hp : Fact p.Prime] (P : Sylow p G)
    (hG : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) :
    Nat.card (P : Subgroup G) = p ^ a ∧ (P : Subgroup G).index = m := by
  obtain ⟨k, hk⟩ := P.isPGroup'.exists_card_eq
  change Nat.card (P : Subgroup G) = p ^ k at hk
  have hmul := (P : Subgroup G).card_mul_index
  have hni : ¬ p ∣ (P : Subgroup G).index := P.not_dvd_index
  have h1 : p ^ a ∣ Nat.card (P : Subgroup G) :=
    P.pow_dvd_card_of_pow_dvd_card (hG ▸ dvd_mul_right _ _)
  have h2 : p ^ k ∣ p ^ a := by
    have : p ^ k ∣ p ^ a * m := by
      rw [← hG, ← hk]; exact card_subgroup_dvd_card _
    exact ((hp.out.coprime_iff_not_dvd.mpr hm).pow_left k).dvd_of_dvd_mul_right this
  have hc : Nat.card (P : Subgroup G) = p ^ a := Nat.dvd_antisymm (hk ▸ h2) h1
  refine ⟨hc, ?_⟩
  rw [hc, hG] at hmul
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos a) hmul

lemma nsyl {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    Nat.card (Sylow p G) ∣ (P : Subgroup G).index ∧ Nat.card (Sylow p G) % p = 1 % p :=
  ⟨P.card_dvd_index, card_sylow_modEq_one p G⟩

omit [Finite G] in
lemma uniq {p : ℕ} (P : Sylow p G) (h : Nat.card (Sylow p G) = 1) : (P : Subgroup G).Normal := by
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp h).1
  exact P.normal_of_subsingleton

omit [Finite G] in
lemma ord_dvd {H : Subgroup G} {g : G} (hg : g ∈ H) : orderOf g ∣ Nat.card H := by
  have := orderOf_dvd_natCard (⟨g, hg⟩ : H)
  rwa [Subgroup.orderOf_mk] at this

lemma count {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q) (P : Sylow p G)
    (hQ : ∀ Q : Sylow q G, Nat.card (Q : Subgroup G) = q)
    (hc : Nat.card (Sylow q G) * (q - 1) + Nat.card (P : Subgroup G) = Nat.card G) :
    (P : Subgroup G).Normal := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (Sylow q G) := Fintype.ofFinite _
  let S : Sylow q G → Finset G := fun Q =>
    (Finset.univ.filter (fun g : G => g ∈ (Q : Subgroup G))).erase 1
  have hS : ∀ Q, (S Q).card = q - 1 := by
    intro Q
    simp only [S]
    rw [Finset.card_erase_of_mem (by simp)]
    have := hQ Q
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    rw [this]
  have hmem : ∀ Q g, g ∈ S Q ↔ g ≠ 1 ∧ g ∈ (Q : Subgroup G) := by
    intro Q g; simp [S]
  have hdisj : ((Finset.univ : Finset (Sylow q G)) : Set (Sylow q G)).PairwiseDisjoint S := by
    intro Q1 _ Q2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro g h1 h2
    rw [hmem] at h1 h2
    apply hne
    let I : Subgroup G := (Q1 : Subgroup G) ⊓ Q2
    have hI : g ∈ I := ⟨h1.2, h2.2⟩
    have hd : Nat.card I ∣ q := hQ Q1 ▸ card_dvd_of_le (inf_le_left : I ≤ Q1)
    have hIc : Nat.card I = q := by
      rcases (Nat.dvd_prime hq.out).mp hd with h | h
      · rw [card_eq_one] at h; rw [h] at hI; exact absurd (mem_bot.mp hI) h1.1
      · exact h
    have e1 : I = Q1 := eq_of_le_of_card_ge inf_le_left (by rw [hIc, hQ])
    have e2 : I = Q2 := eq_of_le_of_card_ge inf_le_right (by rw [hIc, hQ])
    exact Sylow.ext (e1.symm.trans e2)
  let B := (Finset.univ : Finset (Sylow q G)).biUnion S
  have hB : B.card = Nat.card (Sylow q G) * (q - 1) := by
    simp only [B]
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun Q _ => hS Q), Finset.sum_const,
      smul_eq_mul, Nat.card_eq_fintype_card, Finset.card_univ]
  have key : ∀ R : Sylow p G, ((R : Subgroup G) : Set G) = ((Bᶜ : Finset G) : Set G) := by
    intro R
    have hR : Nat.card (R : Subgroup G) = Nat.card (P : Subgroup G) :=
      Nat.card_congr (R.equiv P).toEquiv
    let T := Finset.univ.filter (fun g : G => g ∈ (R : Subgroup G))
    have hT : T.card = Nat.card (R : Subgroup G) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsub : T ⊆ Bᶜ := by
      intro g hg
      rw [Finset.mem_compl]
      intro hgB
      obtain ⟨Q, _, hgQ⟩ := Finset.mem_biUnion.mp hgB
      rw [hmem] at hgQ
      have hgR : g ∈ (R : Subgroup G) := by simpa [T] using hg
      obtain ⟨k, hk⟩ := R.isPGroup'.exists_card_eq
      change Nat.card (R : Subgroup G) = p ^ k at hk
      have d1 := ord_dvd hgR
      have d2 := ord_dvd hgQ.2
      rw [hk] at d1
      rw [hQ] at d2
      have cop : Nat.Coprime (p ^ k) q := ((Nat.coprime_primes hp.out hq.out).mpr hpq).pow_left k
      have := Nat.eq_one_of_dvd_coprimes cop d1 d2
      exact hgQ.1 (orderOf_eq_one_iff.mp this)
    have hTc : T = Bᶜ := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_compl, hB, hT, hR, ← Nat.card_eq_fintype_card]
      omega
    ext g
    rw [← hTc]
    simp [T]
  have : Subsingleton (Sylow p G) :=
    ⟨fun R1 R2 => Sylow.ext (SetLike.coe_injective ((key R1).trans (key R2).symm))⟩
  exact P.normal_of_subsingleton

lemma two_prime {p q a b : ℕ} [Fact p.Prime] [hq : Fact q.Prime] (P : Sylow p G)
    (hN : (P : Subgroup G).Normal) (hG : Nat.card G = p ^ a * q ^ b) (hpq : ¬ p ∣ q ^ b) :
    Group.IsSolvable G := by
  have := hN
  obtain ⟨_, hi⟩ := syl P hG hpq
  refine ext_solv (P : Subgroup G) (psolv P.isPGroup') (powsolv (a := b) hq.out ?_)
  rw [← index_eq_card, hi]

lemma small : ∀ n : ℕ, ∀ (G : Type) [Group G] [Finite G], Nat.card G = n →
    (n ∣ 24 ∨ n ∣ 18) → Group.IsSolvable G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hn hs
  subst hn
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have tab : ∀ m < 25, (m ∣ 24 ∨ m ∣ 18) →
      m ∣ 8 ∨ m ∣ 9 ∨ m = 6 ∨ m = 18 ∨ m = 12 ∨ m = 24 := by decide
  have hlt : Nat.card G < 25 := by
    rcases hs with h | h
    · exact Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) h)
    · have := Nat.le_of_dvd (by norm_num) h; omega
  have sub : ∀ (H : Type) [Group H] [Finite H], Nat.card H ∣ Nat.card G →
      Nat.card H < Nat.card G → Group.IsSolvable H := by
    intro H _ _ hd hl
    exact ih _ hl H rfl (hs.imp (fun h => hd.trans h) (fun h => hd.trans h))
  have viaN : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ≠ ⊤ → Group.IsSolvable G := by
    intro N hN h0 h1
    have := hN
    have hm := N.card_mul_index
    have c1 : 1 < Nat.card N := by
      have := Nat.card_pos (α := N)
      have : Nat.card N ≠ 1 := fun h => h0 (card_eq_one.mp h)
      omega
    have c2 : 1 < N.index := by
      have : N.index ≠ 0 := index_ne_zero_of_finite
      have : N.index ≠ 1 := fun h => h1 (index_eq_one.mp h)
      omega
    refine ext_solv N (sub N (card_subgroup_dvd_card N) ?_) (sub (G ⧸ N) ?_ ?_)
    · rw [← hm]; nlinarith
    · rw [← index_eq_card]; exact N.index_dvd_card
    · rw [← index_eq_card, ← hm]; nlinarith
  rcases tab _ hlt hs with h | h | h | h | h | h
  · exact powsolv (a := 3) Nat.prime_two h
  · exact powsolv (a := 2) Nat.prime_three h
  · obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 3 G))
    have hG : Nat.card G = 3 ^ 1 * 2 ^ 1 := h
    exact two_prime Q (normal_of_index_eq_two (syl Q hG (by decide)).2) hG (by decide)
  · obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 3 G))
    have hG : Nat.card G = 3 ^ 2 * 2 ^ 1 := h
    exact two_prime Q (normal_of_index_eq_two (syl Q hG (by decide)).2) hG (by decide)
  · obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 3 G))
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 G))
    have hG : Nat.card G = 3 ^ 1 * 2 ^ 2 := h
    have hG' : Nat.card G = 2 ^ 2 * 3 ^ 1 := h
    obtain ⟨_, hi⟩ := syl Q hG (by decide)
    obtain ⟨hd, hm⟩ := nsyl Q
    rw [hi] at hd
    have t : ∀ d < 5, d ∣ 4 → d % 3 = 1 % 3 → d = 1 ∨ d = 4 := by decide
    rcases t _ (Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) hd)) hd hm with e | e
    · exact two_prime Q (uniq Q e) hG (by decide)
    · refine two_prime P (count (q := 3) (by decide) P (fun Q' => (syl Q' hG (by decide)).1) ?_) hG' (by decide)
      rw [e, (syl P hG' (by decide)).1, h]; norm_num
  · obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 G))
    have hG : Nat.card G = 2 ^ 3 * 3 := h
    obtain ⟨hc, hi⟩ := syl P hG (by decide)
    have d1 := core_le_dvd (P : Subgroup G)
    have d2 := core_dvd (P : Subgroup G)
    rw [hc] at d1
    rw [hi] at d2
    refine ext_solv (P : Subgroup G).normalCore (powsolv Nat.prime_two d1) (sub _ ?_ ?_)
    · rw [h]; exact d2.trans (by decide)
    · rw [h]; have := Nat.le_of_dvd (by decide) d2; norm_num [Nat.factorial] at this; omega

lemma tab2 : ∀ n < 101, 0 < n → 8 ∣ n →
    n ∈ [8, 16, 32, 64, 24, 48, 96, 40, 88, 56, 80, 72] := by decide +kernel

lemma tab3 : ∀ n < 101, 0 < n → 27 ∣ n → n = 27 ∨ n = 81 ∨ n = 54 := by decide +kernel

lemma t72 : ∀ d < 9, d ∣ 8 → d % 3 = 1 % 3 → d = 1 ∨ d = 4 := by decide

end Arxiv2103Small

open Arxiv2103Small Subgroup in
theorem OMA.solution : OMA.R_arxiv_2103_04040_R1_H2_R1_H3_R1.H1 := by
  intro G _ _ p hG hp hns _ hN _ hP _ _
  exfalso
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  set H : Subgroup G := (P : Subgroup G) with hH
  obtain ⟨k, hk⟩ := P.isPGroup'.exists_card_eq
  change Nat.card H = p ^ k at hk
  have h0 : H ≠ ⊥ := by
    intro h
    exact hP P ∅ (by simp) (by simpa using h.symm)
  obtain ⟨x, hx, hx1⟩ : ∃ x ∈ H, x ≠ 1 := by
    by_contra h
    push Not at h
    exact h0 ((Subgroup.eq_bot_iff_forall H).mpr h)
  have hA : Subgroup.closure ({x} : Set G) ≤ H := (Subgroup.closure_le H).mpr (by simpa using hx)
  have hAne : Subgroup.closure ({x} : Set G) ≠ H := by
    simpa using hP P {x} (by simp)
  obtain ⟨y, hy, hyA⟩ : ∃ y ∈ H, y ∉ Subgroup.closure ({x} : Set G) := by
    by_contra h
    push Not at h
    exact hAne (le_antisymm hA h)
  have hB : Subgroup.closure ({x, y} : Set G) ≤ H :=
    (Subgroup.closure_le H).mpr (by intro z hz; rcases hz with rfl | rfl <;> assumption)
  have hBne : Subgroup.closure ({x, y} : Set G) ≠ H := by
    simpa using hP P {x, y} (Finset.card_le_two)
  have hAB : Subgroup.closure ({x} : Set G) ≤ Subgroup.closure ({x, y} : Set G) :=
    Subgroup.closure_mono (by simp)
  have hABne : Subgroup.closure ({x} : Set G) ≠ Subgroup.closure ({x, y} : Set G) := by
    intro h
    apply hyA
    rw [h]
    exact Subgroup.subset_closure (by simp)
  have hA0 : (⊥ : Subgroup G) ≠ Subgroup.closure ({x} : Set G) := by
    intro h
    apply hx1
    have : x ∈ Subgroup.closure ({x} : Set G) := Subgroup.subset_closure (by simp)
    rw [← h] at this
    simpa using this
  have grow : ∀ K L : Subgroup G, K ≤ L → K ≠ L → L ≤ H → p * Nat.card K ≤ Nat.card L := by
    intro K L hKL hne hL
    obtain ⟨a, ha⟩ := (P.isPGroup'.to_le (hKL.trans hL)).exists_card_eq
    obtain ⟨b, hb⟩ := (P.isPGroup'.to_le hL).exists_card_eq
    have hlt : Nat.card K < Nat.card L := by
      by_contra h
      exact hne (Subgroup.eq_of_le_of_card_ge hKL (by omega))
    change Nat.card K = p ^ a at ha
    change Nat.card L = p ^ b at hb
    rw [ha, hb] at hlt ⊢
    have hab : a < b := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp.pos hab
  have g1 := grow ⊥ _ bot_le hA0 hA
  have g2 := grow _ _ hAB hABne hB
  have g3 := grow _ _ hB hBne le_rfl
  rw [Subgroup.card_bot] at g1
  have m2 : p * p ≤ Nat.card (Subgroup.closure ({x, y} : Set G)) :=
    (Nat.mul_le_mul_left p (by simpa using g1)).trans g2
  have m3 : p * (p * p) ≤ Nat.card H := (Nat.mul_le_mul_left p m2).trans g3
  have hk3 : 3 ≤ k := by
    by_contra h
    have hle : p ^ k ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos (by omega)
    have : 2 * (p * p) ≤ p * (p * p) := Nat.mul_le_mul_right _ hp.two_le
    have hpos : 0 < p * p := Nat.mul_pos hp.pos hp.pos
    rw [hk] at m3
    rw [sq] at hle
    omega
  have h3 : p ^ 3 ∣ Nat.card G := by
    refine (pow_dvd_pow p hk3).trans ?_
    rw [← hk]; exact card_subgroup_dvd_card H
  have hpos := Nat.card_pos (α := G)
  have hle3 := Nat.le_of_dvd hpos h3
  have hp23 : p = 2 ∨ p = 3 := by
    have : p < 5 := by
      by_contra h
      have := Nat.pow_le_pow_left (Nat.le_of_not_lt h) 3
      omega
    have := hp.two_le
    have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
    omega
  clear h0 hx hx1 hA hAne hy hyA hB hBne hAB hABne hA0 grow g1 g2 g3 m2 m3 hk3 hle3
  have other : ∀ q b : ℕ, ∀ [Fact q.Prime], q ≠ p → Nat.card G = q ^ b * p ^ k → 0 < b →
      Nat.card (Sylow q G) ≠ 1 := by
    intro q b hq hqp hGq hb e
    obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q G))
    have hnd : ¬ q ∣ p ^ k := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq.out hp).mp (hq.out.dvd_of_dvd_pow h))
    have hc := (syl Q hGq hnd).1
    have hbot := hN Q (uniq Q e) (by
      rw [hc]; exact fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp hq.out).mp (hp.dvd_of_dvd_pow h)).symm)
    rw [hbot, card_bot] at hc
    have : 1 < q ^ b := Nat.one_lt_pow hb.ne' hq.out.one_lt
    omega
  have pg : ∀ a : ℕ, Nat.card G = p ^ a → False := fun a h => hns (powsolv hp h.dvd)
  have main_normal : ∀ q a b : ℕ, ∀ [Fact q.Prime], Nat.card G = p ^ a * q ^ b → ¬ p ∣ q ^ b →
      (P : Subgroup G).Normal → False := fun q a b _ h h' hN' => hns (two_prime P hN' h h')
  rcases hp23 with rfl | rfl
  · have tab := tab2
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have idx3 : ∀ a : ℕ, Nat.card G = 2 ^ a * 3 → False := by
      intro a h
      obtain ⟨hc, hi⟩ := syl P h (by decide)
      have d1 := core_le_dvd (P : Subgroup G)
      have d2 := core_dvd (P : Subgroup G)
      rw [hc] at d1
      rw [hi] at d2
      exact hns (ext_solv (P : Subgroup G).normalCore (powsolv Nat.prime_two d1)
        (small _ _ rfl (Or.inr (d2.trans (by decide)))))
    have cnt : ∀ q a : ℕ, ∀ [Fact q.Prime], q ≠ 2 → ¬ 2 ∣ q ^ 1 → ¬ q ∣ 2 ^ a →
        Nat.card G = 2 ^ a * q ^ 1 →
        (∀ d < 2 ^ a + 1, d ∣ 2 ^ a → d % q = 1 % q → d = 1 ∨ d = 2 ^ a) → False := by
      intro q a hq hqp h1 h2 h ht
      obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q G))
      have h' : Nat.card G = q ^ 1 * 2 ^ a := by rw [h, mul_comm]
      obtain ⟨_, hi⟩ := syl Q h' h2
      obtain ⟨hd, hm⟩ := nsyl Q
      rw [hi] at hd
      rcases ht _ (Nat.lt_succ_of_le (Nat.le_of_dvd (by positivity) hd)) hd hm with e | e
      · have hka : k = a := Nat.pow_right_injective (le_refl 2) (hk.symm.trans (syl P h h1).1)
        exact other q 1 hqp (hka ▸ h') one_pos e
      · refine main_normal q a 1 h h1 (count (q := q) hqp.symm P (fun Q' => by simpa using (syl Q' h' h2).1) ?_)
        rw [e, (syl P h h1).1, h, pow_one]
        have := hq.out.one_le
        rw [← mul_add_one, Nat.sub_add_cancel this]
    have ht2 := tab _ (Nat.lt_succ_of_le hG) hpos h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht2
    rcases ht2 with h|h|h|h|h|h|h|h|h|h|h|h
    · exact pg 3 h
    · exact pg 4 h
    · exact pg 5 h
    · exact pg 6 h
    · exact idx3 3 h
    · exact idx3 4 h
    · exact idx3 5 h
    · have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact cnt 5 3 (by decide) (by decide) (by decide) h (by decide)
    · have : Fact (Nat.Prime 11) := ⟨by decide⟩
      exact cnt 11 3 (by decide) (by decide) (by decide) h (by decide)
    · have : Fact (Nat.Prime 7) := ⟨by decide⟩
      exact cnt 7 3 (by decide) (by decide) (by decide) h (by decide)
    · have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact cnt 5 4 (by decide) (by decide) (by decide) h (by decide)
    · obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 3 G))
      have h' : Nat.card G = 3 ^ 2 * 2 ^ 3 := h
      have h'' : Nat.card G = 2 ^ 3 * 3 ^ 2 := h
      obtain ⟨_, hi⟩ := syl Q h' (by decide)
      obtain ⟨hd, hm⟩ := nsyl Q
      rw [hi] at hd
      have t := t72
      rcases t _ (Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) hd)) hd hm with e | e
      · have hka : k = 3 := Nat.pow_right_injective (le_refl 2) (hk.symm.trans (syl P h'' (by decide)).1)
        exact other 3 2 (by decide) (hka ▸ h') (by decide) e
      · let N : Subgroup G := normalizer (Q : Set G)
        have hNi : N.index = 4 := by rw [← e]; exact (Q.card_eq_index_normalizer).symm
        have hNc : Nat.card N = 18 := by
          have := N.card_mul_index
          rw [hNi, h] at this
          omega
        have d1 := core_le_dvd N
        have d2 := core_dvd N
        rw [hNc] at d1
        rw [hNi] at d2
        exact hns (ext_solv N.normalCore (small _ _ rfl (Or.inr d1)) (small _ _ rfl (Or.inl d2)))
  · have tab := tab3
    rcases tab _ (Nat.lt_succ_of_le hG) hpos h3 with h|h|h
    · exact pg 3 h
    · exact pg 4 h
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have h' : Nat.card G = 3 ^ 3 * 2 ^ 1 := h
      exact main_normal 2 3 1 h' (by decide) (normal_of_index_eq_two (syl P h' (by decide)).2)
