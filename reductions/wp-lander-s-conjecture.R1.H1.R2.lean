import OMAReductions.R_wp_lander_s_conjecture_R1
import Mathlib

/-!
In the even-order case we retain the square condition on the order of
the difference set. For a cyclic Sylow subgroup, at least one fibre of the p-th power map
meets the difference set in strictly between zero and p elements.
Track these counts modulo p as successive powers coalesce.

If the counts all vanish by the Sylow level, the first such level is
at least two. Otherwise, on the surviving support, no iterate of the
p-th power map can act by inversion. Indeed the two group algebra sums
for the set and its inverse annihilate each other, whereas inversion
by a power would make each a power of the other.
-/

namespace OMA.R_wp_lander_s_conjecture_R1_H1_R2

open OMA.S_wp_lander_s_conjecture

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {D : Finset G} {m p : ℕ}

private lemma partial_fibre (hD : IsDifferenceSet D m) (hm : m < D.card)
    (hp : p.Prime) (hv : p ∣ Fintype.card G) (P : Sylow p G)
    (hc : IsCyclic (P : Subgroup G)) :
    ∃ u : G, ¬ p ∣ (D.filter fun x => x ^ p = u).card := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let S := (P : Subgroup G)
  have : IsCyclic S := hc
  have bound : (Finset.univ.filter fun x : G => x ^ p = 1).card ≤ p := by
    let T := Finset.univ.filter fun x : S => x ^ p = 1
    have hsub : (Finset.univ.filter fun x : G => x ^ p = 1) ⊆ T.image Subtype.val := by
      intro x hx
      have he := (Finset.mem_filter.mp hx).2
      have hxS : x ∈ S := by
        apply (QuotientGroup.eq_one_iff (N := S) x).mp
        apply orderOf_eq_one_iff.mp
        refine Nat.eq_one_of_dvd_coprimes (hp.coprime_iff_not_dvd.mpr P.not_dvd_index)
          (orderOf_dvd_of_pow_eq_one ?_) (orderOf_dvd_natCard (G := G ⧸ S) _)
        rw [← QuotientGroup.mk_pow, he]
        rfl
      refine Finset.mem_image.mpr ⟨⟨x, hxS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact Subtype.ext he
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (IsCyclic.card_pow_eq_one_le hp.pos))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card p hv
  have hne : z ≠ 1 := fun h => hp.ne_one (hz.symm.trans (h ▸ orderOf_one))
  have hmiss : ∃ y ∈ D, z * y ∉ D := by
    by_contra! hall
    have hle : D.card ≤ ((D.product D).filter fun t => t.1 * t.2⁻¹ = z).card := by
      apply Finset.card_le_card_of_injOn (fun y => (z*y,y))
      · intro y hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hall y hy,hy⟩, by simp⟩
      · intro a _ b _ h
        exact congrArg Prod.snd h
    rw [hD z hne] at hle
    omega
  obtain ⟨y, hy, hzy⟩ := hmiss
  let F := D.filter fun x => x ^ p = y ^ p
  have pos : 0 < F.card := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy,rfl⟩⟩
  have sub : F.image (fun x => x * y⁻¹) ⊆ Finset.univ.filter (fun x : G => x ^ p = 1) := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [mul_pow, inv_pow, (Finset.mem_filter.mp hx).2, mul_inv_cancel]⟩
  have strict := Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr
    ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz ▸ pow_orderOf_eq_one z⟩, by
      intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact hzy (by simpa using (Finset.mem_filter.mp hx).1)⟩)
  rw [Finset.card_image_of_injective _ (fun _ _ h => mul_right_cancel h)] at strict
  exact ⟨y^p, fun hd => (strict.trans_le bound).not_ge (Nat.le_of_dvd pos hd)⟩

omit [Fintype G] in
private lemma count_coeff {ι : Type} (s : Finset ι) (f : ι → G) (u : G) :
    (∑ x ∈ s, MonoidAlgebra.of (ZMod p) G (f x)).coeff u =
      ((s.filter fun x => f x = u).card : ZMod p) := by
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_boole]

omit [Fintype G] in
private lemma annihilate (hD : IsDifferenceSet D m) (hk : p ∣ D.card) (hl : p ∣ m) :
    (∑ x ∈ D, MonoidAlgebra.of (ZMod p) G x) *
      (∑ x ∈ D, MonoidAlgebra.of (ZMod p) G x⁻¹) = 0 := by
  let f := fun t : G × G => t.1 * t.2⁻¹
  have he : (∑ x ∈ D, MonoidAlgebra.of (ZMod p) G x) *
      (∑ x ∈ D, MonoidAlgebra.of (ZMod p) G x⁻¹) =
      ∑ t ∈ D.product D, MonoidAlgebra.of (ZMod p) G (f t) := by
    rw [Finset.sum_mul_sum, Finset.product_eq_sprod, Finset.sum_product]
    simp only [f, map_mul]
  rw [he]
  apply MonoidAlgebra.ext
  ext u
  rw [count_coeff, MonoidAlgebra.coeff_zero, Finsupp.zero_apply, ZMod.natCast_eq_zero_iff]
  by_cases hu : u = 1
  · subst u
    have hg : ((D.product D).filter fun t => f t = 1) = D.image (fun x => (x,x)) := by
      ext ⟨x,y⟩
      simp [f, mul_inv_eq_one]
      grind
    rwa [hg, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  · rw [show ((D.product D).filter fun t => f t = u).card = m from hD u hu]
    exact hl

omit [Fintype G] [DecidableEq G] in
private lemma algebraChar : CharP (MonoidAlgebra (ZMod p) G) p := by
  refine charP_of_injective_ringHom (f := MonoidAlgebra.singleOneRingHom (R := ZMod p)) ?_ p
  intro a b h
  change MonoidAlgebra.single (1 : G) a = MonoidAlgebra.single 1 b at h
  simpa only [MonoidAlgebra.coeff_single, Finsupp.single_eq_same] using
    congrArg (fun x : MonoidAlgebra (ZMod p) G => x.coeff 1) h

private lemma support_congr (t : ℕ) (f g : G → G)
    (h : ∀ u, ¬ p ∣ (D.filter fun x => x ^ t = u).card → f u = g u) :
    (∑ x ∈ D, MonoidAlgebra.of (ZMod p) G (f (x ^ t))) =
      ∑ x ∈ D, MonoidAlgebra.of (ZMod p) G (g (x ^ t)) := by
  let E := MonoidAlgebra.of (ZMod p) G
  have group_sum (w : G → G) :
      (∑ x ∈ D, E (w (x ^ t))) =
        ∑ u : G, ((D.filter fun x => x ^ t = u).card) • E (w u) := by
    rw [← Finset.sum_fiberwise D (fun x => x ^ t)]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  rw [group_sum f, group_sum g]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hd : p ∣ (D.filter fun x => x ^ t = u).card
  · have : CharP (MonoidAlgebra (ZMod p) G) p := algebraChar
    have hz : (((D.filter fun x => x ^ t = u).card) : MonoidAlgebra (ZMod p) G) = 0 :=
      (CharP.cast_eq_zero_iff _ p _).mpr hd
    rw [nsmul_eq_mul, nsmul_eq_mul, hz, zero_mul, zero_mul]
  · rw [h u hd]

omit [Fintype G] [DecidableEq G] in
private lemma power_sum [Fact p.Prime] (f : G → G) (a : ℕ) :
    (∑ x ∈ D, MonoidAlgebra.of (ZMod p) G (f x)) ^ (p ^ a) =
      ∑ x ∈ D, MonoidAlgebra.of (ZMod p) G (f x ^ (p ^ a)) := by
  have : CharP (MonoidAlgebra (ZMod p) G) p := algebraChar
  rw [← iterateFrobenius_def, map_sum]
  simp only [iterateFrobenius_def, map_pow]

private lemma surviving_support (hD : IsDifferenceSet D m)
    (hp : p.Prime) (hk : p ∣ D.card) (hl : p ∣ m)
    (a : ℕ) (hs : ∃ u, ¬ p ∣ (D.filter fun x => x ^ (p ^ a) = u).card)
    (j : ℕ) (hj : 0 < j) :
    ∃ u, (¬ p ∣ (D.filter fun x => x ^ (p ^ a) = u).card) ∧ u ^ (p ^ j) ≠ u⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra! hi
  let E := MonoidAlgebra.of (ZMod p) G
  let A := ∑ x ∈ D, E (x ^ (p ^ a))
  let B := ∑ x ∈ D, E ((x ^ (p ^ a))⁻¹)
  have hAB : A * B = 0 := by
    have h := congrArg (fun z => z ^ (p ^ a)) (annihilate hD hk hl)
    rw [mul_pow, zero_pow (pow_ne_zero a hp.ne_zero),
      power_sum (D := D) (p := p) (fun x => x) a,
      power_sum (D := D) (p := p) (fun x => x⁻¹) a] at h
    simp only [inv_pow] at h
    exact h
  have hA : A ^ (p ^ j) = B := by
    dsimp only [A, B, E]
    rw [power_sum (D := D) (p := p) (fun x => x ^ (p ^ a)) j]
    exact support_congr (p ^ a) (fun u => u ^ (p ^ j)) (fun u => u⁻¹) hi
  have hB : B ^ (p ^ j) = A := by
    dsimp only [A, B, E]
    rw [power_sum (D := D) (p := p) (fun x => (x ^ (p ^ a))⁻¹) j]
    exact support_congr (p ^ a) (fun u => u⁻¹ ^ (p ^ j)) id
      (fun u hu => by simp only [inv_pow, hi u hu, inv_inv, id])
  have hlarge : 1 < p ^ j := one_lt_pow₀ hp.one_lt hj.ne'
  have hzero : A = 0 := by
    have hsmall : A ^ (p ^ j + 1) = 0 := by rw [pow_succ', hA, hAB]
    have hle : p ^ j + 1 ≤ p ^ j * p ^ j := by nlinarith
    rw [← hB, ← hA, ← pow_mul]
    obtain ⟨k, he⟩ := Nat.exists_eq_add_of_le hle
    rw [he, pow_add, hsmall, zero_mul]
  obtain ⟨u, hu⟩ := hs
  apply hu
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [← count_coeff D (fun x => x ^ (p ^ a)) u]
  change A.coeff u = 0
  rw [hzero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]

/-- First disappearance of all residues strictly above the first level. -/
def H1 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (m p : ℕ), Even (Fintype.card G) →
    IsDifferenceSet D m → 0 < m → m < D.card → 2 * D.card ≤ Fintype.card G →
    p.Prime → p ∣ Fintype.card G → p ∣ D.card → p ∣ m → 4 * p ≤ Fintype.card G →
    IsSquare (D.card - m) → ∀ P : Sylow p G, IsCyclic (P : Subgroup G) →
    ∀ a : ℕ, 2 ≤ a → p ^ a ≤ Nat.card (P : Subgroup G) →
    (∀ b : ℕ, 0 < b → b < a → ∃ u, ¬ p ∣ (D.filter fun x => x ^ (p ^ b) = u).card) →
    (∀ u, p ∣ (D.filter fun x => x ^ (p ^ a) = u).card) → False

/-- At the Sylow level a nonzero residue obstructs inversion on the support. -/
def H2 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (m p : ℕ), Even (Fintype.card G) →
    IsDifferenceSet D m → 0 < m → m < D.card → 2 * D.card ≤ Fintype.card G →
    p.Prime → p ∣ Fintype.card G → p ∣ D.card → p ∣ m → 4 * p ≤ Fintype.card G →
    IsSquare (D.card - m) → ∀ P : Sylow p G, IsCyclic (P : Subgroup G) →
    (∀ j : ℕ, 0 < j → ¬ (P : Subgroup G).index ∣ p ^ j + 1) →
    (∀ j : ℕ, 0 < j → ∃ u,
      (¬ p ∣ (D.filter fun x => x ^ Nat.card (P : Subgroup G) = u).card) ∧
      u ^ (p ^ j) ≠ u⁻¹) → False

theorem main : H1 → H2 → OMA.R_wp_lander_s_conjecture_R1.H1 := by
  classical
  intro first survive G _ _ _ D m p heven hD hm hlt hhalf hp hv hk hl hsize hsquare P hc
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he⟩ := IsPGroup.iff_card.mp P.isPGroup'
  have hepos : 0 < e := by
    by_contra! hn
    have hcard : Nat.card (P : Subgroup G) = 1 := by rw [he, show e = 0 by omega, pow_zero]
    have hi := (P : Subgroup G).card_mul_index
    rw [hcard, one_mul, Nat.card_eq_fintype_card] at hi
    exact P.not_dvd_index (hi.symm ▸ hv)
  let Z := fun a : ℕ => 0 < a ∧ ∀ u, p ∣ (D.filter fun x => x ^ (p ^ a) = u).card
  by_cases hz : Z e
  · have hex : ∃ a, Z a := ⟨e,hz⟩
    have ha := Nat.find_spec hex
    have hmin := Nat.find_min' hex hz
    have htwo : 2 ≤ Nat.find hex := by
      have hpos := ha.1
      by_contra! hn
      obtain ⟨u,hu⟩ := partial_fibre hD hlt hp hv P hc
      exact hu (by simpa only [show Nat.find hex = 1 by omega, pow_one] using ha.2 u)
    refine first G D m p heven hD hm hlt hhalf hp hv hk hl hsize hsquare P hc
      (Nat.find hex) htwo (by rw [he]; exact Nat.pow_le_pow_right hp.pos hmin) ?_ ha.2
    intro b hb hba
    by_contra! hall
    exact Nat.find_min hex hba ⟨hb,hall⟩
  · have hs : ∃ u, ¬ p ∣ (D.filter fun x => x ^ (p ^ e) = u).card := by
      by_contra! hall
      exact hz ⟨hepos,hall⟩
    have hsupport := surviving_support hD hp hk hl e hs
    refine survive G D m p heven hD hm hlt hhalf hp hv hk hl hsize hsquare P hc ?_ (by
      rw [he]; exact hsupport)
    intro j hj hd
    obtain ⟨u,hu,hne⟩ := hsupport j hj
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h => hu (h ▸ dvd_zero _))
    apply hne
    rw [← (Finset.mem_filter.mp hx).2, ← mul_eq_one_iff_eq_inv, ← pow_succ, ← pow_mul]
    apply orderOf_dvd_iff_pow_eq_one.mp
    refine (orderOf_dvd_natCard x).trans ?_
    rw [← (P : Subgroup G).card_mul_index, he]
    exact Nat.mul_dvd_mul_left _ hd

end OMA.R_wp_lander_s_conjecture_R1_H1_R2
