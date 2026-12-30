import OMAStatements.S_arxiv_1905_02856
-- Earlier partial proof by: gpt-6.3-astra
open OMA.S_arxiv_1905_02856
open scoped BigOperators
namespace Disp

/-- inner product of two finite real vectors -/
noncomputable def ip {X : Type} [Fintype X] (a b : X → ℝ) : ℝ := ∑ x, a x * b x

/-- S1: unit vectors, cosines 0 or ±2^{-g}, no k pairwise nonorthogonal, bounded rows, large total. -/
def Weighted (k : ℕ) : Prop := ∀ B : ℕ, 1 ≤ B →
  ∃ (I D : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I) (_ : Fintype D) (a : I → D → ℝ),
    (∀ i, ip (a i) (a i) = 1) ∧
    (∀ i j, i ≠ j → ip (a i) (a j) = 0 ∨ ∃ g : ℕ, ip (a i) (a j) = (1/2:ℝ)^g ∨ ip (a i) (a j) = -(1/2:ℝ)^g) ∧
    (∀ S : Finset I, S.card = k → ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ip (a i) (a j) = 0) ∧
    (∀ i, ∑ j, (if i = j then 0 else ip (a i) (a j) ^ 2) ≤ 8 * B) ∧
    (B / 8 : ℝ) * Fintype.card I ≤ ∑ i, ∑ j, (if i = j then 0 else ip (a i) (a j) ^ 2)

/-- S2: the same with all products of distinct vectors 0, 1, -1 and common squared norm s. -/
def Flat (k : ℕ) : Prop := ∀ B : ℕ, 1 ≤ B →
  ∃ (U X : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U) (_ : Fintype X) (c : U → X → ℝ) (s : ℕ),
    1 ≤ s ∧ (∀ u, ip (c u) (c u) = s) ∧
    (∀ u v, u ≠ v → ip (c u) (c v) = 0 ∨ ip (c u) (c v) = 1 ∨ ip (c u) (c v) = -1) ∧
    (∀ S : Finset U, S.card = k → ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ip (c u) (c v) = 0) ∧
    (∀ u, ∑ v, (if u = v then 0 else ip (c u) (c v) ^ 2) ≤ 8 * B * s ^ 2) ∧
    (B / 8 : ℝ) * s ^ 2 * Fintype.card U ≤ ∑ u, ∑ v, (if u = v then 0 else ip (c u) (c v) ^ 2)

/-- prescribed quadratic characters of products of differences -/
def Signs : Prop := ∀ (U : Type) [Fintype U] [DecidableEq U] (σ : U → U → ℤ),
  (∀ u v, σ u v = σ v u) → (∀ u v, σ u v = 1 ∨ σ u v = -1) → ∀ N : ℕ,
  ∃ (q : ℕ) (_ : Fact q.Prime), N < q ∧ q % 4 = 1 ∧ ∃ h k : U → ZMod q,
    ∀ u v, u ≠ v → h u ≠ h v ∧ k u ≠ k v ∧
      quadraticChar (ZMod q) ((h u - h v) * (k u - k v)) = σ u v

/-- the sparse pseudorandom filler inside one type -/
def Fill : Prop := ∀ s : ℕ, 1 ≤ s → ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → ∀ (X : Type) [Fintype X] [DecidableEq X],
  Fintype.card X = q ^ 3 → ∃ F : X → X → Bool,
    (∀ x y, F x y = F y x) ∧ (∀ x, F x x = false) ∧
    (∀ S : Finset X, S.card = 8 → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ F x y = false) ∧
    (∀ x, ((Finset.univ.filter fun y => F x y = true).card : ℝ) ≤ 3 * s ^ 2 * q ^ 2) ∧
    ∀ f : X → ℝ, (∀ x, f x = 1 ∨ f x = -1) →
      (s ^ 2 / q : ℝ) * (∑ x, f x) ^ 2 - 8 * s * q * q ^ 3 ≤
        ∑ x, ∑ y, (if F x y = true then f x * f y else 0)

/-- cross edges between types -/
def Cross {U X : Type} [Fintype X] {q : ℕ} (c : U → X → ℝ) (h k : U → ZMod q)
    (p r : U × (ZMod q × ZMod q) × ZMod q) : Prop :=
  p.1 ≠ r.1 ∧ ip (c p.1) (c r.1) ≠ 0 ∧
    4 * (p.2.2 - r.2.2) = (p.2.1.1 - r.2.1.1) ^ 2 * (h p.1 - h r.1)⁻¹ +
      (p.2.1.2 - r.2.1.2) ^ 2 * (k p.1 - k r.1)⁻¹

/-- S3: the cross form is bounded below. -/
def CrossBound : Prop := ∀ (U X : Type) [Fintype U] [DecidableEq U] [Fintype X] (c : U → X → ℝ) (s q : ℕ)
  [Fact q.Prime] (h k : U → ZMod q), 1 ≤ s → q % 4 = 1 →
  (∀ u, ip (c u) (c u) = s) →
  (∀ u v, u ≠ v → ip (c u) (c v) = 0 ∨ ip (c u) (c v) = 1 ∨ ip (c u) (c v) = -1) →
  (∀ u v, u ≠ v → ip (c u) (c v) ≠ 0 → h u ≠ h v ∧ k u ≠ k v ∧
    (quadraticChar (ZMod q) ((h u - h v) * (k u - k v)) : ℝ) = ip (c u) (c v)) →
  ∀ f : U × (ZMod q × ZMod q) × ZMod q → ℝ,
    -(s * q : ℝ) * ∑ p, f p ^ 2 - (s ^ 2 / q : ℝ) * ∑ u, (∑ w, f (u, w)) ^ 2 ≤
      by classical exact ∑ p, ∑ r, (if Cross c h k p r then f p * f r else 0)


/-- 36 integer vectors of squared norm 4 -/
def bv (i : Fin 36) (x : Fin 8) : ℤ :=
  ((50763089004264894621499305707582623125702079728137238013771741600852110323716644075325665215834033014796307567988915011317809110737097234540934517305519671461563910336721742452367848825851792263593695922061815695346485550541162358895911562594306253153773888658 / 8 ^ (8 * i.val + x.val) % 8 : ℕ) : ℤ) - 2

/-- membership of the 36 vectors in the 9 orthogonal bases -/
def bb (b : Fin 9) (i : Fin 36) : Bool :=
  Nat.beq (32465334206522415580254608024175091197692250612967072649958988987345091644786408173076229683937535 / 2 ^ (36 * b.val + i.val) % 2) 1

/-- integer inner products of the base vectors, expanded -/
def bh (i j : Fin 36) : ℤ :=
  bv i 0 * bv j 0 + bv i 1 * bv j 1 + bv i 2 * bv j 2 + bv i 3 * bv j 3 +
  bv i 4 * bv j 4 + bv i 5 * bv j 5 + bv i 6 * bv j 6 + bv i 7 * bv j 7

/-- integer inner products of the base vectors -/
def bg (i j : Fin 36) : ℤ := ∑ x, bv i x * bv j x

lemma bg_eq (i j : Fin 36) : bg i j = bh i j := by
  unfold bg bh
  rw [Fin.sum_univ_eight]

lemma bh_self : ∀ i, bh i i = 4 := by decide +kernel

lemma bh_vals : ∀ i j, bh i j = 4 ∨ bh i j = 0 ∨ bh i j = 2 ∨ bh i j = -2 := by decide +kernel

lemma bh_row : ∀ i, ∑ j, bh i j ^ 2 = 72 := by decide +kernel

lemma bb_two : ∀ i, (Finset.univ.filter (fun b => bb b i = true)).card = 2 := by decide +kernel

lemma bh_orth : ∀ b i j, bb b i = true → bb b j = true → i ≠ j → bh i j = 0 := by decide +kernel

lemma bg_self (i : Fin 36) : bg i i = 4 := by rw [bg_eq]; exact bh_self i

lemma bg_vals (i j : Fin 36) : bg i j = 4 ∨ bg i j = 0 ∨ bg i j = 2 ∨ bg i j = -2 := by
  rw [bg_eq]; exact bh_vals i j

lemma bg_row (i : Fin 36) : ∑ j, bg i j ^ 2 = 72 := by
  simp_rw [bg_eq]; exact bh_row i

lemma bb_orth (b : Fin 9) (i j : Fin 36) (h1 : bb b i = true) (h2 : bb b j = true) (h : i ≠ j) :
    bg i j = 0 := by
  rw [bg_eq]; exact bh_orth b i j h1 h2 h

/-- pairwise nonorthogonal sets of base vectors have at most 4 elements -/
lemma base_clique (A : Finset (Fin 36)) (hA : ∀ i ∈ A, ∀ j ∈ A, bg i j ≠ 0) : A.card ≤ 4 := by
  have h1 : ∑ b : Fin 9, (A.filter (fun i => bb b i = true)).card = 2 * A.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ i ∈ A, ∑ b : Fin 9, (if bb b i = true then 1 else 0) = 2 := by
      intro i _
      rw [← Finset.card_filter]; exact bb_two i
    rw [Finset.sum_congr rfl this]; simp [mul_comm]
  have h2 : ∑ b : Fin 9, (A.filter (fun i => bb b i = true)).card ≤ ∑ b : Fin 9, 1 := by
    apply Finset.sum_le_sum
    intro b _
    rw [Finset.card_le_one]
    intro i hi j hj
    rw [Finset.mem_filter] at hi hj
    by_contra hne
    exact hA i hi.1 j hj.1 (bb_orth b i j hi.2 hj.2 hne)
  rw [h1] at h2
  simp at h2
  omega

/-- number of tuples of base vectors that are pairwise nonorthogonal -/
lemma base_count (α : Type) [Fintype α] [DecidableEq α] :
    (Finset.univ.filter (fun η : α → Fin 36 => ∀ a b, bg (η a) (η b) ≠ 0)).card
      ≤ 58905 * 4 ^ Fintype.card α := by
  have hsub : (Finset.univ.filter (fun η : α → Fin 36 => ∀ a b, bg (η a) (η b) ≠ 0)) ⊆
      (Finset.powersetCard 4 (Finset.univ : Finset (Fin 36))).biUnion
        (fun A => Fintype.piFinset (fun _ : α => A)) := by
    intro η hη
    rw [Finset.mem_filter] at hη
    have hc : (Finset.univ.image η).card ≤ 4 := by
      apply base_clique
      intro i hi j hj
      rw [Finset.mem_image] at hi hj
      obtain ⟨a, _, rfl⟩ := hi
      obtain ⟨b, _, rfl⟩ := hj
      exact hη.2 a b
    obtain ⟨A, hA1, hA2, hA3⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ (Finset.univ.image η)) hc (by simp)
    rw [Finset.mem_biUnion]
    refine ⟨A, by simp [Finset.mem_powersetCard, hA3], ?_⟩
    rw [Fintype.mem_piFinset]
    intro a
    exact hA1 (Finset.mem_image_of_mem η (Finset.mem_univ a))
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have : ∀ A ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 36)),
      (Fintype.piFinset (fun _ : α => A)).card = 4 ^ Fintype.card α := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    rw [Fintype.card_piFinset, Finset.prod_const, hA.2, Finset.card_univ]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard]
  have h36 : (Finset.univ : Finset (Fin 36)).card.choose 4 = 58905 := by
    rw [Finset.card_univ, Fintype.card_fin]; decide
  rw [h36, smul_eq_mul]

/-- average over a finite type -/
noncomputable def av {X : Type} [Fintype X] (F : X → ℝ) : ℝ := (∑ x, F x) / (Fintype.card X : ℝ)

lemma av_equiv {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (F : Y → ℝ) :
    av (fun x => F (e x)) = av F := by
  unfold av
  rw [e.sum_comp F, Fintype.card_congr e]

lemma av_prod {X Y : Type} [Fintype X] [Fintype Y] (F : X × Y → ℝ) :
    av F = av (fun x => av (fun y => F (x, y))) := by
  unfold av
  rw [Fintype.sum_prod_type, Fintype.card_prod, ← Finset.sum_div, div_div]
  push_cast
  rw [mul_comm (Fintype.card X : ℝ)]

lemma av_const {X : Type} [Fintype X] [Nonempty X] (c : ℝ) : av (fun _ : X => c) = c := by
  unfold av
  have : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  field_simp

lemma av_sum {X ι : Type} [Fintype X] (s : Finset ι) (F : ι → X → ℝ) :
    av (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, av (F i) := by
  unfold av
  rw [Finset.sum_comm, Finset.sum_div]

lemma av_sub {X : Type} [Fintype X] (F G : X → ℝ) :
    av (fun x => F x - G x) = av F - av G := by
  unfold av
  rw [Finset.sum_sub_distrib, sub_div]

lemma av_mul {X : Type} [Fintype X] (c : ℝ) (F : X → ℝ) :
    av (fun x => c * F x) = c * av F := by
  unfold av
  rw [← Finset.mul_sum, mul_div_assoc]

lemma av_mono {X : Type} [Fintype X] {F G : X → ℝ} (h : ∀ x, F x ≤ G x) : av F ≤ av G := by
  unfold av
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

lemma av_exists {X : Type} [Fintype X] [Nonempty X] (F : X → ℝ) : ∃ x, av F ≤ F x := by
  have hne : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_sum_le (s := (Finset.univ : Finset X))
    (f := fun _ => av F) (g := F) Finset.univ_nonempty (by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      unfold av
      field_simp
      exact le_rfl)
  exact ⟨x, hx⟩

lemma av_split {β T : Type} [Fintype β] [DecidableEq β] [Fintype T] (i : β)
    (G : T → ({j // j ≠ i} → T) → ℝ) :
    av (fun φ : β → T => G (φ i) (fun j => φ j)) = av (fun x => av (fun χ => G x χ)) := by
  rw [← av_prod (fun p : T × ({j // j ≠ i} → T) => G p.1 p.2), ← av_equiv (Equiv.funSplitAt i T)]
  rfl

lemma av_one {β T : Type} [Fintype β] [DecidableEq β] [Fintype T] [Nonempty T] (i : β)
    (g : T → ℝ) : av (fun φ : β → T => g (φ i)) = av g := by
  rw [av_split i (fun x _ => g x)]
  congr 1
  funext x
  exact av_const _

lemma av_two {β T : Type} [Fintype β] [DecidableEq β] [Fintype T] [Nonempty T] (i j : β)
    (hij : i ≠ j) (G : T → T → ℝ) :
    av (fun φ : β → T => G (φ i) (φ j)) = av (fun x => av (fun y => G x y)) := by
  rw [av_split i (fun x χ => G x (χ ⟨j, hij.symm⟩))]
  congr 1
  funext x
  exact av_one (⟨j, hij.symm⟩ : {j // j ≠ i}) (G x)

lemma av_three {β T : Type} [Fintype β] [DecidableEq β] [Fintype T] [Nonempty T] (i j l : β)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (G : T → T → T → ℝ) :
    av (fun φ : β → T => G (φ i) (φ j) (φ l)) =
      av (fun x => av (fun y => av (fun z => G x y z))) := by
  rw [av_split i (fun x χ => G x (χ ⟨j, hij.symm⟩) (χ ⟨l, hil.symm⟩))]
  congr 1
  funext x
  exact av_two (⟨j, hij.symm⟩ : {j // j ≠ i}) ⟨l, hil.symm⟩ (by simpa using hjl) (G x)

lemma av_restrict {β T : Type} [Fintype β] [DecidableEq β] [Fintype T] [Nonempty T]
    (p : β → Prop) [DecidablePred p] (F : ({b // p b} → T) → ℝ) :
    av (fun φ : β → T => F (fun a => φ a)) = av F := by
  have h := av_prod (fun q : ({b // p b} → T) × ({b // ¬ p b} → T) => F q.1)
  simp only [av_const] at h
  rw [← av_equiv (Equiv.piEquivPiSubtypeProd p (fun _ => T))] at h
  exact h

/-- base cosines -/
noncomputable def cz (i j : Fin 36) : ℝ := ∑ x, ((bv i x : ℝ) / 2) * ((bv j x : ℝ) / 2)

lemma cz_eq (i j : Fin 36) : cz i j = (bg i j : ℝ) / 4 := by
  unfold cz bg
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma cz_self (i : Fin 36) : cz i i = 1 := by
  rw [cz_eq, bg_self]; norm_num

lemma cz_row (i : Fin 36) : ∑ j, cz i j ^ 2 = 9 / 2 := by
  have h : ((∑ j, bg i j ^ 2 : ℤ) : ℝ) = 72 := by rw [bg_row]; norm_num
  push_cast at h
  simp_rw [cz_eq, div_pow]
  rw [← Finset.sum_div, h]; norm_num

/-- the admissible cosines -/
def Cos (x : ℝ) : Prop := x = 0 ∨ ∃ g : ℕ, x = (1/2:ℝ)^g ∨ x = -(1/2:ℝ)^g

lemma Cos.mul {x y : ℝ} (hx : Cos x) (hy : Cos y) : Cos (x * y) := by
  rcases hx with rfl | ⟨g, hg⟩
  · left; simp
  rcases hy with rfl | ⟨h, hh⟩
  · left; simp
  right
  refine ⟨g + h, ?_⟩
  rcases hg with rfl | rfl <;> rcases hh with rfl | rfl
  · left; ring
  · right; ring
  · right; ring
  · left; ring

lemma Cos.sq_le {x : ℝ} (hx : Cos x) : x ^ 2 ≤ 1 := by
  have key : ∀ g : ℕ, ((1/2:ℝ)^g)^2 ≤ 1 := fun g => by
    have h0 : (0:ℝ) ≤ (1/2:ℝ)^g := by positivity
    have h1 : (1/2:ℝ)^g ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  rcases hx with rfl | ⟨g, rfl | rfl⟩
  · norm_num
  · exact key g
  · rw [neg_sq]; exact key g

lemma cz_cos (i j : Fin 36) : Cos (cz i j) := by
  rw [cz_eq]
  rcases bg_vals i j with h | h | h | h <;> rw [h]
  · right; exact ⟨0, by norm_num⟩
  · left; norm_num
  · right; exact ⟨1, by norm_num⟩
  · right; exact ⟨1, by norm_num⟩

/-- tensor power vectors -/
noncomputable def tv {t : ℕ} (τ : Fin t → Fin 36) (x : Fin t → Fin 8) : ℝ :=
  ∏ l, (bv (τ l) (x l) : ℝ) / 2

lemma ip_tv {t : ℕ} (τ σ : Fin t → Fin 36) : ip (tv τ) (tv σ) = ∏ l, cz (τ l) (σ l) := by
  unfold ip tv cz
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun x _ => by rw [← Finset.prod_mul_distrib]

lemma ip_tv_self {t : ℕ} (τ : Fin t → Fin 36) : ip (tv τ) (tv τ) = 1 := by
  rw [ip_tv]; exact Finset.prod_eq_one fun l _ => cz_self _

lemma ip_tv_cos {t : ℕ} (τ σ : Fin t → Fin 36) : Cos (ip (tv τ) (tv σ)) := by
  rw [ip_tv]
  exact Finset.prod_induction _ Cos (fun _ _ => Cos.mul) (Or.inr ⟨0, by norm_num⟩)
    (fun l _ => cz_cos _ _)

lemma av_tv {t : ℕ} (τ : Fin t → Fin 36) :
    av (fun σ : Fin t → Fin 36 => ip (tv τ) (tv σ) ^ 2) = (1/8 : ℝ) ^ t := by
  unfold av
  have h : ∑ σ : Fin t → Fin 36, ip (tv τ) (tv σ) ^ 2 = (9/2 : ℝ) ^ t := by
    have := Finset.prod_univ_sum (fun _ : Fin t => (Finset.univ : Finset (Fin 36)))
      (fun l j => cz (τ l) j ^ 2)
    rw [Fintype.piFinset_univ] at this
    simp_rw [ip_tv, ← Finset.prod_pow]
    rw [← this]
    simp_rw [cz_row]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h]
  simp only [Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [← div_pow]; norm_num

lemma av_pow {X : Type} [Fintype X] (t : ℕ) (J : X → ℝ) :
    av (fun η : Fin t → X => ∏ l, J (η l)) = av J ^ t := by
  unfold av
  have := Finset.prod_univ_sum (fun _ : Fin t => (Finset.univ : Finset X)) (fun _ x => J x)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp [div_pow]

open Classical in
lemma av_clique (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    av (fun ψ : α → Fin t → Fin 36 =>
      if ∀ a b, ip (tv (ψ a)) (tv (ψ b)) ^ 2 ≠ 0 then (1:ℝ) else 0) ≤
      (58905 * 4 ^ Fintype.card α / 36 ^ Fintype.card α) ^ t := by
  have h1 : (fun ψ : α → Fin t → Fin 36 =>
      if ∀ a b, ip (tv (ψ a)) (tv (ψ b)) ^ 2 ≠ 0 then (1:ℝ) else 0) =
      (fun ψ => (fun η : Fin t → α → Fin 36 =>
        ∏ l, (if ∀ a b, bg (η l a) (η l b) ≠ 0 then (1:ℝ) else 0))
        (Equiv.piComm (fun (_ : α) (_ : Fin t) => Fin 36) ψ)) := by
    funext ψ
    have h2 : (∀ a b, ip (tv (ψ a)) (tv (ψ b)) ^ 2 ≠ 0) ↔
        ∀ l ∈ (Finset.univ : Finset (Fin t)), ∀ a b, bg (ψ a l) (ψ b l) ≠ 0 := by
      have h3 : ∀ a b, ip (tv (ψ a)) (tv (ψ b)) ^ 2 ≠ 0 ↔ ∀ l, bg (ψ a l) (ψ b l) ≠ 0 := by
        intro a b
        rw [ip_tv, pow_ne_zero_iff (by norm_num), Finset.prod_ne_zero_iff]
        simp [cz_eq]
      simp_rw [h3]
      exact ⟨fun h l _ a b => h a b l, fun h a b l => h l (Finset.mem_univ l) a b⟩
    change _ = ∏ l, (if ∀ a b, bg (ψ a l) (ψ b l) ≠ 0 then (1:ℝ) else 0)
    rw [Finset.prod_ite_zero]
    simp only [Finset.prod_const_one]
    exact if_congr h2 rfl rfl
  rw [h1, av_equiv (Equiv.piComm (fun (_ : α) (_ : Fin t) => Fin 36))
    (fun η : Fin t → α → Fin 36 =>
      ∏ l, (if ∀ a b, bg (η l a) (η l b) ≠ 0 then (1:ℝ) else 0)),
    av_pow t (fun η : α → Fin 36 => if ∀ a b, bg (η a) (η b) ≠ 0 then (1:ℝ) else 0)]
  have h0 : 0 ≤ av (fun η : α → Fin 36 => if ∀ a b, bg (η a) (η b) ≠ 0 then (1:ℝ) else 0) := by
    unfold av
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact Finset.sum_nonneg fun η _ => by split_ifs <;> norm_num
  refine pow_le_pow_left₀ h0 ?_ t
  unfold av
  have hc := base_count α
  have hc' : (∑ η : α → Fin 36, if ∀ a b, bg (η a) (η b) ≠ 0 then (1:ℝ) else 0) ≤
      58905 * 4 ^ Fintype.card α := by
    rw [Finset.sum_boole]
    refine le_trans (le_of_eq ?_) (by exact_mod_cast hc :
      (((Finset.univ.filter (fun η : α → Fin 36 => ∀ a b, bg (η a) (η b) ≠ 0)).card : ℕ) : ℝ) ≤ _)
    congr!
  have hcard : (Fintype.card (α → Fin 36) : ℝ) = 36 ^ Fintype.card α := by
    simp
  rw [hcard]
  exact div_le_div_of_nonneg_right hc' (by positivity)

/-- delete heavy rows and one index of every bad set -/
lemma deletion {n : ℕ} (hn : 1 ≤ n) (W : Fin n → Fin n → ℝ) (hW : ∀ i j, 0 ≤ W i j) (hs : ∀ i j, W i j = W j i)
    (M : ℝ) (hM : 0 < M) (C : Finset (Finset (Fin n))) (hC : ∀ S ∈ C, S.Nonempty) :
    ∃ K : Finset (Fin n), (∀ i ∈ K, ∑ j, W i j ≤ M) ∧ (∀ S ∈ C, ¬ S ⊆ K) ∧
      ∑ i, ∑ j, W i j - 2 * ((∑ i, (∑ j, W i j) ^ 2) / M + M * C.card) ≤
        ∑ i ∈ K, ∑ j ∈ K, W i j := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨R, hR⟩ : ∃ R : Fin n → ℝ, ∀ i, R i = ∑ j, W i j := ⟨_, fun _ => rfl⟩
  simp_rw [← hR]
  have hR0 : ∀ i, 0 ≤ R i := fun i => by rw [hR]; exact Finset.sum_nonneg fun j _ => hW i j
  choose! d hd using hC
  obtain ⟨H, hH⟩ : ∃ H : Finset (Fin n), ∀ i, i ∈ H ↔ M < R i :=
    ⟨Finset.univ.filter (fun i => M < R i), fun i => by simp⟩
  obtain ⟨E, hE⟩ : ∃ E : Finset (Fin n), E = (C.filter (fun S => d S ∉ H)).image d := ⟨_, rfl⟩
  have hsumH : ∑ i ∈ H, R i ≤ (∑ i, R i ^ 2) / M := by
    rw [Finset.sum_div]
    refine le_trans (Finset.sum_le_sum (g := fun i => R i ^ 2 / M) fun i hi => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H)
        fun i _ _ => div_nonneg (sq_nonneg _) hM.le)
    rw [le_div_iff₀ hM]
    have := (hH i).1 hi
    nlinarith [hR0 i]
  have hsumE : ∑ i ∈ E, R i ≤ M * C.card := by
    have h1 : ∑ i ∈ E, R i ≤ E.card • M := by
      apply Finset.sum_le_card_nsmul
      intro i hi
      rw [hE, Finset.mem_image] at hi
      obtain ⟨S, hS, rfl⟩ := hi
      have := (Finset.mem_filter.1 hS).2
      rw [hH] at this
      exact not_lt.1 this
    have h2 : (E.card : ℝ) ≤ C.card := by
      rw [hE]
      exact_mod_cast Finset.card_image_le.trans (Finset.card_filter_le _ _)
    rw [nsmul_eq_mul] at h1
    nlinarith
  have hD : ∑ i ∈ H ∪ E, R i ≤ (∑ i, R i ^ 2) / M + M * C.card := by
    have h1 := Finset.sum_union_inter (s₁ := H) (s₂ := E) (f := R)
    have h2 : 0 ≤ ∑ i ∈ H ∩ E, R i := Finset.sum_nonneg fun i _ => hR0 i
    linarith
  refine ⟨(H ∪ E)ᶜ, ?_, ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_compl, Finset.mem_union, not_or, hH] at hi
    exact not_lt.1 hi.1
  · intro S hS hsub
    have h1 := hsub (hd S hS)
    rw [Finset.mem_compl, Finset.mem_union, not_or] at h1
    apply h1.2
    rw [hE]
    exact Finset.mem_image.2 ⟨S, Finset.mem_filter.2 ⟨hS, h1.1⟩, rfl⟩
  · generalize H ∪ E = D at hD
    have h1 : ∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ, W i j = ∑ i ∈ Dᶜ, R i - ∑ i ∈ Dᶜ, ∑ j ∈ D, W i j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hR, ← Finset.sum_add_sum_compl D (fun j => W i j)]
      ring
    have h2 : ∑ i ∈ D, R i + ∑ i ∈ Dᶜ, R i = ∑ i, R i := Finset.sum_add_sum_compl D R
    have h3 : ∑ i ∈ Dᶜ, ∑ j ∈ D, W i j ≤ ∑ i ∈ D, R i := by
      calc ∑ i ∈ Dᶜ, ∑ j ∈ D, W i j ≤ ∑ i, ∑ j ∈ D, W i j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun i _ _ => Finset.sum_nonneg fun j _ => hW i j
        _ = ∑ i ∈ D, R i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hR]
            exact Finset.sum_congr rfl fun j _ => hs j i
    linarith

lemma sum_off (n : ℕ) (i : Fin n) (p : ℝ) : ∑ j, (if i = j then 0 else p) = n * p - p := by
  have : ∀ j, (if i = j then 0 else p) = p - (if i = j then p else 0) := by
    intro j; split_ifs <;> ring
  simp_rw [this]
  rw [Finset.sum_sub_distrib]
  simp

open Classical in
/-- one good function -/
lemma main_avg {T : Type} [Fintype T] [Nonempty T] (w : T → T → ℝ) (p Q : ℝ) (n B k : ℕ)
    (hB : 1 ≤ B) (hn : 1 ≤ n) (h0 : ∀ x y, 0 ≤ w x y) (h1 : ∀ x y, w x y ≤ 1)
    (hp : ∀ x, av (w x) = p) (hp8 : p ≤ 1/8) (hnp : n * p = B) (hQ0 : 0 ≤ Q)
    (hQ : ∀ S : Finset (Fin n), S.card = k →
      av (fun ψ : {b // b ∈ S} → T => if ∀ a b, w (ψ a) (ψ b) ≠ 0 then (1:ℝ) else 0) ≤ Q)
    (hQ' : (n:ℝ) ^ k * Q * (64 * B) ≤ 1) :
    ∃ φ : Fin n → T, (B / 8 : ℝ) * n ≤
      ∑ i, ∑ j, (if i = j then 0 else w (φ i) (φ j)) -
        2 * ((∑ i, (∑ j, (if i = j then 0 else w (φ i) (φ j))) ^ 2) / (8 * B) +
          (8 * B) * (((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
            (fun S => ∀ a b : {b // b ∈ S}, w (φ a) (φ b) ≠ 0)).card : ℝ)) := by
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : 0 ≤ p := by
    obtain ⟨x⟩ := (inferInstance : Nonempty T)
    rw [← hp x]
    unfold av
    exact div_nonneg (Finset.sum_nonneg fun y _ => h0 x y) (Nat.cast_nonneg _)
  -- first moment
  have hA : av (fun φ : Fin n → T => ∑ i, ∑ j, (if i = j then 0 else w (φ i) (φ j))) =
      n * (n * p - p) := by
    rw [av_sum]
    have : ∀ i : Fin n, av (fun φ : Fin n → T => ∑ j, (if i = j then 0 else w (φ i) (φ j))) =
        n * p - p := by
      intro i
      rw [av_sum, ← sum_off n i p]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · simp only [hij, if_true]; exact av_const 0
      · simp only [hij, if_false]
        rw [av_two i j hij w]
        simp only [hp]
        exact av_const p
    simp_rw [this]
    simp
    ring
  -- second moment
  have hA2 : av (fun φ : Fin n → T => ∑ i, (∑ j, (if i = j then 0 else w (φ i) (φ j))) ^ 2) ≤
      n * (n * p + n * (n * p ^ 2)) := by
    rw [av_sum]
    have : ∀ i : Fin n, av (fun φ : Fin n → T => (∑ j, (if i = j then 0 else w (φ i) (φ j))) ^ 2) ≤
        n * p + n * (n * p ^ 2) := by
      intro i
      have e1 : (fun φ : Fin n → T => (∑ j, (if i = j then 0 else w (φ i) (φ j))) ^ 2) =
          fun φ => ∑ j, ∑ l, (if i = j then 0 else w (φ i) (φ j)) *
            (if i = l then 0 else w (φ i) (φ l)) := by
        funext φ
        rw [sq, Finset.sum_mul_sum]
      rw [e1, av_sum]
      have e2 : ∀ j l : Fin n, av (fun φ : Fin n → T => (if i = j then 0 else w (φ i) (φ j)) *
            (if i = l then 0 else w (φ i) (φ l))) ≤ (if j = l then p else 0) + p ^ 2 := by
        intro j l
        have hpos : 0 ≤ (if j = l then p else 0) + p ^ 2 := by
          split_ifs <;> positivity
        by_cases hij : i = j
        · simp only [hij, if_true, zero_mul]; rw [av_const]; exact hpos
        by_cases hil : i = l
        · simp only [hil, if_true, mul_zero]; rw [av_const]; exact hpos
        simp only [hij, hil, if_false]
        by_cases hjl : j = l
        · subst hjl
          simp only [if_true]
          have e3 : av (fun φ : Fin n → T => w (φ i) (φ j) * w (φ i) (φ j)) ≤
              av (fun φ : Fin n → T => w (φ i) (φ j)) :=
            av_mono fun φ => by nlinarith [h0 (φ i) (φ j), h1 (φ i) (φ j)]
          rw [av_two i j hij w] at e3
          simp only [hp] at e3
          rw [av_const] at e3
          nlinarith [sq_nonneg p]
        · simp only [hjl, if_false, zero_add]
          rw [av_three i j l hij hil hjl (fun x y z => w x y * w x z)]
          have e4 : ∀ x, av (fun y => av (fun z => w x y * w x z)) = p ^ 2 := by
            intro x
            simp only [av_mul, hp]
            have : (fun y => w x y * p) = fun y => p * w x y := by funext y; ring
            rw [this, av_mul, hp]; ring
          simp only [e4]
          rw [av_const]
      calc ∑ j, av (fun φ : Fin n → T => ∑ l, (if i = j then 0 else w (φ i) (φ j)) *
            (if i = l then 0 else w (φ i) (φ l)))
          ≤ ∑ j : Fin n, ∑ l : Fin n, ((if j = l then p else 0) + p ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [av_sum]
            exact Finset.sum_le_sum fun l _ => e2 j l
        _ = n * p + n * (n * p ^ 2) := by
            simp [Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
    simp
    ring
  -- bad sets
  have hN : av (fun φ : Fin n → T => (((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
            (fun S => ∀ a b : {b // b ∈ S}, w (φ a) (φ b) ≠ 0)).card : ℝ)) ≤ (n:ℝ) ^ k * Q := by
    have e1 : (fun φ : Fin n → T => (((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
            (fun S => ∀ a b : {b // b ∈ S}, w (φ a) (φ b) ≠ 0)).card : ℝ)) =
        fun φ => ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          (if ∀ a b : {b // b ∈ S}, w (φ a) (φ b) ≠ 0 then (1:ℝ) else 0) := by
      funext φ
      rw [Finset.sum_boole]
    rw [e1, av_sum]
    have e2 : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        av (fun φ : Fin n → T =>
          (if ∀ a b : {b // b ∈ S}, w (φ a) (φ b) ≠ 0 then (1:ℝ) else 0)) ≤ Q := by
      intro S hS
      have := av_restrict (T := T) (fun b => b ∈ S)
        (fun ψ => if ∀ a b, w (ψ a) (ψ b) ≠ 0 then (1:ℝ) else 0)
      rw [this]
      convert hQ S (Finset.mem_powersetCard.1 hS).2
    refine (Finset.sum_le_sum e2).trans ?_
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hQ0
    exact_mod_cast Nat.choose_le_pow n k
  obtain ⟨φ, hφ⟩ := av_exists (fun φ : Fin n → T =>
      ∑ i, ∑ j, (if i = j then 0 else w (φ i) (φ j)) -
        2 * ((∑ i, (∑ j, (if i = j then 0 else w (φ i) (φ j))) ^ 2) / (8 * B) +
          (8 * B) * (((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
            (fun S => ∀ a b : {b // b ∈ S}, w (φ a) (φ b) ≠ 0)).card : ℝ)))
  refine ⟨φ, le_trans ?_ hφ⟩
  have e : (fun φ : Fin n → T =>
      ∑ i, ∑ j, (if i = j then 0 else w (φ i) (φ j)) -
        2 * ((∑ i, (∑ j, (if i = j then 0 else w (φ i) (φ j))) ^ 2) / (8 * B) +
          (8 * B) * (((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
            (fun S => ∀ a b : {b // b ∈ S}, w (φ a) (φ b) ≠ 0)).card : ℝ))) =
      fun φ => (∑ i, ∑ j, (if i = j then 0 else w (φ i) (φ j)) -
        (1 / (4 * B)) * (∑ i, (∑ j, (if i = j then 0 else w (φ i) (φ j))) ^ 2)) -
          (16 * B) * (((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
            (fun S => ∀ a b : {b // b ∈ S}, w (φ a) (φ b) ≠ 0)).card : ℝ) := by
    funext φ
    field_simp
    ring
  rw [e, av_sub, av_sub, av_mul, av_mul, hA]
  have f1 : (1 / (4 * B) : ℝ) *
      av (fun φ : Fin n → T => ∑ i, (∑ j, (if i = j then 0 else w (φ i) (φ j))) ^ 2) ≤
      n * (1 + B) / 4 := by
    refine (mul_le_mul_of_nonneg_left hA2 (by positivity)).trans (le_of_eq ?_)
    have : (n:ℝ) * p + n * (n * p ^ 2) = B + B ^ 2 := by rw [← hnp]; ring
    rw [this]
    field_simp
  have f2 : (16 * B : ℝ) * av (fun φ : Fin n → T =>
      (((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
            (fun S => ∀ a b : {b // b ∈ S}, w (φ a) (φ b) ≠ 0)).card : ℝ)) ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_left hN (by positivity)).trans ?_
    linarith
  rw [hnp]
  have f3 : (n:ℝ) * (B - p) ≥ n * (B - 1/8) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have f4 : (n:ℝ) * B ≥ n := by nlinarith
  linarith

theorem weighted : Weighted 100 := by
  classical
  intro B hB
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one
    (show (0:ℝ) < 1 / (64 * B ^ 101) by positivity)
    (show (8 ^ 100 * (58905 * 4 ^ 100 / 36 ^ 100) : ℝ) < 1 by norm_num)
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · exfalso
      rw [h, pow_zero, lt_div_iff₀ (by positivity)] at ht
      have : (1:ℝ) ≤ B ^ 101 := one_le_pow₀ hB'
      linarith
    · exact h
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = B * 8 ^ t := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by rw [hn]; exact Nat.mul_pos hB (by positivity)
  obtain ⟨φ, hφ⟩ := main_avg (T := Fin t → Fin 36) (fun x y => ip (tv x) (tv y) ^ 2) ((1/8:ℝ) ^ t)
    ((58905 * 4 ^ 100 / 36 ^ 100) ^ t) n B 100 hB hn1 (fun _ _ => sq_nonneg _)
    (fun x y => (ip_tv_cos x y).sq_le) (fun x => av_tv x)
    (by
      calc (1/8:ℝ) ^ t ≤ (1/8) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ht1
        _ = 1/8 := pow_one _)
    (by
      rw [hn]; push_cast
      rw [mul_assoc, ← mul_pow]; norm_num)
    (by positivity)
    (by
      intro S hS
      have h := av_clique t {b // b ∈ S}
      rw [Fintype.card_coe, hS] at h
      exact h)
    (by
      rw [hn]; push_cast
      have e : ((B:ℝ) * 8 ^ t) ^ 100 * (58905 * 4 ^ 100 / 36 ^ 100) ^ t * (64 * B) =
          (8 ^ 100 * (58905 * 4 ^ 100 / 36 ^ 100)) ^ t * (64 * B ^ 101) := by
        rw [mul_pow (B:ℝ), mul_pow (8 ^ 100 : ℝ), ← pow_mul, ← pow_mul, mul_comm t 100]
        ring
      rw [e]
      rw [lt_div_iff₀ (by positivity)] at ht
      exact ht.le)
  obtain ⟨K, hK1, hK2, hK3⟩ := deletion hn1
    (fun i j => if i = j then 0 else ip (tv (φ i)) (tv (φ j)) ^ 2)
    (fun i j => by split_ifs <;> positivity)
    (fun i j => by
      by_cases h : i = j
      · simp [h]
      · have h' : ¬ j = i := fun e => h e.symm
        simp only [h, h', if_false]
        congr 1
        unfold ip
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _)
    (8 * B) (by positivity)
    ((Finset.powersetCard 100 (Finset.univ : Finset (Fin n))).filter
            (fun S => ∀ a b : {b // b ∈ S}, ip (tv (φ a)) (tv (φ b)) ^ 2 ≠ 0))
    (by
      intro S hS
      have := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hS).1).2
      rw [← Finset.card_pos, this]; norm_num)
  have htot : (B / 8 : ℝ) * n ≤
      ∑ i ∈ K, ∑ j ∈ K, (if i = j then 0 else ip (tv (φ i)) (tv (φ j)) ^ 2) := hφ.trans hK3
  have hn0 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hKne : K.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.sum_empty] at htot
    have : (0:ℝ) < (B / 8 : ℝ) * n := by positivity
    linarith
  have hsub : ∀ i : {i // i ∈ K}, ∑ j : {j // j ∈ K},
      (if i = j then 0 else ip (tv (φ i)) (tv (φ j)) ^ 2) =
      ∑ j ∈ K, (if (i : Fin n) = j then 0 else ip (tv (φ i)) (tv (φ j)) ^ 2) := by
    intro i
    rw [← Finset.sum_coe_sort K]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Subtype.ext_iff]
  refine ⟨{i // i ∈ K}, Fin t → Fin 8, inferInstance, inferInstance, hKne.to_subtype, inferInstance,
    fun i => tv (φ i), fun i => ip_tv_self _, fun i j _ => ip_tv_cos _ _, ?_, ?_, ?_⟩
  · intro S hS
    by_contra hcon
    push Not at hcon
    apply hK2 (S.map (Function.Embedding.subtype _))
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hS]⟩, ?_⟩
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      rw [Finset.mem_map] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      apply pow_ne_zero
      by_cases hab : a' = b'
      · subst hab
        rw [ip_tv_self]; exact one_ne_zero
      · exact hcon a' ha' b' hb' hab
    · intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨x', _, rfl⟩ := hx
      exact x'.2
  · intro i
    rw [hsub i]
    refine le_trans ?_ (hK1 i i.2)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K)
      fun j _ _ => by split_ifs <;> positivity
  · simp_rw [hsub]
    rw [Finset.sum_coe_sort K (fun i => ∑ j ∈ K, (if i = j then 0 else ip (tv (φ i)) (tv (φ j)) ^ 2))]
    refine le_trans ?_ htot
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Fintype.card_coe]
    have := Finset.card_le_univ K
    rw [Fintype.card_fin] at this
    exact_mod_cast this



lemma psd {V J : Type} [Fintype V] [Fintype J] (f : V → ℝ) (e : V → J → ℝ) :
    ∑ p, ∑ r, f p * f r * ∑ j, e p j * e r j = ∑ j, (∑ p, f p * e p j) ^ 2 := by
  simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

section count
variable {q : ℕ} [Fact q.Prime]

lemma two_ne (hq : q % 4 = 1) : (2 : ZMod q) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  have hp := (Fact.out : q.Prime).two_le
  omega

lemma char_ne (hq : q % 4 = 1) : ringChar (ZMod q) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

lemma chi_neg_one (hq : q % 4 = 1) : quadraticChar (ZMod q) (-1) = 1 := by
  rw [quadraticChar_neg_one (char_ne hq), ZMod.card, ZMod.χ₄_nat_one_mod_four hq]

lemma count_sq (hq : q % 4 = 1) (a : ZMod q) :
    (∑ x : ZMod q, if x ^ 2 = a then (1 : ℤ) else 0) = quadraticChar (ZMod q) a + 1 := by
  rw [← quadraticChar_card_sqrts (char_ne hq) a, Finset.sum_boole]
  congr 2
  ext x
  simp

lemma count_lin (a b : ZMod q) (ha : a ≠ 0) :
    (∑ x : ZMod q, if a * x + b = 0 then (1 : ℤ) else 0) = 1 := by
  rw [Finset.sum_eq_single (-b * a⁻¹)]
  · rw [if_pos]; field_simp; ring
  · intro x _ hx
    rw [if_neg]
    intro h
    apply hx
    field_simp
    linear_combination h
  · simp

lemma count_mul (n : ZMod q) :
    (∑ u : ZMod q, ∑ v : ZMod q, if u * v = n then (1 : ℤ) else 0)
      = q - 1 + if n = 0 then (q : ℤ) else 0 := by
  have h : ∀ u : ZMod q, (∑ v : ZMod q, if u * v = n then (1 : ℤ) else 0)
      = 1 + if u = 0 then ((if n = 0 then (q : ℤ) else 0) - 1) else 0 := by
    intro u
    by_cases hu : u = 0
    · subst hu
      by_cases hn : n = 0
      · simp [hn, ZMod.card]
      · simp [hn, Ne.symm hn]
    · have := count_lin u (-n) hu
      simp only [hu, if_false, add_zero]
      refine Eq.trans ?_ this
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [← sub_eq_add_neg, sub_eq_zero]
  simp_rw [h, Finset.sum_add_distrib]
  simp [ZMod.card]
  ring

lemma jac (hq : q % 4 = 1) (n : ZMod q) :
    ∑ y : ZMod q, quadraticChar (ZMod q) (y ^ 2 - n) = (if n = 0 then (q : ℤ) else 0) - 1 := by
  have h2 := two_ne hq
  have h1 : ∑ y : ZMod q, (quadraticChar (ZMod q) (y ^ 2 - n) + 1)
      = q - 1 + if n = 0 then (q : ℤ) else 0 := by
    simp_rw [← count_sq hq]
    rw [← count_mul n, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv
      { toFun := fun w : ZMod q × ZMod q => (w.1 - w.2, w.1 + w.2)
        invFun := fun w => ((w.1 + w.2) / 2, (w.2 - w.1) / 2)
        left_inv := ?_
        right_inv := ?_ } _ _ ?_
    · rintro ⟨a, b⟩
      ext <;> simp <;> field_simp <;> ring
    · rintro ⟨a, b⟩
      ext <;> simp <;> field_simp <;> ring
    · rintro ⟨a, b⟩
      simp only [Equiv.coe_fn_mk]
      congr 1
      apply propext
      constructor
      · intro h; linear_combination -h
      · intro h; linear_combination -h
  rw [Finset.sum_add_distrib] at h1
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h1
  linarith

lemma conic (hq : q % 4 = 1) (a b c d e : ZMod q) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∑ w : ZMod q × ZMod q,
      if a * w.1 ^ 2 + b * w.2 ^ 2 + c * w.1 + d * w.2 + e = 0 then (1 : ℤ) else 0)
      = q + quadraticChar (ZMod q) (a * b) *
        ((if 4 * e = c ^ 2 * a⁻¹ + d ^ 2 * b⁻¹ then (q : ℤ) else 0) - 1) := by
  have h2 := two_ne hq
  have h4 : (4 : ZMod q) ≠ 0 := by
    have : (4 : ZMod q) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  set n : ZMod q := (c ^ 2 / (4 * a) + d ^ 2 / (4 * b) - e) / b with hn
  have hinner : ∀ y : ZMod q, (∑ x : ZMod q,
      if a * x ^ 2 + b * y ^ 2 + c * x + d * y + e = 0 then (1 : ℤ) else 0)
      = quadraticChar (ZMod q) (a * b) * quadraticChar (ZMod q) ((y + d / (2 * b)) ^ 2 - n) + 1 := by
    intro y
    have hrho : quadraticChar (ZMod q) (a * b) * quadraticChar (ZMod q) ((y + d / (2 * b)) ^ 2 - n)
        = quadraticChar (ZMod q) (-(b / a) * ((y + d / (2 * b)) ^ 2 - n)) := by
      have hx : -(b / a) = (-1) * ((a * b) * (a⁻¹) ^ 2) := by
        field_simp
      have hy : quadraticChar (ZMod q) (-(b / a)) = quadraticChar (ZMod q) (a * b) := by
        rw [hx, map_mul (quadraticChar (ZMod q)) (-1) _, chi_neg_one hq,
          map_mul (quadraticChar (ZMod q)) (a * b) _, quadraticChar_sq_one' (inv_ne_zero ha),
          one_mul, mul_one]
      rw [map_mul (quadraticChar (ZMod q)) (-(b / a)) _, hy]
    rw [hrho, ← count_sq hq]
    refine Fintype.sum_equiv (Equiv.addRight (c / (2 * a))) _ _ ?_
    intro x
    simp only [Equiv.coe_addRight]
    congr 1
    apply propext
    have key : a * ((x + c / (2 * a)) ^ 2 - -(b / a) * ((y + d / (2 * b)) ^ 2 - n))
        = a * x ^ 2 + b * y ^ 2 + c * x + d * y + e := by
      rw [hn]
      have h22 : (4 : ZMod q) = 2 ^ 2 := by norm_num
      rw [h22]
      field_simp
      ring
    rw [← key, ← sub_eq_zero (b := -(b / a) * _)]
    simp [ha]
  rw [Fintype.sum_prod_type_right]
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Fintype.sum_equiv (Equiv.addRight (d / (2 * b)))
    (fun y => quadraticChar (ZMod q) ((y + d / (2 * b)) ^ 2 - n))
    (fun y => quadraticChar (ZMod q) (y ^ 2 - n)) (fun y => rfl), jac hq]
  have hiff : n = 0 ↔ 4 * e = c ^ 2 * a⁻¹ + d ^ 2 * b⁻¹ := by
    rw [hn, div_eq_zero_iff, or_iff_left hb]
    have : 4 * (c ^ 2 / (4 * a) + d ^ 2 / (4 * b) - e)
        = c ^ 2 * a⁻¹ + d ^ 2 * b⁻¹ - 4 * e := by
      field_simp
    constructor
    · intro h
      rw [h, mul_zero] at this
      exact (sub_eq_zero.1 this.symm).symm
    · intro h
      rw [h, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_left h4
  simp only [hiff, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  ring

lemma line (c d e : ZMod q) :
    (∑ w : ZMod q × ZMod q, if c * w.1 + d * w.2 + e = 0 then (1 : ℤ) else 0)
      = if c = 0 ∧ d = 0 then (if e = 0 then (q : ℤ) ^ 2 else 0) else q := by
  by_cases hc : c = 0
  · by_cases hd : d = 0
    · by_cases he : e = 0
      · simp [hc, hd, he, ZMod.card, sq]
      · simp [hc, hd, he]
    · rw [Fintype.sum_prod_type]
      simp only [hc, hd, zero_mul, zero_add, and_false, if_false]
      simp_rw [count_lin d e hd]
      simp [ZMod.card]
  · rw [Fintype.sum_prod_type_right]
    simp only [hc, false_and, if_false]
    simp_rw [add_assoc, count_lin c _ hc]
    simp [ZMod.card]

end count

/-- the quadratic polynomial attached to a vertex -/
def poly {U : Type} {q : ℕ} (h k : U → ZMod q) (p : U × (ZMod q × ZMod q) × ZMod q)
    (w : ZMod q × ZMod q) : ZMod q :=
  h p.1 * w.1 ^ 2 + k p.1 * w.2 ^ 2 + p.2.1.1 * w.1 + p.2.1.2 * w.2 + p.2.2

lemma kernel {U X : Type} [Fintype X] {q : ℕ} [Fact q.Prime] (c : U → X → ℝ) (h k : U → ZMod q)
    (p r : U × (ZMod q × ZMod q) × ZMod q) :
    ∑ j : X × (ZMod q × ZMod q) × ZMod q,
      (c p.1 j.1 * ((if poly h k p j.2.1 = j.2.2 then 1 else 0) - 1 / q)) *
      (c r.1 j.1 * ((if poly h k r j.2.1 = j.2.2 then 1 else 0) - 1 / q))
    = ip (c p.1) (c r.1) *
      (((∑ w : ZMod q × ZMod q, if poly h k p w - poly h k r w = 0 then (1 : ℤ) else 0 : ℤ) : ℝ) - q) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have h1 : ∀ s t : ZMod q, ∑ a : ZMod q, ((if s = a then (1 : ℝ) else 0) - 1 / q) *
      ((if t = a then (1 : ℝ) else 0) - 1 / q) = (if s - t = 0 then 1 else 0) - 1 / q := by
    intro s t
    have : ∀ a : ZMod q, ((if s = a then (1 : ℝ) else 0) - 1 / q) *
      ((if t = a then (1 : ℝ) else 0) - 1 / q) = (if s = a then (if t = a then (1 : ℝ) else 0) else 0)
        - (1 / q) * (if s = a then (1 : ℝ) else 0) - (1 / q) * (if t = a then (1 : ℝ) else 0)
        + 1 / q * (1 / q) := by
      intro a
      split_ifs <;> ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    have e1 : (if t = s then (1 : ℝ) else 0) = if s - t = 0 then 1 else 0 := by
      by_cases hst : t = s
      · subst hst; simp
      · rw [if_neg hst, if_neg (sub_ne_zero.2 (Ne.symm hst))]
    rw [e1]
    field_simp
    ring
  rw [ip, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  have h2 : ∀ w : ZMod q × ZMod q, ∑ a : ZMod q,
      (c p.1 x * ((if poly h k p w = a then 1 else 0) - 1 / q)) *
      (c r.1 x * ((if poly h k r w = a then 1 else 0) - 1 / q))
      = c p.1 x * c r.1 x * ((if poly h k p w - poly h k r w = 0 then 1 else 0) - 1 / q) := by
    intro w
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  simp only [h2]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  congr 2
  · push_cast
    rfl
  · simp [ZMod.card]

lemma pointwise {U X : Type} [Fintype U] [DecidableEq U] [Fintype X] (c : U → X → ℝ) (s q : ℕ)
    [Fact q.Prime] (h k : U → ZMod q) (hq : q % 4 = 1)
    (hs : ∀ u, ip (c u) (c u) = s)
    (hv : ∀ u v, u ≠ v → ip (c u) (c v) = 0 ∨ ip (c u) (c v) = 1 ∨ ip (c u) (c v) = -1)
    (hc : ∀ u v, u ≠ v → ip (c u) (c v) ≠ 0 → h u ≠ h v ∧ k u ≠ k v ∧
      (quadraticChar (ZMod q) ((h u - h v) * (k u - k v)) : ℝ) = ip (c u) (c v))
    (p r : U × (ZMod q × ZMod q) × ZMod q) [Decidable (Cross c h k p r)] :
    ip (c p.1) (c r.1) *
      (((∑ w : ZMod q × ZMod q, if poly h k p w - poly h k r w = 0 then (1 : ℤ) else 0 : ℤ) : ℝ) - q)
      + ip (c p.1) (c r.1) ^ 2 + s * q * (if (p.1, p.2.1) = (r.1, r.2.1) then 1 else 0)
    = q * (if Cross c h k p r then 1 else 0) + s ^ 2 * (if p.1 = r.1 then 1 else 0)
      + s * q ^ 2 * (if p = r then 1 else 0) := by
  obtain ⟨u, ⟨y1, y2⟩, z⟩ := p
  obtain ⟨v, ⟨y1', y2'⟩, z'⟩ := r
  by_cases huv : u = v
  · subst huv
    have hnc : ¬ Cross c h k (u, (y1, y2), z) (u, (y1', y2'), z') := fun hh => hh.1 rfl
    have e1 : ∀ w : ZMod q × ZMod q, poly h k (u, (y1, y2), z) w - poly h k (u, (y1', y2'), z') w
        = (y1 - y1') * w.1 + (y2 - y2') * w.2 + (z - z') := by
      intro w; simp only [poly]; ring
    simp only [e1, line, hnc, if_false, hs, if_true, Prod.mk.injEq, true_and, sub_eq_zero]
    by_cases hy : y1 = y1' ∧ y2 = y2'
    · by_cases hz : z = z'
      · simp [hy, hz]; ring
      · simp [hy, hz]
    · simp [hy]
  · have hpr : ¬ ((u, (y1, y2), z) = (v, (y1', y2'), z')) := by
      intro hh; exact huv (congrArg Prod.fst hh)
    have hpr' : ¬ ((u, (y1, y2)) = (v, (y1', y2'))) := by
      intro hh; exact huv (congrArg Prod.fst hh)
    simp only [hpr, hpr', huv, if_false, mul_zero, add_zero]
    by_cases hK : ip (c u) (c v) = 0
    · have hnc : ¬ Cross c h k (u, (y1, y2), z) (v, (y1', y2'), z') := fun hh => hh.2.1 hK
      simp [hK, hnc]
    · obtain ⟨hh, hk, hchi⟩ := hc u v huv hK
      have e1 : ∀ w : ZMod q × ZMod q, poly h k (u, (y1, y2), z) w - poly h k (v, (y1', y2'), z') w
        = (h u - h v) * w.1 ^ 2 + (k u - k v) * w.2 ^ 2
          + (y1 - y1') * w.1 + (y2 - y2') * w.2 + (z - z') := by
        intro w; simp only [poly]; ring
      simp only [e1]
      rw [conic hq _ _ _ _ _ (sub_ne_zero.2 hh) (sub_ne_zero.2 hk)]
      have hiff : Cross c h k (u, (y1, y2), z) (v, (y1', y2'), z') ↔
          4 * (z - z') = (y1 - y1') ^ 2 * (h u - h v)⁻¹ + (y2 - y2') ^ 2 * (k u - k v)⁻¹ :=
        ⟨fun hh => hh.2.2, fun hh => ⟨huv, hK, hh⟩⟩
      have hsq : ip (c u) (c v) ^ 2 = 1 := by
        rcases hv u v huv with h0 | h0 | h0
        · exact absurd h0 hK
        · rw [h0]; norm_num
        · rw [h0]; norm_num
      by_cases hC : 4 * (z - z') = (y1 - y1') ^ 2 * (h u - h v)⁻¹ + (y2 - y2') ^ 2 * (k u - k v)⁻¹
      · rw [if_pos hC, if_pos (hiff.2 hC)]
        push_cast
        rw [hchi]
        linear_combination (q : ℝ) * hsq
      · rw [if_neg hC, if_neg (fun hh => hC (hiff.1 hh))]
        push_cast
        rw [hchi]
        ring

theorem crossBound : CrossBound := by
  intro U X _ _ _ c s q _ h k hs1 hq hs hv hc f
  classical
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  let V := U × (ZMod q × ZMod q) × ZMod q
  have hA : 0 ≤ ∑ p : V, ∑ r : V, f p * f r * (ip (c p.1) (c r.1) *
      (((∑ w : ZMod q × ZMod q, if poly h k p w - poly h k r w = 0 then (1 : ℤ) else 0 : ℤ) : ℝ) - q)) := by
    simp_rw [← kernel]
    rw [psd]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hB : 0 ≤ ∑ p : V, ∑ r : V, f p * f r * ip (c p.1) (c r.1) ^ 2 := by
    have : ∀ p r : V, ip (c p.1) (c r.1) ^ 2
        = ∑ j : X × X, (c p.1 j.1 * c p.1 j.2) * (c r.1 j.1 * c r.1 j.2) := by
      intro p r
      rw [sq, ip, Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    simp_rw [this]
    rw [psd (V := V) f (fun p (j : X × X) => c p.1 j.1 * c p.1 j.2)]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hI : ∀ {J : Type} [Fintype J] [DecidableEq J] (g : V → J), ∑ p : V, ∑ r : V, f p * f r *
      (if g p = g r then (1 : ℝ) else 0) = ∑ j : J, (∑ p, f p * (if g p = j then 1 else 0)) ^ 2 := by
    intro J _ _ g
    rw [← psd]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    congr 1
    simp [eq_comm]
  have hC : 0 ≤ ∑ p : V, ∑ r : V, f p * f r *
      (if (p.1, p.2.1) = (r.1, r.2.1) then (1 : ℝ) else 0) := by
    rw [hI (fun p : V => (p.1, p.2.1))]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hD : ∑ p : V, ∑ r : V, f p * f r * (if p.1 = r.1 then (1 : ℝ) else 0)
      = ∑ u, (∑ w, f (u, w)) ^ 2 := by
    rw [hI (fun p : V => p.1)]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have hE : ∑ p : V, ∑ r : V, f p * f r * (if p = r then (1 : ℝ) else 0) = ∑ p, f p ^ 2 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p]
    · simp [sq]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have hF : ∑ p : V, ∑ r : V, f p * f r * (if Cross c h k p r then (1 : ℝ) else 0)
      = ∑ p, ∑ r, (if Cross c h k p r then f p * f r else 0) := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    simp
  have key : (∑ p : V, ∑ r : V, f p * f r * (ip (c p.1) (c r.1) *
      (((∑ w : ZMod q × ZMod q, if poly h k p w - poly h k r w = 0 then (1 : ℤ) else 0 : ℤ) : ℝ) - q)))
      + (∑ p : V, ∑ r : V, f p * f r * ip (c p.1) (c r.1) ^ 2)
      + s * q * (∑ p : V, ∑ r : V, f p * f r *
        (if (p.1, p.2.1) = (r.1, r.2.1) then (1 : ℝ) else 0))
      = q * (∑ p : V, ∑ r : V, f p * f r * (if Cross c h k p r then (1 : ℝ) else 0))
      + s ^ 2 * (∑ p : V, ∑ r : V, f p * f r * (if p.1 = r.1 then (1 : ℝ) else 0))
      + s * q ^ 2 * (∑ p : V, ∑ r : V, f p * f r * (if p = r then (1 : ℝ) else 0)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    have := pointwise c s q h k hq hs hv hc p r
    linear_combination (f p * f r) * this
  rw [hD, hE, hF] at key
  have hsq : (0 : ℝ) ≤ s * q := by positivity
  have h3 := mul_nonneg hsq hC
  have h4 : 0 ≤ q * (∑ p, ∑ r, (if Cross c h k p r then f p * f r else 0))
      + s ^ 2 * (∑ u, (∑ w, f (u, w)) ^ 2) + s * q ^ 2 * ∑ p, f p ^ 2 := by
    rw [← key]
    linarith
  have h5 : 0 ≤ (q * (∑ p, ∑ r, (if Cross c h k p r then f p * f r else 0))
      + s ^ 2 * (∑ u, (∑ w, f (u, w)) ^ 2) + s * q ^ 2 * ∑ p, f p ^ 2) / q :=
    div_nonneg h4 hq0.le
  have h6 : (q * (∑ p, ∑ r, (if Cross c h k p r then f p * f r else 0))
      + s ^ 2 * (∑ u, (∑ w, f (u, w)) ^ 2) + s * q ^ 2 * ∑ p, f p ^ 2) / q
      = (∑ p, ∑ r, (if Cross c h k p r then f p * f r else 0))
      + (s ^ 2 / q : ℝ) * (∑ u, (∑ w, f (u, w)) ^ 2) + (s * q : ℝ) * ∑ p, f p ^ 2 := by
    field_simp
  rw [h6] at h5
  linarith



lemma exists_residue (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (e : ℤ) (he : e = 1 ∨ e = -1) :
    ∃ r : ℕ, jacobiSym r p = e := by
  have : Fact p.Prime := ⟨hp⟩
  rcases he with rfl | rfl
  · exact ⟨1, by simp⟩
  · obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by
      rw [ZMod.ringChar_zmod_n]; exact hp2)
    refine ⟨a.val, ?_⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
    simpa using ha

lemma exists_prime (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ε : ℕ → ℤ)
    (hε : ∀ p, ε p = 1 ∨ ε p = -1) (N : ℕ) :
    ∃ q : ℕ, q.Prime ∧ N < q ∧ q % 8 = 1 ∧ ∀ p ∈ P, jacobiSym p q = ε p := by
  have h1 : ∀ p : ℕ, ∃ r : ℕ, p.Prime ∧ p ≠ 2 → jacobiSym r p = ε p := by
    intro p
    by_cases h : p.Prime ∧ p ≠ 2
    · obtain ⟨r, hr⟩ := exists_residue p h.1 h.2 _ (hε p)
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose r hr using h1
  let s : ℕ → ℕ := fun i => if i = 2 then 8 else i
  let a : ℕ → ℕ := fun i => if i = 2 then 1 else r i
  have hs2 : s 2 = 8 := by simp [s]
  have hsp : ∀ p, p ≠ 2 → s p = p := fun p hp => by simp [s, hp]
  have hpr : ∀ i ∈ insert 2 P, i.Prime := by
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact Nat.prime_two
    · exact (hP i hi).1
  have hs0 : ∀ i ∈ insert 2 P, s i ≠ 0 := by
    intro i hi
    by_cases h : i = 2
    · subst h; rw [hs2]; norm_num
    · rw [hsp i h]; exact (hpr i hi).ne_zero
  have hform : ∀ i, ∃ n, s i = i ^ n := by
    intro i
    by_cases h : i = 2
    · subst h; exact ⟨3, by rw [hs2]; norm_num⟩
    · exact ⟨1, by rw [hsp i h, pow_one]⟩
  have hcop : Set.Pairwise (↑(insert 2 P) : Set ℕ) (Function.onFun Nat.Coprime s) := by
    intro i hi j hj hij
    obtain ⟨n, hn⟩ := hform i
    obtain ⟨m, hm⟩ := hform j
    show Nat.Coprime (s i) (s j)
    rw [hn, hm]
    exact Nat.Coprime.pow _ _
      ((Nat.coprime_primes (hpr i (by exact_mod_cast hi)) (hpr j (by exact_mod_cast hj))).2 hij)
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a s (insert 2 P) hs0 hcop
  have hk2 : k % 8 = 1 := by
    have := hk 2 (Finset.mem_insert_self _ _)
    rw [hs2] at this
    simpa [a, Nat.ModEq] using this
  have hkp : ∀ p ∈ P, jacobiSym k p = ε p := by
    intro p hp
    have h := hk p (Finset.mem_insert_of_mem hp)
    rw [hsp p (hP p hp).2] at h
    have ha : a p = r p := by simp [a, (hP p hp).2]
    rw [ha] at h
    rw [← hr p (hP p hp), jacobiSym.mod_left, jacobiSym.mod_left (r p : ℤ)]
    congr 1
    exact_mod_cast h
  have hkM : k.Coprime (∏ i ∈ insert 2 P, s i) := by
    apply Nat.Coprime.prod_right
    intro i hi
    by_cases h : i = 2
    · subst h
      rw [hs2, show 8 = 2 ^ 3 by norm_num]
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_two_right, Nat.odd_iff]
      omega
    · rw [hsp i h]
      have hiP : i ∈ P := (Finset.mem_insert.1 hi).resolve_left h
      have h0 : jacobiSym k i ≠ 0 := by
        rw [hkp i hiP]
        rcases hε i with h | h <;> rw [h] <;> norm_num
      have : NeZero i := ⟨(hP i hiP).1.ne_zero⟩
      have h9 : (k : ℤ).gcd i = 1 := by
        by_contra hne
        exact h0 (jacobiSym.eq_zero_iff_not_coprime.2 hne)
      simpa [Int.gcd_natCast_natCast] using h9
  have hM0 : (∏ i ∈ insert 2 P, s i) ≠ 0 := Finset.prod_ne_zero_iff.2 hs0
  obtain ⟨q, hqN, hqp, hqk⟩ := Nat.forall_exists_prime_gt_and_modEq N hM0 hkM
  have hq8 : q % 8 = 1 := by
    have h := hqk.of_dvd (Finset.dvd_prod_of_mem s (Finset.mem_insert_self 2 P))
    rw [hs2] at h
    have h' : q % 8 = k % 8 := h
    omega
  refine ⟨q, hqp, hqN, hq8, ?_⟩
  intro p hp
  have hodd : Odd p := (hP p hp).1.odd_of_ne_two (hP p hp).2
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' hodd (by omega), ← hkp p hp]
  have h := hqk.of_dvd (Finset.dvd_prod_of_mem s (Finset.mem_insert_of_mem hp))
  rw [hsp p (hP p hp).2] at h
  rw [jacobiSym.mod_left, jacobiSym.mod_left (k : ℤ)]
  congr 1
  exact_mod_cast h

lemma jac_one_nat (q : ℕ) (m : ℕ) (hm : m ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → jacobiSym p q = 1) : jacobiSym m q = 1 := by
  induction m using induction_on_primes with
  | zero => exact absurd rfl hm
  | one => simp
  | prime_mul p a hp ih =>
    have ha : a ≠ 0 := right_ne_zero_of_mul hm
    push_cast
    rw [jacobiSym.mul_left, h p hp (dvd_mul_right _ _), ih ha
      (fun p' hp' hd => h p' hp' (dvd_mul_of_dvd_right hd _)), one_mul]

lemma jac_one_int (q : ℕ) (hq : q % 8 = 1) (m : ℤ) (hm : m ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ m → jacobiSym p q = 1) : jacobiSym m q = 1 := by
  have hodd : Odd q := Nat.odd_iff.2 (by omega)
  have h8 : ((q : ℕ) : ZMod 8) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' q 1 8).2 (by omega)
    simpa using this
  have h2 : jacobiSym (2 : ℕ) q = 1 := by
    have := jacobiSym.at_two hodd
    rw [h8, map_one] at this
    exact_mod_cast this
  have hn : jacobiSym (m.natAbs : ℤ) q = 1 := by
    apply jac_one_nat q _ (Int.natAbs_ne_zero.2 hm)
    intro p hp hd
    by_cases hp2 : p = 2
    · subst hp2; exact h2
    · exact h p hp hp2 (Int.natCast_dvd.2 hd)
  rcases Int.natAbs_eq m with hh | hh
  · rw [hh]; exact hn
  · rw [hh, jacobiSym.neg _ hodd, hn, mul_one, ZMod.χ₄_nat_one_mod_four (by omega)]

lemma exists_points (n : ℕ) (U : Type) [Fintype U] [DecidableEq U] (i : U → ℕ)
    (hi : Function.Injective i) (hin : ∀ u, i u < n) (l : U × U → ℕ)
    (hlp : ∀ e, (l e).Prime) (hln : ∀ e, n < l e) (hli : Function.Injective l) :
    ∃ H : U → ℕ, ∀ u v, i u < i v → ∃ E : ℤ,
      ((H v : ℤ) - H u) * ((i v : ℤ) - i u) = l (u, v) * E ∧ E ≠ 0 ∧ ∀ e, ¬ (l e : ℤ) ∣ E := by
  have hex : ∀ w : U, ∃ m : ℕ, ∀ e : U × U,
      m ≡ (if i e.1 < i e.2 ∧ w = e.2 then i e.1 + l e else i w) [MOD l e ^ 2] := by
    intro w
    obtain ⟨m, hm⟩ := Nat.chineseRemainderOfFinset
      (fun e : U × U => if i e.1 < i e.2 ∧ w = e.2 then i e.1 + l e else i w)
      (fun e => l e ^ 2) Finset.univ (fun e _ => pow_ne_zero _ (hlp e).ne_zero) (by
        intro e _ e' _ hee
        show Nat.Coprime (l e ^ 2) (l e' ^ 2)
        exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hlp e) (hlp e')).2 (fun hh => hee (hli hh))))
    exact ⟨m, fun e => hm e (Finset.mem_univ _)⟩
  choose H hH using hex
  refine ⟨H, fun u v huv => ?_⟩
  have hprime : ∀ e, Prime (l e : ℤ) := fun e => Nat.prime_iff_prime_int.1 (hlp e)
  -- small differences are not divisible
  have hsmall : ∀ e, ∀ a b : ℕ, a < n → b < n → a ≠ b → ¬ (l e : ℤ) ∣ (a : ℤ) - b := by
    intro e a b ha hb hab hd
    have h1 := hln e
    have h2 : (a : ℤ) - b = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hd
      rw [abs_lt]
      constructor <;> omega
    omega
  have hmodl : ∀ w e, ∃ t : ℤ, (H w : ℤ) =
      (if i e.1 < i e.2 ∧ w = e.2 then (i e.1 : ℤ) + l e else i w) + (l e : ℤ) ^ 2 * t := by
    intro w e
    have h1 := (Nat.modEq_iff_dvd.1 (hH w e).symm)
    obtain ⟨t, ht⟩ := h1
    refine ⟨t, ?_⟩
    push_cast at ht
    split_ifs at ht ⊢ <;> linarith
  obtain ⟨t1, ht1⟩ := hmodl v (u, v)
  obtain ⟨t2, ht2⟩ := hmodl u (u, v)
  have huv' : u ≠ v := fun h => by subst h; exact lt_irrefl _ huv
  rw [if_pos ⟨huv, rfl⟩] at ht1
  rw [if_neg (fun h => huv' h.2)] at ht2
  have hD : (H v : ℤ) - H u = l (u, v) * (1 + l (u, v) * (t1 - t2)) := by
    rw [ht1, ht2]; ring
  have hsm := fun e => hsmall e (i v) (i u) (hin v) (hin u) (by omega)
  have hE : ∀ e, ¬ (l e : ℤ) ∣ (1 + l (u, v) * (t1 - t2)) * ((i v : ℤ) - i u) := by
    intro e hd
    rcases (hprime e).dvd_or_dvd hd with hd | hd
    · by_cases he : e = (u, v)
      · subst he
        have : (l (u, v) : ℤ) ∣ 1 := by
          have h3 := dvd_sub hd (dvd_mul_right (l (u, v) : ℤ) (t1 - t2))
          simpa using h3
        exact (hprime (u, v)).not_isUnit (isUnit_of_dvd_one this)
      · have hd2 : (l e : ℤ) ∣ (H v : ℤ) - H u := by
          rw [hD]; exact dvd_mul_of_dvd_right hd _
        obtain ⟨a, b⟩ := e
        obtain ⟨t3, ht3⟩ := hmodl v (a, b)
        obtain ⟨t4, ht4⟩ := hmodl u (a, b)
        simp only at ht3 ht4
        have h5 : ∀ x y : ℕ, x < n → y < n → x ≠ y → ∀ z : ℤ,
            (H v : ℤ) - H u = (x : ℤ) - y + l (a, b) * z → False := by
          intro x y hx hy hxy z hz
          rw [hz] at hd2
          exact hsmall (a, b) x y hx hy hxy ((dvd_add_left (dvd_mul_right _ _)).1 hd2)
        by_cases hab : i a < i b
        · by_cases hvb : v = b
          · have hub : u ≠ b := fun h => huv' (h.trans hvb.symm)
            have hau : a ≠ u := fun h => he (by rw [h, hvb])
            rw [if_pos ⟨hab, hvb⟩] at ht3
            rw [if_neg (fun h => hub h.2)] at ht4
            exact h5 (i a) (i u) (hin a) (hin u) (fun h => hau (hi h))
              (1 + l (a, b) * (t3 - t4)) (by rw [ht3, ht4]; ring)
          · rw [if_neg (fun h => hvb h.2)] at ht3
            by_cases hub : u = b
            · rw [if_pos ⟨hab, hub⟩] at ht4
              have : i u = i b := by rw [hub]
              exact h5 (i v) (i a) (hin v) (hin a) (by omega)
                (-1 + l (a, b) * (t3 - t4)) (by rw [ht3, ht4]; ring)
            · rw [if_neg (fun h => hub h.2)] at ht4
              exact h5 (i v) (i u) (hin v) (hin u) (by omega)
                (l (a, b) * (t3 - t4)) (by rw [ht3, ht4]; ring)
        · rw [if_neg (fun h => hab h.1)] at ht3 ht4
          exact h5 (i v) (i u) (hin v) (hin u) (by omega)
            (l (a, b) * (t3 - t4)) (by rw [ht3, ht4]; ring)
    · exact hsm e hd
  refine ⟨(1 + l (u, v) * (t1 - t2)) * ((i v : ℤ) - i u), by rw [hD]; ring, ?_, hE⟩
  intro h0
  apply hE (u, v)
  rw [h0]
  exact dvd_zero _

lemma exists_labels (E : Type) [Fintype E] (n : ℕ) :
    ∃ l : E → ℕ, (∀ e, (l e).Prime) ∧ (∀ e, n < l e) ∧ Function.Injective l := by
  have hinf : {p : ℕ | p.Prime ∧ n < p}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (a + n + 1)
    exact ⟨p, ⟨hpp, by omega⟩, by omega⟩
  let g := hinf.natEmbedding
  refine ⟨fun e => g (Fintype.equivFin E e), fun e => (g _).2.1, fun e => (g _).2.2, ?_⟩
  intro e e' h
  have h1 := g.injective (Subtype.ext h)
  exact (Fintype.equivFin E).injective (Fin.ext h1)

theorem signs : Signs := by
  intro U _ _ σ hsym hσ N
  let i : U → ℕ := fun u => Fintype.equivFin U u
  have hi : Function.Injective i := fun u v h => (Fintype.equivFin U).injective (Fin.ext h)
  have hin : ∀ u, i u < Fintype.card U + 2 := fun u => by
    have := (Fintype.equivFin U u).2
    show ((Fintype.equivFin U u : Fin _) : ℕ) < _
    omega
  obtain ⟨l, hlp, hln, hli⟩ := exists_labels (U × U) (Fintype.card U + 2)
  obtain ⟨H, hH⟩ := exists_points _ U i hi hin l hlp hln hli
  have hE' : ∀ u v, ∃ E : ℤ, i u < i v →
      ((H v : ℤ) - H u) * ((i v : ℤ) - i u) = l (u, v) * E ∧ E ≠ 0 ∧ ∀ e, ¬ (l e : ℤ) ∣ E := by
    intro u v
    by_cases h : i u < i v
    · obtain ⟨E, hE⟩ := hH u v h
      exact ⟨E, fun _ => hE⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose E hE using hE'
  let ε : ℕ → ℤ := Function.extend l (fun e => σ e.1 e.2) (fun _ => 1)
  have hε : ∀ p, ε p = 1 ∨ ε p = -1 := by
    intro p
    by_cases h : ∃ e, l e = p
    · obtain ⟨e, rfl⟩ := h
      have : ε (l e) = σ e.1 e.2 := hli.extend_apply _ _ e
      rw [this]
      exact hσ _ _
    · left
      exact Function.extend_apply' _ _ _ h
  let P : Finset ℕ := (Finset.univ.image l) ∪
    (Finset.univ.biUnion fun e : U × U => (E e.1 e.2).natAbs.primeFactors).erase 2
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hp
      refine ⟨hlp e, ?_⟩
      have := hln e
      omega
    · obtain ⟨h2, hp⟩ := Finset.mem_erase.1 hp
      obtain ⟨e, _, he⟩ := Finset.mem_biUnion.1 hp
      exact ⟨Nat.prime_of_mem_primeFactors he, h2⟩
  obtain ⟨q, hqp, hqN, hq8, hqP⟩ := exists_prime P hP ε hε N
  have : Fact q.Prime := ⟨hqp⟩
  have hmain : ∀ u v, i u < i v →
      quadraticChar (ZMod q) (((H u : ZMod q) - H v) * ((i u : ZMod q) - i v)) = σ u v := by
    intro u v huv
    obtain ⟨h1, h2, h3⟩ := hE u v huv
    have hcast : ((H u : ZMod q) - H v) * ((i u : ZMod q) - i v)
        = ((((H v : ℤ) - H u) * ((i v : ℤ) - i u) : ℤ) : ZMod q) := by
      push_cast; ring
    rw [hcast]
    change legendreSym q _ = _
    rw [jacobiSym.legendreSym.to_jacobiSym, h1, jacobiSym.mul_left,
      jac_one_int q hq8 _ h2 ?_, mul_one,
      hqP _ (Finset.mem_union_left _ (Finset.mem_image_of_mem l (Finset.mem_univ (u, v))))]
    · exact hli.extend_apply _ _ (u, v)
    · intro p hp hp2 hd
      rw [hqP p (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hp2, Finset.mem_biUnion.2
        ⟨(u, v), Finset.mem_univ _, Nat.mem_primeFactors.2
          ⟨hp, Int.natCast_dvd.1 hd, Int.natAbs_ne_zero.2 h2⟩⟩⟩))]
      apply Function.extend_apply'
      rintro ⟨e, rfl⟩
      exact h3 e hd
  have hall : ∀ u v, u ≠ v →
      quadraticChar (ZMod q) (((H u : ZMod q) - H v) * ((i u : ZMod q) - i v)) = σ u v := by
    intro u v huv
    rcases lt_or_gt_of_ne (fun h => huv (hi h)) with h | h
    · exact hmain u v h
    · rw [hsym u v, ← hmain v u h]
      congr 1
      ring
  refine ⟨q, ⟨hqp⟩, hqN, by omega, fun u => (H u : ZMod q), fun u => (i u : ZMod q), ?_⟩
  intro u v huv
  have h := hall u v huv
  have hne : ((H u : ZMod q) - H v) * ((i u : ZMod q) - i v) ≠ 0 := by
    intro h0
    rw [h0, quadraticChar_zero] at h
    rcases hσ u v with h' | h' <;> rw [h'] at h <;> norm_num at h
  exact ⟨sub_ne_zero.1 (left_ne_zero_of_mul hne), sub_ne_zero.1 (right_ne_zero_of_mul hne), h⟩



section FillProof

lemma avg_prod {E : Type} [Fintype E] [DecidableEq E] {q : ℕ} (hq : 0 < q) (T : Finset E)
    (g : E → Fin q → ℝ) :
    ∑ ω : E → Fin q, ∏ e ∈ T, g e (ω e) =
      (q : ℝ) ^ Fintype.card E * ∏ e ∈ T, ((∑ j, g e j) / q) := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have h1 : ∀ ω : E → Fin q, ∏ e ∈ T, g e (ω e) = ∏ e, (if e ∈ T then g e (ω e) else 1) := by
    intro ω
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  have h2 : ∏ e ∈ T, ((∑ j, g e j) / q) = ∏ e, (if e ∈ T then ((∑ j, g e j) / q) else 1) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [h2, Finset.sum_congr rfl (fun ω _ => h1 ω)]
  have h3 := Finset.prod_univ_sum (fun _ : E => (Finset.univ : Finset (Fin q)))
    (fun e j => if e ∈ T then g e j else (1 : ℝ))
  rw [Fintype.piFinset_univ] at h3
  rw [← h3, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases he : e ∈ T
  · simp only [he, if_true]
    field_simp
  · simp [he]

lemma avg_prod_le {E : Type} [Fintype E] [DecidableEq E] {q : ℕ} (hq : 0 < q) (T : Finset E)
    (g : E → Fin q → ℝ) (C : ℝ) (h0 : ∀ e ∈ T, ∀ j, 0 ≤ g e j)
    (hC : ∀ e ∈ T, ∑ j, g e j ≤ q * C) :
    ∑ ω : E → Fin q, ∏ e ∈ T, g e (ω e) ≤ (q : ℝ) ^ Fintype.card E * C ^ T.card := by
  have hq' : (0 : ℝ) < q := by positivity
  rw [avg_prod hq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod (fun e he => ?_) (fun e he => ?_)
  · exact div_nonneg (Finset.sum_nonneg fun j _ => h0 e he j) hq'.le
  · rw [div_le_iff₀ hq']
    linarith [hC e he]

/-- the indicator of the first a labels -/
noncomputable def lab (a : ℕ) {q : ℕ} (j : Fin q) : ℝ := if (j : ℕ) < a then 1 else 0

lemma sum_lab {q a : ℕ} (ha : a ≤ q) (φ : ℝ → ℝ) :
    ∑ j : Fin q, φ (lab a j) = a * φ 1 + (q - a) * φ 0 := by
  have h1 : ∀ j : Fin q, φ (lab a j) = if (j : ℕ) < a then φ 1 else φ 0 := by
    intro j; unfold lab; split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun j _ => h1 j,
    Fin.sum_univ_eq_sum_range (fun i => if i < a then φ 1 else φ 0) q]
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Finset.sum_range_add]
  rw [Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.1 hi))]
  have h2 : ∀ i ∈ Finset.range b, (if a + i < a then φ 1 else φ 0) = φ 0 := by
    intro i _; exact if_neg (by omega)
  rw [Finset.sum_congr rfl h2]
  simp

/-- nondiagonal pairs inside a finset -/
def epairs {X : Type} [DecidableEq X] (S : Finset X) : Finset (Sym2 X) :=
  S.offDiag.image fun p => s(p.1, p.2)

lemma sum_offDiag {X : Type} [DecidableEq X] (S : Finset X) (h : Sym2 X → ℝ) :
    ∑ p ∈ S.offDiag, h s(p.1, p.2) = 2 * ∑ e ∈ epairs S, h e := by
  rw [Finset.sum_comp h (fun p : X × X => s(p.1, p.2)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨⟨x, y⟩, hp, rfl⟩ := Finset.mem_image.1 he
  rw [Finset.mem_offDiag] at hp
  have hf : (S.offDiag.filter fun p : X × X => s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, Sym2.eq_iff]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hp, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨hp.2.1, hp.1, fun h => hp.2.2 h.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hc : ({(x, y), (y, x)} : Finset (X × X)).card = 2 := by
    rw [Finset.card_pair]
    intro h
    exact hp.2.2 (Prod.mk.inj h).1
  have hf' := congrArg Finset.card hf
  rw [hc] at hf'
  simp only at hf' ⊢
  rw [hf']
  simp

lemma two_card_epairs {X : Type} [DecidableEq X] (S : Finset X) :
    2 * ((epairs S).card : ℝ) = S.card * S.card - S.card := by
  have h := sum_offDiag S (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [← h, Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
  push_cast
  ring

lemma exp_step (q a : ℕ) (hq : 0 < q) (ha : a ≤ q) (t : ℝ) (ht : |t| ≤ 1) :
    ∑ j : Fin q, Real.exp (t * (lab a j - (a : ℝ) / q)) ≤ q * Real.exp (t ^ 2 * ((a : ℝ) / q)) := by
  have hq' : (0 : ℝ) < q := by positivity
  have ha' : (a : ℝ) ≤ q := by exact_mod_cast ha
  set p : ℝ := (a : ℝ) / q with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hq']; exact ha'
  have hap : (a : ℝ) = p * q := by rw [hp]; field_simp
  rw [sum_lab ha (fun x => Real.exp (t * (x - p)))]
  have hb : ∀ z : ℝ, |z| ≤ 1 → Real.exp z ≤ 1 + z + z ^ 2 := by
    intro z hz
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hz)).2
    linarith
  have h1 : Real.exp (t * (1 - p)) ≤ 1 + t * (1 - p) + (t * (1 - p)) ^ 2 := by
    apply hb
    rw [abs_mul]
    exact mul_le_one₀ ht (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
  have h2 : Real.exp (t * (0 - p)) ≤ 1 + t * (0 - p) + (t * (0 - p)) ^ 2 := by
    apply hb
    rw [abs_mul]
    exact mul_le_one₀ ht (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
  have h3 : 1 + t ^ 2 * p ≤ Real.exp (t ^ 2 * p) := by
    have := Real.add_one_le_exp (t ^ 2 * p); linarith
  calc (a : ℝ) * Real.exp (t * (1 - p)) + (q - a) * Real.exp (t * (0 - p))
      ≤ a * (1 + t * (1 - p) + (t * (1 - p)) ^ 2) + (q - a) * (1 + t * (0 - p) + (t * (0 - p)) ^ 2) := by
        refine add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_mul_of_nonneg_left h2 (by linarith))
    _ = q * (1 + t ^ 2 * p * (1 - p)) := by rw [hap]; ring
    _ ≤ q * (1 + t ^ 2 * p) := by
        refine mul_le_mul_of_nonneg_left ?_ hq'.le
        nlinarith [mul_nonneg (sq_nonneg t) (mul_nonneg hp0 hp0)]
    _ ≤ q * Real.exp (t ^ 2 * p) := mul_le_mul_of_nonneg_left h3 hq'.le

/-- product of the two signs of a pair -/
def ff {X : Type} (f : X → ℝ) : Sym2 X → ℝ :=
  Sym2.lift ⟨fun x y => f x * f y, fun _ _ => mul_comm _ _⟩

lemma ff_abs {X : Type} (f : X → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) (e : Sym2 X) : |ff f e| = 1 := by
  induction e using Sym2.ind with
  | _ x y =>
    show |f x * f y| = 1
    rcases hf x with h | h <;> rcases hf y with h' | h' <;> rw [h, h'] <;> norm_num

variable {X : Type} [Fintype X] [DecidableEq X]

/-- signs: expected exponential -/
lemma sign_avg {q s : ℕ} (hs : 1 ≤ s) (hq : 2 ≤ q) (hsq : s ^ 2 ≤ q)
    (hX : Fintype.card X = q ^ 3) (f : X → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ∑ ω : Sym2 X → Fin q, Real.exp ((∑ e ∈ epairs Finset.univ,
        (-(2 / (s * q : ℝ)) * ff f e) * (lab (s ^ 2) (ω e) - ((s ^ 2 : ℕ) : ℝ) / q)) - 7 * q ^ 3) ≤
      (q : ℝ) ^ Fintype.card (Sym2 X) * Real.exp (-(5 * q ^ 3)) := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hsq2 : (2 : ℝ) ≤ s * q := by nlinarith
  have hl : 2 / (s * q : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hsq2
  have hl0 : 0 ≤ 2 / (s * q : ℝ) := by positivity
  have habs : ∀ e : Sym2 X, |-(2 / (s * q : ℝ)) * ff f e| = 2 / (s * q : ℝ) := by
    intro e
    rw [abs_mul, ff_abs f hf, mul_one, abs_neg, abs_of_nonneg hl0]
  have key := avg_prod_le (E := Sym2 X) (q := q) (by omega) (epairs Finset.univ)
    (fun e j => Real.exp ((-(2 / (s * q : ℝ)) * ff f e) * (lab (s ^ 2) j - ((s ^ 2 : ℕ) : ℝ) / q)))
    (Real.exp ((2 / (s * q : ℝ)) ^ 2 * (((s ^ 2 : ℕ) : ℝ) / q)))
    (fun e _ j => (Real.exp_pos _).le)
    (fun e _ => by
      have := exp_step q (s ^ 2) (by omega) hsq _ ((habs e).le.trans hl)
      rwa [← sq_abs, habs e] at this)
  have hcard := two_card_epairs (Finset.univ : Finset X)
  rw [Finset.card_univ, hX] at hcard
  push_cast at hcard
  calc _ = (∑ ω : Sym2 X → Fin q, ∏ e ∈ epairs Finset.univ,
        Real.exp ((-(2 / (s * q : ℝ)) * ff f e) * (lab (s ^ 2) (ω e) - ((s ^ 2 : ℕ) : ℝ) / q))) *
          Real.exp (-(7 * q ^ 3)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← Real.exp_sum, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ ((q : ℝ) ^ Fintype.card (Sym2 X) * Real.exp ((2 / (s * q : ℝ)) ^ 2 * (((s ^ 2 : ℕ) : ℝ) / q)) ^
          (epairs (Finset.univ : Finset X)).card) * Real.exp (-(7 * q ^ 3)) :=
        mul_le_mul_of_nonneg_right key (Real.exp_pos _).le
    _ ≤ _ := by
        rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have h1 : (2 / (s * q : ℝ)) ^ 2 * (((s ^ 2 : ℕ) : ℝ) / q) = 4 / q ^ 3 := by
          push_cast; field_simp; norm_num
        rw [h1]
        have h2 : ((epairs (Finset.univ : Finset X)).card : ℝ) ≤ q ^ 3 * q ^ 3 / 2 := by
          have : (0 : ℝ) ≤ q ^ 3 := by positivity
          linarith
        have h3 : ((epairs (Finset.univ : Finset X)).card : ℝ) * (4 / q ^ 3) ≤
            q ^ 3 * q ^ 3 / 2 * (4 / q ^ 3) := mul_le_mul_of_nonneg_right h2 (by positivity)
        have h4 : (q : ℝ) ^ 3 * q ^ 3 / 2 * (4 / q ^ 3) = 2 * q ^ 3 := by field_simp; norm_num
        linarith

/-- pairs at a vertex -/
def vstar (x : X) : Finset (Sym2 X) := (Finset.univ.erase x).image fun y => s(x, y)

lemma deg_avg {q s : ℕ} (hq : 2 ≤ q) (hsq : s ^ 2 ≤ q) (hX : Fintype.card X = q ^ 3) (x : X) :
    ∑ ω : Sym2 X → Fin q, Real.exp ((∑ e ∈ vstar x, lab (s ^ 2) (ω e)) - 3 * s ^ 2 * q ^ 2) ≤
      (q : ℝ) ^ Fintype.card (Sym2 X) * Real.exp (-(s ^ 2 * q ^ 2 : ℝ)) := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hsq' : ((s ^ 2 : ℕ) : ℝ) ≤ q := by exact_mod_cast hsq
  have key := avg_prod_le (E := Sym2 X) (q := q) (by omega) (vstar x)
    (fun e j => Real.exp (lab (s ^ 2) j)) (Real.exp (2 * (((s ^ 2 : ℕ) : ℝ) / q)))
    (fun e _ j => (Real.exp_pos _).le)
    (fun e _ => by
      rw [sum_lab hsq Real.exp, Real.exp_zero]
      have h1 := Real.add_one_le_exp (2 * (((s ^ 2 : ℕ) : ℝ) / q))
      have h2 := mul_le_mul_of_nonneg_left h1 hq0.le
      have h3 : (q : ℝ) * (2 * (((s ^ 2 : ℕ) : ℝ) / q) + 1) = 2 * ((s ^ 2 : ℕ) : ℝ) + q := by
        field_simp
      have h4 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h5 : ((s ^ 2 : ℕ) : ℝ) * Real.exp 1 ≤ ((s ^ 2 : ℕ) : ℝ) * 3 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      linarith)
  have hcard : ((vstar x).card : ℝ) ≤ q ^ 3 := by
    have h1 : (vstar x).card ≤ Fintype.card X :=
      (Finset.card_image_le.trans (Finset.card_le_card (Finset.erase_subset _ _))).trans
        (Finset.card_univ).le
    rw [hX] at h1
    exact_mod_cast h1
  calc _ = (∑ ω : Sym2 X → Fin q, ∏ e ∈ vstar x, Real.exp (lab (s ^ 2) (ω e))) *
          Real.exp (-(3 * s ^ 2 * q ^ 2)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← Real.exp_sum, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_right key (Real.exp_pos _).le
    _ ≤ _ := by
        rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have h3 : ((vstar x).card : ℝ) * (2 * (((s ^ 2 : ℕ) : ℝ) / q)) ≤
            q ^ 3 * (2 * (((s ^ 2 : ℕ) : ℝ) / q)) := mul_le_mul_of_nonneg_right hcard (by positivity)
        have h4 : (q : ℝ) ^ 3 * (2 * (((s ^ 2 : ℕ) : ℝ) / q)) = 2 * s ^ 2 * q ^ 2 := by
          push_cast; field_simp
        linarith

lemma clique_avg {q s : ℕ} (hq : 2 ≤ q) (hsq : s ^ 2 ≤ q) (S : Finset X) (hS : S.card = 8) :
    ∑ ω : Sym2 X → Fin q, ∏ e ∈ epairs S, lab (s ^ 2) (ω e) ≤
      (q : ℝ) ^ Fintype.card (Sym2 X) * (((s ^ 2 : ℕ) : ℝ) / q) ^ 28 := by
  have hq0 : (0 : ℝ) < q := by positivity
  have h28 : (epairs S).card = 28 := by
    have := two_card_epairs S
    rw [hS] at this
    have h2 : ((epairs S).card : ℝ) = 28 := by push_cast at this; linarith
    exact_mod_cast h2
  rw [← h28]
  refine avg_prod_le (by omega) _ (fun e j => lab (s ^ 2) j) _ (fun e _ j => ?_) (fun e _ => ?_)
  · unfold lab; split_ifs <;> norm_num
  · have := sum_lab hsq (fun x => x)
    rw [this]
    apply le_of_eq
    field_simp
    ring

/-- the sign function of a labelling -/
def sg (b : X → Bool) (x : X) : ℝ := if b x then 1 else -1

lemma exists_good {q s : ℕ} (hs : 1 ≤ s) (hQ : 4 * s ^ 56 + 9 ≤ q) (hX : Fintype.card X = q ^ 3) :
    ∃ ω : Sym2 X → Fin q,
      (∀ b : X → Bool, (∑ e ∈ epairs Finset.univ, (-(2 / (s * q : ℝ)) * ff (sg b) e) *
        (lab (s ^ 2) (ω e) - ((s ^ 2 : ℕ) : ℝ) / q)) - 7 * q ^ 3 < 0) ∧
      (∀ x : X, (∑ e ∈ vstar x, lab (s ^ 2) (ω e)) - 3 * s ^ 2 * q ^ 2 < 0) ∧
      (∀ S : Finset X, S.card = 8 → ∏ e ∈ epairs S, lab (s ^ 2) (ω e) < 1) := by
  classical
  have hsq : s ^ 2 ≤ q := by
    have := Nat.pow_le_pow_right hs (show 2 ≤ 56 by norm_num)
    omega
  have hq2 : 2 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by positivity
  have hq9 : (9 : ℝ) ≤ q := by
    have : 9 ≤ q := by omega
    exact_mod_cast this
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  let A : (Sym2 X → Fin q) → (X → Bool) → ℝ := fun ω b =>
    Real.exp ((∑ e ∈ epairs Finset.univ, (-(2 / (s * q : ℝ)) * ff (sg b) e) *
        (lab (s ^ 2) (ω e) - ((s ^ 2 : ℕ) : ℝ) / q)) - 7 * q ^ 3)
  let D : (Sym2 X → Fin q) → X → ℝ := fun ω x =>
    Real.exp ((∑ e ∈ vstar x, lab (s ^ 2) (ω e)) - 3 * s ^ 2 * q ^ 2)
  let K : (Sym2 X → Fin q) → Finset X → ℝ := fun ω S => ∏ e ∈ epairs S, lab (s ^ 2) (ω e)
  let P8 : Finset (Finset X) := Finset.powersetCard 8 Finset.univ
  have hA0 : ∀ ω b, 0 ≤ A ω b := fun ω b => (Real.exp_pos _).le
  have hD0 : ∀ ω b, 0 ≤ D ω b := fun ω b => (Real.exp_pos _).le
  have hK0 : ∀ ω S, 0 ≤ K ω S := fun ω S => Finset.prod_nonneg fun e _ => by
    unfold lab; split_ifs <;> norm_num
  set M : ℝ := (q : ℝ) ^ Fintype.card (Sym2 X) with hM
  have hM0 : 0 < M := by positivity
  have hn1 : (1 : ℝ) ≤ q ^ 3 := one_le_pow₀ (by linarith)
  have h4 : Real.exp (-4) < 1 / 4 := by
    have h1 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num at h1 ⊢
    linarith
  have tA : ∑ ω, ∑ b, A ω b ≤ M * (1 / 4) := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _b : X → Bool, M * Real.exp (-(5 * q ^ 3)) :=
          Finset.sum_le_sum fun b _ => sign_avg hs hq2 hsq hX (sg b)
            (fun x => by unfold sg; split_ifs <;> simp)
      _ = M * ((2 : ℝ) ^ (q ^ 3) * Real.exp (-(5 * q ^ 3))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hX, Fintype.card_bool]
          simp only [nsmul_eq_mul]
          push_cast
          ring
      _ ≤ M * (1 / 4) := by
          refine mul_le_mul_of_nonneg_left ?_ hM0.le
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h3 : (2 : ℝ) ^ (q ^ 3) ≤ Real.exp ((q : ℝ) ^ 3) := by
            calc (2 : ℝ) ^ (q ^ 3) ≤ Real.exp 1 ^ (q ^ 3) := pow_le_pow_left₀ (by norm_num) h2 _
              _ = Real.exp ((q : ℝ) ^ 3) := by rw [← Real.exp_nat_mul]; push_cast; rw [mul_one]
          calc _ ≤ Real.exp ((q : ℝ) ^ 3) * Real.exp (-(5 * q ^ 3)) :=
                mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
            _ = Real.exp (-(4 * q ^ 3)) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
            _ ≤ 1 / 4 := h4.le
  have tD : ∑ ω, ∑ x, D ω x ≤ M * (1 / 4) := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _x : X, M * Real.exp (-(s ^ 2 * q ^ 2 : ℝ)) :=
          Finset.sum_le_sum fun x _ => deg_avg hq2 hsq hX x
      _ = M * ((q : ℝ) ^ 3 * Real.exp (-(s ^ 2 * q ^ 2 : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, hX]
          simp only [nsmul_eq_mul]
          push_cast
          ring
      _ ≤ M * (1 / 4) := by
          refine mul_le_mul_of_nonneg_left ?_ hM0.le
          have h1 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ (q : ℝ) ^ 2 by positivity)
          have h2 : Real.exp ((q : ℝ) ^ 2) ≤ Real.exp (s ^ 2 * q ^ 2 : ℝ) := by
            refine Real.exp_le_exp.2 ?_
            have : (1 : ℝ) ≤ s ^ 2 := one_le_pow₀ hs1
            nlinarith [sq_nonneg (q : ℝ)]
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          have h3 : (8 : ℝ) * q ^ 3 ≤ q * q ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          nlinarith [sq_nonneg (q : ℝ)]
  have tK : ∑ ω, ∑ S ∈ P8, K ω S ≤ M * (1 / 4) := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _S ∈ P8, M * (((s ^ 2 : ℕ) : ℝ) / q) ^ 28 :=
          Finset.sum_le_sum fun S hS => clique_avg hq2 hsq S (Finset.mem_powersetCard.1 hS).2
      _ = M * ((P8.card : ℝ) * (((s ^ 2 : ℕ) : ℝ) / q) ^ 28) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ M * (1 / 4) := by
          refine mul_le_mul_of_nonneg_left ?_ hM0.le
          have h1 : (P8.card : ℝ) ≤ (q : ℝ) ^ 24 := by
            have h2 : P8.card ≤ (q ^ 3) ^ 8 := by
              show (Finset.powersetCard 8 (Finset.univ : Finset X)).card ≤ _
              rw [Finset.card_powersetCard, Finset.card_univ, hX]
              exact Nat.choose_le_pow _ _
            have h3 : (P8.card : ℝ) ≤ (((q ^ 3) ^ 8 : ℕ) : ℝ) := by exact_mod_cast h2
            refine h3.trans (le_of_eq ?_)
            push_cast; ring
          calc _ ≤ (q : ℝ) ^ 24 * (((s ^ 2 : ℕ) : ℝ) / q) ^ 28 :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (s : ℝ) ^ 56 / q ^ 4 := by push_cast; field_simp
            _ ≤ 1 / 4 := by
                rw [div_le_iff₀ (by positivity)]
                have h5 : (4 : ℝ) * s ^ 56 + 9 ≤ q := by exact_mod_cast hQ
                have h6 : (q : ℝ) ≤ q ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
                linarith
  have hex : ∃ ω : Sym2 X → Fin q, ∑ b, A ω b + ∑ x, D ω x + ∑ S ∈ P8, K ω S < 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ _ω : Sym2 X → Fin q, (1 : ℝ) ≤
        ∑ ω : Sym2 X → Fin q, (∑ b, A ω b + ∑ x, D ω x + ∑ S ∈ P8, K ω S) :=
      Finset.sum_le_sum fun ω _ => hcon ω
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin] at h1
    simp only [nsmul_eq_mul, mul_one] at h1
    push_cast at h1
    rw [← hM] at h1
    linarith
  obtain ⟨ω, hω⟩ := hex
  have nA : 0 ≤ ∑ b, A ω b := Finset.sum_nonneg fun b _ => hA0 ω b
  have nD : 0 ≤ ∑ x, D ω x := Finset.sum_nonneg fun b _ => hD0 ω b
  have nK : 0 ≤ ∑ S ∈ P8, K ω S := Finset.sum_nonneg fun b _ => hK0 ω b
  refine ⟨ω, fun b => ?_, fun x => ?_, fun S hS => ?_⟩
  · have := Finset.single_le_sum (fun b _ => hA0 ω b) (Finset.mem_univ b)
    exact Real.exp_lt_one_iff.1 (show A ω b < 1 by linarith)
  · have := Finset.single_le_sum (fun b _ => hD0 ω b) (Finset.mem_univ x)
    exact Real.exp_lt_one_iff.1 (show D ω x < 1 by linarith)
  · have := Finset.single_le_sum (f := K ω) (s := P8) (fun b _ => hK0 ω b)
      (Finset.mem_powersetCard.2 ⟨Finset.subset_univ S, hS⟩)
    show K ω S < 1
    linarith

end FillProof

theorem fill : Fill := by
  intro s hs
  refine ⟨4 * s ^ 56 + 9, fun q hq X _ _ hX => ?_⟩
  obtain ⟨ω, h1, h2, h3⟩ := exists_good hs hq hX
  have hsq : s ^ 2 ≤ q := by
    have := Nat.pow_le_pow_right hs (show 2 ≤ 56 by norm_num)
    omega
  have hq0 : (0 : ℝ) < q := by
    have : 0 < q := by omega
    exact_mod_cast this
  have hq1 : (1 : ℝ) ≤ q := by
    have : 1 ≤ q := by omega
    exact_mod_cast this
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  refine ⟨fun x y => decide (x ≠ y ∧ (ω s(x, y) : ℕ) < s ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    show decide (x ≠ y ∧ (ω s(x, y) : ℕ) < s ^ 2) = decide (y ≠ x ∧ (ω s(y, x) : ℕ) < s ^ 2)
    rw [Sym2.eq_swap]
    exact decide_eq_decide.2 (and_congr_left' ne_comm)
  · intro x; simp
  · intro S hS
    by_contra hcon
    push Not at hcon
    have hlt := h3 S hS
    rw [Finset.prod_eq_one] at hlt
    · exact lt_irrefl _ hlt
    · intro e he
      obtain ⟨⟨x, y⟩, hp, rfl⟩ := Finset.mem_image.1 he
      rw [Finset.mem_offDiag] at hp
      have h := hcon x hp.1 y hp.2.1 hp.2.2
      simp only [ne_eq, Bool.not_eq_false, decide_eq_true_eq] at h
      exact if_pos h.2
  · intro x
    have h := h2 x
    have heq : ((Finset.univ.filter fun y => decide (x ≠ y ∧ (ω s(x, y) : ℕ) < s ^ 2) = true).card : ℝ)
        = ∑ e ∈ vstar x, lab (s ^ 2) (ω e) := by
      unfold vstar
      rw [Finset.sum_image (fun a _ b _ hab => Sym2.congr_right.1 hab), Finset.card_filter]
      push_cast
      rw [← Finset.sum_erase (a := x) Finset.univ (by simp)]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
      simp [lab, hxy]
    rw [heq]
    linarith
  · intro f hf
    have hb : f = sg (fun x => decide (f x = 1)) := by
      funext x
      unfold sg
      rcases hf x with h | h
      · simp [h]
      · have : ¬ ((-1 : ℝ) = 1) := by norm_num
        simp [h, this]
    have h := h1 (fun x => decide (f x = 1))
    rw [← hb] at h
    set p : ℝ := ((s ^ 2 : ℕ) : ℝ) / q with hp
    have hp1 : p ≤ 1 := by
      rw [hp, div_le_one hq0]; exact_mod_cast hsq
    have hpe : (s ^ 2 / q : ℝ) = p := by rw [hp]; push_cast; rfl
    -- the form
    have e1 : ∑ x, ∑ y, (if decide (x ≠ y ∧ (ω s(x, y) : ℕ) < s ^ 2) = true then f x * f y else 0)
        = 2 * ∑ e ∈ epairs Finset.univ, ff f e * lab (s ^ 2) (ω e) := by
      rw [← sum_offDiag Finset.univ (fun e => ff f e * lab (s ^ 2) (ω e)), ← Finset.sum_product',
        Finset.univ_product_univ]
      refine (Finset.sum_subset (Finset.subset_univ (Finset.univ : Finset X).offDiag) ?_).symm.trans ?_
      · rintro ⟨x, y⟩ _ hxy
        have : x = y := by simpa [Finset.mem_offDiag] using hxy
        simp [this]
      · refine Finset.sum_congr rfl ?_
        rintro ⟨x, y⟩ hxy
        have : x ≠ y := by simpa [Finset.mem_offDiag] using hxy
        show _ = f x * f y * lab (s ^ 2) (ω s(x, y))
        simp [lab, this]
    have e2 : (∑ x, f x) ^ 2 = q ^ 3 + 2 * ∑ e ∈ epairs Finset.univ, ff f e := by
      rw [← sum_offDiag Finset.univ (fun e => ff f e), sq, Finset.sum_mul_sum, ← Finset.sum_product',
        ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _),
        Finset.sum_diag]
      congr 1
      have : ∀ x, f x * f x = 1 := by intro x; rcases hf x with h | h <;> rw [h] <;> norm_num
      rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_const, Finset.card_univ, hX]
      simp
    have e3 : ∑ e ∈ epairs Finset.univ, (-(2 / (s * q : ℝ)) * ff f e) * (lab (s ^ 2) (ω e) - p) =
        -(2 / (s * q : ℝ)) * (∑ e ∈ epairs Finset.univ, ff f e * lab (s ^ 2) (ω e) -
          p * ∑ e ∈ epairs Finset.univ, ff f e) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [e3] at h
    rw [e1, e2, hpe]
    set a := ∑ e ∈ epairs Finset.univ, ff f e * lab (s ^ 2) (ω e)
    set b := ∑ e ∈ epairs Finset.univ, ff f e
    have hsq0 : (0 : ℝ) < s * q := by positivity
    have h5 : -(2 * (a - p * b)) < 7 * q ^ 3 * (s * q) := by
      have h6 := mul_lt_mul_of_pos_right (sub_neg.1 h) hsq0
      have h7 : -(2 / (s * q : ℝ)) * (a - p * b) * (s * q) = -(2 * (a - p * b)) := by field_simp
      linarith
    have h8 : p * (q : ℝ) ^ 3 ≤ (s * q) * q ^ 3 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    nlinarith



section FlatProof

lemma ip_comm' {X : Type} [Fintype X] (a b : X → ℝ) : ip a b = ip b a := by
  unfold ip
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

lemma ip_tensor {D X : Type} [Fintype D] [Fintype X] (a a' : D → ℝ) (v v' : X → ℝ) :
    ip (fun p : D × X => a p.1 * v p.2) (fun p : D × X => a' p.1 * v' p.2) = ip a a' * ip v v' := by
  unfold ip
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun x _ => by ring

/-- orthogonal bases indexed by I whose cross products are 0 or plus minus 2^g -/
def Sys (I : Type) (g : I → I → ℕ) : Prop :=
  ∃ (Y X : Type) (_ : Fintype Y) (_ : DecidableEq Y) (_ : Nonempty Y) (_ : Fintype X)
    (v : I → Y → X → ℝ) (m : ℕ),
    (∀ i y y', ip (v i y) (v i y') = if y = y' then (2 : ℝ) ^ m else 0) ∧
    (∀ i j, i ≠ j → ∀ y y', ip (v i y) (v j y') = 0 ∨ ip (v i y) (v j y') = (2 : ℝ) ^ g i j ∨
      ip (v i y) (v j y') = -(2 : ℝ) ^ g i j) ∧
    (∀ i j, i ≠ j → ∀ y, ∑ y', ip (v i y) (v j y') ^ 2 = ((2 : ℝ) ^ m) ^ 2)

lemma Sys.congr {I : Type} {g g' : I → I → ℕ} (h : Sys I g) (hg : ∀ i j, i ≠ j → g i j = g' i j) :
    Sys I g' := by
  obtain ⟨Y, X, i1, i2, i3, i4, v, m, h1, h2, h3⟩ := h
  refine ⟨Y, X, i1, i2, i3, i4, v, m, h1, fun i j hij => ?_, h3⟩
  rw [← hg i j hij]
  exact h2 i j hij

lemma sys_zero (I : Type) : Sys I (fun _ _ => 0) := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ _ _ => 1, 0, ?_, ?_, ?_⟩ <;> intros <;> simp [ip]

lemma Sys.add {I : Type} {g g' : I → I → ℕ} (h : Sys I g) (h' : Sys I g') :
    Sys I (fun i j => g i j + g' i j) := by
  obtain ⟨Y, X, i1, i2, i3, i4, v, m, h1, h2, h3⟩ := h
  obtain ⟨Y', X', i1', i2', i3', i4', v', m', h1', h2', h3'⟩ := h'
  refine ⟨Y × Y', X × X', inferInstance, inferInstance, inferInstance, inferInstance,
    fun i y p => v i y.1 p.1 * v' i y.2 p.2, m + m', ?_, ?_, ?_⟩
  · rintro i ⟨y, z⟩ ⟨y', z'⟩
    rw [ip_tensor, h1, h1']
    by_cases e1 : y = y' <;> by_cases e2 : z = z' <;> simp [e1, e2, pow_add]
  · rintro i j hij ⟨y, z⟩ ⟨y', z'⟩
    rw [ip_tensor, pow_add]
    rcases h2 i j hij y y' with e | e | e <;> rcases h2' i j hij z z' with e' | e' | e' <;>
      rw [e, e'] <;> simp
  · rintro i j hij ⟨y, z⟩
    rw [Fintype.sum_prod_type]
    simp only [ip_tensor, mul_pow]
    rw [← Finset.sum_mul_sum, h3 i j hij, h3' i j hij]
    ring

lemma Sys.nsmul {I : Type} {g : I → I → ℕ} (h : Sys I g) (n : ℕ) :
    Sys I (fun i j => n * g i j) := by
  induction n with
  | zero => exact (sys_zero I).congr fun i j _ => by simp
  | succ n ih => exact (ih.add h).congr fun i j _ => by ring

lemma sys_sum {I E : Type} [DecidableEq E] (T : Finset E) (g : E → I → I → ℕ) (h : ∀ e, Sys I (g e)) :
    Sys I (fun i j => ∑ e ∈ T, g e i j) := by
  induction T using Finset.induction_on with
  | empty => exact (sys_zero I).congr fun i j _ => by simp
  | insert e T he ih =>
    exact ((h e).add ih).congr fun i j _ => by rw [Finset.sum_insert he]

/-- one coordinate of the two bases -/
def ww (t y x : Bool) : ℝ := if t then (if x && y then -1 else 1) else (if x = y then 1 else 0)

/-- its Gram entries -/
def WW (t t' y y' : Bool) : ℝ := ∑ x : Bool, ww t y x * ww t' y' x

lemma WW_same (t y : Bool) : WW t t y y = if t then 2 else 1 := by
  cases t <;> cases y <;> simp [WW, ww] <;> norm_num

lemma WW_ne (t y y' : Bool) (h : y ≠ y') : WW t t y y' = 0 := by
  cases t <;> cases y <;> cases y' <;> simp [WW, ww] at h ⊢

lemma WW_cross (t t' y y' : Bool) (h : ¬ (t = true ∧ t' = true)) :
    WW t t' y y' = 0 ∨ WW t t' y y' = 1 ∨ WW t t' y y' = -1 := by
  cases t <;> cases t' <;> cases y <;> cases y' <;> simp [WW, ww] at h ⊢

lemma WW_row (t t' y : Bool) :
    ∑ y', WW t t' y y' ^ 2 = (if t then 2 else 1) * (if t' then 2 else 1) := by
  cases t <;> cases t' <;> cases y <;> simp [WW, ww] <;> norm_num

lemma sum_pi_prod {I : Type} [Fintype I] [DecidableEq I] (F : I → Bool → ℝ) :
    ∑ x : I → Bool, ∏ c, F c (x c) = ∏ c, ∑ b, F c b := by
  have h3 := Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset Bool)) F
  rw [Fintype.piFinset_univ] at h3
  exact h3.symm

lemma sys_part {I : Type} [Fintype I] [DecidableEq I] (π : I → I) :
    Sys I (fun i j => if π i = π j then 1 else 0) := by
  have hip : ∀ (a b : I) (y y' : I → Bool),
      ip (fun x : I → Bool => ∏ c, ww (decide (c = a)) (y c) (x c))
        (fun x : I → Bool => ∏ c, ww (decide (c = b)) (y' c) (x c)) =
      ∏ c, WW (decide (c = a)) (decide (c = b)) (y c) (y' c) := by
    intro a b y y'
    unfold ip WW
    rw [← sum_pi_prod (fun c x => ww (decide (c = a)) (y c) x * ww (decide (c = b)) (y' c) x)]
    exact Finset.sum_congr rfl fun x _ => Finset.prod_mul_distrib.symm
  have hsame : ∀ (a : I) (y y' : I → Bool),
      ∏ c, WW (decide (c = a)) (decide (c = a)) (y c) (y' c) = if y = y' then 2 else 0 := by
    intro a y y'
    split_ifs with h
    · subst h
      simp only [WW_same, decide_eq_true_eq]
      rw [Finset.prod_ite_eq' Finset.univ a (fun _ => (2 : ℝ))]
      simp
    · obtain ⟨c, hc⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ c) (WW_ne _ _ _ hc)
  refine ⟨I → Bool, I → Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    fun i y x => ∏ c, ww (decide (c = π i)) (y c) (x c), 1, ?_, ?_, ?_⟩
  · intro i y y'
    rw [hip, hsame, pow_one]
  · intro i j hij y y'
    rw [hip]
    by_cases h : π i = π j
    · rw [h, hsame]
      by_cases hy : y = y' <;> simp [hy, h]
    · simp only [h, if_false, pow_zero]
      refine Finset.prod_induction _ (fun r : ℝ => r = 0 ∨ r = 1 ∨ r = -1) ?_ (Or.inr (Or.inl rfl)) ?_
      · rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;> norm_num
      · intro c _
        refine WW_cross _ _ _ _ ?_
        simp only [decide_eq_true_eq]
        rintro ⟨h1, h2⟩
        exact h (h1.symm.trans h2)
  · intro i j hij y
    simp only [hip, ← Finset.prod_pow]
    rw [sum_pi_prod (fun c b => WW (decide (c = π i)) (decide (c = π j)) (y c) b ^ 2)]
    simp only [WW_row, decide_eq_true_eq]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ (π i) (fun _ => (2 : ℝ)),
      Finset.prod_ite_eq' Finset.univ (π j) (fun _ => (2 : ℝ))]
    simp
    norm_num

lemma sys_pair {I : Type} [Fintype I] [DecidableEq I] (e : Sym2 I) :
    Sys I (fun i j => if s(i, j) = e then 1 else 0) := by
  induction e using Sym2.ind with
  | _ a b =>
    by_cases hab : a = b
    · refine (sys_zero I).congr fun i j hij => ?_
      rw [if_neg]
      rw [Sym2.eq_iff]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hij (h1.trans (hab.trans h2.symm))
      · exact hij (h1.trans (hab.symm.trans h2.symm))
    · refine (sys_part fun x => if x = b then a else x).congr fun i j hij => ?_
      have : ((if i = b then a else i) = (if j = b then a else j)) ↔ s(i, j) = s(a, b) := by
        rw [Sym2.eq_iff]
        by_cases h1 : i = b <;> by_cases h2 : j = b
        · exact absurd (h1.trans h2.symm) hij
        · rw [if_pos h1, if_neg h2]
          constructor
          · intro h; exact Or.inr ⟨h1, h.symm⟩
          · rintro (⟨_, h⟩ | ⟨_, h⟩)
            · exact absurd h h2
            · exact h.symm
        · rw [if_neg h1, if_pos h2]
          constructor
          · intro h; exact Or.inl ⟨h, h2⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact h
            · exact absurd h h1
        · rw [if_neg h1, if_neg h2]
          constructor
          · intro h; exact absurd h hij
          · rintro (⟨_, h⟩ | ⟨h, _⟩)
            · exact absurd h h2
            · exact absurd h h1
      simp only [this]

lemma sys_all {I : Type} [Fintype I] [DecidableEq I] (g : I → I → ℕ) (hg : ∀ i j, g i j = g j i) :
    Sys I g := by
  refine (sys_sum (Finset.univ : Finset (Sym2 I))
    (fun e i j => Sym2.lift ⟨g, hg⟩ e * (if s(i, j) = e then 1 else 0))
    (fun e => (sys_pair e).nsmul _)).congr fun i j _ => ?_
  simp

end FlatProof

theorem flat_of_weighted {k : ℕ} (w : Weighted k) : Flat k := by
  intro B hB
  obtain ⟨I, D, _, _, _, _, a, h1, h2, h3, h4, h5⟩ := w B hB
  have hG : ∀ t : ℝ, ∃ g : ℕ, (∃ g' : ℕ, t = (1/2:ℝ)^g' ∨ t = -(1/2:ℝ)^g') →
      (t = (1/2:ℝ)^g ∨ t = -(1/2:ℝ)^g) := by
    intro t
    by_cases h : ∃ g' : ℕ, t = (1/2:ℝ)^g' ∨ t = -(1/2:ℝ)^g'
    · obtain ⟨g, hg⟩ := h
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose G hG using hG
  obtain ⟨Y, X, _, _, _, _, v, m, v1, v2, v3⟩ := sys_all (fun i j => G (ip (a i) (a j)))
    (fun i j => by rw [ip_comm'])
  have hs : (((2 ^ m : ℕ)) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
  let c : I × Y → D × X → ℝ := fun u p => a u.1 p.1 * v u.1 u.2 p.2
  have hc : ∀ u u' : I × Y, ip (c u) (c u') = ip (a u.1) (a u'.1) * ip (v u.1 u.2) (v u'.1 u'.2) :=
    fun u u' => ip_tensor _ _ _ _
  have hzero : ∀ u u' : I × Y, u ≠ u' → u.1 = u'.1 → ip (c u) (c u') = 0 := by
    rintro ⟨i, y⟩ ⟨j, y'⟩ hne heq
    simp only at heq
    subst heq
    rw [hc]
    simp only
    rw [v1, if_neg, mul_zero]
    rintro rfl
    exact hne rfl
  have hrow : ∀ u : I × Y, ∑ u' : I × Y, (if u = u' then 0 else ip (c u) (c u') ^ 2) =
      (∑ j, (if u.1 = j then 0 else ip (a u.1) (a j) ^ 2)) * ((2 : ℝ) ^ m) ^ 2 := by
    rintro ⟨i, y⟩
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp only [if_true, zero_mul]
      refine Finset.sum_eq_zero fun y' _ => ?_
      split_ifs with h
      · rfl
      · rw [hzero _ _ h rfl]; norm_num
    · simp only [hij, if_false]
      rw [← v3 i j hij y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [if_neg (fun h => hij (Prod.mk.inj h).1), hc, mul_pow]
  refine ⟨I × Y, D × X, inferInstance, inferInstance, inferInstance, inferInstance, c, 2 ^ m,
    Nat.one_le_two_pow, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [hc, h1, v1, if_pos rfl, one_mul, hs]
  · intro u u' hne
    by_cases hij : u.1 = u'.1
    · exact Or.inl (hzero u u' hne hij)
    · rw [hc]
      rcases h2 u.1 u'.1 hij with h0 | h0
      · left; rw [h0, zero_mul]
      · have hg := hG _ h0
        have hp : (1/2:ℝ) ^ G (ip (a u.1) (a u'.1)) * (2:ℝ) ^ G (ip (a u.1) (a u'.1)) = 1 := by
          rw [← mul_pow]; norm_num
        have hv := v2 u.1 u'.1 hij u.2 u'.2
        simp only at hv
        generalize G (ip (a u.1) (a u'.1)) = n at hg hp hv
        rcases hv with e | e | e
        · left; rw [e, mul_zero]
        · rcases hg with e' | e'
          · right; left; rw [e, e', hp]
          · right; right; rw [e, e', neg_mul, hp]
        · rcases hg with e' | e'
          · right; right; rw [e, e', mul_neg, hp]
          · right; left; rw [e, e', neg_mul_neg, hp]
  · intro S hS
    by_contra hcon
    push Not at hcon
    have hinj : Set.InjOn Prod.fst (S : Set (I × Y)) := by
      intro u hu u' hu' heq
      by_contra hne
      exact hcon u hu u' hu' hne (hzero u u' hne heq)
    have hcard : (S.image Prod.fst).card = k := by
      rw [Finset.card_image_of_injOn hinj, hS]
    obtain ⟨i, hi, j, hj, hij, h0⟩ := h3 _ hcard
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hj
    refine hcon u hu u' hu' (fun h => hij (congrArg Prod.fst h)) ?_
    rw [hc, h0, zero_mul]
  · intro u
    rw [hrow u, hs]
    exact mul_le_mul_of_nonneg_right (h4 u.1) (by positivity)
  · rw [Finset.sum_congr rfl fun u _ => hrow u, ← Finset.sum_mul, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, Fintype.card_prod, hs]
    push_cast
    have := mul_le_mul_of_nonneg_right h5
      (show (0 : ℝ) ≤ Fintype.card Y * ((2 : ℝ) ^ m) ^ 2 by positivity)
    linarith


section Finish
variable {U X : Type} [Fintype U] [DecidableEq U] [Fintype X] {q : ℕ} [Fact q.Prime]

theorem ip_symm (a b : X → ℝ) : ip a b = ip b a := by
  unfold ip; exact Finset.sum_congr rfl fun x _ => mul_comm _ _

omit [Fintype U] [DecidableEq U] in
theorem cross_symm {c : U → X → ℝ} {h k : U → ZMod q} {p r : U × (ZMod q × ZMod q) × ZMod q}
    (H : Cross c h k p r) : Cross c h k r p := by
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨h1.symm, by rwa [ip_symm], ?_⟩
  have e1 : (h r.1 - h p.1)⁻¹ = -(h p.1 - h r.1)⁻¹ := by rw [← inv_neg, neg_sub]
  have e2 : (k r.1 - k p.1)⁻¹ = -(k p.1 - k r.1)⁻¹ := by rw [← inv_neg, neg_sub]
  rw [e1, e2]
  linear_combination -h3

theorem four_ne (hq : q % 4 = 1) : (4 : ZMod q) ≠ 0 := by
  have hp : q.Prime := Fact.out
  intro h
  have h' : ((4 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  have := hp.two_le
  omega

open Classical in
theorem cross_count (hq : q % 4 = 1) (c : U → X → ℝ) (h k : U → ZMod q)
    (hip : ∀ u v, u ≠ v → ip (c u) (c v) = 0 ∨ ip (c u) (c v) = 1 ∨ ip (c u) (c v) = -1)
    (p : U × (ZMod q × ZMod q) × ZMod q) :
    ∑ r, (if Cross c h k p r then (1:ℝ) else 0) =
      (q:ℝ) ^ 2 * ∑ v, (if p.1 = v then 0 else ip (c p.1) (c v) ^ 2) := by
  obtain ⟨u, y, z⟩ := p
  have h4 := four_ne (q := q) hq
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : u = v
  · simp [Cross, huv]
  · by_cases h0 : ip (c u) (c v) = 0
    · simp [Cross, h0]
    · have hsq : ip (c u) (c v) ^ 2 = 1 := by
        rcases hip u v huv with h | h | h
        · exact absurd h h0
        · rw [h]; norm_num
        · rw [h]; norm_num
      rw [Fintype.sum_prod_type]
      have inner : ∀ y' : ZMod q × ZMod q,
          ∑ w : ZMod q, (if Cross c h k (u, y, z) (v, y', w) then (1:ℝ) else 0) = 1 := by
        intro y'
        set R : ZMod q := (y.1 - y'.1) ^ 2 * (h u - h v)⁻¹ + (y.2 - y'.2) ^ 2 * (k u - k v)⁻¹ with hR
        have : ∀ w : ZMod q, Cross c h k (u, y, z) (v, y', w) ↔ w = z - R * 4⁻¹ := by
          intro w
          constructor
          · rintro ⟨_, _, h3⟩
            have h3' : 4 * (z - w) = R := h3
            rw [← h3']
            field_simp
            ring
          · intro hw
            refine ⟨huv, h0, ?_⟩
            show 4 * (z - w) = R
            rw [hw]
            field_simp
            ring
        simp [this]
      rw [Finset.sum_congr rfl fun y' _ => inner y']
      simp [huv, hsq, ZMod.card, sq]

end Finish

/-- the final graph -/
def bigGraph {U X : Type} [Fintype X] {q : ℕ} [Fact q.Prime] (c : U → X → ℝ) (h k : U → ZMod q)
    (F : (ZMod q × ZMod q) × ZMod q → (ZMod q × ZMod q) × ZMod q → Bool)
    (Fs : ∀ x y, F x y = F y x) (Fl : ∀ x, F x x = false) :
    SimpleGraph (U × (ZMod q × ZMod q) × ZMod q) where
  Adj p r := Cross c h k p r ∨ (p.1 = r.1 ∧ F p.2 r.2 = true)
  symm := ⟨by
    rintro p r (H | ⟨h1, h2⟩)
    · exact Or.inl (cross_symm H)
    · exact Or.inr ⟨h1.symm, by rw [Fs]; exact h2⟩⟩
  loopless := ⟨by
    rintro p (H | ⟨_, h2⟩)
    · exact H.1 rfl
    · rw [Fl] at h2; exact absurd h2 (by decide)⟩

open Classical in
/-- cut size through the quadratic form of the sign vector -/
theorem cut_le {V : Type} [Fintype V] (G : SimpleGraph V) (side : V → Bool) (T : ℝ)
    (hT : -T ≤ ∑ p, ∑ r, (if G.Adj p r then
      (if side p then (1:ℝ) else -1) * (if side r then (1:ℝ) else -1) else 0)) :
    (cutSize G side : ℝ) ≤ (G.edgeSet.ncard : ℝ) / 2 + T / 4 := by
  have h2m : (∑ p, ∑ r, (if G.Adj p r then (1:ℝ) else 0)) = 2 * (G.edgeSet.ncard : ℝ) := by
    have h1 : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [h1]
    have h2 := G.sum_degrees_eq_twice_card_edges
    have h3 : ∀ p, ∑ r, (if G.Adj p r then (1:ℝ) else 0) = (G.degree p : ℝ) := by
      intro p
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
      simp
    rw [Finset.sum_congr rfl fun p _ => h3 p]
    exact_mod_cast h2
  have hcut : ({e : V × V | G.Adj e.1 e.2 ∧ side e.1 ≠ side e.2}.ncard : ℝ) =
      ∑ p, ∑ r, (if G.Adj p r ∧ side p ≠ side r then (1:ℝ) else 0) := by
    rw [Set.ncard_eq_toFinset_card', ← Finset.sum_product', Finset.univ_product_univ]
    rw [Finset.sum_boole]
    congr 2
    ext e; simp
  have hpt : ∀ p r, (if G.Adj p r ∧ side p ≠ side r then (1:ℝ) else 0) =
      ((if G.Adj p r then (1:ℝ) else 0) - (if G.Adj p r then
      (if side p then (1:ℝ) else -1) * (if side r then (1:ℝ) else -1) else 0)) / 2 := by
    intro p r
    by_cases h : G.Adj p r <;> cases hp : side p <;> cases hr : side r <;> simp [h]
  have hle : (cutSize G side : ℝ) ≤
      ({e : V × V | G.Adj e.1 e.2 ∧ side e.1 ≠ side e.2}.ncard : ℝ) / 2 := by
    unfold cutSize; exact_mod_cast Nat.cast_div_le
  have hsum : ∑ p, ∑ r, (if G.Adj p r ∧ side p ≠ side r then (1:ℝ) else 0) =
      ((∑ p, ∑ r, (if G.Adj p r then (1:ℝ) else 0)) - ∑ p, ∑ r, (if G.Adj p r then
      (if side p then (1:ℝ) else -1) * (if side r then (1:ℝ) else -1) else 0)) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => hpt p r
  rw [hcut, hsum, h2m] at hle
  linarith

theorem big_free {U X : Type} [DecidableEq U] [Fintype X] {q : ℕ} [Fact q.Prime] (c : U → X → ℝ)
    (h k : U → ZMod q)
    (F : (ZMod q × ZMod q) × ZMod q → (ZMod q × ZMod q) × ZMod q → Bool)
    (Fs : ∀ x y, F x y = F y x) (Fl : ∀ x, F x x = false)
    (hk : ∀ S : Finset U, S.card = 100 → ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ip (c u) (c v) = 0)
    (F8 : ∀ S : Finset ((ZMod q × ZMod q) × ZMod q), S.card = 8 →
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ F x y = false) :
    ¬ ContainsSubgraph (bigGraph c h k F Fs Fl) (⊤ : SimpleGraph (Fin 694)) := by
  classical
  rintro ⟨f, hf⟩
  have adj : ∀ a b, a ≠ b → (bigGraph c h k F Fs Fl).Adj (f a) (f b) := fun a b hab =>
    hf (by simpa using hab)
  set S : Finset (U × (ZMod q × ZMod q) × ZMod q) := Finset.univ.map f with hS
  have cS : S.card = 694 := by simp [hS]
  have adjS : ∀ p ∈ S, ∀ r ∈ S, p ≠ r → (bigGraph c h k F Fs Fl).Adj p r := by
    intro p hp r hr hpr
    simp only [hS, Finset.mem_map, Finset.mem_univ, true_and] at hp hr
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hr
    exact adj a b fun e => hpr (by rw [e])
  have types : (S.image Prod.fst).card ≤ 99 := by
    by_contra hc
    obtain ⟨T, hT, cT⟩ := Finset.exists_subset_card_eq (show 100 ≤ (S.image Prod.fst).card by omega)
    obtain ⟨u, hu, v, hv, huv, h0⟩ := hk T cT
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hT hu)
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (hT hv)
    rcases adjS p hp r hr (fun e => huv (by rw [e])) with H | H
    · exact H.2.1 h0
    · exact huv H.1
  have fibres : ∀ u ∈ S.image Prod.fst, (S.filter fun p => p.1 = u).card ≤ 7 := by
    intro u _
    by_contra hc
    obtain ⟨T, hT, cT⟩ := Finset.exists_subset_card_eq
      (show 8 ≤ (S.filter fun p => p.1 = u).card by omega)
    have inj : Set.InjOn Prod.snd (T : Set (U × (ZMod q × ZMod q) × ZMod q)) := by
      intro p hp r hr e
      have h1 := (Finset.mem_filter.mp (hT hp)).2
      have h2 := (Finset.mem_filter.mp (hT hr)).2
      exact Prod.ext (h1.trans h2.symm) e
    obtain ⟨x, hx, y, hy, hxy, h0⟩ := F8 (T.image Prod.snd) (by rw [Finset.card_image_of_injOn inj, cT])
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    have h1 := Finset.mem_filter.mp (hT hp)
    have h2 := Finset.mem_filter.mp (hT hr)
    rcases adjS p h1.1 r h2.1 (fun e => hxy (by rw [e])) with H | H
    · exact H.1 (h1.2.trans h2.2.symm)
    · rw [h0] at H; exact absurd H.2 (by decide)
  have := Finset.card_le_mul_card_image S 7 fibres
  omega

theorem finish (fl : Flat 100) (sg : Signs) (fi : Fill) (cb : CrossBound) :
    ¬ (type_of% @OMA.S_arxiv_1905_02856.main) := by
  classical
  intro main
  obtain ⟨c, c0, hc⟩ := main (Fin 694) ⊤
  obtain ⟨B, hB⟩ := exists_nat_gt (max 1 (14256 / c ^ 2))
  have hB1 : (1:ℝ) < B := lt_of_le_of_lt (le_max_left _ _) hB
  have hB2 : 14256 / c ^ 2 < B := lt_of_le_of_lt (le_max_right _ _) hB
  have hBn : 1 ≤ B := by exact_mod_cast hB1.le
  obtain ⟨U, X, _, _, _, _, a, s, hs, hnorm, hip, hk, hrow, htot⟩ := fl B hBn
  obtain ⟨Q, hQ⟩ := fi s hs
  let σ : U → U → ℤ := fun u v => if ip (a u) (a v) = -1 then -1 else 1
  obtain ⟨q, _, hqQ, hq4, h, k, hhk⟩ := sg U σ
    (fun u v => by simp only [σ, ip_symm (a u) (a v)])
    (fun u v => by simp only [σ]; split_ifs <;> simp) Q
  have hσ : ∀ u v, u ≠ v → ip (a u) (a v) ≠ 0 → h u ≠ h v ∧ k u ≠ k v ∧
      (quadraticChar (ZMod q) ((h u - h v) * (k u - k v)) : ℝ) = ip (a u) (a v) := by
    intro u v huv h0
    obtain ⟨h1, h2, h3⟩ := hhk u v huv
    refine ⟨h1, h2, ?_⟩
    rw [h3]
    rcases hip u v huv with e | e | e
    · exact absurd e h0
    · simp only [σ, e]; norm_num
    · simp only [σ, e]; norm_num
  have hX : Fintype.card ((ZMod q × ZMod q) × ZMod q) = q ^ 3 := by
    simp [ZMod.card]; ring
  obtain ⟨F, Fs, Fl, F8, Fdeg, Fform⟩ := hQ q hqQ.le ((ZMod q × ZMod q) × ZMod q) hX
  have qp : q.Prime := Fact.out
  have q0 : (0:ℝ) < q := by exact_mod_cast qp.pos
  have s0 : (0:ℝ) < s := by exact_mod_cast hs
  set G := bigGraph a h k F Fs Fl with hG
  have U0 : (0:ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  -- splitting a sum over adjacent pairs
  have split : ∀ (g : U × (ZMod q × ZMod q) × ZMod q → U × (ZMod q × ZMod q) × ZMod q → ℝ) p,
      ∑ r, (if G.Adj p r then g p r else 0) =
      ∑ r, (if Cross a h k p r then g p r else 0) +
        ∑ y, (if F p.2 y = true then g p (p.1, y) else 0) := by
    intro g p
    have e1 : ∀ r, (if G.Adj p r then g p r else 0) =
        (if Cross a h k p r then g p r else 0) +
        (if p.1 = r.1 ∧ F p.2 r.2 = true then g p r else 0) := by
      intro r
      have : G.Adj p r ↔ Cross a h k p r ∨ (p.1 = r.1 ∧ F p.2 r.2 = true) := Iff.rfl
      by_cases h1 : Cross a h k p r
      · have h2 : ¬ (p.1 = r.1 ∧ F p.2 r.2 = true) := fun H => h1.1 H.1
        simp [this, h1, h2]
      · simp [this, h1]
    rw [Finset.sum_congr rfl fun r _ => e1 r, Finset.sum_add_distrib]
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
    · simp
    · intro v _ hv
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [if_neg]; rintro ⟨e, _⟩; exact hv e.symm
    · simp
  have rowEq : ∀ p, ∑ r, (if G.Adj p r then (1:ℝ) else 0) =
      (q:ℝ) ^ 2 * ∑ v, (if p.1 = v then 0 else ip (a p.1) (a v) ^ 2) +
        ((Finset.univ.filter fun y => F p.2 y = true).card : ℝ) := by
    intro p
    rw [split (fun _ _ => 1) p, cross_count hq4 a h k hip p]
    simp
  have degLe : ∀ p, ∑ r, (if G.Adj p r then (1:ℝ) else 0) ≤ ((11 * B * s ^ 2 * q ^ 2 : ℕ) : ℝ) := by
    intro p
    rw [rowEq p]
    have h1 := mul_le_mul_of_nonneg_left (hrow p.1) (sq_nonneg (q:ℝ))
    have h2 := Fdeg p.2
    have h3 : 0 ≤ ((B:ℝ) - 1) * (s ^ 2 * q ^ 2) := mul_nonneg (by linarith) (by positivity)
    push_cast
    nlinarith
  have edges : (B / 8 : ℝ) * s ^ 2 * q ^ 5 * Fintype.card U ≤ 2 * (G.edgeSet.ncard : ℝ) := by
    have h2m : (∑ p, ∑ r, (if G.Adj p r then (1:ℝ) else 0)) = 2 * (G.edgeSet.ncard : ℝ) := by
      have h1 : G.edgeSet.ncard = G.edgeFinset.card := by
        rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      rw [h1]
      have h2 := G.sum_degrees_eq_twice_card_edges
      have h3 : ∀ p, ∑ r, (if G.Adj p r then (1:ℝ) else 0) = (G.degree p : ℝ) := by
        intro p
        rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
        simp
      rw [Finset.sum_congr rfl fun p _ => h3 p]
      exact_mod_cast h2
    rw [← h2m]
    calc (B / 8 : ℝ) * s ^ 2 * q ^ 5 * Fintype.card U
        = (q:ℝ) ^ 3 * (q ^ 2 * ((B / 8 : ℝ) * s ^ 2 * Fintype.card U)) := by ring
      _ ≤ (q:ℝ) ^ 3 * (q ^ 2 * ∑ u, ∑ v, (if u = v then 0 else ip (a u) (a v) ^ 2)) := by gcongr
      _ = ∑ p : U × (ZMod q × ZMod q) × ZMod q,
            (q:ℝ) ^ 2 * ∑ v, (if p.1 = v then 0 else ip (a p.1) (a v) ^ 2) := by
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, hX, nsmul_eq_mul]
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          push_cast; ring
      _ ≤ ∑ p, ∑ r, (if G.Adj p r then (1:ℝ) else 0) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [rowEq p]
          have : (0:ℝ) ≤ ((Finset.univ.filter fun y => F p.2 y = true).card : ℝ) := Nat.cast_nonneg _
          linarith
  have m0 : (0:ℝ) < (G.edgeSet.ncard : ℝ) := by
    have : 0 < (B / 8 : ℝ) * s ^ 2 * q ^ 5 * Fintype.card U := by positivity
    linarith
  have d1 : 1 ≤ 11 * B * s ^ 2 * q ^ 2 := by
    have : 0 < 11 * B * s ^ 2 * q ^ 2 := by
      have := qp.pos
      positivity
    omega
  have degen : IsDegenerate G (11 * B * s ^ 2 * q ^ 2) := by
    rintro S ⟨v, hv⟩
    refine ⟨v, hv, ?_⟩
    have h1 : {u | u ∈ S ∧ G.Adj v u}.ncard ≤ (Finset.univ.filter fun u => G.Adj v u).card := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun u hu => by simpa using hu.2) (Finset.finite_toSet _)
    have h2 := degLe v
    rw [Finset.sum_boole] at h2
    exact h1.trans (by exact_mod_cast h2)
  obtain ⟨side, hside⟩ := hc _ G _ d1 (by exact_mod_cast m0) degen
    (big_free a h k F Fs Fl hk F8)
  set f : U × (ZMod q × ZMod q) × ZMod q → ℝ := fun p => if side p then (1:ℝ) else -1 with hf
  have f2 : ∀ p, f p ^ 2 = 1 := by
    intro p; simp only [hf]; split_ifs <;> norm_num
  have cardV : ∑ p, f p ^ 2 = Fintype.card U * (q:ℝ) ^ 3 := by
    rw [Finset.sum_congr rfl fun p _ => f2 p]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod U, hX, nsmul_eq_mul]
    push_cast; ring
  have form : -(9 * s * q * (Fintype.card U * (q:ℝ) ^ 3)) ≤
      ∑ p, ∑ r, (if G.Adj p r then f p * f r else 0) := by
    rw [Finset.sum_congr rfl fun p _ => split (fun p r => f p * f r) p, Finset.sum_add_distrib]
    have h1 := cb U X a s q h k hs hq4 hnorm hip hσ f
    rw [cardV] at h1
    have h2 : ∑ u : U, ((s ^ 2 / q : ℝ) * (∑ w, f (u, w)) ^ 2 - 8 * s * q * q ^ 3) ≤
        ∑ p : U × (ZMod q × ZMod q) × ZMod q,
          ∑ y, (if F p.2 y = true then f p * f (p.1, y) else 0) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun u _ => ?_
      exact Fform (fun w => f (u, w)) fun w => by
        simp only [hf]; split_ifs <;> simp
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    have h3 : (∑ p, ∑ r, (if Cross a h k p r then f p * f r else 0)) ≥
        -(s * q : ℝ) * (Fintype.card U * (q:ℝ) ^ 3) - (s ^ 2 / q : ℝ) * ∑ u, (∑ w, f (u, w)) ^ 2 := by
      convert h1
    linarith
  have cut := cut_le G side _ form
  have hfin := hside.trans cut
  set m : ℝ := (G.edgeSet.ncard : ℝ) with hm
  set n : ℝ := ((Fintype.card U : ℕ) : ℝ) with hn
  have key : c / Real.sqrt ((11 * B * s ^ 2 * q ^ 2 : ℕ) : ℝ) * m ≤ 9 * s * q * (n * (q:ℝ) ^ 3) / 4 := by
    linarith [hfin, add_mul (1/2 : ℝ) (c / Real.sqrt ((11 * B * s ^ 2 * q ^ 2 : ℕ) : ℝ)) m]
  have hsqrt : Real.sqrt ((11 * B * s ^ 2 * q ^ 2 : ℕ) : ℝ) = Real.sqrt (11 * B) * (s * q) := by
    push_cast
    rw [show (11 * B * s ^ 2 * q ^ 2 : ℝ) = (11 * B) * (s * q) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsqrt] at key
  set R := Real.sqrt (11 * (B:ℝ)) with hR
  have R0 : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have R2 : R ^ 2 = 11 * B := Real.sq_sqrt (by positivity)
  have P0 : 0 < (s:ℝ) * q := by positivity
  have key2 : c * m ≤ 9 * s * q * (n * (q:ℝ) ^ 3) / 4 * (R * (s * q)) := by
    have := mul_le_mul_of_nonneg_right key (le_of_lt (mul_pos R0 P0))
    calc c * m = c / (R * (s * q)) * m * (R * (s * q)) := by field_simp
      _ ≤ _ := this
  have key3 : c * ((B / 16 : ℝ) * s ^ 2 * q ^ 5 * n) ≤ c * m := by
    refine mul_le_mul_of_nonneg_left ?_ c0.le
    linarith
  have Z0 : 0 < (s:ℝ) ^ 2 * q ^ 5 * n := by positivity
  have key4 : c * B ≤ 36 * R := by
    have : (c * B) * ((s:ℝ) ^ 2 * q ^ 5 * n) ≤ (36 * R) * ((s:ℝ) ^ 2 * q ^ 5 * n) := by
      nlinarith [key2, key3]
    exact le_of_mul_le_mul_right this Z0
  have key5 : (c * B) ^ 2 ≤ (36 * R) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) key4
  rw [mul_pow, mul_pow, R2] at key5
  rw [div_lt_iff₀ (by positivity)] at hB2
  have B0 : (0:ℝ) < B := by linarith
  nlinarith [mul_lt_mul_of_pos_left hB2 B0]

end Disp
open OMA.S_arxiv_1905_02856 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1905_02856.main) := by
  exact Disp.finish (Disp.flat_of_weighted Disp.weighted) Disp.signs Disp.fill Disp.crossBound
