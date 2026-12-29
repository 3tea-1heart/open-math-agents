import OMAReductions.R_Erdos153_erdos_153_R2

-- Reduction Erdos153.erdos_153.R2.H1.R1 of step Erdos153.erdos_153.R2.H1
-- Credit: @dchaplinsky

namespace OMA.R_Erdos153_erdos_153_R2_H1_R1

open Finset
open scoped Pointwise

/-- Bounded upper-tail density at macroscopic scales. Use the same
anchor d for every tail and only one terminal rank at that anchor.

For a compactness proof by contradiction take L tending to infinity,
normalize distances from the maximum by n² and pass to a limiting
density p using distinct differences. The tail law F then obeys
F(t) ≤ M*t. If x is the left endpoint of the support of p, choose
an anchor y in that support with (p*p)(x+y)>0. Near x the numerator
before squaring is bounded below by a constant times n²*t at any
fixed distance t from the maximum in the support. The counts in the
denominator are at most M*n*t and 2*M*n*t in the limit. The resulting
harmonic sum over tail ranks diverges, even if x is positive. -/
def H1 : Prop :=
  ∀ D K M : ℕ, ∃ L N : ℕ, ∀ (A : Finset ℕ) (h : A.Nonempty),
    N ≤ A.card → IsSidon (A : Set ℕ) → A.max' h - A.min' h ≤ D * A.card^2 →
    let z := A.max' h
    let q := fun b => (A.filter (b ≤ ·)).card
    let r := fun b => (A.filter (fun t => 2*b ≤ z+t)).card
    let R := fun x => ((A+A).filter (fun y => y < x)).card
    (∀ b ∈ A, A.card ≤ L*q b → A.card*q b ≤ M*(z-b)) →
    ∃ d ∈ A, 4 * ((K : ℝ) * (A+A).card) ≤
      ∑ b ∈ A.erase z, (↑(R (d+z) - R (d+b)) : ℝ)^2 / ((q b : ℝ)^2 * r b)

/-- A sufficiently concentrated macroscopic tail. Seek just one
rank cutoff l and a single pair of translates per row b. Count the
entries on or above the diagonal falling below that cutoff. This
step can use fine-scale arithmetic within each row. M is chosen
before L, so the mass fraction 1/L can be arbitrarily small. -/
def H2 : Prop :=
  ∀ D K : ℕ, ∃ M : ℕ, ∀ L : ℕ, ∃ N : ℕ, ∀ (A : Finset ℕ) (h : A.Nonempty),
    N ≤ A.card → IsSidon (A : Set ℕ) → A.max' h - A.min' h ≤ D * A.card^2 →
    let z := A.max' h
    let q := fun b => (A.filter (b ≤ ·)).card
    let R := fun x => ((A+A).filter (fun y => y < x)).card
    (∃ b ∈ A, A.card ≤ L*q b ∧ M*(z-b) < A.card*q b) →
    ∃ c d l : ℕ → ℕ, (∀ b ∈ A.erase z, c b ∈ A ∧ b < c b ∧ d b ∈ A ∧ 0 < l b) ∧
      (K : ℝ) * (A+A).card ≤ ∑ b ∈ A.erase z,
        (↑(A.filter (fun a => b ≤ a ∧ R (a+c b) - R (a+b) ≤ l b)).card : ℝ) *
          ((↑(R (d b+c b) - R (d b+b)) : ℝ) / l b)^2

open scoped Pointwise

/-- Only use pairs with the second summand no larger than the first.
Every selected entry of the addition table has its own starting sum. -/
theorem layer204 {A B : Finset ℕ} (sid : IsSidon (A : Set ℕ)) (sub : B ⊆ A)
    (T : ℕ → Finset ℕ) (v : ℕ → ℝ) (c d R : ℕ → ℕ)
    (good : ∀ b ∈ B, c b ∈ A ∧ b < c b ∧ d b ∈ A ∧ 0 ≤ v b ∧
      ∀ a ∈ T b, a ∈ A ∧ b ≤ a ∧
        v b * (↑(R (a+c b) - R (a+b)) : ℝ) ≤ (↑(R (d b+c b) - R (d b+b)) : ℝ)) :
    ∃ w : ℕ → ℝ, (∑ b ∈ B, ((T b).card : ℝ) * (v b)^2) ≤ ∑ x ∈ A+A, (w x)^2 ∧
      ∀ x ∈ A+A, 0 ≤ w x ∧ (w x = 0 ∨
        ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
          x = a+b ∧ b < c ∧
          w x * (↑(R (a+c) - R (a+b)) : ℝ) ≤ (↑(R (d+c) - R (d+b)) : ℝ)) := by
  classical
  let P := B.sigma (fun b => T b)
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun p => p.2+p.1
  have info : ∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 := by
    intro p hp
    obtain ⟨hb, ha⟩ := mem_sigma.mp hp
    obtain ⟨hm, hl, _⟩ := (good _ hb).2.2.2.2 _ ha
    exact ⟨sub hb, hm, hl⟩
  have inj : Set.InjOn f (P : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨b,a⟩ hp ⟨e,u⟩ hq he
    obtain ⟨hb,ha,hba⟩ := info _ hp
    obtain ⟨he',hu,heu⟩ := info _ hq
    change a+b=u+e at he
    change b ≤ a at hba
    change e ≤ u at heu
    rcases sid a ha u hu b hb e he' he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · have h : b = a := by omega
      subst b
      rfl
  let w : ℕ → ℝ := fun x => if h : x ∈ P.image f then v (mem_image.mp h).choose.1 else 0
  have ev : ∀ p ∈ P, w (f p) = v p.1 := by
    intro p hp
    have hh := mem_image_of_mem f hp
    dsimp [w]
    rw [dif_pos hh]
    have aux := (mem_image.mp hh).choose_spec
    rw [inj aux.1 hp aux.2]
  refine ⟨w, ?_, ?_⟩
  · have hs : P.image f ⊆ A+A := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact mem_add.mpr ⟨_,(info _ hp).2.1,_,(info _ hp).1,rfl⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun x => (w x)^2) hs
      (fun x _ _ => sq_nonneg _))
    rw [sum_image inj, show P = B.sigma (fun b => T b) from rfl, sum_sigma]
    refine sum_le_sum fun b hb => ?_
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro a ha
    rw [ev ⟨b,a⟩ (mem_sigma.mpr ⟨hb,ha⟩)]
  · intro x _
    by_cases h : x ∈ P.image f
    · obtain ⟨⟨b,a⟩,hp,rfl⟩ := mem_image.mp h
      rw [ev _ hp]
      obtain ⟨hb,ha⟩ := mem_sigma.mp hp
      obtain ⟨hc, hbc, hd, hv, hT⟩ := good b hb
      exact ⟨hv, Or.inr ⟨a,(hT a ha).1,b,sub hb,_,hc,_,hd,rfl,hbc,(hT a ha).2.2⟩⟩
    · have he : w x = 0 := dif_neg h
      exact ⟨le_of_eq he.symm, Or.inl he⟩

/-- For a start a+b with b ≤ a, count the sums beyond it. Either both
summands are at least b, or the larger one is strictly above a and the
smaller one belongs to the tail of twice the width. -/
theorem ratio204 (A : Finset ℕ) (h : A.Nonempty) (a b : ℕ) (hab : b ≤ a) :
    let z := A.max' h
    let R := fun x => ((A+A).filter (fun y => y < x)).card
    R (a+z) - R (a+b) ≤ (A.filter (b ≤ ·)).card^2 +
      (A.filter (a < ·)).card * (A.filter (fun t => 2*b ≤ z+t)).card := by
  let z := A.max' h
  let Q := A.filter (b ≤ ·)
  let V := A.filter (a < ·)
  let U := A.filter fun t => 2*b ≤ z+t
  have ss : (A+A).filter (fun x => a+b ≤ x) ⊆ (Q+Q) ∪ (V+U) := by
    intro x hx
    obtain ⟨hx,hl⟩ := mem_filter.mp hx
    obtain ⟨p,hp,t,ht,rfl⟩ := mem_add.mp hx
    have pp : p ≤ z := le_max' A p hp
    have tt : t ≤ z := le_max' A t ht
    apply mem_union.mpr
    by_cases bp : b ≤ p
    · by_cases bt : b ≤ t
      · exact Or.inl (mem_add.mpr ⟨p,mem_filter.mpr ⟨hp,bp⟩,t,mem_filter.mpr ⟨ht,bt⟩,rfl⟩)
      · exact Or.inr (mem_add.mpr ⟨p,mem_filter.mpr ⟨hp,by omega⟩,t,
          mem_filter.mpr ⟨ht,by omega⟩,rfl⟩)
    · exact Or.inr (mem_add.mpr ⟨t,mem_filter.mpr ⟨ht,by omega⟩,p,
        mem_filter.mpr ⟨hp,by omega⟩,add_comm t p⟩)
  have hc := (card_le_card ss).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_add_le (s := Q) (t := Q)) (card_add_le (s := V) (t := U))))
  have e := card_filter_add_card_filter_not (s := A+A) (fun x => x < a+b)
  simp only [not_lt] at e
  have u := card_filter_le (A+A) (fun x => x < a+z)
  change ((A+A).filter (fun y => y < a+z)).card - ((A+A).filter (fun y => y < a+b)).card ≤
    Q.card^2 + V.card * U.card
  rw [sq]
  omega

/-- Count a terminal segment without rounding errors. In decreasing
order it consists of all indices m starting at zero with m*r < q². -/
theorem profile204 (A : Finset ℕ) (b r : ℕ)
    (hr : (A.filter (b ≤ ·)).card ≤ r) :
    let q := (A.filter (b ≤ ·)).card
    let T := A.filter (fun a => b ≤ a ∧ (A.filter (a < ·)).card * r < q^2)
    q^2 ≤ T.card * r := by
  let Q := A.filter (b ≤ ·)
  let T := A.filter (fun a => b ≤ a ∧ (A.filter (a < ·)).card * r < Q.card^2)
  change Q.card^2 ≤ T.card * r
  by_cases hs : Q ⊆ T
  · rw [sq]
    exact Nat.mul_le_mul (card_le_card hs) hr
  have ne : (Q \ T).Nonempty := sdiff_nonempty.mpr hs
  let t := (Q \ T).max' ne
  obtain ⟨htq,htn⟩ := mem_sdiff.mp (max'_mem (Q \ T) ne)
  have ht : t ∈ A ∧ b ≤ t := mem_filter.mp htq
  have hge : Q.card^2 ≤ (A.filter (t < ·)).card * r := by
    by_contra! hlt
    exact htn (mem_filter.mpr ⟨ht.1,ht.2,hlt⟩)
  refine hge.trans (Nat.mul_le_mul_right _ (card_le_card ?_))
  intro a ha
  obtain ⟨ha,hlt⟩ := mem_filter.mp ha
  by_contra hn
  have hm : a ∈ Q \ T := mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,ht.2.trans hlt.le⟩,hn⟩
  exact hlt.not_ge (le_max' _ _ hm)

theorem headroom204 {q r m J : ℝ} (pq : 0 < q) (pr : 0 < r)
    (h : q^2 ≤ m*r) :
    J^2 / (q^2*r) ≤ 4 * (m * (J / (2*q^2))^2) := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg J)]

/-- A single anchor d affords a lower bound from every proper tail,
even if its double has much larger cardinality. -/
theorem edge204 {A : Finset ℕ} (h : A.Nonempty) (sid : IsSidon (A : Set ℕ))
    (d : ℕ) (hd : d ∈ A) :
    let z := A.max' h
    let B := A.erase z
    let q := fun b => (A.filter (b ≤ ·)).card
    let r := fun b => (A.filter (fun t => 2*b ≤ z+t)).card
    let R := fun x => ((A+A).filter (fun y => y < x)).card
    ∃ w : ℕ → ℝ, (∑ b ∈ B, (↑(R (d+z) - R (d+b)) : ℝ)^2 /
      ((q b : ℝ)^2 * r b)) ≤ 4 * ∑ x ∈ A+A, (w x)^2 ∧
      ∀ x ∈ A+A, 0 ≤ w x ∧ (w x = 0 ∨
        ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
          x = a+b ∧ b < c ∧
          w x * (↑(R (a+c) - R (a+b)) : ℝ) ≤ (↑(R (d+c) - R (d+b)) : ℝ)) := by
  intro z B q r R
  let T := fun b => A.filter (fun a => b ≤ a ∧ (A.filter (a < ·)).card * r b < q b^2)
  let J := fun b => (↑(R (d+z) - R (d+b)) : ℝ)
  let v := fun b => J b / (2*(q b : ℝ)^2)
  have sub : B ⊆ A := erase_subset _ _
  have pq : ∀ b ∈ B, 0 < (q b : ℝ) := by
    intro b hb
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨b,mem_filter.mpr ⟨sub hb,le_rfl⟩⟩)
  have qr : ∀ b ∈ B, q b ≤ r b := by
    intro b hb
    have hz : b ≤ z := le_max' _ _ (sub hb)
    apply card_le_card
    intro a ha
    obtain ⟨ha,hba⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha,by omega⟩
  have good : ∀ b ∈ B, z ∈ A ∧ b < z ∧ d ∈ A ∧ 0 ≤ v b ∧
      ∀ a ∈ T b, a ∈ A ∧ b ≤ a ∧ v b * (↑(R (a+z) - R (a+b)) : ℝ) ≤ J b := by
    intro b hb
    have j0 : 0 ≤ J b := Nat.cast_nonneg _
    have v0 : 0 ≤ v b := div_nonneg j0 (by positivity)
    refine ⟨max'_mem A h,lt_of_le_of_ne (le_max' _ _ (sub hb)) (mem_erase.mp hb).1,
      hd,v0,?_⟩
    intro a ha
    obtain ⟨ha,hba,hm⟩ := mem_filter.mp ha
    refine ⟨ha,hba,?_⟩
    have hL : R (a+z) - R (a+b) ≤ 2*q b^2 := by
      exact (ratio204 A h a b hba).trans (by rw [two_mul (q b^2)]; exact Nat.add_le_add_left hm.le _)
    have hR : (↑(R (a+z) - R (a+b)) : ℝ) ≤ 2*(q b : ℝ)^2 := by exact_mod_cast hL
    have hp := pq b hb
    exact (mul_le_mul_of_nonneg_left hR v0).trans_eq (div_mul_cancel₀ _ (by positivity))
  obtain ⟨w, hw, hw'⟩ := layer204 sid sub T v (fun _ => z) (fun _ => d) R good
  refine ⟨w,le_trans ?_ (mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 4)),hw'⟩
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  have hqr : (q b : ℝ) ≤ r b := by exact_mod_cast qr b hb
  have hx : q b^2 ≤ (T b).card * r b := profile204 A b (r b) (qr b hb)
  exact headroom204 (pq b hb) ((pq b hb).trans_le hqr) (by exact_mod_cast hx)

theorem main : H1 → H2 → OMA.R_Erdos153_erdos_153_R2.H1 := by
  intro regular dense D K
  obtain ⟨M,hdense⟩ := dense D K
  obtain ⟨L,N₁,hreg⟩ := regular D K M
  obtain ⟨N₂,hcon⟩ := hdense L
  refine ⟨max N₁ N₂,?_⟩
  intro A h hn sid diam S R
  let z := A.max' h
  let q := fun b => (A.filter (b ≤ ·)).card
  by_cases reg : ∀ b ∈ A, A.card ≤ L*q b → A.card*q b ≤ M*(z-b)
  · obtain ⟨d,hd,hs⟩ := hreg A h ((le_max_left _ _).trans hn) sid diam reg
    obtain ⟨w, hw, good⟩ := edge204 h sid d hd
    exact ⟨w, le_of_mul_le_mul_left (hs.trans hw) (by norm_num : (0 : ℝ) < 4), good⟩
  · push Not at reg
    obtain ⟨c,d,l,hc,hs⟩ := hcon A h ((le_max_right _ _).trans hn) sid diam reg
    let T := fun b => A.filter (fun a => b ≤ a ∧ R (a+c b) - R (a+b) ≤ l b)
    let v := fun b => (↑(R (d b+c b) - R (d b+b)) : ℝ) / l b
    have test : ∀ b ∈ A.erase z, c b ∈ A ∧ b < c b ∧ d b ∈ A ∧ 0 ≤ v b ∧
        ∀ a ∈ T b, a ∈ A ∧ b ≤ a ∧ v b * (↑(R (a+c b) - R (a+b)) : ℝ) ≤
          (↑(R (d b+c b) - R (d b+b)) : ℝ) := by
      intro b hb
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hc b hb
      have hv : 0 ≤ v b := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      refine ⟨h₁,h₂,h₃,hv,?_⟩
      intro a ha
      obtain ⟨ha,hba,hl⟩ := mem_filter.mp ha
      have he : (↑(R (a+c b) - R (a+b)) : ℝ) ≤ l b := by exact_mod_cast hl
      exact ⟨ha,hba, (mul_le_mul_of_nonneg_left he hv).trans_eq
        (div_mul_cancel₀ _ (by positivity))⟩
    obtain ⟨w, hw, good⟩ := layer204 sid (erase_subset z A) T v c d R test
    exact ⟨w, hs.trans hw, good⟩

end OMA.R_Erdos153_erdos_153_R2_H1_R1
