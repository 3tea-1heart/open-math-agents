import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R2_H3_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Source: https://github.com/sidequestbob/fonollosa-minimum-modulus (v1.0.0)
-- Credit: @chaselario
-- Credit: Robert Renneson (CC BY 4.0, https://doi.org/10.5281/zenodo.25136977)

section
namespace Research
namespace Modulus
open Finset
def Valid {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∀ m : ZMod N → ℕ, (∑ a ∈ A, m a) = A.card →
    (∑ a ∈ A, m a • a) = (∑ a ∈ A, a) → ∀ a ∈ A, m a = 1
def threshold (n : ℕ) := 2 ^ n - 2 ^ (Nat.log 2 n)
def MinimumConjecture : Prop :=
  ∀ n N : ℕ, 2 ≤ n → 0 < N → N < threshold n →
    ∀ A : Finset (ZMod N), A.card = n → ¬ Valid A
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {k : ℕ}
def tupleValid (b : Fin k → G) : Prop :=
  ∀ m : Fin k → ℕ, (∑ i, m i) = k →
    (∑ i, m i • b i) = ∑ i, b i → ∀ i, m i = 1
end Modulus
end Research
end
section
namespace Research.Modulus
open Finset
theorem word_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {w : Multiset (ZMod N)} (hw : ∀ x ∈ w, x ∈ A)
    (hlen : w.card = A.card) (hs : w.sum = A.val.sum) : w = A.val := by
  classical
  have counts : ∀ x ∈ A, w.count x = 1 := by
    apply hv w.count
    · exact (Multiset.sum_count_eq_card hw).trans hlen
    · have hsub : w.toFinset ⊆ A := fun x hx => hw x (Multiset.mem_toFinset.mp hx)
      rw [← Finset.sum_multiset_count_of_subset w A hsub, hs]
      change A.val.sum = (A.val.map id).sum
      rw [Multiset.map_id]
  apply Multiset.ext'
  intro x
  by_cases hx : x ∈ A
  · rw [counts x hx, Multiset.count_eq_one_of_mem A.nodup hx]
  · have hxw : x ∉ w := fun h => hx (hw x h)
    rw [Multiset.count_eq_zero_of_notMem hxw,
      Multiset.count_eq_zero_of_notMem (show x ∉ A.val from hx)]
theorem subword_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {v w : Multiset (ZMod N)} (hvA : v ≤ A.val) (hw : ∀ x ∈ w, x ∈ A)
    (hlen : w.card = v.card) (hs : w.sum = v.sum) : w = v := by
  classical
  let rest := A.val-v
  have ht : v+rest=A.val := by rw [add_comm]; exact tsub_add_cancel_of_le hvA
  have hin : ∀ x ∈ w+rest, x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact hw _ hx
    · exact Multiset.mem_of_le (Multiset.sub_le_self ..) hx
  apply add_right_cancel (b:=rest)
  rw [ht]
  apply word_eq_of_valid hv hin
  · change (w+rest).card = A.val.card
    rw [← ht, Multiset.card_add, Multiset.card_add, hlen]
  · rw [← ht, Multiset.sum_add, Multiset.sum_add, hs]
end Research.Modulus
end
section
namespace FormalCuts
open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
def wordVal (w : Multiset G) : G × ℕ := (w.sum, w.card)
def Supported (A : Finset G) (w : Multiset G) : Prop :=
  ∀ x ∈ w, x ∈ A
def UniqueSums (A : Finset G) : Prop :=
  ∀ {v w : Multiset G}, v ≤ A.val → Supported A w → wordVal v = wordVal w → v = w
theorem unique_of_valid {M : ℕ} {A : Finset (ZMod M)}
    (hv : Research.Modulus.Valid A) : UniqueSums A := by
  intro v w hsub hw h
  exact (Research.Modulus.subword_eq_of_valid hv hsub hw
    (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm).symm
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}
omit [DecidableEq G] in
lemma val_cons_word (a : G) (w : Multiset G) :
    wordVal (a ::ₘ w) = wordVal w + (a,1) := by
  ext <;> simp [wordVal, add_comm]
omit [DecidableEq G] in
lemma val_add_word (w v : Multiset G) : wordVal (w+v) = wordVal w + wordVal v := by
  simp [wordVal, Prod.mk_add_mk]
lemma val_complement (h : S ⊆ A) :
    wordVal (A\S).val + wordVal S.val = wordVal A.val := by
  ext
  · simp only [wordVal, Prod.fst_add, sum_val]
    exact sum_sdiff h
  · exact card_sdiff_add_card_eq_card h
section
omit [AddCommGroup G] [DecidableEq G]
lemma Supported.of_sub (h : S ⊆ A) : Supported A S.val := fun _ hx => h hx
lemma Supported.of_le (h : w ≤ A.val) : Supported A w :=
  fun _ hx => Multiset.mem_of_le h hx
lemma Supported.cons (ha : a ∈ A) (h : Supported A w) : Supported A (a ::ₘ w) := by
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact h x hx
lemma Supported.add (h : Supported A w) (g : Supported A v) : Supported A (w+v) := by
  intro x hx
  exact (Multiset.mem_add.mp hx).elim (h x) (g x)
end
omit [DecidableEq G] in
lemma same_subset (hv : UniqueSums A) (hs : S ⊆ A) (ht : T ⊆ A)
    (e : wordVal S.val = wordVal T.val) : S = T :=
  val_injective (hv (val_le_iff.mpr hs) (Supported.of_sub ht) e)
def stamp (S : Finset G) (b : G) : G × ℕ := wordVal S.val + (b,1)
def pivots (A : Finset G) (z : G × ℕ) : Finset G :=
  A.filter fun b => ∃ S : Finset G, S ⊆ A ∧ b ∈ S ∧ stamp S b = z
def Used (A : Finset G) (a : G) (z : G × ℕ) : Prop :=
  ∃ w : Multiset G, Supported A w ∧ wordVal (a ::ₘ w) = z
lemma used_of_mem (hw : Supported A w) (ha : a ∈ w) : Used A a (wordVal w) := by
  refine ⟨w.erase a, ?_, by rw [Multiset.cons_erase ha]⟩
  exact fun x hx => hw x (Multiset.mem_of_le (Multiset.erase_le ..) hx)
lemma pivot_self (hs : S ⊆ A) (hb : b ∈ S) : b ∈ pivots A (stamp S b) :=
  mem_filter.mpr ⟨hs hb, S, hs, hb, rfl⟩
omit [DecidableEq G] in
lemma stamp_represented (hs : S ⊆ A) (hb : b ∈ S) :
    ∃ w, Supported A w ∧ wordVal w = stamp S b :=
  ⟨b ::ₘ S.val, (Supported.of_sub hs).cons (hs hb), val_cons_word ..⟩
omit [DecidableEq G] in
lemma stamp_not_subset (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S)
    (hw : w ≤ A.val) : wordVal w ≠ stamp S b := by
  intro e
  have eq := hv hw ((Supported.of_sub hs).cons (hs hb)) (e.trans (val_cons_word ..).symm)
  have hn := Multiset.nodup_of_le hw A.nodup
  rw [eq] at hn
  exact (Multiset.nodup_cons.mp hn).1 hb
def marks (A : Finset G) : Finset (Σ _ : Finset G, G) :=
  A.powerset.sigma fun S => S
def stamps (A : Finset G) : Finset (G × ℕ) :=
  (marks A).image fun m => stamp m.1 m.2
lemma mem_stamps : z ∈ stamps A ↔ ∃ S : Finset G, S ⊆ A ∧ ∃ b ∈ S, stamp S b = z := by
  constructor
  · intro h
    obtain ⟨⟨S,b⟩,hm,e⟩ := mem_image.mp h
    obtain ⟨hs,hb⟩ := mem_sigma.mp hm
    exact ⟨S,mem_powerset.mp hs,b,hb,e⟩
  · rintro ⟨S,hs,b,hb,rfl⟩
    exact mem_image.mpr ⟨⟨S,b⟩, mem_sigma.mpr ⟨mem_powerset.mpr hs,hb⟩,rfl⟩
end
end FormalCuts
end
section
namespace FormalCuts
noncomputable section
def mu : ℝ := 968/100
def weight : ℝ := 57/10
def target : ℝ := 461/100
def V (x u : ℝ) : ℝ :=
  596/100 - 16*x + 33/2*x^2 + u*(-146/10 + 10*x + 5*x^2)
def A (x y : ℝ) : ℝ :=
  2196/100 - 65/2*(x+y) + 33/2*(x^2 + x*y + y^2)
def B (x : ℝ) : ℝ := (1-x)*(-146/10 + 10*x + 5*x^2)
def Q (x y u t : ℝ) : ℝ :=
  (x^2 - x*y + y - t)*V x u + (y^2 - x*y + x - t)*V y (-u)
def H (x y u : ℝ) : ℝ :=
  (x-y)*((1-x)*V x u - (1-y)*V y (-u))
def corr (x y t i : ℝ) : ℝ := (x-t)*(i-x) - (1-x)*(y-t)
def G4 (x y : ℝ) : ℝ := 40 * A x y - (B x + B y)^2
def G5 (x y u t : ℝ) : ℝ :=
  (1-t)^2 + (1/50 + (1+u)*x) *
  ((1-t)*(mu*t + weight*u^2 - target + 2*(1-2*t)*Q x y u t) - 20*(1-2*t)*t*u^2)
def G4pos : Prop := ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ G4 x y
def G5pos : Prop := ∀ x y u t : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    -1 ≤ u → u ≤ 1 → 0 ≤ t → t ≤ 1/2 → 0 ≤ G5 x y u t
theorem hdecomp (x y u : ℝ) :
    H x y u = - A x y * (x-y)^2 + u*(x-y)*(B x+B y) := by
  unfold H A B V
  ring
theorem hbound (x y u : ℝ) (hp : 0 ≤ G4 x y) : H x y u ≤ 10*u^2 := by
  have he : 40*(10*u^2 - H x y u) =
      (20*u-(x-y)*(B x+B y))^2 + G4 x y*(x-y)^2 := by
    rw [hdecomp]
    unfold G4
    ring
  have h : 0 ≤ (20*u-(x-y)*(B x+B y))^2 + G4 x y*(x-y)^2 := by positivity
  linarith only [he, h]
theorem correction (x y u t i : ℝ) :
    i * H x y u - (1-i) * Q x y u t =
    V x u * corr x y t i + V y (-u) * corr y x t i := by
  unfold H Q corr
  ring
def slack (u t : ℝ) : ℝ := mu*t + weight*u^2 - target
def extra (x y u t : ℝ) : ℝ :=
    (1-t)*(slack u t + 2*(1-2*t)*Q x y u t) - 20*(1-2*t)*t*u^2
def price (x y u e : ℝ) : ℝ := (e + max ((1+u)*x) ((1-u)*y))⁻¹
theorem price_pos {x y u e : ℝ} (hx : 0 ≤ x) (hu : -1 ≤ u) (he : 0 < e) :
    0 < price x y u e := by
  have hm : 0 ≤ max ((1+u)*x) ((1-u)*y) :=
    le_trans (mul_nonneg (by linarith : 0 ≤ 1+u) hx) (le_max_left _ _)
  unfold price
  positivity
theorem extra_swap (x y u t : ℝ) : extra y x (-u) t = extra x y u t := by
  unfold extra slack Q
  rw [neg_neg]
  ring
theorem nonedge_one {x y u t e : ℝ} (hx : 0 ≤ x) (hu : -1 ≤ u) (he : 0 < e)
    (he' : e ≤ 1/50) (hg : 0 ≤ G5 x y u t) :
    0 ≤ (1-t)^2 * (e+(1+u)*x)⁻¹ + extra x y u t := by
  have h : 0 ≤ (1+u)*x := mul_nonneg (by linarith) hx
  have hd : 0 < e+(1+u)*x := by positivity
  have hD : 0 < 1/50+(1+u)*x := by positivity
  have hi : 1 ≤ (1/50+(1+u)*x)*(e+(1+u)*x)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hd]
    linarith
  have hh := mul_le_mul_of_nonneg_left hi (sq_nonneg (1-t))
  apply nonneg_of_mul_nonneg_right _ hD
  change 0 ≤ (1-t)^2 + (1/50+(1+u)*x) * extra x y u t at hg
  linarith only [hh, hg]
theorem nonedge (hp : G5pos) {x y u t e : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hu : -1 ≤ u) (hu' : u ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (he : 0 < e) (he' : e ≤ 1/50) :
    0 ≤ (1-t)^2 * price x y u e + extra x y u t := by
  unfold price
  rcases le_total ((1-u)*y) ((1+u)*x) with h | h
  · rw [max_eq_left h]
    exact nonedge_one hx hu he he' (hp x y u t hx hx' hy hy' hu hu' ht ht')
  · rw [max_eq_right h, sub_eq_add_neg, ← extra_swap x y u t]
    exact nonedge_one hy (by linarith) he he'
      (hp y x (-u) t hy hy' hx hx' (by linarith) (by linarith) ht ht')
def coeff (u t : ℝ) : ℝ := 20*(1-2*t)*u^2 - (1-t)*slack u t
def term (x y u t i : ℝ) : ℝ := V x u * corr x y t i
theorem price_certificate (hp : G4pos) (hq : G5pos) {x y u t i e : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hu : -1 ≤ u) (hu' : u ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (he : 0 < e) (he' : e ≤ 1/50) (hi : 0 ≤ i) (hi' : i ≤ 1) :
    0 ≤ (1-t)^2 * ((1-i)*price x y u e + slack u t) +
        coeff u t * (i-t) -
        2*(1-2*t)*(1-t) * (term x y u t i + term y x (-u) t i) := by
  have h1 := mul_nonneg (sub_nonneg.mpr hi')
    (nonedge hq hx hx' hy hy' hu hu' ht ht' he he')
  have hv : 0 ≤ 1-2*t := by linarith
  have h2 := mul_nonneg
    (by have : 0 ≤ 1-t := by linarith
        positivity : 0 ≤ 2*(1-2*t)*(1-t)*i)
    (sub_nonneg.mpr (hbound x y u (hp x y hx hx' hy hy')))
  unfold term
  rw [← correction]
  unfold coeff
  unfold extra at h1
  linarith only [h1,h2]
open Finset
variable {α β : Type*} [Fintype α] [Fintype β]
theorem term_sum_zero (f : α → β → ℝ) (x : α → ℝ) (y : β → ℝ) (u t : ℝ)
    (hr : ∀ a, ∑ b, f a b = Fintype.card β * x a)
    (hm : ∑ b, y b = Fintype.card β * t) :
    ∑ a, ∑ b, term (x a) (y b) u t (f a b) = 0 := by
  apply sum_eq_zero
  intro a _
  simp only [term, corr, ← mul_sum, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul, hr, hm, sub_self, mul_zero]
theorem graph_of_signs (hp : G4pos) (hq : G5pos)
    (f : α → β → ℝ) (x : α → ℝ) (y : β → ℝ) (u t e : ℝ)
    (hx : ∀ a, 0 ≤ x a) (hx' : ∀ a, x a ≤ 1) (hy : ∀ b, 0 ≤ y b) (hy' : ∀ b, y b ≤ 1)
    (hu : -1 ≤ u) (hu' : u ≤ 1) (ht : 0 ≤ t)
    (he : 0 < e) (he' : e ≤ 1/50)
    (hf : ∀ a b, 0 ≤ f a b) (hf' : ∀ a b, f a b ≤ 1)
    (hr : ∀ a, ∑ b, f a b = Fintype.card β * x a)
    (hc : ∀ b, ∑ a, f a b = Fintype.card α * y b)
    (hm : ∑ b, y b = Fintype.card β * t)
    (hm' : ∑ a, x a = Fintype.card α * t) :
    0 ≤ ∑ a, ∑ b, ((1-f a b)*price (x a) (y b) u e + slack u t) := by
  by_cases ht' : t ≤ 1/2
  · have hI : ∑ a, ∑ b, (f a b - t) = 0 := by
      simp only [sum_sub_distrib, hr, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hm']
      ring
    have hT := term_sum_zero f x y u t hr hm
    have hT' := term_sum_zero (fun b a => f a b) y x (-u) t hc hm'
    rw [sum_comm] at hT'
    have hz : 0 ≤ ∑ a, ∑ b, ((1-t)^2 * ((1-f a b)*price (x a) (y b) u e + slack u t) +
        coeff u t * (f a b-t) -
        2*(1-2*t)*(1-t) * (term (x a) (y b) u t (f a b) + term (y b) (x a) (-u) t (f a b))) := by
      apply sum_nonneg
      intro a _
      apply sum_nonneg
      intro b _
      exact price_certificate hp hq (hx a) (hx' a) (hy b) (hy' b)
        hu hu' ht ht' he he' (hf a b) (hf' a b)
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hT, hT',
      add_zero, mul_zero, sub_zero] at hz
    simp only [sum_sub_distrib] at hI
    rw [hI, mul_zero, add_zero] at hz
    rw [show (∑ a, ∑ b, ((1-f a b)*price (x a) (y b) u e + slack u t)) =
      (∑ a, ∑ b, (1-f a b)*price (x a) (y b) u e) + (∑ _a : α, ∑ _b : β, slack u t)
      by simp only [sum_add_distrib]]
    apply nonneg_of_mul_nonneg_right hz
    have : 0 < 1-t := by linarith
    positivity
  · have h : 0 ≤ slack u t := by
      unfold slack mu weight target
      linarith [sq_nonneg u]
    exact sum_nonneg fun a _ => sum_nonneg fun b _ =>
      add_nonneg (mul_nonneg (sub_nonneg.mpr (hf' a b)) (price_pos (hx a) hu he).le) h
end
end FormalCuts
end
section
namespace FormalCuts
open Finset
noncomputable section
open scoped Classical
def sumCuts {α : Type*} [DecidableEq α] (A : Finset α) (f : Finset α → α → α → ℝ) : ℝ :=
  ∑ S ∈ A.powerset, ∑ b ∈ S, ∑ a ∈ A\S, f S b a
def leftDeg {α : Type*} [DecidableEq α] (A : Finset α) (I : Finset α → α → α → Prop) (S : Finset α) (b : α) : ℕ :=
  ((A\S).filter (I S b)).card
def rightDeg {α : Type*} [DecidableEq α] (I : Finset α → α → α → Prop) (S : Finset α) (a : α) : ℕ :=
  (S.filter (fun b => I S b a)).card
end
noncomputable section
def cost (n l r : ℝ) : ℝ := n / (2 * (1 + max l r))
def imbalance (r s : ℝ) : ℝ := (s-r)/(r+s)
lemma weight_cost {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (l k : ℝ) :
    price (l/s) (k/r) (imbalance r s) (2/(r+s)) = cost (r+s) l k := by
  have hn : 0 < r+s := by positivity
  have hL : (1 + imbalance r s) * (l / s) = 2/(r+s)*l := by
    unfold imbalance
    field_simp
    ring
  have hR : (1 - imbalance r s) * (k / r) = 2/(r+s)*k := by
    unfold imbalance
    field_simp
    ring
  unfold price cost
  rw [hL, hR, ← mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2/(r+s)),
      ← mul_one_add, mul_inv, inv_div, div_eq_mul_inv (r+s) (2 * _), mul_inv]
  ring
variable {α β : Type*} [Fintype α] [Fintype β]
theorem finite_graph_bound (hp : G4pos) (hq : G5pos)
    (f : α → β → ℝ) (hf : ∀ a b, 0 ≤ f a b) (hf' : ∀ a b, f a b ≤ 1)
    {r s : ℝ} (er : r = Fintype.card α) (es : s = Fintype.card β)
    (hr : 0 < r) (hs : 0 < s) (hn : 100 ≤ r+s) :
    r*s*(target - weight*(imbalance r s)^2) ≤
      ∑ a, ∑ b, ((1-f a b)*cost (r+s) (∑ j, f a j) (∑ i, f i b) + mu * f a b) := by
  let L : α → ℝ := fun a => ∑ j, f a j
  let R : β → ℝ := fun b => ∑ i, f i b
  let x : α → ℝ := fun a => L a / s
  let y : β → ℝ := fun b => R b / r
  let t := (∑ a, L a)/(r*s)
  have nx (a) : 0 ≤ x a := div_nonneg (sum_nonneg fun b _ => hf a b) hs.le
  have ny (b) : 0 ≤ y b := div_nonneg (sum_nonneg fun a _ => hf a b) hr.le
  have ux (a) : x a ≤ 1 := by
    apply (div_le_one hs).mpr
    calc
      _ ≤ ∑ _ : β, (1 : ℝ) := sum_le_sum fun b _ => hf' a b
      _ = s := by simp [es]
  have uy (b) : y b ≤ 1 := by
    apply (div_le_one hr).mpr
    calc
      _ ≤ ∑ _ : α, (1 : ℝ) := sum_le_sum fun a _ => hf' a b
      _ = r := by simp [er]
  have un : -1 ≤ imbalance r s := by
    apply (le_div_iff₀ (by positivity : 0 < r+s)).mpr
    linarith
  have up : imbalance r s ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < r+s)).mpr
    linarith
  have nt : 0 ≤ t := div_nonneg
    (sum_nonneg fun a _ => sum_nonneg fun b _ => hf a b) (by positivity)
  have re (a) : (∑ b, f a b) = Fintype.card β * x a := by
    rw [← es]
    change L a = s * (L a / s)
    field_simp
  have ce (b) : (∑ a, f a b) = Fintype.card α * y b := by
    rw [← er]
    change R b = r * (R b / r)
    field_simp
  have ym : (∑ b, y b) = Fintype.card β * t := by
    simp only [y, t, ← sum_div, R, L, ← es]
    rw [sum_comm]
    field_simp
  have xm : (∑ a, x a) = Fintype.card α * t := by
    simp only [x, t, ← sum_div, ← er]
    field_simp
  have hc : 2/(r+s) ≤ 1/50 := by
    apply (div_le_iff₀ (by positivity : 0 < r+s)).mpr
    linarith
  have h := graph_of_signs hp hq f x y (imbalance r s) t (2/(r+s))
    nx ux ny uy un up nt (by positivity) hc hf hf' re ce ym xm
  have ht : r*s*t = ∑ a, ∑ b, f a b := by
    change r*s*((∑ a, L a)/(r*s)) = ∑ a, L a
    field_simp
  simp only [x, y, L, R, weight_cost hr hs, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← er, ← es, slack] at h
  simp only [sum_add_distrib, ← mul_sum]
  rw [← ht]
  linarith only [h]
theorem graph_finset_of_signs (hp : G4pos) (hq : G5pos)
    {α β : Type*} (S : Finset α) (T : Finset β)
    (f : α → β → ℝ) (hf : ∀ a ∈ S, ∀ b ∈ T, 0 ≤ f a b)
    (hf' : ∀ a ∈ S, ∀ b ∈ T, f a b ≤ 1) (n : ℝ)
    (he : n = S.card + (T.card : ℝ)) (hn : 100 ≤ n) :
    S.card*T.card*(target - weight*(imbalance S.card T.card)^2) ≤
      ∑ a ∈ S, ∑ b ∈ T, ((1-f a b)*cost n (∑ j ∈ T, f a j) (∑ i ∈ S, f i b) + mu * f a b) := by
  subst n
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  rcases T.eq_empty_or_nonempty with h' | h'
  · simp [h']
  have hr : 0 < (S.card : ℝ) := by exact_mod_cast h.card_pos
  have hs : 0 < (T.card : ℝ) := by exact_mod_cast h'.card_pos
  have hb := finite_graph_bound hp hq (fun a : S => fun b : T => f a b)
    (fun a b => hf a a.property b b.property) (fun a b => hf' a a.property b b.property)
    (by simp) (by simp) hr hs hn
  simp only [Finset.univ_eq_attach] at hb
  refine le_trans hb (le_of_eq ?_)
  conv => rhs; rw [← Finset.sum_attach S]
  refine sum_congr rfl fun a _ => ?_
  conv => rhs; rw [← Finset.sum_attach T]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.sum_attach T (f a), Finset.sum_attach S (fun i => f i b)]
end
end FormalCuts
end
section
namespace FormalCuts
open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}
def edge (A S : Finset G) (b a : G) : Prop :=
  a ∈ pivots A (stamp S b)
lemma internal_pivot (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S)
    (ha : a ∈ S) (e : edge A S b a) : b = a := by
  obtain ⟨_,T,ht,hat,eq⟩ := mem_filter.mp e
  by_contra hba
  have hex : a ::ₘ (S.erase a).val = S.val := by
    rw [erase_val, Multiset.cons_erase ha]
  have h : wordVal T.val = stamp (S.erase a) b := by
    apply add_right_cancel (b := (a,1))
    change stamp T a = _
    rw [eq, stamp, stamp, add_right_comm _ (b,1), ← val_cons_word a, hex]
  exact stamp_not_subset hv ((erase_subset a S).trans hs)
    (mem_erase.mpr ⟨hba,hb⟩) (val_le_iff.mpr ht) h
lemma edge_flip (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ A\S)
    (e : edge A S b a) : edge A (A\S) a b := by
  obtain ⟨_,T,ht,hat,eq⟩ := mem_filter.mp e
  have hbt : b ∉ T := by
    intro hbt
    have e' : edge A T a b := by rw [edge, eq]; exact pivot_self hs hb
    exact (mem_sdiff.mp ha).2 (internal_pivot hv ht hat hbt e' ▸ hb)
  refine mem_filter.mpr ⟨hs hb, A\T, sdiff_subset, mem_sdiff.mpr ⟨hs hb,hbt⟩, ?_⟩
  apply add_right_cancel (b := wordVal S.val)
  unfold stamp
  rw [add_right_comm (wordVal (A\S).val), val_complement hs, add_assoc,
    add_comm (b,1), ← show wordVal T.val + (a,1) = wordVal S.val + (b,1) from eq,
    ← add_assoc, val_complement ht]
lemma edge_flip_iff (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ A\S) :
    edge A S b a ↔ edge A (A\S) a b := by
  refine ⟨edge_flip hv hs hb ha, fun g => ?_⟩
  have hb' : b ∈ A\(A\S) := by rwa [Finset.sdiff_sdiff_eq_self hs]
  simpa only [Finset.sdiff_sdiff_eq_self hs] using edge_flip hv sdiff_subset ha hb' g
lemma left_pivot_count (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) :
    (pivots A (stamp S b)).card = leftDeg A (edge A) S b + 1 := by
  unfold leftDeg
  have ei : (pivots A (stamp S b)).erase b = ((A\S).filter (edge A S b)) := by
    ext x
    rw [mem_erase,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨hne,hx⟩
      exact ⟨⟨(mem_filter.mp hx).1,fun h => hne (internal_pivot hv hs hb h hx).symm⟩,hx⟩
    · rintro ⟨⟨_,h⟩,hx⟩
      exact ⟨fun e => h (e.symm ▸ hb),hx⟩
  rw [← ei,card_erase_add_one (pivot_self hs hb)]
lemma right_pivot_count (hv : UniqueSums A) (hs : S ⊆ A) (ha : a ∈ A\S) :
    (pivots A (stamp (A\S) a)).card = rightDeg (edge A) S a + 1 := by
  rw [left_pivot_count hv sdiff_subset ha, leftDeg,rightDeg,Finset.sdiff_sdiff_eq_self hs]
  congr 2
  exact filter_congr fun b hb => (edge_flip_iff hv hs hb ha).symm
lemma edge_of_used (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ A\S)
    (ua : Used A a (stamp S b)) (ub : Used A b (stamp (A\S) a)) : edge A S b a := by
  obtain ⟨v,hvA,ev⟩ := ua
  obtain ⟨w,hwA,ew⟩ := ub
  have eq : v + w = A.val := by
    symm
    apply hv le_rfl (hvA.add hwA)
    rw [val_add_word]
    apply add_right_cancel (b := ((a,1) + (b,1) : G × ℕ))
    rw [add_add_add_comm (wordVal v), ← val_cons_word, ← val_cons_word, ev,ew,
      stamp,stamp, add_add_add_comm (wordVal S.val), add_comm (wordVal S.val),
      val_complement hs, add_comm (a,1)]
  have hvle : v ≤ A.val := eq ▸ Multiset.le_add_right v w
  have hnodup := Multiset.nodup_of_le hvle A.nodup
  have ha' := (mem_sdiff.mp ha).1
  have hav : a ∈ v := by
    by_contra h
    have hc : a ::ₘ v ≤ A.val := (Multiset.le_iff_subset
      (Multiset.nodup_cons.mpr ⟨h,hnodup⟩)).mpr fun x hx => hvA.cons ha' x hx
    exact stamp_not_subset hv hs hb hc ev
  exact mem_filter.mpr ⟨ha', ⟨v,hnodup⟩, val_le_iff.mp hvle, hav, (val_cons_word ..).symm.trans ev⟩
end
end FormalCuts
end
section
namespace FormalCuts
open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G]
variable {A S P Q : Finset G} {a b : G}
def onPair (A : Finset G) (b a : G) :=
  A.powerset.filter (fun S => b ∈ S ∧ a ∉ S)
lemma sumCuts_by_pair (A : Finset G) (f : Finset G → G → G → ℝ) :
    sumCuts A f = ∑ b ∈ A, ∑ a ∈ A.erase b, ∑ S ∈ onPair A b a, f S b a := by
  let g (S : Finset G) (b a : G) := if b ∈ S ∧ a ∉ S then f S b a else 0
  have swap (S : Finset G) (hs : S ⊆ A) :
      ∑ b ∈ S, ∑ a ∈ A\S, f S b a = ∑ b ∈ A, ∑ a ∈ A.erase b, g S b a := by
    symm
    calc
      _ = ∑ b ∈ A with b ∈ S, ∑ a ∈ A.erase b, g S b a := by
        rw [sum_filter]
        refine sum_congr rfl fun b _ => ?_
        by_cases h : b ∈ S <;> simp [h,g]
      _ = _ := by
        have h : A.filter (fun b => b ∈ S) = S := by
          ext x; exact mem_filter.trans (and_iff_right_of_imp fun h => hs h)
        rw [h]
        refine sum_congr rfl fun b hb => ?_
        have e : (A.erase b).filter (fun a => a ∉ S) = A\S := by
          ext x
          simp only [mem_sdiff,mem_filter,mem_erase]
          exact ⟨fun h => ⟨h.1.2,h.2⟩,
            fun h => ⟨⟨fun xeq => h.2 (xeq.symm ▸ hb),h.1⟩,h.2⟩⟩
        rw [← e,sum_filter]
        simp only [g,hb,true_and]
  calc
    _ = ∑ S ∈ A.powerset, ∑ b ∈ A, ∑ a ∈ A.erase b, g S b a :=
      sum_congr rfl fun S h => swap S (mem_powerset.mp h)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      simp only [onPair, sum_filter,g]
def cylinder (A P Q : Finset G) :=
  A.powerset.filter (fun S => P ⊆ S ∧ Disjoint S Q)
theorem cylinder_card (hp : P ⊆ A) (hq : Q ⊆ A) (hd : Disjoint P Q) :
    (cylinder A P Q).card = 2^(A.card-(P.card+Q.card)) := by
  calc
    _ = (A\(P∪Q)).powerset.card := by
      refine card_bij' (fun S _ => S\P) (fun U _ => U∪P) ?_ ?_ ?_ ?_
      · intro S hs
        obtain ⟨hs,hp',hd'⟩ := mem_filter.mp hs
        refine mem_powerset.mpr ?_
        intro x hx
        obtain ⟨hx,hp''⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨mem_powerset.mp hs hx, fun hm =>
          (mem_union.mp hm).elim hp'' (disjoint_left.mp hd' hx)⟩
      · intro U hu
        have h := mem_powerset.mp hu
        refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (h.trans sdiff_subset) hp),
          subset_union_right, disjoint_left.mpr ?_⟩
        intro x hx xq
        exact (mem_union.mp hx).elim (fun k => (mem_sdiff.mp (h k)).2 (mem_union_right P xq))
          (fun k => disjoint_left.mp hd k xq)
      · intro S hs
        exact sdiff_union_of_subset (mem_filter.mp hs).2.1
      · intro U hu
        have h := mem_powerset.mp hu
        ext x
        rw [mem_sdiff,mem_union]
        exact ⟨fun h => h.1.resolve_right h.2, fun hx =>
          ⟨.inl hx,fun xp => (mem_sdiff.mp (h hx)).2 (mem_union_left Q xp)⟩⟩
    _ = _ := by
      rw [card_powerset, card_sdiff_of_subset (union_subset hp hq), card_union_of_disjoint hd]
lemma cylinder_onPair (A P Q : Finset G) (b a : G) :
    (onPair A b a).filter (fun S => P ⊆ S ∧ Disjoint S Q) = cylinder A (insert b P) (insert a Q) := by
  ext S
  simp only [onPair, cylinder, mem_filter, insert_subset_iff, disjoint_insert_right]
  tauto
end
end FormalCuts
end
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
open scoped Classical in
def ind (p : Prop) : ℚ := if p then 1 else 0
@[simp] theorem ind_true {p : Prop} (hp : p) : ind p = 1 := by simp [ind, hp]
@[simp] theorem ind_false {p : Prop} (hp : ¬p) : ind p = 0 := by simp [ind, hp]
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  by_cases hp : p <;> simp [hp]
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by
  by_cases hp : p <;> simp [hp]
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true hp, ind_true (h hp)]
  · rw [ind_false hp]
    exact ind_nonneg q
section Mean
variable {Ω ι : Type*} [Fintype Ω]
def mean (f : Ω → ℚ) : ℚ := (∑ ω, f ω) / Fintype.card Ω
def prob (E : Ω → Prop) : ℚ := mean (fun ω => ind (E ω))
theorem mean_mono {f g : Ω → ℚ} (h : ∀ ω, f ω ≤ g ω) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun ω _ => h ω)) (by positivity)
@[simp] theorem mean_const [Nonempty Ω] (q : ℚ) : mean (fun _ : Ω => q) = q := by
  have hc : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, mul_div_cancel_left₀ q hc]
theorem mean_sum (s : Finset ι) (f : ι → Ω → ℚ) :
    mean (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, mean (f i) := by
  unfold mean
  rw [sum_comm, sum_div]
theorem mean_add (f g : Ω → ℚ) :
    mean (fun ω => f ω + g ω) = mean f + mean g := by
  simp only [mean, sum_add_distrib, add_div]
theorem mean_sub (f g : Ω → ℚ) :
    mean (fun ω => f ω - g ω) = mean f - mean g := by
  simp only [mean, sum_sub_distrib, sub_div]
theorem mean_mul (q : ℚ) (f : Ω → ℚ) :
    mean (fun ω => q * f ω) = q * mean f := by
  simp only [mean, ← mul_sum, mul_div_assoc]
theorem prob_congr {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    prob E = prob F := by rw [show E = F from funext (fun ω => propext (h ω))]
theorem prob_mono {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    prob E ≤ prob F := mean_mono (fun ω => ind_mono (h ω))
theorem prob_nonneg (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob mean
  exact div_nonneg (sum_nonneg (fun _ _ => ind_nonneg _)) (by positivity)
@[simp] theorem prob_true [Nonempty Ω] : prob (fun _ : Ω => True) = 1 := by
  simp [prob]
theorem prob_le_sum {E : Ω → Prop} (s : Finset ι) (F : ι → Ω → Prop)
    (h : ∀ ω, E ω → ∃ i ∈ s, F i ω) : prob E ≤ ∑ i ∈ s, prob (F i) := by
  unfold prob
  rw [← mean_sum]
  apply mean_mono
  intro ω
  by_cases hω : E ω
  · obtain ⟨i,hi,hF⟩ := h ω hω
    exact (ind_mono (fun _ => hF)).trans (single_le_sum (f := fun j => ind (F j ω))
      (fun _ _ => ind_nonneg _) hi)
  · rw [ind_false hω]
    exact sum_nonneg (fun _ _ => ind_nonneg _)
theorem prob_partition {E : Ω → Prop} (s : Finset ι) (F : ι → Ω → Prop)
    (h : ∀ ω, E ω ↔ ∃ i ∈ s, F i ω)
    (unique : ∀ ω i, i ∈ s → ∀ j ∈ s, F i ω → F j ω → i = j) :
    prob E = ∑ i ∈ s, prob (F i) := by
  unfold prob
  rw [← mean_sum]
  congr 1
  funext ω
  by_cases hω : E ω
  · obtain ⟨i,hi,hF⟩ := (h ω).mp hω
    rw [sum_eq_single_of_mem i hi, ind_true hω, ind_true hF]
    intro j hj hji
    exact ind_false (fun hFj => hji (unique ω j hj i hi hFj hF))
  · rw [ind_false hω]
    exact (sum_eq_zero (fun i hi => ind_false (fun hFi => hω ((h ω).mpr ⟨i,hi,hFi⟩)))).symm
theorem prob_disjoint_sum_le [Nonempty Ω] (s : Finset ι) (F : ι → Ω → Prop)
    (unique : ∀ ω i, i ∈ s → ∀ j ∈ s, F i ω → F j ω → i = j) :
    ∑ i ∈ s, prob (F i) ≤ 1 := by
  rw [← prob_partition (E := fun ω => ∃ i ∈ s, F i ω) s F (fun _ => Iff.rfl) unique,
    ← prob_true (Ω := Ω)]
  exact prob_mono fun _ _ => trivial
end Mean
abbrev Ranking (α : Type*) [Fintype α] := α ≃ Fin (Fintype.card α)
variable {α : Type*} [Fintype α] [DecidableEq α]
instance rankingNonempty (α : Type*) [Fintype α] : Nonempty (Ranking α) :=
  ⟨Fintype.equivFin α⟩
def flipAt (x y : α) (σ : Ranking α) : Ranking α := (Equiv.swap x y).trans σ
@[simp] theorem flipAt_apply (x y z : α) (σ : Ranking α) :
    flipAt x y σ z = σ (Equiv.swap x y z) := rfl
@[simp] theorem flipAt_twice (x y : α) (σ : Ranking α) :
    flipAt x y (flipAt x y σ) = σ := by
  ext i
  simp
theorem prob_flip (x y : α) (E : Ranking α → Prop) :
    prob (fun σ => E (flipAt x y σ)) = prob E := by
  let e : Equiv.Perm (Ranking α) :=
    ⟨flipAt x y, flipAt x y, flipAt_twice x y, flipAt_twice x y⟩
  unfold prob mean
  exact congrArg (fun q : ℚ => q / Fintype.card (Ranking α))
    (Equiv.sum_comp e (fun σ => ind (E σ)))
omit [Fintype α] in
theorem swap_mem {x y : α} {S : Finset α} (hx : x ∈ S) (hy : y ∈ S) {z : α}
    (hz : z ∈ S) : Equiv.swap x y z ∈ S := by
  by_cases h : z = x
  · simpa [h] using hy
  by_cases k : z = y
  · simpa [k] using hx
  rwa [Equiv.swap_apply_of_ne_of_ne h k]
def Stable (S : Finset α) (E : Ranking α → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ σ, E (flipAt x y σ) ↔ E σ
theorem Stable.mono {S T : Finset α} {E : Ranking α → Prop}
    (h : Stable S E) (ht : T ⊆ S) : Stable T E :=
  fun x hx y hy => h x (ht hx) y (ht hy)
theorem Stable.and {S : Finset α} {E F : Ranking α → Prop}
    (he : Stable S E) (hf : Stable S F) : Stable S (fun σ => E σ ∧ F σ) :=
  fun x hx y hy σ => and_congr (he x hx y hy σ) (hf x hx y hy σ)
def Extreme (first : Bool) (σ : Ranking α) (S : Finset α) (x : α) : Prop :=
  ∀ y ∈ S, if first then σ x ≤ σ y else σ y ≤ σ x
omit [DecidableEq α] in
theorem extreme_exists (first : Bool) (σ : Ranking α) (S : Finset α) (hne : S.Nonempty) :
    ∃ x ∈ S, Extreme first σ S x := by
  cases first
  · simpa [Extreme] using S.exists_max_image (fun x => σ x) hne
  · simpa [Extreme] using S.exists_min_image (fun x => σ x) hne
omit [DecidableEq α] in
theorem extreme_unique {first : Bool} {σ : Ranking α} {S : Finset α} {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) (ex : Extreme first σ S x) (ey : Extreme first σ S y) :
    x = y := by
  have h := ex y hy
  have k := ey x hx
  apply σ.injective
  cases first <;> simp only [Bool.false_eq_true, if_false, if_true] at h k
  · exact le_antisymm k h
  · exact le_antisymm h k
theorem extreme_flip {first : Bool} {x y z : α} {S : Finset α} (hx : x ∈ S) (hy : y ∈ S)
    (σ : Ranking α) :
    Extreme first (flipAt x y σ) S z ↔ Extreme first σ S (Equiv.swap x y z) := by
  constructor
  · intro h t ht
    simpa only [flipAt_apply, Equiv.swap_apply_self] using h _ (swap_mem hx hy ht)
  · intro h t ht
    exact h _ (swap_mem hx hy ht)
theorem extreme_stable {x : α} {S T : Finset α} (hT : T ⊆ S) (hx : x ∉ T)
    (first : Bool) : Stable T (fun σ => Extreme first σ S x) := by
  intro y hy z hz σ
  have hxy : x ≠ y := fun e => hx (e.symm ▸ hy)
  have hxz : x ≠ z := fun e => hx (e.symm ▸ hz)
  change Extreme first (flipAt y z σ) S x ↔ Extreme first σ S x
  rw [extreme_flip (hT hy) (hT hz), Equiv.swap_apply_of_ne_of_ne hxy hxz]
theorem extreme_stable_off {x : α} {S T : Finset α} (hx : x ∈ S) (hd : Disjoint T S)
    (first : Bool) : Stable T (fun σ => Extreme first σ S x) := by
  intro y hy z hz σ
  have fixed (u : α) (hu : u ∈ S) : flipAt y z σ u = σ u := by
    have ne (v : α) (hv : v ∈ T) : u ≠ v :=
      fun h => disjoint_left.mp hd hv (h ▸ hu)
    rw [flipAt_apply, Equiv.swap_apply_of_ne_of_ne (ne y hy) (ne z hz)]
  unfold Extreme
  exact forall_congr' (fun u => forall_congr' (fun hu => by rw [fixed x hx, fixed u hu]))
theorem prob_extreme {S : Finset α} {x : α} {E : Ranking α → Prop}
    (he : Stable S E) (first : Bool) (hx : x ∈ S) :
    (S.card : ℚ) * prob (fun σ => E σ ∧ Extreme first σ S x) = prob E := by
  let F (u : α) (σ : Ranking α) := E σ ∧ Extreme first σ S u
  have same (y : α) (hy : y ∈ S) : prob (F y) = prob (F x) := by
    rw [← prob_flip x y (F y)]
    apply prob_congr
    intro σ
    unfold F
    rw [he x hx y hy, extreme_flip hx hy, Equiv.swap_apply_right]
  have partition := prob_partition (E := E) S F (by
    intro σ
    constructor
    · intro h
      obtain ⟨u,hu,hu'⟩ := extreme_exists first σ S ⟨x,hx⟩
      exact ⟨u,hu,h,hu'⟩
    · rintro ⟨u,_,h,_⟩
      exact h) (fun _ _ hi _ hj hf hg => extreme_unique hi hj hf.2 hg.2)
  rw [sum_congr rfl same, sum_const, nsmul_eq_mul] at partition
  exact partition.symm
end
end Research.Modulus.SignedRows
end
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
def cost (p q : ℕ) : ℚ := 1 / ((p+q).choose p : ℚ)
def mass (p q : ℕ) : ℚ := 1 / (2 : ℚ)^(p+q)
def ratio (p q : ℕ) : ℚ := ((p+q).choose p : ℚ) / 2^(p+q)
theorem choose_pos (p q : ℕ) : (0 : ℚ) < (p+q).choose p := by
  exact_mod_cast Nat.choose_pos (Nat.le_add_right p q)
theorem cost_pos (p q : ℕ) : 0 < cost p q :=
  div_pos one_pos (choose_pos p q)
theorem mass_pos (p q : ℕ) : 0 < mass p q := by
  unfold mass
  positivity
theorem ratio_mul_cost (p q : ℕ) : ratio p q * cost p q = mass p q := by
  have hc := (choose_pos p q).ne'
  unfold ratio cost mass
  field_simp
variable {α ι : Type*}
def Crossing (s : Finset ι) (P Q : ι → Finset α) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ x ∈ P i, x ∈ Q j
theorem Crossing.mono {s t : Finset ι} {P Q : ι → Finset α}
    (h : Crossing s P Q) (ht : t ⊆ s) : Crossing t P Q :=
  fun i hi j hj => h i (ht hi) j (ht hj)
theorem Crossing.symm {s : Finset ι} {P Q : ι → Finset α}
    (h : Crossing s P Q) : Crossing s Q P := by
  intro i hi j hj hne
  obtain ⟨x,hx,hy⟩ := h j hj i hi hne.symm
  exact ⟨x,hy,hx⟩
theorem Crossing.strip [DecidableEq α] {s : Finset ι} {P Q : ι → Finset α}
    (h : Crossing s P Q) (U : Finset α)
    (hu : ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ P i, x ∈ Q j → x ∉ U) :
    Crossing s (fun i => P i \ U) (fun i => Q i \ U) := by
  intro i hi j hj hne
  obtain ⟨x,hx,hy⟩ := h i hi j hj hne
  have no := hu i hi j hj x hx hy
  exact ⟨x,mem_sdiff.mpr ⟨hx,no⟩,mem_sdiff.mpr ⟨hy,no⟩⟩
variable [Fintype α]
def Sep (σ : Ranking α) (P Q : Finset α) : Prop :=
  ∀ x ∈ P, ∀ y ∈ Q, σ x < σ y
theorem Sep.mono {σ : Ranking α} {P Q P' Q' : Finset α}
    (h : Sep σ P Q) (hl : P' ⊆ P) (hr : Q' ⊆ Q) : Sep σ P' Q' :=
  fun x hx y hy => h x (hl hx) y (hr hy)
theorem Crossing.unique_sep {s : Finset ι} {P Q : ι → Finset α} (h : Crossing s P Q)
    (σ : Ranking α) (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s)
    (h1 : Sep σ (P i) (Q i)) (h2 : Sep σ (P j) (Q j)) : i = j := by
  by_contra ne
  obtain ⟨x,hx,hy⟩ := h i hi j hj ne
  obtain ⟨y,hz,hw⟩ := h j hj i hi (Ne.symm ne)
  exact lt_asymm (h1 x hx y hw) (h2 y hz x hy)
variable [DecidableEq α]
theorem sep_stable {S P Q : Finset α} (hp : S ⊆ P ∨ Disjoint S P)
    (hq : S ⊆ Q ∨ Disjoint S Q) : Stable S (fun σ => Sep σ P Q) := by
  intro x hx y hy σ
  have good (A : Finset α) (ha : S ⊆ A ∨ Disjoint S A) {z : α} (hz : z ∈ A) :
      Equiv.swap x y z ∈ A := by
    rcases ha with h | h
    · exact swap_mem (h hx) (h hy) hz
    · have hne (u : α) (hu : u ∈ S) : z ≠ u :=
        fun e => disjoint_left.mp h hu (e ▸ hz)
      rwa [Equiv.swap_apply_of_ne_of_ne (hne _ hx) (hne _ hy)]
  have step (τ : Ranking α) (h : Sep τ P Q) : Sep (flipAt x y τ) P Q :=
    fun a ha b hb => h _ (good _ hp ha) _ (good _ hq hb)
  exact ⟨fun h => by simpa only [flipAt_twice] using step _ h, step σ⟩
private theorem sep_first_iff {σ : Ranking α} {P Q : Finset α} (hd : Disjoint P Q)
    (hne : P.Nonempty) :
    Sep σ P Q ↔ ∃ x ∈ P, Extreme true σ (P ∪ Q) x ∧ Sep σ (P.erase x) Q := by
  constructor
  · intro h
    obtain ⟨x,hx,hmin⟩ := P.exists_min_image (fun x => σ x) hne
    refine ⟨x,hx,?_,h.mono (erase_subset _ _) (Subset.refl _)⟩
    intro y hy
    simp only [if_true]
    rcases mem_union.mp hy with hy | hy
    · exact hmin y hy
    · exact (h x hx y hy).le
  · rintro ⟨x,hx,e,h⟩ a ha b hb
    by_cases hax : a = x
    · subst a
      have le : σ x ≤ σ b := e b (mem_union_right _ hb)
      exact lt_of_le_of_ne le (fun eq => disjoint_left.mp hd hx ((σ.injective eq).symm ▸ hb))
    · exact h a (mem_erase.mpr ⟨hax,ha⟩) b hb
private theorem choose_step {p : ℕ} (h : p ≠ 0) (q : ℕ) :
    (p : ℚ) * (p+q).choose p =
    ((p+q : ℕ) : ℚ) * (p-1+q).choose (p-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  norm_cast
  rw [Nat.succ_sub_one, Nat.succ_add, mul_comm, ← Nat.add_one_mul_choose_eq]
theorem prob_sep_mul_of_stable (P Q : Finset α) (E : Ranking α → Prop)
    (hd : Disjoint P Q) (hE : Stable (P ∪ Q) E) :
    ((P.card+Q.card).choose P.card : ℚ) * prob (fun σ => E σ ∧ Sep σ P Q) = prob E := by
  induction P using Finset.strongInductionOn generalizing E with
  | _ P ih =>
    by_cases hn : P = ∅
    · simp [hn, Sep]
    have hne := nonempty_iff_ne_empty.mpr hn
    have hc := card_pos.mpr hne
    let U := P ∪ Q
    let B (x : α) (σ : Ranking α) := E σ ∧ Extreme true σ U x
    let F (x : α) (σ : Ranking α) := B x σ ∧ Sep σ (P.erase x) Q
    have partition :
        prob (fun σ => E σ ∧ Sep σ P Q) = ∑ x ∈ P, prob (F x) := by
      apply prob_partition
      · intro σ
        rw [sep_first_iff hd hne]
        constructor
        · rintro ⟨e,x,hx,a,b⟩
          exact ⟨x,hx,⟨e,a⟩,b⟩
        · rintro ⟨x,hx,⟨e,a⟩,b⟩
          exact ⟨e,x,hx,a,b⟩
      · intro σ x hx y hy a b
        exact extreme_unique (mem_union_left _ hx) (mem_union_left _ hy) a.1.2 b.1.2
    have count (x : α) (hx : x ∈ P) :
        ((P.card+Q.card : ℕ) : ℚ) * (((P.card-1+Q.card).choose (P.card-1) : ℚ) *
          prob (F x)) = prob E := by
      have sub : P.erase x ∪ Q ⊆ U := union_subset_union (erase_subset _ _) (Subset.refl _)
      have off : x ∉ P.erase x ∪ Q := by simp [disjoint_left.mp hd hx]
      have stable : Stable (P.erase x ∪ Q) (B x) :=
        (hE.mono sub).and (extreme_stable sub off true)
      have h := ih (P.erase x) (erase_ssubset hx) (B x)
        (hd.mono_left (erase_subset _ _)) stable
      rw [card_erase_of_mem hx] at h
      unfold F
      rw [h, ← card_union_of_disjoint hd]
      exact prob_extreme hE true (mem_union_left _ hx)
    apply mul_left_cancel₀ (show (P.card : ℚ) ≠ 0 by positivity)
    rw [partition, ← mul_assoc, choose_step hc.ne', mul_assoc, mul_sum]
    simp_rw [mul_sum]
    rw [sum_congr rfl count, sum_const, nsmul_eq_mul]
theorem prob_sep (P Q : Finset α) (hd : Disjoint P Q) :
    prob (fun σ => Sep σ P Q) = cost P.card Q.card := by
  have h := prob_sep_mul_of_stable P Q (fun _ => True) hd (fun _ _ _ _ _ => Iff.rfl)
  simp only [true_and, prob_true] at h
  exact (eq_div_iff (choose_pos _ _).ne').mpr ((mul_comm _ _).trans h)
theorem bollobas {s : Finset ι} {P Q : ι → Finset α}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (h : Crossing s P Q) :
    ∑ i ∈ s, cost (P i).card (Q i).card ≤ 1 := by
  calc
    _ = ∑ i ∈ s, prob (fun σ => Sep σ (P i) (Q i)) :=
      sum_congr rfl (fun i hi => (prob_sep _ _ (hd i hi)).symm)
    _ ≤ 1 := prob_disjoint_sum_le _ _ h.unique_sep
theorem mass_bound {s : Finset ι} {P Q : ι → Finset α}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (h : Crossing s P Q)
    {c : ℚ} (hc : 0 ≤ c) (hr : ∀ i ∈ s, ratio (P i).card (Q i).card ≤ c) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ c := by
  calc
    _ ≤ ∑ i ∈ s, c * cost (P i).card (Q i).card := by
      apply sum_le_sum
      intro i hi
      rw [← ratio_mul_cost]
      exact mul_le_mul_of_nonneg_right (hr i hi) (cost_pos _ _).le
    _ ≤ c := by rw [← mul_sum]; exact mul_le_of_le_one_right hc (bollobas hd h)
end
end Research.Modulus.SignedRows
end
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
theorem ratio_from {k : ℕ} {c : ℚ} (hc : 0 ≤ c)
    (base : (k.choose (k / 2) : ℚ) ≤ c * 2^k)
    {p q : ℕ} (size : k ≤ p + q) : ratio p q ≤ c := by
  have bound (n : ℕ) (hn : k ≤ n) : ∀ i : ℕ, (n.choose i : ℚ) ≤ c * 2^n := by
    induction n, hn using Nat.le_induction with
    | base =>
      intro i
      exact (show (k.choose i : ℚ) ≤ k.choose (k/2) by
        exact_mod_cast Nat.choose_le_middle i k).trans base
    | succ n _ ih =>
      intro i
      rw [pow_succ]
      have h : 0 ≤ c * 2^n := by positivity
      cases i with
      | zero =>
        have hz := ih 0
        simp only [Nat.choose_zero_right, Nat.cast_one] at hz ⊢
        linarith
      | succ i =>
        rw [Nat.choose_succ_succ, Nat.cast_add]
        linarith [ih i, ih (i+1)]
  exact (div_le_iff₀ (by positivity : 0 < (2:ℚ)^(p+q))).mpr (bound _ size p)
theorem ratio_one {p q : ℕ} (h : 1 ≤ p+q) : ratio p q ≤ 1/2 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h
theorem ratio_three {p q : ℕ} (h : 3 ≤ p+q) : ratio p q ≤ 3/8 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h
theorem ratio_five {p q : ℕ} (h : 5 ≤ p+q) : ratio p q ≤ 5/16 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h
theorem ratio_seven {p q : ℕ} (h : 7 ≤ p+q) : ratio p q ≤ 35/128 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h
theorem ratio_ten {p q : ℕ} (h : 10 ≤ p+q) : ratio p q ≤ 63/256 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h
theorem ratio_two_except {p q : ℕ} (h : 2 ≤ p+q) (no : ¬(p = 1 ∧ q = 1)) :
    ratio p q ≤ 3/8 := by
  by_cases big : 3 ≤ p+q
  · exact ratio_three big
  have hp : p ≤ 2 := by omega
  have hq : q ≤ 2 := by omega
  interval_cases p <;> interval_cases q <;> first | omega | norm_num [ratio,Nat.choose]
theorem ratio_four_except {p q : ℕ} (h : 4 ≤ p+q) (no : ¬(p = 2 ∧ q = 2)) :
    ratio p q ≤ 5/16 := by
  by_cases big : 5 ≤ p+q
  · exact ratio_five big
  have hp : p ≤ 4 := by omega
  have hq : q ≤ 4 := by omega
  interval_cases p <;> interval_cases q <;> first | omega | norm_num [ratio,Nat.choose]
theorem mass_remove (p q i j : ℕ) :
    mass (p+i) (q+j) = mass i j * mass p q := by
  unfold mass
  rw [show p + i + (q + j) = i + j + (p + q) by omega, pow_add]
  ring
def interleave (p q i j : ℕ) : ℚ :=
  (((p+q).choose p : ℚ) * (i+j).choose i) / ((p+i+(q+j)).choose (p+i) : ℚ)
theorem interleave_cost (p q i j : ℕ) :
    cost (p+i) (q+j) = interleave p q i j * cost p q * cost i j := by
  have hp := (choose_pos p q).ne'
  have hi := (choose_pos i j).ne'
  have ha := (choose_pos (p+i) (q+j)).ne'
  unfold cost interleave
  field_simp
private theorem adjacent_binom (q : ℕ) :
    (2*q+4).choose (q+1) ≤ 4 * (2*q+2).choose q := by
  have a := Nat.add_one_mul_choose_eq (2*q+3) q
  have b := Nat.choose_mul_succ_eq (2*q+2) q
  rw [show 2*q+2+1-q = q+3 by omega] at b
  have pos : 0 < (q+1)*(q+3) := by positivity
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = (2*q+4) * ((2*q+2).choose q * (2*q+3)) := by
      rw [← mul_assoc, ← a, mul_assoc (2*q+4), ← b]
    _ ≤ _ := by
      have h := Nat.mul_le_mul_right ((2*q+2).choose q)
        (show (2*q+4)*(2*q+3) ≤ 4*((q+1)*(q+3)) by nlinarith)
      convert h using 1 <;> ring
private theorem ratio_boundary (q : ℕ) :
    4 * (2*q+2).choose q ≤ 2^(2*q+2) := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [show 2*(q+1)+2 = 2*q+2+2 by omega, pow_add]
    calc
      _ ≤ 4 * (4 * (2*q+2).choose q) := Nat.mul_le_mul_left _ (adjacent_binom q)
      _ ≤ _ := by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
        Nat.mul_le_mul_left 4 ih
theorem ratio_imbalance {p q : ℕ} (h : q+2 ≤ p) : ratio p q ≤ 1/4 := by
  have bound : 4 * (p+q).choose q ≤ 2^(p+q) := by
    induction p, h using Nat.le_induction with
    | base =>
      rw [show q+2+q = 2*q+2 by omega]
      exact ratio_boundary q
    | succ p hp ih =>
      rw [show p.succ+q = p+q+1 by omega, pow_succ]
      have a := Nat.choose_mul_succ_eq (p+q) q
      rw [show p+q+1-q = p+1 by omega] at a
      have step : (p+q+1).choose q ≤ (p+q).choose q * 2 := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < p+1 by omega)
        rw [← a, mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      exact (Nat.mul_le_mul_left 4 step).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right 2 ih)
  unfold ratio
  rw [Nat.choose_symm_add]
  apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℚ) < 4)).mpr
  rw [one_mul,mul_comm]
  exact_mod_cast bound
theorem sum_mass_strip {α : Type*} [DecidableEq α] {U V : ι → Finset α} {X Y : Finset α}
    (hx : ∀ i ∈ s, X ⊆ U i) (hy : ∀ i ∈ s, Y ⊆ V i) :
    ∑ i ∈ s, mass (U i).card (V i).card =
      mass X.card Y.card * ∑ i ∈ s, mass (U i \ X).card (V i \ Y).card := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← mass_remove, card_sdiff_of_subset (hx i hi), card_sdiff_of_subset (hy i hi),
    Nat.sub_add_cancel (card_le_card (hx i hi)), Nat.sub_add_cancel (card_le_card (hy i hi))]
end
end Research.Modulus.SignedRows
end
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}
structure Board (A : Finset (ZMod N)) : Prop where
  valid : Valid A
  double : ∀ x ∈ A, ∀ y ∈ A, x+x = y+y → x = y
def disp {G : Type*} [AddCommGroup G] (P Q : Finset G) : G := P.val.sum - Q.val.sum
structure Rows (A : Finset (ZMod N)) (s : Finset ι)
    (P Q : ι → Finset (ZMod N)) : Prop where
  pos : ∀ i ∈ s, P i ⊆ A
  neg : ∀ i ∈ s, Q i ⊆ A
  disj : ∀ i ∈ s, Disjoint (P i) (Q i)
  inj : ∀ i ∈ s, ∀ j ∈ s, P i = P j → Q i = Q j → i = j
structure Fixed (A : Finset (ZMod N)) (s : Finset ι)
    (P Q : ι → Finset (ZMod N)) (z : ZMod N) : Prop extends Rows A s P Q where
  shift : ∀ i ∈ s, disp (P i) (Q i) = z
theorem Rows.mono (h : Rows A s P Q) (ht : t ⊆ s) : Rows A t P Q where
  pos i hi := h.pos i (ht hi)
  neg i hi := h.neg i (ht hi)
  disj i hi := h.disj i (ht hi)
  inj i hi j hj := h.inj i (ht hi) j (ht hj)
theorem Fixed.mono (h : Fixed A s P Q z) (ht : t ⊆ s) : Fixed A t P Q z where
  toRows := h.toRows.mono ht
  shift i hi := h.shift i (ht hi)
theorem Fixed.symm (h : Fixed A s P Q z) : Fixed A s Q P (-z) where
  pos := h.neg
  neg := h.pos
  disj i hi := (h.disj i hi).symm
  inj i hi j hj eq eq' := h.inj i hi j hj eq' eq
  shift i hi := by rw [← h.shift i hi]; exact (neg_sub _ _).symm
theorem val_sum_id {G : Type*} [AddCommGroup G] (s : Finset G) :
    s.val.sum = ∑ x ∈ s, x := by
  rw [sum_eq_multiset_sum]; exact (congrArg Multiset.sum (Multiset.map_id _)).symm
theorem cross_of_disp (hv : Valid A) {L R S T : Finset (ZMod N)}
    (hL : L ⊆ A) (hR : R ⊆ A) (hS : S ⊆ A) (hT : T ⊆ A)
    (hd : Disjoint L R) (he : Disjoint S T)
    (size : L.card + T.card = S.card + R.card)
    (shift : disp L R = disp S T)
    (distinct : L = S → R = T → False) : ∃ x ∈ L, x ∈ T := by
  apply not_disjoint_iff.mp
  intro ht
  have sub : L.val + T.val ≤ A.val := by
    change (L.disjUnion T ht).val ≤ A.val
    apply val_le_iff.mpr
    intro x hx
    exact (mem_disjUnion.mp hx).elim (fun k => hL k) (fun k => hT k)
  have incl : ∀ x ∈ S.val + R.val, x ∈ A := by
    intro x hx
    exact (Multiset.mem_add.mp hx).elim (fun k => hS k) (fun k => hR k)
  have eq : S.val + R.val = L.val + T.val := by
    apply subword_eq_of_valid hv sub incl
    · rw [Multiset.card_add, Multiset.card_add]
      exact size.symm
    · rw [Multiset.sum_add, Multiset.sum_add]
      exact (sub_eq_sub_iff_add_eq_add.mp shift).symm
  have ls : L = S := by
    ext x
    constructor
    · intro hx
      have hy : x ∈ S.val + R.val := eq.symm ▸ Multiset.mem_add.mpr (Or.inl hx)
      exact (Multiset.mem_add.mp hy).resolve_right (disjoint_left.mp hd hx)
    · intro hx
      have hy : x ∈ L.val + T.val := eq ▸ Multiset.mem_add.mpr (Or.inl hx)
      exact (Multiset.mem_add.mp hy).resolve_right (disjoint_left.mp he hx)
  rw [ls] at eq
  exact distinct ls (val_inj.mp (add_left_cancel eq))
theorem Fixed.crossing (h : Fixed A s P Q z) (hv : Valid A)
    (gain : ∀ i ∈ s, ∀ j ∈ s, (P i).card + (Q j).card = (P j).card + (Q i).card) :
    Crossing s P Q := by
  intro i hi j hj hne
  exact cross_of_disp hv (h.pos i hi) (h.neg i hi) (h.pos j hj) (h.neg j hj)
    (h.disj i hi) (h.disj j hj) (gain i hi j hj)
    ((h.shift i hi).trans (h.shift j hj).symm) (fun p q => hne (h.inj i hi j hj p q))
theorem Fixed.crossing_of_gain (h : Fixed A s P Q z) (hv : Valid A)
    {k : ℕ} (gain : ∀ i ∈ s, (P i).card = (Q i).card + k) :
    Crossing s P Q :=
  h.crossing hv (fun i hi j hj => by rw [gain i hi, gain j hj]; omega)
theorem Fixed.crossing_of_balanced (h : Fixed A s P Q z) (hv : Valid A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) : Crossing s P Q :=
  h.crossing_of_gain hv (k := 0) bal
theorem Board.difference (h : Board A) {x y u v : ZMod N}
    (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (hne : x ≠ y) (hne' : u ≠ v) (eq : x-y = u-v) : x = u ∧ y = v := by
  by_contra no
  have sep : Disjoint ({x} : Finset _) {y} := by simp [hne]
  have sep' : Disjoint ({u} : Finset _) {v} := by simp [hne']
  have diff : disp {x} {y} = disp {u} {v} := by simpa [disp, val_sum_id] using eq
  have neq : ({x} : Finset _) = {u} → ({y} : Finset _) = {v} → False :=
    fun p q => no ⟨singleton_inj.mp p, singleton_inj.mp q⟩
  have one := cross_of_disp h.valid (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
    (singleton_subset_iff.mpr hu) (singleton_subset_iff.mpr hv)
    sep sep' (by simp) diff neq
  have two := cross_of_disp h.valid (singleton_subset_iff.mpr hu) (singleton_subset_iff.mpr hv)
    (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
    sep' sep (by simp) diff.symm (fun p q => neq p.symm q.symm)
  obtain rfl : x = v := by simpa using one
  obtain rfl : u = y := by simpa using two
  exact hne (h.double _ hx _ hy (sub_eq_sub_iff_add_eq_add.mp eq))
theorem Board.singleton_unique (h : Board A) {L R S T : Finset (ZMod N)}
    (hL : L ⊆ A) (hR : R ⊆ A) (hS : S ⊆ A) (hT : T ⊆ A)
    (hd : Disjoint L R) (he : Disjoint S T)
    (l : L.card = 1) (r : R.card = 1) (a : S.card = 1) (b : T.card = 1)
    (eq : disp L R = disp S T) : L = S ∧ R = T := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp l
  obtain ⟨y,rfl⟩ := card_eq_one.mp r
  obtain ⟨u,rfl⟩ := card_eq_one.mp a
  obtain ⟨v,rfl⟩ := card_eq_one.mp b
  simp only [singleton_subset_iff] at hL hR hS hT
  simp [disp] at eq
  obtain ⟨rfl,rfl⟩ := h.difference hL hR hS hT (by simpa using hd) (by simpa using he) eq
  exact ⟨rfl,rfl⟩
theorem Fixed.singleton_bound (h : Fixed A s P Q z) (board : Board A)
    (hp : ∀ i ∈ s, (P i).card = 1) (hq : ∀ i ∈ s, (Q i).card = 1) :
    s.card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have eq := board.singleton_unique (h.pos i hi) (h.neg i hi) (h.pos j hj) (h.neg j hj)
    (h.disj i hi) (h.disj j hj) (hp i hi) (hq i hi) (hp j hj) (hq j hj)
    ((h.shift i hi).trans (h.shift j hj).symm)
  exact h.inj i hi j hj eq.1 eq.2
theorem disp_strip {G : Type*} [AddCommGroup G] [DecidableEq G]
    {L R X Y : Finset G} (hl : X ⊆ L) (hr : Y ⊆ R) :
    disp (L \ X) (R \ Y) = disp L R - disp X Y := by
  simp only [disp,val_sum_id]
  rw [← sum_sdiff (f := fun x => x) hl, ← sum_sdiff (f := fun x => x) hr]
  abel
theorem Fixed.strip (h : Fixed A s P Q z) {X Y : Finset (ZMod N)}
    (hx : ∀ i ∈ s, X ⊆ P i) (hy : ∀ i ∈ s, Y ⊆ Q i) :
    Fixed A s (fun i => P i \ X) (fun i => Q i \ Y) (z - disp X Y) where
  pos i hi := sdiff_subset.trans (h.pos i hi)
  neg i hi := sdiff_subset.trans (h.neg i hi)
  disj i hi := (h.disj i hi).mono sdiff_subset sdiff_subset
  inj i hi j hj p q := h.inj i hi j hj
    (by rw [← sdiff_union_of_subset (hx i hi), ← sdiff_union_of_subset (hx j hj), p])
    (by rw [← sdiff_union_of_subset (hy i hi), ← sdiff_union_of_subset (hy j hj), q])
  shift i hi := by
    rw [disp_strip (hx i hi) (hy i hi), h.shift i hi]
end
end Research.Modulus.SignedRows
end
section
namespace FormalCuts
open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}
open Research.Modulus.SignedRows
variable {P Q U V : Finset G}
def dblStamp (b : G) (U : Finset G) := wordVal U.val + (b+b,2)
structure Exterior (A : Finset G) (b a : G) (U : Finset G) : Prop where
  sub : U ⊆ A
  out_b : b ∉ U
  out_a : a ∉ U
structure ProperRow (A : Finset G) (b a : G) (P Q : Finset G) : Prop where
  pos : Exterior A b a P
  neg : Exterior A b a Q
  disj : Disjoint P Q
  equal : dblStamp b P = dblStamp a Q
def proper (A : Finset G) (b a : G) : Finset (Finset G × Finset G) :=
  (A.powerset ×ˢ A.powerset).filter (fun t => ProperRow A b a t.1 t.2)
omit [DecidableEq G] in
lemma mem_proper {i : Finset G × Finset G} :
    i ∈ proper A b a ↔ ProperRow A b a i.1 i.2 := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_product.mpr ⟨mem_powerset.mpr h.pos.sub, mem_powerset.mpr h.neg.sub⟩
omit [DecidableEq G] in
lemma dblStamp_iff :
    dblStamp b P = dblStamp a Q ↔
      P.card = Q.card ∧ b+b+P.val.sum = a+a+Q.val.sum := by
  simp only [dblStamp,wordVal, Prod.mk_add_mk, Prod.mk.injEq, add_left_inj]
  rw [and_comm, add_comm (b+b), add_comm (a+a)]
  rfl
omit [DecidableEq G] in
lemma ProperRow.balanced (h : ProperRow A b a P Q) : P.card = Q.card :=
  (dblStamp_iff.mp h.equal).1
omit [DecidableEq G] in
lemma ProperRow.eq (h : ProperRow A b a P Q) :
    b+b+P.val.sum = a+a+Q.val.sum := (dblStamp_iff.mp h.equal).2
omit [DecidableEq G] in
lemma ProperRow.symm (h : ProperRow A b a P Q) : ProperRow A a b Q P :=
  ⟨⟨h.neg.sub,h.neg.out_a,h.neg.out_b⟩, ⟨h.pos.sub,h.pos.out_a,h.pos.out_b⟩,
    h.disj.symm,h.equal.symm⟩
theorem proper_fixed {M : ℕ} (D : Finset (ZMod M)) (x y : ZMod M) :
    Fixed D (proper D x y) Prod.fst Prod.snd ((y+y)-(x+x)) where
  pos _ hi := (mem_proper.mp hi).pos.sub
  neg _ hi := (mem_proper.mp hi).neg.sub
  disj _ hi := (mem_proper.mp hi).disj
  inj _ _ _ _ hp hq := Prod.ext hp hq
  shift i hi := by
    unfold disp
    rw [sub_eq_sub_iff_add_eq_add, add_comm _ (x+x)]
    exact (mem_proper.mp hi).eq
lemma stamp_to_dblStamp (hb : b ∈ S) : stamp S b = dblStamp b (S.erase b) := by
  have eq : b ::ₘ (S.erase b).val = S.val := by rw [erase_val, Multiset.cons_erase hb]
  unfold stamp dblStamp
  rw [← eq, val_cons_word, add_assoc]
  rfl
lemma cancel_masks (h : dblStamp b U = dblStamp a V) :
    dblStamp b (U\V) = dblStamp a (V\U) := by
  have hu := val_complement (A:=U) (S:=U∩V) inter_subset_left
  have hv := val_complement (A:=V) (S:=U∩V) inter_subset_right
  rw [sdiff_inter_self_left] at hu
  rw [sdiff_inter_self_right] at hv
  apply add_right_cancel (b:=wordVal (U∩V).val)
  unfold dblStamp
  rw [add_right_comm, hu, add_right_comm _ (a+a,2), hv]
  exact h
omit [AddCommGroup G] in
lemma Exterior.sdiff (h : Exterior A b a U) (V : Finset G) : Exterior A b a (U\V) :=
  ⟨sdiff_subset.trans h.sub, fun k => h.out_b (mem_sdiff.mp k).1,
    fun k => h.out_a (mem_sdiff.mp k).1⟩
lemma proper_of_edge (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∉ S)
    (e : edge A S b a) :
    ∃ i ∈ proper A b a, i.1 ⊆ S ∧ Disjoint S i.2 := by
  obtain ⟨_,T,ht,hat,eq⟩ := mem_filter.mp e
  have hbt : b ∉ T := by
    intro hbt
    have e' : edge A T a b := by rw [edge, eq]; exact pivot_self hs hb
    exact ha (internal_pivot hv ht hat hbt e' ▸ hb)
  let U := S.erase b
  let V := T.erase a
  have hu : Exterior A b a U :=
    ⟨(erase_subset b S).trans hs, notMem_erase b S, fun h => ha (mem_erase.mp h).2⟩
  have hv' : Exterior A b a V :=
    ⟨(erase_subset a T).trans ht, fun h => hbt (mem_erase.mp h).2, notMem_erase a T⟩
  have de : dblStamp b U = dblStamp a V := by
    rw [← stamp_to_dblStamp hb, ← stamp_to_dblStamp hat, eq]
  have hrow : ProperRow A b a (U\V) (V\U) := by
    refine ⟨hu.sdiff _, hv'.sdiff _, disjoint_left.mpr ?_, cancel_masks de⟩
    exact fun _ hx hx' => (mem_sdiff.mp hx).2 (mem_sdiff.mp hx').1
  refine ⟨(U\V,V\U),mem_proper.mpr hrow, sdiff_subset.trans (erase_subset ..),
    disjoint_left.mpr ?_⟩
  intro x hx hx'
  obtain ⟨xv,xu⟩ := mem_sdiff.mp hx'
  exact xu (mem_erase.mpr ⟨fun h => hv'.out_b (h ▸ xv),hx⟩)
lemma edge_of_proper (hs : S ⊆ A) (ha : a ∈ A\S) (hb : b ∈ S)
    (h : ProperRow A b a P Q) (hp : P ⊆ S) (hq : Disjoint S Q) : edge A S b a := by
  let B := insert b P
  let C := insert a Q
  have hB : B ⊆ S := insert_subset hb hp
  have hC : C ⊆ A := insert_subset (mem_sdiff.mp ha).1 h.neg.sub
  have hSC : Disjoint S C := disjoint_insert_right.mpr ⟨(mem_sdiff.mp ha).2,hq⟩
  have d : Disjoint (S\B) C := hSC.mono_left sdiff_subset
  have eq : stamp C a = stamp B b := by
    rw [stamp_to_dblStamp (S:=C) (mem_insert_self ..),
      stamp_to_dblStamp (S:=B) (mem_insert_self ..), erase_insert h.neg.out_a,
      erase_insert h.pos.out_b]
    exact h.equal.symm
  let T := (S\B).disjUnion C d
  have ht : T ⊆ A := by
    intro x hx
    exact (mem_disjUnion.mp hx).elim (fun k => hs (mem_sdiff.mp k).1) (fun k => hC k)
  refine mem_filter.mpr ⟨(mem_sdiff.mp ha).1,T,ht,
    mem_disjUnion.mpr (.inr (mem_insert_self ..)),?_⟩
  change wordVal ((S\B).val + C.val) + (a,1) = wordVal S.val + (b,1)
  unfold stamp at eq
  rw [val_add_word,add_assoc,eq,← add_assoc,val_complement hB]
lemma ProperRow.pinned (h : ProperRow A b a P Q) (hne : a ≠ b) :
    Disjoint (insert b P) (insert a Q) := by
  rw [disjoint_insert_left,disjoint_insert_right]
  exact ⟨by simp [hne.symm,h.neg.out_b], h.pos.out_a,h.disj⟩
lemma row_count (h : ProperRow A b a P Q) (ha : a ∈ A.erase b) (hb : b ∈ A) :
    ((onPair A b a).filter (fun S => P ⊆ S ∧ Disjoint S Q)).card =
      2^(A.card-(P.card+Q.card+2)) := by
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  rw [cylinder_onPair,cylinder_card (insert_subset hb h.pos.sub) (insert_subset ha h.neg.sub)
    (h.pinned hne), card_insert_of_notMem h.pos.out_b,card_insert_of_notMem h.neg.out_a]
  rw [show P.card+1+(Q.card+1) = P.card+Q.card+2 by omega]
lemma row_size (h : ProperRow A b a P Q) (ha : a ∈ A.erase b) (hb : b ∈ A) :
    P.card + Q.card + 2 ≤ A.card := by
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  have hn := card_le_card (union_subset (insert_subset hb h.pos.sub) (insert_subset ha h.neg.sub))
  rw [card_union_of_disjoint (h.pinned hne),card_insert_of_notMem h.pos.out_b,
    card_insert_of_notMem h.neg.out_a] at hn
  omega
end
end FormalCuts
end
section
namespace FormalCuts
open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
def matched (A : Finset (ZMod M)) (b c : ZMod M) : Prop :=
  ∃ u a : ZMod M, ProperRow A b c {u} {a}
def helpers (A : Finset (ZMod M)) (b a : ZMod M) : Finset (ZMod M) :=
  A.filter (fun u => ∃ c ∈ A.erase b, ProperRow A b c {u} {a})
lemma helper_iff : u ∈ helpers A b a ↔ ∃ c ∈ A.erase b, ProperRow A b c {u} {a} := by
  refine ⟨fun h => (mem_filter.mp h).2, ?_⟩
  rintro ⟨c,hc,h⟩
  exact mem_filter.mpr ⟨h.pos.sub (mem_singleton_self u),c,hc,h⟩
lemma matched_flip : matched A b a ↔ matched A a b := by
  constructor <;> rintro ⟨x,y,h⟩ <;> exact ⟨y,x,h.symm⟩
lemma single_eq (h : ProperRow A b c {u} {a}) : b+b+u = c+c+a := by
  simpa using h.eq
lemma single_data (h : ProperRow A b c {u} {a}) :
    u ∈ A ∧ a ∈ A ∧ u ≠ b ∧ u ≠ c ∧ a ≠ b ∧ a ≠ c ∧ u ≠ a := by
  refine ⟨h.pos.sub (mem_singleton_self u),h.neg.sub (mem_singleton_self a),
    ?_,?_,?_,?_,?_⟩
  · exact fun e => h.pos.out_b (mem_singleton.mpr e.symm)
  · exact fun e => h.pos.out_a (mem_singleton.mpr e.symm)
  · exact fun e => h.neg.out_b (mem_singleton.mpr e.symm)
  · exact fun e => h.neg.out_a (mem_singleton.mpr e.symm)
  · simpa using h.disj
lemma helper_data (h : u ∈ helpers A b a) :
    u ∈ A ∧ a ∈ A ∧ u ≠ b ∧ a ≠ b ∧ u ≠ a := by
  obtain ⟨_,_,r⟩ := helper_iff.mp h
  obtain ⟨hu,ha,ub,_,ab,_,ua⟩ := single_data r
  exact ⟨hu,ha,ub,ab,ua⟩
lemma single_unique (board : Board A) {x y : ZMod M}
    (h : ProperRow A b c {u} {a}) (g : ProperRow A b c {x} {y}) :
    u = x ∧ a = y := by
  obtain ⟨hu,ha,_,_,_,_,ua⟩ := single_data h
  obtain ⟨hx,hy,_,_,_,_,xy⟩ := single_data g
  apply board.difference hu ha hx hy ua xy
  have hh := single_eq h
  have hg := single_eq g
  linear_combination hh - hg
lemma helper_unique (board : Board A) {d : ZMod M} (hc : c ∈ A) (hd : d ∈ A)
    (h : ProperRow A b c {u} {a}) (g : ProperRow A b d {u} {a}) : c = d := by
  apply board.double c hc d hd
  exact add_right_cancel ((single_eq h).symm.trans (single_eq g))
lemma impossible_twice {w v : Multiset (ZMod M)}
    (hv : Research.Modulus.Valid A) (hc : c ∈ A)
    (hw : Supported A w) (hs : w.Nodup) (hv' : Supported A v)
    (len : w.card = v.card + 2) (eq : w.sum = c + c + v.sum) : False := by
  have hsub : w ≤ A.val := (Multiset.le_iff_subset hs).mpr (fun {_} k => hw _ k)
  have he : wordVal w = wordVal (c ::ₘ c ::ₘ v) := by
    ext
    · simpa only [wordVal,Multiset.sum_cons,← add_assoc] using eq
    · simpa only [wordVal,Multiset.card_cons] using len
  have same := unique_of_valid hv hsub ((hv'.cons hc).cons hc) he
  rw [same] at hs
  exact (Multiset.nodup_cons.mp hs).1 (Multiset.mem_cons_self ..)
lemma helper_forced (hv : Research.Modulus.Valid A) (h : ProperRow A b a P Q) :
    helpers A b a ⊆ Q := by
  intro u hu
  obtain ⟨huA,haA,_,_,hua⟩ := helper_data hu
  obtain ⟨c,hc,g⟩ := helper_iff.mp hu
  by_contra miss
  refine impossible_twice hv (mem_erase.mp hc).2
    (((Supported.of_sub h.neg.sub).cons haA).cons huA) ?_
    (Supported.of_sub h.pos.sub) ?_ ?_
  · simp [Multiset.nodup_cons, hua, miss, h.neg.out_a,Q.nodup]
  · simp only [Multiset.card_cons, ← Finset.card_def, h.balanced]
  · rw [Multiset.sum_cons,Multiset.sum_cons]
    linear_combination single_eq g - h.eq
lemma shared_helper (hv : Research.Modulus.Valid A)
    (hu : u ∈ helpers A b a) (hv' : v ∈ helpers A a b) : u = v := by
  obtain ⟨huA,haA,ub,ab,ua⟩ := helper_data hu
  obtain ⟨hvA,hbA,va,_,vb⟩ := helper_data hv'
  obtain ⟨c,hc,g⟩ := helper_iff.mp hu
  obtain ⟨d,hd,f⟩ := helper_iff.mp hv'
  have emp : Supported A 0 := by intro x hx; simp at hx
  have hd' := (mem_erase.mp hd).2
  by_contra uv
  refine impossible_twice hv (mem_erase.mp hc).2
    ((((emp.cons hbA).cons haA).cons hvA).cons huA)
    ?_ ((emp.cons hd').cons hd') ?_ ?_
  · simp [uv,ua,ub,va,vb,ab]
  · simp
  · simp only [Multiset.sum_cons, Multiset.sum_zero]
    linear_combination single_eq g + single_eq f
lemma proper_one_sided (hv : Research.Modulus.Valid A) (h : ProperRow A b a P Q) :
    helpers A b a = ∅ ∨ helpers A a b = ∅ := by
  by_contra! hne
  obtain ⟨u,hu⟩ := hne.1
  obtain ⟨v,hv'⟩ := hne.2
  obtain rfl := shared_helper hv hu hv'
  exact disjoint_left.mp h.disj (helper_forced hv h.symm hv') (helper_forced hv h hu)
end
end FormalCuts
end
section
namespace FormalCuts
open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
lemma helper_total (board : Board A) (b : ZMod M) :
    (∑ a ∈ A.erase b, (helpers A b a).card) =
      ((A.erase b).filter (matched A b)).card := by
  let X := (A.erase b).sigma fun a => helpers A b a
  have pick : ∀ i ∈ X, ∃ c ∈ A.erase b, ProperRow A b c {i.2} {i.1} := by
    intro i hi
    exact helper_iff.mp (mem_sigma.mp hi).2
  choose f hf hg using pick
  rw [← card_sigma]
  apply card_bij f
  · intro i hi
    exact mem_filter.mpr ⟨hf i hi,i.2,i.1,hg i hi⟩
  · rintro ⟨a,u⟩ hi ⟨d,v⟩ hj eq
    have h := hg ⟨a,u⟩ hi
    rw [eq] at h
    obtain ⟨hu,ha⟩ : u = v ∧ a = d := single_unique board h (hg ⟨d,v⟩ hj)
    rw [hu,ha]
  · intro c hc
    obtain ⟨hc,u,a,r⟩ := mem_filter.mp hc
    have hal := mem_erase.mpr ⟨(single_data r).2.2.2.2.1,(single_data r).2.1⟩
    have h : (⟨a,u⟩ : Σ _ : ZMod M, ZMod M) ∈ X :=
      mem_sigma.mpr ⟨hal,helper_iff.mpr ⟨c,hc,r⟩⟩
    exact ⟨⟨a,u⟩,h,helper_unique board (mem_erase.mp (hf _ h)).2
      (mem_erase.mp hc).2 (hg _ h) r⟩
def overPairs {G : Type*} [DecidableEq G] {K : Type*} [AddCommMonoid K] (A : Finset G) (f : G → G → K) : K :=
  ∑ b ∈ A, ∑ a ∈ A.erase b, f b a
lemma overPairs_swap {G K : Type*} [DecidableEq G] [AddCommMonoid K]
    (D : Finset G) (f : G → G → K) :
    overPairs D (fun b a => f a b) = overPairs D f := by
  have he (b : G) : D.erase b = D.filter (fun a => a ≠ b) := by
    ext x; simp [and_comm]
  unfold overPairs
  simp only [he, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => if_congr ne_comm rfl rfl
def matchWeight (A : Finset (ZMod M)) (b a : ZMod M) : ℚ :=
  if matched A b a then 1 else 0
def helpCount (A : Finset (ZMod M)) (b a : ZMod M) : ℕ :=
  (helpers A b a).card + (helpers A a b).card
lemma helpCount_swap (A : Finset (ZMod M)) (b a : ZMod M) :
    helpCount A b a = helpCount A a b := Nat.add_comm ..
lemma helper_balance (board : Board A) :
    overPairs A (fun b a => (helpCount A b a : ℚ)) = 2 * overPairs A (matchWeight A) := by
  have h : overPairs A (fun b a => ((helpers A b a).card : ℚ)) = overPairs A (matchWeight A) := by
    unfold overPairs matchWeight
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← helper_total board, Nat.cast_sum]
  have g : overPairs A (fun b a => ((helpers A a b).card : ℚ)) = overPairs A (matchWeight A) :=
    (overPairs_swap A (fun b a => ((helpers A b a).card : ℚ))).trans h
  rw [two_mul, ← h]
  rw [← h] at g
  unfold overPairs helpCount at *
  simp only [Nat.cast_add,sum_add_distrib,g]
end
lemma strip_negative {ι : Type*} {s : Finset ι} {P Q : ι → Finset (ZMod M)}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (cross : Crossing s P Q)
    (H : Finset (ZMod M)) (fixed : ∀ i ∈ s, H ⊆ Q i) :
    Crossing s P (fun i => Q i \ H) := by
  intro i hi j hj ne
  obtain ⟨x,hx,hx'⟩ := cross i hi j hj ne
  exact ⟨x,hx,mem_sdiff.mpr ⟨hx',fun h => disjoint_left.mp (hd i hi) hx (fixed i hi h)⟩⟩
lemma mass_strip_negative {ι : Type*} {s : Finset ι} {P Q : ι → Finset (ZMod M)}
    (H : Finset (ZMod M)) (fixed : ∀ i ∈ s, H ⊆ Q i) :
    ∑ i ∈ s, mass (P i).card (Q i).card =
      1 / 2^H.card * ∑ i ∈ s, mass (P i).card ((Q i)\H).card := by
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simpa only [add_zero, card_sdiff_add_card_eq_card (fixed i hi), mass, zero_add]
    using mass_remove (P i).card ((Q i)\H).card 0 H.card
end FormalCuts
end
section
namespace FormalLayers
open Finset
variable {R : Type}
noncomputable section
open Classical
def unitRow (r : R) : R → ℝ := fun i => if r = i then 1 else 0
def Supported (f : (R → ℝ) → ℝ) : Prop :=
  ∃ S : Finset R, ∀ T : Finset R, S ⊆ T → ∀ w : R → ℝ,
    f w = ∑ r ∈ T, w r * f (unitRow r)
theorem Supported.single (r : R) : Supported (fun w => w r) := by
  refine ⟨{r}, fun T h w => ?_⟩
  have hr : r ∈ T := h (by simp)
  simp [unitRow, mul_ite, hr]
theorem Supported.zero : Supported (fun _ : R → ℝ => (0 : ℝ)) := by
  exact ⟨∅, by simp⟩
theorem Supported.add {f g : (R → ℝ) → ℝ} (hf : Supported f) (hg : Supported g) :
    Supported (fun w => f w + g w) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨s ∪ t, fun T h w => ?_⟩
  simp only [mul_add, sum_add_distrib]
  exact congrArg₂ (· + ·) (hs T (subset_trans subset_union_left h) w)
    (ht T (subset_trans subset_union_right h) w)
theorem Supported.smul {f : (R → ℝ) → ℝ} (hf : Supported f) (a : ℝ) :
    Supported (fun w => a * f w) := by
  obtain ⟨s, hs⟩ := hf
  refine ⟨s, fun T h w => ?_⟩
  change a * f w = _
  rw [hs T h w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
theorem Supported.sum {ι : Type} (s : List ι) (f : ι → (R → ℝ) → ℝ)
    (hf : ∀ i, Supported (f i)) :
    Supported (fun w => (s.map fun i => f i w).sum) := by
  induction s with
  | nil => exact Supported.zero
  | cons i s ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf i).add ih
end
def weights (eqn : R → Bool) (y : R → ℤ) (r : R) : ℤ :=
  if eqn r then y r else max 0 (y r)
noncomputable def Meets (eqn : R → Bool) (f : (R → ℝ) → ℝ) : Prop :=
  ∀ r, if eqn r then f (unitRow r) = 0 else f (unitRow r) ≤ 0
theorem Meets.weighted {eqn : R → Bool} {f : (R → ℝ) → ℝ}
    (h : Meets eqn f) (hf : Supported f) (y : R → ℤ) :
    f (fun r => (weights eqn y r : ℝ)) ≤ 0 := by
  obtain ⟨s, hs⟩ := hf
  rw [hs s (Finset.Subset.refl _)]
  refine Finset.sum_nonpos fun r _ => ?_
  specialize h r
  by_cases e : eqn r = true
  · simp [e] at h
    simp [h]
  · simp [e] at h
    apply mul_nonpos_of_nonneg_of_nonpos _ h
    have hp : 0 ≤ weights eqn y r := by simp [weights, e]
    exact_mod_cast hp
structure Term (R : Type) where
  row : R
  numerator : ℤ
  denominator : ℕ := 1
abbrev Col (R : Type) := List (Term R)
noncomputable def evalCol (a : Col R) (w : R → ℝ) : ℝ :=
  (a.map fun t => (t.numerator : ℝ) / t.denominator * w t.row).sum
theorem supported_col (a : Col R) : Supported (evalCol a) :=
  Supported.sum a (fun t w => (t.numerator : ℝ) / t.denominator * w t.row)
    fun t => (Supported.single t.row).smul _
def floorTerm (w : R → ℤ) (t : Term R) : ℤ :=
  (t.numerator * w t.row) / (t.denominator : ℤ)
def floorCol (w : R → ℤ) : Col R → ℤ
  | [] => 0
  | t :: ts => floorTerm w t + floorCol w ts
theorem floorTerm_le (w : R → ℤ) (t : Term R) :
    (floorTerm w t : ℝ) ≤ (t.numerator : ℝ) / t.denominator * (w t.row : ℝ) := by
  by_cases h : t.denominator = 0
  · simp [floorTerm, h]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  unfold floorTerm
  exact_mod_cast Int.ediv_mul_le (t.numerator * w t.row)
    (show (t.denominator : ℤ) ≠ 0 from by exact_mod_cast h)
theorem floorCol_le (w : R → ℤ) (a : Col R) :
    (floorCol w a : ℝ) ≤ evalCol a (fun r => w r) := by
  induction a with
  | nil => simp [floorCol, evalCol]
  | cons t ts ih =>
    rw [floorCol, Int.cast_add]
    simp only [evalCol, List.map_cons, List.sum_cons]
    exact add_le_add (floorTerm_le w t) ih
end FormalLayers
end
section
namespace FormalLayers
def quad {α : Type} [Ring α] (c b a y : α) : α := c + b*y + a*(y*(y-1))
private theorem nonneg_prod (y : ℕ) :
    0 ≤ (y : ℝ) * ((y : ℝ)-1) := by
  cases y with
  | zero => simp
  | succ k =>
    rw [Nat.cast_succ, add_sub_cancel_right]
    positivity
private theorem quad_vertex (c b a k y : ℤ) (ha : 0 ≤ a)
    (hl : b+2*a*(k-1) ≤ 0) (hr : 0 ≤ b+2*a*k) :
    quad c b a k ≤ quad c b a y := by
  have hh : 0 ≤ (y-k)*(b+a*(y+k-1)) := by
    rcases lt_trichotomy y k with h | h | h
    · refine mul_nonneg_of_nonpos_of_nonpos (by omega) ?_
      nlinarith only [hl, mul_nonneg ha (show 0 ≤ k-1-y from by omega)]
    · simp [h]
    · refine mul_nonneg (by omega) ?_
      nlinarith only [hr, mul_nonneg ha (show 0 ≤ y-1-k from by omega)]
  rw [← sub_nonneg]
  convert hh using 1
  unfold quad
  ring
def quadBound (c b a : ℤ) (stop : ℕ) : ℤ :=
  if 0 ≤ a ∧ 0 ≤ b then c
  else
    let k := (2*a-1-b) / (2*a)
    if 0 ≤ a ∧ b+2*a*(k-1) ≤ 0 ∧ 0 ≤ b+2*a*k then quad c b a k
    else c + min 0 b*stop + min 0 a*(stop*stop)
private theorem rough_term (a t u : ℤ) (ht : 0 ≤ t) (hu : t ≤ u) :
    min 0 a*u ≤ a*t := by
  calc
    _ ≤ min 0 a*t := mul_le_mul_of_nonpos_left hu (min_le_left _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_right _ _) ht
theorem quadBound_le (c b a : ℤ) (stop y : ℕ) (h : y ≤ stop) :
    quadBound c b a stop ≤ quad c b a (y : ℤ) := by
  have ht : 0 ≤ (y : ℤ)*((y : ℤ)-1) := by
    cases y with
    | zero => simp
    | succ y =>
      rw [Nat.cast_succ, add_sub_cancel_right]
      positivity
  unfold quadBound
  split
  · rename_i h
    exact le_trans (le_add_of_nonneg_right (mul_nonneg h.2 (Int.natCast_nonneg y)))
      (le_add_of_nonneg_right (mul_nonneg h.1 ht))
  · dsimp only
    split
    · rename_i h'
      exact quad_vertex _ _ _ _ _ h'.1 h'.2.1 h'.2.2
    · have h' : (y : ℤ) ≤ stop := by exact_mod_cast h
      have hs : (y : ℤ)*((y : ℤ)-1) ≤ (stop : ℤ)*stop :=
        (mul_le_mul_of_nonneg_left (show (y : ℤ)-1 ≤ y from by omega)
          (Int.natCast_nonneg y)).trans (mul_self_le_mul_self (Int.natCast_nonneg y) h')
      exact add_le_add (add_le_add le_rfl (rough_term b _ _ (Int.natCast_nonneg y) h'))
        (rough_term a _ _ ht hs)
variable {R V : Type}
inductive Block (R V : Type) where
  | scalar (var : V) (column : Col R)
  | run (start count : ℕ) (var : ℕ → V) (constant linear quadratic : Col R)
def Bounded (x : V → ℝ) : Prop := ∀ v, 0 ≤ x v ∧ x v ≤ 1
noncomputable def Block.value (x : V → ℝ) (w : R → ℝ) : Block R V → ℝ
  | .scalar v c => x v * evalCol c w
  | .run start count v c b a => ((List.range' start count).map fun y =>
      x (v y) * quad (evalCol c w) (evalCol b w) (evalCol a w) (y : ℝ)).sum
def Block.lower (w : R → ℤ) : Block R V → ℤ
  | .scalar _ c => min 0 (floorCol w c)
  | .run start count _ c b a =>
    count * min 0 (quadBound (floorCol w c) (floorCol w b) (floorCol w a) (start+count))
theorem Block.supported (x : V → ℝ) (g : Block R V) :
    Supported (fun w => value x w g) := by
  cases g with
  | scalar v c => exact (supported_col c).smul (x v)
  | run s k v c b a =>
    simp only [value, quad, mul_comm (evalCol b _) _, mul_comm (evalCol a _) _]
    apply Supported.sum
    intro i
    exact (((supported_col c).add ((supported_col b).smul _)).add
      ((supported_col a).smul _)).smul _
private theorem var_bound {x c : ℝ} (hx : 0 ≤ x ∧ x ≤ 1)
    {a : ℤ} (ha : (a : ℝ) ≤ c) :
    (↑(min 0 a) : ℝ) ≤ x*c := by
  have h0 : min 0 a ≤ 0 := min_le_left _ _
  have h1 : min 0 a ≤ a := min_le_right _ _
  calc
    _ = 1 * (↑(min 0 a) : ℝ) := (one_mul _).symm
    _ ≤ x * (↑(min 0 a) : ℝ) :=
      mul_le_mul_of_nonpos_right hx.2 (by exact_mod_cast h0)
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans (by exact_mod_cast h1) ha) hx.1
theorem sum_floor {ι : Type} (f : ι → ℝ) (s : List ι) (c : ℝ)
    (h : ∀ i ∈ s, c ≤ f i) :
    (s.length : ℝ)*c ≤ (s.map f).sum := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
      List.map_cons, List.sum_cons]
    exact add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem Block.lower_le {x : V → ℝ} (hx : Bounded x) (w : R → ℤ) (g : Block R V) :
    (lower w g : ℝ) ≤ value x (fun r => w r) g := by
  cases g with
  | scalar v c => exact var_bound (hx v) (floorCol_le w c)
  | run s k v c b a =>
    simp only [lower, value, Int.cast_mul, Int.cast_natCast]
    conv_lhs =>
      lhs
      rw [← List.length_range' (s := s) (n := k) (step := 1)]
    refine sum_floor _ _ _ ?_
    intro y hy
    apply var_bound (hx (v y))
    have hys : y ≤ s+k := by
      obtain ⟨i, hi, hiy⟩ := List.mem_range'.mp hy
      simp only [one_mul] at hiy
      omega
    have hh := quadBound_le (floorCol w c) (floorCol w b) (floorCol w a) _ _ hys
    apply le_trans (show (_ : ℝ) ≤ (quad (floorCol w c) (floorCol w b)
      (floorCol w a) (y : ℤ) : ℤ) by exact_mod_cast hh)
    simp only [quad, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_natCast]
    exact add_le_add (add_le_add (floorCol_le w c)
      (mul_le_mul_of_nonneg_right (floorCol_le w b) (Nat.cast_nonneg _)))
      (mul_le_mul_of_nonneg_right (floorCol_le w a) (nonneg_prod _))
structure System (R V : Type) where
  eqn : R → Bool
  fixed : Col R
  blocks : List (Block R V)
noncomputable def System.eval (s : System R V) (x : V → ℝ) (w : R → ℝ) : ℝ :=
  evalCol s.fixed w + (s.blocks.map (Block.value x w)).sum
noncomputable def System.Feasible (s : System R V) (x : V → ℝ) : Prop :=
  Bounded x ∧ Meets s.eqn (s.eval x)
def blockSum (w : R → ℤ) : List (Block R V) → ℤ
  | [] => 0
  | g :: gs => Block.lower w g + blockSum w gs
def System.score (s : System R V) (y : R → ℤ) : ℤ :=
  let w := weights s.eqn y
  floorCol w s.fixed + blockSum w s.blocks
private theorem blockSum_le {x : V → ℝ} (hx : Bounded x) (w : R → ℤ)
    (gs : List (Block R V)) :
    (blockSum w gs : ℝ) ≤ (gs.map (Block.value x (fun r => w r))).sum := by
  induction gs with
  | nil => simp [blockSum]
  | cons g gs ih =>
    simp only [blockSum, Int.cast_add, List.map_cons, List.sum_cons]
    exact add_le_add (Block.lower_le hx w g) ih
theorem System.refute (s : System R V) (y : R → ℤ) (hp : 0 < s.score y) :
    ∀ x, ¬s.Feasible x := by
  rintro x ⟨hx, h⟩
  have hs : Supported (s.eval x) :=
    (supported_col s.fixed).add (Supported.sum s.blocks
      (fun g w => Block.value x w g) fun g => g.supported x)
  have he := h.weighted hs y
  have hl : (s.score y : ℝ) ≤ 0 :=
    le_trans (by
      unfold score eval
      rw [Int.cast_add]
      exact add_le_add (floorCol_le _ _) (blockSum_le hx _ _)) he
  exact (not_lt_of_ge hl) (by exact_mod_cast hp)
end FormalLayers
end
section
namespace FormalLayers
def binom (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0
theorem binom_eq_choose (n k : ℕ) : binom n k = n.choose k := by
  unfold binom
  split
  · exact (Nat.choose_eq_factorial_div_factorial (by assumption)).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
def pairs (n : ℕ) : ℕ := n*(n-1)/2
theorem pairs_eq (n : ℕ) : pairs n = n.choose 2 :=
  (Nat.choose_two_right n).symm
inductive Var where
  | p (m j : ℤ)
  | mass (m j : ℤ) (t r : ℕ)
  | exchange (t r : ℕ)
  | tri
  | U (s : ℕ)
  | q (k : ℕ)
  | vacancy (s x : ℕ)
  | Z (s x y : ℕ)
  deriving Repr
inductive Limit where
  | separation | twos | threes | mass | slope | proper | properSep | endpoint | joint
  deriving Repr
inductive Row where
  | total | helpers | orderThree
  | cap (m j : ℤ) (kind : Limit)
  | rank (t r : ℕ)
  | siblings | domain
  | triangle | isolated | last (j : ℕ)
  | five | six | together
  | small | noneSix | oneSix | excludeFive | pathMin | pathMax | four | three
  | opposite (s : ℕ) | middle
  | support (s : ℕ) | plain (s : ℕ) | triple (s : ℕ)
  | moment (s i : ℕ)
  | vacant (s x : ℕ) | growth (s : ℕ) | uses (s : ℕ)
  | complement (k : ℕ) | deletion (k : ℕ)
  | tail7x | tail7y | tail10a | tail10b | tail10c | tail12
  deriving Repr
def Row.eqn : Row → Bool
  | .total | .helpers | .rank .. | .plain .. | .triple .. | .moment .. | .uses .. => true
  | _ => false
abbrev C := Col Row
abbrev Part := Block Row Var
def e (row : Row) (num : ℤ) (den : ℕ := 1) : Term Row := ⟨row, num, den⟩
def classes : List (ℤ × ℤ) :=
  [(-1,-2), (-1,0), (-1,1), (-1,2), (-1,3), (-1,4), (-1,5),
    (0,0), (0,1), (1,0), (1,1), (1,2), (1,3), (1,4), (2,-2), (2,0)]
def higherClasses : List (ℤ × ℤ) := classes.filter fun p => decide (p.1 ≤ 0)
def ranks (n : ℕ) : List (ℕ × ℕ) :=
  [0,1,2].flatMap fun t =>
    (List.range' 1 ((n+t-2)/2)).map fun r => (t,r)
def classLimits (m j : ℤ) : C :=
  let r := Row.cap m j
  if m = 0 then
    [e (r .separation) (-1), e (r .twos) (-1), e (r .threes) (j-3),
     e (r .mass) (-67) 1024, e (r .slope) (-137) 2048]
  else if m = -1 then
    [e (r .separation) (-1), e (r .twos) (if 3 ≤ j then -2 else -3),
     e (r .mass) (-67) 256, e (r .slope) (-137) 512] ++
    (if j ≤ 0 then [] else
      [e (r .proper) (if j = 1 then -9 else -1)
        (if j = 1 then 64 else 2^(j.toNat+2)), e (r .properSep) (-1)] ++
      (if 2 ≤ j then [e (r .endpoint) (-9) 64, e (r .joint) (-9) 64,
        e (r .joint) (-1) (2^(j.toNat+2))] else []))
  else []
def incidences (n : ℕ) (i4 i5 i6 : ℤ) : C :=
  let d : ℤ := pairs n
  let six := d*i6
  [e .five i5, e .six i6] ++
  (if n ≤ 13 then [e .together (6*i5+5*i6)] else []) ++
  (if n ≤ 9 then [e .noneSix i6] else []) ++
  (if n ≤ 14 then [e .oneSix i6] else []) ++
  (if n ≤ 12 then [e .excludeFive i5, e .excludeFive (5*↑(n/5)*i6) 6] else []) ++
  (if 10 ≤ n ∧ n ≤ 12 then
    [e .pathMin (↑(12-n)*six) 6, e .pathMax (-2*six) 6] else []) ++
  (if n = 10 then
    [e .four (d*i4), e .four (8*six) 6, e .three (27*six) 6,
     e .tail10a (4*six) (6*2^n), e .tail10b (10*six) (6*2^n),
     e .tail10c (8*six) (6*2^n)] else []) ++
  (if n = 12 then [e .tail12 (36*six) (6*2^n)] else [])
def pairTerms (n : ℕ) (m j : ℤ) : C :=
  let d : ℤ := pairs n
  let v (k : ℤ) : ℤ := if m = -1 ∧ j = k then 1 else 0
  let b (k : ℤ) : ℤ := if m = 1 ∧ j = k then 1 else 0
  [e .total 1, e .helpers (↑j.natAbs - if m = 0 then 2 else 0)] ++
  (if m = 2 then [e .orderThree d] else []) ++
  classLimits m j ++
  (if 0 ≤ m then [e (.rank m.toNat 1) 1 4] else []) ++
  (if (m = 0 ∨ m = 1) ∧ j = 1 then [e .siblings (-1)] else []) ++
  (if 3 ≤ j then [e .domain 1] else if j = 2 then [e .domain 1 3] else []) ++
  [e .triangle (-b 2), e .isolated (-3*(v 4-b 4))] ++
  (if 2 ≤ j ∧ j ≤ 4 then [e (.last j.toNat) (b j - v j)] else []) ++
  incidences n (v 3-b 3+2*b 2) (v 4-b 4+2*b 3) (v 5+2*b 4) ++
  (if n ≤ 7 then [e .small (3*(v 4-b 4)+b 3)] else []) ++
  (if 10 ≤ n ∧ n ≤ 12 then [e .pathMin (-d*b 4), e .pathMax (d*b 4)] else []) ++
  (if n = 10 then [e .three (d*v 2)] else []) ++
  (if n = 12 then [e .tail12 (-10*d*b 4) (2^n)] else [])
def triTerms (n : ℕ) : C :=
  [e .triangle 1, e .isolated 2, e (.last 2) (-1)] ++
  incidences n (-2) 1 0 ++
  (if n ≤ 7 then [e .small (-2)] else []) ++
  (if n = 7 then [e .tail7x 21 (2^n), e .tail7y 7 (2^n)] else [])
def massLimits (m j : ℤ) (t r : ℕ) : C :=
  let f := Row.cap m j
  let h := if m = 0 then 1 else 0
  let sep := binom (2*r-t-2*h) (r-h-(if t = 2 then 1 else 0))
  [e (f .separation) (4^r) sep] ++
  (if r = 2 then [e (f .twos) 16] else []) ++
  (if m = 0 then
    if r = 2 then [e (f .threes) 32, e (f .mass) 137 192, e (f .slope) 137 192]
    else if r = 3 then [e (f .threes) 64, e (f .mass) 1, e (f .slope) 35 32]
    else [e (f .mass) 1, e (f .slope) 1]
  else
    [e (f .mass) 1, if r = 2 then e (f .slope) 35 32 else e (f .slope) 1] ++
    (if 1 ≤ j ∧ t = 0 then
      [e (f .proper) 1, e (f .properSep) (4^r) (binom (2*r-j.toNat) r)] else []) ++
    (if 2 ≤ j then [e (f .joint) 1] ++
      (if t = 2 ∨ r < j.toNat then [e (f .endpoint) 1] else []) else []))
def massTerms (m j : ℤ) (t r : ℕ) : C :=
  [e (.rank t r) 1] ++ massLimits m j t r ++
  (if m = 0 ∧ j = 1 ∧ r = 2 then [e .siblings 32] else []) ++
  (if m = -1 ∧ 2 ≤ j ∧ j ≤ 4 ∧ t = 0 then [e (.last j.toNat) (2^(j.toNat+2))] else [])
def massAllowed (m j : ℤ) (t r : ℕ) : Prop :=
  r ≥ 2 ∧ (t ≠ 0 ∨ (j ≠ -2 ∧ r ≥ j.toNat ∧ ¬(m = 0 ∧ j = 1)))
instance (m j : ℤ) (t r : ℕ) : Decidable (massAllowed m j t r) := by
  unfold massAllowed
  infer_instance
def massBlocks (n : ℕ) : List Part :=
  higherClasses.flatMap fun p =>
    ((ranks n).filter fun z => decide (massAllowed p.1 p.2 z.1 z.2)).map fun z =>
      .scalar (.mass p.1 p.2 z.1 z.2) (massTerms p.1 p.2 z.1 z.2)
def profileBlocks (n : ℕ) : List Part :=
  (.scalar .tri (triTerms n)) ::
  ((classes.map fun p => .scalar (.p p.1 p.2) (pairTerms n p.1 p.2)) ++ massBlocks n)
def profileConstant (n : ℕ) : C :=
  let d := pairs n
  [e .total (-1), e .orderThree (-1), e .siblings (-2) d, e .domain (-(n : ℤ)) d,
   e .five (-5*↑(n/5)) d, e .six (-6*↑(n/6)) d] ++
  (if n ≤ 13 then [e .together (-30*↑(n/5)) d] else []) ++
  (if n ≤ 14 then [e .oneSix (-6) d] else []) ++
  (if n ≤ 12 then [e .excludeFive (-5*↑(n/5)) d] else []) ++
  (if n = 10 then [e .four (-8), e .three (-30)] else [])
end FormalLayers
end
section
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A P Q U V : Finset G} {a b : G} {t r : ℕ}
abbrev Doubling (A : Finset G) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x+x = y+y → x = y
structure FullRow (A : Finset G) (b a : G) (P Q : Finset G) : Prop where
  pos : P ⊆ A
  neg : Q ⊆ A
  disj : Disjoint P Q
  equal : dblStamp b P = dblStamp a Q
def full (A : Finset G) (b a : G) : Finset (Finset G × Finset G) :=
  (A.powerset ×ˢ A.powerset).filter (fun i => FullRow A b a i.1 i.2)
omit [DecidableEq G] in
lemma mem_full {i : Finset G × Finset G} :
    i ∈ full A b a ↔ FullRow A b a i.1 i.2 := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_product.mpr ⟨mem_powerset.mpr h.pos, mem_powerset.mpr h.neg⟩
omit [DecidableEq G] in
lemma FullRow.balanced (h : FullRow A b a P Q) : P.card = Q.card :=
  (dblStamp_iff.mp h.equal).1
omit [DecidableEq G] in
lemma FullRow.eq (h : FullRow A b a P Q) :
    b+b+P.val.sum = a+a+Q.val.sum := (dblStamp_iff.mp h.equal).2
omit [DecidableEq G] in
lemma FullRow.symm (h : FullRow A b a P Q) : FullRow A a b Q P :=
  ⟨h.neg,h.pos,h.disj.symm,h.equal.symm⟩
omit [DecidableEq G] in
lemma wordVal_double (b : G) (P : Finset G) :
    wordVal (b ::ₘ b ::ₘ P.val) = dblStamp b P := by
  rw [val_cons_word, val_cons_word, add_assoc]
  rfl
lemma avoids_plain (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A)
    (hu : U ⊆ A) (hv' : V ⊆ A) (hout : b ∉ U)
    (he : dblStamp b U = dblStamp a V) : b ∉ V := by
  intro hin
  have sub : b ::ₘ U.val ≤ A.val := by
    refine (Multiset.le_iff_subset (Multiset.nodup_cons.mpr ⟨hout,U.nodup⟩)).mpr ?_
    exact fun x hx => (FormalCuts.Supported.of_sub hu).cons hb x hx
  have sup := (((FormalCuts.Supported.of_sub ((erase_subset b V).trans hv')).cons ha).cons ha)
  have same : wordVal (b ::ₘ U.val) = wordVal (a ::ₘ a ::ₘ (V.erase b).val) := by
    apply add_right_cancel (b := (b,1))
    rw [← val_cons_word,wordVal_double,he,← val_cons_word,← wordVal_double]
    rw [Multiset.cons_swap b a,Multiset.cons_swap b a,erase_val,Multiset.cons_erase hin]
  have h := Multiset.nodup_of_le sub A.nodup
  rw [hv sub sup same] at h
  exact (Multiset.nodup_cons.mp h).1 (Multiset.mem_cons_self ..)
lemma FullRow.out_b (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) : b ∉ Q := by
  intro hin
  exact avoids_plain hv hb ha h.pos h.neg (fun k => disjoint_left.mp h.disj k hin) h.equal hin
lemma FullRow.out_a (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) : a ∉ P := h.symm.out_b hv ha hb
omit [DecidableEq G] in
lemma FullRow.positive (h : FullRow A b a P Q) (hd : Doubling A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) : 0 < P.card := by
  by_contra! hzero
  have hp := card_eq_zero.mp (Nat.eq_zero_of_le_zero hzero)
  have hq := card_eq_zero.mp (h.balanced.symm.trans (Nat.eq_zero_of_le_zero hzero))
  exact hne (hd a ha b hb (by simpa [hp,hq] using h.eq.symm))
def rowType (b a : G) (P Q : Finset G) : ℕ :=
  (if b ∈ P then 1 else 0) + (if a ∈ Q then 1 else 0)
omit [AddCommGroup G] in
lemma rowType_le (b a : G) (P Q : Finset G) : rowType b a P Q ≤ 2 := by
  unfold rowType
  split_ifs <;> omega
omit [AddCommGroup G] in
lemma rowType_symm (b a : G) (P Q : Finset G) : rowType b a P Q = rowType a b Q P :=
  Nat.add_comm _ _
omit [AddCommGroup G] in
lemma card_insert_indicator (b : G) (P : Finset G) :
    (insert b P).card + (if b ∈ P then 1 else 0) = P.card + 1 := by
  by_cases hb : b ∈ P
  · simp [hb]
  · simp [hb]
lemma FullRow.pinned (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    Disjoint (insert b P) (insert a Q) := by
  rw [disjoint_insert_left,disjoint_insert_right]
  exact ⟨by simp [hne.symm,h.out_b hv hb ha],h.out_a hv hb ha,h.disj⟩
lemma FullRow.size (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    2 * P.card + 2 ≤ A.card + rowType b a P Q := by
  have hh := card_le_card (union_subset (insert_subset hb h.pos) (insert_subset ha h.neg))
  rw [card_union_of_disjoint (h.pinned hv hb ha hne)] at hh
  have h1 := card_insert_indicator b P
  have h2 := card_insert_indicator a Q
  have h3 := h.balanced
  unfold rowType
  omega
def fullAt (A : Finset G) (b a : G) (t r : ℕ) :=
  (full A b a).filter (fun i => rowType b a i.1 i.2 = t ∧ i.1.card = r)
lemma mem_fullAt {i : Finset G × Finset G} :
    i ∈ fullAt A b a t r ↔
      FullRow A b a i.1 i.2 ∧ rowType b a i.1 i.2 = t ∧ i.1.card = r := by
  rw [fullAt,mem_filter,mem_full]
def fullCount (A : Finset G) (t r : ℕ) : ℕ :=
  ∑ b ∈ A, ∑ a ∈ A.erase b, (fullAt A b a t r).card
def exchangeMass (A : Finset G) (t r : ℕ) : ℝ :=
  (fullCount A t r : ℝ) / (2 * (pairs A.card : ℝ) * 4^r)
end
end FormalLayers
end
section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
def step (c b : ZMod M) : ZMod M := b+b-c
def domain (A : Finset (ZMod M)) (c : ZMod M) : Finset (ZMod M) :=
  A.filter fun b => step c b ∈ A
def triangles (A : Finset (ZMod M)) (c : ZMod M) : Finset (ZMod M) :=
  (domain A c).filter fun b =>
    step c b ∈ domain A c ∧ step c (step c b) ∈ domain A c ∧
    step c (step c (step c b)) = b ∧ step c b ≠ b
def matchType (A : Finset (ZMod M)) (b a : ZMod M) : ℤ :=
  if matched A b a then 0
  else if (fullAt A b a 1 1).Nonempty then 1
  else if (fullAt A b a 2 1).Nonempty then 2 else -1
def helpTag (A : Finset (ZMod M)) (b a : ZMod M) : ℤ :=
  if (helpers A b a).Nonempty ∧ (helpers A a b).Nonempty then -2
  else (helpCount A b a : ℤ)
def classTag (A : Finset (ZMod M)) (b a : ZMod M) : ℤ × ℤ :=
  (matchType A b a,helpTag A b a)
def ordered (A : Finset (ZMod M)) : Finset (ZMod M × ZMod M) :=
  (A ×ˢ A).filter fun i => i.2 ≠ i.1
def classPairs (A : Finset (ZMod M)) (m j : ℤ) : Finset (ZMod M × ZMod M) :=
  (ordered A).filter fun i => classTag A i.1 i.2 = (m,j)
def classP (A : Finset (ZMod M)) (m j : ℤ) : ℝ :=
  (classPairs A m j).card / (2 * (pairs A.card : ℝ))
def classMass (A : Finset (ZMod M)) (m j : ℤ) (t r : ℕ) : ℝ :=
  if 2 ≤ r then
    (∑ i ∈ classPairs A m j, ((fullAt A i.1 i.2 t r).card : ℝ)) /
      (2 * (pairs A.card : ℝ) * 4^r)
  else 0
def triFreq [NeZero M] (A : Finset (ZMod M)) : ℝ :=
  (∑ c : ZMod M, if (domain A c).card = 5 then ((triangles A c).card : ℝ) else 0) /
    (pairs A.card : ℝ)
def profile [NeZero M] (A : Finset (ZMod M)) : Var → ℝ
  | .p m j => classP A m j
  | .mass m j t r => classMass A m j t r
  | .tri => triFreq A
  | .exchange t r => exchangeMass A t r
  | _ => 0
lemma mem_ordered {i : ZMod M × ZMod M} :
    i ∈ ordered A ↔ i.1 ∈ A ∧ i.2 ∈ A.erase i.1 := by
  simp only [ordered,mem_filter,mem_product,mem_erase]
  tauto
lemma mem_classPairs {i : ZMod M × ZMod M} {m j : ℤ} :
    i ∈ classPairs A m j ↔ i.1 ∈ A ∧ i.2 ∈ A.erase i.1 ∧ classTag A i.1 i.2 = (m,j) := by
  rw [classPairs,mem_filter,mem_ordered,and_assoc]
lemma sum_ordered {K : Type*} [AddCommMonoid K] (A : Finset (ZMod M)) (f : ZMod M → ZMod M → K) :
    (∑ i ∈ ordered A, f i.1 i.2) = overPairs A f := by
  rw [ordered,sum_filter,sum_product,overPairs]
  refine sum_congr rfl fun b _ => ?_
  have eq : A.erase b = A.filter (fun a => a ≠ b) := by ext a; simp [and_comm]
  rw [eq,sum_filter]
end
end FormalExchange
end
section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
abbrev Inventory (M : ℕ) := Finset (ZMod M) × Finset (ZMod M)
def higher (A : Finset (ZMod M)) (b a : ZMod M) : Finset (Inventory M) :=
  (full A b a).filter fun i => 2 ≤ i.1.card
lemma mem_higher {i : Inventory M} :
    i ∈ higher A b a ↔ FullRow A b a i.1 i.2 ∧ 2 ≤ i.1.card := by
  rw [higher,mem_filter,mem_full]
lemma full_fixed (A : Finset (ZMod M)) (b a : ZMod M) :
    Fixed A (full A b a) Prod.fst Prod.snd ((a+a)-(b+b)) where
  pos _ hi := (mem_full.mp hi).pos
  neg _ hi := (mem_full.mp hi).neg
  disj _ hi := (mem_full.mp hi).disj
  inj _ _ _ _ hp hq := Prod.ext hp hq
  shift i hi := by
    unfold disp
    rw [sub_eq_sub_iff_add_eq_add, add_comm _ (b+b)]
    exact (mem_full.mp hi).eq
lemma full_cross (hv : Research.Modulus.Valid A) (b a : ZMod M) :
    Crossing (full A b a) Prod.fst Prod.snd :=
  (full_fixed A b a).crossing_of_balanced hv (fun _ hi => (mem_full.mp hi).balanced)
lemma higher_fixed (A : Finset (ZMod M)) (b a : ZMod M) :
    Fixed A (higher A b a) Prod.fst Prod.snd ((a+a)-(b+b)) :=
  (full_fixed A b a).mono (filter_subset ..)
lemma higher_cross (hv : Research.Modulus.Valid A) (b a : ZMod M) :
    Crossing (higher A b a) Prod.fst Prod.snd :=
  (full_cross hv b a).mono (filter_subset ..)
lemma proper_full (h : ProperRow A b a P Q) : FullRow A b a P Q :=
  ⟨h.pos.sub,h.neg.sub,h.disj,h.equal⟩
lemma proper_type (h : ProperRow A b a P Q) : rowType b a P Q = 0 := by
  simp [rowType,h.pos.out_b,h.neg.out_a]
lemma type_zero (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    (h : FullRow A b a P Q) (t : rowType b a P Q = 0) : ProperRow A b a P Q := by
  have hp : b ∉ P := by intro k; simp [rowType,k] at t
  have hq : a ∉ Q := by intro k; simp [rowType,k] at t
  have uni : UniqueSums A := unique_of_valid hv
  exact ⟨⟨h.pos,hp,h.out_a uni hb ha⟩,⟨h.neg,h.out_b uni hb ha,hq⟩,h.disj,h.equal⟩
lemma full_forces (hv : Research.Modulus.Valid A) (h : FullRow A b a P Q)
    (miss : a ∉ Q) : helpers A b a ⊆ Q := by
  intro u hu
  obtain ⟨huA,haA,_,_,hua⟩ := helper_data hu
  obtain ⟨c,hc,g⟩ := helper_iff.mp hu
  by_contra miss'
  refine impossible_twice hv (mem_erase.mp hc).2
    (((Supported.of_sub h.neg).cons haA).cons huA) ?_ (Supported.of_sub h.pos) ?_ ?_
  · simp [Multiset.nodup_cons,hua,miss,miss',Q.nodup]
  · simp only [Multiset.card_cons, ← Finset.card_def, h.balanced]
  · rw [Multiset.sum_cons,Multiset.sum_cons]
    linear_combination single_eq g - h.eq
lemma full_unique (board : Board A) {i j : Inventory M}
    (hi : i ∈ full A b a) (hj : j ∈ full A b a)
    (ri : i.1.card = 1) (rj : j.1.card = 1) : i = j := by
  have h := mem_full.mp hi
  have g := mem_full.mp hj
  have eq := ((full_fixed A b a).shift i hi).trans ((full_fixed A b a).shift j hj).symm
  obtain ⟨hp,hq⟩ := board.singleton_unique h.pos h.neg g.pos g.neg h.disj g.disj
    ri (h.balanced.symm.trans ri) rj (g.balanced.symm.trans rj) eq
  exact Prod.ext hp hq
lemma single_uniq_type (board : Board A) {t r : ℕ}
    (h : (fullAt A b a t 1).Nonempty) (g : (fullAt A b a r 1).Nonempty) : t = r := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  obtain ⟨hi,ti,ri⟩ := mem_fullAt.mp hi
  obtain ⟨hj,tj,rj⟩ := mem_fullAt.mp hj
  obtain rfl := full_unique board (i:=i) (j:=j) (mem_full.mpr hi) (mem_full.mpr hj) ri rj
  exact ti.symm.trans tj
lemma full_match_iff (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A) :
    (fullAt A b a 0 1).Nonempty ↔ matched A b a := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨h,t,k⟩ := mem_fullAt.mp hi
    have row := type_zero hv hb ha h t
    obtain ⟨x,hx⟩ := card_eq_one.mp k
    obtain ⟨y,hy⟩ := card_eq_one.mp (h.balanced.symm.trans k)
    rw [hx,hy] at row
    exact ⟨x,y,row⟩
  · rintro ⟨x,y,h⟩
    exact ⟨({x},{y}), mem_fullAt.mpr ⟨proper_full h, proper_type h,card_singleton x⟩⟩
lemma matchType_zero : matchType A b a = 0 ↔ matched A b a := by
  unfold matchType
  split_ifs <;> simp_all
lemma matchType_full (board : Board A) (hb : b ∈ A) (ha : a ∈ A) {t : ℕ}
    (ht : (fullAt A b a t 1).Nonempty) : matchType A b a = t := by
  have bound : t ≤ 2 := by
    obtain ⟨i,hi⟩ := ht
    rw [← (mem_fullAt.mp hi).2.1]
    exact rowType_le ..
  unfold matchType
  rw [← full_match_iff board.valid hb ha]
  split_ifs with h0 h1 h2
  · exact_mod_cast single_uniq_type board h0 ht
  · exact_mod_cast single_uniq_type board h1 ht
  · exact_mod_cast single_uniq_type board h2 ht
  · interval_cases t <;> contradiction
lemma single_type_match (board : Board A) (hb : b ∈ A) (ha : a ∈ A)
    (h : FullRow A b a P Q) (r : P.card = 1) : matchType A b a = rowType b a P Q :=
  matchType_full board hb ha (t:=rowType b a P Q)
    ⟨(P,Q),mem_fullAt.mpr ⟨h,rfl,r⟩⟩
lemma full_if_matchType (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    {t : ℕ} (ht : matchType A b a = t) : (fullAt A b a t 1).Nonempty := by
  unfold matchType at ht
  rw [← full_match_iff hv hb ha] at ht
  split_ifs at ht with h k l
  · have : t = 0 := by omega
    rwa [this]
  · have : t = 1 := by omega
    rwa [this]
  · have : t = 2 := by omega
    rwa [this]
lemma fullAt_flip {i : Inventory M} {t r : ℕ} (h : i ∈ fullAt A b a t r) :
    i.swap ∈ fullAt A a b t r := by
  obtain ⟨h,t',r'⟩ := mem_fullAt.mp h
  exact mem_fullAt.mpr ⟨h.symm,(rowType_symm ..).symm.trans t',h.balanced.symm.trans r'⟩
lemma fullAt_nonempty_flip {t r : ℕ} :
    (fullAt A b a t r).Nonempty ↔ (fullAt A a b t r).Nonempty := by
  constructor <;> rintro ⟨i,hi⟩ <;> exact ⟨i.swap,fullAt_flip hi⟩
lemma matchType_swap : matchType A b a = matchType A a b := by
  unfold matchType
  simp only [matched_flip (A:=A) (b:=b) (a:=a),fullAt_nonempty_flip (A:=A) (b:=b) (a:=a)]
lemma helpTag_swap : helpTag A b a = helpTag A a b := by
  simp only [helpTag, and_comm, helpCount_swap A b a]
lemma classTag_swap : classTag A b a = classTag A a b := by
  rw [classTag,classTag,matchType_swap,helpTag_swap]
lemma singleton_reversed (hv : Research.Modulus.Valid A)
    (h : FullRow A b a {u} {v}) {i : Inventory M} (hi : i ∈ higher A b a) :
    u ∈ i.2 ∧ v ∈ i.1 := by
  have g : ({u},{v}) ∈ full A b a := mem_full.mpr h
  have hl := (mem_higher.mp hi).2
  have k := (mem_filter.mp hi).1
  have ne : i ≠ ({u},{v}) := by rintro rfl; simp at hl
  obtain ⟨x,hx,hx'⟩ := full_cross hv b a i k _ g ne
  obtain ⟨y,hy,hy'⟩ := full_cross hv b a _ g i k ne.symm
  exact ⟨mem_singleton.mp hy ▸ hy',mem_singleton.mp hx' ▸ hx⟩
lemma higher_matchType (board : Board A) (hb : b ∈ A) (ha : a ∈ A)
    (h : (higher A b a).Nonempty) : matchType A b a ≤ 0 := by
  by_contra! hpos
  have hm := full_if_matchType board.valid hb ha (Int.toNat_of_nonneg hpos.le).symm
  obtain ⟨⟨P,Q⟩,hp⟩ := hm
  obtain ⟨hp,_,r⟩ := mem_fullAt.mp hp
  change FullRow A b a P Q at hp
  obtain ⟨u,rfl⟩ := card_eq_one.mp (show P.card = 1 from r)
  obtain ⟨v,rfl⟩ := card_eq_one.mp (hp.balanced.symm.trans r)
  obtain ⟨i,hi⟩ := h
  have g := (mem_higher.mp hi).1
  obtain ⟨hu,hv⟩ := singleton_reversed board.valid hp hi
  have bne : b ≠ u := fun e => g.out_b (unique_of_valid board.valid) hb ha (e.symm ▸ hu)
  have ane : a ≠ v := fun e => g.out_a (unique_of_valid board.valid) hb ha (e.symm ▸ hv)
  rw [single_type_match board hb ha hp r] at hpos
  simp [rowType,bne,ane] at hpos
end
end FormalExchange
end
section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
def center (b a : ZMod M) := b+b-a
lemma center_swap : center b a = center a b ↔ b+b+b = a+a+a := by
  unfold center
  rw [sub_eq_sub_iff_add_eq_add]
@[simp] lemma step_center (b a : ZMod M) : step (center b a) b = a := by
  unfold step center; abel
@[simp] lemma center_step (c b : ZMod M) : center b (step c b) = c := by
  unfold center step; abel
lemma mem_domain : b ∈ domain A c ↔ b ∈ A ∧ step c b ∈ A := mem_filter
lemma step_inj (board : Board A) (hb : b ∈ A) (ha : a ∈ A)
    (e : step c b = step c a) : b = a :=
  board.double b hb a ha (sub_left_inj.mp e)
lemma domain_input (hb : b ∈ A) (ha : a ∈ A) : b ∈ domain A (center b a) :=
  mem_domain.mpr ⟨hb,by rwa [step_center]⟩
lemma center_out (board : Board A) (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    center b a ∉ A := by
  intro hc
  have eq : b - a = center b a - b := by unfold center; abel
  have neq : center b a ≠ b := by
    intro same
    rw [same,sub_self] at eq
    exact hne (sub_eq_zero.mp eq).symm
  exact hne (board.difference hb ha hc hb hne.symm neq eq).2
lemma center_outside (board : Board A) (h : 2 ≤ (domain A c).card) : c ∉ A := by
  by_contra hc
  have sub : domain A c ⊆ {c} := by
    intro b hb
    obtain ⟨hb,ha⟩ := mem_domain.mp hb
    by_cases h : step c b = b
    · exact mem_singleton.mpr (by unfold step at h; linear_combination h)
    · exact (center_out board hb ha h (by rwa [center_step])).elim
  have k := card_le_card sub
  simp at k
  omega
def others (A : Finset (ZMod M)) (b a : ZMod M) :=
  ((domain A (center b a)).erase b).erase a
def otherInputs (A : Finset (ZMod M)) (b a : ZMod M) :=
  (others A b a).filter (fun x => step (center b a) x ≠ b)
lemma mem_others : c ∈ others A b a ↔
    c ≠ a ∧ c ≠ b ∧ c ∈ A ∧ step (center b a) c ∈ A := by
  rw [others, mem_erase,mem_erase,mem_domain]
lemma mem_otherInputs : c ∈ otherInputs A b a ↔
    c ≠ a ∧ c ≠ b ∧ c ∈ A ∧ step (center b a) c ∈ A ∧ step (center b a) c ≠ b := by
  simp only [otherInputs,mem_filter,mem_others,and_assoc]
lemma properRow_single (hu : u ∈ A) (ha : a ∈ A)
    (ub : u ≠ b) (uc : u ≠ c) (ab : a ≠ b) (ac : a ≠ c) (ua : u ≠ a)
    (eq : b+b+u = c+c+a) : ProperRow A b c {u} {a} := by
  refine ⟨⟨singleton_subset_iff.mpr hu,by simp [ub.symm],by simp [uc.symm]⟩,
    ⟨singleton_subset_iff.mpr ha,by simp [ab.symm],by simp [ac.symm]⟩,
    by simp [ua], dblStamp_iff.mpr ⟨by simp,by simpa using eq⟩⟩
lemma helper_image (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    helpers A b a = (otherInputs A b a).image (step (center b a)) := by
  obtain ⟨ab,ha⟩ := mem_erase.mp ha
  ext u
  constructor
  · intro hu
    obtain ⟨c,hc,h⟩ := helper_iff.mp hu
    obtain ⟨hua,_,ub,_,_,ac,_⟩ := single_data h
    obtain ⟨cb,hc⟩ := mem_erase.mp hc
    have e : step (center b a) c = u := by
      unfold step center
      linear_combination - single_eq h
    exact mem_image.mpr ⟨c,mem_otherInputs.mpr
      ⟨ac.symm,cb,hc,by rwa [e],by rwa [e]⟩,e⟩
  · intro hu
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
    obtain ⟨ca,cb,hc,hu,ub⟩ := mem_otherInputs.mp hc
    have uc : step (center b a) c ≠ c := by
      intro h
      have e : c = center b a := by unfold step at h; linear_combination h
      exact center_out board hb ha ab (e ▸ hc)
    have ua : step (center b a) c ≠ a := fun e =>
      cb (step_inj board hc hb (e.trans (step_center b a).symm))
    exact helper_iff.mpr ⟨c,mem_erase.mpr ⟨cb,hc⟩,
      properRow_single hu ha ub uc ab ca.symm ua (by unfold step center; abel)⟩
theorem helper_card (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    (helpers A b a).card = (otherInputs A b a).card := by
  rw [helper_image board hb ha]
  apply card_image_of_injOn
  intro c hc d hd e
  exact step_inj board (mem_otherInputs.mp hc).2.2.1 (mem_otherInputs.mp hd).2.2.1 e
lemma helper_size (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    (helpers A b a).card + 1 ≤ (domain A (center b a)).card := by
  rw [helper_card board hb ha]
  have sub : otherInputs A b a ⊆ (domain A (center b a)).erase b :=
    (filter_subset ..).trans (erase_subset ..)
  exact (Nat.add_le_add_right (card_le_card sub) 1).trans_eq
    (card_erase_add_one (domain_input hb (mem_erase.mp ha).2))
lemma helper_followed (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b)
    (f : a ∈ domain A (center b a)) :
    (helpers A b a).card + 2 ≤ (domain A (center b a)).card := by
  rw [helper_card board hb ha]
  have h := card_le_card (show otherInputs A b a ⊆ others A b a from filter_subset ..)
  have st := card_erase_add_one (domain_input hb (mem_erase.mp ha).2)
  have ht := card_erase_add_one (mem_erase.mpr ⟨(mem_erase.mp ha).1,f⟩)
  unfold others at h
  omega
end
end FormalExchange
end
section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
def SixBound (A : Finset (ZMod M)) : Prop := ∀ c, (domain A c).card ≤ 6
lemma both_helpers (hv : Research.Modulus.Valid A)
    (hu : (helpers A b a).Nonempty) (hv' : (helpers A a b).Nonempty) :
    (helpers A b a).card = 1 ∧ (helpers A a b).card = 1 := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv'
  have ex : helpers A b a = {x} := by
    refine Subset.antisymm (fun _ hz => mem_singleton.mpr ?_) (singleton_subset_iff.mpr hx)
    exact (shared_helper hv hz hy).trans (shared_helper hv hx hy).symm
  have ey : helpers A a b = {y} := by
    refine Subset.antisymm (fun _ hz => mem_singleton.mpr ?_) (singleton_subset_iff.mpr hy)
    exact (shared_helper hv hx hz).symm.trans (shared_helper hv hx hy)
  simp [ex,ey]
lemma tag_abs (hv : Research.Modulus.Valid A) (b a : ZMod M) :
    (helpTag A b a).natAbs = helpCount A b a := by
  unfold helpTag
  split_ifs with h
  · obtain ⟨k,l⟩ := both_helpers hv h.1 h.2
    rw [helpCount,k,l]
    rfl
  · rfl
lemma tag_good (hv : Research.Modulus.Valid A) (h : ProperRow A b a P Q) :
    helpTag A b a = (helpCount A b a : ℤ) := by
  rcases proper_one_sided hv h with he | he <;> simp [helpTag,he]
lemma tag_positive {j : ℤ} (hj : helpTag A b a = j) (pos : 1 ≤ j) :
    ((helpers A b a).card = j.toNat ∧ helpers A a b = ∅) ∨
    ((helpers A a b).card = j.toNat ∧ helpers A b a = ∅) := by
  unfold helpTag at hj
  split_ifs at hj with h
  · omega
  push Not at h
  unfold helpCount at hj
  by_cases u : (helpers A b a).Nonempty
  · have g := h u
    rw [g,card_empty] at hj
    exact .inl ⟨by omega,g⟩
  · have g := not_nonempty_iff_eq_empty.mp u
    rw [g,card_empty] at hj
    exact .inr ⟨by omega,g⟩
lemma tag_unmatched (board : Board A) (six : SixBound A)
    (hb : b ∈ A) (ha : a ∈ A.erase b) :
    helpTag A b a = -2 ∨ (0 ≤ helpTag A b a ∧ helpTag A b a ≤ 5) := by
  by_cases neg : (helpers A b a).Nonempty ∧ (helpers A a b).Nonempty
  · left; simp [helpTag,neg]
  right
  have ab := (mem_erase.mp ha).1
  have ha' := (mem_erase.mp ha).2
  have g := (helper_size board hb ha).trans (six _)
  have f := (helper_size board ha' (mem_erase.mpr ⟨ab.symm,hb⟩)).trans (six _)
  rw [helpTag,if_neg neg,helpCount]
  by_cases h : (helpers A b a).Nonempty
  · have e := not_nonempty_iff_eq_empty.mp (fun h' => neg ⟨h,h'⟩)
    rw [e,card_empty]; omega
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]; omega
lemma tag_matched (hv : Research.Modulus.Valid A) (m : matched A b a) :
    0 ≤ helpTag A b a ∧ helpTag A b a ≤ 1 := by
  obtain ⟨u,v,h⟩ := m
  have g := card_le_card (helper_forced hv h)
  have f := card_le_card (helper_forced hv h.symm)
  simp only [card_singleton] at g f
  rw [tag_good hv h,helpCount]
  rcases proper_one_sided hv h with he | he <;> rw [he,card_empty] <;> omega
lemma type_one_orientation (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    (m : matchType A b a = 1) :
    (∃ u, FullRow A b a {u} {a} ∧ u ≠ b) ∨
    (∃ u, FullRow A a b {u} {b} ∧ u ≠ a) := by
  obtain ⟨⟨P,Q⟩,hp⟩ := full_if_matchType hv hb ha (t:=1) m
  obtain ⟨h,t,k⟩ := mem_fullAt.mp hp
  change FullRow A b a P Q at h
  obtain ⟨u,rfl⟩ := card_eq_one.mp (show P.card = 1 from k)
  obtain ⟨v,rfl⟩ := card_eq_one.mp (h.balanced.symm.trans k)
  change rowType b a {u} {v} = 1 at t
  by_cases bu : b = u
  · subst u
    exact .inr ⟨v,h.symm, by intro e; subst v; simp [rowType] at t⟩
  have va : v = a := by
    by_contra vne
    simp [rowType, bu,Ne.symm vne] at t
  subst v
  exact .inl ⟨u,h,Ne.symm bu⟩
lemma type_one_follow {x : ZMod M} (h : FullRow A b a {x} {a}) :
    step (center b a) a = x := by
  have e : b+b+x = a+a+a := by simpa using h.eq
  unfold step center
  linear_combination - e
lemma tag_one_oriented (board : Board A) (six : SixBound A)
    (hb : b ∈ A) (ha : a ∈ A.erase b)
    (h : FullRow A b a {u} {a}) (ne : u ≠ b) :
    0 ≤ helpTag A b a ∧ helpTag A b a ≤ 4 := by
  have f := type_one_follow h
  have ha' := (mem_erase.mp ha).2
  have follow : a ∈ domain A (center b a) :=
    mem_domain.mpr ⟨ha', f.symm ▸ h.pos (mem_singleton_self u)⟩
  have g := (helper_followed board hb ha follow).trans (six _)
  have rev := full_forces board.valid h.symm (by simpa using ne.symm)
  by_cases h' : (helpers A a b).Nonempty
  · obtain ⟨x,hx⟩ := h'
    have hx' := mem_singleton.mp (rev hx)
    subst x
    have e : helpers A b a = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain rfl := shared_helper board.valid hy hx
      rw [helper_image board hb ha] at hy
      obtain ⟨c,hc,ey⟩ := mem_image.mp hy
      have hh := mem_otherInputs.mp hc
      exact hh.1 (step_inj board hh.2.2.1 ha' (ey.trans f.symm))
    have r := card_le_card rev
    simp only [card_singleton] at r
    simp [helpTag,e,helpCount]
    omega
  · simp [helpTag,not_nonempty_iff_eq_empty.mp h',helpCount]
    omega
lemma tag_type_one (board : Board A) (six : SixBound A)
    (hb : b ∈ A) (ha : a ∈ A.erase b) (m : matchType A b a = 1) :
    0 ≤ helpTag A b a ∧ helpTag A b a ≤ 4 := by
  obtain ⟨ab,ha'⟩ := mem_erase.mp ha
  rcases type_one_orientation board.valid hb ha' m with ⟨u,h,ne⟩ | ⟨u,h,ne⟩
  · exact tag_one_oriented board six hb ha h ne
  · rw [helpTag_swap]
    exact tag_one_oriented board six ha' (mem_erase.mpr ⟨ab.symm,hb⟩) h ne
lemma type_two_eq (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    (m : matchType A b a = 2) : b+b+b = a+a+a := by
  obtain ⟨⟨P,Q⟩,hp⟩ := full_if_matchType hv hb ha (t:=2) m
  obtain ⟨h,t,k⟩ := mem_fullAt.mp hp
  change FullRow A b a P Q at h
  obtain ⟨u,rfl⟩ := card_eq_one.mp (show P.card = 1 from k)
  obtain ⟨v,rfl⟩ := card_eq_one.mp (h.balanced.symm.trans k)
  change rowType b a {u} {v} = 2 at t
  have bu : b = u := by by_contra e; simp [rowType,e] at t; split_ifs at t; omega
  have av : a = v := by by_contra e; simp [rowType,e] at t; split_ifs at t; omega
  subst u v
  simpa using h.eq
lemma type_two_flip (hb : b ∈ A) (e : b+b+b = a+a+a) (h : u ∈ helpers A b a) :
    u ∈ helpers A a b := by
  obtain ⟨c,hc,g⟩ := helper_iff.mp h
  obtain ⟨hu,_,ub,uc,ab,ac,ua⟩ := single_data g
  obtain ⟨cb,hc⟩ := mem_erase.mp hc
  exact helper_iff.mpr ⟨c,mem_erase.mpr ⟨ac.symm,hc⟩,
    properRow_single hu hb ua uc ab.symm cb.symm ub (by linear_combination single_eq g - e)⟩
lemma tag_type_two (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    (m : matchType A b a = 2) : helpTag A b a = -2 ∨ helpTag A b a = 0 := by
  have eq := type_two_eq hv hb ha m
  have same : helpers A b a = helpers A a b :=
    Subset.antisymm (fun _ hx => type_two_flip hb eq hx) (fun _ hx => type_two_flip ha eq.symm hx)
  by_cases h : (helpers A a b).Nonempty
  · simp [helpTag,same,h]
  · simp [helpTag,helpCount,same,not_nonempty_iff_eq_empty.mp h]
lemma match_cases (A : Finset (ZMod M)) (b a : ZMod M) :
    matchType A b a = -1 ∨ matchType A b a = 0 ∨ matchType A b a = 1 ∨ matchType A b a = 2 := by
  unfold matchType
  split_ifs <;> simp
theorem classes_cover (board : Board A) (six : SixBound A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    classTag A b a ∈ classes := by
  rw [classTag]
  rcases match_cases A b a with h|h|h|h
  · rw [h]
    rcases tag_unmatched board six hb ha with e|⟨l,u⟩
    · rw [e]; decide
    · interval_cases helpTag A b a <;> decide
  · rw [h]
    obtain ⟨l,u⟩ := tag_matched board.valid (matchType_zero.mp h)
    interval_cases helpTag A b a <;> decide
  · rw [h]
    obtain ⟨l,u⟩ := tag_type_one board six hb ha h
    interval_cases helpTag A b a <;> decide
  · rw [h]
    rcases tag_type_two board.valid hb (mem_erase.mp ha).2 h with e|e <;> rw [e] <;> decide
end
end FormalExchange
end
section
namespace FormalLayers
open Finset
noncomputable section
def higherRanks (n : ℕ) (m j : ℤ) : Finset (ℕ × ℕ) :=
  ((ranks n).filter (fun z => decide (massAllowed m j z.1 z.2))).toFinset
def frac (x : Var → ℝ) (m j : ℤ) := x (.p m j)
def unmatched (x : Var → ℝ) (j : ℤ) := frac x (-1) j
def singleMatch (x : Var → ℝ) (j : ℤ) := frac x 1 j
def weightedMass (n : ℕ) (x : Var → ℝ) (m j : ℤ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ z ∈ higherRanks n m j, f z.1 z.2 * x (.mass m j z.1 z.2)
def higherMass (n : ℕ) (x : Var → ℝ) (m j : ℤ) :=
  weightedMass n x m j (fun _ _ => 1)
def properPart (n : ℕ) (x : Var → ℝ) (m j : ℤ) :=
  weightedMass n x m j (fun t _ => if t = 0 then 1 else 0)
def countAt (n : ℕ) (x : Var → ℝ) (m j : ℤ) (i : ℕ) :=
  weightedMass n x m j (fun _ r => if r = i then 4^i else 0)
def helperLimit (j : ℤ) : ℝ := if j = 1 then 9/64 else 1/2^(j.toNat+2)
def sepWeight (m : ℤ) (t r : ℕ) : ℝ :=
  let η := if m = 0 then 1 else 0
  (4 : ℝ)^r / (Nat.choose (2*r-t-2*η) (r-η-(if t = 2 then 1 else 0)) : ℝ)
def I4' (x : Var → ℝ) :=
  unmatched x 3 - singleMatch x 3 + 2*(singleMatch x 2 - x .tri)
def I5 (x : Var → ℝ) :=
  unmatched x 4 - singleMatch x 4 + 2*singleMatch x 3 + x .tri
def I6 (x : Var → ℝ) :=
  unmatched x 5 + 2*singleMatch x 4
def H6 (n : ℕ) (x : Var → ℝ) := (pairs n : ℝ)*I6 x / 6
def rankValue (n : ℕ) (x : Var → ℝ) (t r : ℕ) : ℝ :=
  if r = 1 then
    ∑ c ∈ classes.toFinset, if c.1 = (t : ℤ) then frac x c.1 c.2 / 4 else 0
  else
    ∑ c ∈ higherClasses.toFinset,
      if (t,r) ∈ higherRanks n c.1 c.2 then x (.mass c.1 c.2 t r) else 0
def inUnit (z : ℝ) : Prop := 0 ≤ z ∧ z ≤ 1
structure ExchangeProfile (n : ℕ) (x : Var → ℝ) : Prop where
  fracBounds : ∀ m j, inUnit (x (.p m j))
  massBounds : ∀ m j t r, inUnit (x (.mass m j t r))
  exchangeBounds : ∀ t r, inUnit (x (.exchange t r))
  triBounds : inUnit (x .tri)
  rank : ∀ t r, (t,r) ∈ ranks n → x (.exchange t r) = rankValue n x t r
  total : (∑ c ∈ classes.toFinset, frac x c.1 c.2) = 1
  helpers : (∑ c ∈ classes.toFinset, (c.2.natAbs : ℝ)*frac x c.1 c.2) =
    2 * (∑ c ∈ classes.toFinset, if c.1 = 0 then frac x c.1 c.2 else 0)
  orderThree : (pairs n : ℝ) * (frac x 2 (-2) + frac x 2 0) ≤ 1
  separation : ∀ m j, (m,j) ∈ higherClasses →
    weightedMass n x m j (sepWeight m) ≤ frac x m j
  matchTwo : ∀ j, (0,j) ∈ higherClasses → countAt n x 0 j 2 ≤ frac x 0 j
  matchThree : ∀ j, (0,j) ∈ higherClasses →
    countAt n x 0 j 3 + 2*countAt n x 0 j 2 ≤ (3-(j:ℝ))*frac x 0 j
  matchMass : ∀ j, (0,j) ∈ higherClasses → ∀ e : ℝ, e = 0 ∨ e = 3/512 →
    higherMass n x 0 j ≤ (67/256+e)/4*frac x 0 j - e*countAt n x 0 j 3/4 +
      (1/12-67/1024)*countAt n x 0 j 2
  missingTwo : ∀ j, (-1,j) ∈ higherClasses →
    countAt n x (-1) j 2 ≤ (if 3 ≤ j then 2 else 3)*unmatched x j
  missingMass : ∀ j, (-1,j) ∈ higherClasses → ∀ e : ℝ, e = 0 ∨ e = 3/512 →
    higherMass n x (-1) j ≤ (67/256+e)*unmatched x j - e*countAt n x (-1) j 2
  properLimit : ∀ j, (-1,j) ∈ higherClasses → 1 ≤ j →
    properPart n x (-1) j ≤ helperLimit j * unmatched x j
  properSep : ∀ j, (-1,j) ∈ higherClasses → 1 ≤ j →
    weightedMass n x (-1) j (fun t r =>
      if t = 0 then (4:ℝ)^r / (Nat.choose (2*r-j.toNat) r : ℝ) else 0) ≤ unmatched x j
  endpoints : ∀ j, (-1,j) ∈ higherClasses → 2 ≤ j →
    weightedMass n x (-1) j (fun t r =>
      if t = 2 ∨ r < j.toNat then 1 else 0) ≤ 9/64 * unmatched x j
  joint : ∀ j, (-1,j) ∈ higherClasses → 2 ≤ j →
    higherMass n x (-1) j ≤ (9/64 + helperLimit j)*unmatched x j
  siblings : 2*countAt n x 0 1 2 ≤ frac x 0 1 + frac x 1 1 + 2/(pairs n : ℝ)
  triangle : x .tri ≤ singleMatch x 2
  isolated : 2*x .tri ≤ 3*(unmatched x 4-singleMatch x 4)
  last : ∀ j : ℕ, 2 ≤ j → j ≤ 4 →
    2^(j+2)*properPart n x (-1) j ≤
      unmatched x j - singleMatch x j + (if j = 2 then x .tri else 0)
  domain : (∑ c ∈ classes.toFinset, if 3 ≤ c.2 then frac x c.1 c.2
    else if c.2 = 2 then frac x c.1 c.2 / 3 else 0) ≤ (n:ℝ)/(pairs n : ℝ)
  five : I5 x ≤ (5:ℝ)*↑(n/5)/(pairs n : ℝ)
  six : I6 x ≤ (6:ℝ)*↑(n/6)/(pairs n : ℝ)
  together : n ≤ 13 → (pairs n : ℝ)*(I5 x/5 + I6 x/6) ≤ (↑(n/5):ℝ)
  small : n ≤ 7 → 3*(unmatched x 4-singleMatch x 4) - 2*x .tri + singleMatch x 3 ≤ 0
  noneSix : n ≤ 9 → I6 x ≤ 0
  oneSix : n ≤ 14 → H6 n x ≤ 1
  excludeFive : n ≤ 12 →
    (pairs n : ℝ)*I5 x/5 + ↑(n/5)*H6 n x ≤ (↑(n/5):ℝ)
  pathMin : 10 ≤ n → n ≤ 12 → (12-(n:ℝ))*H6 n x ≤ (pairs n : ℝ)*singleMatch x 4
  pathMax : 10 ≤ n → n ≤ 12 → (pairs n : ℝ)*singleMatch x 4 ≤ 2*H6 n x
  four : n = 10 → (pairs n : ℝ)*I4' x + 8*H6 n x ≤ 8
  three : n = 10 → (pairs n : ℝ)*unmatched x 2 + 27*H6 n x ≤ 30
end
end FormalLayers
end
section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
lemma rank_membership {n t r : ℕ} :
    (t,r) ∈ ranks n ↔ t ≤ 2 ∧ 1 ≤ r ∧ 2*r+2 ≤ n+t := by
  simp only [ranks,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨t',ht,r',hr,rfl,rfl⟩
    rw [List.mem_range'_1] at hr
    omega
  · rintro ⟨ht,hr,k⟩
    refine ⟨t,by omega,r,?_,rfl,rfl⟩
    rw [List.mem_range'_1]
    omega
lemma higherRank_iff {n t r : ℕ} {m j : ℤ} :
    (t,r) ∈ higherRanks n m j ↔ (t,r) ∈ ranks n ∧ massAllowed m j t r := by
  rw [higherRanks,List.mem_toFinset,List.mem_filter,decide_eq_true_iff]
lemma higherClass_iff {m j : ℤ} :
    (m,j) ∈ higherClasses ↔ (m,j) ∈ classes ∧ m ≤ 0 := by
  rw [higherClasses,List.mem_filter,decide_eq_true_iff]
lemma proper_matching_forces_none (board : Board A)
    (h : ProperRow A b a P Q) (hi : 2 ≤ P.card) (m : matched A b a) :
    helpers A b a = ∅ ∧ helpers A a b = ∅ := by
  obtain ⟨u,v,k⟩ := m
  have hc : (P,Q) ∈ higher A b a := mem_higher.mpr ⟨proper_full h,hi⟩
  obtain ⟨uq,vp⟩ := singleton_reversed board.valid (proper_full k) hc
  constructor
  · apply eq_empty_of_forall_notMem
    intro x hx
    have e := mem_singleton.mp (helper_forced board.valid k hx)
    subst x
    exact disjoint_left.mp h.disj vp (helper_forced board.valid h hx)
  · apply eq_empty_of_forall_notMem
    intro x hx
    have e := mem_singleton.mp (helper_forced board.valid k.symm hx)
    subst x
    exact disjoint_left.mp h.disj (helper_forced board.valid h.symm hx) uq
lemma proper_tag_limit (hv : Research.Modulus.Valid A) (h : ProperRow A b a P Q) :
    (helpTag A b a).toNat ≤ P.card := by
  rw [tag_good hv h,Int.toNat_natCast,helpCount]
  rcases proper_one_sided hv h with e|e
  · rw [e,card_empty,zero_add]
    exact card_le_card (helper_forced hv h.symm)
  · rw [e,card_empty,add_zero,h.balanced]
    exact card_le_card (helper_forced hv h)
lemma support_higher (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b)
    {i : Inventory M} (h : i ∈ higher A b a) :
    (rowType b a i.1 i.2, i.1.card) ∈ higherRanks A.card (matchType A b a) (helpTag A b a) := by
  obtain ⟨ab,ha'⟩ := mem_erase.mp ha
  obtain ⟨hr,hi⟩ := mem_higher.mp h
  refine higherRank_iff.mpr ⟨rank_membership.mpr
    ⟨rowType_le ..,by omega,hr.size (unique_of_valid board.valid) hb ha' ab⟩,hi,?_⟩
  by_cases t : rowType b a i.1 i.2 = 0
  · have g := type_zero board.valid hb ha' hr t
    have e := tag_good board.valid g
    refine .inr ⟨by omega,proper_tag_limit board.valid g,?_⟩
    rintro ⟨m,j⟩
    obtain ⟨k,l⟩ := proper_matching_forces_none board g hi (matchType_zero.mp m)
    simp [e,helpCount,k,l] at j
  · exact .inl t
lemma class_tag_eq {p : ZMod M × ZMod M} {m j : ℤ} (h : p ∈ classPairs A m j) :
    matchType A p.1 p.2 = m ∧ helpTag A p.1 p.2 = j := by
  simpa only [classTag,Prod.mk.injEq] using (mem_classPairs.mp h).2.2
lemma class_rank (board : Board A) {m j : ℤ} {p : ZMod M × ZMod M}
    (h : p ∈ classPairs A m j) {i : Inventory M} (hi : i ∈ higher A p.1 p.2) :
    (rowType p.1 p.2 i.1 i.2,i.1.card) ∈ higherRanks A.card m j := by
  obtain ⟨l,k⟩ := class_tag_eq h
  obtain ⟨hb,ha,_⟩ := mem_classPairs.mp h
  rw [← l,← k]
  exact support_higher board hb ha hi
lemma class_higher (board : Board A) (six : SixBound A)
    {m j : ℤ} {p : ZMod M × ZMod M} (h : p ∈ classPairs A m j)
    (hi : (higher A p.1 p.2).Nonempty) : (m,j) ∈ higherClasses := by
  obtain ⟨l,k⟩ := class_tag_eq h
  obtain ⟨hb,ha,tag⟩ := mem_classPairs.mp h
  exact higherClass_iff.mpr ⟨tag ▸ classes_cover board six hb ha,
    l ▸ higher_matchType board hb (mem_erase.mp ha).2 hi⟩
lemma highAt (b a : ZMod M) (A : Finset (ZMod M)) {t r : ℕ} (hr : 2 ≤ r) :
    (higher A b a).filter (fun i => (rowType b a i.1 i.2,i.1.card) = (t,r)) =
      fullAt A b a t r := by
  ext i
  rw [mem_filter,mem_higher,mem_fullAt, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
lemma rank_allowed {n t r : ℕ} {m j : ℤ} (h : (t,r) ∈ higherRanks n m j) : 2 ≤ r :=
  (higherRank_iff.mp h).2.1
end
end FormalExchange
end
section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
variable {m j : ℤ}
lemma ordered_card (A : Finset (ZMod M)) : (ordered A).card = 2 * pairs A.card := by
  calc
    _ = ∑ _i ∈ ordered A, 1 := by simp
    _ = overPairs A (fun _ _ => (1:ℕ)) := sum_ordered A (fun _ _ => (1:ℕ))
    _ = A.card * (A.card-1) := by
      unfold overPairs
      calc
        _ = ∑ _b ∈ A, (A.card-1) := by
          refine sum_congr rfl fun b hb => ?_
          simp [card_erase_of_mem hb]
        _ = _ := by simp
    _ = _ := by
      rw [pairs_eq]
      cases A.card with
      | zero => norm_num
      | succ n => simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq n 1
lemma pairs_positive {n : ℕ} (size : 2 ≤ n) : 0 < (pairs n : ℝ) := by
  rw [pairs_eq]
  exact_mod_cast Nat.choose_pos size
def classAvg (A : Finset (ZMod M)) (m j : ℤ) (f : ZMod M → ZMod M → ℝ) : ℝ :=
  (∑ p ∈ classPairs A m j, f p.1 p.2) / (2 * (pairs A.card : ℝ))
def rowWeight (A : Finset (ZMod M)) (f : ℕ → ℕ → ℝ) (b a : ZMod M) : ℝ :=
  ∑ i ∈ higher A b a, f (rowType b a i.1 i.2) i.1.card / 4^i.1.card
lemma avg_le {f g : ZMod M → ZMod M → ℝ}
    (h : ∀ b ∈ A, ∀ a ∈ A.erase b, classTag A b a = (m,j) → f b a ≤ g b a) :
    classAvg A m j f ≤ classAvg A m j g := by
  unfold classAvg
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro p hp
  obtain ⟨hb,ha,t⟩ := mem_classPairs.mp hp
  exact h _ hb _ ha t
lemma avg_const [NeZero M] (A : Finset (ZMod M)) (m j : ℤ) (c : ℝ) :
    classAvg A m j (fun _ _ => c) = c * frac (profile A) m j := by
  change _ = c * classP A m j
  rw [classAvg,sum_const,nsmul_eq_mul,classP]
  ring
lemma avg_add (A : Finset (ZMod M)) (m j : ℤ) (f g : ZMod M → ZMod M → ℝ) :
    classAvg A m j (fun b a => f b a + g b a) = classAvg A m j f + classAvg A m j g := by
  simp only [classAvg,sum_add_distrib,add_div]
lemma avg_sub (A : Finset (ZMod M)) (m j : ℤ) (f g : ZMod M → ZMod M → ℝ) :
    classAvg A m j (fun b a => f b a - g b a) = classAvg A m j f - classAvg A m j g := by
  simp only [classAvg,sum_sub_distrib,sub_div]
lemma avg_mul (A : Finset (ZMod M)) (m j : ℤ) (c : ℝ) (f : ZMod M → ZMod M → ℝ) :
    classAvg A m j (fun b a => c*f b a) = c * classAvg A m j f := by
  simp only [classAvg,← mul_sum, mul_div_assoc]
lemma row_weight_collapse (board : Board A) {p : ZMod M × ZMod M}
    (hp : p ∈ classPairs A m j) (f : ℕ → ℕ → ℝ) :
    rowWeight A f p.1 p.2 =
      ∑ z ∈ higherRanks A.card m j,
        (fullAt A p.1 p.2 z.1 z.2).card * (f z.1 z.2 / 4^z.2) := by
  let g (i : Inventory M) := (rowType p.1 p.2 i.1 i.2,i.1.card)
  have covers : ∀ i ∈ higher A p.1 p.2, g i ∈ higherRanks A.card m j :=
    fun _ hi => class_rank board hp hi
  unfold rowWeight
  rw [← sum_fiberwise_of_maps_to covers]
  refine sum_congr rfl ?_
  rintro ⟨t,r⟩ hz
  have he : (higher A p.1 p.2).filter (fun i => g i = (t,r)) = fullAt A p.1 p.2 t r :=
    highAt _ _ _ (rank_allowed hz)
  rw [he, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro i hi
  obtain ⟨_,et,er⟩ := mem_fullAt.mp hi
  simp only [et,er]
theorem weighted_identity [NeZero M] (board : Board A) (m j : ℤ) (f : ℕ → ℕ → ℝ) :
    weightedMass A.card (profile A) m j f = classAvg A m j (rowWeight A f) := by
  let X := classPairs A m j
  let R := higherRanks A.card m j
  let D := 2 * (pairs A.card : ℝ)
  let c (p : ZMod M × ZMod M) (z : ℕ × ℕ) := ((fullAt A p.1 p.2 z.1 z.2).card : ℝ)
  calc
    _ = (∑ z ∈ R, ∑ p ∈ X, c p z * (f z.1 z.2 / 4^z.2)) / D := by
      rw [sum_div]
      refine sum_congr rfl fun z hz => ?_
      change f z.1 z.2 * classMass A m j z.1 z.2 = _
      rw [classMass,if_pos (rank_allowed hz), ← sum_mul]
      change f z.1 z.2 * ((∑ p ∈ X, c p z) / (D * 4^z.2)) = _
      ring
    _ = _ := by
      rw [sum_comm]
      unfold classAvg
      exact congrArg (fun x => x/D) (sum_congr rfl fun _ hp => (row_weight_collapse board hp f).symm)
def rankRows (A : Finset (ZMod M)) (b a : ZMod M) (k : ℕ) :=
  (higher A b a).filter (fun i => i.1.card = k)
lemma rowWeight_count (A : Finset (ZMod M)) (k : ℕ) :
    rowWeight A (fun _ r => if r = k then 4^k else 0) =
      fun b a => ((rankRows A b a k).card : ℝ) := by
  funext b a
  calc
    _ = ∑ i ∈ higher A b a, if i.1.card = k then (1:ℝ) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i.1.card = k
      · simp [h]
      · simp [h]
    _ = _ := by rw [← sum_filter,rankRows]; simp
lemma count_identity [NeZero M] (board : Board A) (m j : ℤ) (k : ℕ) :
    countAt A.card (profile A) m j k =
    classAvg A m j (fun b a => ((rankRows A b a k).card : ℝ)) := by
  rw [countAt, weighted_identity board, rowWeight_count]
def totalHigh (A : Finset (ZMod M)) := rowWeight A (fun _ _ => 1)
def properHigh (A : Finset (ZMod M)) := rowWeight A (fun t _ => if t = 0 then 1 else 0)
lemma mass_identity [NeZero M] (board : Board A) (m j : ℤ) :
    higherMass A.card (profile A) m j = classAvg A m j (totalHigh A) :=
  weighted_identity board m j _
lemma proper_identity [NeZero M] (board : Board A) (m j : ℤ) :
    properPart A.card (profile A) m j = classAvg A m j (properHigh A) :=
  weighted_identity board m j _
end
end FormalExchange
end
section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
variable [NeZero M] {m j : ℤ}
omit [NeZero M] in
lemma sum_by_class {K : Type*} [AddCommMonoid K]
    (board : Board A) (six : SixBound A) (f : ZMod M → ZMod M → K) :
    (∑ z ∈ classes.toFinset, ∑ p ∈ classPairs A z.1 z.2, f p.1 p.2) = overPairs A f := by
  let g (p : ZMod M × ZMod M) := classTag A p.1 p.2
  have covers : ∀ p ∈ ordered A, g p ∈ classes.toFinset := by
    intro p hp
    obtain ⟨hb,ha⟩ := mem_ordered.mp hp
    exact List.mem_toFinset.mpr (classes_cover board six hb ha)
  exact (sum_fiberwise_of_maps_to covers (fun p => f p.1 p.2)).trans (sum_ordered A f)
lemma on_classes (board : Board A) (six : SixBound A) (f : ℤ → ℤ → ℝ) :
    (∑ z ∈ classes.toFinset, f z.1 z.2 * frac (profile A) z.1 z.2) =
      (overPairs A (fun b a => f (matchType A b a) (helpTag A b a))) / (2 * (pairs A.card : ℝ)) := by
  rw [← sum_by_class board six,sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [← avg_const,classAvg]
  refine congrArg (fun y => y / (2 * (pairs A.card : ℝ))) ?_
  exact sum_congr rfl fun p hp => by
    obtain ⟨e,g⟩ := class_tag_eq hp
    rw [e,g]
theorem fraction_total (board : Board A) (six : SixBound A) (size : 2 ≤ A.card) :
    (∑ z ∈ classes.toFinset, frac (profile A) z.1 z.2) = 1 := by
  have g := on_classes board six (fun _ _ => 1)
  simp only [one_mul] at g
  rw [g,← sum_ordered,sum_const,nsmul_eq_mul, mul_one,ordered_card,Nat.cast_mul,Nat.cast_ofNat]
  have h := pairs_positive size
  exact div_self (by positivity)
omit [NeZero M] in
lemma helper_total_real (board : Board A) :
    overPairs A (fun b a => ((helpTag A b a).natAbs:ℝ)) =
    2 * overPairs A (fun b a => if matchType A b a = 0 then (1:ℝ) else 0) := by
  have h := congrArg (fun q : ℚ => (q:ℝ)) (helper_balance board)
  unfold overPairs matchWeight at h
  have hi (p : Prop) [Decidable p] : ((if p then (1:ℚ) else 0 : ℚ):ℝ) = if p then 1 else 0 := by
    split_ifs <;> norm_num
  push_cast at h
  simp only [hi] at h
  simpa only [overPairs,tag_abs board.valid,matchType_zero] using h
theorem fraction_helpers (board : Board A) (six : SixBound A) :
    (∑ z ∈ classes.toFinset, (z.2.natAbs:ℝ) * frac (profile A) z.1 z.2) =
    2 * (∑ z ∈ classes.toFinset, if z.1 = 0 then frac (profile A) z.1 z.2 else 0) := by
  have m := on_classes board six (fun i _ => if i = 0 then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul] at m
  rw [m,on_classes board six (fun _ j => (j.natAbs:ℝ)),helper_total_real board,mul_div_assoc]
lemma classP_unit (A : Finset (ZMod M)) (m j : ℤ) :
    inUnit (frac (profile A) m j) := by
  change inUnit (classP A m j)
  unfold classP inUnit
  have h := card_le_card (show classPairs A m j ⊆ ordered A from filter_subset ..)
  rw [ordered_card] at h
  refine ⟨by positivity,div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast h
omit [NeZero M] in
lemma mass_balanced (p q : ℕ) (h : p = q) : mass p q = 1 / 4^p := by
  subst q
  rw [mass,pow_add, ← mul_pow]
  norm_num
lemma at_count (hv : Research.Modulus.Valid A) (b a : ZMod M) (t r : ℕ) :
    ((fullAt A b a t r).card : ℝ) ≤ 4^r := by
  let R := fullAt A b a t r
  have sub : R ⊆ full A b a := filter_subset ..
  have h : (∑ i ∈ R, mass i.1.card i.2.card) ≤ 1 := by
    refine mass_bound (fun _ hi => (mem_full.mp (sub hi)).disj)
      ((full_cross hv b a).mono sub) zero_le_one ?_
    intro i hi
    by_cases h : 1 ≤ i.1.card + i.2.card
    · exact (ratio_one h).trans (by norm_num)
    have e : i.1.card = 0 := by omega
    have d : i.2.card = 0 := by omega
    simp [e,d,ratio]
  have same (i : Inventory M) (hi : i ∈ R) : mass i.1.card i.2.card = 1 / 4^r := by
    obtain ⟨k,_,hr⟩ := mem_fullAt.mp hi
    rw [mass_balanced _ _ k.balanced,hr]
  rw [sum_congr rfl same, sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,
    div_le_iff₀ (by positivity),one_mul] at h
  exact_mod_cast h
lemma sum_count {X : Finset (ZMod M × ZMod M)} (hv : Research.Modulus.Valid A)
    (sub : X ⊆ ordered A) (t r : ℕ) :
    (∑ p ∈ X, ((fullAt A p.1 p.2 t r).card : ℝ)) ≤ 2 * (pairs A.card : ℝ) * 4^r := by
  calc
    _ ≤ ∑ _p ∈ X, (4:ℝ)^r := sum_le_sum fun _ _ => at_count hv _ _ _ _
    _ = (X.card:ℝ) * 4^r := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h := (card_le_card sub).trans_eq (ordered_card A)
      exact_mod_cast h
lemma classMass_unit (hv : Research.Modulus.Valid A) (m j : ℤ) (t r : ℕ) :
    inUnit (classMass A m j t r) := by
  unfold classMass inUnit
  split_ifs
  · exact ⟨by positivity,div_le_one_of_le₀ (sum_count hv (filter_subset ..) t r) (by positivity)⟩
  · norm_num
lemma exchangeMass_unit (hv : Research.Modulus.Valid A) (t r : ℕ) :
    inUnit (exchangeMass A t r) := by
  have h := sum_count hv (Subset.refl (ordered A)) t r
  rw [sum_ordered A (fun b a => ((fullAt A b a t r).card : ℝ))] at h
  unfold exchangeMass inUnit fullCount
  push_cast
  exact ⟨by positivity,div_le_one_of_le₀ h (by positivity)⟩
end
end FormalExchange
end
section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
variable [NeZero M] {m j : ℤ}
omit [NeZero M] in
lemma singleton_count (board : Board A) (hb : b ∈ A) (ha : a ∈ A) (t : ℕ) :
    (fullAt A b a t 1).card = if matchType A b a = (t:ℤ) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨i,hi⟩ := full_if_matchType board.valid hb ha h
    apply card_eq_one.mpr
    refine ⟨i,Subset.antisymm ?_ (singleton_subset_iff.mpr hi)⟩
    intro k hk
    obtain ⟨g,_,hg⟩ := mem_fullAt.mp hi
    obtain ⟨f,_,hf⟩ := mem_fullAt.mp hk
    exact mem_singleton.mpr (full_unique board (i:=k) (j:=i)
      (mem_full.mpr f) (mem_full.mpr g) hf hg)
  · exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun i hi =>
      h (matchType_full board hb ha ⟨i,hi⟩))
omit [NeZero M] in
lemma exchange_classes (board : Board A) (six : SixBound A) (t r : ℕ) :
    exchangeMass A t r =
      ∑ z ∈ classes.toFinset, (∑ p ∈ classPairs A z.1 z.2, ((fullAt A p.1 p.2 t r).card : ℝ)) /
        (2 * (pairs A.card : ℝ) * 4^r) := by
  rw [← sum_div, sum_by_class board six (fun b a => ((fullAt A b a t r).card:ℝ))]
  unfold exchangeMass fullCount overPairs
  push_cast
  rfl
lemma rank_one (board : Board A) (six : SixBound A) (t : ℕ) :
    exchangeMass A t 1 = rankValue A.card (profile A) t 1 := by
  rw [exchange_classes board six,rankValue,if_pos rfl]
  refine sum_congr rfl fun z _ => ?_
  have h : ∀ p ∈ classPairs A z.1 z.2,
      ((fullAt A p.1 p.2 t 1).card:ℝ) = if z.1 = (t:ℤ) then 1 else 0 := by
    intro p hp
    obtain ⟨hb,ha,_⟩ := mem_classPairs.mp hp
    rw [singleton_count board hb (mem_erase.mp ha).2, (class_tag_eq hp).1]
    split_ifs <;> norm_num
  rw [sum_congr rfl h, sum_const,nsmul_eq_mul]
  change _ = if z.1 = (t:ℤ) then classP A z.1 z.2 / 4 else 0
  unfold classP
  split_ifs <;> ring
omit [NeZero M] in
lemma mass_off (board : Board A) (six : SixBound A) {t r : ℕ}
    (h : ¬ ((m,j) ∈ higherClasses ∧ (t,r) ∈ higherRanks A.card m j)) :
    classMass A m j t r = 0 := by
  unfold classMass
  split_ifs with hr
  · have zero (p : ZMod M × ZMod M) (hp : p ∈ classPairs A m j) :
        ((fullAt A p.1 p.2 t r).card : ℝ) = 0 := by
      have empty : fullAt A p.1 p.2 t r = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨g,f,k⟩ := mem_fullAt.mp hi
        have high : i ∈ higher A p.1 p.2 := mem_higher.mpr ⟨g,by omega⟩
        have m' := class_higher board six hp ⟨i,high⟩
        have a := class_rank board hp high
        rw [f,k] at a
        exact h ⟨m',a⟩
      simp [empty]
    rw [sum_eq_zero zero,zero_div]
  · rfl
theorem rank_identity (board : Board A) (six : SixBound A) (t r : ℕ)
    (rank : (t,r) ∈ ranks A.card) :
    exchangeMass A t r = rankValue A.card (profile A) t r := by
  by_cases rt : r = 1
  · exact rt.symm ▸ rank_one board six t
  have hr : 2 ≤ r := by have := (rank_membership.mp rank).2.1; omega
  rw [exchange_classes board six,rankValue,if_neg rt]
  calc
    _ = ∑ z ∈ classes.toFinset, classMass A z.1 z.2 t r := by simp only [classMass,if_pos hr]
    _ = ∑ z ∈ higherClasses.toFinset, classMass A z.1 z.2 t r := by
      symm
      refine sum_subset ?_ ?_
      · intro z hz
        exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hz)).1
      · intro z _ h
        exact mass_off board six fun k => h (List.mem_toFinset.mpr k.1)
    _ = _ := by
      refine sum_congr rfl fun z _ => ?_
      split_ifs with e
      · rfl
      · exact mass_off board six fun k => e k.2
end
end FormalExchange
end
section
namespace Research.Modulus
open Finset
variable {N m : ℕ} {A B C : Finset (ZMod N)}
def DoubleInj {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  Set.InjOn (fun x : ZMod N => x+x) ↑A
def AffineEquivalent {N : ℕ} (A B : Finset (ZMod N)) : Prop :=
  ∃ (u v : ZMod N), IsUnit u ∧ A.image (fun x => u*x+v) = B
theorem affine_injective {u : ZMod N} (hu : IsUnit u) (v : ZMod N) :
    Function.Injective (fun x => u*x+v) := by
  intro x y he
  exact hu.mul_right_injective (add_right_cancel he)
theorem AffineEquivalent.trans (ab : AffineEquivalent A B) (bc : AffineEquivalent B C) :
    AffineEquivalent A C := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨w,z,hw,rfl⟩ := bc
  refine ⟨w*u,w*v+z,hw.mul hu,?_⟩
  rw [image_image]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring
theorem AffineEquivalent.refl (A : Finset (ZMod N)) : AffineEquivalent A A :=
  ⟨1,0,isUnit_one, by simp⟩
theorem AffineEquivalent.symm (ab : AffineEquivalent A B) : AffineEquivalent B A := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨w,rfl⟩ := hu
  refine ⟨↑(w⁻¹),-(↑(w⁻¹)*v),(w⁻¹).isUnit,?_⟩
  rw [image_image]
  have id' :
      (fun x : ZMod N => ↑(w⁻¹)*x + -(↑(w⁻¹)*v)) ∘ (fun x => ↑w*x+v) = id := by
    funext x
    simp [mul_add, ← mul_assoc]
  rw [id', image_id]
theorem AffineEquivalent.card_eq (ab : AffineEquivalent A B) : A.card = B.card := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  exact (card_image_of_injective _ (affine_injective hu v)).symm
theorem AffineEquivalent.valid (ab : AffineEquivalent A B) (hv : Valid A) : Valid B := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  have inj := (affine_injective hu v).injOn (s := (A : Set _))
  intro f length weight y hy
  rw [card_image_of_injOn inj, sum_image inj] at length
  rw [sum_image inj, sum_image inj] at weight
  let g := fun x => f (u*x+v)
  change ∑ x ∈ A, g x = A.card at length
  have term (x : ZMod N) : g x • (u*x+v) = u*(g x • x) + g x • v := by
    simp only [nsmul_eq_mul]
    ring
  change (∑ x ∈ A, g x • (u*x+v)) = ∑ x ∈ A, (u*x+v) at weight
  simp only [term, sum_add_distrib, ← mul_sum, ← sum_smul, length, sum_const] at weight
  rw [← Finset.mul_sum A (fun x => x) u] at weight
  have same := hu.mul_right_injective (add_right_cancel weight)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact hv g length same x hx
theorem AffineEquivalent.valid_iff (ab : AffineEquivalent A B) : Valid A ↔ Valid B :=
  ⟨ab.valid,ab.symm.valid⟩
theorem AffineEquivalent.doubleInj (ab : AffineEquivalent A B) (h : DoubleInj A) :
    DoubleInj B := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  intro a ha b hb he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have eq : u*(x+x) = u*(y+y) := by
    change u*x+v+(u*x+v) = u*y+v+(u*y+v) at he
    linear_combination he
  rw [h hx hy (hu.mul_right_injective eq)]
theorem AffineEquivalent.doubleInj_iff (ab : AffineEquivalent A B) :
    DoubleInj A ↔ DoubleInj B := ⟨ab.doubleInj,ab.symm.doubleInj⟩
theorem exists_unit_lift [NeZero N] (d : m ∣ N) {u : ZMod m} (hu : IsUnit u) :
    ∃ U : ZMod N, IsUnit U ∧ ZMod.castHom d (ZMod m) U = u := by
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective d hu.unit
  exact ⟨v.val,v.isUnit, (congrArg Units.val hv).trans hu.unit_spec⟩
theorem lift_affine_equivalence [NeZero N] (d : m ∣ N)
    {D : Finset (ZMod m)}
    (ab : AffineEquivalent (A.image (ZMod.castHom d (ZMod m))) D) :
    ∃ A' : Finset (ZMod N), AffineEquivalent A A' ∧ A'.image (ZMod.castHom d (ZMod m)) = D := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨U,hU,rfl⟩ := exists_unit_lift d hu
  obtain ⟨V,rfl⟩ := ZMod.castHom_surjective d v
  refine ⟨_, ⟨U,V,hU,rfl⟩, ?_⟩
  rw [image_image,image_image]
  congr 1
  funext x
  simp only [Function.comp_apply,map_add,map_mul]
end Research.Modulus
end
section
namespace FormalCenters
open Finset FormalExchange
open FormalCuts
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}
def shift (A : Finset (ZMod M)) (c : ZMod M) := A.image fun x => x-c
lemma shift_equiv (A : Finset (ZMod M)) (c : ZMod M) : AffineEquivalent A (shift A c) :=
  ⟨1,-c,isUnit_one,by simp [shift,sub_eq_add_neg]⟩
lemma shift_board (board : Board A) (c : ZMod M) : Board (shift A c) := by
  have he := shift_equiv A c
  have hd : DoubleInj A := fun _ hx _ hy e => board.double _ hx _ hy e
  exact ⟨he.valid board.valid,fun _ hx _ hy e => he.doubleInj hd hx hy e⟩
@[simp] lemma shift_size (A : Finset (ZMod M)) (c : ZMod M) : (shift A c).card = A.card :=
  (shift_equiv A c).card_eq.symm
@[simp] lemma mem_shift : x ∈ shift A c ↔ x+c ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa using hy
  · intro h
    exact mem_image.mpr ⟨_,h,add_sub_cancel_right ..⟩
@[simp] lemma sub_mem_shift : x-c ∈ shift A c ↔ x ∈ A := by simp
lemma shift_step (b a c : ZMod M) : step (b-c) (a-c) = step b a - c := by
  unfold step; abel
lemma shift_domain (A : Finset (ZMod M)) (b c : ZMod M) :
    domain (shift A c) (b-c) = shift (domain A b) c := by
  ext x
  rw [mem_domain,mem_shift,mem_shift,mem_shift,mem_domain]
  rw [show step (b-c) x + c = step b (x+c) by unfold step; abel]
lemma shift_domain_zero (A : Finset (ZMod M)) (c : ZMod M) :
    domain (shift A c) 0 = shift (domain A c) c := by simpa using shift_domain A c c
def outputs (A : Finset (ZMod M)) (c : ZMod M) := (domain A c).image (step c)
def starts (A : Finset (ZMod M)) (c : ZMod M) :=
  (domain A c).filter fun b => step c b ∈ domain A c
def ends (A : Finset (ZMod M)) (c : ZMod M) :=
  (starts A c).image (step c)
def isolated (A : Finset (ZMod M)) (c : ZMod M) :=
  domain A c \ (starts A c ∪ ends A c)
lemma mem_starts : b ∈ starts A c ↔ b ∈ domain A c ∧ step c b ∈ domain A c := mem_filter
lemma shift_starts (A : Finset (ZMod M)) (b c : ZMod M) :
    starts (shift A c) (b-c) = shift (starts A b) c := by
  ext x
  rw [mem_starts,shift_domain,mem_shift,mem_shift,mem_shift,mem_starts]
  rw [show step (b-c) x + c = step b (x+c) by unfold step; abel]
lemma shift_starts_zero (A : Finset (ZMod M)) (c : ZMod M) :
    starts (shift A c) 0 = shift (starts A c) c := by simpa using shift_starts A c c
lemma shift_outputs (A : Finset (ZMod M)) (b c : ZMod M) :
    outputs (shift A c) (b-c) = shift (outputs A b) c := by
  rw [outputs,shift_domain,shift,outputs,shift,image_image,image_image]
  congr 1
  funext x
  exact shift_step b x c
lemma domain_sub (A : Finset (ZMod M)) (c : ZMod M) : domain A c ⊆ A := filter_subset ..
lemma outputs_sub (A : Finset (ZMod M)) (c : ZMod M) : outputs A c ⊆ A := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (mem_domain.mp hy).2
lemma outputs_card (board : Board A) (c : ZMod M) : (outputs A c).card = (domain A c).card :=
  card_image_of_injOn (fun _ hx _ hy e => step_inj board (mem_domain.mp hx).1 ((mem_domain.mp hy).1) e)
lemma ends_card (board : Board A) (c : ZMod M) : (ends A c).card = (starts A c).card :=
  card_image_of_injOn fun _ hx _ hy e => step_inj board
    (mem_domain.mp (mem_starts.mp hx).1).1 (mem_domain.mp (mem_starts.mp hy).1).1 e
lemma ends_eq (A : Finset (ZMod M)) (c : ZMod M) :
    ends A c = domain A c ∩ outputs A c := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hx⟩ := mem_starts.mp hy
    exact mem_inter.mpr ⟨hx,mem_image.mpr ⟨y,hy,rfl⟩⟩
  · intro h
    obtain ⟨hd,ho⟩ := mem_inter.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ho
    exact mem_image.mpr ⟨y,mem_starts.mpr ⟨hy,hd⟩,rfl⟩
lemma occupancy (board : Board A) (c : ZMod M) :
    2*(domain A c).card ≤ A.card + (starts A c).card := by
  have sub := card_le_card (union_subset (domain_sub A c) (outputs_sub A c))
  have eq := card_union_add_card_inter (domain A c) (outputs A c)
  rw [← ends_eq,ends_card board,outputs_card board] at eq
  omega
def NoFour (A : Finset (ZMod M)) : Prop :=
  ∀ c b, b ∈ domain A c → step c b ∈ domain A c →
    step c (step c b) ∈ domain A c →
    ¬ [b,step c b,step c (step c b),step c (step c (step c b))].Nodup
def Short (A : Finset (ZMod M)) (c : ZMod M) : Prop :=
  ∀ b ∈ domain A c, step c b ∈ domain A c → step c (step c b) ∉ domain A c
lemma Short.disjoint (h : Short A c) : Disjoint (starts A c) (ends A c) := by
  refine disjoint_left.mpr ?_
  intro x hs he
  obtain ⟨y,hy,rfl⟩ := mem_image.mp he
  obtain ⟨hy,hx⟩ := mem_starts.mp hy
  exact h y hy hx (mem_starts.mp hs).2
lemma Short.isolated_count (board : Board A) (h : Short A c) :
    (isolated A c).card + 2*(starts A c).card = (domain A c).card := by
  have sub : starts A c ∪ ends A c ⊆ domain A c := by
    rw [ends_eq]
    exact union_subset (filter_subset ..) inter_subset_left
  rw [isolated,two_mul]
  have eq := card_sdiff_add_card_eq_card sub
  rw [card_union_of_disjoint h.disjoint,ends_card board c] at eq
  exact eq
lemma Short.translate (h : Short A c) : Short (shift A c) 0 := by
  rw [← show c-c = 0 by abel]
  intro x
  obtain ⟨y,rfl⟩ : ∃ y, x = y-c := ⟨x+c,(add_sub_cancel_right ..).symm⟩
  simpa only [shift_domain,shift_step,sub_mem_shift] using h y
end
end FormalCenters
end
section
namespace FormalCenters
open Finset FormalExchange
open FormalCuts
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}
variable {w v : Multiset (ZMod M)} {r s : ℕ}
def Capacity (A : Finset (ZMod M)) (c : ZMod M) (w : Multiset (ZMod M)) (r : ℕ) : Prop :=
  ∀ j ≤ r, ∃ v, Supported A v ∧ v.card = w.card + j ∧ v.sum = w.sum + j • c ∧
    (0 < j → ¬ v.Nodup)
lemma cap_zero (hw : Supported A w) (c : ZMod M) : Capacity A c w 0 := by
  intro j hj
  have : j = 0 := by omega
  subst j
  exact ⟨w,hw,by simp,by simp,by simp⟩
lemma cap_empty (A : Finset (ZMod M)) (c : ZMod M) : Capacity A c 0 0 :=
  cap_zero (by intro x hx; simp at hx) c
lemma Capacity.weaken (h : Capacity A c w r) (le : s ≤ r) : Capacity A c w s :=
  fun _ hj => h _ (hj.trans le)
lemma Capacity.add (h : Capacity A c w r) (g : Capacity A c v s) :
    Capacity A c (w+v) (r+s) := by
  intro j hj
  let i := min j r
  let k := j-i
  have ki : i + k = j := by dsimp [i,k]; omega
  obtain ⟨u,hu,cu,su,du⟩ := h i (min_le_right ..)
  obtain ⟨t,ht,ct,st,dt⟩ := g k (by dsimp [i,k]; omega)
  refine ⟨u+t,hu.add ht,?_,?_,?_⟩
  · rw [Multiset.card_add,cu,ct,Multiset.card_add]; omega
  · rw [Multiset.sum_add,su,st,Multiset.sum_add,← ki, add_smul]
    abel
  · intro jpos hn
    obtain ⟨nd,nd',_⟩ := Multiset.nodup_add.mp hn
    by_cases h : 0 < i
    · exact du h nd
    · exact dt (by omega) nd'
lemma Capacity.before (hx : x ∈ A) (hy : step c x ∈ A)
    (h : Capacity A c ({x} + {x}) r) : Capacity A c {step c x} (r+1) := by
  intro j hj
  cases j with
  | zero =>
    exact cap_zero (A:=A) (w:={step c x}) (by intro a ha; rwa [Multiset.mem_singleton.mp ha]) c 0 le_rfl
  | succ k =>
    obtain ⟨v,hv,len,sum,rep⟩ := h k (by omega)
    by_cases eq : k = 0
    · subst k
      refine ⟨x ::ₘ x ::ₘ 0,?_,by simp,?_,by simp⟩
      · exact fun a ha => (by simpa using ha : a = x) ▸ hx
      · simp [step]
    · refine ⟨v,hv,?_,?_,fun _ => rep (by omega)⟩
      · simp at len ⊢; omega
      · simp only [Multiset.sum_add, Multiset.sum_singleton] at sum ⊢
        rw [sum,step,succ_nsmul]; abel
lemma cap_single (hx : x ∈ A) (c : ZMod M) : Capacity A c {x} 0 :=
  cap_zero (by intro a ha; rwa [Multiset.mem_singleton.mp ha]) c
lemma cap_step (hx : x ∈ domain A c) : Capacity A c {step c x} 1 := by
  obtain ⟨xA,yA⟩ := mem_domain.mp hx
  exact ((cap_single xA c).add (cap_single xA c)).before xA yA
lemma cap_output (hx : x ∈ outputs A c) : Capacity A c {x} 1 := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact cap_step hy
lemma cap_start (hx : x ∈ starts A c) : Capacity A c {step c (step c x)} 3 := by
  obtain ⟨xD,yD⟩ := mem_starts.mp hx
  obtain ⟨yA,zA⟩ := mem_domain.mp yD
  exact ((cap_step xD).add (cap_step xD)).before yA zA
lemma cap_sum (S : Finset (ZMod M)) (f : ZMod M → ℕ)
    (h : ∀ x ∈ S, Capacity A c {x} (f x)) :
    Capacity A c S.val (∑ x ∈ S, f x) := by
  induction S using Finset.induction_on with
  | empty => simpa using cap_empty A c
  | @insert x S hx ih =>
    have g := h x (mem_insert_self ..)
    have k := ih (fun y hy => h y (mem_insert_of_mem hy))
    rw [sum_insert hx,insert_val_of_notMem hx]
    simpa using g.add k
lemma cap_outputs (sub : S ⊆ outputs A c) : Capacity A c S.val S.card := by
  simpa using cap_sum S (fun _ => 1) (fun _ hx => cap_output (sub hx))
lemma Capacity.more (h : Capacity A c v r) (hw : Supported A w) (cover : v ≤ w) :
    Capacity A c w r := by
  have g : Supported A (w-v) := fun _ hx => hw _ (Multiset.mem_of_le (Multiset.sub_le_self ..) hx)
  have f := (cap_zero g c).add h
  rwa [zero_add,tsub_add_cancel_of_le cover] at f
theorem split_outputs {F : Finset (ZMod M)} (hw : Supported A w)
    (sub : F ⊆ outputs A c) (cover : F.val ≤ w) :
    ∃ v, Supported A v ∧ v.card = w.card + F.card ∧ v.sum = w.sum + F.card • c ∧
      w - F.val ≤ v ∧ (F.Nonempty → ¬ v.Nodup) := by
  obtain ⟨u,hu,cu,su,du⟩ := cap_outputs sub F.card le_rfl
  let t := w-F.val
  have ht : Supported A t := fun _ hx => hw _ (Multiset.mem_of_le (Multiset.sub_le_self ..) hx)
  have hh : t + F.val = w := tsub_add_cancel_of_le cover
  refine ⟨t+u,ht.add hu,?_,?_,Multiset.le_add_right t u,?_⟩
  · rw [Multiset.card_add,cu,← add_assoc,← Multiset.card_add,hh]
  · rw [Multiset.sum_add,su,← add_assoc,← Multiset.sum_add,hh]
  · exact fun g h => du (card_pos.mpr g) (Multiset.nodup_add.mp h).2.1
end
end FormalCenters
end
section
namespace FormalCenters
open Finset FormalExchange
open FormalCuts
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}
lemma impossible_cap {w : Multiset (ZMod M)} {r j : ℕ} (hv : Valid A)
    (h : Capacity A c w r) (pos : 0 < j) (le : j ≤ r)
    (len : w.card + j = A.card) (sum : w.sum + j • c = A.val.sum) : False := by
  obtain ⟨v,hv',kv,sv,dv⟩ := h j le
  have eq := word_eq_of_valid hv hv' (kv.trans len) (sv.trans sum)
  exact dv pos (eq.symm ▸ A.nodup)
lemma impossible_deletion (hv : Valid A) (sub : S ⊆ A) (some : S.Nonempty)
    (sum : S.val.sum = S.card • c)
    (can : Capacity A c (A\S).val S.card) : False := by
  refine impossible_cap hv can (card_pos.mpr some) le_rfl (card_sdiff_add_card_eq_card sub) ?_
  rw [← sum]
  exact congrArg Prod.fst (val_complement sub)
lemma zero_sum_bound (board : Board A) (sub : S ⊆ A) (some : S.Nonempty)
    (sum : S.val.sum = S.card • c) : (domain A c).card < 2*S.card := by
  by_contra! h
  have k := card_le_card (show outputs A c ∩ S ⊆ S from inter_subset_right)
  have f := card_sdiff_add_card_inter (outputs A c) S
  rw [outputs_card board] at f
  have hc := cap_outputs (show outputs A c \ S ⊆ outputs A c from sdiff_subset)
  have sub' : outputs A c \ S ⊆ A \ S := fun _ hx =>
    mem_sdiff.mpr ⟨outputs_sub A c (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  exact impossible_deletion board.valid sub some sum
    ((hc.weaken (s:=S.card) (by omega)).more
      (Supported.of_sub (show A\S ⊆ A from sdiff_subset)) (val_le_iff.mpr sub'))
lemma step_ne (out : c ∉ A) (h : b ∈ A) : step c b ≠ b := by
  intro e
  have f : b = c := by unfold step at e; linear_combination e
  exact out (f ▸ h)
lemma is_two_cycle (c b : ZMod M) : step c (step c b) = b ↔ step c b + b = 2*c := by
  unfold step
  constructor <;> intro e <;> linear_combination e
lemma three_sum (e : step c (step c (step c b)) = b) :
    b + (step c b + step c (step c b)) = 3*c := by
  unfold step at *
  linear_combination e
lemma no_two (board : Board A) (size : 4 ≤ (domain A c).card) (hb : b ∈ domain A c) :
    step c (step c b) ≠ b := by
  intro e
  have out := center_outside board (show 2 ≤ (domain A c).card by omega)
  obtain ⟨hb,ha⟩ := mem_domain.mp hb
  have ne := step_ne out hb
  let S := ({step c b,b} : Finset _)
  have sub : S ⊆ A := insert_subset ha (singleton_subset_iff.mpr hb)
  have k : S.card = 2 := by simp [S,ne]
  have sum : S.val.sum = S.card • c := by
    rw [k,val_sum_id,sum_pair ne,nsmul_eq_mul]
    simpa using (is_two_cycle c b).mp e
  have g := zero_sum_bound board sub (card_pos.mp (by omega)) sum
  omega
lemma no_three (board : Board A) (size : 6 ≤ (domain A c).card)
    (hb : b ∈ domain A c) (ha : step c b ∈ domain A c) :
    step c (step c (step c b)) ≠ b := by
  intro e
  have out := center_outside board (show 2 ≤ (domain A c).card by omega)
  have bA := (mem_domain.mp hb).1
  obtain ⟨aA,dA⟩ := mem_domain.mp ha
  have ba := Ne.symm (step_ne out bA)
  have bd := Ne.symm (no_two board (by omega) hb)
  have ad := Ne.symm (step_ne out aA)
  let S := ({b,step c b,step c (step c b)} : Finset _)
  have sub : S ⊆ A := insert_subset bA (insert_subset aA (singleton_subset_iff.mpr dA))
  have k : S.card = 3 := by simp [S,ba,bd,ad]
  have sum : S.val.sum = S.card • c := by
    rw [k,val_sum_id,nsmul_eq_mul]
    simpa [S,ba,bd,ad] using three_sum e
  have g := zero_sum_bound board sub (card_pos.mp (by omega)) sum
  omega
lemma NoFour.return_third (h : NoFour A) (board : Board A)
    (size : 4 ≤ (domain A c).card)
    (hb : b ∈ domain A c) (ha : step c b ∈ domain A c)
    (hd : step c (step c b) ∈ domain A c) :
    step c (step c (step c b)) = b := by
  by_contra ne
  have out := center_outside board (show 2 ≤ (domain A c).card by omega)
  have f := step_ne out (mem_domain.mp hb).1
  have g := step_ne out (mem_domain.mp ha).1
  have k := step_ne out (mem_domain.mp hd).1
  exact h c b hb ha hd (by simp [Ne.symm f,Ne.symm g,Ne.symm k,
    Ne.symm (no_two board size hb),Ne.symm (no_two board size ha),Ne.symm ne])
theorem short_at_six (board : Board A) (h : NoFour A) (size : 6 ≤ (domain A c).card) :
    Short A c := by
  intro b hb ha hd
  exact no_three board size hb ha (h.return_third board (by omega) hb ha hd)
end
end FormalCenters
end
section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
variable {m j : ℤ}
lemma crossing_cost [NeZero M] {ι : Type*} {s : Finset ι}
    {P Q : ι → Finset (ZMod M)}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (h : Crossing s P Q) :
    (∑ i ∈ s, 1 / (((P i).card + (Q i).card).choose (P i).card : ℝ)) ≤ 1 := by
  have k := (Rat.cast_le (K:=ℝ)).mpr (bollobas hd h)
  simpa [Research.Modulus.SignedRows.cost] using k
lemma sep_number (p q f g r h t : ℕ) (hp : p + h + f = r) (hq : q + h + g = r)
    (lf : f ≤ 1) (lg : g ≤ 1) (ht : t = f+g) :
    Nat.choose (2*r-t-2*h) (r-h-(if t = 2 then 1 else 0)) = (p+q).choose p := by
  have he : 2*r-t-2*h = p+q := by omega
  have k : r-h-(if t = 2 then 1 else 0) = p ∨ r-h-(if t = 2 then 1 else 0) = q := by
    split_ifs <;> omega
  rw [he]
  rcases k with k|k
  · rw [k]
  · rw [k,Nat.choose_symm_add]
lemma card_strip {H : Finset (ZMod M)}
    (sub : H ⊆ P) (miss : b ∉ H) :
    ((P\H).erase b).card + H.card + (if b ∈ P then 1 else 0) = P.card := by
  have h := card_sdiff_add_card_eq_card sub
  split_ifs with k
  · have g := card_erase_add_one (mem_sdiff.mpr ⟨k,miss⟩)
    omega
  · rw [erase_eq_of_notMem (fun g => k (mem_sdiff.mp g).1),add_zero]
    exact h
lemma sep_cost (P Q H K : Finset (ZMod M)) (b a : ZMod M) (m : ℤ)
    (bal : P.card = Q.card) (pos : H ⊆ P) (neg : K ⊆ Q)
    (hb : b ∉ H) (ha : a ∉ K) (h : H.card = if m = 0 then 1 else 0) (k : K.card = H.card) :
    sepWeight m (rowType b a P Q) P.card / 4^P.card =
      1 / (((((P\H).erase b).card + ((Q\K).erase a).card).choose ((P\H).erase b).card) : ℝ) := by
  have hp := card_strip pos hb
  have hq := card_strip neg ha
  rw [k, ← bal] at hq
  have g := sep_number _ _ _ _ _ _ (rowType b a P Q) hp hq
    (by split_ifs <;> omega) (by split_ifs <;> omega) rfl
  rw [h] at g
  unfold sepWeight
  dsimp only
  rw [g]
  have nn : (4:ℝ)^P.card ≠ 0 := by positivity
  rw [div_right_comm,div_self nn]
lemma sep_stripped [NeZero M] (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    (H K : Finset (ZMod M)) (m : ℤ)
    (out : b ∉ H) (out' : a ∉ K) (h : H.card = if m = 0 then 1 else 0) (k : K.card = H.card)
    (pos : ∀ i ∈ higher A b a, H ⊆ i.1) (neg : ∀ i ∈ higher A b a, K ⊆ i.2) :
    rowWeight A (sepWeight m) b a ≤ 1 := by
  let T := higher A b a
  let P (i : Inventory M) := (i.1\H).erase b
  let Q (i : Inventory M) := (i.2\K).erase a
  have hd : ∀ i ∈ T, Disjoint (P i) (Q i) := by
    intro i hi
    exact (mem_higher.mp hi).1.disj.mono ((erase_subset ..).trans sdiff_subset)
      ((erase_subset ..).trans sdiff_subset)
  have hc : Crossing T P Q := by
    intro i hi j hj ne
    obtain ⟨x,hx,hx'⟩ := higher_cross hv b a i hi j hj ne
    have g := (mem_higher.mp hi).1
    have f := (mem_higher.mp hj).1
    have xb : x ≠ b := fun e => f.out_b (unique_of_valid hv) hb ha (e ▸ hx')
    have xa : x ≠ a := fun e => g.out_a (unique_of_valid hv) hb ha (e ▸ hx)
    have h1 : x ∉ H := fun t => disjoint_left.mp f.disj (pos j hj t) hx'
    have h2 : x ∉ K := fun t => disjoint_left.mp g.disj hx (neg i hi t)
    exact ⟨x,mem_erase.mpr ⟨xb,mem_sdiff.mpr ⟨hx,h1⟩⟩,
      mem_erase.mpr ⟨xa,mem_sdiff.mpr ⟨hx',h2⟩⟩⟩
  apply le_trans (le_of_eq _) (crossing_cost hd hc)
  exact sum_congr rfl fun i hi => sep_cost i.1 i.2 H K b a m (mem_higher.mp hi).1.balanced
    (pos i hi) (neg i hi) out out' h k
lemma sep_at_pair [NeZero M] (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    (tag : matchType A b a = m) : rowWeight A (sepWeight m) b a ≤ 1 := by
  by_cases z : m = 0
  · obtain ⟨x,y,g⟩ := matchType_zero.mp (tag.trans z)
    refine sep_stripped hv hb ha {y} {x} m g.neg.out_b g.pos.out_a (by simp [z])
      (by simp) ?_ ?_
    · exact fun _ hi => singleton_subset_iff.mpr (singleton_reversed hv (proper_full g) hi).2
    · exact fun _ hi => singleton_subset_iff.mpr (singleton_reversed hv (proper_full g) hi).1
  · exact sep_stripped hv hb ha ∅ ∅ m (notMem_empty _) (notMem_empty _) (by simp [z])
      rfl (fun _ _ => empty_subset _) (fun _ _ => empty_subset _)
theorem separation [NeZero M] (board : Board A) (m j : ℤ) :
    weightedMass A.card (profile A) m j (sepWeight m) ≤ frac (profile A) m j := by
  rw [weighted_identity board,← one_mul (frac _ _ _),← avg_const]
  apply avg_le
  intro b hb a ha h
  exact sep_at_pair board.valid hb (mem_erase.mp ha).2 (congrArg Prod.fst h)
end
end FormalExchange
end
section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
variable {s : Finset (Inventory M)}
def rMass (s : Finset (Inventory M)) := ∑ i ∈ s, 1 / (4:ℝ)^i.1.card
lemma rMass_mono {u : Finset (Inventory M)} (h : s ⊆ u) : rMass s ≤ rMass u :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)
lemma rMass_cast (h : s ⊆ higher A b a) :
    rMass s = ((∑ i ∈ s, mass i.1.card i.2.card : ℚ):ℝ) := by
  rw [rMass,Rat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mass_balanced _ _ (mem_higher.mp (h hi)).1.balanced]
  push_cast
  rfl
lemma totalHigh_mass (A : Finset (ZMod M)) (b a : ZMod M) :
    totalHigh A b a = rMass (higher A b a) := rfl
lemma rowWeight_filter (A : Finset (ZMod M)) (b a : ZMod M) (C : ℕ → ℕ → Prop)
    [DecidableRel C] (f : ℕ → ℕ → ℝ) :
    rowWeight A (fun t r => if C t r then f t r else 0) b a =
      ∑ i ∈ higher A b a with C (rowType b a i.1 i.2) i.1.card,
        f (rowType b a i.1 i.2) i.1.card / 4^i.1.card := by
  rw [sum_filter,rowWeight]
  exact sum_congr rfl fun _ _ => by split_ifs <;> simp
lemma rowWeight_ones (A : Finset (ZMod M)) (b a : ZMod M)
    (C : ℕ → ℕ → Prop) [DecidableRel C] :
    rowWeight A (fun t r => if C t r then 1 else 0) b a =
      rMass ((higher A b a).filter (fun i => C (rowType b a i.1 i.2) i.1.card)) :=
  rowWeight_filter A b a C (fun _ _ => 1)
lemma higher_swap {i : Inventory M} (hi : i ∈ higher A b a) : i.swap ∈ higher A a b := by
  obtain ⟨h,r⟩ := mem_higher.mp hi
  exact mem_higher.mpr ⟨h.symm,r.trans_eq h.balanced⟩
lemma rowWeight_swap (A : Finset (ZMod M)) (f : ℕ → ℕ → ℝ) (b a : ZMod M) :
    rowWeight A f b a = rowWeight A f a b := by
  refine sum_bij' (fun i _ => i.swap) (fun i _ => i.swap)
    (fun _ h => higher_swap h) (fun _ h => higher_swap h) (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro i hi
  simp only [Prod.fst_swap, Prod.snd_swap, (mem_higher.mp hi).1.balanced,
    rowType_symm b a]
lemma properHigh_swap (A : Finset (ZMod M)) (b a : ZMod M) :
    properHigh A b a = properHigh A a b := rowWeight_swap _ _ _ _
lemma totalHigh_swap (A : Finset (ZMod M)) (b a : ZMod M) :
    totalHigh A b a = totalHigh A a b := rowWeight_swap _ _ _ _
lemma rankRows_swap (A : Finset (ZMod M)) (b a : ZMod M) (k : ℕ) :
    (rankRows A b a k).card = (rankRows A a b k).card := by
  have g := rowWeight_swap A (fun _ r => if r = k then 4^k else 0) b a
  rw [rowWeight_count] at g
  dsimp only at g
  exact_mod_cast g
lemma strip_Q_fixed (s : Finset (Inventory M)) (sub : s ⊆ higher A b a)
    (H : Finset (ZMod M)) (fixed : ∀ i ∈ s, H ⊆ i.2) :
    Fixed A s Prod.fst (fun i => i.2\H) ((a+a)-(b+b) - disp ∅ H) := by
  simpa only [sdiff_empty] using ((higher_fixed A b a).mono sub).strip
    (X:=∅) (fun _ _ => empty_subset _) fixed
lemma card_Q_strip (sub : s ⊆ higher A b a) (H : Finset (ZMod M))
    (fixed : ∀ i ∈ s, H ⊆ i.2) (i : Inventory M) (hi : i ∈ s) :
    i.1.card = (i.2\H).card + H.card :=
  (mem_higher.mp (sub hi)).1.balanced.trans (card_sdiff_add_card_eq_card (fixed i hi)).symm
abbrev GainCountBound {M : ℕ} (A : Finset (ZMod M)) : Prop :=
  ∀ {t : Finset (Finset (ZMod M) × Finset (ZMod M))} {z : ZMod M},
    (∀ i ∈ t, i.1 ⊆ A ∧ i.2 ⊆ A ∧ Disjoint i.1 i.2 ∧ i.1.val.sum - i.2.val.sum = z ∧ i.1.card = i.2.card + 1) →
    (t.filter (fun i => i.2.card = 1)).card ≤ 2
abbrev GainOneBound {M : ℕ} (A : Finset (ZMod M)) : Prop :=
  ∀ {t : Finset (Finset (ZMod M) × Finset (ZMod M))} {z : ZMod M},
    (∀ i ∈ t, i.1 ⊆ A ∧ i.2 ⊆ A ∧ Disjoint i.1 i.2 ∧ i.1.val.sum - i.2.val.sum = z ∧ i.1.card = i.2.card + 1 ∧ 1 ≤ i.2.card) →
    (∑ i ∈ t, (1 : ℚ) / 2 ^ (i.1.card + i.2.card)) ≤ 9 / 32
lemma rank_two_after_strip [NeZero M] (board : Board A) (hgain : GainCountBound A) (sub : s ⊆ higher A b a)
    (H : Finset (ZMod M)) (size : H.card = 1) (fixed : ∀ i ∈ s, H ⊆ i.2) :
    (s.filter (fun i => i.1.card = 2)).card ≤ 2 := by
  have gain : ∀ i ∈ s, i.1.card = (i.2\H).card + 1 := fun i hi =>
    by rw [card_Q_strip sub H fixed i hi,size]
  have hf := strip_Q_fixed s sub H fixed
  let f : Inventory M → Inventory M := fun i => (i.1, i.2 \ H)
  have hinj : Set.InjOn f s := fun i hi j hj e =>
    hf.inj i hi j hj (Prod.ext_iff.mp e).1 (Prod.ext_iff.mp e).2
  have h := hgain (t := s.image f) (z := (a + a) - (b + b) - disp ∅ H) (fun j hj => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact ⟨hf.pos i hi, hf.neg i hi, hf.disj i hi, hf.shift i hi, gain i hi⟩)
  have sub2 : (s.filter (fun i => i.1.card = 2)).image f ⊆ (s.image f).filter (fun i => i.2.card = 1) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    obtain ⟨hi, e⟩ := mem_filter.mp hi
    have := gain i hi
    exact mem_filter.mpr ⟨mem_image_of_mem f hi, by dsimp [f]; omega⟩
  have hcard : (s.filter (fun i => i.1.card = 2)).card = ((s.filter (fun i => i.1.card = 2)).image f).card :=
    (card_image_of_injOn (hinj.mono (filter_subset _ _))).symm
  rw [hcard]
  exact (card_le_card sub2).trans h
end
end FormalExchange
end
section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
variable [NeZero M] {s : Finset (Inventory M)}
variable {j : ℤ}
lemma common_Q_bound (board : Board A) (hgain1 : GainOneBound A) (sub : s ⊆ higher A b a) (H : Finset (ZMod M))
    (size : H.card = j.toNat) (pos : 1 ≤ j) (fixed : ∀ i ∈ s, H ⊆ i.2) :
    rMass s ≤ helperLimit j := by
  have K := strip_Q_fixed s sub H fixed
  have len := card_Q_strip sub H fixed
  rw [rMass_cast sub, mass_strip_negative (P:=Prod.fst) (Q:=Prod.snd) H fixed,size]
  have zero : (0:ℚ) ≤ 1 / 2^j.toNat := by positivity
  by_cases e : j = 1
  · have gain : ∀ i ∈ s, i.1.card = (i.2\H).card + 1 := fun i hi => by
      rw [len i hi,size,e]; rfl
    have low : ∀ i ∈ s, 1 ≤ (i.2\H).card := by
      intro i hi
      have := gain i hi
      have := (mem_higher.mp (sub hi)).2
      omega
    let f : Inventory M → Inventory M := fun i => (i.1, i.2 \ H)
    have hinj : Set.InjOn f s := fun i hi j hj eq =>
      K.inj i hi j hj (Prod.ext_iff.mp eq).1 (Prod.ext_iff.mp eq).2
    have hsum : (∑ i ∈ s, mass i.1.card (i.2 \ H).card) = ∑ k ∈ s.image f, (1 : ℚ) / 2 ^ (k.1.card + k.2.card) := by
      rw [sum_image hinj]; rfl
    have hmass : ∑ i ∈ s, mass i.1.card (i.2 \ H).card ≤ 9 / 32 := by
      rw [hsum]
      exact hgain1 (t := s.image f) (z := (a + a) - (b + b) - disp ∅ H) (fun k hk => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
        exact ⟨K.pos i hi, K.neg i hi, K.disj i hi, K.shift i hi, gain i hi, low i hi⟩)
    have h := mul_le_mul_of_nonneg_left hmass zero
    have w := (Rat.cast_le (K:=ℝ)).mpr h
    apply w.trans
    norm_num [helperLimit,e]
  · have g := higher_cross board.valid b a
    have cross := strip_negative (fun _ hi => (mem_higher.mp (sub hi)).1.disj) (g.mono sub) H fixed
    have bound := mass_bound K.disj cross (by norm_num : (0:ℚ) ≤ 1/4) (fun i hi =>
      ratio_imbalance (by have := len i hi; omega))
    have w := (Rat.cast_le (K:=ℝ)).mpr (mul_le_mul_of_nonneg_left bound zero)
    apply w.trans
    rw [helperLimit,if_neg e,pow_add]
    push_cast
    exact le_of_eq (by ring)
lemma common_Q_separation (board : Board A) (sub : s ⊆ higher A b a) (H : Finset (ZMod M))
    (size : H.card = j.toNat) (fixed : ∀ i ∈ s, H ⊆ i.2) :
    (∑ i ∈ s, ((4:ℝ)^i.1.card / (Nat.choose (2*i.1.card-j.toNat) i.1.card : ℝ)) /
      4^i.1.card) ≤ 1 := by
  have K := strip_Q_fixed s sub H fixed
  have cross := strip_negative (fun _ hi => (mem_higher.mp (sub hi)).1.disj)
    ((higher_cross board.valid b a).mono sub) H fixed
  apply le_trans (le_of_eq _) (crossing_cost K.disj cross)
  refine sum_congr rfl fun i hi => ?_
  have h := card_Q_strip sub H fixed i hi
  have e : 2*i.1.card-j.toNat = i.1.card + (i.2\H).card := by omega
  rw [div_right_comm,div_self (by positivity),e]
def endpointRows (A : Finset (ZMod M)) (b a : ZMod M) :=
  (higher A b a).filter (fun i => a ∈ i.2)
def interiorRows (A : Finset (ZMod M)) (b a : ZMod M) :=
  (higher A b a).filter (fun i => a ∉ i.2)
def properRows (A : Finset (ZMod M)) (b a : ZMod M) :=
  (higher A b a).filter (fun i => rowType b a i.1 i.2 = 0)
def shortRows (A : Finset (ZMod M)) (b a : ZMod M) (j : ℤ) :=
  (higher A b a).filter (fun i => rowType b a i.1 i.2 = 2 ∨ i.1.card < j.toNat)
omit [NeZero M] in
lemma interior_helpers (hv : Research.Modulus.Valid A) (b a : ZMod M)
    (i : Inventory M) (hi : i ∈ interiorRows A b a) : helpers A b a ⊆ i.2 :=
  full_forces hv (mem_higher.mp (mem_filter.mp hi).1).1 (mem_filter.mp hi).2
omit [NeZero M] in
lemma proper_interior (A : Finset (ZMod M)) (b a : ZMod M) :
    properRows A b a ⊆ interiorRows A b a := by
  intro i hi
  obtain ⟨hi,t⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,fun k => by simp [rowType,k] at t⟩
omit [NeZero M] in
lemma short_endpoint (hv : Research.Modulus.Valid A) (h : (helpers A b a).card = j.toNat) :
    shortRows A b a j ⊆ endpointRows A b a := by
  intro i hi
  obtain ⟨hi,g⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,?_⟩
  by_contra miss
  rcases g with t|k
  · simp [rowType,miss] at t
    split_ifs at t; omega
  · have u := (mem_higher.mp hi).1
    have d := card_le_card (full_forces hv u miss)
    rw [h,← u.balanced] at d
    omega
lemma endpoint_bound (board : Board A) (hgain1 : GainOneBound A) (b a : ZMod M) : rMass (endpointRows A b a) ≤ 9/64 := by
  apply le_trans _ (le_of_eq (show helperLimit 1 = 9/64 by norm_num [helperLimit]))
  exact common_Q_bound board hgain1 (filter_subset _ (higher A b a)) {a} (card_singleton a) le_rfl
    (fun _ hi => singleton_subset_iff.mpr (mem_filter.mp hi).2)
lemma interior_bound (board : Board A) (hgain1 : GainOneBound A) (h : (helpers A b a).card = j.toNat) (pos : 1 ≤ j) :
    rMass (interiorRows A b a) ≤ helperLimit j :=
  common_Q_bound board hgain1 (filter_subset ..) (helpers A b a) h pos (interior_helpers board.valid b a)
lemma twos_oriented (board : Board A) (hgain : GainCountBound A) (h : (helpers A b a).card = j.toNat) (big : 3 ≤ j) :
    (rankRows A b a 2).card ≤ 2 := by
  have t := rank_two_after_strip board hgain
    (show endpointRows A b a ⊆ higher A b a from filter_subset ..) {a}
    (card_singleton a) (fun _ hi => singleton_subset_iff.mpr (mem_filter.mp hi).2)
  apply (card_le_card _).trans t
  intro i hi
  obtain ⟨hi,e⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨short_endpoint board.valid h (mem_filter.mpr ⟨hi,.inr (by omega)⟩),e⟩
def sepProper (j : ℤ) (t r : ℕ) : ℝ :=
  if t = 0 then (4:ℝ)^r / (Nat.choose (2*r-j.toNat) r : ℝ) else 0
def shortWeight (j : ℤ) (t r : ℕ) : ℝ := if t = 2 ∨ r < j.toNat then 1 else 0
lemma pointwise_proper (board : Board A) (hgain1 : GainOneBound A) (h : (helpers A b a).card = j.toNat)
    (pos : 1 ≤ j) :
    properHigh A b a ≤ helperLimit j ∧ rowWeight A (sepProper j) b a ≤ 1 := by
  have sub := proper_interior A b a
  constructor
  · rw [properHigh, rowWeight_ones A b a (fun t _ => t = 0)]
    exact (rMass_mono sub).trans (interior_bound board hgain1 h pos)
  · unfold sepProper
    rw [rowWeight_filter A b a (fun t _ => t = 0)
      (fun _ r => (4:ℝ)^r / (Nat.choose (2*r-j.toNat) r : ℝ))]
    exact common_Q_separation board
      (show properRows A b a ⊆ higher A b a from filter_subset ..) (helpers A b a) h
      (fun i hi => interior_helpers board.valid b a i (sub hi))
lemma pointwise_joint (board : Board A) (hgain1 : GainOneBound A) (h : (helpers A b a).card = j.toNat)
    (pos : 1 ≤ j) :
    rowWeight A (shortWeight j) b a ≤ 9/64 ∧ totalHigh A b a ≤ 9/64 + helperLimit j := by
  have g := endpoint_bound board hgain1 b a
  constructor
  · rw [show shortWeight j = (fun t r => if t = 2 ∨ r < j.toNat then 1 else 0) by rfl,
      rowWeight_ones A b a (fun t r => t = 2 ∨ r < j.toNat)]
    exact (rMass_mono (short_endpoint board.valid h)).trans g
  · rw [totalHigh_mass,rMass, ← sum_filter_add_sum_filter_not
      (higher A b a) (fun i => a ∈ i.2)]
    exact add_le_add g (interior_bound board hgain1 h pos)
end
end FormalExchange
end
section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
variable [NeZero M] {j m : ℤ}
lemma proper_and_separation (board : Board A) (hgain1 : GainOneBound A) (tag : helpTag A b a = j) (pos : 1 ≤ j) :
    properHigh A b a ≤ helperLimit j ∧ rowWeight A (sepProper j) b a ≤ 1 := by
  rcases tag_positive tag pos with ⟨h,_⟩|⟨h,_⟩
  · exact pointwise_proper board hgain1 h pos
  · rw [properHigh_swap,rowWeight_swap]
    exact pointwise_proper board hgain1 h pos
lemma joint_and_endpoints (board : Board A) (hgain1 : GainOneBound A) (tag : helpTag A b a = j) (pos : 1 ≤ j) :
    rowWeight A (shortWeight j) b a ≤ 9/64 ∧ totalHigh A b a ≤ 9/64 + helperLimit j := by
  rcases tag_positive tag pos with ⟨h,_⟩|⟨h,_⟩
  · exact pointwise_joint board hgain1 h pos
  · rw [rowWeight_swap,totalHigh_swap]
    exact pointwise_joint board hgain1 h pos
lemma twos_large (board : Board A) (hgain : GainCountBound A) (tag : helpTag A b a = j) (big : 3 ≤ j) :
    (rankRows A b a 2).card ≤ 2 := by
  rcases tag_positive tag (by omega) with ⟨h,_⟩|⟨h,_⟩
  · exact twos_oriented board hgain h big
  · rw [rankRows_swap]
    exact twos_oriented board hgain h big
theorem proper_limit (board : Board A) (hgain1 : GainOneBound A) (m j : ℤ) (pos : 1 ≤ j) :
    properPart A.card (profile A) m j ≤ helperLimit j * frac (profile A) m j := by
  rw [proper_identity board,← avg_const]
  exact avg_le fun _ _ _ _ e => (proper_and_separation board hgain1 (congrArg Prod.snd e) pos).1
theorem proper_sep (board : Board A) (hgain1 : GainOneBound A) (m j : ℤ) (pos : 1 ≤ j) :
    weightedMass A.card (profile A) m j (sepProper j) ≤ frac (profile A) m j := by
  rw [weighted_identity board,← one_mul (frac _ _ _), ← avg_const]
  exact avg_le fun _ _ _ _ e => (proper_and_separation board hgain1 (congrArg Prod.snd e) pos).2
theorem endpoints (board : Board A) (hgain1 : GainOneBound A) (m j : ℤ) (pos : 1 ≤ j) :
    weightedMass A.card (profile A) m j (shortWeight j) ≤ 9/64 * frac (profile A) m j := by
  rw [weighted_identity board, ← avg_const]
  exact avg_le fun _ _ _ _ e => (joint_and_endpoints board hgain1 (congrArg Prod.snd e) pos).1
theorem joint (board : Board A) (hgain1 : GainOneBound A) (m j : ℤ) (pos : 1 ≤ j) :
    higherMass A.card (profile A) m j ≤ (9/64 + helperLimit j) * frac (profile A) m j := by
  rw [mass_identity board, ← avg_const]
  exact avg_le fun _ _ _ _ e => (joint_and_endpoints board hgain1 (congrArg Prod.snd e) pos).2
end
end FormalExchange
end
section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
abbrev Side (M : ℕ) := Inventory M → Finset (ZMod M)
def atRank (s : Finset (Inventory M)) (P : Side M) (k : ℕ) :=
  s.filter (fun i => (P i).card = k)
structure Sharp (A : Finset (ZMod M)) : Prop where
  twos : ∀ {s : Finset (Inventory M)} {P Q : Side M} {z : ZMod M},
    Fixed A s P Q z → (∀ i ∈ s, (P i).card = (Q i).card) → (atRank s P 2).card ≤ 3
  bound : ∀ {s : Finset (Inventory M)} {P Q : Side M} {z : ZMod M},
    Fixed A s P Q z → (∀ i ∈ s, (P i).card = (Q i).card) →
    (∀ i ∈ s, 2 ≤ (P i).card) → ∀ e : ℚ, e = 0 ∨ e = 3/512 →
    (∑ i ∈ s, mass (P i).card (Q i).card) ≤
      67/256 + e - e * (atRank s P 2).card
variable {s : Finset (Inventory M)} {U V : Side M} {z : ZMod M}
lemma atRank_mono (s : Finset (Inventory M)) (U : Side M) (k : ℕ) : atRank s U k ⊆ s :=
  filter_subset ..
lemma atRank_one (board : Board A) (h : Fixed A s U V z)
    (bal : ∀ i ∈ s, (U i).card = (V i).card) : (atRank s U 1).card ≤ 1 := by
  refine (h.mono (atRank_mono s U 1)).singleton_bound board (fun _ hi => (mem_filter.mp hi).2) ?_
  intro i hi
  obtain ⟨hi,k⟩ := mem_filter.mp hi
  exact (bal i hi).symm.trans k
lemma atRank_next (board : Board A) (h : Fixed A s U V z)
    (bal : ∀ i ∈ s, (U i).card = (V i).card) (one : (atRank s U 1).Nonempty) :
    (atRank s U 2).card ≤ 1 := by
  obtain ⟨i,hi⟩ := one
  obtain ⟨hi,rank⟩ := mem_filter.mp hi
  obtain ⟨x,hx⟩ := card_eq_one.mp rank
  obtain ⟨y,hy⟩ := card_eq_one.mp ((bal i hi).symm.trans rank)
  have hc := h.crossing_of_balanced board.valid bal
  have neq (j : Inventory M) (hj : j ∈ atRank s U 2) : j ≠ i := by
    intro e
    have := (mem_filter.mp hj).2
    subst j; omega
  have hp (j : Inventory M) (hj : j ∈ atRank s U 2) : ({y} : Finset _) ⊆ U j := by
    obtain ⟨u,hu,hu'⟩ := hc j (mem_filter.mp hj).1 i hi (neq j hj)
    rw [hy] at hu'
    exact singleton_subset_iff.mpr (mem_singleton.mp hu' ▸ hu)
  have hq (j : Inventory M) (hj : j ∈ atRank s U 2) : ({x} : Finset _) ⊆ V j := by
    obtain ⟨u,hu,hu'⟩ := hc i hi j (mem_filter.mp hj).1 (neq j hj).symm
    rw [hx] at hu
    exact singleton_subset_iff.mpr (mem_singleton.mp hu ▸ hu')
  apply ((h.mono (atRank_mono s U 2)).strip hp hq).singleton_bound board
  · intro j hj
    rw [card_sdiff_of_subset (hp j hj),(mem_filter.mp hj).2,card_singleton]
  · intro j hj
    rw [card_sdiff_of_subset (hq j hj),← bal j (mem_filter.mp hj).1,(mem_filter.mp hj).2,
      card_singleton]
lemma atRank_pinned [NeZero M] (board : Board A) (hgain : GainCountBound A) (h : Fixed A s U V z)
    (bal : ∀ i ∈ s, (U i).card = (V i).card) (pin : ∀ i ∈ s, a ∈ V i) :
    (atRank s U 2).card + 2*(atRank s U 1).card ≤ 2 := by
  have one := atRank_one board h bal
  by_cases some : (atRank s U 1).Nonempty
  · have empty : atRank s U 2 = ∅ := by
      obtain ⟨i,hi⟩ := some
      obtain ⟨hi,e⟩ := mem_filter.mp hi
      have vi : V i = {a} := eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (pin i hi))
        (by rw [card_singleton,← bal i hi,e]) |>.symm
      refine eq_empty_of_forall_notMem fun j hj => ?_
      obtain ⟨hj,k⟩ := mem_filter.mp hj
      have ne : j ≠ i := by rintro rfl; omega
      obtain ⟨x,hx,hx'⟩ := h.crossing_of_balanced board.valid bal j hj i hi ne
      rw [vi] at hx'
      exact disjoint_left.mp (h.disj j hj) (mem_singleton.mp hx' ▸ hx) (pin j hj)
    rw [empty,card_empty]
    omega
  · rw [not_nonempty_iff_eq_empty.mp some,card_empty,mul_zero,add_zero]
    have strip : ∀ i ∈ s, ({a} : Finset _) ⊆ V i := fun i hi => singleton_subset_iff.mpr (pin i hi)
    have g := h.strip (X:=∅) (fun _ _ => empty_subset _) strip
    have gain : ∀ i ∈ s, (U i \ ∅).card = (V i \ {a}).card + 1 := by
      intro i hi
      rw [sdiff_empty,bal i hi]
      simpa using (card_sdiff_add_card_eq_card (strip i hi)).symm
    let f : Inventory M → Inventory M := fun i => (U i \ ∅, V i \ {a})
    have hinj : Set.InjOn f s := fun i hi j hj eq =>
      g.inj i hi j hj (Prod.ext_iff.mp eq).1 (Prod.ext_iff.mp eq).2
    have hg := hgain (t := s.image f) (z := z - disp ∅ {a}) (fun k hk => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      exact ⟨g.pos i hi, g.neg i hi, g.disj i hi, g.shift i hi, gain i hi⟩)
    have hsub : (atRank s U 2).image f ⊆ (s.image f).filter (fun k => k.2.card = 1) := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      obtain ⟨hi, e⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_image_of_mem f hi, by simp [f, card_sdiff_of_subset (strip i hi), ← bal i hi, e]⟩
    have hcard : (atRank s U 2).card = ((atRank s U 2).image f).card := (card_image_of_injOn (hinj.mono (filter_subset _ _))).symm
    rw [hcard]
    exact (card_le_card hsub).trans hg
lemma atRank_swap (bal : ∀ i ∈ s, (U i).card = (V i).card) (k : ℕ) :
    atRank s U k = atRank s V k :=
  filter_congr fun i hi => by rw [bal i hi]
lemma count_pair_bound (board : Board A) (sharp : Sharp A) (h : Fixed A s U V z)
    (bal : ∀ i ∈ s, (U i).card = (V i).card) :
    (atRank s U 2).card + 2*(atRank s U 1).card ≤ 3 := by
  have one := atRank_one board h bal
  by_cases some : (atRank s U 1).Nonempty
  · have := atRank_next board h bal some
    omega
  · rw [not_nonempty_iff_eq_empty.mp some,card_empty,mul_zero,add_zero]
    exact sharp.twos h bal
private lemma balanced_strict_of_sharp (sharp : Sharp A) (board : Board A)
    {s : Finset (Inventory M)} {U V : Inventory M → Finset (ZMod M)} {z : ZMod M}
    (h : Fixed A s U V z) (bal : ∀ i ∈ s, (U i).card = (V i).card) (hz : z ≠ 0) :
    ∑ i ∈ s, mass (U i).card (V i).card < 1/3 := by
  induction s using Finset.strongInductionOn generalizing U V z with
  | _ s ih =>
    by_cases big : ∀ i ∈ s, 2 ≤ (U i).card
    · have hb := sharp.bound h bal big 0 (.inl rfl)
      linarith
    push Not at big
    obtain ⟨i, hi, lt⟩ := big
    have one : (U i).card = 1 := by
      by_contra no
      have zero : (U i).card = 0 := by omega
      have qzero := (bal i hi).symm.trans zero
      apply hz
      rw [← h.shift i hi, card_eq_zero.mp zero, card_eq_zero.mp qzero]
      simp [disp]
    have two := (bal i hi).symm.trans one
    obtain ⟨x, hx⟩ := card_eq_one.mp one
    obtain ⟨y, hy⟩ := card_eq_one.mp two
    have neq : x ≠ y := by simpa [hx, hy] using h.disj i hi
    have pos := h.pos i hi (show x ∈ U i by simp [hx])
    have neg := h.neg i hi (show y ∈ V i by simp [hy])
    have newz : z - disp {y} {x} ≠ 0 := by
      intro e
      rw [← h.shift i hi, hx, hy] at e
      simp only [disp] at e
      have d : x - y = y - x := by simpa using sub_eq_zero.mp e
      exact neq (board.double _ pos _ neg (sub_eq_sub_iff_add_eq_add.mp d))
    have cross := h.crossing_of_balanced board.valid bal
    have sub := erase_subset i s
    have lp (j : Inventory M) (hj : j ∈ s.erase i) : ({y} : Finset _) ⊆ U j := by
      obtain ⟨a, ha, hy'⟩ := cross j (sub hj) i hi (mem_erase.mp hj).1
      have : a = y := by simpa [hy] using hy'
      exact singleton_subset_iff.mpr (this ▸ ha)
    have lq (j : Inventory M) (hj : j ∈ s.erase i) : ({x} : Finset _) ⊆ V j := by
      obtain ⟨a, hx', ha⟩ := cross i hi j (sub hj) (mem_erase.mp hj).1.symm
      have : a = x := by simpa [hx] using hx'
      exact singleton_subset_iff.mpr (this ▸ ha)
    have res := ih _ (erase_ssubset hi) ((h.mono sub).strip lp lq) (by
      intro j hj
      rw [card_sdiff_of_subset (lp j hj), card_sdiff_of_subset (lq j hj),
        bal j (sub hj), card_singleton, card_singleton]) newz
    rw [← add_sum_erase s _ hi, one, two, sum_mass_strip lp lq, card_singleton, card_singleton]
    rw [show mass 1 1 = 1/4 by norm_num [mass]]
    linarith
lemma shifted_mass_bound [NeZero M] (board : Board A) (sharp : Sharp A) (h : Fixed A s U V z)
    (bal : ∀ i ∈ s, (U i).card = (V i).card)
    (nonzero : z ≠ 0) (pos : ∀ i ∈ s, 1 ≤ (U i).card) (e : ℚ) (he : e = 0 ∨ e = 3/512) :
    (∑ i ∈ s, mass (U i).card (V i).card) ≤
      67/256 + e - e*(atRank s U 2).card + (1/3-67/256)*(atRank s U 1).card := by
  by_cases some : (atRank s U 1).Nonempty
  · have one : (atRank s U 1).card = 1 :=
      Nat.le_antisymm (atRank_one board h bal) (card_pos.mpr some)
    have two : ((atRank s U 2).card:ℚ) ≤ 1 := by exact_mod_cast atRank_next board h bal some
    have third := balanced_strict_of_sharp sharp board h bal nonzero
    rw [one,Nat.cast_one]
    rcases he with rfl|rfl <;> linarith
  · have big (i : Inventory M) (hi : i ∈ s) : 2 ≤ (U i).card := by
      have h := pos i hi
      by_contra! h'
      exact some ⟨i,mem_filter.mpr ⟨hi,by omega⟩⟩
    rw [not_nonempty_iff_eq_empty.mp some,card_empty,Nat.cast_zero,mul_zero,add_zero]
    exact sharp.bound h bal big e he
end
end FormalExchange
end
section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
def remPos (v : ZMod M) (i : Inventory M) := i.1 \ {v}
def remNeg (u : ZMod M) (i : Inventory M) := i.2 \ {u}
structure Residual (A : Finset (ZMod M)) (b a u v : ZMod M) : Prop where
  fixed : Fixed A (higher A b a) (remPos v) (remNeg u) ((u+u)-(v+v))
  bal : ∀ i ∈ higher A b a, (remPos v i).card = (remNeg u i).card
  len : ∀ i ∈ higher A b a, (remPos v i).card + 1 = i.1.card
  shift : (u+u)-(v+v) ≠ 0
  wt : totalHigh A b a = (1/4:ℝ) *
    ((∑ i ∈ higher A b a, mass (remPos v i).card (remNeg u i).card : ℚ):ℝ)
lemma residual (board : Board A) (m : ProperRow A b a {u} {v}) : Residual A b a u v := by
  obtain ⟨hu,hv,_,_,_,_,uv⟩ := single_data m
  have hp (i : Inventory M) (hi : i ∈ higher A b a) : ({v} : Finset _) ⊆ i.1 :=
    singleton_subset_iff.mpr (singleton_reversed board.valid (proper_full m) hi).2
  have hq (i : Inventory M) (hi : i ∈ higher A b a) : ({u} : Finset _) ⊆ i.2 :=
    singleton_subset_iff.mpr (singleton_reversed board.valid (proper_full m) hi).1
  constructor
  · have e : (a+a)-(b+b)-disp {v} {u} = (u+u)-(v+v) := by
      simp only [disp]
      have g : ({v} : Finset _).val.sum = v := by simp
      have f : ({u} : Finset _).val.sum = u := by simp
      rw [g,f]
      linear_combination - single_eq m
    have hh := (higher_fixed A b a).strip hp hq
    rw [e] at hh
    exact hh
  · intro i hi
    rw [remPos,remNeg,card_sdiff_of_subset (hp i hi),card_sdiff_of_subset (hq i hi),
      (mem_higher.mp hi).1.balanced,card_singleton,card_singleton]
  · intro i hi
    simpa [remPos] using card_sdiff_add_card_eq_card (hp i hi)
  · exact sub_ne_zero.mpr fun e => uv (board.double _ hu _ hv e)
  · rw [totalHigh_mass,rMass_cast (Subset.refl (higher A b a)),
      sum_mass_strip (U:=Prod.fst) (V:=Prod.snd) hp hq, card_singleton,card_singleton,
      Rat.cast_mul]
    rw [show (mass 1 1 : ℝ) = 1/4 by norm_num [mass]]
    rfl
lemma Residual.rows (h : Residual A b a u v) (k : ℕ) :
    atRank (higher A b a) (remPos v) k = rankRows A b a (k+1) := by
  apply filter_congr
  intro i hi
  have := h.len i hi
  omega
lemma Residual.pos (h : Residual A b a u v) (i : Inventory M) (hi : i ∈ higher A b a) :
    1 ≤ (remPos v i).card := by
  have := h.len i hi
  have := (mem_higher.mp hi).2
  omega
lemma common_pin (hv : Research.Modulus.Valid A) (m : ProperRow A b a {u} {v})
    (tag : helpTag A b a = 1) :
    (∀ i ∈ higher A b a, a ∈ remNeg u i) ∨ (∀ i ∈ higher A b a, b ∈ remPos v i) := by
  rcases tag_positive tag le_rfl with ⟨f,_⟩|⟨f,_⟩
  · left
    intro i hi
    have hu := m.pos.out_a
    refine mem_sdiff.mpr ⟨?_, hu⟩
    by_contra miss
    have g := (mem_higher.mp hi).1
    have vp := (singleton_reversed hv (proper_full m) hi).2
    have ne : (helpers A b a).Nonempty := card_pos.mp (by rw [f]; decide)
    obtain ⟨x,hx⟩ := ne
    obtain rfl := mem_singleton.mp (helper_forced hv m hx)
    exact disjoint_left.mp g.disj vp (full_forces hv g miss hx)
  · right
    intro i hi
    refine mem_sdiff.mpr ⟨?_,m.neg.out_b⟩
    by_contra miss
    have g := (mem_higher.mp hi).1
    have uq := (singleton_reversed hv (proper_full m) hi).1
    have ne : (helpers A a b).Nonempty := card_pos.mp (by rw [f]; decide)
    obtain ⟨x,hx⟩ := ne
    obtain rfl := mem_singleton.mp (helper_forced hv m.symm hx)
    exact disjoint_left.mp g.disj (full_forces hv g.symm miss hx) uq
lemma matched_two (board : Board A) (m : matched A b a) : (rankRows A b a 2).card ≤ 1 := by
  obtain ⟨u,v,k⟩ := m
  have h := residual board k
  rw [← h.rows 1]
  exact atRank_one board h.fixed h.bal
lemma matched_counts [NeZero M] (board : Board A) (sharp : Sharp A) (hgain : GainCountBound A) (m : matched A b a) :
    (rankRows A b a 3).card + 2*(rankRows A b a 2).card + helpTag A b a ≤ (3:ℤ) := by
  have bound := tag_matched board.valid m
  obtain ⟨u,v,k⟩ := m
  have h := residual board k
  rw [← h.rows 1, ← h.rows 2]
  by_cases e : helpTag A b a = 1
  · rcases common_pin board.valid k e with pin|pin
    · have := atRank_pinned board hgain h.fixed h.bal pin
      omega
    · have g := atRank_pinned board hgain h.fixed.symm (fun i hi => (h.bal i hi).symm) pin
      rw [atRank_swap h.bal 1, atRank_swap h.bal 2]
      omega
  · have := count_pair_bound board sharp h.fixed h.bal
    omega
lemma matched_weight [NeZero M] (board : Board A) (sharp : Sharp A) (m : matched A b a)
    (e : ℝ) (he : e = 0 ∨ e = 3/512) :
    totalHigh A b a ≤ (67/256+e)/4 - (e/4)*(rankRows A b a 3).card +
      (1/12-67/1024)*(rankRows A b a 2).card := by
  obtain ⟨u,v,k⟩ := m
  have h := residual board k
  have low := shifted_mass_bound board sharp h.fixed h.bal h.shift h.pos
  rw [h.wt,← h.rows 1,← h.rows 2]
  rcases he with rfl|rfl
  · have eq := (Rat.cast_le (K:=ℝ)).mpr (low 0 (.inl rfl))
    push_cast at eq ⊢
    linarith
  · have eq := (Rat.cast_le (K:=ℝ)).mpr (low (3/512) (.inr rfl))
    push_cast at eq ⊢
    linarith
end
end FormalExchange
end
section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
variable [NeZero M] {j : ℤ}
omit [NeZero M] in
lemma high_two (sharp : Sharp A) (b a : ZMod M) : (rankRows A b a 2).card ≤ 3 :=
  sharp.twos (higher_fixed A b a) (fun _ hi => (mem_higher.mp hi).1.balanced)
omit [NeZero M] in
lemma high_weight (sharp : Sharp A) (b a : ZMod M) (e : ℝ) (he : e = 0 ∨ e = 3/512) :
    totalHigh A b a ≤ 67/256+e - e*(rankRows A b a 2).card := by
  have bound := sharp.bound (higher_fixed A b a) (fun _ hi => (mem_higher.mp hi).1.balanced)
    (fun _ hi => (mem_higher.mp hi).2)
  rw [totalHigh_mass,rMass_cast (Subset.refl (higher A b a))]
  change _ ≤ 67/256+e - e*(atRank (higher A b a) Prod.fst 2).card
  rcases he with rfl|rfl
  · have g := (Rat.cast_le (K:=ℝ)).mpr (bound 0 (.inl rfl))
    push_cast at g ⊢
    exact g
  · have g := (Rat.cast_le (K:=ℝ)).mpr (bound (3/512) (.inr rfl))
    push_cast at g ⊢
    exact g
theorem match_two (board : Board A) (j : ℤ) :
    countAt A.card (profile A) 0 j 2 ≤ frac (profile A) 0 j := by
  rw [count_identity board, ← one_mul (frac _ _ _), ← avg_const]
  apply avg_le
  intro b _ a _ h
  have hm : matchType A b a = 0 := congrArg Prod.fst h
  exact_mod_cast matched_two board (matchType_zero.mp hm)
theorem match_three (board : Board A) (sharp : Sharp A) (hgain : GainCountBound A) (j : ℤ) :
    countAt A.card (profile A) 0 j 3 + 2*countAt A.card (profile A) 0 j 2 ≤
      (3-(j:ℝ))*frac (profile A) 0 j := by
  rw [count_identity board, count_identity board, ← avg_mul,← avg_add,← avg_const]
  apply avg_le
  intro b _ a _ h
  have hm : matchType A b a = 0 := congrArg Prod.fst h
  have hj : helpTag A b a = j := congrArg Prod.snd h
  have g := matched_counts board sharp hgain (matchType_zero.mp hm)
  rw [hj] at g
  apply le_sub_iff_add_le.mpr
  exact_mod_cast g
theorem match_mass (board : Board A) (sharp : Sharp A) (j : ℤ)
    (e : ℝ) (he : e = 0 ∨ e = 3/512) :
    higherMass A.card (profile A) 0 j ≤ (67/256+e)/4 * frac (profile A) 0 j -
      e*countAt A.card (profile A) 0 j 3/4 + (1/12-67/1024)*countAt A.card (profile A) 0 j 2 := by
  rw [mass_identity board, count_identity board, count_identity board, ← avg_const,
    mul_div_right_comm, ← avg_mul,← avg_mul,← avg_sub,← avg_add]
  apply avg_le
  intro b _ a _ h
  have hm : matchType A b a = 0 := congrArg Prod.fst h
  exact matched_weight board sharp (matchType_zero.mp hm) e he
theorem missing_two (board : Board A) (sharp : Sharp A) (hgain : GainCountBound A) (j : ℤ) :
    countAt A.card (profile A) (-1) j 2 ≤
      (if 3 ≤ j then 2 else 3) * unmatched (profile A) j := by
  rw [count_identity board,unmatched,← avg_const]
  apply avg_le
  intro b _ a _ h
  have hj : helpTag A b a = j := congrArg Prod.snd h
  split_ifs with k
  · exact_mod_cast twos_large board hgain hj k
  · exact_mod_cast high_two sharp b a
theorem missing_mass (board : Board A) (sharp : Sharp A) (j : ℤ)
    (e : ℝ) (he : e = 0 ∨ e = 3/512) :
    higherMass A.card (profile A) (-1) j ≤ (67/256+e) * unmatched (profile A) j -
      e*countAt A.card (profile A) (-1) j 2 := by
  rw [mass_identity board, count_identity board, unmatched,← avg_const,← avg_mul,← avg_sub]
  exact avg_le fun _ _ _ _ _ => high_weight sharp _ _ e he
end
end FormalExchange
end
section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
variable [NeZero M] {x y : ZMod M}
lemma triple_val (hx : x ≠ 0) (e : 3*x = 0) :
    3*x.val = M ∨ 3*x.val = 2*M := by
  have pos := NeZero.pos M
  have lt := ZMod.val_lt x
  have h0 : x.val ≠ 0 := fun h => hx (x.val_eq_zero.mp h)
  have dvd : M ∣ 3*x.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simpa using e
  obtain ⟨k,hk⟩ := dvd
  have lk : M*k < M*3 := by omega
  have klt := Nat.lt_of_mul_lt_mul_left lk
  interval_cases k <;> omega
lemma triple_pm (hx : x ≠ 0) (hy : y ≠ 0) (e : 3*x = 0) (f : 3*y = 0) :
    x = y ∨ x = -y := by
  have p := triple_val hx e
  have q := triple_val hy f
  have g : x.val = y.val ∨ x.val+y.val = M := by omega
  rcases g with h|h
  · left
    exact ZMod.val_injective M h
  · right
    rw [eq_neg_iff_add_eq_zero]
    have h' := congrArg (fun n : ℕ => (n : ZMod M)) h
    simpa using h'
lemma equal_involutions (hx : x ≠ 0) (hy : y ≠ 0) (e : 2*x = 0) (f : 2*y = 0) :
    x = y := by
  have ex := ((ZMod.neg_eq_self_iff x).mp
    (by rwa [neg_eq_iff_add_eq_zero,← two_mul])).resolve_left hx
  have ey := ((ZMod.neg_eq_self_iff y).mp
    (by rwa [neg_eq_iff_add_eq_zero,← two_mul])).resolve_left hy
  exact ZMod.val_injective M (by omega)
lemma six_pm (hx : 2*x ≠ 0) (hy : 2*y ≠ 0) (gx : 3*x ≠ 0) (gy : 3*y ≠ 0)
    (e : 6*x = 0) (f : 6*y = 0) :
    x = y ∨ x = -y := by
  have h := equal_involutions gx gy (by linear_combination e) (by linear_combination f)
  rcases triple_pm hx hy (by linear_combination e) (by linear_combination f) with k|k
  · left; linear_combination h - k
  · right; linear_combination h + f - k
omit [NeZero M] in
lemma diff_pm (board : Board A) {p q : ZMod M × ZMod M}
    (hp : p ∈ ordered A) (hq : q ∈ ordered A)
    (he : p.1-p.2 = q.1-q.2 ∨ p.1-p.2 = -(q.1-q.2)) :
    p = q ∨ p = q.swap := by
  obtain ⟨hb,ha⟩ := mem_ordered.mp hp
  obtain ⟨ha',ha⟩ := mem_erase.mp ha
  obtain ⟨hc,hd⟩ := mem_ordered.mp hq
  obtain ⟨hd',hd⟩ := mem_erase.mp hd
  rcases he with h|h
  · obtain ⟨e,g⟩ := board.difference hb ha hc hd ha'.symm hd'.symm h
    exact .inl (Prod.ext e g)
  · rw [neg_sub] at h
    obtain ⟨e,g⟩ := board.difference hb ha hd hc ha'.symm hd' h
    exact .inr (Prod.ext e g)
omit [NeZero M] in
lemma card_two_of_swap {X : Finset (ZMod M × ZMod M)}
    (h : ∀ p ∈ X, ∀ q ∈ X, p = q ∨ p = q.swap) : X.card ≤ 2 := by
  by_cases hh : X.Nonempty
  · obtain ⟨q,hq⟩ := hh
    have sub : X ⊆ {q,q.swap} := fun p hp => mem_insert.mpr ((h p hp q hq).imp_right mem_singleton.mpr)
    exact (card_le_card sub).trans ((card_insert_le ..).trans_eq (by simp))
  · simp [not_nonempty_iff_eq_empty.mp hh]
lemma order_three_count (board : Board A) :
    (classPairs A 2 (-2)).card + (classPairs A 2 0).card ≤ 2 := by
  have dis : Disjoint (classPairs A 2 (-2)) (classPairs A 2 0) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have t := (class_tag_eq hp).2
    have u := (class_tag_eq hq).2
    omega
  let X := classPairs A 2 (-2) ∪ classPairs A 2 0
  have data (p : ZMod M × ZMod M) (hp : p ∈ X) :
      p ∈ ordered A ∧ p.1 - p.2 ≠ 0 ∧ 3*(p.1-p.2) = 0 := by
    have hm : p ∈ ordered A ∧ matchType A p.1 p.2 = 2 := by
      rcases mem_union.mp hp with g|g <;> exact ⟨(mem_filter.mp g).1,(class_tag_eq g).1⟩
    obtain ⟨hb,ha⟩ := mem_ordered.mp hm.1
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    exact ⟨hm.1,sub_ne_zero.mpr hne.symm, by linear_combination type_two_eq board.valid hb ha hm.2⟩
  rw [← card_union_of_disjoint dis]
  refine card_two_of_swap fun p hp q hq => ?_
  obtain ⟨pA,pne,e⟩ := data p hp
  obtain ⟨qA,qne,f⟩ := data q hq
  exact diff_pm board pA qA (triple_pm pne qne e f)
theorem order_three (board : Board A) :
    (pairs A.card:ℝ) * (frac (profile A) 2 (-2) + frac (profile A) 2 0) ≤ 1 := by
  change _ * (classP A 2 (-2) + classP A 2 0) ≤ 1
  unfold classP
  rw [← add_div, ← mul_div_assoc]
  by_cases e : pairs A.card = 0
  · simp [e]
  have h : 0 < (pairs A.card:ℝ) := by positivity
  have hk : ((classPairs A 2 (-2)).card:ℝ) + (classPairs A 2 0).card ≤ 2 := by
    exact_mod_cast order_three_count board
  rw [div_le_iff₀ (by positivity)]
  nlinarith
end
end FormalExchange
end
section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
abbrev Pair (M : ℕ) := ZMod M × ZMod M
def eligible (A : Finset (ZMod M)) : Finset (Pair M) :=
  classPairs A 0 1 ∪ classPairs A 1 1
def marked (A : Finset (ZMod M)) : Finset (Pair M) :=
  (classPairs A 0 1).filter (fun p => (rankRows A p.1 p.2 2).Nonempty)
def active (A : Finset (ZMod M)) (p : Pair M) : Prop :=
  (helpers A p.1 p.2).Nonempty
def children (A : Finset (ZMod M)) : Finset (Pair M) := (eligible A).filter (active A)
def contributing (A : Finset (ZMod M)) : Finset (Pair M) := (marked A).filter (active A)
structure Kin (A : Finset (ZMod M)) (p q : Pair M) : Prop where
  left : p ∈ ordered A
  right : q ∈ ordered A
  parent : ProperRow A p.1 q.1 {q.2} {p.2}
variable {p q r : Pair M}
lemma Kin.symm (h : Kin A p q) : Kin A q p := ⟨h.right,h.left,h.parent.symm⟩
lemma Kin.helper (h : Kin A p q) : q.2 ∈ helpers A p.1 p.2 := by
  obtain ⟨hb,ha⟩ := mem_ordered.mp h.left
  obtain ⟨hc,hu⟩ := mem_ordered.mp h.right
  have ne : q.1 ≠ p.1 := by
    intro e
    have g := single_eq h.parent
    rw [e] at g
    exact (single_data h.parent).2.2.2.2.2.2 (add_left_cancel g)
  exact helper_iff.mpr ⟨q.1,mem_erase.mpr ⟨ne,hc⟩,h.parent⟩
lemma Kin.input (h : Kin A p q) : q.1 ∈ A.erase p.1 := by
  have g := single_eq h.parent
  refine mem_erase.mpr ⟨?_,(mem_ordered.mp h.right).1⟩
  intro e
  rw [e] at g
  exact (single_data h.parent).2.2.2.2.2.2 (add_left_cancel g)
lemma eligible_iff :
    p ∈ eligible A ↔ p ∈ ordered A ∧ (matchType A p.1 p.2 = 0 ∨ matchType A p.1 p.2 = 1) ∧
      helpTag A p.1 p.2 = 1 := by
  simp only [eligible,mem_union,classPairs,mem_filter,classTag,Prod.mk.injEq]
  tauto
lemma contributing_iff :
    p ∈ contributing A ↔ p ∈ ordered A ∧ matched A p.1 p.2 ∧
      helpTag A p.1 p.2 = 1 ∧ (rankRows A p.1 p.2 2).Nonempty ∧ active A p := by
  simp only [contributing,marked,classPairs,mem_filter,classTag,Prod.mk.injEq,matchType_zero,and_assoc]
lemma contributing_sub : contributing A ⊆ children A := by
  intro p hp
  obtain ⟨hp,m,j,_,g⟩ := contributing_iff.mp hp
  exact mem_filter.mpr ⟨eligible_iff.mpr ⟨hp,.inl (matchType_zero.mpr m),j⟩,g⟩
lemma child_helpers (hp : p ∈ children A) : (helpers A p.1 p.2).card = 1 := by
  obtain ⟨h,a⟩ := mem_filter.mp hp
  have k := (eligible_iff.mp h).2.2
  rcases tag_positive k le_rfl with ⟨e,_⟩|⟨_,e⟩
  · exact e
  · exact (Finset.Nonempty.ne_empty a e).elim
lemma Kin.unique (board : Board A) (hp : p ∈ children A) (h : Kin A p q) (g : Kin A p r) : q = r := by
  have e : q.2 = r.2 := card_le_one.mp (child_helpers hp).le _ h.helper _ g.helper
  have hp' := h.parent
  rw [e] at hp'
  exact Prod.ext (helper_unique board (mem_ordered.mp h.right).1 (mem_ordered.mp g.right).1
    hp' g.parent) e
lemma Kin.get_match (h : Kin A p q) (hv : Research.Modulus.Valid A) (m : matched A p.1 p.2) :
    ∃ v, ProperRow A p.1 p.2 {v} {q.2} := by
  obtain ⟨v,u,g⟩ := m
  have e := mem_singleton.mp (helper_forced hv g h.helper)
  exact ⟨v,e.symm ▸ g⟩
lemma Kin.other_match (h : Kin A p q) (k : ProperRow A p.1 p.2 {v} {q.2}) :
    FullRow A q.1 q.2 {v} {p.2} := by
  obtain ⟨hv,_,_,_,_,_,_⟩ := single_data k
  obtain ⟨_,ha,_,_,_,_,_⟩ := single_data h.parent
  have ne : v ≠ p.2 := (single_data k).2.2.2.1
  refine ⟨singleton_subset_iff.mpr hv,singleton_subset_iff.mpr ha,by simp [ne],
    dblStamp_iff.mpr ⟨by simp,?_⟩⟩
  simp only [singleton_val,Multiset.sum_singleton]
  linear_combination single_eq k - single_eq h.parent
lemma Kin.sibling (board : Board A) (six : SixBound A)
    (h : Kin A p q) (m : matched A p.1 p.2) : q ∈ children A := by
  obtain ⟨hc,hu⟩ := mem_ordered.mp h.right
  obtain ⟨v,k⟩ := h.get_match board.valid m
  have g := h.other_match k
  have ua : q.2 ≠ p.2 := (single_data h.parent).2.2.2.2.2.2
  have t := single_type_match board hc (mem_erase.mp hu).2 g (card_singleton v)
  have mt : matchType A q.1 q.2 = 0 ∨ matchType A q.1 q.2 = 1 := by
    rw [t]
    simp [rowType,ua]
    tauto
  have nonneg : 0 ≤ helpTag A q.1 q.2 := by
    rcases mt with e|e
    · exact (tag_matched board.valid (matchType_zero.mp e)).1
    · exact (tag_type_one board six hc hu e).1
  have he : helpers A q.1 q.2 ⊆ {p.2} := full_forces board.valid g (by simp [ua])
  have he' : helpers A q.1 q.2 = {p.2} :=
    Subset.antisymm he (singleton_subset_iff.mpr h.symm.helper)
  have activeq : active A q := ⟨_,h.symm.helper⟩
  have ej : helpTag A q.1 q.2 = 1 := by
    have no : helpers A q.2 q.1 = ∅ := by
      by_contra! hne
      simp [helpTag,hne,show (helpers A q.1 q.2).Nonempty from activeq] at nonneg
    simp [helpTag,helpCount,no,he']
  exact mem_filter.mpr ⟨eligible_iff.mpr ⟨h.right,mt,ej⟩,activeq⟩
lemma has_sibling (board : Board A) (six : SixBound A) (hp : p ∈ contributing A) :
    ∃ q ∈ children A, Kin A p q := by
  obtain ⟨hp,m,_,_,u,hu⟩ := contributing_iff.mp hp
  obtain ⟨c,hc,g⟩ := helper_iff.mp hu
  obtain ⟨huA,_,_,ne,_,_,_⟩ := single_data g
  have h : Kin A p (c,u) := ⟨hp,mem_ordered.mpr ⟨(mem_erase.mp hc).2,
    mem_erase.mpr ⟨ne,huA⟩⟩,g⟩
  exact ⟨(c,u),h.sibling board six m,h⟩
end
end FormalExchange
end
section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
variable {p q : Pair M} {x y : ZMod M}
lemma Kin.other_proper (board : Board A) (h : Kin A p q) (m : matched A q.1 q.2)
    (k : ProperRow A p.1 p.2 {v} {q.2}) : ProperRow A q.1 q.2 {v} {p.2} := by
  obtain ⟨x,g⟩ := h.symm.get_match board.valid m
  have hh := h.other_match k
  have e := board.singleton_unique hh.pos hh.neg g.pos.sub g.neg.sub hh.disj g.disj
    (card_singleton _) (card_singleton _) (card_singleton _) (card_singleton _) (by
      have h' := (full_fixed A q.1 q.2).shift ({v},{p.2}) (mem_full.mpr hh)
      have g' := (full_fixed A q.1 q.2).shift ({x},{p.2}) (mem_full.mpr (proper_full g))
      exact h'.trans g'.symm)
  obtain rfl := singleton_inj.mp e.1
  exact g
lemma extra_letter (hv : Research.Modulus.Valid A) (m : ProperRow A b a {v} {u})
    (helper : u ∈ helpers A b a) (hit : (rankRows A b a 2).Nonempty) :
    ∃ x ∈ A, x ≠ u ∧ x ≠ v ∧ x ≠ a ∧ u+u+x = v+v+a := by
  obtain ⟨i,hi⟩ := hit
  obtain ⟨hi,hsize⟩ := mem_filter.mp hi
  have g := (mem_higher.mp hi).1
  obtain ⟨vq,up⟩ := singleton_reversed hv (proper_full m) hi
  have aq : a ∈ i.2 := by
    by_contra miss
    exact disjoint_left.mp g.disj up (full_forces hv g miss helper)
  have va := (single_data m).2.2.2.1
  have Q : i.2 = {v,a} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset vq (singleton_subset_iff.mpr aq))
    rw [← g.balanced,hsize]
    simp [va]
  have hes : (i.1.erase u).card = 1 := by rw [card_erase_of_mem up,hsize]
  obtain ⟨x,hx⟩ := card_eq_one.mp hes
  have hx' : x ∈ i.1.erase u := by rw [hx]; simp
  obtain ⟨xu,xp⟩ := mem_erase.mp hx'
  have xv : x ≠ v := fun e => disjoint_left.mp g.disj xp (e.symm ▸ vq)
  have xa : x ≠ a := fun e => disjoint_left.mp g.disj xp (e.symm ▸ aq)
  have P : i.1 = {u,x} := by rw [← hx,insert_erase up]
  refine ⟨x,g.pos xp,xu,xv,xa,?_⟩
  have eq := g.eq
  rw [P,Q,val_sum_id,val_sum_id, sum_pair (Ne.symm xu),sum_pair va] at eq
  linear_combination eq - single_eq m
lemma extras_equal (hv : Research.Modulus.Valid A) (ha : a ∈ A) (hu : u ∈ A) (hv' : v ∈ A)
    (ua : u ≠ a) (hx : x ∈ A) (xu : x ≠ u) (xa : x ≠ a) (ex : u+u+x = v+v+a)
    (hy : y ∈ A) (ya : y ≠ a) (yu : y ≠ u) (ey : a+a+y = v+v+u) :
    x = y := by
  by_contra xy
  have emp : Supported A 0 := by intro _ h; simp at h
  refine impossible_twice hv hv' ((((emp.cons ha).cons hu).cons hy).cons hx)
    ?_ ((emp.cons hv').cons hv') ?_ ?_
  · simp [xy,xu,xa,yu,ya,ua]
  · simp
  · simp only [Multiset.sum_cons, Multiset.sum_zero]
    linear_combination ex + ey
lemma parent_two (board : Board A) (h : Kin A p q) :
    2*(p.1-q.1) ≠ 0 := by
  intro z
  exact (mem_erase.mp h.input).1 (board.double _ (mem_ordered.mp h.right).1 _
    (mem_ordered.mp h.left).1 (by linear_combination -z))
lemma parent_three (board : Board A) (h : Kin A p q) :
    3*(p.1-q.1) ≠ 0 := by
  intro z
  have hb := (mem_ordered.mp h.left).1
  have hc := (mem_ordered.mp h.right).1
  have ne := (mem_erase.mp h.input).1
  have g : FullRow A p.1 q.1 {p.1} {q.1} := by
    refine ⟨singleton_subset_iff.mpr hb,singleton_subset_iff.mpr hc,by simp [Ne.symm ne],
      dblStamp_iff.mpr ⟨by simp,?_⟩⟩
    simp only [singleton_val,Multiset.sum_singleton]
    linear_combination z
  have e := single_type_match board hb hc g (card_singleton _)
  have f := matchType_zero.mpr (show matched A p.1 q.1 from ⟨_,_,h.parent⟩)
  simp [rowType,f] at e
theorem sibling_order (board : Board A) (hp : p ∈ contributing A) (hq : q ∈ contributing A)
    (h : Kin A p q) : 6*(p.1-q.1) = 0 := by
  obtain ⟨_,m,_,hit,_⟩ := contributing_iff.mp hp
  obtain ⟨_,m',_,hit',_⟩ := contributing_iff.mp hq
  obtain ⟨v,k⟩ := h.get_match board.valid m
  have k' := h.other_proper board m' k
  obtain ⟨x,hx,xu,_,xa,ex⟩ := extra_letter board.valid k h.helper hit
  obtain ⟨y,hy,ya,_,yu,ey⟩ := extra_letter board.valid k' h.symm.helper hit'
  obtain ⟨hu,ha,_,_,_,_,ua⟩ := single_data h.parent
  obtain rfl := extras_equal board.valid ha hu (single_data k).1 ua hx xu xa ex hy ya yu ey
  linear_combination 3 * single_eq h.parent - ex + ey
lemma Kin.same_parent (board : Board A) {r s : Pair M}
    (h : Kin A p q) (g : Kin A r s) (one : p.1 = r.1) (two : q.1 = s.1) :
    p = r ∧ q = s := by
  have f := h.parent
  rw [one,two] at f
  obtain ⟨x,y⟩ := single_unique board f g.parent
  exact ⟨Prod.ext one y,Prod.ext two x⟩
lemma sibling_once [NeZero M] (board : Board A) {r s : Pair M}
    (hp : p ∈ contributing A) (hq : q ∈ contributing A) (h : Kin A p q)
    (hr : r ∈ contributing A) (hs : s ∈ contributing A) (g : Kin A r s) :
    p = r ∨ p = s := by
  have diff := six_pm (parent_two board h) (parent_two board g) (parent_three board h)
    (parent_three board g) (sibling_order board hp hq h) (sibling_order board hr hs g)
  have pA : (p.1,q.1) ∈ ordered A := mem_ordered.mpr ⟨(mem_ordered.mp h.left).1,h.input⟩
  have rA : (r.1,s.1) ∈ ordered A := mem_ordered.mpr ⟨(mem_ordered.mp g.left).1,g.input⟩
  rcases diff_pm board pA rA diff with e|e
  · have one := congrArg Prod.fst e
    have two := congrArg Prod.snd e
    exact .inl (h.same_parent board g one two).1
  · have one := congrArg Prod.fst e
    have two := congrArg Prod.snd e
    exact .inr (h.same_parent board g.symm one two).1
end
end FormalExchange
end
section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
variable {p q : Pair M} {m j : ℤ}
lemma class_swap (h : p ∈ classPairs A m j) : p.swap ∈ classPairs A m j := by
  obtain ⟨hb,ha,t⟩ := mem_classPairs.mp h
  obtain ⟨e,ha⟩ := mem_erase.mp ha
  exact mem_classPairs.mpr ⟨ha,mem_erase.mpr ⟨e.symm,hb⟩,(classTag_swap.trans t)⟩
lemma active_xor (t : helpTag A p.1 p.2 = j) (pos : 1 ≤ j) :
    active A p.swap ↔ ¬ active A p := by
  rcases tag_positive t pos with ⟨h,no⟩|⟨h,no⟩
  · have g : (helpers A p.1 p.2).Nonempty := card_pos.mp (by omega)
    simp [active,no,g]
  · have g : (helpers A p.2 p.1).Nonempty := card_pos.mp (by omega)
    simp [active,no,g]
lemma orientation_card {R : Finset (Pair M)}
    (closed : ∀ p ∈ R, p.swap ∈ R)
    (exclusive : ∀ p ∈ R, active A p.swap ↔ ¬ active A p) :
    2*(R.filter (active A)).card = R.card := by
  have eq : (R.filter (active A)).card = (R.filter (fun p => ¬ active A p)).card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · intro p hp
      obtain ⟨hp,h⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨closed p hp,fun k => (exclusive p hp).mp k h⟩
    · intro p hp
      obtain ⟨hp,h⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨closed p hp,(exclusive p hp).mpr h⟩
  have h := card_filter_add_card_filter_not (s:=R) (active A)
  omega
lemma class_active_count (A : Finset (ZMod M)) (m j : ℤ) (pos : 1 ≤ j) :
    2*((classPairs A m j).filter (active A)).card = (classPairs A m j).card :=
  orientation_card (fun _ hp => class_swap hp) (fun _ hp => active_xor (class_tag_eq hp).2 pos)
lemma children_count (A : Finset (ZMod M)) :
    2*(children A).card = (classPairs A 0 1).card + (classPairs A 1 1).card := by
  have dis : Disjoint (classPairs A 0 1) (classPairs A 1 1) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have t := (class_tag_eq hp).1
    have u := (class_tag_eq hq).1
    omega
  rw [← card_union_of_disjoint dis]
  refine orientation_card ?_ (fun _ hp => active_xor (eligible_iff.mp hp).2.2 le_rfl)
  intro p hp
  rcases mem_union.mp hp with g | g
  · exact mem_union_left _ (class_swap g)
  · exact mem_union_right _ (class_swap g)
lemma contributing_count (A : Finset (ZMod M)) :
    2*(contributing A).card = (marked A).card := by
  refine orientation_card ?_ (fun _ hp => active_xor (class_tag_eq (mem_filter.mp hp).1).2 le_rfl)
  intro p hp
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨class_swap hp,card_pos.mp ?_⟩
  rw [rankRows_swap]
  exact card_pos.mpr h
def siblingsOf (A : Finset (ZMod M)) :=
  (children A).filter fun q => ∃ p ∈ contributing A, Kin A p q
lemma sibling_count (board : Board A) (six : SixBound A) :
    (contributing A).card = (siblingsOf A).card := by
  choose f hf hg using fun p => fun hp : p ∈ contributing A => has_sibling board six hp
  apply card_bij f
  · intro p hp
    exact mem_filter.mpr ⟨hf p hp,p,hp,hg p hp⟩
  · intro p hp q hq e
    have k := hg q hq
    rw [← e] at k
    exact (hg p hp).symm.unique board (hf p hp) k.symm
  · intro q hq
    obtain ⟨_,p,hp,k⟩ := mem_filter.mp hq
    exact ⟨p,hp,(hg p hp).unique board (contributing_sub hp) k⟩
lemma both_siblings_count [NeZero M] (board : Board A) :
    (contributing A ∩ siblingsOf A).card ≤ 2 := by
  by_cases some : (contributing A ∩ siblingsOf A).Nonempty
  · obtain ⟨r,hr⟩ := some
    obtain ⟨hr,hr'⟩ := mem_inter.mp hr
    obtain ⟨_,s,hs,g⟩ := mem_filter.mp hr'
    have sub : contributing A ∩ siblingsOf A ⊆ {r,s} := by
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_inter.mp hp
      obtain ⟨_,q,hq,h⟩ := mem_filter.mp hp'
      exact mem_insert.mpr ((sibling_once board hp hq h.symm hr hs g.symm).imp_right mem_singleton.mpr)
    exact (card_le_card sub).trans ((card_insert_le ..).trans_eq (by simp))
  · simp [not_nonempty_iff_eq_empty.mp some]
theorem parent_count [NeZero M] (board : Board A) (six : SixBound A) :
    2*(marked A).card ≤ (classPairs A 0 1).card + (classPairs A 1 1).card + 4 := by
  have sub : contributing A ∪ siblingsOf A ⊆ children A :=
    union_subset contributing_sub (filter_subset ..)
  have ss := card_le_card sub
  have e := card_union_add_card_inter (contributing A) (siblingsOf A)
  have first := contributing_count A
  have second := children_count A
  have h := sibling_count board six
  have k := both_siblings_count board
  omega
lemma marked_count [NeZero M] (board : Board A) :
    countAt A.card (profile A) 0 1 2 = (marked A).card / (2*(pairs A.card:ℝ)) := by
  rw [count_identity board,classAvg]
  refine congrArg (fun z => z/(2*(pairs A.card:ℝ))) ?_
  calc
    _ = ∑ p ∈ classPairs A 0 1, if (rankRows A p.1 p.2 2).Nonempty then (1:ℝ) else 0 := by
      refine sum_congr rfl fun p hp => ?_
      have t := matched_two board (matchType_zero.mp (class_tag_eq hp).1)
      split_ifs with h
      · rw [show (rankRows A p.1 p.2 2).card = 1 from Nat.le_antisymm t (card_pos.mpr h)]
        simp
      · simp [not_nonempty_iff_eq_empty.mp h]
    _ = _ := by rw [← sum_filter, marked]; simp
theorem siblings [NeZero M] (board : Board A) (six : SixBound A) :
    2*countAt A.card (profile A) 0 1 2 ≤
      frac (profile A) 0 1 + frac (profile A) 1 1 + 2/(pairs A.card:ℝ) := by
  rw [marked_count board]
  change _ ≤ classP A 0 1 + classP A 1 1 + _
  have g : 2*((marked A).card:ℝ) ≤
      (classPairs A 0 1).card + ((classPairs A 1 1).card:ℝ) + 4 := by
    exact_mod_cast parent_count board six
  unfold classP
  rw [← mul_div_assoc, show (2:ℝ)/(pairs A.card) = 4/(2*(pairs A.card:ℝ)) by ring,
    ← add_div,← add_div]
  exact div_le_div_of_nonneg_right g (by positivity)
end
end FormalExchange
end
section
namespace FormalSteps
open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}
variable {m : ℤ} {j : ℕ}
abbrev degree (A : Finset (ZMod M)) (c b : ZMod M) :=
  (helpers A b (step c b)).card
lemma degree_bound (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b) :
    degree A c b + 1 ≤ (domain A c).card := by
  obtain ⟨hb,ha⟩ := mem_domain.mp hb
  simpa only [degree,center_step] using helper_size board hb (mem_erase.mpr ⟨ab,ha⟩)
lemma degree_followed (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (ha : step c b ∈ domain A c) :
    degree A c b + 2 ≤ (domain A c).card := by
  obtain ⟨hb,ha'⟩ := mem_domain.mp hb
  simpa only [degree,center_step] using
    helper_followed board hb (mem_erase.mpr ⟨ab,ha'⟩) (by rwa [center_step])
lemma degree_not_two (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (big : 2 ≤ degree A c b) : step c (step c b) ≠ b := by
  intro e
  have ha := mem_domain.mpr ⟨(mem_domain.mp hb).2,by rw [e]; exact (mem_domain.mp hb).1⟩
  have t := degree_followed board hb ab ha
  exact no_two board (by omega) hb e
lemma high_tag (board : Board A) (high : 2 ≤ (helpers A b a).card) :
    helpTag A b a = ((helpers A b a).card : ℤ) := by
  have no : helpers A a b = ∅ := by
    by_contra e
    have := (both_helpers board.valid
      (card_pos.mp (by omega : 0 < (helpers A b a).card))
      (nonempty_iff_ne_empty.mpr e)).1
    omega
  simp [helpTag,helpCount,no]
lemma many_active {p : Pair M} (h : p ∈ classPairs A m j) (pos : 1 ≤ j)
    (act : active A p) : (helpers A p.1 p.2).card = j := by
  rcases tag_positive (class_tag_eq h).2 (by omega) with ⟨u,_⟩ | ⟨_,u⟩
  · simpa using u
  · exact (act.ne_empty u).elim
lemma following_match (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (big : 2 ≤ degree A c b) (ha : step c b ∈ domain A c) :
    matchType A b (step c b) = 1 := by
  have out := center_outside board (show 2 ≤ (domain A c).card by
    have := degree_bound board hb ab; omega)
  have no := degree_not_two board hb ab big
  obtain ⟨hbA,haA⟩ := mem_domain.mp hb
  have h : FullRow A b (step c b) {step c (step c b)} {step c b} := by
    refine ⟨singleton_subset_iff.mpr (mem_domain.mp ha).2,singleton_subset_iff.mpr haA,
      by simp [step_ne out haA],dblStamp_iff.mpr ⟨by simp,?_⟩⟩
    simp [step]
    abel
  rw [single_type_match board hbA haA h (card_singleton _)]
  simp [rowType,Ne.symm no]
lemma has_following (board : Board A) (hb : b ∈ domain A c)
    (big : 2 ≤ degree A c b) (exists_match : matchType A b (step c b) ≠ -1) :
    step c b ∈ domain A c := by
  obtain ⟨hb,ha⟩ := mem_domain.mp hb
  have hm : ∃ t : ℕ, matchType A b (step c b) = t := by
    rcases match_cases A b (step c b) with h | h | h | h
    · exact (exists_match h).elim
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨t,mt⟩ := hm
  obtain ⟨⟨P,Q⟩,hp⟩ := full_if_matchType board.valid hb ha mt
  obtain ⟨h,_,r⟩ := mem_fullAt.mp hp
  change FullRow A b (step c b) P Q at h
  have one : P.card = 1 := r
  have one' := h.balanced.symm.trans one
  have qa : step c b ∈ Q := by
    by_contra e
    have bound := card_le_card (full_forces board.valid h e)
    unfold degree at big
    omega
  obtain ⟨x,rfl⟩ := card_eq_one.mp one
  obtain ⟨a,rfl⟩ := card_eq_one.mp one'
  obtain rfl := mem_singleton.mp qa
  have u := type_one_follow h
  rw [center_step] at u
  exact mem_domain.mpr ⟨ha, u.symm ▸ h.pos (mem_singleton_self x)⟩
lemma type_by_start (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (big : 2 ≤ degree A c b) :
    matchType A b (step c b) = if b ∈ starts A c then 1 else -1 := by
  split_ifs with h
  · exact following_match board hb ab big (mem_starts.mp h).2
  · exact Classical.byContradiction fun e => h (mem_starts.mpr ⟨hb,has_following board hb big e⟩)
lemma endpoint_of_end (board : Board A) (ne : step c b ≠ b)
    (h : b ∈ ends A c) (row : FullRow A b (step c b) P Q) : step c b ∈ Q := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  obtain ⟨hz,hb⟩ := mem_starts.mp hz
  obtain ⟨bA,aA⟩ := mem_domain.mp hb
  have bq := row.out_b (unique_of_valid board.valid) bA aA
  by_contra e
  refine impossible_twice board.valid (mem_domain.mp hz).1
    (((Supported.of_sub row.neg).cons bA).cons aA) ?_ (Supported.of_sub row.pos) ?_ ?_
  · simp [Multiset.nodup_cons,ne,e,bq,Q.nodup]
  · simp only [Multiset.card_cons, ← Finset.card_def,row.balanced]
  · have eq := row.eq
    rw [Multiset.sum_cons,Multiset.sum_cons]
    unfold step at *
    linear_combination -eq
lemma no_proper_end (board : Board A) (ne : step c b ≠ b)
    (h : b ∈ ends A c) : properHigh A b (step c b) = 0 := by
  apply sum_eq_zero
  intro i hi
  have q := endpoint_of_end board ne h (mem_higher.mp hi).1
  have k : rowType b (step c b) i.1 i.2 ≠ 0 := by
    unfold rowType; rw [if_pos q]; omega
  simp [k]
end
end FormalSteps
end
section
namespace FormalSteps
open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}
variable {m : ℤ} {j : ℕ}
def around (A : Finset (ZMod M)) (c b : ZMod M) :=
  ((domain A c).erase b).erase (step c b)
lemma mem_around : z ∈ around A c b ↔ z ≠ step c b ∧ z ≠ b ∧ z ∈ domain A c := by
  rw [around,mem_erase,mem_erase]
lemma degree_around (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b) :
    degree A c b = ((around A c b).filter (fun z => step c z ≠ b)).card := by
  obtain ⟨hb,ha⟩ := mem_domain.mp hb
  rw [degree,helper_card board hb (mem_erase.mpr ⟨ab,ha⟩),otherInputs,others,center_step]
  rfl
lemma degree_predecessor (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (no2 : step c (step c b) ≠ b) :
    degree A c b + (if b ∈ ends A c then 1 else 0) = (around A c b).card := by
  rw [degree_around board hb ab]
  split_ifs with pred
  · obtain ⟨z,hz,eq⟩ := mem_image.mp pred
    have zd := (mem_starts.mp hz).1
    have mem : z ∈ around A c b := mem_around.mpr
      ⟨fun h => no2 (h ▸ eq),fun h => ab (h ▸ eq),zd⟩
    have e : (around A c b).filter (fun z => step c z ≠ b) = (around A c b).erase z := by
      ext x
      rw [mem_filter,mem_erase]
      exact ⟨fun h => ⟨fun k => h.2 (k.symm ▸ eq),h.1⟩,fun h => ⟨h.2,fun k =>
        h.1 (step_inj board (domain_sub A c (mem_around.mp h.2).2.2)
          (domain_sub A c zd) (k.trans eq.symm))⟩⟩
    rw [e,card_erase_add_one mem]
  · rw [add_zero,filter_true_of_mem]
    intro x hx ex
    exact pred (mem_image.mpr ⟨x,mem_starts.mpr ⟨(mem_around.mp hx).2.2,ex.symm ▸ hb⟩,ex⟩)
def skipped (A : Finset (ZMod M)) (c b : ZMod M) :=
  1 + (if b ∈ starts A c then 1 else 0) + (if b ∈ ends A c then 1 else 0)
lemma degree_skipped (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (no2 : step c (step c b) ≠ b) :
    degree A c b + skipped A c b = (domain A c).card := by
  have p := degree_predecessor board hb ab no2
  have q := card_erase_add_one hb
  unfold around at p
  unfold skipped
  by_cases h : b ∈ starts A c
  · rw [if_pos h]
    have := card_erase_add_one (mem_erase.mpr ⟨ab,(mem_starts.mp h).2⟩)
    omega
  · rw [if_neg h]
    have ne : step c b ∉ (domain A c).erase b := fun u =>
      h (mem_starts.mpr ⟨hb,(mem_erase.mp u).2⟩)
    rw [erase_eq_of_notMem ne] at p
    omega
def sectionAt (A : Finset (ZMod M)) (c : ZMod M) (m : ℤ) (j : ℕ) :=
  (domain A c).filter fun b => step c b ≠ b ∧ matchType A b (step c b) = m ∧ degree A c b = j
lemma mem_section : b ∈ sectionAt A c m j ↔ b ∈ domain A c ∧ step c b ≠ b ∧
    matchType A b (step c b) = m ∧ degree A c b = j := mem_filter
lemma degree_at (board : Board A) (big : 2 ≤ j) :
    b ∈ sectionAt A c m j ↔ b ∈ domain A c ∧
      (if b ∈ starts A c then (1:ℤ) else -1) = m ∧ j + skipped A c b = (domain A c).card := by
  rw [mem_section]
  constructor
  · rintro ⟨hb,ab,mtype,rfl⟩
    exact ⟨hb,(type_by_start board hb ab big).symm.trans mtype,
      degree_skipped board hb ab (degree_not_two board hb ab big)⟩
  rintro ⟨hb,t,eq⟩
  have size : 3 ≤ (domain A c).card := by unfold skipped at eq; omega
  have ab := step_ne (center_outside board (by omega : 2 ≤ (domain A c).card)) (domain_sub A c hb)
  have no2 : step c (step c b) ≠ b := by
    intro e
    have hs : b ∈ starts A c := mem_starts.mpr
      ⟨hb,mem_domain.mpr ⟨(mem_domain.mp hb).2,by rw [e]; exact domain_sub A c hb⟩⟩
    rw [skipped,if_pos hs] at eq
    exact no_two board (by omega) hb e
  have k := degree_skipped board hb ab no2
  exact ⟨hb,ab,(type_by_start board hb ab (by omega)).trans t,by omega⟩
end
end FormalSteps
end
section
namespace FormalSteps
open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}
def initial (A : Finset (ZMod M)) (c : ZMod M) := starts A c \ ends A c
def finalStep (A : Finset (ZMod M)) (c : ZMod M) := ends A c \ starts A c
def middle (A : Finset (ZMod M)) (c : ZMod M) := starts A c ∩ ends A c
lemma initial_final (board : Board A) (c : ZMod M) :
    (initial A c).card = (finalStep A c).card := by
  have p := card_sdiff_add_card_inter (starts A c) (ends A c)
  have q := card_sdiff_add_card_inter (ends A c) (starts A c)
  rw [inter_comm,ends_card board] at q
  unfold initial finalStep
  omega
lemma initial_middle (A : Finset (ZMod M)) (c : ZMod M) :
    (initial A c).card + (middle A c).card = (starts A c).card :=
  card_sdiff_add_card_inter _ _
lemma decomposition (board : Board A) (c : ZMod M) :
    (isolated A c).card + 2*(initial A c).card + (middle A c).card = (domain A c).card := by
  have sub : starts A c ∪ ends A c ⊆ domain A c := by
    rw [ends_eq]
    exact union_subset (filter_subset ..) inter_subset_left
  have h := card_sdiff_add_card_eq_card sub
  have u := card_union_add_card_inter (starts A c) (ends A c)
  rw [ends_card board] at u
  have k := initial_middle A c
  unfold initial middle at *
  unfold isolated
  omega
lemma mem_middle : b ∈ middle A c ↔ b ∈ starts A c ∧ b ∈ ends A c := mem_inter
lemma mem_initial : b ∈ initial A c ↔ b ∈ starts A c ∧ b ∉ ends A c := mem_sdiff
lemma mem_final : b ∈ finalStep A c ↔ b ∈ ends A c ∧ b ∉ starts A c := mem_sdiff
lemma mem_isolated : b ∈ isolated A c ↔ b ∈ domain A c ∧ b ∉ starts A c ∧ b ∉ ends A c := by
  rw [isolated,mem_sdiff,mem_union,not_or]
lemma mem_triangle : b ∈ triangles A c ↔ b ∈ domain A c ∧ step c b ∈ domain A c ∧
    step c (step c b) ∈ domain A c ∧ step c (step c (step c b)) = b ∧ step c b ≠ b :=
  mem_filter
lemma middle_eq (board : Board A) (noFour : NoFour A) (size : 4 ≤ (domain A c).card) :
    middle A c = triangles A c := by
  ext b
  rw [mem_middle,mem_triangle]
  constructor
  · rintro ⟨hb,he⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hb'⟩ := mem_starts.mp hx
    have ha := (mem_starts.mp hb).2
    have e := noFour.return_third board size hx hb' ha
    exact ⟨hb',ha,e.symm ▸ hx,congrArg (step c) e,
      step_ne (center_outside board (by omega : 2 ≤ (domain A c).card)) (domain_sub A c hb')⟩
  · rintro ⟨hb,ha,hx,e,_⟩
    exact ⟨mem_starts.mpr ⟨hb,ha⟩,mem_image.mpr
      ⟨_,mem_starts.mpr ⟨hx,by rw [e]; exact hb⟩,e⟩⟩
lemma middle_empty (board : Board A) (noFour : NoFour A) (size : 6 ≤ (domain A c).card) :
    middle A c = ∅ :=
  disjoint_iff_inter_eq_empty.mp (short_at_six board noFour size).disjoint
lemma starts_sub (A : Finset (ZMod M)) (c : ZMod M) : starts A c ⊆ domain A c := filter_subset ..
lemma ends_sub (A : Finset (ZMod M)) (c : ZMod M) : ends A c ⊆ domain A c := by
  rw [ends_eq]; exact inter_subset_left
def atSize (A : Finset (ZMod M)) (c : ZMod M) (r : ℕ) (S : Finset (ZMod M)) :=
  if (domain A c).card = r then S else ∅
lemma mem_atSize {r : ℕ} : b ∈ atSize A c r S ↔ (domain A c).card = r ∧ b ∈ S := by
  unfold atSize; split <;> simp_all
variable {j : ℕ}
lemma section_unmatched (board : Board A) (c : ZMod M) (big : 2 ≤ j) :
    sectionAt A c (-1) j = atSize A c (j+1) (isolated A c) ∪ atSize A c (j+2) (finalStep A c) := by
  ext b
  rw [degree_at board big,mem_union,mem_atSize,mem_atSize,mem_isolated,mem_final]
  have e : b ∈ ends A c → b ∈ domain A c := fun h => ends_sub A c h
  by_cases p : b ∈ starts A c <;> by_cases q : b ∈ ends A c <;>
    simp [skipped,p,q] <;> tauto
lemma section_matched (board : Board A) (c : ZMod M) (big : 2 ≤ j) :
    sectionAt A c 1 j = atSize A c (j+2) (initial A c) ∪ atSize A c (j+3) (middle A c) := by
  ext b
  rw [degree_at board big,mem_union,mem_atSize,mem_atSize,mem_initial,mem_middle]
  have e : b ∈ starts A c → b ∈ domain A c := fun h => starts_sub A c h
  by_cases p : b ∈ starts A c <;> by_cases q : b ∈ ends A c <;>
    simp [skipped,p,q] <;> tauto
end
end FormalSteps
end
section
namespace FormalSteps
open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}
variable {m : ℤ} {j : ℕ}
lemma active_weight (A : Finset (ZMod M)) (m : ℤ) (pos : 1 ≤ j)
    (F : ZMod M → ZMod M → ℝ) (sym : ∀ b a, F b a = F a b) :
    (∑ p ∈ classPairs A m j, F p.1 p.2) =
      2 * ∑ p ∈ (classPairs A m j).filter (active A), F p.1 p.2 := by
  rw [← sum_filter_add_sum_filter_not (classPairs A m j) (active A),two_mul]
  congr 1
  refine sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => sym _ _)
  · intro p hp
    obtain ⟨hp,u⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨class_swap hp,(active_xor (class_tag_eq hp).2 (by omega)).mpr u⟩
  · intro p hp
    obtain ⟨hp,u⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨class_swap hp,fun h => (active_xor (class_tag_eq hp).2 (by omega)).mp h u⟩
lemma section_fiber (board : Board A) (c : ZMod M) (m : ℤ) (big : 2 ≤ j)
    (F : ZMod M → ZMod M → ℝ) :
    (∑ p ∈ ((classPairs A m j).filter (active A)).filter
        (fun p => center p.1 p.2 = c), F p.1 p.2) =
      ∑ b ∈ sectionAt A c m j, F b (step c b) := by
  refine sum_bij' (fun p _ => p.1) (fun b _ => (b,step c b)) ?_ ?_ ?_ (fun _ _ => rfl) ?_
  · intro p hp
    obtain ⟨hf,rfl⟩ := mem_filter.mp hp
    obtain ⟨hc,act⟩ := mem_filter.mp hf
    obtain ⟨hb,ha,_⟩ := mem_classPairs.mp hc
    obtain ⟨ab,ha⟩ := mem_erase.mp ha
    rw [mem_section,degree,step_center]
    exact ⟨domain_input hb ha,ab,(class_tag_eq hc).1,many_active hc (by omega) act⟩
  · intro b hb
    obtain ⟨hb,ne,mtype,d⟩ := mem_section.mp hb
    obtain ⟨hb,ha⟩ := mem_domain.mp hb
    have act : active A (b,step c b) := card_pos.mp (show 0 < degree A c b by omega)
    have tag : classTag A b (step c b) = (m,(j:ℤ)) := by
      unfold degree at d
      rw [classTag,mtype,high_tag board (by omega),d]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_classPairs.mpr
      ⟨hb,mem_erase.mpr ⟨ne,ha⟩,tag⟩,act⟩,center_step ..⟩
  · intro p hp
    rw [← (mem_filter.mp hp).2,step_center]
  · intro p hp
    rw [← (mem_filter.mp hp).2,step_center]
variable [NeZero M]
lemma by_center (board : Board A) (size : 2 ≤ A.card) (m : ℤ) (big : 2 ≤ j)
    (F : ZMod M → ZMod M → ℝ) (sym : ∀ b a, F b a = F a b) :
    (pairs A.card : ℝ) * classAvg A m j F =
      ∑ c : ZMod M, ∑ b ∈ sectionAt A c m j, F b (step c b) := by
  rw [classAvg,active_weight A m (by omega : 1 ≤ j) F sym]
  have pos := pairs_positive size
  have g : (∑ p ∈ (classPairs A m j).filter (active A), F p.1 p.2) =
      ∑ c : ZMod M, ∑ b ∈ sectionAt A c m j, F b (step c b) := by
    rw [← Finset.sum_fiberwise _ (fun p : Pair M => center p.1 p.2)]
    exact sum_congr rfl fun c _ => section_fiber board c m big F
  rw [g]
  field_simp
lemma count_by_center (board : Board A) (size : 2 ≤ A.card) (m : ℤ) (big : 2 ≤ j) :
    (pairs A.card : ℝ) * frac (profile A) m j =
      ∑ c : ZMod M, ((sectionAt A c m j).card : ℝ) := by
  have g := by_center board size m big (fun _ _ => 1) (fun _ _ => rfl)
  rw [avg_const] at g
  simpa using g
end
end FormalSteps
end
section
namespace FormalSteps
open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}
lemma closed_starts (board : Board A) (sub : S ⊆ domain A c) (size : S.card = 3)
    (sum : S.val.sum = S.card • c) (closed : S.image (step c) = S) :
    starts A c = S ∧ ends A c = S := by
  have within : ∀ y ∈ S, step c y ∈ S := by
    intro y hy
    rw [← closed]
    exact mem_image_of_mem _ hy
  have rev (y : ZMod M) (hy : y ∈ A) (f : step c y ∈ S) : y ∈ S := by
    rw [← closed] at f
    obtain ⟨x,hx,e⟩ := mem_image.mp f
    exact step_inj board (domain_sub A c (sub hx)) hy e ▸ hx
  have same : starts A c = S := by
    refine Subset.antisymm ?_ (fun y hy => mem_starts.mpr ⟨sub hy,sub (within y hy)⟩)
    intro x hx
    by_contra miss
    obtain ⟨xd,yd⟩ := mem_starts.mp hx
    have out : step c (step c x) ∈ A\S :=
      mem_sdiff.mpr ⟨(mem_domain.mp yd).2,fun e => miss (rev _ (domain_sub A c xd)
        (rev _ (domain_sub A c yd) e))⟩
    have h := (cap_start hx).more (Supported.of_sub (show A\S ⊆ A from sdiff_subset))
      (Multiset.singleton_le.mpr out)
    exact impossible_deletion board.valid (sub.trans (domain_sub A c))
      (card_pos.mp (by omega)) sum (by rwa [size])
  exact ⟨same,by rw [ends,same,closed]⟩
lemma triangle_closed (board : Board A) (size : 4 ≤ (domain A c).card)
    (tri : (triangles A c).Nonempty) :
    (starts A c).card = 3 ∧ ends A c = starts A c := by
  obtain ⟨b,hb⟩ := tri
  obtain ⟨hb,ha,hd,e,ab⟩ := mem_triangle.mp hb
  have out := center_outside board (by omega : 2 ≤ (domain A c).card)
  have ba := Ne.symm ab
  have bd := Ne.symm (no_two board size hb)
  have ad := Ne.symm (step_ne out (domain_sub A c ha))
  let S := ({b,step c b,step c (step c b)} : Finset _)
  have sub : S ⊆ domain A c := insert_subset hb (insert_subset ha (singleton_subset_iff.mpr hd))
  have k : S.card = 3 := by simp [S,ba,bd,ad]
  have sum : S.val.sum = S.card • c := by
    rw [k,val_sum_id,nsmul_eq_mul]
    simpa [S,ba,bd,ad] using three_sum e
  have closed : S.image (step c) = S := by
    ext x; simp [S,e]; tauto
  obtain ⟨eq,eq'⟩ := closed_starts board sub k sum closed
  exact ⟨eq ▸ k,eq'.trans eq.symm⟩
lemma middle_structure (board : Board A) (noFour : NoFour A)
    (size : 4 ≤ (domain A c).card) (some : (middle A c).Nonempty) :
    (middle A c).card = 3 ∧ starts A c = triangles A c ∧ (initial A c).card = 0 := by
  have ht := middle_eq board noFour size
  obtain ⟨len,eq⟩ := triangle_closed board size (ht ▸ some)
  have e : middle A c = starts A c := by simp [middle,eq]
  exact ⟨e.symm ▸ len,e.symm.trans ht,by simp [initial,eq]⟩
lemma triangle_estimate (board : Board A) (noFour : NoFour A)
    (size : (domain A c).card = 5) :
    2 * (middle A c).card ≤ 3 * (isolated A c).card := by
  by_cases some : (middle A c).Nonempty
  · obtain ⟨p,_,q⟩ := middle_structure board noFour (by omega) some
    have := decomposition board c
    omega
  · simp [not_nonempty_iff_eq_empty.mp some]
lemma triangle_necessary (board : Board A) (noFour : NoFour A)
    (size : (domain A c).card = 5) (small : A.card ≤ 7) :
    (middle A c).card = 3 ∧ (initial A c).card = 0 ∧ (isolated A c).card = 2 := by
  have a := occupancy board c
  have b := decomposition board c
  have d := initial_middle A c
  have some := card_pos.mp (by omega : 0 < (middle A c).card)
  obtain ⟨p,_,q⟩ := middle_structure board noFour (by omega) some
  omega
end
end FormalSteps
end
section
namespace FormalSteps
open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}
variable [NeZero M] {r j : ℕ}
def amount (A : Finset (ZMod M)) (F : ZMod M → Finset (ZMod M)) (r : ℕ) : ℝ :=
  ∑ c : ZMod M, ((atSize A c r (F c)).card:ℝ)
abbrev isolatedCount (A : Finset (ZMod M)) := amount A (isolated A)
abbrev pathCount (A : Finset (ZMod M)) := amount A (initial A)
abbrev middleCount (A : Finset (ZMod M)) := amount A (middle A)
lemma amount_nonnegative (A : Finset (ZMod M)) (F : ZMod M → Finset (ZMod M)) (r : ℕ) :
    0 ≤ amount A F r := sum_nonneg fun _ _ => Nat.cast_nonneg _
lemma amount_above (six : SixBound A) (F : ZMod M → Finset (ZMod M)) (hi : 6 < r) :
    amount A F r = 0 := by
  apply sum_eq_zero
  intro c _
  have := six c
  simp [atSize,show (domain A c).card ≠ r by omega]
lemma no_middle (board : Board A) (noFour : NoFour A) (big : 6 ≤ r) :
    middleCount A r = 0 := by
  apply sum_eq_zero
  intro c _
  unfold atSize
  split_ifs with h
  · rw [middle_empty board noFour (by omega),card_empty,Nat.cast_zero]
  · simp
lemma unmatched_count (board : Board A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    (pairs A.card:ℝ) * unmatched (profile A) j =
      isolatedCount A (j+1) + pathCount A (j+2) := by
  rw [unmatched,count_by_center board size _ big,isolatedCount,pathCount,amount,amount,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [section_unmatched board c big]
  by_cases e : (domain A c).card = j+2
  · simp [atSize,e,initial_final board]
  · simp [atSize,e]
lemma matched_count (board : Board A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    (pairs A.card:ℝ) * singleMatch (profile A) j =
      pathCount A (j+2) + middleCount A (j+3) := by
  rw [singleMatch,count_by_center board size _ big,pathCount,middleCount,amount,amount,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [section_matched board c big]
  by_cases e : (domain A c).card = j+3
  · simp [atSize,e]
  · simp [atSize,e]
lemma triangle_count (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * profile A .tri = middleCount A 5 := by
  have pos := pairs_positive size
  change _ * triFreq A = _
  rw [triFreq,mul_div_cancel₀ _ pos.ne']
  apply sum_congr rfl
  intro c _
  by_cases h : (domain A c).card = 5
  · rw [atSize,if_pos h,if_pos h,middle_eq board noFour (by omega)]
  · simp [h,atSize]
lemma matched_count' (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    (pairs A.card:ℝ) * singleMatch (profile A) j =
      pathCount A (j+2) + (pairs A.card:ℝ) * (if j = 2 then profile A .tri else 0) := by
  rw [matched_count board size big]
  by_cases eq : j = 2
  · rw [if_pos eq,eq,triangle_count board noFour size]
  · rw [if_neg eq,mul_zero,no_middle board noFour (by omega)]
lemma total_triangles (board : Board A) (noFour : NoFour A) :
    2 * middleCount A 5 ≤ 3 * isolatedCount A 5 := by
  rw [middleCount,isolatedCount,amount,amount,mul_sum,mul_sum]
  apply sum_le_sum
  intro c _
  by_cases h : (domain A c).card = 5
  · rw [atSize,atSize,if_pos h,if_pos h]
    exact_mod_cast triangle_estimate board noFour h
  · simp [h,atSize]
end
end FormalSteps
end
section
namespace FormalSteps
open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}
variable [NeZero M] {j : ℕ}
lemma isolated_weight (board : Board A) (hgain1 : GainOneBound A) (c : ZMod M) (big : 2 ≤ j) :
    (2:ℝ)^(j+2) * (∑ b ∈ sectionAt A c (-1) j, properHigh A b (step c b)) ≤
      ((atSize A c (j+1) (isolated A c)).card:ℝ) := by
  by_cases e : (domain A c).card = j+1
  · have eq : sectionAt A c (-1) j = atSize A c (j+1) (isolated A c) := by
      rw [section_unmatched board c big]; simp [atSize,e]
    rw [← eq,mul_sum]
    calc
      _ ≤ ∑ _b ∈ sectionAt A c (-1) j, (1:ℝ) := by
        apply sum_le_sum
        intro b hb
        obtain ⟨_,_,_,d⟩ := mem_section.mp hb
        have k := (pointwise_proper board hgain1 (b:=b) (a:=step c b) (j:=(j:ℤ))
          (by simpa using d) (by omega)).1
        rw [helperLimit,if_neg (by omega),Int.toNat_natCast] at k
        exact (mul_le_mul_of_nonneg_left k (by positivity)).trans_eq (by field_simp)
      _ = _ := by simp
  · have zero (b : ZMod M) (hb : b ∈ sectionAt A c (-1) j) : properHigh A b (step c b) = 0 := by
      have q := (mem_section.mp hb).2.1
      rw [section_unmatched board c big,mem_union,mem_atSize,mem_atSize] at hb
      exact no_proper_end board q (mem_final.mp (hb.resolve_left (fun u => e u.1)).2).1
    rw [sum_eq_zero zero,mul_zero]
    positivity
lemma scaled_proper (board : Board A) (hgain1 : GainOneBound A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    (2:ℝ)^(j+2) * ((pairs A.card:ℝ) * properPart A.card (profile A) (-1) j) ≤
      isolatedCount A (j+1) := by
  rw [proper_identity board,by_center board size (-1) big _ (properHigh_swap A),mul_sum]
  exact sum_le_sum fun c _ => isolated_weight board hgain1 c big
theorem last (board : Board A) (hgain1 : GainOneBound A) (noFour : NoFour A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    2^(j+2)*properPart A.card (profile A) (-1) j ≤
      unmatched (profile A) j - singleMatch (profile A) j + (if j = 2 then profile A .tri else 0) := by
  apply le_of_mul_le_mul_left _ (pairs_positive size)
  rw [mul_add,mul_sub,unmatched_count board size big,matched_count' board noFour size big]
  linarith only [scaled_proper board hgain1 size big]
theorem triangle (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    profile A .tri ≤ singleMatch (profile A) 2 := by
  apply le_of_mul_le_mul_left _ (pairs_positive size)
  have e := matched_count' board noFour size (show 2 ≤ 2 from le_rfl)
  norm_num at e
  rw [e]
  exact le_add_of_nonneg_left (amount_nonnegative ..)
theorem tri_unit (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    inUnit (profile A .tri) := by
  refine ⟨?_,(triangle board noFour size).trans (classP_unit A 1 2).2⟩
  apply nonneg_of_mul_nonneg_right _ (pairs_positive size)
  rw [triangle_count board noFour size]
  exact amount_nonnegative ..
lemma isolated_at (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) (big : 3 ≤ j) :
    (pairs A.card:ℝ) * (unmatched (profile A) j - singleMatch (profile A) j) =
      isolatedCount A (j+1) := by
  have two : 2 ≤ j := by omega
  rw [mul_sub,unmatched_count board size two,matched_count' board noFour size two,if_neg (by omega)]
  ring
theorem isolated_estimate (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    2*profile A .tri ≤ 3*(unmatched (profile A) 4-singleMatch (profile A) 4) := by
  apply le_of_mul_le_mul_left _ (pairs_positive size)
  have e := isolated_at board noFour size (by decide : 3 ≤ 4)
  norm_num at e
  rw [mul_left_comm,mul_left_comm _ 3,triangle_count board noFour size,e]
  exact total_triangles board noFour
end
end FormalSteps
end
section
namespace FormalSteps
open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}
variable [NeZero M] {j r : ℕ}
abbrev inputs (A : Finset (ZMod M)) := amount A (domain A)
lemma input_count (board : Board A) (r : ℕ) :
    inputs A r = isolatedCount A r + 2 * pathCount A r + middleCount A r := by
  unfold inputs isolatedCount pathCount middleCount amount
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  by_cases e : (domain A c).card = r
  · simp only [atSize,if_pos e]
    exact_mod_cast (decomposition board c).symm
  · simp [atSize,e]
lemma count_paths (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card)
    (big : 3 ≤ j) :
    (pairs A.card:ℝ) * singleMatch (profile A) j = pathCount A (j+2) := by
  rw [matched_count' board noFour size (by omega : 2 ≤ j),if_neg (by omega),mul_zero,add_zero]
lemma exact_five (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * I5 (profile A) = inputs A 5 := by
  have i := isolated_at board noFour size (by decide : 3 ≤ 4)
  have p := count_paths board noFour size (by decide : 3 ≤ 3)
  norm_num at i p
  rw [I5,input_count board,mul_add,mul_add,mul_left_comm _ 2,i,p,triangle_count board noFour size]
lemma exact_six (board : Board A) (noFour : NoFour A) (six : SixBound A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * I6 (profile A) = inputs A 6 := by
  have i := unmatched_count board size (by decide : 2 ≤ 5)
  have p := count_paths board noFour size (by decide : 3 ≤ 4)
  norm_num at i p
  rw [pathCount,amount_above six _ (by decide),add_zero] at i
  rw [I6,input_count board,mul_add,mul_left_comm _ 2,i,p,no_middle board noFour le_rfl,add_zero]
lemma partial_four (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * I4' (profile A) = isolatedCount A 4 + 2 * pathCount A 4 := by
  have i := isolated_at board noFour size (by decide : 3 ≤ 3)
  have p := matched_count' board noFour size (by decide : 2 ≤ 2)
  norm_num at i p
  rw [I4',mul_add,mul_left_comm _ 2,i,mul_sub,p,add_sub_cancel_right]
lemma four_le (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * I4' (profile A) ≤ inputs A 4 := by
  rw [partial_four board noFour size,input_count board]
  exact le_add_of_nonneg_right (amount_nonnegative ..)
lemma small_path (board : Board A) (noFour : NoFour A) (small : A.card ≤ 7) :
    pathCount A 5 = 0 := by
  apply sum_eq_zero
  intro c _
  by_cases h : (domain A c).card = 5
  · rw [atSize,if_pos h,(triangle_necessary board noFour h small).2.1,Nat.cast_zero]
  · simp [h,atSize]
lemma small_triangle (board : Board A) (noFour : NoFour A) (small : A.card ≤ 7) :
    3 * isolatedCount A 5 = 2 * middleCount A 5 := by
  rw [isolatedCount,middleCount,amount,amount,mul_sum,mul_sum]
  apply sum_congr rfl
  intro c _
  by_cases h : (domain A c).card = 5
  · obtain ⟨p,_,q⟩ := triangle_necessary board noFour h small
    rw [atSize,atSize,if_pos h,if_pos h,p,q]
    norm_num
  · simp [h,atSize]
theorem small_equality (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) (small : A.card ≤ 7) :
    3*(unmatched (profile A) 4-singleMatch (profile A) 4) - 2*profile A .tri +
      singleMatch (profile A) 3 = 0 := by
  have i := isolated_at board noFour size (by decide : 3 ≤ 4)
  have p := count_paths board noFour size (by decide : 3 ≤ 3)
  norm_num at i p
  apply mul_left_cancel₀ (pairs_positive size).ne'
  rw [mul_add,mul_sub,mul_left_comm _ 3,mul_left_comm _ 2,i,p,triangle_count board noFour size,
    small_path board noFour small,small_triangle board noFour small]
  ring
end
end FormalSteps
end
section
namespace FormalSteps
open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}
def paid (x : Var → ℝ) :=
  ∑ c ∈ classes.toFinset, if 3 ≤ c.2 then frac x c.1 c.2
    else if c.2 = 2 then frac x c.1 c.2 / 3 else 0
lemma paid_expansion (x : Var → ℝ) :
    paid x = (unmatched x 2 + singleMatch x 2)/3 +
      unmatched x 3 + singleMatch x 3 + unmatched x 4 + singleMatch x 4 + unmatched x 5 := by
  rw [paid,List.sum_toFinset _ (show classes.Nodup by decide)]
  norm_num [classes,unmatched,singleMatch]
  ring
variable [NeZero M]
lemma match_two_counts (board : Board A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * singleMatch (profile A) 2 = pathCount A 4 + middleCount A 5 := by
  have p := matched_count board size (show 2 ≤ 2 from le_rfl)
  norm_num at p
  exact p
lemma unmatch_two_counts (board : Board A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * unmatched (profile A) 2 = isolatedCount A 3 + pathCount A 4 := by
  have p := unmatched_count board size (show 2 ≤ 2 from le_rfl)
  norm_num at p
  exact p
lemma paid_bound (board : Board A) (noFour : NoFour A) (six : SixBound A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * paid (profile A) ≤ inputs A 3/3 + inputs A 4 + inputs A 5 + inputs A 6 := by
  have v3 := unmatched_count board size (by decide : 2 ≤ 3)
  have v4 := unmatched_count board size (by decide : 2 ≤ 4)
  have v5 := unmatched_count board size (by decide : 2 ≤ 5)
  have b3 := count_paths board noFour size (by decide : 3 ≤ 3)
  have b4 := count_paths board noFour size (by decide : 3 ≤ 4)
  norm_num at v3 v4 v5 b3 b4
  rw [pathCount,amount_above six _ (by decide),add_zero] at v5
  rw [paid_expansion,input_count board 3,input_count board 4,input_count board 5,input_count board 6]
  have np (r : ℕ) : 0 ≤ pathCount A r := amount_nonnegative ..
  have nm (r : ℕ) : 0 ≤ middleCount A r := amount_nonnegative ..
  linarith only [v3,v4,v5,b3,b4,match_two_counts board size,unmatch_two_counts board size,
    np 3,np 4,nm 3,nm 4,nm 5,nm 6]
lemma paid_single (x : Var → ℝ) (nn : ∀ m j, 0 ≤ frac x m j) : unmatched x 2 ≤ 3*paid x := by
  rw [paid_expansion,unmatched]
  unfold unmatched singleMatch
  linarith only [nn 1 2, nn (-1) 3,nn (-1) 4,nn (-1) 5,nn 1 3,nn 1 4]
end
end FormalSteps
end
section
namespace FormalSteps
open Finset FormalExchange
open Research.Modulus.SignedRows
noncomputable section
variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {c d : ZMod M} {r : ℕ}
def heads (A : Finset (ZMod M)) (r : ℕ) :=
  Finset.univ.filter fun c => (domain A c).card = r
structure Packing (A : Finset (ZMod M)) : Prop where
  incidence : ∀ b, (Finset.univ.filter (fun c =>
    b ∈ domain A c ∧ 3 ≤ (domain A c).card)).card ≤ 3
  separation : ∀ {c d}, c ≠ d → 4 ≤ (domain A c).card → 3 ≤ (domain A d).card →
    Disjoint (domain A c) (domain A d)
lemma mem_heads : c ∈ heads A r ↔ (domain A c).card = r := by simp [heads]
lemma sum_heads (A : Finset (ZMod M)) (r : ℕ) :
    ∑ c ∈ heads A r, (domain A c).card = r * (heads A r).card := by
  rw [sum_congr rfl (fun _ hc => mem_heads.mp hc),sum_const,smul_eq_mul,Nat.mul_comm]
lemma disjoint_heads (A : Finset (ZMod M)) {r t : ℕ} (diff : r ≠ t) :
    Disjoint (heads A r) (heads A t) :=
  disjoint_left.mpr fun _ hr ht => diff ((mem_heads.mp hr).symm.trans (mem_heads.mp ht))
lemma Packing.occupied (p : Packing A) {S : Finset (ZMod M)}
    (big : ∀ c ∈ S, 4 ≤ (domain A c).card) :
    (S.biUnion (domain A)).card = ∑ c ∈ S, (domain A c).card := by
  apply card_biUnion
  intro c hc d hd ne
  exact p.separation ne (big c hc) (le_trans (by decide : 3 ≤ 4) (big d hd))
omit [NeZero M] in
lemma domains_subset (A S : Finset (ZMod M)) : S.biUnion (domain A) ⊆ A := by
  intro x hx
  obtain ⟨_,_,hx⟩ := mem_biUnion.mp hx
  exact (mem_domain.mp hx).1
lemma Packing.budget (p : Packing A) {S : Finset (ZMod M)}
    (big : ∀ c ∈ S, 4 ≤ (domain A c).card) : ∑ c ∈ S, (domain A c).card ≤ A.card := by
  rw [← p.occupied big]
  exact card_le_card (domains_subset A S)
theorem Packing.limit (p : Packing A) {r : ℕ} (big : 4 ≤ r) : (heads A r).card ≤ A.card/r := by
  have bound := p.budget (S:=heads A r) (fun _ hc => big.trans_eq (mem_heads.mp hc).symm)
  rw [sum_heads,Nat.mul_comm] at bound
  exact (Nat.le_div_iff_mul_le (by omega)).mpr bound
theorem Packing.joint (p : Packing A) : (heads A 5).card + (heads A 6).card ≤ A.card/5 := by
  have bound := p.budget (S:=heads A 5 ∪ heads A 6) (by
    intro c hc
    rw [mem_union,mem_heads,mem_heads] at hc
    omega)
  rw [sum_union (disjoint_heads A (by decide)),sum_heads,sum_heads] at bound
  omega
lemma Packing.threes (p : Packing A) {S : Finset (ZMod M)}
    (sub : ∀ c ∈ heads A 3, domain A c ⊆ S) : (heads A 3).card ≤ S.card := by
  have count (c : ZMod M) (hc : c ∈ heads A 3) :
      ∑ b ∈ S, (if b ∈ domain A c then 1 else 0 : ℕ) = (domain A c).card := by
    have e : S.filter (fun b => b ∈ domain A c) = domain A c := by
      ext b
      rw [mem_filter]
      exact ⟨And.right,fun hb => ⟨sub c hc hb,hb⟩⟩
    rw [← sum_filter,e,sum_const,smul_eq_mul,mul_one]
  have atMost (b : ZMod M) (_ : b ∈ S) :
      ∑ c ∈ heads A 3, (if b ∈ domain A c then 1 else 0 : ℕ) ≤ 3 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    apply le_trans _ (p.incidence b)
    apply card_le_card
    intro c hc
    obtain ⟨hc,bc⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨mem_univ _,bc,(mem_heads.mp hc).ge⟩
  have bound := sum_le_sum atMost
  rw [sum_comm,sum_congr rfl count,sum_heads,sum_const,smul_eq_mul] at bound
  omega
theorem Packing.weight (p : Packing A) (six : SixBound A) :
    (heads A 3).card + 4*(heads A 4).card + 5*(heads A 5).card + 6*(heads A 6).card ≤ A.card := by
  let S := (Finset.univ : Finset (ZMod M)).filter fun c => 4 ≤ (domain A c).card
  have big (c : ZMod M) (hc : c ∈ S) := (mem_filter.mp hc).2
  have rest : (heads A 3).card ≤ (A \ S.biUnion (domain A)).card := by
    apply p.threes
    intro c hc b hb
    refine mem_sdiff.mpr ⟨(mem_domain.mp hb).1,?_⟩
    intro used
    obtain ⟨d,hd,bd⟩ := mem_biUnion.mp used
    have three := mem_heads.mp hc
    have four := big d hd
    have ne : d ≠ c := by rintro rfl; omega
    exact disjoint_left.mp (p.separation ne four three.ge) bd hb
  have parts : S = heads A 4 ∪ (heads A 5 ∪ heads A 6) := by
    ext c
    simp only [S,mem_filter,mem_univ,true_and,mem_union,mem_heads]
    have := six c
    omega
  have dj : Disjoint (heads A 4) (heads A 5 ∪ heads A 6) :=
    disjoint_union_right.mpr ⟨disjoint_heads _ (by decide),disjoint_heads _ (by decide)⟩
  have split := card_sdiff_add_card_eq_card (domains_subset A S)
  rw [p.occupied big] at split
  have total : ∑ c ∈ S, (domain A c).card =
      4*(heads A 4).card + (5*(heads A 5).card + 6*(heads A 6).card) := by
    rw [parts,sum_union dj,sum_union (disjoint_heads A (by decide)),sum_heads,sum_heads,sum_heads]
  omega
omit [NeZero M] in
lemma shared_inputs (board : Board A) (ne : c ≠ d) :
    (domain A c ∩ domain A d).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xc,xd⟩ := mem_inter.mp hx
  obtain ⟨yc,yd⟩ := mem_inter.mp hy
  obtain ⟨xa,xca⟩ := mem_domain.mp xc
  obtain ⟨ya,yca⟩ := mem_domain.mp yc
  have diff (b : ZMod M) : step c b ≠ step d b := by
    unfold step
    exact fun eq => ne (sub_right_inj.mp eq)
  have eq : step c x - step d x = step c y - step d y := by unfold step; abel
  have e := board.difference xca (mem_domain.mp xd).2 yca (mem_domain.mp yd).2
    (diff x) (diff y) eq
  exact step_inj board xa ya e.1
theorem Packing.remaining (p : Packing A) (board : Board A) (ten : A.card = 10)
    (some : (heads A 6).Nonempty) : (heads A 3).card ≤ 1 := by
  obtain ⟨c,hc⟩ := some
  have six := mem_heads.mp hc
  have sub (d : ZMod M) (hd : d ∈ heads A 3) : domain A d ⊆ A \ domain A c := by
    have three := mem_heads.mp hd
    have ne : c ≠ d := by rintro rfl; omega
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_domain.mp hx).1,
      disjoint_right.mp (p.separation ne (by omega) three.ge) hx⟩
  apply card_le_one.mpr
  intro d hd e he
  by_contra ne
  have overlap := shared_inputs board ne
  have bound := card_le_card (union_subset (sub d hd) (sub e he))
  rw [card_sdiff_of_subset (show domain A c ⊆ A from filter_subset _ _)] at bound
  have := card_union_add_card_inter (domain A d) (domain A e)
  have := mem_heads.mp hd
  have := mem_heads.mp he
  omega
end
end FormalSteps
end
section
namespace FormalSteps
open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}
variable [NeZero M] {r : ℕ}
lemma amount_heads (A : Finset (ZMod M)) (F : ZMod M → Finset (ZMod M)) (r : ℕ) :
    amount A F r = ∑ c ∈ heads A r, ((F c).card:ℝ) := by
  rw [amount,heads,sum_filter]
  refine sum_congr rfl fun c _ => ?_
  unfold atSize
  split <;> simp
lemma amount_zero {F : ZMod M → Finset (ZMod M)} (h : heads A r = ∅) :
    amount A F r = 0 := by rw [amount_heads,h,sum_empty]
lemma inputs_heads (A : Finset (ZMod M)) (r : ℕ) :
    inputs A r = r * ((heads A r).card:ℝ) := by
  rw [inputs,amount_heads]
  exact_mod_cast sum_heads A r
lemma five_identity (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * I5 (profile A) = 5 * ((heads A 5).card:ℝ) := by
  rw [exact_five board noFour size,inputs_heads]
  norm_num
lemma six_identity (board : Board A) (noFour : NoFour A) (six : SixBound A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * I6 (profile A) = 6 * ((heads A 6).card:ℝ) := by
  rw [exact_six board noFour six size,inputs_heads]
  norm_num
lemma h6_identity (board : Board A) (noFour : NoFour A) (six : SixBound A) (size : 2 ≤ A.card) :
    H6 A.card (profile A) = ((heads A 6).card:ℝ) := by
  rw [H6,six_identity board noFour six size]
  ring
lemma five (board : Board A) (noFour : NoFour A) (p : Packing A) (size : 2 ≤ A.card) :
    I5 (profile A) ≤ (5:ℝ)*↑(A.card/5)/(pairs A.card:ℝ) := by
  rw [le_div_iff₀ (pairs_positive size),mul_comm,five_identity board noFour size]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (p.limit (by decide))) (by norm_num)
lemma six (board : Board A) (noFour : NoFour A) (six : SixBound A) (p : Packing A)
    (size : 2 ≤ A.card) : I6 (profile A) ≤ (6:ℝ)*↑(A.card/6)/(pairs A.card:ℝ) := by
  rw [le_div_iff₀ (pairs_positive size),mul_comm,six_identity board noFour six size]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (p.limit (by decide))) (by norm_num)
lemma together (board : Board A) (noFour : NoFour A) (six : SixBound A) (p : Packing A)
    (size : 2 ≤ A.card) :
    (pairs A.card:ℝ)*(I5 (profile A)/5 + I6 (profile A)/6) ≤ (↑(A.card/5):ℝ) := by
  rw [mul_add,← mul_div_assoc,← mul_div_assoc,five_identity board noFour size,
    six_identity board noFour six size,mul_div_cancel_left₀ _ (by norm_num),
    mul_div_cancel_left₀ _ (by norm_num)]
  exact_mod_cast p.joint
theorem domains (board : Board A) (noFour : NoFour A) (six : SixBound A)
    (p : Packing A) (size : 2 ≤ A.card) :
    paid (profile A) ≤ (A.card:ℝ)/(pairs A.card:ℝ) := by
  rw [le_div_iff₀ (pairs_positive size),mul_comm]
  apply le_trans (paid_bound board noFour six size)
  rw [inputs_heads,inputs_heads,inputs_heads,inputs_heads]
  norm_num
  have g : ((heads A 3).card:ℝ) + 4*(heads A 4).card + 5*(heads A 5).card +
      6*(heads A 6).card ≤ (A.card:ℝ) := by exact_mod_cast p.weight six
  linarith
end
end FormalSteps
end
section
namespace FormalSteps
open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}
variable [NeZero M] {d : ZMod M}
def FewPaths (A : Finset (ZMod M)) : Prop :=
  ∀ c, (domain A c).card = 6 → (starts A c).card ≤ 2
def Exclusive (A : Finset (ZMod M)) : Prop :=
  ∀ {c d}, c ≠ d → (domain A c).card = 6 →
    ((domain A d).card = 6 ∧ 10 ≤ A.card ∧ A.card ≤ 14) ∨
    ((domain A d).card = 5 ∧ 10 ≤ A.card ∧ A.card ≤ 12) ∨
    ((domain A d).card = 4 ∧ A.card = 10) → False
structure Layout (A : Finset (ZMod M)) : Prop where
  board : Board A
  size : 2 ≤ A.card
  noFour : NoFour A
  six : SixBound A
  few : FewPaths A
  pack : Packing A
  exclusive : Exclusive A
namespace Layout
variable (h : Layout A)
include h
lemma min_size (hc : c ∈ heads A 6) : 10 ≤ A.card := by
  have b := mem_heads.mp hc
  have := h.few c b
  have := occupancy h.board c
  omega
lemma no_six (small : A.card ≤ 9) : heads A 6 = ∅ :=
  eq_empty_of_forall_notMem fun _ e => by have := h.min_size e; omega
lemma at_most_one (small : A.card ≤ 14) : (heads A 6).card ≤ 1 := by
  apply card_le_one.mpr
  intro c hc d hd
  exact Classical.byContradiction fun ne =>
    h.exclusive ne (mem_heads.mp hc) (.inl ⟨mem_heads.mp hd,h.min_size hc,small⟩)
lemma no_five (some : (heads A 6).Nonempty) (small : A.card ≤ 12) : heads A 5 = ∅ := by
  obtain ⟨c,hc⟩ := some
  have m := mem_heads.mp hc
  refine eq_empty_of_forall_notMem fun d hd => ?_
  have n := mem_heads.mp hd
  have ne : c ≠ d := by rintro rfl; omega
  exact h.exclusive ne m (.inr (.inl ⟨n,h.min_size hc,small⟩))
lemma no_four (some : (heads A 6).Nonempty) (ten : A.card = 10) : heads A 4 = ∅ := by
  obtain ⟨c,hc⟩ := some
  have m := mem_heads.mp hc
  refine eq_empty_of_forall_notMem fun d hd => ?_
  have n := mem_heads.mp hd
  have ne : c ≠ d := by rintro rfl; omega
  exact h.exclusive ne m (.inr (.inr ⟨n,ten⟩))
lemma hcount : H6 A.card (profile A) = ((heads A 6).card:ℝ) :=
  h6_identity h.board h.noFour h.six h.size
lemma noneSix (small : A.card ≤ 9) : I6 (profile A) ≤ 0 := by
  apply le_of_mul_le_mul_left _ (pairs_positive h.size)
  rw [six_identity h.board h.noFour h.six h.size,h.no_six small]
  simp
lemma oneSix (small : A.card ≤ 14) : H6 A.card (profile A) ≤ 1 := by
  rw [h.hcount]
  exact_mod_cast h.at_most_one small
lemma excludeFive (small : A.card ≤ 12) :
    (pairs A.card:ℝ)*I5 (profile A)/5 + ↑(A.card/5)*H6 A.card (profile A) ≤ (↑(A.card/5):ℝ) := by
  rw [five_identity h.board h.noFour h.size,mul_div_cancel_left₀ _ (by norm_num)]
  by_cases some : (heads A 6).Nonempty
  · rw [h.no_five some small,card_empty,Nat.cast_zero,zero_add]
    exact mul_le_of_le_one_right (by positivity) (h.oneSix (by omega))
  · rw [h.hcount,not_nonempty_iff_eq_empty.mp some,card_empty,Nat.cast_zero,mul_zero,add_zero]
    exact_mod_cast h.pack.limit (by decide : 4 ≤ 5)
lemma path_identity :
    (pairs A.card:ℝ) * singleMatch (profile A) 4 =
      ∑ c ∈ heads A 6, ((starts A c).card:ℝ) := by
  have p := count_paths h.board h.noFour h.size (by decide : 3 ≤ 4)
  norm_num at p
  rw [p,pathCount,amount_heads]
  apply sum_congr rfl
  intro c hc
  have e := initial_middle A c
  rw [middle_empty h.board h.noFour (mem_heads.mp hc).ge,card_empty,add_zero] at e
  rw [e]
lemma pathMin :
    (12-(A.card:ℝ))*H6 A.card (profile A) ≤ (pairs A.card:ℝ)*singleMatch (profile A) 4 := by
  rw [h.path_identity,h.hcount,mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro c hc
  rw [sub_le_iff_le_add]
  have e := occupancy h.board c
  rw [mem_heads.mp hc] at e
  exact_mod_cast (show 12 ≤ (starts A c).card + A.card by omega)
lemma pathMax :
    (pairs A.card:ℝ)*singleMatch (profile A) 4 ≤ 2*H6 A.card (profile A) := by
  rw [h.path_identity,h.hcount,mul_comm (2:ℝ),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro c hc
  exact_mod_cast h.few c (mem_heads.mp hc)
end Layout
end
end FormalSteps
end
section
namespace FormalSteps
open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}
variable [NeZero M]
theorem Layout.profile_bounds (h : Layout A) (sharp : Sharp A) (hgain : GainCountBound A) (hgain1 : GainOneBound A) (hbig : 15 ≤ A.card) : ExchangeProfile A.card (profile A) where
  fracBounds := classP_unit A
  massBounds := classMass_unit h.board.valid
  exchangeBounds := exchangeMass_unit h.board.valid
  triBounds := tri_unit h.board h.noFour h.size
  rank := rank_identity h.board h.six
  total := fraction_total h.board h.six h.size
  helpers := fraction_helpers h.board h.six
  orderThree := order_three h.board
  separation m j _ := FormalExchange.separation h.board m j
  matchTwo j _ := match_two h.board j
  matchThree j _ := match_three h.board sharp hgain j
  matchMass j _ := match_mass h.board sharp j
  missingTwo j _ := missing_two h.board sharp hgain j
  missingMass j _ := missing_mass h.board sharp j
  properLimit j _ := proper_limit h.board hgain1 (-1) j
  properSep j _ := proper_sep h.board hgain1 (-1) j
  endpoints j _ k := FormalExchange.endpoints h.board hgain1 (-1) j (by omega)
  joint j _ k := FormalExchange.joint h.board hgain1 (-1) j (by omega)
  siblings := FormalExchange.siblings h.board h.six
  triangle := FormalSteps.triangle h.board h.noFour h.size
  isolated := isolated_estimate h.board h.noFour h.size
  last _ big _ := FormalSteps.last h.board hgain1 h.noFour h.size big
  domain := domains h.board h.noFour h.six h.pack h.size
  five := FormalSteps.five h.board h.noFour h.pack h.size
  six := FormalSteps.six h.board h.noFour h.six h.pack h.size
  together _ := FormalSteps.together h.board h.noFour h.six h.pack h.size
  small sm := (small_equality h.board h.noFour h.size sm).le
  noneSix := fun h => by omega
  oneSix := fun h => by omega
  excludeFive := fun h => by omega
  pathMin _ _ := by omega
  pathMax _ _ := by omega
  four := fun h => by omega
  three := fun h => by omega
end
end FormalSteps
end
section
namespace FormalLayers
def low (n : ℕ) : ℕ :=
  max 2 (n / 2 - if n ≤ 45 then 5 else if n ≤ 80 then 10 else 13)
def high (n : ℕ) : ℕ := (n+1)/2+1
def lengths (n : ℕ) : List ℕ := List.range' (low n) (high n+1-low n)
def cuts (n : ℕ) : List ℕ := List.range' (low n) (n+1-2*low n)
def restorations (n s t r i : ℕ) : ℕ :=
  if t ≤ i ∧ r+i+2 ≤ s+t then binom (2-t) (i-t) * binom (n+t-2-2*r) (s+t-r-i-2)
  else 0
def momentTerms (n t r s : ℕ) : C :=
  [0,1,2].filterMap fun i =>
    let count := restorations n s t r i
    if count = 0 then none
    else some (e (.moment s i) (-↑(pairs n * 4^r * count)) (2^n))
def edgeTerms (n r k : ℕ) : C :=
  if r+1 ≤ k ∧ k+r+1 ≤ n then
    let num : ℤ := ↑(4^r * binom (n-2*r-2) (k-r-1))
    let den := binom (n-2) (k-1)
    (if 2*k ≤ n then [e (.complement k) (-num) den] else []) ++
    (if low n < k then [e (.deletion k) (r*num) den] else [])
  else []
def exchangeTerms (n t r : ℕ) : C :=
  [e (.rank t r) (-1)] ++
  (lengths n).flatMap (momentTerms n t r) ++
  (if t = 0 then (cuts n).flatMap (edgeTerms n r) else [])
def exchangeBlocks (n : ℕ) : List Part :=
  (ranks n).map fun z => .scalar (.exchange z.1 z.2) (exchangeTerms n z.1 z.2)
def uTerms (n s : ℕ) : C :=
  [e (.support s) (-1)] ++
  (if low n ≤ n-s ∧ n-s ≤ high n then
    [e (.opposite (min s (n-s))) (if 2*s = n then 2 else 1)] else []) ++
  (if 2*s = n then [e .middle 2] else []) ++
  (if low n < s then [e (.growth s) (-1)] else []) ++
  (if s < high n then [e (.growth (s+1)) 1] else [])
def qTerms (n k : ℕ) : C :=
  [e (.complement (min k (n-k))) (if 2*k = n then -2 else -1)] ++
  (if k < high n then
    [e (.uses (k+1)) (-↑(n * binom (n-1) (k-1) * (n-k))) (2^n)] else []) ++
  (if low n < k then [e (.deletion k) ↑(k-1)] else []) ++
  (if k < n-low n then [e (.deletion (k+1)) (-(k : ℤ))] else [])
def vacancyBlocks (n s : ℕ) : List Part :=
  if low n < s then
    (List.range' 1 (n-s+1)).map fun x =>
      .scalar (.vacancy s x) [e (.vacant s x) n, e (.growth s) 1, e (.uses s) ↑(n*x)]
  else []
def tailTerms (n s x y : ℕ) : C :=
  (if n = 7 ∧ s = 4 ∧ 3 ≤ x then [e .tail7x (-1)] else []) ++
  (if n = 7 ∧ s = 4 ∧ 3 ≤ y then [e .tail7y (-1)] else []) ++
  (if n = 10 ∧ s = 5 ∧ 4 ≤ x then [e .tail10a (-1)] else []) ++
  (if n = 10 ∧ s = 5 ∧ 3 ≤ x ∧ 1 ≤ y then [e .tail10b (-1)] else []) ++
  (if n = 10 ∧ s = 6 ∧ 4 ≤ x then [e .tail10c (-1)] else []) ++
  (if n = 12 ∧ s = 6 ∧ 4 ≤ x then [e .tail12 (-1)] else [])
def zConst (n s x y : ℕ) : C :=
  [e (.support s) 1, e (.plain s) x, e (.moment s 0) (pairs x)] ++
  (if low n < s ∧ 1 ≤ x then
    [e (.vacant s x) (↑(x+(s-2)) - (n : ℤ) + if 2 ≤ x+y then 1 else 0)]
   else [])
def zSingle (n s x y : ℕ) : Part :=
  .scalar (.Z s x y) (zConst n s x y ++
    [e (.triple s) y, e (.moment s 1) ↑(x*y), e (.moment s 2) (pairs y)] ++
    tailTerms n s x y)
def zRun (n s x start count : ℕ) : Part :=
  .run start count (.Z s x) (zConst n s x start)
    [e (.triple s) 1, e (.moment s 1) x] [e (.moment s 2) 1 2]
def zSlice (n s x : ℕ) : List Part :=
  let first := if x = 0 then 1 else 0
  let count := n+1-x-first
  if n = 7 ∨ n = 10 ∨ n = 12 then
    (List.range' first count).map (zSingle n s x)
  else if x = 1 then [zSingle n s x 0, zRun n s x 1 (n-x)]
  else [zRun n s x first count]
def zBlocks (n s : ℕ) : List Part :=
  if s = 2 then [zSingle n s 1 0]
  else (List.range (n-s+2)).flatMap (zSlice n s)
def layerBlocks (n s : ℕ) : List Part :=
  .scalar (.U s) (uTerms n s) :: (vacancyBlocks n s ++ zBlocks n s)
def layerConstant (n s : ℕ) : C :=
  let N : ℕ := 2^n
  let h := s-2
  let opp : ℤ := ↑(binom n s) + 1 - (N : ℤ)
  [e (.plain s) (-↑(n * binom (n-1) h)) N] ++
  (if 1 ≤ h then [e (.triple s) (-↑(n * binom (n-1) (h-1))) N] else []) ++
  (if s ≤ n-s ∧ n-s ≤ high n then [e (.opposite s) opp N] else []) ++
  (if 2*s = n then [e .middle (opp+1) N] else []) ++
  (if low n < s then [e (.growth s) (binom (n-1) h) N] else [])
def constants (n : ℕ) : C :=
  profileConstant n ++ (lengths n).flatMap (layerConstant n) ++
  ((cuts n).filter fun k => decide (2*k ≤ n)).map fun k => e (.complement k) 1
def matrix (n : ℕ) : System Row Var :=
  ⟨Row.eqn, constants n, profileBlocks n ++ exchangeBlocks n ++
    (lengths n).flatMap (layerBlocks n) ++ (cuts n).map fun k => .scalar (.q k) (qTerms n k)⟩
def Profile (n : ℕ) (x : Var → ℝ) : Prop := (matrix n).Feasible x
theorem of_score (n : ℕ) (w : Row → ℤ) (hp : 0 < (matrix n).score w) :
    ∀ x, ¬Profile n x := (matrix n).refute w hp
end FormalLayers
end
section
namespace FormalLayers
open Finset
variable {n s k t r : ℕ}
lemma ranks_iff :
    (t,r) ∈ (ranks n).toFinset ↔ t ≤ 2 ∧ 1 ≤ r ∧ 2*r+2 ≤ n+t := by
  simp only [List.mem_toFinset,ranks,List.mem_flatMap,List.mem_cons,List.not_mem_nil,
    or_false,List.mem_map,Prod.mk.injEq,List.mem_range'_1]
  constructor
  · rintro ⟨t',ht,r',hr,rfl,rfl⟩
    omega
  · rintro ⟨ht,hr,k⟩
    exact ⟨t,by omega,r,by omega,rfl,rfl⟩
lemma ranks_nodup (n : ℕ) : (ranks n).Nodup := by
  rw [ranks,List.nodup_flatMap]
  constructor
  · intro t _
    exact List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) (List.nodup_range' ..)
  · refine List.Pairwise.imp_of_mem ?_ (show ([0,1,2]:List ℕ).Nodup by decide)
    intro t u _ _ hne x hx hx'
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,he⟩ := List.mem_map.mp hx'
    exact hne (Prod.mk.inj he).1.symm
abbrev lengthSet (n : ℕ) := (lengths n).toFinset
abbrev cutSet (n : ℕ) := (cuts n).toFinset
abbrev above (n : ℕ) := (lengthSet n).filter (low n < ·)
abbrev firstHalf (n : ℕ) := (lengthSet n).filter (fun s => s ≤ n-s ∧ n-s ≤ high n)
abbrev cutHalf (n : ℕ) := (cutSet n).filter (fun k => 2*k ≤ n)
abbrev afterCut (n : ℕ) := (cutSet n).filter (low n < ·)
abbrev xSet (n s : ℕ) := (List.range' 1 (n-s+1)).toFinset
lemma low_ge (n : ℕ) : 2 ≤ low n := le_max_left ..
lemma indices_le (hn : 6 ≤ n) :
    low n < high n ∧ high n ≤ n - low n + 1 ∧ n-low n+1 < n := by
  unfold low high
  split_ifs <;> omega
lemma length_iff : s ∈ lengthSet n ↔ low n ≤ s ∧ s ≤ high n := by
  simp only [lengthSet,lengths,List.mem_toFinset,List.mem_range'_1]
  omega
lemma cut_iff : k ∈ cutSet n ↔ low n ≤ k ∧ k ≤ n-low n := by
  simp only [cutSet,cuts,List.mem_toFinset,List.mem_range'_1]
  have h := low_ge n
  omega
lemma above_iff : s ∈ above n ↔ low n < s ∧ s ≤ high n := by
  rw [above,mem_filter,length_iff]
  omega
lemma cutHalf_iff : k ∈ cutHalf n ↔ low n ≤ k ∧ 2*k ≤ n := by
  rw [cutHalf,mem_filter,cut_iff]
  omega
lemma firstHalf_iff : s ∈ firstHalf n ↔
    low n ≤ s ∧ s ≤ n-s ∧ n-s ≤ high n := by
  rw [firstHalf,mem_filter,length_iff]
  omega
lemma afterCut_iff : k ∈ afterCut n ↔ low n < k ∧ k ≤ n-low n := by
  rw [afterCut,mem_filter,cut_iff]
  omega
lemma xSet_iff : k ∈ xSet n s ↔ 1 ≤ k ∧ k ≤ n-s+1 := by
  simp only [xSet,List.mem_toFinset,List.mem_range'_1]
  omega
lemma length_bounds (hn : 6 ≤ n) (hs : s ∈ lengthSet n) : 2 ≤ s ∧ s ≤ n := by
  rw [length_iff] at hs
  have hh := indices_le hn
  have hl := low_ge n
  omega
lemma cut_bounds (hn : 6 ≤ n) (hk : k ∈ cutSet n) : 2 ≤ k ∧ k ≤ n-2 := by
  rw [cut_iff] at hk
  have hl := low_ge n
  omega
end FormalLayers
end
section
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A U V S : Finset G} {a b z : G} {s k h : ℕ}
def N (n : ℕ) : ℝ := (2:ℝ)^n
lemma N_pos (n : ℕ) : 0 < N n := by unfold N; positivity
def ordinary (A : Finset G) (s : ℕ) : Finset G :=
  (A.powersetCard s).image (fun S => S.val.sum)
def plain (A : Finset G) (s : ℕ) (z : G) : Finset G :=
  pivots A (z,s)
def triple (A : Finset G) (s : ℕ) (z : G) : Finset G :=
  A.filter fun b => ∃ V : Finset G, V ⊆ A ∧ b ∈ V ∧ dblStamp b V = (z,s)
def unused (A : Finset G) (s : ℕ) (z : G) : Finset G :=
  A.filter fun a => ¬ Used A a (z,s)
def used (A : Finset G) (s : ℕ) (z : G) : Finset G :=
  A.filter fun a => Used A a (z,s)
def unusedNum (A : Finset G) (k : ℕ) : ℕ :=
  ∑ S ∈ A.powersetCard k, ∑ b ∈ S, (unused A (k+1) (stamp S b).1).card
def sampleSize (n k : ℕ) : ℕ := n * (n-1) * (n-2).choose (k-1)
def qValue (A : Finset G) (k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k < A.card then (unusedNum A k : ℝ) / sampleSize A.card k else 0
variable [Fintype G]
def sums (A : Finset G) (s : ℕ) : Finset G :=
  univ.filter fun z => ∃ w : Multiset G, FormalCuts.Supported A w ∧ wordVal w = (z,s)
def repeated (A : Finset G) (s : ℕ) : Finset G := sums A s \ ordinary A s
def bucket (A : Finset G) (s x y : ℕ) : Finset G :=
  (repeated A s).filter fun z => (plain A s z).card = x ∧ (triple A s z).card = y
def vacancyNum (A : Finset G) (s x : ℕ) : ℕ :=
  ∑ z ∈ repeated A s with (plain A s z).card = x, (unused A s z).card
def uValue (A : Finset G) (s : ℕ) : ℝ :=
  ((repeated A s).card : ℝ) / N A.card
def zValue (A : Finset G) (s x y : ℕ) : ℝ :=
  ((bucket A s x y).card : ℝ) / N A.card
def vValue (A : Finset G) (s x : ℕ) : ℝ :=
  (vacancyNum A s x : ℝ) / (A.card * N A.card)
def withLayers (A : Finset G) (x : Var → ℝ) : Var → ℝ
  | .exchange t r => exchangeMass A t r
  | .U s => uValue A s
  | .q k => qValue A k
  | .vacancy s i => vValue A s i
  | .Z s i j => zValue A s i j
  | v => x v
omit [Fintype G] in
lemma ordinary_iff : z ∈ ordinary A s ↔ ∃ U ⊆ A, U.card = s ∧ U.val.sum = z := by
  simp only [ordinary,mem_image,mem_powersetCard]
  exact ⟨fun ⟨u,⟨h,k⟩,e⟩ => ⟨u,h,k,e⟩,fun ⟨u,h,k,e⟩ => ⟨u,⟨h,k⟩,e⟩⟩
omit [Fintype G] [DecidableEq G] in
lemma wordVal_subset (hs : S.card = s) (hz : S.val.sum = z) : wordVal S.val = (z,s) :=
  Prod.ext hz hs
omit [Fintype G] in
lemma ordinary_card (hv : UniqueSums A) (s : ℕ) :
    (ordinary A s).card = A.card.choose s := by
  unfold ordinary
  rw [card_image_of_injOn,card_powersetCard]
  intro U hu V hv' he
  obtain ⟨hU,hUc⟩ := mem_powersetCard.mp hu
  obtain ⟨hV,hVc⟩ := mem_powersetCard.mp hv'
  exact same_subset hv hU hV (Prod.ext he (hUc.trans hVc.symm))
omit [DecidableEq G] in
lemma sums_iff : z ∈ sums A s ↔
    ∃ w : Multiset G, FormalCuts.Supported A w ∧ wordVal w = (z,s) := by
  simp [sums]
lemma ordinary_subset (A : Finset G) (s : ℕ) : ordinary A s ⊆ sums A s := by
  intro z hz
  obtain ⟨U,hu,hc,e⟩ := ordinary_iff.mp hz
  exact sums_iff.mpr ⟨U.val, FormalCuts.Supported.of_sub hu, wordVal_subset hc e⟩
theorem repeated_iff (hv : UniqueSums A) :
    z ∈ repeated A s ↔
    ∃ w : Multiset G, FormalCuts.Supported A w ∧ ¬w.Nodup ∧ wordVal w = (z,s) := by
  constructor
  · intro hz
    obtain ⟨hz,ho⟩ := mem_sdiff.mp hz
    obtain ⟨w,hw,he⟩ := sums_iff.mp hz
    refine ⟨w,hw,fun h => ho ?_,he⟩
    exact ordinary_iff.mpr ⟨⟨w,h⟩,fun {_} hx => hw _ hx,
      congrArg Prod.snd he,congrArg Prod.fst he⟩
  · rintro ⟨w,hw,hd,he⟩
    refine mem_sdiff.mpr ⟨sums_iff.mpr ⟨w,hw,he⟩,fun ho => hd ?_⟩
    obtain ⟨U,hu,hc,e⟩ := ordinary_iff.mp ho
    have eq := hv (val_le_iff.mpr hu) hw ((wordVal_subset hc e).trans he.symm)
    exact eq ▸ U.nodup
theorem layer_card (hv : UniqueSums A) (s : ℕ) :
    (sums A s).card = A.card.choose s + (repeated A s).card := by
  rw [← ordinary_card hv s,add_comm]
  exact (card_sdiff_add_card_eq_card (ordinary_subset A s)).symm
lemma repeated_disjoint (hv : UniqueSums A) (hs : s ≤ A.card) :
    Disjoint (repeated A s) ((sums A (A.card-s)).image (A.val.sum - ·)) := by
  refine disjoint_left.mpr ?_
  intro z hz hw
  obtain ⟨v,hvA,hd,hv'⟩ := (repeated_iff hv).mp hz
  obtain ⟨y,hy,hyz⟩ := mem_image.mp hw
  obtain ⟨w,hwA,hw'⟩ := sums_iff.mp hy
  have eq : wordVal A.val = wordVal (v+w) := by
    rw [val_add_word,hv',hw',← hyz]
    exact Prod.ext (sub_add_cancel _ _).symm (Nat.add_sub_of_le hs).symm
  have hh := hv le_rfl (hvA.add hwA) eq
  exact hd (Multiset.nodup_of_le (hh.symm ▸ Multiset.le_add_right v w) A.nodup)
theorem opposite_card (hv : UniqueSums A) (hs : s ≤ A.card) :
    (repeated A s).card + (repeated A (A.card-s)).card + A.card.choose s ≤ Fintype.card G := by
  have hh := card_le_univ
    (repeated A s ∪ (sums A (A.card-s)).image (A.val.sum - ·))
  have hi : Function.Injective (fun y => A.val.sum - y) := fun _ _ he => sub_right_injective he
  rw [card_union_of_disjoint (repeated_disjoint hv hs),card_image_of_injective _ hi,
    layer_card hv, Nat.choose_symm hs] at hh
  omega
theorem middle_card (hv : UniqueSums A) (hm : Fintype.card G < 2^A.card)
    (hs : 2*s = A.card) (hpos : 0 < s) :
    2*(repeated A s).card + A.card.choose s + 1 < 2^A.card := by
  have h := (opposite_card hv (show s ≤ A.card by omega)).trans_lt hm
  rw [show A.card-s = s by omega] at h
  obtain ⟨k,hk⟩ : 2 ∣ A.card.choose s := by
    rw [← hs]
    exact Nat.two_dvd_centralBinom_of_one_le hpos
  have he : 2 ∣ (2:ℕ)^A.card := dvd_pow_self 2 (by omega)
  obtain ⟨t,ht⟩ := he
  omega
end
end FormalLayers
end
section
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A U V S : Finset G} {a b z : G} {s k h : ℕ}
def labels (A : Finset G) (s : ℕ) (z : G) := plain A s z ∪ triple A s z
omit [DecidableEq G] in
lemma card_mask (he : dblStamp b U = (z,s)) : U.card + 2 = s :=
  congrArg Prod.snd he
omit [DecidableEq G] in
lemma unique_mask (hv : UniqueSums A) (hu : U ⊆ A) (hv' : V ⊆ A)
    (he : dblStamp b U = dblStamp b V) : U = V :=
  same_subset hv hu hv' (add_right_cancel he)
omit [DecidableEq G] in
lemma unique_label (hd : Doubling A) (hb : b ∈ A) (ha : a ∈ A)
    (he : dblStamp b U = dblStamp a U) : b = a :=
  hd b hb a ha (congrArg Prod.fst (add_left_cancel he))
lemma plain_iff : b ∈ plain A s z ↔
    b ∈ A ∧ ∃ U : Finset G, U ⊆ A ∧ b ∉ U ∧ dblStamp b U = (z,s) := by
  constructor
  · intro hb
    obtain ⟨hb,S,hs,hb',e⟩ := mem_filter.mp hb
    exact ⟨hb,S.erase b,(erase_subset ..).trans hs,notMem_erase b S,
      (stamp_to_dblStamp hb').symm.trans e⟩
  · rintro ⟨hb,U,hu,hb',e⟩
    refine mem_filter.mpr ⟨hb,insert b U,insert_subset hb hu,mem_insert_self ..,?_⟩
    rwa [stamp_to_dblStamp (mem_insert_self ..),erase_insert hb']
lemma triple_iff : b ∈ triple A s z ↔
    b ∈ A ∧ ∃ U : Finset G, U ⊆ A ∧ b ∈ U ∧ dblStamp b U = (z,s) := mem_filter
lemma labels_iff : b ∈ labels A s z ↔
    b ∈ A ∧ ∃ U : Finset G, U ⊆ A ∧ dblStamp b U = (z,s) := by
  rw [labels,mem_union,plain_iff,triple_iff]
  constructor
  · rintro (⟨hb,U,hu,_,e⟩ | ⟨hb,U,hu,_,e⟩) <;> exact ⟨hb,U,hu,e⟩
  · rintro ⟨hb,U,hu,e⟩
    by_cases h : b ∈ U
    · exact .inr ⟨hb,U,hu,h,e⟩
    · exact .inl ⟨hb,U,hu,h,e⟩
lemma triple_mask_iff (hv : UniqueSums A) (hb : b ∈ A) (hu : U ⊆ A)
    (he : dblStamp b U = (z,s)) : b ∈ triple A s z ↔ b ∈ U := by
  constructor
  · intro hx
    obtain ⟨_,V,hv',hb',e⟩ := triple_iff.mp hx
    exact unique_mask hv hv' hu (e.trans he.symm) ▸ hb'
  · exact fun h => triple_iff.mpr ⟨hb,U,hu,h,he⟩
lemma plain_mask_iff (hv : UniqueSums A) (hb : b ∈ A) (hu : U ⊆ A)
    (he : dblStamp b U = (z,s)) : b ∈ plain A s z ↔ b ∉ U := by
  constructor
  · intro hx
    obtain ⟨_,V,hv',hb',e⟩ := plain_iff.mp hx
    exact unique_mask hv hv' hu (e.trans he.symm) ▸ hb'
  · exact fun h => plain_iff.mpr ⟨hb,U,hu,h,he⟩
lemma labels_disjoint (hv : UniqueSums A) (s : ℕ) (z : G) :
    Disjoint (plain A s z) (triple A s z) := by
  refine disjoint_left.mpr fun b hp ht => ?_
  obtain ⟨hb,U,hu,hout,e⟩ := plain_iff.mp hp
  exact hout ((triple_mask_iff hv hb hu e).mp ht)
lemma labels_subset (A : Finset G) (s : ℕ) (z : G) : labels A s z ⊆ A :=
  fun _ hb => (labels_iff.mp hb).1
lemma labels_card (hv : UniqueSums A) (s : ℕ) (z : G) :
    (labels A s z).card = (plain A s z).card + (triple A s z).card :=
  card_union_of_disjoint (labels_disjoint hv s z)
lemma labels_bound (hv : UniqueSums A) (s : ℕ) (z : G) :
    (plain A s z).card + (triple A s z).card ≤ A.card := by
  rw [← labels_card hv]
  exact card_le_card (labels_subset ..)
lemma plain_disjoint_mask (hv : UniqueSums A) (hb : b ∈ A) (hu : U ⊆ A)
    (he : dblStamp b U = (z,s)) : Disjoint (plain A s z) U := by
  refine disjoint_left.mpr fun a ha => ?_
  obtain ⟨ha,V,hv',hout,e⟩ := plain_iff.mp ha
  exact avoids_plain hv ha hb hv' hu hout (e.trans he.symm)
omit [DecidableEq G] in
lemma used_iff_explicit : b ∈ used A s z ↔ b ∈ A ∧ Used A b (z,s) := mem_filter
lemma mask_used (hb : b ∈ A) (hu : U ⊆ A) (he : dblStamp b U = (z,s)) :
    U ⊆ used A s z := by
  intro a ha
  refine mem_filter.mpr ⟨hu ha,?_⟩
  rw [← he, ← wordVal_double]
  exact used_of_mem (((FormalCuts.Supported.of_sub hu).cons hb).cons hb) (by simp [ha])
lemma labels_used (A : Finset G) (s : ℕ) (z : G) : labels A s z ⊆ used A s z := by
  intro b hb
  obtain ⟨hb,U,hu,e⟩ := labels_iff.mp hb
  exact mem_filter.mpr ⟨hb,b ::ₘ U.val,(FormalCuts.Supported.of_sub hu).cons hb,
    (wordVal_double b U).trans e⟩
omit [DecidableEq G] in
lemma used_unused (A : Finset G) (s : ℕ) (z : G) :
    (used A s z).card + (unused A s z).card = A.card :=
  card_filter_add_card_filter_not ..
omit [DecidableEq G] in
lemma distinct_masks (hd : Doubling A)
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b)
    (he : dblStamp a U = dblStamp b V) : U ≠ V := by
  rintro rfl
  exact hne (unique_label hd ha hb he)
lemma small_pivots (hd : Doubling A) (z : G)
    (h : (labels A 2 z).Nonempty) :
    (plain A 2 z).card = 1 ∧ (triple A 2 z).card = 0 := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨hb,U,hu,e⟩ := labels_iff.mp hb
  have hU := card_mask e
  have eU : U = ∅ := card_eq_zero.mp (by omega)
  have he : plain A 2 z = {b} := by
    ext a
    rw [mem_singleton]
    constructor
    · intro ha
      obtain ⟨ha,V,_,_,e'⟩ := plain_iff.mp ha
      have hV := card_mask e'
      have eV : V = ∅ := card_eq_zero.mp (by omega)
      rw [eV,← eU] at e'
      exact unique_label hd ha hb (e'.trans e.symm)
    · rintro rfl
      exact plain_iff.mpr ⟨hb,U,hu,by simp [eU],e⟩
  refine ⟨by rw [he,card_singleton], card_eq_zero.mpr ?_⟩
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨_,V,_,ha,e'⟩ := triple_iff.mp ha
  have hV := card_mask e'
  exact (Nat.not_lt_of_ge (show V.card ≤ 0 by omega)) (card_pos.mpr ⟨a,ha⟩)
lemma many_used (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (h : (labels A s z).Nonempty) :
    (plain A s z).card + (s-2) + (if 2 ≤ (labels A s z).card then 1 else 0)
      ≤ (used A s z).card := by
  have hpu : plain A s z ⊆ used A s z := subset_union_left.trans (labels_used ..)
  split
  · rename_i htwo
    obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp htwo
    obtain ⟨ha,U,hu,e⟩ := labels_iff.mp ha
    obtain ⟨hb,V,hv',f⟩ := labels_iff.mp hb
    have neq := distinct_masks hd ha hb hne (e.trans f.symm)
    have hU := card_mask e
    have hV := card_mask f
    have hlt : U.card < (U ∪ V).card := by
      by_contra! hle
      have eq := eq_of_subset_of_card_le (subset_union_left (s₁:=U) (s₂:=V)) hle
      have eq' := eq_of_subset_of_card_le (subset_union_right (s₁:=U) (s₂:=V))
        (show (U ∪ V).card ≤ V.card by omega)
      exact neq (eq.trans eq'.symm)
    have hh := card_le_card (union_subset hpu (union_subset (mask_used ha hu e) (mask_used hb hv' f)))
    rw [card_union_of_disjoint (disjoint_union_right.mpr
      ⟨plain_disjoint_mask hv ha hu e,plain_disjoint_mask hv hb hv' f⟩)] at hh
    omega
  · obtain ⟨a,ha⟩ := h
    obtain ⟨ha,U,hu,e⟩ := labels_iff.mp ha
    have hh := card_le_card (union_subset hpu (mask_used ha hu e))
    rw [card_union_of_disjoint (plain_disjoint_mask hv ha hu e)] at hh
    have hU := card_mask e
    omega
lemma bound_plain (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (z : G) :
    (plain A s z).card ≤ A.card-s+1 := by
  by_cases hx : 2 ≤ (plain A s z).card
  · have hh : 2 ≤ (labels A s z).card := by rw [labels_card hv]; omega
    have hu := many_used hv hd hs (card_pos.mp (show 0 < (labels A s z).card by omega))
    rw [if_pos hh] at hu
    have hA := used_unused A s z
    omega
  · omega
variable [Fintype G]
lemma repeated_of_mask (hv : UniqueSums A) (hb : b ∈ A) (hu : U ⊆ A)
    (he : dblStamp b U = (z,s)) : z ∈ repeated A s := by
  refine (repeated_iff hv).mpr ⟨b ::ₘ b ::ₘ U.val, ((FormalCuts.Supported.of_sub hu).cons hb).cons hb,
    fun h => (Multiset.nodup_cons.mp h).1 (Multiset.mem_cons_self ..),?_⟩
  exact (wordVal_double b U).trans he
end
end FormalLayers
end
section
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G]
variable {A B C P Q U V : Finset G} {a b : G} {s i r t : ℕ}
lemma split_partition (hu : U ⊆ A ∩ B) (hv : V ⊆ A\B) :
    U ∪ V ⊆ A ∧ (U ∪ V) ∩ B = U ∧ (U ∪ V)\B = V := by
  refine ⟨union_subset (hu.trans inter_subset_left) (hv.trans sdiff_subset), ?_, ?_⟩
  · ext x
    rw [mem_inter,mem_union]
    have h₁ : x ∈ U → x ∈ B := fun h => (mem_inter.mp (hu h)).2
    have h₂ : x ∈ V → x ∉ B := fun h => (mem_sdiff.mp (hv h)).2
    tauto
  · ext x
    rw [mem_sdiff,mem_union]
    have h₁ : x ∈ U → x ∈ B := fun h => (mem_inter.mp (hu h)).2
    have h₂ : x ∈ V → x ∉ B := fun h => (mem_sdiff.mp (hv h)).2
    tauto
lemma restore_partition (A B : Finset G) (s i r t : ℕ) :
    (A.powerset.filter fun C => r+C.card+2 = s ∧ t+(C ∩ B).card = i).card =
      if t ≤ i ∧ r+i+2 ≤ s+t then
        (A∩B).card.choose (i-t) * (A\B).card.choose (s+t-r-i-2)
      else 0 := by
  split
  · rename_i h
    rw [← card_powersetCard,← card_powersetCard,← card_product]
    refine card_bij' (fun C _ => (C∩B,C\B)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro C hC
      obtain ⟨hc,he,hf⟩ := mem_filter.mp hC
      have hh := card_sdiff_add_card_inter C B
      have hc' := mem_powerset.mp hc
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_inter hc' Subset.rfl,
        by dsimp only; omega⟩,
        mem_powersetCard.mpr ⟨sdiff_subset_sdiff hc' Subset.rfl,by dsimp only; omega⟩⟩
    · rintro ⟨U,V⟩ hp
      obtain ⟨⟨hu,heu⟩,⟨hv,hev⟩⟩ := (mem_product.trans (and_congr mem_powersetCard
        mem_powersetCard)).mp hp
      obtain ⟨hs,h₁,h₂⟩ := split_partition hu hv
      have hh := card_sdiff_add_card_inter (U∪V) B
      rw [h₁,h₂] at hh
      refine mem_filter.mpr ⟨mem_powerset.mpr hs,by dsimp only at *; omega,?_⟩
      change t + ((U ∪ V) ∩ B).card = i
      rw [h₁]
      omega
    · intro C _
      exact (union_comm _ _).trans (sdiff_union_inter ..)
    · rintro ⟨U,V⟩ hp
      obtain ⟨hu,hv⟩ := mem_product.mp hp
      obtain ⟨_,h₁,h₂⟩ := split_partition (mem_powersetCard.mp hu).1 (mem_powersetCard.mp hv).1
      exact Prod.ext h₁ h₂
  · rename_i h
    apply card_eq_zero.mpr
    refine eq_empty_of_forall_notMem fun C hC => ?_
    obtain ⟨_,he,hf⟩ := mem_filter.mp hC
    have hh := card_sdiff_add_card_inter C B
    omega
lemma pair_inter_card (hne : a ≠ b) (C : Finset G) :
    (C ∩ {b,a}).card = (if b ∈ C then 1 else 0) + (if a ∈ C then 1 else 0) := by
  by_cases h : b ∈ C
  · rw [inter_insert_of_mem h,card_insert_of_notMem (by simp [hne.symm])]
    by_cases k : a ∈ C <;> simp [h,k]
  · rw [inter_insert_of_notMem h]
    by_cases k : a ∈ C <;> simp [h,k]
def restored (A : Finset G) (b a : G) (P Q : Finset G) (s i : ℕ) : Finset (Finset G) :=
  (A\(P∪Q)).powerset.filter fun C =>
    P.card + C.card + 2 = s ∧ rowType b a P Q + (C ∩ {b,a}).card = i
lemma mem_restored :
    C ∈ restored A b a P Q s i ↔ C ⊆ A ∧ Disjoint P C ∧ Disjoint Q C ∧
      P.card+C.card+2 = s ∧ rowType b a P Q + (C ∩ {b,a}).card = i := by
  rw [restored,mem_filter,mem_powerset]
  have hh : C ⊆ A\(P∪Q) ↔ C ⊆ A ∧ Disjoint P C ∧ Disjoint Q C := by
    constructor
    · intro h
      exact ⟨h.trans sdiff_subset, disjoint_left.mpr fun _ hp hc =>
        (mem_sdiff.mp (h hc)).2 (mem_union.mpr (.inl hp)), disjoint_left.mpr fun _ hq hc =>
        (mem_sdiff.mp (h hc)).2 (mem_union.mpr (.inr hq))⟩
    · rintro ⟨h,hp,hq⟩ x hx
      exact mem_sdiff.mpr ⟨h hx,fun hy => (mem_union.mp hy).elim
        (fun k => disjoint_left.mp hp k hx) (fun k => disjoint_left.mp hq k hx)⟩
  rw [hh]
  tauto
lemma rowType_union (b a : G) (hne : a ≠ b) (hp : Disjoint P C) (hq : Disjoint Q C) :
    rowType b a (P ∪ C) (Q ∪ C) = rowType b a P Q + (C ∩ {b,a}).card := by
  rw [pair_inter_card hne]
  have hb' : b ∈ P → b ∉ C := fun h => disjoint_left.mp hp h
  have ha' : a ∈ Q → a ∉ C := fun h => disjoint_left.mp hq h
  simp only [rowType,mem_union]
  split_ifs <;> first | omega | tauto
variable [AddCommGroup G]
lemma FullRow.restore_sizes (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    ((A\(P∪Q)) ∩ {b,a}).card = 2-rowType b a P Q ∧
    ((A\(P∪Q))\{b,a}).card = A.card+rowType b a P Q-2-2*P.card := by
  have e : (A\(P∪Q))\{b,a} = A\(insert b P ∪ insert a Q) := by
    ext x
    simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
    tauto
  have hp := card_sdiff_add_card_eq_card
    (union_subset (insert_subset hb h.pos) (insert_subset ha h.neg))
  rw [card_union_of_disjoint (h.pinned hv hb ha hne)] at hp
  have hu := card_sdiff_add_card_eq_card (union_subset h.pos h.neg)
  rw [card_union_of_disjoint h.disj] at hu
  have hh := card_sdiff_add_card_inter (A\(P∪Q)) {b,a}
  rw [e] at hh ⊢
  have h₁ := card_insert_indicator b P
  have h₂ := card_insert_indicator a Q
  have h₃ := h.balanced
  unfold rowType
  omega
theorem restored_card (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) (s i : ℕ) :
    (restored A b a P Q s i).card = restorations A.card s (rowType b a P Q) P.card i := by
  obtain ⟨h₁,h₂⟩ := h.restore_sizes hv hb ha hne
  rw [restored,restore_partition,h₁,h₂,restorations]
  simp only [binom_eq_choose]
end
end FormalLayers
end
section
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G]
variable {A C P Q U V : Finset G} {z a b : G} {s i : ℕ}
abbrev MaskParts (G : Type*) := Σ _ : Finset G × Finset G, Finset G
def splitParts (U V : Finset G) : MaskParts G := ⟨(U\V,V\U),U∩V⟩
lemma splitParts_left (hd : Disjoint P Q) (hc : Disjoint P C) :
    (P∪C)\(Q∪C) = P := by
  ext x
  simp only [mem_sdiff,mem_union]
  have h₁ : x ∈ P → x ∉ Q := fun h => disjoint_left.mp hd h
  have h₂ : x ∈ P → x ∉ C := fun h => disjoint_left.mp hc h
  tauto
lemma splitParts_rev (hd : Disjoint P Q) (hp : Disjoint P C) (hq : Disjoint Q C) :
    splitParts (P∪C) (Q∪C) = ⟨(P,Q),C⟩ := by
  have eq : (P∪C)∩(Q∪C) = C := by
    ext x
    simp only [mem_inter,mem_union]
    have h₁ : x ∈ P → x ∉ Q := fun h => disjoint_left.mp hd h
    tauto
  rw [splitParts,splitParts_left hd hp,splitParts_left hd.symm hq,eq]
variable [AddCommGroup G]
def witnesses (A : Finset G) (b a : G) (s i : ℕ) : Finset (MaskParts G) :=
  (full A b a).sigma (fun m => restored A b a m.1 m.2 s i)
lemma mem_witnesses :
    (⟨(P,Q),C⟩ : MaskParts G) ∈ witnesses A b a s i ↔
      FullRow A b a P Q ∧ C ⊆ A ∧ Disjoint P C ∧ Disjoint Q C ∧
        P.card + C.card + 2 = s ∧ rowType b a P Q + (C∩{b,a}).card = i := by
  simp only [witnesses,mem_sigma,mem_full,mem_restored]
lemma splitParts_mem (hne : a ≠ b) (hu : U ⊆ A) (hv' : V ⊆ A)
    (he : dblStamp b U = (z,s)) (hf : dblStamp a V = (z,s))
    (hi : rowType b a U V = i) :
    splitParts U V ∈ witnesses A b a s i := by
  have h₁ : Disjoint (U\V) (U∩V) := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_inter.mp h').2
  have h₂ : Disjoint (V\U) (U∩V) := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_inter.mp h').1
  have h := rowType_union b a hne h₁ h₂
  rw [sdiff_union_inter,inter_comm U V,sdiff_union_inter,inter_comm V U] at h
  apply mem_witnesses.mpr
  refine ⟨⟨sdiff_subset.trans hu,sdiff_subset.trans hv',?_,cancel_masks (he.trans hf.symm)⟩,
    inter_subset_left.trans hu,h₁,h₂,?_,h.symm.trans hi⟩
  · exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  · rw [card_sdiff_add_card_inter]
    exact card_mask he
lemma FullRow.restore_equal (h : FullRow A b a P Q) (hp : Disjoint P C)
    (hq : Disjoint Q C) :
    dblStamp b (P∪C) = dblStamp a (Q∪C) := by
  have e₁ := val_complement (A:=P∪C) (S:=C) subset_union_right
  have e₂ := val_complement (A:=Q∪C) (S:=C) subset_union_right
  rw [union_sdiff_cancel_right hp] at e₁
  rw [union_sdiff_cancel_right hq] at e₂
  unfold dblStamp
  rw [← e₁,← e₂,add_right_comm,add_right_comm _ _ (a+a,2)]
  exact congrArg (· + wordVal C.val) h.equal
def toSum (b : G) (p : MaskParts G) : G := (dblStamp b (p.1.1 ∪ p.2)).1
lemma witness_masks {p : MaskParts G} (h : p ∈ witnesses A b a s i) :
    p.1.1 ∪ p.2 ⊆ A ∧ p.1.2 ∪ p.2 ⊆ A ∧
    dblStamp b (p.1.1 ∪ p.2) = (toSum b p,s) ∧ dblStamp a (p.1.2 ∪ p.2) = (toSum b p,s) ∧
    splitParts (p.1.1 ∪ p.2) (p.1.2 ∪ p.2) = p := by
  rcases p with ⟨⟨P,Q⟩,C⟩
  obtain ⟨hr,hs,hp,hq,hl,_⟩ := mem_witnesses.mp h
  have eq : dblStamp b (P∪C) = (toSum b ⟨(P,Q),C⟩,s) := by
    refine Prod.ext rfl ?_
    change (P ∪ C).card + 2 = s
    rw [card_union_of_disjoint hp,hl]
  exact ⟨union_subset hr.pos hs,union_subset hr.neg hs,eq,
    (hr.restore_equal hp hq).symm.trans eq,splitParts_rev hr.disj hp hq⟩
lemma witness_injective (hv : UniqueSums A) {p q : MaskParts G}
    (hp : p ∈ witnesses A b a s i) (hq : q ∈ witnesses A b a s i)
    (h : toSum b p = toSum b q) : p = q := by
  obtain ⟨hu₁,hv₁,e₁,f₁,g₁⟩ := witness_masks hp
  obtain ⟨hu₂,hv₂,e₂,f₂,g₂⟩ := witness_masks hq
  rw [h] at e₁ f₁
  rw [unique_mask hv hu₁ hu₂ (e₁.trans e₂.symm),
    unique_mask hv hv₁ hv₂ (f₁.trans f₂.symm)] at g₁
  exact g₁.symm.trans g₂
def labelType (A : Finset G) (s : ℕ) (z b a : G) :=
  rowType b a (triple A s z) (triple A s z)
lemma labelType_eq (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A)
    (hu : U ⊆ A) (hv' : V ⊆ A)
    (he : dblStamp b U = (z,s)) (hf : dblStamp a V = (z,s)) :
    labelType A s z b a = rowType b a U V := by
  simp only [labelType,rowType,triple_mask_iff hv hb hu he,triple_mask_iff hv ha hv' hf]
variable [Fintype G]
def commonSums (A : Finset G) (b a : G) (s i : ℕ) : Finset G :=
  (repeated A s).filter fun z =>
    b ∈ labels A s z ∧ a ∈ labels A s z ∧ labelType A s z b a = i
theorem coincidence (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b)
    (s i : ℕ) :
    (commonSums A b a s i).card = (witnesses A b a s i).card := by
  symm
  refine card_bij (fun p _ => toSum b p) ?_ (fun _ hp _ hq h => witness_injective hv hp hq h) ?_
  · rintro ⟨⟨P,Q⟩,C⟩ h
    obtain ⟨hu,hv',e,f,_⟩ := witness_masks h
    obtain ⟨_,_,hp,hq,_,hi⟩ := mem_witnesses.mp h
    exact mem_filter.mpr ⟨repeated_of_mask hv hb hu e,labels_iff.mpr ⟨hb,_,hu,e⟩,
      labels_iff.mpr ⟨ha,_,hv',f⟩, (labelType_eq hv hb ha hu hv' e f).trans
        ((rowType_union b a hne hp hq).trans hi)⟩
  · intro z hz
    obtain ⟨_,hb',ha',hi⟩ := mem_filter.mp hz
    obtain ⟨_,U,hu,e⟩ := labels_iff.mp hb'
    obtain ⟨_,V,hv',f⟩ := labels_iff.mp ha'
    rw [labelType_eq hv hb ha hu hv' e f] at hi
    refine ⟨splitParts U V,splitParts_mem hne hu hv' e f hi,?_⟩
    change (dblStamp b (U\V ∪ U∩V)).1 = z
    rw [sdiff_union_inter,e]
end
end FormalLayers
end
section
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G]
variable {A B P T : Finset G} {a b : G}
def localMoment (i x y : ℕ) :=
  if i = 0 then pairs x else if i = 1 then x*y else if i = 2 then pairs y else 0
lemma two_pairs (n : ℕ) : 2*pairs n = n*(n-1) := by
  rw [pairs_eq]
  cases n with
  | zero => simp
  | succ n =>
    have h := Nat.add_one_mul_choose_eq n 1
    rw [Nat.choose_one_right,mul_comm _ (1+1)] at h
    simpa using h.symm
lemma rowType_sum (hd : Disjoint P T) (b : G) (i : ℕ) :
    (∑ a ∈ (P ∪ T).erase b, if rowType b a T T = i then 1 else 0) =
      (P.erase b).card * (if (if b ∈ T then 1 else 0) = i then 1 else 0) +
      (T.erase b).card * (if (if b ∈ T then 1 else 0) + 1 = i then 1 else 0) := by
  rw [erase_union_distrib,sum_union (hd.mono (erase_subset ..) (erase_subset ..))]
  simp only [← smul_eq_mul,← sum_const]
  refine congrArg₂ (· + ·) (sum_congr rfl fun a ha => ?_) (sum_congr rfl fun a ha => ?_)
  · simp [rowType,show a ∉ T from disjoint_left.mp hd (mem_erase.mp ha).2]
  · simp [rowType,(mem_erase.mp ha).2]
lemma ordered_pairs (hd : Disjoint P T) (i : ℕ) :
    (∑ b ∈ P ∪ T, ∑ a ∈ (P ∪ T).erase b, if rowType b a T T = i then 1 else 0) =
      2 * localMoment i P.card T.card := by
  calc
    _ = (∑ _b ∈ P, ((P.card-1) * (if 0=i then 1 else 0) +
            T.card * (if 1=i then 1 else 0))) +
        (∑ _b ∈ T, (P.card * (if 1=i then 1 else 0) +
            (T.card-1) * (if 2=i then 1 else 0))) := by
      rw [sum_union hd]
      refine congrArg₂ (· + ·) (sum_congr rfl fun b hb => ?_) (sum_congr rfl fun b hb => ?_)
      · have ht := disjoint_left.mp hd hb
        rw [rowType_sum hd,card_erase_of_mem hb,erase_eq_of_notMem ht,if_neg ht]
      · have hp := disjoint_left.mp hd.symm hb
        rw [rowType_sum hd,card_erase_of_mem hb,erase_eq_of_notMem hp,if_pos hb]
    _ = _ := by
      rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul]
      by_cases h₀ : i = 0
      · subst i
        simp [localMoment,two_pairs]
      by_cases h₁ : i = 1
      · subst i
        simp [localMoment]
        ring
      by_cases h₂ : i = 2
      · subst i
        simp [localMoment,two_pairs]
      simp [localMoment,h₀,h₁,h₂,Ne.symm h₀,Ne.symm h₁,Ne.symm h₂]
lemma restrict_ordered (h : B ⊆ A) (f : G → G → ℕ) :
    (∑ b ∈ A, ∑ a ∈ A.erase b, if b ∈ B ∧ a ∈ B then f b a else 0) =
      ∑ b ∈ B, ∑ a ∈ B.erase b, f b a := by
  calc
    _ = ∑ b ∈ B, ∑ a ∈ A.erase b, if b ∈ B ∧ a ∈ B then f b a else 0 := by
      symm
      exact sum_subset h fun b _ hb => by simp [hb]
    _ = _ := by
      refine sum_congr rfl fun b hb => ?_
      calc
        _ = ∑ a ∈ B.erase b, if b ∈ B ∧ a ∈ B then f b a else 0 := by
          symm
          refine sum_subset (erase_subset_erase b h) fun a ha ha' => ?_
          have hn : a ∉ B := fun h => ha' (mem_erase.mpr ⟨(mem_erase.mp ha).1,h⟩)
          simp [hn]
        _ = _ := sum_congr rfl fun a ha => by simp [hb,(mem_erase.mp ha).2]
variable [AddCommGroup G] [Fintype G]
theorem local_second (hv : UniqueSums A) (s i : ℕ) :
    (∑ b ∈ A, ∑ a ∈ A.erase b, (commonSums A b a s i).card) =
      2 * ∑ z ∈ repeated A s, localMoment i (plain A s z).card (triple A s z).card := by
  calc
    _ = ∑ b ∈ A, ∑ a ∈ A.erase b, ∑ z ∈ repeated A s,
        if b ∈ labels A s z ∧ a ∈ labels A s z then
          (if labelType A s z b a = i then 1 else 0) else 0 := by
      refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
      rw [commonSums,card_filter]
      refine sum_congr rfl fun z _ => ?_
      split_ifs <;> first | rfl | tauto
    _ = _ := by
      simp only [sum_comm (s:=A.erase _) (t:=repeated A s)]
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [restrict_ordered (labels_subset A s z) (fun b a => if labelType A s z b a = i then 1 else 0)]
      exact ordered_pairs (labels_disjoint hv s z) i
end
end FormalLayers
end
section
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A U V S : Finset G} {a b z : G} {s k h : ℕ}
omit [Fintype G] [DecidableEq G] in
lemma stamp_pair (b : G) (hS : S.card = k) :
    stamp S b = ((stamp S b).1,k+1) :=
  Prod.ext rfl (congrArg (· + 1) hS)
omit [Fintype G] [DecidableEq G] in
lemma double_pair (b : G) (hS : S.card = h) :
    dblStamp b S = ((dblStamp b S).1,h+2) :=
  Prod.ext rfl (congrArg (· + 2) hS)
lemma stamp_repeated (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S)
    (e : stamp S b = (z,s)) : z ∈ repeated A s := by
  refine repeated_of_mask hv (hs hb) ((erase_subset b S).trans hs) ?_
  rw [← stamp_to_dblStamp hb,e]
theorem plain_weighted (hv : UniqueSums A) (k : ℕ) (f : G → ℕ) :
    (∑ S ∈ A.powersetCard k, ∑ b ∈ S, f (stamp S b).1) =
      ∑ z ∈ repeated A (k+1), (plain A (k+1) z).card * f z := by
  calc
    _ = ∑ m ∈ (A.powersetCard k).sigma (fun S => S), f (stamp m.1 m.2).1 := by
      rw [sum_sigma]
    _ = ∑ p ∈ (repeated A (k+1)).sigma (fun z => plain A (k+1) z), f p.1 := by
      refine sum_bij (fun m _ => ⟨(stamp m.1 m.2).1,m.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨S,b⟩ hm
        obtain ⟨hs,hb⟩ := mem_sigma.mp hm
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
        exact mem_sigma.mpr ⟨stamp_repeated hv hs hb (stamp_pair b hc),
          mem_filter.mpr ⟨hs hb,S,hs,hb,stamp_pair b hc⟩⟩
      · rintro ⟨S,b⟩ hm ⟨T,a⟩ hn he
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_sigma.mp hm).1
        obtain ⟨ht,hd⟩ := mem_powersetCard.mp (mem_sigma.mp hn).1
        have hba : b = a := congrArg (fun p : Σ _ : G, G => p.2) he
        subst a
        have heq : stamp S b = stamp T b := by
          rw [stamp_pair b hc,stamp_pair b hd]
          exact Prod.ext (congrArg Sigma.fst he) rfl
        have hst := same_subset hv hs ht (add_right_cancel heq)
        change S = T at hst
        subst T
        rfl
      · rintro ⟨z,b⟩ hz
        obtain ⟨_,S,hs,hb,e⟩ := mem_filter.mp (mem_sigma.mp hz).2
        have hc : S.card+1 = k+1 := congrArg Prod.snd e
        refine ⟨⟨S,b⟩,mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hs,Nat.add_right_cancel hc⟩,hb⟩,?_⟩
        change Sigma.mk (β := fun _ : G => G) (stamp S b).1 b = ⟨z,b⟩
        rw [e]
    _ = _ := by
      rw [sum_sigma]
      simp only [sum_const,smul_eq_mul]
theorem first_plain (hv : UniqueSums A) (h : ℕ) (hn : 0 < A.card) :
    (∑ z ∈ repeated A (h+2), (plain A (h+2) z).card) =
      A.card * (A.card-1).choose h := by
  have hh := plain_weighted hv (h+1) (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at hh
  rw [← hh]
  calc
    _ = ∑ _S ∈ A.powersetCard (h+1), (h+1) :=
      sum_congr rfl fun _ hs => (mem_powersetCard.mp hs).2
    _ = _ := by
      rw [sum_const,smul_eq_mul,card_powersetCard]
      have he := Nat.add_one_mul_choose_eq (A.card-1) h
      rw [Nat.sub_add_cancel hn] at he
      exact he.symm
theorem first_all (hv : UniqueSums A) (h : ℕ) :
    (∑ z ∈ repeated A (h+2), (labels A (h+2) z).card) =
      A.card * A.card.choose h := by
  calc
    _ = ((repeated A (h+2)).sigma (fun z => labels A (h+2) z)).card := by rw [card_sigma]
    _ = (A ×ˢ A.powersetCard h).card := by
      symm
      refine card_bij (fun m _ => ⟨(dblStamp m.1 m.2).1,m.1⟩) ?_ ?_ ?_
      · rintro ⟨b,U⟩ hm
        obtain ⟨hb,hu⟩ := mem_product.mp hm
        obtain ⟨hu,hc⟩ := mem_powersetCard.mp hu
        exact mem_sigma.mpr ⟨repeated_of_mask hv hb hu (double_pair b hc),
          labels_iff.mpr ⟨hb,U,hu,double_pair b hc⟩⟩
      · rintro ⟨b,U⟩ hm ⟨a,V⟩ hn he
        obtain ⟨hu,hc⟩ := mem_powersetCard.mp (mem_product.mp hm).2
        obtain ⟨hv',hd⟩ := mem_powersetCard.mp (mem_product.mp hn).2
        have hba : b = a := congrArg (fun p : Σ _ : G, G => p.2) he
        subst a
        have heq : dblStamp b U = dblStamp b V := by
          rw [double_pair b hc,double_pair b hd]
          exact Prod.ext (congrArg Sigma.fst he) rfl
        exact Prod.ext rfl (unique_mask hv hu hv' heq)
      · rintro ⟨z,b⟩ hz
        obtain ⟨hb,U,hu,e⟩ := labels_iff.mp (mem_sigma.mp hz).2
        have hc := Nat.add_right_cancel (card_mask e)
        refine ⟨(b,U),mem_product.mpr ⟨hb,mem_powersetCard.mpr ⟨hu,hc⟩⟩,?_⟩
        change Sigma.mk (β := fun _ : G => G) (dblStamp b U).1 b = ⟨z,b⟩
        rw [e]
    _ = _ := by rw [card_product,card_powersetCard]
def tripleCount (n h : ℕ) := if h = 0 then 0 else n*(n-1).choose (h-1)
theorem first_triple (hv : UniqueSums A) (h : ℕ) (hn : 0 < A.card) :
    (∑ z ∈ repeated A (h+2), (triple A (h+2) z).card) = tripleCount A.card h := by
  have hh := first_all hv h
  simp only [labels_card hv, sum_add_distrib, first_plain hv h hn] at hh
  unfold tripleCount
  split
  · rename_i h0
    subst h
    simp only [Nat.choose_zero_right,mul_one] at hh
    omega
  · rename_i h0
    rw [Nat.choose_eq_choose_pred_add hn (Nat.pos_of_ne_zero h0),mul_add,add_comm
      (A.card * (A.card-1).choose (h-1))] at hh
    exact Nat.add_left_cancel hh
theorem unusedNum_eq (hv : UniqueSums A) (k : ℕ) :
    unusedNum A k = ∑ z ∈ repeated A (k+1),
      (plain A (k+1) z).card * (unused A (k+1) z).card :=
  plain_weighted hv k (fun z => (unused A (k+1) z).card)
end
end FormalLayers
end
section
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A U V S : Finset G} {a b z : G} {s k h : ℕ}
omit [Fintype G] in
lemma ordinary_used (hv : UniqueSums A) (hz : z ∈ ordinary A s) :
    (used A s z).card = s := by
  obtain ⟨U,hu,hc,e⟩ := ordinary_iff.mp hz
  have eq : used A s z = U := by
    ext a
    constructor
    · intro ha
      obtain ⟨ha,w,hw,hv'⟩ := mem_filter.mp ha
      have hh := hv (val_le_iff.mpr hu) (hw.cons ha)
        ((wordVal_subset hc e).trans hv'.symm)
      change a ∈ U.val
      rw [hh]
      exact Multiset.mem_cons_self ..
    · intro ha
      refine mem_filter.mpr ⟨hu ha,?_⟩
      rw [← wordVal_subset hc e]
      exact used_of_mem (FormalCuts.Supported.of_sub hu) ha
  rwa [eq]
lemma sums_using (ha : a ∈ A) (k : ℕ) :
    ((sums A (k+1)).filter (fun z => Used A a (z,k+1))) =
      (sums A k).image (fun y => y+a) := by
  ext z
  constructor
  · intro hz
    obtain ⟨_,w,hw,e⟩ := mem_filter.mp hz
    rw [val_cons_word] at e
    have hc : w.card + 1 = k + 1 := congrArg Prod.snd e
    exact mem_image.mpr ⟨w.sum,sums_iff.mpr ⟨w,hw,Prod.ext rfl (Nat.add_right_cancel hc)⟩,
      congrArg Prod.fst e⟩
  · intro hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨w,hw,e⟩ := sums_iff.mp hy
    have he : wordVal (a ::ₘ w) = (y+a,k+1) := by rw [val_cons_word,e]; rfl
    exact mem_filter.mpr ⟨sums_iff.mpr ⟨a ::ₘ w,hw.cons ha,he⟩,w,hw,he⟩
theorem used_total (A : Finset G) (k : ℕ) :
    (∑ z ∈ sums A (k+1), (used A (k+1) z).card) =
      A.card*(sums A k).card := by
  calc
    _ = ∑ z ∈ sums A (k+1), ∑ a ∈ A, if Used A a (z,k+1) then 1 else 0 := by
      simp only [used,← sum_filter, sum_const, smul_eq_mul, mul_one]
    _ = ∑ _a ∈ A, (sums A k).card := by
      rw [sum_comm]
      refine sum_congr rfl fun a ha => ?_
      rw [← sum_filter,sums_using ha,sum_const,smul_eq_mul,mul_one,
        card_image_of_injective _ (fun x y h => add_right_cancel h)]
    _ = _ := by rw [sum_const,smul_eq_mul]
theorem repeated_used (hv : UniqueSums A) (k : ℕ) :
    (∑ z ∈ repeated A (k+1), (used A (k+1) z).card) + A.card.choose (k+1)*(k+1) =
      A.card * (sums A k).card := by
  rw [← used_total]
  have h := sum_sdiff (ordinary_subset A (k+1)) (f := fun z => (used A (k+1) z).card)
  rw [← h]
  refine congrArg (_ + ·) ?_
  rw [← ordinary_card hv,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hz => (ordinary_used hv hz).symm
theorem growth_exact (hv : UniqueSums A) (hn : 0 < A.card) (h : ℕ) :
    A.card * (repeated A (h+2)).card =
      A.card * (repeated A (h+1)).card + A.card * (A.card-1).choose h +
      ∑ z ∈ repeated A (h+2), (unused A (h+2) z).card := by
  have h₁ := repeated_used hv (h+1)
  have hc := Nat.add_one_mul_choose_eq (A.card-1) (h+1)
  rw [Nat.sub_add_cancel hn] at hc
  rw [← hc, layer_card hv, Nat.choose_eq_choose_pred_add hn (show 0 < h+1 by omega)] at h₁
  rw [Nat.add_sub_cancel,mul_add,mul_add] at h₁
  have h₂ : (∑ z ∈ repeated A (h+2), (used A (h+2) z).card) +
      (∑ z ∈ repeated A (h+2), (unused A (h+2) z).card) =
      (repeated A (h+2)).card * A.card := by
    rw [← sum_add_distrib]
    simp only [used_unused,sum_const,smul_eq_mul]
  rw [mul_comm (repeated A (h+2)).card] at h₂
  have hrw : (∑ z ∈ repeated A (h+2), (used A (h+2) z).card) =
      A.card * (repeated A (h+1)).card + A.card * (A.card-1).choose h := by
    apply Nat.add_right_cancel
    exact h₁.trans (by ac_rfl)
  rw [← h₂, hrw]
theorem growth_filtered (hv : UniqueSums A) (hn : 0 < A.card) (h : ℕ)
    (indices : Finset ℕ) :
    A.card * (repeated A (h+1)).card + A.card * (A.card-1).choose h +
      ∑ x ∈ indices, vacancyNum A (h+2) x ≤ A.card * (repeated A (h+2)).card := by
  rw [growth_exact hv hn]
  refine Nat.add_le_add_left ?_ _
  unfold vacancyNum
  rw [sum_fiberwise_eq_sum_filter _ _ (fun z => (plain A (h+2) z).card)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => Nat.zero_le _
end
end FormalLayers
end
section
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {n s x y k : ℕ}
def xySet (n s : ℕ) :=
  (range (n-s+2) ×ˢ range (n+1)).filter fun p =>
    0 < p.1 + p.2 ∧ p.1+p.2 ≤ n ∧ (s = 2 → p.1 = 1 ∧ p.2 = 0)
lemma xySet_iff : (x,y) ∈ xySet n s ↔ x ≤ n-s+1 ∧ 0 < x+y ∧ x+y ≤ n ∧
    (s=2 → x=1 ∧ y=0) := by
  simp only [xySet,mem_filter,mem_product,mem_range]
  omega
def minUsed (s x y : ℕ) := x+(s-2)+(if 2 ≤ x+y then 1 else 0)
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
variable {A : Finset G} {z : G}
def xy (A : Finset G) (s : ℕ) (z : G) := ((plain A s z).card,(triple A s z).card)
lemma xy_mem (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (z : G) :
    xy A s z ∈ xySet A.card s ↔ (labels A s z).Nonempty := by
  rw [xy,xySet_iff,← card_pos,labels_card hv]
  refine ⟨fun h => h.2.1,fun h => ⟨bound_plain hv hd hs hs' z,h,labels_bound hv s z,?_⟩⟩
  rintro rfl
  exact small_pivots hd z (card_pos.mp (by rwa [labels_card hv]))
lemma xy_zero (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (h : xy A s z ∉ xySet A.card s) : xy A s z = (0,0) := by
  rw [xy_mem hv hd hs hs',← card_pos,labels_card hv] at h
  exact Prod.ext (show (plain A s z).card = 0 by omega) (show (triple A s z).card = 0 by omega)
variable [Fintype G]
def tailCount (A : Finset G) (s a b : ℕ) :=
  ((repeated A s).filter fun z => a ≤ (plain A s z).card ∧ b ≤ (triple A s z).card).card
def bucketSum (A : Finset G) (s : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∑ p ∈ xySet A.card s, f p.1 p.2 * (bucket A s p.1 p.2).card
lemma bucket_eq (A : Finset G) (s : ℕ) (p : ℕ × ℕ) :
    bucket A s p.1 p.2 = (repeated A s).filter fun z => xy A s z = p := by
  rcases p with ⟨x,y⟩
  simp only [bucket,xy,Prod.mk.injEq]
lemma bucket_reindex (A : Finset G) (s : ℕ) (f : ℕ → ℕ → ℕ) :
    bucketSum A s f =
      ∑ z ∈ repeated A s with xy A s z ∈ xySet A.card s, f (xy A s z).1 (xy A s z).2 := by
  unfold bucketSum
  rw [← sum_fiberwise_eq_sum_filter' _ _ (xy A s) (fun p => f p.1 p.2)]
  exact sum_congr rfl fun p _ => by rw [bucket_eq,sum_const,smul_eq_mul,mul_comm]
lemma bucket_total (A : Finset G) (s : ℕ) :
    bucketSum A s (fun _ _ => 1) ≤ (repeated A s).card := by
  rw [bucket_reindex,sum_const,smul_eq_mul,mul_one]
  exact card_filter_le ..
lemma bucket_moment (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (f : ℕ → ℕ → ℕ) (hz : f 0 0 = 0) :
    bucketSum A s f = ∑ z ∈ repeated A s, f (plain A s z).card (triple A s z).card := by
  rw [bucket_reindex]
  refine sum_subset (filter_subset ..) fun z h h' => ?_
  have eq := xy_zero hv hd hs hs' (fun k => h' (mem_filter.mpr ⟨h,k⟩))
  rw [eq]
  exact hz
lemma bucket_tail (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) {a b : ℕ} (h : 0 < a+b) :
    bucketSum A s (fun x y => if a ≤ x ∧ b ≤ y then 1 else 0) = tailCount A s a b := by
  rw [bucket_moment hv hd hs hs' _ (by split <;> omega),tailCount,card_filter]
lemma vacancy_bucket (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (hx : 1 ≤ x) :
    vacancyNum A s x +
      bucketSum A s (fun i j => if i=x then minUsed s i j else 0) ≤
      bucketSum A s (fun i _ => if i=x then A.card else 0) := by
  rw [bucket_moment hv hd hs hs' _ (by simp [show 0 ≠ x by omega]),
      bucket_moment hv hd hs hs' _ (by simp [show 0 ≠ x by omega]),vacancyNum,sum_filter,
      ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  by_cases he : (plain A s z).card = x
  · have hh := many_used hv hd hs (z:=z) (card_pos.mp (by rw [labels_card hv]; omega))
    rw [labels_card hv] at hh
    have hu := used_unused A s z
    rw [if_pos he,if_pos he,if_pos he]
    unfold minUsed
    omega
  · simp [he]
lemma vacancy_weighted (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) :
    (∑ x ∈ xSet A.card s, x * vacancyNum A s x) = unusedNum A (s-1) := by
  rw [unusedNum_eq hv,Nat.sub_add_cancel (by omega)]
  unfold vacancyNum
  simp only [mul_sum]
  calc
    _ = ∑ x ∈ xSet A.card s, ∑ z ∈ repeated A s with (plain A s z).card = x,
        (plain A s z).card * (unused A s z).card := by
      exact sum_congr rfl fun x _ => sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
    _ = _ := by
      rw [sum_fiberwise_eq_sum_filter _ _ (fun z => (plain A s z).card)]
      refine sum_subset (filter_subset ..) fun z hz h => ?_
      have hb := bound_plain hv hd hs hs' z
      have hzero : (plain A s z).card = 0 := by
        by_contra! hne
        exact h (mem_filter.mpr ⟨hz,xSet_iff.mpr ⟨by omega,hb⟩⟩)
      rw [hzero,zero_mul]
lemma vacancy_le (A : Finset G) (s x : ℕ) :
    vacancyNum A s x ≤ A.card * Fintype.card G := by
  calc
    _ ≤ ∑ _z ∈ (repeated A s).filter (fun z => (plain A s z).card = x), A.card :=
      sum_le_sum fun z _ => card_filter_le ..
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ (card_le_univ _)
end
end FormalLayers
end
section
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G]
variable {A S T : Finset G} {a b : G} {n k : ℕ}
lemma sample_choose (hk : 1 ≤ k) (hn : k < n) :
    sampleSize n k = n * (n-1).choose (k-1) * (n-k) := by
  have h := Nat.choose_mul_succ_eq (n-2) (k-1)
  rw [show n-2+1 = n-1 by omega,show n-1-(k-1)=n-k by omega] at h
  rw [sampleSize,mul_assoc,mul_comm (n-1),h,mul_assoc]
lemma sample_card (hk : 1 ≤ k) (hn : k < n) :
    sampleSize n k = n.choose k * (k * (n-k)) := by
  have h := Nat.add_one_mul_choose_eq (n-1) (k-1)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega),Nat.sub_add_cancel hk] at h
  rw [sample_choose hk hn,h,mul_assoc]
lemma sample_pos (hk : 1 ≤ k) (hn : k < n) : 0 < sampleSize n k := by
  rw [sample_card hk hn]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.mul_pos hk (by omega))
lemma sample_symm (hk : 1 ≤ k) (hn : k < n) : sampleSize n (n-k) = sampleSize n k := by
  rw [sample_card (by omega) (by omega),sample_card hk hn,Nat.choose_symm (by omega : k ≤ n),
    Nat.sub_sub_self (by omega),mul_comm (n-k)]
lemma sample_ratio (hk : 2 ≤ k) (hn : k < n) :
    (n-k)*sampleSize n (k-1) = (k-1)*sampleSize n k := by
  have h := Nat.choose_succ_right_eq (n-2) (k-2)
  rw [show k-2+1=k-1 by omega,show n-2-(k-2)=n-k by omega] at h
  unfold sampleSize
  rw [show k-1-1=k-2 by omega,← mul_assoc,mul_comm (n-k),mul_assoc,mul_comm (n-k),← h]
  ac_rfl
def samples (A : Finset G) (b a : G) (k : ℕ) :=
  (A.powersetCard k).filter (fun S => b ∈ S ∧ a ∉ S)
lemma mem_samples : S ∈ samples A b a k ↔ S ⊆ A ∧ S.card = k ∧ b ∈ S ∧ a ∉ S := by
  rw [samples,mem_filter,mem_powersetCard]
  tauto
def cutSum (A : Finset G) (k : ℕ) (f : G → G → Finset G → ℕ) :=
  ∑ b ∈ A, ∑ a ∈ A.erase b, ∑ S ∈ samples A b a k, f b a S
lemma cutSum_eq (A : Finset G) (k : ℕ) (f : G → G → Finset G → ℕ) :
    cutSum A k f = ∑ S ∈ A.powersetCard k, ∑ b ∈ S, ∑ a ∈ A\S, f b a S := by
  unfold cutSum samples
  simp only [sum_filter,sum_comm (s:=A.erase _) (t:=A.powersetCard k)]
  rw [sum_comm]
  refine sum_congr rfl fun S hs => ?_
  have h := (mem_powersetCard.mp hs).1
  calc
    _ = ∑ b ∈ S, ∑ a ∈ A.erase b, if b ∈ S ∧ a ∉ S then f b a S else 0 := by
      exact (sum_subset h fun b _ hb => by simp [hb]).symm
    _ = _ := by
      refine sum_congr rfl fun b hb => ?_
      have he : (A.erase b).filter (fun a => a ∉ S) = A\S := by
        ext a
        simp only [mem_filter,mem_erase,mem_sdiff]
        exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => h.2 (e.symm ▸ hb),h.1⟩,h.2⟩⟩
      simp only [hb,true_and,← sum_filter,he]
lemma total_samples (hk : 1 ≤ k) (hn : k < A.card) :
    cutSum A k (fun _ _ _ => 1) = sampleSize A.card k := by
  rw [cutSum_eq,sample_card hk hn,← card_powersetCard,← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun S hs => ?_
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_sdiff_of_subset hs,hc,mul_one]
lemma complement_samples (hb : b ∈ A) (ha : a ∈ A) (hn : k ≤ A.card)
    (f : Finset G → ℕ) :
    (∑ S ∈ samples A b a k, f (A\S)) = ∑ T ∈ samples A a b (A.card-k), f T := by
  refine sum_bij' (fun S _ => A\S) (fun T _ => A\T) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S hs
    obtain ⟨hS,hc,hb,ha'⟩ := mem_samples.mp hs
    exact mem_samples.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hS,hc],
      mem_sdiff.mpr ⟨ha,ha'⟩,fun h => (mem_sdiff.mp h).2 hb⟩
  · intro T ht
    obtain ⟨hT,hc,ha',hb⟩ := mem_samples.mp ht
    refine mem_samples.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hT,hc,Nat.sub_sub_self hn],
      mem_sdiff.mpr ⟨?_,hb⟩,fun h => (mem_sdiff.mp h).2 ha'⟩
    assumption
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_samples.mp h).1
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_samples.mp h).1
lemma cutSum_complement (hn : k ≤ A.card) (f : G → G → Finset G → ℕ) :
    cutSum A k (fun b a S => f a b (A\S)) = cutSum A (A.card-k) f := by
  unfold cutSum
  calc
    _ = ∑ b ∈ A, ∑ a ∈ A.erase b, ∑ T ∈ samples A a b (A.card-k), f a b T := by
      refine sum_congr rfl fun b hb => sum_congr rfl fun a ha => ?_
      exact complement_samples hb (mem_erase.mp ha).2 hn (f a b)
    _ = _ := by
      rw [sum_sigma' A,sum_sigma' A]
      refine sum_bij' (fun p _ => ⟨p.2,p.1⟩) (fun p _ => ⟨p.2,p.1⟩) ?_ ?_
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      all_goals
        intro p hp
        obtain ⟨h,h'⟩ := mem_sigma.mp hp
        obtain ⟨hne,h''⟩ := mem_erase.mp h'
        exact mem_sigma.mpr ⟨h'',mem_erase.mpr ⟨hne.symm,h⟩⟩
variable [AddCommGroup G]
def unusedFlag (A : Finset G) (b a : G) (S : Finset G) :=
  if Used A a (stamp S b) then 0 else 1
lemma subset_used (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ S) :
    Used A a (stamp S b) := by
  rw [stamp,← val_cons_word]
  exact used_of_mem ((FormalCuts.Supported.of_sub hs).cons (hs hb)) (by simp [ha])
lemma unusedFlag_sum (A : Finset G) (k : ℕ) :
    cutSum A k (unusedFlag A) = unusedNum A k := by
  rw [cutSum_eq,unusedNum]
  refine sum_congr rfl fun S hs => sum_congr rfl fun b hb => ?_
  obtain ⟨hS,hc⟩ := mem_powersetCard.mp hs
  have he : (A\S).filter (fun a => ¬ Used A a (stamp S b)) =
      unused A (k+1) (stamp S b).1 := by
    ext a
    rw [unused,mem_filter,mem_filter,mem_sdiff,← stamp_pair b hc]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,fun k => h.2 (subset_used hS hb k)⟩,h.2⟩⟩
  rw [← he,card_filter]
  exact sum_congr rfl fun a _ => by simp [unusedFlag]
lemma unusedNum_le (hk : 1 ≤ k) (hn : k < A.card) : unusedNum A k ≤ sampleSize A.card k := by
  rw [← unusedFlag_sum,← total_samples hk hn]
  unfold cutSum
  refine sum_le_sum fun b _ => sum_le_sum fun a _ => sum_le_sum fun S _ => ?_
  unfold unusedFlag
  split <;> simp
end
end FormalLayers
end
section
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G]
variable {A S T : Finset G} {a b u : G} {k : ℕ}
lemma delete_count (ha : a ∈ A) (hk : 1 ≤ k) (hn : k ≤ A.card)
    (f : Finset G → ℕ) :
    (∑ S ∈ samples A b a k, ∑ u ∈ S.erase b, f (S.erase u)) =
      (A.card-k) * ∑ T ∈ samples A b a (k-1), f T := by
  calc
    _ = ∑ T ∈ samples A b a (k-1), ∑ _u ∈ (A\T).erase a, f T := by
      rw [sum_sigma',sum_sigma' (samples A b a (k-1))]
      refine sum_bij' (fun p _ => ⟨p.1.erase p.2,p.2⟩) (fun p _ => ⟨insert p.2 p.1,p.2⟩)
        ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨S,u⟩ h
        obtain ⟨hs,hu⟩ := mem_sigma.mp h
        obtain ⟨hs,hc,hb,ha'⟩ := mem_samples.mp hs
        obtain ⟨hne,hu⟩ := mem_erase.mp hu
        exact mem_sigma.mpr ⟨mem_samples.mpr ⟨(erase_subset ..).trans hs,
          by rw [card_erase_of_mem hu,hc],mem_erase.mpr ⟨hne.symm,hb⟩,
          fun h => ha' (mem_erase.mp h).2⟩,
          mem_erase.mpr ⟨fun h => ha' (h ▸ hu),
          mem_sdiff.mpr ⟨hs hu,notMem_erase u S⟩⟩⟩
      · rintro ⟨T,u⟩ h
        obtain ⟨ht,hu⟩ := mem_sigma.mp h
        obtain ⟨ht,hc,hb,ha'⟩ := mem_samples.mp ht
        obtain ⟨hne,hu⟩ := mem_erase.mp hu
        obtain ⟨hu,hout⟩ := mem_sdiff.mp hu
        exact mem_sigma.mpr ⟨mem_samples.mpr ⟨insert_subset hu ht,
          by rw [card_insert_of_notMem hout,hc,Nat.sub_add_cancel hk],mem_insert_of_mem hb,
          by simp [hne.symm,ha']⟩,
          mem_erase.mpr ⟨fun h => hout (h.symm ▸ hb),mem_insert_self ..⟩⟩
      · rintro ⟨S,u⟩ h
        have h' := (mem_erase.mp (mem_sigma.mp h).2).2
        change Sigma.mk (β:=fun _ : Finset G => G) (insert u (S.erase u)) u = ⟨S,u⟩
        rw [insert_erase h']
      · rintro ⟨T,u⟩ h
        have h' := (mem_sdiff.mp (mem_erase.mp (mem_sigma.mp h).2).2).2
        change Sigma.mk (β:=fun _ : Finset G => G) ((insert u T).erase u) u = ⟨T,u⟩
        rw [erase_insert h']
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun T ht => ?_
      obtain ⟨ht,hc,_,ha'⟩ := mem_samples.mp ht
      rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_sdiff.mpr ⟨ha,ha'⟩),
        card_sdiff_of_subset ht,hc,show A.card-(k-1)-1=A.card-k by omega]
variable [AddCommGroup G]
def deletedCount (A : Finset G) (b a : G) (S : Finset G) :=
  ∑ u ∈ S.erase b, unusedFlag A b a (S.erase u)
theorem deletion_sum (hk : 1 ≤ k) (hn : k ≤ A.card) :
    cutSum A k (deletedCount A) = (A.card-k) * unusedNum A (k-1) := by
  rw [← unusedFlag_sum]
  unfold cutSum
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun a ha => delete_count (mem_erase.mp ha).2 hk hn (unusedFlag A b a)
lemma stamp_erase (hu : u ∈ S) (b : G) :
    stamp (S.erase u) b + (u,1) = stamp S b := by
  unfold stamp
  rw [add_right_comm,← val_cons_word,erase_val,Multiset.cons_erase hu]
lemma used_after (hs : S ⊆ A) (hu : u ∈ S) (h : Used A a (stamp (S.erase u) b)) :
    Used A a (stamp S b) := by
  obtain ⟨w,hw,he⟩ := h
  refine ⟨u ::ₘ w,hw.cons (hs hu),?_⟩
  rw [Multiset.cons_swap,val_cons_word,he,stamp_erase hu]
lemma deleted_at_pivot (hv : UniqueSums A) (hs : S ⊆ A) (hu : u ∈ S)
    (ht : T ⊆ A) (hout : u ∉ T) (he : stamp T a = stamp S b) :
    ¬ Used A a (stamp (S.erase u) b) := by
  rintro ⟨w,hw,e⟩
  have eq : wordVal T.val = wordVal (u ::ₘ w) := by
    apply add_right_cancel (b:=(a,1))
    change stamp T a = _
    rw [he,← stamp_erase hu,← e,val_cons_word,val_cons_word,add_right_comm]
  have h := hv (val_le_iff.mpr ht) (hw.cons (hs hu)) eq
  apply hout
  change u ∈ T.val
  rw [h]
  exact Multiset.mem_cons_self ..
lemma unused_deletes (hs : S ⊆ A) (hb : b ∈ S) (hc : S.card = k) :
    (k-1)*unusedFlag A b a S ≤ deletedCount A b a S := by
  by_cases h : Used A a (stamp S b)
  · simp [unusedFlag,h]
  rw [deletedCount,unusedFlag,if_neg h,mul_one]
  calc
    _ = ∑ _u ∈ S.erase b, 1 := by rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hb,hc]
    _ ≤ _ := sum_le_sum fun u hu => by
      rw [unusedFlag,if_neg (fun e => h (used_after hs (mem_erase.mp hu).2 e))]
end
end FormalLayers
end
section
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
variable {A : Finset G} {a b : G}
def fullRank (b a : G) (m : Finset G × Finset G) :=
  (rowType b a m.1 m.2,m.1.card)
lemma fullAt_eq (A : Finset G) (b a : G) (tr : ℕ × ℕ) :
    fullAt A b a tr.1 tr.2 = (full A b a).filter (fun m => fullRank b a m = tr) := by
  rcases tr with ⟨t,r⟩
  simp only [fullAt,fullRank,Prod.mk.injEq]
lemma fullRank_mem (hv : UniqueSums A) (hd : Doubling A) (hb : b ∈ A)
    (ha : a ∈ A) (hne : a ≠ b) :
    ∀ p ∈ full A b a, fullRank b a p ∈ (ranks A.card).toFinset := by
  intro p hp
  have h := mem_full.mp hp
  exact ranks_iff.mpr ⟨rowType_le ..,h.positive hd hb ha hne,h.size hv hb ha hne⟩
lemma fullRank_sum (hv : UniqueSums A) (hd : Doubling A) (hb : b ∈ A) (ha : a ∈ A)
    (hne : a ≠ b) (f : ℕ × ℕ → ℕ) :
    (∑ p ∈ full A b a, f (fullRank b a p)) =
      ∑ tr ∈ (ranks A.card).toFinset, (fullAt A b a tr.1 tr.2).card * f tr := by
  rw [← sum_fiberwise_of_maps_to' (fullRank_mem hv hd hb ha hne) f]
  exact sum_congr rfl fun tr _ => by rw [fullAt_eq,sum_const,smul_eq_mul]
lemma fullCount_sum (A : Finset G) (f : ℕ × ℕ → ℕ) :
    (∑ b ∈ A, ∑ a ∈ A.erase b, ∑ tr ∈ (ranks A.card).toFinset,
      (fullAt A b a tr.1 tr.2).card * f tr) =
      ∑ tr ∈ (ranks A.card).toFinset, fullCount A tr.1 tr.2 * f tr := by
  simp only [sum_comm (s:=A.erase _) (t:=(ranks A.card).toFinset)]
  rw [sum_comm]
  simp only [fullCount,sum_mul]
variable [Fintype G]
theorem second_moments (hv : UniqueSums A) (hd : Doubling A) (s i : ℕ) :
    2 * (∑ z ∈ repeated A s, localMoment i (plain A s z).card (triple A s z).card) =
      ∑ tr ∈ (ranks A.card).toFinset,
        fullCount A tr.1 tr.2 * restorations A.card s tr.1 tr.2 i := by
  rw [← local_second hv,← fullCount_sum A (fun tr => restorations A.card s tr.1 tr.2 i)]
  refine sum_congr rfl fun b hb => sum_congr rfl fun a ha => ?_
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  rw [coincidence hv hb ha hne,witnesses,card_sigma,
    ← fullRank_sum hv hd hb ha hne (fun tr => restorations A.card s tr.1 tr.2 i)]
  exact sum_congr rfl fun p hp => restored_card (mem_full.mp hp) hv hb ha hne s i
end
end FormalLayers
end
section
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
variable {A S T : Finset G} {a b : G} {k : ℕ} {p q : MaskParts G}
def markFirst (b : G) (p : MaskParts G) := insert b (p.1.1 ∪ p.2)
def markSecond (a : G) (p : MaskParts G) := insert a (p.1.2 ∪ p.2)
lemma plain_witness (hne : a ≠ b) (h : p ∈ witnesses A b a (k+1) 0) :
    b ∉ p.1.1 ∪ p.2 ∧ a ∉ p.1.2 ∪ p.2 := by
  rcases p with ⟨⟨P,Q⟩,C⟩
  obtain ⟨_,_,hp,hq,_,hi⟩ := mem_witnesses.mp h
  have he := (rowType_union b a hne hp hq).trans hi
  simp only [rowType,Nat.add_eq_zero_iff,ite_eq_right_iff,one_ne_zero,imp_false] at he
  exact he
lemma markFirst_stamp (hne : a ≠ b) (h : p ∈ witnesses A b a (k+1) 0) :
    stamp (markFirst b p) b = (toSum b p,k+1) := by
  rw [markFirst,stamp_to_dblStamp (mem_insert_self ..),erase_insert (plain_witness hne h).1]
  exact (witness_masks h).2.2.1
lemma markSecond_stamp (hne : a ≠ b) (h : p ∈ witnesses A b a (k+1) 0) :
    stamp (markSecond a p) a = stamp (markFirst b p) b := by
  rw [markFirst_stamp hne h,markSecond,stamp_to_dblStamp (mem_insert_self ..),
    erase_insert (plain_witness hne h).2]
  exact (witness_masks h).2.2.2.1
lemma markFirst_mem (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b)
    (h : p ∈ witnesses A b a (k+1) 0) : markFirst b p ∈ samples A b a k := by
  obtain ⟨hu,hv',e,f,_⟩ := witness_masks h
  obtain ⟨hb',ha'⟩ := plain_witness hne h
  have hc := card_mask e
  have hout := avoids_plain hv ha hb hv' hu ha' (f.trans e.symm)
  exact mem_samples.mpr ⟨insert_subset hb hu,by
    rw [markFirst,card_insert_of_notMem hb']; omega,mem_insert_self ..,
    by simp only [markFirst,mem_insert,not_or]; exact ⟨hne,hout⟩⟩
lemma markSecond_mem (ha : a ∈ A) (h : p ∈ witnesses A b a (k+1) 0) :
    markSecond a p ⊆ A := insert_subset ha (witness_masks h).2.1
lemma forced_deletions (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b)
    (h : p ∈ witnesses A b a (k+1) 0) :
    p.1.1.card ≤ deletedCount A b a (markFirst b p) := by
  have hS := (mem_samples.mp (markFirst_mem hv hb ha hne h)).1
  have hT := markSecond_mem ha h
  have he := markSecond_stamp hne h
  have h₁ : p.1.1 ⊆ (markFirst b p).erase b := by
    rw [markFirst,erase_insert (plain_witness hne h).1]
    exact subset_union_left
  have h₂ : Disjoint p.1.1 (markSecond a p) := by
    rcases p with ⟨⟨P,Q⟩,C⟩
    obtain ⟨hr,_,hp,_,_,_⟩ := mem_witnesses.mp h
    exact disjoint_insert_right.mpr ⟨hr.out_a hv hb ha, disjoint_union_right.mpr ⟨hr.disj,hp⟩⟩
  calc
    _ = ∑ _u ∈ p.1.1, 1 := by simp
    _ = ∑ u ∈ p.1.1, unusedFlag A b a ((markFirst b p).erase u) := by
      refine sum_congr rfl fun u hu => ?_
      rw [unusedFlag,if_neg (deleted_at_pivot hv hS (mem_erase.mp (h₁ hu)).2 hT
        (disjoint_left.mp h₂ hu) he)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h₁ fun _ _ _ => Nat.zero_le _
def hits (A : Finset G) (b a : G) (k : ℕ) (S : Finset G) :=
  (witnesses A b a (k+1) 0).filter fun p => markFirst b p = S
lemma hit_of_edge (hne : a ≠ b) (hs : S ∈ samples A b a k) (e : edge A S b a) :
    (hits A b a k S).Nonempty := by
  obtain ⟨hS,hc,hb,_⟩ := mem_samples.mp hs
  obtain ⟨_,T,hT,ha,he⟩ := mem_filter.mp e
  let U := S.erase b
  let V := T.erase a
  have hU : U ⊆ A := (erase_subset ..).trans hS
  have hV : V ⊆ A := (erase_subset ..).trans hT
  have eqU : dblStamp b U = ((stamp S b).1,k+1) :=
    (stamp_to_dblStamp hb).symm.trans (stamp_pair b hc)
  have eqV : dblStamp a V = ((stamp S b).1,k+1) :=
    (stamp_to_dblStamp ha).symm.trans (he.trans (stamp_pair b hc))
  have hi : rowType b a U V = 0 := by simp [rowType,U,V]
  refine ⟨splitParts U V,mem_filter.mpr ⟨splitParts_mem hne hU hV eqU eqV hi,?_⟩⟩
  change insert b (U\V ∪ U∩V) = S
  rw [sdiff_union_inter]
  exact insert_erase hb
lemma hit_singleton (hv : UniqueSums A) (hne : a ≠ b)
    (hp : p ∈ hits A b a k S) : hits A b a k S = {p} := by
  ext q
  rw [mem_singleton]
  constructor
  · intro hq
    obtain ⟨hp,ep⟩ := mem_filter.mp hp
    obtain ⟨hq,eq⟩ := mem_filter.mp hq
    apply witness_injective hv hq hp
    have ep' := markFirst_stamp hne hp
    have eq' := markFirst_stamp hne hq
    rw [ep] at ep'
    rw [eq] at eq'
    exact (Prod.mk.inj (eq'.symm.trans ep')).1
  · rintro rfl
    exact hp
def hitSum (A : Finset G) (k : ℕ) (f : ℕ → ℕ) (b a : G) (S : Finset G) :=
  ∑ p ∈ hits A b a k S, f p.1.1.card
lemma complement_bound (hv : UniqueSums A) (ha : a ∈ A) (hne : a ≠ b)
    (hs : S ∈ samples A b a k) :
    1 ≤ unusedFlag A b a S + unusedFlag A a b (A\S) + hitSum A k (fun _ => 1) b a S := by
  obtain ⟨hS,_,hb,ha'⟩ := mem_samples.mp hs
  unfold unusedFlag
  split_ifs with h₁ h₂
  · have h := hit_of_edge hne hs (edge_of_used hv hS hb (mem_sdiff.mpr ⟨ha,ha'⟩) h₁ h₂)
    simpa [hitSum] using card_pos.mpr h
  all_goals omega
lemma deletion_bound (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b)
    (hs : S ∈ samples A b a k) :
    (k-1)*unusedFlag A b a S + hitSum A k id b a S ≤ deletedCount A b a S := by
  by_cases h : (hits A b a k S).Nonempty
  · obtain ⟨p,hp⟩ := h
    rw [hitSum,hit_singleton hv hne hp,sum_singleton,id_eq]
    obtain ⟨hw,rfl⟩ := mem_filter.mp hp
    have hu : Used A a (stamp (markFirst b p) b) := by
      rw [← markSecond_stamp hne hw]
      exact subset_used (markSecond_mem ha hw) (mem_insert_self ..) (mem_insert_self ..)
    rw [unusedFlag,if_pos hu,mul_zero,zero_add]
    exact forced_deletions hv hb ha hne hw
  · obtain ⟨hS,hc,hb',_⟩ := mem_samples.mp hs
    rw [hitSum,not_nonempty_iff_eq_empty.mp h,sum_empty,add_zero]
    exact unused_deletes hS hb' hc
end
end FormalLayers
end
section
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
variable {A : Finset G} {a b : G} {n k t r : ℕ}
def edgeChoices (n k t r : ℕ) :=
  if t = 0 ∧ r+1 ≤ k ∧ k+r+1 ≤ n then (n-2*r-2).choose (k-r-1) else 0
lemma edgeChoices_eq (h : (t,r) ∈ (ranks n).toFinset) (k : ℕ) :
    edgeChoices n k t r = restorations n (k+1) t r 0 := by
  obtain ⟨_,_,hh⟩ := ranks_iff.mp h
  unfold edgeChoices restorations
  rw [binom_eq_choose,binom_eq_choose]
  split_ifs with h₁ h₂ h₂
  · obtain ⟨rfl,_,_⟩ := h₁
    simp only [Nat.add_zero,Nat.sub_zero,Nat.choose_zero_right,one_mul]
    rw [show n-2-2*r=n-2*r-2 by omega,show k+1-r-2=k-r-1 by omega]
  · omega
  · rw [Nat.choose_eq_zero_of_lt (by omega : n+t-2-2*r < k+1+t-r-0-2),mul_zero]
  · rfl
lemma hitSum_eq (hv : UniqueSums A) (hd : Doubling A) (hb : b ∈ A) (ha : a ∈ A)
    (hne : a ≠ b) (k : ℕ) (f : ℕ → ℕ) :
    (∑ S ∈ samples A b a k, hitSum A k f b a S) =
      ∑ tr ∈ (ranks A.card).toFinset, (fullAt A b a tr.1 tr.2).card *
        (edgeChoices A.card k tr.1 tr.2 * f tr.2) := by
  have hm : ∀ p ∈ witnesses A b a (k+1) 0, markFirst b p ∈ samples A b a k :=
    fun _ hp => markFirst_mem hv hb ha hne hp
  unfold hitSum hits
  rw [sum_fiberwise_of_maps_to hm,witnesses,sum_sigma]
  calc
    _ = ∑ m ∈ full A b a, (restorations A.card (k+1) (rowType b a m.1 m.2) m.1.card 0 *
        f m.1.card) := by
      exact sum_congr rfl fun m hm => by
        dsimp only
        rw [sum_const,smul_eq_mul,restored_card (mem_full.mp hm) hv hb ha hne]
    _ = _ := by
      refine (fullRank_sum hv hd hb ha hne
        (fun tr => restorations A.card (k+1) tr.1 tr.2 0 * f tr.2)).trans ?_
      exact sum_congr rfl fun tr ht => by rw [edgeChoices_eq ht]
def edgeCount (A : Finset G) (k : ℕ) (f : ℕ → ℕ) :=
  ∑ tr ∈ (ranks A.card).toFinset, fullCount A tr.1 tr.2 * (edgeChoices A.card k tr.1 tr.2 * f tr.2)
lemma edgeCount_eq (hv : UniqueSums A) (hd : Doubling A) (k : ℕ) (f : ℕ → ℕ) :
    cutSum A k (hitSum A k f) = edgeCount A k f := by
  rw [cutSum,edgeCount,← fullCount_sum A (fun tr => edgeChoices A.card k tr.1 tr.2 * f tr.2)]
  refine sum_congr rfl fun b hb => sum_congr rfl fun a ha => ?_
  exact hitSum_eq hv hd hb (mem_erase.mp ha).2 (mem_erase.mp ha).1 k f
omit [AddCommGroup G] in
lemma cutSum_add (A : Finset G) (k : ℕ) (f g : G → G → Finset G → ℕ) :
    cutSum A k (fun b a S => f b a S + g b a S) = cutSum A k f + cutSum A k g := by
  simp only [cutSum,sum_add_distrib]
omit [AddCommGroup G] in
lemma cutSum_mul (A : Finset G) (k c : ℕ) (f : G → G → Finset G → ℕ) :
    cutSum A k (fun b a S => c * f b a S) = c * cutSum A k f := by
  simp only [cutSum,mul_sum]
omit [AddCommGroup G] in
lemma cutSum_mono {f g : G → G → Finset G → ℕ}
    (h : ∀ b ∈ A, ∀ a ∈ A.erase b, ∀ S ∈ samples A b a k, f b a S ≤ g b a S) :
    cutSum A k f ≤ cutSum A k g := by
  unfold cutSum
  exact sum_le_sum fun b hb => sum_le_sum fun a ha => sum_le_sum (h b hb a ha)
theorem complement_raw (hv : UniqueSums A) (hd : Doubling A) (hk : 1 ≤ k) (hn : k < A.card) :
    sampleSize A.card k ≤ unusedNum A k + unusedNum A (A.card-k) + edgeCount A k (fun _ => 1) := by
  rw [← total_samples hk hn,← unusedFlag_sum,← unusedFlag_sum,
    ← cutSum_complement hn.le,← edgeCount_eq hv hd,← cutSum_add,← cutSum_add]
  exact cutSum_mono fun b _ a ha _ hs =>
    complement_bound hv (mem_erase.mp ha).2 (mem_erase.mp ha).1 hs
theorem deletion_raw (hv : UniqueSums A) (hd : Doubling A) (hk : 1 ≤ k) (hn : k < A.card) :
    (k-1)*unusedNum A k + edgeCount A k id ≤ (A.card-k)*unusedNum A (k-1) := by
  rw [← deletion_sum hk hn.le,← unusedFlag_sum,← edgeCount_eq hv hd,← cutSum_mul,← cutSum_add]
  exact cutSum_mono fun b hb a ha _ hs =>
    deletion_bound hv hb (mem_erase.mp ha).2 (mem_erase.mp ha).1 hs
end
end FormalLayers
end
section
namespace FormalLayers
open Finset
noncomputable section
def freqZ (n : ℕ) (x : Var → ℝ) (s : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ p ∈ xySet n s, f p.1 p.2 * x (.Z s p.1 p.2)
def exchangeMoment (n : ℕ) (x : Var → ℝ) (s i : ℕ) : ℝ :=
  ∑ tr ∈ (ranks n).toFinset,
    ((pairs n:ℝ) * 4^tr.2 * (restorations n s tr.1 tr.2 i:ℝ) / N n) *
      x (.exchange tr.1 tr.2)
def edgeFreq (n : ℕ) (x : Var → ℝ) (k : ℕ) (f : ℕ → ℕ) : ℝ :=
  ∑ tr ∈ (ranks n).toFinset,
    ((f tr.2:ℝ) * 4^tr.2 * (edgeChoices n k tr.1 tr.2:ℝ) /
      ((n-2).choose (k-1):ℝ)) * x (.exchange tr.1 tr.2)
def vacCost (n : ℕ) (x : Var → ℝ) (s i : ℕ) : ℝ :=
  freqZ n x s (fun a b => if a=i then (minUsed s a b:ℝ) - n else 0)
def useScale (n s : ℕ) : ℝ :=
  (n:ℝ) * (n-1).choose (s-2) * (n-(s-1):ℕ) / N n
def tailFreq (n : ℕ) (x : Var → ℝ) (s a b : ℕ) : ℝ :=
  freqZ n x s (fun i j => if a ≤ i ∧ b ≤ j then 1 else 0)
structure LengthProfile (n : ℕ) (x : Var → ℝ) : Prop where
  uBounds : ∀ s, inUnit (x (.U s))
  zBounds : ∀ s i j, inUnit (x (.Z s i j))
  vBounds : ∀ s i, inUnit (x (.vacancy s i))
  qBounds : ∀ k, inUnit (x (.q k))
  opposite : ∀ s ∈ firstHalf n, x (.U s) + x (.U (n-s)) + ((n.choose s:ℝ)+1)/N n ≤ 1
  middle : ∀ s ∈ lengthSet n, 2*s = n → 2*x (.U s) + ((n.choose s:ℝ)+2)/N n ≤ 1
  support : ∀ s ∈ lengthSet n, freqZ n x s (fun _ _ => 1) ≤ x (.U s)
  plain : ∀ s ∈ lengthSet n, freqZ n x s (fun i _ => i) =
    (n:ℝ)*(n-1).choose (s-2) / N n
  triple : ∀ s ∈ lengthSet n, freqZ n x s (fun _ j => j) =
    (tripleCount n (s-2):ℝ) / N n
  moment : ∀ s ∈ lengthSet n, ∀ i ∈ ({0,1,2}:Finset ℕ),
    freqZ n x s (fun a b => localMoment i a b) = exchangeMoment n x s i
  vacant : ∀ s ∈ above n, ∀ i ∈ xSet n s, (n:ℝ) * x (.vacancy s i) + vacCost n x s i ≤ 0
  growth : ∀ s ∈ above n,
    x (.U (s-1)) + ((n-1).choose (s-2):ℝ)/N n +
      (∑ i ∈ xSet n s, x (.vacancy s i)) ≤ x (.U s)
  uses : ∀ s ∈ above n, (∑ i ∈ xSet n s, (n:ℝ)*i*x (.vacancy s i)) =
    useScale n s * x (.q (s-1))
  complement : ∀ k ∈ cutHalf n,
    1 ≤ x (.q k) + x (.q (n-k)) + edgeFreq n x k (fun _ => 1)
  deletion : ∀ k ∈ afterCut n,
    ((k-1:ℕ):ℝ)*x (.q k) + edgeFreq n x k id ≤ ((k-1:ℕ):ℝ)*x (.q (k-1))
structure TailProfile (n : ℕ) (x : Var → ℝ) : Prop where
  tail7x : n = 7 → 21 * x .tri / N n ≤ tailFreq n x 4 3 0
  tail7y : n = 7 → 7 * x .tri / N n ≤ tailFreq n x 4 0 3
  tail10a : n = 10 → 4 * H6 n x / N n ≤ tailFreq n x 5 4 0
  tail10b : n = 10 → 10 * H6 n x / N n ≤ tailFreq n x 5 3 1
  tail10c : n = 10 → 8 * H6 n x / N n ≤ tailFreq n x 6 4 0
  tail12 : n = 12 →
    (36 * H6 n x - 10 * (pairs n:ℝ) * singleMatch x 4) / N n ≤ tailFreq n x 6 4 0
lemma pairs_pos {n : ℕ} (hn : 2 ≤ n) : 0 < pairs n := by
  rw [pairs_eq]
  exact Nat.choose_pos hn
end
end FormalLayers
end
section
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
variable {A : Finset G} {s k i : ℕ} (x : Var → ℝ)
lemma freqZ_val (A : Finset G) (s : ℕ) (f : ℕ → ℕ → ℕ) :
    freqZ A.card (withLayers A x) s (fun a b => (f a b:ℝ)) =
      (bucketSum A s f:ℝ) / N A.card := by
  simp only [freqZ,withLayers,zValue,bucketSum,Nat.cast_sum,Nat.cast_mul,mul_div_assoc,sum_div]
lemma tailFreq_val (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) {a b : ℕ} (h : 0 < a+b) :
    tailFreq A.card (withLayers A x) s a b = (tailCount A s a b:ℝ)/N A.card := by
  have hh := freqZ_val x A s (fun i j => if a ≤ i ∧ b ≤ j then 1 else 0)
  rw [bucket_tail hv hd hs hs' h] at hh
  simpa only [tailFreq,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using hh
lemma exchangeMoment_val (hn : 2 ≤ A.card) (s i : ℕ) :
    exchangeMoment A.card (withLayers A x) s i =
      (↑(∑ tr ∈ (ranks A.card).toFinset,
        fullCount A tr.1 tr.2 * restorations A.card s tr.1 tr.2 i):ℝ) / (2*N A.card) := by
  have hp : (0:ℝ) < pairs A.card := by exact_mod_cast pairs_pos hn
  have hN := N_pos A.card
  simp only [exchangeMoment,withLayers,exchangeMass,Nat.cast_sum,Nat.cast_mul,sum_div]
  refine sum_congr rfl fun tr _ => ?_
  field_simp
lemma edgeFreq_val (hk : 1 ≤ k) (hn : k < A.card) (f : ℕ → ℕ) :
    edgeFreq A.card (withLayers A x) k f = (edgeCount A k f:ℝ) / sampleSize A.card k := by
  have hp : (0:ℝ) < pairs A.card := by exact_mod_cast pairs_pos (show 2 ≤ A.card by omega)
  have hc : (0:ℝ) < (A.card-2).choose (k-1) := by
    exact_mod_cast Nat.choose_pos (show k-1 ≤ A.card-2 by omega)
  rw [sampleSize,← two_pairs]
  simp only [edgeFreq,withLayers,exchangeMass,edgeCount,Nat.cast_sum,Nat.cast_mul,
    Nat.cast_ofNat,sum_div]
  refine sum_congr rfl fun tr _ => ?_
  field_simp
lemma vValue_scaled (hn : 0 < A.card) (s i : ℕ) :
    (A.card:ℝ) * vValue A s i = (vacancyNum A s i:ℝ) / N A.card := by
  have ha : (0:ℝ) < A.card := by exact_mod_cast hn
  rw [vValue]
  field_simp
lemma uValue_unit (hm : Fintype.card G < 2^A.card) (s : ℕ) : inUnit (uValue A s) := by
  refine ⟨div_nonneg (by positivity) (N_pos _).le,(div_le_one (N_pos _)).mpr ?_⟩
  unfold N
  exact_mod_cast (card_le_univ (repeated A s)).trans hm.le
lemma zValue_unit (hm : Fintype.card G < 2^A.card) (s i j : ℕ) : inUnit (zValue A s i j) := by
  refine ⟨div_nonneg (by positivity) (N_pos _).le,(div_le_one (N_pos _)).mpr ?_⟩
  unfold N
  exact_mod_cast (card_le_univ (bucket A s i j)).trans hm.le
lemma vValue_unit (hm : Fintype.card G < 2^A.card) (hn : 0 < A.card) (s i : ℕ) :
    inUnit (vValue A s i) := by
  have hN := N_pos A.card
  have ha : (0:ℝ) < A.card := by exact_mod_cast hn
  unfold inUnit vValue
  refine ⟨by positivity,(div_le_one (mul_pos ha hN)).mpr ?_⟩
  unfold N
  exact_mod_cast (vacancy_le A s i).trans (Nat.mul_le_mul_left A.card hm.le)
omit [Fintype G] in
lemma qValue_unit (A : Finset G) (k : ℕ) : inUnit (qValue A k) := by
  unfold qValue
  split
  · rename_i h
    have hc : (0:ℝ) < sampleSize A.card k := by exact_mod_cast sample_pos h.1 h.2
    exact ⟨div_nonneg (by positivity) hc.le,(div_le_one hc).mpr (by
      exact_mod_cast unusedNum_le h.1 h.2)⟩
  · exact ⟨le_rfl,zero_le_one⟩
lemma normalized_opposite (hv : UniqueSums A) (hm : Fintype.card G < 2^A.card)
    (hs : s ≤ A.card) :
    uValue A s + uValue A (A.card-s) + ((A.card.choose s:ℝ)+1)/N A.card ≤ 1 := by
  rw [uValue,uValue,← add_div,← add_div,div_le_one (N_pos _)]
  unfold N
  exact_mod_cast (show (repeated A s).card + (repeated A (A.card-s)).card +
    (A.card.choose s + 1) ≤ 2^A.card by
      have hh := (opposite_card hv hs).trans_lt hm
      omega)
lemma normalized_middle (hv : UniqueSums A) (hm : Fintype.card G < 2^A.card)
    (hs : 2*s = A.card) (hpos : 0 < s) :
    2*uValue A s + ((A.card.choose s:ℝ)+2)/N A.card ≤ 1 := by
  rw [uValue,← mul_div_assoc,← add_div,div_le_one (N_pos _)]
  unfold N
  exact_mod_cast (show 2*(repeated A s).card + (A.card.choose s + 2) ≤ 2^A.card by
    have hh := middle_card hv hm hs hpos
    omega)
lemma normalized_support (A : Finset G) (s : ℕ) :
    freqZ A.card (withLayers A x) s (fun _ _ => 1) ≤ uValue A s := by
  have h := freqZ_val x A s (fun _ _ => 1)
  simp only [Nat.cast_one] at h
  rw [h,uValue]
  exact div_le_div_of_nonneg_right (by exact_mod_cast bucket_total A s) (N_pos _).le
lemma normalized_plain (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s) (hs' : s ≤ A.card) :
    freqZ A.card (withLayers A x) s (fun i _ => i) =
      (A.card:ℝ) * (A.card-1).choose (s-2) / N A.card := by
  rw [freqZ_val x A s (fun i _ => i),bucket_moment hv hd hs hs' _ rfl]
  have h := first_plain hv (s-2) (by omega)
  rw [Nat.sub_add_cancel hs] at h
  rw [h,Nat.cast_mul]
lemma normalized_triple (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s) (hs' : s ≤ A.card) :
    freqZ A.card (withLayers A x) s (fun _ j => j) =
      (tripleCount A.card (s-2):ℝ) / N A.card := by
  rw [freqZ_val x A s (fun _ j => j),bucket_moment hv hd hs hs' _ rfl]
  have h := first_triple hv (s-2) (by omega)
  rw [Nat.sub_add_cancel hs] at h
  rw [h]
lemma normalized_second (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (i : ℕ) :
    freqZ A.card (withLayers A x) s (fun a b => localMoment i a b) =
      exchangeMoment A.card (withLayers A x) s i := by
  rw [freqZ_val x A s (localMoment i),bucket_moment hv hd hs hs' _ (by
    simp [localMoment,pairs]),exchangeMoment_val x (hs.trans hs'),
    ← second_moments hv hd,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
end
end FormalLayers
end
section
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
variable {A : Finset G} {s k i : ℕ} (x : Var → ℝ)
lemma vacCost_eq (n : ℕ) (x : Var → ℝ) (s i : ℕ) :
    vacCost n x s i =
      freqZ n x s (fun a b => ↑(if a=i then minUsed s a b else 0)) -
      freqZ n x s (fun a _ => ↑(if a=i then n else 0)) := by
  unfold vacCost freqZ
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p.1=i <;> simp [h,sub_mul]
lemma normalized_vacant (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (hi : 1 ≤ i) :
    (A.card:ℝ) * vValue A s i + vacCost A.card (withLayers A x) s i ≤ 0 := by
  rw [vValue_scaled (by omega),vacCost_eq,freqZ_val,freqZ_val,← add_sub_assoc,
    sub_nonpos,← add_div,div_le_div_iff_of_pos_right (N_pos _)]
  exact_mod_cast vacancy_bucket hv hd hs hs' hi
lemma normalized_growth (hv : UniqueSums A) (hs : 2 ≤ s) (hs' : s ≤ A.card) :
    uValue A (s-1) + ((A.card-1).choose (s-2):ℝ)/N A.card +
      (∑ i ∈ xSet A.card s, vValue A s i) ≤ uValue A s := by
  have hn : 0 < A.card := by omega
  have ha : (0:ℝ) < A.card := by exact_mod_cast hn
  have h := growth_filtered hv hn (s-2) (xSet A.card s)
  rw [Nat.sub_add_cancel hs,show s-2+1=s-1 by omega] at h
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [mul_add,mul_add,mul_sum,uValue,uValue,← mul_div_assoc,← mul_div_assoc,
    ← mul_div_assoc]
  simp only [vValue_scaled hn,← sum_div,← add_div]
  rw [div_le_div_iff_of_pos_right (N_pos _)]
  exact_mod_cast h
lemma normalized_uses (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) :
    (∑ i ∈ xSet A.card s, (A.card:ℝ)*i*vValue A s i) =
      useScale A.card s * qValue A (s-1) := by
  have hn : 0 < A.card := by omega
  have h₁ : 1 ≤ s-1 := by omega
  have h₂ : s-1 < A.card := by omega
  have hc : (0:ℝ) < sampleSize A.card (s-1) := by exact_mod_cast sample_pos h₁ h₂
  have he : useScale A.card s = (sampleSize A.card (s-1):ℝ) / N A.card := by
    rw [useScale,sample_choose h₁ h₂,show s-1-1=s-2 by omega,Nat.cast_mul,Nat.cast_mul]
  calc
    _ = (↑(∑ i ∈ xSet A.card s, i * vacancyNum A s i):ℝ) / N A.card := by
      rw [Nat.cast_sum,sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_comm (A.card:ℝ),mul_assoc,vValue_scaled hn,← mul_div_assoc,Nat.cast_mul]
    _ = _ := by
      rw [vacancy_weighted hv hd hs hs',he,qValue,if_pos ⟨h₁,h₂⟩]
      field_simp
lemma normalized_complement (hv : UniqueSums A) (hd : Doubling A) (hk : 1 ≤ k)
    (hn : k < A.card) :
    1 ≤ qValue A k + qValue A (A.card-k) +
      edgeFreq A.card (withLayers A x) k (fun _ => 1) := by
  have hc : (0:ℝ) < sampleSize A.card k := by exact_mod_cast sample_pos hk hn
  rw [edgeFreq_val x hk hn,qValue,qValue,if_pos ⟨hk,hn⟩,if_pos (by omega),
    sample_symm hk hn,← add_div,← add_div,one_le_div hc]
  exact_mod_cast complement_raw hv hd hk hn
lemma normalized_deletion (hv : UniqueSums A) (hd : Doubling A) (hk : 2 ≤ k)
    (hn : k < A.card) :
    ((k-1:ℕ):ℝ)*qValue A k + edgeFreq A.card (withLayers A x) k id ≤
      ((k-1:ℕ):ℝ)*qValue A (k-1) := by
  have hk' : 1 ≤ k := by omega
  have hc : (0:ℝ) < sampleSize A.card k := by exact_mod_cast sample_pos hk' hn
  have hp : (0:ℝ) < sampleSize A.card (k-1) := by
    exact_mod_cast sample_pos (show 1 ≤ k-1 by omega) (by omega : k-1 < A.card)
  have he : ((k-1:ℕ):ℝ)*qValue A (k-1) =
      ((A.card-k:ℕ):ℝ)*(unusedNum A (k-1):ℝ)/sampleSize A.card k := by
    rw [qValue,if_pos (by omega),← mul_div_assoc,div_eq_div_iff hp.ne' hc.ne']
    have hr : ((A.card-k:ℕ):ℝ)*(sampleSize A.card (k-1):ℝ) =
        ((k-1:ℕ):ℝ)*(sampleSize A.card k:ℝ) := by exact_mod_cast sample_ratio hk hn
    rw [mul_right_comm,mul_right_comm ((A.card-k:ℕ):ℝ),hr]
  rw [he,edgeFreq_val x hk' hn,qValue,if_pos ⟨hk',hn⟩,← mul_div_assoc,
    ← add_div,div_le_div_iff_of_pos_right hc]
  exact_mod_cast deletion_raw hv hd hk' hn
theorem concrete_lengths (hv : UniqueSums A) (hd : Doubling A) (hn : 6 ≤ A.card)
    (hm : Fintype.card G < 2^A.card) :
    LengthProfile A.card (withLayers A x) where
  uBounds := uValue_unit hm
  zBounds := zValue_unit hm
  vBounds := vValue_unit hm (by omega)
  qBounds := qValue_unit A
  opposite s hs := normalized_opposite hv hm
    (length_bounds hn (mem_filter.mp hs).1).2
  middle s hs e := normalized_middle hv hm e (by have := length_bounds hn hs; omega)
  support := fun s _ => normalized_support x A s
  plain s hs := normalized_plain x hv hd (length_bounds hn hs).1 (length_bounds hn hs).2
  triple s hs := normalized_triple x hv hd (length_bounds hn hs).1 (length_bounds hn hs).2
  moment s hs i _ := normalized_second x hv hd (length_bounds hn hs).1
    (length_bounds hn hs).2 i
  vacant s hs i hi := normalized_vacant x hv hd (length_bounds hn (mem_filter.mp hs).1).1
    (length_bounds hn (mem_filter.mp hs).1).2 (xSet_iff.mp hi).1
  growth s hs := normalized_growth hv (length_bounds hn (mem_filter.mp hs).1).1
    (length_bounds hn (mem_filter.mp hs).1).2
  uses s hs := normalized_uses hv hd (length_bounds hn (mem_filter.mp hs).1).1
    (length_bounds hn (mem_filter.mp hs).1).2
  complement k hk := by
    have hh := cut_bounds hn (mem_filter.mp hk).1
    exact normalized_complement x hv hd (by omega) (by omega)
  deletion k hk := by
    have hh := cut_bounds hn (mem_filter.mp hk).1
    exact normalized_deletion x hv hd hh.1 (by omega)
end
end FormalLayers
end
section
namespace FormalLayers
open Finset FormalExchange
open FormalCuts
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {x : Var → ℝ}
theorem exchange_transport (he : ExchangeProfile A.card x)
    (hx : ∀ t r, x (.exchange t r) = exchangeMass A t r) :
    ExchangeProfile A.card (withLayers A x) where
  fracBounds := he.fracBounds
  massBounds := he.massBounds
  exchangeBounds t r := by
    change inUnit (exchangeMass A t r)
    rw [← hx]
    exact he.exchangeBounds t r
  triBounds := he.triBounds
  rank t r h := by
    change exchangeMass A t r = rankValue A.card x t r
    rw [← hx,he.rank t r h]
  total := he.total
  helpers := he.helpers
  orderThree := he.orderThree
  separation := he.separation
  matchTwo := he.matchTwo
  matchThree := he.matchThree
  matchMass := he.matchMass
  missingTwo := he.missingTwo
  missingMass := he.missingMass
  properLimit := he.properLimit
  properSep := he.properSep
  endpoints := he.endpoints
  joint := he.joint
  siblings := he.siblings
  triangle := he.triangle
  isolated := he.isolated
  last := he.last
  domain := he.domain
  five := he.five
  six := he.six
  together := he.together
  small := he.small
  noneSix := he.noneSix
  oneSix := he.oneSix
  excludeFive := he.excludeFive
  pathMin := he.pathMin
  pathMax := he.pathMax
  four := he.four
  three := he.three
theorem concrete_profiles (board : Board A) (hn : 6 ≤ A.card) (h15 : 15 ≤ A.card) (hm : M < 2^A.card)
    (he : ExchangeProfile A.card (FormalExchange.profile A)) :
    let y := withLayers A (FormalExchange.profile A)
    ExchangeProfile A.card y ∧ LengthProfile A.card y ∧ TailProfile A.card y := by
  have hm' : Fintype.card (ZMod M) < 2^A.card := by rwa [ZMod.card]
  refine ⟨exchange_transport he (fun _ _ => rfl),
    concrete_lengths _ (unique_of_valid board.valid) board.double hn hm',
    ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩⟩
end
end FormalLayers
end
section
namespace FormalLayers
open Finset
noncomputable section
def Admissible (w : Row → ℝ) : Prop := ∀ r, Row.eqn r = false → 0 ≤ w r
def gate (p : Prop) [Decidable p] : ℝ := if p then 1 else 0
lemma gate_yes {p : Prop} [Decidable p] (h : p) : gate p = 1 := if_pos h
lemma gate_no {p : Prop} [Decidable p] (h : ¬ p) : gate p = 0 := if_neg h
lemma gate_mul (p : Prop) [Decidable p] (a : ℝ) :
    gate p * a = if p then a else 0 := by
  by_cases h : p <;> simp [gate,h]
lemma gate_and (p q : Prop) [Decidable p] [Decidable q] : gate (p ∧ q) = gate p * gate q := by
  by_cases h : p <;> simp [gate,h]
lemma guarded {p : Prop} [Decidable p] {x : ℝ} (h : p → x ≤ 0) : gate p * x ≤ 0 := by
  rw [gate_mul]
  split <;> first | exact h (by assumption) | exact le_rfl
lemma weight_nonpos {w : Row → ℝ} (hw : Admissible w) (r : Row)
    (hr : Row.eqn r = false) {x : ℝ} (h : x ≤ 0) : w r * x ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (hw r hr) h
lemma guarded_weight {w : Row → ℝ} (hw : Admissible w) (r : Row)
    (hr : Row.eqn r = false) {p : Prop} [Decidable p] {x : ℝ} (h : p → x ≤ 0) :
    gate p * (w r * x) ≤ 0 := guarded fun hp => weight_nonpos hw r hr (h hp)
lemma eval_empty (w : Row → ℝ) : evalCol [] w = 0 := rfl
lemma eval_cons (w : Row → ℝ) (r : Row) (m : ℤ) (d : ℕ) (u : C) :
    evalCol (e r m d :: u) w = (m:ℝ) / d * w r + evalCol u w := by
  simp only [evalCol,e,List.map_cons,List.sum_cons]
lemma eval_append (w : Row → ℝ) (u v : C) :
    evalCol (u ++ v) w = evalCol u w + evalCol v w := by
  simp only [evalCol,List.map_append,List.sum_append]
lemma eval_if (w : Row → ℝ) (p : Prop) [Decidable p] (u v : C) :
    evalCol (if p then u else v) w = if p then evalCol u w else evalCol v w := by
  split <;> rfl
lemma eval_gate (w : Row → ℝ) (p : Prop) [Decidable p] (u : C) :
    evalCol (if p then u else []) w = gate p * evalCol u w := by
  rw [eval_if,gate_mul,eval_empty]
def blockVal (x : Var → ℝ) (w : Row → ℝ) (b : List Part) :=
  (b.map (Block.value x w)).sum
lemma block_nil (x : Var → ℝ) (w : Row → ℝ) : blockVal x w [] = 0 := rfl
lemma block_cons (x : Var → ℝ) (w : Row → ℝ) (g : Part) (b : List Part) :
    blockVal x w (g::b) = Block.value x w g + blockVal x w b := by
  simp only [blockVal,List.map_cons,List.sum_cons]
lemma block_append (x : Var → ℝ) (w : Row → ℝ) (a b : List Part) :
    blockVal x w (a++b) = blockVal x w a + blockVal x w b := by
  simp only [blockVal,List.map_append,List.sum_append]
variable {ι : Type} [DecidableEq ι] {L : List ι}
lemma eval_flat (w : Row → ℝ) (h : L.Nodup) (f : ι → C) :
    evalCol (L.flatMap f) w = ∑ i ∈ L.toFinset, evalCol (f i) w := by
  rw [List.sum_toFinset _ h]
  clear h
  induction L with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,eval_append,ih,List.map_cons,List.sum_cons]
lemma block_flat (x : Var → ℝ) (w : Row → ℝ) (h : L.Nodup) (f : ι → List Part) :
    blockVal x w (L.flatMap f) = ∑ i ∈ L.toFinset, blockVal x w (f i) := by
  rw [List.sum_toFinset _ h]
  clear h
  induction L with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,block_append,ih,List.map_cons,List.sum_cons]
lemma block_map (x : Var → ℝ) (w : Row → ℝ) (h : L.Nodup) (f : ι → Part) :
    blockVal x w (L.map f) = ∑ i ∈ L.toFinset, Block.value x w (f i) := by
  rw [List.sum_toFinset _ h,blockVal,List.map_map]
  rfl
lemma classes_nodup : classes.Nodup := by decide
lemma higher_nodup : higherClasses.Nodup := by decide
lemma lengths_nodup (n : ℕ) : (lengths n).Nodup := List.nodup_range' ..
lemma cuts_nodup (n : ℕ) : (cuts n).Nodup := List.nodup_range' ..
lemma of_admissible {n : ℕ} {x : Var → ℝ} (hx : Bounded x)
    (h : ∀ w, Admissible w → (matrix n).eval x w ≤ 0) : Profile n x := by
  classical
  have hs : Supported ((matrix n).eval x) :=
    (supported_col (matrix n).fixed).add (Supported.sum (matrix n).blocks
      (fun g w => Block.value x w g) fun g => g.supported x)
  obtain ⟨S,hs⟩ := hs
  refine ⟨hx,fun r => ?_⟩
  have hi : Admissible (unitRow r) := by
    intro i _
    unfold unitRow
    split <;> simp
  change if Row.eqn r then _ else _
  split
  · rename_i he
    have hj : Admissible (fun i => -unitRow r i) := by
      intro i hf
      have hne : r ≠ i := fun e => by rw [← e,he] at hf; contradiction
      simp [unitRow,hne]
    have hn := h _ hj
    rw [hs S (Subset.refl _) _,show (∑ i ∈ S, -unitRow r i *
      (matrix n).eval x (unitRow i)) = -(matrix n).eval x (unitRow r) by
        rw [hs S (Subset.refl _) (unitRow r)]
        simp only [neg_mul,sum_neg_distrib]] at hn
    exact le_antisymm (h _ hi) (neg_nonpos.mp hn)
  · exact h _ hi
lemma bounded_profiles {n : ℕ} {x : Var → ℝ} (he : ExchangeProfile n x)
    (hl : LengthProfile n x) : Bounded x := by
  intro v
  cases v with
  | p m j => exact he.fracBounds m j
  | mass m j t r => exact he.massBounds m j t r
  | exchange t r => exact he.exchangeBounds t r
  | tri => exact he.triBounds
  | U s => exact hl.uBounds s
  | q k => exact hl.qBounds k
  | vacancy s i => exact hl.vBounds s i
  | Z s i j => exact hl.zBounds s i j
end
end FormalLayers
end
section
namespace FormalLayers
open Finset
noncomputable section
variable (x : Var → ℝ) (w : Row → ℝ)
def rankReceipt (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) :=
  ∑ tr ∈ (ranks n).toFinset, w (.rank tr.1 tr.2) * x (.exchange tr.1 tr.2)
def secondDue (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (s : ℕ) :=
  ∑ i ∈ ({0,1,2}:Finset ℕ), w (.moment s i) * exchangeMoment n x s i
def edgeDue (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (k : ℕ) :=
  gate (low n < k) * (w (.deletion k) * edgeFreq n x k id) -
  gate (2*k ≤ n) * (w (.complement k) * edgeFreq n x k (fun _ => 1))
def momentCoeff (n s t r i : ℕ) : ℝ :=
  (pairs n:ℝ) * 4^r * (restorations n s t r i:ℝ) / N n
def edgeCoeff (n k t r : ℕ) (f : ℕ → ℕ) : ℝ :=
  (f r:ℝ) * 4^r * (edgeChoices n k t r:ℝ) / ((n-2).choose (k-1):ℝ)
def momentWeight (w : Row → ℝ) (n s t r : ℕ) :=
  ∑ i ∈ ({0,1,2}:Finset ℕ), w (.moment s i) * momentCoeff n s t r i
def edgeWeight (w : Row → ℝ) (n k t r : ℕ) :=
  gate (low n < k) * (w (.deletion k) * edgeCoeff n k t r id) -
  gate (2*k ≤ n) * (w (.complement k) * edgeCoeff n k t r (fun _ => 1))
lemma eval_momentTerms (n t r s : ℕ) :
    evalCol (momentTerms n t r s) w = - momentWeight w n s t r := by
  simp only [momentTerms,List.filterMap_cons,List.filterMap_nil,momentWeight,
    sum_insert (by decide : (0:ℕ) ∉ ({1,2}:Finset ℕ)),
    sum_insert (by decide : (1:ℕ) ∉ ({2}:Finset ℕ)),sum_singleton,momentCoeff]
  split_ifs <;>
    simp_all only [eval_cons,eval_empty,Int.cast_neg,Int.cast_natCast,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Nat.cast_zero,
      mul_zero,zero_div,add_zero,zero_add,N,neg_div] <;> ring
lemma eval_edgeTerms (n t r k : ℕ) :
    gate (t=0) * evalCol (edgeTerms n r k) w = edgeWeight w n k t r := by
  by_cases ht : t=0
  · subst t
    by_cases h : r+1 ≤ k ∧ k+r+1 ≤ n
    · simp only [edgeTerms,if_pos h,edgeWeight,edgeCoeff,edgeChoices,true_and,eval_append,
        eval_gate,eval_cons,eval_empty,id_eq,binom_eq_choose,gate_yes True.intro,
        Int.cast_neg,Int.cast_natCast,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,
        Nat.cast_ofNat,Nat.cast_mul,Nat.cast_one,add_zero]
      ring
    · simp only [edgeTerms,if_neg h,edgeWeight,edgeCoeff,edgeChoices,true_and,eval_empty,
        Nat.cast_zero,mul_zero,zero_div,sub_zero]
  · rw [gate_no ht,zero_mul]
    simp [edgeWeight,edgeCoeff,edgeChoices,ht]
lemma eval_exchangeTerms (n t r : ℕ) :
    evalCol (exchangeTerms n t r) w =
      - w (.rank t r) - (∑ s ∈ lengthSet n, momentWeight w n s t r) +
      (∑ k ∈ cutSet n, edgeWeight w n k t r) := by
  simp only [exchangeTerms,eval_append,eval_cons,eval_empty,
    eval_flat w (lengths_nodup n),eval_gate,eval_flat w (cuts_nodup n),mul_sum,
    eval_edgeTerms,eval_momentTerms,sum_neg_distrib,Int.cast_neg,Int.cast_one,
    Nat.cast_one,div_one,neg_mul,one_mul,add_zero,sub_eq_add_neg,cutSet,lengthSet]
lemma moment_transpose (n s : ℕ) :
    (∑ tr ∈ (ranks n).toFinset, x (.exchange tr.1 tr.2) * momentWeight w n s tr.1 tr.2) =
      secondDue n x w s := by
  simp only [momentWeight,mul_sum,secondDue,exchangeMoment,momentCoeff]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma edge_transpose (n k : ℕ) :
    (∑ tr ∈ (ranks n).toFinset, x (.exchange tr.1 tr.2) * edgeWeight w n k tr.1 tr.2) =
      edgeDue n x w k := by
  simp only [edgeWeight,edgeDue,edgeFreq,edgeCoeff,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring
lemma exchangeBlocks_eq (n : ℕ) :
    blockVal x w (exchangeBlocks n) =
      - rankReceipt n x w - (∑ s ∈ lengthSet n, secondDue n x w s) +
        (∑ k ∈ cutSet n, edgeDue n x w k) := by
  rw [exchangeBlocks,block_map x w (ranks_nodup n)]
  simp only [Block.value,eval_exchangeTerms,mul_add,mul_sub,mul_neg,sum_add_distrib,
    sum_sub_distrib,sum_neg_distrib,mul_sum]
  rw [sum_comm (t:=lengthSet n),sum_comm (t:=cutSet n)]
  simp only [moment_transpose,edge_transpose,rankReceipt]
  congr 3
  exact sum_congr rfl fun _ _ => mul_comm _ _
end
end FormalLayers
end
section
namespace FormalLayers
open Finset
noncomputable section
variable {n : ℕ} (x : Var → ℝ) (w : Row → ℝ)
def pairRank (w : Row → ℝ) (m : ℤ) := gate (0 ≤ m) * (w (.rank m.toNat 1)/4)
def massRank (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (m j : ℤ) :=
  ∑ tr ∈ higherRanks n m j, w (.rank tr.1 tr.2) * x (.mass m j tr.1 tr.2)
lemma higherRanks_iff {m j : ℤ} {tr : ℕ × ℕ} :
    tr ∈ higherRanks n m j ↔ tr ∈ (ranks n).toFinset ∧ massAllowed m j tr.1 tr.2 := by
  simp only [higherRanks,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
lemma rank_split (he : ExchangeProfile n x) (tr : ℕ × ℕ) (h : tr ∈ (ranks n).toFinset) :
    x (.exchange tr.1 tr.2) =
      (∑ c ∈ classes.toFinset, if c.1 = (tr.1:ℤ) ∧ tr.2 = 1 then frac x c.1 c.2/4 else 0) +
      (∑ c ∈ higherClasses.toFinset, if tr ∈ higherRanks n c.1 c.2 then
        x (.mass c.1 c.2 tr.1 tr.2) else 0) := by
  rw [he.rank _ _ (List.mem_toFinset.mp h),rankValue]
  by_cases hr : tr.2 = 1
  · have hh (m j : ℤ) : tr ∉ higherRanks n m j := by
      intro hx
      have hk := (higherRanks_iff.mp hx).2.1
      omega
    simp only [hh,if_false,sum_const_zero,add_zero,hr,if_true,and_true]
  · simp only [hr,if_false,and_false,sum_const_zero,zero_add]
lemma pairRank_eq (hn : 6 ≤ n) (m j : ℤ) (hc : (m,j) ∈ classes.toFinset) :
    (∑ tr ∈ (ranks n).toFinset, w (.rank tr.1 tr.2) *
      (if m=(tr.1:ℤ) ∧ tr.2=1 then frac x m j/4 else 0)) = frac x m j * pairRank w m := by
  have hm : m ≤ 2 := by
    exact (show ∀ c ∈ classes.toFinset, c.1 ≤ 2 from by decide) _ hc
  by_cases h : 0 ≤ m
  · have hk : (m.toNat,1) ∈ (ranks n).toFinset := ranks_iff.mpr (by omega)
    rw [sum_eq_single_of_mem _ hk]
    · simp only [pairRank,gate_yes h,Int.toNat_of_nonneg h,true_and,if_true]
      ring
    · intro tr _ hne
      have he : ¬(m=(tr.1:ℤ) ∧ tr.2=1) := by
        intro e
        exact hne (Prod.ext (by dsimp only; omega) e.2)
      rw [if_neg he,mul_zero]
  · rw [pairRank,gate_no h,zero_mul,mul_zero]
    refine sum_eq_zero fun tr _ => ?_
    rw [if_neg (by omega : ¬(m=(tr.1:ℤ) ∧ tr.2=1)),mul_zero]
lemma massRank_eq (n : ℕ) (m j : ℤ) :
    (∑ tr ∈ (ranks n).toFinset, w (.rank tr.1 tr.2) *
      (if tr ∈ higherRanks n m j then x (.mass m j tr.1 tr.2) else 0)) =
      massRank n x w m j := by
  have he : (ranks n).toFinset.filter (· ∈ higherRanks n m j) = higherRanks n m j := by
    ext tr
    rw [mem_filter,higherRanks_iff]
    tauto
  simp only [mul_ite,mul_zero,← sum_filter,he,massRank]
lemma rankReceipt_eq (hn : 6 ≤ n) (he : ExchangeProfile n x) :
    rankReceipt n x w =
      (∑ c ∈ classes.toFinset, frac x c.1 c.2 * pairRank w c.1) +
      (∑ c ∈ higherClasses.toFinset, massRank n x w c.1 c.2) := by
  calc
    _ = ∑ tr ∈ (ranks n).toFinset, w (.rank tr.1 tr.2) * (
      (∑ c ∈ classes.toFinset, if c.1 = (tr.1:ℤ) ∧ tr.2 = 1 then frac x c.1 c.2/4 else 0) +
      (∑ c ∈ higherClasses.toFinset, if tr ∈ higherRanks n c.1 c.2 then
        x (.mass c.1 c.2 tr.1 tr.2) else 0)) :=
      sum_congr rfl fun tr h => by rw [rank_split x he tr h]
    _ = _ := by
      simp only [mul_add,mul_sum,sum_add_distrib]
      rw [sum_comm (t:=classes.toFinset),sum_comm (t:=higherClasses.toFinset)]
      exact congrArg₂ (· + ·) (sum_congr rfl fun c hc => pairRank_eq x w hn _ _ hc)
        (sum_congr rfl fun _ _ => massRank_eq x w n _ _)
lemma higherClasses_iff {c : ℤ × ℤ} :
    c ∈ higherClasses.toFinset ↔ c ∈ classes.toFinset ∧ c.1 ≤ 0 := by
  simp only [higherClasses,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
lemma pairCaps_eq :
    (∑ c ∈ classes.toFinset, frac x c.1 c.2 * evalCol (classLimits c.1 c.2) w) =
      ∑ c ∈ higherClasses.toFinset, frac x c.1 c.2 * evalCol (classLimits c.1 c.2) w := by
  symm
  refine sum_subset (fun c h => (higherClasses_iff.mp h).1) fun c hc h => ?_
  have h₀ : 0 < c.1 := by
    by_contra! hle
    exact h (higherClasses_iff.mpr ⟨hc,hle⟩)
  rw [classLimits,if_neg (by omega : c.1 ≠ 0),if_neg (by omega : c.1 ≠ -1),
    eval_empty,mul_zero]
end
end FormalLayers
end
section
namespace FormalLayers
open Finset
noncomputable section
variable (x : Var → ℝ) (w : Row → ℝ)
def inc4 (n : ℕ) (w : Row → ℝ) :=
  gate (n=10) * ((pairs n:ℝ) * w .four)
def inc5 (n : ℕ) (w : Row → ℝ) :=
  w .five + gate (n ≤ 13) * (6 * w .together) + gate (n ≤ 12) * w .excludeFive
def inc6 (n : ℕ) (w : Row → ℝ) :=
  let d : ℝ := pairs n
  w .six + gate (n ≤ 13) * (5*w .together) + gate (n ≤ 9)*w .noneSix +
  gate (n ≤ 14)*w .oneSix + gate (n ≤ 12)*(5*((n/5:ℕ):ℝ)/6*w .excludeFive) +
  gate (10 ≤ n ∧ n ≤ 12) * (((12-n:ℕ):ℝ)*d/6*w .pathMin - 2*d/6*w .pathMax) +
  gate (n=10) * (8*d/6*w .four + 27*d/6*w .three +
    4*d/(6*N n)*w .tail10a + 10*d/(6*N n)*w .tail10b + 8*d/(6*N n)*w .tail10c) +
  gate (n=12) * (36*d/(6*N n)*w .tail12)
lemma incidences_eq (n : ℕ) (a b c : ℤ) :
    evalCol (incidences n a b c) w = (a:ℝ)*inc4 n w + b*inc5 n w + c*inc6 n w := by
  simp only [incidences,inc4,inc5,inc6,eval_append,eval_gate,eval_cons,eval_empty,
    Int.cast_neg,Int.cast_ofNat,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_ofNat,
    Nat.cast_mul,Nat.cast_one,Nat.cast_pow,N,add_zero,div_one]
  ring
lemma triTerms_eq (n : ℕ) :
    evalCol (triTerms n) w =
      w .triangle + 2*w .isolated - w (.last 2) - 2*inc4 n w + inc5 n w -
      gate (n ≤ 7) * (2*w .small) +
      gate (n=7) * (21/N n * w .tail7x + 7/N n * w .tail7y) := by
  simp only [triTerms,eval_append,eval_gate,eval_cons,eval_empty,incidences_eq,N,
    Int.cast_neg,Int.cast_one,Int.cast_zero,Int.cast_ofNat,Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_one,add_zero,div_one]
  ring
def domainFactor (j : ℤ) : ℝ := if 3 ≤ j then 1 else if j=2 then 1/3 else 0
def pairBase (w : Row → ℝ) (m j : ℤ) :=
  w .total + ((j.natAbs:ℝ) - gate (m=0)*2) * w .helpers + domainFactor j * w .domain
def pairOther (n : ℕ) (w : Row → ℝ) (m j : ℤ) :=
  let d : ℝ := pairs n
  let v (k : ℤ) := gate (m = -1 ∧ j=k)
  let b (k : ℤ) := gate (m = 1 ∧ j=k)
  gate (m=2) * (d*w .orderThree) - gate ((m=0 ∨ m=1) ∧ j=1)*w .siblings -
  b 2 * w .triangle - 3*(v 4-b 4)*w .isolated +
  gate (2 ≤ j ∧ j ≤ 4) * ((b j - v j)*w (.last j.toNat)) +
  (v 3-b 3+2*b 2)*inc4 n w + (v 4-b 4+2*b 3)*inc5 n w + (v 5+2*b 4)*inc6 n w +
  gate (n ≤ 7) * ((3*(v 4-b 4)+b 3)*w .small) +
  gate (10 ≤ n ∧ n ≤ 12) * (d*b 4*w .pathMax - d*b 4*w .pathMin) +
  gate (n=10) * (d*v 2*w .three) - gate (n=12) * (10*d*b 4/N n*w .tail12)
lemma domain_term (j : ℤ) :
    evalCol (if 3 ≤ j then [e .domain 1] else if j=2 then [e .domain 1 3] else []) w =
      domainFactor j * w .domain := by
  unfold domainFactor
  split_ifs <;> simp [eval_cons,eval_empty]
set_option maxHeartbeats 800000 in
lemma pairTerms_eq (n : ℕ) (m j : ℤ) :
    evalCol (pairTerms n m j) w = pairBase w m j + evalCol (classLimits m j) w +
      pairRank w m + pairOther n w m j := by
  simp only [pairTerms,eval_append,domain_term,eval_gate,eval_cons,eval_empty,incidences_eq,
    Int.cast_add,Int.cast_neg,Int.cast_sub,Int.cast_mul,Int.cast_one,Int.cast_ofNat,
    Int.cast_ite,Int.cast_natCast,Int.cast_zero,Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow,
    add_zero,div_one,pairBase,pairRank,pairOther,N,← gate_mul]
  ring
end
end FormalLayers
end
section
namespace FormalLayers
open Finset
noncomputable section
variable {n : ℕ} (x : Var → ℝ) (w : Row → ℝ)
def capMass (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (m j : ℤ) :=
  ∑ tr ∈ higherRanks n m j, x (.mass m j tr.1 tr.2) * evalCol (massLimits m j tr.1 tr.2) w
def classCap (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (m j : ℤ) :=
  frac x m j * evalCol (classLimits m j) w + capMass n x w m j
lemma capMass_match (n : ℕ) (j : ℤ) :
    capMass n x w 0 j =
      w (.cap 0 j .separation) * weightedMass n x 0 j (sepWeight 0) +
      w (.cap 0 j .twos) * countAt n x 0 j 2 +
      w (.cap 0 j .threes) * (countAt n x 0 j 3 + 2*countAt n x 0 j 2) +
      w (.cap 0 j .mass) * (higherMass n x 0 j - (1/12-67/1024)*countAt n x 0 j 2) +
      w (.cap 0 j .slope) * (higherMass n x 0 j - (1/12-67/1024)*countAt n x 0 j 2 +
        (3/2048)*countAt n x 0 j 3) := by
  simp only [capMass,countAt,higherMass,weightedMass,mul_sum,← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun tr _ => ?_
  simp only [massLimits,sepWeight,if_true,eval_append,eval_cons,eval_empty,
    binom_eq_choose,Int.cast_pow,Int.cast_ofNat,add_zero]
  split_ifs <;> try omega
  all_goals
    simp_all only [eval_cons,eval_empty,Int.cast_one,Int.cast_ofNat,
      Nat.cast_one,Nat.cast_ofNat,add_zero,div_one]
    ring
lemma classCap_match (n : ℕ) (j : ℤ) :
    classCap n x w 0 j =
      w (.cap 0 j .separation) * (weightedMass n x 0 j (sepWeight 0) - frac x 0 j) +
      w (.cap 0 j .twos) * (countAt n x 0 j 2 - frac x 0 j) +
      w (.cap 0 j .threes) * (countAt n x 0 j 3 + 2*countAt n x 0 j 2 -
        (3-(j:ℝ))*frac x 0 j) +
      w (.cap 0 j .mass) * (higherMass n x 0 j -
        ((67/256+0)/4*frac x 0 j - 0*countAt n x 0 j 3/4 +
          (1/12-67/1024)*countAt n x 0 j 2)) +
      w (.cap 0 j .slope) * (higherMass n x 0 j -
        ((67/256+3/512)/4*frac x 0 j - (3/512)*countAt n x 0 j 3/4 +
          (1/12-67/1024)*countAt n x 0 j 2)) := by
  rw [classCap,capMass_match]
  simp only [classLimits,if_true,eval_cons,eval_empty,Int.cast_neg,Int.cast_sub,
    Int.cast_ofNat,Int.cast_one,Nat.cast_one,Nat.cast_ofNat,div_one,add_zero]
  ring
lemma capMatch_le (hw : Admissible w) (he : ExchangeProfile n x) (j : ℤ)
    (hj : (0,j) ∈ higherClasses) : classCap n x w 0 j ≤ 0 := by
  rw [classCap_match]
  exact add_nonpos (add_nonpos (add_nonpos (add_nonpos
    (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.separation 0 j hj)))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.matchTwo j hj))))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.matchThree j hj))))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.matchMass j hj 0 (.inl rfl)))))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.matchMass j hj (3/512) (.inr rfl))))
end
end FormalLayers
end
section
namespace FormalLayers
open Finset
noncomputable section
variable {n : ℕ} (x : Var → ℝ) (w : Row → ℝ)
def properSeparated (n : ℕ) (x : Var → ℝ) (j : ℤ) :=
  weightedMass n x (-1) j (fun t r =>
    if t = 0 then (4:ℝ)^r / (Nat.choose (2*r-j.toNat) r : ℝ) else 0)
def endingMass (n : ℕ) (x : Var → ℝ) (j : ℤ) :=
  weightedMass n x (-1) j (fun t r => if t=2 ∨ r<j.toNat then 1 else 0)
lemma capMass_missing (n : ℕ) (j : ℤ) :
    capMass n x w (-1) j =
      w (.cap (-1) j .separation) * weightedMass n x (-1) j (sepWeight (-1)) +
      w (.cap (-1) j .twos) * countAt n x (-1) j 2 +
      w (.cap (-1) j .mass) * higherMass n x (-1) j +
      w (.cap (-1) j .slope) * (higherMass n x (-1) j + (3/512)*countAt n x (-1) j 2) +
      gate (1 ≤ j) * (w (.cap (-1) j .proper) * properPart n x (-1) j +
        w (.cap (-1) j .properSep) * properSeparated n x j) +
      gate (2 ≤ j) * (w (.cap (-1) j .endpoint) * endingMass n x j +
        w (.cap (-1) j .joint) * higherMass n x (-1) j) := by
  simp only [capMass,countAt,higherMass,properPart,properSeparated,endingMass,weightedMass,
    mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun tr _ => ?_
  have h₀ : (-1:ℤ) ≠ 0 := by decide
  by_cases hr : tr.2 = 2 <;>
    simp only [massLimits,sepWeight,if_neg h₀,hr,if_true,if_false,eval_append,eval_cons,eval_gate,
      eval_empty,binom_eq_choose,Int.cast_pow,Int.cast_ofNat,Nat.cast_ofNat,Int.cast_one,
      Nat.cast_one,add_zero,div_one,← gate_mul,gate_and] <;> ring
lemma missing_pair (j : ℤ) :
    evalCol (classLimits (-1) j) w =
      -w (.cap (-1) j .separation) -
      w (.cap (-1) j .twos) * (if 3 ≤ j then 2 else 3) -
      w (.cap (-1) j .mass) * (67/256) -
      w (.cap (-1) j .slope) * (137/512) -
      gate (1 ≤ j) * (w (.cap (-1) j .proper) * helperLimit j + w (.cap (-1) j .properSep)) -
      gate (2 ≤ j) * (w (.cap (-1) j .endpoint) * (9/64) +
        w (.cap (-1) j .joint) * (9/64 + helperLimit j)) := by
  simp only [classLimits,show (-1:ℤ) ≠ 0 by decide,if_false,if_true,eval_append,
    eval_cons,eval_empty,Int.cast_ite,Int.cast_neg,Int.cast_one,Int.cast_ofNat,
    Nat.cast_one,Nat.cast_ofNat,div_one,add_zero,helperLimit,gate]
  split_ifs <;> try omega
  all_goals
    simp only [eval_append,eval_cons,eval_empty,Int.cast_neg,Int.cast_one,Int.cast_ofNat,
      Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,div_one,add_zero]
    ring
lemma classCap_missing (n : ℕ) (j : ℤ) :
    classCap n x w (-1) j =
      w (.cap (-1) j .separation) * (weightedMass n x (-1) j (sepWeight (-1)) - unmatched x j) +
      w (.cap (-1) j .twos) * (countAt n x (-1) j 2 -
        (if 3 ≤ j then 2 else 3)*unmatched x j) +
      w (.cap (-1) j .mass) * (higherMass n x (-1) j -
        ((67/256 + 0)*unmatched x j - 0*countAt n x (-1) j 2)) +
      w (.cap (-1) j .slope) * (higherMass n x (-1) j -
        ((67/256 + 3/512)*unmatched x j - (3/512)*countAt n x (-1) j 2)) +
      gate (1 ≤ j) * (w (.cap (-1) j .proper) *
        (properPart n x (-1) j - helperLimit j * unmatched x j) +
        w (.cap (-1) j .properSep) * (properSeparated n x j - unmatched x j)) +
      gate (2 ≤ j) * (w (.cap (-1) j .endpoint) * (endingMass n x j - 9/64 * unmatched x j) +
        w (.cap (-1) j .joint) * (higherMass n x (-1) j -
          (9/64 + helperLimit j)*unmatched x j)) := by
  rw [classCap,capMass_missing,missing_pair]
  unfold unmatched
  ring
lemma capMissing_le (hw : Admissible w) (he : ExchangeProfile n x) (j : ℤ)
    (hj : (-1,j) ∈ higherClasses) : classCap n x w (-1) j ≤ 0 := by
  rw [classCap_missing]
  refine add_nonpos (add_nonpos (add_nonpos (add_nonpos (add_nonpos
    (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.separation (-1) j hj)))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.missingTwo j hj))))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.missingMass j hj 0 (.inl rfl)))))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.missingMass j hj (3/512) (.inr rfl))))) ?_) ?_
  · exact guarded fun h => add_nonpos
      (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.properLimit j hj h)))
      (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.properSep j hj h)))
  · exact guarded fun h => add_nonpos
      (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.endpoints j hj h)))
      (weight_nonpos hw _ rfl (sub_nonpos.mpr (he.joint j hj h)))
lemma caps_le (hw : Admissible w) (he : ExchangeProfile n x) :
    (∑ c ∈ higherClasses.toFinset, classCap n x w c.1 c.2) ≤ 0 := by
  refine sum_nonpos fun ⟨m,j⟩ h => ?_
  have hj := List.mem_toFinset.mp h
  have hm : m = 0 ∨ m = -1 := by
    exact (show ∀ c ∈ higherClasses, c.1 = 0 ∨ c.1 = -1 from by decide) _ hj
  rcases hm with rfl | rfl
  · exact capMatch_le x w hw he j hj
  · exact capMissing_le x w hw he j hj
end
end FormalLayers
end
section
namespace FormalLayers
open Finset
noncomputable section
variable (x : Var → ℝ) (w : Row → ℝ)
def massExtra (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (m j : ℤ) :=
  gate (m=0 ∧ j=1) * (w .siblings * (2 * countAt n x m j 2)) +
  gate (m = -1 ∧ 2 ≤ j ∧ j ≤ 4) *
    (w (.last j.toNat) * ((2:ℝ)^(j.toNat+2) * properPart n x m j))
def massDue (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) :=
  w .siblings * (2*countAt n x 0 1 2) +
  w (.last 2) * ((2:ℝ)^(2+2:ℕ) * properPart n x (-1) 2) +
  w (.last 3) * ((2:ℝ)^(3+2:ℕ) * properPart n x (-1) 3) +
  w (.last 4) * ((2:ℝ)^(4+2:ℕ) * properPart n x (-1) 4)
lemma massTerms_eq (n : ℕ) (m j : ℤ) :
    (∑ tr ∈ higherRanks n m j, x (.mass m j tr.1 tr.2) *
      evalCol (massTerms m j tr.1 tr.2) w) =
      massRank n x w m j + capMass n x w m j + massExtra n x w m j := by
  simp only [massRank,capMass,massExtra,countAt,properPart,weightedMass,
    mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun tr _ => ?_
  simp only [massTerms,eval_append,eval_cons,eval_gate,eval_empty,Int.cast_pow,
    Int.cast_ofNat,Int.cast_one,Nat.cast_one,div_one,add_zero,← gate_mul,gate_and]
  ring
lemma massExtra_sum (n : ℕ) :
    (∑ c ∈ higherClasses.toFinset, massExtra n x w c.1 c.2) = massDue n x w := by
  rw [List.sum_toFinset _ higher_nodup]
  have h : higherClasses =
      [(-1,-2),(-1,0),(-1,1),(-1,2),(-1,3),(-1,4),(-1,5),(0,0),(0,1)] := by decide
  rw [h]
  norm_num [massExtra,massDue,gate,show (2:ℤ).toNat = 2 by rfl,
    show (3:ℤ).toNat = 3 by rfl,show (4:ℤ).toNat = 4 by rfl]
  ring
lemma massBlocks_eq (n : ℕ) :
    blockVal x w (massBlocks n) =
      (∑ c ∈ higherClasses.toFinset, massRank n x w c.1 c.2) +
      (∑ c ∈ higherClasses.toFinset, capMass n x w c.1 c.2) + massDue n x w := by
  rw [massBlocks,block_flat x w higher_nodup,← massExtra_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [block_map x w ((ranks_nodup n).filter _)]
  exact massTerms_eq x w n c.1 c.2
end
end FormalLayers
end
section
namespace FormalLayers
open Finset
noncomputable section
variable {n s i j : ℕ} (x : Var → ℝ) (w : Row → ℝ)
def tailWeight (w : Row → ℝ) (n s i j : ℕ) :=
  gate (n=7) * gate (s=4) * (gate (3 ≤ i) * w .tail7x + gate (3 ≤ j) * w .tail7y) +
  gate (n=10) * gate (s=5) *
    (gate (4 ≤ i) * w .tail10a + gate (3 ≤ i ∧ 1 ≤ j) * w .tail10b) +
  gate (n=10) * gate (s=6) * gate (4 ≤ i) * w .tail10c +
  gate (n=12) * gate (s=6) * gate (4 ≤ i) * w .tail12
def zWeight (w : Row → ℝ) (n s i j : ℕ) :=
  w (.support s) + i * w (.plain s) + j * w (.triple s) +
  (pairs i:ℝ) * w (.moment s 0) + (i:ℝ)*j * w (.moment s 1) +
  (pairs j:ℝ) * w (.moment s 2) +
  gate (low n < s) * gate (1 ≤ i) *
    ((minUsed s i j:ℝ) - n) * w (.vacant s i) - tailWeight w n s i j
lemma eval_tails (n s i j : ℕ) : evalCol (tailTerms n s i j) w = -tailWeight w n s i j := by
  simp only [tailTerms,eval_append,eval_gate,eval_cons,eval_empty,tailWeight,gate_and,
    Int.cast_neg,Int.cast_one,Nat.cast_one,div_one,add_zero]
  ring
lemma eval_zConst (n s i j : ℕ) :
    evalCol (zConst n s i j) w =
      w (.support s) + i*w (.plain s) + (pairs i:ℝ)*w (.moment s 0) +
      gate (low n < s) * gate (1 ≤ i) * ((minUsed s i j:ℝ) - n) * w (.vacant s i) := by
  simp only [zConst,eval_append,eval_gate,eval_cons,eval_empty,minUsed,gate_and,
    Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_ite,Int.cast_one,Int.cast_zero,
    Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,div_one,add_zero]
  ring
lemma value_single (n s i j : ℕ) :
    Block.value x w (zSingle n s i j) = x (.Z s i j) * zWeight w n s i j := by
  simp only [zSingle,Block.value,eval_append,eval_zConst,eval_cons,eval_empty,eval_tails,
    Int.cast_natCast,Int.cast_mul,Nat.cast_mul,Nat.cast_one,div_one,add_zero,zWeight]
  ring
lemma pairs_real (n : ℕ) : (pairs n:ℝ) = (n:ℝ)*((n:ℝ)-1)/2 := by
  cases n with
  | zero => simp [pairs]
  | succ n =>
    have h : (2:ℝ)*(pairs (n+1):ℝ) = ((n+1:ℕ):ℝ)*(((n+1)-1:ℕ):ℝ) := by
      exact_mod_cast two_pairs (n+1)
    rw [Nat.add_sub_cancel] at h
    rw [Nat.cast_add,Nat.cast_one] at h ⊢
    linarith
lemma tailWeight_zero (h : ¬(n = 7 ∨ n = 10 ∨ n = 12)) (s i j : ℕ) :
    tailWeight w n s i j = 0 := by
  push Not at h
  simp [tailWeight,gate,h.1,h.2.1,h.2.2]
lemma const_run (n s i j y : ℕ) (h : i ≠ 1 ∨ 1 ≤ j) (hy : j ≤ y) :
    evalCol (zConst n s i j) w = evalCol (zConst n s i y) w := by
  by_cases hi : i = 0
  · simp [eval_zConst,gate,hi]
  · have hh : 2 ≤ i+j := by omega
    have hh' : 2 ≤ i+y := by omega
    simp only [zConst,if_pos hh,if_pos hh']
lemma value_run (hn : ¬(n = 7 ∨ n = 10 ∨ n = 12)) (s i start count : ℕ)
    (h : i ≠ 1 ∨ 1 ≤ start) :
    Block.value x w (zRun n s i start count) =
      ∑ j ∈ (List.range' start count).toFinset, x (.Z s i j) * zWeight w n s i j := by
  unfold zRun
  rw [Block.value,← List.sum_toFinset _ (List.nodup_range' ..)]
  refine sum_congr rfl fun j hj => ?_
  have h₁ := (List.mem_range'_1.mp (List.mem_toFinset.mp hj)).1
  rw [const_run w n s i start j h h₁]
  simp only [quad,eval_zConst,eval_cons,eval_empty,zWeight,tailWeight_zero w hn,
    Int.cast_one,Int.cast_natCast,Nat.cast_one,Nat.cast_ofNat,div_one,add_zero,sub_zero]
  rw [pairs_real j]
  ring
def ySet (n i : ℕ) :=
  (List.range' (if i=0 then 1 else 0) (n+1-i-(if i=0 then 1 else 0))).toFinset
lemma value_slice (hn : 1 ≤ n) (s i : ℕ) :
    blockVal x w (zSlice n s i) =
      ∑ j ∈ ySet n i, x (.Z s i j) * zWeight w n s i j := by
  by_cases h : n = 7 ∨ n = 10 ∨ n = 12
  · simp only [zSlice,if_pos h,block_map x w (List.nodup_range' ..),value_single,ySet]
  by_cases hi : i=1
  · subst i
    have e : ySet n 1 = insert 0 (List.range' 1 (n-1)).toFinset := by
      ext j
      simp only [ySet,show (1:ℕ) ≠ 0 by decide,if_false,mem_insert,
        List.mem_toFinset,List.mem_range'_1]
      omega
    have hz : 0 ∉ (List.range' 1 (n-1)).toFinset := by
      simp [List.mem_range'_1]
    simp only [zSlice,if_neg h,if_true,block_cons,block_nil,value_single,
      value_run x w h s 1 1 (n-1) (.inr le_rfl),e,sum_insert hz,add_zero]
  · simp only [zSlice,if_neg h,if_neg hi,block_cons,block_nil,add_zero,ySet]
    exact value_run x w h _ _ _ _ (.inl hi)
lemma xy_sum (hs : s ≠ 2) (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ xySet n s, f p.1 p.2) =
      ∑ i ∈ (List.range (n-s+2)).toFinset, ∑ j ∈ ySet n i, f i j := by
  rw [xySet,sum_filter,sum_product,List.toFinset_range]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [mem_filter,mem_range,hs,false_implies,and_true,ySet,List.mem_toFinset,
    List.mem_range'_1]
  split_ifs <;> omega
lemma zBlocks_eq (hn : 1 ≤ n) (s : ℕ) :
    blockVal x w (zBlocks n s) =
      ∑ p ∈ xySet n s, x (.Z s p.1 p.2) * zWeight w n s p.1 p.2 := by
  by_cases hs : s=2
  · subst s
    have e : xySet n 2 = {(1,0)} := by
      ext ⟨i,j⟩
      rw [xySet_iff,mem_singleton,Prod.mk.injEq]
      omega
    rw [e,sum_singleton,zBlocks,if_pos rfl,block_cons,block_nil,add_zero,value_single]
  rw [zBlocks,if_neg hs,block_flat x w List.nodup_range,
    xy_sum hs (fun i j => x (.Z s i j) * zWeight w n s i j)]
  exact sum_congr rfl fun i _ => value_slice x w hn s i
end
end FormalLayers
end
section
namespace FormalLayers
open Finset
noncomputable section
variable {n s i j : ℕ} (x : Var → ℝ) (w : Row → ℝ)
def tailPaid (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) :=
  gate (n=7) * (w .tail7x * tailFreq n x 4 3 0 + w .tail7y * tailFreq n x 4 0 3) +
  gate (n=10) * (w .tail10a * tailFreq n x 5 4 0 + w .tail10b * tailFreq n x 5 3 1) +
  gate (n=10) * (w .tail10c * tailFreq n x 6 4 0) +
  gate (n=12) * (w .tail12 * tailFreq n x 6 4 0)
def tailDue (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) :=
  gate (n=7) * (w .tail7x * (21 * x .tri / N n) + w .tail7y * (7 * x .tri / N n)) +
  gate (n=10) * (w .tail10a * (4 * H6 n x / N n) + w .tail10b * (10 * H6 n x / N n)) +
  gate (n=10) * (w .tail10c * (8 * H6 n x / N n)) +
  gate (n=12) * (w .tail12 *
    ((36 * H6 n x - 10 * (pairs n:ℝ) * singleMatch x 4) / N n))
lemma tailDue_le (hw : Admissible w) (ht : TailProfile n x) :
    tailDue n x w ≤ tailPaid n x w := by
  unfold tailDue tailPaid
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · rw [gate_mul,gate_mul]
    split
    · rename_i h
      exact add_le_add (mul_le_mul_of_nonneg_left (ht.tail7x h) (hw _ rfl))
        (mul_le_mul_of_nonneg_left (ht.tail7y h) (hw _ rfl))
    · exact le_rfl
  · rw [gate_mul,gate_mul]
    split
    · rename_i h
      exact add_le_add (mul_le_mul_of_nonneg_left (ht.tail10a h) (hw _ rfl))
        (mul_le_mul_of_nonneg_left (ht.tail10b h) (hw _ rfl))
    · exact le_rfl
  · rw [gate_mul,gate_mul]
    split
    · exact mul_le_mul_of_nonneg_left (ht.tail10c (by assumption)) (hw _ rfl)
    · exact le_rfl
  · rw [gate_mul,gate_mul]
    split
    · exact mul_le_mul_of_nonneg_left (ht.tail12 (by assumption)) (hw _ rfl)
    · exact le_rfl
def tailPay (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (s : ℕ) :=
  gate (n=7) * (gate (s=4) * (w .tail7x * tailFreq n x s 3 0 +
    w .tail7y * tailFreq n x s 0 3)) +
  gate (n=10) * (gate (s=5) * (w .tail10a * tailFreq n x s 4 0 +
    w .tail10b * tailFreq n x s 3 1)) +
  gate (n=10) * (gate (s=6) * (w .tail10c * tailFreq n x s 4 0)) +
  gate (n=12) * (gate (s=6) * (w .tail12 * tailFreq n x s 4 0))
lemma sum_gate {α : Type*} [DecidableEq α] (S : Finset α) (a : α) (f : α → ℝ) :
    (∑ i ∈ S, gate (i=a) * f i) = gate (a∈S) * f a := by
  simp only [gate_mul,sum_ite_eq']
lemma tailPay_sum (n : ℕ) :
    (∑ s ∈ lengthSet n, tailPay n x w s) = tailPaid n x w := by
  simp only [tailPay,tailPaid,sum_add_distrib,← mul_sum,sum_gate]
  have h₇ : 4 ∈ lengthSet 7 := by decide
  have h₁₀ : 5 ∈ lengthSet 10 := by decide
  have h₁₀' : 6 ∈ lengthSet 10 := by decide
  have h₁₂ : 6 ∈ lengthSet 12 := by decide
  by_cases hn : n=7
  · subst n
    simp [gate,h₇]
  by_cases hn' : n=10
  · subst n
    simp [gate,h₁₀,h₁₀']
  by_cases hn'' : n=12
  · subst n
    simp [gate,h₁₂]
  simp [gate,hn,hn',hn'']
lemma tailPay_eq (n s : ℕ) :
    tailPay n x w s = ∑ p ∈ xySet n s, x (.Z s p.1 p.2) * tailWeight w n s p.1 p.2 := by
  simp only [tailPay,tailFreq,freqZ,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [Nat.zero_le,and_true,true_and,tailWeight,← gate_mul]
  ring
lemma vacCost_sum (n s : ℕ) :
    (∑ i ∈ xSet n s, w (.vacant s i) * vacCost n x s i) =
      ∑ p ∈ xySet n s, gate (1 ≤ p.1) * ((minUsed s p.1 p.2:ℝ) - n) *
        w (.vacant s p.1) * x (.Z s p.1 p.2) := by
  simp only [vacCost,freqZ,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have hi := (xySet_iff.mp hp).1
  by_cases h : 1 ≤ p.1
  · have hm := xSet_iff.mpr ⟨h,hi⟩
    rw [sum_eq_single_of_mem p.1 hm,gate_yes h,if_pos rfl]
    · ring
    · intro i _ hne
      simp [Ne.symm hne]
  · rw [gate_no h,zero_mul,zero_mul,zero_mul]
    refine sum_eq_zero fun i hi' => ?_
    have hne : p.1 ≠ i := by have := (xSet_iff.mp hi').1; omega
    simp [hne]
def zIncome (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (s : ℕ) :=
  w (.support s) * freqZ n x s (fun _ _ => 1) +
  w (.plain s) * freqZ n x s (fun i _ => i) +
  w (.triple s) * freqZ n x s (fun _ j => j) +
  (∑ i ∈ ({0,1,2}:Finset ℕ), w (.moment s i) * freqZ n x s (fun a b => localMoment i a b)) +
  gate (low n < s) * (∑ i ∈ xSet n s, w (.vacant s i) * vacCost n x s i)
lemma zIncome_eq (hn : 1 ≤ n) (s : ℕ) :
    blockVal x w (zBlocks n s) = zIncome n x w s - tailPay n x w s := by
  rw [zBlocks_eq x w hn,zIncome,tailPay_eq,vacCost_sum]
  simp only [sum_insert (by decide : (0:ℕ) ∉ ({1,2}:Finset ℕ)),
    sum_insert (by decide : (1:ℕ) ∉ ({2}:Finset ℕ)),sum_singleton,freqZ,
    mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [localMoment,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,
    show (2:ℕ) ≠ 1 by decide,if_true,if_false,zWeight,Nat.cast_mul]
  ring
end
end FormalLayers
end
section
namespace FormalLayers
open Finset
noncomputable section
variable {n : ℕ} {S T : Finset ℕ}
lemma reflected_sum (hs : ∀ i ∈ S, i ≤ n)
    (ht : ∀ i, i ∈ T ↔ i ∈ S ∧ i ≤ n-i ∧ n-i ∈ S)
    (g f : ℕ → ℝ) :
    (∑ i ∈ S, gate (n-i∈S) * ((if 2*i=n then 2 else 1) * g (min i (n-i)) * f i)) =
      ∑ i ∈ T, g i * (f i + f (n-i)) := by
  calc
    _ = ∑ i ∈ S, ((if i∈T then g i * f i else 0) +
          (if n-i∈T then g (n-i) * f i else 0)) := by
      refine sum_congr rfl fun i hi => ?_
      have hk := hs i hi
      simp only [gate_mul,ht,hi,Nat.sub_sub_self hk,true_and,and_true]
      by_cases h : n-i∈S
      · rcases lt_trichotomy i (n-i) with hlt | he | hgt
        · rw [if_pos h,if_neg (by omega : ¬2*i=n),min_eq_left hlt.le,if_pos ⟨hlt.le,h⟩,
            if_neg (by omega : ¬(n-i∈S ∧ n-i ≤ i))]
          ring
        · rw [if_pos h,if_pos (by omega : 2*i=n),min_eq_left he.le,if_pos ⟨he.le,h⟩,
            if_pos ⟨h,he.ge⟩,← he]
          ring
        · rw [if_pos h,if_neg (by omega : ¬2*i=n),min_eq_right hgt.le,
            if_neg (by omega : ¬(i ≤ n-i ∧ n-i∈S)),if_pos ⟨h,hgt.le⟩]
          ring
      · simp [h]
    _ = _ := by
      have h₁ : S.filter (· ∈ T) = T := by
        ext i
        rw [mem_filter,ht]
        tauto
      simp only [sum_add_distrib,← sum_filter,h₁,mul_add]
      refine congrArg (_ + ·) ?_
      refine sum_bij' (fun i _ => n-i) (fun j _ => n-j) ?_ ?_ ?_ ?_ ?_
      · exact fun _ hi => (mem_filter.mp hi).2
      · intro j hj
        have h := (ht j).mp hj
        exact mem_filter.mpr ⟨h.2.2,by rwa [Nat.sub_sub_self (hs j h.1)]⟩
      · exact fun i hi => Nat.sub_sub_self (hs i (mem_filter.mp hi).1)
      · exact fun j hj => Nat.sub_sub_self (hs j ((ht j).mp hj).1)
      · exact fun i hi => by rw [Nat.sub_sub_self (hs i (mem_filter.mp hi).1)]
lemma opp_sum (hn : 6 ≤ n) (g f : ℕ → ℝ) :
    (∑ i ∈ lengthSet n, gate (low n ≤ n-i ∧ n-i ≤ high n) *
        ((if 2*i=n then 2 else 1) * g (min i (n-i)) * f i)) =
      ∑ i ∈ lengthSet n, gate (i ≤ n-i ∧ n-i ≤ high n) * (g i * (f i + f (n-i))) := by
  have he : ∀ i, i ∈ firstHalf n ↔ i ∈ lengthSet n ∧ i ≤ n-i ∧ n-i ∈ lengthSet n := by
    intro i
    rw [firstHalf_iff,length_iff,length_iff]
    omega
  have h := reflected_sum (fun i hi => (length_bounds hn hi).2) he g f
  simp only [gate_mul,length_iff] at h
  simp only [gate_mul]
  rw [h,← sum_filter]
lemma comp_sum (hn : 6 ≤ n) (g f : ℕ → ℝ) :
    (∑ i ∈ cutSet n, (if 2*i=n then 2 else 1) * g (min i (n-i)) * f i) =
      ∑ i ∈ cutSet n, gate (2*i ≤ n) * (g i * (f i + f (n-i))) := by
  have he : ∀ i, i ∈ cutHalf n ↔ i ∈ cutSet n ∧ i ≤ n-i ∧ n-i ∈ cutSet n := by
    intro i
    rw [cutHalf_iff,cut_iff,cut_iff]
    have h := low_ge n
    omega
  have hh : ∀ i ∈ cutSet n, i ≤ n := fun i hi => by have := cut_bounds hn hi; omega
  simp only [gate_mul]
  rw [← sum_filter]
  refine Eq.trans ?_ (reflected_sum hh he g f)
  refine sum_congr rfl fun i hi => ?_
  have hi' : n-i ∈ cutSet n := by
    rw [cut_iff] at hi ⊢
    omega
  rw [gate_yes hi',one_mul]
lemma shift_sum (p : ℕ → Prop) [DecidablePred p]
    (he : ∀ i, i ∈ S ∧ p i ↔ i+1 ∈ T) (ht : ∀ j ∈ T, 1 ≤ j)
    (f : ℕ → ℝ) :
    (∑ i ∈ S, gate (p i) * f (i+1)) = ∑ j ∈ T, f j := by
  simp only [gate_mul,← sum_filter]
  refine sum_bij' (fun i _ => i+1) (fun j _ => j-1) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun i hi => (he i).mp (mem_filter.mp hi)
  · exact fun j hj => mem_filter.mpr ((he (j-1)).mpr (by rwa [Nat.sub_add_cancel (ht _ hj)]))
  · exact fun _ _ => Nat.add_sub_cancel ..
  · exact fun j hj => Nat.sub_add_cancel (ht j hj)
lemma growth_shift (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ lengthSet n, gate (i < high n) * f (i+1)) =
      ∑ j ∈ lengthSet n, gate (low n < j) * f j := by
  have he : ∀ i, i∈lengthSet n ∧ i < high n ↔ i+1 ∈ above n := by
    intro i
    rw [length_iff,above_iff]
    omega
  have ht : ∀ j ∈ above n, 1 ≤ j := fun j hj => by rw [above_iff] at hj; omega
  rw [shift_sum _ he ht f]
  simp only [gate_mul,← sum_filter,above]
lemma deletion_shift (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ cutSet n, gate (i < n-low n) * f (i+1)) =
      ∑ j ∈ cutSet n, gate (low n < j) * f j := by
  have he : ∀ i, i∈cutSet n ∧ i < n-low n ↔ i+1 ∈ afterCut n := by
    intro i
    rw [cut_iff,afterCut_iff]
    omega
  have ht : ∀ j ∈ afterCut n, 1 ≤ j := fun j hj => by rw [afterCut_iff] at hj; omega
  rw [shift_sum _ he ht f]
  simp only [gate_mul,← sum_filter,afterCut]
lemma uses_shift (hn : 6 ≤ n) (f : ℕ → ℝ) :
    (∑ i ∈ cutSet n, gate (i < high n) * f (i+1)) =
      ∑ j ∈ lengthSet n, gate (low n < j) * f j := by
  have he : ∀ i, i∈cutSet n ∧ i < high n ↔ i+1 ∈ above n := by
    intro i
    rw [cut_iff,above_iff]
    have := indices_le hn
    omega
  have ht : ∀ j ∈ above n, 1 ≤ j := fun j hj => by rw [above_iff] at hj; omega
  rw [shift_sum _ he ht f]
  simp only [gate_mul,← sum_filter,above]
end
end FormalLayers
end
section
namespace FormalLayers
open Finset
noncomputable section
variable {n : ℕ} (x : Var → ℝ) (w : Row → ℝ)
def uIncome (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (s : ℕ) :=
  -(w (.support s) * x (.U s)) +
  gate (s ≤ n-s ∧ n-s ≤ high n) * (w (.opposite s) * (x (.U s) + x (.U (n-s)))) +
  gate (2*s=n) * (w .middle * (2*x (.U s))) -
  gate (low n < s) * (w (.growth s) * x (.U s)) +
  gate (low n < s) * (w (.growth s) * x (.U (s-1)))
def qIncome (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (k : ℕ) :=
  -(gate (2*k ≤ n) * (w (.complement k) * (x (.q k) + x (.q (n-k))))) +
  gate (low n < k) * (w (.deletion k) * (((k-1:ℕ):ℝ)*x (.q k))) -
  gate (low n < k) * (w (.deletion k) * (((k-1:ℕ):ℝ)*x (.q (k-1))))
def usesTerm (x : Var → ℝ) (w : Row → ℝ) (n s : ℕ) :=
  w (.uses s) * (useScale n s * x (.q (s-1)))
lemma u_value (n s : ℕ) :
    x (.U s) * evalCol (uTerms n s) w =
      -(w (.support s) * x (.U s)) +
      gate (low n ≤ n-s ∧ n-s ≤ high n) *
        ((if 2*s=n then 2 else 1) * w (.opposite (min s (n-s))) * x (.U s)) +
      gate (2*s=n) * (w .middle * (2*x (.U s))) -
      gate (low n < s) * (w (.growth s) * x (.U s)) +
      gate (s < high n) * (w (.growth (s+1)) * x (.U s)) := by
  simp only [uTerms,eval_append,eval_gate,eval_cons,eval_empty,Int.cast_ite,
    Int.cast_neg,Int.cast_one,Int.cast_ofNat,Nat.cast_one,div_one,add_zero]
  ring
lemma uTerms_sum (hn : 6 ≤ n) :
    (∑ s ∈ lengthSet n, x (.U s) * evalCol (uTerms n s) w) =
      ∑ s ∈ lengthSet n, uIncome n x w s := by
  simp only [u_value,uIncome,sum_add_distrib,sum_sub_distrib]
  rw [opp_sum hn (fun i => w (.opposite i)) (fun s => x (.U s))]
  exact congrArg (_ + ·) (by
    simpa only [Nat.add_sub_cancel] using
      growth_shift n (fun i => w (.growth i) * x (.U (i-1))))
lemma q_value (n k : ℕ) :
    x (.q k) * evalCol (qTerms n k) w =
      -((if 2*k=n then 2 else 1) * w (.complement (min k (n-k))) * x (.q k)) +
      gate (low n < k) * (w (.deletion k) * (((k-1:ℕ):ℝ)*x (.q k))) -
      gate (k < n-low n) * (w (.deletion (k+1)) * ((k:ℝ)*x (.q k))) -
      gate (k < high n) * usesTerm x w n (k+1) := by
  simp only [qTerms,eval_append,eval_gate,eval_cons,eval_empty,Int.cast_ite,usesTerm,
    useScale,binom_eq_choose,show k+1-2=k-1 by omega,Nat.add_sub_cancel,N,
    Int.cast_neg,Int.cast_one,Int.cast_ofNat,Int.cast_natCast,Int.cast_mul,
    Nat.cast_mul,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,div_one,add_zero]
  split <;> ring
lemma qTerms_sum (hn : 6 ≤ n) :
    blockVal x w ((cuts n).map fun k => .scalar (.q k) (qTerms n k)) =
      (∑ k ∈ cutSet n, qIncome n x w k) -
      (∑ s ∈ lengthSet n, gate (low n < s) * usesTerm x w n s) := by
  rw [block_map x w (cuts_nodup n)]
  simp only [Block.value,q_value,qIncome,sum_add_distrib,sum_sub_distrib,sum_neg_distrib]
  rw [comp_sum hn (fun i => w (.complement i)) (fun k => x (.q k)),
    uses_shift hn (usesTerm x w n)]
  have he := deletion_shift n
    (fun k => w (.deletion k) * (((k-1:ℕ):ℝ)*x (.q (k-1))))
  simp only [Nat.add_sub_cancel] at he
  rw [he]
end
end FormalLayers
end
section
namespace FormalLayers
open Finset
noncomputable section
variable {n s k : ℕ} (x : Var → ℝ) (w : Row → ℝ)
def vacancyIncome (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (s : ℕ) :=
  gate (low n < s) * (
    (∑ i ∈ xSet n s, w (.vacant s i) * ((n:ℝ) * x (.vacancy s i))) +
    w (.growth s) * (∑ i ∈ xSet n s, x (.vacancy s i)) +
    w (.uses s) * (∑ i ∈ xSet n s, (n:ℝ)*i*x (.vacancy s i)))
lemma vacancy_eq (n s : ℕ) :
    blockVal x w (vacancyBlocks n s) = vacancyIncome n x w s := by
  by_cases h : low n < s
  · rw [vacancyBlocks,if_pos h,block_map x w (List.nodup_range' ..),
      vacancyIncome,gate_yes h,one_mul,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Block.value,eval_cons,eval_empty,Int.cast_natCast,Int.cast_one,
      Int.cast_mul,Nat.cast_mul,Nat.cast_one,div_one,add_zero]
    ring
  · rw [vacancyBlocks,if_neg h,block_nil,vacancyIncome,gate_no h,zero_mul]
lemma triple_scale (n s : ℕ) :
    gate (1 ≤ s-2) * ((n:ℝ) * (n-1).choose (s-2-1)) = (tripleCount n (s-2):ℝ) := by
  unfold tripleCount
  by_cases h : s-2=0
  · rw [gate_no (by omega : ¬1 ≤ s-2),if_pos h,zero_mul,Nat.cast_zero]
  · rw [gate_yes (by omega : 1 ≤ s-2),if_neg h,one_mul,Nat.cast_mul]
lemma layerConstant_eq (n s : ℕ) :
    evalCol (layerConstant n s) w =
      -(w (.plain s) * ((n:ℝ)*(n-1).choose (s-2) / N n)) -
      w (.triple s) * ((tripleCount n (s-2):ℝ) / N n) +
      gate (s ≤ n-s ∧ n-s ≤ high n) * (w (.opposite s) * (((n.choose s:ℝ)+1)/N n - 1)) +
      gate (2*s=n) * (w .middle * (((n.choose s:ℝ)+2)/N n - 1)) +
      gate (low n < s) * (w (.growth s) * (((n-1).choose (s-2):ℝ)/N n)) := by
  have h₁ : ((n.choose s:ℝ) + 1)/N n - 1 = ((n.choose s:ℝ) + 1 - N n)/N n := by
    rw [sub_div,div_self (N_pos n).ne']
  have h₂ : ((n.choose s:ℝ) + 2)/N n - 1 = ((n.choose s:ℝ) + 2 - N n)/N n := by
    rw [sub_div,div_self (N_pos n).ne']
  rw [h₁,h₂,← triple_scale]
  simp only [layerConstant,eval_append,eval_gate,eval_cons,eval_empty,binom_eq_choose,N,
    Int.cast_sub,Int.cast_add,Int.cast_neg,Int.cast_natCast,Int.cast_one,Int.cast_mul,
    Int.cast_pow,Int.cast_ofNat,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,add_zero]
  ring
def layerIncome (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (s : ℕ) :=
  evalCol (layerConstant n s) w + uIncome n x w s + zIncome n x w s +
    vacancyIncome n x w s - secondDue n x w s - gate (low n < s) * usesTerm x w n s
def cutIncome (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) (k : ℕ) :=
  gate (2*k ≤ n)*w (.complement k) + qIncome n x w k + edgeDue n x w k
lemma cutIncome_le (hw : Admissible w) (hl : LengthProfile n x) (hk : k ∈ cutSet n) :
    cutIncome n x w k ≤ 0 := by
  calc
    _ = gate (2*k ≤ n) * (w (.complement k) *
          (1 - (x (.q k) + x (.q (n-k)) + edgeFreq n x k (fun _ => 1)))) +
        gate (low n < k) * (w (.deletion k) *
          (((k-1:ℕ):ℝ)*x (.q k) + edgeFreq n x k id - ((k-1:ℕ):ℝ)*x (.q (k-1)))) := by
      unfold cutIncome qIncome edgeDue
      ring
    _ ≤ _ := add_nonpos
      (guarded_weight hw _ rfl fun h => sub_nonpos.mpr (hl.complement k (mem_filter.mpr ⟨hk,h⟩)))
      (guarded_weight hw _ rfl fun h => sub_nonpos.mpr (hl.deletion k (mem_filter.mpr ⟨hk,h⟩)))
lemma layerIncome_le (hw : Admissible w) (hl : LengthProfile n x) (hs : s ∈ lengthSet n) :
    layerIncome n x w s ≤ 0 := by
  have hh : (∑ i ∈ ({0,1,2}:Finset ℕ), w (.moment s i) *
      freqZ n x s (fun a b => localMoment i a b)) = secondDue n x w s := by
    exact sum_congr rfl fun i hi => by rw [hl.moment s hs i hi]
  calc
    _ = w (.support s) * (freqZ n x s (fun _ _ => 1) - x (.U s)) +
        gate (s ≤ n-s ∧ n-s ≤ high n) * (w (.opposite s) *
          (x (.U s) + x (.U (n-s)) + ((n.choose s:ℝ)+1)/N n - 1)) +
        gate (2*s=n) * (w .middle * (2*x (.U s) + ((n.choose s:ℝ)+2)/N n - 1)) +
        gate (low n < s) * (
          (∑ i ∈ xSet n s, w (.vacant s i) * ((n:ℝ)*x (.vacancy s i) + vacCost n x s i)) +
          w (.growth s) * (x (.U (s-1)) + ((n-1).choose (s-2):ℝ)/N n +
            (∑ i ∈ xSet n s, x (.vacancy s i)) - x (.U s)) +
          w (.uses s) * ((∑ i ∈ xSet n s, (n:ℝ)*i*x (.vacancy s i)) -
            useScale n s * x (.q (s-1)))) := by
      have hv : (∑ i ∈ xSet n s, w (.vacant s i) * ((n:ℝ)*x (.vacancy s i) +
          vacCost n x s i)) =
          (∑ i ∈ xSet n s, w (.vacant s i) * ((n:ℝ)*x (.vacancy s i))) +
          (∑ i ∈ xSet n s, w (.vacant s i) * vacCost n x s i) := by
        simp only [mul_add,sum_add_distrib]
      rw [layerIncome,layerConstant_eq,uIncome,zIncome,hl.plain s hs,hl.triple s hs,
        hh,vacancyIncome,usesTerm,hv]
      ring
    _ ≤ _ := by
      refine add_nonpos (add_nonpos (add_nonpos ?_ ?_) ?_) ?_
      · exact weight_nonpos hw _ rfl (sub_nonpos.mpr (hl.support s hs))
      · exact guarded_weight hw _ rfl fun h => sub_nonpos.mpr (hl.opposite s
          (mem_filter.mpr ⟨hs,h⟩))
      · exact guarded_weight hw _ rfl fun h => sub_nonpos.mpr (hl.middle s hs h)
      · apply guarded
        intro h
        have ha : s ∈ above n := mem_filter.mpr ⟨hs,h⟩
        rw [hl.uses s ha,sub_self,mul_zero,add_zero]
        exact add_nonpos
          (sum_nonpos fun i hi => weight_nonpos hw _ rfl (hl.vacant s ha i hi))
          (weight_nonpos hw _ rfl (sub_nonpos.mpr (hl.growth s ha)))
end
end FormalLayers
end
section
namespace FormalLayers
open Finset
noncomputable section
variable {n : ℕ} (x : Var → ℝ) (w : Row → ℝ)
def profileIncome (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) :=
  evalCol (profileConstant n) w + blockVal x w (profileBlocks n)
lemma constants_eq (n : ℕ) :
    evalCol (constants n) w =
      evalCol (profileConstant n) w +
      (∑ s ∈ lengthSet n, evalCol (layerConstant n s) w) +
      (∑ k ∈ cutSet n, gate (2*k ≤ n)*w (.complement k)) := by
  rw [constants,eval_append,eval_append,eval_flat w (lengths_nodup n)]
  refine congrArg (fun z : ℝ => evalCol (profileConstant n) w +
    (∑ s ∈ lengthSet n, evalCol (layerConstant n s) w) + z) ?_
  have h : ((cuts n).filter (fun k => decide (2*k ≤ n))).toFinset = cutHalf n := by
    ext k
    simp [cutHalf,cutSet]
  simp only [gate_mul,← sum_filter]
  change _ = ∑ k ∈ cutHalf n, w (.complement k)
  rw [← h,List.sum_toFinset _ ((cuts_nodup n).filter _)]
  simp [evalCol,List.map_map,Function.comp_def,e]
lemma layerBlocks_sum (hn : 6 ≤ n) :
    blockVal x w ((lengths n).flatMap (layerBlocks n)) =
      (∑ s ∈ lengthSet n, uIncome n x w s) +
      ((∑ s ∈ lengthSet n, vacancyIncome n x w s) +
        ((∑ s ∈ lengthSet n, zIncome n x w s) - tailPaid n x w)) := by
  rw [block_flat x w (lengths_nodup n)]
  simp only [layerBlocks,block_cons,Block.value,block_append,vacancy_eq,
    zIncome_eq x w (show 1 ≤ n by omega),sum_add_distrib,sum_sub_distrib,
    tailPay_sum,uTerms_sum x w hn]
lemma matrix_eq (hn : 6 ≤ n) :
    (matrix n).eval x w = profileIncome n x w - rankReceipt n x w -
      tailPaid n x w + (∑ s ∈ lengthSet n, layerIncome n x w s) +
      (∑ k ∈ cutSet n, cutIncome n x w k) := by
  change evalCol (constants n) w + blockVal x w
    (profileBlocks n ++ exchangeBlocks n ++ (lengths n).flatMap (layerBlocks n) ++
      (cuts n).map fun k => .scalar (.q k) (qTerms n k)) = _
  rw [constants_eq,block_append,block_append,block_append,
    exchangeBlocks_eq,layerBlocks_sum x w hn,qTerms_sum x w hn]
  simp only [profileIncome,layerIncome,cutIncome,sum_add_distrib,sum_sub_distrib]
  ring
lemma feasible_of_profile_bound (hn : 6 ≤ n) (he : ExchangeProfile n x)
    (hl : LengthProfile n x) (ht : TailProfile n x)
    (h : ∀ w, Admissible w → profileIncome n x w ≤ rankReceipt n x w + tailDue n x w) :
    Profile n x := by
  refine of_admissible (bounded_profiles he hl) fun w hw => ?_
  rw [matrix_eq x w hn]
  refine add_nonpos (add_nonpos ?_ (sum_nonpos fun _ hs => layerIncome_le x w hw hl hs))
    (sum_nonpos fun _ hk => cutIncome_le x w hw hl hk)
  exact sub_nonpos.mpr ((sub_le_iff_le_add'.mpr (h w hw)).trans (tailDue_le x w hw ht))
end
end FormalLayers
end
section
namespace FormalLayers
open Finset
noncomputable section
variable {n : ℕ} (x : Var → ℝ) (w : Row → ℝ)
def domainMass (x : Var → ℝ) :=
  ∑ c ∈ classes.toFinset, if 3 ≤ c.2 then frac x c.1 c.2
    else if c.2=2 then frac x c.1 c.2/3 else 0
def pairDue (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) :=
  let d : ℝ := pairs n
  w .orderThree * (d*(frac x 2 (-2) + frac x 2 0)) -
  w .siblings * (frac x 0 1 + frac x 1 1) +
  w .triangle * (x .tri - singleMatch x 2) +
  w .isolated * (2*x .tri - 3*(unmatched x 4 - singleMatch x 4)) +
  w (.last 2) * (singleMatch x 2 - unmatched x 2 - x .tri) +
  w (.last 3) * (singleMatch x 3 - unmatched x 3) +
  w (.last 4) * (singleMatch x 4 - unmatched x 4) +
  inc4 n w * I4' x + inc5 n w * I5 x + inc6 n w * I6 x +
  gate (n ≤ 7) * (w .small * (3*(unmatched x 4 - singleMatch x 4) -
    2*x .tri + singleMatch x 3)) +
  gate (10 ≤ n ∧ n ≤ 12) *
    (w .pathMax * (d*singleMatch x 4) - w .pathMin * (d*singleMatch x 4)) +
  gate (n=10) * (w .three * (d*unmatched x 2)) -
  gate (n=12) * (w .tail12 * (10*d*singleMatch x 4/N n)) +
  gate (n=7) * (w .tail7x * (21*x .tri/N n) + w .tail7y * (7*x .tri/N n))
lemma pairBase_sum (he : ExchangeProfile n x) :
    (∑ c ∈ classes.toFinset, frac x c.1 c.2 * pairBase w c.1 c.2) =
      w .total + w .domain * domainMass x := by
  calc
    _ = w .total * (∑ c ∈ classes.toFinset, frac x c.1 c.2) +
        w .helpers * ((∑ c ∈ classes.toFinset, (c.2.natAbs:ℝ) * frac x c.1 c.2) -
          2*(∑ c ∈ classes.toFinset, if c.1=0 then frac x c.1 c.2 else 0)) +
        w .domain * domainMass x := by
      simp only [domainMass,mul_sum,← sum_add_distrib,← sum_sub_distrib]
      refine sum_congr rfl fun c _ => ?_
      unfold pairBase domainFactor gate
      split_ifs <;> ring
    _ = _ := by rw [he.helpers,sub_self,mul_zero,add_zero,he.total,mul_one]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
lemma pairOther_sum (n : ℕ) :
    x .tri * evalCol (triTerms n) w +
      (∑ c ∈ classes.toFinset, frac x c.1 c.2 * pairOther n w c.1 c.2) =
        pairDue n x w := by
  rw [triTerms_eq,List.sum_toFinset _ classes_nodup]
  norm_num [classes,pairOther,pairDue,I4',I5,I6,unmatched,singleMatch,gate,
    show (2:ℤ).toNat = 2 by rfl,show (3:ℤ).toNat = 3 by rfl,show (4:ℤ).toNat = 4 by rfl]
  simp only [← gate_mul]
  ring
lemma pairBlocks_eq (he : ExchangeProfile n x) :
    blockVal x w (classes.map fun c => .scalar (.p c.1 c.2) (pairTerms n c.1 c.2)) =
      (w .total + w .domain * domainMass x) +
      (∑ c ∈ higherClasses.toFinset, frac x c.1 c.2 * evalCol (classLimits c.1 c.2) w) +
      (∑ c ∈ classes.toFinset, frac x c.1 c.2 * pairRank w c.1) +
      (∑ c ∈ classes.toFinset, frac x c.1 c.2 * pairOther n w c.1 c.2) := by
  rw [block_map x w classes_nodup,← pairBase_sum x w he,← pairCaps_eq]
  simp only [Block.value,pairTerms_eq,frac,mul_add,sum_add_distrib]
lemma profileIncome_eq (hn : 6 ≤ n) (he : ExchangeProfile n x) :
    profileIncome n x w = rankReceipt n x w +
      (∑ c ∈ higherClasses.toFinset, classCap n x w c.1 c.2) +
      (evalCol (profileConstant n) w + w .total + w .domain * domainMass x +
        pairDue n x w + massDue n x w) := by
  rw [profileIncome,profileBlocks,block_cons,Block.value,block_append,
    pairBlocks_eq x w he,massBlocks_eq,rankReceipt_eq x w hn he,← pairOther_sum]
  simp only [classCap,sum_add_distrib]
  ring
end
end FormalLayers
end
section
namespace FormalLayers
open Finset
noncomputable section
variable {n : ℕ} (x : Var → ℝ) (w : Row → ℝ)
def pairRows (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) :=
  let d : ℝ := pairs n
  w .orderThree * (d*(frac x 2 (-2) + frac x 2 0) - 1) +
  w .siblings * (2*countAt n x 0 1 2 - (frac x 0 1 + frac x 1 1 + 2/d)) +
  w .triangle * (x .tri - singleMatch x 2) +
  w .isolated * (2*x .tri - 3*(unmatched x 4 - singleMatch x 4)) +
  w (.last 2) * ((2:ℝ)^(2+2:ℕ) * properPart n x (-1) 2 -
    (unmatched x 2 - singleMatch x 2 + x .tri)) +
  w (.last 3) * ((2:ℝ)^(3+2:ℕ) * properPart n x (-1) 3 -
    (unmatched x 3 - singleMatch x 3)) +
  w (.last 4) * ((2:ℝ)^(4+2:ℕ) * properPart n x (-1) 4 -
    (unmatched x 4 - singleMatch x 4)) +
  w .domain * (domainMass x - (n:ℝ)/d)
def centerRows (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) :=
  let d : ℝ := pairs n
  let k : ℝ := (n/5:ℕ)
  w .five * (I5 x - 5*k/d) +
  w .six * (I6 x - (6:ℝ)*((n/6:ℕ):ℝ)/d) +
  gate (n ≤ 13) * (w .together * (6*I5 x + 5*I6 x - 30*k/d)) +
  gate (n ≤ 7) * (w .small * (3*(unmatched x 4 - singleMatch x 4) -
    2*x .tri + singleMatch x 3)) +
  gate (n ≤ 9) * (w .noneSix * I6 x) +
  gate (n ≤ 14) * (w .oneSix * (I6 x - 6/d)) +
  gate (n ≤ 12) * (w .excludeFive * (I5 x + 5*k*I6 x/6 - 5*k/d))
def pathRows (n : ℕ) (x : Var → ℝ) (w : Row → ℝ) :=
  let d : ℝ := pairs n
  gate (10 ≤ n ∧ n ≤ 12) *
    (w .pathMin * (((12-n:ℕ):ℝ)*H6 n x - d*singleMatch x 4) +
     w .pathMax * (d*singleMatch x 4 - 2*H6 n x)) +
  gate (n=10) * (w .four * (d*I4' x + 8*H6 n x - 8) +
    w .three * (d*unmatched x 2 + 27*H6 n x - 30))
lemma pairRows_le (hw : Admissible w) (he : ExchangeProfile n x) : pairRows n x w ≤ 0 := by
  have h₂ := he.last 2 (by decide) (by decide)
  have h₃ := he.last 3 (by decide) (by decide)
  have h₄ := he.last 4 (by decide) (by decide)
  rw [if_pos rfl] at h₂
  rw [if_neg (by decide : (3:ℕ) ≠ 2),add_zero] at h₃
  rw [if_neg (by decide : (4:ℕ) ≠ 2),add_zero] at h₄
  unfold pairRows
  exact add_nonpos (add_nonpos (add_nonpos (add_nonpos (add_nonpos (add_nonpos (add_nonpos
    (weight_nonpos hw _ rfl (sub_nonpos.mpr he.orderThree))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr he.siblings)))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr he.triangle)))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr he.isolated)))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr h₂)))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr h₃)))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr h₄)))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr he.domain))
lemma centerRows_le (hn : 6 ≤ n) (hw : Admissible w) (he : ExchangeProfile n x) :
    centerRows n x w ≤ 0 := by
  have hd : (0:ℝ) < pairs n := by exact_mod_cast pairs_pos (show 2 ≤ n by omega)
  unfold centerRows
  refine add_nonpos (add_nonpos (add_nonpos (add_nonpos (add_nonpos (add_nonpos
    (weight_nonpos hw _ rfl (sub_nonpos.mpr he.five))
    (weight_nonpos hw _ rfl (sub_nonpos.mpr he.six)))
    (guarded_weight hw _ rfl fun h => ?_))
    (guarded_weight hw _ rfl he.small))
    (guarded_weight hw _ rfl he.noneSix))
    (guarded_weight hw _ rfl fun h => ?_))
    (guarded_weight hw _ rfl fun h => ?_)
  · rw [sub_nonpos,le_div_iff₀ hd]
    linarith only [he.together h]
  · have hh := he.oneSix h
    unfold H6 at hh
    rw [sub_nonpos,le_div_iff₀ hd]
    linarith only [hh]
  · have hh := he.excludeFive h
    unfold H6 at hh
    rw [sub_nonpos,le_div_iff₀ hd]
    linarith only [hh]
lemma pathRows_le (hw : Admissible w) (he : ExchangeProfile n x) : pathRows n x w ≤ 0 := by
  unfold pathRows
  refine add_nonpos (guarded fun h => add_nonpos ?_ ?_) (guarded fun h => add_nonpos ?_ ?_)
  · rw [Nat.cast_sub h.2,Nat.cast_ofNat]
    exact weight_nonpos hw _ rfl (sub_nonpos.mpr (he.pathMin h.1 h.2))
  · exact weight_nonpos hw _ rfl (sub_nonpos.mpr (he.pathMax h.1 h.2))
  · exact weight_nonpos hw _ rfl (sub_nonpos.mpr (he.four h))
  · exact weight_nonpos hw _ rfl (sub_nonpos.mpr (he.three h))
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma residual_eq (n : ℕ) :
    evalCol (profileConstant n) w + w .total + w .domain * domainMass x +
      pairDue n x w + massDue n x w =
      pairRows n x w + centerRows n x w + pathRows n x w + tailDue n x w := by
  simp only [profileConstant,eval_append,eval_gate,eval_cons,eval_empty,
    Int.cast_neg,Int.cast_one,Int.cast_ofNat,Int.cast_mul,Int.cast_natCast,
    Nat.cast_one,add_zero,div_one,pairDue,massDue,pairRows,centerRows,pathRows,
    tailDue,inc4,inc5,inc6,H6]
  ring
lemma profile_bound (hn : 6 ≤ n) (he : ExchangeProfile n x) (hw : Admissible w) :
    profileIncome n x w ≤ rankReceipt n x w + tailDue n x w := by
  rw [profileIncome_eq x w hn he,residual_eq]
  exact add_le_add (add_le_of_nonpos_right (caps_le x w hw he))
    (add_le_of_nonpos_left (add_nonpos
      (add_nonpos (pairRows_le x w hw he) (centerRows_le x w hn hw he))
      (pathRows_le x w hw he)))
theorem profiles_feasible (hn : 6 ≤ n) (he : ExchangeProfile n x)
    (hl : LengthProfile n x) (ht : TailProfile n x) : Profile n x :=
  feasible_of_profile_bound x hn he hl ht (fun w hw => profile_bound x w hn he hw)
end
end FormalLayers
end
section
namespace FormalLayers
def Limit.number : Limit → ℕ
  | .separation => 0
  | .twos => 1
  | .threes => 2
  | .mass => 3
  | .slope => 4
  | .proper => 5
  | .properSep => 6
  | .endpoint => 7
  | .joint => 8
def layerStart (n s : ℕ) := 320 + (n+11)*(s-low n)
def edgeStart (n k : ℕ) := layerStart n (high n+1) + 2*(k-low n)
def Row.slot (n : ℕ) : Row → ℕ
  | .total => 0
  | .helpers => 1
  | .orderThree => 2
  | .siblings => 3
  | .domain => 4
  | .triangle => 5
  | .isolated => 6
  | .last j => 7 + (j-2)
  | .five => 10
  | .six => 11
  | .together => 12
  | .small => 13
  | .noneSix => 14
  | .oneSix => 15
  | .excludeFive => 16
  | .pathMin => 17
  | .pathMax => 18
  | .four => 19
  | .three => 20
  | .middle => 21
  | .tail7x => 22
  | .tail7y => 23
  | .tail10a => 24
  | .tail10b => 25
  | .tail10c => 26
  | .tail12 => 27
  | .cap m j kind => 32 + 9*(8*(m+1).toNat+(j+2).toNat) + kind.number
  | .rank t r => 144 + t*52 + r
  | .opposite s => layerStart n s
  | .support s => layerStart n s + 1
  | .plain s => layerStart n s + 2
  | .triple s => layerStart n s + 3
  | .moment s i => layerStart n s + 4 + i
  | .growth s => layerStart n s + 7
  | .uses s => layerStart n s + 8
  | .vacant s x => layerStart n s + 9 + x
  | .complement k => edgeStart n k
  | .deletion k => edgeStart n k + 1
abbrev Tape := List ℕ
def fetch : Tape → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: xs, k+1 => fetch xs k
def unpack (data : Tape) (i : ℕ) : ℤ :=
  let word := fetch data (i/64)
  let d := word / (2^(52*(i%64))) % (2^52)
  if d%2 = 0 then Int.ofNat (d/2) else -(Int.ofNat (d/2+1))
def read (n : ℕ) (data : Tape) : Row → ℤ :=
  fun row => unpack data (row.slot n)
def pass (n : ℕ) (data : Tape) : Bool :=
  decide (0 < (matrix n).score (read n data))
theorem of_pass (n : ℕ) (t : Tape) (h : pass n t = true) : ∀ x, ¬Profile n x :=
  of_score n (read n t) (of_decide_eq_true h)
end FormalLayers
end

section
open FormalLayers
def tape93 : Tape := [0xb9420aa70142000000000000000000000000000006d8fa4628c000000000000000000000000000000000000000000000000000000000000000001024c783e08ea054a06eeaac10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018153760cf8000000000000000003046c7496000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000afe838ce7a0000000000000000000000000000000000000000155ace7bba2e00000000000000387420dffc920000000000000000000000000000000000000000123c916aefab05b437334046a,0x13e70c57a55dc00061f086b97c007fad8a040ba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001895e367e40007805c164c60008bdd741fb80000000000000000000000000000000000000000000000000000000045c1de32e0001b67974ada00000000000000000000000000001d3785231f4000000000000000000000000000018153760cf8000000000000000003046c749600000000000000000000000000000000000000000000000000001556b93b2a8020018153760cf80000000000000000000000000000000c26f438400000000000000000000000000000415408fad8000000000000000000000000000013fff6d1220000000000000000000000000000018192b53972000000000000000000000000000000000000000000000000000009daadc81b3b8,0xebb31f2bb3a34ba6c1a4d38ee45d5c4dc152b040fade20610663cb88815829d838dffc757c9b60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036df4a79b701cb5215a84a7038cbaec50dc30547ea98b884b06fd1e53d070908ac8ef1bd6890a5671532e3df0bfaf6c8678a30d9a4d68397af0f34a05cac9bb10ca1826e06a3125adadb5515b13e70c57a55db156ece728b4f916f24126e85cf187182ba6d5d300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000154508e08da000000000000000000346d6ace0000b8386aa3c0000000000000000000000000000000000000000000000000000,0xe0bb337c43001040bd184d30012a8fd081f300154508e08d90018153760cf7001b19a3d5663001e52320f49500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b60a10000000e4253d00000040d7dd5000000d55a06d000002388e8a1000005172370d00000a693aa23000013790a25f000021e40e19b000037970f399000056c5c7ce1000081df387d10000bb7fd2715000106628bd8900016551cd7370001db18f796900026a770ae0900031612d25250003e070c44fb0004cbeaaf7490005daa92f1cb00070e9ed16190013fff6d121f0012faecdc221000b99ddbf12b000d719940591000f74d7c219d0013fff6d121f0013fff6d121f0016885ff397104ec3f7e78ab700000000000000000000000000000000000000000000000000000000000000000,0x2480d500000012d26eb00000054d772f00000114fb9d1000002dd03ef700000685a568900000d43b2fff000018af1078300002ac2f804d000045d80c90900006c994bbb50000a1f53d68d0000e90ccbb6d00014521117630001b98138d450002497945cbb0002f84269c7f00154508e08d90004be7e4eeb70005db946987900154508e08d90008960e0747d000a379c1c343000c09073e7dd,0x1179a3b4592000d1b3ac742c0009d46c15722010cae34f4d9500cb260f108b50899de92c3d660000000000000,0x4b3a715e220002acbea05c40000a5d62ad66000000000000000000000000000000000000000000000000000000000000000000000cd1116b100000000000000000000000000000000000000000005387832c7e00000000000000000000000000000206e87585d0899de92c3d6600000000000000000000000000000e6b339871400000000000000073599cc3899020713416feb200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x61f16c33f16005fea83be6b8005de39b48e58005bdcb2d35fa0059d5ca5dd9c0057cee1e853e0055c7f972ce00053c110fd4820051ba2887c22004fb340123c4004dac579cb66004ba56f2730800499e86b1aaa0047979e3c24c004590b5c69ec004389cd5118e004182e4db930003f7bfc660d2003d7513f0874003b6e2b7b01600396743057b60037605a8ff58003559721a6fa00335289a4e9c00314ba12f63e002f44b8b9de0002d3dd044580002b36e7ced2200292fff594c400272916e3c660025222e6e40800231b45f8baa0021145d8334a001f0d750daec001d068c9828e001affa422a300018f8bbad1d20016f1d3379740014eaeac21140012e4024c8b60017ca7b88546000ed631617fa000ccf48ebf9c000ac8607673e0008c17800ede0006ba8f8b680,0x3d76044e486003b12dc5d0380038afb46bbec00364c8c7a79e0033e964893500031863c97f04002f2314a6ab6002cbfecb566a002a5cc4c421c0027f99cd2dd000259674e19820023334cf05360020d024ff0e8001e6cfd0dc9a001c09d51c84e0019a6ad2b4000017438539fb40014e05d48b6600127d355771a00101a0d662cc000db6e574e80000b53bd83a320008f095925e400068d6da11980004938984d4e0001c71dbe8fe00000000000000000000000000000047ba0d5b6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026327f144d0aa0f1d433c1800000000000000000000000000000dba9c8e7e80000000000000006dd4e473f4301ee3e0409cb600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xc8f2fd83d8ce00000000000000000000000000000e2d63eb452000000000000000633dbb6ee3b018cf6edbb8f2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f984b18ed8006d352327a8c006ad1fb3663e00686ed3451f200660bab53da40063a883629580061455b7150a005ee233800be005c7f0b8ec70005a1be39d8220057b8bbac3d600555593baf880052f26bc9b3c00508f43d86ee004e2c1be72a2004bc8f3f5e54004965cc04a06004702a4135ba00449f7c2216c00423c5430d20003fd92c3f8d2,0x86cd5a34f060083e1c5334160080f63031926007e0a9b2fe38007b1f062e348007833712c858007547dc2ad6800725c4729278006f70b227788006c851d25c9a00699988241aa0066adf3226ba0063c25e20bca0060d6c91f0da005deb341d5ea005aff9f1bafc0058140a1a00c005528751851c00523ce016a2c004f514b14f3c004c65b61344c00497a211195e00468e8c0fe6e0043a2f70e37e0040b7620c88e003dcbcd0ad9e003ae038092ae0037f4a3077be00801a2244b0800321d79041e0002f31e4026f0002c464f00c0000295ab9ff11000266f24fd6200023838ffbb32002097fafa042002959b8c389a001ac0d0f6a620017d53bf4f720014e9a6f34820011fe11f1994000f127cefea4000c26e7ee3b400093b52ec8c40006c43581be200036428e92e400007893e77f60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cc287a728000000000000000000000000000002eb9501aef,0x1dd2e69967c001ab3e647dd0001794e5f65220015f37c805e6001156e5533c6000e37e501b18000b18e4b026a0007f9e45e9bc0004dae40d10e0001bbe3bb8600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000372660fed00000000000000000000000000000031f00518ad0e1c26c5f91c000000000000000000000000000000ca3763a64e00000000000000058783b98c210161e0ee63088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8b0ff1bf6400087f0f16dd920084d1f11c4e40081b2f0cac360cc637bf8575e007b74f027adc007855efd622e007536ef84980007217ef330d2006ef8eee1824006bd9ee8ff760068baee3e6c800659bedece1a00627ced9b56c005f5ded49cbe01f553fc61a1800591feca6b64005600ec552b60052e1ec03a08004fc2ebb215a004ca3eb608ac004984eb0effe004665eabd75000c0dff600b58004027ea1a5f4003d08e9c8d460039e9e97749a0036cae925bec0033abe8d433e00308ce882a90002d6de8311e2002a4ee7df934003c6d8d47326002410e73c7d80020f1e6eaf2a,0x72dcd70cf9e006f7045e2f6a006c03b4b8f36006897238ef0000652a9264ecc0061be013ae98005e517010e62005ae4dee6e2e0057784dbcdfa00540bbc92dc400509f2b68d90004d329a3ed5c0049c60914d2800465977eacf20042ece6c0cbe003f805596c8a003c13c46cc540038a73342c2000652a9264ecc0058600a2ef80004ce2ea23be2002af4ee9ab4e0027885d70b1a00241bcc46ae40020af3b1cab00023122bec5fc0019d618c8a46001669879ea120012fcf6749de000f90654a9aa000c23d4209740008b742f694000054ab1cc90c0004b495b158600000000000000001cc6b4732e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bf34d454a0000000000000000000000000000036c912a0330f7e07b45c24a00000000000000000000000000000d7d2495fd60000000000000005e6c0019edf0179b00067b82000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x3bf3a9ab5b10f7b7b4c3dca00000000000000000000000000000e595386094000000000000000647148aa4070191c522a901e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000951a82b11ac0091adf187178008e41605d142008ad4cf3310e0087683e090da0083fbacdf0a607ee12022d7d8007d228a8b03c0079b5f9610080076496836fd2,0x9f60b0d254a009ba176379f00097e23b9ce940094230102338009063c6677de008ca48bccc820088e5513212600852616975cc008166dbfca70007da7a161f140079e866c73ba0076292c2c85e007269f191d02006eaab6f71a8006aeb7c5c64c00672c41c1af000636d0726f96005fadcc8c43a005bee91f18de00582f5756d840054701cbc2280050b0e2216cc004cf1a786b720049326cec01600457332514ba0041b3f7b6960003df4bd1be04003a3582812a800367647e674e0032b70d4bbf2002ef7d2b1096003ef33ce0ac80027795d7b9e0002da7db361d4001ffae84632a001c3badab7ce00187c7310c720014bd38761180010fdfddb5bc000d3ec340a6000097f88a5f060005c04e0b3aa000201137084e00000000000000001f4e87b0140000f4e36f56000004fdadbf5200000000000000000000000000,0x455f9a1d36200751908b44fa003d58c5a35a20039555b666c2003551f1297e200314e86ec904002d4b1cafa24002947b272b440025444835c64002140ddf8d86001d3d73bbea600193a097efc60015369f420e60011333505208000d2fcac832800092c608b448000528f64e5680001258c1168a000421e9d45940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004036a3cedf12897cd76cde800000000000000000000000000000b922852938000000000000000456cf1ef74f00f2fd4ec61980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xa5b18fd385600a1ae2596976009daabb59a960099a7511cbb80095a3e6dfcd80091a07ca2df8008d9d1265f18008999a82903a0085963dec15a008192d3af27a007d8f697239a00798bff354bc00758894f85dc0071852abb6fc006d81c07e81c00697e564193c00657aec04a5e00617781c7b7e005d74178ac9e005970ad4ddbe00556d4310ee0005169d8d4000004d666e97120004963045a240,0xa9a72caac9600a570a1176d600a13a1584116009d0389f0b560098ccfe5d59600949672c9fd600905fe736a16008c295ba34560087f2d00fe960083bc447c8d8007f85b8e9318007b4f2d55d58007718a1c279801fbf07cb73b2006eab8a9bc18006a74ff0865800663e7375098006207e7e1ad8005dd15c4e51800599ad0baf5a005564452799a00512db9943da004cf72e00e1a008d3ec4386d800448a16da29a0040538b46cda003c1cffb371a0052d43704a560033afe88cb9c002f795cf95dc002b42d16601c00270c45d2a5c0022d5ba3f49c001e9f2eabedc001a68a31891c001632178535c0011fb8bf1d9c000dc5005e7dc00098e74cb21e000557e937c5e0001215da469e000000000000000000000000000001a47365dd80000cd7291c680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004368b935bf137c7a2632f8200000000000000000000000000000bc53b04b3c000000000000000469f621c36b00f72dd762bfc0000000000000,0x41928a7d760006aece225a200000000000000000000000000000000000000000000000000000000a278902540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045060b0acd1473a7fd95b7c0000000000000000000000000000094ee8422240000000000000002e8a894aaaf008b9f9be000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xa80782e17ea25a2050360398009f66c180250009b1660cf7820096c6001ecb60092759f6e1e8008e253ebd71a040d33f3a49880085847d5c1800081341cab6b4007ce3bbfabe602151b98fa31c007442fa9964c006ff299e8b7e006ba239380b20133cacccf15200630177d6b18005eb1172604a005a60b67557e00561055c4ab00051bff513fe200900e539df8c00491f33b2a480044ced301f7c00407e72514ae003c2e11a09e20037ddb0eff1400338d503f446002f3cef8e97a002aec8eddeac002a32834df0600224bcd7c912001dfb6ccbe440019ab0c1b37800155aab6a8aa00110a4ab9dde000e388d817b60008698958844,0x175e7323b76c0069bcd588db800655156e5ea40060e5d842f8e005c7a59a007a00580edafd1640053a35c5a250004f37ddb733a004acc5f14426004660e0715120041f561ce5fc003d89e32b6e800391e64887d20034b2e5e58be00304767429a800324dce4a63c00277069fcb80002304eb59c6a001e996cb6d56001a2dee13e400015c26f70f2c001156f0ce016000ceb722b10200087ff3881ee00041474e52d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120940a45a0001ce1a3bf3c000000000000000046b7ea2f1314ff479975b8a00000000000000000000000000000934b8fe8e20000000000000002e079cf8c65008a16d6ea53200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x15895e70600bc000000000000000000000000000009157b7ac460000000000000002d6b6965d610088423c318240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a79dc2720dc00a33243cf1c6009ec6c52c2b20ad2fd834d0ce0095efc7e648805e5c68313048008d18caa065e03ce83ecb02d8008441cd5a834007fd64eb7920007b6ad014a0c0076ff5171af6007293d2cebe2,0xa6e60cb01de00a25fff3276e009dd9f1b4d00009953e4372900094cdd6b9820009047c93bdb0008bc1bbbe34000873bae408d20082b5a0c2e62007e2f93453f20079a985c79820075237849f1400709d6acc4a4006c175d4ea340067914fd0fc400630b4253554005e8534d5ae60059ff275807600557919da6060050f30c5cb96004c6cfedf1260047e6f1616b8004360e3e3c48003edad6661d8003a54c8e87680035cebb6acfa003148aded28a002cc2a06f81a002c1f332fba00023b6857433a001f3077f68cc001aaa6a78e5c0016245cfb3ec00119e4f7d97c000eb1cf46982000892348249e00040c2704a2e000000000000000000000000000000000000000000000000000000000000000000000a61b1b0e000000000000000000000000000000000000000000000000000000000000000000000122af6f588000000000000000000000000000004860d7da6f,0x2fa40584c860026eac8c235000222bcf7ed0e001d6cd63b6cc0018addcf808a0013eee3b4a48000f2fea71406000a70f12ddc40005b1f7ea7820000f2fea7140000000000000000000000000000000000000000000000000000000013af639c9a000000000000000000000000000000000000000000000000000000000000000000000896080b1e000000000000000000000000000004bef9436411611a0ac918e0000000000000000000000000000008683d358cc00000000000000021a0f4d633100541264177fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xabce0c2128600a70f12ddc4400a250199a602009d912056fc00098d2271397e0094132dd033c008f54348ccfa008a953b496b80085d6420607600811748c2a34007c584f7f3f2007799563bdb00072da5cf876e006e1b63b512c00695c6a71aea00f3ceef10f2c005fde77eae66005b1f7ea782400566085641e20051a18c20ba0004ce292dd55e0048239999f1c004364a0568dc003ea5a71329a0039e6adcfc58003527b48c616003068bb48fd4,0x938fe99851a008f03961f058008a7742a5b960085eaef2c6d400815e9bb3210007cd24839d4e007845f4c088c0073b9a1473c8006f2d4dcdf06006aa0fa54a44006614a6db58000618853620be005cfbffe8bfc00b91c5bc80440053e358f6276004f57057cdb4004acab2038f200463e5e8a42e0041b20b10f6c003d25b797aaa003899641e5e8003e719405adc002f80bd2bc62002af469b27a000266816392dc0021dbc2bfe1a001d4f6f469580018c31bcd496001436c853fd2000faa74dab10000b1e216164e000691cde818a0002057a6ecc800000000000000000000000000000000000000000000000000000001c0ec66af400000000000000000801b7ff4e00000000000000000000000000000000000000000000000000000000722ec586c0000000000000000000000000000048c53794c11665b310a90dc000000000000000000000000000006d6cd2a11e0000000000000001b5b34a847300446403a4b220b5e620f4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x11b52261000000000000000000000000000000256af1c9cf0b4bb50505bfe0000000000000000000000000000031cd70b0aa000000000000000095685211ff0012ad0a4240200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ca8908aea000981c3d119de,0x4ed22e75114004c7b7f58744004a24d03bd720047ce211f3a2025ef7cd69230004320c2e60020040ca13c9632012825a2acd3c003c1cb5902900039c606738c000376f5756ef0003518a83a5200032c1f91db5000306b4a01180002e149ae47ae002bbdebc7dde0029673cab40e0027108d8ea3e0024b9de7206e0022632f5569e00200c8038ccc0025800660748001b5f21ff92c00190872e2f5c0016b1c3c658c00154a62bc2a6001204658d1ea000fadb67081a000d570753e4a000b00583747a0008a9a91aaaa000652f9fe0da0003fc4ae17080001a59bc4d380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,0,0x1c26c8226000000000000000001ca30960c000000000000000001d23a6bc400000000000000001c1468de8200000000000000001c971ba60a00000000000000005f0655bb960000000000000000a01ca0ee880000000000000000ff391f0648000000000000000181231752f800000000000000022b36cb65bc0000000000000002368b812e580000000000000002c95bd783fa0000000000000002d8895ed30a0000000000000002e85fd5c15e0000000000000002655d74fc4600000000000000015a50431e3c0000000000000000e60bd732ce0195084aee00e00000000000000000000000000000000000000001fb6b614575e0000000000000018e2635840aa0000000000000012b1acfbe472000000000000000d1a973bd0ce000249e73c4f200de6df24e5380000000000000000000000000000013471bd724005bca7eeadc0000066ddd7aba000000000000000000000000000000000000000000000000000000067cf01fe96]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem case93 : ∀ x, ¬Profile 93 x := of_pass 93 tape93 (by decide +kernel)
def tape94 : Tape := [0x18a177172fe00053870fb6540000000000000000000000000000000000000000000000000000104df1dc5c452054857726529600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce219115fcb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e8fd06fc7600000000000000002153f4d454000000000000000bed074f89da000000000000002ebe5fa0cd2200000000000000000000000000000000000000001262532a084305beca1a672a6,0x140a99e188cfe00062ebdb4e280080ada77e02600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cb942c8ac000bc10715f6c0008c532acf7a000000000000000000000000000000000000000000000000000000006c72a85860002ca78b901006e355dd77b76000000000000000109aa5fd1fa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ee9b4886c6067a3dd14726007619e5b5f2f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a941ff37946000000000000000000000000000009f707cbb700000000000000000000000000000000000000000000000000000158594b2035dc,0x6608d7accdd0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bf183d3eded038535e21e971054506a0fa88106fec84671f9708b2b41b811b90a60ff5c220810c09db9ef99330dad77305441b0f4bfd624f48d10e596d3b688d127a69aede1e5140a99e188cfd1596494ec16e7171d97fb6a14f18a0a43627551000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb6ad55f40000000000000000133a30e428000000000000000000000000000000000000000,0x18afd458801001c2778698070038604e0f5cd003345d7b5c15002d51a2f7e17002ca78b900f70dc9fed49887b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c26050000001e6335b0000008664f59000001af0b7dd00000461fc079000009d450aa5000013b3d05670000242ade49300003ddb58c4d000063d1c166900009972a2c7d0000e2645064500014276fa3570001bd8cbe3450002578300b3b0003141df2c6b0003f6f6d60890005036d440bf00063c9b86df30007a54de694900093ffcb3ac1000b0ec8c51bf000d137a1832f000f4f803e57b0011c3f446fa90014719bd94a1001758ed38451001a7a13f3af3001dd4f61097d002169397c21700253649a2b770515a8c047b5d00000000000000000000000000000000000000000000000000000000000000000,0x5032b10000002819595000000afbf19d0000022f3180b000005a544a6100000c94e221900001913663f900002dcb758ad00004df4e017b00007d43753570000bfcf4b79d000119f91c14b0001904d134b1000227660bebd0002e3d2af29f0003c9fd799210004de183c0050006240b5979300079f68c149b00095362763b9000b42c4552a9000d6ff0bbad5000fdcdfa7d9100128b1fe998300157bda027c7,0x12c9c10d2fe000e1750c9e3e000a917c976b0012a42d8b158500e1750c9e3eb09d6c7a8f7e540000000000000,0x1a3fa9b8fe00019c7ab43680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004aac4859500000000000000000000000000000022ff8cf6a909d6c7a8f7e5400000000000000000000000000000ce3d5a1b40000000000000000671ead0da0501d00a0abd51e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x6872a8b0212006642afe0b68006412b7114c00061e2be41e16005fb2c57276e005d82cca30c4005b52d3d3a1a005922db043720056f2e234cc80054c2e96561e005292f095f76005062f7c68cc004e32fef7222004c030627b7a0049d30d584d00047a31488e280045731bb977e00434322ea0d40041132a1aa2c003ee3314b382003cb3387bcd8003a833fac63000385346dcf8600e38940a0d9a00cb0464b2d3e00b4f9ad25fea002f93639f4e2002d636acfe38002b33720078e00290379310e60026d38061a3c0024a387923940022738ec2cea00204395f3640001e139d23f98001be3a4548ee0019b3ab85244001783b2b5b9c001553b9e64f2001323c116e4a001544ba179c4000ec3cf780f6000c93d6a8a4e000a63ddd93a4000833e509cfa000603ec3a6520003d3f36afa8,0x3d7b217dc72003ae4483966000384d6ef504e0035b695b0a3a00331fbc6c428003088e327e16002df209e3802002b5b309f1f00028c4575abde004f91c0e961e002396a4d1fb8003b8f88ea942001e68f249394001bd21904d8000249f2c66b880016a4667c15c00140d8d37b4a001176b3f3536001057c659578000c49016a9120009b228262fe00071b4ee1cec0004f6a0be37000033cab9d71c0001e69f9a8ce0000ee3e23aa60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057c60d23cc0007110790fbe0000000000000000296d9446110ba6d1b3b537400000000000000000000000000000ee3e23aa50000000000000000771f11d528302180bd03f3500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xc8599a9a2a00000000000000057a733a3721015e9cce8dc8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007908a6a281e007671cd5e20a0073daf419bf80071441ad55e6006ead4190fd2006c16684c9c000697f8f083ae0066e8b5c3d9c006451dc7f7880061bb033b176005f2429f6b64005c8d50b25500059f6776df3e00575f9e2992c0054c8c4e531a005231eba0d06004f9b125c6f4004d0439180e2004a6d5fd3ad00047d6868f4bc00453fad4aeaa0042a8d406898004011fac2284,0x892c66bab88008629b7873bc0083270853bf20080245920426007d21a9ecc5a007a1efab948e00771c4b85cc40074199c524f8007116ed1ed2c006e143deb560006b118eb7d9600680edf845ca00650c3050dfe006209811d632005f06d1e9e66005c0422b669c0059017382ed0019d38ceddf5a0052fc151bf38004ff965e876e01232234a80460049f407817d60046f1584e00a0043eea91a83e0040ebf9e7074003de94ab38a8003ae69b800dc0037e3ec4c9100034e13d191460063be4396ae0002edbdeb21ae004cbf3a30bb40028d6804b2180025d3d117a4c0022d121e4280001fce72b0ab4001ccbc37d2e8001ecc0b396d40016c665163520013c3b5e2b860010c106af3ba000dbe577bbf0000abba8484240007b8f914c580004b649e148c00042c888de0e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035aa49694c00000000000000000000000000000302af337cb0dbedd83f46c200000000000000000000000000,0x1260884530a000f11b76bef8000bc2e692ae80008ee0de125a00052544e02c60001d67406eb4000000000000000000000000000000000000000000047706f09200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034ed0d94110f1d7a528234e00000000000000000000000000000d6514d1b880000000000000005dc391bc0b301770e46f02d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x9362595e1a20090138884d92008cc4b7ab980008975e6d257000862715f915e0082d8451fd4e007f89744693c007c3aa36d52c0078ebd29411a00759d01bad0a00724e30e18f8006eff60084e8006bb08f2f0d6006861be55cc6006512ed7c8b40061c41ca34a2005e754bca092005b267af0c800057d7aa17870005488d93e45e00513a086504e004deb378bc3c004a9c66b282c00474d95d941a0043fec50000a0040aff426bf8003d61234d7e8003a1252743d60036c3819afc6003374b0c1bb40054d583dae5a002cd70f0f3920029883e35f800026396d5cb700022ea9c8375e001f9bcbaa34e001c4cfad0f3c0018fe29f7b2c0015af591e71a,0x677e38c73b60063de148c13000603df050eaa005c9dcc15c220058fda7da99c00555d839f716010115ac05bc4004e1d3b2920a004a7d16edf820046dcf2b2cfc00433cce77a76003f9caa3c7f0003bfc860156a006b1e5d0263c0034bc3d8b05c00311c194fdd6002d7bf514b500029dbd0d98ca00263bac9e644002c1b8fb5b0a001efb6428136001b5b3feceb00017bb1bb1c2a00141af7769a400107ad33b71c000cdaaf0049600093a8ac521000059a6689f8a0004fb75713a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f7a4a1462000000000000000000000000000003a0243b285109488997261e00000000000000000000000000000e4850aafc400000000000000063fa34ace59018fe8d2b396800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x3e424898ef1224716c25f8600000000000000000000000000000b910ccf8f400000000000000045664cdd5b300f2e60d06bf40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009de0583e996009a40340370e0096a00fc84880092ffeb8d202008f5fc751f7c008bbfa316cf600881f7edba7000847f5aa07e80080df3665562007d3f122a2dc00799eedef0560075fec9b3dd00318ad7d11af0006ebe813d8c2025f016462e00,0xa49b2761c0a32f720728efb8009cd2de4ea280098eeb9c513800950a953b84600912670b1f56008d424c2866600895e279ed7400857a0315484008195de8bb94007db1ba022a40079cd95789b20075e970ef0c20072054c657d2006e2127dbee001b0974585ebc006658dec8d00006274ba3f410012acdcaf1f36005aac712c22e00eacd50dbdb000d032e69811a004f00038f75c00a370ecac8e8004737ba7c57a00435395f2c8a003f6f716939a003b8b4cdfaaa0056bfe014b200033c303cc8c8002fdedf42fd8002bfabab96e6002816962fdf6002a0f746720000204e4d1cc14001c6a28933240018860409a340014a1df801440010bdbaf6852000cd9966cf620008f571e36720005114d59d8000012d28d0490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022eb04dcdc0000000000000,0x33b959f79440025f8f014b240021e2114d8b6001dcb32866480019b453bf3da00159d74f816c0011869630efe000d6fb769c8e000958d8a2a20000541f9db7b2000609eeba3e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000416dec726d131757792cb7a00000000000000000000000000000bca3fcd23a00000000000000046bd7eced5f00f7973bd3ed000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xa8d4c8f98ee00a4bdea3268000a0a70b6b412009c902ca41a40098794ddcf340094626f15cc600904b904ea5805651e5670e4600881dd2c057c008406f3f930e007ff015320a0007bd9366ae300077c257a3bc20073ab78dc954006f949a156e6006b7dbb4e478016d7db9d751a00634ffdbff9c005f391ef8d2c005b224031abe00570b616a8500052f482a35e2004edda3dc374004ac6c5151060046afe64de980042990786c28003e8228bf9ba003a6b49f874c0036546b314de00323d8c6a270002e26ada3002,0x8523fc66fd000810f04d87e8007cfa0d4a0000078e515bb8160074d01e2d02e0070bb269e844006ca62f1005c006891378187200647c3ff308a00606748648a2005c5250d60b800583d59478d000542861b90e60050136a2a8fe004bfe729c1140047e97b0d92c0043d4837f144003fbf8bf095a003baa94621720037959cd3988003380a5451a0002f6badb69b80034bb28ab0ee002741be999e600232cc70b1fc001f17cf7ca14001b02d7ee22a0016ede05fa420012d8e8d125a000ec3f142a70000aaef9b428800069a0225a9e0002850a972b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ca724b660000000000000000000000000000000000000000000000000000000414f78e7e7140eeeb500a4a000000000000000000000000000009feaa024e20000000000000003bf7fc0dd4900d1e3f230682000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x45b693631d14e0d2a7310ce00000000000000000000000000000966b6b4efa0000000000000002f019188ae5008d04b49a0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1b6c14c72e2868995751c5013536aba75054009577daa0f74009162e31278c008d4deb83fa2008938f3f57ba,0xa9b541fee5800a559d8c8b3a122d9b47db6ca009ca3065c4fc0098479d261de0093ec33efebe008f90cab9ba0008b3561838800086d9f84d56202de5714c359c02721f21df26e0079c7bcaac0600756c53748e6007110ea3e5c8006cb581082a80136ddffe77da0063feae9bc6a005fa3456594c00d40cc3b83a60056ec72f930e00529109c2ff0004e35a08ccd00049da37569b200457ece2069200631ac608b3e003cc7fbb405400386c927dd360034112947a18002fb5c0116f8002b5a56db3da0026feeda50ba0022a3846ed9c001e481b38a7c0019ecb20275e00159148cc440001135df96120000e5cec77fc600087f0d29ae2000423a3f37c400000000000000000000000000000370814870a00000000000000000000000000000000000000000000000000000000000000000,0x42995ce8bcc003e22e13d6e2004e14b8c5d40003535e9e6d0e0030bf6e3b8240032cade12f9a0027d276e4e5000235bfb39966001ee57f8e47c001a6f03e2f920015f88837aa80011820c8c5be000d0b90e10d40008951535bea00041e998a7000006d9658a9de000501540cae6000000000000000024464829f400000000000000000a604efc8600000000000000000000000000000000000000000000000000000000000000000000123617b0c0000000000000000000000000000004767bab4e9156dd75bcb17e0000000000000000000000000000094b9c178d00000000000000002e7a0c75c13008b6e256143c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xa93e794ccd400a4c7fda17ea00a05181f6300009bdb064ae160097648a9f92c05f46fff165c6008e779348f58008a01179da6e00858a9bf2584008114204709a007c9da49bbb000782728f06c60073b0ad451dc006f3a3199cf2006ac3b5ee80800664d3a4331e0061d6be97e34005d6042ec9480058e9c74145e0054734b95f74004ffccfeaa8a004b86543f5a000470fd8940b6,0xae89b57d35a00a9d9ad4f9ca00a529a52203800a0799cf46a8009bc994c6d160097198c99386009269846b9f4008db97c3e06400890974106d20084596be2d42007fa963b53b0007af95b87a20007649535a08e0071994b2c6fe006ce942fed6e0068393ad13dc00ea8e20189b4005ed92a760ba005a29224872a009f60da0f6b4008c31a35e27e004c1909bfa7600476901920e60042b8f964754003e08f136dc4003958e9094320034a8e0dbaa2002ff8d8ae110002b48d080780002698c852df00021e8c02545e001d38b7f7ace001888afca13c0013d8a79c7ac000f289f6ee1a000a78974148a0005c88f13af800011886e616800000000000000004a53e110e60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a097d688000000000000000000000000000004b0082d98f15f945812c5ba000000000000000000000000000008a097d688600000000000000022825f5a215005645ee6153a0000000000000000000000000000000000000000000000000000,0x47f0efc1e7164f8b6f8daf40000000000000000000000000000070c5cadcee0000000000000001c3172b73b900467b9eca150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x9f8f05ebe64009b0ff6efc7e0c6e4d748a67c07e6dbe6daf48008d92c9fb6c6008913baff4de008494ac032f802c3d9802f4f6007b968e0af280077177f0ed400072987012b5a006e19611697201361feddf8fa00651b431e5a200609c34223bc005c1d25261d400579e1629fec00531f072de04004e9ff831c1c004a20e935a360069b96e2f1f8004122cb3d666003ca3bc4147e003824ad45298003dac2af0d26002f268f4cec8002aa78050ce00026287154afa00223c0b4c362001d2a535c72a0018ab446054200142c356435a000fad2668174000b2e176bf8c0006af086fda400022ff973bbc000000000000000055576915e40000000000000,0x5bb9c83e878005715098ecdc0052704adf13e004dcb8c2f5a2004926cd7fa040060d8a88c956003fdd50202ca003b38917072e003693d2c0b900031ef1410ff4002d4a55614560028a596b18ba002400d801d1c001f5c1952180001ab75aa25e20016129bf2a460012f3e586dde000cc91e9330c0008245fe376e00037fa133bd200000000000000000000000000000000000000000039169ea3b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a4beafb9d1696070e57c4200000000000000000000000000000674d8095f4000000000000000135e881c1dd0026bd10383bc0b5e620f48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xa160f48a6ac009cbc35dab10009817772af72009372b87b3d6008ecdf9cb838008a293b1bc9c0085847c6c0fe0080dfbdbc562007c3aff0c9c4007796405ce260072f181ad28a006e4cc2fd6ec011c15219c60c006503459dfb200605e86ee416,0,0x1cf2065fe2602a6a149855c0000d5560e82ac000000000000000000000000000000000000000000000000000001ccf98d5fcbe0000000000000015481a8747d600000000000000101743e02670000000000000000b0eddb236f000000000000000071e5abebf9e00000000000000044a8dc25e8c000000000000000277724cf2de000000000000000147ba8b085000000000000000009f8c75d636000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2b4476bc400000000000000000866bdcee0000000000000000013a071a55c00000000000000002798204a0000000000000000004972a6abec00000000000000007f3b4005740000000000000000cf5aa13b6a00000000000000013c1ce202dc0000000000000001d2ee3ff8d00000000000000001dc44ef54d40000000000000001e5fd32e8d80000000000000002d252e724d20000000000000002e1b14335f20000000000000002f1baae69340000000000000001dd808c4a60]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem case94 : ∀ x, ¬Profile 94 x := of_pass 94 tape94 (by decide +kernel)
def tape95 : Tape := [0xb9631b7871dc000000000000000000000000000006ab770ad52000000000000000000000000000000000000000000000000000000000000000001008811415398055d91743f658000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d137a577d71e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093c4c44d080000000000000004f3a563677a001192ba2732c000000000000000463c5cde1b8011142910c05a0000000000000000000000000000000000000000122d54b3338505b1c39b4c456,0x13e119afcc0ba000613e362224007f519372cba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023751ecac8000869804306a0008c0f1cd89c000000000000000000000000000000000000000000000000000000004df709a540001f5837d99600107864fd35000056cabf58100000000000000000000000000000000000000000000000000000000000000000000004cd9fe91600008f35bb60e00000000000000000000000000001e8489124760b8703bdcc43600000000000000000000000000000000000000000006a4e8f79e00039ea4550d800000000000000005395ea443e000000000000016cceba2240c8000000000000000172a8220560000000000000000002c87df23a000000000000000000000000000000000000000000000000000009cfe0d0cd812,0x2dedf52201b01f05b53c3c1703aca25607cdd0562fe3cb12330713a614f87e708becd24b1c170a64a348c89df0c0555482f2810da10d1cf72290f37f23500f3f10ca29ab6cd371257d67bc898d13e119afcc0b915661288549ef16e6dea2369c518639a1763a6f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f2c5eb6d4000000000000000000000000000000000000000,0x1c63e0c499d001c63e0c499d001c63e0c499d001c63e0c499d001bdca36c145001f2c5eb6d3b0022b161264eb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c259f0000000ea8edb00000042aa713000000db59315000002488992d0000053bc422d00000ab4243650000140527db9000022d7ea679000039270e67500005936266c300008585b5e830000c0c4f7c7900010dc28793b00016f5ce28ff0001e8738489300027bd9308d100032c47c5d890003fc55d805d0004ee6e1ff99000604c8c153f000741664d8550008a60c61227000a3443b089300162ae33bdbb0014ebaa26e8d001395a3d99b50012231d05dcb00148fdf5f0f500172a822055f0019f300128fd096b59cf673cb00000000000000000000000000000000000000000000000000000000000000000,0x25877f0000001359dd90000005739ecb001c63e0c499d000002f19e539000006b4934c9001c63e0c499d00001960ad1d700002bf6a89e3000047ce9bf1500006fa6b727b0000a6829a911001c63e0c499d001c63e0c499d001c63e0c499d000259ee082cf001c63e0c499d001c63e0c499d001c63e0c499d001c63e0c499d001c63e0c499d001c63e0c499d001c63e0c499d001c63e0c499d001c63e0c499d,0x1136c0dcda4000ce910a5a3a0009aecc7c3ac01114535b208700ce910a5a3ad0903bc5fa809e0000000000000,0x1fbdd23f630903bc5fa809e00000000000000000000000000000bf8f36854a0000000000000005fc79b42a4b01af023aabe540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x60b8f3ee3aa005ebd16ca444005cc139a64e0005ac55c8257c0058c97f5e6180056cda23a6b40054d1c5167500052d5e7f27ea0050da0ace886004ede2daa922004ce250869be004ae67362a5a0048ea963eaf60046eeb91ab900044f2dbf6c2c0042f6fed2cc801f25a93d6c10003eff448ae00003d036766e9c003b078a42f3600390bad1efd200370fcffb06e003513f2d710a00331815b31a600311c388f242002f205b6b2dc002d247e47378002b28a12341400292cc3ff4b0002730e6db54c00253509b75e80023392c9368200213d4f6f71e001f41724b7ba001d45952785600345636aad0e00194ddadf98c001751fdbba28002114f16a630001bef8d48c56001758a771d82000f62892bc98000d66ac07d32000b6acee3dce00096ef1bfe6a000773149bf060005773777fa200037b5a5403e00017f7d300d8,0x332f9cec9da0030d525e4ade002e7aaedcbe40078fcc87fbba0029c5c0ccdec00276b49c4ef2002510d2bcff60022b65bb50fa003e6814727480035e337da4c4001ba6f69d40800194c7f9550e0016f2088d612001bbc7add8920016e1e55d2ac000fe2a375920000d882c6da26000b2db565b2a0008d33e5dc2e000678c755d3400041e504de380001c3d945f3c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025a7707efb0ab2be9a53ef000000000000000000000000000000dde3d6ec480000000000000006ef1eb7624701f340a393a42000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1cffd7b2205e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000705fb3baf60006e053cb3064006baac5ab16a0069504ea326e0066f5d79b37200649b6093478006240e98b57c07a9595e0d296005d8bfb7b786005b31847388a0058d70d6b99000567c9663a940054221f5bb9803167bada9c3e02b860c3a7d74004d12ba43ea6004ab8433bfac00485dcc340b0004603552c1b40043a8de242ba0157edf387d78003ef3f0144c2003c99790c5c8003a3f02046cc0037e48afc7d000358a13f48d6,0x7295a1f3b4e006fee011e158006d466048764006a9ebf72d6e0067f71e9d37800654f7dc79820062a7dcf1f8c0060003c1c5960391eb85edaea005ab0fa711aa005809599b7b6005561b8c5dc00052ba17f03ca005012771a9d4004d6ad644fde004ac3356f5e800481b9499bf2004573f3c41fc0042cc52ee806004024b218e12003d7d114341c003ad5706da2600a78d50052cc0035862ec263a0032de8decc44003036ed1724e002d8f4c41858002ae7ab6be620028400a9646e0044dfa0470ce003bc19d6f0c6002049281568c001da1873fc960025977fe6e7a00185245948aa001a74a0d865600130303e94c000105b6313aca000db3c23e0d4000b0c21686de0008648092ce80005bcdfbd2f20003153ee78fc00006d9e11f060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061ddb895e200000000000000002a7a0d59f50ca5ff3de793200000000000000000000000000000ce37c4f2ae000000000000000671be279569,0x4e7b4910040001c572fb790000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032241958730e75fcb90999200000000000000000000000000000d08ebb0bbe0000000000000005b3e71d522f016cf9c7548bc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a8c84749300077e4e39ef3a00753d42c9544,0x8ecafa443f6008ba8b8aeb82008886771930e0085643583a9a008241f3ee226007f1fb2589b2007bfd70c313e06e190fe27bca0075b8ed98056007296ac027e2006f746a6cf6e006c5228d76fa00692fe741e8400660da5ac6100062eb6416d9c005fc92281528005ca6e0ebcb40059849f564400056625dc0bcc0053401c2b35800501dda95ae4004cfb99002700049d9576a9fc0046b715d518800bea276f8bb400a973f7f98a0003d50511482c003a2e0f7efb800370bcde97440033e98c53ed0005b3e71d5230004fe4182ab0e002a82c79357400276085fdd00003423aec2ef600211c02d2c18001df9c13d3a4001ad77fa7b30001ac177fefae001492fc7ca48001170bae71d4000e4e7951960000b2c37bc0ec000809f626878,0x510891923ca004d97e72a37a00d49695a1ab00046b6925a2da004345e7f228a003fd53d8a23a003c6493221ea0038f3e8ba19a0064dfdc776ac00321293ea0fc002ea1e9820ac002b313f1a05c0027c094b200c00244fea49fbc0029ca74efa4e001d6e9579f1c0019fdeb11ecc001831d7e90ea00131c9641e2e000fabebd9dde000c3b4171d8e0009496f51b2e000559eca1cee0001e94239c9e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cc964454c00000000000000000000000000000370aa6804f0fe2f6805e24e00000000000000000000000000000dee26fa8c4000000000000000618310d9d6101860c43675840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x559cbbb3c3b015672eecf0f200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099468c1aa560095d5e1b2a06009265374a9b6008ef48ce29660e1475e5bd4d600881338128c60084a28daa876008131e342826007dc138da7d6007a508e727880076dfe40a73800736f39a26e8006ffe8f3a698006c8de4d264800691d3a6a5f80065ac90025a800623be59a558005ecb3b32508005b5a90ca4b80057e9e66246a0054793bfa41a,0x9a1dec2d78e009686ea60a420092efe893cf6008f58e6c6faa008bc1e4fa25e00882ae32d512008493e1607c60080fcdf93a7a007d65ddc6d2e0079cedbf9fe2007637da2d2960072a0d86054a006f09d6937fe006b72d4c6ab20067dbd2f9d6601c969f97ea100060adcf602ce005d16cd9358000597fcbc68340055e8c9f9ae8005251c82cd9c00dc25506089c004b23c49330400478cc2c65b80043f5c0f986c00405ebf2cb20007702aae79b6003930bb93088003599b9c633c00502132d5a6e002e6bb62c8a4002ad4b45fb580033fa96889240023a6b0c60be0025c525a221a001c78ad2c6260018e1ab5f8da00154aa992b8e0011b3a7c5e42000e1ca5f90f6000a85a42c3aa0006eea25f65e00061d7b1f204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024ebf5ddbe000365b62dbca0000000000000000000000000000039701ccd4b116902c3c57d200000000000000000000000000000c3af63e408,0xd2399be4fc0009290ba354800052e7d885920005e9d5e951c0000000000000000000000000000000000000000000c574f1e940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fa8e1afb312bf75b2948c400000000000000000000000000000bd3abd2a3a00000000000000046f606efd5700f85d18476b2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xa84f3fda98e00a454b1bf9d800a05a23a4a24009c5f9589a6e009865076eaba00946a7953b0400906feb38b50008c755d1db9a00887acf02be600848040e7c30008085b2ccc7c02f3d7b67e7900078909696d12007496087bd5c00709b7a60da801ba52e6f91900068a65e2ae3e0064abd00fe8a0060b141f4ed4005cb6b3d9f2000f015b99a5f00054c197a3fb60050c7098900000a71e4f68c4a0048d1ed530960082917d675fe0040dcd11d12c00652f68b4cce0038e7b4e71c20034ed26cc20e0030f298b1258002cf80a962a40032439a3f374002502ee6033a0021086045384001d0dd22a3d0001913440f41c001518b5f446600111e27d94b2,0x61fb296b238005e011dd915200f327f1bd85200d700499f7de005212fb22ea2004e18ef90dbe004a1ee3fecd8004624d86cbf20073b56f8106e003e30c148a28003a36b5b694200363caa2485e0032429e92778002e489300692002a4e876e5ac0026547bdc4c800225a704a3e2001e6064b82fc001a66592621800166c4d94132001272420204c000e78366ff68000a7e2adde820006841f4bd9c00028a13b9cb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fa0b920e513b7d2cadbf7600000000000000000000000000000a0fc6e9d420000000000000003c5ea97af8700d34b512e65a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x97d5bc200e0000000000000002f72caca041008e58605e0c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a19be28c08e009da1d6f9fa80099a7cb67ec20095adbfd5dde0091b3b443cf807192153c23660089bf9d1fb2e0085c5918da480081cb85fb962007dd17a6987e0079d76ed77980075dd63456b202103c4af3fe0006de94c214e80069ef408f4020065f534fd31e,0xa9e9c3c657a00a5a9a83abe200a1698caf24a009d2971238b00098e95597f180094a93a0c5800090691e80be6008c2902f524e039d3e72635180083a8cbddf1c007f68b052584007b2894c6bea0076e8793b2520072a85daf8ba017c43dcddfce014e096aacea401262e1c7e19e0061a7ef81256005d67d3f58be005927b869f260054e79cde58c009e9cfdaaa04004c6765c725c0048274a3b8c20043e72eaff2a003fa71324592003b66f798bf8003726dc0d2600032e6c0818c8002ea6a4f5f2e002a66896a5960026266ddebfc0021e65253264001da636c78cc0019661b3bf32001525ffb059a0010e5e424c02000ca5c899268000865ad0d8d00004259181f380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091c2f20a40000000000000000000000000000000000000000004401b8b997148b1e1c0a5d00000000000000,0x15910f45754001135b1ae602000cda54174b000087ef68035e00042398e920e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120cb3c58e0000000000000000000000000000045b5d971511519767c68698000000000000000000000000000009669da18f00000000000000002f011427caf008d033c7760e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xa9b37d5642800a5581fbf2d600a0fcc228184009ca1649103400984606f9ee20093eaa962d90008f8f4bcbc3e008b33ee34aec0086d8909d99c00827d330684a007e21d56f6f80079c677d85a601d22007dff2200710fbcaa304006cb45f131b2006859017c0600063fda3e4f1000f08d0ccba56005b46e8b6c6c0056eb8b1fb1a0052902d889ca00917d3e62c9a0049d9725a72600457e14c35d4004122b72c4820056dd2126b8a00386bfbfe1e00034109e6708e0039698bd184c002b59e338dec0026fe85a1c9a0022a3280ab48001e47ca739f60019ec6cdc8a6,0x6f2e03dc6c8006af113aea2c0066b42380d8e00627733530f0005e3a43254520059fd52f77b60055c062c9b18005183729be7a004d46826e1de00490992405400044cca2128a200408fb1e4c040055cc768f4f0003815d1892ca0033d8e15b62c002f9bf12d98e00316634bf1e000272210d20540022e520a43b6001ea8307671a001a6b4048a7c00162e501adde0011f15fed140000db46fbf4a40009777f9180600053a8f63b680000fd9f35ecc000000000000000000000000000000000000000000000000000000011d40b564c0000000000000000000000000000000000000000000000000000000000000000000007ccc4f5c200000000000000000000000000000000000000000043cf02dc9d15a679b8dfca6000000000000000000000000000007ccc4f5c1600000000000000026ffd8ccc6d0074ff8a66548000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x161b7943461f000000000000000000000000000000736c68f3740000000000000001cdb1a3cdcd004823c1982820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009dcc55d418c00998f65a64f00e6957ea12478092bc394f45c2008cd8951cf1600889ba4ef27a00845eb4c15dc008021c49393e007be4d465ca20077a7e43800401eb64787a964,0xa17ff1d081a009d140cc30d20098a827b598c00943c42a8246008fd05d9aafe008b64788d3b80086f8937fc7000828cae7252a007e20c964de40079b4e45769c007548ff49f560070dd1a3c80e006c71352f0c800680550219820063996b1423a005f2d8606af4005ac1a0f93ae005655bbebc660051e9d6de520004d7df1d0dd800753a1a974140044a627b5f4c00403a42a8804003bce5d9b0be003762788d9760032f69380230002e8aae72aea002a1ec9653a20025b2e457c5c002146ff4a514001cdb1a3cdce00186f352f6880014035021f40000f976b147fa000b2b86070b20006bfa0f996c000253bbec226000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000736c68f380000000000000000000000000000046be50d745,0x1cf5b0e839400187ebf3be3a001407cd8f8e0000f90dbe3386000b19ea36e2c0006a2f88a8d200022c06de378000000000000000000000000000000000000000000000000000000000000000000001063106f6c0000000000000000029aa851360000000000000000000000000000000000000000000725c3155e0000db627dfd80000000000000000476f1ac55916639d04de472000000000000000000000000000006ffa45a4100000000000000001bfe91690410045fc6b868a60b5e620f480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x9e6f116dec80099f81fc196e0095812e1541400910a3c68eba008c934abc96000881c59104060083a56763eac007f2e75b7952007ab7840b3f8007640925ee9e0071c9a0b2944006d52af063ea0068dbbd59e90006464cbad936005fedda013dc005b76e854e820056fff6a892800528904fc3ce004e12134fe7400499b21a391a0068faa149cfa0040ad3e4ae64003c364c9e90a0037bf5af23b00033486945e56002ed177998fc002a5a85ed3a20025e39440e4800216ca2948ee,0x420f87cbe5e003fc35f951e8003d77375e572003b2b0f278fc0038dee6f0c88003692beba012003446968339c0031fa6e4c726002fae4615ab0002d621ddee3a002b15f5a81c60047079481e8600267da53a8da0036a457d4ee00021e554ccfee001f992c96378001d4d045f7040020155b320560018b4b3f1e1800184720e15d000141c638452c0011d03b4d8b6000f841316c42000d37eadffcc000aebc2a935600089f9a726e0000653723ba6a0004074a04df40001bb21ce18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c71fb160000331c7b1de000000000000000024c2836c750b4b37611cd1800000000000000000000000000000331c7b1dd20000000000000000995571597300132aae2b2e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x4fd879149200bcdf3ef42f08004b4028a70340048f400703be0046a7d83974a00445bb002ad4,0,0x253becba52c0000000000000002dd0ded633e0000000000000002d9e7754978016e1c866401e001d35eb052840000000000000000dab4ba13460000000000000000000000000000000000000000000000000000020951c0908fe0000000000000019ac67e4cca6000000000000001294f05daef2000000000000000dc56c5fec9a0000000000000008cf8634f2360001770b4fc9a0091df82bc7a2000000000000000000000000000000000000000001c808a799fe0000000000000000efd03abe760000000000000000728e40749a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1e8c557460000000000000000060199f3da00000000000000000df8f35bd000000000000000000e37b4427a0000000000000000382645f9840000000000000000622e105ae40000000000000000a548a0a81000000000000000010227e43f720000000000000001858345a710000000000000000230b3927d5600000000000000023bea5d197200000000000000024796548ce60000000000000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem case95 : ∀ x, ¬Profile 95 x := of_pass 95 tape95 (by decide +kernel)
def tape96 : Tape := [0x288b7a725b000000000000000018398f50bd40000000000000000000000000000000000000000000000000000000000000000010265f8b28dc205836964796520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000288b7a725b000000000000000000454c1220200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fe59d827e80073130e96db201705e9974b1a004897076ba8a028ca2a24ac1c0008ed9f92752000000000000000000000000000125f13e2940b05c3a92608346,0x1421f2db11fdc00061f58524100080be83b6a740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0c7f638f0000acecb99b780008dd012f1e00000000000000000000000000000000000000000000000000000000062a9f027800023b4a329400000000000000000000000000000000000000000000000000000000000000000000288b7a725b000000000000000000454c122020000000000000000000000000000000000000000000000000000000000000000000000000000000747671cc6dec0000000000000000000000000000000000000000000000000000000567ee31618000000000000000000000000000023238c40f980000000000000000000000000000001096bfbec000000000000000000000000000000000000000000000000000015813d752fe64,0x67db1eabee7560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047752462ae3020d84220248d03cd5b8450165058736f6e73e5073b4dd41d51308e9d396815c50a92f83c125570c36e89d5273f0dd5ceb9fb8cf0f6fd1fccabc5110517779b3c11295c218d5e771421f2db11fdb15a9c8efa2413172d61e4ae15d18acd9c75f78500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000163de29f47e0000000000000000000000000000014e58340a4000081be54a12000000000000000000000000000000000000000,0x288b7a725af00288b7a725af00288b7a725af002471de3e85900288b7a725af002ce03b945df00316f01a16f7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023238c40f97000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a40f90023238c40f970000008188fb30000019ea55d3000004356eb010000096cadcdf000012dd6b6ad000022964f9df00003b166ed5d0023238c40f970000924abfc670000d7a657b790023238c40f970023238c40f97000239d130ebb0023238c40f970023238c40f970004c1b8c1b390023238c40f970023238c40f970008c389988850023238c40f97000c60f357565000e7d12b054500221cef09c090020c6aff24bf001f5b0ce9603001dd57084639001c2f5c6c51d001f8ed150e6d0023238c40f970026eccb0d7df0979f202ec7c700000000000000000000000000000000000000000000000000000000000000000,0x288b7a725af000000000000000288b7a725af0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000288b7a725af00000024689bf00288b7a725af000001fbbad030000052041e3900000b6c7594d00288b7a725af0000299486e25000046c834c57000071bc3a89d0000ae2839a3100288b7a725af00288b7a725af00288b7a725af00288b7a725af00288b7a725af00288b7a725af00288b7a725af00288b7a725af00288b7a725af00288b7a725af000c335b29aeb00288b7a725af00288b7a725af00288b7a725af00288b7a725af,0x105a192d0f6000d14e0f0d92000a771a5a476011940e43a3c700e24f99e04610a015e71cfae20000000000000,0x3669cf2fae00000000000000000000000000000000000000000022dcf29da10a015e71cfae200000000000000000000000000000d265edeb920000000000000006932f6f5c9701d96557520a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x6a3c0bc97d400680e3c9fa320065e06d75c8e0063b29e4beec006184cf22148005f56fff83a6005d2930ce604005afb61a48600058cd927aabe00569fc350d1c005471f426f7800524424fd1d600501655d3434004de886a9690004bbab77f8ee00498ce855b4c00475f192bda80045314a020060043037ad82620040d5abae4c0003ea7dc8471e003c7a0d5a97a003a4c3e30bd800381e6f06e360035f09fdd09200c6d385f460a003195018954e002f67325f7aa002d396335a08002b0b940bc640028ddc4e1ec20026aff5b8120002482268e37c00225457645da002026883a838001df8b910a940031ad6665d80002aa5f56a900002455d03effa0015417c6940a001313ad3f6660010e5de158c4000eb80eebb22000c8a3fc1d7e000a5c7097fdc00082ea16e23a000600d2444960003d3031a6f40001a533f09520000000000000,0x2f3944a1f64002cc294d6ce6002a4be50ba6a0027d535407ec00255e857556e0022e7d5aa2f2003732b38b1fa001dfa7613df6001b83c648b7800190d167d8fc00169666b267e00141fb6e74000011a9071c184001074677941a000cbba785c88000a44f7baa0a0007ce47ef78e0005b967f3e120002e0e85929200006a388e0160000000000000000000000000000003ecd9914a0000000000000000000000000000003b3f8b95e0000000000000000000000000000000000000000000000000000000470f3f698a00000000000000000000000000000276afcb27d0bdac3c921b8a00000000000000000000000000000c4427e607000000000000000062213f3038301b9959c58fd200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x74347eda51c0071bdcf0f29e1d591175dbd28006cd06f78da4006a59bfadb260067e30fe28aa00656c601762c0062f5b04c3ae00607f0081130005e0850b5eb4005b91a0eac3600591af11f9b80056a4415473c00542d91894be0051b6e1be24002209eeb7ed1c004cc98227d46004a52d25cac8017e4c30d685c00456572c65ce0042eec2fb350010f9c05c0e4e003e016364e54003b8ab399bd800391403ce95a00369d54036dc003426a4384600031aff46d1e2,0x7146b11da06006e74a2d5f30006ba2948e4580068d086469820065fe77feeac00632c69b73d400605a5b6f8fe02e47cb9f4cc6005ab63ee03500057e4309887a0055122250da200524014092cc004f6e05c17f4004c9bf779d1e013e5e0bda97a0046f7daea770004425cca2c9a004153be5b1c2003e81b0136ec003bafa1cbc140038dd938413e00360b853c66800333976f4b9000306768ad0ba002d955a655e2002ac34c1db0c0027f13dd603400251f2f8e55e00224d2146a88001f7b12fefb0001ca904b74da0019d6f66fa02001704e827f2c001432d9e0456001160cb9897e000e8ebd50ea8000bbcaf093d00008eaa0c18fa0006189279e220004907cf55ee00007475ea87600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d20e47ad50d9459657ab5c00000000000000000000000000000db176e01c80000000000000006d8bb700e4501ecf4b78403800000000000000000000000000,0x4841de9960000000000000000000000000000000000000000000000000000000000000000000000000000000003b460899ce0000000000000000000000000000035339ed27b0f814e1cfeb9400000000000000000000000000000dd49b9b5b000000000000000060d0413f7cb01834104fdf2e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000823306cbb10007f60f884038007c8eea3c5620079bcdbf4a8c0076eacdacfb4007418bf654de,0x97824f6dad200942f15808560090dbdb935dc008d88a1a6360008a3567b90e40086e22dcbe6a00838ef3debee00803bb9f1972007ce880046f8007995461747c0076420c2a2000072eed23cf86006f9b984fd0a006c485e62a8e0068f524758140065a1ea8859800624eb09b31c005efb76ae0a2005ba83cc0e2601690c7fd7976005501c8e69300051ae8ef96b4004e5b550c438004b081b1f1be0047b4e131f42004461a744cc600410e6d57a4c003dbb336a7d0003a67f97d554003714bf902da0033c185a305e00306e4bb5de2002d1b11c8b680029c7d7db8ec0026749dee67000232164013f6001fce2a1417a001c7af026efe001c63903ee32001767cc41fc600130455f59d2000f2e0872512000bdace85296000887949801a000699d5e73ce0001e120bdb2400000000000000001c3fe13d52,0x8158d93e3fc00722d3e2f0c000376aefa077a0033f120d2a8c004d2bbbbca2e002cfd83370b0002983b4693c200323767ca5dc00229016cd9e8001f1647ffcfa001b9c793200c001822aa6431e0014a8db9663200112f0cc8944000db53dfac56000a3b6f2cf680006c1a05f27a000347d19158c0000000000000000000000000000000000000000000000000000000040fc68330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000379cecdced11048f21fcac000000000000000000000000000000c2f5389930000000000000000554b48c304d01552d230c13a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x98bd8e23178009543bf5548a0091c9f08779c008e5021b9aae008ad652ebdc000875c841e0d2078125c865870008068e6826f8007cef17b4a0a04562d49685020075fb7a1902e007281ab4b342006f07dc7d654006b8e0daf9660068143ee1c7801e35546fbc68006120a14629c005da6d2785b0005a2d03aa8c20056b334dcbd4005339660eee6004fbf97411f8004c45c87350c0048cbf9a581e0045522ad7b300041d85c09e42,0x97b71a5a8ea0093db49a0c34008fff78e6f7e008c23a82d2c8008847d77361200846c06b995a00809035ffca4007cb46545fee0078d8948c3380074fcc3d26820213ae571bfe2006d45225ed1400696951a505e00658d80eb3a80061b1b0316f2005dd5df77a3c0059fa0ebdd8400561e3e040ce0052426d4a418004e669c90762004a8acbd6aac0046aefb1cdf60042d32a6313e003ef759a9488003b1b88ef7d200373fb835b1c003363e77be66002f8816c21b000387db9415fc0027d0754e8420023f4a494b8c002018d3daed6001dddb44cf34001861326756800148561ad8b20010a990f3bfc000ccdc039f460008f1ef802900005161ec65da00013a4e0c92200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003dbd0b9cb51259bc4508bfa00000000000000000000000000000bd0ac9a38e00000000000000046e40b9d55100f81e28a6a9e000000000000000000000000000000000000000,0x3dc96d0d831351da6daf69800000000000000000000000000000a15f651a440000000000000003c83c5e9d9900d3cd34b279800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a7265d41bc400a34a8c87f0e009f6ebbce258009b92eb145a2,0xa0df75b9f80009d02dee91fc0099264818478009549b1476f409c03ba3ee4fa008d9083a5bec0089b3ecd4e680085d756040e40081fabf33360007e1e28625dc007a419191856007664fac0ad200728863efd4e006eabcd1efca006acf364e2460066f29f7d4c200631608ac73e005f3971db9ba005b5cdb0ac360057804439eb00053a3ad6912c004fc716983a8004bea7fc762400480de8f68a00044315225b1c004054bb54d980062247a6934a00389b8db3290004ba4b7645000030e26011786002d05c940a02002929326fc7e00254c9b9eefa00217004ce176001d936dfd3f20019b6d72c66e0015da405b8ea0011fda98ab64000e2112b9de0000a447be905c000667e5182d800028b4e475540000000000000000384af3a3f400000000000000000000000000,0x42e712947de003ee1b64287c003adc59f091a0036d6fd9e9b80032d1a14ca56002ecc44faaf4002ac6e8a8b900026c18c56c2e0022bc3004ccc001eb6d3b2d6a001ab17760e080016ac1b0eea60012a6bebcf44000ea1626afe0000a9c061907e000964114448e0002914d751ba00000000000000003a2252822400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d3723ba8e00000000000000004055c51f611425a7a261e3000000000000000000000000000000a2c6809f9a0000000000000003d0a703bd9500d5a488d178e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xa367ba43916009f625df19b4009b5d019fa50009757a54daee00935248fbb8c008f4ceca9c2a008b479057cc80087423405d6600833cd7b3e04007f377b61ea0007b321f0ff3e0267f4f82d632007327666c07a006f220a1a118006b1cadc81b60067175176254006311f5242f0005f0c98d238e005b073c8042c005701e02e4ca0052fc83dc568004ef7278a606004af1cb386a40084b284aea10,0xa32358dcd74009ed79b15d56009a8bdd4ed380096401f87d1a0091f461c0cfc008da8a3f9cdc03a722e8a8e58008511286bca00080c56aa4c82007c79acddc6400782def16c460073e2314fc28006f967388c0a006b4ab5c1bec0066fef7fabce010658900a50a005e677c6cb90005a1bbea5b720055d000deb540051844317b36004d388550b180048ecc789afa0044a109c2adc0040554bfbabe003c098e34aa00037bdd06da8200337212a6a64002f2654dfa46002ada9718a2600268ed951a080022431b8a9ea001df75dc39cc0019ab9ffc9ae00155fe235990001114246e972000cc866a795400087ca8e0936000430eb1991800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120dcd5a720000000000000000000000000000044bbdc701d14fb4c2b335be0000000000000000000000000000099755180ce0000000000000002ff4a978403008fddfc68c0e0000000000000000000000000000000000000000000000000000,0x42ed7079cb158b2a279c1cc000000000000000000000000000007fcdbe3f2400000000000000027f04b73bb70077d0e25b32600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000abbad46adb000a76f16a3d92,0xa0109277896009be1bb6feca0097b2e4685000093840d60b34008f55365916a008b265f5179e0086f78849dd20082c8b142408007e99da3aa3c007a6b033307200763c2c2b6a600720d5523cdc006dde7e1c3100069afa714944006580d00cf7a006151f9055ae005d2321fdbe400cc6454f5ec80054c573ee84c0050969ce6e82004c67c5df4b6007b9ea06638000440a17d0120003fdb40c8754003bac69c0d8a00377d92b93be00334ebbb19f4002f1fe4aa028002af10da265c002a2464cd18c0022935f932c6001e64888b8fc001a35b183f30001606da7c5660011d80374b9a000da92c6d1ce00097a556580400054b7e5de3800011ca75646e00000000000000000000000000000000000000000000000000000000000000000,0x43fec8f0894003fa0644e506004e18272496a0044738e7f58e0032853667a5c003421a979e680029c86d2333e0027159d074040021956a7bcd0001cad3f3c89400184eda9a5040013f075f8176000f921155de8000b33acb3a5a0006d548116cc000276e36f33c0000000000000000000000000000000000000000002b5d65deaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df1dc7dd0000000000000000045e64a238d1602fb09f74f2000000000000000000000000000007687d22d6a0000000000000001da1f48b5a9004a14e35c62600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xa41b6ee16d21df371ebd9cac009b5ea59cfb600970040fac260092a1dc58898008e4377b650a0089e5131417c008586ae71dee00812849cfa5e007cc9e52d6d000786b808b34200740d1be8fb4006faeb746c26006b5052a48960066f1ee02508006293896017a005e3524bddec0059d6c01ba5c0055785b796ce005119f6d7340004cbb9234fb200485d2d92c24,0xa137c323ad0009ccdd7fcb48009863ecd5bbe0093fa01aec36008f901687cac008b262b60d240086bc4039d9a0082525512e12007de869ebe8800797e7ec4f00007514939df760070aaa876fee006c40bd500640067d6d2290dc00636ce702152005f02fbdb1ca005a9910b424000562f258d2b80051c53a6632e004d5b4f3f3a40048f1641841c00448778f149200401d8dca50a003bb3a2a3580003749b77c5f80032dfcc5566e0034a01b1f6c4002a0bf60775c0025a20ae07d40021381fb984a001cce34928c2001864496b9380013fa5e449b0000f90731da26000b2687f6a9e0006bc9ccfb14000252b1a8b8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000809eaf350000000000000000000000000000000000000000000000000000000007338d24a400000000000000000000000000000469eb26f89164d0fed53b18000000000000000000000000000007338d24a300000000000000001cce34928c1004803836e5e400000000000000000000000000000000000000000000000000000000000000000,0x2407e0f500000000000000000000000000000048fe4e5a5d16951370c20fc0000000000000000000000000000069d724cfd600000000000000013d856e6f810027b0adcdf040b5e620f4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xa3529c1d66e009ec2b737c0e009a32d2521b00095a2ed6c7520091130886cf2008c8323a12940087f33ebb83600836359d5dd8007ed374f0378007a43900a91a0075b3ab24ebc007123c63f45c006c93e1599fe006803fc73fa0006374178e542005ee432a8ae2005a544dc30840055c468dd62600513483f7bc6004ca49f12168004814ba2c70a004384d546cac003ef4f06124c003a650b7b7ee003fab6c2506c00314541b0330002cb55cca8d20029e5293cef600239592ff414001f05ae199b6001a75c933f580015e5e44e4fa001155ff68a9a000cc61a8303c000836359d5de000a65215469a000000000000000000000000000000000000000000000000000000000000000000000000000000,0,0,0x8d89e300600000000000000001422fd86740000000000000000296f1b639200000000000000004b99afeaa800000000000000004cf99288860000000000000000d1b1fb7ebc00000000000000013fe5a335e20000000000000001d80ab13e2600000000000000029093fb16de00000000000000029db5a912340000000000000002c88d34f9000000000000000002d7657b68dc0000000000000002e6df7896aa0000000000000001d4428bb69e0000000000000000f07adc6b58005958c1e1ada000000000000000000000000000000000000000022eb4f04ee68000000000000001da7a136782c0000000000000015feffbd6c3a0004a98d1af5a01bb1ec9166d40000000000000000000000000000000000000000074fe16229200000000000000004a9cfa8b56e00000000000000028600fb64ca00005133d567a00209ec7511480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem case96 : ∀ x, ¬Profile 96 x := of_pass 96 tape96 (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem impossible_range (n : ℕ) (h₁ : 93 ≤ n) (h₂ : n ≤ 96) : ∀ x, ¬Profile n x := by
  interval_cases n
  · exact case93
  · exact case94
  · exact case95
  · exact case96
end

section
open Finset Arxiv.«2607.08366» Research.Modulus Research.Modulus.SignedRows FormalCuts FormalCenters FormalExchange FormalSteps FormalLayers

private theorem valid_iff_isValidMod {N : ℕ} {A : Finset (ZMod N)} : Valid A ↔ IsValidMod A := by
  constructor <;> intro hv w hlen hsum
  · exact hv w hlen (by simpa only [nsmul_eq_mul] using hsum)
  · exact hv w hlen (by simpa only [nsmul_eq_mul] using hsum)

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R2_H3_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro M _ A
  dsimp only
  intro hvm hinj hlo hhi short hno4 hsix hfew hbal hgain hgain1 hinc hdisj
  have board : Board A := ⟨valid_iff_isValidMod.mpr hvm, fun x hx y hy e => hinj x hx y hy e⟩
  have noFour : NoFour A := fun c b hb1 hb2 hb3 => hno4 c b hb1 hb2 hb3
  have six : SixBound A := fun c => hsix c
  have few : FewPaths A := fun c hc => hfew c hc
  have pack : Packing A := ⟨hinc, fun hne hc hd => hdisj _ _ hne hc hd⟩
  have sharp : Sharp A := by
    refine ⟨?_, ?_⟩
    · intro s P Q z hf hbal'
      let f : Inventory M → Inventory M := fun i => (P i, Q i)
      have hinj' : Set.InjOn f s := fun i hi j hj e =>
        hf.inj i hi j hj (congrArg Prod.fst e) (congrArg Prod.snd e)
      have h1 := (hbal (s := s.image f) (z := z) (fun j hj => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
        exact ⟨hf.pos i hi, hf.neg i hi, hf.disj i hi, hf.shift i hi, hbal' i hi⟩)).1
      have himg : (atRank s P 2).image f = (s.image f).filter (fun i => i.1.card = 2) := by
        ext j; simp only [mem_image, mem_filter, atRank, f]
        constructor
        · rintro ⟨i, ⟨hi, hc⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, hc⟩
        · rintro ⟨⟨i, hi, rfl⟩, hc⟩; exact ⟨i, ⟨hi, hc⟩, rfl⟩
      have hcard : (atRank s P 2).card = ((atRank s P 2).image f).card := (card_image_of_injOn (hinj'.mono (filter_subset _ _))).symm
      rw [hcard, himg]
      exact h1
    · intro s P Q z hf hbal' hbig e he
      let f : Inventory M → Inventory M := fun i => (P i, Q i)
      have hinj' : Set.InjOn f s := fun i hi j hj e =>
        hf.inj i hi j hj (congrArg Prod.fst e) (congrArg Prod.snd e)
      have h2 := (hbal (s := s.image f) (z := z) (fun j hj => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
        exact ⟨hf.pos i hi, hf.neg i hi, hf.disj i hi, hf.shift i hi, hbal' i hi⟩)).2
        (fun j hj => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hj; exact hbig i hi) e he
      have himg : (atRank s P 2).image f = (s.image f).filter (fun i => i.1.card = 2) := by
        ext j; simp only [mem_image, mem_filter, atRank, f]
        constructor
        · rintro ⟨i, ⟨hi, hc⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, hc⟩
        · rintro ⟨⟨i, hi, rfl⟩, hc⟩; exact ⟨i, ⟨hi, hc⟩, rfl⟩
      have hsum : (∑ i ∈ s, mass (P i).card (Q i).card) = ∑ j ∈ s.image f, (1 : ℚ) / 2 ^ (j.1.card + j.2.card) := by
        rw [sum_image hinj']; rfl
      have hcard : (atRank s P 2).card = ((atRank s P 2).image f).card := (card_image_of_injOn (hinj'.mono (filter_subset _ _))).symm
      rw [hsum, hcard, himg]
      exact h2
  have excl : Exclusive A := by
    intro c d ne hc hd
    rcases hd with hd | hd | hd <;> omega
  have hlay : Layout A := ⟨board, by omega, noFour, six, few, pack, excl⟩
  have he := hlay.profile_bounds sharp hgain hgain1 (by omega)
  obtain ⟨he', hl, ht'⟩ := concrete_profiles board (by omega) (by omega) short he
  exact impossible_range A.card hlo hhi _ (profiles_feasible _ (by omega) he' hl ht')

end
