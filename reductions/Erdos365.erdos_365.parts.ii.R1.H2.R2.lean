import OMAReductions.R_Erdos365_erdos_365_parts_ii_R1
import Mathlib

/-!
# Consecutive powerful pairs with varying cube classes

A second reduction of @Oceanswave's dyadic step. H1 covers the left
members by polynomially many families. Each has a separate exceptional
set of at most floor(log₂ m) primes. Away from this set the exponents
agree modulo three. H2 counts right-hand patterns in one such family.

The unconditional part is a gap principle for rational cubes. If x<y
give the same cube class of (x−1)/(x+1), the two cross products are
a common factor times cubes. Their difference forces y>x². Thus the
two covers cost only an extra polynomial factor, even when the primes
in the exceptional sets have no upper bound in terms of m.
-/

namespace OMA.R_Erdos365_erdos_365_parts_ii_R1_H2_R2
open Finset
open scoped Classical

def H1 : Prop :=
  ∃ k M : ℕ, ∀ m : ℕ, M ≤ m →
    ∃ F : Finset (Finset ℕ), F.card ≤ m^k ∧
      (∀ n : ℕ, 0 < n → n ≤ 2^m → Nat.Powerful n → Nat.Powerful (n+1) →
        ∃ S ∈ F, n ∈ S) ∧
      ∀ S ∈ F, ∃ P : Finset ℕ, P.card ≤ Nat.log 2 m ∧
        ∀ n ∈ S, ∀ t ∈ S, ∀ p ∉ P, n.factorization p % 3 = t.factorization p % 3

def H2 : Prop :=
  ∃ k M : ℕ, ∀ m : ℕ, M ≤ m → ∀ S P : Finset ℕ, P.card ≤ Nat.log 2 m →
    (∀ n ∈ S, 0 < n ∧ n ≤ 2^m ∧ Nat.Powerful n ∧ Nat.Powerful (n+1)) →
    (∀ n ∈ S, ∀ t ∈ S, ∀ p ∉ P, n.factorization p % 3 = t.factorization p % 3) →
    ∃ R : Finset ℕ, R.card ≤ m^k ∧ ∀ n ∈ S, ∃ r ∈ R,
      ∀ p ∉ P, (n+1).factorization p % 3 = (r+1).factorization p % 3

lemma cube_of_val {n : ℕ} (hn : 0 < n) (h : ∀ p, n.factorization p % 3 = 0) :
    ∃ a : ℕ, n = a^3 := by
  refine ⟨∏ p ∈ n.factorization.support, p ^ (n.factorization p / 3), ?_⟩
  rw [← Finset.prod_pow]
  calc
    n = ∏ p ∈ n.factorization.support, p ^ n.factorization p :=
      (Nat.prod_factorization_pow_eq_self hn.ne').symm
    _ = _ := by
      apply prod_congr rfl
      intro p _
      rw [← pow_mul,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (h p))]

lemma common {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ p, a.factorization p % 3 = b.factorization p % 3) :
    ∃ g u v : ℕ, 0 < g ∧ a = g*u^3 ∧ b = g*v^3 := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have H (n : ℕ) (hn : 0 < n) (hd : g ∣ n)
      (hm : ∀ p, n.factorization p % 3 = g.factorization p % 3) :
      ∃ u : ℕ, n = g*u^3 := by
    obtain ⟨u,hu⟩ := cube_of_val (Nat.div_pos (Nat.le_of_dvd hn hd) hg) (by
      intro p
      rw [Nat.factorization_div hd,Finsupp.tsub_apply]
      have := hm p
      omega)
    exact ⟨u,by rw [← hu,Nat.mul_div_cancel' hd]⟩
  have hgval (p : ℕ) : g.factorization p % 3 = a.factorization p % 3 := by
    unfold g
    rw [Nat.factorization_gcd ha.ne' hb.ne',Finsupp.inf_apply]
    rcases le_total (a.factorization p) (b.factorization p) with h1|h1
    · rw [min_eq_left h1]
    · rw [min_eq_right h1,h p]
  obtain ⟨u,hu⟩ := H a ha (Nat.gcd_dvd_left _ _) (fun p => (hgval p).symm)
  obtain ⟨v,hv⟩ := H b hb (Nat.gcd_dvd_right _ _) (fun p => (h p).symm.trans (hgval p).symm)
  exact ⟨g,u,v,hg,hu,hv⟩

lemma spacing {x y : ℕ} (hx : 1 < x) (hxy : x < y) (same : ∀ p,
      ((x-1).factorization p + 2*(x+1).factorization p) % 3 =
      ((y-1).factorization p + 2*(y+1).factorization p) % 3) :
    x^2 < y := by
  have h0 : 0 < x-1 := by omega
  have h1 : 0 < y-1 := by omega
  obtain ⟨g,u,v,hg,hu,hv⟩ := common
    (show 0 < (y-1)*(x+1) by positivity) (show 0 < (x-1)*(y+1) by positivity) (by
      intro p
      rw [Nat.factorization_mul h1.ne' (by omega),Nat.factorization_mul h0.ne' (by omega),
        Finsupp.add_apply,Finsupp.add_apply]
      have e := same p
      omega)
  have ex : x-1+1=x := by omega
  have ey : y-1+1=y := by omega
  have diff : g*u^3 + 2*x = g*v^3 + 2*y := by
    rw [← hu,← hv]
    nlinarith
  have hlt : v < u := by
    by_contra! h
    have := Nat.mul_le_mul_left g (Nat.pow_le_pow_left h 3)
    omega
  have lower : g*(v^3+3*v^2) ≤ g*u^3 :=
    Nat.mul_le_mul_left _ (le_trans (by nlinarith [sq_nonneg v] : v^3+3*v^2 ≤ (v+1)^3)
      (Nat.pow_le_pow_left hlt _))
  have gap : 3*(g*v^2) < 2*y := by nlinarith
  have key : 3*((x-1)*(y+1)) ≤ 2*y*v := by
    rw [hv]
    rw [show 3*(g*v^3) = 3*(g*v^2)*v by ring]
    exact Nat.mul_le_mul_right v gap.le
  have vx : x ≤ v := by
    by_contra! h
    have h2 : v ≤ x-1 := by omega
    nlinarith [Nat.mul_le_mul_left (2*y) h2,Nat.mul_le_mul_right y h0]
  have bound : x^3 ≤ (x-1)*(y+1) := by
    rw [hv]
    exact (Nat.pow_le_pow_left vx 3).trans (Nat.le_mul_of_pos_left _ hg)
  by_contra! hy
  have H := Nat.mul_le_mul_left (x-1) (Nat.add_le_add_right hy 1)
  have hh : (x-1)*(x^2+1) < x^3 := by
    nlinarith [congrArg (fun n => n*x^2) ex]
  exact (not_lt_of_ge (bound.trans H)) hh

lemma layer {x y : ℕ} (hx : 1 < x) (h : x^2 < y) :
    Nat.log 2 (Nat.log 2 x) < Nat.log 2 (Nat.log 2 y) := by
  have hl : 1 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) (by rw [pow_one]; omega)
  have h1 := Nat.pow_log_le_self 2 (by omega : x ≠ 0)
  have h2 := Nat.pow_log_le_self 2 (by omega : Nat.log 2 x ≠ 0)
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_succ]
  apply (Nat.mul_le_mul_right 2 h2).trans
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_mul]
  exact (Nat.pow_le_pow_left h1 _).trans h.le

theorem count (S P : Finset ℕ) (B : ℕ)
    (bounds : ∀ x ∈ S, 1 < x ∧ x ≤ B)
    (outside : ∀ x ∈ S, ∀ y ∈ S, ∀ p ∉ P,
      ((x-1).factorization p + 2*(x+1).factorization p) % 3 =
      ((y-1).factorization p + 2*(y+1).factorization p) % 3) :
    S.card ≤ 3^P.card * (Nat.log 2 (Nat.log 2 B)+1) := by
  let f := fun x => ((fun p : P => (⟨((x-1).factorization p.val + 2*(x+1).factorization p.val) % 3,
      Nat.mod_lt _ (by decide)⟩ : Fin 3)),Nat.log 2 (Nat.log 2 x))
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro x hx y hy he
    have same (p) :
      ((x-1).factorization p + 2*(x+1).factorization p) % 3 =
      ((y-1).factorization p + 2*(y+1).factorization p) % 3 := by
      by_cases hp : p ∈ P
      · exact congrArg Fin.val (congrFun (congrArg Prod.fst he) ⟨p,hp⟩)
      exact outside x hx y hy p hp
    have e := congrArg Prod.snd he
    change Nat.log 2 (Nat.log 2 x) = Nat.log 2 (Nat.log 2 y) at e
    rcases lt_trichotomy x y with h|h|h
    · exact False.elim ((layer (bounds x hx).1 (spacing (bounds x hx).1 h same)).ne e)
    · exact h
    · exact False.elim ((layer (bounds y hy).1
        (spacing (bounds y hy).1 h (fun p => (same p).symm))).ne e.symm)
  have sub : S.image f ⊆ (univ : Finset (P → Fin 3)) ×ˢ range (Nat.log 2 (Nat.log 2 B)+1) := by
    rintro _ ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    refine mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
    change Nat.log 2 (Nat.log 2 x) ≤ Nat.log 2 (Nat.log 2 B)
    exact Nat.log_mono_right (Nat.log_mono_right (bounds x hx).2)
  rw [← card_image_of_injOn inj]
  simpa [Fintype.card_fun] using card_le_card sub



lemma cell_bound (S P : Finset ℕ) {m : ℕ} (hm : 2 ≤ m)
    (few : P.card ≤ Nat.log 2 m) (bounds : ∀ n ∈ S, 0 < n ∧ n ≤ 2^m)
    (left : ∀ n ∈ S, ∀ t ∈ S, ∀ p ∉ P, n.factorization p % 3 = t.factorization p % 3)
    (right : ∀ n ∈ S, ∀ t ∈ S, ∀ p ∉ P,
      (n+1).factorization p % 3 = (t+1).factorization p % 3) :
    S.card ≤ m^4 := by
  let f := fun n : ℕ => 2*n+1
  have inj : Function.Injective f := by intro i j h; unfold f at h; omega
  have hc : 3^P.card ≤ m^2 := by
    calc
      _ ≤ (2^2)^P.card := Nat.pow_le_pow_left (by decide) _
      _ = (2^P.card)^2 := by rw [← pow_mul,mul_comm,pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide : 0 < 2) few).trans
        (Nat.pow_log_le_self 2 (by omega : m ≠ 0))) _
  have small : Nat.log 2 (2*2^m+1) < m+2 := by
    apply Nat.log_lt_of_lt_pow (by positivity)
    rw [pow_add]
    have hp : 0 < 2^m := by positivity
    norm_num
    omega
  have h : m+1 < 2^(m+1) := Nat.lt_two_pow_self
  have hl : Nat.log 2 (Nat.log 2 (2*2^m+1)) < m+1 :=
    Nat.log_lt_of_lt_pow' (by omega) (by omega)
  rw [← card_image_of_injective S inj]
  refine (count (S.image f) P (2*2^m+1) ?_ ?_).trans ?_
  · intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    have := bounds n hn
    unfold f
    omega
  · intro x hx y hy p hp
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    have h1 := left n hn t ht p hp
    have h2 := right n hn t ht p hp
    unfold f
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel,show 2*n+1+1=2*(n+1) by ring,
      show 2*t+1+1=2*(t+1) by ring]
    have hn0 := (bounds n hn).1.ne'
    have ht0 := (bounds t ht).1.ne'
    simp only [Nat.factorization_mul (by decide : 2 ≠ (0:ℕ)) hn0,
      Nat.factorization_mul (by decide : 2 ≠ (0:ℕ)) ht0,
      Nat.factorization_mul (by decide : 2 ≠ (0:ℕ)) (Nat.succ_ne_zero n),
      Nat.factorization_mul (by decide : 2 ≠ (0:ℕ)) (Nat.succ_ne_zero t),Finsupp.add_apply]
    simp only [Nat.succ_eq_add_one]
    omega
  · rw [show 4=2+2 by decide,pow_add]
    exact Nat.mul_le_mul hc (by nlinarith)

lemma cover_card (S : Finset ℕ) {α : Type} (F : Finset α) (U : α → Finset ℕ) (b : ℕ)
    (cover : ∀ n ∈ S, ∃ i ∈ F, n ∈ U i) (bound : ∀ i ∈ F, (U i).card ≤ b) :
    S.card ≤ F.card * b := by
  have sub : S ⊆ F.biUnion U := fun n hn => mem_biUnion.mpr (cover n hn)
  calc
    _ ≤ ∑ i ∈ F, (U i).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _i ∈ F, b := sum_le_sum bound
    _ = _ := by simp

theorem main : H1 → H2 → OMA.R_Erdos365_erdos_365_parts_ii_R1.H2 := by
  classical
  rintro ⟨a,A,ha⟩ ⟨b,B,hb⟩
  refine ⟨a+(b+4),max 2 (max A B),fun m hm => ?_⟩
  obtain ⟨F,hF,cover,left⟩ := ha m (by omega)
  let D := (Icc 1 (2^m)).filter fun n => Nat.Powerful n ∧ Nat.Powerful (n+1)
  have bd (n) (hn : n ∈ D) : 0 < n ∧ n ≤ 2^m ∧ Nat.Powerful n ∧ Nat.Powerful (n+1) := by
    obtain ⟨h,h'⟩ := mem_filter.mp hn
    exact ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2,h'⟩
  change D.card ≤ _
  rw [pow_add]
  refine le_trans (cover_card D F (fun S => S ∩ D) (m^(b+4)) ?_ ?_)
    (Nat.mul_le_mul_right _ hF)
  · intro n hn
    obtain ⟨h,u,v,w⟩ := bd n hn
    obtain ⟨S,hs,hh⟩ := cover n h u v w
    exact ⟨S,hs,mem_inter.mpr ⟨hh,hn⟩⟩
  intro S hs
  obtain ⟨P,few,fixed⟩ := left S hs
  obtain ⟨R,size,rep⟩ := hb m (by omega) (S ∩ D) P few
    (fun n hn => bd n (mem_inter.mp hn).2)
    (fun n hn t ht => fixed n (mem_inter.mp hn).1 t (mem_inter.mp ht).1)
  let U := fun r : ℕ => (S ∩ D).filter (fun n =>
    ∀ p ∉ P, (n+1).factorization p % 3 = (r+1).factorization p % 3)
  rw [pow_add]
  refine le_trans (cover_card (S ∩ D) R U (m^4) ?_ ?_) (Nat.mul_le_mul_right _ size)
  · intro n hn
    obtain ⟨r,hr,he⟩ := rep n hn
    exact ⟨r,hr,mem_filter.mpr ⟨hn,he⟩⟩
  intro r _
  have sub (n) (hn : n ∈ U r) := mem_inter.mp (mem_filter.mp hn).1
  apply cell_bound (U r) P (by omega : 2 ≤ m) few
  · intro n hn
    have := bd n (sub n hn).2
    exact ⟨this.1,this.2.1⟩
  · intro n hn t ht
    exact fixed n (sub n hn).1 t (sub t ht).1
  intro n hn t ht p hp
  exact ((mem_filter.mp hn).2 p hp).trans ((mem_filter.mp ht).2 p hp).symm

end OMA.R_Erdos365_erdos_365_parts_ii_R1_H2_R2
