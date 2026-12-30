import OMAReductions.R_Erdos287_erdos_287_R1_H2_R3_H3_R2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity.Basic

-- Reduction Erdos287.erdos_287.R1.H2.R3.H3.R2.H2.R1 of the residual step in receipt 152956
-- Credit: @sloan111
-- After @marcusbuffett's original split and David Rosa's simultaneous
-- constraints. The upper pair uses Xuyang Peng's 145-group argument
-- at revised parameters. Related to @joewandy's PR 377688.
-- H1 and H3 have separate multi-file Lean proofs. H2 remains open.
-- https://github.com/sloan111/open-math-agents/tree/erdos287-adjacent-multiples/research/erdos287/day27

namespace OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1
open Finset OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2

/-- The continuous finite certificate. The first missing pair works for every subset. -/
def H1 : Prop :=
  ∀ B : ℕ, 38 ≤ B → B ≤ (1053741 * 2^16970 / 1000000) →
    ∃ x : ℕ, x+1 ≤ B ∧ (∑ n ∈ Ioc x B, 1 / (n : ℝ)) < 1 ∧
      ∀ y : ℕ, (y = x ∨ y = x+1) →
        ∃ p D : ℕ, Nat.Prime p ∧ p ∣ y ∧ p ∣ D ∧
          (∀ n ∈ Finset.Icc 2 B, n ∣ D) ∧
          (∀ n ∈ Finset.Icc 2 B, ¬ p ∣ n → p ∣ D / n) ∧
          ∀ W : Finset ℕ, W ⊆ Finset.Icc 2 B → (∀ n ∈ W, p ∣ n) →
            y ∈ W → ¬ p ∣ (∑ n ∈ W, D / n)

/-- A bounded integer problem. Remove the multiples of every prime whose
    cofactor numerator is too small, then test only the remaining rows. -/
def H2 : Prop :=
  ∀ A B : ℕ, 2 ≤ A → A ≤ B →
    (1053741 * 2^16970 / 1000000) < B →
    B < ((2 : ℕ) ^ (2 ^ (262144 * (145 * 2^95000000000)^8 - 2)) * 2 ^ ((145 * 2^95000000000)^10)) →
    (Icc 2 B).lcm id ≤ (∑ n ∈ Icc A B, (Icc 2 B).lcm id / n) →
    ¬ ∃ S : Finset ℕ, S ⊆ Icc A B ∧
      (∀ j : ℕ, A ≤ j → j+1 ≤ B → j ∈ S ∨ j+1 ∈ S) ∧
      (∀ y ∈ S, ∀ p : ℕ, Nat.Prime p → p ∣ y →
        p ≤ ∑ j ∈ Icc 1 (B/p), (Icc 1 (B/p)).lcm id / j) ∧
      (∀ p ∈ (Icc 2 B).filter Nat.Prime,
        p ≤ (∑ j ∈ Icc 1 (B/p), (Icc 1 (B/p)).lcm id / j) →
        p ∣ ∑ n ∈ S, (Icc 2 B).lcm id / n)

/-- Above the revised classical cutoff, a pair with two large prime factors. -/
def H3 : Prop :=
  ∀ M : ℕ, ((2 : ℕ) ^ (2 ^ (262144 * (145 * 2^95000000000)^8 - 2)) * 2 ^ ((145 * 2^95000000000)^10)) ≤ M →
    ∃ x p q : ℕ, (M : ℝ) / Real.exp 1 + 1 < x ∧ x+1 ≤ M ∧
    p.Prime ∧ q.Prime ∧ p ∣ x ∧ q ∣ x+1 ∧ (∑ j ∈ Icc 1 (M/p), (Icc 1 (M/p)).lcm id / j) < p ∧ (∑ j ∈ Icc 1 (M/q), (Icc 1 (M/q)).lcm id / j) < q

lemma harm (x b : ℕ) (hx : 1 ≤ x) (hxb : x ≤ b) :
    (∑ n ∈ Ioc x b, 1 / (n : ℝ)) ≤ Real.log b - Real.log x := by
  induction b, hxb using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    have hb : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hp : 0 < (b : ℝ)+1 := by positivity
    have hq := Real.log_le_sub_one_of_pos (div_pos hb hp)
    rw [Real.log_div hb.ne' hp.ne'] at hq
    have id : (b : ℝ)/(b+1) - 1 = - (1/(b+1 : ℝ)) := by field_simp; ring
    rw [id] at hq
    rw [show Ioc x (b+1) = insert (b+1) (Ioc x b) by
      ext i; simp only [mem_insert, mem_Ioc]; omega, sum_insert (by simp),Nat.cast_add_one]
    linarith

lemma avoid_prod (p : ℕ) (hp : Nat.Prime p) (F : Finset ℕ)
    (he : ∀ i ∈ F, ¬ p ∣ i) : ¬ p ∣ ∏ i ∈ F, i := by
  induction F using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx]
    intro h
    exact (hp.dvd_mul.mp h).elim (he x (by simp))
      (ih fun i hi => he i (mem_insert_of_mem hi))

lemma tight {B y p D K : ℕ} (hp : Nat.Prime p) (py : p ∣ y)
    (hm : ∀ j : ℕ, 1 ≤ j → j ≤ K → j ∣ D) (dp : 0 < D)
    (bound : B < p*(K+1)) (small : (∑ j ∈ Icc 1 K, D / j) < p) : ∃ D : ℕ, Nat.Prime p ∧ p ∣ y ∧ p ∣ D ∧
    (∀ n ∈ Finset.Icc 2 B, n ∣ D) ∧
    (∀ n ∈ Finset.Icc 2 B, ¬ p ∣ n → p ∣ D / n) ∧
    ∀ W : Finset ℕ, W ⊆ Finset.Icc 2 B → (∀ n ∈ W, p ∣ n) →
      y ∈ W → ¬ p ∣ (∑ n ∈ W, D / n) := by
  classical
  let F := (Icc 2 B).filter (fun n => ¬ p ∣ n)
  let R := ∏ i ∈ F, i
  have unit : ¬ p ∣ R := avoid_prod p hp F (fun i hi => (mem_filter.mp hi).2)
  have row (n : ℕ) (hn : n ∈ Icc 2 B) (hd : p ∣ n) :
      1 ≤ n/p ∧ n/p ≤ K ∧ (n/p) ∣ D ∧ n * (D / (n/p)) = p * D := by
    have he := Nat.mul_div_cancel' hd
    have h0 := (mem_Icc.mp hn).1
    have h1 : 1 ≤ n/p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
    have h2 : n/p ≤ K := by
      by_contra hf
      have := Nat.mul_le_mul_left p (show K+1 ≤ n/p by omega)
      rw [he] at this
      exact (not_le.mpr bound) (this.trans (mem_Icc.mp hn).2)
    have hh := hm _ h1 h2
    refine ⟨h1,h2,hh,?_⟩
    calc
      _ = (p * (n/p)) * (D / (n/p)) := by rw [Nat.mul_div_cancel' hd]
      _ = _ := by rw [mul_assoc, Nat.mul_div_cancel' hh]
  refine ⟨p*D*R,hp,py, dvd_mul_of_dvd_left (dvd_mul_right _ _) _,?_,?_,?_⟩
  · intro n hn
    by_cases hd : p ∣ n
    · exact dvd_mul_of_dvd_left ⟨_,(row n hn hd).2.2.2.symm⟩ _
    · exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => i) (mem_filter.mpr ⟨hn,hd⟩ : n ∈ F)) _
  · intro n hn hd
    have hn0 : 0 < n := by have := (mem_Icc.mp hn).1; omega
    have nr : n ∣ R := dvd_prod_of_mem (fun i => i) (mem_filter.mpr ⟨hn,hd⟩ : n ∈ F)
    rw [Nat.mul_div_assoc _ nr]
    exact dvd_mul_of_dvd_left (dvd_mul_right p D) _
  · intro W hw hall hy hf
    have eqn (n : ℕ) (hn : n ∈ W) : p * D * R / n = D / (n/p) * R := by
      have hn0 : 0 < n := by have := (mem_Icc.mp (hw hn)).1; omega
      rw [← (row n (hw hn) (hall n hn)).2.2.2, mul_assoc, Nat.mul_div_cancel_left _ hn0]
    rw [sum_congr (rfl : W = W) eqn, ← sum_mul] at hf
    have hsum := (hp.dvd_mul.mp hf).resolve_right unit
    have upper : (∑ n ∈ W, D / (n/p)) ≤ ∑ j ∈ Icc 1 K, D / j := by
      have sub : W.image (fun n => n/p) ⊆ Icc 1 K := by
        intro i hi
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
        have a := row n (hw hn) (hall n hn)
        exact mem_Icc.mpr ⟨a.1,a.2.1⟩
      have inj : Set.InjOn (fun n => n/p) (W : Set ℕ) := by
        intro a ha b hb eq
        have := congrArg (fun t => p*t) eq
        change p*(a/p) = p*(b/p) at this
        rwa [Nat.mul_div_cancel' (hall a ha), Nat.mul_div_cancel' (hall b hb)] at this
      rw [← sum_image (f := fun j => D / j) inj]
      exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    have pos : 0 < ∑ n ∈ W, D / (n/p) := by
      apply sum_pos _ ⟨y,hy⟩
      intro n hn
      have h := row n (hw hn) (hall n hn)
      exact Nat.div_pos (Nat.le_of_dvd dp h.2.2.1) h.1
    exact not_le.mpr small ((Nat.le_of_dvd pos hsum).trans upper)
lemma locked {M y p : ℕ} {S : Finset ℕ} (sub : S ⊆ Icc 2 M)
    (good : ∀ q ∈ ((Icc 2 M).filter Nat.Prime), q ∣ ∑ n ∈ S, ((Icc 2 M).lcm id) / n)
    (hp : p.Prime) (py : p ∣ y) (small : (∑ j ∈ Icc 1 (M/p), (Icc 1 (M/p)).lcm id / j) < p) : y ∉ S := by
  intro hy
  have hyb := mem_Icc.mp (sub hy)
  have pb := (Nat.le_of_dvd (by omega : 0 < y) py).trans hyb.2
  have pin : p ∈ ((Icc 2 M).filter Nat.Prime) := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,pb⟩,hp⟩
  have bound : M < p*(M/p+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self _)
  let L := (Icc 1 (M/p)).lcm id
  have dl : ∀ j : ℕ, 1 ≤ j → j ≤ M/p → j ∣ L :=
    fun _ h g => dvd_lcm (f := id) (mem_Icc.mpr ⟨h,g⟩)
  have lp : 0 < L := by
    apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    intro j hj
    exact Nat.ne_of_gt (mem_Icc.mp hj).1
  obtain ⟨D,_,_,_,all,zero,fail⟩ := tight hp py dl lp bound small
  exact fail (S.filter (fun n => p ∣ n))
    (fun _ hn => sub (mem_filter.mp hn).1)
    (fun _ hn => (mem_filter.mp hn).2) (mem_filter.mpr ⟨hy,py⟩)
    (keep sub zero (scale sub all (good p pin)))


lemma integer_mass {A B : ℕ} (ha : 2 ≤ A) :
    1 ≤ (∑ n ∈ Icc A B, 1 / (n : ℝ)) ↔
    (Icc 2 B).lcm id ≤ (∑ n ∈ Icc A B, (Icc 2 B).lcm id / n) := by
  let D := (Icc 2 B).lcm id
  have dp : 0 < D := by
    apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    intro j hj
    exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hj).1)
  have hd : 0 < (D : ℝ) := by exact_mod_cast dp
  have he : (∑ n ∈ Icc A B, ((D / n : ℕ) : ℝ)) =
      (D : ℝ) * (∑ n ∈ Icc A B, 1 / (n : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn2 := lift ha hn
    have hn0 : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hn2).1
    have hnR : (n : ℝ) ≠ 0 := by positivity
    rw [mul_one_div, eq_div_iff hnR, ← Nat.cast_mul, Nat.div_mul_cancel (show n ∣ D from cdvd hn2)]
  rw [← mul_le_mul_iff_right₀ hd, mul_one, ← he]
  exact_mod_cast (Iff.rfl : D ≤ (∑ n ∈ Icc A B, D / n) ↔ D ≤ (∑ n ∈ Icc A B, D / n))

lemma inside {A B x : ℕ} (mass : 1 ≤ ∑ n ∈ Icc A B, 1 / (n : ℝ))
    (tail : (∑ n ∈ Ioc x B, 1 / (n : ℝ)) < 1) : A ≤ x := by
  by_contra no
  have sub : Icc A B ⊆ Ioc x B := fun n hn => mem_Ioc.mpr
    ⟨lt_of_lt_of_le (Nat.lt_of_not_ge no) (mem_Icc.mp hn).1,(mem_Icc.mp hn).2⟩
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1 / (n : ℝ))
    sub (by intros; exact div_nonneg zero_le_one (Nat.cast_nonneg _))
  exact (not_lt_of_ge (mass.trans hle)) tail

lemma log_window {M x : ℕ} (left : (M : ℝ) / Real.exp 1 + 1 < x)
    (right : x+1 ≤ M) : (∑ n ∈ Ioc x M, 1 / (n : ℝ)) < 1 := by
  have z := Real.exp_pos 1
  have xp : 0 < (x:ℝ) := by linarith [div_nonneg (Nat.cast_nonneg M) z.le]
  have hx : 0 < x := by exact_mod_cast xp
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  apply lt_of_le_of_lt (harm x M hx (by omega))
  rw [← Real.log_div mp.ne' xp.ne',Real.log_lt_iff_lt_exp (div_pos mp xp)]
  rw [div_lt_iff₀ xp,mul_comm]
  exact (div_lt_iff₀ z).mp (by linarith)

/-- No loss in the middle. A deleted row is automatic on the remaining
    sites, and integer clearing of the full interval preserves its cutoff. -/
lemma recover (original : OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2.H2) : H2 := by
  rintro A B ha ab low _ mass ⟨S,sub,hit,sites,rows⟩
  have big : 10^5004 ≤ 1053741 * 2^16970 / 1000000 := by decide +kernel
  have prior : 1077718 * 2^14961 < 1000000 * 10^5004 := by decide +kernel
  have lb := big.trans low.le
  apply original A B ha ab (prior.trans_le (Nat.mul_le_mul_left _ lb))
    (Or.inr lb) ((integer_mass ha).mpr mass)
  refine ⟨S,sub,hit,lcm_dvd (f := id) ?_⟩
  intro p hp
  by_cases active : p ≤ ∑ j ∈ Icc 1 (B/p), (Icc 1 (B/p)).lcm id / j
  · exact rows p hp active
  apply dvd_sum
  intro n hn
  exact off hp (lift ha (sub hn)) (fun h => active (sites n hn p (mem_filter.mp hp).2 h))

theorem main : H1 → H2 → H3 → OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2.H2 := by
  rintro first mid last A B ha ab old _ mass ⟨S,sub,hit,rad⟩
  have ss : S ⊆ Icc 2 B := fun _ hn => lift ha (sub hn)
  have good : ∀ p ∈ (Icc 2 B).filter Nat.Prime, p ∣ ∑ n ∈ S, (Icc 2 B).lcm id / n :=
    fun _ hp => dvd_trans (dvd_lcm (f := id) hp) rad
  rcases le_or_gt B (1053741 * 2^16970 / 1000000) with low|low
  · have large : 1000000 * 37 ≤ 1077718 * 2^14961 := by decide +kernel
    have hb : 38 ≤ B := by omega
    obtain ⟨x,xr,xt,bad⟩ := first B hb low
    have miss (y : ℕ) (hy : y=x ∨ y=x+1) : y ∉ S := by
      obtain ⟨p,D,pp,py,_,all,zero,fail⟩ := bad y hy
      intro hym
      obtain ⟨l,r⟩ := mem_Icc.mp (ss hym)
      have pb : p ≤ B := (Nat.le_of_dvd (by omega : 0 < y) py).trans r
      have pin : p ∈ (Icc 2 B).filter Nat.Prime := mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.two_le,pb⟩,pp⟩
      exact fail (S.filter (fun n => p ∣ n))
        (fun _ hn => ss (mem_filter.mp hn).1)
        (fun _ hn => (mem_filter.mp hn).2) (mem_filter.mpr ⟨hym,py⟩)
        (keep ss zero (scale ss all (good p pin)))
    exact (hit x (inside mass xt) xr).elim (miss x (Or.inl rfl)) (miss (x+1) (Or.inr rfl))
  rcases lt_or_ge B ((2 : ℕ) ^ (2 ^ (262144 * (145 * 2^95000000000)^8 - 2)) * 2 ^ ((145 * 2^95000000000)^10)) with small|high
  · apply mid A B ha ab low small ((integer_mass ha).mp mass)
    refine ⟨S,sub,hit,?_,fun p hp _ => good p hp⟩
    intro y hy p pp py
    exact le_of_not_gt fun bad => locked ss good pp py bad hy
  obtain ⟨x,p,q,left,right,hp,hq,px,qx,sp,sq⟩ := last B high
  exact (hit x (inside mass (log_window left right)) right).elim
    (locked ss good hp px sp) (locked ss good hq qx sq)

end OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1
