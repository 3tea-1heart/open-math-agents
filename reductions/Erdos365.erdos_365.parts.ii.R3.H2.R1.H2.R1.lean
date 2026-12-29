import OMAReductions.R_Erdos365_erdos_365_parts_ii_R3_H2_R1
import Mathlib

/-!
# Shared primes in Pell blocks

For @bennybuoy's block, choose one solution u²−1 = d³v² per d.
A large gcd between dv and a fixed pool Q saves a factor in the
radical outside Q. Use a maximal separated family to cover the block.

H1 is motivated by OpenAI's Vojta and strong Bombieri–Lang, Theorem A
on twelve projective lines marked at −1, 1 and infinity. Each prime of
Q costs once across the product. If every u exceeds B^(1/4) times the
outside radical, the saving exceeds 3 log B against log B for the pool.
The polynomial accounts for the exceptional locus. H1 remains a hypothesis.
Grid interpolation adapts @GearoidDC's earlier #285667.
H2 only counts families whose distinct selected dv have small mutual gcd.
-/

namespace OMA.R_Erdos365_erdos_365_parts_ii_R3_H2_R1_H2_R1
open Filter Finset

def H1 : Prop :=
  ∃ N : ℕ, ∃ P : MvPolynomial (Fin 12) ℚ, P ≠ 0 ∧
    ∀ B Q : ℕ, N ≤ B → 0 < Q → Q ≤ B →
    ∀ u r : Fin 12 → ℕ,
    (∀ i, 1 < u i ∧ u i ≤ B ∧ 0 < r i ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ Q → p ∣ u i ^ 2 - 1 → p ∣ r i) →
    MvPolynomial.eval (fun i => (u i : ℚ)) P ≠ 0 →
    ∃ i, u i ^ 4 ≤ B * r i ^ 4

def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ x : ℕ in atTop, ∀ j : ℕ,
    ∀ S : Finset ℕ, ∀ w : ℕ → ℕ,
    (∀ d ∈ S, d ∈ Ico (2^j) (2^(j+1)) ∧ Squarefree d ∧
      ∃ u v : ℕ, u ≤ 2*x+1 ∧ 0 < v ∧ u^2 = 1 + d^3*v^2 ∧ w d = d*v) →
    (∀ d ∈ S, ∀ e ∈ S, d ≠ e → Nat.gcd (w d) (w e) ^ 4 ≤ 2*x+1) →
    (S.card : ℝ) ≤ C * Real.log x ^ k

lemma unique_core {d e v z : ℕ} (hd : Squarefree d) (he : Squarefree e)
    (hv : 0 < v) (hz : 0 < z) (eq : d^3*v^2 = e^3*z^2) : d = e := by
  apply Nat.eq_of_factorization_eq hd.ne_zero he.ne_zero
  intro p
  have h := congrArg (fun n : ℕ => n.factorization p) eq
  have hd0 := hd.ne_zero
  have he0 := he.ne_zero
  simp only [Nat.factorization_mul (pow_ne_zero 3 hd0) (pow_ne_zero 2 hv.ne'),
    Nat.factorization_mul (pow_ne_zero 3 he0) (pow_ne_zero 2 hz.ne'),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h
  have := hd.natFactorization_le_one p
  have := he.natFactorization_le_one p
  omega

lemma saving {d v u B Q : ℕ} (hd : 0 < d) (hv : 0 < v)
    (eq : u^2 = 1 + d^3*v^2) (large : B < Nat.gcd (d*v) Q ^ 4) :
    ∃ r : ℕ, 0 < r ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ Q → p ∣ u^2 - 1 → p ∣ r) ∧
      B*r^4 < u^4 := by
  have h : d*v < u := by
    have h' : (d*v)^2 < u^2 := by
      rw [mul_pow, eq]
      have := Nat.mul_le_mul_right (v^2) (Nat.pow_le_pow_right hd (by decide : 2 ≤ 3))
      omega
    exact lt_of_not_ge (fun h => (not_le_of_gt h') (Nat.pow_le_pow_left h 2))
  obtain ⟨r,hr⟩ := Nat.gcd_dvd_left (d*v) Q
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero] at hr; nlinarith)
  refine ⟨r,hr0,?_,?_⟩
  · intro p hp hQ hp'
    rw [eq, Nat.add_sub_cancel_left] at hp'
    have hpd : p ∣ d*v := by
      rcases hp.dvd_mul.mp hp' with h1|h1
      · exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow h1) _
      · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h1) _
    rw [hr] at hpd
    exact (hp.dvd_mul.mp hpd).resolve_left (fun h1 => hQ (h1.trans (Nat.gcd_dvd_right _ _)))
  calc
    _ < Nat.gcd (d*v) Q ^ 4 * r^4 := Nat.mul_lt_mul_of_pos_right large (by positivity)
    _ = (d*v)^4 := by rw [← mul_pow, ← hr]
    _ ≤ _ := Nat.pow_le_pow_left h.le _

lemma cluster (h : H1) :
    ∃ N C : ℕ, ∀ B Q : ℕ, N ≤ B → 0 < Q → Q ≤ B → ∀ S : Finset ℕ,
    (∀ d ∈ S, Squarefree d ∧ ∃ u v : ℕ, u ≤ B ∧ 0 < v ∧
      u^2 = 1 + d^3*v^2 ∧ B < Nat.gcd (d*v) Q ^ 4) → S.card ≤ C := by
  classical
  obtain ⟨N,P,hP,bound⟩ := h
  refine ⟨N,P.totalDegree,fun B Q hB hQ hQB S hs => ?_⟩
  choose! u v hu hv eq large using fun d hd => (hs d hd).2
  have inj : Set.InjOn (fun d => (u d : ℚ)) (S : Set ℕ) := by
    intro d hd e he heq
    have hde : u d = u e := Nat.cast_injective (R := ℚ) heq
    apply unique_core (hs d hd).1 (hs e he).1 (hv d hd) (hv e he)
    have h1 := eq d hd
    rw [hde,eq e he] at h1
    omega
  by_contra! hsize
  apply hP
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P
    (fun _ => S.image (fun d => (u d : ℚ)))
  · intro i
    rw [card_image_of_injOn inj]
    exact lt_of_le_of_lt (P.degreeOf_le_totalDegree i) hsize
  intro t ht
  choose d hd et using fun i => mem_image.mp (ht i)
  have he : (fun i => (u (d i) : ℚ)) = t := funext et
  have pos (i) := Nat.pos_of_ne_zero (hs _ (hd i)).1.ne_zero
  choose r hr cover bad using fun i =>
    saving (pos i) (hv _ (hd i)) (eq _ (hd i)) (large _ (hd i))
  by_contra hne
  have big (i) : 1 < u (d i) := by
    have hh := eq _ (hd i)
    have h0 := pos i
    have h1 := hv _ (hd i)
    have h2 : 0 < d i ^ 3 * v (d i) ^ 2 := by positivity
    by_contra! small
    have := Nat.pow_le_pow_left small 2
    rw [hh,one_pow] at this
    omega
  obtain ⟨i,hi⟩ := bound B Q hB hQ hQB (fun i => u (d i)) r
    (fun i => ⟨big i,hu _ (hd i),hr i,cover i⟩) (by rwa [he])
  exact (bad i).not_ge hi

lemma pack (S : Finset ℕ) (w : ℕ → ℕ) (B C : ℕ)
    (bound : ∀ e ∈ S, (S.filter fun d => B < Nat.gcd (w d) (w e) ^ 4).card ≤ C) :
    ∃ T ⊆ S, (∀ d ∈ T, ∀ e ∈ T, d ≠ e → Nat.gcd (w d) (w e) ^ 4 ≤ B) ∧
      S.card ≤ T.card * (C+1) := by
  classical
  let good := fun T : Finset ℕ =>
    ∀ d ∈ T, ∀ e ∈ T, d ≠ e → Nat.gcd (w d) (w e) ^ 4 ≤ B
  let F := S.powerset.filter good
  have ne : F.Nonempty := ⟨∅,by simp [F,good]⟩
  obtain ⟨T,ht,maximal⟩ := F.exists_max_image Finset.card ne
  obtain ⟨hts,ok⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp hts
  refine ⟨T,sub,ok,?_⟩
  let U := fun e => insert e (S.filter fun d => B < Nat.gcd (w d) (w e) ^ 4)
  have cover : S ⊆ T.biUnion U := by
    intro d hd
    by_cases h : d ∈ T
    · exact mem_biUnion.mpr ⟨d,h,mem_insert_self _ _⟩
    by_contra miss
    have low (e) (he : e ∈ T) : Nat.gcd (w d) (w e) ^ 4 ≤ B := by
      by_contra! high
      exact miss (mem_biUnion.mpr ⟨e,he,mem_insert_of_mem (mem_filter.mpr ⟨hd,high⟩)⟩)
    have plus : insert d T ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hd sub),?_⟩
      intro i hi j hj hij
      rcases mem_insert.mp hi with rfl|hiT
      · exact low j ((mem_insert.mp hj).resolve_left (Ne.symm hij))
      rcases mem_insert.mp hj with rfl|hj
      · rw [Nat.gcd_comm]
        exact low i hiT
      exact ok i hiT j hj hij
    have hh := maximal _ plus
    rw [card_insert_of_notMem h] at hh
    omega
  calc
    _ ≤ ∑ e ∈ T, (U e).card := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _e ∈ T, (C+1) := sum_le_sum fun e he =>
      (card_insert_le _ _).trans (Nat.add_le_add_right (bound e (sub he)) 1)
    _ = _ := by simp

theorem main : H1 → H2 → OMA.R_Erdos365_erdos_365_parts_ii_R3_H2_R1.H2 := by
  classical
  rintro h1 ⟨C,hC,k,hk⟩
  obtain ⟨N,L,clusters⟩ := cluster h1
  refine ⟨C * (L+1 : ℝ),by positivity,k,?_⟩
  filter_upwards [hk,eventually_ge_atTop N] with x hx hN
  intro j
  let B := 2*x+1
  let S := (Ico (2^j) (2^(j+1))).filter (fun d : ℕ =>
      Squarefree d ∧ ∃ u v : ℕ, u ≤ B ∧ 0 < v ∧ u^2 = 1 + d^3*v^2)
  change (S.card : ℝ) ≤ _
  have sf (d) (hd : d ∈ S) := (mem_filter.mp hd).2.1
  choose! u v hu hv eq using fun d (hd : d ∈ S) => (mem_filter.mp hd).2.2
  let w := fun d => d*v d
  have bound (e) (he : e ∈ S) :
      (S.filter fun d => B < Nat.gcd (w d) (w e) ^ 4).card ≤ L := by
    have he0 := Nat.pos_of_ne_zero (sf e he).ne_zero
    have cap : w e ≤ B := by
      suffices w e ≤ u e from this.trans (hu e he)
      by_contra! small
      have hh := Nat.pow_le_pow_left small.le 2
      unfold w at hh
      rw [mul_pow, eq e he] at hh
      have := Nat.mul_le_mul_right (v e ^ 2) (Nat.pow_le_pow_right he0 (by decide : 2 ≤ 3))
      omega
    apply clusters B (w e) (by unfold B; omega) (Nat.mul_pos he0 (hv e he)) cap
    intro d hd
    obtain ⟨hd',large⟩ := mem_filter.mp hd
    exact ⟨sf d hd',u d,v d,hu d hd',hv d hd',eq d hd',large⟩
  obtain ⟨T,sub,sep,size⟩ := pack S w B L bound
  have ht := hx j T w (fun d hd =>
    ⟨(mem_filter.mp (sub hd)).1,sf d (sub hd),u d,v d,
      hu d (sub hd),hv d (sub hd),eq d (sub hd),rfl⟩) sep
  calc
    (S.card : ℝ) ≤ T.card * (L+1 : ℝ) := by exact_mod_cast size
    _ ≤ (C * Real.log x ^ k) * (L+1 : ℝ) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring

end OMA.R_Erdos365_erdos_365_parts_ii_R3_H2_R1_H2_R1


