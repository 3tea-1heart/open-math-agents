import OMAStatements.S_mo_184712
import Mathlib.Combinatorics.Colex
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.LinearCombination
-- Credit: @Oceanswave
-- The Gram matrix is a rank-one perturbation of a positive diagonal matrix.
-- For a prime p in the upper half of the relevant binary range, the bits of
-- p−1 select the unique subset whose regression denominator is divisible by p.
-- That prime survives both the sum over equal-size subsets and division by
-- their number. A polynomial bound on all output lengths would put only
-- polynomially many primes in each dyadic interval, contrary to divergence
-- of the series of reciprocal primes.
open OMA.S_mo_184712 Finset Filter
namespace SubsetRegression

private theorem diagonal (i : ℕ) : (diagEntry i false)^2+(diagEntry i true)^2 = 1/(2:ℚ)^i := by
  rcases Nat.even_or_odd i with ⟨k,rfl⟩|⟨k,rfl⟩
  · have mod : (k+k)%2=0 := by omega
    have div : (k+k+1)/2=k := by omega
    simp [diagEntry,mod,div,pow_add]
    ring
  · have mod : (2*k+1)%2=1 := by omega
    have div : (2*k+1+1)/2=k+1 := by omega
    simp only [diagEntry,mod,div,or_true,if_true]
    rw [show 2*k+1=k+k+1 by omega]
    simp [pow_add]
    ring

private theorem gram_value {m} (i j : Fin m) :
    gram i j = 1 + if i=j then 1/(2:ℚ)^i.val else 0 := by
  classical
  unfold gram
  rw [Fintype.sum_option]
  simp only [design,one_mul,Fintype.sum_prod_type,Fintype.sum_bool]
  by_cases h : i=j
  · subst j
    simp only [if_true,ite_mul,zero_mul,mul_ite,mul_zero]
    conv_rhs => rw [←diagonal]
    simp [← sq,sum_add_distrib,add_comm,← ite_and]
  · simp [h]
    apply sum_eq_zero
    intro a _
    by_cases hi : a=i <;> by_cases hj : a=j <;> simp_all

private theorem rhs_value {m} (i : Fin m) : rhs i=1 := by
  unfold rhs
  rw [Fintype.sum_option]
  simp [design,response]


private theorem equations {m} (S : Finset (Fin m)) (b : Fin m → ℚ) :
    NormalEq S b ↔ b = candidate S := by
  classical
  have pos : 0 < 1+mass S := by unfold mass; positivity
  let total := ∑ j ∈ S, b j
  have row (i : Fin m) (hi : i∈S) :
      (∑ j ∈ S, gram i j*b j) = total + b i/(2:ℚ)^i.val := by
    simp only [gram_value,add_mul,one_mul,sum_add_distrib,total]
    congr 1
    simp [hi,div_eq_mul_inv,mul_comm]
  constructor
  · rintro ⟨off,on⟩
    have entry (i : Fin m) (hi : i∈S) : b i=(1-total)*(2:ℚ)^i.val := by
      have e := on i hi
      rw [row i hi,rhs_value] at e
      apply (div_eq_iff (by positivity : (2:ℚ)^i.val ≠ 0)).mp
      linarith
    have sum : total=(1-total)*mass S := by
      unfold mass
      rw [mul_sum]
      exact sum_congr rfl entry
    have rem : (1-total)*(1+mass S)=1 := by nlinarith only [sum]
    funext i
    by_cases hi : i∈S
    · rw [candidate,if_pos hi,entry i hi]
      apply (eq_div_iff pos.ne').mpr
      linear_combination (2:ℚ)^i.val*rem
    · simp [candidate,hi,off i hi]
  · rintro rfl
    refine ⟨fun i hi => by simp [candidate,hi],fun i hi => ?_⟩
    rw [row i hi,rhs_value]
    have sum : (∑ j ∈ S, candidate S j)=mass S/(1+mass S) := by
      unfold mass
      rw [sum_div]
      apply sum_congr rfl
      intro j hj
      simp [candidate,hj,mass]
    change (∑ j ∈ S, candidate S j) + candidate S i / (2:ℚ)^i.val = 1
    rw [sum,candidate,if_pos hi]
    field_simp
    ring
def mask {n} (S : Finset (Fin n)) : ℕ := ∑ i ∈ S, 2^i.val
-- A bound on the set bits bounds the entire binary expansion.
private lemma small {n b} (S : Finset (Fin n)) (h : ∀ i ∈ S, i.val < b) :
    mask S < 2^b := by
  have t : ∀ i ∈ S.map Fin.valEmbedding, i < b := by simpa using h
  simpa [mask] using Nat.geomSum_lt (by decide : 2 ≤ 2) t
theorem mask_lt {n} (S : Finset (Fin n)) : mask S < 2^n := small S fun i _ => i.isLt
theorem mask_inj {n} : Function.Injective (mask (n:=n)) := by
  intro S T eq
  let E : Fin n ↪ ℕ := Fin.valEmbedding
  have e : (S.map E)=(T.map E) := by
    apply geomSum_injective (show 2 ≤ 2 by decide)
    simpa [sum_map,E,mask] using eq
  exact map_injective _ e
theorem exists_mask (m q : ℕ) (hq : q < 2^m) : ∃ S : Finset (Fin m), mask S=q := by
  let f (S : Finset (Fin m)) : Fin (2^m) := ⟨mask S,mask_lt S⟩
  have inj : Function.Injective f := fun _ _ e => mask_inj (congrArg Fin.val e)
  have hsur := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp⟩).2
  obtain ⟨S,hS⟩ := hsur ⟨q,hq⟩
  exact ⟨S,congrArg Fin.val hS⟩
theorem last_mem {m} (S : Finset (Fin (m+1))) (h : 2^m ≤ mask S) : Fin.last m ∈ S := by
  by_contra missing
  refine h.not_gt (small S fun i hi => ?_)
  exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) fun e => missing ((show i = Fin.last m from Fin.ext e) ▸ hi)
private theorem clean_sum {α : Type} (q : ℕ) (hq : q.Prime) (s : Finset α) (f : α → ℚ)
    (h : ∀ a ∈ s, ¬ q ∣ (f a).den) : ¬ q ∣ (∑ a ∈ s, f a).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hq.not_dvd_one
  | @insert a s ha ih =>
    rw [sum_insert ha]
    intro bad
    rcases hq.dvd_mul.mp (bad.trans (Rat.add_den_dvd _ _)) with l|r
    · exact h a (mem_insert_self ..) l
    · exact ih (fun b hb => h b (mem_insert_of_mem hb)) r

private theorem mass_mask {n} (S : Finset (Fin n)) : mass S = (mask S:ℚ) := by simp [mass,mask]
private theorem candidate_den_dvd {n} (S : Finset (Fin n)) (i : Fin n) :
    (candidate S i).den ∣ 1+mask S := by
  by_cases hi : i∈S
  · rw [candidate,if_pos hi,mass_mask]
    have e := Rat.den_dvd (((2:ℕ)^i.val:ℕ):ℤ) ((1+mask S:ℕ):ℤ)
    rw [Rat.divInt_eq_div] at e
    apply Int.natCast_dvd_natCast.mp
    push_cast at e ⊢
    exact e
  · simp [candidate,hi]

-- A large prime can occur in exactly one denominator in its cardinality class.
theorem prime_survives (m p : ℕ) (hp : p.Prime) (lower : 2^m < p) (high : p < 2^(m+1)) (two : 2<p) :
    ∃ k, 1 ≤ k ∧ k ≤ m+1 ∧ p ∣ (coordinateAverage k (Fin.last m)).den := by
  classical
  obtain ⟨S,hs⟩ := exists_mask (m+1) (p-1) (by omega)
  have last : Fin.last m ∈ S := last_mem _ (by omega)
  let k := S.card
  let A := allOfSize (m+1) k
  let f := fun T : Finset (Fin (m+1)) => candidate T (Fin.last m)
  have hS : S ∈ A := by simp [A,allOfSize,k]
  have unique {T : Finset (Fin (m+1))} (ht : T≠S) : ¬ p ∣ (f T).den := by
    intro bad
    have dvd := bad.trans (candidate_den_dvd T (Fin.last m))
    have lt := mask_lt T
    rw [pow_succ] at lt
    have le := Nat.le_of_dvd (by omega) dvd
    apply ht
    apply mask_inj
    by_contra ne
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub dvd (dvd_refl p))
    omega
  have own : (f S).den=p := by
    have den : ((1:ℚ)+mass S)=p := by rw [mass_mask,hs,Nat.cast_sub (by omega : 1≤p)];push_cast;ring
    have cp : Nat.Coprime (2^m) p := by
      apply Nat.Coprime.pow_left
      exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) two)).symm
    have rat := Rat.den_div_eq_of_coprime (a:=((2^m:ℕ):ℤ)) (b:=(p:ℤ)) (by exact_mod_cast hp.pos)
      (by simpa using cp)
    dsimp [f]
    rw [candidate,if_pos last,den,Fin.val_last]
    apply Int.natCast_inj.mp
    push_cast at rat ⊢
    exact rat
  have dirty : p ∣ (∑ T ∈ A, f T).den := by
    by_contra clean
    have others := clean_sum p hp (A.erase S) f fun a ha => unique (mem_erase.mp ha).1
    have eqn := eq_sub_of_add_eq (add_sum_erase A f hS)
    have dvd : p ∣ (f S).den := by rw [own]
    rw [eqn] at dvd
    exact (hp.dvd_mul.mp (dvd.trans (Rat.sub_den_dvd _ _))).elim clean others
  have nonzero : (A.card:ℚ)≠0 := by exact_mod_cast (card_pos.mpr ⟨S,hS⟩).ne'
  have eqn : (∑ T ∈ A, f T) = coordinateAverage k (Fin.last m) * A.card := by
    change _ = ((∑ T ∈ A,f T) / (A.card:ℚ))*A.card
    field_simp
  rw [eqn] at dirty
  have dvd := dirty.trans (Rat.mul_den_dvd _ _)
  refine ⟨k,show 0<S.card from card_pos.mpr ⟨_,last⟩,?_,?_⟩
  · simpa [k] using card_le_univ S
  · simpa using dvd
def block (m : ℕ) : Finset ℕ := (range (2^(m+1))).filter (fun q => 2^m ≤ q ∧ Nat.Prime q)

private noncomputable def weight (a : Σ m, ↥(block m)) : ℝ := 1/(a.2.val:ℝ)

private theorem local_bound (m C d : ℕ) (hm1 : 1 ≤ m) (bound : (block m).card ≤ C*(m+2)^d) :
    ‖∑' a : ↥(block m), weight ⟨m,a⟩‖ ≤ (C*3^d:ℝ) * ((m:ℝ)^d*(1/2:ℝ)^m) := by
  have small (a : ↥(block m)) : 1/(a.val:ℝ) ≤ (1/2:ℝ)^m := by
    have ha := (mem_filter.mp a.property).2.1
    rw [one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast ha
  rw [tsum_fintype,Real.norm_of_nonneg (sum_nonneg fun _ _ => by dsimp [weight];positivity)]
  calc
    _ ≤ ∑ _ : ↥(block m), (1/2:ℝ)^m := sum_le_sum fun a _ => small a
    _ = ((block m).card:ℝ)*(1/2:ℝ)^m := by simp
    _ ≤ ((C:ℝ)*(m+2)^d)*(1/2:ℝ)^m := by gcongr;exact_mod_cast bound
    _ ≤ ((C:ℝ)*((3:ℝ)*m)^d)*(1/2:ℝ)^m := by gcongr; exact_mod_cast (show m+2 ≤ 3*m by omega)
    _ = _ := by rw [mul_pow];ring

private theorem summable_weights (C d N : ℕ) (h : ∀ m ≥ N, (block m).card ≤ C*(m+2)^d) :
    Summable weight := by
  apply (summable_sigma_of_nonneg (f:=weight) (fun a => by dsimp [weight]; positivity)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  have geo := (summable_pow_mul_geometric_of_norm_lt_one d (r:=(1/2:ℝ)) (by norm_num)).mul_left (C*3^d:ℝ)
  apply Summable.of_norm_bounded_eventually geo
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (max N 1)] with m hm
  exact local_bound m C d (by omega) (h m (by omega))

private def primeIndex (p : Nat.Primes) : Σ m, ↥(block m) :=
    ⟨Nat.log 2 p.val,p.val,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_pow_succ_log_self (by norm_num) _),
      Nat.pow_log_le_self _ p.property.ne_zero,p.property⟩⟩
private theorem primeIndex_inj : Function.Injective primeIndex := by
  intro p q e
  exact Subtype.ext (congrArg (fun a : Σ m, ↥(block m) => a.2.val) e)
theorem dense_blocks (C d N : ℕ) : ∃ m ≥ N, C*(m+2)^d < (block m).card := by
  by_contra! h
  have hs := (summable_weights C d N h).comp_injective primeIndex_inj
  apply Nat.Primes.not_summable_one_div
  exact hs
private theorem prime_factor_count (a : ℕ) (ha : a≠0) : a.primeFactors.card ≤ a.log2 := by
  rw [Nat.log2_eq_log_two,Nat.le_log_iff_pow_le (by norm_num) ha]
  calc
    _ = ∏ _ ∈ a.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ a.primeFactors,p := prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) a.prod_primeFactors_dvd

theorem output_growth (C d N : ℕ) : ∃ m ≥ N, ∃ k, 1 ≤ k ∧ k ≤ m+1 ∧
    C*(m+2)^d < Nat.log2 (coordinateAverage k (Fin.last m)).den+1 := by
  classical
  obtain ⟨m,hm,many⟩ := dense_blocks C (d+1) (max N 2)
  let den := fun k => (coordinateAverage k (Fin.last m)).den
  have hm2 : 2 ≤ m := by omega
  have big : 2 < 2^m := lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) hm2)
  have cover : block m ⊆ (Icc 1 (m+1)).biUnion (fun k => (den k).primeFactors) := by
    intro p hp
    obtain ⟨high,low,prime⟩ := mem_filter.mp hp
    have strict : 2^m < p := by
      refine lt_of_le_of_ne low ?_
      rintro rfl
      have d2 : 2 ∣ 2^m := dvd_pow_self 2 (by omega)
      exact (prime.eq_one_or_self_of_dvd 2 d2).elim (by omega) (by omega)
    obtain ⟨k,k1,k2,dvd⟩ := prime_survives m p prime strict (mem_range.mp high) (by omega)
    exact mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨k1,k2⟩,Nat.mem_primeFactors.mpr ⟨prime,dvd,Rat.den_ne_zero _⟩⟩
  refine ⟨m,by omega,?_⟩
  by_contra! small
  have count : (block m).card ≤ (m+1)*(C*(m+2)^d) := by
    calc
      _ ≤ _ := card_le_card cover
      _ ≤ ∑ k ∈ Icc 1 (m+1), (den k).primeFactors.card := card_biUnion_le
      _ ≤ ∑ _k ∈ Icc 1 (m+1), C*(m+2)^d := by
        apply sum_le_sum
        intro k hk
        obtain ⟨lo,hi⟩ := mem_Icc.mp hk
        have bd := small k lo hi
        have pc := prime_factor_count (den k) (Rat.den_ne_zero _)
        change (den k).log2+1 ≤ _ at bd
        omega
      _ = _ := by simp
  apply many.not_ge
  rw [pow_succ,← mul_assoc,mul_comm]
  exact count.trans (Nat.mul_le_mul_right _ (by omega))
end SubsetRegression
theorem OMA.solution : type_of% @OMA.S_mo_184712.main :=
  ⟨fun _ => SubsetRegression.equations,SubsetRegression.output_growth⟩
