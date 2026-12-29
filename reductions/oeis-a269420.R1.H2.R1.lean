import OMAReductions.R_oeis_a269420_R1
import Mathlib

-- Reduction oeis-a269420.R1.H2.R1 of step oeis-a269420.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a269420_R1_H2_R1

/-!
A marked short-interval estimate and a lower bound for record counts.

At scale j, let K count the class primes in (x, x+j²] and U count
those in (x+j², x+(j+1)²]. H1 asks for subquadratic growth of
the sum of U/(j+2)^K over all starts in the indicated sectors
and all scales below m. It involves no selection of records.
H2 asks only for n records up to b^n, with no restriction on
the size of any gap. Both estimates remain open.

For a failed record ending at q, set j = floor(2 log q) - 1.
The gap is at least (j+1)². Every integer from q-(j+1)²
through q-j²-1 gives K = 0 and U ≥ 1. Its first subsequent
class prime is q, so these 2j+1 witnesses are disjoint between
records at this scale. Dividing by 2j+1 and summing by parts
turns the quadratic estimate into a sublinear count in the
number of scales. H2 bounds that number linearly in the index.

The factorial construction of long gaps follows the suggestion
of @josephabickel in the parent reduction.
-/

open OMA.S_oeis_a269420 Filter Finset Topology

def H1 : Prop := by
  classical
  let sector (j : ℕ) : Finset ℕ :=
    Icc (⌊Real.exp (((j:ℝ)+1)/2)⌋₊ - (j+1)^2) ⌊Real.exp (((j:ℝ)+2)/2)⌋₊
  let hits (x y : ℕ) : ℕ := by
    classical
    exact ((Ioc x y).filter InClass).card
  let weight (j x : ℕ) : ℝ :=
    (hits (x+j^2) (x+(j+1)^2) : ℝ) / ((j:ℝ)+2) ^ hits x (x+j^2)
  exact ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ m : ℕ,
    (∑ j ∈ range m, ∑ x ∈ sector j, weight j x) ≤ C + ε * (m:ℝ)^2

def H2 : Prop := by
  classical
  exact ∃ b : ℕ, 1 ≤ b ∧ ∀ n : ℕ, n ≤ Nat.count RecordEnding (b^n+1)

lemma classInf : {p | InClass p}.Infinite := by
  have hv : IsUnit (3 : ZMod 8) := by decide
  apply (Nat.infinite_setOfPred_prime_and_eq_mod hv).mono
  rintro p ⟨hp,he⟩
  have h := congrArg ZMod.val he
  rw [ZMod.val_natCast] at h
  exact ⟨hp,h⟩

lemma composite_run {N i : ℕ} (hi : 2 ≤ i) (hi' : i ≤ N+2) :
    ¬ InClass ((N+8).factorial + i) := by
  intro h
  have hiF : i ∣ (N+8).factorial := Nat.dvd_factorial (by omega) (by omega)
  have hdiv : i ∣ (N+8).factorial + i := dvd_add hiF (dvd_refl _)
  have hpos := Nat.factorial_pos (N+8)
  rcases (Nat.dvd_prime h.1).mp hdiv with a|a <;> omega

lemma arbitrarily_large (N : ℕ) :
    ∃ q p, Adjacent p q ∧ N < q-p := by
  classical
  let M := (N+8).factorial
  have hm : N+8 ≤ M := Nat.self_le_factorial _
  let p := Nat.findGreatest InClass (M+1)
  have hp : InClass p :=
    Nat.findGreatest_spec (show 3 ≤ M+1 by omega) (show InClass 3 from ⟨by decide,rfl⟩)
  have hp' : p ≤ M+1 := Nat.findGreatest_le _
  have hqex : ∃ q, InClass q ∧ M+1 < q := classInf.exists_gt _
  let q := Nat.find hqex
  obtain ⟨hq,hq'⟩ : InClass q ∧ M+1 < q := Nat.find_spec hqex
  refine ⟨q,p,⟨hp,hq,by omega,?_⟩,?_⟩
  · intro r hpr hrq hr
    by_cases hra : r ≤ M+1
    · exact (not_le_of_gt hpr) (Nat.le_findGreatest hra hr)
    · exact (Nat.find_min hqex hrq) ⟨hr,by omega⟩
  · by_contra! h
    apply composite_run (N:=N) (i:=q-M) (by omega) (by omega)
    rwa [Nat.add_sub_of_le (show (N+8).factorial ≤ q from by change M ≤ q; omega)]

lemma first_cross (N : ℕ) :
    ∃ q p, Adjacent p q ∧ N < q-p ∧
    ∀ u v, v < q → Adjacent u v → v-u ≤ N := by
  classical
  have h := arbitrarily_large N
  obtain ⟨p,hp,hN⟩ := Nat.find_spec h
  refine ⟨_,p,hp,hN,?_⟩
  exact fun u v hv huv => le_of_not_gt (fun hh => Nat.find_min h hv ⟨u,huv,hh⟩)

lemma recInf : (Set.ofPred RecordEnding).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨q,p,hpq,hh,he⟩ := first_cross N
  exact ⟨q,⟨p,hpq,fun u v hv huv => lt_of_le_of_lt (he u v hv huv) hh⟩, by omega⟩

lemma isRec (n : ℕ) : RecordEnding (endpoint n) := Nat.nth_mem_of_infinite recInf n

lemma increasing : StrictMono endpoint := Nat.nth_strictMono recInf

lemma start_unique {p p' q : ℕ} (h : Adjacent p q) (h' : Adjacent p' q) : p = p' := by
  rcases lt_trichotomy p p' with h₁|h₁|h₁
  · exact (h.2.2.2 p' h₁ h'.2.2.1 h'.1).elim
  · exact h₁
  · exact (h'.2.2.2 p h₁ h.2.2.1 h.1).elim

lemma endpos (i : ℕ) : 2 ≤ endpoint i :=
  (isRec i).choose_spec.1.2.1.1.two_le

lemma first_unique {x i k : ℕ}
    (hi : x < endpoint i) (hk : x < endpoint k)
    (hi' : ∀ r, x < r → r < endpoint i → ¬ InClass r)
    (hk' : ∀ r, x < r → r < endpoint k → ¬ InClass r) : i = k := by
  rcases lt_trichotomy i k with h|h|h
  · exact (hk' _ hi (increasing h) (isRec i).choose_spec.1.2.1).elim
  · exact h
  · exact (hi' _ hk (increasing h) (isRec k).choose_spec.1.2.1).elim

lemma expo_of_count [DecidablePred RecordEnding] (b : ℕ) (h : ∀ n : ℕ, n ≤ Nat.count RecordEnding (b^n+1)) :
    ∀ n : ℕ, endpoint n ≤ b^(n+1) := by
  intro n
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (h (n+1)))

lemma weighted_bound (w : ℕ → ℝ) (C ε : ℝ)
    (h : ∀ n : ℕ, (∑ j ∈ range n, w j) ≤ C + ε * (n:ℝ)^2) (m : ℕ) :
    (∑ j ∈ range m, w j / (2*j+1:ℝ)) ≤ C + ε * m := by
  let D (n : ℕ) := C + ε * (n:ℝ)^2 - ∑ j ∈ range n, w j
  have hD (n : ℕ) : 0 ≤ D n := sub_nonneg.mpr (h n)
  have hrec (n : ℕ) : D (n+1) = D n + ε * (2*n+1) - w n := by
    simp only [D, sum_range_succ, Nat.cast_add, Nat.cast_one]
    ring
  have pot (n : ℕ) :
      (∑ j ∈ range n, w j / (2*j+1:ℝ)) + D n / (2*n+1:ℝ) ≤ C + ε * n := by
    induction n with
    | zero => simp [D]
    | succ n ih =>
      have h1 : (0:ℝ) < 2*n+1 := by positivity
      have h2 : (2*n+1:ℝ) ≤ 2*((n+1:ℕ):ℝ)+1 := by push_cast; linarith
      rw [sum_range_succ]
      refine (add_le_add_right (div_le_div_of_nonneg_left (hD (n+1)) h1 h2) _).trans ?_
      have he : w n / (2*n+1:ℝ) + D (n+1) / (2*n+1:ℝ) = D n / (2*n+1:ℝ) + ε := by
        rw [hrec]
        field_simp
        ring
      rw [add_assoc,he,← add_assoc,Nat.cast_succ,mul_add,mul_one,← add_assoc]
      exact add_le_add_left ih _
  exact (le_add_of_nonneg_right (div_nonneg (hD m) (by positivity))).trans (pot m)

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_oeis_a269420_R1.H2 := by
  classical
  intro hw he
  let misses (N : ℕ) : Finset ℕ := by
    classical
    exact (range N).filter fun k => ¬ BoundedGap (endpoint k)

  have count_eq (N : ℕ) : goodCount N + (misses N).card = N := by
    classical
    unfold goodCount misses
    exact (Finset.card_filter_add_card_filter_not _).trans (card_range N)

  have good_limit (h : Tendsto (fun N : ℕ => ((misses N).card : ℝ) / N) atTop (𝓝 0)) :
      Tendsto (fun N : ℕ => (goodCount N : ℝ) / N) atTop (𝓝 1) := by
    have h' := h.const_sub 1
    rw [sub_zero] at h'
    apply h'.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    have pos : (0:ℝ) < N := by exact_mod_cast hN
    have sum : (goodCount N:ℝ) + (misses N).card = N := by exact_mod_cast count_eq N
    field_simp
    linarith

  have misses_iff {k p : ℕ} (h : Adjacent p (endpoint k)) (N : ℕ) :
      k ∈ misses N ↔ k < N ∧ 4 * Real.log (endpoint k) ^ 2 ≤ ((endpoint k - p : ℕ):ℝ) := by
    classical
    simp only [misses,mem_filter,mem_range]
    refine and_congr_right fun _ => ⟨fun f => le_of_not_gt fun hlt => f ⟨p,h,hlt⟩,?_⟩
    rintro hl ⟨p',hp',hg⟩
    rw [start_unique hp' h] at hg
    exact not_lt.mpr hl hg

  let gap (k : ℕ) : ℕ := endpoint k - (isRec k).choose

  have gap_eq {p k : ℕ} (h : Adjacent p (endpoint k)) : gap k = endpoint k - p := by
    unfold gap
    rw [start_unique (isRec k).choose_spec.1 h]

  let vacant (x h : ℕ) : Prop :=
    ∀ p, x < p → p ≤ x+h → ¬ InClass p

  let sector (j : ℕ) : Finset ℕ :=
    Icc (⌊Real.exp (((j:ℝ)+1)/2)⌋₊ - (j+1)^2) ⌊Real.exp (((j:ℝ)+2)/2)⌋₊

  let edge (j : ℕ) : Finset ℕ := by
    classical
    exact (sector j).filter (fun x => vacant x (j^2) ∧ ¬ vacant x ((j+1)^2))

  let block (i : ℕ) := ⌊2 * Real.log (endpoint i)⌋₊ - 1

  have block_spec (i : ℕ) :
      (block i:ℝ)+1 ≤ 2*Real.log (endpoint i) ∧
      2*Real.log (endpoint i) < (block i:ℝ)+2 := by
    have h2 : (2:ℝ) ≤ endpoint i := by exact_mod_cast endpos i
    have h := Real.log_le_log (by norm_num : (0:ℝ)<2) h2
    have h1 : 1 ≤ 2*Real.log (endpoint i) := by linarith [Real.log_two_gt_d9]
    have hf : 1 ≤ ⌊2*Real.log (endpoint i)⌋₊ := Nat.le_floor (by simpa using h1)
    unfold block
    rw [Nat.cast_sub hf, Nat.cast_one]
    have hu := Nat.lt_floor_add_one (2*Real.log (endpoint i))
    have hl := Nat.floor_le (by linarith : 0 ≤ 2*Real.log (endpoint i))
    constructor <;> linarith

  have width {i N : ℕ} (hi : i ∈ misses N) : (block i+1)^2 ≤ gap i := by
    have h := ((misses_iff (isRec i).choose_spec.1 N).mp hi).2
    have ha : ((block i:ℝ)+1)^2 ≤ (2*Real.log (endpoint i))^2 :=
      pow_le_pow_left₀ (by positivity) (block_spec i).1 _
    have hle : ((block i:ℝ)+1)^2 ≤ (gap i:ℝ) := by
      unfold gap
      nlinarith only [ha,h]
    exact_mod_cast hle

  have window_sector {i x : ℕ} (hx : x ≤ endpoint i)
      (hu : endpoint i ≤ x + (block i+1)^2) : x ∈ sector (block i) := by
    obtain ⟨h,h'⟩ := block_spec i
    have hq : (0:ℝ) < endpoint i := by exact_mod_cast (by have := endpos i; omega : 0 < endpoint i)
    have hl : Real.exp (((block i:ℝ)+1)/2) ≤ (endpoint i:ℝ) :=
      (Real.le_log_iff_exp_le hq).mp (by linarith)
    have hr : (endpoint i:ℝ) ≤ Real.exp (((block i:ℝ)+2)/2) :=
      (Real.log_le_iff_le_exp hq).mp (by linarith)
    refine mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr ?_,hx.trans (Nat.le_floor hr)⟩
    exact (Nat.floor_le_of_le hl).trans hu

  let fiber (N j : ℕ) : Finset ℕ := (misses N).filter fun i => block i = j

  let slot (j : ℕ) (u : ℕ × ℕ) : ℕ := endpoint u.1 - (j+1)^2 + u.2

  have slot_spec {j N i t : ℕ} (hi : i ∈ fiber N j) (ht : t ∈ range (2*j+1)) :
      slot j (i,t) ∈ edge j ∧ slot j (i,t) < endpoint i ∧
        ∀ r, slot j (i,t) < r → r < endpoint i → ¬ InClass r := by
    classical
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have hg := width hi
    obtain ⟨p,hp,_⟩ := isRec i
    rw [gap_eq hp,he] at hg
    have hpq := hp.2.2.1
    have ht' := mem_range.mp ht
    have hj : (j+1)^2 = j^2 + 2*j + 1 := by ring
    let x := slot j (i,t)
    have hx : x = endpoint i - (j+1)^2 + t := rfl
    have ha : p ≤ x := by omega
    have hb : x + j^2 < endpoint i := by omega
    have hc : endpoint i ≤ x + (j+1)^2 := by omega
    have hf : ∀ r, x < r → r < endpoint i → ¬ InClass r :=
      fun r hr => hp.2.2.2 r (ha.trans_lt hr)
    have hxq : x < endpoint i := by omega
    refine ⟨mem_filter.mpr ⟨?_,?_,?_⟩,hxq,hf⟩
    · change x ∈ sector j
      rw [← he]
      apply window_sector hxq.le
      rwa [he]
    · intro r hr hr'
      exact hf r hr (hr'.trans_lt hb)
    · intro h
      exact h _ hxq hc hp.2.1

  have slots_le (N j : ℕ) : (fiber N j).card * (2*j+1) ≤ (edge j).card := by
    rw [← card_range (2*j+1),← card_product]
    apply card_le_card_of_injOn (slot j)
    · rintro ⟨i,t⟩ h
      obtain ⟨hi,ht⟩ := mem_product.mp h
      exact (slot_spec hi ht).1
    · rintro ⟨i,t⟩ h ⟨k,v⟩ h' he
      obtain ⟨hi,ht⟩ := mem_product.mp h
      obtain ⟨hk,hv⟩ := mem_product.mp h'
      obtain ⟨_,ha,hb⟩ := slot_spec hi ht
      obtain ⟨_,hc,hd⟩ := slot_spec hk hv
      change slot j (i,t) = slot j (k,v) at he
      rw [he] at ha hb
      have hik : i = k := first_unique ha hc hb hd
      subst k
      simp [slot] at he
      rw [he]

  have miss_bound {J N : ℕ} (hJ : ∀ i < N, block i < J) :
      ((misses N).card:ℝ) ≤ ∑ j ∈ range J, ((edge j).card:ℝ)/(2*j+1) := by
    have ht : (misses N).card = ∑ j ∈ range J, (fiber N j).card := by
      have h : (misses N).filter (fun i => block i ∈ range J) = misses N := by
        apply filter_true_of_mem
        intro i hi
        exact mem_range.mpr (hJ _ ((misses_iff (isRec i).choose_spec.1 N).mp hi).1)
      unfold fiber
      rw [sum_card_fiberwise_eq_card_filter, h]
    rw [ht,Nat.cast_sum]
    apply sum_le_sum
    intro j _
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*j+1)).mpr
    exact_mod_cast slots_le N j

  let hits (x y : ℕ) : ℕ := by
    classical
    exact ((Ioc x y).filter InClass).card

  let weight (j x : ℕ) : ℝ :=
    (hits (x+j^2) (x+(j+1)^2) : ℝ) / ((j:ℝ)+2) ^ hits x (x+j^2)

  have positive_iff (x n : ℕ) :
      0 < hits x (x+n) ↔ ¬ vacant x n := by
    classical
    unfold hits
    rw [card_pos]
    constructor
    · rintro ⟨p,hp⟩ hf
      obtain ⟨he,hi⟩ := mem_filter.mp hp
      exact hf p (mem_Ioc.mp he).1 (mem_Ioc.mp he).2 hi
    · intro h
      unfold vacant at h
      push Not at h
      obtain ⟨p,ha,hb,hp⟩ := h
      exact ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha,hb⟩,hp⟩⟩

  have weight_lb {j x : ℕ} (h : x ∈ edge j) : 1 ≤ weight j x := by
    classical
    obtain ⟨_,ha,hb⟩ := mem_filter.mp h
    have he : hits x (x+j^2) = 0 := by
      have := (positive_iff x (j^2)).mp
      exact Nat.eq_zero_of_not_pos fun h' => this h' ha
    have hf : 0 < hits (x+j^2) (x+(j+1)^2) := by
      unfold vacant at hb
      push Not at hb
      obtain ⟨p,hxp,hp,hi⟩ := hb
      have ht : x+j^2 < p := lt_of_not_ge fun ht => ha _ hxp ht hi
      exact card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht,hp⟩,hi⟩⟩
    unfold weight
    rw [he,pow_zero,div_one]
    exact_mod_cast hf

  have weight_le (j : ℕ) : ((edge j).card : ℝ) ≤ ∑ x ∈ sector j, weight j x := by
    classical
    calc
      _ = ∑ _x ∈ edge j, (1:ℝ) := by simp
      _ ≤ ∑ x ∈ edge j, weight j x := sum_le_sum fun _ h => weight_lb h
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => by
        unfold weight
        positivity

  have block_cap {b : ℕ} (hb : 1 ≤ b)
      (hg : ∀ n : ℕ, endpoint n ≤ b^(n+1)) {i N : ℕ} (hi : i < N) :
      block i < 2*b*N := by
    have hp : (0:ℝ) < endpoint i := by exact_mod_cast (by have := endpos i; omega : 0 < endpoint i)
    have hb' : (0:ℝ) < b := by exact_mod_cast hb
    have h : (endpoint i:ℝ) ≤ (b:ℝ) ^ N := by
      exact_mod_cast (hg i).trans (Nat.pow_le_pow_right hb hi)
    have hl := Real.log_le_log hp h
    rw [Real.log_pow] at hl
    have h1 := Real.log_le_sub_one_of_pos hb'
    have h2 := (block_spec i).1
    have hn : (0:ℝ) ≤ N := by positivity
    have hu : (block i:ℝ) < 2*b*N := by nlinarith [mul_le_mul_of_nonneg_left h1 hn]
    exact_mod_cast hu

  have conditional (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ m : ℕ,
      (∑ j ∈ range m, ((edge j).card : ℝ)) ≤ C + ε * (m:ℝ)^2)
      (h' : ∃ b : ℕ, 1 ≤ b ∧ ∀ n : ℕ, endpoint n ≤ b^(n+1)) :
      Tendsto (fun N : ℕ => (goodCount N : ℝ) / N) atTop (𝓝 1) := by
    obtain ⟨b,hb,hg⟩ := h'
    have hb' : (0:ℝ) < b := by exact_mod_cast hb
    apply good_limit
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε / (4 * b)
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨C,hC⟩ := h δ hd
    have hl := (tendsto_const_div_atTop_nhds_zero_nat C).eventually
      (gt_mem_nhds (show 0 < ε/2 by positivity))
    filter_upwards [hl,eventually_gt_atTop 0] with N hN hN'
    change C/(N:ℝ) < ε/2 at hN
    have hn : (0:ℝ) < N := by exact_mod_cast hN'
    have hm := miss_bound (N:=N) (fun i hi => block_cap hb hg hi)
    have hsum := hm.trans (weighted_bound _ C δ hC _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    refine (div_le_div_of_nonneg_right hsum hn.le).trans_lt ?_
    rw [add_div]
    have he : δ * ((2*b*N:ℕ):ℝ) / N = ε/2 := by
      unfold δ
      push_cast
      field_simp
      norm_num
    linarith
  apply conditional
  · intro ε hε
    obtain ⟨C,hC⟩ := hw ε hε
    refine ⟨C,fun m => ?_⟩
    exact (sum_le_sum (fun j _ => weight_le j)).trans (hC m)
  · obtain ⟨b,hb,h⟩ := he
    exact ⟨b,hb,expo_of_count b h⟩

end OMA.R_oeis_a269420_R1_H2_R1
