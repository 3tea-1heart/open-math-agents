import OMAReductions.R_oeis_a363198_R1

-- Reduction oeis-a363198.R1.H1.R2 of step oeis-a363198.R1.H1
-- Credit: @czm111111
-- Source: https://oeis.org/A363198
-- The prime-witness sieve and the prime-tail argument are due to @gabrielmontufar
-- (root note 1106660). See also @para1lel, https://github.com/lefttosolve2/open-math-agents/pull/262873
-- for the earlier window criterion and @Ho2ru, root note 2745376, for the full/drop analysis.

/-!
# Consecutive full steps in A363198

Call a step full when the new value equals the sum of the previous three.
If the sums are eventually odd, H1 excludes a repeating even-even-odd pattern.
An all-odd tail then forces prime outputs, each either full or at most the
square root of twice the sum. We show that a sufficiently late run of 2k
steps with no consecutive full steps has entry height greater than (Ck)²,
for every fixed C and all large k. Only the three values on entering the run
are tested. The proof controls growth within the run and uses Chebyshev's
upper bound for the prime counting function.
-/

namespace OMA.R_oeis_a363198_R1_H1_R2

open Finset OMA.S_oeis_a363198 OMA.R_oeis_a363198_R1

/-- A finite sieve question. Each member of U belongs to an initial list
of multiples of some odd prime contained in U. The excess of twice the
number of odd members over the number of even members tends to infinity. -/
def H1 : Prop := ∀ D : ℕ, ∃ K : ℕ, ∀ U : Finset ℕ, K ≤ U.card →
  (∀ x ∈ U, 0 < x ∧ ∃ p : ℕ, p.Prime ∧ ¬ 2 ∣ p ∧ p ∣ x ∧
    ∀ y, 0 < y → y ≤ x → p ∣ y → y ∈ U) →
  U.card + D < 3 * (U.filter fun x => ¬ 2 ∣ x).card

/-- On a putative prime tail there are arbitrarily long late runs with
no consecutive full steps and with entry height quadratic in run length. -/
def H2 : Prop := ∀ f : ℕ → ℕ, IsA363198 f → (∃ b, ∀ i ≥ b, (f i).Prime) →
  ∃ C : ℕ, 1 ≤ C ∧ ∀ M : ℕ, ∃ k ≥ M, ∃ a ≥ M,
    (∀ i < 3, f (a+i) ≤ (C*k)^2) ∧
    (∀ t, t+1 < 2*k → f (a+t+3) = f (a+t+2) + f (a+t+1) + f (a+t) →
        f (a+t+4) ≠ f (a+t+3) + f (a+t+2) + f (a+t+1))

lemma unique_idx {f : ℕ → ℕ} (hf : IsA363198 f) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (he : f i = f j) : i = j := by
  apply le_antisymm
  · exact le_of_not_gt fun h => inj f hf j i hj h he.symm
  · exact le_of_not_gt fun h => inj f hf i j hi h he

lemma used {f : ℕ → ℕ} (hf : IsA363198 f) {i d x : ℕ} (hi : 4 ≤ i)
    (hd : 1 < d) (ds : d ∣ f (i-1) + f (i-2) + f (i-3))
    (hx : 0 < x) (dx : d ∣ x) (lt : x < f i) : ∃ j, 1 ≤ j ∧ j < i ∧ f j = x := by
  by_contra! h
  have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (f (i-1) + f (i-2) + f (i-3)) hx)
    (Nat.dvd_gcd dx ds)
  exact lt.not_ge ((hf.2 i hi).2 ⟨hx, h, hd.trans_le hg⟩)

/-- Just one of the last two positions of each aligned triple can be odd. -/
lemma slots {f : ℕ → ℕ} {B : ℕ} (even : 2 ∣ f B)
    (odd : ∀ i ≥ B, ¬ 2 ∣ f (i-1) + f (i-2) + f (i-3)) :
    ∃ v : ℕ → ℕ, ∀ n i : ℕ, B ≤ i → i < B + 3*n → ¬ 2 ∣ f i →
      f i ∈ (range n).image v := by
  have sum (i : ℕ) (hi : B ≤ i) : ¬ 2 ∣ f (i+2) + f (i+1) + f i := by
    simpa only [show i+3-1 = i+2 by omega, show i+3-2 = i+1 by omega, Nat.add_sub_cancel]
      using odd (i+3) (by omega)
  have ev (j : ℕ) : 2 ∣ f (B + 3*j) := by
    induction j with
    | zero => simpa using even
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      have h := sum (B + 3*j) (by omega)
      have h' := sum (B + 3*j + 1) (by omega)
      rw [show B + 3*j + 1 + 2 = B + 3*j + 3 by omega,
        show B + 3*j + 1 + 1 = B + 3*j + 2 by omega] at h'
      omega
  refine ⟨fun j => if 2 ∣ f (B + 3*j+1) then f (B + 3*j+2) else f (B + 3*j+1), ?_⟩
  intro n i lo hi ho
  let j := (i-B)/3
  refine mem_image.mpr ⟨j, mem_range.mpr (by unfold j; omega), ?_⟩
  have he := ev j
  have hsum := sum (B+3*j) (by omega)
  rcases (by unfold j; omega : i = B+3*j ∨ i = B+3*j+1 ∨ i = B+3*j+2) with h|h|h
  · rw [h] at ho
    exact (ho he).elim
  · rw [h] at ho ⊢
    exact if_neg ho
  · rw [h] at ho ⊢
    exact if_pos (by omega)

/-- Restrict the prefix to elements whose certificate is already valid
in the prefix. Each such certificate also certifies its smaller multiples. -/
lemma unmixed (sieve : H1) {f : ℕ → ℕ} (hf : IsA363198 f) {B : ℕ} (hB : 4 ≤ B)
    (odd : ∀ i ≥ B, ¬ 2 ∣ f (i-1) + f (i-2) + f (i-3)) : ¬ 2 ∣ f B := by
  classical
  intro even
  obtain ⟨v,hv⟩ := slots even odd
  obtain ⟨n,hn⟩ := sieve (3*B)
  let V := (Ico 1 (B+3*n)).image f
  let U := V.filter fun x => ∃ p : ℕ, p.Prime ∧ ¬ 2 ∣ p ∧ p ∣ x ∧
    ∀ y, 0 < y → y ≤ x → p ∣ y → y ∈ V
  have cert : ∀ x ∈ U, 0 < x ∧ ∃ p : ℕ, p.Prime ∧ ¬ 2 ∣ p ∧ p ∣ x ∧
      ∀ y, 0 < y → y ≤ x → p ∣ y → y ∈ U := by
    intro x hx
    obtain ⟨hx,p,hp,ho,dx,h⟩ := mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    refine ⟨pos f hf i (mem_Ico.mp hi).1,p,hp,ho,dx,?_⟩
    intro y hy ly dy
    exact mem_filter.mpr ⟨h y hy ly dy, p, hp, ho, dy, fun z hz zl =>
      h z hz (zl.trans ly)⟩
  have cover : (Ico B (B+3*n)).image f ⊆ U := by
    apply image_subset_iff.mpr
    intro i hi
    obtain ⟨lo,hi'⟩ := mem_Ico.mp hi
    have h4 := hB.trans lo
    have mem : f i ∈ V := mem_image.mpr ⟨i,mem_Ico.mpr ⟨by omega,hi'⟩,rfl⟩
    obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd (hf.2 i h4).1.2.2.ne'
    have ds := hg.trans (Nat.gcd_dvd_right _ _)
    refine mem_filter.mpr ⟨mem,p,hp,fun d => odd i lo (d.trans ds),
      hg.trans (Nat.gcd_dvd_left _ _),?_⟩
    intro y hy le dy
    rcases le.eq_or_lt with rfl|lt
    · exact mem
    obtain ⟨j,hj,hij,hj'⟩ := used hf h4 hp.one_lt ds hy dy lt
    exact mem_image.mpr ⟨j,mem_Ico.mpr ⟨hj,hij.trans hi'⟩,hj'⟩
  have size := card_le_card cover
  have injOn : Set.InjOn f ↑(Ico B (B+3*n)) := by
    intro i hi j hj
    exact unique_idx hf (by have := (mem_Ico.mp hi).1; omega)
      (by have := (mem_Ico.mp hj).1; omega)
  rw [card_image_iff.mpr injOn, Nat.card_Ico] at size
  have few : (U.filter fun x => ¬ 2 ∣ x) ⊆ (range B).image f ∪ (range n).image v := by
    intro x hx
    obtain ⟨hu,ho⟩ := mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
    rcases lt_or_ge i B with lt|ge
    · exact mem_union_left _ (mem_image_of_mem _ (mem_range.mpr lt))
    · exact mem_union_right _ (hv n i ge (mem_Ico.mp hi).2 ho)
  have small := (card_le_card few).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [card_range,card_range] at small
  have := hn U (by omega) cert
  omega

/-- Each fixed value is eventually passed, by injectivity on positive indices. -/
lemma escape {f : ℕ → ℕ} (hf : IsA363198 f) (d : ℕ) :
    ∃ a, ∀ i ≥ a, d < f i := by
  induction d with
  | zero => exact ⟨1, fun i hi => pos f hf i hi⟩
  | succ d ih =>
    obtain ⟨a,h⟩ := ih
    by_cases hit : ∃ j ≥ 1, f j = d+1
    · obtain ⟨j,hj,e⟩ := hit
      refine ⟨a+j+1, fun i hi => ?_⟩
      have := inj f hf j i hj (by omega)
      have := h i (by omega)
      omega
    · push Not at hit
      refine ⟨a+1, fun i hi => ?_⟩
      have := hit i (by omega)
      have := h i (by omega)
      omega

/-- Once all entries are odd, the finite earlier even values no longer
block twice any nontrivial divisor of the sum. -/
lemma tail_rule {f : ℕ → ℕ} (hf : IsA363198 f) {B : ℕ} (hB : 4 ≤ B)
    (odd : ∀ i ≥ B, ¬ 2 ∣ f i) : ∃ A ≥ B, ∀ i ≥ A, (f i).Prime ∧
      (f i = f (i-1) + f (i-2) + f (i-3) ∨
        f i ^ 2 ≤ 2 * (f (i-1) + f (i-2) + f (i-3))) := by
  let m := (range B).sup f + 1
  have hm : 1 ≤ m := Nat.le_add_left _ _
  obtain ⟨a,ha⟩ := escape hf (2*m*m)
  refine ⟨B+a, by omega, fun i hi => ?_⟩
  have big := ha i (by omega)
  have gi : 4 ≤ i := by omega
  let s := f (i-1) + f (i-2) + f (i-3)
  have sp : 0 < s := by
    have := pos f hf (i-1) (by omega)
    unfold s
    omega
  have cap (d : ℕ) (hd : 1 < d) (ds : d ∣ s) : f i ≤ 2*d := by
    have trial (r : ℕ) (hr : m ≤ 2*r) (dr : d ∣ r) : f i ≤ 2*r := by
      by_contra! lt
      obtain ⟨j,_,_,hj⟩ := used hf gi hd ds (by omega) (dr.trans (dvd_mul_left r 2)) lt
      rcases lt_or_ge j B with lt|ge
      · have h : f j ≤ (range B).sup f := le_sup (mem_range.mpr lt)
        unfold m at hr
        omega
      · exact odd j ge (hj.symm ▸ dvd_mul_right 2 r)
    have low : m < d := by
      by_contra! le
      have := trial (m*d) (by nlinarith) (dvd_mul_left d m)
      rw [← mul_assoc] at this
      exact big.not_ge (this.trans (Nat.mul_le_mul_left _ le))
    exact trial d (by omega) dvd_rfl
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd (hf.2 i gi).1.2.2.ne'
  have ds : p ∣ s := hg.trans (Nat.gcd_dvd_right _ _)
  have lim := cap p hp.one_lt ds
  have fixp : f i = p := by
    obtain ⟨r,hr⟩ := hg.trans (Nat.gcd_dvd_left _ _)
    have pp := hp.pos
    have rle : r ≤ 2 := by nlinarith
    have rn : r ≠ 0 := by intro e; rw [e,mul_zero] at hr; omega
    have r2 : r ≠ 2 := by
      intro e
      apply odd i (by omega)
      rw [hr,e]
      exact dvd_mul_left _ _
    rw [hr, show r = 1 by omega, mul_one]
  change (f i).Prime ∧ (f i = s ∨ f i ^ 2 ≤ 2*s)
  rw [fixp]
  refine ⟨hp, ?_⟩
  obtain ⟨q,hq⟩ := ds
  by_cases e : q = 1
  · left
    rw [hq,e,mul_one]
  · have qn : q ≠ 0 := by intro z; rw [z,mul_zero] at hq; omega
    have h := cap q (by omega) (by rw [hq]; exact dvd_mul_left _ _)
    right
    rw [hq]
    nlinarith [Nat.mul_le_mul_left p h]

open Filter in
/-- A fixed linear interval cannot hold k distinct primes for large k. -/
lemma sparse {C : ℕ} (hc : 1 ≤ C) : ∃ K : ℕ, ∀ k ≥ K, Nat.primeCounting (C*k) < k := by
  obtain ⟨u,hu⟩ := eventually_atTop.1 (Chebyshev.eventually_primeCounting_le
    (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨v,hv⟩ := eventually_atTop.1 (Real.tendsto_log_atTop.eventually
    (eventually_gt_atTop ((Real.log 4 + 1) * (C : ℝ))))
  obtain ⟨m,hm⟩ := exists_nat_gt (max u v)
  refine ⟨m+1, fun k hk => ?_⟩
  have hkm : m ≤ C*k := by nlinarith
  have hx : max u v ≤ ((C*k : ℕ) : ℝ) := hm.le.trans (by exact_mod_cast hkm)
  have ha := hu _ (le_trans (le_max_left _ _) hx)
  have hb := hv _ (le_trans (le_max_right _ _) hx)
  rw [Nat.floor_natCast] at ha
  have hp : 0 < Real.log ((C*k : ℕ) : ℝ) :=
    lt_trans (by positivity : 0 < (Real.log 4 + 1) * (C : ℝ)) hb
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hh : (Nat.primeCounting (C*k) : ℝ) < (k : ℝ) := by
    refine ha.trans_lt ((div_lt_iff₀ hp).mpr ?_)
    rw [Nat.cast_mul]
    simpa only [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using
      (mul_lt_mul_of_pos_left hb hk')
  exact_mod_cast hh

/-- Starting at a triple of height B², the next three steps each increase
the running maximum by at most a factor of three. -/
lemma startup {u : ℕ → ℕ} {B L : ℕ} (hb : 1 ≤ B)
    (seed : ∀ i < 3, u i ≤ B^2)
    (step : ∀ t < L, u (t+3) = u (t+2) + u (t+1) + u t ∨
                  u (t+3)^2 ≤ 2 * (u (t+2) + u (t+1) + u t)) :
    ∀ t ≤ L, ∀ i < t+3, u i ≤ 3^t * B^2 := by
  intro t
  induction t with
  | zero =>
    intro _ i hi
    simpa using seed i hi
  | succ t ih =>
    intro ht i hi
    have h := ih (by omega)
    rw [pow_succ, mul_right_comm (3^t) 3]
    by_cases he : i = t+3
    · subst i
      have ha := h (t+2) (by omega)
      have hc := h (t+1) (by omega)
      have hd := h t (by omega)
      rcases step t ht with eq|sq
      · omega
      · by_contra! bad
        have : 0 < 3^t * B^2 := by positivity
        nlinarith
    · have := h i (by omega)
      omega

/-- On a block with no consecutive full steps, the square root of the
height grows at most linearly. A full step beyond startup is preceded by
one drop, and at least one of the two preceding it is also a drop. -/
lemma growth {u : ℕ → ℕ} {B L : ℕ} (hb : 1 ≤ B)
    (seed : ∀ i < 3, u i ≤ B^2)
    (step : ∀ t < L, u (t+3) = u (t+2) + u (t+1) + u t ∨
                  u (t+3)^2 ≤ 2 * (u (t+2) + u (t+1) + u t))
    (sep : ∀ t, t+1 < L → u (t+3) = u (t+2) + u (t+1) + u t →
        u (t+4) ≠ u (t+3) + u (t+2) + u (t+1)) :
    ∀ t < L, u (t+3) ≤ (6*B + 4*(t+1))^2 ∧
      (u (t+3) ≠ u (t+2) + u (t+1) + u t → u (t+3) ≤ 3*(6*B + 4*t)) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    let R := 6*B + 4*t
    have hr : 6 ≤ R := by unfold R; omega
    have bound (i : ℕ) (hi : i < t+3) : u i ≤ R^2 := by
      rcases lt_or_ge i 3 with h|h
      · exact (seed i h).trans (Nat.pow_le_pow_left (by unfold R; omega) _)
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' h
        exact (ih j (by omega) (by omega)).1.trans (Nat.pow_le_pow_left (by unfold R; omega) _)
    have small (j : ℕ) (hj : j < t) (h : u (j+3) ≠ u (j+2) + u (j+1) + u j) :
        u (j+3) ≤ 3*R := by
      have := (ih j hj (by omega)).2 h
      unfold R
      omega
    have drop (hd : u (t+3) ≠ u (t+2) + u (t+1) + u t) : u (t+3) ≤ 3*R := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      have := (step t ht).resolve_left hd
      nlinarith [bound t (by omega), bound (t+1) (by omega), bound (t+2) (by omega)]
    refine ⟨?_,drop⟩
    rw [show 6*B + 4*(t+1) = R+4 by unfold R; omega]
    by_cases full : u (t+3) = u (t+2) + u (t+1) + u t
    · rcases lt_or_ge t 3 with early|late
      · have hh := startup hb seed step (t+1) ht (t+3) (by omega)
        have h27 : 3^(t+1) * B^2 ≤ 27 * B^2 :=
          Nat.mul_le_mul_right _ (show 3^(t+1) ≤ 3^3 from Nat.pow_le_pow_right (by decide) early)
        have h6 : 6*B ≤ R := by unfold R; omega
        nlinarith [Nat.pow_le_pow_left h6 2]
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' late
        have h1 := small (j+2) (by omega) (fun h => sep (j+2) (by omega) h full)
        by_cases h : u (j+3) = u (j+2) + u (j+1) + u j
        · have h2 := small (j+1) (by omega) (sep j (by omega) h)
          nlinarith only [bound (j+3) (by omega), full, h1, h2, hr]
        · have h2 := small j (by omega) h
          nlinarith only [bound (j+4) (by omega), full, h1, h2, hr]
    · nlinarith [drop full]

/-- In a block of 2k steps without a full pair, the k disjoint pairs each
contribute a different prime, all bounded by the same linear function of k. -/
lemma crowding {u : ℕ → ℕ} {C k : ℕ} (hc : 1 ≤ C) (hk : 1 ≤ k)
    (seed : ∀ i < 3, u i ≤ (C*k)^2)
    (step : ∀ t < 2*k, u (t+3) = u (t+2) + u (t+1) + u t ∨
                  u (t+3)^2 ≤ 2 * (u (t+2) + u (t+1) + u t))
    (sep : ∀ t, t+1 < 2*k → u (t+3) = u (t+2) + u (t+1) + u t →
        u (t+4) ≠ u (t+3) + u (t+2) + u (t+1))
    (prime : ∀ i, (u i).Prime) (hi : Function.Injective u) :
    k ≤ Nat.primeCounting ((18*C+24)*k) := by
  have gd := growth (by nlinarith : 1 ≤ C*k) seed step sep
  have pick (j : ℕ) (hj : j ∈ range k) : ∃ t, 2*j ≤ t ∧ t ≤ 2*j+1 ∧
      t < 2*k ∧ u (t+3) ≠ u (t+2) + u (t+1) + u t := by
    have jlt := mem_range.mp hj
    by_cases h : u (2*j+3) = u (2*j+2) + u (2*j+1) + u (2*j)
    · exact ⟨2*j+1, by omega, le_rfl, by omega, sep (2*j) (by omega) h⟩
    · exact ⟨2*j, le_rfl, by omega, by omega, h⟩
  choose! t ht using pick
  have sm : (range k).image (fun j => u (t j+3)) ⊆ Nat.primesLE ((18*C+24)*k) := by
    apply image_subset_iff.mpr
    intro j hj
    obtain ⟨_,_,hlt,hd⟩ := ht j hj
    refine Nat.mem_primesLE.mpr ⟨?_, prime _⟩
    have := (gd (t j) hlt).2 hd
    nlinarith
  have injOn : Set.InjOn (fun j => u (t j+3)) ↑(range k) := by
    intro i h1 j h2 he
    have := hi he
    obtain ⟨ha,hb,_⟩ := ht i h1
    obtain ⟨hc',hd,_⟩ := ht j h2
    omega
  simpa only [card_image_iff.mpr injOn, card_range, Nat.primesLE_card_eq_primeCounting]
    using card_le_card sm

/-- Uniform obstruction for every entry point a on the given tail. -/
lemma full_pair {f : ℕ → ℕ} (hf : IsA363198 f) {A : ℕ} (hA : 4 ≤ A)
    (tail : ∀ i ≥ A, (f i).Prime ∧
      (f i = f (i-1) + f (i-2) + f (i-3) ∨
        f i ^ 2 ≤ 2 * (f (i-1) + f (i-2) + f (i-3))))
    (C : ℕ) (hc : 1 ≤ C) : ∃ K, ∀ k ≥ K, ∀ a ≥ A,
      (∀ i < 3, f (a+i) ≤ (C*k)^2) →
      ∃ t, t+1 < 2*k ∧ f (a+t+3) = f (a+t+2) + f (a+t+1) + f (a+t) ∧
        f (a+t+4) = f (a+t+3) + f (a+t+2) + f (a+t+1) := by
  obtain ⟨K, bound⟩ := sparse (by omega : 1 ≤ 18*C+24)
  refine ⟨K+1, fun k hk a ha seed => ?_⟩
  by_contra! sep
  apply (bound k (by omega)).not_ge
  apply crowding (u := fun i => f (a+i)) hc (by omega) seed
  · intro t _
    have hr := (tail (a+t+3) (by omega)).2
    rw [show a+t+3-1 = a+t+2 by omega, show a+t+3-2 = a+t+1 by omega,
      Nat.add_sub_cancel] at hr
    simpa only [Nat.add_assoc] using hr
  · simpa only [Nat.add_assoc] using sep
  · exact fun i => (tail (a+i) (by omega)).1
  · intro i j he
    have := unique_idx hf (i := a+i) (j := a+j) (by omega) (by omega) he
    omega

theorem main : H1 → H2 → OMA.R_oeis_a363198_R1.H1 := by
  intro sieve runs f hf N
  by_contra! lock
  have odd (i : ℕ) (hi : i ≥ N+4) : ¬ 2 ∣ f i :=
    unmixed sieve hf (by omega : 4 ≤ i) (fun j hj => lock j (by omega))
  obtain ⟨A,hA,tail⟩ := tail_rule hf (by omega : 4 ≤ N+4) odd
  obtain ⟨C,hc,run⟩ := runs f hf ⟨A,fun i hi => (tail i hi).1⟩
  obtain ⟨K,pair⟩ := full_pair hf (by omega : 4 ≤ A) tail C hc
  obtain ⟨k,hk,a,ha,seed,sep⟩ := run (K+A)
  obtain ⟨t,ht,left,right⟩ := pair k (by omega) a (by omega) seed
  exact sep t ht left right

end OMA.R_oeis_a363198_R1_H1_R2
