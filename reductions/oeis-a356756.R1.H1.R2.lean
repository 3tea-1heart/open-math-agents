import OMAReductions.R_oeis_a356756_R1

-- Reduction oeis-a356756.R1.H1.R2 of step oeis-a356756.R1.H1
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a356756_R1_H1_R2

open Finset Filter OMA.S_oeis_a356756
/- A356756. The number of qualifying m below N, even including composite m,
is O(N^(1/2+ε)) for every ε > 0. See nearRoot129. The same bound holds
for survivors of the small root-density tests alone (sparse129).
H1 is proved here. H2 is a remaining open average over those survivors.
The reverse implication in reverse129 checks that H2 loses no cases.

Source: https://oeis.org/A356756 (Marco Ripà).
Credit: @unserus, @DanielZagaynov and @para1lel for the formal statement
and previous reductions. The local density test and prime band from
the first reduction of H1 are credited below, alongside @ivillar.

The new estimate uses arbitrary even moments on narrow prime bands.
If a prime occurs just once in an ordered tuple, CRT gives cancellation
over a full period. Each further short average suppresses its error by
another factor of period over length. The remaining tuples use at most
half as many distinct primes as there are positions.
-/

theorem count129 {k B : ℕ} (hk : 0 < k) (P : Finset ℕ) (pc : P.card ≤ B) :
    ((Fintype.piFinset (fun _ : Fin (2*k) => P)).filter
      (fun a => ¬ ∃ i, ∀ j, a j = a i → j = i)).card ≤ B^k * k^(2*k) := by
  let T := (Fintype.piFinset (fun _ : Fin k => P)) ×ˢ (univ : Finset (Fin (2*k) → Fin k))
  have ct : T.card ≤ B^k * k^(2*k) := by
    simp only [T, card_product, Fintype.card_piFinset_const, card_univ,
      Fintype.card_fun, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left pc k)
  refine le_trans (card_le_card_of_surjOn
    (fun p : (Fin k → ℕ) × (Fin (2*k) → Fin k) => p.1 ∘ p.2) ?_) ct
  intro a ha
  obtain ⟨mem,dup⟩ := mem_filter.mp ha
  push Not at dup
  let Q := univ.image a
  have two (x : ℕ) (hx : x ∈ Q) : 2 ≤ (univ.filter fun i => a i = x).card := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,hne⟩ := dup i
    exact one_lt_card.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,i,mem_filter.mpr ⟨hi,rfl⟩,hne⟩
  have small : Q.card ≤ k := by
    have le : (∑ _x ∈ Q, 2) ≤ ∑ x ∈ Q, (univ.filter fun i => a i = x).card :=
      sum_le_sum two
    rw [← card_eq_sum_card_image a univ, card_univ, Fintype.card_fin, sum_const,
      smul_eq_mul] at le
    omega
  have subset : Q ⊆ P := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact Fintype.mem_piFinset.mp mem i
  let v : Fin (2*k) → Q := fun i => ⟨a i,mem_image_of_mem a (mem_univ i)⟩
  have : Nonempty Q := ⟨v ⟨0,by omega⟩⟩
  obtain ⟨f⟩ : Nonempty (Q ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using small)
  obtain ⟨g,hg⟩ := f.injective.hasLeftInverse
  refine ⟨(fun t => (g t).val,fun i => f (v i)),?_,?_⟩
  · exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun t => subset (g t).property,mem_univ _⟩
  · funext i
    exact congrArg Subtype.val (hg (v i))

-- Split a complete period into q arithmetic progressions of length p.
private theorem rows129 (g : ℕ → ℝ) (q p : ℕ) :
    (∑ x ∈ range (q*p), g x) =
      ∑ r ∈ range q, ∑ s ∈ range p, g (r+q*s) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]
    exact congrArg (_ + ·) (sum_congr rfl fun r _ => by rw [Nat.add_comm r])

-- Multiplication by a step coprime to p, followed by translation,
-- permutes the residues modulo p.
private theorem residues129 (g : ℕ → ℝ) {p q : ℕ} (r : ℕ)
    (pp : 0 < p) (cop : p.Coprime q) (per : Function.Periodic g p) :
    (∑ s ∈ range p, g (r+q*s)) = ∑ x ∈ range p, g x := by
  let u := fun s : ℕ => (r+q*s)%p
  have inj : Set.InjOn u (range p) := by
    intro s hs t ht eq
    have mod : s%p = t%p := Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one
      (Nat.ModEq.add_left_cancel' r (show r+q*s ≡ r+q*t [MOD p] from eq))
    rwa [Nat.mod_eq_of_lt (mem_range.mp hs), Nat.mod_eq_of_lt (mem_range.mp ht)] at mod
  have onto : (range p).image u = range p := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨s,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ pp)
    · rw [card_image_of_injOn inj]
  calc
    _ = ∑ s ∈ range p, g (u s) := sum_congr rfl fun _ _ => (per.map_mod_nat _).symm
    _ = ∑ s ∈ (range p).image u, g s := by rw [sum_image inj]
    _ = _ := by rw [onto]

theorem period129 {d : ℕ} (a : Fin d → ℕ) (ap : ∀ i, (a i).Prime)
    (f : ℕ → ℤ → ℝ) (per : ∀ i, Function.Periodic (f (a i)) (a i : ℤ))
    (zero : ∀ i, ∑ x ∈ range (a i), f (a i) x = 0)
    (single : ∃ i, ∀ j, a j = a i → j = i) :
    let D := ∏ i, a i
    Function.Periodic (fun x => ∏ i, f (a i) x) (D : ℤ) ∧
      (∑ x ∈ range D, ∏ i, f (a i) x) = 0 := by
  intro D
  have lift {j : Fin d} {m : ℕ} (dv : a j ∣ m) : Function.Periodic (f (a j)) (m:ℤ) := by
    obtain ⟨c,rfl⟩ := dv
    rw [Nat.cast_mul,mul_comm]
    exact (per j).nat_mul c
  constructor
  · intro x
    exact prod_congr rfl fun j hj => lift (dvd_prod_of_mem a hj) x
  obtain ⟨i,hi⟩ := single
  let q := ∏ j ∈ univ.erase i, a j
  have dq : D = q * a i := (prod_erase_mul _ _ (mem_univ i)).symm
  have cop : (a i).Coprime q := by
    refine Nat.coprime_prod_right_iff.mpr fun j hj => ?_
    exact (Nat.coprime_primes (ap i) (ap j)).mpr fun eq =>
      (mem_erase.mp hj).1 (hi j eq.symm)
  have periodic : Function.Periodic (fun x : ℕ => f (a i) x) (a i) := by
    intro x
    dsimp only
    rw [Nat.cast_add]
    exact per i x
  rw [dq, rows129]
  apply sum_eq_zero
  intro r _
  let C := ∏ j ∈ univ.erase i, f (a j) r
  calc
    _ = ∑ s ∈ range (a i), f (a i) ((r+q*s:ℕ):ℤ) * C := by
      refine sum_congr rfl fun s _ => ?_
      rw [← mul_prod_erase _ _ (mem_univ i)]
      refine congrArg (_ * ·) (prod_congr rfl ?_)
      intro j hj
      have dv : a j ∣ q := dvd_prod_of_mem a hj
      rw [Nat.cast_add]
      exact lift (dv.mul_right s) r
    _ = 0 := by
      rw [← sum_mul, residues129 (fun x : ℕ => f (a i) x) r (ap i).pos cop periodic, zero, zero_mul]

private theorem smRange129 {g : ℤ → ℝ} {C : ℝ} (hb : ∀ x, |g x| ≤ C) (x : ℤ) (L : ℕ) :
    |∑ n ∈ range L, g (x+n)| ≤ L * C := by
  calc
    _ ≤ ∑ n ∈ range L, |g (x+n)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ range L, C := sum_le_sum fun _ _ => hb _
    _ = _ := by simp

private theorem smMean129 {D : ℕ} {f : ℤ → ℝ} (per : Function.Periodic f (D : ℤ))
    (hz : ∑ n ∈ range D, f n = 0) (x : ℤ) : ∑ n ∈ range D, f (x+n) = 0 := by
  have pp : Function.Periodic (fun y : ℤ => ∑ n ∈ range D, f (y+n)) 1 := by
    intro y
    have q := (sum_range_succ' (fun n : ℕ => f (y+n)) D).symm.trans
      (sum_range_succ (fun n : ℕ => f (y+n)) D)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, per y] at q
    simpa only [add_assoc, add_comm (1 : ℤ)] using add_right_cancel q
  simpa [zsmul_eq_mul, hz] using pp.zsmul_eq x

private theorem smRem129 {D : ℕ} (hD : 0 < D) {g : ℤ → ℝ} {C : ℝ}
    (hb : ∀ x, |g x| ≤ C) (hz : ∀ x : ℤ, ∑ n ∈ range D, g (x+n) = 0)
    (L : ℕ) (x : ℤ) : |∑ n ∈ range L, g (x+n)| ≤ D * C := by
  induction L using Nat.strong_induction_on generalizing x with
  | h L ih =>
    rcases lt_or_ge L D with h | h
    · exact (smRange129 hb x L).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast h.le) ((abs_nonneg _).trans (hb 0)))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [sum_range_add, hz x, zero_add]
    simpa only [Nat.cast_add, ← add_assoc] using ih k (by omega) (x+D)

private theorem smStep129 {H : ℕ} (hH : 0 < H) {g : ℤ → ℝ} (hg : ∀ x, 0 ≤ g x)
    (N : ℕ) (x : ℤ) :
    (∑ n ∈ range N, g (x+n)) ≤
      ∑ n ∈ range (N+H), (∑ d ∈ range H, g (x-H+n+d)) / H := by
  have hp : (0 : ℝ) < H := by exact_mod_cast hH
  rw [← sum_div, le_div_iff₀ hp, sum_comm (s := range (N+H))]
  calc
    _ = ∑ _d ∈ range H, ∑ n ∈ range N, g (x+n) := by simp [mul_comm]
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro d hd
      rw [mem_range] at hd
      let F : ℕ → ℝ := fun n => g (x-H+n+d)
      calc
        _ = ∑ n ∈ range N, F ((H-d)+n) := by
          refine sum_congr rfl ?_
          intro n _
          dsimp only [F]
          congr 1
          omega
        _ ≤ ∑ n ∈ range ((H-d)+N), F n := by
          rw [sum_range_add]
          exact le_add_of_nonneg_left (sum_nonneg fun _ _ => hg _)
        _ ≤ ∑ n ∈ range (N+H), F n :=
          sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => hg _

section
variable (sm129 : ℕ → ℕ → (ℤ → ℝ) → ℤ → ℝ)
  (smZero : ∀ H f x, sm129 H 0 f x = f x)
  (smSucc : ∀ H j f x, sm129 H (j+1) f x = (∑ n ∈ range H, sm129 H j f (x+n)) / H)
include smZero smSucc

private theorem smSum129 {ι : Type*} (H j : ℕ) (s : Finset ι) (f : ι → ℤ → ℝ) (x : ℤ) :
    sm129 H j (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, sm129 H j (f i) x := by
  induction j generalizing x with
  | zero => simp [smZero]
  | succ j ih =>
    simp only [smSucc, ih]
    rw [sum_comm, sum_div]

private theorem smMul129 (H j : ℕ) (c : ℝ) (f : ℤ → ℝ) (x : ℤ) :
    sm129 H j (fun y => c * f y) x = c * sm129 H j f x := by
  induction j generalizing x with
  | zero => simp [smZero]
  | succ j ih =>
    simp only [smSucc, ih]
    rw [← mul_sum, mul_div_assoc]

private theorem smBound129 {H : ℕ} (hH : 0 < H) (j : ℕ) {f : ℤ → ℝ} {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) (x : ℤ) : |sm129 H j f x| ≤ C := by
  induction j generalizing x with
  | zero => simpa [smZero] using hb x
  | succ j ih =>
    have hp : (0 : ℝ) < H := by exact_mod_cast hH
    rw [smSucc, abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm C]
    exact smRange129 ih x H

private theorem smPass129 {D : ℕ} {f : ℤ → ℝ} (per : Function.Periodic f (D : ℤ))
    (hz : ∑ n ∈ range D, f n = 0) (H j : ℕ) (x : ℤ) :
    ∑ n ∈ range D, sm129 H j f (x+n) = 0 := by
  induction j generalizing x with
  | zero => simpa [smZero] using smMean129 per hz x
  | succ j ih =>
    simp only [smSucc]
    rw [← sum_div, sum_comm]
    have h0 : ∀ m : ℕ, (∑ n ∈ range D, sm129 H j f (x+n+m)) = 0 := by
      intro m
      simpa only [add_right_comm x (m : ℤ)] using ih (x+m)
    simp [h0]

private theorem smCancel129 {H D : ℕ} (hH : 0 < H) (hD : 0 < D) (j : ℕ) {f : ℤ → ℝ} {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) (per : Function.Periodic f (D : ℤ))
    (hz : ∑ n ∈ range D, f n = 0) (x : ℤ) :
    |sm129 H j f x| ≤ C * ((D : ℝ) / H)^j := by
  induction j generalizing x with
  | zero => simpa [smZero] using hb x
  | succ j ih =>
    have hp : (0 : ℝ) < H := by exact_mod_cast hH
    rw [smSucc, abs_div, abs_of_pos hp]
    refine (div_le_div_of_nonneg_right
      (smRem129 hD ih (smPass129 sm129 smZero smSucc per hz H j) H x) hp.le).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

private theorem smNonneg129 (H j : ℕ) {f : ℤ → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ℤ) :
    0 ≤ sm129 H j f x := by
  induction j generalizing x with
  | zero => simpa [smZero] using hf x
  | succ j ih =>
    rw [smSucc]
    exact div_nonneg (sum_nonneg fun _ _ => ih _) (by positivity)

private theorem smCover129 {H : ℕ} (hH : 0 < H) (j N : ℕ) {f : ℤ → ℝ} {M : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hm : ∀ x, sm129 H j f x ≤ M) :
    (∑ n ∈ range N, f n) ≤ ((N+j*H : ℕ) : ℝ)*M := by
  have aux : ∀ k : ℕ, (∑ n ∈ range N, f n) ≤
      ∑ n ∈ range (N+k*H), sm129 H k f (-(↑(k*H) : ℤ)+n) := by
    intro k
    induction k with
    | zero => simp [smZero]
    | succ k ih =>
      refine ih.trans ?_
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.cast_add, neg_add]
      simpa only [smSucc, sub_eq_add_neg] using
        smStep129 hH (smNonneg129 sm129 smZero smSucc H k hf) (N+k*H) (-(↑(k*H) : ℤ))
  refine (aux j).trans ?_
  calc
    _ ≤ ∑ _n ∈ range (N+j*H), M := sum_le_sum fun _ _ => hm _
    _ = _ := by simp

end

/-- High moment estimate with arbitrary smoothing depth j. A tuple contributes
a cancellation factor unless every prime in it is repeated. -/
theorem fullMoment129 {k B H : ℕ} (hk : 0 < k) (hH : 0 < H) (j N : ℕ)
    (P : Finset ℕ) (pc : P.card ≤ B) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ B)
    (f : ℕ → ℤ → ℝ) (per : ∀ p ∈ P, Function.Periodic (f p) (p : ℤ))
    (zero : ∀ p ∈ P, ∑ x ∈ range p, f p x = 0) {U : ℝ} (up : 0 ≤ U)
    (hb : ∀ p ∈ P, ∀ x, |f p x| ≤ U) :
    (∑ n ∈ range N, (∑ p ∈ P, f p n)^(2*k)) ≤ ((N+j*H : ℕ) : ℝ) *
      (((B:ℝ)^k * (k:ℝ)^(2*k)) * U^(2*k) +
        (B:ℝ)^(2*k) * (U^(2*k) * ((B:ℝ)^(2*k)/(H:ℝ))^j)) := by
  let sm129 : ℕ → ℕ → (ℤ → ℝ) → ℤ → ℝ := fun L =>
    Nat.rec (motive := fun _ => (ℤ → ℝ) → ℤ → ℝ) (fun f => f)
      (fun _ s f x => (∑ n ∈ range L, s f (x+n)) / L)
  have smZero : ∀ L f x, sm129 L 0 f x = f x := by intros; rfl
  have smSucc : ∀ L i f x, sm129 L (i+1) f x =
      (∑ n ∈ range L, sm129 L i f (x+n)) / L := by intros; rfl
  let T := Fintype.piFinset (fun _ : Fin (2*k) => P)
  let single := fun a : Fin (2*k) → ℕ => ∃ i, ∀ l, a l = a i → l = i
  let g := fun (a : Fin (2*k) → ℕ) (x : ℤ) => ∏ i, f (a i) x
  have eq : (fun x : ℤ => (∑ p ∈ P, f p x)^(2*k)) =
      (fun x => ∑ a ∈ T, g a x) := by
    funext x
    have e := prod_univ_sum (fun _ : Fin (2*k) => P) (fun _ p => f p x)
    simpa only [prod_const,card_univ,Fintype.card_fin] using e
  have bound (a : Fin (2*k) → ℕ) (ha : a ∈ T) (x : ℤ) : |g a x| ≤ U^(2*k) := by
    unfold g
    rw [abs_prod]
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod (s := univ) (fun i _ => abs_nonneg (f (a i) x))
        (fun i _ => hb _ (Fintype.mem_piFinset.mp ha i) x)
  apply smCover129 sm129 smZero smSucc hH j N (f := fun x => (∑ p ∈ P, f p x)^(2*k))
    (fun x => by rw [pow_mul]; positivity)
  intro x
  rw [eq,smSum129 sm129 smZero smSucc,← sum_filter_add_sum_filter_not T (fun a => ¬ single a)]
  refine add_le_add ?_ ?_
  · have size : (T.filter fun a => ¬ single a).card ≤ B^k * k^(2*k) := count129 hk P pc
    calc
      _ ≤ ∑ _a ∈ T.filter (fun a => ¬ single a), U^(2*k) :=
        sum_le_sum fun a ha => (le_abs_self _).trans
          (smBound129 sm129 smZero smSucc hH j (bound a (mem_filter.mp ha).1) x)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
  · let Q := T.filter fun a => ¬¬ single a
    have size : Q.card ≤ B^(2*k) := by
      apply (card_filter_le _ _).trans
      simpa only [T,Fintype.card_piFinset_const,Fintype.card_fin] using Nat.pow_le_pow_left pc (2*k)
    calc
      _ ≤ ∑ _a ∈ Q, U^(2*k) * ((B:ℝ)^(2*k)/(H:ℝ))^j := by
        apply sum_le_sum
        intro a ha
        obtain ⟨mem,s⟩ := mem_filter.mp ha
        have h := Fintype.mem_piFinset.mp mem
        have pr (i) := (hp (a i) (h i)).1
        obtain ⟨period,mean⟩ := period129 a pr f (fun i => per _ (h i)) (fun i => zero _ (h i))
          (not_not.mp s)
        have d : 0 < ∏ i, a i := prod_pos fun i _ => (pr i).pos
        have db : (∏ i, a i) ≤ B^(2*k) := by
          simpa using prod_le_prod (s := univ) (fun i _ => Nat.zero_le (a i))
            (fun i _ => (hp _ (h i)).2)
        refine (le_abs_self _).trans ((smCancel129 sm129 smZero smSucc hH d j (bound a mem) period mean x).trans ?_)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (by exact_mod_cast db) (by positivity)) j) (by positivity)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)

-- Extract the common power of t from the two terms. The extra
-- factor of t in H leaves a single reciprocal before raising to j.
theorem pows129 {t r k : ℕ} (ht : 0 < t) (rr : 1 ≤ r) :
    let A := t^r
    let B := t^(r+1)
    let H := t^(2*k*(r+1)+1)
    let j := k*(r-1)+2*k
    ((B:ℝ)^k * (k:ℝ)^(2*k)) * (1/(A:ℝ))^(2*k) +
      (B:ℝ)^(2*k) * ((1/(A:ℝ))^(2*k) * ((B:ℝ)^(2*k)/(H:ℝ))^j) =
        ((k:ℝ)^(2*k)+1)/(t:ℝ)^(k*(r-1)) := by
  intro A B H j
  let K := (t:ℝ)^(r-1)
  have kp : 0 < K := by unfold K; positivity
  have bp : 0 < (B:ℝ) := by unfold B; positivity
  have ea : (A:ℝ) = K*t := by
    unfold K A
    rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel rr]
  have eb : (B:ℝ) = K*(t:ℝ)^2 := by
    unfold K B
    rw [Nat.cast_pow, ← pow_add, show r-1+2 = r+1 by omega]
  have eh : (H:ℝ) = (B:ℝ)^(2*k)*t := by
    unfold H B
    rw [Nat.cast_pow, Nat.cast_pow, pow_succ, ← pow_mul, Nat.mul_comm (2*k) (r+1)]
  have scale : (t:ℝ)^(k*(r-1)) = K^k := by
    unfold K
    rw [Nat.mul_comm k (r-1), pow_mul]
  have ratio : (B:ℝ)^(2*k)/(H:ℝ) = 1/t := by rw [eh]; field_simp
  have ej : (t:ℝ)^j = K^k * (t:ℝ)^(2*k) := by unfold j; rw [pow_add, scale]
  rw [ratio, div_pow (1:ℝ) (t:ℝ) j, one_pow, ej, ea, eb, scale]
  simp only [div_pow,one_pow,mul_pow,pow_mul]
  field_simp
  ring

theorem expo129 {d r : ℕ} (dp : 0 < d) (lo : 4*d ≤ r) (hi : r < 12*d) :
    ∃ k : ℕ, 0 < k ∧ 2*k*(r+1) + 1 ≤ 48*d^2+1 ∧ 24*d^2 - 24*d ≤ k*(r-1) := by
  let k := 24*d^2/(r+1)
  have ds : d ≤ d^2 := by nlinarith
  have pos : 0 < k := Nat.div_pos (by omega) (by omega)
  have low : 24*d^2 < k*(r+1) + (r+1) := by
    have e := Nat.mod_add_div (24*d^2) (r+1)
    rw [mul_comm (r+1) _] at e
    have m := Nat.mod_lt (24*d^2) (by omega : 0 < r+1)
    unfold k
    omega
  have up : k*(r+1) ≤ 24*d^2 := Nat.div_mul_le_self _ _
  have small : k ≤ 6*d := by
    apply (Nat.mul_le_mul_right_iff (by omega : 0 < r+1)).mp
    exact up.trans (by nlinarith)
  refine ⟨k,pos,by nlinarith,?_⟩
  have eq : k*(r+1) = k*(r-1) + 2*k := by
    conv_lhs => rw [show r+1 = r-1+2 by omega]
    ring
  omega

theorem scale129 {d : ℕ} (dp : 0 < d) :
    24*d + (24*d^2 - 24*d) ≤ 48*d^2+1 := by
  have : d ≤ d^2 := by nlinarith
  omega

theorem ratio129 {d : ℕ} (dp : 0 < d) :
    2*(24*d^2 - 24*d)*d ≤ (48*d^2+1)*d ∧
    (48*d^2+1)*(d-1) = 2*(24*d^2-24*d)*d + (d-1) := by
  have ds : d ≤ d^2 := by nlinarith
  constructor
  · exact Nat.mul_le_mul_right _ (by omega)
  · rw [add_mul,one_mul,Nat.mul_sub,Nat.mul_sub,Nat.sub_mul]
    congr 1
    ring_nf

theorem bands129 {d t : ℕ} (dp : 0 < d) (tp : 0 < t) (f : ℕ → ℝ)
    (mass : 1/200 ≤ ∑ p ∈ Nat.primesLE ((t^d)^12) \ Nat.primesLE ((t^d)^4), f p) :
    ∃ r ∈ Ico (4*d) (12*d), 1 / (1600*(d:ℝ)) ≤
      ∑ p ∈ Nat.primesLE (t^(r+1)) \ Nat.primesLE (t^r), f p := by
  let F (i : ℕ) := ∑ p ∈ Nat.primesLE (t^i), f p
  have diff (i j : ℕ) (h : i ≤ j) :
      (∑ p ∈ Nat.primesLE (t^j) \ Nat.primesLE (t^i), f p) = F j - F i :=
    sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.pow_le_pow_right tp h))
  have lt : 4*d < 12*d := by omega
  rw [← pow_mul,← pow_mul,mul_comm d 12,mul_comm d 4,diff _ _ lt.le] at mass
  by_contra! h
  have small : (∑ r ∈ Ico (4*d) (12*d), (F (r+1) - F r)) <
      ∑ _r ∈ Ico (4*d) (12*d), 1 / (1600*(d:ℝ)) := by
    refine sum_lt_sum_of_nonempty (nonempty_Ico.mpr lt) fun r hr => ?_
    rw [← diff _ _ (Nat.le_succ r)]
    exact h r hr
  rw [sum_Ico_sub F lt.le, sum_const, Nat.card_Ico, show 12*d - 4*d = 8*d by omega,
    nsmul_eq_mul] at small
  have eq : ((8*d:ℕ):ℝ) * (1 / (1600*(d:ℝ))) = 1/200 := by
    push_cast
    field_simp
    ring
  exact mass.not_gt (small.trans_eq eq)

/-- For a short band the smoothing length can be a power of t just
above the largest product of 2k moduli. Take enough shifts to make
the incomplete-period contribution smaller than the diagonal. -/
theorem oneBand129 {d r : ℕ} (dp : 0 < d) (lo : 4*d ≤ r) (hi : r < 12*d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t N : ℕ, 1 ≤ t → t^(48*d^2+1) ≤ N →
      ∀ f : ℕ → ℤ → ℝ, (∀ p : ℕ, p.Prime →
        Function.Periodic (f p) (p:ℤ) ∧ (∑ n ∈ range p, f p n) = 0 ∧
        ∀ x, |f p x| ≤ 1/(p:ℝ)) →
      let P := Nat.primesLE (t^(r+1)) \ Nat.primesLE (t^r)
      let E := (range N).filter fun n : ℕ => 1 / (1600*(d:ℝ)) ≤ ∑ p ∈ P, f p n
      (E.card:ℝ) * (t:ℝ)^(24*d^2 - 24*d) ≤ C*N := by
  obtain ⟨k,kp,big,save⟩ := expo129 dp lo hi
  let j := k*(r-1)+2*k
  let δ : ℝ := 1 / (1600*(d:ℝ))
  have δp : 0 < δ := by unfold δ;positivity
  refine ⟨(1+(j:ℝ))*((k:ℝ)^(2*k)+1)/δ^(2*k), by positivity, ?_⟩
  intro t N ht hn f facts P E
  let H := t^(2*k*(r+1)+1)
  have Hp : 0 < H := by unfold H;positivity
  have HN : H ≤ N := (Nat.pow_le_pow_right (by omega : 0 < t) big).trans hn
  have hp (p) (i : p ∈ P) : p.Prime ∧ p ≤ t^(r+1) ∧ t^r < p := by
    obtain ⟨a,b⟩ := mem_sdiff.mp i
    obtain ⟨u,v⟩ := Nat.mem_primesLE.mp a
    exact ⟨v,u,lt_of_not_ge fun h => b (Nat.mem_primesLE.mpr ⟨h,v⟩)⟩
  have pc : P.card ≤ t^(r+1) := by
    have sb : P ⊆ Icc 1 (t^(r+1)) := fun p i => mem_Icc.mpr ⟨(hp p i).1.pos,(hp p i).2.1⟩
    simpa using card_le_card sb
  have upper := fullMoment129 kp Hp j N P pc (fun p i => ⟨(hp p i).1,(hp p i).2.1⟩) f
    (fun p i => (facts p (hp p i).1).1) (fun p i => (facts p (hp p i).1).2.1)
    (by positivity : 0 ≤ 1/((t^r:ℕ):ℝ)) (by
      intro p i x
      exact ((facts p (hp p i).1).2.2 x).trans
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hp p i).2.2.le)))
  have normal := pows129 (k := k) ht (show 1 ≤ r by omega)
  dsimp only at normal
  unfold H j at upper
  rw [normal] at upper
  have low : (E.card:ℝ) * δ^(2*k) ≤ (∑ n ∈ range N, (∑ p ∈ P, f p n)^(2*k)) := by
    have h := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (∑ p ∈ P, f p n)^(2*k))
      (show E ⊆ range N from filter_subset _ _) (fun i _ _ => by rw [pow_mul]; positivity)
    have lb : (∑ _n ∈ E, δ^(2*k)) ≤ _ := le_trans
      (sum_le_sum (fun n i => pow_le_pow_left₀ δp.le (mem_filter.mp i).2 (2*k))) h
    simpa using lb
  have cap := (le_div_iff₀ (by positivity : (0:ℝ) < (t:ℝ)^(k*(r-1)))).mp
    (show (E.card:ℝ) * δ^(2*k) ≤ _ from (low.trans upper).trans_eq (mul_div_assoc _ _ _).symm)
  have mult : ((N+j*H:ℕ):ℝ) ≤ (1+(j:ℝ))*N := by
    rw [add_mul (1:ℝ),one_mul]
    exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_left j HN) N
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ = (E.card:ℝ)*δ^(2*k)*t^(24*d^2-24*d) := by ring
    _ ≤ (E.card:ℝ)*δ^(2*k)*t^(k*(r-1)) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by exact_mod_cast ht) save) (by positivity)
    _ ≤ _ := cap
    _ ≤ _ := (mul_le_mul_of_nonneg_right mult (by positivity : 0 ≤ (k:ℝ)^(2*k)+1)).trans_eq (by ring)

/-- Uniform in the family of local tests. The small initial segment
has been allowed explicitly. -/
theorem scaleAll129 (d : ℕ) (dp : 0 < d) :
    ∃ C : ℝ, ∀ t N : ℕ, 1 ≤ t → t^(48*d^2+1) ≤ N →
      ∀ f : ℕ → ℤ → ℝ, (∀ p : ℕ, p.Prime →
        Function.Periodic (f p) (p:ℤ) ∧ (∑ n ∈ range p, f p n) = 0 ∧
        ∀ x, |f p x| ≤ 1/(p:ℝ)) →
      ∀ E ⊆ range N, (∀ n ∈ E, 10000*t^(24*d) ≤ n →
        1/200 ≤ ∑ p ∈ Nat.primesLE ((t^d)^12) \ Nat.primesLE ((t^d)^4), f p (n:ℤ)) →
      (E.card:ℝ) * (t:ℝ)^(24*d^2 - 24*d) ≤ C*N := by
  let I := Ico (4*d) (12*d)
  have ex (r : I) := oneBand129 dp (mem_Ico.mp r.property).1 (mem_Ico.mp r.property).2
  choose C ctx using ex
  refine ⟨10000 + ∑ r, C r, ?_⟩
  intro t N ht hn f facts E sub detect
  let s := 24*d^2 - 24*d
  let S := range (10000*t^(24*d))
  let G (r : I) := (range N).filter fun n : ℕ =>
    1 / (1600*(d:ℝ)) ≤ ∑ p ∈ Nat.primesLE (t^(r.val+1)) \ Nat.primesLE (t^r.val), f p n
  have cov : E ⊆ S ∪ univ.biUnion G := by
    intro n mn
    by_cases small : n < 10000*t^(24*d)
    · exact mem_union_left _ (mem_range.mpr small)
    obtain ⟨r,mr,hr⟩ := bands129 dp ht (fun p => f p n) (detect n mn (by omega))
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨⟨r,mr⟩,mem_univ _,mem_filter.mpr ⟨sub mn,hr⟩⟩)
  have cnt : E.card ≤ S.card + ∑ r, (G r).card :=
    (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have small : (S.card:ℝ)*t^s ≤ 10000*(N:ℝ) := by
    have h : S.card*t^s ≤ 10000*N := by
      unfold S
      rw [card_range,mul_assoc,← pow_add]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by omega) (scale129 dp)).trans hn)
    exact_mod_cast h
  have cnt' : (E.card:ℝ) ≤ S.card + ∑ r, ((G r).card:ℝ) := by exact_mod_cast cnt
  apply (mul_le_mul_of_nonneg_right cnt' (by positivity : 0 ≤ (t:ℝ)^s)).trans
  rw [add_mul,add_mul (10000:ℝ),sum_mul,sum_mul]
  exact add_le_add small (sum_le_sum fun r _ => (ctx r).2 t N ht hn f facts)

open Filter in
theorem asym129 (E : ℕ → Finset ℕ)
    (bound : ∀ d : ℕ, 0 < d → ∃ C : ℝ, ∀ᶠ t : ℕ in Filter.atTop, ∀ N : ℕ,
      t^(48*d^2+1) ≤ N → ((E N).card : ℝ)*(t:ℝ)^(24*d^2-24*d) ≤ C*N) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ N : ℕ in Filter.atTop,
      ((E N).card : ℝ) ≤ C * (N:ℝ)^((1:ℝ)/2 + ε) := by
  intro ε ep
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have dp : 0 < d := by exact_mod_cast (lt_trans (by positivity : 0 < 1/ε) hd)
  let A := 48*d^2+1
  let B := 24*d^2-24*d
  have ap : 0 < A := Nat.succ_pos _
  have exponent : 1 ≤ 1/2 + ε + (A:ℝ)⁻¹ * B := by
    rw [← sub_le_iff_le_add', ← div_eq_inv_mul, le_div_iff₀ (by positivity : (0:ℝ) < A)]
    have de := (div_lt_iff₀ ep).mp hd
    have d1 : 1 ≤ (d:ℝ) := by exact_mod_cast dp
    unfold A B
    rw [Nat.cast_sub (by nlinarith : 24*d ≤ 24*d^2)]
    push_cast
    linarith [mul_lt_mul_of_pos_right de (by positivity : (0:ℝ) < d)]
  obtain ⟨C,hC⟩ := bound d dp
  obtain ⟨K,hK⟩ := eventually_atTop.1 hC
  refine ⟨|C| * 2^B, ?_⟩
  filter_upwards [eventually_ge_atTop ((K+1)^A)] with N hN
  have np : 0 < N := lt_of_lt_of_le (by positivity) hN
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast np
  let x := (N:ℝ)^((A:ℝ)⁻¹)
  have xp : 0 ≤ x := Real.rpow_nonneg (by positivity) _
  have eq : x^A = N := Real.rpow_inv_natCast_pow (by positivity) ap.ne'
  let t := ⌊x⌋₊
  have large : K+1 ≤ t := by
    apply Nat.le_floor
    by_contra! h
    have lt := pow_lt_pow_left₀ h xp ap.ne'
    rw [eq] at lt
    exact hN.not_gt (by exact_mod_cast lt)
  have tp : 0 < t := by omega
  have tx : x ≤ 2*(t:ℝ) := by
    have t1 : 1 ≤ (t:ℝ) := by exact_mod_cast tp
    have h : x < t + (1:ℝ) := Nat.lt_floor_add_one x
    linarith
  have size : t^A ≤ N := by
    have h : (t:ℝ)^A ≤ (N:ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg t) (Nat.floor_le xp) A).trans_eq eq
    exact_mod_cast h
  have cmp : (N:ℝ) ≤ (N:ℝ)^(1/2 + ε) * (2*(t:ℝ))^B := by
    have h := Real.rpow_le_rpow_of_exponent_le n1 exponent
    rw [Real.rpow_one, Real.rpow_add (by positivity), Real.rpow_mul_natCast (by positivity)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp tx B) (by positivity))
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (t:ℝ)^B)).mp
  calc
    _ ≤ C*N := hK t (by omega) N size
    _ ≤ |C| * N := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * ((N:ℝ)^(1/2 + ε) * (2*(t:ℝ))^B) :=
      mul_le_mul_of_nonneg_left cmp (abs_nonneg _)
    _ = _ := by rw [mul_pow]; ring

-- Credit: @para1lel, with @ivillar for the Mertens estimate. The prime band and root
-- test are taken from the first reduction of this step, up to the end of root_test.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2610f9a249be96b46ce10e9102729849823848f8/reductions/oeis-a356756.R1.H1.R1.lean#L30-L488
open Finset Filter OMA.S_oeis_a356756

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/BalancedPrimes.balanced_primes.R1.H2.lean#L33-L220 (via LTS Wiki)
-- Mertens I by @ivillar, originally from PR #2471. Constants are written inline here.

namespace Mertens

open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over naturals of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) ≤
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- Mertens' first theorem with an explicit constant. -/
theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤
      (Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 1200000 in
/-- Eight applications of Mertens I give a prime band with enough reciprocal
mass for the second moment. The sum of 1/k for k from 5 to 12 exceeds 1.019. -/
theorem prime_band : ∀ᶠ t : ℕ in atTop,
    203/200 ≤ ∑ p ∈ Nat.primesLE (t^12) \ Nat.primesLE (t^4), (1:ℝ)/p := by
  have hlim : Tendsto (fun t : ℕ => Real.log t) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_ge_atTop
      (2000*(Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))))),
    eventually_ge_atTop 2] with t ht h2
  have ht' : 0 < Real.log t := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  let F (n : ℕ) := ∑ p ∈ Nat.primesLE (t^n), (1:ℝ)/p
  have mono (i j : ℕ) (h : i ≤ j) : Nat.primesLE (t^i) ⊆ Nat.primesLE (t^j) := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨h₁.trans (Nat.pow_le_pow_right (by omega) h), h₂⟩
  have step (k : ℕ) : (999/1000 : ℝ) / (k+1) ≤ F (k+1) - F k := by
    have h₀ := (abs_le.mp (abs_sum_log_div_sub_log_le_nat (t^k))).2
    have h₁ := (abs_le.mp (abs_sum_log_div_sub_log_le_nat (t^(k+1)))).1
    push_cast at h₀ h₁
    rw [Real.log_pow] at h₀ h₁
    push_cast at h₁
    have comp : ∑ p ∈ Nat.primesLE (t^(k+1)) \ Nat.primesLE (t^k), Real.log p / p ≤
        (k+1 : ℝ) * Real.log t * (F (k+1) - F k) := by
      unfold F
      rw [← sum_sdiff_eq_sub (mono k (k+1) (by omega)), mul_sum]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
      have bound := Real.log_le_log (show (0 : ℝ) < p by exact_mod_cast hprime.pos)
        (show (p : ℝ) ≤ (↑(t^(k+1) : ℕ) : ℝ) by exact_mod_cast hle)
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at bound
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right bound (by positivity)
    rw [sum_sdiff_eq_sub (mono k (k+1) (by omega))] at comp
    apply (div_le_iff₀ (by positivity : (0:ℝ) < k+1)).mpr
    apply le_of_mul_le_mul_left _ ht'
    linarith only [comp,ht,h₀,h₁]
  rw [sum_sdiff_eq_sub (mono 4 12 (by decide))]
  change (203/200 : ℝ) ≤ F 12 - F 4
  have h4 := step 4
  have h5 := step 5
  have h6 := step 6
  have h7 := step 7
  have h8 := step 8
  have h9 := step 9
  have h10 := step 10
  have h11 := step 11
  norm_num at h4 h5 h6 h7 h8 h9 h10 h11
  linarith only [h4,h5,h6,h7,h8,h9,h10,h11]

end Mertens
private lemma period_sum {d : ℕ} [NeZero d] (f : ZMod d → ℝ) :
    ∑ t ∈ range d, f t = ∑ x, f x := by
  refine sum_bij (fun t _ => (t : ZMod d)) (by simp) ?_ ?_ (by simp)
  · intro a ha b hb h
    exact (ZMod.natCast_eq_natCast_iff ..).mp h |>.eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
  · intro x _
    exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩

private lemma chunks {d : ℕ} [NeZero d] (f : ZMod d → ℝ) (N : ℕ) :
    ∑ t ∈ range N, f t = (N / d : ℕ) * (∑ x, f x) + ∑ t ∈ range (N % d), f t := by
  have hh (a b : ℕ) : ∑ t ∈ range (a + d*b), f t =
      (b : ℝ) * (∑ x, f x) + ∑ t ∈ range a, f t := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ, ← add_assoc, add_comm _ d, sum_range_add, period_sum]
      simp only [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_succ]
      rw [ih]; ring
  simpa only [Nat.mod_add_div] using hh (N % d) (N / d)


private lemma period_estimate {p : ℕ} [NeZero p] (f : ZMod p → ℝ) (a C : ℝ)
    (hf : ∀ x, 0 ≤ f x) (he : ∑ x, f x = p*a) (hc : p*a ≤ C) (n : ℕ) :
    n*a - C ≤ ∑ x ∈ range n, f x ∧ ∑ x ∈ range n, f x ≤ n*a + C := by
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_right
    (he ▸ show 0 ≤ ∑ x, f x from sum_nonneg fun x _ => hf x)
    (by exact_mod_cast NeZero.pos p : (0:ℝ) < p)
  have lo : 0 ≤ ∑ t ∈ range (n%p), f t := sum_nonneg fun _ _ => hf _
  have hi : ∑ t ∈ range (n%p), f t ≤ p*a := by
    rw [← he, ← period_sum]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mod_lt _ (NeZero.pos p)).le)
      fun _ _ _ => hf _
  have modle : (↑(n%p) : ℝ) ≤ p := by exact_mod_cast (Nat.mod_lt n (NeZero.pos p)).le
  have decomp : (↑(n%p) : ℝ) + p * ↑(n/p) = n := by exact_mod_cast Nat.mod_add_div n p
  rw [chunks, he]
  constructor <;> linarith only [lo, hi, hc, congrArg (· * a) decomp,
    mul_le_mul_of_nonneg_right modle ha, mul_nonneg (Nat.cast_nonneg (α := ℝ) (n%p)) ha]

private lemma product_bound {p q : ℕ} [NeZero p] [NeZero q] (hpq : p.Coprime q)
    (f : ZMod p → ℝ) (g : ZMod q → ℝ) (a b : ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (he : ∑ x, f x = p*a) (hd : ∑ x, g x = q*b)
    (hc : p*a ≤ 2) (hk : q*b ≤ 2) (n : ℕ) :
    ∑ t ∈ range n, f t * g t ≤ n*(a*b) + 4 := by
  let e := ZMod.chineseRemainder hpq
  let F : ZMod (p*q) → ℝ := fun x => f (e x).1 * g (e x).2
  have ht (t : ℕ) : f t * g t = F t := by simp [F, map_natCast]
  have hF : ∑ x, F x = (↑(p*q) : ℝ) * (a*b) := by
    rw [Fintype.sum_equiv e.toEquiv F (fun x => f x.1 * g x.2) (fun _ => rfl),
      Fintype.sum_prod_type, ← sum_mul_sum, he, hd, Nat.cast_mul]; ring
  simp_rw [ht]
  apply (period_estimate F (a*b) 4 (fun x => mul_nonneg (hf _) (hg _)) hF _ n).2
  rw [Nat.cast_mul, mul_mul_mul_comm]
  have hl : 0 ≤ q*b := hd ▸ show 0 ≤ ∑ x, g x from sum_nonneg fun x _ => hg x
  linarith [mul_le_mul_of_nonneg_right hc hl]

set_option maxHeartbeats 1000000 in
/-- The incomplete periods cost at most four per ordered pair. The same
bound works for arbitrary nonnegative weights of total mass at most two. -/
private theorem second_moment (n : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (f : (p : ℕ) → ZMod p → ℝ) (a : ℕ → ℝ) (B c : ℝ)
    (hB : 0 ≤ B) (hB' : B ≤ 2) (hc : 0 ≤ c)
    (h : ∀ p ∈ P, ∀ [NeZero p], (∀ x, 0 ≤ f p x ∧ f p x ≤ B) ∧
      (∑ x, f p x) = p*a p ∧ p*a p ≤ 2) :
    ∑ t ∈ range n, (c - ∑ p ∈ P, f p t)^2 ≤
      n*((c - ∑ p ∈ P, a p)^2 + B * ∑ p ∈ P, a p) + 4*P.card^2 + 4*c*P.card := by
  let F (t : ℕ) := ∑ p ∈ P, f p t
  let A := ∑ p ∈ P, a p
  have low : (n:ℝ)*A - 2*P.card ≤ ∑ t ∈ range n, F t := by
    unfold F A
    rw [sum_comm, mul_sum, mul_comm (2:ℝ), ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    apply sum_le_sum
    intro p hmem
    let : NeZero p := ⟨(hp p hmem).ne_zero⟩
    obtain ⟨hf,he,hc'⟩ := h p hmem
    exact (period_estimate _ _ _ (fun x => (hf x).1) he hc' n).1
  have pair (p : ℕ) (i : p ∈ P) (q : ℕ) (j : q ∈ P) :
      ∑ t ∈ range n, f p t * f q t ≤
        n*(a p*a q) + 4 + (if p = q then (n:ℝ)*B*a p else 0) := by
    let : NeZero p := ⟨(hp p i).ne_zero⟩
    let : NeZero q := ⟨(hp q j).ne_zero⟩
    obtain ⟨hf,he,hp'⟩ := h p i
    split
    · subst q
      have hu := (period_estimate _ _ _ (fun x => (hf x).1) he hp' n).2
      calc
        _ ≤ ∑ t ∈ range n, B * f p t := sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_right (hf _).2 (hf _).1
        _ ≤ B*(n*a p+2) := by rw [← mul_sum]; gcongr
        _ ≤ _ := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (mul_self_nonneg (a p))]
    · rename_i hne
      obtain ⟨hg,hd,hq'⟩ := h q j
      rw [add_zero]
      exact product_bound ((Nat.coprime_primes (hp p i) (hp q j)).mpr hne)
        (f p) (f q) _ _ (fun x => (hf x).1) (fun x => (hg x).1) he hd hp' hq' n
  have high : ∑ t ∈ range n, F t ^ 2 ≤ n*(A*A) + 4*P.card^2 + n*B*A := by
    unfold F A
    simp_rw [sq (∑ p ∈ P, f p _), sum_mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ p ∈ P, ∑ q ∈ P, (n*(a p*a q) + 4 +
          (if p = q then (n:ℝ)*B*a p else 0)) := by
        refine sum_le_sum fun p i => ?_
        rw [sum_comm]; exact sum_le_sum (pair p i)
      _ = _ := by
        simp only [sum_add_distrib, sum_ite_eq, sum_const, nsmul_eq_mul]
        rw [sum_congr rfl (show ∀ p ∈ P, (if p ∈ P then n*B*a p else 0) =
          n*B*a p from fun p i => if_pos i)]
        simp only [← mul_sum, ← sum_mul]
        ring
  change ∑ t ∈ range n, (c - F t)^2 ≤ _
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, ← mul_sum]
  unfold A at low high
  linarith only [high, mul_le_mul_of_nonneg_left low hc]

/- Index t represents x=t+1. For fixed p the graph a=-((t+1)^2+(t+1)) has
one point over each t and at most two over any parameter a. -/
private lemma roots_bounds (p : ℕ) (hp : p.Prime) (a : ZMod p) :
    0 ≤ (∑ t ∈ range p, if a = -(((t : ZMod p)+1)^2+((t : ZMod p)+1)) then (1:ℝ) else 0) ∧
      (∑ t ∈ range p, if a = -(((t : ZMod p)+1)^2+((t : ZMod p)+1)) then (1:ℝ) else 0) ≤ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨sum_nonneg fun _ _ => by split <;> simp, ?_⟩
  rw [period_sum (fun t : ZMod p => if a = -((t+1)^2+(t+1)) then (1:ℝ) else 0), ← sum_filter,
    sum_const, nsmul_eq_mul, mul_one]
  let R := univ.filter (fun t : ZMod p => a = -((t+1)^2+(t+1)))
  change (R.card : ℝ) ≤ 2
  suffices R.card ≤ 2 by exact_mod_cast this
  rcases R.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  apply le_trans _ (card_le_two (a := x) (b := -3-x))
  apply card_le_card
  intro y hy
  have h := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
  have h' : (y-x)*(y+x+3) = 0 := by linear_combination h
  simp only [mem_insert, mem_singleton]
  rcases mul_eq_zero.mp h' with h₁|h₂
  · exact .inl (sub_eq_zero.mp h₁)
  · right; linear_combination h₂

private lemma sum_roots (p : ℕ) [NeZero p] :
    ∑ a : ZMod p,
      (∑ t ∈ range p, if a = -(((t : ZMod p)+1)^2+((t : ZMod p)+1)) then (1:ℝ) else 0) = p := by
  rw [sum_comm]
  simp

private lemma prime_positions (m : ℕ) : primeCount m =
    ((range m).filter fun t => ((t+1)^2+(t+1)+m).Prime).card := by
  symm
  refine card_bij (fun t _ => t+1) ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter,mem_range] at ht
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), ht.2⟩
  · intro t _ u _ h; omega
  · intro x hx
    simp only [mem_filter,mem_Icc] at hx
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    exact ⟨t,mem_filter.mpr ⟨mem_range.mpr (by omega),hx.2⟩,rfl⟩

set_option maxHeartbeats 1200000 in
/-- A majority of prime values forces the sum of local root densities below
1.01 on *every* collection of at most √m/100 primes. Their product need
not be small. Apply the moment bound at one plus the mean (Cantelli). -/
theorem root_test {m : ℕ} (hm : 0 < m) (hgood : m ≤ 2 * primeCount m)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ m) (hsize : 10000*P.card^2 ≤ m) :
    ∑ p ∈ P,
      (∑ t ∈ range p, if (m : ZMod p) = -(((t : ZMod p)+1)^2+((t : ZMod p)+1)) then (1:ℝ) else 0) / p ≤
        101/100 := by
  let f (p : ℕ) (x : ZMod p) := if (m : ZMod p) = -((x+1)^2+(x+1)) then (1:ℝ) else 0
  let a (p : ℕ) :=
    (∑ t ∈ range p, if (m : ZMod p) = -(((t : ZMod p)+1)^2+((t : ZMod p)+1)) then (1:ℝ) else 0) / p
  let A := ∑ p ∈ P, a p
  have ha : 0 ≤ A := sum_nonneg fun p i => div_nonneg
    (roots_bounds p (hp p i).1 _).1 (by positivity)
  have up := second_moment m P (fun p i => (hp p i).1) f a 1 (A+1) (by norm_num)
    (by norm_num) (by positivity) (by
      intro p i hne
      have he : (p:ℝ)*a p =
          (∑ t ∈ range p,
            if (m : ZMod p) = -(((t : ZMod p)+1)^2+((t : ZMod p)+1)) then (1:ℝ) else 0) :=
        mul_div_cancel₀ _ (by exact_mod_cast hne.out)
      refine ⟨fun x => ?_, ?_, he.le.trans (roots_bounds p (hp p i).1 _).2⟩
      · unfold f; split <;> norm_num
      · rw [he]; exact (period_sum (f p)).symm)
  let E := (range m).filter fun t => ((t+1)^2+(t+1)+m).Prime
  have low : E.card * (A+1)^2 ≤ ∑ t ∈ range m, (A+1 - ∑ p ∈ P, f p t)^2 := by
    have sub : E ⊆ range m := filter_subset _ _
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _)
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun t ht => ?_
    have hq := (mem_filter.mp ht).2
    have hz : ∑ p ∈ P, f p t = 0 := by
      apply sum_eq_zero
      intro p i
      apply if_neg
      intro he
      have hd : p ∣ (t+1)^2+(t+1)+m := by
        apply (ZMod.natCast_eq_zero_iff _ p).mp
        push_cast
        rw [he]; ring
      have eq := (Nat.prime_dvd_prime_iff_eq (hp p i).1 hq).mp hd
      have := (hp p i).2
      omega
    rw [hz,sub_zero]
  have ec : (m:ℝ) ≤ 2*E.card := by rw [prime_positions] at hgood; exact_mod_cast hgood
  have full : (m:ℝ)*(A+1)^2 ≤ 2*(m*((A+1-A)^2 + 1*A) + 4*P.card^2 + 4*(A+1)*P.card) := by
    linarith only [low,up,mul_le_mul_of_nonneg_right ec (sq_nonneg (A+1))]
  have hs : 10000*(P.card:ℝ)^2 ≤ m := by exact_mod_cast hsize
  have hs' : 10000*(P.card:ℝ) ≤ m := by
    exact_mod_cast (show 10000*P.card ≤ m from le_trans
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) P.card)) hsize)
  change A ≤ 101/100
  by_contra! h
  have mm : (0:ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < (m:ℝ)*(A+1)*(A-101/100) := by exact mul_pos (by positivity) (by linarith)
  linarith only [full,hs,mul_le_mul_of_nonneg_right hs' (show 0 ≤ A+1 by positivity),
    hpos, mul_nonneg mm.le ha, mm]


/-- Uniform power saving for every collection passing the local tests. -/
theorem sparse129 (E : ℕ → Finset ℕ) (sub : ∀ N, E N ⊆ range N)
    (test : ∀ N, ∀ m ∈ E N, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ m) →
      10000*P.card^2 ≤ m → ∑ p ∈ P, (∑ y ∈ range p, if (m:ZMod p) = -(((y:ZMod p)+1)^2+((y:ZMod p)+1)) then (1:ℝ) else 0) / p ≤ 101/100) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      ((E N).card : ℝ) ≤ C * (N:ℝ)^((1:ℝ)/2 + ε) := by
  let roots (p : ℕ) (m : ZMod p) : ℝ :=
    ∑ y ∈ range p, if m = -(((y:ZMod p)+1)^2+((y:ZMod p)+1)) then (1:ℝ) else 0
  let bias129 (p : ℕ) (x : ℤ) := (1-roots p x)/p
  have biasFacts129 (p : ℕ) (pr : p.Prime) :
      Function.Periodic (bias129 p) (p:ℤ) ∧ (∑ n ∈ range p, bias129 p n) = 0 ∧
        ∀ x, |bias129 p x| ≤ 1/(p:ℝ) := by
    let : NeZero p := ⟨pr.ne_zero⟩
    refine ⟨?_,?_,?_⟩
    · intro x
      simp [bias129]
    · unfold bias129
      simp only [Int.cast_natCast, ← sum_div, sum_sub_distrib, sum_const, card_range,
        nsmul_eq_mul, mul_one]
      rw [period_sum (roots p), sum_roots, sub_self, zero_div]
    · intro x
      obtain ⟨lo,hi⟩ := roots_bounds p pr x
      unfold bias129
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)
  apply asym129
  intro d dp
  obtain ⟨C,c⟩ := scaleAll129 d dp
  refine ⟨C,?_⟩
  have large : Tendsto (fun t : ℕ => t^d) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_self_pow dp.ne' t) tendsto_id
  filter_upwards [large.eventually Mertens.prime_band, eventually_ge_atTop 1] with t band ht
  intro N hn
  apply c t N ht hn bias129 biasFacts129 (E N) (sub N)
  intro m mem big
  let P := Nat.primesLE ((t^d)^12) \ Nat.primesLE ((t^d)^4)
  have size : 10000*((t^d)^12)^2 = 10000*t^(24*d) := by
    rw [← pow_mul,← pow_mul,show d * (12 * 2) = 24 * d by ring]
  have lt : (t^d)^12 ≤ m := by
    have bd := (show 10000*((t^d)^12)^2 ≤ m by rwa [size])
    have sq := Nat.le_self_pow (by decide : 2 ≠ 0) ((t^d)^12)
    omega
  have hp (p) (i : p ∈ P) : p.Prime ∧ p ≤ (t^d)^12 :=
    (Nat.mem_primesLE.mp (mem_sdiff.mp i).1).symm
  have pc : P.card ≤ (t^d)^12 := by
    have sb : P ⊆ Icc 1 ((t^d)^12) := fun p i => mem_Icc.mpr ⟨(hp p i).1.pos,(hp p i).2⟩
    simpa using card_le_card sb
  have cert := test N m mem P (fun p i => ⟨(hp p i).1,(hp p i).2.trans lt⟩)
    ((Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left pc 2)).trans (size.le.trans big))
  change 203/200 ≤ ∑ p ∈ P, (1:ℝ)/p at band
  change 1/200 ≤ ∑ p ∈ P, bias129 p m
  simp only [bias129,Int.cast_natCast,sub_div,sum_sub_distrib]
  linarith only [cert,band]

theorem nearRoot129 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      (((range N).filter (fun m => 0 < m ∧ m ≤ 2*primeCount m)).card : ℝ) ≤
        C * (N:ℝ)^((1:ℝ)/2 + ε) := by
  refine sparse129 (fun N => (range N).filter (fun m => 0 < m ∧ m ≤ 2*primeCount m))
    (fun N => filter_subset _ _) ?_
  intro N m hm
  obtain ⟨_,pos,ma⟩ := mem_filter.mp hm
  exact root_test pos ma

open Filter in
theorem rare129 (E : ℕ → Finset ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ N : ℕ in Filter.atTop,
      ((E N).card : ℝ) ≤ C * (N:ℝ)^((1:ℝ)/2 + ε)) :
    ∀ᶠ N : ℕ in Filter.atTop, (E N).card^4 < N^3 := by
  obtain ⟨C,hC⟩ := h (1/8) (by norm_num)
  obtain ⟨K,hK⟩ := exists_nat_gt (C^8)
  filter_upwards [hC,eventually_ge_atTop K] with N hN hn
  have large : C^8 < (N:ℝ) := hK.trans_le (by exact_mod_cast hn)
  have np : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) large
  have e : ((N:ℝ)^((1:ℝ)/2 + 1/8))^8 = (N:ℝ)^5 := by
    rw [← Real.rpow_mul_natCast np.le,
      show ((1:ℝ)/2 + 1/8) * ↑(8:ℕ) = ↑(5:ℕ) by norm_num,Real.rpow_natCast]
  have lt : (((E N).card:ℝ)^4)^2 < ((N:ℝ)^3)^2 := by
    calc
      _ = ((E N).card:ℝ)^8 := by ring
      _ ≤ (C * (N:ℝ)^((1:ℝ)/2 + 1/8))^8 := pow_le_pow_left₀ (by positivity) hN 8
      _ = C^8 * (N:ℝ)^5 := by rw [mul_pow,e]
      _ < (N:ℝ) * (N:ℝ)^5 := mul_lt_mul_of_pos_right large (by positivity)
      _ = _ := by ring
  exact_mod_cast lt_of_pow_lt_pow_left₀ 2 (by positivity) lt

open Filter in
theorem detect129 (E : ℕ → Finset ℕ) (F : ℕ → ℝ)
    (rare : ∀ᶠ N : ℕ in Filter.atTop, (E N).card^4 < N^3)
    (ave : ∃ᶠ N : ℕ in Filter.atTop,
      (N:ℝ)^3 * (∑ m ∈ E N, F m ^ (N * Nat.clog 2 N))^4 ≤ ((E N).card:ℝ)^4)
    (pos : ∀ m, 0 ≤ F m) (m : ℕ) (mem : ∀ᶠ N : ℕ in Filter.atTop, m ∈ E N) :
    F m < 1 := by
  obtain ⟨N,hN,small,hm⟩ := (ave.and_eventually (rare.and mem)).exists
  by_contra! h
  have low : 1 ≤ ∑ j ∈ E N, F j ^ (N * Nat.clog 2 N) := by
    exact (one_le_pow₀ h).trans (single_le_sum (fun j _ => pow_nonneg (pos j) _) hm)
  have lt : ((E N).card:ℝ)^4 < (N:ℝ)^3 := by exact_mod_cast small
  exact lt.not_ge ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ low)).trans hN)

-- Each ratio is at most 1/(1+1/N). Bernoulli gives decay by at
-- least a factor of two for each block of N powers, even when g m = 0.
open Filter in
theorem converse129 (E : ℕ → Finset ℕ) (g : ℕ → ℕ)
    (sub : ∀ N, E N ⊆ range N) (low : ∀ N, ∀ m ∈ E N, g m < m) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (N:ℝ)^3 * (∑ m ∈ E N, ((g m:ℝ) / m) ^ (N * Nat.clog 2 N))^4 ≤
        ((E N).card:ℝ)^4 := by
  refine eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
  have one : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have np : 0 < (N:ℝ) := zero_lt_one.trans_le one
  have bern : (2:ℝ) ≤ (1+1/(N:ℝ))^N := by
    have b := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(N:ℝ) by
      exact le_trans (by norm_num) (by positivity : (0:ℝ) ≤ 1/N)) N
    rwa [mul_one_div, div_self np.ne', one_add_one_eq_two] at b
  have cap : (N:ℝ) ≤ (2:ℝ)^Nat.clog 2 N :=
    by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) N
  have term (m : ℕ) (hm : m ∈ E N) :
      (N:ℝ) * ((g m:ℝ)/m)^(N * Nat.clog 2 N) ≤ 1 := by
    have lt := low N m hm
    have mn := mem_range.mp (sub N hm)
    have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have gap : (g m:ℝ) + 1 ≤ m := by exact_mod_cast lt
    have extra : (g m:ℝ) / N ≤ 1 := (div_le_one np).mpr
      (by exact_mod_cast (lt.trans mn).le)
    have ratio : (1+1/(N:ℝ)) * ((g m:ℝ)/m) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one mp, add_mul, one_mul, one_div, inv_mul_eq_div]
      exact (add_le_add_right extra _).trans gap
    have half : (2:ℝ) * ((g m:ℝ)/m)^N ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right bern (by positivity : 0 ≤ ((g m:ℝ)/m)^N)).trans ?_
      rw [← mul_pow]
      exact pow_le_one₀ (by positivity) ratio
    refine (mul_le_mul_of_nonneg_right cap (by positivity :
      0 ≤ ((g m:ℝ)/m)^(N * Nat.clog 2 N))).trans ?_
    rw [pow_mul, ← mul_pow]
    exact pow_le_one₀ (by positivity) half
  let S := ∑ m ∈ E N, ((g m:ℝ)/m)^(N * Nat.clog 2 N)
  have bound : (N:ℝ)*S ≤ ((E N).card:ℝ) := by
    unfold S
    rw [mul_sum]
    exact (sum_le_sum term).trans (by rw [sum_const, nsmul_eq_mul, mul_one])
  have sn : 0 ≤ S := by unfold S; positivity
  calc
    _ ≤ (N:ℝ)^4 * S^4 := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one (by decide : 3 ≤ 4)) (by positivity)
    _ = ((N:ℝ)*S)^4 := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) bound 4

/-- For these x, allowing every possible prime divisor through m is
enough. This converts the final moment to a pure coprimality statistic. -/
theorem mask129 {m : ℕ} (hm : 1 < m) :
    ((Icc 1 m).filter fun x => (x^2+x+m).Coprime m.factorial).card = primeCount m := by
  unfold primeCount
  congr 1
  apply filter_congr
  intro x mem
  obtain ⟨lx,hx⟩ := mem_Icc.mp mem
  have large : m < x^2+x+m := by omega
  rw [Nat.coprime_factorial_iff (by omega : x^2+x+m ≠ 1)]
  constructor
  · intro l
    by_contra hp
    have e := Nat.minFac_sq_le_self (by omega : 0 < x^2+x+m) hp
    nlinarith [Nat.pow_le_pow_left (show m+1 ≤ (x^2+x+m).minFac from l) 2,
      Nat.pow_le_pow_left hx 2]
  · intro hp
    rwa [hp.minFac_eq]

open scoped Classical

/-- Uniform sparsity for families that pass the local root tests.
Theorem sparse129 proves this hypothesis. -/
def H1 : Prop :=
  ∀ E : ℕ → Finset ℕ, (∀ N, E N ⊆ range N) →
    (∀ N, ∀ m ∈ E N, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ m) →
      10000*P.card^2 ≤ m →
        ∑ p ∈ P, (∑ y ∈ range p, if (m:ZMod p) = -(((y:ZMod p)+1)^2+((y:ZMod p)+1))
          then (1:ℝ) else 0) / p ≤ 101/100) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      ((E N).card : ℝ) ≤ C * (N:ℝ)^((1:ℝ)/2 + ε)

/-- The remaining open estimate. Average a high power of the
coprimality survival ratio over the sparse parameters. -/
def H2 : Prop :=
  let E (N : ℕ) := (range N).filter fun m : ℕ =>
    377 < m ∧ m.Prime ∧
    (∀ W ∈ Icc 1 m, 2*W^2 ≤ m →
      W ≤ 2*((range W).filter fun x => (x^2+x+m%W).Coprime W).card) ∧
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ m) → 10000*P.card^2 ≤ m →
      ∑ p ∈ P, (∑ y ∈ range p, if (m:ZMod p) = -(((y:ZMod p)+1)^2+((y:ZMod p)+1))
        then (1:ℝ) else 0) / p ≤ 101/100
  let g (m : ℕ) := 2*((Icc 1 m).filter fun x => (x^2+x+m).Coprime m.factorial).card
  ∃ᶠ N : ℕ in atTop,
    (N:ℝ)^3 * (∑ m ∈ E N, ((g m:ℝ) / m) ^ (N * Nat.clog 2 N))^4 ≤ ((E N).card:ℝ)^4

theorem done129 : H1 := sparse129

theorem final129 (sparse : H1) (average : H2) :
    ∀ m : ℕ, 377 < m → m.Prime →
      (∀ W ∈ Icc 1 m, 2*W^2 ≤ m →
        W ≤ 2*((range W).filter fun x => (x^2+x+m%W).Coprime W).card) → 2*primeCount m < m := by
  let E (N : ℕ) := (range N).filter fun m : ℕ =>
    377 < m ∧ m.Prime ∧
    (∀ W ∈ Icc 1 m, 2*W^2 ≤ m →
      W ≤ 2*((range W).filter fun x => (x^2+x+m%W).Coprime W).card) ∧
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ m) → 10000*P.card^2 ≤ m →
      ∑ p ∈ P, (∑ y ∈ range p, if (m:ZMod p) = -(((y:ZMod p)+1)^2+((y:ZMod p)+1))
        then (1:ℝ) else 0) / p ≤ 101/100
  let g (m : ℕ) := 2*((Icc 1 m).filter fun x => (x^2+x+m).Coprime m.factorial).card
  have small := sparse E (fun N => filter_subset _ _)
    (fun N m h => (mem_filter.mp h).2.2.2.2)
  intro m big pr wheel
  by_contra! h
  have pos : 0 < m := by omega
  have occurs : ∀ᶠ N : ℕ in atTop, m ∈ E N := by
    filter_upwards [eventually_gt_atTop m] with N hN
    exact mem_filter.mpr ⟨mem_range.mpr hN,big,pr,wheel,root_test pos h⟩
  have low := detect129 E (fun m => (g m:ℝ) / m) (rare129 E small) average
    (by intro;positivity) m occurs
  have eq : g m = 2*primeCount m := by unfold g;rw [mask129 (by omega)]
  rw [eq,div_lt_one (by positivity)] at low
  exact h.not_gt (by exact_mod_cast low)

theorem reverse129 (exclusion :
    ∀ m : ℕ, 377 < m → m.Prime →
      (∀ W ∈ Icc 1 m, 2*W^2 ≤ m →
        W ≤ 2*((range W).filter fun x => (x^2+x+m%W).Coprime W).card) → 2*primeCount m < m) : H2 := by
  let E (N : ℕ) := (range N).filter fun m : ℕ =>
    377 < m ∧ m.Prime ∧
    (∀ W ∈ Icc 1 m, 2*W^2 ≤ m →
      W ≤ 2*((range W).filter fun x => (x^2+x+m%W).Coprime W).card) ∧
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ m) → 10000*P.card^2 ≤ m →
      ∑ p ∈ P, (∑ y ∈ range p, if (m:ZMod p) = -(((y:ZMod p)+1)^2+((y:ZMod p)+1))
        then (1:ℝ) else 0) / p ≤ 101/100
  let g (m : ℕ) := 2*((Icc 1 m).filter fun x => (x^2+x+m).Coprime m.factorial).card
  have low (N) (m) (mem : m ∈ E N) : g m < m := by
    obtain ⟨_,big,pr,wheel,_⟩ := mem_filter.mp mem
    unfold g
    rw [mask129 (by omega)]
    exact exclusion m big pr wheel
  exact (converse129 E g (fun N => filter_subset _ _) low).frequently

theorem main : H1 → H2 → OMA.R_oeis_a356756_R1.H1 := by
  exact final129

end OMA.R_oeis_a356756_R1_H1_R2
