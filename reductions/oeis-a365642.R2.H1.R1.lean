import OMAReductions.R_oeis_a365642_R2

-- Reduction oeis-a365642.R2.H1.R1 of step oeis-a365642.R2.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a365642_R2_H1_R1

/-!
## A finite lower bound from divisor counts of adjacent sums

Take the first N² steps. For N < d ≤ 2N let f(d) count steps at which
d divides the sum of the latest two terms. Let A count the values in
[1,2N] already seen by the end of those steps.

If d has yet to appear, each such step must produce a new value below d.
The injection in charge_all even works for a different missing divisor
at every step. Consequently the missing d contribute at most NA to the
total number of hits. Cauchy–Schwarz on the attained d then gives

    (∑ f(d))² ≤ 2 A (∑ f(d)² + 2 N³).

H1 asks for a positive average number of divisors in this interval
per adjacent sum at arbitrarily large scales. H2 bounds the count of
shared divisors over distinct ordered pairs of steps. Both estimates
remain open. Double counting converts the latter to a second moment
with a diagonal contribution of at most N³. Their combination already
yields the required fraction by term N²+2 at those scales.

An unconditional bound comes from parity. Each three-step block contains
an even sum, so 2^j has appeared within 3·2^j steps. Thus the count up to
M is at least 1 + floor(log₂ M) after 3M steps, for every M ≥ 1.

The initial existence and list-shape arguments adapt the parent lemma
OMA.R_oeis_a365642_R2.history by @erubboli, which credits @mjkang-estrella.
-/

open OMA.S_oeis_a365642 Finset
open scoped Classical

/-- The greedy extension exists and is no larger than any unused eligible value. -/
lemma extend (x y : ℕ) (t : List ℕ) (hp : 0 < x) (hq : 0 < y) :
    ∃ z, step (x::y::t) = z :: x :: y :: t ∧ 0 < z ∧ z ∉ x::y::t ∧
      z.primeFactors ⊆ (x+y).primeFactors ∧
      ∀ d : ℕ, 0 < d → d.primeFactors ⊆ (x+y).primeFactors → d ∉ x::y::t → z ≤ d := by
  let l := x :: y :: t
  let A := {k : ℕ | 0 < k ∧ k.primeFactors ⊆ (x+y).primeFactors ∧ k ∉ l}
  have big : l.sum < (x+y)^(l.sum+1) := by
    have b := Nat.lt_two_pow_self (n:=l.sum+1)
    exact lt_trans (by omega : l.sum < l.sum+1)
      (b.trans_le (Nat.pow_le_pow_left (by omega : 2 ≤ x+y) _))
  have h : A.Nonempty := by
    refine ⟨(x+y)^(l.sum+1), by omega, ?_, fun hm => big.not_ge (List.le_sum_of_mem hm)⟩
    rw [Nat.primeFactors_pow _ (by omega)]
  have a := Nat.sInf_mem h
  exact ⟨sInf A,rfl,a.1,a.2.2,a.2.1,fun _ u v w => Nat.sInf_le (show _ ∈ A from ⟨u,v,w⟩)⟩

lemma shape (n : ℕ) :
    ∃ x y t, lst n = x :: y :: t ∧ 0 < x ∧ 0 < y := by
  induction n with
  | zero => exact ⟨2,1,[],rfl,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨x,y,t,h,hp,hq⟩ := ih
    obtain ⟨z,hz,hh,_⟩ := extend x y t hp hq
    exact ⟨z,x,y::t,by rw [lst,h,hz],hh,hp⟩

lemma fresh (n : ℕ) :
    lst (n+1) = (lst (n+1)).headD 0 :: lst n ∧
    0 < (lst (n+1)).headD 0 ∧ (lst (n+1)).headD 0 ∉ lst n := by
  obtain ⟨x,y,t,h,hp,hq⟩ := shape n
  obtain ⟨z,hz,hh,hf,_⟩ := extend x y t hp hq
  rw [lst,h,hz]
  exact ⟨rfl,hh,hf⟩

lemma persist {i j d : ℕ} (h : i ≤ j) (w : d ∈ lst i) : d ∈ lst j := by
  induction j,h using Nat.le_induction with
  | base => exact w
  | succ j _ ih => rw [(fresh j).1];exact List.mem_cons_of_mem _ ih

lemma seen_next (n : ℕ) : (lst (n+1)).headD 0 ∈ lst (n+1) := by
  exact (fresh n).1.symm ▸ List.mem_cons_self (a:=(lst (n+1)).headD 0) (l:=lst n)

lemma heads_inj : Function.Injective (fun n : ℕ => (lst (n+1)).headD 0) := by
  intro i j eq
  change (lst (i+1)).headD 0 = (lst (j+1)).headD 0 at eq
  rcases lt_trichotomy i j with h|h|h
  · exact ((fresh j).2.2 (eq ▸ persist h (seen_next i))).elim
  · exact h
  · exact ((fresh i).2.2 (eq.symm ▸ persist h (seen_next j))).elim

/-- An eligible term still absent at the end of the window forces a strictly smaller choice. -/
lemma greedy_bound {d n K : ℕ} (hd : 0 < d) (hn : n < K) (miss : d ∉ lst K)
    (hit : ∃ x y t, lst n = x::y::t ∧ d.primeFactors ⊆ (x+y).primeFactors) : (lst (n+1)).headD 0 < d := by
  obtain ⟨x,y,t,eq,hdiv⟩ := hit
  obtain ⟨x',y',t',e,hx,hy⟩ := shape n
  rw [eq] at e
  simp only [List.cons.injEq] at e
  rcases e with ⟨rfl,rfl,rfl⟩
  have h : d ∉ x::y::t := fun h => miss (persist hn.le (eq.symm ▸ h))
  obtain ⟨z,hz,_,_,_,u⟩ := extend x y t hx hy
  have le := u d hd hdiv h
  have ne : z ≠ d := by
    rintro rfl
    exact miss (persist hn (by rw [lst,eq,hz];simp))
  rw [lst,eq,hz]
  exact lt_of_le_of_ne le ne

lemma charge {d n K : ℕ} (hd : 0 < d) (hn : n < K) (miss : d ∉ lst K)
    (hit : ∃ x y t, lst n = x::y::t ∧ d ∣ x+y) : (lst (n+1)).headD 0 < d := by
  obtain ⟨x,y,t,eq,hdiv⟩ := hit
  obtain ⟨x',y',t',e,hx,hy⟩ := shape n
  rw [eq] at e
  simp only [List.cons.injEq] at e
  rcases e with ⟨rfl,rfl,rfl⟩
  exact greedy_bound hd hn miss ⟨x,y,t,eq,Nat.primeFactors_mono hdiv (by omega)⟩

/-- If the first two sums are odd, the two new terms are odd and their sum is even. -/
lemma even_sum (i : ℕ) :
    ∃ n ∈ Ico i (i+3), ∃ x y t, lst n = x::y::t ∧ 2 ∣ x+y := by
  obtain ⟨x,y,t,h,hp,hq⟩ := shape i
  by_cases p : 2 ∣ x+y
  · exact ⟨i,mem_Ico.mpr (by omega),x,y,t,h,p⟩
  obtain ⟨z,hz,hz',_,sz,_⟩ := extend x y t hp hq
  have e : lst (i+1) = z::x::y::t := by rw [lst,h,hz]
  by_cases b : 2 ∣ z+x
  · exact ⟨i+1,mem_Ico.mpr (by omega),z,x,y::t,e,b⟩
  obtain ⟨w,hw,hw',_,sw,_⟩ := extend z x (y::t) hz' hp
  have nz : ¬ 2 ∣ z := fun a => p (Nat.mem_primeFactors.mp (sz
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,a,hz'.ne'⟩))).2.1
  have nw : ¬ 2 ∣ w := fun a => b (Nat.mem_primeFactors.mp (sw
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,a,hw'.ne'⟩))).2.1
  exact ⟨i+1+1,mem_Ico.mpr (by omega),w,z,x::y::t,by rw [lst,e,hw],by omega⟩

/-- Even sums at distinct times in disjoint blocks would exhaust the smaller available terms. -/
lemma power_two (j K : ℕ) (hK : 3*2^j ≤ K) : 2^j ∈ lst K := by
  by_cases a : j=0
  · subst j
    exact persist (Nat.zero_le K) (by simp [lst])
  by_contra h
  choose g hg he using fun i => even_sum (3*i)
  have v (i : ℕ) : 3*i ≤ g i ∧ g i < 3*i+3 := mem_Ico.mp (hg i)
  have gi : Function.Injective g := by
    intro i k e
    have := v i
    have := v k
    omega
  have s : (range (2^j)).card ≤ (Ico 1 (2^j)).card := by
    apply card_le_card_of_injOn (fun i => (lst (g i+1)).headD 0)
    · intro i hi
      have ii := mem_range.mp hi
      have u := v i
      obtain ⟨x,y,t,e,div⟩ := he i
      obtain ⟨x',y',t',e',px,py⟩ := shape (g i)
      rw [e] at e'
      simp only [List.cons.injEq] at e'
      rcases e' with ⟨rfl,rfl,rfl⟩
      refine mem_Ico.mpr ⟨(fresh _).2.1,greedy_bound (by positivity) (by omega) h
        ⟨x,y,t,e,?_⟩⟩
      rw [Nat.primeFactors_pow _ a]
      exact Nat.primeFactors_mono div (by omega)
    · exact (heads_inj.comp gi).injOn
  rw [card_range,Nat.card_Ico] at s
  have p : 0 < (2:ℕ)^j := by positivity
  omega

/-- A logarithmic prefix bound with an explicit time horizon. -/
lemma log_count (N K : ℕ) (p : 0 < N) (h : 3*N ≤ K) :
    Nat.log 2 N + 1 ≤ ((Icc 1 N).filter fun x => x ∈ lst K).card := by
  rw [←card_range (Nat.log 2 N + 1)]
  apply card_le_card_of_injOn (fun j => 2^j)
  · intro j hj
    have v : 2^j ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show j ≤ Nat.log 2 N from Nat.le_of_lt_succ (mem_range.mp hj))).trans (Nat.pow_log_le_self _ p.ne')
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact Nat.one_le_pow _ _ (by decide),v⟩,power_two j K (by omega)⟩
  · exact (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective.injOn

/-- Assign times witnessing any missing divisor to distinct small attained values. -/
lemma charge_all (N K : ℕ) (s : Finset ℕ) (sub : s ⊆ range K)
    (miss : ∀ i ∈ s, ∃ d ∈ Icc 1 N, (d ∉ lst K) ∧
      ∃ x y t, lst i = x::y::t ∧ d ∣ x+y) :
    s.card ≤ ((Icc 1 N).filter fun x => x ∈ lst K).card := by
  apply card_le_card_of_injOn (fun i => (lst (i+1)).headD 0)
  · intro i hi
    obtain ⟨d,h,m,w⟩ := miss i hi
    obtain ⟨a,b⟩ := mem_Icc.mp h
    have l := mem_range.mp (sub hi)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(fresh i).2.1,(charge a l m w).le.trans b⟩,
      persist l (seen_next i)⟩
  · exact heads_inj.injOn

lemma missing_count {d N K : ℕ} (w : d ∈ Icc 1 N) (m : d ∉ lst K) :
    ((range K).filter (fun i => ∃ x y t, lst i = x::y::t ∧ d ∣ x+y)).card ≤
      ((Icc 1 N).filter fun x => x ∈ lst K).card :=
  charge_all N K _ (filter_subset _ _) fun _ h => ⟨d,w,m,(mem_filter.mp h).2⟩

lemma cs (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ s, f d)^2 ≤ (s.card : ℝ) * (∑ d ∈ s, (f d)^2) := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => 1) f

/-- Bound the contribution of the attained and missing moduli separately. -/
lemma moment_bound (N K : ℕ) (f : ℕ → ℝ)
    (cap : ∀ d ∈ Ioc N (2*N), (d ∉ lst K) →
      f d ≤ ((Icc 1 (2*N)).filter fun x => x ∈ lst K).card)
    (nn : ∀ d, 0 ≤ f d) :
    (∑ d ∈ Ioc N (2*N), f d)^2 ≤
      2 * (((Icc 1 (2*N)).filter fun x => x ∈ lst K).card : ℝ) *
        ((∑ d ∈ Ioc N (2*N), (f d)^2) + 2*(N : ℝ)^3) := by
  let P : ℕ → Prop := fun d => d ∈ lst K
  let S := Ioc N (2*N)
  let R := (Icc 1 (2*N)).filter P
  let A := S.filter P
  let B := S.filter (fun d => ¬ P d)
  have sub : A ⊆ R := by
    intro d h
    obtain ⟨a,b⟩ := mem_filter.mp h
    have z := mem_Ioc.mp a
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,z.2⟩,b⟩
  have hA : (A.card : ℝ) ≤ R.card := by exact_mod_cast card_le_card sub
  have hB : (B.card : ℝ) ≤ N := by
    have b : B.card ≤ S.card := card_le_card (filter_subset _ _)
    unfold S at b
    rw [Nat.card_Ioc] at b
    exact_mod_cast (show B.card ≤ N by omega)
  have hR : (R.card : ℝ) ≤ 2*N := by
    have u : R.card ≤ (Icc 1 (2*N)).card := card_le_card (filter_subset _ _)
    rw [Nat.card_Icc] at u
    exact_mod_cast (show R.card ≤ 2*N by omega)
  have ca : (∑ d ∈ A, f d)^2 ≤ (R.card : ℝ) * (∑ d ∈ S, (f d)^2) := by
    refine (cs A f).trans (mul_le_mul hA ?_ (by positivity) (by positivity))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have cb : (∑ d ∈ B, f d) ≤ (N : ℝ)*R.card := by
    have c := sum_le_card_nsmul B f (R.card : ℝ) (fun d h => cap d (mem_filter.mp h).1 (mem_filter.mp h).2)
    rw [nsmul_eq_mul] at c
    exact c.trans (mul_le_mul_of_nonneg_right hB (by positivity))
  have cb' : (∑ d ∈ B, f d)^2 ≤ (R.card : ℝ)*(2*N^3) := by
    calc
      _ ≤ ((N : ℝ)*R.card)^2 := pow_le_pow_left₀ (sum_nonneg fun d _ => nn d) cb _
      _ = (R.card : ℝ) * N^2 * R.card := by ring
      _ ≤ (R.card : ℝ) * N^2 * (2*N) := mul_le_mul_of_nonneg_left hR (by positivity)
      _ = _ := by ring
  have split_sum : (∑ d ∈ S, f d) = (∑ d ∈ A, f d)+(∑ d ∈ B, f d) :=
    (sum_filter_add_sum_filter_not S P f).symm
  change (∑ d ∈ S, f d)^2 ≤ 2 * (R.card : ℝ) * ((∑ d ∈ S, (f d)^2) + 2*(N : ℝ)^3)
  rw [split_sum]
  nlinarith only [ca,cb',sq_nonneg ((∑ d ∈ A, f d)-(∑ d ∈ B, f d))]

lemma incidence (S D : Finset ℕ) (P : ℕ → ℕ → Prop) :
    (∑ i ∈ S, ((D.filter fun d => P i d).card : ℝ)) =
    ∑ d ∈ D, ((S.filter fun i => P i d).card : ℝ) := by
  have one (A : Finset ℕ) (p : ℕ → Prop) :
      ((A.filter p).card : ℝ) = ∑ i ∈ A, if p i then (1:ℝ) else 0 := by
    rw [←sum_filter]
    simp
  simp_rw [one]
  rw [sum_comm]

/-- Double count a modulus together with two times at which it divides the sum. -/
lemma incidence_pairs (S D : Finset ℕ) (P : ℕ → ℕ → Prop) :
    (∑ i ∈ S, ∑ j ∈ S, ((D.filter fun d => P i d ∧ P j d).card : ℝ)) =
    ∑ d ∈ D, ((S.filter fun i => P i d).card : ℝ)^2 := by
  calc
    _ = ∑ i ∈ S, ∑ d ∈ D, ((S.filter fun j => P i d ∧ P j d).card : ℝ) :=
      sum_congr rfl fun i _ => by
        convert incidence S D (fun j d => P i d ∧ P j d) using 1 <;> congr! 10
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      have e (i : ℕ) : ((S.filter fun j => P i d ∧ P j d).card : ℝ) =
          if P i d then ((S.filter fun j => P j d).card : ℝ) else 0 := by
        by_cases h : P i d <;> simp [h]
      simp_rw [e]
      rw [←sum_filter,sum_const,nsmul_eq_mul,sq]

/-- Account for equal times separately. -/
lemma off_diagonal (S D : Finset ℕ) (P : ℕ → ℕ → Prop) :
    (∑ d ∈ D, ((S.filter fun i => P i d).card : ℝ)^2) ≤
    (∑ i ∈ S, ∑ j ∈ S.erase i, ((D.filter fun d => P i d ∧ P j d).card : ℝ)) +
      (S.card : ℝ)*D.card := by
  rw [←incidence_pairs S D P,←nsmul_eq_mul,←sum_const,←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [←sum_erase_add _ _ hi]
  exact add_le_add le_rfl (by exact_mod_cast card_le_card (filter_subset _ _))

lemma scale {N a : ℕ} {X Y u v : ℝ} (hn : 0 < N) (hu : 0 < u) (hv : 0 < v)
    (mass : u*N^2 ≤ X) (energy : Y ≤ (v+1)*N^3)
    (count : X^2 ≤ 2*a*(Y+2*(N:ℝ)^3)) :
    u^2 / (4*(v+3)) * ↑(2*N) ≤ (a:ℝ) := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have h : (u*N^2)^2 ≤ 2*(a:ℝ)*((v+1)*N^3 + 2*(N:ℝ)^3) :=
    (pow_le_pow_left₀ (by positivity) mass 2).trans (count.trans
      (mul_le_mul_of_nonneg_left (add_le_add_left energy _) (by positivity)))
  rw [Nat.cast_mul,Nat.cast_ofNat,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (N:ℝ)^3)
  linarith only [h]

/-- At a single scale, combine the unconditional and conditional bounds in the same prefix. -/
lemma prefix_density (N : ℕ) (u v : ℝ) (hn : 6 ≤ N) (hu : 0 < u) (hv : 0 < v)
    (h : let hits := fun i d : ℕ => ∃ x y t, lst i = x::y::t ∧ d ∣ x+y
         u * (N:ℝ)^2 ≤ ∑ i ∈ range (N^2),
           (((Ioc N (2*N)).filter fun d => hits i d).card : ℝ))
    (upper : let hits := fun i d : ℕ => ∃ x y t, lst i = x::y::t ∧ d ∣ x+y
             (∑ i ∈ range (N^2), ∑ j ∈ (range (N^2)).erase i,
               (((Ioc N (2*N)).filter fun d => hits i d ∧ hits j d).card : ℝ)) ≤ v * (N:ℝ)^3) :
    max (↑(Nat.log 2 (2*N)+1) : ℝ) (u^2/(4*(v+3)) * ↑(2*N)) ≤
      (((Icc 1 (2*N)).filter fun x => x ∈ lst (N^2)).card : ℝ) := by
  refine max_le (Nat.cast_le.mpr (log_count _ _ (by omega) (by nlinarith))) ?_
  let S := range (N^2)
  let D := Ioc N (2*N)
  let P := fun i d : ℕ => ∃ x y t, lst i = x::y::t ∧ d ∣ x+y
  let f (d : ℕ) : ℝ := (S.filter fun i => P i d).card
  have lo : u * (N:ℝ)^2 ≤ ∑ d ∈ D, f d := by
    unfold f
    rw [←incidence S D P]
    exact h
  have hi : (∑ d ∈ D, (f d)^2) ≤ (v+1)*(N:ℝ)^3 := by
    refine (off_diagonal S D P).trans ?_
    have e : (S.card : ℝ)*D.card = (N:ℝ)^3 := by
      unfold S D
      rw [card_range,Nat.card_Ioc,show 2*N-N=N by omega,Nat.cast_pow]
      ring
    rw [e,add_mul,one_mul]
    exact add_le_add upper le_rfl
  refine scale (by omega) hu hv lo hi (moment_bound N (N^2) f ?_ (by intro d;unfold f;positivity))
  intro d hd hm
  obtain ⟨l,r⟩ := mem_Ioc.mp hd
  unfold f P
  exact_mod_cast missing_count (mem_Icc.mpr ⟨by omega,r⟩) hm

/-- Positive mean divisor count along a cofinal set of scales. -/
def H1 : Prop :=
  ∃ u : ℝ, 0 < u ∧ ∀ B : ℕ, ∃ N ≥ B,
    let hits := fun i d : ℕ => ∃ x y t, lst i = x::y::t ∧ d ∣ x+y
    u * (N:ℝ)^2 ≤ ∑ i ∈ range (N^2),
      (((Ioc N (2*N)).filter fun d => hits i d).card : ℝ)

/-- Cubic bound for common divisors in the interval over ordered pairs of distinct times. -/
def H2 : Prop :=
  ∃ v : ℝ, 0 < v ∧ ∃ B : ℕ, ∀ N ≥ B,
    let hits := fun i d : ℕ => ∃ x y t, lst i = x::y::t ∧ d ∣ x+y
    (∑ i ∈ range (N^2), ∑ j ∈ (range (N^2)).erase i,
      (((Ioc N (2*N)).filter fun d => hits i d ∧ hits j d).card : ℝ)) ≤ v * (N:ℝ)^3

theorem main : H1 → H2 → OMA.R_oeis_a365642_R2.H1 := by
  rintro ⟨u,hu,lower⟩ ⟨v,hv,b,upper⟩
  refine ⟨u^2/(4*(v+3)),by positivity,?_⟩
  intro B
  obtain ⟨N,hN,h⟩ := lower (B+b+6)
  refine ⟨2*N,by omega,?_⟩
  have result := prefix_density N u v (by omega) hu hv h (upper N (by omega))
  refine ((le_max_right _ _).trans result).trans ?_
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hx,h'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,⟨_,h'⟩⟩
end OMA.R_oeis_a365642_R2_H1_R1
