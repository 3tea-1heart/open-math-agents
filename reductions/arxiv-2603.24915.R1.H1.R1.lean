import OMAReductions.R_arxiv_2603_24915_R1
import Mathlib

/-!
# Factorial levels of the coprimality sieve

For the Galois part of Conjecture 2 in Hamakiotes, Lee, Mayle and Wang
(arXiv:2603.24915, Section 3), we isolate three geometric inputs.
H1 asks for finite torsion. H2 asks that a new sufficiently large prime
level and the preceding factorial level have independent images. H3
asks for transitivity on pairs of nonzero torsion points at large primes.
The last two are motivated by the open image theorem used in Lemma 22
and Proposition 23 of that paper. They remain hypotheses here.

We use no chosen bases. Restrictions preserve uniform averages by
translation of fibers. This proves both finite inclusion-exclusion and the
multiplicative step. Instead of the exact matrix count, we double count
fixed pairs. Each simultaneous fixed point contributes at least (p-1)^2
fixed pairs via nonzero multiples, while the mean number is at most one.

The unsigned sieve then has bounded mass by an exponential majorant.
The signed sieve converges to the specified series. A positive surviving
mass at every level cannot vanish in the limit, by cutting off a tail of
absolute mass below one half. None of these arguments estimates the
distribution of primes of good reduction.
-/

open Filter WeierstrassCurve ArithmeticFunction Finset
open scoped Topology Classical
namespace OMA.R_arxiv_2603_24915_R1_H1_R1



open OMA.S_arxiv_2603_24915

def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ m : ℕ, m ≠ 0 → Finite (Torsion E m)

def H2 : Prop :=
  ∀ (E F : WeierstrassCurve ℚ) [E.IsElliptic] [F.IsElliptic],
    E.j ∉ cmJValues → F.j ∉ cmJValues →
    IsEmpty (OMA.S_arxiv_2603_24915.FunctionField E →ₐ[Qbar] OMA.S_arxiv_2603_24915.FunctionField F) →
    let u := fun (n : ℕ) (g : Qbar ≃ₐ[ℚ] Qbar) => (⟨_,g,rfl⟩ : OMA.S_arxiv_2603_24915.image E F n)
    ∀ᶠ n : ℕ in atTop, Nat.Prime (n+1) →
      Function.Surjective (fun g => (u (n+1) g, u n.factorial g))

def H3 : Prop :=
  ∀ (E F : WeierstrassCurve ℚ) [E.IsElliptic] [F.IsElliptic],
    E.j ∉ cmJValues → F.j ∉ cmJValues →
    IsEmpty (OMA.S_arxiv_2603_24915.FunctionField E →ₐ[Qbar] OMA.S_arxiv_2603_24915.FunctionField F) →
    ∀ᶠ p : ℕ in atTop, Nat.Prime p →
    let Y := {P : Torsion E p // P.val ≠ 0} × {P : Torsion F p // P.val ≠ 0}
    ∀ x y : Y, ∃ g : Qbar ≃ₐ[ℚ] Qbar,
      Affine.Point.map (W':=E) g.toAlgHom x.1.val.val = y.1.val.val ∧
      Affine.Point.map (W':=F) g.toAlgHom x.2.val.val = y.2.val.val

theorem mu_prod {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    (moebius (∏ p ∈ s, p) : ℝ) = (-1:ℝ)^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s h ih =>
    have hp := hs p (mem_insert_self _ _)
    have ht : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hn : (∏ q ∈ s, q) ≠ 0 := prod_ne_zero_iff.mpr fun q hq => (ht q hq).ne_zero
    have hc : Nat.Coprime p (∏ q ∈ s, q) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      exact h (Nat.primeFactors_prod ht ▸ Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩)
    rw [prod_insert h,card_insert_of_notMem h,isMultiplicative_moebius.map_mul_of_coprime hc,
      moebius_apply_prime hp,Int.cast_mul,ih ht, pow_succ]
    push_cast
    ring

theorem primes_level (p n : ℕ) :
    p ∈ n.factorial.primeFactors ↔ Nat.Prime p ∧ p ≤ n := by
  rw [Nat.mem_primeFactors]
  exact ⟨fun h => ⟨h.1,h.1.dvd_factorial.mp h.2.1⟩,
    fun h => ⟨h.1,h.1.dvd_factorial.mpr h.2,Nat.factorial_ne_zero n⟩⟩

theorem pass_limit (f : ℕ → ℝ)
    (hf : Summable fun d : ℕ => (moebius (d+1) : ℝ)*f (d+1)) :
    Tendsto (fun n : ℕ => ∑ s ∈ n.factorial.primeFactors.powerset,
      (-1:ℝ)^s.card * f (∏ p ∈ s, p)) atTop
      (𝓝 (∑' d : ℕ, (moebius (d+1) : ℝ)*f (d+1))) := by
  let g : ℕ → ℝ := fun d => (moebius d : ℝ)*f d
  let U (n : ℕ) := n.factorial.primeFactors.powerset
  let P := fun s : Finset ℕ => ∏ p ∈ s, p
  let T := fun n => (U n).image P ∪ range (n+1)
  have hT : Tendsto T atTop atTop := by
    apply tendsto_atTop.2
    intro s
    filter_upwards [eventually_ge_atTop (s.sup id)] with n hn
    intro d hd
    exact mem_union_right _ (mem_range.mpr (Nat.lt_succ_of_le ((le_sup (f:=id) hd).trans hn)))
  have hg : HasSum g (∑' d : ℕ, (moebius (d+1) : ℝ)*f (d+1)) := by
    have hh := (hasSum_nat_add_iff (f:=g) 1).mp hf.hasSum
    simpa [g] using hh
  apply (hg.comp hT).congr'
  filter_upwards with n
  change ∑ d ∈ T n, g d = _
  have hU : ∀ s ∈ U n, ∀ p ∈ s, Nat.Prime p :=
    fun _ hs _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
  have inj : Set.InjOn P (U n) := by
    intro a ha b hb eq
    exact (Nat.primeFactors_prod (hU a ha)).symm.trans
      ((congrArg Nat.primeFactors eq).trans (Nat.primeFactors_prod (hU b hb)))
  have eq : ∑ d ∈ (U n).image P, g d = ∑ d ∈ T n, g d := by
    apply sum_subset subset_union_left
    intro d hd hm
    have hdn := mem_range.mp ((mem_union.mp hd).resolve_left hm)
    have hns : ¬ Squarefree d := by
      intro h
      apply hm
      refine mem_image.mpr ⟨d.primeFactors,mem_powerset.mpr ?_,Nat.prod_primeFactors_of_squarefree h⟩
      intro p hp
      exact (primes_level p n).mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.le_of_mem_primeFactors hp).trans (by omega)⟩
    simp [g,moebius_eq_zero_of_not_squarefree hns]
  rw [← eq,sum_image inj]
  refine sum_congr rfl fun s hs => ?_
  exact congrArg (fun a : ℝ => a * f (P s)) (mu_prod (hU s hs))

theorem step_sum (w : ℝ) (f : ℕ → ℝ) (n : ℕ)
    (h : Nat.Prime (n+1) → ∀ s ⊆ n.factorial.primeFactors,
        f ((n+1)*(∏ p ∈ s, p)) = f (n+1) * f (∏ p ∈ s, p)) :
    (∑ s ∈ (n+1).factorial.primeFactors.powerset, w^s.card * f (∏ p ∈ s, p)) =
      (1 + w * (if Nat.Prime (n+1) then f (n+1) else 0)) *
      (∑ s ∈ n.factorial.primeFactors.powerset, w^s.card * f (∏ p ∈ s, p)) := by
  by_cases hp : Nat.Prime (n+1)
  · have he : (n+1).factorial.primeFactors = insert (n+1) n.factorial.primeFactors := by
      ext p
      rw [primes_level,mem_insert,primes_level]
      by_cases e : p = n+1
      · simp [e,hp]
      · simp [e,show p ≤ n+1 ↔ p ≤ n by omega]
    have hn : n+1 ∉ n.factorial.primeFactors := by rw [primes_level]; omega
    rw [if_pos hp, he,sum_powerset_insert hn,add_mul,one_mul,mul_sum]
    congr 1
    apply sum_congr rfl
    intro s hs
    have hsub := mem_powerset.mp hs
    have hns : n+1 ∉ s := fun hc => hn (hsub hc)
    rw [card_insert_of_notMem hns,prod_insert hns,h hp s hsub,pow_succ]
    ring
  · have he : (n+1).factorial.primeFactors = n.factorial.primeFactors := by
      ext p
      rw [primes_level,primes_level]
      by_cases e : p = n+1
      · simp [e,hp]
      · rw [show p ≤ n+1 ↔ p ≤ n by omega]
    simp [he,hp]

theorem zero_finite (f D : ℕ → ℝ)
    (hf : Summable fun d : ℕ => (moebius (d+1) : ℝ)*f (d+1))
    (hp : ∀ n, 0 ≤ D n) (hn : ∀ n, 0 ≤ f n)
    (hstep : ∀ᶠ n in atTop, D (n+1) =
      (1 - if Nat.Prime (n+1) then f (n+1) else 0)*D n)
    (hz : Tendsto D atTop (𝓝 0)) : ∃ n, D n = 0 := by
  by_contra! hne
  let b (i : ℕ) := |(moebius (i+1) : ℝ)*f (i+1)|
  let S (n : ℕ) := ∑ i ∈ range n, b i
  have ht : Tendsto S atTop (𝓝 (∑' i, b i)) :=
    (show Summable b from hf.abs).hasSum.tendsto_sum_nat
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((ht.eventually
    (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/4))).and hstep)
  have pos : 0 < D N := lt_of_le_of_ne (hp N) (Ne.symm (hne N))
  have bound (n : ℕ) (h : N ≤ n) : D n ≤ D N ∧ D N * (1 - (S n - S N)) ≤ D n := by
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      let a := if Nat.Prime (n+1) then f (n+1) else 0
      have ha : 0 ≤ a := by unfold a; split <;> simp [hn]
      have hab : a ≤ b n := by
        unfold a b
        split
        · rename_i hpr
          simp [moebius_apply_prime hpr, abs_of_nonneg (hn (n+1))]
        · exact abs_nonneg _
      have hs : S (n+1) = S n + b n := sum_range_succ _ _
      rw [(hN n h).2,hs]
      change (1-a)*D n ≤ _ ∧ _ ≤ (1-a)*D n
      constructor
      · nlinarith [ih.1,mul_nonneg ha (hp n)]
      · nlinarith [ih.2,mul_le_mul hab ih.1 (hp n) (ha.trans hab)]
  have bl : D N / 2 ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hz
    filter_upwards [eventually_ge_atTop N] with n h
    have e := (hN n h).1
    have e' := (hN N le_rfl).1
    rw [Real.dist_eq,abs_lt] at e e'
    have hl : (1:ℝ)/2 ≤ 1 - (S n - S N) := by linarith
    nlinarith [(bound n h).2,mul_le_mul_of_nonneg_left hl pos.le]
  linarith

theorem translate {G X : Type} [Group G] (u : G → X) (hu : Function.Surjective u)
    (h : ∀ a b c, u a = u b → u (c*a) = u (c*b)) (c : G) :
    ∃ e : Equiv.Perm X, ∀ a, e (u a) = u (c*a) := by
  choose l hl using hu
  let w := fun x => u (c*l x)
  have hw (a : G) : w (u a) = u (c*a) := h _ _ _ (hl _)
  refine ⟨Equiv.ofBijective w ⟨?_,?_⟩,hw⟩
  · intro x y he
    have hh := h _ _ c⁻¹ he
    simpa [hl] using hh
  · intro x
    exact ⟨u (c⁻¹*l x),by rw [hw,mul_inv_cancel_left,hl]⟩

theorem avg_quotient {G X Y : Type} [Group G] [Finite X]
    (u : G → X) (v : G → Y) (hu : Function.Surjective u) (hv : Function.Surjective v)
    (hu' : ∀ a b c, u a = u b → u (c*a) = u (c*b))
    (hv' : ∀ a b c, v a = v b → v (c*a) = v (c*b))
    (h : ∀ a b, u a = u b → v a = v b)
    (P : X → Prop) (Q : Y → Prop) (hp : ∀ a, P (u a) ↔ Q (v a)) :
    (Nat.card {x // P x} : ℝ) / Nat.card X =
      (Nat.card {y // Q y} : ℝ) / Nat.card Y := by
  have sur := hu
  choose l hl using sur
  let r := fun x => v (l x)
  have hr (a : G) : r (u a) = v a := h _ _ (hl _)
  have sr : Function.Surjective r := by
    intro y
    obtain ⟨a,rfl⟩ := hv y
    exact ⟨u a,hr a⟩
  let := Fintype.ofFinite X
  let := Finite.of_surjective r sr
  let := Fintype.ofFinite Y
  let : Nonempty X := ⟨u 1⟩
  let : Nonempty Y := ⟨v 1⟩
  let k := Fintype.card {x // r x = v 1}
  have eq (y : Y) : Fintype.card {x // r x = y} = k := by
    obtain ⟨a,rfl⟩ := hv y
    obtain ⟨e,he⟩ := translate u hu hu' a⁻¹
    obtain ⟨z,hz⟩ := translate v hv hv' a⁻¹
    apply Fintype.card_congr (Equiv.subtypeEquiv e ?_)
    intro x
    obtain ⟨b,rfl⟩ := hu x
    rw [he,hr,hr,← z.injective.eq_iff (a:=v b) (b:=v a),hz,hz,inv_mul_cancel]
  have av (g : Y → ℝ) : ∑ x, g (r x) = (k:ℝ) * ∑ y, g y := by
    rw [← Fintype.sum_fiberwise r (fun x => g (r x)),mul_sum]
    apply sum_congr rfl
    intro y _
    calc
      _ = ∑ _ : {x // r x = y}, g y := sum_congr rfl (fun x _ => congrArg g x.property)
      _ = _ := by simp [eq]
  have av1 := av (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at av1
  have av2 := av (fun y => if Q y then 1 else 0)
  have hPQ : ∀ x, Q (r x) = P x := by
    intro x
    obtain ⟨a,rfl⟩ := hu x
    rw [hr,propext (hp a)]
  simp only [hPQ,sum_boole] at av2
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [div_eq_div_iff (by positivity) (by positivity),av2,av1]
  ring

theorem zero_one_ie (P : ℕ → Prop) (s : Finset ℕ) :
    (if ∀ p ∈ s, ¬ P p then (1:ℝ) else 0) =
      ∑ t ∈ s.powerset, (-1:ℝ)^t.card * (if ∀ p ∈ t, P p then 1 else 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s h ih =>
    rw [sum_powerset_insert h]
    by_cases hp : P p
    · rw [if_neg (fun hh => hh _ (mem_insert_self p s) hp),eq_comm,← eq_neg_iff_add_eq_zero]
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro t ht
      have ht' : p ∉ t := fun e => h (mem_powerset.mp ht e)
      rw [card_insert_of_notMem ht',pow_succ]
      simp [hp]
      split <;> simp
    · simp [hp,ih]

theorem finite_ie {X : Type} [Finite X] (P : X → ℕ → Prop) (s : Finset ℕ) :
    (Nat.card {x // ∀ p ∈ s, ¬ P x p} : ℝ) / Nat.card X =
      ∑ t ∈ s.powerset, (-1:ℝ)^t.card *
        ((Nat.card {x // ∀ p ∈ t, P x p} : ℝ) / Nat.card X) := by
  let _ := Fintype.ofFinite X
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,← sum_boole,
    ← mul_div_assoc,← sum_div]
  simp_rw [zero_one_ie (P _),mul_sum]
  rw [sum_comm]

open OMA.S_arxiv_2603_24915

theorem change_level {E : WeierstrassCurve ℚ} {p d m : ℕ} (_hd : p ∣ d) (hm : p ∣ m)
    (g : Qbar ≃ₐ[ℚ] Qbar) :
    HasFixedTorsion (E:=E) (d:=d) (fun P => Affine.Point.map (W':=E) g.toAlgHom P.val) p →
    HasFixedTorsion (E:=E) (d:=m) (fun P => Affine.Point.map (W':=E) g.toAlgHom P.val) p := by
  rintro ⟨P,hn,hp,hg⟩
  obtain ⟨r,hr⟩ := hm
  have ht : m • P.val = 0 := by rw [hr,mul_comm,mul_smul,hp,nsmul_zero]
  exact ⟨⟨P.val,ht⟩,hn,hp,hg⟩

theorem compatible {E : WeierstrassCurve ℚ} {d m : ℕ} (hd : d ∣ m)
    {g h : Qbar ≃ₐ[ℚ] Qbar}
    (he : ∀ P : Torsion E m, Affine.Point.map (W':=E) g.toAlgHom P.val =
        Affine.Point.map (W':=E) h.toAlgHom P.val) (P : Torsion E d) :
    Affine.Point.map (W':=E) g.toAlgHom P.val = Affine.Point.map (W':=E) h.toAlgHom P.val := by
  obtain ⟨r,hr⟩ := hd
  exact he ⟨P.val,by rw [hr,mul_comm,mul_smul,P.property,nsmul_zero]⟩


theorem left_invariant (E F : WeierstrassCurve ℚ) :
    let u := fun (n : ℕ) (g : Qbar ≃ₐ[ℚ] Qbar) => (⟨_,g,rfl⟩ : OMA.S_arxiv_2603_24915.image E F n)
    ∀ n a b c, u n a = u n b → u n (c*a) = u n (c*b) := by
  intro u n a b c he
  apply Subtype.ext
  apply Prod.ext
  · funext P
    have hh := congrFun (congrArg (fun z => z.val.1) he) P
    change Affine.Point.map (W':=E) (c.toAlgHom.comp a.toAlgHom) P.val =
      Affine.Point.map (W':=E) (c.toAlgHom.comp b.toAlgHom) P.val
    rw [← Affine.Point.map_map,← Affine.Point.map_map]
    exact congrArg (Affine.Point.map (W':=E) c.toAlgHom) hh
  · funext P
    have hh := congrFun (congrArg (fun z => z.val.2) he) P
    change Affine.Point.map (W':=F) (c.toAlgHom.comp a.toAlgHom) P.val =
      Affine.Point.map (W':=F) (c.toAlgHom.comp b.toAlgHom) P.val
    rw [← Affine.Point.map_map,← Affine.Point.map_map]
    exact congrArg (Affine.Point.map (W':=F) c.toAlgHom) hh

theorem restrict_image (E F : WeierstrassCurve ℚ) :
    let u := fun (n : ℕ) (g : Qbar ≃ₐ[ℚ] Qbar) => (⟨_,g,rfl⟩ : OMA.S_arxiv_2603_24915.image E F n)
    ∀ {d m : ℕ}, d ∣ m → ∀ a b, u m a = u m b → u d a = u d b := by
  intro u d m hd a b he
  apply Subtype.ext
  exact Prod.ext (funext (compatible hd (congrFun (congrArg (fun z => z.val.1) he))))
    (funext (compatible hd (congrFun (congrArg (fun z => z.val.2) he))))

set_option maxHeartbeats 1000000 in
theorem transport (E F : WeierstrassCurve ℚ) {m : ℕ}
    (fin : Finite (OMA.S_arxiv_2603_24915.image E F m))
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (hd : (∏ p ∈ s, p) ∣ m) :
    let I := OMA.S_arxiv_2603_24915.image E F m
    (Nat.card {a : I // ∀ p ∈ s,
      HasFixedTorsion a.val.1 p ∧ HasFixedTorsion a.val.2 p} : ℝ) / Nat.card I =
        localProportion E F (∏ p ∈ s, p) := by
  let G := Qbar ≃ₐ[ℚ] Qbar
  let u := fun (n : ℕ) (g : G) => (⟨_,g,rfl⟩ : OMA.S_arxiv_2603_24915.image E F n)
  have onto (n : ℕ) : Function.Surjective (u n) := by
    rintro ⟨_,g,rfl⟩
    exact ⟨g,rfl⟩
  have inv := left_invariant E F
  let d := ∏ p ∈ s, p
  have dn : d ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hs p hp).ne_zero
  have mem (p : ℕ) : p ∈ s ↔ Nat.Prime p ∧ p ∣ d := by
    conv_lhs => rw [← Nat.primeFactors_prod hs]
    rw [Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,dn⟩⟩
  intro I
  unfold localProportion
  refine avg_quotient (u m) (u d) (onto m) (onto d) (inv m) (inv d) ?_ _ _ ?_
  · exact restrict_image E F hd
  · intro a
    constructor
    · intro h p hp hpd
      obtain ⟨he,hf⟩ := h p ((mem p).mpr ⟨hp,hpd⟩)
      exact ⟨change_level (hpd.trans hd) hpd a he,change_level (hpd.trans hd) hpd a hf⟩
    · intro h p hp
      obtain ⟨hpr,hpd⟩ := (mem p).mp hp
      obtain ⟨he,hf⟩ := h p hpr hpd
      exact ⟨change_level hpd (hpd.trans hd) a he,change_level hpd (hpd.trans hd) a hf⟩

theorem summable_sieve (f : ℕ → ℝ) (hn : ∀ n, 0 ≤ f n)
    (h : ∀ᶠ n : ℕ in atTop, Nat.Prime (n+1) → ∀ s ⊆ n.factorial.primeFactors,
        f ((n+1)*(∏ p ∈ s, p)) = f (n+1) * f (∏ p ∈ s, p))
    (hb : ∀ᶠ p : ℕ in atTop, Nat.Prime p → f p ≤ 2 / (p:ℝ)^2) :
    Summable fun d : ℕ => (moebius (d+1) : ℝ)*f (d+1) := by
  let b := fun i : ℕ => if Nat.Prime (i+1) then f (i+1) else 0
  have bpos (i) : 0 ≤ b i := by unfold b; split <;> simp [hn]
  have sb : Summable b := by
    have bb := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (2:ℝ)
    refine Summable.of_norm_bounded_eventually ((summable_nat_add_iff 1).mpr bb) ?_
    rw [Nat.cofinite_eq_atTop]
    obtain ⟨N,hN⟩ := eventually_atTop.1 hb
    filter_upwards [eventually_ge_atTop N] with i hi
    rw [Real.norm_eq_abs,abs_of_nonneg (bpos i)]
    rw [← mul_div_assoc,mul_one]
    unfold b
    split
    · exact hN _ (by omega) ‹_›
    · positivity
  let A := fun n : ℕ => ∑ s ∈ n.factorial.primeFactors.powerset, f (∏ p ∈ s, p)
  have ap (n) : 0 ≤ A n := sum_nonneg fun _ _ => hn _
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have bound (n : ℕ) (hle : N ≤ n) :
      A n ≤ A N * Real.exp (∑ i ∈ range n, b i) := by
    induction n, hle using Nat.le_induction with
    | base =>
      exact le_mul_of_one_le_right (ap _) (Real.one_le_exp (sum_nonneg fun i _ => bpos i))
    | succ n hle ih =>
      have hs : A (n+1) = (1+b n) * A n := by
        simpa only [one_pow,one_mul] using step_sum 1 f n (hN n hle)
      rw [hs,sum_range_succ,Real.exp_add,← mul_assoc,mul_comm (1+b n)]
      exact mul_le_mul ih (by rw [add_comm];exact Real.add_one_le_exp _) (by linarith [bpos n])
        (mul_nonneg (ap _) (Real.exp_pos _).le)
  apply (summable_nat_add_iff (f:=fun d => (moebius d : ℝ)*f d) 1).mpr
  apply Summable.of_norm
  refine summable_of_sum_range_le (c:=A N * Real.exp (∑' i, b i)) (fun _ => norm_nonneg _) ?_
  intro m
  let n := max N m
  have hA : A n ≤ A N * Real.exp (∑' i, b i) :=
    (bound n (le_max_left _ _)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (sb.sum_le_tsum _ (fun i _ => bpos i))) (ap _))
  apply le_trans _ hA
  let U := n.factorial.primeFactors.powerset
  let P := fun s : Finset ℕ => ∏ p ∈ s, p
  have hU : ∀ s ∈ U, ∀ p ∈ s, Nat.Prime p :=
    fun _ hs _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
  have inj : Set.InjOn P (U : Set (Finset ℕ)) := by
    intro a ha b hb eq
    exact (Nat.primeFactors_prod (hU a ha)).symm.trans
      ((congrArg Nat.primeFactors eq).trans (Nat.primeFactors_prod (hU b hb)))
  have eq : A n = ∑ d ∈ U.image P, f d := (sum_image inj).symm
  rw [eq]
  calc
    _ = ∑ d ∈ range m, if Squarefree d then f d else 0 := by
      apply sum_congr rfl
      intro d _
      rw [Real.norm_eq_abs,abs_mul,← Int.cast_abs,abs_moebius,abs_of_nonneg (hn d)]
      split <;> simp
    _ ≤ _ := by
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hn i)
      intro d hd
      obtain ⟨hd,hq⟩ := mem_filter.mp hd
      refine mem_image.mpr ⟨d.primeFactors,mem_powerset.mpr ?_,Nat.prod_primeFactors_of_squarefree hq⟩
      intro p hp
      exact (primes_level p n).mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.le_of_mem_primeFactors hp).trans ((mem_range.mp hd).le.trans (le_max_right _ _))⟩

theorem density_formula (E F : WeierstrassCurve ℚ) (n : ℕ)
    (hfin : Finite (OMA.S_arxiv_2603_24915.image E F n.factorial)) :
    let I := OMA.S_arxiv_2603_24915.image E F n.factorial
    (Nat.card {a : I // ∀ l : ℕ, l.Prime → l ≤ n →
      ¬ (HasFixedTorsion a.val.1 l ∧ HasFixedTorsion a.val.2 l)} : ℝ) / (Nat.card I : ℝ) =
    ∑ s ∈ n.factorial.primeFactors.powerset, (-1:ℝ)^s.card *
      localProportion E F (∏ p ∈ s, p) := by
  intro I
  let P := fun (x : I) (p : ℕ) => HasFixedTorsion x.val.1 p ∧ HasFixedTorsion x.val.2 p
  have he : (fun x : I => ∀ l : ℕ, l.Prime → l ≤ n →
      ¬ (HasFixedTorsion x.val.1 l ∧ HasFixedTorsion x.val.2 l)) =
      (fun x : I => ∀ l ∈ n.factorial.primeFactors, ¬ P x l) := by
    funext x
    simp only [primes_level, P, and_imp]
  rw [he,finite_ie]
  apply sum_congr rfl
  intro s hs
  have sub := mem_powerset.mp hs
  have dv := (prod_dvd_prod_of_subset _ _ (fun p => p) sub).trans
    (Nat.prod_primeFactors_dvd n.factorial)
  exact congrArg (fun a : ℝ => (-1:ℝ)^s.card*a)
    (transport E F hfin s (fun p hp => Nat.prime_of_mem_primeFactors (sub hp)) dv)

theorem finite_image (fin : H1) (E F : WeierstrassCurve ℚ) [E.IsElliptic] [F.IsElliptic]
    (m : ℕ) (hm : m ≠ 0) : Finite (OMA.S_arxiv_2603_24915.image E F m) := by
  let _ := fin E m hm
  let _ := fin F m hm
  let u := fun (a : (Torsion E m → Torsion E m) × (Torsion F m → Torsion F m)) =>
    ((fun x => (a.1 x).val),(fun x => (a.2 x).val))
  suffices h : OMA.S_arxiv_2603_24915.image E F m ⊆ Set.range u from
    ((Set.finite_range u).subset h).to_subtype
  rintro _ ⟨g,rfl⟩
  refine ⟨((fun x => ⟨Affine.Point.map (W':=E) g.toAlgHom x.val,?_⟩),
    (fun x => ⟨Affine.Point.map (W':=F) g.toAlgHom x.val,?_⟩)),rfl⟩
  · rw [← map_nsmul,x.property,_root_.map_zero]
  · rw [← map_nsmul,x.property,_root_.map_zero]

theorem count_fixed {X Y : Type} [Finite X] [Finite Y]
    (P : X → Prop) (fix : X → Y → Prop) (m : ℕ)
    (mass : ∀ y, (Nat.card {x // fix x y} : ℝ) / Nat.card X = 1 / (Nat.card Y : ℝ))
    (many : ∀ x, P x → m ≤ Nat.card {y // fix x y}) :
    (m : ℝ) * ((Nat.card {x // P x} : ℝ)/Nat.card X) ≤ 1 := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  have hh : (m : ℝ) * (Nat.card {x // P x} : ℝ) ≤
      ∑ y, (Nat.card {x // fix x y} : ℝ) := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,← sum_boole]
    rw [mul_sum,sum_comm]
    apply sum_le_sum
    intro x _
    rw [sum_boole]
    split
    · rw [mul_one]
      have h := many x ‹_›
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at h
      exact_mod_cast h
    · simp
  rw [← mul_div_assoc]
  apply (div_le_div_of_nonneg_right hh (by positivity : (0:ℝ) ≤ Nat.card X)).trans
  rw [sum_div]
  simp_rw [mass]
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,← mul_div_assoc,mul_one]
  exact div_self_le_one _

theorem multiples {E : WeierstrassCurve ℚ} {p : ℕ} (hp : p.Prime)
    (g : Qbar ≃ₐ[ℚ] Qbar)
    (h : HasFixedTorsion (E:=E) (d:=p) (fun P => Affine.Point.map (W':=E) g.toAlgHom P.val) p) :
    ∃ w : Fin (p-1) → {P : Torsion E p // P.val ≠ 0},
      Function.Injective w ∧
        ∀ i, Affine.Point.map (W':=E) g.toAlgHom (w i).val.val = (w i).val.val := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,hn,ht,hg⟩ := h
  have he : addOrderOf P.val = p := addOrderOf_eq_prime ht hn
  have hi (i : Fin (p-1)) : i.val+1 ∈ Set.Iio (addOrderOf P.val) := by
    rw [Set.mem_Iio,he]
    omega
  have h0 : 0 ∈ Set.Iio (addOrderOf P.val) := by rw [Set.mem_Iio,he];exact hp.pos
  have nz (i : Fin (p-1)) : (i.val+1) • P.val ≠ 0 := by
    intro eq
    have : i.val+1 = 0 := nsmul_injOn_Iio_addOrderOf (hi i) h0 (by simpa using eq)
    omega
  refine ⟨fun i => ⟨⟨(i.val+1) • P.val,?_⟩,nz i⟩,?_,?_⟩
  · rw [← mul_smul,mul_comm,mul_smul,ht,nsmul_zero]
  · intro i j hij
    have h' : i.val+1 = j.val+1 := nsmul_injOn_Iio_addOrderOf (hi i) (hi j)
      (congrArg (fun z => z.val.val) hij)
    exact Fin.ext (by omega)
  · intro i
    change Affine.Point.map (W':=E) g.toAlgHom ((i.val+1) • P.val) = _
    change Affine.Point.map (W':=E) g.toAlgHom P.val = P.val at hg
    rw [map_nsmul,hg]

set_option maxHeartbeats 1600000 in
theorem orbit_bound (fin : H1) (E F : WeierstrassCurve ℚ) [E.IsElliptic] [F.IsElliptic]
    (p : ℕ) (hp : p.Prime) (hom : let Y := {P : Torsion E p // P.val ≠ 0} × {P : Torsion F p // P.val ≠ 0}
    ∀ x y : Y, ∃ g : Qbar ≃ₐ[ℚ] Qbar,
      Affine.Point.map (W':=E) g.toAlgHom x.1.val.val = y.1.val.val ∧
      Affine.Point.map (W':=F) g.toAlgHom x.2.val.val = y.2.val.val) :
    ((p:ℝ)-1)^2 * localProportion E F p ≤ 1 := by
  let G := Qbar ≃ₐ[ℚ] Qbar
  let X := OMA.S_arxiv_2603_24915.image E F p
  let Y := {P : Torsion E p // P.val ≠ 0} × {P : Torsion F p // P.val ≠ 0}
  let _ := fin E p hp.ne_zero
  let _ := fin F p hp.ne_zero
  let _ : Finite X := finite_image fin E F _ hp.ne_zero
  let u := fun (g : G) => (⟨_,g,rfl⟩ : X)
  let fix := fun (a : X) (x : Y) =>
    a.val.1 x.1.val = x.1.val.val ∧ a.val.2 x.2.val = x.2.val.val
  have onto : Function.Surjective u := by
    rintro ⟨_,g,rfl⟩
    exact ⟨g,rfl⟩
  have inv := left_invariant E F p
  have act (C : WeierstrassCurve ℚ) (g : G) (z : {P : Torsion C p // P.val ≠ 0}) :
      ∃ y : {P : Torsion C p // P.val ≠ 0},
      y.val.val = Affine.Point.map (W':=C) g.toAlgHom z.val.val := by
    refine ⟨⟨⟨_,?_⟩,?_⟩,rfl⟩
    · rw [← map_nsmul,z.val.property,_root_.map_zero]
    · intro e
      exact z.property (Affine.Point.map_injective (W':=C) g.toAlgHom e)
  choose w hw using act
  have mass (x : Y) : (Nat.card {a : X // fix a x} : ℝ) / Nat.card X =
      1 / (Nat.card Y : ℝ) := by
    let v := fun g : G => ((w E g x.1,w F g x.2) : Y)
    have ve (g : G) (y : Y) : v g = y ↔
        Affine.Point.map (W':=E) g.toAlgHom x.1.val.val = y.1.val.val ∧
        Affine.Point.map (W':=F) g.toAlgHom x.2.val.val = y.2.val.val := by
      simp only [v,Prod.ext_iff,Subtype.ext_iff,hw]
    have sv : Function.Surjective v := by
      intro y
      obtain ⟨g,he⟩ := hom x y
      exact ⟨g,(ve g y).mpr he⟩
    have eq : (Nat.card {y : Y // y=x} : ℝ) = 1 := by
      let _ := Fintype.ofFinite Y
      simp [Nat.card_eq_fintype_card]
    rw [← eq]
    refine avg_quotient u v onto sv inv ?_ ?_ _ (fun y => y=x) (fun a => (ve a x).symm)
    · intro a b c he
      rw [ve] at he ⊢
      simp only [v,hw] at he ⊢
      constructor
      · change Affine.Point.map (W':=E) (c.toAlgHom.comp a.toAlgHom) _ =
          Affine.Point.map (W':=E) (c.toAlgHom.comp b.toAlgHom) _
        rw [← Affine.Point.map_map,← Affine.Point.map_map,he.1]
      · change Affine.Point.map (W':=F) (c.toAlgHom.comp a.toAlgHom) _ =
          Affine.Point.map (W':=F) (c.toAlgHom.comp b.toAlgHom) _
        rw [← Affine.Point.map_map,← Affine.Point.map_map,he.2]
    · intro a b he
      rw [ve]
      simp only [v,hw]
      exact ⟨congrFun (congrArg (fun z => z.val.1) he) x.1.val,
        congrFun (congrArg (fun z => z.val.2) he) x.2.val⟩
  have cast : ((p:ℝ)-1)^2 = (↑((p-1)*(p-1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one,sq]
  rw [cast]
  unfold localProportion
  refine count_fixed _ fix _ mass ?_
  intro a ha
  obtain ⟨g,rfl⟩ := onto a
  obtain ⟨x,hx,he⟩ := multiples hp g (ha p hp dvd_rfl).1
  obtain ⟨y,hy,hf⟩ := multiples hp g (ha p hp dvd_rfl).2
  let r := fun z : Fin (p-1) × Fin (p-1) =>
    (⟨(x z.1,y z.2),he z.1,hf z.2⟩ : {q // fix (u g) q})
  have inj : Function.Injective r := by
    intro i j hij
    exact Prod.ext (hx (congrArg (fun z => z.val.1) hij))
      (hy (congrArg (fun z => z.val.2) hij))
  simpa using Nat.card_le_card_of_injective r inj

set_option maxHeartbeats 1400000 in
theorem independent (E F : WeierstrassCurve ℚ) (p d m : ℕ) (hd : d ∣ m)
    (fin : Finite (OMA.S_arxiv_2603_24915.image E F (p*d)))
    (sur : let u := fun (n : ℕ) (g : Qbar ≃ₐ[ℚ] Qbar) => (⟨_,g,rfl⟩ : OMA.S_arxiv_2603_24915.image E F n)
      Function.Surjective (fun g => (u p g, u m g))) :
    localProportion E F (p*d) = localProportion E F p * localProportion E F d := by
  let u := fun (n : ℕ) (g : Qbar ≃ₐ[ℚ] Qbar) => (⟨_,g,rfl⟩ : OMA.S_arxiv_2603_24915.image E F n)
  let I := fun n => OMA.S_arxiv_2603_24915.image E F n
  let P := fun (n : ℕ) (a : I n) => ∀ l : ℕ, l.Prime → l ∣ n →
    HasFixedTorsion a.val.1 l ∧ HasFixedTorsion a.val.2 l
  let Q := fun z : I p × I d => P p z.1 ∧ P d z.2
  let v := fun g => (u p g,u d g)
  have sv : Function.Surjective v := by
    rintro ⟨x,⟨_,b,rfl⟩⟩
    obtain ⟨g,hg⟩ := sur (x,u m b)
    change (u p g,u m g) = (x,u m b) at hg
    exact ⟨g, Prod.ext (Prod.mk.inj hg).1 (restrict_image E F hd g b (Prod.mk.inj hg).2)⟩
  have su : Function.Surjective (u (p*d)) := by
    rintro ⟨_,g,rfl⟩
    exact ⟨g,rfl⟩
  have inv := left_invariant E F
  have link (g : Qbar ≃ₐ[ℚ] Qbar) (a b l : ℕ) (ha : l ∣ a) (hb : l ∣ b)
      (h : HasFixedTorsion (u a g).val.1 l ∧ HasFixedTorsion (u a g).val.2 l) :
      HasFixedTorsion (u b g).val.1 l ∧ HasFixedTorsion (u b g).val.2 l :=
    ⟨change_level ha hb g h.1,change_level ha hb g h.2⟩
  have he (g) : P (p*d) (u (p*d) g) ↔ Q (v g) := by
    constructor
    · intro h
      constructor
      · intro l hpr hl
        have hv := hl.trans (dvd_mul_right p d)
        exact link g _ _ l hv hl (h l hpr hv)
      · intro l hpr hl
        have hv := hl.trans (dvd_mul_left d p)
        exact link g _ _ l hv hl (h l hpr hv)
    · intro h l hpr hl
      rcases hpr.dvd_mul.mp hl with h₁|h₂
      · exact link g _ _ l h₁ hl (h.1 l hpr h₁)
      · exact link g _ _ l h₂ hl (h.2 l hpr h₂)
  have eq := avg_quotient (u (p*d)) v su sv (inv _) (fun a b c h =>
    Prod.ext (inv _ a b c (congrArg Prod.fst h)) (inv _ a b c (congrArg Prod.snd h)))
    (fun a b h => Prod.ext (restrict_image E F (dvd_mul_right p d) a b h)
      (restrict_image E F (dvd_mul_left d p) a b h)) (P _) Q he
  refine eq.trans ?_
  have card : Nat.card {z // Q z} = Nat.card {x // P p x} * Nat.card {y // P d y} :=
    (Nat.card_congr (Equiv.subtypeProdEquivProd (p:=P p) (q:=P d))).trans (Nat.card_prod _ _)
  rw [card,Nat.card_prod,Nat.cast_mul,Nat.cast_mul,← div_mul_div_comm]
  rfl

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → H3 → OMA.R_arxiv_2603_24915_R1.H1 := by
  intro fin indep small E F _ _ he hf hne D
  let f := localProportion E F
  have hn : ∀ n, 0 ≤ f n := by intro n; unfold f localProportion; dsimp; positivity
  have hd (n) : 0 ≤ D n := by unfold D; dsimp; positivity
  have eq (n) : D n = ∑ s ∈ n.factorial.primeFactors.powerset,
      (-1:ℝ)^s.card * f (∏ p ∈ s, p) :=
    density_formula E F n (finite_image fin E F _ (Nat.factorial_ne_zero n))
  have h : ∀ᶠ n : ℕ in atTop, Nat.Prime (n+1) → ∀ s ⊆ n.factorial.primeFactors,
        f ((n+1)*(∏ p ∈ s, p)) = f (n+1) * f (∏ p ∈ s, p) := by
    filter_upwards [indep E F he hf hne] with n hj
    intro hp s hsub
    have hd := (prod_dvd_prod_of_subset _ _ (fun p => p) hsub).trans
      (Nat.prod_primeFactors_dvd n.factorial)
    exact independent E F _ _ _ hd (finite_image fin E F _
      (mul_ne_zero hp.ne_zero (ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero n) hd))) (hj hp)
  have hb : ∀ᶠ p : ℕ in atTop, Nat.Prime p → f p ≤ 2 / (p:ℝ)^2 := by
    filter_upwards [small E F he hf hne,eventually_ge_atTop 4] with p ho h4
    intro hp
    have hp4 : (4:ℝ) ≤ p := by exact_mod_cast h4
    have hpo : (0:ℝ) < p := by linarith
    have h1 : ((p:ℝ)-1)^2 * f p ≤ 1 := orbit_bound fin E F p hp (ho hp)
    have h2 : (p:ℝ)^2 ≤ 2*((p:ℝ)-1)^2 := by nlinarith
    apply (le_div_iff₀ (by positivity : 0 < (p:ℝ)^2)).mpr
    nlinarith [mul_le_mul_of_nonneg_left h2 (hn p)]
  have hs := summable_sieve f hn h hb
  have hl : Tendsto D atTop (𝓝 (coprimalityConstant E F)) := by
    rw [show D = _ from funext eq]
    exact pass_limit f hs
  refine ⟨hl,fun hz => ?_⟩
  rw [hz] at hl
  refine zero_finite f D hs hd hn ?_ hl
  filter_upwards [h] with n hh
  rw [eq,eq,step_sum (-1) f n hh,neg_one_mul,sub_eq_add_neg]

end OMA.R_arxiv_2603_24915_R1_H1_R1

