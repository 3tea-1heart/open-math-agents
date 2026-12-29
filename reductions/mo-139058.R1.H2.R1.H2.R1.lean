import OMAReductions.R_mo_139058_R1_H2_R1

/-!
Adjacent first primes, modular returns and thinning of index progressions.
The obstruction uses products of two primes and works without assumptions on
the size of a multiplier or on how often the left endpoint changes.
-/

-- Credit: @kumagi

namespace OMA.R_mo_139058_R1_H2_R1_H2_R1
open OMA.S_mo_139058

/-- Divisibility of products of two primes is equality. Repeated factors
are allowed on either side. -/
lemma semiprime {a b c d : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hc : c.Prime) (hd : d.Prime) (h : a*b ∣ c*d) : a*b = c*d := by
  rcases ha.dvd_mul.mp ((dvd_mul_right a b).trans h) with h₁ | h₁
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq ha hc).mp h₁
    rw [(Nat.prime_dvd_prime_iff_eq hb hd).mp (Nat.dvd_of_mul_dvd_mul_left ha.pos h)]
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq ha hd).mp h₁
    rw [mul_comm c] at h ⊢
    rw [(Nat.prime_dvd_prime_iff_eq hb hc).mp (Nat.dvd_of_mul_dvd_mul_left ha.pos h)]

/-- If the new gap returns modulo the old product, the quotient of the
product minus one by the gap must change. -/
lemma forbid {a b c d u v s t : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hc : c.Prime) (hd : d.Prime)
    (hs : a*b = 1 + u*s) (ht : c*d = 1 + v*t)
    (hlt : u < v) (hret : v ≡ u [MOD a*b]) : s ≠ t := by
  rintro rfl
  have hpos : 0 < s := by
    have h := Nat.mul_le_mul ha.two_le hb.two_le
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, mul_zero] at hs
    omega
  have hmod : c*d ≡ a*b [MOD a*b] := by
    calc
      c*d = 1 + v*s := ht
      _ ≡ 1 + u*s [MOD a*b] := (hret.mul_right s).add_left 1
      _ = a*b := hs.symm
  have heq := semiprime ha hb hc hd ((hmod.dvd_iff dvd_rfl).mpr dvd_rfl)
  have := Nat.mul_lt_mul_of_pos_right hlt hpos
  omega

/-- Avoid finitely many quotient values simultaneously. At a marked
index, intersect the returning progression with the current one and
discard its initial term. All earlier exclusions remain valid. -/
lemma thin (bad : ℕ → ℕ → Prop)
    (h : ∀ i s, bad i s → ∃ w : ℕ, 0 < w ∧ ∀ k : ℕ, 0 < k → ¬ bad (i+w*k) s)
    (B : ℕ) : ∃ u v : ℕ, 0 < v ∧ ∀ k s : ℕ, s < B → ¬ bad (u+v*k) s := by
  induction B with
  | zero => exact ⟨0, 1, by decide, fun _ _ hlt => by omega⟩
  | succ B ih =>
    obtain ⟨u, v, hv, hb⟩ := ih
    by_cases he : ∃ j, bad (u+v*j) B
    · obtain ⟨j, hj⟩ := he
      obtain ⟨w, hw, hn⟩ := h (u+v*j) B hj
      refine ⟨u+v*j+v*w, v*w, by positivity, fun k s hs => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hs) with hlt | rfl
      · rw [show u+v*j+v*w+v*w*k = u+v*(j+w+w*k) by ring]
        exact hb _ _ hlt
      · rw [show u+v*j+v*w+v*w*k = u+v*j+w*(v*(k+1)) by ring]
        exact hn _ (by positivity)
    · refine ⟨u, v, hv, fun k s hs => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hs) with hlt | rfl
      · exact hb _ _ hlt
      · exact fun heq => he ⟨k, heq⟩

/-- An unconditional consequence for geometric moduli. For every finite
list of multipliers, an entire arithmetic progression of exponents avoids
all products of two primes at once, independent of any chosen orbit. -/
lemma geometric_avoid (d c : ℕ) (hd : 0 < d) (hc : 1 < c) (B : ℕ) :
    ∃ u v : ℕ, 0 < v ∧ ∀ k s : ℕ, s ≤ B →
      ¬ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a*b = 1 + (d*c^(u+v*k+1))*s := by
  let D := fun n : ℕ => d*c^(n+1)
  let bad := fun n s => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a*b = 1 + D n*s
  have avoid (i s : ℕ) (hi : bad i s) :
      ∃ w : ℕ, 0 < w ∧ ∀ k : ℕ, 0 < k → ¬ bad (i+w*k) s := by
    obtain ⟨a,b,ha,hb,he⟩ := hi
    have cop : c.Coprime (a*b) := by
      rw [he]
      have dvd : c ∣ D i := by unfold D; rw [pow_succ, ← mul_assoc]; exact dvd_mul_left _ _
      exact (Nat.Coprime.of_dvd_left dvd
        ((Nat.coprime_add_mul_left_left 1 (D i) s).mpr (Nat.coprime_one_left _)).symm)
    let w := (a*b).totient
    have hw : 0 < w := Nat.totient_pos.mpr (Nat.mul_pos ha.pos hb.pos)
    refine ⟨w, hw, ?_⟩
    rintro k hk ⟨x,y,hx,hy,he'⟩
    have hlt : D i < D (i+w*k) := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_right hc (by have := Nat.mul_pos hw hk; omega : i+1 < i+w*k+1)) hd
    have hmod : D (i+w*k) ≡ D i [MOD a*b] := by
      have hpow : c^(w*k) ≡ 1 [MOD a*b] := by
        rw [pow_mul]
        simpa only [one_pow] using (Nat.ModEq.pow_totient cop).pow k
      unfold D
      rw [show i+w*k+1 = (i+1)+w*k by omega, pow_add, ← mul_assoc]
      simpa only [mul_one] using hpow.mul_left (d*c^(i+1))
    exact forbid ha hb hx hy he he' hlt hmod rfl
  obtain ⟨u,v,hv,h⟩ := thin bad avoid (B+1)
  exact ⟨u,v,hv,fun k s hs => h k s (Nat.lt_succ_of_le hs)⟩

/-- A general obstruction for any three sequences, without prime selection
or an assumption on how the gaps grow beyond strict increase. -/
lemma escape (a b D : ℕ → ℕ) (pa : ∀ i, (a i).Prime) (pb : ∀ i, (b i).Prime)
    (inv : ∀ i, a i*b i ≡ 1 [MOD D i]) (inc : StrictMono D)
    (ret : ∀ i, ∃ w : ℕ, 0 < w ∧ ∀ k, D (i+w*k) ≡ D i [MOD a i*b i])
    (B : ℕ) : ∃ u v : ℕ, 0 < v ∧ ∀ k,
      1 + D (u+v*k)*B < a (u+v*k)*b (u+v*k) := by
  have et (i) : ∃ s, a i*b i = 1+D i*s := by
    have hle : 1 ≤ a i*b i := Nat.mul_pos (pa i).pos (pb i).pos
    obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' hle).mp (inv i).symm
    exact ⟨s, by omega⟩
  choose t ht using et
  have changeAt (i) : ∃ w : ℕ, 0 < w ∧ ∀ k : ℕ, 0 < k → t i ≠ t (i+w*k) := by
    obtain ⟨w, hw, h⟩ := ret i
    refine ⟨w, hw, fun k hk => ?_⟩
    exact forbid (pa i) (pb i) (pa _) (pb _) (ht i) (ht _)
      (inc (Nat.lt_add_of_pos_right (by positivity))) (h k)
  have ha (i s) (he : t i = s) :
      ∃ w : ℕ, 0 < w ∧ ∀ k : ℕ, 0 < k → t (i+w*k) ≠ s := by
    obtain ⟨w, hw, h⟩ := changeAt i
    exact ⟨w, hw, fun k hk => he ▸ (h k hk).symm⟩
  obtain ⟨u, v, hv, h⟩ := thin (fun i s => t i = s) ha (B+1)
  refine ⟨u, v, hv, fun k => ?_⟩
  have pos : 0 < D (u+v*k) := by
    have hl := Nat.mul_le_mul (pa (u+v*k)).two_le (pb (u+v*k)).two_le
    by_contra! he
    rw [ht, Nat.eq_zero_of_le_zero he, zero_mul] at hl
    omega
  have gt : B < t (u+v*k) := by
    by_contra! le
    exact h k _ (Nat.lt_succ_of_le le) rfl
  rw [ht]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left gt pos) 1

/-- A geometric subsequence of gaps gives the modular returns by Euler's
theorem. Only the ratio of the sampled gaps needs to be constant. -/
lemma geometric (D P : ℕ → ℕ) (hp : ∀ i, 0 < P i)
    (inv : ∀ i, P i ≡ 1 [MOD D i])
    (u v c : ℕ) (hv : 0 < v) (grow : ∀ i, D (u+v*(i+1)) = D (u+v*i)*c) :
    ∃ u v : ℕ, 0 < v ∧ ∀ i, ∃ w : ℕ, 0 < w ∧ ∀ k,
      D (u+v*(i+w*k)) ≡ D (u+v*i) [MOD P (u+v*i)] := by
  refine ⟨u+v, v, hv, fun i => ?_⟩
  let n := u+v+v*i
  have hn : n = u+v*(i+1) := by unfold n; ring
  have hd : c ∣ D n := by rw [hn, grow]; exact dvd_mul_left _ _
  have cp : c.Coprime (P n) := by
    have h : P n * 1 ≡ 1 [MOD D n] := by rw [mul_one]; exact inv n
    exact ((Nat.coprime_of_mul_modEq_one 1 h).of_dvd_right hd).symm
  have formula (j : ℕ) : D (u+v+v*(i+j)) = D n * c^j := by
    induction j with
    | zero => simp [n]
    | succ j ih =>
      rw [show u+v+v*(i+(j+1)) = u+v*((i+j+1)+1) by ring, grow,
        show u+v*(i+j+1) = u+v+v*(i+j) by ring, ih, pow_succ, mul_assoc]
  refine ⟨(P n).totient, Nat.totient_pos.mpr (hp n), fun k => ?_⟩
  rw [formula, pow_mul]
  simpa only [one_pow, mul_one] using ((Nat.ModEq.pow_totient cp).pow k).mul_left (D n)

/-- If both observations hold, the gap sequence cannot be strictly increasing. -/
lemma obstruction (a b D : ℕ → ℕ) (pa : ∀ i, (a i).Prime) (pb : ∀ i, (b i).Prime)
    (inv : ∀ i, a i*b i ≡ 1 [MOD D i])
    (ret : let P := fun i => a i*b i
           ∃ u v : ℕ, 0 < v ∧ ∀ i, ∃ w : ℕ, 0 < w ∧ ∀ k,
             D (u+v*(i+w*k)) ≡ D (u+v*i) [MOD P (u+v*i)])
    (obs : let P := fun i => a i*b i
           ∃ B : ℕ, ∀ u v : ℕ, 0 < v → ∃ k, P (u+v*k) ≤ 1 + D (u+v*k)*B) : ¬ StrictMono D := by
  intro inc
  obtain ⟨u, v, hv, h⟩ := ret
  obtain ⟨B, hb⟩ := obs
  have strict : StrictMono (fun i => D (u+v*i)) := by
    intro i j hij
    exact inc (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij hv) _)
  obtain ⟨s, t, ht, large⟩ := escape (fun i => a (u+v*i)) (fun i => b (u+v*i))
    (fun i => D (u+v*i)) (fun _ => pa _) (fun _ => pb _) (fun _ => inv _) strict h B
  obtain ⟨k, hk⟩ := hb (u+v*s) (v*t) (by positivity)
  rw [show u+v*s+v*t*k = u+v*(s+t*k) by ring] at hk
  exact (large k).not_ge hk

/- Prime selection and the equal-gap argument adapted from @UlteriorAI,
   reduction R2 of yberman's MathOverflow question. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6d1c940463b3872b061cb2365eedac1e1c21e942/reductions/mo-139058.R2.lean#L50-L149
theorem mem_progression {p q s : ℕ} (hpq : p ≤ q) :
    (s : ℤ) ∈ A p q ↔ s * p ≡ 1 [MOD q - p] := by
  rw [Nat.modEq_iff_dvd, Int.ofNat_sub hpq]
  push_cast
  constructor
  · rintro ⟨m, n, h, hs⟩
    refine ⟨n, ?_⟩
    rw [hs]
    linear_combination -h
  · rintro ⟨n, hn⟩
    exact ⟨s - n, n, by linear_combination -hn, by ring⟩

private theorem same_inverse {x y b d : ℕ}
    (hx : x * b ≡ 1 [MOD d]) (hy : y * b ≡ 1 [MOD d]) : x ≡ y [MOD d] := by
  have hb : b.Coprime d := Nat.coprime_of_mul_modEq_one x (by rwa [mul_comm])
  exact Nat.ModEq.cancel_right_of_coprime hb.symm (hx.trans hy.symm)

private theorem primes_above {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (N : ℕ) :
    ∃ s > N, s.Prime ∧ (s : ℤ) ∈ A p q := by
  let d := q - p
  have hd : d ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hlt)
  let : NeZero d := ⟨hd⟩
  have hcop : p.Coprime d := (Nat.coprime_sub_self_right hlt.le).mpr
    ((Nat.coprime_primes hp hq).mpr hlt.ne)
  let u := ZMod.unitOfCoprime p hcop
  obtain ⟨s, hs, hprime, hres⟩ := Nat.forall_exists_prime_gt_and_eq_mod u⁻¹.isUnit N
  refine ⟨s, hs, hprime, (mem_progression hlt.le).mpr ?_⟩
  apply (ZMod.natCast_eq_natCast_iff (s * p) 1 d).mp
  rw [Nat.cast_mul, Nat.cast_one, hres, ← ZMod.coe_unitOfCoprime p hcop]
  exact Units.inv_mul u

private theorem step {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    let y := f (p, q)
    y.1.Prime ∧ y.2.Prime ∧ y.1 < y.2 ∧
    y.1 * p ≡ 1 [MOD q - p] ∧ y.2 * p ≡ 1 [MOD q - p] ∧
    (∀ z : ℕ, z.Prime → z * p ≡ 1 [MOD q - p] → y.1 ≤ z) ∧
    (∀ z : ℕ, z.Prime → z * p ≡ 1 [MOD q - p] → y.1 < z → y.2 ≤ z) := by
  obtain ⟨u, _, hup, hua⟩ := primes_above hp hq hlt 0
  have ha : (first p q).Prime ∧ (first p q : ℤ) ∈ A p q :=
    Nat.sInf_mem (show {x : ℕ | x.Prime ∧ (x : ℤ) ∈ A p q}.Nonempty from ⟨u, hup, hua⟩)
  obtain ⟨v, hv, hvp, hva⟩ := primes_above hp hq hlt (first p q)
  have hb : (second p q).Prime ∧ (second p q : ℤ) ∈ A p q ∧ first p q < second p q :=
    Nat.sInf_mem (show {x : ℕ | x.Prime ∧ (x : ℤ) ∈ A p q ∧ first p q < x}.Nonempty from
      ⟨v, hvp, hva, hv⟩)
  exact ⟨ha.1, hb.1, hb.2.2, (mem_progression hlt.le).mp ha.2,
    (mem_progression hlt.le).mp hb.2.1,
    fun z hz hr => Nat.sInf_le (show z.Prime ∧ (z : ℤ) ∈ A p q from
      ⟨hz, (mem_progression hlt.le).mpr hr⟩),
    fun z hz hr h => Nat.sInf_le (show z.Prime ∧ (z : ℤ) ∈ A p q ∧ first p q < z from
      ⟨hz, (mem_progression hlt.le).mpr hr, h⟩)⟩

theorem refinement {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    let y := f (p, q)
    (q - p) ∣ (y.2 - y.1) ∧
      ∀ z : ℕ, z.Prime → z ≡ y.1 [MOD y.2 - y.1] → y.1 ≤ z := by
  obtain ⟨_, _, h, hr, hs, hmin, _⟩ := step hp hq hlt
  have hd := (Nat.modEq_iff_dvd' h.le).mp (same_inverse hr hs)
  exact ⟨hd, fun z hz he => hmin z hz (((he.of_dvd hd).mul_right p).trans hr)⟩

lemma plateau {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hcanonical : ∀ z : ℕ, z.Prime → z ≡ p [MOD q - p] → p ≤ z) :
    let y := f (p, q)
    y.2 - y.1 = q - p → f y = (p, q) := by
  intro y h
  let z := f y
  obtain ⟨hr, hs, hrs, hrp, _⟩ := step hp hq hlt
  obtain ⟨hu, _, huv, hur, _, hmin, hnext⟩ := step hr hs hrs
  obtain ⟨hd, _⟩ := refinement hp hq hlt
  obtain ⟨he, _⟩ := refinement hr hs hrs
  have hpr : p * y.1 ≡ 1 [MOD q - p] := by simpa only [mul_comm] using hrp
  have hclass : z.1 ≡ p [MOD q - p] := same_inverse (hur.of_dvd hd) hpr
  have hlo : p ≤ z.1 := hcanonical _ hu hclass
  have hpq : q ≡ p [MOD q - p] := Nat.modEq_sub hlt.le
  have hr' : p * y.1 ≡ 1 [MOD y.2 - y.1] := h ▸ hpr
  have hfst : z.1 = p := le_antisymm (hmin p hp hr') hlo
  have hqr : q * y.1 ≡ 1 [MOD y.2 - y.1] := h ▸ ((hpq.mul_right y.1).trans hpr)
  have hupper : z.2 ≤ q := hnext q hq hqr (by change z.1 < q; rwa [hfst])
  have hgap : y.2 - y.1 ≤ z.2 - z.1 := Nat.le_of_dvd (Nat.sub_pos_of_lt huv) he
  exact Prod.ext hfst (by change z.2 = q; omega)

private theorem swap (p q : ℕ) : f (p, q) = f (q, p) := by
  have comm (a b : ℕ) : A a b ⊆ A b a := by
    rintro s ⟨m, n, h, rfl⟩
    exact ⟨n, m, by rwa [add_comm], add_comm ..⟩
  have he := Set.Subset.antisymm (comm p q) (comm q p)
  simp only [f, first, second, he]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6d1c940463b3872b061cb2365eedac1e1c21e942/reductions/mo-139058.R2.lean#L442-L479
/-- Orbit facts after the first image. Crossing a plateau already gives
a repeated pair. The remaining case has strictly increasing gaps. -/
lemma orbit {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    let x := fun n : ℕ => f^[n] (f (p,q))
    let d := fun n => (x n).2 - (x n).1
    (∀ n, (x n).1.Prime) ∧ (∀ n, 0 < d n) ∧
    (∀ n, (x n).1 * (x (n+1)).1 ≡ 1 [MOD d n]) ∧
    ((¬ ∃ i j : ℕ, i < j ∧ x i = x j) → StrictMono d) := by
  intro x d
  have sx (n : ℕ) : x (n + 1) = f (x n) := Function.iterate_succ_apply' _ _ _
  have good n : (x n).1.Prime ∧ (x n).2.Prime ∧ (x n).1 < (x n).2 := by
    induction n with
    | zero =>
      obtain ⟨ha, hb, hab, _⟩ := step hp hq hlt
      exact ⟨ha, hb, hab⟩
    | succ n ih =>
      obtain ⟨ha, hb, hab, _⟩ := step ih.1 ih.2.1 ih.2.2
      rw [sx]
      exact ⟨ha, hb, hab⟩
  have canonical n : ∀ z : ℕ, z.Prime → z ≡ (x n).1 [MOD d n] → (x n).1 ≤ z := by
    cases n with
    | zero => exact (refinement hp hq hlt).2
    | succ n =>
      simpa only [d, sx] using (refinement (good n).1 (good n).2.1 (good n).2.2).2
  have divs n : d n ∣ d (n + 1) := by
    simpa only [d, sx] using (refinement (good n).1 (good n).2.1 (good n).2.2).1
  have invs n : (x n).1 * (x (n + 1)).1 ≡ 1 [MOD d n] := by
    simpa only [d, sx, mul_comm] using (step (good n).1 (good n).2.1 (good n).2.2).2.2.2.1
  have pos n : 0 < d n := Nat.sub_pos_of_lt (good n).2.2
  refine ⟨fun n => (good n).1, pos, invs, fun nr => strictMono_nat_of_lt_succ fun n => ?_⟩
  refine lt_of_le_of_ne (Nat.le_of_dvd (pos _) (divs n)) ?_
  intro eq
  have ret : d (n+1) = d n → x (n+2) = x n := by
    simpa only [d, show n + 2 = (n + 1) + 1 by rfl, sx, Prod.mk.eta] using
      plateau (good n).1 (good n).2.1 (good n).2.2 (canonical n)
  exact nr ⟨n, n+2, by omega, (ret eq.symm).symm⟩

/-- A repeated state supplies both observations, including a single bound
for products on all index progressions. -/
lemma periodic (x : ℕ → ℕ × ℕ) (sx : ∀ i, x (i+1) = f (x i))
    (pos : ∀ i, 0 < (x i).2 - (x i).1)
    (rep : ∃ i j : ℕ, i < j ∧ x i = x j) :
    let D := fun i => (x i).2 - (x i).1
    let P := fun i => (x i).1 * (x (i+1)).1
    (∃ u v : ℕ, 0 < v ∧ ∀ i, ∃ w : ℕ, 0 < w ∧ ∀ k,
      D (u+v*(i+w*k)) ≡ D (u+v*i) [MOD P (u+v*i)]) ∧
    (∃ B : ℕ, ∀ u v : ℕ, 0 < v → ∃ k, P (u+v*k) ≤ 1 + D (u+v*k)*B) := by
  intro D P
  obtain ⟨i,j,lt,eq⟩ := rep
  let h := j-i
  have hh : 0 < h := by unfold h; omega
  have step' (n : ℕ) (hn : i ≤ n) : x (n+h) = x n := by
    induction n, hn using Nat.le_induction with
    | base => rw [show i+h = j by unfold h; omega]; exact eq.symm
    | succ n _ ih =>
      rw [show n+1+h = n+h+1 by omega, sx, ih, sx]
  have shift (k : ℕ) : x (i+h*k) = x i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← add_assoc, step' _ (by omega), ih]
  constructor
  · refine ⟨i, h, hh, fun n => ⟨1, by decide, fun k => ?_⟩⟩
    simp only [D, shift, Nat.ModEq.refl]
  · let B := (Finset.range j).sup P
    have bound (n : ℕ) : P n ≤ B := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases hn : n < j
        · exact Finset.le_sup (f := P) (Finset.mem_range.mpr hn)
        have hni : i ≤ n-h := by unfold h; omega
        have he : x n = x (n-h) := by
          simpa only [Nat.sub_add_cancel (by omega : h ≤ n)] using step' (n-h) hni
        have hP : P n = P (n-h) := by simp only [P, sx, he]
        rw [hP]
        exact ih _ (by omega)
    refine ⟨B, fun u v _ => ⟨0, ?_⟩⟩
    simp only [mul_zero, add_zero]
    have hd : 1 ≤ D u := pos u
    exact (bound u).trans ((Nat.le_mul_of_pos_left B hd).trans (by omega))

/-- On some arithmetic sampling of the orbit, each sampled gap recurs
modulo its own adjacent product along a progression through that sample. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p+58 < q →
    let x := fun i : ℕ => f^[i] (f (p,q))
    let D := fun i => (x i).2 - (x i).1
    let P := fun i => (x i).1 * (x (i+1)).1
    ∃ u v : ℕ, 0 < v ∧ ∀ i, ∃ w : ℕ, 0 < w ∧ ∀ k,
      D (u+v*(i+w*k)) ≡ D (u+v*i) [MOD P (u+v*i)]

/-- One bound on the quotient suffices if attained somewhere in every
infinite arithmetic progression of indices. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p+58 < q →
    let x := fun i : ℕ => f^[i] (f (p,q))
    let D := fun i => (x i).2 - (x i).1
    let P := fun i => (x i).1 * (x (i+1)).1
    ∃ B : ℕ, ∀ u v : ℕ, 0 < v → ∃ k, P (u+v*k) ≤ 1 + D (u+v*k)*B

theorem main : H1 → H2 → OMA.R_mo_139058_R1_H2_R1.H2 := by
  intro ret obs p q hp hq hgap
  have ordered (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (h : a+58 < b) :
      ∃ i j : ℕ, i < j ∧ f^[i] (f (a,b)) = f^[j] (f (a,b)) := by
    let x := fun i : ℕ => f^[i] (f (a,b))
    let D := fun i => (x i).2 - (x i).1
    obtain ⟨prime, _, inv, inc⟩ := orbit ha hb (by omega)
    by_contra nr
    exact obstruction (fun i => (x i).1) (fun i => (x (i+1)).1) D
      prime (fun i => prime (i+1)) inv (ret a b ha hb h) (obs a b ha hb h) (inc nr)
  have rep : ∃ i j : ℕ, i < j ∧ f^[i] (f (p,q)) = f^[j] (f (p,q)) := by
    rcases hgap with h | h
    · exact ordered p q hp hq h
    · rw [swap p q]
      exact ordered q p hq hp h
  obtain ⟨i,j,hij,he⟩ := rep
  exact ⟨i+1, j+1, by omega, by simpa only [Function.iterate_succ_apply] using he⟩

/-- Both inputs are necessary as well. -/
theorem necessary (rep : OMA.R_mo_139058_R1_H2_R1.H2) : H1 ∧ H2 := by
  have aux (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p+58 < q) :
      let x := fun i : ℕ => f^[i] (f (p,q))
      let D := fun i => (x i).2 - (x i).1
      let P := fun i => (x i).1 * (x (i+1)).1
      (∃ u v : ℕ, 0 < v ∧ ∀ i, ∃ w : ℕ, 0 < w ∧ ∀ k,
        D (u+v*(i+w*k)) ≡ D (u+v*i) [MOD P (u+v*i)]) ∧
      (∃ B : ℕ, ∀ u v : ℕ, 0 < v → ∃ k, P (u+v*k) ≤ 1 + D (u+v*k)*B) := by
    intro x D P
    refine periodic x (fun _ => Function.iterate_succ_apply' _ _ _)
      (orbit hp hq (by omega)).2.1 ?_
    obtain ⟨i,j,hij,he⟩ := rep p q hp hq (Or.inl h)
    exact ⟨i, j, hij, by simpa only [x, Function.iterate_succ_apply,
      Function.iterate_succ_apply'] using
        (show f^[i+1] (p,q) = f^[j+1] (p,q) by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', he])⟩
  exact ⟨fun p q hp hq h => (aux p q hp hq h).1,
    fun p q hp hq h => (aux p q hp hq h).2⟩

end OMA.R_mo_139058_R1_H2_R1_H2_R1
