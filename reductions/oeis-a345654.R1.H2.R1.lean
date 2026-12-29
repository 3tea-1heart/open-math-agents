import OMAReductions.R_oeis_a345654_R1

-- Reduction oeis-a345654.R1.H2.R1 of step oeis-a345654.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a345654_R1_H2_R1

open OMA.S_oeis_a345654


-- For dyadic bands of radii u+2 use the interior side at distance s.
-- H1 counts tuples avoiding small divisors. H2 counts possible losses
-- to semiprimes on a larger set, with multiplicity.
def H1 : Prop :=
  let T := fun z : ℕ × ℕ =>
    let u := z.1
    let t := 6*u^2+2*z.2
    ({t+8*u+1, t+8*u+3, t+20*u+15, t+20*u+19, t+32*u+43} : Finset ℕ)
  let B := fun k : ℕ =>
    ((Finset.Ico (2^k) (2^(k+1))) ×ˢ (Finset.Icc 2 (2^(k+1)))).filter
      (fun z : ℕ × ℕ => z.2 ≤ z.1 ∧ 5 ∣ 6*z.1^2+2*z.2+32*z.1+45)
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
    7 * (2^k)^2 ≤ (k+2)^5 * ((B k).filter fun z =>
      ∀ n ∈ T z, n^9 < n.minFac^19).card

def H2 : Prop :=
  let T := fun z : ℕ × ℕ =>
    let u := z.1
    let t := 6*u^2+2*z.2
    ({t+8*u+1, t+8*u+3, t+20*u+15, t+20*u+19, t+32*u+43} : Finset ℕ)
  let B := fun k : ℕ =>
    ((Finset.Ico (2^k) (2^(k+1))) ×ˢ (Finset.Icc 2 (2^(k+1)))).filter
      (fun z : ℕ × ℕ => z.2 ≤ z.1 ∧ 5 ∣ 6*z.1^2+2*z.2+32*z.1+45)
  let E := fun z => ((T z).filter fun n =>
    n.minFac^2 ≤ n ∧ n^9 < n.minFac^19 ∧ (n/n.minFac).Prime).card
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    (k+2)^5 * (∑ z ∈ ((B k).filter fun z =>
      ∀ n ∈ T z, n^5 < n.minFac^11), E z) < 7 * (2^k)^2

-- A local inverse on the positive quadrant suffices for exact counting.
lemma r_at_side {r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) :
    ring (ringStart r + r + (s-1)) = r := by
  have hr : 0 < r := by omega
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨by omega, fun _ => by omega, ?_⟩
  intro n hn _ ht
  have hmul := Nat.mul_le_mul (show r+1 ≤ n by omega) (show r ≤ n-1 by omega)
  unfold ringStart at ht
  have ho : s-1 ≤ r := by omega
  have hh := Nat.mul_le_mul_left (3*r) (Nat.sub_le r 1)
  nlinarith only [ht, ho, hh, hmul, hr]

lemma at_side {r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) :
    spiral (ringStart r + r + (s-1)) = ((r:ℤ)-s, (s:ℤ)) := by
  have hr : 0 < r := by omega
  unfold spiral
  rw [if_neg (by omega), r_at_side hs hsr]
  have ho : ringStart r+r+(s-1)-ringStart r = s-1+r := by omega
  simp only [ho, Nat.add_div_right _ hr, Nat.div_eq_of_lt (show s-1<r by omega),
    Nat.add_mod_right, Nat.mod_eq_of_lt (show s-1<r by omega)]
  congr 1 <;> omega

lemma side_label {r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) :
    label (ringStart r+r+(s-1)) + 4*r = 6*r^2+2*s+1 := by
  have he : r - 1 + 1 = r := by omega
  have hse : s - 1 + 1 = s := by omega
  unfold label ringStart
  nlinarith [congrArg (fun u => 6*r*u) he]

lemma side_region {r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) :
    InRegion (ringStart r+r+(s-1)) := by
  have hh : (label (ringStart r+r+(s-1)):ℤ) + 4*r = 6*(r:ℤ)^2+2*s+1 := by
    exact_mod_cast side_label hs hsr
  unfold InRegion
  rw [r_at_side hs hsr]
  dsimp
  left
  have he : (s:ℤ) ≤ r := by exact_mod_cast hsr
  constructor <;> nlinarith

lemma side_inverse {i : ℕ} {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (he : spiral i = (x,y)) :
    i = ringStart (x+y).toNat + (x+y).toNat + (y.toNat-1) := by
  by_cases hi : i = 0
  · simp [hi, spiral] at he
    omega
  let r := ring i
  let m := i - ringStart r
  have hlow : ringStart r ≤ i :=
    Nat.findGreatest_spec (P := fun t => ringStart t ≤ i) (m := 0) (Nat.zero_le i) (by
      simp [ringStart]; omega)
  have hdiv : r * (m / r) + m % r = m := Nat.div_add_mod ..
  have hm : m = i - ringStart r := rfl
  unfold spiral at he
  rw [if_neg hi] at he
  change (match m/r with
    | 0 => ((r:ℤ), 1 - (r:ℤ) + (m%r:ℕ))
    | 1 => ((r:ℤ) - (m%r:ℕ) - 1, (m%r:ℕ) + (1:ℤ))
    | 2 => (-((m%r:ℕ):ℤ) - 1, (r:ℤ))
    | 3 => (-(r:ℤ), (r:ℤ) - (m%r:ℕ) - 1)
    | 4 => (-(r:ℤ) + (m%r:ℕ) + 1, -((m%r:ℕ):ℤ) - 1)
    | _ => (((m%r:ℕ):ℤ) + 1, -(r:ℤ))) = (x,y) at he
  split at he <;> simp only [Prod.mk.injEq] at he
  · have hr : 0 < r := by omega
    have := Nat.mod_lt m hr
    omega
  · rename_i hq
    rw [hq, Nat.mul_one] at hdiv
    rw [show (x+y).toNat = r by omega]
    omega
  all_goals omega

lemma side_unique {i j : ℕ} {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hi : spiral i = (x,y)) (hj : spiral j = (x,y)) : i = j :=
  (side_inverse hx hy hi).trans (side_inverse hx hy hj).symm

set_option maxHeartbeats 1200000 in
lemma neighbor_chart {x y u v : ℤ} :
    Neighbor (x,y) (u,v) ↔
      (u,v) = (x,y-1) ∨ (u,v) = (x-1,y) ∨
      (u,v) = (x+1,y-1) ∨ (u,v) = (x-1,y+1) ∨
      (u,v) = (x+1,y) ∨ (u,v) = (x,y+1) := by
  simp only [Neighbor, Prod.mk.injEq]
  omega

lemma neighbor_indices {i b c d e f g j : ℕ} {x y : ℤ} (hx : 1 < x) (hy : 1 < y)
    (hi : spiral i = (x,y))
    (hb : spiral b = (x,y-1)) (hc : spiral c = (x-1,y))
    (hd : spiral d = (x+1,y-1)) (he : spiral e = (x-1,y+1))
    (hf : spiral f = (x+1,y)) (hg : spiral g = (x,y+1)) :
    Neighbor (spiral i) (spiral j) ↔
      j = b ∨ j = c ∨ j = d ∨ j = e ∨ j = f ∨ j = g := by
  rw [hi]
  constructor
  · intro h
    obtain ⟨u,v,hj⟩ : ∃ u v, spiral j = (u,v) := ⟨_,_,rfl⟩
    rw [hj, neighbor_chart] at h
    rcases h with h|h|h|h|h|h
    · exact Or.inl (side_unique (by omega) (by omega) (hj.trans h) hb)
    · exact Or.inr (Or.inl (side_unique (by omega) (by omega) (hj.trans h) hc))
    · exact Or.inr (Or.inr (Or.inl (side_unique (by omega) (by omega) (hj.trans h) hd)))
    · right; right; right; left
      exact side_unique (by omega) (by omega) (hj.trans h) he
    · right; right; right; right; left
      exact side_unique (by omega) (by omega) (hj.trans h) hf
    · right; right; right; right; right
      exact side_unique (by omega) (by omega) (hj.trans h) hg
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;>
      simp only [hb, hc, hd, he, hf, hg, neighbor_chart] <;> simp

lemma five_exact (good : ℕ → Prop) {i b c d e f g : ℕ}
    (hn : ∀ j, Neighbor (spiral i) (spiral j) ↔
      j = b ∨ j = c ∨ j = d ∨ j = e ∨ j = f ∨ j = g)
    (hord : b < c ∧ c < d ∧ d < e ∧ e < f)
    (hp : good (label b) ∧ good (label c) ∧ good (label d) ∧
      good (label e) ∧ good (label f) ∧ ¬ good (label g)) :
    {j : ℕ | Neighbor (spiral i) (spiral j) ∧ good (label j)}.ncard = 5 := by
  let A : Finset ℕ := {b,c,d,e,f}
  have hset : {j : ℕ | Neighbor (spiral i) (spiral j) ∧ good (label j)} =
      (A : Set ℕ) := by
    ext j
    simp only [Set.mem_ofPred_eq, hn, A, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h, h'⟩
      rcases h with h|h|h|h|h|h
      all_goals first | exact False.elim (hp.2.2.2.2.2 (h ▸ h')) | tauto
    · rintro (rfl|rfl|rfl|rfl|rfl) <;> tauto
  rw [hset, Set.ncard_coe_finset]
  have hb : b ∉ ({c,d,e,f} : Finset ℕ) := by simp; omega
  have hc : c ∉ ({d,e,f} : Finset ℕ) := by simp; omega
  have hd : d ∉ ({e,f} : Finset ℕ) := by simp; omega
  have he : e ∉ ({f} : Finset ℕ) := by simp; omega
  unfold A
  rw [Finset.card_insert_of_notMem hb, Finset.card_insert_of_notMem hc,
    Finset.card_insert_of_notMem hd, Finset.card_insert_of_notMem he, Finset.card_singleton]

set_option maxHeartbeats 1000000 in
lemma face_witness (good : ℕ → Prop)
    (hfive : ∀ n : ℕ, 5 < n → 5 ∣ n → ¬good n)
    {u s : ℕ} (hs : 2 ≤ s) (hu : s ≤ u)
    (hpr :
      let t := 6*u^2+2*s
      good (t+8*u+1) ∧ good (t+8*u+3) ∧
      good (t+20*u+15) ∧ good (t+20*u+19) ∧
      good (t+32*u+43) ∧ 5 ∣ t+32*u+45) :
    ∃ i, (InRegion i ∧
      {j : ℕ | Neighbor (spiral i) (spiral j) ∧ good (label j)}.ncard = 5) ∧
      u < i ∧ label i = 6*u^2+2*s+20*u+17 := by
  let P := fun r z : ℕ => ringStart r + r + (z-1)
  let i := P (u+2) s
  let b := P (u+1) (s-1)
  let c := P (u+1) s
  let d := P (u+2) (s-1)
  let e := P (u+2) (s+1)
  let f := P (u+3) s
  let g := P (u+3) (s+1)
  let x : ℤ := u+2-(s:ℤ)
  let y : ℤ := s
  have hx : 1 < x := by unfold x; omega
  have hy : 1 < y := by unfold y; omega
  have hi : spiral i = (x,y) := at_side (by omega) (by omega)
  have hb : spiral b = (x,y-1) := by
    unfold b P x y
    rw [at_side (by omega) (by omega)]
    congr 1 <;> omega
  have hc : spiral c = (x-1,y) := by
    unfold c P x y
    rw [at_side (by omega) (by omega)]
    congr 1; omega
  have hd : spiral d = (x+1,y-1) := by
    unfold d P x y
    rw [at_side (by omega) (by omega)]
    congr 1 <;> omega
  have he : spiral e = (x-1,y+1) := by
    unfold e P x y
    rw [at_side (by omega) (by omega)]
    congr 1; omega
  have hf : spiral f = (x+1,y) := by
    unfold f P x y
    rw [at_side (by omega) (by omega)]
    congr 1; omega
  have hg : spiral g = (x,y+1) := by
    unfold g P x y
    rw [at_side (by omega) (by omega)]
    congr 1; omega
  let t := 6*u^2+2*s
  have lb : label b = t+8*u+1 := by
    have h := side_label (r := u+1) (s := s-1) (by omega) (by omega)
    unfold b P t
    nlinarith [show s-1+1=s by omega]
  have lc : label c = t+8*u+3 := by
    have h := side_label (r := u+1) (s := s) (by omega) (by omega)
    unfold c P t
    nlinarith
  have ld : label d = t+20*u+15 := by
    have h := side_label (r := u+2) (s := s-1) (by omega) (by omega)
    unfold d P t
    nlinarith [show s-1+1=s by omega]
  have le : label e = t+20*u+19 := by
    have h := side_label (r := u+2) (s := s+1) (by omega) (by omega)
    unfold e P t
    nlinarith
  have lf : label f = t+32*u+43 := by
    have h := side_label (r := u+3) (s := s) (by omega) (by omega)
    unfold f P t
    nlinarith
  have lg : label g = t+32*u+45 := by
    have h := side_label (r := u+3) (s := s+1) (by omega) (by omega)
    unfold g P t
    nlinarith
  have li : label i = t+20*u+17 := by
    have h := side_label (r := u+2) (s := s) (by omega) (by omega)
    unfold i P t
    nlinarith
  refine ⟨i, ⟨side_region (by omega) (by omega), ?_⟩, by unfold i P; omega, li⟩
  apply five_exact good (fun _ => neighbor_indices hx hy hi hb hc hd he hf hg)
  · unfold label at lb lc ld le lf
    omega
  rw [lb,lc,ld,le,lf,lg]
  obtain ⟨p₁,p₂,p₃,p₄,p₅,h₆⟩ := hpr
  exact ⟨p₁,p₂,p₃,p₄,p₅,hfive _ (by omega) h₆⟩

-- On the line (u,s) = (11v,6v), two residue choices suffice to avoid
-- any fixed list of prime factors.

lemma avoid_moduli (S : Finset ℕ) (hpr : ∀ p ∈ S, Nat.Prime p) (B : ℕ) :
    let L := fun t : ℕ => 726*t^2
    let P := fun t => (L t+100*t+1)*(L t+100*t+3)*(L t+232*t+15)*
      (L t+232*t+19)*(L t+364*t+43)
    ∃ t : ℕ, B < t ∧ 5 ∣ L t+364*t+45 ∧ ∀ p ∈ S, ¬p ∣ P t := by
  intro L P
  let A := P 0
  let F := S.filter (fun p => ¬p ∣ A)
  let m := ∏ p ∈ F, p
  have mpos : 0 < m := Finset.prod_pos (fun p hp =>
    (hpr p (Finset.mem_filter.mp hp).1).pos)
  have apos : 0 < A := by decide
  have cp : m.Coprime A := by
    apply Nat.Coprime.prod_left
    intro p hp
    exact (hpr p (Finset.mem_filter.mp hp).1).coprime_iff_not_dvd.mpr
      (Finset.mem_filter.mp hp).2
  obtain ⟨b,hb,ha⟩ := Nat.chineseRemainder cp 0 1
  let t := b + (B+1)*(m*A)
  have aux (d : ℕ) (hd : d ∣ m*A) : t ≡ b [MOD d] := by
    have hv : (B+1)*(m*A) ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)
    simpa only [Nat.add_zero] using (Nat.ModEq.refl b).add hv
  have hm : t ≡ 0 [MOD m] := (aux m (dvd_mul_right ..)).trans hb
  have hA : t ≡ 1 [MOD A] := (aux A (dvd_mul_left ..)).trans ha
  have modpart (d v : ℕ) (hv : t ≡ v [MOD d]) (i j : ℕ) :
      L t+i*t+j ≡ L v+i*v+j [MOD d] :=
    (((Nat.ModEq.refl 726).mul (hv.pow 2)).add
      ((Nat.ModEq.refl i).mul hv)).add (Nat.ModEq.refl j)
  have modP (d v : ℕ) (hv : t ≡ v [MOD d]) : P t ≡ P v [MOD d] :=
    ((((modpart _ _ hv 100 1).mul (modpart _ _ hv 100 3)).mul
      (modpart _ _ hv 232 15)).mul (modpart _ _ hv 232 19)).mul (modpart _ _ hv 364 43)
  refine ⟨t, ?_, ?_, ?_⟩
  · have hw := Nat.le_mul_of_pos_right (B+1) (Nat.mul_pos mpos apos)
    unfold t
    omega
  · exact ((modpart _ _ hA 364 45).dvd_iff (show 5 ∣ A by decide)).mpr (by decide)
  · intro p hp hbad
    by_cases hd : p ∣ A
    · have ht := ((modP _ _ hA).dvd_iff hd).mp hbad
      have he : Nat.gcd A (P 1) = 1 := by decide
      exact (hpr p hp).not_dvd_one (he ▸ Nat.dvd_gcd hd ht)
    · have hpm : p ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hp,hd⟩)
      exact hd (((modP _ _ hm).dvd_iff hpm).mp hbad)

lemma fixed_sieve_infinite (B : ℕ) (hB : 5 ≤ B) :
    {i : ℕ | InRegion i ∧
      {j : ℕ | Neighbor (spiral i) (spiral j) ∧ B < (label j).minFac}.ncard = 5}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  let S := (Finset.range (B+1)).filter Nat.Prime
  obtain ⟨v,hv,hdiv,havoid⟩ := avoid_moduli S
    (fun _ hp => (Finset.mem_filter.mp hp).2) N
  let u := 11*v
  let s := 6*v
  let t := 6*u^2+2*s
  let M := (t+8*u+1)*(t+8*u+3)*(t+20*u+15)*(t+20*u+19)*(t+32*u+43)
  have hm : M = (726*v^2+100*v+1)*(726*v^2+100*v+3)*(726*v^2+232*v+15)*
      (726*v^2+232*v+19)*(726*v^2+364*v+43) := by
    unfold M t u s
    ring
  have hgood (x : ℕ) (hx : 1 < x) (hd : x ∣ M) : B < x.minFac := by
    by_contra! hl
    have hp : x.minFac ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), Nat.minFac_prime (by omega)⟩
    apply havoid _ hp
    rw [hm] at hd
    exact dvd_trans (Nat.minFac_dvd x) hd
  have hs : 2 ≤ s := by unfold s; omega
  have hu : s ≤ u := by unfold s u; omega
  have he : 5 ∣ t+32*u+45 := by
    rw [show t+32*u+45 = 726*v^2+364*v+45 by unfold t u s; ring]
    exact hdiv
  have hb (n : ℕ) (_ : 5 < n) (hh : 5 ∣ n) : ¬ B < n.minFac :=
    not_lt.mpr ((Nat.minFac_le_of_dvd (by decide : 2 ≤ 5) hh).trans hB)
  have ht : ∀ x : ℕ, x ∣ M → 1 < x → B < x.minFac := fun x h hx => hgood x hx h
  have big : 2 ≤ u := by omega
  have hp :
      B < (t+8*u+1).minFac ∧ B < (t+8*u+3).minFac ∧
      B < (t+20*u+15).minFac ∧ B < (t+20*u+19).minFac ∧
      B < (t+32*u+43).minFac ∧ 5 ∣ t+32*u+45 := by
    refine ⟨ht _ ?_ (by omega), ht _ ?_ (by omega), ht _ ?_ (by omega),
      ht _ ?_ (by omega), ht _ ?_ (by omega), he⟩
    all_goals unfold M
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
    · exact dvd_mul_left ..
  obtain ⟨i,hi,hgt,_⟩ := face_witness (fun n => B < n.minFac) hb hs hu hp
  exact ⟨i,hi,lt_trans (by unfold u; omega : N < u) hgt⟩

-- Check one large actual witness by screening the product only once.
lemma prime_of_screen {P m : ℕ}
    (screen : ∀ p : ℕ, 2 ≤ p → p ≤ 41000 → ¬p ∣ P)
    (h : m ∣ P) (hlo : 1 < m) (hhi : m ≤ 41000^2) : m.Prime := by
  by_contra hb
  have hw := Nat.minFac_sq_le_self (by omega : 0 < m) hb
  have hmax : m.minFac ≤ 41000 := by nlinarith
  exact screen _ (Nat.minFac_prime (by omega : m ≠ 1)).two_le hmax
    (dvd_trans (Nat.minFac_dvd m) h)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1200000 in
lemma large_screen :
    let P : ℕ := 1617053357*1617053359*1617250363*1617250367*1617447383
    ∀ p : ℕ, 2 ≤ p → p ≤ 41000 → ¬p ∣ P := by
  intro P
  let scan := Nat.rec (motive := fun _ => Bool) true
    (fun k prev => decide (P % (k+2) ≠ 0) && prev)
  have ok : scan 40999 = true := by decide +kernel
  have hs (n : ℕ) : scan n = true → ∀ p : ℕ, 2 ≤ p → p ≤ n+1 → ¬p ∣ P := by
    induction n with
    | zero => intro _ p _ _; omega
    | succ n ih =>
      intro h p ha hb
      change (decide (P % (n+2) ≠ 0) && scan n) = true at h
      obtain ⟨hh,h⟩ := Bool.and_eq_true_iff.mp h
      by_cases he : p=n+2
      · rw [he]
        exact fun ht => of_decide_eq_true hh (Nat.mod_eq_zero_of_dvd ht)
      · exact ih h p ha (by omega)
  exact hs _ ok

lemma excludes_five (n : ℕ) (hn : 5 < n) (h5 : 5 ∣ n) (hp : n.Prime) : False := by
  rcases (Nat.dvd_prime hp).mp h5 with h|h <;> omega

lemma large_primes :
    let u : ℕ := 16416
    let s : ℕ := 5846
    let t := 6*u^2+2*s
    (t+8*u+1).Prime ∧ (t+8*u+3).Prime ∧
    (t+20*u+15).Prime ∧ (t+20*u+19).Prime ∧
    (t+32*u+43).Prime ∧ 5 ∣ t+32*u+45 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,by decide⟩
  all_goals exact prime_of_screen large_screen (by decide) (by decide) (by decide)

lemma large_witness : ∃ i, (InRegion i ∧ HasFive i) ∧ label i = 1617250365 := by
  obtain ⟨i,hi,_,hl⟩ := face_witness Nat.Prime excludes_five (u := 16416) (s := 5846)
    (by decide) (by decide) large_primes
  exact ⟨i,hi,hl⟩

-- A survivor with a composite label must contribute to the loss sum.
lemma relax_roughness {n : ℕ} (h : n^9 < n.minFac^19) :
    n^5 < n.minFac^11 := by
  by_contra! hq
  have h₁ := Nat.pow_le_pow_left hq 9
  have h₂ := Nat.pow_lt_pow_left h (by decide : (5:ℕ) ≠ 0)
  rw [← pow_mul, ← pow_mul] at h₁ h₂
  have hp : 0 < n.minFac := Nat.minFac_pos n
  have h₃ : n.minFac^95 ≤ n.minFac^99 := Nat.pow_le_pow_right hp (by decide)
  exact (not_lt_of_ge (h₃.trans h₁)) h₂

lemma medium_cofactor {n : ℕ} (hn : 1 < n) (h : n^9 < n.minFac^19)
    (hc : ¬n.Prime) : n.minFac ^ 2 ≤ n ∧ (n/n.minFac).Prime := by
  have hp : 0 < n.minFac := Nat.minFac_pos n
  have hpos : 0 < n := by omega
  have hsq := Nat.minFac_sq_le_self hpos hc
  refine ⟨hsq, ?_⟩
  have hq : n.minFac ≤ n/n.minFac := Nat.minFac_le_div hpos hc
  by_contra hbad
  have hqq : 0 < n/n.minFac := by omega
  have h₂ : n.minFac ≤ (n/n.minFac).minFac := by
    apply Nat.minFac_le_of_dvd
    · have hpp := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
      exact (Nat.minFac_prime (by omega : n/n.minFac ≠ 1)).two_le
    · exact dvd_trans (Nat.minFac_dvd _) (Nat.div_dvd_of_dvd (Nat.minFac_dvd n))
  have h₃ : n.minFac ^ 3 ≤ n := by
    rw [pow_succ]
    exact (Nat.le_div_iff_mul_le hp).mp
      ((Nat.pow_le_pow_left h₂ 2).trans (Nat.minFac_sq_le_self hqq hbad))
  have h₄ := Nat.pow_le_pow_left h₃ 9
  rw [← pow_mul] at h₄
  exact (not_lt_of_ge ((Nat.pow_le_pow_right hp (by decide : 19 ≤ 3*9)).trans h₄)) h

lemma sieve_escape {α : Type} (B : Finset α) (T : α → Finset ℕ)
    (hpos : ∀ z ∈ B, ∀ n ∈ T z, 1 < n) :
    let A := B.filter fun z => ∀ n ∈ T z, n^9 < n.minFac^19
    let W := B.filter fun z => ∀ n ∈ T z, n^5 < n.minFac^11
    let E := fun z => ((T z).filter fun n =>
      n.minFac^2 ≤ n ∧ n^9 < n.minFac^19 ∧ (n/n.minFac).Prime).card
    (∑ z ∈ W, E z) < A.card → ∃ z ∈ B, ∀ n ∈ T z, n.Prime := by
  intro A W E he
  have haw : A ⊆ W := by
    intro z hz
    obtain ⟨hzb,ha⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzb,fun n hn => relax_roughness (ha n hn)⟩
  by_contra! hno
  have hbad (z) (hz : z ∈ A) : 1 ≤ E z := by
    obtain ⟨hzb,ha⟩ := Finset.mem_filter.mp hz
    obtain ⟨n,hn,hc⟩ := hno z hzb
    obtain ⟨hsq,hp⟩ := medium_cofactor (hpos z hzb n hn) (ha n hn) hc
    exact Finset.one_le_card.mpr ⟨n,Finset.mem_filter.mpr ⟨hn,hsq,ha n hn,hp⟩⟩
  have hsum : ∑ z ∈ A, (1:ℕ) ≤ ∑ z ∈ A, E z := Finset.sum_le_sum hbad
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
  exact (not_lt_of_ge (hsum.trans (Finset.sum_le_sum_of_subset haw))) he

theorem main : H1 → H2 → OMA.R_oeis_a345654_R1.H2 := by
  intro h₁ h₂
  let T := fun z : ℕ × ℕ =>
    let u := z.1
    let t := 6*u^2+2*z.2
    ({t+8*u+1, t+8*u+3, t+20*u+15, t+20*u+19, t+32*u+43} : Finset ℕ)
  let B := fun k : ℕ =>
    ((Finset.Ico (2^k) (2^(k+1))) ×ˢ (Finset.Icc 2 (2^(k+1)))).filter
      (fun z : ℕ × ℕ => z.2 ≤ z.1 ∧ 5 ∣ 6*z.1^2+2*z.2+32*z.1+45)
  obtain ⟨K,hK⟩ := h₂
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨k,hk,hcount⟩ := h₁ (max K N)
  have hk' := hK k (by omega)
  have hpos (z : ℕ × ℕ) (hz : z ∈ B k) (n : ℕ) (hn : n ∈ T z) : 1 < n := by
    have hlow := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2).1
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  obtain ⟨⟨u,s⟩,hmem,hprime⟩ := sieve_escape (B k) T hpos
    (lt_of_mul_lt_mul_left (lt_of_lt_of_le hk' hcount) (Nat.zero_le _))
  obtain ⟨hbox,hsu,hfive⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hbox
  have hu : 2^k ≤ u := (Finset.mem_Ico.mp hx).1
  have hs : 2 ≤ s := (Finset.mem_Icc.mp hy).1
  have hn : N ≤ u := le_trans (by omega : N ≤ k)
    ((Nat.lt_pow_self (by decide : 1 < 2)).le.trans hu)
  have hpr :
      let t := 6*u^2+2*s
      (t+8*u+1).Prime ∧ (t+8*u+3).Prime ∧
      (t+20*u+15).Prime ∧ (t+20*u+19).Prime ∧
      (t+32*u+43).Prime ∧ 5 ∣ t+32*u+45 := by
    exact ⟨hprime _ (by simp [T]), hprime _ (by simp [T]),
      hprime _ (by simp [T]), hprime _ (by simp [T]), hprime _ (by simp [T]), hfive⟩
  obtain ⟨i,hi,hgt,_⟩ := face_witness Nat.Prime excludes_five hs hsu hpr
  exact ⟨i,hi,lt_of_le_of_lt hn hgt⟩

end OMA.R_oeis_a345654_R1_H2_R1
