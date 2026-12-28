import OMAReductions.R_mo_487945_R1

open Filter OMA.S_mo_487945
noncomputable section
namespace DigitTransfer

-- In characteristic zero the residue field lifts across any nilpotent kernel.
theorem coeffSection {A K : Type} [CommRing A] [Field K] [CharZero K]
    (g : A →+* K) (hg : Function.Surjective g) (hn : IsNilpotent (RingHom.ker g)) :
    ∃ s : K →+* A, ∀ x, g (s x) = x := by
  obtain ⟨v,hv⟩ := exists_isTranscendenceBasis ℚ K
  haveI := hv.isAlgebraic_field
  haveI : Algebra.FormallySmooth ℚ K :=
    .of_algebraicIndependent_of_isSeparable hv.1
  haveI : Algebra.FormallySmooth ℤ ℚ := .of_isLocalization (nonZeroDivisors ℤ)
  haveI : Algebra.FormallySmooth ℤ K := .comp ℤ ℚ K
  exact ⟨(Algebra.FormallySmooth.liftOfSurjective (AlgHom.id ℤ K) g.toIntAlgHom hg hn).toRingHom,
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id ℤ K) g.toIntAlgHom hg hn⟩

abbrev U := Ultrafilter.of (atTop : Filter ℕ)
abbrev L := (U : Filter ℕ)

-- Dependent ultraproduct, presented as a quotient of the direct product.
def vanish (A : ℕ → Type) [∀ i, CommRing (A i)] : Ideal (∀ i, A i) where
  carrier := {x | ∀ᶠ i in L, x i = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro x y hx hy
    exact (Eventually.and hx hy).mono fun i hi => by
      change x i + y i = 0
      rw [hi.1, hi.2, add_zero]
  smul_mem' := by
    intro x y hy
    exact Eventually.mono hy fun i hi => by
      change x i * y i = 0
      rw [hi, mul_zero]

abbrev UP (A : ℕ → Type) [∀ i, CommRing (A i)] := (∀ i, A i) ⧸ vanish A

abbrev proj {A : ℕ → Type} [∀ i, CommRing (A i)] := Ideal.Quotient.mk (vanish A)

lemma proj_zero {A : ℕ → Type} [∀ i, CommRing (A i)] (x : ∀ i, A i) :
    proj x = 0 ↔ ∀ᶠ i in L, x i = 0 := Ideal.Quotient.eq_zero_iff_mem

lemma proj_eq {A : ℕ → Type} [∀ i, CommRing (A i)] (x y : ∀ i, A i) :
    proj x = proj y ↔ ∀ᶠ i in L, x i = y i := by
  rw [← sub_eq_zero, ← map_sub, proj_zero]
  simp only [Pi.sub_apply, sub_eq_zero]

lemma isFieldUP (K : ℕ → Type) [∀ i, Field (K i)] : IsField (UP K) := by
  refine ⟨⟨proj (A := K) 1, 0, ?_⟩, mul_comm, ?_⟩
  · intro h
    obtain ⟨i,hi⟩ := ((proj_zero _).mp h).exists
    exact one_ne_zero (α := K i) hi
  · intro a ha
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨proj (fun i => (x i)⁻¹), ?_⟩
    rw [← map_mul, ← map_one (proj (A := K)), proj_eq]
    exact (Ultrafilter.eventually_not.mpr (mt (proj_zero x).mpr ha)).mono
      fun i hi => mul_inv_cancel₀ hi

lemma charUP (p : ℕ → ℕ) (hp : ∀ i, i < p i) :
    CharZero (UP (fun i => ZMod (p i))) := by
  constructor
  intro a b h
  let K := fun i => ZMod (p i)
  have he : proj (A := K) a = proj (A := K) b := by
    rw [map_natCast, map_natCast]
    exact h
  obtain ⟨i,hi,hi'⟩ := (((proj_eq _ _).mp he).and
    ((eventually_ge_atTop (max a b)).filter_mono (Ultrafilter.of_le atTop))).exists
  have ha : a < p i := lt_of_le_of_lt ((le_max_left _ _).trans hi') (hp i)
  have hb : b < p i := lt_of_le_of_lt ((le_max_right _ _).trans hi') (hp i)
  change (a : ZMod (p i)) = (b : ZMod (p i)) at hi
  simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val hi

-- Only these properties of a truncated DVR are needed for digit counting.
structure Disk (A K : Type) [CommRing A] [Field K] (m : ℕ) where
  t : A
  res : A →+* K
  onto : Function.Surjective res
  ker : ∀ a, res a = 0 ↔ t ∣ a
  nil : t ^ m = 0
  reg : ∀ j, j < m → ∀ a, t ^ j * a = 0 → res a = 0

section Family
variable {A K : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, Field (K i)] {m : ℕ}
  (D : ∀ i, Disk (A i) (K i) m)

def red : UP A →+* UP K :=
  Ideal.Quotient.lift (vanish A)
    (proj.comp (RingHom.pi fun i => (D i).res.comp (Pi.evalRingHom A i))) (by
      intro x hx
      apply (proj_zero _).mpr
      exact Eventually.mono hx fun i hi => by
        change (D i).res (x i) = 0
        rw [hi,map_zero])

lemma red_proj (x : ∀ i, A i) : red D (proj x) = proj (fun i => (D i).res (x i)) := rfl

lemma red_surj : Function.Surjective (red D) := by
  intro a
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  choose y hy using fun i => (D i).onto (x i)
  exact ⟨proj y, (red_proj D y).trans (congrArg proj (funext hy))⟩

lemma red_nil : IsNilpotent (RingHom.ker (red D)) := by
  classical
  let t : ∀ i, A i := fun i => (D i).t
  have h : RingHom.ker (red D) = Ideal.span {proj t} := by
    apply le_antisymm
    · intro a ha
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
      have hh : ∀ᶠ i in L, (D i).res (x i) = 0 := (proj_zero _).mp ha
      choose! y hy using fun i (hi : (D i).res (x i) = 0) => ((D i).ker _).mp hi
      apply Ideal.mem_span_singleton.mpr
      refine ⟨proj y, ?_⟩
      rw [← map_mul]
      exact (proj_eq x _).mpr (hh.mono hy)
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, red_proj, proj_zero]
      exact Eventually.of_forall fun i => ((D i).ker _).mpr dvd_rfl
  refine ⟨m, ?_⟩
  have ht : proj t ^ m = 0 := by
    rw [← map_pow, proj_zero]
    exact Eventually.of_forall fun i => (D i).nil
  rw [h, Ideal.span_singleton_pow, ht, Ideal.span_singleton_zero, Ideal.zero_eq_bot]

abbrev param := proj fun i => (D i).t

open Polynomial

-- Vanishing at the ultraproduct parameter depends only on the order at zero.
theorem testPoly (s : UP K →+* UP A) (hs : ∀ x, red D (s x) = x)
    (P : Polynomial (UP K)) (hP : P ≠ 0) :
    eval₂RingHom s (param D) P = 0 ↔ m ≤ rootMultiplicity 0 P := by
  obtain ⟨q,hq,hn⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 0
  rw [dvd_iff_isRoot, IsRoot.def] at hn
  rw [map_zero,sub_zero] at hq
  conv_lhs => rw [hq, map_mul, map_pow]
  have ht : eval₂RingHom s (param D) X = param D := eval₂_X _ _
  rw [ht]
  constructor
  · intro he
    by_contra! hj
    apply hn
    have hz : red D (param D) = 0 := by
      rw [param, red_proj, proj_zero]
      exact Eventually.of_forall fun i => ((D i).ker _).mpr dvd_rfl
    have hc : (red D).comp s = RingHom.id _ := RingHom.ext hs
    rw [← eval₂_id, ← hc, ← hz, ← hom_eval₂, hz]
    obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (eval₂RingHom s (param D) q)
    change proj x = _ at hx
    rw [← hx] at he
    change red D (eval₂RingHom s (param D) q) = 0
    rw [← hx,red_proj,proj_zero]
    rw [param, ← map_pow, ← map_mul, proj_zero] at he
    exact he.mono fun i hi => (D i).reg _ hj _ hi
  · intro hj
    have hz : param D ^ m = 0 := by
      rw [param, ← map_pow, proj_zero]
      exact Eventually.of_forall fun i => (D i).nil
    rw [pow_eq_zero_of_le hj hz, zero_mul]
end Family

section Balls
variable {A K : Type} [CommRing A] [Field K] {m h : ℕ}
  (D : Disk A K m) (P : (Fin h → A) → Prop) (c : Fin h → A) (d : ℕ)

abbrev Ball := {x : Fin h → A // P x ∧ ∀ j, D.t ^ d ∣ x j - c j}

def nextC (y : Fin h → A) (j : Fin h) := c j + D.t ^ d * y j

def digit (x : Ball D P c d) (j : Fin h) : K :=
  D.res (Classical.choose (x.property.2 j))

lemma digit_iff (hd : d < m) (x : Ball D P c d) (y : Fin h → A) :
    digit D P c d x = (fun j => D.res (y j)) ↔
      ∀ j, D.t ^ (d+1) ∣ x.val j - nextC D c d y j := by
  rw [funext_iff]
  apply forall_congr'
  intro j
  let a := Classical.choose (x.property.2 j)
  have ha : x.val j - c j = D.t ^ d * a := Classical.choose_spec (x.property.2 j)
  change D.res a = D.res (y j) ↔ _ ∣ _ - (c j + D.t ^ d * y j)
  rw [← sub_eq_zero, ← map_sub, sub_add_eq_sub_sub, ha, ← mul_sub, pow_succ]
  constructor
  · intro h0
    exact mul_dvd_mul_left _ ((D.ker _).mp h0)
  · rintro ⟨b,hb⟩
    have hz : D.t ^ d * (a - y j - D.t * b) = 0 := by
      rw [mul_sub, ← mul_assoc, hb, sub_self]
    have hr := D.reg d hd _ hz
    have ht : D.res D.t = 0 := (D.ker _).mpr dvd_rfl
    simpa only [map_sub, map_mul, ht, zero_mul, sub_zero] using hr

def fiberBall (hd : d < m) (y : Fin h → A) :
    {x : Ball D P c d // digit D P c d x = (fun j => D.res (y j))} ≃
    Ball D P (nextC D c d y) (d+1) := by
  let Q := fun x : Fin h → A => P x ∧ ∀ j, D.t ^ (d+1) ∣ x j - nextC D c d y j
  refine (Equiv.subtypeEquivRight (q := fun x : Ball D P c d => Q x.val) ?_).trans
    (Equiv.subtypeSubtypeEquivSubtype ?_)
  · intro x
    exact (digit_iff D P c d hd x y).trans (and_iff_right x.property.1).symm
  · intro x hx
    refine ⟨hx.1, fun j => ?_⟩
    have h1 := dvd_trans (pow_dvd_pow D.t (Nat.le_succ d)) (hx.2 j)
    have h2 : D.t ^ d ∣ nextC D c d y j - c j := by
      simp [nextC]
    simpa using dvd_add h1 h2

def lastBall : Ball D P c m ≃ { _u : Unit // P c } where
  toFun x := ⟨(), by
    have hx : x.val = c := funext fun j => by
      simpa only [D.nil, zero_dvd_iff, sub_eq_zero] using x.property.2 j
    exact hx ▸ x.property.1⟩
  invFun u := ⟨c,u.property,by simp⟩
  left_inv x := by
    apply Subtype.ext
    exact funext fun j => Eq.symm (by
      simpa only [D.nil, zero_dvd_iff, sub_eq_zero] using x.property.2 j)
  right_inv _ := Subsingleton.elim _ _

end Balls

def ev {h : ℕ} {A : Type} [CommRing A] (t : A) (x : Fin h → A)
    (f : MvPolynomial (Fin (h+1)) ℤ) : A :=
  f.eval₂ (Int.castRingHom _) (Fin.lastCases t x)

lemma ev_map {h : ℕ} {A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    (t : A) (x : Fin h → A) (f : MvPolynomial (Fin (h+1)) ℤ) :
    g (ev t x f) = ev (g t) (fun j => g (x j)) f := by
  unfold ev
  rw [MvPolynomial.hom_eval₂, RingHom.eq_intCast' (g.comp (Int.castRingHom A))]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.lastCases_last]
  · simp only [Fin.lastCases_castSucc]

def Good {h r : ℕ} (f : Fin r → MvPolynomial (Fin (h+1)) ℤ)
    {A : Type} [CommRing A] (t : A) (x : Fin h → A) := ∀ j, ev t x (f j) = 0

open Polynomial

section Centers
variable {A K : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, Field (K i)] {m h r : ℕ}
  (D : ∀ i, Disk (A i) (K i) m) (s : UP K →+* UP A)
  (c : ∀ i, Fin h → A i) (p : Fin h → Polynomial (UP K))

def Matches := ∀ j, proj (fun i => c i j) = eval₂RingHom s (param D) (p j)

lemma testCenter (hs : ∀ x, red D (s x) = x) (hc : Matches D s c p)
    (f : Fin r → MvPolynomial (Fin (h+1)) ℤ) :
    (∀ᶠ i in L, Good f (D i).t (c i)) ↔
      ∀ j, let q := ev X p (f j); q = 0 ∨ m ≤ rootMultiplicity 0 q := by
  unfold Good
  rw [eventually_all]
  apply forall_congr'
  intro j
  let x : Fin h → (∀ i, A i) := fun k i => c i k
  let t : ∀ i, A i := fun i => (D i).t
  have he : ev t x (f j) = fun i => ev (D i).t (c i) (f j) :=
    funext fun i => ev_map (Pi.evalRingHom A i) t x (f j)
  rw [← proj_zero (A := A) (fun i => ev (D i).t (c i) (f j)), ← he, ev_map]
  have hx : (fun k => proj (x k)) = fun k => eval₂RingHom s (param D) (p k) := funext hc
  have ht : proj t = eval₂RingHom s (param D) X := (eval₂_X _ _).symm
  rw [hx, ht, ← ev_map (eval₂RingHom s (param D)) X p (f j)]
  dsimp only
  by_cases hq : ev X p (f j) = 0
  · rw [hq, map_zero]
    simp
  · exact (testPoly D s hs _ hq).trans (or_iff_right hq).symm

-- Lift just one sequence of common digits at a time. The section need
-- not come from a sequence of ring homomorphisms on the finite rings.
lemma extendCenter (hs : ∀ x, red D (s x) = x) (hc : Matches D s c p)
    (d : ℕ) (b : ∀ i, Fin h → K i) :
    ∃ y : ∀ i, Fin h → A i, (∀ᶠ i in L, ∀ j, (D i).res (y i j) = b i j) ∧
      Matches D s (fun i => nextC (D i) (c i) d (y i))
        (fun j => p j + X ^ d * C (proj (fun i => b i j))) := by
  choose z hz using fun j => Ideal.Quotient.mk_surjective (s (proj (fun i => b i j)))
  refine ⟨fun i j => z j i, eventually_all.mpr ?_, ?_⟩
  · intro j
    rw [← proj_eq, ← red_proj]
    exact (congrArg (red D) (hz j)).trans (hs _)
  · intro j
    change proj ((fun i => c i j) + (fun i => (D i).t) ^ d * z j) = _
    rw [map_add, map_mul, map_pow, hc j, map_add, map_mul, map_pow]
    simp only [coe_eval₂RingHom, eval₂_X, eval₂_C]
    exact congrArg (fun a => eval₂RingHom s (param D) (p j) + param D ^ d * a) (hz j)

end Centers

-- A failure of uniformity would give a single sequence of bad digits.
lemma allDigits {T : ℕ → Type} [∀ i, Nonempty (T i)] {P : ∀ i, T i → Prop}
    (H : ∀ b : ∀ i, T i, ∀ᶠ i in L, P i (b i)) : ∀ᶠ i in L, ∀ a, P i a := by
  classical
  choose! b hb using fun i (hi : ¬ ∀ a, P i a) => not_forall.mp hi
  exact (H b).mono fun i hi => by_contra fun hn => hb i hn hi

lemma agree {P Q : ℕ → Prop} (H : (∀ᶠ i in L, P i) ↔ ∀ᶠ i in L, Q i) :
    ∀ᶠ i in L, P i ↔ Q i := by
  by_cases h : ∀ᶠ i in L, P i
  · exact (h.and (H.mp h)).mono fun i hi => iff_of_true hi.1 hi.2
  · exact ((Ultrafilter.eventually_not.mpr h).and
      (Ultrafilter.eventually_not.mpr (mt H.mpr h))).mono fun i hi => iff_of_false hi.1 hi.2

section Comparison

variable {A B K : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, CommRing (B i)] [∀ i, Field (K i)]
  {h r m : ℕ} (D : ∀ i, Disk (A i) (K i) m) (E : ∀ i, Disk (B i) (K i) m)
  (s : UP K →+* UP A) (u : UP K →+* UP B)
  (hs : ∀ x, red D (s x) = x) (hu : ∀ x, red E (u x) = x)
  (f : Fin r → MvPolynomial (Fin (h+1)) ℤ)

-- Work backwards from singleton balls, assembling equivalences of the
-- next digit fibers. This step transfers counts, not just solvability.
include hs hu in
lemma matchBalls (d : ℕ) (hd : d ≤ m) (p : Fin h → Polynomial (UP K))
    (c : ∀ i, Fin h → A i) (e : ∀ i, Fin h → B i)
    (hc : Matches D s c p) (he : Matches E u e p) :
    ∀ᶠ i in L, Nonempty (Ball (D i) (Good f (D i).t) (c i) d ≃
      Ball (E i) (Good f (E i).t) (e i) d) := by
  classical
  induction hd using Nat.decreasingInduction generalizing p c e with
  | self =>
    have h0 := agree ((testCenter D s c p hs hc f).trans (testCenter E u e p hu he f).symm)
    filter_upwards [h0] with i hi
    exact ⟨(lastBall _ _ _).trans ((Equiv.subtypeEquivRight fun _ => hi).trans
      (lastBall _ _ _).symm)⟩
  | of_succ d hd ih =>
    let F := fun i => digit (D i) (Good f (D i).t) (c i) d
    let G := fun i => digit (E i) (Good f (E i).t) (e i) d
    suffices H : ∀ᶠ i in L, ∀ b : Fin h → K i,
        Nonempty ({x // F i x = b} ≃ {x // G i x = b}) by
      exact H.mono fun i hi => ⟨Equiv.ofFiberEquiv (fun b => (hi b).some)⟩
    apply allDigits
    intro b
    obtain ⟨y,hy,hy'⟩ := extendCenter D s c p hs hc d b
    obtain ⟨z,hz,hz'⟩ := extendCenter E u e p hu he d b
    filter_upwards [hy,hz,ih _ _ _ hy' hz'] with i h1 h2 H
    have hL := fiberBall (D i) (Good f (D i).t) (c i) d hd (y i)
    have hR := fiberBall (E i) (Good f (E i).t) (e i) d hd (z i)
    rw [show (fun j => (D i).res (y i j)) = b i from funext h1] at hL
    rw [show (fun j => (E i).res (z i j)) = b i from funext h2] at hR
    exact ⟨hL.trans (H.some.trans hR.symm)⟩

def firstBall {T k : Type} [CommRing T] [Field k] (V : Disk T k m) (P : (Fin h → T) → Prop) :
    Ball V P 0 0 ≃ {x // P x} :=
  Equiv.subtypeEquivRight fun x => by simp

lemma sameCard (hc : CharZero (UP K)) :
    ∀ᶠ i in L, Nat.card {x // Good f (D i).t x} = Nat.card {x // Good f (E i).t x} := by
  letI : Field (UP K) := (isFieldUP K).toField
  obtain ⟨s,hs⟩ := coeffSection (red D) (red_surj D) (red_nil D)
  obtain ⟨u,hu⟩ := coeffSection (red E) (red_surj E) (red_nil E)
  have h1 : Matches D s (h := h) 0 0 := by
    intro j
    change proj (A := A) 0 = eval₂RingHom s (param D) 0
    rw [map_zero,map_zero]
  have h2 : Matches E u (h := h) 0 0 := by
    intro j
    change proj (A := B) 0 = eval₂RingHom u (param E) 0
    rw [map_zero,map_zero]
  filter_upwards [matchBalls D E s u hs hu f 0 (Nat.zero_le m) 0 0 0 h1 h2] with i hi
  exact Nat.card_congr ((firstBall (D i) (Good f (D i).t)).symm.trans
    (hi.some.trans (firstBall (E i) (Good f (E i).t))))

end Comparison

open IsLocalRing

def dvrDisk {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {m p : ℕ} [hp : Fact p.Prime] (hm : 0 < m) (π : R) (hπ : Irreducible π)
    (hR : Nat.card (ResidueField R) = p) : Disk (UniformizerQuotient π m) (ZMod p) m := by
  letI : Finite (ResidueField R) := Nat.finite_of_card_ne_zero (hR.trans_ne hp.out.ne_zero)
  letI := Fintype.ofFinite (ResidueField R)
  let e := (ZMod.ringEquivOfPrime (ResidueField R) hp.out
    (Nat.card_eq_fintype_card.symm.trans hR)).symm
  let g := e.toRingHom.comp (residue R)
  have hg : ∀ x, g x = 0 ↔ π ∣ x := by
    intro x
    change e (residue R x) = 0 ↔ _
    rw [e.map_eq_zero_iff, residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
  let I : Ideal R := Ideal.span {π ^ m}
  let q := Ideal.Quotient.mk I
  let r := Ideal.Quotient.lift I g (fun x hx =>
    (hg x).mpr ((dvd_pow_self π hm.ne').trans (Ideal.mem_span_singleton.mp hx)))
  have hr : ∀ x, r (q x) = 0 ↔ π ∣ x := hg
  refine ⟨q π, r, ?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨x,hx⟩ := (e.surjective.comp (residue_surjective (R := R))) a
    exact ⟨q x,hx⟩
  · intro a
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    constructor
    · exact fun hx => map_dvd q ((hr x).mp hx)
    · rintro ⟨b,hb⟩
      rw [hb, map_mul, (hr π).mpr dvd_rfl, zero_mul]
  · rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  · intro j hj a ha
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    change q π ^ j * q x = 0 at ha
    rw [← map_pow, ← map_mul] at ha
    have hd : π ^ m ∣ π ^ j * x :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
    have hd' : π ^ j * π ∣ π ^ j * x := by
      rw [← pow_succ]
      exact (pow_dvd_pow π hj).trans hd
    exact (hr x).mpr ((mul_dvd_mul_iff_left (pow_ne_zero j hπ.ne_zero)).mp hd')

end DigitTransfer
end

open DigitTransfer

theorem OMA.solution : OMA.R_mo_487945_R1.H2 := by
  intro h r f m hm
  by_contra H
  push Not at H
  choose p hp hlt R S cr dr vr cs ds vs π ρ hπ hρ hR hS hne using H
  letI : ∀ i, Fact (p i).Prime := fun i => ⟨hp i⟩
  let D := fun i => dvrDisk hm (π i) (hπ i) (hR i)
  let E := fun i => dvrDisk hm (ρ i) (hρ i) (hS i)
  obtain ⟨i,hi⟩ := (sameCard D E f (charUP p hlt)).exists
  exact hne i hi

