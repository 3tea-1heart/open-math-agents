import OMAStatements.S_mo_327461

-- Problem: Direct comparison zig-zag between cochain theories
-- Upstream: formal-conjectures statements/mo-327461.lean:0 (declaration OMA.S_mo_327461.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/327461 (David Roberts)
-- The single-theory criterion and cobar indexing are from Mandell,
-- Cochain Multiplications, §2, as specified in the statement.
-- Crux: on the simplex values pair the two good truncations over the
-- common H^0. In the two cones lift a column at a time. Each output
-- coordinate stabilizes after finitely many lifts, even in negative degrees.

namespace PairedEnds
open OMA.S_mo_327461

universe u v
variable {k : Type v} [CommRing k] {T U : System.{u,v} k} {t : Gen T} {u : Gen U}
variable {X : TopCat.{u}} {p : ℕ} {n q : ℤ} {c : Δ}
variable {a a' : T.V (sp c)} {b b' : U.V (sp c)} {r s : k}

lemma reprAdd (ha : Represents T t c a r) (ha' : Represents T t c a' s) :
    Represents T t c (a+a') (r+s) := by
  obtain ⟨w, hw, rfl⟩ := ha
  obtain ⟨z, hz, rfl⟩ := ha'
  exact ⟨w+z, add_mem hw hz, by simp [add_smul]; abel⟩

lemma reprSmul (h : Represents T t c a r) : Represents T t c (s • a) (s*r) := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨s • w, Submodule.smul_mem _ _ hw, by simp [mul_smul]⟩

lemma reprPull (hT : Dimension T t) {e : Δ} (f : e ⟶ c) (h : Represents T t c a r) :
    Represents T t e (T.pull (SimplexCategory.toTop.map f) a) r := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨_, T.deg (SimplexCategory.toTop.map f) _ w hw,
    by rw [map_add, map_smul, hT.constant, T.chain]⟩

lemma mZero : Match T U t u q c 0 0 :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨0, ⟨0, zero_mem _, by simp⟩, 0, zero_mem _, by simp⟩⟩

lemma mAdd (h : Match T U t u q c a b) (h' : Match T U t u q c a' b') :
    Match T U t u q c (a+a') (b+b') :=
  ⟨fun j => by simp [h.1 j, h'.1 j], fun j => by
    obtain ⟨r, hr, kr⟩ := h.2 j
    obtain ⟨s, hs, ks⟩ := h'.2 j
    exact ⟨r+s, reprAdd hr hs, reprAdd kr ks⟩⟩

lemma mScale (h : Match T U t u q c a b) : Match T U t u q c (s • a) (s • b) :=
  ⟨fun j => by simp [h.1 j], fun j => by
    obtain ⟨r, hr, kr⟩ := h.2 j
    exact ⟨s*r, reprSmul hr, reprSmul kr⟩⟩

lemma mPull (hT : Dimension T t) (hU : Dimension U u) {e : Δ} (f : e ⟶ c)
    (h : Match T U t u q c a b) :
    Match T U t u q e (T.pull (SimplexCategory.toTop.map f) a)
      (U.pull (SimplexCategory.toTop.map f) b) :=
  ⟨fun j => by simp [h.1 j], fun j => (h.2 j).imp fun _ => And.imp (reprPull hT f) (reprPull hU f)⟩

lemma mSum {ι : Type*} (s : Finset ι) (x : ι → T.V (sp c)) (y : ι → U.V (sp c))
    (h : ∀ i, Match T U t u q c (x i) (y i)) :
    Match T U t u q c (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  simpa [Prod.fst_sum, Prod.snd_sum] using Finset.sum_induction (s := s) (fun i => (x i, y i))
    (fun v => Match T U t u q c v.1 v.2) (fun _ _ => mAdd) mZero fun i _ => h i

lemma mVert (hT : Dimension T t) (hU : Dimension U u)
    (ha : a ∈ T.gr (sp c) q) (hb : b ∈ U.gr (sp c) q)
    (h : Match T U t u q c a b) :
    Match T U t u (q+1) c (T.d (sp c) a) (U.d (sp c) b) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · by_cases hq : q = 0
    · obtain ⟨r, ⟨w, -, rfl⟩, w', -, rfl⟩ := h.2 hq
      simp [hT.closed, hU.closed, T.sq, U.sq]
    obtain ⟨rfl, rfl⟩ := h.1 (by omega)
    simp
  obtain rfl : q = -1 := by omega
  exact ⟨0, ⟨a, ha, by simp⟩, b, hb, by simp⟩

lemma mHor (hT : Dimension T t) (hU : Dimension U u) {x : Col T X p} {y : Col U X p}
    (h : ∀ c w, Match T U t u q c (x c w) (y c w)) (c) (w : Flag X (p+1) c) :
    Match T U t u q c (horiz T x c w) (horiz U y c w) := by
  cases w
  exact mAdd (mSum _ _ _ fun i => mScale (h _ _)) (mScale (mPull hT hU _ (h _ _)))

lemma bridge (hT : Dimension T t) (hU : Dimension U u) (eT : Descent T) (eU : Descent U) :
    Bridge T U t u where
  zero _ _ := ⟨fun _ _ _ => zero_mem _, fun _ _ _ => zero_mem _, fun _ _ _ => mZero⟩
  add h j := ⟨fun p c w => add_mem (h.1 p c w) (j.1 p c w),
    fun p c w => add_mem (h.2.1 p c w) (j.2.1 p c w),
    fun p c w => mAdd (h.2.2 p c w) (j.2.2 p c w)⟩
  scale {X n} r {x y} h := ⟨fun p c w => Submodule.smul_mem _ r (h.1 p c w),
    fun p c w => Submodule.smul_mem _ r (h.2.1 p c w),
    fun p c w => mScale (h.2.2 p c w)⟩
  inc h := ⟨eT.inc _ _ h.1, eU.inc _ _ h.2.1, fun p c w => by
    have v := mVert hT hU (h.1 p c w) (h.2.1 p c w) (h.2.2 p c w)
    rw [sub_add_eq_add_sub] at v
    rcases p with _ | p
    · exact v
    rw [D, D]
    exact mAdd v (mScale (by simpa using mHor hT hU (h.2.2 p) c w))⟩
  pull {X Y n} f {x y} h := ⟨fun _ _ _ => h.1 _ _ _, fun _ _ _ => h.2.1 _ _ _, fun _ _ _ => h.2.2 _ _ _⟩

/-- The cone equation in internal degree q on one simplex. -/
lemma localLift (hT : Dimension T t) (hU : Dimension U u)
    (hb : b ∈ U.gr (sp c) (q+1)) (ha : a ∈ T.gr (sp c) q)
    (hab : Match T U t u (q+1) c (T.d (sp c) a) b) (db : U.d (sp c) b = 0) :
    ∃ y ∈ T.gr (sp c) q, ∃ z ∈ U.gr (sp c) q, ∃ w ∈ T.gr (sp c) (q-1),
      Match T U t u q c y z ∧ U.d (sp c) z = b ∧ y + T.d (sp c) w = a := by
  rcases lt_trichotomy 0 q with hp | rfl | hp
  · obtain ⟨e, rfl⟩ := hab.1 (by omega)
    obtain ⟨w, hw, rfl⟩ := hT.exactAway c q hp.ne' _ ha e
    exact ⟨0, zero_mem _, 0, zero_mem _, w, hw, mZero, map_zero _, zero_add _⟩
  · obtain ⟨e, rfl⟩ := hab.1 one_pos
    obtain ⟨r, hr, -⟩ := hT.cohom c a ha e
    exact ⟨a, ha, r • u c, Submodule.smul_mem _ r (hU.degree c), 0, zero_mem _,
      ⟨by omega, fun _ => ⟨r, hr, 0, zero_mem _, by simp⟩⟩, by simp [hU.closed], by simp⟩
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ U.gr (sp c) q, U.d (sp c) z = b := by
    by_cases hj : q+1 = 0
    · obtain rfl : q = -1 := by omega
      obtain ⟨r, hr, z, hz, rfl⟩ := hab.2 hj
      obtain rfl : r = 0 := (hT.cohom c _ (T.inc _ _ a ha) (T.sq _ a)).unique hr ⟨a, ha, by simp⟩
      exact ⟨z, hz, by simp⟩
    simpa using hU.exactAway c (q+1) hj b hb db
  exact ⟨a, ha, _, hz, 0, zero_mem _, ⟨by omega, by omega⟩, rfl, by simp⟩

lemma dAdd (n : ℤ) (x y : EndC T X) : D T n (x+y) = D T n x + D T n y := by
  funext p c w
  cases p <;> cases w <;> simp only [D, horiz, Pi.add_apply, map_add, smul_add,
    Finset.sum_add_distrib]
  abel

lemma dSub (n : ℤ) (x y : EndC T X) : D T n (x-y) = D T n x - D T n y := by
  rw [eq_sub_iff_add_eq, ← dAdd, sub_add_cancel]

def Below (p : ℕ) (x : EndC T X) : Prop := ∀ j < p, x j = 0

lemma lead {x : EndC T X} (h : Below p x) (n : ℤ)
    (c) (w : Flag X p c) : D T n x p c w = T.d (sp c) (x p c w) := by
  rcases p with _ | p
  · rfl
  rw [D, h p (by omega)]
  cases w
  simp [horiz]

lemma belowD {x : EndC T X} (h : Below p x) (n : ℤ) : Below p (D T n x) := by
  intro i hi
  funext c w
  rw [lead (fun j hj => h j (by omega)) n c w, h i hi]
  simp

section
variable (T U t u X n)
/-- Cone cycles. -/
structure Cone where
  b : EndC U X
  x : EndC T X
  P : Paired T U t u (n+1) (D T n x) b
  G : Good T n x
  Z : D U (n+1) b = 0
end

noncomputable def oneCol (f : Col T X p) : EndC T X :=
  fun i => if h : p = i then h ▸ f else 0

lemma oneAt (f : Col T X p) : oneCol f p = f := by simp [oneCol]
lemma oneAway (f : Col T X p) {i} (h : p ≠ i) : oneCol f i = 0 := by simp [oneCol,h]

lemma oneGood {f : Col T X p}
    (h : ∀ c v, f c v ∈ T.gr (sp c) (n-p)) : Good T n (oneCol f) := by
  intro i c v
  by_cases e : p = i
  · subst i; rw [oneAt]; exact h c v
  rw [oneAway f e]; exact zero_mem _

lemma oneBelow (f : Col T X p) : Below p (oneCol f) :=
  fun _ hi => oneAway f hi.ne'

lemma firstPiece (hT : Dimension T t) (hU : Dimension U u) {b : EndC U X} {x : EndC T X}
    (vb : Below p b) (vx : Below p x) (ab : Paired T U t u (n+1) (D T n x) b)
    (gx : Good T n x) (db : D U (n+1) b = 0) :
    ∃ y z w, Paired T U t u n y z ∧ Good T (n-1) w ∧ Below p y ∧ Below p z ∧ Below p w ∧
      D U n z p = b p ∧ y p + D T (n-1) w p = x p := by
  have lift (c : Δ) (v : Flag X p c) := localLift hT hU
    (by rw [sub_add_eq_add_sub]; exact ab.2.1 p c v) (gx p c v)
    (by rw [← lead vx n, sub_add_eq_add_sub]; exact ab.2.2 p c v)
    (by rw [← lead vb (n+1), db]; rfl)
  choose y hy z hz w hw h using lift
  refine ⟨oneCol y, oneCol z, oneCol w, ⟨oneGood hy, oneGood hz, fun i c v => ?_⟩,
    oneGood (by rw [sub_right_comm]; exact hw), oneBelow y, oneBelow z, oneBelow w, ?_, ?_⟩
  · by_cases e : p = i
    · subst i; rw [oneAt, oneAt]; exact (h c v).1
    rw [oneAway y e, oneAway z e]; exact mZero
  · funext c v
    rw [lead (oneBelow z), oneAt, (h c v).2.1]
  · funext c v
    simp only [Pi.add_apply, lead (oneBelow w), oneAt, (h c v).2.2]

structure Stage (L : Cone T U t u X n) (p : ℕ) where
  y : EndC T X
  z : EndC U X
  w : EndC T X
  P : Paired T U t u n y z
  G : Good T (n-1) w
  Z : Below p (L.b - D U n z)
  W : Below p (L.x - (y + D T (n-1) w))

variable {L : Cone T U t u X n}

lemma belowNext {a f : EndC T X} (ha : Below p a) (hf : Below p f)
    (e : f p = a p) : Below (p+1) (a-f) := by
  intro i hi
  by_cases h : i = p
  · subst i; simp [e]
  simp [ha i (by omega), hf i (by omega)]

lemma advance (hT : Dimension T t) (hU : Dimension U u) (eT : Descent T)
    (eU : Descent U) (s : Stage L p) :
    ∃ s' : Stage L (p+1), ∀ i < p, s'.z i = s.z i ∧ s'.w i = s.w i := by
  let B := bridge hT hU eT eU
  have hw : D T n (D T (n-1) s.w) = 0 := by simpa using eT.sq (n-1) s.w
  obtain ⟨y, z, w, pr, gw, vy, vz, vw, hz, hx⟩ := firstPiece hT hU s.Z s.W
    (by
      rw [dSub, dAdd, hw, add_zero]
      simpa only [neg_smul, one_smul, sub_eq_add_neg] using
        B.add L.P (B.scale (-1 : k) (B.inc s.P)))
    (fun i c v => sub_mem (L.G i c v) (add_mem (s.P.1 i c v)
      (by simpa using eT.inc _ _ s.G i c v)))
    (by rw [dSub, L.Z, eU.sq, sub_self])
  refine ⟨⟨s.y + y, s.z + z, s.w + w, B.add s.P pr,
    fun i c v => add_mem (s.G i c v) (gw i c v), ?_, ?_⟩, fun i hi => by simp [vz i hi, vw i hi]⟩
  · rw [dAdd, ← sub_sub]
    exact belowNext s.Z (belowD vz n) hz
  · rw [dAdd, add_add_add_comm s.y, ← sub_sub]
    exact belowNext s.W (fun i hi => by simp [vy i hi, belowD vw (n-1) i hi]) hx

lemma sameD (n : ℤ) (x y : EndC T X) (i : ℕ) (h : x i = y i)
    (prev : ∀ j, i = j+1 → y j = x j) : D T n x i = D T n y i := by
  funext c v
  cases i <;> rw [D, D, h]
  rw [prev _ rfl]

lemma projection (hT : Dimension T t) (hU : Dimension U u)
    (eT : Descent T) (eU : Descent U) : ProjectionQI T U t u := by
  rintro X n a b x hp hx - hb rfl
  let L : Cone T U t u X n := ⟨b, x, hp, hx, hb⟩
  let s : ∀ i, Stage L i := Nat.rec ⟨0, 0, 0, (bridge hT hU eT eU).zero _ _,
    fun _ _ _ => zero_mem _, nofun, nofun⟩ fun _ s => (advance hT hU eT eU s).choose
  have hs i := (advance hT hU eT eU (s i)).choose_spec
  let y := fun i => (s (i+1)).y i
  let z := fun i => (s (i+1)).z i
  let w := fun i => (s (i+1)).w i
  have h3 : y + D T (n-1) w = x := by
    funext i
    rw [Pi.add_apply, sameD (n-1) w (s (i+1)).w i rfl
      (by rintro j rfl; exact (hs (j+1) j (by omega)).2)]
    exact (sub_eq_zero.1 ((s (i+1)).W i (by omega))).symm
  refine ⟨y, z, w, ⟨fun i => (s (i+1)).P.1 i, fun i => (s (i+1)).P.2.1 i,
    fun i => (s (i+1)).P.2.2 i⟩, fun i => (s (i+1)).G i, ?_, ?_, h3⟩
  · rw [← h3, dAdd]
    simpa using eT.sq (n-1) w
  · funext i
    rw [sameD n z (s (i+1)).z i rfl (by rintro j rfl; exact (hs (j+1) j (by omega)).1)]
    exact (sub_eq_zero.1 ((s (i+1)).Z i (by omega))).symm

end PairedEnds

theorem OMA.solution : type_of% @OMA.S_mo_327461.main := by
  intro k _ T U t u hT hU eT eU
  exact ⟨PairedEnds.bridge hT hU eT eU, PairedEnds.projection hT hU eT eU,
    PairedEnds.projection hU hT eU eT⟩
