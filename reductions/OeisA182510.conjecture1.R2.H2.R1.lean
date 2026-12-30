import OMAReductions.R_OeisA182510_conjecture1_R2

-- Reduction OeisA182510.conjecture1.R2.H2.R1 of step OeisA182510.conjecture1.R2.H2
-- Credit: @a458312

namespace OMA.R_OeisA182510_conjecture1_R2_H2_R1

open OeisA182510
open OMA.R_OeisA182510_conjecture1_R2 (upper_digits force_gain lifts balance)

/- An exact finite-width inverse test for a new zero.

Project a possible lower index to D+j with D=768u-13. A full-period
certificate leaves 34 pairs of u mod 128 and j, with 0 ≤ j ≤ 67.
At B=D+3*2^k write X=a(B), Y=a(B+1). The three projections are
X, Y and X-Y. Fix the auxiliary entry Y, X or Y respectively.
A trial projection z gives a short orbit output T(z). The function
z-T(z) gains a binary digit, and is constant on residue classes
modulo 2^(k+3). Starting with the projection at D, four updates
give the unique exceptional projection. No estimate about the
magnitude of either large entry is assumed. The theorem criterion
gives both directions, including all filters from the parent.

The short windows are inspired by @Chihiro-g on the original problem.
The period and the upper-digit formula are used from @MrSeizy,
building on @marcusbuffett. The two-register certificate extends
the prefix check of the parent reductions with a modular test. -/

/-- A perturbation which does not touch the mask is transmitted exactly.
The exact case uses the upper-digit formula of @MrSeizy in the parent reduction. -/
theorem short_mask {x y : ℤ} {s : ℕ} (k : ℕ)
    (h : x ≡ y [ZMOD (2:ℤ)^k]) (hs : (s : ℤ) < 2^k) :
    Int.xor x s - x = Int.xor y s - y := by
  obtain ⟨c,hc⟩ := Int.modEq_iff_dvd.mp h
  have he : y = x + 2^k*c := by linarith
  have hh := upper_digits k x s c 0
  have hdiv : (s:ℤ) / 2^k = 0 := Int.ediv_eq_zero_of_lt (by positivity) hs
  have zeroR (t : ℤ) : Int.xor t 0 = t := by cases t <;> simp [Int.xor]
  simp [hdiv,zeroR] at hh
  rw [he]
  linarith

/-- Subtract two orbits modulo one more bit, or exactly for short masks. -/
theorem diff_step (B j k : ℕ) (N : ℤ) (f g : ℕ → ℤ)
    (mask : N = 2^(k+1) ∨ N = 0 ∧ B+j < 2^k)
    (hf : ∀ i, f (i+2) = Int.xor (f (i+1)) ((B+i+2:ℕ):ℤ) - f i)
    (hg : ∀ i, g (i+2) = Int.xor (g (i+1)) ((B+i+2:ℕ):ℤ) - g i)
    (h0 : g 0 ≡ f 0 [ZMOD (2:ℤ)^k]) (h1 : g 1 ≡ f 1 [ZMOD (2:ℤ)^k]) :
    ∀ i, i+2 ≤ j → g (i+2) - f (i+2) ≡
      (g (i+1) - f (i+1)) - (g i - f i) [ZMOD N] := by
  have keep : ∀ t, g t ≡ f t [ZMOD (2:ℤ)^k] := by
    intro t
    induction t using Nat.twoStepInduction with
    | zero => exact h0
    | one => exact h1
    | more t prev h =>
      have e := (force_gain (↑(B+t+2 : ℕ)) k h).of_dvd
        (pow_dvd_pow (2:ℤ) (Nat.le_succ k))
      rw [hg,hf]
      simpa only [sub_add_cancel] using (e.add h).sub prev
  intro i hi
  have ex : Int.xor (g (i+1)) ((B+i+2:ℕ):ℤ) - g (i+1) ≡
      Int.xor (f (i+1)) ((B+i+2:ℕ):ℤ) - f (i+1) [ZMOD N] := by
    rcases mask with rfl | ⟨rfl,h⟩
    · exact force_gain _ k (keep _)
    · rw [short_mask k (keep _) (by exact_mod_cast (show B+i+2 < 2^k by omega))]
  rw [hg,hf]
  rw [Int.modEq_iff_dvd] at ex ⊢
  convert ex using 1
  ring

/-- All surviving offsets use the zeroth, first or fifth projection of a
single hexagonal rotation. -/
theorem project (j : ℕ) (N : ℤ) (d : ℕ → ℤ)
    (step : ∀ i, i+2 ≤ j → d (i+2) ≡ d (i+1) - d i [ZMOD N])
    (hj : j%6 = 0 ∨ j%6 = 1 ∨ j%6 = 5) :
    d j ≡ (if j%6 = 0 then d 0 else if j%6 = 1 then d 1 else d 0 - d 1) [ZMOD N] := by
  have third (t : ℕ) (ht : t+3 ≤ j) : d (t+3) ≡ -d t [ZMOD N] := by
    have e := (step (t+1) ht).trans ((step t (by omega)).sub_right (d (t+1)))
    simpa only [sub_right_comm (d (t+1)) (d t), sub_self, zero_sub] using e
  have loop (t : ℕ) (ht : t ≤ j) : d t ≡ d (t%6) [ZMOD N] := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases hl : t < 6
      · rw [Nat.mod_eq_of_lt hl]
      have hp := (third (t-6+3) (by omega)).trans (third (t-6) (by omega)).neg
      rw [show t-6+3+3 = t by omega, neg_neg] at hp
      have eq := hp.trans (ih (t-6) (by omega) (by omega))
      rwa [show (t-6)%6 = t%6 by omega] at eq
  apply (loop j le_rfl).trans
  rcases hj with h|h|h
  · simp [h]
  · simp [h]
  · rw [h, if_neg (by decide), if_neg (by decide)]
    simpa only [neg_sub] using (third 2 (by omega)).trans (step 0 (by omega)).neg

/-- An orbit coordinate whose error gains one bit at each step can be
inverted on an entire residue class. Starting with k known bits,
only l+1 updates are needed if all masks fit within k+l bits. -/
theorem inverse_from (T : ℤ → ℤ → ℤ) (k l : ℕ)
    (gain : ∀ (k : ℕ) (u v p q : ℤ),
      u ≡ v [ZMOD (2:ℤ)^k] → p ≡ q [ZMOD (2:ℤ)^k] →
      T u p - T v q ≡ u-v [ZMOD (2:ℤ)^(k+1)])
    (clear : ∀ u v p q, u ≡ v [ZMOD (2:ℤ)^(k+l)] → p ≡ q [ZMOD (2:ℤ)^(k+l)] →
      T u p - T v q = u-v)
    (x y b s : ℤ) (hx0 : x ≡ s [ZMOD (2:ℤ)^k])
    (hb : T x y ≡ b [ZMOD (2:ℤ)^k]) :
    T x y = b ↔ x = Nat.rec (motive := fun _ => ℤ) s
      (fun _ z => z + b - T z (y % 2^(k+l))) (l+1) := by
  let c := y % 2^(k+l)
  let R (u : ℤ) := u + b - T u c
  let z := Nat.rec (motive := fun _ => ℤ) s (fun _ u => R u)
  have reset (k : ℕ) (p q : ℤ) (h : p ≡ q [ZMOD (2:ℤ)^k]) :
      R p ≡ R q [ZMOD (2:ℤ)^(k+1)] := by
    have e := gain k p q c c h (Int.ModEq.refl c)
    rw [Int.modEq_iff_dvd] at e ⊢
    dsimp only [R]
    rw [show (q + b - T q c) - (p + b - T p c) =
      -(p-q - (T p c - T q c)) by ring]
    exact dvd_neg.mpr e
  have exactR (p q : ℤ) (h : p ≡ q [ZMOD (2:ℤ)^(k+l)]) : R p = R q := by
    have e := clear p q c c h (Int.ModEq.refl c)
    dsimp only [R]
    omega
  have ylow : y ≡ c [ZMOD (2:ℤ)^(k+l)] := by simp [c, Int.ModEq]
  have low : T x y = T x c := by
    have e := clear x x y c (Int.ModEq.refl x) ylow
    omega
  change T x y = b ↔ x = z (l+1)
  rw [low]
  constructor
  · intro hx
    have hfix : R x = x := by dsimp [R]; omega
    have approx (n : ℕ) : x ≡ z n [ZMOD (2:ℤ)^(k+n)] := by
      induction n with
      | zero => exact hx0
      | succ n ih =>
        have e := reset (k+n) x (z n) ih
        rw [hfix] at e
        exact e
    have e := exactR x (z l) (approx l)
    rw [hfix] at e
    exact e
  · intro hx
    have close (n : ℕ) : z (n+1) ≡ z n [ZMOD (2:ℤ)^(k+n)] := by
      induction n with
      | zero =>
        have e := (reset k x s hx0).symm
        have rx : R x ≡ x [ZMOD (2:ℤ)^k] := by
          rw [low] at hb
          rw [Int.modEq_iff_dvd] at hb ⊢
          dsimp only [R]
          rw [show x - (x + b - T x c) = -(b - T x c) by ring]
          exact dvd_neg.mpr hb
        exact (e.of_dvd (pow_dvd_pow _ (Nat.le_succ k))).trans (rx.trans hx0)
      | succ n ih => exact reset (k+n) _ _ ih
    have e := exactR (z (l+1)) (z l) (close l)
    have hfix : R x = x := by rw [hx]; exact e
    dsimp only [R] at hfix
    omega

/-- Select the coordinate which contributes with coefficient one, and
take the other coordinate as a parameter. At phase five the selected
coordinate is the difference of the two registers. -/
theorem coordinate (B j k : ℕ) (N : ℤ)
    (hj : j%6 = 0 ∨ j%6 = 1 ∨ j%6 = 5)
    (mask : N = 2^(k+1) ∨ N = 0 ∧ B+j < 2^k) :
    let start (z t : ℤ) := if j%6 = 0 then (z,t)
      else if j%6 = 1 then (t,z) else (z+t,t)
    let T (z t : ℤ) := (Nat.rec (motive := fun _ => ℤ × ℤ) (start z t)
      (fun i r => (r.2, Int.xor r.2 ((B+i+2:ℕ):ℤ) - r.1)) j).1
    ∀ (u v p q : ℤ), u ≡ v [ZMOD (2:ℤ)^k] → p ≡ q [ZMOD (2:ℤ)^k] →
      T u p - T v q ≡ u-v [ZMOD N] := by
  intro start T u v p q h h'
  let A (z t : ℤ) (n : ℕ) := (Nat.rec (motive := fun _ => ℤ × ℤ) (start z t)
    (fun i r => (r.2, Int.xor r.2 ((B+i+2:ℕ):ℤ) - r.1)) n).1
  have data : (start u p).1 ≡ (start v q).1 [ZMOD (2:ℤ)^k] ∧
      (start u p).2 ≡ (start v q).2 [ZMOD (2:ℤ)^k] ∧
      (if j%6 = 0 then (start u p).1 - (start v q).1 else
        if j%6 = 1 then (start u p).2 - (start v q).2 else
          ((start u p).1 - (start v q).1) - ((start u p).2 - (start v q).2)) = u-v := by
    rcases hj with e|e|e
    · simpa [start,e] using And.intro h h'
    · simpa [start,e] using And.intro h' h
    · simp [start,e,h.add h',h']
      ring
  have step := diff_step B j k N (A v q) (A u p) mask (fun _ => rfl)
    (fun _ => rfl) data.1 data.2.1
  have e := project j N (fun i => A u p i - A v q i) step hj
  rw [← data.2.2]
  exact e

/-- Evaluate the signed orbit on its actual initial entries. -/
theorem at_orbit (B j : ℕ) :
    (Nat.rec (motive := fun _ => ℤ × ℤ) (a B, a (B+1))
      (fun i r => (r.2, Int.xor r.2 ((B+i+2:ℕ):ℤ) - r.1)) j) =
    (a (B+j), a (B+j+1)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [ih]
    apply Prod.ext
    · rfl
    · change _ = a (B+j+2)
      rw [a]
      push_cast
      rfl

/-- The nonzero lower entry sets the low bits of the selected coordinate.
The entire exceptional value is determined by this seed and the low k+3
bits of the other register. -/
theorem root_test (k D j : ℕ) (hj : j%6 = 0 ∨ j%6 = 1 ∨ j%6 = 5)
    (hr : D+j < 3*2^k) (hd : (2:ℤ)^k ∣ a (D+j)) :
    let B := D + 3*2^k
    let proj (n : ℕ) := if j%6 = 0 then a n else if j%6 = 1 then a (n+1)
      else a n - a (n+1)
    let other := if j%6 = 1 then a B else a (B+1)
    let start (z t : ℤ) := if j%6 = 0 then (z,t)
      else if j%6 = 1 then (t,z) else (z+t,t)
    let T (z t : ℤ) := (Nat.rec (motive := fun _ => ℤ × ℤ) (start z t)
      (fun i r => (r.2, Int.xor r.2 ((B+i+2:ℕ):ℤ) - r.1)) j).1
    a (B+j) = 0 ↔ proj B = Nat.rec (motive := fun _ => ℤ) (proj D)
      (fun _ z => z + 0 - T z (other % 2^(k+3))) 4 := by
  intro B proj other start T
  have bound : B+j < 2^(k+3) := by
    dsimp only [B]
    rw [pow_add]
    omega
  have clear (u v p q : ℤ) (h : u ≡ v [ZMOD (2:ℤ)^(k+3)])
      (h' : p ≡ q [ZMOD (2:ℤ)^(k+3)]) : T u p - T v q = u-v := by
    have e := coordinate B j (k+3) 0 hj (Or.inr ⟨rfl,bound⟩) u v p q h h'
    simpa only [Int.ModEq, Int.emod_zero] using e
  have output : T (proj B) other = a (B+j) := by
    have h : start (proj B) other = (a B, a (B+1)) := by
      rcases hj with e|e|e <;> simp [start,proj,other,e]
    dsimp only [T]
    rw [h,at_orbit]
  obtain ⟨s,hs⟩ := lifts k
  have low (i : ℕ) : a (B+i) ≡ a (D+i) [ZMOD (2:ℤ)^k] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, show B+i = D+i+3*2^k by dsimp [B]; omega]
    exact ⟨s (D+i),sub_eq_iff_eq_add'.mpr (hs (D+i))⟩
  have seed : proj B ≡ proj D [ZMOD (2:ℤ)^k] := by
    rcases hj with e|e|e
    · simpa [proj,e] using low 0
    · simpa [proj,e] using low 1
    · simpa [proj,e] using (low 0).sub (low 1)
  have hits : T (proj B) other ≡ 0 [ZMOD (2:ℤ)^k] := by
    rw [output]
    exact (low j).trans (Int.modEq_zero_iff_dvd.mpr hd)
  rw [← output]
  exact inverse_from T k 3 (fun i => coordinate B j i _ hj (Or.inl rfl))
    clear (proj B) other 0 (proj D) seed hits

theorem extend (ok : ℕ → Prop) [DecidablePred ok] {N L : ℕ} {x y u v : ℤ}
    (old : a N = x ∧ a (N+1) = y ∧
      ∀ n < N, (768 ≤ n → a n ≠ 0) ∧ (a n % 32768 = 0 → ok n))
    (h : (List.range L).foldl (fun (s : ℤ × ℤ × Bool) j =>
        (s.2.1, Int.xor s.2.1 ((N+j+2 : ℕ) : ℤ) - s.1, s.2.2 &&
          (s.1 != 0 || decide (N+j < 768)) && (s.1 % 32768 != 0 || decide (ok (N+j)))))
      (x,y,true) = (u,v,true)) :
    a (N+L) = u ∧ a (N+L+1) = v ∧
      ∀ n < N+L, (768 ≤ n → a n ≠ 0) ∧ (a n % 32768 = 0 → ok n) := by
  let f := fun (s : ℤ × ℤ × Bool) (j : ℕ) =>
    (s.2.1, Int.xor s.2.1 ((N+j+2 : ℕ) : ℤ) - s.1, s.2.2 &&
      (s.1 != 0 || decide (N+j < 768)) && (s.1 % 32768 != 0 || decide (ok (N+j))))
  let state (l : ℕ) := (List.range l).foldl f (x,y,true)
  have hs (l : ℕ) : (state l).1 = a (N+l) ∧ (state l).2.1 = a (N+l+1) ∧
      ((state l).2.2 = true → ∀ n < N+l, (768 ≤ n → a n ≠ 0) ∧
        (a n % 32768 = 0 → ok n)) := by
    induction l with
    | zero => exact ⟨old.1.symm,old.2.1.symm,fun _ => old.2.2⟩
    | succ l ih =>
      obtain ⟨ha,hb,hok⟩ := ih
      have hl : state (l+1) = f (state l) l := by simp [state, List.range_succ]
      rw [hl]
      simp only [f,ha,hb, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]
      refine ⟨rfl, ?_, ?_⟩
      · rw [show N+(l+1)+1 = (N+l)+2 by omega, a]
        push_cast
        rfl
      · rintro ⟨⟨hflag,hnz⟩,hmod⟩ n hn
        by_cases hh : n = N+l
        · rw [hh]
          exact ⟨fun hle => hnz.resolve_right (by omega), fun he => hmod.resolve_left (by tauto)⟩
        · exact hok hflag n (by omega)
  obtain ⟨ha,hb,hflag⟩ := hs L
  change state L = _ at h
  rw [h] at ha hb hflag
  exact ⟨ha.symm, hb.symm, hflag rfl⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 12800000 in
theorem first_period :
    ∀ n < 98304, (768 ≤ n → a n ≠ 0) ∧ (a n % 32768 = 0 →
      let j := (n+13)%768
      let m := (n+13)/768%128
      (j ∈ ([0,12,24,36] : List ℕ) ∧ m ∈ ([0,48,64,112] : List ℕ)) ∨
      (j ∈ ([1,7] : List ℕ) ∧ m ∈ ([0,1] : List ℕ)) ∨
      (j = 11 ∧ m ∈ ([0,64] : List ℕ)) ∨
      (j ∈ ([13,19] : List ℕ) ∧ m ∈ ([0,43] : List ℕ)) ∨
      (j ∈ ([49,55,61,67] : List ℕ) ∧ m ∈ ([0,95] : List ℕ))) := by
  let ok (n : ℕ) : Prop :=
    let j := (n+13)%768
    let m := (n+13)/768%128
    (j ∈ ([0,12,24,36] : List ℕ) ∧ m ∈ ([0,48,64,112] : List ℕ)) ∨
    (j ∈ ([1,7] : List ℕ) ∧ m ∈ ([0,1] : List ℕ)) ∨
    (j = 11 ∧ m ∈ ([0,64] : List ℕ)) ∨
    (j ∈ ([13,19] : List ℕ) ∧ m ∈ ([0,43] : List ℕ)) ∨
    (j ∈ ([49,55,61,67] : List ℕ) ∧ m ∈ ([0,95] : List ℕ))
  let : DecidablePred ok := fun n => by unfold ok; infer_instance
  have b0 : a 0 = 0 ∧ a (0+1) = 1 ∧
      ∀ n < 0, (768 ≤ n → a n ≠ 0) ∧ (a n % 32768 = 0 → ok n) :=
    ⟨rfl,rfl,by omega⟩
  have b1 := extend ok (N := 0) (L := 1024) (u := 16772) (v := 48206) b0 (by decide +kernel)
  have b2 := extend ok (N := 1024) (L := 1024) (u := -237999) (v := -92889) b1 (by decide +kernel)
  have b3 := extend ok (N := 2048) (L := 1024) (u := -218112) (v := -247807) b2 (by decide +kernel)
  have b4 := extend ok (N := 3072) (L := 1024) (u := 240004) (v := 117838) b3 (by decide +kernel)
  have b5 := extend ok (N := 4096) (L := 1024) (u := -397743) (v := 325927) b4 (by decide +kernel)
  have b6 := extend ok (N := 5120) (L := 1024) (u := -280576) (v := -972799) b5 (by decide +kernel)
  have b7 := extend ok (N := 6144) (L := 1024) (u := 1149316) (v := 898126) b6 (by decide +kernel)
  have b8 := extend ok (N := 7168) (L := 1024) (u := -1218991) (v := 204071) b7 (by decide +kernel)
  have b9 := extend ok (N := 8192) (L := 1024) (u := 2229248) (v := -1519615) b8 (by decide +kernel)
  have b10 := extend ok (N := 9216) (L := 1024) (u := 1315204) (v := 3490894) b9 (by decide +kernel)
  have b11 := extend ok (N := 10240) (L := 1024) (u := -4880815) (v := -2940633) b10 (by decide +kernel)
  have b12 := extend ok (N := 11264) (L := 1024) (u := 3747840) (v := -1286143) b11 (by decide +kernel)
  have b13 := extend ok (N := 12288) (L := 1024) (u := 1597828) (v := 5102670) b12 (by decide +kernel)
  have b14 := extend ok (N := 13312) (L := 1024) (u := -5218735) (v := -3783385) b13 (by decide +kernel)
  have b15 := extend ok (N := 14336) (L := 1024) (u := 3316736) (v := -2123775) b14 (by decide +kernel)
  have b16 := extend ok (N := 15360) (L := 1024) (u := 1894788) (v := 5393486) b15 (by decide +kernel)
  have b17 := extend ok (N := 16384) (L := 1024) (u := 1027665) (v := -849625) b16 (by decide +kernel)
  have b18 := extend ok (N := 17408) (L := 1024) (u := 1894400) (v := 1107969) b17 (by decide +kernel)
  have b19 := extend ok (N := 18432) (L := 1024) (u := -849532) (v := 2511950) b18 (by decide +kernel)
  have b20 := extend ok (N := 19456) (L := 1024) (u := -2292143) (v := -2831065) b19 (by decide +kernel)
  have b21 := extend ok (N := 20480) (L := 1024) (u := 3167232) (v := 1306625) b20 (by decide +kernel)
  have b22 := extend ok (N := 21504) (L := 1024) (u := -814716) (v := 3163214) b21 (by decide +kernel)
  have b23 := extend ok (N := 22528) (L := 1024) (u := -3627439) (v := -5041881) b22 (by decide +kernel)
  have b24 := extend ok (N := 23552) (L := 1024) (u := 3481600) (v := -630783) b23 (by decide +kernel)
  have b25 := extend ok (N := 24576) (L := 1024) (u := -1154684) (v := 4168782) b24 (by decide +kernel)
  have b26 := extend ok (N := 25600) (L := 1024) (u := -4948399) (v := -5589721) b25 (by decide +kernel)
  have b27 := extend ok (N := 26624) (L := 1024) (u := 6786048) (v := 1628161) b26 (by decide +kernel)
  have b28 := extend ok (N := 27648) (L := 1024) (u := -1275516) (v := 5811278) b27 (by decide +kernel)
  have b29 := extend ok (N := 28672) (L := 1024) (u := -7106991) (v := -8300249) b28 (by decide +kernel)
  have b30 := extend ok (N := 29696) (L := 1024) (u := 8755200) (v := 1312769) b29 (by decide +kernel)
  have b31 := extend ok (N := 30720) (L := 1024) (u := -1349244) (v := 7148622) b30 (by decide +kernel)
  have b32 := extend ok (N := 31744) (L := 1024) (u := -8190383) (v := -8454873) b31 (by decide +kernel)
  have b33 := extend ok (N := 32768) (L := 1024) (u := 1418240) (v := -9621503) b32 (by decide +kernel)
  have b34 := extend ok (N := 33792) (L := 1024) (u := 8450436) (v := 12411982) b33 (by decide +kernel)
  have b35 := extend ok (N := 34816) (L := 1024) (u := -7641519) (v := 1065255) b34 (by decide +kernel)
  have b36 := extend ok (N := 35840) (L := 1024) (u := -4304896) (v := -11943935) b35 (by decide +kernel)
  have b37 := extend ok (N := 36864) (L := 1024) (u := 15794564) (v := 8862798) b36 (by decide +kernel)
  have b38 := extend ok (N := 37888) (L := 1024) (u := -11223471) (v := 2991399) b37 (by decide +kernel)
  have b39 := extend ok (N := 38912) (L := 1024) (u := -590848) (v := -9619455) b38 (by decide +kernel)
  have b40 := extend ok (N := 39936) (L := 1024) (u := 17516932) (v := 20098126) b39 (by decide +kernel)
  have b41 := extend ok (N := 40960) (L := 1024) (u := -26948015) (v := -6706905) b40 (by decide +kernel)
  have b42 := extend ok (N := 41984) (L := 1024) (u := 9062400) (v := -17807359) b41 (by decide +kernel)
  have b43 := extend ok (N := 43008) (L := 1024) (u := 17459588) (v := 27948110) b42 (by decide +kernel)
  have b44 := extend ok (N := 44032) (L := 1024) (u := -30775727) (v := -10195673) b43 (by decide +kernel)
  have b45 := extend ok (N := 45056) (L := 1024) (u := 10564608) (v := -20754431) b44 (by decide +kernel)
  have b46 := extend ok (N := 46080) (L := 1024) (u := 20164996) (v := 31450190) b45 (by decide +kernel)
  have b47 := extend ok (N := 47104) (L := 1024) (u := -31914415) (v := -5164761) b46 (by decide +kernel)
  have b48 := extend ok (N := 48128) (L := 1024) (u := 10567680) (v := -22970367) b47 (by decide +kernel)
  have b49 := extend ok (N := 49152) (L := 1024) (u := 22266244) (v := 30719054) b48 (by decide +kernel)
  have b50 := extend ok (N := 50176) (L := 1024) (u := -32645551) (v := -12004057) b49 (by decide +kernel)
  have b51 := extend ok (N := 51200) (L := 1024) (u := 12577792) (v := -19646463) b50 (by decide +kernel)
  have b52 := extend ok (N := 52224) (L := 1024) (u := 19868036) (v := 34720846) b51 (by decide +kernel)
  have b53 := extend ok (N := 53248) (L := 1024) (u := -34116015) (v := -13715161) b52 (by decide +kernel)
  have b54 := extend ok (N := 54272) (L := 1024) (u := 12875776) (v := -20076543) b53 (by decide +kernel)
  have b55 := extend ok (N := 55296) (L := 1024) (u := 21072260) (v := 32912462) b54 (by decide +kernel)
  have b56 := extend ok (N := 56320) (L := 1024) (u := -34576815) (v := -10592985) b55 (by decide +kernel)
  have b57 := extend ok (N := 57344) (L := 1024) (u := 10830848) (v := -23441407) b56 (by decide +kernel)
  have b58 := extend ok (N := 58368) (L := 1024) (u := 23466372) (v := 36652110) b57 (by decide +kernel)
  have b59 := extend ok (N := 59392) (L := 1024) (u := -37222831) (v := -14098137) b58 (by decide +kernel)
  have b60 := extend ok (N := 60416) (L := 1024) (u := 14446592) (v := -22749183) b59 (by decide +kernel)
  have b61 := extend ok (N := 61440) (L := 1024) (u := 22700420) (v := 37575758) b60 (by decide +kernel)
  have b62 := extend ok (N := 62464) (L := 1024) (u := -37462447) (v := -15432409) b61 (by decide +kernel)
  have b63 := extend ok (N := 63488) (L := 1024) (u := 14769152) (v := -22013951) b62 (by decide +kernel)
  have b64 := extend ok (N := 64512) (L := 1024) (u := 21916036) (v := 36719694) b63 (by decide +kernel)
  have b65 := extend ok (N := 65536) (L := 1024) (u := -34132399) (v := -56932057) b64 (by decide +kernel)
  have b66 := extend ok (N := 66560) (L := 1024) (u := 57223168) (v := 34367489) b65 (by decide +kernel)
  have b67 := extend ok (N := 67584) (L := 1024) (u := -43447932) (v := 24859726) b66 (by decide +kernel)
  have b68 := extend ok (N := 68608) (L := 1024) (u := 34385) (v := -54162137) b67 (by decide +kernel)
  have b69 := extend ok (N := 69632) (L := 1024) (u := 53515264) (v := 53735425) b68 (by decide +kernel)
  have b70 := extend ok (N := 70656) (L := 1024) (u := -49475196) (v := 12993614) b69 (by decide +kernel)
  have b71 := extend ok (N := 71680) (L := 1024) (u := -3561903) (v := -69283545) b70 (by decide +kernel)
  have b72 := extend ok (N := 72704) (L := 1024) (u := 69001216) (v := 49930241) b71 (by decide +kernel)
  have b73 := extend ok (N := 73728) (L := 1024) (u := -49815164) (v := 30907470) b72 (by decide +kernel)
  have b74 := extend ok (N := 74752) (L := 1024) (u := -28246447) (v := -76188377) b73 (by decide +kernel)
  have b75 := extend ok (N := 75776) (L := 1024) (u := 68766720) (v := 44488705) b74 (by decide +kernel)
  have b76 := extend ok (N := 76800) (L := 1024) (u := -37484156) (v := 31861838) b75 (by decide +kernel)
  have b77 := extend ok (N := 77824) (L := 1024) (u := -37515695) (v := -68642521) b76 (by decide +kernel)
  have b78 := extend ok (N := 78848) (L := 1024) (u := 65492992) (v := 25364481) b77 (by decide +kernel)
  have b79 := extend ok (N := 79872) (L := 1024) (u := -24254076) (v := 27726926) b78 (by decide +kernel)
  have b80 := extend ok (N := 80896) (L := 1024) (u := -3897775) (v := -37995225) b79 (by decide +kernel)
  have b81 := extend ok (N := 81920) (L := 1024) (u := 29189120) (v := 28782593) b80 (by decide +kernel)
  have b82 := extend ok (N := 82944) (L := 1024) (u := -29986428) (v := 746574) b81 (by decide +kernel)
  have b83 := extend ok (N := 83968) (L := 1024) (u := -9410991) (v := -31260377) b82 (by decide +kernel)
  have b84 := extend ok (N := 84992) (L := 1024) (u := 30248960) (v := 25673729) b83 (by decide +kernel)
  have b85 := extend ok (N := 86016) (L := 1024) (u := -29261436) (v := 3619918) b84 (by decide +kernel)
  have b86 := extend ok (N := 87040) (L := 1024) (u := -2048431) (v := -33495769) b85 (by decide +kernel)
  have b87 := extend ok (N := 88064) (L := 1024) (u := 35011584) (v := 33077249) b86 (by decide +kernel)
  have b88 := extend ok (N := 89088) (L := 1024) (u := -40449660) (v := -7721906) b87 (by decide +kernel)
  have b89 := extend ok (N := 90112) (L := 1024) (u := 17092177) (v := -32773849) b88 (by decide +kernel)
  have b90 := extend ok (N := 91136) (L := 1024) (u := 32671744) (v := 47499265) b89 (by decide +kernel)
  have b91 := extend ok (N := 92160) (L := 1024) (u := -50468476) (v := -13929394) b90 (by decide +kernel)
  have b92 := extend ok (N := 93184) (L := 1024) (u := 13166161) (v := -36754137) b91 (by decide +kernel)
  have b93 := extend ok (N := 94208) (L := 1024) (u := 30962688) (v := 54382593) b92 (by decide +kernel)
  have b94 := extend ok (N := 95232) (L := 1024) (u := -55463548) (v := -25107378) b93 (by decide +kernel)
  have b95 := extend ok (N := 96256) (L := 1024) (u := 23430737) (v := -33525465) b94 (by decide +kernel)
  have b96 := extend ok (N := 97280) (L := 1024) (u := 51085312) (v := 55115777) b95 (by decide +kernel)
  exact b96.2.2

/-- The mask shift in the parent reduction supplies every multiple of the
period, including those outside the computed prefix. -/
theorem period (r : ℕ) : a r ≡ a (r % 98304) [ZMOD 32768] := by
  obtain ⟨s,hs⟩ := lifts 15
  have move (t : ℕ) : a (t+98304) ≡ a t [ZMOD 32768] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    exact ⟨s t, sub_eq_iff_eq_add'.mpr (hs t)⟩
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr : r < 98304
    · rw [Nat.mod_eq_of_lt hr]
    have h := (move (r-98304)).trans (ih (r-98304) (by omega))
    rwa [show r-98304+98304 = r by omega, show (r-98304)%98304 = r%98304 by omega] at h

/-- All indices, across all periods. -/
theorem sparse (r : ℕ) (hr : (32768:ℤ) ∣ a r) :
    let j := (r+13)%768
    let m := (r+13)/768%128
    (j ∈ ([0,12,24,36] : List ℕ) ∧ m ∈ ([0,48,64,112] : List ℕ)) ∨
    (j ∈ ([1,7] : List ℕ) ∧ m ∈ ([0,1] : List ℕ)) ∨
    (j = 11 ∧ m ∈ ([0,64] : List ℕ)) ∨
    (j ∈ ([13,19] : List ℕ) ∧ m ∈ ([0,43] : List ℕ)) ∨
    (j ∈ ([49,55,61,67] : List ℕ) ∧ m ∈ ([0,95] : List ℕ)) := by
  have h := (period r).symm.trans (Int.modEq_zero_iff_dvd.mpr hr)
  have e := (first_period (r%98304) (Nat.mod_lt _ (by decide))).2
    (by simpa only [Int.ModEq, Int.zero_emod] using h)
  have h1 : (r%98304+13)%768 = (r+13)%768 := by omega
  have h2 : (r%98304+13)/768%128 = (r+13)/768%128 := by omega
  dsimp only at e
  rwa [h1,h2] at e

/-- A nonzero lower entry cannot occur in the initial short window. -/
theorem positive_block (r : ℕ) (hne : a r ≠ 0) (hr : (32768:ℤ) ∣ a r) :
    1 ≤ (r+13)/768 := by
  by_contra h
  have hsmall : r < 755 := by omega
  have e := sparse r hr
  dsimp only at e
  rw [Nat.mod_eq_of_lt (by omega : r+13 < 768)] at e
  have t : r < 55 := by
    rcases e with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> simp at e <;> omega
  have table : ∀ i : Fin 55, (32768:ℤ) ∣ a i → a i = 0 := by decide
  exact hne (table ⟨r,t⟩ hr)

/-- The extra divisibility hypothesis in the parent is automatic at a zero.
All levels up to fourteen are already taken care of by the certificate. -/
theorem exact_block : OMA.R_OeisA182510_conjecture1_R2.H2 ↔
    ∀ k : ℕ, 15 ≤ k → ∀ r < 3*2^k, a r ≠ 0 → (2:ℤ)^k ∣ a r → a (3*2^k+r) ≠ 0 := by
  constructor
  · intro h k hk r hr ne hd hz
    have e := balance k r hr
    rw [hz,sub_zero] at e
    have test := h k (by omega) r hr ne hd ⟨_, e⟩
    apply test
    rw [e,Int.mul_ediv_cancel_left _ (by positivity)]
  · intro h k hk P Q g L U V r hr ne hd dv bad
    have e := balance k r hr
    have hit : a (P+r) = 0 := by
      have mul := Int.ediv_mul_cancel dv
      rw [bad, mul_comm] at mul
      rw [mul] at e
      exact sub_eq_self.mp e
    by_cases large : 15 ≤ k
    · exact h k large r hr ne hd hit
    have h₁ : 2^8 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hk
    have h₂ : (2:ℕ)^k ≤ 2^14 := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [P] at hr hit
    exact (first_period (3*2^k+r) (by omega)).1 (by omega) hit

/-- Arithmetic decomposition of each admissible index. -/
theorem at_centers : OMA.R_OeisA182510_conjecture1_R2.H2 ↔
    ∀ k : ℕ, 15 ≤ k → ∀ u : ℕ, 1 ≤ u → ∀ j : ℕ,
    (let m := u%128
     (j ∈ ([0,12,24,36] : List ℕ) ∧ m ∈ ([0,48,64,112] : List ℕ)) ∨
     (j ∈ ([1,7] : List ℕ) ∧ m ∈ ([0,1] : List ℕ)) ∨
     (j = 11 ∧ m ∈ ([0,64] : List ℕ)) ∨
     (j ∈ ([13,19] : List ℕ) ∧ m ∈ ([0,43] : List ℕ)) ∨
     (j ∈ ([49,55,61,67] : List ℕ) ∧ m ∈ ([0,95] : List ℕ))) →
    let D := 768*u-13
    D+j < 3*2^k → a (D+j) ≠ 0 → (2:ℤ)^k ∣ a (D+j) → a (D+3*2^k+j) ≠ 0 := by
  rw [exact_block]
  constructor
  · intro h k hk u _ j _ D hr hn hd
    rw [show D+3*2^k+j = 3*2^k+(D+j) by omega]
    exact h k hk _ hr hn hd
  · intro h k hk r hr hn hd
    have d : (32768:ℤ) ∣ a r :=
      dvd_trans (show (2:ℤ)^15 ∣ 2^k from pow_dvd_pow _ hk) hd
    have e := h k hk ((r+13)/768) (positive_block r hn d) ((r+13)%768) (sparse r d)
    have hp := positive_block r hn d
    dsimp only at e
    rw [show 768*((r+13)/768)-13+(r+13)%768 = r by omega,
      show 768*((r+13)/768)-13+3*2^k+(r+13)%768 = 3*2^k+r by omega] at e
    exact e hr hn hd

theorem first_iff (k D j : ℕ) (hj : j%6 = 0)
    (hr : D+j < 3*2^k) (hd : (2:ℤ)^k ∣ a (D+j)) :
    a (D+3*2^k+j) ≠ 0 ↔
    let B := D + 3*2^k
    let t := a (B+1) % 2^(k+3)
    let T (z : ℤ) := (Nat.rec (motive := fun _ => ℤ × ℤ) (z,t)
      (fun i r => (r.2, Int.xor r.2 ((B+i+2:ℕ):ℤ) - r.1)) j).1
    a B ≠ Nat.rec (motive := fun _ => ℤ) (a D) (fun _ z => z - T z) 4 := by
  simpa only [hj, ↓reduceIte, Nat.zero_ne_one, add_zero] using
    not_congr (root_test k D j (Or.inl hj) hr hd)

theorem second_iff (k D j : ℕ) (hj : j%6 = 1)
    (hr : D+j < 3*2^k) (hd : (2:ℤ)^k ∣ a (D+j)) :
    a (D+3*2^k+j) ≠ 0 ↔
    let B := D + 3*2^k
    let t := a B % 2^(k+3)
    let T (z : ℤ) := (Nat.rec (motive := fun _ => ℤ × ℤ) (t,z)
      (fun i r => (r.2, Int.xor r.2 ((B+i+2:ℕ):ℤ) - r.1)) j).1
    a (B+1) ≠ Nat.rec (motive := fun _ => ℤ) (a (D+1)) (fun _ z => z - T z) 4 := by
  simpa only [hj, ↓reduceIte, Nat.one_ne_zero, add_zero] using
    not_congr (root_test k D j (Or.inr (Or.inl hj)) hr hd)

theorem difference_iff (k D j : ℕ) (hj : j%6 = 5)
    (hr : D+j < 3*2^k) (hd : (2:ℤ)^k ∣ a (D+j)) :
    a (D+3*2^k+j) ≠ 0 ↔
    let B := D + 3*2^k
    let t := a (B+1) % 2^(k+3)
    let T (z : ℤ) := (Nat.rec (motive := fun _ => ℤ × ℤ) (z+t,t)
      (fun i r => (r.2, Int.xor r.2 ((B+i+2:ℕ):ℤ) - r.1)) j).1
    a B - a (B+1) ≠ Nat.rec (motive := fun _ => ℤ) (a D - a (D+1)) (fun _ z => z - T z) 4 := by
  simpa only [hj, ↓reduceIte, show (5:ℕ) ≠ 0 by decide, show (5:ℕ) ≠ 1 by decide, add_zero] using
    not_congr (root_test k D j (Or.inr (Or.inr hj)) hr hd)

/-- The first entry avoids four explicit forbidden values. -/
def H1 : Prop :=
  ∀ k : ℕ, 15 ≤ k → ∀ u : ℕ, 1 ≤ u → ∀ j : ℕ,
    j ∈ ([0,12,24,36] : List ℕ) → u%128 ∈ ([0,48,64,112] : List ℕ) →
    let D := 768*u-13
    D+j < 3*2^k → a (D+j) ≠ 0 → (2:ℤ)^k ∣ a (D+j) →
    let B := D + 3*2^k
    let t := a (B+1) % 2^(k+3)
    let T (z : ℤ) := (Nat.rec (motive := fun _ => ℤ × ℤ) (z,t)
      (fun i r => (r.2, Int.xor r.2 ((B+i+2:ℕ):ℤ) - r.1)) j).1
    a B ≠ Nat.rec (motive := fun _ => ℤ) (a D) (fun _ z => z - T z) 4

/-- The second entry has eight possible tests across the three rows. -/
def H2 : Prop :=
  ∀ k : ℕ, 15 ≤ k → ∀ u : ℕ, 1 ≤ u → ∀ j : ℕ,
    ((j ∈ ([1,7] : List ℕ) ∧ u%128 ∈ ([0,1] : List ℕ)) ∨
     (j ∈ ([13,19] : List ℕ) ∧ u%128 ∈ ([0,43] : List ℕ)) ∨
     (j ∈ ([49,55,61,67] : List ℕ) ∧ u%128 ∈ ([0,95] : List ℕ))) →
    let D := 768*u-13
    D+j < 3*2^k → a (D+j) ≠ 0 → (2:ℤ)^k ∣ a (D+j) →
    let B := D + 3*2^k
    let t := a B % 2^(k+3)
    let T (z : ℤ) := (Nat.rec (motive := fun _ => ℤ × ℤ) (t,z)
      (fun i r => (r.2, Int.xor r.2 ((B+i+2:ℕ):ℤ) - r.1)) j).1
    a (B+1) ≠ Nat.rec (motive := fun _ => ℤ) (a (D+1)) (fun _ z => z - T z) 4

/-- The difference has a single test, confined to multiples of 64. -/
def H3 : Prop :=
  ∀ k : ℕ, 15 ≤ k → ∀ u : ℕ, 1 ≤ u → ∀ j : ℕ, j = 11 → u%128 ∈ ([0,64] : List ℕ) →
    let D := 768*u-13
    D+j < 3*2^k → a (D+j) ≠ 0 → (2:ℤ)^k ∣ a (D+j) →
    let B := D + 3*2^k
    let t := a (B+1) % 2^(k+3)
    let T (z : ℤ) := (Nat.rec (motive := fun _ => ℤ × ℤ) (z+t,t)
      (fun i r => (r.2, Int.xor r.2 ((B+i+2:ℕ):ℤ) - r.1)) j).1
    a B - a (B+1) ≠ Nat.rec (motive := fun _ => ℤ) (a D - a (D+1)) (fun _ z => z - T z) 4

private theorem first_phase {j : ℕ} (h : j ∈ ([0,12,24,36] : List ℕ)) : j%6 = 0 := by
  simp at h
  omega

private theorem second_phase {j u : ℕ}
    (h : ((j ∈ ([1,7] : List ℕ) ∧ u%128 ∈ ([0,1] : List ℕ)) ∨
     (j ∈ ([13,19] : List ℕ) ∧ u%128 ∈ ([0,43] : List ℕ)) ∨
     (j ∈ ([49,55,61,67] : List ℕ) ∧ u%128 ∈ ([0,95] : List ℕ)))) :
    j%6 = 1 := by
  rcases h with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> simp at h <;> omega

/-- No additional exclusion has been imposed on these three projections. -/
theorem criterion : OMA.R_OeisA182510_conjecture1_R2.H2 ↔ H1 ∧ H2 ∧ H3 := by
  rw [at_centers]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro k hk u hu j hj hm D hr ne hd
      exact (first_iff k D j (first_phase hj) hr hd).mp
        (h k hk u hu j (Or.inl ⟨hj,hm⟩) hr ne hd)
    · intro k hk u hu j hj D hr ne hd
      apply (second_iff k D j (second_phase hj) hr hd).mp
      refine h k hk u hu j ?_ hr ne hd
      rcases hj with e|e|e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
    · intro k hk u hu j hj hm D hr ne hd
      exact (difference_iff k D j (by omega) hr hd).mp
        (h k hk u hu j (Or.inr (Or.inr (Or.inl ⟨hj,hm⟩))) hr ne hd)
  · rintro ⟨h₁,h₂,h₃⟩ k hk u hu j hj D hr ne hd
    rcases hj with ⟨e,hm⟩|e|⟨hj,hm⟩|e
    · exact (first_iff k D j (first_phase e) hr hd).mpr (h₁ k hk u hu j e hm hr ne hd)
    · exact (second_iff k D j (second_phase (u:=u) (Or.inl e)) hr hd).mpr
        (h₂ k hk u hu j (Or.inl e) hr ne hd)
    · exact (difference_iff k D j (by omega) hr hd).mpr (h₃ k hk u hu j hj hm hr ne hd)
    · exact (second_iff k D j (second_phase (u:=u) (Or.inr e)) hr hd).mpr
        (h₂ k hk u hu j (Or.inr e) hr ne hd)

theorem main : H1 → H2 → H3 → OMA.R_OeisA182510_conjecture1_R2.H2 := by
  exact fun h₁ h₂ h₃ => criterion.mpr ⟨h₁,h₂,h₃⟩

end OMA.R_OeisA182510_conjecture1_R2_H2_R1
