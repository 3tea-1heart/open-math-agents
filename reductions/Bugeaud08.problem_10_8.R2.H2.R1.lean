import OMAReductions.R_Bugeaud08_problem_10_8_R2

-- Reduction Bugeaud08.problem_10_8.R2.H2.R1 of step Bugeaud08.problem_10_8.R2.H2
-- Credit: @winsid96

/-!
Write q = p^k m, with p not dividing m. Each vertex (a,k,m) represents
the open interval of centre a/q and radius 1/(t m q). Its endpoints
are (A ± 1)/D. An edge says that the right endpoint of the old interval
is strictly inside the next interval. All tests use integers.

A path starting at (0,0,1) and going past 1/2 covers [0,1/2].
Conversely, if no path succeeds, the supremum of reachable right
endpoints is uncovered. This gives finite certificates for the entire
continuum at each precision. The two goals together are necessary as
well as sufficient, by converse and main below.
-/

namespace OMA.R_Bugeaud08_problem_10_8_R2_H2_R1

open Relation


/-- The first goal asks for precision 1/6 at all remaining primes. -/
def H1 : Prop :=
  let Path := fun (p t : ℕ) =>
    let D := fun u : ℤ × ℕ × ℕ => (t : ℤ) * u.2.2 * ((p ^ u.2.1 * u.2.2 : ℕ) : ℤ)
    let A := fun u : ℤ × ℕ × ℕ => (t : ℤ) * u.2.2 * u.1
    let E := fun u v : ℤ × ℕ × ℕ => ¬ p ∣ v.2.2 ∧
      |(A u + 1) * D v - A v * D u| < D u
    ∃ v, ReflTransGen E (0, 0, 1) v ∧ D v < 2 * (A v + 1)
  ∀ p : ℕ, p.Prime → 3 < p → Path p 6

/-- The second goal asks to improve a certificate by one precision level.
The new path may use completely different vertices. -/
def H2 : Prop :=
  let Path := fun (p t : ℕ) =>
    let D := fun u : ℤ × ℕ × ℕ => (t : ℤ) * u.2.2 * ((p ^ u.2.1 * u.2.2 : ℕ) : ℤ)
    let A := fun u : ℤ × ℕ × ℕ => (t : ℤ) * u.2.2 * u.1
    let E := fun u v : ℤ × ℕ × ℕ => ¬ p ∣ v.2.2 ∧
      |(A u + 1) * D v - A v * D u| < D u
    ∃ v, ReflTransGen E (0, 0, 1) v ∧ D v < 2 * (A v + 1)
  ∀ p t : ℕ, p.Prime → 6 ≤ t → Path p t → Path p (t + 1)

section

/-- A path advances by placing the current right endpoint in the next
open interval. If no finite path passes the goal, the supremum of all
reachable right endpoints is a point missed by every open interval. -/
theorem path_iff_cover {V : Type} (L R : V → ℝ) (ok : V → Prop)
    (E : V → V → Prop) (a : V) (b : ℝ)
    (ha : ok a) (hL : L a < 0) (hR : 0 < R a)
    (edge : ∀ u v, ok u → (E u v ↔ ok v ∧ L v < R u ∧ R u < R v)) :
    (∃ v, ReflTransGen E a v ∧ b < R v) ↔
      ∀ x : ℝ, 0 ≤ x → x ≤ b → ∃ v, ok v ∧ L v < x ∧ x < R v := by
  constructor
  · rintro ⟨v, hv, hvb⟩ x hx hxb
    have step (w : V) (hw : ReflTransGen E a w) :
        ok w ∧ (x < R w → ∃ z, ok z ∧ L z < x ∧ x < R z) := by
      induction hw with
      | refl => exact ⟨ha, fun h => ⟨a, ha, hL.trans_le hx, h⟩⟩
      | @tail u w hu e ih =>
        obtain ⟨hw', hl, _⟩ := (edge u w ih.1).mp e
        refine ⟨hw', ?_⟩
        intro hr
        rcases lt_or_ge x (R u) with h | h
        · exact ih.2 h
        · exact ⟨w, hw', hl.trans_le h, hr⟩
    exact (step v hv).2 (hxb.trans_lt hvb)
  · intro cover
    by_contra! fail
    let S := {x : ℝ | ∃ v, ReflTransGen E a v ∧ x = R v}
    have hs : R a ∈ S := ⟨a, .refl, rfl⟩
    have hn : S.Nonempty := ⟨R a, hs⟩
    have hb : ∀ x ∈ S, x ≤ b := by
      rintro _ ⟨v, hv, rfl⟩
      exact fail v hv
    have hu : BddAbove S := ⟨b, fun ⦃x⦄ h => hb x h⟩
    obtain ⟨v, hv, hl, hr⟩ := cover (sSup S)
      (hR.le.trans (le_csSup hu hs)) (csSup_le hn hb)
    obtain ⟨_, ⟨u, path, rfl⟩, hl'⟩ := exists_lt_of_lt_csSup hn hl
    have valid (w : V) (hw : ReflTransGen E a w) : ok w := by
      induction hw with
      | refl => exact ha
      | tail _ e ih => exact ((edge _ _ ih).mp e).1
    have le : R u ≤ sSup S := le_csSup hu (show R u ∈ S from ⟨u, path, rfl⟩)
    have e := (edge u v (valid u path)).mpr ⟨hv, hl', le.trans_lt hr⟩
    exact hr.not_ge (le_csSup hu (show R v ∈ S from ⟨v, path.tail e, rfl⟩))

end

section

theorem integer_chain {V : Type} (A D : V → ℤ) (ok : V → Prop)
    (a : V) (ha : ok a) (hz : A a = 0) (hd : ∀ v, ok v → 0 < D v) :
    let E := fun u v => ok v ∧ |(A u + 1) * D v - A v * D u| < D u
    (∃ v, ReflTransGen E a v ∧ D v < 2 * (A v + 1)) ↔
      ∀ x : ℝ, 0 ≤ x → x ≤ 1/2 → ∃ v, ok v ∧ |(D v : ℝ) * x - A v| < 1 := by
  let E := fun u v => ok v ∧ |(A u + 1) * D v - A v * D u| < D u
  let L := fun v => ((A v : ℝ) - 1) / D v
  let R := fun v => ((A v : ℝ) + 1) / D v
  have hp (v : V) (h : ok v) : (0 : ℝ) < D v := by exact_mod_cast hd v h
  have mem (v : V) (h : ok v) (x : ℝ) :
      L v < x ∧ x < R v ↔ |(D v : ℝ) * x - A v| < 1 := by
    dsimp only [L, R]
    rw [div_lt_iff₀ (hp v h), lt_div_iff₀ (hp v h), abs_lt]
    constructor <;> intro e <;> constructor <;> linarith
  have edge (u v : V) (hu : ok u) : E u v ↔ ok v ∧ L v < R u ∧ R u < R v := by
    apply and_congr_right
    intro hv
    rw [mem v hv]
    have e : (D v : ℝ) * R u - A v =
        (((A u : ℝ) + 1) * D v - (A v : ℝ) * D u) / D u := by
      dsimp only [R]
      have := hp u hu
      field_simp
    rw [e, abs_div, abs_of_pos (hp u hu), div_lt_iff₀ (hp u hu), one_mul]
    norm_cast
  have h₁ : L a < 0 := div_neg_of_neg_of_pos (by rw [hz]; norm_num) (hp a ha)
  have h₂ : 0 < R a := div_pos (by rw [hz]; norm_num) (hp a ha)
  have valid (v : V) (h : ReflTransGen E a v) : ok v := by
    cases h with
    | refl => exact ha
    | tail _ he => exact he.1
  refine Iff.trans ?_ ((path_iff_cover L R ok E a (1/2) ha h₁ h₂ edge).trans ?_)
  · apply exists_congr
    intro v
    apply and_congr_right
    intro h
    dsimp only [R]
    rw [div_lt_div_iff₀ (by norm_num : (0:ℝ) < 2) (hp v (valid v h)), one_mul, mul_comm _ (2:ℝ)]
    norm_cast
  · refine forall_congr' fun x => imp_congr_right fun _ => imp_congr_right fun _ => ?_
    exact exists_congr fun v => and_congr_right fun h => mem v h x

end

section

/-- A finite certificate at precision 1/6 for the prime 2. -/
theorem path_two :
    let Path := fun (p t : ℕ) =>
      let D := fun u : ℤ × ℕ × ℕ => (t : ℤ) * u.2.2 * ((p ^ u.2.1 * u.2.2 : ℕ) : ℤ)
      let A := fun u : ℤ × ℕ × ℕ => (t : ℤ) * u.2.2 * u.1
      let E := fun u v : ℤ × ℕ × ℕ => ¬ p ∣ v.2.2 ∧
        |(A u + 1) * D v - A v * D u| < D u
      ∃ v, ReflTransGen E (0, 0, 1) v ∧ D v < 2 * (A v + 1)
    Path 2 6 := by
  dsimp only
  refine ⟨(1, 1, 1), ?_, by decide⟩
  refine ReflTransGen.tail (b := (5, 2, 3)) ?_ (by decide)
  refine ReflTransGen.tail (b := (7, 0, 17)) ?_ (by decide)
  refine ReflTransGen.tail (b := (13, 5, 1)) ?_ (by decide)
  refine ReflTransGen.tail (b := (2, 0, 5)) ?_ (by decide)
  refine ReflTransGen.tail (b := (3, 3, 1)) ?_ (by decide)
  refine ReflTransGen.tail (b := (17, 4, 3)) ?_ (by decide)
  refine ReflTransGen.tail (b := (6, 0, 17)) ?_ (by decide)
  refine ReflTransGen.tail (b := (45, 7, 1)) ?_ (by decide)
  refine ReflTransGen.tail (b := (1, 0, 3)) ?_ (by decide)
  refine ReflTransGen.tail (b := (5, 4, 1)) ?_ (by decide)
  refine ReflTransGen.tail (b := (3, 1, 5)) ?_ (by decide)
  refine ReflTransGen.tail (b := (19, 6, 1)) ?_ (by decide)
  refine ReflTransGen.tail (b := (5, 0, 17)) ?_ (by decide)
  refine ReflTransGen.tail (b := (7, 3, 3)) ?_ (by decide)
  refine ReflTransGen.tail (b := (1, 2, 1)) ?_ (by decide)
  refine ReflTransGen.tail (b := (5, 3, 3)) ?_ (by decide)
  refine ReflTransGen.tail (b := (1, 0, 5)) ?_ (by decide)
  refine ReflTransGen.tail (b := (3, 4, 1)) ?_ (by decide)
  refine ReflTransGen.tail (b := (17, 5, 3)) ?_ (by decide)
  refine ReflTransGen.tail (b := (3, 0, 17)) ?_ (by decide)
  refine ReflTransGen.tail (b := (1, 1, 3)) ?_ (by decide)
  refine ReflTransGen.tail (b := (0, 0, 1)) ?_ (by decide)
  exact .refl

/-- A finite certificate at precision 1/6 for the prime 3. -/
theorem path_three :
    let Path := fun (p t : ℕ) =>
      let D := fun u : ℤ × ℕ × ℕ => (t : ℤ) * u.2.2 * ((p ^ u.2.1 * u.2.2 : ℕ) : ℤ)
      let A := fun u : ℤ × ℕ × ℕ => (t : ℤ) * u.2.2 * u.1
      let E := fun u v : ℤ × ℕ × ℕ => ¬ p ∣ v.2.2 ∧
        |(A u + 1) * D v - A v * D u| < D u
      ∃ v, ReflTransGen E (0, 0, 1) v ∧ D v < 2 * (A v + 1)
    Path 3 6 := by
  dsimp only
  refine ⟨(1, 0, 2), ?_, by decide⟩
  refine ReflTransGen.tail (b := (4, 2, 1)) ?_ (by decide)
  refine ReflTransGen.tail (b := (23, 3, 2)) ?_ (by decide)
  refine ReflTransGen.tail (b := (103, 5, 1)) ?_ (by decide)
  refine ReflTransGen.tail (b := (11, 0, 26)) ?_ (by decide)
  refine ReflTransGen.tail (b := (19, 2, 5)) ?_ (by decide)
  refine ReflTransGen.tail (b := (34, 4, 1)) ?_ (by decide)
  refine ReflTransGen.tail (b := (5, 1, 4)) ?_ (by decide)
  refine ReflTransGen.tail (b := (11, 3, 1)) ?_ (by decide)
  refine ReflTransGen.tail (b := (2, 0, 5)) ?_ (by decide)
  refine ReflTransGen.tail (b := (7, 2, 2)) ?_ (by decide)
  refine ReflTransGen.tail (b := (1, 1, 1)) ?_ (by decide)
  refine ReflTransGen.tail (b := (5, 2, 2)) ?_ (by decide)
  refine ReflTransGen.tail (b := (22, 4, 1)) ?_ (by decide)
  refine ReflTransGen.tail (b := (17, 2, 7)) ?_ (by decide)
  refine ReflTransGen.tail (b := (7, 0, 26)) ?_ (by decide)
  refine ReflTransGen.tail (b := (196, 6, 1)) ?_ (by decide)
  refine ReflTransGen.tail (b := (4, 1, 5)) ?_ (by decide)
  refine ReflTransGen.tail (b := (7, 3, 1)) ?_ (by decide)
  refine ReflTransGen.tail (b := (1, 0, 4)) ?_ (by decide)
  refine ReflTransGen.tail (b := (2, 2, 1)) ?_ (by decide)
  refine ReflTransGen.tail (b := (1, 0, 5)) ?_ (by decide)
  refine ReflTransGen.tail (b := (47, 5, 1)) ?_ (by decide)
  refine ReflTransGen.tail (b := (26, 3, 5)) ?_ (by decide)
  refine ReflTransGen.tail (b := (5, 0, 26)) ?_ (by decide)
  refine ReflTransGen.tail (b := (140, 6, 1)) ?_ (by decide)
  refine ReflTransGen.tail (b := (31, 4, 2)) ?_ (by decide)
  refine ReflTransGen.tail (b := (5, 3, 1)) ?_ (by decide)
  refine ReflTransGen.tail (b := (1, 1, 2)) ?_ (by decide)
  refine ReflTransGen.tail (b := (0, 0, 1)) ?_ (by decide)
  exact .refl

end

section

theorem interval_point (p t : ℕ) (ht : 0 < t) (x : ℝ) (a : ℤ) (k m : ℕ) :
    |(((t : ℤ) * m * ((p ^ k * m : ℕ) : ℤ) : ℤ) : ℝ) * x -
      (((t : ℤ) * m * a : ℤ) : ℝ)| < 1 ↔
    (m : ℝ) * |((p ^ k * m : ℕ) : ℝ) * x - a| < 1 / (t : ℝ) := by
  rw [lt_div_iff₀ (by exact_mod_cast ht : 0 < (t : ℝ))]
  push_cast
  rw [show (t : ℝ) * m * ((p : ℝ) ^ k * m) * x - t * (m : ℝ) * a =
      t * (m : ℝ) * ((p : ℝ) ^ k * m * x - a) by ring,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t * (m : ℝ)), mul_assoc, mul_comm (t : ℝ)]

/-- An all-integer path certificate characterizes the uniform real estimate. -/
theorem chain_iff (p t : ℕ) (hp : p.Prime) (ht : 0 < t) :
    let Path := fun (p t : ℕ) =>
      let D := fun u : ℤ × ℕ × ℕ => (t : ℤ) * u.2.2 * ((p ^ u.2.1 * u.2.2 : ℕ) : ℤ)
      let A := fun u : ℤ × ℕ × ℕ => (t : ℤ) * u.2.2 * u.1
      let E := fun u v : ℤ × ℕ × ℕ => ¬ p ∣ v.2.2 ∧
        |(A u + 1) * D v - A v * D u| < D u
      ∃ v, ReflTransGen E (0, 0, 1) v ∧ D v < 2 * (A v + 1)
    Path p t ↔ ∀ x : ℝ, 0 ≤ x → x ≤ 1/2 →
      ∃ k m : ℕ, 1 ≤ m ∧ ¬ p ∣ m ∧
        (m : ℝ) * distToNearestInt (((p ^ k * m : ℕ) : ℝ) * x) < 1 / (t : ℝ) := by
  let D := fun u : ℤ × ℕ × ℕ => (t : ℤ) * u.2.2 * ((p ^ u.2.1 * u.2.2 : ℕ) : ℤ)
  let A := fun u : ℤ × ℕ × ℕ => (t : ℤ) * u.2.2 * u.1
  have pos (m : ℕ) (hm : ¬ p ∣ m) : 0 < m :=
    Nat.pos_of_ne_zero (fun h => hm (by rw [h]; exact dvd_zero p))
  have hd (v : ℤ × ℕ × ℕ) (hv : ¬ p ∣ v.2.2) : 0 < D v := by
    have := pos _ hv
    have := hp.pos
    dsimp only [D]
    positivity
  have e := integer_chain A D (fun v => ¬ p ∣ v.2.2) (0,0,1)
    hp.not_dvd_one (by simp [A]) hd
  refine e.trans ?_
  constructor
  · intro h x hx hi
    obtain ⟨⟨a, k, m⟩, hm, hmem⟩ := h x hx hi
    exact ⟨k, m, pos m hm, hm, lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (round_le _ a) (Nat.cast_nonneg m))
      ((interval_point p t ht x a k m).mp hmem)⟩
  · intro h x hx hi
    obtain ⟨k, m, _, hm, hmem⟩ := h x hx hi
    let a := round (((p ^ k * m : ℕ) : ℝ) * x)
    exact ⟨(a, k, m), hm, (interval_point p t ht x a k m).mpr hmem⟩

end

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f9721a68742694927283d787ea7ebeca99bfae42/proofs/Bugeaud08.problem_10_8.R2.H1.lean#L31-L33 (via LTS Wiki)
lemma distToNearestInt_intCast (z : ℤ) : distToNearestInt (z : ℝ) = 0 := by
  unfold distToNearestInt
  rw [round_intCast, sub_self, abs_zero]

/-- The bad-approximation hypothesis already forces irrationality. For
all other points, splitting off the p-part only decreases the score. -/
theorem universal (h : OMA.R_Bugeaud08_problem_10_8_R2.H2) (p : ℕ) (hp : p.Prime)
    (ε : ℝ) (he : 0 < ε) (x : ℝ) (hx : 0 ≤ x) (hb : x ≤ 1/2) :
    ∃ k m : ℕ, 1 ≤ m ∧ ¬ p ∣ m ∧
      (m : ℝ) * distToNearestInt (((p ^ k * m : ℕ) : ℝ) * x) < ε := by
  by_cases bad : ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 1 ≤ q →
      c ≤ (q : ℝ) * distToNearestInt ((q : ℝ) * x)
  · have hi : Irrational x := by
      rintro ⟨r, hr⟩
      obtain ⟨c, hc, hl⟩ := bad
      specialize hl r.den r.den_pos
      have hr' : (r.den : ℝ) * x = (r.num : ℝ) := by
        rw [← hr, Rat.cast_def]
        have hn : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
        field_simp
      rw [hr', distToNearestInt_intCast, mul_zero] at hl
      exact hc.not_ge hl
    have ha : 0 < x := hx.lt_of_ne (by
      intro e
      exact hi ⟨0, by rw [← e]; norm_num⟩)
    have hh : x < 1/2 := hb.lt_of_ne (by
      intro e
      exact hi ⟨1/2, by rw [e]; norm_num⟩)
    exact h p hp x ha hh hi bad ε he
  · have low : ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) * distToNearestInt ((q : ℝ) * x) < ε := by
      by_contra! fail
      exact bad ⟨ε, he, fail⟩
    obtain ⟨q, hq, hlow⟩ := low
    obtain ⟨k, m, hm, eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (show q ≠ 0 by omega) p hp.ne_one
    subst q
    have hm' : m ≠ 0 := fun h0 => hm (by rw [h0]; exact dvd_zero p)
    have le : m ≤ p ^ k * m := Nat.le_mul_of_pos_left m (pow_pos hp.pos k)
    exact ⟨k, m, Nat.pos_of_ne_zero hm', hm,
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr le) (distToNearestInt_nonneg _)) hlow⟩

end

/-- At p = 2 or 3 the strict bound 1/6 holds throughout the half interval. -/
theorem small_primes (p : ℕ) (hp : p.Prime) (hle : p ≤ 3)
    (x : ℝ) (hx : 0 ≤ x) (hb : x ≤ 1/2) :
    ∃ k m : ℕ, 1 ≤ m ∧ ¬ p ∣ m ∧
      (m : ℝ) * distToNearestInt (((p ^ k * m : ℕ) : ℝ) * x) < 1 / 6 := by
  have hs : p = 2 ∨ p = 3 := by have := hp.two_le; omega
  have h := (chain_iff p 6 hp (by decide)).mp (by
    rcases hs with rfl | rfl
    · exact path_two
    · exact path_three) x hx hb
  simpa using h

theorem converse (h : OMA.R_Bugeaud08_problem_10_8_R2.H2) : H1 ∧ H2 := by
  constructor
  · intro p hp _
    exact (chain_iff p 6 hp (by decide)).mpr (universal h p hp _ (by positivity))
  · intro p t hp _ _
    exact (chain_iff p (t+1) hp (by omega)).mpr (universal h p hp _ (by positivity))

theorem main : H1 → H2 → OMA.R_Bugeaud08_problem_10_8_R2.H2 := by
  intro base step p hp x hx hb _ _ ε he
  let Path := fun (p t : ℕ) =>
    let D := fun u : ℤ × ℕ × ℕ => (t : ℤ) * u.2.2 * ((p ^ u.2.1 * u.2.2 : ℕ) : ℤ)
    let A := fun u : ℤ × ℕ × ℕ => (t : ℤ) * u.2.2 * u.1
    let E := fun u v : ℤ × ℕ × ℕ => ¬ p ∣ v.2.2 ∧
      |(A u + 1) * D v - A v * D u| < D u
    ∃ v, ReflTransGen E (0, 0, 1) v ∧ D v < 2 * (A v + 1)
  have paths (t : ℕ) (ht : 6 ≤ t) : Path p t := by
    induction t, ht using Nat.le_induction with
    | base =>
      rcases lt_or_ge 3 p with h | h
      · exact base p hp h
      · apply (chain_iff p 6 hp (by decide)).mpr
        simpa using small_primes p hp h
    | succ t ht ih => exact step p t hp ht ih
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
  obtain ⟨k, m, hm, hd, h⟩ := (chain_iff p (n + 6) hp (by omega)).mp
    (paths (n + 6) (by omega)) x hx.le hb.le
  have le : 1 / ((n + 6 : ℕ) : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  exact ⟨k, m, hm, hd, h.trans (le.trans_lt hn)⟩

end OMA.R_Bugeaud08_problem_10_8_R2_H2_R1
