import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2

/-
# A sharp local inverse theorem for plane interpolation

Suppose that one point of a finite plane set cannot be separated from
the others in degree less than m. If the sample has size at most
`(m+2)^2 / 4`, there are integers `1 ≤ d ≤ e ≤ (m+2)/2` such that

* the sample has at least `e(m+2-e)` points, and
* an irreducible curve of degree d through the specified point contains
  at least `d(m+2-e)` sample points.

This is over any field. Start with a minimal obstruction to separation.
Two disjoint subsets can each determine all polynomial values, at two
complementary degrees. On an irreducible component, a vanishing equation
of small degree independent of the component equation would give too
few points by Bézout. Cutting out the other components reduces the
tested degree and the degree of a least equation by the same amount.
-/

namespace Green68Interpolation

open Finset MvPolynomial Module
open OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2
open scoped Classical

abbrev Plane (K : Type*) := Fin 2 → K
abbrev Poly (K : Type*) [Field K] := MvPolynomial (Fin 2) K

variable {K : Type*} [Field K]

def Vanishes (A : Finset (Plane K)) (P : Poly K) : Prop := ∀ x ∈ A, eval x P = 0

def Hard (A : Finset (Plane K)) (a : Plane K) (m : ℕ) : Prop :=
  ∀ P : Poly K, P.totalDegree < m →
    (∀ b ∈ A, b ≠ a → eval b P = 0) → eval a P = 0

def Determines (A B : Finset (Plane K)) (u : ℕ) : Prop :=
  ∀ P : Poly K, P.totalDegree < u → Vanishes B P → Vanishes A P

def Least (A : Finset (Plane K)) (F : Poly K) : Prop :=
  F ≠ 0 ∧ Vanishes A F ∧ ∀ P : Poly K, P ≠ 0 → Vanishes A P → F.totalDegree ≤ P.totalDegree

variable {A S T : Finset (Plane K)} {a : Plane K} {m u v : ℕ}

omit [Field K] in
lemma minimal_subset (A : Finset (Plane K)) (p : Finset (Plane K) → Prop) (h : p A) :
    ∃ S ⊆ A, p S ∧ ∀ b ∈ S, ¬ p (S.erase b) := by
  obtain ⟨S, hs, hm⟩ := exists_min_image (A.powerset.filter p) Finset.card
    ⟨A, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, h⟩⟩
  obtain ⟨sub, hp⟩ := mem_filter.mp hs
  have ha := mem_powerset.mp sub
  exact ⟨S, ha, hp, fun b hb he ↦ (card_erase_lt_of_mem hb).not_ge
    (hm _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset b S).trans ha), he⟩))⟩

/-- In a minimal obstruction every point is hard. -/
lemma minimal_obstruction (ha : a ∈ A) (hard : Hard A a m) :
    ∃ S ⊆ A, a ∈ S ∧ ∀ b ∈ S, Hard S b m := by
  obtain ⟨S, hsub, ⟨has, hs⟩, minimal⟩ := minimal_subset A
    (fun S ↦ a ∈ S ∧ Hard S a m) ⟨ha, hard⟩
  refine ⟨S, hsub, has, ?_⟩
  intro b hb
  by_cases eq : b = a
  · exact eq.symm ▸ hs
  have hab : a ≠ b := Ne.symm eq
  have easy : ¬ Hard (S.erase b) a m :=
    fun h ↦ minimal b hb ⟨mem_erase.mpr ⟨hab, has⟩, h⟩
  unfold Hard at easy
  push Not at easy
  obtain ⟨Q, hq, hqz, hqa⟩ := easy
  intro P hp hpz
  by_contra hpb
  let R := C (eval b P) * Q - C (eval b Q) * P
  have hr : R.totalDegree < m := by
    refine (totalDegree_sub _ _).trans_lt (max_lt ?_ ?_)
    · exact (totalDegree_mul _ _).trans_lt (by simpa using hq)
    · exact (totalDegree_mul _ _).trans_lt (by simpa using hp)
  have vanish : ∀ x ∈ S, x ≠ a → eval x R = 0 := by
    intro x hx hxa
    by_cases h : x = b
    · simp [R, h, mul_comm]
    · simp [R, hpz x hx h, hqz x (mem_erase.mpr ⟨h, hx⟩) hxa]
  have h := hs R hr vanish
  simp [R, hpz a has hab, hpb, hqa] at h

/-- A minimal determining set leaves a determining complement at the other degree. -/
lemma disjoint_samples (hard : ∀ x ∈ S, Hard S x m) (sum : u + v ≤ m + 1) :
    ∃ T ⊆ S, Determines S T u ∧ Determines S (S \ T) v := by
  obtain ⟨T, sub, det, minimal⟩ := minimal_subset S
    (fun T ↦ Determines S T u) (fun _ _ h ↦ h)
  refine ⟨T, sub, det, ?_⟩
  intro P hp hz x hx
  by_cases hxt : x ∈ T
  · have fail := minimal x hxt
    unfold Determines at fail
    push Not at fail
    obtain ⟨Q, hq, hqz, hqn⟩ := fail
    have ne : eval x Q ≠ 0 := by
      intro h
      apply hqn
      apply det Q hq
      intro y hy
      by_cases he : y = x
      · exact he.symm ▸ h
      exact hqz y (mem_erase.mpr ⟨he, hy⟩)
    have hpq : (P * Q).totalDegree < m := (totalDegree_mul _ _).trans_lt (by omega)
    have h := hard x hx (P * Q) hpq (by
      intro y hy hyx
      rw [eval_mul]
      by_cases hyt : y ∈ T
      · exact mul_eq_zero_of_right _ (hqz y (mem_erase.mpr ⟨hyx, hyt⟩))
      · exact mul_eq_zero_of_left (hz y (mem_sdiff.mpr ⟨hy, hyt⟩)) _)
    rw [eval_mul] at h
    exact (mul_eq_zero.mp h).resolve_right ne
  · exact hz x (mem_sdiff.mpr ⟨hx, hxt⟩)

/-- The elementary polynomial dimension bound on a determining set. -/
lemma sample_size (det : Determines S T u)
    (full : ∀ P : Poly K, P.totalDegree < u → Vanishes S P → P = 0) :
    u * (u+1) ≤ 2 * T.card := by
  cases u with
  | zero => simp
  | succ n =>
    let V := restrictTotalDegree (Fin 2) K n
    let E : V →ₗ[K] (T → K) := LinearMap.pi fun z ↦
      (MvPolynomial.aeval (z : Fin 2 → K)).toLinearMap.comp V.subtype
    have inj : Function.Injective E := by
      intro P Q he
      have hd : (P.val - Q.val).totalDegree < n+1 :=
        Nat.lt_succ_of_le ((mem_restrictTotalDegree _ _ _).mp (V.sub_mem P.2 Q.2))
      apply Subtype.ext
      apply sub_eq_zero.mp
      refine full _ hd (det _ hd ?_)
      intro x hx
      rw [eval_sub, sub_eq_zero]
      exact congrFun he ⟨x, hx⟩
    have hb := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hb
    rw [← plane_dimension K n]
    exact Nat.mul_le_mul_left _ hb

lemma has_least (S : Finset (Plane K)) : ∃ F : Poly K, Least S F := by
  let E (n : ℕ) := ∃ P : Poly K, P ≠ 0 ∧ Vanishes S P ∧ P.totalDegree = n
  have hex : ∃ n, E n := by
    let L (z : Plane K) : Poly K := X 0 - C (z 0)
    refine ⟨_, ∏ z ∈ S, L z, ?_, ?_, rfl⟩
    · refine prod_ne_zero_iff.mpr fun z _ h ↦ ?_
      have := congrArg totalDegree (sub_eq_zero.mp h)
      simp at this
    · intro z hz
      rw [eval_prod]
      exact prod_eq_zero hz (by simp [L])
  obtain ⟨F, hn, hz, hd⟩ := Nat.find_spec hex
  refine ⟨F, hn, hz, ?_⟩
  intro P hp h
  rw [hd]
  exact Nat.find_min' hex ⟨P, hp, h, rfl⟩

lemma no_small {F : Poly K} (h : Least S F) (hu : u ≤ F.totalDegree) (P : Poly K)
    (hp : P.totalDegree < u) (hz : Vanishes S P) : P = 0 := by
  by_contra ne
  exact hp.not_ge (hu.trans (h.2.2 P ne hz))

/-- The smaller root of the quadratic bound is the relevant one. -/
lemma least_degree {F : Poly K} (h : Least S F) (hard : ∀ x ∈ S, Hard S x m)
    (pos : 0 < m) (small : 4*S.card ≤ (m+2)^2) :
    2 * F.totalDegree ≤ m + 2 := by
  by_contra! big
  let u := (m+2)/2 + 1
  let v := m+1-u
  have sum : u+v = m+1 := by omega
  obtain ⟨T, sub, hu, hv⟩ := disjoint_samples (u := u) (v := v) hard sum.le
  have a := sample_size hu (no_small h (by omega))
  have b := sample_size hv (no_small h (by omega))
  have size := card_sdiff_add_card_eq_card sub
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show v+2 ≤ u by omega)
  have gap : 2*(u*(u+1)+v*(v+1)) > (m+2)^2 := by
    rw [show m+2=u+v+1 by omega, hj]
    nlinarith
  omega

/-- Dimension after discarding multiples of a degree d polynomial. -/
lemma curve_size {F : Poly K} (hn : F ≠ 0) (det : Determines S T u)
    (div : ∀ P : Poly K, P.totalDegree < u → Vanishes S P → F ∣ P) :
    F.totalDegree * (2*u+1) ≤ 2*T.card + F.totalDegree*F.totalDegree := by
  by_cases small : u ≤ F.totalDegree
  · have full : ∀ P : Poly K, P.totalDegree < u → Vanishes S P → P = 0 := by
      intro P hp hz
      by_contra ne
      exact hp.not_ge (small.trans (totalDegree_le_of_dvd_of_isDomain (div P hp hz) ne))
    have lower := sample_size det full
    rcases small.eq_or_lt with he | hl
    · rw [he] at lower ⊢
      nlinarith
    obtain ⟨j, h⟩ := Nat.exists_eq_add_of_le (show u+1 ≤ F.totalDegree from hl)
    rw [h]
    nlinarith
  obtain ⟨n, he⟩ := Nat.exists_eq_add_of_le (show F.totalDegree+1 ≤ u from lt_of_not_ge small)
  let d := F.totalDegree
  have eq : u = d+n+1 := by omega
  let V (h : ℕ) := restrictTotalDegree (Fin 2) K h
  let E : V (d+n) →ₗ[K] (T → K) := LinearMap.pi fun z ↦
    (MvPolynomial.aeval (z : Fin 2 → K)).toLinearMap.comp (V (d+n)).subtype
  let π := (V (d+n)).subtype.comp (LinearMap.ker E).subtype
  have inj : Function.Injective π := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  let J := (LinearMap.mulLeft K F).comp (V n).subtype
  have sub : LinearMap.range π ≤ LinearMap.range J := by
    rintro _ ⟨P, rfl⟩
    have hd : P.1.1.totalDegree ≤ d+n := (mem_restrictTotalDegree _ _ _).mp P.1.2
    have hz : Vanishes T P.1.1 := fun x hx ↦
      congrFun (LinearMap.mem_ker.mp P.2) ⟨x, hx⟩
    have hlt : P.1.1.totalDegree < u := by omega
    obtain ⟨H, hH⟩ := div _ hlt (det _ hlt hz)
    have hh : H.totalDegree ≤ n := by
      by_cases h : H = 0
      · simp [h]
      rw [hH, totalDegree_mul_of_isDomain hn h] at hd
      omega
    exact ⟨⟨H, (mem_restrictTotalDegree _ _ _).mpr hh⟩, hH.symm⟩
  have bound : finrank K (LinearMap.ker E) ≤ finrank K (V n) := by
    rw [← LinearMap.finrank_range_of_inj inj]
    exact (Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le J)
  have rank := LinearMap.finrank_range_add_finrank_ker E
  have upper := Submodule.finrank_le (LinearMap.range E)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at upper
  have first := plane_dimension K (d+n)
  have last := plane_dimension K n
  have diff : (d+n+1)*(d+n+2) + d*d =
      (n+1)*(n+2) + d*(2*u+1) := by rw [eq]; ring
  dsimp only [V] at bound rank upper
  change d * (2*u+1) ≤ 2*T.card + d*d
  omega

/-- Add the two dimension estimates when all the equations up to the relevant
degrees are multiples of the same polynomial. -/
lemma double_count {F : Poly K} (hn : F ≠ 0) (hard : ∀ x ∈ S, Hard S x m)
    (hsum : u + v ≤ m + 1)
    (hu : ∀ P : Poly K, P.totalDegree < u → Vanishes S P → F ∣ P)
    (hv : ∀ P : Poly K, P.totalDegree < v → Vanishes S P → F ∣ P) :
    F.totalDegree * (u+v+1) ≤ S.card + F.totalDegree * F.totalDegree := by
  obtain ⟨T, sub, du, dv⟩ := disjoint_samples hard hsum
  have a := curve_size hn du hu
  have b := curve_size hn dv hv
  have hc := card_sdiff_add_card_eq_card sub
  nlinarith

lemma degree_pos {P : Poly K} (hne : P ≠ 0) (hu : ¬ IsUnit P) : 0 < P.totalDegree := by
  by_contra! h
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  apply hu
  rw [he]
  exact (isUnit_iff_ne_zero.mpr (fun hz ↦ hne (he.trans (by rw [hz, map_zero])))).map C

/-- The first nonmultiple of degree at most half the tested order would
force more common zeros than Bézout allows. -/
lemma prime_bound {F : Poly K} (hm : Least S F) (hir : Irreducible F)
    (hard : ∀ x ∈ S, Hard S x m) :
    F.totalDegree * (m+2) ≤ S.card + F.totalDegree * F.totalDegree := by
  have all (q : ℕ) (hq : 2*q ≤ m+1) :
      ∀ P : Poly K, P.totalDegree = q → Vanishes S P → F ∣ P := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro P hp hz
      by_contra ndvd
      have ne : P ≠ 0 := fun h ↦ ndvd (by rw [h]; exact dvd_zero _)
      have le := (hm.2.2 P ne hz).trans hp.le
      have smaller : ∀ Q : Poly K, Q.totalDegree < q → Vanishes S Q → F ∣ Q :=
        fun Q hQ hv ↦ ih Q.totalDegree hQ (by omega) Q rfl hv
      have lower := double_count hm.1 hard (show q+q ≤ m+1 by omega) smaller smaller
      have upper := plane_bezout F P hir.prime
        ndvd S hm.2.1 hz
      rw [hp] at upper
      have pos := degree_pos hm.1 hir.not_isUnit
      nlinarith [Nat.mul_le_mul_left F.totalDegree le]
  let u := (m+1)/2
  let v := m+1-u
  have eq : u+v = m+1 := by omega
  have key := double_count hm.1 hard eq.le
    (fun P hp hz ↦ all _ (by omega) P rfl hz)
    (fun P hp hz ↦ all _ (by omega) P rfl hz)
  rw [eq] at key
  exact key

/-- Removing the zeros of the cofactor reduces both degrees by the same amount. -/
lemma restrict_factor {G H : Poly K} (least : Least S (G * H))
    (hard : ∀ x ∈ S, Hard S x m) :
    Least (S.filter fun x ↦ eval x H ≠ 0) G ∧
      ∀ x ∈ S.filter (fun x ↦ eval x H ≠ 0), Hard (S.filter fun y ↦ eval y H ≠ 0)
        x (m - H.totalDegree) := by
  have ng := left_ne_zero_of_mul least.1
  have nh := right_ne_zero_of_mul least.1
  refine ⟨⟨ng, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨hs, ne⟩ := mem_filter.mp hx
    have h := least.2.1 x hs
    rw [eval_mul] at h
    exact (mul_eq_zero.mp h).resolve_right ne
  · intro P hp hz
    have van : Vanishes S (P*H) := by
      intro x hx
      rw [eval_mul]
      by_cases h : eval x H = 0
      · rw [h, mul_zero]
      rw [hz x (mem_filter.mpr ⟨hx, h⟩), zero_mul]
    have h := least.2.2 _ (mul_ne_zero hp nh) van
    rw [totalDegree_mul_of_isDomain ng nh, totalDegree_mul_of_isDomain hp nh] at h
    omega
  · intro x hx P hp hz
    obtain ⟨hs, ne⟩ := mem_filter.mp hx
    have hd : (P*H).totalDegree < m := (totalDegree_mul _ _).trans_lt (by omega)
    have h := hard x hs (P*H) hd (by
      intro y hy hyx
      rw [eval_mul]
      by_cases h : eval y H = 0
      · rw [h, mul_zero]
      rw [hz y (mem_filter.mpr ⟨hy, h⟩) hyx, zero_mul])
    rw [eval_mul] at h
    exact (mul_eq_zero.mp h).resolve_right ne

/-- The marked point need only lie on the equation. It can disappear from
the sample when it is a common zero of two factors. -/
def Captures (S : Finset (Plane K)) (a : Plane K) (e L : ℕ) : Prop :=
  ∃ H : Poly K, Irreducible H ∧ eval a H = 0 ∧ 0 < H.totalDegree ∧
    H.totalDegree ≤ e ∧ H.totalDegree * L ≤ (S.filter fun x ↦ eval x H = 0).card

lemma Captures.mono {e e' L : ℕ} (h : Captures T a e L)
    (sub : T ⊆ S) (he : e ≤ e') : Captures S a e' L := by
  obtain ⟨H, hir, hz, pos, hd, hc⟩ := h
  exact ⟨H, hir, hz, pos, hd.trans he, hc.trans
    (card_le_card (filter_subset_filter _ sub))⟩

theorem component_bound (e L : ℕ) (he : e ≤ L) {F : Poly K}
    (least : Least S F) (deg : F.totalDegree = e) (pos : 0 < e)
    (eq : m + 2 = e + L) (hard : ∀ x ∈ S, Hard S x m) :
    e * L ≤ S.card ∧ ∀ z : Plane K, eval z F = 0 → Captures S z e L := by
  induction e using Nat.strong_induction_on generalizing S F m with
  | h e ih =>
    by_cases hir : Irreducible F
    · have hb := prime_bound least hir hard
      rw [deg, eq, mul_add] at hb
      have size : e * L ≤ S.card := by omega
      refine ⟨size, fun z hz ↦ ⟨F, hir, hz, by omega, deg.le, ?_⟩⟩
      rw [deg]
      exact size.trans (card_le_card fun x hx ↦ mem_filter.mpr ⟨hx, least.2.1 x hx⟩)
    have nu : ¬ IsUnit F := fun h ↦ pos.ne' (deg.symm.trans
      (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp h).2)
    obtain ⟨G, H, fac, ng, nh⟩ : ∃ G H, F = G * H ∧ ¬ IsUnit G ∧ ¬ IsUnit H := by
      by_contra! h
      exact hir ⟨nu, fun G H hf ↦ or_iff_not_imp_left.mpr (h G H hf)⟩
    subst F
    have gne := left_ne_zero_of_mul least.1
    have hne := right_ne_zero_of_mul least.1
    have gp := degree_pos gne ng
    have hp := degree_pos hne nh
    rw [totalDegree_mul_of_isDomain gne hne] at deg
    let B := S.filter fun x ↦ eval x H ≠ 0
    let C := S.filter fun x ↦ eval x G ≠ 0
    obtain ⟨lg, hg⟩ := restrict_factor least hard
    have flip : Least S (H * G) := by rw [mul_comm]; exact least
    obtain ⟨lh, hh⟩ := restrict_factor flip hard
    obtain ⟨bg, cg⟩ := ih G.totalDegree (by omega) (by omega) lg rfl gp
      (show m - H.totalDegree + 2 = G.totalDegree + L by omega) hg
    obtain ⟨bh, ch⟩ := ih H.totalDegree (by omega) (by omega) lh rfl hp
      (show m - G.totalDegree + 2 = H.totalDegree + L by omega) hh
    have bsub : B ⊆ S := filter_subset _ _
    have csub : C ⊆ S := filter_subset _ _
    constructor
    · have dis : Disjoint B C := by
        apply disjoint_left.mpr
        intro x hb hc
        have z := least.2.1 x (bsub hb)
        rw [eval_mul] at z
        exact mul_ne_zero (mem_filter.mp hc).2 (mem_filter.mp hb).2 z
      rw [← deg, add_mul]
      exact (Nat.add_le_add bg bh).trans ((card_union_of_disjoint dis).symm.le.trans
        (card_le_card (union_subset bsub csub)))
    · intro z hz
      rw [eval_mul, mul_eq_zero] at hz
      rcases hz with hz | hz
      · exact (cg z hz).mono bsub (by omega)
      · exact (ch z hz).mono csub (by omega)

end Green68Interpolation

open Green68Interpolation Finset MvPolynomial

theorem OMA.solution : OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2.H2 := by
  classical
  intro K _ A a ha m pos small hard
  obtain ⟨S, sub, hs, all⟩ := minimal_obstruction ha hard
  obtain ⟨F, least⟩ := has_least S
  have size := card_le_card sub
  have bound := least_degree least all pos (by omega)
  have hp : 0 < F.totalDegree :=
    degree_pos least.1 (fun h ↦ (h.map (eval a)).ne_zero (least.2.1 a hs))
  let L := m+2-F.totalDegree
  have he : F.totalDegree ≤ L := by omega
  have eq : m+2 = F.totalDegree + L := by omega
  obtain ⟨lower, cap⟩ := component_bound _ L he least rfl hp eq all
  obtain ⟨H, hir, hz, hd, hle, many⟩ := cap a (least.2.1 a hs)
  exact ⟨_, L, hp, he, eq, lower.trans size, H, hir, hz, hd, hle, _, (filter_subset _ _).trans sub,
    mem_filter.mpr ⟨hs, hz⟩, many, fun _ h ↦ (mem_filter.mp h).2⟩
