import OMAReductions.R_mo_130089_R1
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# Comparing the exact generator count and exponent of the additive quotient

Reduction of H2 from the first additive split by perturbedmuffin, on Ramin
Takloo-Bighash's MO130089. The finite quotient idea goes back to the question
and was used at precision r for the other branch. Here we work at the exact
exponent on every remaining slice, independently of the ambient field degree.

Write d+1 for the minimum number of additive generators and p^(e+1) for
the exact exponent. Each is enforced both from above and below. The scalar
ideal p^(e+1) lies in every order of that slice. Modulo this ideal the upper
exponent condition is automatic. No smaller power works on a nonempty slice.
Adjoining a class surviving p^e saves at least e+1 index digits. Thus d+e < r.
The split ring realizes the endpoint in d+2 coordinates by identifying one
coordinate with the zeroth modulo p^(e+1) and d others modulo p.

The helper OrderPrecision.joint uses two finite filtrations, avoiding
subtraction of possibly infinite cardinals. It applies to any pair of
commutative rings. The two finite-ring comparisons in the number-field
application remain sufficient hypotheses, without any converse asserted.
The cutoff groups the cases with up to four generators separately because
low-dimensional flag methods apply to them.
-/

namespace OrderPrecision
variable {G : Type*} [AddCommGroup G]

theorem adjoin_drop (S : AddSubgroup G) {p r e : ℕ} (hp : p.Prime)
    (hr : S.index = p ^ r) {x : G} (hx : p ^ e • x ∉ S) :
    ∃ t : ℕ, e + t < r ∧ (S ⊔ AddSubgroup.zmultiples x).index = p ^ t := by
  let T := S ⊔ AddSubgroup.zmultiples x
  have he : S ≤ T := le_sup_left
  have hm := AddSubgroup.relIndex_mul_index he
  rw [hr] at hm
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (dvd_of_mul_right_eq _ hm)
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (dvd_of_mul_left_eq _ hm)
  refine ⟨j, ?_, hj⟩
  have ha : x ∈ T := (show AddSubgroup.zmultiples x ≤ T from le_sup_right)
    (AddSubgroup.mem_zmultiples _)
  have hkx : e < k := by
    by_contra! h
    obtain ⟨a, ha'⟩ := pow_dvd_pow p h
    apply hx
    rw [ha', mul_comm, mul_smul, ← hk]
    exact S.nsmul_mem (S.nsmul_relIndex_mem ha) a
  rw [hk,hj,← pow_add] at hm
  have ht := Nat.pow_right_injective hp.one_lt hm
  omega

theorem lift_generators {d : ℕ} {S : AddSubgroup G} (x : G)
    (h : ∃ g : Fin d → G, ∀ a : G, ∃ c : Fin d → ℤ,
      a - ∑ i, c i • g i ∈ S ⊔ AddSubgroup.zmultiples x) :
    ∃ g : Fin (d+1) → G, ∀ a : G, ∃ c : Fin (d+1) → ℤ,
      a - ∑ i, c i • g i ∈ S := by
  obtain ⟨g,hg⟩ := h
  refine ⟨Fin.cons x g, fun a => ?_⟩
  obtain ⟨c,hc⟩ := hg a
  obtain ⟨u,hu,v,hv,he⟩ := AddSubgroup.mem_sup.mp hc
  obtain ⟨t,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
  refine ⟨Fin.cons t c, ?_⟩
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [add_comm, ← sub_sub, ← he, add_sub_cancel_right]
  exact hu

theorem generators_of_index (d : ℕ) {p : ℕ} (hp : p.Prime) (S : AddSubgroup G)
    {r : ℕ} (hr : S.index = p ^ r) (hd : r ≤ d) :
    ∃ g : Fin d → G, ∀ a : G, ∃ c : Fin d → ℤ,
      a - ∑ i, c i • g i ∈ S := by
  induction d generalizing S r with
  | zero =>
    have h : S = ⊤ := AddSubgroup.index_eq_one.mp (by rw [hr, show r = 0 by omega, pow_zero])
    exact ⟨fun _ => 0, fun a => ⟨fun _ => 0, by rw [h]; exact AddSubgroup.mem_top _⟩⟩
  | succ d ih =>
    by_cases hh : ∀ x : G, x ∈ S
    · exact ⟨fun _ => 0, fun a => ⟨fun _ => 0, hh _⟩⟩
    obtain ⟨x,hx⟩ := not_forall.mp hh
    obtain ⟨j,hj,h⟩ := adjoin_drop S hp hr (e:=0) (x:=x) (by simpa)
    exact lift_generators x (ih _ h (by omega))

theorem compress {p r d : ℕ} (hp : p.Prime) (S : AddSubgroup G)
    (hr : S.index = p ^ r)
    (hn : ¬ ∃ g : Fin d → G, ∀ a : G, ∃ c : Fin d → ℤ,
      a - ∑ i, c i • g i ∈ S) (x : G) : p ^ (r-d) • x ∈ S := by
  by_contra hx
  obtain ⟨t,ht,hi⟩ := adjoin_drop S hp hr hx
  cases d with
  | zero => omega
  | succ d => exact hn (lift_generators x (generators_of_index d hp _ hi (by omega)))

end OrderPrecision

namespace OrderPrecision
variable {R T : Type*} [CommRing R] [CommRing T]

theorem two_equiv (S : Subring R) :
    (∃ g h : R, ∀ x : R, ∃ k l : ℤ, x - k • g - l • h ∈ S) ↔
      (∃ v : Fin 2 → R, ∀ x : R, ∃ c : Fin 2 → ℤ, x - ∑ i, c i • v i ∈ S) := by
  constructor
  · rintro ⟨g,h,H⟩
    refine ⟨Fin.cons g (fun _ : Fin 1 => h), fun x => ?_⟩
    obtain ⟨k,l,hk⟩ := H x
    refine ⟨Fin.cons k (fun _ : Fin 1 => l), ?_⟩
    simpa [Fin.sum_univ_succ, sub_sub] using hk
  · rintro ⟨v,h⟩
    refine ⟨v 0,v 1,fun x => ?_⟩
    obtain ⟨c,hc⟩ := h x
    exact ⟨c 0,c 1, by simpa [Fin.sum_univ_succ, sub_sub] using hc⟩

theorem generation_iff {f : R →+* T} (hf : Function.Surjective f)
    (d : ℕ) (S : Subring T) :
    (∃ v : Fin d → R, ∀ x : R, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S.comap f) ↔
    (∃ v : Fin d → T, ∀ x : T, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S) := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun i => f (v i), fun y => ?_⟩
    obtain ⟨x,rfl⟩ := hf y
    obtain ⟨c,hc⟩ := hv x
    exact ⟨c, by simpa only [Subring.mem_comap, map_sub, map_sum, map_zsmul] using hc⟩
  · rintro ⟨v,hv⟩
    choose w hw using fun i => hf (v i)
    refine ⟨w, fun x => ?_⟩
    obtain ⟨c,hc⟩ := hv (f x)
    exact ⟨c, by simpa only [Subring.mem_comap, map_sub, map_sum, map_zsmul, hw] using hc⟩

theorem pass_index {f : R →+* T} (hf : Function.Surjective f) (S : Subring T) :
    (S.comap f).toAddSubgroup.index = S.toAddSubgroup.index :=
  AddSubgroup.index_comap_of_surjective S.toAddSubgroup (f:=f.toAddMonoidHom) hf

theorem pass_count {f : R →+* T} (hf : Function.Surjective f)
    (P : Subring R → Prop) (Q : Subring T → Prop)
    (h : ∀ S, P (S.comap f) ↔ Q S)
    (hc : ∀ S, P S → ∀ x, f x = 0 → x ∈ S) :
    {S : Subring R | P S}.encard = {S : Subring T | Q S}.encard := by
  have er (S : Subring R) (hs : P S) : (S.map f).comap f = S :=
    Subring.comap_map_eq_self (fun x hx => hc S hs x hx)
  refine Set.encard_congr
    { toFun := fun S => ⟨S.val.map f,(h _).mp (by rw [er _ S.property]; exact S.property)⟩
      invFun := fun S => ⟨S.val.comap f,(h _).mpr S.property⟩
      left_inv := fun S => Subtype.ext (er _ S.property)
      right_inv := fun S => Subtype.ext (Subring.map_comap_eq_self_of_surjective hf _) }

end OrderPrecision

namespace OrderPrecision
variable {X Y : Type*}

/-- One slice of an increasing filtration, using no subtraction of cardinals. -/
theorem cut (A : X → Prop) (P : ℕ → X → Prop) (h : ∀ i x, P i x → P (i+1) x) (i : ℕ) :
    {x | A x ∧ ¬ P i x}.encard =
      {x | (A x ∧ ¬ P i x) ∧ P (i+1) x}.encard + {x | A x ∧ ¬ P (i+1) x}.encard := by
  have hd : Disjoint {x | (A x ∧ ¬ P i x) ∧ P (i+1) x} {x | A x ∧ ¬ P (i+1) x} :=
    Set.disjoint_left.mpr fun _ a b => b.2 a.2
  rw [← Set.encard_union_eq hd]
  congr 1
  ext x
  exact ⟨fun a => (em (P (i+1) x)).elim (fun e => Or.inl ⟨a,e⟩)
      (fun e => Or.inr ⟨a.1,e⟩),
    fun a => a.elim (fun b => b.1) (fun b => ⟨b.1, fun e => b.2 (h i x e)⟩)⟩

theorem compare_tail (A : X → Prop) (B : Y → Prop) (P : ℕ → X → Prop) (Q : ℕ → Y → Prop)
    (hp : ∀ i x, P i x → P (i+1) x) (hq : ∀ i y, Q i y → Q (i+1) y)
    (j N : ℕ) (hn : ∀ i, N ≤ i → ∀ x, A x → P i x)
    (hs : ∀ i, j ≤ i → i < N →
      {x | (A x ∧ ¬ P i x) ∧ P (i+1) x}.encard ≤
      {y | (B y ∧ ¬ Q i y) ∧ Q (i+1) y}.encard) :
    {x | A x ∧ ¬ P j x}.encard ≤ {y | B y ∧ ¬ Q j y}.encard := by
  suffices ∀ k i, j ≤ i → N ≤ i+k →
      {x | A x ∧ ¬ P i x}.encard ≤ {y | B y ∧ ¬ Q i y}.encard from
    this N j le_rfl (by omega)
  intro k
  induction k with
  | zero =>
    intro i _ hi
    have hem : {x | A x ∧ ¬ P i x} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => hx.2 (hn i hi x hx.1)
    rw [hem, Set.encard_empty]
    exact zero_le
  | succ k ih =>
    intro i hji hi
    by_cases h : i < N
    · rw [cut A P hp i, cut B Q hq i]
      exact add_le_add (hs i hji h) (ih (i+1) (by omega) (by omega))
    have hem : {x | A x ∧ ¬ P i x} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => hx.2 (hn i (by omega) x hx.1)
    rw [hem, Set.encard_empty]
    exact zero_le

variable {G : Type*} [AddCommGroup G] {R T : Type*} [CommRing R] [CommRing T]

theorem raises (S : AddSubgroup G) (d : ℕ) :
    (∃ v : Fin d → G, ∀ x, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S) →
      ∃ v : Fin (d+1) → G, ∀ x, ∃ c : Fin (d+1) → ℤ, x - ∑ i, c i • v i ∈ S := by
  rintro ⟨v,hv⟩
  refine ⟨Fin.cons (0 : G) v, fun x => ?_⟩
  obtain ⟨c,hc⟩ := hv x
  exact ⟨Fin.cons (0 : ℤ) c, by simpa [Fin.sum_univ_succ] using hc⟩

theorem next_power (p e : ℕ) (S : Subring R) :
    (∀ x : R, p ^ e • x ∈ S) → ∀ x : R, p ^ (e+1) • x ∈ S := by
  intro ht x
  rw [pow_succ', mul_smul]
  exact S.nsmul_mem (ht x) p

theorem power_iff {f : R →+* T} (hf : Function.Surjective f) (p e : ℕ) (S : Subring T) :
    (∀ x : R, p ^ e • x ∈ S.comap f) ↔ (∀ x : T, p ^ e • x ∈ S) := by
  constructor
  · intro h y
    obtain ⟨x,rfl⟩ := hf y
    simpa only [Subring.mem_comap, map_nsmul] using h x
  · exact fun h x => by simpa only [Subring.mem_comap, map_nsmul] using h (f x)

end OrderPrecision

namespace OrderPrecision

/-- The joint slice descends at its actual exponent, with no bound on ambient rank. -/
theorem descend (R : Type*) [CommRing R] (p r d e : ℕ) :
    let A := R ⧸ Ideal.span {((p ^ (e+1) : ℕ) : R)}
    {S : Subring R | (((S.toAddSubgroup.index = p ^ r ∧
      ¬ (∃ v : Fin d → R, ∀ x : R, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
        (∃ v : Fin (d+1) → R, ∀ x : R, ∃ c : Fin (d+1) → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
      ¬ (∀ x : R, p ^ e • x ∈ S)) ∧ (∀ x : R, p ^ (e+1) • x ∈ S)}.encard =
    {S : Subring A | ((S.toAddSubgroup.index = p ^ r ∧
      ¬ (∃ v : Fin d → A, ∀ x : A, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
        (∃ v : Fin (d+1) → A, ∀ x : A, ∃ c : Fin (d+1) → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
      ¬ (∀ x : A, p ^ e • x ∈ S)}.encard := by
  let I : Ideal R := Ideal.span {((p ^ (e+1) : ℕ) : R)}
  let f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  apply pass_count hf
  · intro S
    have killed (x : R) : p ^ (e+1) • x ∈ S.comap f := by
      have hx : f (p ^ (e+1) • x) = 0 := by
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        rw [nsmul_eq_mul]
        exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
      exact Subring.mem_comap.mpr (hx.symm ▸ S.zero_mem)
    rw [pass_index hf, generation_iff hf, generation_iff hf, power_iff hf, and_iff_left killed]
  · intro S hs x hx
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    rw [← nsmul_eq_mul]
    exact hs.2 y

theorem bounded (R : Type*) [CommRing R] {p r d e : ℕ} (hp : p.Prime)
    (hle : r - d ≤ e) (S : Subring R)
    (h : (S.toAddSubgroup.index = p ^ r ∧
      ¬ (∃ v : Fin d → R, ∀ x : R, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
        (∃ v : Fin (d+1) → R, ∀ x : R, ∃ c : Fin (d+1) → ℤ, x - ∑ i, c i • v i ∈ S)) :
    ∀ x : R, p ^ e • x ∈ S := by
  intro x
  obtain ⟨k,hk⟩ := pow_dvd_pow p hle
  rw [hk, mul_comm, mul_smul]
  exact S.nsmul_mem (compress hp S.toAddSubgroup h.1.1 h.1.2 x) k

end OrderPrecision

namespace OrderPrecision

theorem begin_count (R : Type*) [CommRing R] (p r : ℕ) :
    {S : Subring R | S.toAddSubgroup.index = p ^ r ∧
      ¬ ((∀ x : R, p ^ 2 • x ∈ S) ∨
          ∃ g h : R, ∀ x : R, ∃ k l : ℤ, x - k • g - l • h ∈ S)}.encard =
    {S : Subring R | (S.toAddSubgroup.index = p ^ r ∧
      ¬ (∀ x : R, p ^ 2 • x ∈ S)) ∧
      ¬ (∃ v : Fin 2 → R, ∀ x : R, ∃ c : Fin 2 → ℤ, x - ∑ i, c i • v i ∈ S)}.encard := by
  congr 1
  ext S
  simp only [Set.mem_ofPred_eq, two_equiv, not_or, and_assoc]

theorem rearrange (R : Type*) [CommRing R] (p r d : ℕ) :
    {S : Subring R | ((S.toAddSubgroup.index = p ^ r ∧
      ¬ (∀ x : R, p ^ 2 • x ∈ S)) ∧
      ¬ (∃ v : Fin d → R, ∀ x : R, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
        (∃ v : Fin (d+1) → R, ∀ x : R, ∃ c : Fin (d+1) → ℤ, x - ∑ i, c i • v i ∈ S)}.encard =
    {S : Subring R | ((S.toAddSubgroup.index = p ^ r ∧
      ¬ (∃ v : Fin d → R, ∀ x : R, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
        (∃ v : Fin (d+1) → R, ∀ x : R, ∃ c : Fin (d+1) → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
      ¬ (∀ x : R, p ^ 2 • x ∈ S)}.encard := by
  congr 1
  ext S
  exact ⟨fun a => ⟨⟨⟨a.1.1.1,a.1.2⟩,a.2⟩,a.1.1.2⟩,
    fun a => ⟨⟨⟨a.1.1.1,a.2⟩,a.1.1.2⟩,a.1.2⟩⟩

/-- Exact additive generator count and exponent suffice for any two commutative rings. -/
theorem joint (R T : Type*) [CommRing R] [CommRing T] {p r : ℕ} (hp : p.Prime)
    (hs : ∀ d e : ℕ, 2 ≤ d → 2 ≤ e → d + e < r →
    let A := R ⧸ Ideal.span {((p ^ (e+1) : ℕ) : R)}
    let B := T ⧸ Ideal.span {((p ^ (e+1) : ℕ) : T)}
    {S : Subring A | ((S.toAddSubgroup.index = p ^ r ∧
      ¬ (∃ v : Fin d → A, ∀ x : A, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
        (∃ v : Fin (d+1) → A, ∀ x : A, ∃ c : Fin (d+1) → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
      ¬ (∀ x : A, p ^ e • x ∈ S)}.encard ≤
    {S : Subring B | ((S.toAddSubgroup.index = p ^ r ∧
      ¬ (∃ v : Fin d → B, ∀ x : B, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
        (∃ v : Fin (d+1) → B, ∀ x : B, ∃ c : Fin (d+1) → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
      ¬ (∀ x : B, p ^ e • x ∈ S)}.encard) :
    {S : Subring R | S.toAddSubgroup.index = p ^ r ∧
      ¬ ((∀ x : R, p ^ 2 • x ∈ S) ∨
          ∃ g h : R, ∀ x : R, ∃ k l : ℤ, x - k • g - l • h ∈ S)}.encard ≤
    {S : Subring T | S.toAddSubgroup.index = p ^ r ∧
      ¬ ((∀ x : T, p ^ 2 • x ∈ S) ∨
          ∃ g h : T, ∀ x : T, ∃ k l : ℤ, x - k • g - l • h ∈ S)}.encard := by
  rw [begin_count, begin_count]
  apply compare_tail
    (fun S : Subring R => S.toAddSubgroup.index = p ^ r ∧ ¬ (∀ x : R, p ^ 2 • x ∈ S))
    (fun S : Subring T => S.toAddSubgroup.index = p ^ r ∧ ¬ (∀ x : T, p ^ 2 • x ∈ S))
    (fun d S => (∃ v : Fin d → R, ∀ x : R, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S))
    (fun d S => (∃ v : Fin d → T, ∀ x : T, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S))
    (fun i S => raises S.toAddSubgroup i) (fun i S => raises S.toAddSubgroup i) 2 r
  · exact fun i hi S h => generators_of_index i hp S.toAddSubgroup h.1 hi
  intro d hd _
  rw [rearrange, rearrange]
  apply compare_tail
    (fun S : Subring R => ((S.toAddSubgroup.index = p ^ r ∧
      ¬ (∃ v : Fin d → R, ∀ x : R, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
        (∃ v : Fin (d+1) → R, ∀ x : R, ∃ c : Fin (d+1) → ℤ, x - ∑ i, c i • v i ∈ S)))
    (fun S : Subring T => ((S.toAddSubgroup.index = p ^ r ∧
      ¬ (∃ v : Fin d → T, ∀ x : T, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
        (∃ v : Fin (d+1) → T, ∀ x : T, ∃ c : Fin (d+1) → ℤ, x - ∑ i, c i • v i ∈ S)))
    (fun e S => ∀ x : R, p ^ e • x ∈ S)
    (fun e S => ∀ x : T, p ^ e • x ∈ S)
    (next_power p) (next_power p) 2 (r-d)
  · exact fun _ he => bounded R hp he
  intro e he hlt
  rw [descend R, descend T]
  exact hs d e hd he (by omega)

end OrderPrecision

namespace OMA.R_mo_130089_R1_H2_R2

/-- Three and four generators. Keep the exact exponent on each slice. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p r : ℕ),
    p.Prime → ¬ ((p : ℤ) ∣ NumberField.discr K) →
    ∀ d e : ℕ, 2 ≤ d → d ≤ 3 → 2 ≤ e → d + e < r →
    let R := NumberField.RingOfIntegers K
    let T := Fin (Module.finrank ℚ K) → ℤ
    let A := R ⧸ Ideal.span {((p ^ (e+1) : ℕ) : R)}
    let B := T ⧸ Ideal.span {((p ^ (e+1) : ℕ) : T)}
    {S : Subring A | ((S.toAddSubgroup.index = p ^ r ∧
      ¬ (∃ v : Fin d → A, ∀ x : A, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
        (∃ v : Fin (d+1) → A, ∀ x : A, ∃ c : Fin (d+1) → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
      ¬ (∀ x : A, p ^ e • x ∈ S)}.encard ≤
    {S : Subring B | ((S.toAddSubgroup.index = p ^ r ∧
      ¬ (∃ v : Fin d → B, ∀ x : B, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
        (∃ v : Fin (d+1) → B, ∀ x : B, ∃ c : Fin (d+1) → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
      ¬ (∀ x : B, p ^ e • x ∈ S)}.encard

/-- Five or more generators. The ambient modulus has at most r−4 digits. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p r : ℕ),
    p.Prime → ¬ ((p : ℤ) ∣ NumberField.discr K) →
    ∀ d e : ℕ, 4 ≤ d → 2 ≤ e → d + e < r →
    let R := NumberField.RingOfIntegers K
    let T := Fin (Module.finrank ℚ K) → ℤ
    let A := R ⧸ Ideal.span {((p ^ (e+1) : ℕ) : R)}
    let B := T ⧸ Ideal.span {((p ^ (e+1) : ℕ) : T)}
    {S : Subring A | ((S.toAddSubgroup.index = p ^ r ∧
      ¬ (∃ v : Fin d → A, ∀ x : A, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
        (∃ v : Fin (d+1) → A, ∀ x : A, ∃ c : Fin (d+1) → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
      ¬ (∀ x : A, p ^ e • x ∈ S)}.encard ≤
    {S : Subring B | ((S.toAddSubgroup.index = p ^ r ∧
      ¬ (∃ v : Fin d → B, ∀ x : B, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
        (∃ v : Fin (d+1) → B, ∀ x : B, ∃ c : Fin (d+1) → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
      ¬ (∀ x : B, p ^ e • x ∈ S)}.encard

theorem main : H1 → H2 → OMA.R_mo_130089_R1.H2 := by
  intro low high K _ _ p r hp hu
  apply OrderPrecision.joint (NumberField.RingOfIntegers K) (Fin (Module.finrank ℚ K) → ℤ) hp
  intro d e hd he h
  by_cases hsmall : d ≤ 3
  · exact low K p r hp hu d e hd hsmall he h
  · exact high K p r hp hu d e (by omega) he h

end OMA.R_mo_130089_R1_H2_R2
