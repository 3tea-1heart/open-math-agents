import OMAStatements.S_mo_462475_c2

namespace OMA.P_mo_462475_c2
open OMA.S_mo_462475_c2

abbrev L (k : ℕ) := Fin (2 * k + 1)
abbrev W (k : ℕ) := Bool ⊕ L k
abbrev G (k : ℕ) : SimpleGraph (W k) := completeBipartiteGraph Bool (L k)
abbrev D (k : ℕ) := Bool × L k × Bool

instance (k : ℕ) : DecidableRel (G k).Adj := fun a b => by
  unfold G completeBipartiteGraph; infer_instance

def mk (k : ℕ) : D k → (G k).Dart
  | (h, i, true) => ⟨(Sum.inl h, Sum.inr i), by simp⟩
  | (h, i, false) => ⟨(Sum.inr i, Sum.inl h), by simp⟩

def un (k : ℕ) : (G k).Dart → D k
  | ⟨(Sum.inl h, Sum.inr i), _⟩ => (h, i, true)
  | ⟨(Sum.inr i, Sum.inl h), _⟩ => (h, i, false)
  | ⟨(Sum.inl _, Sum.inl _), p⟩ => absurd p (by simp)
  | ⟨(Sum.inr _, Sum.inr _), p⟩ => absurd p (by simp)

def e (k : ℕ) : D k ≃ (G k).Dart where
  toFun := mk k
  invFun := un k
  left_inv := by rintro ⟨h, i, _ | _⟩ <;> rfl
  right_inv := by
    rintro ⟨⟨h | i, h' | i'⟩, p⟩
    · exact absurd p (by simp)
    · rfl
    · rfl
    · exact absurd p (by simp)

def r (k : ℕ) : Equiv.Perm (D k) where
  toFun
    | (false, i, true) => (false, i + 1, true)
    | (true, i, true) => (true, i - 1, true)
    | (h, i, false) => (!h, i, false)
  invFun
    | (false, i, true) => (false, i - 1, true)
    | (true, i, true) => (true, i + 1, true)
    | (h, i, false) => (!h, i, false)
  left_inv := by rintro ⟨_ | _, i, _ | _⟩ <;> simp
  right_inv := by rintro ⟨_ | _, i, _ | _⟩ <;> simp

def rot (k : ℕ) : Equiv.Perm (G k).Dart := (e k).permCongr (r k)

lemma rot_e (k : ℕ) (x : D k) : rot k (e k x) = e k (r k x) := by simp [rot]
lemma flip_e (k : ℕ) (h i b) : flip (G k) (e k (h, i, b)) = e k (h, i, !b) := by
  cases b <;> rfl

def g (k : ℕ) (x : D k) : D k := r k (x.1, x.2.1, !x.2.2)

lemma s_e (k : ℕ) (x : D k) : (rot k * flip (G k)) (e k x) = e k (g k x) := by
  obtain ⟨h, i, b⟩ := x
  rw [Equiv.Perm.mul_apply, flip_e, rot_e]; rfl

lemma g4 (k : ℕ) (x : D k) : g k (g k (g k (g k x))) = x := by
  obtain ⟨_ | _, i, _ | _⟩ := x <;> simp [g, r]
lemma g2 (k : ℕ) (x : D k) : g k (g k x) ≠ x := by
  obtain ⟨_ | _, i, _ | _⟩ := x <;> simp [g, r]

lemma s4 (k : ℕ) (d : (G k).Dart) : ((rot k * flip (G k)) ^ 4) d = d := by
  obtain ⟨x, rfl⟩ := (e k).surjective d
  simp only [pow_succ, pow_zero, one_mul]
  simp only [Equiv.Perm.mul_apply (_ * _ : Equiv.Perm (G k).Dart) (rot k * flip (G k))]
  simp only [s_e, g4]
lemma s2 (k : ℕ) (d : (G k).Dart) : ((rot k * flip (G k)) ^ 2) d ≠ d := by
  obtain ⟨x, rfl⟩ := (e k).surjective d
  rw [pow_two, Equiv.Perm.mul_apply, s_e, s_e]
  exact fun h => g2 k x ((e k).injective h)

lemma minper (k : ℕ) (d : (G k).Dart) :
    Function.minimalPeriod (rot k * flip (G k)) d = 4 := by
  have := Function.minimalPeriod_eq_prime_pow (p := 2) (k := 1) (x := d)
    (f := (rot k * flip (G k) : Equiv.Perm _)) ?_ ?_
  · simpa using this
  · rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]; exact s2 k d
  · rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]; exact s4 k d

lemma ctype {α : Type} [Fintype α] [DecidableEq α] (s : Equiv.Perm α)
    (h4 : ∀ d, (s ^ 4) d = d) (h2 : ∀ d, (s ^ 2) d ≠ d) :
    4 * s.cycleType.card = Fintype.card α := by
  have hs : s.support = Finset.univ := by
    ext d
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    intro h
    exact h2 d (by rw [pow_two, Equiv.Perm.mul_apply, h, h])
  have hall : ∀ c ∈ s.cycleType, c = 4 := by
    intro c hc
    have h1 : c ∣ 4 := (Equiv.Perm.dvd_of_mem_cycleType hc).trans
      (orderOf_dvd_of_pow_eq_one (Equiv.ext h4))
    have h2' := Equiv.Perm.two_le_of_mem_cycleType hc
    have h3 : c ≤ 4 := Nat.le_of_dvd (by norm_num) h1
    have h5 : c ≠ 2 := by
      rintro rfl
      rw [Equiv.Perm.cycleType_def, Multiset.mem_map] at hc
      obtain ⟨f, hf, hf2⟩ := hc
      have hf' := Equiv.Perm.mem_cycleFactorsFinset_iff.1 (Finset.mem_def.2 hf)
      obtain ⟨x, hx⟩ := hf'.1.nonempty_support
      have ho : f ^ 2 = 1 := by
        rw [← hf2, Function.comp_apply, ← hf'.1.orderOf]; exact pow_orderOf_eq_one f
      have hfx : f x ∈ f.support := Equiv.Perm.apply_mem_support.2 hx
      apply h2 x
      rw [pow_two, Equiv.Perm.mul_apply, ← hf'.2 x hx, ← hf'.2 _ hfx,
        ← Equiv.Perm.mul_apply, ← pow_two, ho]; rfl
    interval_cases c <;> simp_all
  have hsum := s.sum_cycleType
  rw [Multiset.eq_replicate_card.2 hall, Multiset.sum_replicate, hs, Finset.card_univ] at hsum
  simpa [mul_comm] using hsum

lemma conn (k : ℕ) : (G k).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl false, ?_⟩
  have h1 : ∀ i, (G k).Reachable (Sum.inl false) (Sum.inr i) := fun i =>
    SimpleGraph.Adj.reachable (by simp)
  rintro (h | i)
  · exact (h1 0).trans (SimpleGraph.Adj.reachable (by simp))
  · exact h1 i

open Fin.CommRing in
lemma cyc (k : ℕ) (d d' : (G k).Dart) (h : d.fst = d'.fst) : (rot k).SameCycle d d' := by
  have hn : ∀ (n : ℕ) (x : D k), ((rot k) ^ n) (e k x) = e k (((r k) ^ n) x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, rot_e, ih]; rfl
  have hf : ∀ (n : ℕ) (i : L k), ((r k) ^ n) (false, i, true) = (false, i + (n : L k), true) := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp [r, add_assoc]
  have ht : ∀ (n : ℕ) (i : L k), ((r k) ^ n) (true, i, true) = (true, i - (n : L k), true) := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp [r, sub_sub]
  obtain ⟨⟨a, i, b⟩, rfl⟩ := (e k).surjective d
  obtain ⟨⟨a', i', b'⟩, rfl⟩ := (e k).surjective d'
  cases b <;> cases b'
  · have : i = i' := by simpa [e, mk] using h
    subst this
    by_cases ha : a = a'
    · subst ha; exact Equiv.Perm.SameCycle.refl _ _
    · refine ⟨1, ?_⟩
      rw [zpow_one, rot_e]
      cases a <;> cases a' <;> simp_all [r]
  · simp [e, mk] at h
  · simp [e, mk] at h
  · have : a = a' := by simpa [e, mk] using h
    subst this
    cases a
    · refine ⟨((i' - i : L k).val : ℕ), ?_⟩
      rw [zpow_natCast, hn, hf]; simp
    · refine ⟨((i - i' : L k).val : ℕ), ?_⟩
      rw [zpow_natCast, hn, ht]; simp

lemma quad (k : ℕ) : IsPlaneQuadrangulation (G k) (rot k) where
  connected := conn k
  source d := by
    obtain ⟨⟨_ | _, i, _ | _⟩, rfl⟩ := (e k).surjective d <;> rw [rot_e] <;> rfl
  cyclic := cyc k
  faces := minper k
  euler := by
    have h1 := ctype (rot k * flip (G k)) (s4 k) (s2 k)
    have h2 := (G k).dart_card_eq_twice_card_edges
    have h3 : Fintype.card (G k).Dart = 2 * ((2 * k + 1) * 2) := by
      rw [← Fintype.card_congr (e k)]; simp
    have h4 : Fintype.card (W k) = 2 + (2 * k + 1) := by simp
    omega

/-- all leaves together with the hub `false`. -/
def c1 (k : ℕ) : Finset (W k) := Finset.univ.filter fun v => v ≠ Sum.inl true
/-- the first `k` leaves together with the hub `true`. -/
def c2 (k : ℕ) : Finset (W k) := Finset.univ.filter fun v =>
  v = Sum.inl true ∨ ∃ i : L k, i.val < k ∧ v = Sum.inr i

lemma star (k : ℕ) (a : Bool) (c : Finset (W k)) (ha : Sum.inl a ∈ c)
    (hc : ∀ b, Sum.inl b ∈ c → b = a) : ((G k).induce (c : Set (W k))).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨Sum.inl a, ha⟩, ?_⟩
  rintro ⟨b | i, h⟩
  · obtain rfl := hc b h
    exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (by simp)

def C (k : ℕ) : Finset (Finset (W k)) := {c1 k, c2 k}

lemma sol_iff (k : ℕ) (T : Finset (W k)) : IsSolution (C k) T ↔
    (∃ v ∈ T, v ∈ c1 k) ∧ (∃ v ∈ T, v ∈ c2 k) := by
  simp [IsSolution, C, Finset.Nonempty, and_comm]

lemma min1 (k : ℕ) (i : L k) (hi : i.val < k) : IsMinimum (C k) {Sum.inr i} := by
  refine ⟨(sol_iff k _).2 ⟨⟨_, Finset.mem_singleton_self _, by simp [c1]⟩,
    ⟨_, Finset.mem_singleton_self _, by simp [c2, hi]⟩⟩, fun S hS => ?_⟩
  obtain ⟨⟨v, hv, _⟩, _⟩ := (sol_iff k S).1 hS
  rw [Finset.card_singleton]
  exact Finset.card_pos.2 ⟨v, hv⟩

lemma min2 (k : ℕ) (i : L k) (hi : k ≤ i.val) :
    IsInclusionMinimal (C k) {Sum.inl true, Sum.inr i} := by
  refine ⟨(sol_iff k _).2 ⟨⟨Sum.inr i, by simp, by simp [c1]⟩,
    ⟨Sum.inl true, by simp, by simp [c2]⟩⟩, fun S hS hsol => hS.2 ?_⟩
  obtain ⟨⟨v, hv, hv1⟩, ⟨w, hw, hw1⟩⟩ := (sol_iff k S).1 hsol
  have h1 := hS.1 hv
  have h2 := hS.1 hw
  have hv' : v = Sum.inr i := by
    rcases Finset.mem_insert.1 h1 with h | h
    · simp [c1, h] at hv1
    · simpa using h
  have hw' : w = Sum.inl true := by
    rcases Finset.mem_insert.1 h2 with h | h
    · exact h
    · rw [Finset.mem_singleton] at h
      subst h
      simp [c2] at hw1
      omega
  subst hv' hw'
  intro x hx
  rcases Finset.mem_insert.1 hx with h | h
  · rwa [h]
  · rw [Finset.mem_singleton] at h; rwa [h]

lemma count (k : ℕ) (S : Set (Finset (W k))) (f : Fin k → Finset (W k))
    (hf : Function.Injective f) (h : ∀ i, f i ∈ S) : k ≤ S.ncard := by
  have h1 : (Set.range f).ncard = k := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hf]; simp
  exact h1.symm.le.trans
    (Set.ncard_le_ncard (by rintro _ ⟨i, rfl⟩; exact h i) (Set.toFinite _))

end OMA.P_mo_462475_c2

open OMA.P_mo_462475_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_462475_c2.main := by
  intro k
  refine ⟨W k, inferInstance, inferInstance, G k, inferInstance, rot k, C k, quad k, ?_, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact star k false _ (by simp [c1]) (by simp [c1])
    · rw [Finset.mem_singleton] at hc
      subst hc
      exact star k true _ (by simp [c2]) (by simp [c2])
  · refine count k _ (fun i => {Sum.inr ⟨i.val, by omega⟩}) ?_ (fun i => min1 k _ i.isLt)
    intro i j h
    have := Finset.singleton_injective h
    simpa [Fin.ext_iff] using this
  · refine count k _ (fun i => {Sum.inl true, Sum.inr ⟨k + i.val, by omega⟩}) ?_
      (fun i => ⟨min2 k _ (Nat.le_add_right _ _), fun hm => ?_⟩)
    · intro i j h
      beta_reduce at h
      have h1 : (Sum.inr ⟨k + i.val, by omega⟩ : W k) ∈
          ({Sum.inl true, Sum.inr ⟨k + j.val, by omega⟩} : Finset (W k)) := by
        rw [← h]; exact (by simp : (Sum.inr ⟨k + i.val, by omega⟩ : W k) ∈
          ({Sum.inl true, Sum.inr ⟨k + i.val, by omega⟩} : Finset (W k)))
      simpa [Fin.ext_iff] using h1
    · have := hm.2 _ (min1 k ⟨0, by omega⟩ (by have := i.isLt; simp; omega)).1
      rw [Finset.card_singleton, Finset.card_pair (by simp)] at this
      omega
