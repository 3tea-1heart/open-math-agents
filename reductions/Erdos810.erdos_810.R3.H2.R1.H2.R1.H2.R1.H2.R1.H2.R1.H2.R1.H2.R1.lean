import OMAReductions.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

-- Credit: @surjray
/-
# Erdős 810 via partial matchings of row classes

Only the pairs across different column groups need a counting identity.
Inside a group, the two incidence bounds follow from the matching and
frequency conditions. Theorem local_pairs proves H1. H2 is open.

Each column has its own disjoint row classes. A partial matching between
classes records products for a pair of columns. In the identity the
multiplicity is the number of copies of each class. Its right hand side
can be tested on the indicators of ordered pairs of positions.
-/

namespace OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset SimpleGraph

/-- Same-group ordered pairs fit into d*m copies of each position. -/
def H1 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (M n b m d : ℕ)
    (T : Finset α) (P : Fin M → Finset α) (x y : α → Fin n)
    (C : Fin n → Fin b) (J : Fin n → Fin m),
    0 < d → (∀ i j, C i = C j → J i = J j → i = j) →
    Set.InjOn (fun e => (x e, y e)) (↑T) →
    (∀ t, P t ⊆ T ∧ Set.InjOn y (↑(P t))) →
    (∀ e ∈ T, (∑ t, if e ∈ P t then 1 else 0 : ℕ) = d) →
    ∃ (A : Finset (Fin (d * m) × Fin n × Fin n))
      (f : Fin (d * m) × Fin n × Fin n → Fin (d * m) × Fin n × Fin n),
      Set.InjOn f (↑A) ∧
      ∀ Z : Fin n → Fin n → Fin n → Fin n → ℤ,
        (∑ t, ∑ e ∈ P t, ∑ w ∈ P t,
          if C (y e) = C (y w) then Z (x e) (y w) (x w) (y e) else 0) =
        ∑ a ∈ A, Z a.2.1 a.2.2 (f a).2.1 (f a).2.2

/-- The row classes can vary with the column. The two column coordinates
give a partition into groups, each with at most m positions. -/
def H2 : Prop :=
  ∃ K k : ℕ, 0 < K ∧ 0 < k ∧
    ∀ N b m : ℕ, k ≤ b → k ≤ m → 2 * (b * m) ≤ N → N ≤ 4 * (b * m) →
    let n := b * m
    ∃ (G : SimpleGraph (Fin N)) (T : Finset (Sym2 (Fin N)))
      (l r : Fin n → Fin N) (x y : Sym2 (Fin N) → Fin n),
      Function.Injective l ∧ Function.Injective r ∧ (∀ i j, l i ≠ r j) ∧
      (∀ e ∈ T, e = s(l (x e), r (y e))) ∧
      (↑T : Set (Sym2 (Fin N))) ⊆ G.edgeSet ∧ N ^ 2 ≤ K * T.card ∧
      ∃ (q : ℕ) (P : Fin (n * (q * m)) → Finset (Sym2 (Fin N)))
        (C : Fin n → Fin b) (J : Fin n → Fin m)
        (U : Fin n → Fin b → Finset (Fin n))
        (B : Fin n → Fin n → Finset (Fin b)) (g : Fin n → Fin n → Fin b → Fin b),
        0 < q ∧ (∀ i j, C i = C j → J i = J j → i = j) ∧
        (∀ t, P t ⊆ T ∧
          (∀ i j w, s(i,j) ∈ P t → s(i,w) ∈ P t → j = w) ∧
          (∀ i j u v, Erdos810.IsC4 G i j u v → s(i,j) ∈ P t → s(u,v) ∉ P t)) ∧
        (∀ e ∈ T, (∑ t, if e ∈ P t then 1 else 0 : ℕ) = q * m) ∧
        (∀ v, Set.PairwiseDisjoint Set.univ (U v)) ∧
        (∀ u v, Set.InjOn (g u v) (↑(B u v))) ∧
        ∀ Z : Fin n → Fin n → Fin n → Fin n → ℤ,
          (∑ t, ∑ e ∈ P t, ∑ w ∈ P t,
            if C (y e) = C (y w) then 0 else Z (x e) (y w) (x w) (y e)) =
          (q : ℤ) * ∑ u, ∑ v, ∑ a ∈ B u v, ∑ i ∈ U u a, ∑ j ∈ U v (g u v a), Z i v j u

theorem label {M d : ℕ} (hd : 0 < d) (s : Finset (Fin M)) (hs : s.card ≤ d) :
    ∃ L : Fin M → Fin d, Set.InjOn L (↑s) := by
  let F := Fintype.equivFin ↥s
  have h : Fintype.card ↥s ≤ d := by simpa using hs
  let L : Fin M → Fin d := fun i =>
    if hi : i ∈ s then Fin.castLE h (F ⟨i, hi⟩) else ⟨0, hd⟩
  refine ⟨L, ?_⟩
  intro i hi j hj eq
  change i ∈ s at hi
  change j ∈ s at hj
  simp only [L, dif_pos hi, dif_pos hj] at eq
  have ij : F ⟨i, hi⟩ = F ⟨j, hj⟩ := Fin.ext (congrArg (fun v : Fin d => v.val) eq)
  exact congrArg Subtype.val (F.injective ij)

theorem realize {α β : Type} [DecidableEq β] (S : Finset α)
    (u v : α → β) (hu : Set.InjOn u (↑S)) (hv : Set.InjOn v (↑S)) :
    ∃ f : β → β, Set.InjOn f (↑(S.image u)) ∧ ∀ z ∈ S, f (u z) = v z := by
  classical
  let f := fun b => if h : ∃ z ∈ S, u z = b then v h.choose else b
  have acts (z) (hz : z ∈ S) : f (u z) = v z := by
    have h : ∃ a ∈ S, u a = u z := ⟨z, hz, rfl⟩
    rw [show f (u z) = v h.choose from dif_pos h]
    exact congrArg v (hu h.choose_spec.1 hz h.choose_spec.2)
  refine ⟨f, ?_, acts⟩
  intro i hi j hj eq
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
  rw [acts a ha, acts b hb] at eq
  exact congrArg u (hv ha hb eq)

set_option maxHeartbeats 1000000 in
theorem local_pairs : H1 := by
  classical
  intro α _ _ M n b m d T P x y C J hd codes coords cols freq
  have labels (e : α) :
      ∃ L : Fin M → Fin d, Set.InjOn L (↑(univ.filter (fun t => e ∈ P t))) := by
    apply label hd
    rw [card_filter]
    by_cases h : e ∈ T
    · exact (freq e h).le
    · have empty (t) : e ∉ P t := fun he => h ((cols t).1 he)
      simp [empty]
  choose L hL using labels
  let S := univ.filter (fun a : Fin M × α × α =>
    a.2.1 ∈ P a.1 ∧ a.2.2 ∈ P a.1 ∧ C (y a.2.1) = C (y a.2.2))
  let pack := Fintype.equivFinOfCardEq (α := Fin d × Fin m)
    (n := d * m) (by simp)
  let u := fun a : Fin M × α × α => (pack (L a.2.1 a.1, J (y a.2.1)), x a.2.1, y a.2.2)
  let rev := fun a : Fin M × α × α => (a.1, a.2.2, a.2.1)
  have hu : Set.InjOn u (↑S) := by
    rintro ⟨t,e,w⟩ ht ⟨s,i,j⟩ hs eq
    simp only [S, mem_coe, mem_filter, mem_univ, true_and] at ht hs
    obtain ⟨he, hw, h1⟩ := ht
    obtain ⟨hi, hj, h2⟩ := hs
    obtain ⟨pp, pair⟩ := Prod.mk.inj eq
    obtain ⟨xx, yy⟩ := Prod.mk.inj pair
    obtain ⟨lt, jj⟩ := Prod.mk.inj (pack.injective pp)
    have ye : y e = y i := codes _ _ (h1.trans ((congrArg C yy).trans h2.symm)) jj
    have ei : e = i := coords ((cols t).1 he) ((cols s).1 hi) (Prod.ext xx ye)
    subst i
    have ts : t = s := hL e (mem_filter.mpr ⟨mem_univ _, he⟩)
      (mem_filter.mpr ⟨mem_univ _, hi⟩) lt
    subst s
    have wj : w = j := (cols t).2 hw hj yy
    subst j
    rfl
  have hv : Set.InjOn (u ∘ rev) (↑S) := by
    have step : Set.MapsTo rev (↑S) (↑S) := by
      rintro ⟨t,e,w⟩ h
      simp only [rev, S, mem_coe, mem_filter, mem_univ, true_and] at *
      exact ⟨h.2.1, h.1, h.2.2.symm⟩
    intro a ha z hz h
    exact congrArg rev (hu (step ha) (step hz) h)
  obtain ⟨f, hf, acts⟩ := realize S u (u ∘ rev) hu hv
  refine ⟨S.image u, f, hf, ?_⟩
  intro Z
  rw [sum_image hu]
  let tZ := fun a : Fin M × α × α => Z (x a.2.1) (y a.2.2) (x a.2.2) (y a.2.1)
  have per : (∑ a ∈ S, tZ a) =
      ∑ a ∈ S, Z (u a).2.1 (u a).2.2 (f (u a)).2.1 (f (u a)).2.2 := by
    refine sum_congr rfl fun a ha => ?_
    rw [acts _ ha]
    rfl
  rw [← per]
  simp only [S, sum_filter, Fintype.sum_prod_type, tZ]
  refine sum_congr rfl fun t _ => ?_
  conv_lhs =>
    rw [← show (univ.filter (fun e => e ∈ P t)) = P t by simp, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ P t
  · simp only [he, true_and, if_true, sum_filter]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : w ∈ P t <;> simp [hw]
  · simp [he]

/- A partial matching per pair of columns becomes a single partial
injection. The label includes the original column and the copy number. -/
set_option maxHeartbeats 1000000 in
theorem remote_pairs {n b m q : ℕ} (hn : n = b * m)
    (U : Fin n → Fin b → Finset (Fin n))
    (B : Fin n → Fin n → Finset (Fin b)) (g : Fin n → Fin n → Fin b → Fin b)
    (dis : ∀ v, Set.PairwiseDisjoint Set.univ (U v))
    (inj : ∀ u v, Set.InjOn (g u v) (↑(B u v))) :
    ∃ (c : ℕ) (V : Fin c → Finset (Fin n))
      (S : Finset (Fin c × Fin n)) (f : Fin c × Fin n → Fin c × Fin n),
      Set.InjOn f (↑S) ∧ (∑ a, (V a).card) ≤ q * m * b * n ∧
      ∀ Z : Fin n → Fin n → Fin n → Fin n → ℤ,
        (q : ℤ) * (∑ u, ∑ v, ∑ a ∈ B u v, ∑ i ∈ U u a, ∑ j ∈ U v (g u v a), Z i v j u) =
        ∑ a ∈ S, ∑ i ∈ V a.1, ∑ j ∈ V (f a).1, Z i a.2 j (f a).2 := by
  classical
  have bound (v) : ∑ a, (U v a).card ≤ n := by
    have h : (↑(univ : Finset (Fin b)) : Set (Fin b)).PairwiseDisjoint (U v) := by
      rw [coe_univ]
      exact dis v
    rw [← card_biUnion h]
    simpa using card_le_univ (univ.biUnion (U v))
  let enc := Fintype.equivFin (Fin q × Fin n × Fin b)
  let V := fun i => U (enc.symm i).2.1 (enc.symm i).2.2
  have mass : (∑ a, (V a).card) ≤ q * m * b * n := by
    rw [← enc.sum_comp (fun a => (V a).card)]
    simp only [V, Equiv.symm_apply_apply, Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _t : Fin q, ∑ _v : Fin n, n :=
        sum_le_sum fun _ _ => sum_le_sum fun v _ => bound v
      _ = q * m * b * n := by simp [hn]; ring
  let A := univ.filter (fun a : Fin q × Fin n × Fin n × Fin b => a.2.2.2 ∈ B a.2.1 a.2.2.1)
  let u := fun a : Fin q × Fin n × Fin n × Fin b =>
    (enc (a.1, a.2.1, a.2.2.2), a.2.2.1)
  let v := fun a : Fin q × Fin n × Fin n × Fin b =>
    (enc (a.1, a.2.2.1, g a.2.1 a.2.2.1 a.2.2.2), a.2.1)
  have hu : Set.InjOn u (↑A) := by
    rintro ⟨t,y,z,i⟩ _ ⟨s,w,r,j⟩ _ h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    have eq : (t,y,i) = (s,w,j) := enc.injective h1
    change z = r at h2
    simp only [Prod.mk.injEq] at eq
    exact Prod.ext eq.1 (Prod.ext eq.2.1 (Prod.ext h2 eq.2.2))
  have hv : Set.InjOn v (↑A) := by
    rintro ⟨t,y,z,i⟩ hi ⟨s,w,r,j⟩ hj h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    have eq : (t,z,g y z i) = (s,r,g w r j) := enc.injective h1
    change y = w at h2
    simp only [A, mem_coe, mem_filter, mem_univ, true_and] at hi hj
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,hg⟩ := eq
    subst w
    have ij : i = j := inj y z hi hj hg
    subst j
    rfl
  obtain ⟨f, hf, acts⟩ := realize A u v hu hv
  refine ⟨_, V, A.image u, f, hf, mass, ?_⟩
  intro Z
  rw [sum_image hu]
  let term := fun a : Fin q × Fin n × Fin n × Fin b =>
    ∑ i ∈ U a.2.1 a.2.2.2, ∑ j ∈ U a.2.2.1 (g a.2.1 a.2.2.1 a.2.2.2), Z i a.2.2.1 j a.2.1
  have per : (∑ a ∈ A, term a) =
      ∑ a ∈ A, ∑ i ∈ V (u a).1, ∑ j ∈ V (f (u a)).1, Z i (u a).2 j (f (u a)).2 := by
    refine sum_congr rfl fun a ha => ?_
    rw [acts _ ha]
    simp only [term, V, u, v, Equiv.symm_apply_apply]
  rw [← per]
  simp only [A, term, sum_filter, Fintype.sum_prod_type]
  simp [sum_ite_mem]

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro localBound ⟨K, k, hK, hk, boards⟩
  refine ⟨K, k, hK, hk, ?_⟩
  intro N b m hb hm lo up
  obtain ⟨G, T, l, r, x, y, hl, hr, dis, coord, sub, density, q, P, C, J, U, B, g,
    hq, codes, safe, freq, blocks, inj, counts⟩ := boards N b m hb hm lo up
  let n := b * m
  have hd : 0 < q * m := Nat.mul_pos hq (hk.trans_le hm)
  have coords : Set.InjOn (fun e => (x e, y e)) (↑T) := by
    intro e he w hw eq
    obtain ⟨hx, hy⟩ := Prod.mk.inj eq
    exact (coord e he).trans (by rw [hx, hy]; exact (coord w hw).symm)
  have cols (t) : P t ⊆ T ∧ Set.InjOn y (↑(P t)) := by
    refine ⟨(safe t).1, ?_⟩
    intro e he w hw eq
    have ce := coord e ((safe t).1 he)
    have cw := coord w ((safe t).1 hw)
    have ee : s(r (y e),l (x e)) ∈ P t := by rw [Sym2.eq_swap, ← ce]; exact he
    have ww : s(r (y w),l (x w)) ∈ P t := by rw [Sym2.eq_swap, ← cw]; exact hw
    rw [eq] at ee
    have xx := (safe t).2.1 _ _ _ ee ww
    exact ce.trans (by rw [xx, eq]; exact cw.symm)
  obtain ⟨A, f, hf, same⟩ := localBound _ _ _ _ _ _ T P x y C J hd codes coords cols freq
  obtain ⟨c, V, S, h, hh, mass, cross⟩ := remote_pairs (q := q) (m := m) rfl U B g blocks inj
  refine ⟨G, T, l, r, x, y, hl, hr, dis, coord, sub, density, q * m, c, P,
    V, A, f, S, h, hd, safe, freq, hf, hh, mass, ?_⟩
  intro Z
  rw [← same Z, ← cross Z, ← counts Z]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun t _ => sum_congr rfl fun e _ => sum_congr rfl fun w _ => ?_
  by_cases he : C (y e) = C (y w) <;> simp [he]

end OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
