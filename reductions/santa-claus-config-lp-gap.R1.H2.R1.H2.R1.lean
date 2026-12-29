import OMAReductions.R_santa_claus_config_lp_gap_R1_H2_R1
import Mathlib

/-
Sparse certificates for the light-table obstruction, by iKzN.
Use a basic feasible solution twice, for incidences and prices. Neither
a denominator nor a weight bound is a search parameter. For fixed numbers
of groups and gifts the data in H2 are finite. A reverse construction is
checked separately. This file proves the sufficient direction.

The group formulation is related to Harry-Jing's notes. We use the
dyadic normalization from our previous Santa Claus work, with threshold
and all integer prices multiplied by two at the end. Strict inequalities
and deletion minimality are invariant under this rescaling. No primitive
normalization is required in the parent statement.
-/

namespace OMA.R_santa_claus_config_lp_gap_R1_H2_R1_H2_R1
open Finset Matrix

/-- Transfer a failed light table to the first failing power of two.
The output table need not be saturated or minimal. -/
def H1 : Prop :=
  ∀ (I B J : Type) [Fintype I] [Fintype B] [Fintype J] [DecidableEq J]
    (T : ℝ) (v : J → ℝ) (w : I → B → ℝ) (C : I → B → Finset J),
    (0 < T ∧ (∀ j, 0 ≤ v j ∧ v j < T/2) ∧ (∀ i b, 0 ≤ w i b) ∧
      (∀ i, ∑ b, w i b = 1) ∧ (∀ j, ∑ i, ∑ b with j ∈ C i b, w i b ≤ 1) ∧
      (∀ i b, 0 < w i b → T ≤ ∑ j ∈ C i b, v j) ∧ (∀ i b, w i b = 0 → C i b = ∅)) →
    (¬ ∃ (f : I → B) (A : I → Finset J), (∀ i, A i ⊆ C i (f i)) ∧
      (∀ i k, i ≠ k → Disjoint (A i) (A k)) ∧ ∀ i, T/2 ≤ ∑ j ∈ A i, v j) →
    ∃ k : ℕ,
    (∀ (P Q : Type) [Fintype P] [Fintype Q] [DecidableEq Q]
      (N : ℕ) (u : Q → ℕ) (D : P → Fin (2^(k+1)) → Finset Q),
      0 < N → (∀ j, 1 ≤ u j ∧ u j ≤ N) →
      (∀ i b, 2*N+1 ≤ ∑ j ∈ D i b, u j) →
      (∀ j, ∑ i, #{b | j ∈ D i b} ≤ 2^(k+1)) →
      ∃ (f : P → Fin (2^(k+1))) (A : P → Finset Q), (∀ i, A i ⊆ D i (f i)) ∧
        (∀ i l, i ≠ l → Disjoint (A i) (A l)) ∧ ∀ i, N+1 ≤ ∑ j ∈ A i, u j) ∧
    ∃ (m n h : ℕ) (u : Fin n → ℕ) (D : Fin m → Fin (2^(k+2)) → Finset (Fin n)),
      0 < m ∧ 0 < h ∧ (∀ j, 1 ≤ u j ∧ u j ≤ h) ∧
      (∀ i b, 2*h+1 ≤ ∑ j ∈ D i b, u j) ∧
      (∀ j, (∑ i, #{b | j ∈ D i b}) ≤ 2^(k+2)) ∧
      (∀ f : Fin n → Fin m, ∃ i, ∀ b, (∑ j ∈ (D i b).filter (fun j => f j = i), u j) ≤ h)

/-- Only finite choices for fixed m,n. Columns are labeled bundles.
The incidence equations determine their frequencies by the Gram matrix.
The price equations have coefficients in {-2,-1,0,1}. -/
def H2 : Prop :=
  ∃ (m n t : ℕ), 0 < m ∧ 0 < t ∧ t ≤ m+n ∧
    ∃ (g : Fin t → Fin m) (B : Fin t → Finset (Fin n)) (D : Fin n → Fin n → Fin 4),
    let A : Matrix (Fin m ⊕ Fin n) (Fin t) ℝ := fun i r =>
      Sum.elim (fun l => if g r = l then 1 else 0) (fun j => if j ∈ B r then 1 else 0) i
    let x := (Aᵀ * A)⁻¹.mulVec (Aᵀ.mulVec (fun _ => 1))
    let P : Matrix (Fin n) (Fin n) ℝ := fun i j => (D i j).val - (2 : ℝ)
    let v := P⁻¹.mulVec (fun _ => 1)
    (∀ r, 0 < x r) ∧ A.mulVec x = (fun _ => 1) ∧ (∀ j, 0 < v j) ∧
    (∀ j r, 2 * v j < ∑ a ∈ B r, v a) ∧
    (∀ f : Fin n → Fin m, ∃ i, ∀ r, g r = i → ∀ s,
      2 * (∑ j ∈ (B r).filter (fun j => f j = i), v j) < ∑ a ∈ B s, v a)

lemma from_sparse (transfer : H1) (search : H2) :
    ∃ k : ℕ,
    (∀ (P Q : Type) [Fintype P] [Fintype Q] [DecidableEq Q]
      (N : ℕ) (u : Q → ℕ) (D : P → Fin (2^(k+1)) → Finset Q),
      0 < N → (∀ j, 1 ≤ u j ∧ u j ≤ N) →
      (∀ i b, 2*N+1 ≤ ∑ j ∈ D i b, u j) →
      (∀ j, ∑ i, #{b | j ∈ D i b} ≤ 2^(k+1)) →
      ∃ (f : P → Fin (2^(k+1))) (A : P → Finset Q), (∀ i, A i ⊆ D i (f i)) ∧
        (∀ i l, i ≠ l → Disjoint (A i) (A l)) ∧ ∀ i, N+1 ≤ ∑ j ∈ A i, u j) ∧
    ∃ (m n h : ℕ) (u : Fin n → ℕ) (D : Fin m → Fin (2^(k+2)) → Finset (Fin n)),
      0 < m ∧ 0 < h ∧ (∀ j, 1 ≤ u j ∧ u j ≤ h) ∧
      (∀ i b, 2*h+1 ≤ ∑ j ∈ D i b, u j) ∧
      (∀ j, (∑ i, #{b | j ∈ D i b}) ≤ 2^(k+2)) ∧
      (∀ f : Fin n → Fin m, ∃ i, ∀ b, (∑ j ∈ (D i b).filter (fun j => f j = i), u j) ≤ h) := by
  classical
  obtain ⟨m,n,t,hm,ht,_,g,B,D,h⟩ := search
  let A : Matrix (Fin m ⊕ Fin n) (Fin t) ℝ := fun i r =>
    Sum.elim (fun l => if g r = l then 1 else 0) (fun j => if j ∈ B r then 1 else 0) i
  let x := (Aᵀ * A)⁻¹.mulVec (Aᵀ.mulVec (fun _ => 1))
  let P : Matrix (Fin n) (Fin n) ℝ := fun i j => (D i j).val - (2 : ℝ)
  let v := P⁻¹.mulVec (fun _ => 1)
  obtain ⟨px,eq,pv,light,bad⟩ := h
  change A.mulVec x = (fun _ => 1) at eq
  change ∀ r, 0 < x r at px
  change ∀ j, 0 < v j at pv
  let w := fun i r => if g r = i then x r else 0
  let C := fun i r => if g r = i then B r else ∅
  have row (i : Fin m) : ∑ r, w i r = 1 := by
    simpa [A,mulVec,dotProduct,w,ite_mul] using congrFun eq (.inl i)
  have present (i : Fin m) : ∃ r, g r = i := by
    by_contra! no
    simpa [w,no] using row i
  obtain ⟨a,_,mn⟩ := exists_min_image univ (fun s => ∑ j ∈ B s, v j)
    ⟨⟨0,ht⟩,mem_univ _⟩
  let T := ∑ j ∈ B a, v j
  have pT : 0 < T := by
    obtain ⟨i,hi⟩ := bad (fun _ => ⟨0,hm⟩)
    obtain ⟨r,hr⟩ := present i
    exact lt_of_le_of_lt (mul_nonneg (by norm_num) (sum_nonneg (fun j _ => (pv j).le)))
      (hi r hr a)
  apply transfer (Fin m) (Fin t) (Fin n) T v w C
  · refine ⟨pT,fun j => ⟨(pv j).le,?_⟩,?_,row,?_,?_,?_⟩
    · exact (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr ((mul_comm _ _).trans_lt (light j a))
    · intro i r
      unfold w
      split
      · exact (px _).le
      · exact le_rfl
    · intro j
      apply le_of_eq
      rw [show (∑ i, ∑ r ∈ univ.filter (fun r => j ∈ C i r), w i r) =
          ∑ i, ∑ r, if j ∈ C i r then w i r else 0 by simp only [sum_filter]]
      rw [sum_comm, ← show ∑ r, (if j ∈ B r then x r else 0) = 1 by
        simpa [A,mulVec,dotProduct,ite_mul] using congrFun eq (.inr j)]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_eq_single (g r)]
      · simp [C,w]
      · intro i _ ne
        simp [C,w,Ne.symm ne]
      · simp
    · intro i r pos
      by_cases e : g r = i
      · unfold C; rw [if_pos e]; exact mn r (mem_univ r)
      · simp [w,e] at pos
    · intro i r hz
      by_cases e : g r = i
      · exact ((px r).ne' (by simpa [w,e] using hz)).elim
      · simp [C,e]
  · rintro ⟨f,S,sub,dj,good⟩
    have assign (j : Fin n) : ∃ i, ∀ l, j ∈ S l → i = l := by
      by_cases e : ∃ i, j ∈ S i
      · obtain ⟨i,hi⟩ := e
        exact ⟨i,fun l hl => Classical.byContradiction fun ne => disjoint_left.mp (dj i l ne) hi hl⟩
      · exact ⟨⟨0,hm⟩,fun l hl => (e ⟨l,hl⟩).elim⟩
    choose color hc using assign
    obtain ⟨i,low⟩ := bad color
    have e : g (f i) = i := by
      by_contra ne
      have empty : S i = ∅ := by simpa [C,ne] using sub i
      have h := good i
      rw [empty,sum_empty] at h
      linarith
    have ss : S i ⊆ (B (f i)).filter (fun j => color j = i) := by
      intro j hj
      exact mem_filter.mpr ⟨by simpa [C,e] using sub i hj,hc j i hj⟩
    have hi := (good i).trans (sum_le_sum_of_subset_of_nonneg ss (fun j _ _ => (pv j).le))
    have lo : 2 * (∑ j ∈ (B (f i)).filter (fun j => color j = i), v j) < T := low (f i) e a
    linarith

theorem minimize {m n d h : ℕ} (u : Fin n → ℕ) (C : Fin m → Fin d → Finset (Fin n))
    (hi : ∀ i b, 2*h+1 ≤ ∑ j ∈ C i b, u j)
    (cp : ∀ j, (∑ i, #{b | j ∈ C i b}) ≤ d) (bad : (∀ f : Fin n → Fin m, ∃ i, ∀ b, (∑ j ∈ (C i b).filter (fun j => f j = i), u j) ≤ h)) :
    ∃ D : Fin m → Fin d → Finset (Fin n),
    (∀ i b, 2*h+1 ≤ ∑ j ∈ D i b, u j) ∧
    (∀ i b, ∀ z ∈ D i b, (∑ j ∈ (D i b).erase z, u j) ≤ 2*h) ∧
    (∀ j, (∑ i, #{b | j ∈ D i b}) ≤ d) ∧ (∀ f : Fin n → Fin m, ∃ i, ∀ b, (∑ j ∈ (D i b).filter (fun j => f j = i), u j) ≤ h) := by
  have pick (i : Fin m) (b : Fin d) :
      ∃ s ⊆ C i b, (2*h+1 ≤ ∑ j ∈ s, u j) ∧
        ∀ z ∈ s, (∑ j ∈ s.erase z, u j) ≤ 2*h := by
    obtain ⟨s,hs,opt⟩ := exists_min_image
      ((C i b).powerset.filter fun X => 2*h+1 ≤ ∑ j ∈ X, u j) card
      ⟨C i b,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hi i b⟩⟩
    obtain ⟨sub,ok⟩ := mem_filter.mp hs
    have ss := mem_powerset.mp sub
    refine ⟨s,ss,ok,fun z hz => ?_⟩
    by_contra! h'
    exact (card_erase_lt_of_mem hz).not_ge (opt (s.erase z)
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans ss),h'⟩))
  choose D sub good using pick
  refine ⟨D,fun i b => (good i b).1,fun i b => (good i b).2,?_,?_⟩
  · intro j
    refine le_trans (sum_le_sum fun i _ => card_le_card ?_) (cp j)
    intro b hb
    exact mem_filter.mpr ⟨mem_univ _,sub i b (mem_filter.mp hb).2⟩
  intro f
  obtain ⟨i,low⟩ := bad f
  refine ⟨i,fun b => le_trans ?_ (low b)⟩
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (sub i b)) (by intros; omega)

theorem noAllocation {m n d h : ℕ} {u : Fin n → ℕ} {C : Fin m → Fin d → Finset (Fin n)}
    (hm : 0 < m) (bad : (∀ f : Fin n → Fin m, ∃ i, ∀ b, (∑ j ∈ (C i b).filter (fun j => f j = i), u j) ≤ h)) (b : Fin m → Fin d) (A : Fin m → Finset (Fin n))
    (sub : ∀ i, A i ⊆ C i (b i)) (dj : ∀ i k, i ≠ k → Disjoint (A i) (A k))
    (ok : ∀ i, h+1 ≤ ∑ j ∈ A i, u j) : False := by
  classical
  have assign (j : Fin n) : ∃ i, ∀ k, j ∈ A k → i = k := by
    by_cases h : ∃ i, j ∈ A i
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun k hk => Classical.byContradiction fun ne =>
        disjoint_left.mp (dj i k ne) hi hk⟩
    exact ⟨⟨0,hm⟩,fun k hk => (h ⟨k,hk⟩).elim⟩
  choose f hf using assign
  obtain ⟨i,low⟩ := bad f
  have ss : A i ⊆ (C i (b i)).filter (fun j => f j = i) :=
    fun j hj => mem_filter.mpr ⟨sub i hj,hf j i hj⟩
  exact (Nat.not_succ_le_self h) ((ok i).trans
    ((sum_le_sum_of_subset_of_nonneg ss (by intros;omega)).trans (low (b i))))

set_option maxHeartbeats 900000 in
/-- Fill all slack simultaneously. Use d copies of the old table.
For each missing occurrence of gift j make one new group, whose b-th
row consists of copy b of j and two private gifts of weight h.
Its rows are minimal since 1 ≤ u j ≤ h. -/
theorem regularize {m n d h : ℕ} (u : Fin n → ℕ) (C : Fin m → Fin d → Finset (Fin n))
    (hm : 0 < m) (hd : 0 < d) (hp : 0 < h) (small : ∀ j, 1 ≤ u j ∧ u j ≤ h)
    (hi : ∀ i b, 2*h+1 ≤ ∑ j ∈ C i b, u j)
    (cut : ∀ i b, ∀ z ∈ C i b, (∑ j ∈ (C i b).erase z, u j) ≤ 2*h)
    (cp : ∀ j, (∑ i, #{b | j ∈ C i b}) ≤ d) (bad : (∀ f : Fin n → Fin m, ∃ i, ∀ b, (∑ j ∈ (C i b).filter (fun j => f j = i), u j) ≤ h)) :
    ∃ (M N : ℕ) (v : Fin N → ℕ) (U : Fin M → Fin d → Finset (Fin N)),
    0 < M ∧ (∀ j, 1 ≤ v j ∧ v j ≤ h) ∧ (∀ i b, 2*h+1 ≤ ∑ j ∈ U i b, v j) ∧
    (∀ i b, ∀ z ∈ U i b, (∑ j ∈ (U i b).erase z, v j) ≤ 2*h) ∧
    (∀ j, (∑ i, #{b | j ∈ U i b}) = d) ∧ (∀ f : Fin N → Fin M, ∃ i, ∀ b, (∑ j ∈ (U i b).filter (fun j => f j = i), v j) ≤ h) := by
  classical
  let L (j : Fin n) := ∑ i, #{b | j ∈ C i b}
  let E := Σ j : Fin n, Fin (d-L j)
  let I := (Fin d × Fin m) ⊕ E
  let J := (Fin d × Fin n) ⊕ (E × Fin 2)
  let M := Fintype.card I
  let N := Fintype.card J
  let p := Fintype.equivFin I
  let q := Fintype.equivFin J
  let a (b : Fin d) (j : Fin n) := q (.inl (b,j))
  let z (x : E) (t : Fin 2) := q (.inr (x,t))
  have ai (b) : Function.Injective (a b) :=
    fun _ _ h => (Prod.mk.inj (Sum.inl.inj (q.injective h))).2
  have ae (b c j l) : a b j = a c l ↔ b = c ∧ j = l :=
    ⟨fun h => Prod.mk.inj (Sum.inl.inj (q.injective h)), by rintro ⟨rfl,rfl⟩; rfl⟩
  have ze (x y t s) : z x t = z y s ↔ x = y ∧ t = s :=
    ⟨fun h => Prod.mk.inj (Sum.inr.inj (q.injective h)), by rintro ⟨rfl,rfl⟩; rfl⟩
  have az (b j x t) : a b j ≠ z x t := by intro h; cases q.injective h
  let v (k : Fin N) := Sum.elim (fun t => u t.2) (fun _ => h) (q.symm k)
  have va (b j) : v (a b j) = u j := by simp [v,a]
  have vz (x t) : v (z x t) = h := by simp [v,z]
  let P (x : E) := ({z x 0, z x 1} : Finset (Fin N))
  have no (b j x) : a b j ∉ P x := by simp [P,az]
  have zp (x t y) : z x t ∈ P y ↔ x = y := by fin_cases t <;> simp [P,ze]
  have pv (x : E) : (∑ j ∈ P x, v j) = h+h := by simp [P,ze,vz]
  let D : I → Fin d → Finset (Fin N) := Sum.elim
    (fun s b => (C s.2 b).image (a s.1)) (fun x b => insert (a b x.1) (P x))
  let U (i : Fin M) := D (p.symm i)
  have rew (i : I) : U (p i) = D i := by simp [U]
  let c : Fin d := ⟨0,hd⟩
  let i₀ : Fin m := ⟨0,hm⟩
  refine ⟨M,N,v,U,Fintype.card_pos_iff.mpr ⟨Sum.inl (c,i₀)⟩,?_,?_,?_,?_,?_⟩
  · intro j
    obtain ⟨s,rfl⟩ := q.surjective j
    cases s with
    | inl s => rw [show v _ = u s.2 from va s.1 s.2]; exact small _
    | inr s => rw [show v _ = h from vz s.1 s.2]; exact ⟨hp,le_rfl⟩
  · intro i b
    obtain ⟨s,rfl⟩ := p.surjective i
    rw [rew]
    cases s with
    | inl s =>
      change 2*h+1 ≤ ∑ j ∈ (C s.2 b).image (a s.1), v j
      rw [sum_image (ai _).injOn]
      simpa only [va] using hi s.2 b
    | inr x =>
      change 2*h+1 ≤ ∑ j ∈ insert (a b x.1) (P x), v j
      rw [sum_insert (no _ _ _),va,pv]
      have := small x.1
      omega
  · intro i b
    obtain ⟨s,rfl⟩ := p.surjective i
    rw [rew]
    cases s with
    | inl s =>
      change ∀ y ∈ (C s.2 b).image (a s.1), _
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      change (∑ k ∈ ((C s.2 b).image (a s.1)).erase (a s.1 j), v k) ≤ 2*h
      have h₁ := add_sum_erase _ v (mem_image_of_mem (a s.1) hj)
      rw [sum_image (ai _).injOn] at h₁
      simp only [va] at h₁
      have h₂ := add_sum_erase _ u hj
      have h₃ := cut s.2 b j hj
      exact (Nat.add_left_cancel (h₁.trans h₂.symm) : _ = _).le.trans h₃
    | inr x =>
      intro y hy
      change y ∈ insert (a b x.1) (P x) at hy
      change (∑ k ∈ (insert (a b x.1) (P x)).erase y, v k) ≤ 2*h
      have total := add_sum_erase (insert (a b x.1) (P x)) v hy
      rw [sum_insert (no _ _ _),va,pv] at total
      have low : u x.1 ≤ v y := by
        rcases mem_insert.mp hy with rfl | hz
        · exact (va _ _).ge
        rcases mem_insert.mp hz with rfl | hz
        · rw [vz]; exact (small _).2
        obtain rfl := mem_singleton.mp hz
        rw [vz]; exact (small _).2
      omega
  · intro j
    rw [← Equiv.sum_comp p,Fintype.sum_sum_type]
    simp_rw [rew]
    obtain ⟨s,rfl⟩ := q.surjective j
    cases s with
    | inl s =>
      obtain ⟨w,j⟩ := s
      change (∑ s : Fin d × Fin m, #{b | a w j ∈ (C s.2 b).image (a s.1)}) +
        (∑ x : E, #{b | a w j ∈ insert (a b x.1) (P x)}) = d
      have old : (∑ s : Fin d × Fin m, #{b | a w j ∈ (C s.2 b).image (a s.1)}) = L j := by
        rw [Fintype.sum_prod_type,sum_eq_single w]
        · simp only [mem_image,ae,true_and,exists_eq_right,L]
        · intro l _ ne; simp [mem_image,ae,ne]
        · simp
      have extra (x : E) :
          #{b | a w j ∈ insert (a b x.1) (P x)} = if j = x.1 then 1 else 0 := by
        by_cases h : j = x.1
        · simp only [mem_insert,no,or_false,ae,h, and_true, if_true]
          rw [Finset.card_filter]
          simp
        · simp [mem_insert,no,ae,h]
      rw [old]
      simp_rw [extra]
      unfold E
      rw [Fintype.sum_sigma,sum_eq_single j]
      · simpa using Nat.add_sub_of_le (show L j ≤ d from cp j)
      · intro l _ ne; simp [Ne.symm ne]
      · simp
    | inr s =>
      obtain ⟨x,t⟩ := s
      change (∑ s : Fin d × Fin m, #{b | z x t ∈ (C s.2 b).image (a s.1)}) +
        (∑ y : E, #{b | z x t ∈ insert (a b y.1) (P y)}) = d
      simp [mem_image,az,Ne.symm (az _ _ x t),zp]
      rw [sum_eq_single x]
      · simp
      · intro l _ ne; simp [Ne.symm ne]
      · simp
  intro f
  let g (i : Fin m) := p (Sum.inl (c,i))
  let r : I → Fin m := Sum.elim Prod.snd (fun _ => i₀)
  let F (j : Fin n) := r (p.symm (f (a c j)))
  obtain ⟨i,low⟩ := bad F
  refine ⟨g i,fun b => ?_⟩
  unfold g
  rw [rew]
  change (∑ k ∈ ((C i b).image (a c)).filter (fun k => f k = p (.inl (c,i))), v k) ≤ h
  rw [filter_image,sum_image (ai c).injOn]
  simp only [va]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (by intros;omega)) (low b)
  intro j hj
  obtain ⟨mem,e⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨mem,?_⟩
  simp [F,e,r]


theorem main : H1 → H2 → OMA.R_santa_claus_config_lp_gap_R1_H2_R1.H2 := by
  intro transfer search
  obtain ⟨k,half,m,n,h,u,C,hm,hp,sm,hi,load,lose⟩ := from_sparse transfer search
  obtain ⟨D,large,mn,cp,block⟩ := minimize u C hi load lose
  obtain ⟨M,N,v,U,pos,light,good,cut,full,blocked⟩ :=
    regularize u D hm (by positivity) hp sm large mn cp block
  -- Double the units. This also handles a table whose threshold was one.
  refine ⟨M,N,k,2*h,fun j => 2*v j,U,pos,by omega,?_,?_,?_,full,?_,?_,?_⟩
  · intro j
    change 1 ≤ 2*v j ∧ 2*v j ≤ 2*h
    have := light j
    omega
  · intro i b
    rw [← mul_sum]
    have := good i b
    omega
  · intro i b z hz
    rw [← mul_sum]
    have := cut i b z hz
    omega
  · intro f
    obtain ⟨i,low⟩ := blocked f
    refine ⟨i,fun b => ?_⟩
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (low b)
  · intro r
    by_contra! hcp
    obtain ⟨b,A,sub,dj,ok⟩ :=
      half (Fin M) (Fin N) h v (fun i t => U i (r i t)) hp light (fun i t => good _ _) hcp
    exact noAllocation pos blocked (fun i => r i (b i)) A sub dj ok
  · intro _ e
    omega

end OMA.R_santa_claus_config_lp_gap_R1_H2_R1_H2_R1
