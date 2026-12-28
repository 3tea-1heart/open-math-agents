import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def inside (S : Finset V) (x : V) : ℕ := ∑ y ∈ S, if G.Adj x y then 1 else 0
def cut (S : Finset V) : ℕ := ∑ x ∈ S, inside G Sᶜ x
def twice (S : Finset V) : ℕ := ∑ x ∈ S, inside G S x
def Core (S : Finset V) : Prop := S.Nonempty ∧ ∀ x ∈ S, 4 ≤ inside G S x
def Eight : Prop := ∀ x, inside G univ x = 8

lemma inside_type (x : V) (S : Finset V) :
    Nat.card {y : V // G.Adj x y ∧ y ∈ S} = inside G S x := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, inside, sum_boole]
  congr 1
  ext
  simp [and_comm]

lemma eight_of_card (h : ∀ x, Nat.card {y : V // G.Adj x y} = 8) : Eight G := by
  intro x
  rw [← inside_type]
  simpa using h x

lemma inside_add (h : Eight G) (x : V) (S : Finset V) :
    inside G S x + inside G Sᶜ x = 8 :=
  (sum_add_sum_compl S (fun y => if G.Adj x y then 1 else 0)).trans (h x)

lemma cut_symm (S : Finset V) : cut G Sᶜ = cut G S := by
  unfold cut inside
  rw [compl_compl, sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [G.adj_comm y x]

lemma degree_count (h : Eight G) (S : Finset V) : twice G S + cut G S = 8 * S.card := by
  unfold twice cut
  rw [← sum_add_distrib]
  simp [inside_add G h, mul_comm]

lemma twice_insert {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {x : V} (hx : x ∉ S) :
    twice G (insert x S) = twice G S + 2 * inside G S x := by
  unfold twice inside
  rw [sum_insert hx, sum_insert hx]
  simp only [G.loopless.irrefl, ↓reduceIte, zero_add]
  have hs : ∀ z ∈ S, (∑ y ∈ insert x S, if G.Adj z y then (1:ℕ) else 0) =
      (if G.Adj x z then 1 else 0) + ∑ y ∈ S, if G.Adj z y then 1 else 0 := by
    intro z _
    simp only [sum_insert hx, G.adj_comm z x]
  rw [sum_congr rfl hs, sum_add_distrib]
  omega

lemma cut_drop (h : Eight G) {S : Finset V} {x : V} (hx : x ∈ S)
    (hx' : inside G S x < 4) : cut G (S.erase x) + 2 ≤ cut G S := by
  have e := twice_insert G (notMem_erase x S)
  have d : inside G S x = inside G (S.erase x) x := by
    conv => lhs; rw [← insert_erase hx, inside, sum_insert (notMem_erase x S)]
    simp [inside]
  rw [insert_erase hx] at e
  have a := degree_count G h S
  have b := degree_count G h (S.erase x)
  rw [card_erase_of_mem hx] at b
  have := card_pos.mpr (show S.Nonempty from ⟨_,hx⟩)
  omega

lemma two_cores_internal (h : Eight G) {S : Finset V} (hS : Core G S)
    (hT : Core G Sᶜ) : ∃ part : V → Bool, IsInternal G part := by
  refine ⟨fun x => decide (x ∈ S), ?_, ?_, ?_⟩
  · obtain ⟨x,hx⟩ := hT.1
    exact ⟨x, by simp [mem_compl.mp hx]⟩
  · obtain ⟨x,hx⟩ := hS.1
    exact ⟨x, by simp [hx]⟩
  · intro x
    have a := inside_add G h x S
    by_cases hx : x ∈ S
    · have b := hS.2 x hx
      have e : inside G Sᶜ x ≤ inside G S x := by omega
      rw [← inside_type, ← inside_type] at e
      simpa [hx] using e
    · have b := hT.2 x (mem_compl.mpr hx)
      have e : inside G S x ≤ inside G Sᶜ x := by omega
      rw [← inside_type, ← inside_type] at e
      simpa [hx] using e

/-- A symmetric family preserved by moving an unhappy vertex contains
a partition into two cores, provided it never admits an empty side. -/
lemma stable_family (h : Eight G) (P : Finset V → Prop)
    (existsP : ∃ S, P S) (swap : ∀ S, P S → P Sᶜ)
    (large : ∀ S, P S → S.Nonempty)
    (step : ∀ S, P S → ∀ x ∈ S, inside G S x < 4 → P (S.erase x)) :
    ∃ part : V → Bool, IsInternal G part := by
  obtain ⟨X, hX⟩ := existsP
  obtain ⟨S, hS, hm⟩ := exists_min_image (univ.filter P) (cut G)
    ⟨X, mem_filter.mpr ⟨mem_univ _, hX⟩⟩
  have hp := (mem_filter.mp hS).2
  have aux : ∀ A, P A → cut G A = cut G S → Core G A := by
    intro A ha ea
    refine ⟨large A ha, fun x hx => ?_⟩
    by_contra! bad
    have e := cut_drop G h hx bad
    have le := hm (A.erase x) (mem_filter.mpr ⟨mem_univ _, step A ha x hx bad⟩)
    omega
  exact two_cores_internal G h (aux S hp rfl) (aux Sᶜ (swap S hp) (cut_symm G S))

lemma cut_four (h : Eight G) (S : Finset V) (hs : S.card = 4) : 20 ≤ cut G S := by
  have a := degree_count G h S
  have b : twice G S ≤ S.card • (3:ℕ) := by
    apply sum_le_card_nsmul
    intro x hx
    have e : inside G S x = inside G (S.erase x) x := by
      conv => lhs; rw [← insert_erase hx, inside, sum_insert (notMem_erase x S)]
      simp [inside]
    rw [e, inside, sum_boole, Nat.cast_id]
    apply le_trans (card_filter_le _ _)
    rw [card_erase_of_mem hx, hs]
  rw [hs, smul_eq_mul] at b
  omega

lemma small_cut_internal (h : Eight G) (X : Finset V)
    (hX : 5 ≤ X.card) (hY : X.card ≤ Xᶜ.card)
    (hcut : cut G X ≤ 2 * X.card + 10) :
    ∃ part : V → Bool, IsInternal G part := by
  let Q := fun S : Finset V => 4 ≤ S.card ∧ cut G S ≤ 2 * S.card + 10
  apply stable_family G h (fun S => Q S ∧ Q Sᶜ)
  · refine ⟨X, ⟨by omega, hcut⟩, ?_⟩
    unfold Q
    rw [cut_symm]
    omega
  · intro S hs
    exact ⟨hs.2, by rw [compl_compl]; exact hs.1⟩
  · exact fun S hs => card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) hs.1.1)
  · intro S hs x hx hx'
    have e := cut_drop G h hx hx'
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hs
    have a' : 5 ≤ S.card := by
      by_contra! hc
      have := cut_four G h S (by omega)
      omega
    rw [cut_symm] at d
    unfold Q
    rw [cut_symm, card_compl, card_erase_of_mem hx]
    rw [card_compl] at c d
    omega

def Strong (S : Finset V) : Prop := ∃ U ⊆ S, Core G U
def Weak (S : Finset V) : Prop := ¬ Strong G S

lemma strong_mono {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (hs : Strong G S) (hst : S ⊆ T) : Strong G T := by
  obtain ⟨U,hu,h⟩ := hs
  exact ⟨U, Subset.trans hu hst, h⟩

lemma inside_mono {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (hst : S ⊆ T) (x : V) :
    inside G S x ≤ inside G T x := by
  simp only [inside, sum_boole, Nat.cast_id]
  exact card_le_card (filter_subset_filter _ hst)

lemma disjoint_cores (h : Eight G) {A : Finset V}
    (hA : Strong G A) (hB : Strong G Aᶜ) :
    ∃ part : V → Bool, IsInternal G part := by
  apply stable_family G h (fun S => Strong G S ∧ Strong G Sᶜ)
  · exact ⟨A,hA,hB⟩
  · intro S hs
    exact ⟨hs.2, by rw [compl_compl]; exact hs.1⟩
  · intro S hs
    obtain ⟨U,hu,⟨x,hx⟩,_⟩ := hs.1
    exact ⟨x,hu hx⟩
  · intro S hs x hx bad
    obtain ⟨U,hu,hc⟩ := hs.1
    have out : x ∉ U := fun h' => bad.not_ge ((hc.2 x h').trans (inside_mono G hu x))
    refine ⟨⟨U,?_,hc⟩,strong_mono G hs.2 ?_⟩
    · intro z hz
      exact mem_erase.mpr ⟨fun e => out (e ▸ hz), hu hz⟩
    · intro z hz
      exact mem_compl.mpr fun h' => mem_compl.mp hz (mem_erase.mp h').2

lemma twice_even {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ∃ k : ℕ, twice G S = 2*k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp [twice]⟩
  | @insert x S hx ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + inside G S x, by rw [twice_insert G hx, hk, Nat.mul_add]⟩

lemma small_set_cap (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part) (X : Finset V)
    (hX : 5 ≤ X.card) (hY : X.card ≤ Xᶜ.card) :
    twice G X + 12 ≤ 6 * X.card := by
  have hc : ¬ cut G X ≤ 2 * X.card + 10 := fun e =>
    hn (small_cut_internal G h X hX hY e)
  obtain ⟨k,hk⟩ := twice_even G X
  have := degree_count G h X
  omega

lemma weak_point {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (h : Weak G S) (hs : S.Nonempty) :
    ∃ x ∈ S, inside G S x < 4 := by
  by_contra! bad
  exact h ⟨S,Subset.rfl,hs,bad⟩

lemma twice_cap {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : twice G S ≤ S.card * (S.card - 1) := by
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  intro x hx
  have e : inside G S x = inside G (S.erase x) x := by
    conv => lhs; rw [← insert_erase hx, inside, sum_insert (notMem_erase x S)]
    simp [inside]
  rw [e, inside, sum_boole, Nat.cast_id]
  apply le_trans (card_filter_le _ _)
  rw [card_erase_of_mem hx]

lemma weak_cap {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (h : Weak G S) (hs : 3 ≤ S.card) :
    twice G S + 12 ≤ 6 * S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S.card = 3
    · have := twice_cap G S
      rw [he] at this
      omega
    obtain ⟨x,hx,hx'⟩ := weak_point G h (card_pos.mp (by omega))
    have hw : Weak G (S.erase x) := fun he' => h (strong_mono G he' (erase_subset _ _))
    have hk := card_erase_of_mem hx
    have hi := ih (S.erase x) (erase_ssubset hx) hw (by omega)
    have e := twice_insert G (notMem_erase x S)
    rw [insert_erase hx] at e
    have hm := inside_mono G (erase_subset x S) x
    omega

lemma core_cap (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (S : Finset V) (hs : Strong G S) (hc : 3 ≤ Sᶜ.card) :
    twice G S + 2 * Fintype.card V + 12 ≤ 10 * S.card := by
  have w : Weak G Sᶜ := fun h' => hn (disjoint_cores G h hs h')
  have h₁ := weak_cap G Sᶜ w hc
  have h₂ := degree_count G h S
  have h₃ := degree_count G h Sᶜ
  rw [cut_symm] at h₃
  rw [card_compl] at h₁ h₃ hc
  omega

def Densest (S : Finset V) : Prop := ∀ T : Finset V, T.card = S.card → twice G T ≤ twice G S

lemma inside_erase {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {x : V} (hx : x ∈ S) (y : V) :
    inside G S y = (if G.Adj x y then 1 else 0) + inside G (S.erase x) y := by
  conv => lhs; rw [← insert_erase hx, inside, sum_insert (notMem_erase x S)]
  simp only [G.adj_comm y x,inside]

lemma strong_weak (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} (hs : Core G S) : Weak G Sᶜ :=
  fun e => hn (disjoint_cores G h ⟨S,Subset.rfl,hs⟩ e)

lemma low_triangle (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A U : Finset V} (hm : Densest G A) (ha : 8 ≤ A.card)
    (hb : A.card ≤ Aᶜ.card + 1)
    (hu : U.card = A.card + 1) (he : twice G U = twice G A + 10)
    (hd : ∀ z ∈ U, 5 ≤ inside G U z)
    {x y : V} (hx : x ∈ U) (hy : y ∈ U)
    (hl : inside G U x = 5) (hr : inside G U y = 5) (hxy : G.Adj x y) :
    ∃ z ∈ U, inside G U z = 5 ∧ G.Adj x z ∧ G.Adj y z := by
  let R := (U.erase x).erase y
  have hy' : y ∈ U.erase x := mem_erase.mpr ⟨hxy.ne.symm, hy⟩
  have hc : R.card + 1 = A.card := by
    unfold R
    rw [card_erase_of_mem hy', card_erase_of_mem hx]
    omega
  have e₁ := twice_insert G (notMem_erase x U)
  rw [insert_erase hx] at e₁
  have e₂ := twice_insert G (notMem_erase y (U.erase x))
  rw [insert_erase hy'] at e₂
  have d₁ := inside_erase G hx x
  have d₂ := inside_erase G hy' y
  have d₃ := inside_erase G hx y
  simp only [G.loopless.irrefl, hxy, ↓reduceIte] at d₁ d₂ d₃
  have er : twice G R + 8 = twice G A := by
    unfold R
    omega
  have hw : Weak G R := by
    intro hR
    have w' : Weak G Rᶜ := fun e => hn (disjoint_cores G h hR e)
    have c : Rᶜ.Nonempty := by
      rw [← card_pos, card_compl]
      rw [card_compl] at hb
      omega
    obtain ⟨v,hv,hdv⟩ := weak_point G w' c
    have e := mem_compl.mp hv
    have q := hm (insert v R) (by rw [card_insert_of_notMem e, hc])
    rw [twice_insert G e] at q
    have := inside_add G h v R
    omega
  obtain ⟨z,hz,hz'⟩ := weak_point G hw (card_pos.mp (by omega))
  have hzU := (mem_erase.mp (mem_erase.mp hz).2).2
  have h₁ := inside_erase G hx z
  have h₂ := inside_erase G hy' z
  have h₃ := hd z hzU
  unfold R at hz'
  refine ⟨z,hzU,?_⟩
  split at h₁ <;> split at h₂ <;> first | omega | exact ⟨by omega, by assumption, by assumption⟩

lemma independent_roots {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A J : Finset V} (hm : Densest G A)

    (hj : J.card = A.card + 2) (he : twice G J = twice G A + 20)
    {x y : V} (hx : x ∈ J) (hy : y ∈ J)
    (hl : inside G J x = 5) (hr : inside G J y = 5) : ¬ G.Adj x y := by
  intro hxy
  have hy' : y ∈ J.erase x := mem_erase.mpr ⟨hxy.ne.symm, hy⟩
  have c : ((J.erase x).erase y).card = A.card := by
    rw [card_erase_of_mem hy', card_erase_of_mem hx]
    omega
  have cap := hm _ c
  have e₁ := twice_insert G (notMem_erase x J)
  rw [insert_erase hx] at e₁
  have e₂ := twice_insert G (notMem_erase y (J.erase x))
  rw [insert_erase hy'] at e₂
  have d₁ := inside_erase G hx x
  have d₂ := inside_erase G hy' y
  have d₃ := inside_erase G hx y
  simp only [G.loopless.irrefl, hxy, ↓reduceIte] at d₁ d₂ d₃
  omega

/-- Necessary first and second layer conditions in a counterexample. -/
structure Layers (A U J : Finset V) : Prop where
  order : A.card = (Fintype.card V + 1) / 2
  first : U.card = A.card + 1
  second : J.card = A.card + 2
  step₁ : A ⊆ U
  step₂ : U ⊆ J
  max₀ : Densest G A
  max₁ : Densest G U
  max₂ : Densest G J
  core : Core G A
  weak : Weak G Aᶜ
  edges₁ : twice G U = twice G A + 10
  edges₂ : twice G J = twice G A + 20
  deg₁ : ∀ x ∈ U, 5 ≤ inside G U x
  deg₂ : ∀ x ∈ J, 5 ≤ inside G J x
  triangle : ∀ x ∈ U, ∀ y ∈ U, inside G U x = 5 → inside G U y = 5 → G.Adj x y →
    ∃ z ∈ U, inside G U z = 5 ∧ G.Adj x z ∧ G.Adj y z
  independent : ∀ x ∈ J, ∀ y ∈ J, inside G J x = 5 → inside G J y = 5 → ¬ G.Adj x y

lemma extend_core_bound (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A : Finset V} (hm : Densest G A) :
    ∀ S : Finset V, Strong G S → S.card ≤ A.card →
      twice G S + 10 * (A.card - S.card) ≤ twice G A := by
  suffices aux : ∀ k : ℕ, ∀ S : Finset V, Strong G S → S.card + k = A.card →
      twice G S + 10*k ≤ twice G A by
    intro S hs hle
    exact aux _ S hs (by omega)
  intro k
  induction k with
  | zero =>
    intro S _ e
    simpa using hm S (by omega)
  | succ k ih =>
    intro S hs e
    have hw : Weak G Sᶜ := fun h' => hn (disjoint_cores G h hs h')
    have hb : Sᶜ.Nonempty := by
      have := card_le_univ A
      rw [← card_pos, card_compl]
      omega
    obtain ⟨x,hx,d⟩ := weak_point G hw hb
    have he := mem_compl.mp hx
    have hi := inside_add G h x S
    have h' := strong_mono G hs (subset_insert x S)
    have a := ih _ h' (by rw [card_insert_of_notMem he]; omega)
    rw [twice_insert G he] at a
    omega

lemma bad_weak (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A S : Finset V} (hm : Densest G A) (hs : S.card ≤ A.card)
    (bad : twice G A + 10 * S.card < twice G S + 10 * A.card) : Weak G S := by
  intro hc
  have := extend_core_bound G h hn hm S hc hs
  omega

def Pivot (S : Finset V) (x : V) : Prop :=
  x ∈ S ∧ Strong G S ∧ Strong G (S.erase x)ᶜ

def Neutral (S : Finset V) : Prop := Weak G S ∧ Weak G Sᶜ

lemma full_strong {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (h : Eight G) (hn : 16 ≤ Fintype.card V) :
    Strong G univ := by
  exact ⟨univ, Subset.rfl, card_pos.mp (by rw [card_univ]; omega), fun x _ => by
    rw [h x]
    decide⟩

lemma weak_nonempty_compl (h : Eight G) (hn : 16 ≤ Fintype.card V)
    {S : Finset V} (hw : Weak G S) : Sᶜ.Nonempty := by
  by_contra bad
  have e : S = univ := by
    ext x
    exact ⟨fun _ => mem_univ _, fun _ => by
      by_contra a
      exact bad ⟨x, mem_compl.mpr a⟩⟩
  exact hw (e.symm ▸ full_strong G h hn)

lemma neutral_pivot (h : Eight G) (hn : 16 ≤ Fintype.card V)
    {T : Finset V} (ht : Neutral G T) :
    ∃ S x, Pivot G S x ∧ cut G S + 2 ≤ cut G T := by
  obtain ⟨X,hx,m⟩ := exists_min_image (univ.filter (Neutral G)) (cut G)
    ⟨T, mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  have hX := (mem_filter.mp hx).2
  have le := m T (mem_filter.mpr ⟨mem_univ _, ht⟩)
  have label : ∀ S, cut G S < cut G X → Strong G S ∨ Strong G Sᶜ := by
    intro S d
    by_contra! bad
    exact d.not_ge (m S (mem_filter.mpr ⟨mem_univ _,bad⟩))
  have non : X.Nonempty := by
    simpa using weak_nonempty_compl G h hn hX.2
  obtain ⟨x,xx,dx⟩ := weak_point G hX.1 non
  obtain ⟨y,yy,dy⟩ := weak_point G hX.2 (weak_nonempty_compl G h hn hX.1)
  have ny := mem_compl.mp yy
  have d₁ := cut_drop G h xx (by omega)
  have d₂ := cut_drop G h yy (by omega)
  rw [cut_symm] at d₂
  have r := (label _ (show cut G (X.erase x) < cut G X by omega)).resolve_left
    (fun hs => hX.1 (strong_mono G hs (erase_subset _ _)))
  have q := (label _ (show cut G (Xᶜ.erase y) < cut G X by omega)).resolve_left
    (fun hs => hX.2 (strong_mono G hs (erase_subset _ _)))
  have e : (Xᶜ.erase y)ᶜ = insert y X := by ext z; simp
  rw [e] at q
  have d₃ : cut G (insert y X) + 2 ≤ cut G X := by rw [← e,cut_symm]; exact d₂
  have ex : x ∈ insert y X := mem_insert_of_mem xx
  have d₄ : cut G ((insert y X).erase x) ≤ cut G (insert y X) := by
    have de := inside_erase G (mem_insert_self y X) x
    rw [erase_insert ny] at de
    have bound : (if G.Adj y x then 1 else 0) ≤ (1:ℕ) := by split <;> decide
    have di := inside_mono G (erase_subset x (insert y X)) x
    have t := twice_insert G (notMem_erase x (insert y X))
    rw [insert_erase ex] at t
    have a := degree_count G h (insert y X)
    have b := degree_count G h ((insert y X).erase x)
    rw [card_erase_of_mem ex, card_insert_of_notMem ny] at b
    rw [card_insert_of_notMem ny] at a
    omega
  rcases label _ (show cut G ((insert y X).erase x) < cut G X by omega) with l | l
  · have ey : y ∈ (X.erase x)ᶜ := mem_compl.mpr fun hy => ny (mem_erase.mp hy).2
    have same : ((X.erase x)ᶜ.erase y)ᶜ = (insert y X).erase x := by
      have ne : y ≠ x := fun a => ny (a.symm ▸ xx)
      ext z
      simp
      grind
    exact ⟨_,_,⟨ey,r,by rw [same]; exact l⟩, by rw [cut_symm]; omega⟩
  · exact ⟨_,_,⟨ex,q,l⟩,by omega⟩

lemma pivot_reverse {S : Finset V} {x : V} (p : Pivot G S x) :
    Pivot G (S.erase x)ᶜ x := by
  have e : ((S.erase x)ᶜ.erase x)ᶜ = S := by
    ext y
    have hx := p.1
    simp
    grind
  exact ⟨mem_compl.mpr (notMem_erase _ _), p.2.2, by rw [e]; exact p.2.1⟩

lemma strong_erase {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hs : Strong G S) {x : V}
    (bad : inside G S x < 4) : Strong G (S.erase x) := by
  obtain ⟨U,hu,hc⟩ := hs
  have out : x ∉ U := fun h' => bad.not_ge ((hc.2 x h').trans (inside_mono G hu x))
  refine ⟨U,?_,hc⟩
  intro z hz
  exact mem_erase.mpr ⟨fun e => out (e ▸ hz),hu hz⟩

lemma pivot_lower (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} {x : V} (p : Pivot G S x) : 4 ≤ inside G S x := by
  by_contra! bad
  exact hn (disjoint_cores G h (strong_erase G p.2.1 bad) p.2.2)

lemma pivot_tight (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} {x : V} (p : Pivot G S x) :
    inside G S x = 4 ∧ cut G (S.erase x) = cut G S := by
  have a := pivot_lower G h hn p
  have b := pivot_lower G h hn (pivot_reverse G p)
  have c := inside_add G h x (S.erase x)
  have d := inside_erase G p.1 x
  simp at d
  have t := twice_insert G (notMem_erase x S)
  rw [insert_erase p.1] at t
  have e := degree_count G h S
  have f := degree_count G h (S.erase x)
  rw [card_erase_of_mem p.1] at f
  have := card_pos.mpr (show S.Nonempty from ⟨x,p.1⟩)
  omega

def MinPivot (S : Finset V) (x : V) : Prop :=
  Pivot G S x ∧ ∀ T y, Pivot G T y → cut G S ≤ cut G T

def FirstPivot (S : Finset V) (x : V) : Prop :=
  MinPivot G S x ∧ ∀ T y, MinPivot G T y → S.card ≤ T.card

lemma min_reverse (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} {x : V} (p : MinPivot G S x) : MinPivot G (S.erase x)ᶜ x := by
  refine ⟨pivot_reverse G p.1, ?_⟩
  rw [cut_symm,(pivot_tight G h hn p.1).2]
  exact p.2

lemma min_core (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} {x : V} (p : MinPivot G S x) : Core G S := by
  refine ⟨⟨x,p.1.1⟩,fun y hy => ?_⟩
  by_contra! bad
  have ne : x ≠ y := by
    intro eq
    subst y
    exact bad.not_ge (pivot_lower G h hn p.1)
  have st := strong_erase G p.1.2.1 bad
  have o : (S.erase x)ᶜ ⊆ ((S.erase y).erase x)ᶜ := by
    intro z hz
    apply mem_compl.mpr
    intro a
    obtain ⟨n,b⟩ := mem_erase.mp a
    exact mem_compl.mp hz (mem_erase.mpr ⟨n,(mem_erase.mp b).2⟩)
  have le := p.2 _ x ⟨mem_erase.mpr ⟨ne,p.1.1⟩,st,strong_mono G p.1.2.2 o⟩
  have := cut_drop G h hy bad
  omega

lemma first_tight (h : Eight G)
    (n : 16 ≤ Fintype.card V) {S : Finset V} {x : V} (p : FirstPivot G S x)
    {y : V} (hy : y ∈ S) (dt : inside G S y = 4) : MinPivot G S y := by
  refine ⟨⟨hy,p.1.1.2.1,?_⟩,p.1.2⟩
  have same : cut G (S.erase y) = cut G S := by
    have a := degree_count G h S
    have b := degree_count G h (S.erase y)
    rw [card_erase_of_mem hy] at b
    have t := twice_insert G (notMem_erase y S)
    rw [insert_erase hy] at t
    have d := inside_erase G hy y
    simp at d
    have := card_pos.mpr (show S.Nonempty from ⟨y,hy⟩)
    omega
  by_contra out
  have st : Strong G (S.erase y) := by
    by_contra bad
    obtain ⟨T,z,pz,d⟩ := neutral_pivot G h n (show Neutral G (S.erase y) from ⟨bad,out⟩)
    have := p.1.2 _ _ pz
    omega
  have ne : x ≠ y := by
    intro eq
    subst y
    exact out p.1.1.2.2
  have o : (S.erase x)ᶜ ⊆ ((S.erase y).erase x)ᶜ := by
    intro z hz
    apply mem_compl.mpr
    intro a
    obtain ⟨u,b⟩ := mem_erase.mp a
    exact mem_compl.mp hz (mem_erase.mpr ⟨u,(mem_erase.mp b).2⟩)
  have p' : MinPivot G (S.erase y) x :=
    ⟨⟨mem_erase.mpr ⟨ne,p.1.1.1⟩,st,strong_mono G p.1.1.2.2 o⟩, by rw [same]; exact p.1.2⟩
  have le := p.2 _ _ p'
  rw [card_erase_of_mem hy] at le
  have := card_pos.mpr (show S.Nonempty from ⟨y,hy⟩)
  omega

lemma first_size (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} {x : V} (p : FirstPivot G S x) : 2*S.card ≤ Fintype.card V + 1 := by
  have le := p.2 _ _ (min_reverse G h hn p.1)
  rw [card_compl, card_erase_of_mem p.1.1.1] at le
  omega

lemma pivot_contact (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} {x : V} (p : MinPivot G S x)
    {y : V} (hy : y ∈ Sᶜ) (dy : inside G Sᶜ y < 4) :
    G.Adj x y ∧ inside G Sᶜ y = 3 := by
  have sub : y ∈ (S.erase x)ᶜ := mem_compl.mpr fun h' => mem_compl.mp hy (mem_erase.mp h').2
  have c := min_core G h hn (min_reverse G h hn p)
  have e := c.2 y sub
  have d := inside_erase G (mem_compl.mpr (notMem_erase x S) : x ∈ (S.erase x)ᶜ) y
  have er : (S.erase x)ᶜ.erase x = Sᶜ := by
    ext z
    have hx := p.1.1
    simp
    grind
  rw [er] at d
  split at d
  · exact ⟨by assumption, by omega⟩
  · omega

lemma pivot_triangle (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V)
    {S : Finset V} {x : V} (p : FirstPivot G S x) :
    ∃ y ∈ Sᶜ, ∃ z ∈ S, G.Adj x y ∧ G.Adj x z ∧ G.Adj z y ∧
      inside G (insert y S) x = 5 ∧ inside G (insert y S) y = 5 ∧
      inside G (insert y S) z = 5 ∧ ∀ t ∈ insert y S, 5 ≤ inside G (insert y S) t := by
  have co := min_core G h hn p.1
  have sz := first_size G h hn p
  have ne : Sᶜ.Nonempty := card_pos.mp (by rw [card_compl]; omega)
  obtain ⟨y,hy,dy⟩ := weak_point G (strong_weak G h hn co) ne
  have ny := mem_compl.mp hy
  have hw : Weak G (S.erase x) := fun a => hn (disjoint_cores G h a p.1.1.2.2)
  have ex : (S.erase x).Nonempty := by
    by_contra bad
    have d := (pivot_tight G h hn p.1.1).1
    have e := inside_erase G p.1.1.1 x
    rw [d,not_nonempty_iff_eq_empty.mp bad] at e
    simp [inside] at e
  obtain ⟨z,hz,dz⟩ := weak_point G hw ex
  have zs := (mem_erase.mp hz).2
  have zc := co.2 z zs
  have ze := inside_erase G p.1.1.1 z
  have xz : G.Adj x z := by
    by_contra a
    simp [a] at ze
    omega
  rw [if_pos xz] at ze
  have zp := first_tight G h n p zs (by omega)
  obtain ⟨xy,d₁⟩ := pivot_contact G h hn p.1 hy dy
  have zy := (pivot_contact G h hn zp hy dy).1
  have more : ∀ t, inside G (insert y S) t = (if G.Adj y t then 1 else 0) + inside G S t := by
    intro t
    have e := inside_erase G (mem_insert_self y S) t
    rwa [erase_insert ny] at e
  have ey : inside G (insert y S) y = 5 := by
    have a := inside_add G h y S
    simp only [more, SimpleGraph.irrefl, if_false]
    omega
  refine ⟨y,hy,z,zs,xy,xz,zy,?_,ey,?_,?_⟩
  · rw [more, if_pos xy.symm, (pivot_tight G h hn p.1.1).1]
  · rw [more, if_pos zy.symm,(pivot_tight G h hn zp.1).1]
  · intro t ht
    rcases mem_insert.mp ht with rfl | ts
    · exact ey.ge
    have tc := co.2 t ts
    by_cases a : inside G S t = 4
    · have ty := (pivot_contact G h hn (first_tight G h n p ts a) hy dy).1
      rw [more, if_pos ty.symm, a]
    · have := inside_mono G (subset_insert y S) t
      omega

lemma pivot_transition (h : Eight G) (n : 16 ≤ Fintype.card V)
    {U : Finset V} {v : V} (p : MinPivot G U v)
    {S : Finset V} (hs : Strong G S) {x : V} (hx : x ∈ S)
    (hw : Weak G (S.erase x)) :
    cut G U + 2 ≤ cut G (S.erase x) ∨ Pivot G S x := by
  by_cases a : Strong G (S.erase x)ᶜ
  · exact Or.inr ⟨hx,hs,a⟩
  obtain ⟨T,y,pt,le⟩ := neutral_pivot G h n (show Neutral G (S.erase x) from ⟨hw,a⟩)
  exact Or.inl (le_trans (Nat.add_le_add_right (p.2 _ _ pt) _) le)

lemma cross_sum {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    ∑ x ∈ S, inside G T x = ∑ y ∈ T, inside G S y := by
  unfold inside
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [G.adj_comm y x]

lemma inside_split {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {U S : Finset V} (hs : S ⊆ U) (x : V) :
    inside G U x = inside G (U \ S) x + inside G S x := by
  unfold inside
  rw [sum_sdiff hs]

lemma inside_card {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : inside G S x ≤ S.card := by
  rw [inside,sum_boole,Nat.cast_id]
  exact card_filter_le _ _

lemma inside_pos {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {x : V} :
    0 < inside G S x ↔ ∃ y ∈ S, G.Adj x y := by
  rw [inside,sum_boole,Nat.cast_id,card_pos]
  simp [Finset.Nonempty]

def roots (S : Finset V) : Finset V := S.filter fun x => inside G S x = 5

def links (S : Finset V) (x : V) : Finset V := S.filter (fun y => G.Adj x y)

section Arithmetic
end Arithmetic
lemma all_links {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {x : V} (eq : inside G S x = S.card) :
    ∀ y ∈ S, G.Adj x y := by
  rw [inside,sum_boole,Nat.cast_id] at eq
  have e := eq_of_subset_of_card_le (filter_subset (fun y => G.Adj x y) S) eq.ge
  intro y hy
  rw [← e] at hy
  exact (mem_filter.mp hy).2

lemma two_in {W : Type} [DecidableEq W] {S : Finset W} (size : 2 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, y ≠ x := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (S.erase x).card by rw [card_erase_of_mem hx];omega)
  exact ⟨x,hx,y,(mem_erase.mp hy).2,(mem_erase.mp hy).1⟩

lemma card_two_unique {W : Type} [DecidableEq W] {S : Finset W} (hc : S.card ≤ 2)
    {a b c : W} (ha : a ∈ S) (hb : b ∈ S) (hba : b ≠ a) (hc' : c ∈ S) (hca : c ≠ a) :
    b = c := by
  by_contra ne
  have be : b ∈ S.erase a := mem_erase.mpr ⟨hba,hb⟩
  have ce : c ∈ (S.erase a).erase b := mem_erase.mpr ⟨Ne.symm ne,mem_erase.mpr ⟨hca,hc'⟩⟩
  have lc := card_pos.mpr (show ((S.erase a).erase b).Nonempty from ⟨_,ce⟩)
  rw [card_erase_of_mem be,card_erase_of_mem ha] at lc
  omega

lemma inside_universal {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {x : V}
    (a : ∀ r ∈ S, G.Adj r x) : inside G S x = S.card := by
  rw [inside,sum_boole,Nat.cast_id]
  congr 1
  ext y
  exact ⟨fun t => (mem_filter.mp t).1,fun hy => mem_filter.mpr ⟨hy,(a y hy).symm⟩⟩

lemma adjacent_unique {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {x y z : V} (d : inside G S x ≤ 1)
    (hy : y ∈ S) (hz : z ∈ S) (xy : G.Adj x y) (xz : G.Adj x z) : y = z := by
  by_contra ne
  have e := inside_erase G hy x
  rw [if_pos xy.symm] at e
  have a := (inside_pos G).mpr (show ∃ v ∈ S.erase y, G.Adj x v from
    ⟨z,mem_erase.mpr ⟨Ne.symm ne,hz⟩,xz⟩)
  omega

lemma link_card {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : (links G S x).card = inside G S x := by
  rw [inside,sum_boole,Nat.cast_id]
  rfl

lemma delete_data {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {T : Finset V} {x : V} (hx : x ∈ T) :
    (T.erase x).card + 1 = T.card ∧
    twice G (T.erase x) + 2*inside G T x = twice G T := by
  have t := twice_insert G (notMem_erase x T)
  rw [insert_erase hx] at t
  have d := inside_erase G hx x
  simp at d
  have := card_pos.mpr (show T.Nonempty from ⟨x,hx⟩)
  rw [card_erase_of_mem hx]
  omega

structure Fan (U T : Finset V) : Prop where
  sub : T ⊆ U
  size : T.card = 3
  adj : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y
  low : ∀ x ∈ T, inside G U x = 5
  piv : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → MinPivot G (U.erase x) y

lemma erase_degree (h : Eight G) {S : Finset V} {x : V} (hx : x ∈ S) :
    cut G (S.erase x) + 8 = cut G S + 2*inside G S x := by
  have a := degree_count G h S
  have b := degree_count G h (S.erase x)
  have c := twice_insert G (notMem_erase x S)
  rw [insert_erase hx] at c
  have d := inside_erase G hx x
  simp at d
  rw [card_erase_of_mem hx] at b
  have := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  omega

lemma move_across (h : Eight G)
    {U : Finset V} {x y : V} (p : FirstPivot G (U.erase x) y)
    (hx : x ∈ U) (hy : y ∈ U) (dx : inside G U x = 5) (dy : inside G U y = 5)
    (mn : ∀ z ∈ U, 5 ≤ inside G U z) :
    FirstPivot G (U.erase y) x := by
  have ne := (mem_erase.mp p.1.1.1).1
  have xe : x ∈ U.erase y := mem_erase.mpr ⟨ne.symm,hx⟩
  have cy : Core G (U.erase y) := by
    refine ⟨⟨x,xe⟩,?_⟩
    intro z hz
    have d := mn z (mem_erase.mp hz).2
    have b := inside_erase G hy z
    split at b <;> omega
  have d : cut G (U.erase y) = cut G (U.erase x) := by
    have a := erase_degree G h hx
    have b := erase_degree G h hy
    omega
  have e : (U.erase y).card = (U.erase x).card := by
    rw [card_erase_of_mem hy, card_erase_of_mem hx]
  refine ⟨⟨⟨xe,⟨_,Subset.rfl,cy⟩,?_⟩,by rw [d];exact p.1.2⟩,by rw [e];exact p.2⟩
  have eq : (U.erase y).erase x = (U.erase x).erase y := by ext; simp;tauto
  rw [eq]
  exact p.1.1.2.2

lemma fan_of_triangle (h : Eight G) (n : 16 ≤ Fintype.card V)
    {U T : Finset V} {x v : V} (p : FirstPivot G (U.erase x) v)
    (tx : x ∈ T) (sub : T ⊆ U) (size : T.card = 3)
    (adj : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → G.Adj a b)
    (low : ∀ a ∈ T, inside G U a = 5)
    (mn : ∀ z ∈ U, 5 ≤ inside G U z) : Fan G U T := by
  refine ⟨sub,size,adj,low,?_⟩
  have aux : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → inside G (U.erase a) b = 4 := by
    intro a ha b hb ne
    have e := inside_erase G (sub ha) b
    rw [if_pos (adj a ha b hb ne),low b hb] at e
    omega
  intro a ha b hb ne
  have ex : ∃ t, FirstPivot G (U.erase a) t := by
    by_cases eq : x = a
    · exact ⟨v,eq ▸ p⟩
    have q := first_tight G h n p (mem_erase.mpr ⟨Ne.symm eq,sub ha⟩) (aux x tx a ha eq)
    exact ⟨x,move_across G h (y := a) ⟨q,p.2⟩ (sub tx) (sub ha) (low x tx) (low a ha) mn⟩
  obtain ⟨t,pt⟩ := ex
  exact first_tight G h n pt (mem_erase.mpr ⟨ne.symm,sub hb⟩) (aux a ha b hb ne)

lemma initial_fan (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {S : Finset V} {x : V} (p : FirstPivot G S x) :
    ∃ U T, Fan G U T ∧ U.card = S.card+1 ∧ cut G U + 2 = cut G S ∧
      ∀ z ∈ U, 5 ≤ inside G U z := by
  obtain ⟨y,hy,z,hz,xy,xz,zy,dx,dy,dz,mn⟩ := pivot_triangle G h hn n p
  have out := mem_compl.mp hy
  have e := erase_degree G h (mem_insert_self y S)
  rw [erase_insert out] at e
  refine ⟨insert y S,{x,y,z},?_,card_insert_of_notMem out,by omega,mn⟩
  have pp : FirstPivot G ((insert y S).erase y) x := by rw [erase_insert out];exact p
  have hx := p.1.1.1
  apply fan_of_triangle G h n pp (by simp) _ _ _ _ mn
  · intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> simp_all
  · simp [xy.ne,xz.ne,zy.ne.symm]
  · intro a ha b hb ne
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> grind [SimpleGraph.Adj.symm]
  · intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> assumption

lemma three_other {W : Type} [DecidableEq W] {T : Finset W} (size : T.card = 3)
    {x y : W} (hx : x ∈ T) (hy : y ∈ T) (ne : x ≠ y) :
    ∃ z ∈ T, z ≠ x ∧ z ≠ y ∧ ∀ u ∈ T, u = x ∨ u = y ∨ u = z := by
  have h : y ∈ T.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
  have c : ((T.erase x).erase y).card = 1 := by
    rw [card_erase_of_mem h,card_erase_of_mem hx,size]
  obtain ⟨z,hz⟩ := card_eq_one.mp c
  have e : z ∈ (T.erase x).erase y := by rw [hz]; simp
  obtain ⟨zy,e'⟩ := mem_erase.mp e
  obtain ⟨zx,zt⟩ := mem_erase.mp e'
  refine ⟨z,zt,zx,zy,?_⟩
  intro u hu
  by_cases ux : u = x
  · exact Or.inl ux
  by_cases uy : u = y
  · exact Or.inr (Or.inl uy)
  have uz : u ∈ (T.erase x).erase y :=
    mem_erase.mpr ⟨uy,mem_erase.mpr ⟨ux,hu⟩⟩
  rw [hz] at uz
  exact Or.inr (Or.inr (mem_singleton.mp uz))

lemma fan_reverse (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {U T : Finset V} (f : Fan G U T) : Fan G (Uᶜ ∪ T) T := by
  have sub : T ⊆ Uᶜ ∪ T := fun _ a => mem_union.mpr (.inr a)
  refine ⟨sub,f.size,f.adj,?_,?_⟩
  · intro x hx
    have e : (Uᶜ ∪ T) \ T = Uᶜ := by
      ext a
      have v : a ∈ T → a ∈ U := fun a => f.sub a
      simp
      tauto
    have d : inside G (T.erase x) x = (T.erase x).card := by
      rw [inside,sum_boole,Nat.cast_id]
      congr 1
      ext b
      exact ⟨fun a => (mem_filter.mp a).1, fun a => mem_filter.mpr
        ⟨a,f.adj x hx b (mem_erase.mp a).2 (mem_erase.mp a).1.symm⟩⟩
    have a := inside_add G h x U
    have b := f.low x hx
    have c := inside_erase G hx x
    simp at c
    rw [inside_split G sub x,e,c,d,card_erase_of_mem hx,f.size]
    omega
  · intro x hx y hy ne
    obtain ⟨z,hz,zx,zy,all⟩ := three_other f.size hx hy ne
    have e : (Uᶜ ∪ T).erase x = ((U.erase z).erase y)ᶜ := by
      ext a
      have v := f.sub hx
      have q := all a
      simp
      grind
    rw [e]
    exact min_reverse G h hn (f.piv z hz y hy zy)

lemma fan_height (h : Eight G) {U T S : Finset V} {x : V}
    (p : FirstPivot G S x) (f : Fan G U T) :
    S.card + 1 ≤ U.card ∧ cut G U + 2 = cut G S := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by rw [f.size]; decide)
  obtain ⟨b,hb⟩ := card_pos.mp
    (show 0 < (T.erase a).card by rw [card_erase_of_mem ha, f.size]; decide)
  have q := f.piv _ ha _ (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm
  have a₁ := p.2 _ _ q
  have a₂ := q.2 _ _ p.1.1
  have a₃ := p.1.2 _ _ q.1
  have a₄ := erase_degree G h (f.sub ha)
  have a₅ := f.low a ha
  have a₆ := card_pos.mpr (show U.Nonempty from ⟨a,f.sub ha⟩)
  rw [card_erase_of_mem (f.sub ha)] at a₁
  omega

def across (S T : Finset V) : ℕ := ∑ x ∈ S, inside G T x

lemma across_sym {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    across G S T = across G T S := cross_sum G S T

lemma across_sum {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (d : Disjoint S T) (P : Finset V) :
    across G (S ∪ T) P = across G S P + across G T P := sum_union d

lemma across_union {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (d : Disjoint S T) (P : Finset V) :
    across G P (S ∪ T) = across G P S + across G P T := by
  rw [across_sym,across_sum G d,across_sym G S,across_sym G T]

lemma twice_union {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (d : Disjoint S T) :
    twice G (S ∪ T) = twice G S + twice G T + 2 * across G S T := by
  change across G (S ∪ T) (S ∪ T) = across G S S + across G T T + 2 * across G S T
  rw [across_sum G d,across_union G d,across_union G d,across_sym G T S]
  omega

lemma across_compl (h : Eight G) (S T : Finset V) :
    across G S T + across G S Tᶜ = 8*S.card := by
  unfold across
  rw [← sum_add_distrib]
  simp [inside_add G h,mul_comm]

lemma across_diff {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {P E : Finset V} (sub : P ⊆ E) (Q : Finset V) :
    across G Q E = across G Q P + across G Q (E \ P) := by
  have d : Disjoint P (E \ P) := disjoint_left.mpr fun _ hp a => (mem_sdiff.mp a).2 hp
  have e : P ∪ (E \ P) = E := by
    ext v
    have a : v ∈ P → v ∈ E := fun h => sub h
    simp
    tauto
  exact (congrArg (across G Q) e.symm).trans (across_union G d Q)

lemma twice_diff {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {P E : Finset V} (sub : P ⊆ E) :
    twice G (E \ P) + 2 * across G P E = twice G E + twice G P := by
  have d : Disjoint P (E \ P) := disjoint_left.mpr fun _ hp a => (mem_sdiff.mp a).2 hp
  have e : P ∪ (E \ P) = E := by
    ext v
    have a : v ∈ P → v ∈ E := fun h => sub h
    simp
    tauto
  have a := twice_union G d
  rw [e] at a
  rw [across_diff G sub]
  change twice G (E \ P) + 2 * (twice G P + _) = _
  omega

lemma swap_identity (h : Eight G)
    {U T P Q : Finset V} (sub : T ⊆ U) (p : P ⊆ U \ T) (q : Q ⊆ Uᶜ) :
    twice G ((U \ P) ∪ Q) + twice G ((P ∪ T) ∪ Q) +
        2 * (twice G (U \ T) + twice G Uᶜ + across G P T) =
    twice G U + 16 * Q.card + twice G T + 2 * (across G P U + across G Q (Uᶜ ∪ T)) +
        2 * (twice G ((U \ T) \ P) + twice G (Uᶜ \ Q)) := by
  have pu : P ⊆ U := fun _ a => (mem_sdiff.mp (p a)).1
  have d : Disjoint P T := disjoint_left.mpr fun _ a => (mem_sdiff.mp (p a)).2
  have d₁ : Disjoint (U \ P) Q :=
    disjoint_left.mpr fun _ a t => mem_compl.mp (q t) (mem_sdiff.mp a).1
  have d₂ : Disjoint (P ∪ T) Q :=
    disjoint_left.mpr fun _ a t => mem_compl.mp (q t) ((mem_union.mp a).elim
      (fun v => pu v) (fun v => sub v))
  have d₃ : Disjoint Uᶜ T := disjoint_left.mpr fun _ a t => mem_compl.mp a (sub t)
  rw [twice_union G d₁,twice_union G d₂,twice_union G d,across_sum G d,across_union G d₃,
    across_sym G T Q,across_sym G P Q,across_sym G (U \ P) Q]
  have a := twice_diff G pu
  have c := twice_diff G p
  have e := twice_diff G q
  have f := across_diff G sub P
  have g := across_diff G pu Q
  have j := across_compl G h Q U
  omega

structure Peel (E P : Finset V) : Prop where
  sub : P ⊆ E
  cap : twice G E ≤ twice G (E \ P) + 6*P.card
  ends : ∀ w ∈ P, inside G (E \ P) w ≤ 3

lemma fan_contacts
    {U T P : Finset V} (f : Fan G U T) (p : P ⊆ U \ T) :
    twice G T = 6 ∧ across G P T ≤ 9 := by
  have d : ∀ x ∈ T, inside G T x = 2 := by
    intro x hx
    have a := inside_erase G hx x
    simp at a
    have b : inside G (T.erase x) x = (T.erase x).card := by
      rw [inside,sum_boole,Nat.cast_id]
      congr 1
      ext z
      exact ⟨fun m => (mem_filter.mp m).1,fun m =>
        mem_filter.mpr ⟨m,f.adj _ hx _ (mem_erase.mp m).2 (mem_erase.mp m).1.symm⟩⟩
    rw [a,b,card_erase_of_mem hx,f.size]
  have c : ∀ x ∈ T, inside G P x ≤ 3 := by
    intro x hx
    have a := inside_split G f.sub x
    have b := inside_mono G p x
    have e := f.low x hx
    have j := d x hx
    omega
  constructor
  · unfold twice
    rw [sum_congr rfl d,sum_const,smul_eq_mul,f.size]
  · rw [across_sym]
    have a := sum_le_sum c
    rw [sum_const,smul_eq_mul,f.size] at a
    exact a

def highCount (P U : Finset V) := (P.filter (fun w => 6 ≤ inside G U w)).card

lemma high_charge {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    {P U : Finset V} (sub : P ⊆ U) (mn : ∀ z ∈ U, 5 ≤ inside G U z) :
    5*P.card + highCount G P U ≤ across G P U := by
  have a : ∀ x ∈ P, 5 + (if 6 ≤ inside G U x then 1 else 0) ≤ inside G U x := by
    intro x hx
    have := mn x (sub hx)
    split <;> omega
  have b := sum_le_sum a
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm,sum_boole,Nat.cast_id] at b
  exact b

namespace Seventeen
end Seventeen
def Active (Z : Finset V) (x y : V) : Prop :=
  G.Adj x y ∧ Strong G (Z \ {x,y})ᶜ

lemma active_pair_set {V : Type} [DecidableEq V] (Z : Finset V) (x y : V) :
    Z \ {x,y} = (Z.erase x).erase y := by
  ext z
  simp only [mem_sdiff,mem_insert,mem_singleton,mem_erase]
  tauto

lemma active_remove (h : Eight G) {S : Finset V} {x : V} (hx : x ∈ S) :
    cut G (S.erase x) + 8 = cut G S + 2 * inside G S x := by
  obtain ⟨c,e⟩ := delete_data G hx
  have a := degree_count G h S
  have b := degree_count G h (S.erase x)
  omega

lemma active_source (h : Eight G) {X Z : Finset V}
    (cz : cut G Z + 2 = cut G X) (deg : ∀ z ∈ Z, 5 ≤ inside G Z z)
    {x y : V} (hx : x ∈ roots G Z) (hy : y ∈ roots G Z) (xy : G.Adj x y) :
    Strong G (Z.erase x) ∧ cut G (Z.erase x) = cut G X ∧
    cut G ((Z.erase x).erase y) = cut G X := by
  obtain ⟨xz,dx⟩ := mem_filter.mp hx
  obtain ⟨yz,dy⟩ := mem_filter.mp hy
  have yx : y ∈ Z.erase x := mem_erase.mpr ⟨xy.ne.symm,yz⟩
  have a := active_remove G h xz
  have b := active_remove G h yx
  have d := inside_erase G xz y
  rw [if_pos xy] at d
  refine ⟨⟨_,Subset.rfl,⟨y,yx⟩,?_⟩,by omega,by omega⟩
  intro z hz
  have lo := deg z (mem_erase.mp hz).2
  have e := inside_erase G xz z
  split at e <;> omega

lemma inactive_structure (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A Z : Finset V} {v : V} {gap : ℕ} (p : FirstPivot G X v)
    (hm : Densest G A) (height : cut G X = cut G A + 2 * gap)
    (cz : cut G Z + 2 = cut G X) (deg : ∀ z ∈ Z, 5 ≤ inside G Z z)
    {x y : V} (hx : x ∈ roots G Z) (hy : y ∈ roots G Z) (xy : G.Adj x y)
    (inactive : ¬ Active G Z x y) :
    2 ≤ Z.card + gap - A.card ∧
      (Z.card + gap - A.card = 2 → Z.card = X.card+1 → inside G (roots G Z) x ≤ 1) := by
  let P := (Z.erase x).erase y
  obtain ⟨xz,dx⟩ := mem_filter.mp hx
  obtain ⟨yz,dy⟩ := mem_filter.mp hy
  have yx : y ∈ Z.erase x := mem_erase.mpr ⟨xy.ne.symm,yz⟩
  obtain ⟨st,_,cp⟩ := active_source G h cz deg hx hy xy
  change cut G P = cut G X at cp
  have sz : P.card + 2 = Z.card := by
    have a := (delete_data G xz).1
    have b := (delete_data G yx).1
    unfold P
    omega
  have strong : Strong G P := by
    by_contra bad
    rcases pivot_transition G h n p.1 st yx bad with q|q
    · change cut G X + 2 ≤ cut G P at q
      omega
    · apply inactive
      refine ⟨xy,?_⟩
      rw [active_pair_set]
      exact q.2.2
  have lower : ∀ S : Finset V, cut G S ≤ cut G X → Strong G S → A.card ≤ S.card + gap := by
    intro S c s
    by_contra! bad
    have a := degree_count G h S
    have b := degree_count G h A
    exact bad_weak G h hn hm (S := S) (by omega) (by omega) s
  refine ⟨by have := lower P cp.le strong;omega,?_⟩
  intro ell first
  by_contra! bad
  have z : 0 < inside G ((roots G Z).erase y) x := by
    have d := inside_erase G hy x
    rw [if_pos xy.symm] at d
    omega
  obtain ⟨w,hw,xw⟩ := (inside_pos G).mp z
  obtain ⟨wy,wr⟩ := mem_erase.mp hw
  obtain ⟨wz,dw⟩ := mem_filter.mp wr
  have wp : w ∈ P := mem_erase.mpr ⟨wy,mem_erase.mpr ⟨xw.ne.symm,wz⟩⟩
  have drop : cut G (P.erase w) ≤ cut G X := by
    have a := active_remove G h wp
    have b := inside_erase G xz w
    rw [if_pos xw] at b
    have c := inside_mono G (show P ⊆ Z.erase x from erase_subset _ _) w
    omega
  have wk : Weak G (P.erase w) := by
    intro s
    have := lower _ drop s
    have d := (delete_data G wp).1
    omega
  rcases pivot_transition G h n p.1 strong wp wk with q|q
  · omega
  have small : MinPivot G P w := by
    refine ⟨q,?_⟩
    rw [cp]
    exact p.1.2
  have := p.2 P w small
  omega

lemma walk_split {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {P S : Finset V} (ps : P ⊆ S)
    (no : ∀ x ∈ S \ P, inside G P x = 0) :
    twice G S = twice G P + twice G (S \ P) := by
  have d : Disjoint P (S \ P) := disjoint_left.mpr fun _ hp a => (mem_sdiff.mp a).2 hp
  have e : P ∪ (S \ P) = S := by
    ext v
    have a : v ∈ P → v ∈ S := fun h => ps h
    simp
    tauto
  have t := twice_union G d
  rw [e,across_sym] at t
  unfold across at t
  rw [sum_congr rfl no,sum_const_zero,mul_zero,add_zero] at t
  exact t

lemma twice_mono {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (sub : S ⊆ T) : twice G S ≤ twice G T := by
  have h := twice_diff G sub
  have j := across_diff G sub S
  change across G S T = twice G S + _ at j
  omega

lemma zero_away {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (a : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) : twice G S = 0 := by
  apply sum_eq_zero
  intro x hx
  exact Nat.eq_zero_of_not_pos (fun b => by
    obtain ⟨y,hy,e⟩ := (inside_pos G).mp b
    exact a _ hx _ hy e)

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
section
variable [Fintype V]
end
section
variable [Fintype V]
end
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
section
variable [Fintype V]
end
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
section
variable [Fintype V]
end
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma all_active (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U : Finset V} {v : V} {gap : ℕ} (first : FirstPivot G X v)
    (hm : Densest G A) (height : cut G X = cut G A + 2*gap)
    (cu : cut G U + 2 = cut G X) (size : U.card + gap = A.card+1)
    (deg : ∀ z ∈ U, 5 ≤ inside G U z)
    {x y : V} (hx : x ∈ roots G U) (hy : y ∈ roots G U) (xy : G.Adj x y) :
    Active G U x y ∧ MinPivot G (U.erase x) y := by
  have act : Active G U x y := by
    by_contra bad
    have t := (inactive_structure G h n hn first hm height cu deg hx hy xy bad).1
    omega
  obtain ⟨s,e,_⟩ := active_source G h cu deg hx hy xy
  refine ⟨act,⟨mem_erase.mpr ⟨xy.ne.symm,(mem_filter.mp hy).1⟩,s,?_⟩,
    fun _ _ q => e.le.trans (first.1.2 _ _ q)⟩
  rw [← active_pair_set]
  exact act.2

end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma eleven_core_false (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 28 ≤ Fintype.card V) {K : Finset V} (kc : K.card ≤ 11) (co : Core G K) : False := by
  have up := core_cap G h hn K ⟨K,Subset.rfl,co⟩ (by rw [card_compl];omega)
  have lo := sum_le_sum co.2
  rw [sum_const,smul_eq_mul] at lo
  unfold twice at up
  omega

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def liveLow (U : Finset V) : Finset V :=
  (roots G U).filter (fun z => 0 < inside G (roots G U) z)

lemma live_edge {U : Finset V} {x y : V} (hx : x ∈ roots G U) (hy : y ∈ roots G U)
    (xy : G.Adj x y) : x ∈ liveLow G U :=
  mem_filter.mpr ⟨hx,(inside_pos G).mpr ⟨y,hy,xy⟩⟩

end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def PeelCapacity (E P : Finset V) : Prop :=
  ∀ I ⊆ P, ∀ H ⊆ P, (∀ u ∈ I, ∀ w ∈ P, G.Adj u w → w ∈ H) →
    across G I E ≤ 3*(I.card + H.card)

lemma capacity_step {E P : Finset V} {x : V} (xe : x ∈ E) (dx : inside G E x ≤ 3)
    (ps : P ⊆ E.erase x) (cap : PeelCapacity G (E.erase x) P) :
    PeelCapacity G E (insert x P) := by
  intro I ip H hp cover
  have sub : ∀ S ⊆ insert x P, S.erase x ⊆ P := by
    intro S sp z hz
    obtain ⟨ne,zs⟩ := mem_erase.mp hz
    exact (mem_insert.mp (sp zs)).resolve_left ne
  have ii := sub I ip
  have hh := sub H hp
  have a := cap _ ii _ hh (by
    intro u hu w hw uw
    exact mem_erase.mpr ⟨(mem_erase.mp (ps hw)).1,
      cover u (mem_erase.mp hu).2 w (mem_insert_of_mem hw) uw⟩)
  have f : across G (I.erase x) E = across G (I.erase x) (E.erase x) + inside G (I.erase x) x := by
    rw [across_sym G (I.erase x) E,across_sym G (I.erase x) (E.erase x)]
    exact (sum_erase_add E (inside G (I.erase x)) xe).symm
  have u : across G I E + 3*(I.erase x).card ≤ across G (I.erase x) E + 3*I.card := by
    by_cases xi : x ∈ I
    · have b := sum_erase_add I (inside G E) xi
      rw [card_erase_of_mem xi]
      have := card_pos.mpr (show I.Nonempty from ⟨x,xi⟩)
      unfold across
      omega
    rw [erase_eq_of_notMem xi]
  have v : inside G (I.erase x) x + 3*(H.erase x).card ≤ 3*H.card := by
    by_cases xh : x ∈ H
    · have t := inside_mono G (Subset.trans ii (Subset.trans ps (erase_subset _ _))) x
      have := card_pos.mpr (show H.Nonempty from ⟨x,xh⟩)
      rw [card_erase_of_mem xh]
      omega
    have z : inside G (I.erase x) x = 0 := by
      by_contra bad
      obtain ⟨y,hy,xy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
      exact xh (cover y (mem_erase.mp hy).2 x (mem_insert_self _ _) xy.symm)
    rw [z,erase_eq_of_notMem xh,zero_add]
  omega

lemma peel_with_capacity {E : Finset V} (w : Weak G E)
    (k : ℕ) (size : k ≤ E.card) : ∃ P, P.card = k ∧ Peel G E P ∧ PeelCapacity G E P := by
  induction k generalizing E with
  | zero =>
    refine ⟨∅,rfl,⟨empty_subset _,by simp,by simp⟩,?_⟩
    intro I hi H hh _
    have eq : I = ∅ := eq_of_subset_of_card_le hi (by simp)
    simp [eq,across]
  | succ k ih =>
    obtain ⟨x,hx,dx⟩ := weak_point G w (card_pos.mp (by omega))
    have next : Weak G (E.erase x) := fun a => w (strong_mono G a (erase_subset _ _))
    obtain ⟨P,pc,p,cap⟩ := ih next (by rw [card_erase_of_mem hx];omega)
    have nx : x ∉ P := fun a => notMem_erase x E (p.sub a)
    have sz := card_insert_of_notMem nx
    have eq : E \ insert x P = E.erase x \ P := by ext; simp;tauto
    have e := twice_insert G (notMem_erase x E)
    rw [insert_erase hx] at e
    have dd := inside_erase G hx x
    simp at dd
    refine ⟨insert x P,by omega,⟨?_,?_,?_⟩,capacity_step G hx (by omega) p.sub cap⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|h'
      · exact hx
      · exact (mem_erase.mp (p.sub h')).2
    · rw [eq]
      have := p.cap
      omega
    · rw [eq]
      intro z hz
      rcases mem_insert.mp hz with rfl|h'
      · exact le_trans (inside_mono G (show E.erase z \ P ⊆ E from
          fun _ a => (mem_erase.mp (mem_sdiff.mp a).1).2) z) (by omega)
      · exact p.ends _ h'

end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def activeSet (D : Finset V) := D.filter (fun z => 0 < inside G D z)

lemma active_sub {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : activeSet G D ⊆ D := filter_subset _ _

lemma active_twice {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : twice G (activeSet G D) = twice G D := by
  let E := activeSet G D
  have ed := active_sub G D
  have no : ∀ z ∈ D \ E, inside G D z = 0 := by
    intro z hz
    obtain ⟨zd,zl⟩ := mem_sdiff.mp hz
    exact Nat.eq_zero_of_not_pos (fun t => zl (mem_filter.mpr ⟨zd,t⟩))
  have z : twice G (D \ E) = 0 := by
    apply sum_eq_zero
    intro x hx
    exact Nat.eq_zero_of_le_zero (le_trans (inside_mono G sdiff_subset x) (no x hx).le)
  have e := walk_split G ed (fun x hx =>
    Nat.eq_zero_of_le_zero (le_trans (inside_mono G ed x) (no x hx).le))
  change twice G D = twice G E + twice G (D \ E) at e
  rw [z,add_zero] at e
  exact e.symm

lemma fan_pair_deg {W T : Finset V} (f : Fan G W T) :
    ∀ x ∈ T, inside G T x = 2 := by
  have d : ∀ x ∈ T, inside G T x = 2 := by
    intro x hx
    have a := inside_erase G hx x
    simp at a
    have b : inside G (T.erase x) x = (T.erase x).card := by
      rw [inside,sum_boole,Nat.cast_id]
      congr 1
      ext z
      exact ⟨fun m => (mem_filter.mp m).1,fun m =>
        mem_filter.mpr ⟨m,f.adj _ hx _ (mem_erase.mp m).2 (mem_erase.mp m).1.symm⟩⟩
    rw [a,b,card_erase_of_mem hx,f.size]
  exact d

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
section
variable [Fintype V]
end
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable [Fintype V]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable [Fintype V]
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable [Fintype V]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma ten_sum {V : Type} {P : Finset V} {f : V → ℕ} {n : ℕ} (h : ∀ x ∈ P, f x ≤ n) :
    ∑ x ∈ P, f x ≤ P.card*n := by
  have s := sum_le_sum h
  rw [sum_const,smul_eq_mul] at s
  exact s

lemma ten_uniform {V : Type} {P : Finset V} {f : V → ℕ} {n : ℕ} (h : ∀ x ∈ P, f x = n) :
    ∑ x ∈ P, f x = P.card*n := by
  rw [sum_congr rfl h,sum_const,smul_eq_mul]

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable [Fintype V]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma pair_obstacle (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 28 ≤ Fintype.card V)
    {T : Finset V} {a b c d : V} (ab : G.Adj a b)
    (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a) (db : d ≠ b) (cd : c ≠ d)
    (all : ∀ x ∈ T, G.Adj a x ∧ G.Adj b x ∧ G.Adj c x ∧ G.Adj d x)
    (sz : T.card = 4 ∨ (T.card = 3 ∧ G.Adj c d)) : False := by
  let P : Finset V := {a,b,c,d}
  have pc : P.card = 4 := by
    simp [P,ab.ne,ca.symm,cb.symm,da.symm,db.symm,cd]
  have cross : ∀ x ∈ P, ∀ y ∈ T, G.Adj x y := by
    intro x hx y hy
    have := all y hy
    simp [P] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> tauto
  have dis : Disjoint P T := disjoint_left.mpr fun x xp xt => (cross x xp x xt).ne rfl
  have cost : (P ∪ T).card ≤ 11 := by
    rw [card_union_of_disjoint dis,pc]
    omega
  apply eleven_core_false G h hn n cost
  refine ⟨⟨a,mem_union.mpr (.inl (by simp [P]))⟩,?_⟩
  intro x hx
  rcases mem_union.mp hx with hp|ht
  · have i := inside_universal G (S:=T) (x:=x) (fun y hy => (cross x hp y hy).symm)
    have j : inside G (P ∪ T) x = inside G P x + inside G T x := sum_union dis
    rcases sz with t|⟨t,e⟩
    · omega
    have pos : 0 < inside G P x := by
      apply (inside_pos G).mpr
      simp [P] at hp
      rcases hp with rfl|rfl|rfl|rfl
      · exact ⟨b,by simp [P],ab⟩
      · exact ⟨_,by simp [P],ab.symm⟩
      · exact ⟨d,by simp [P],e⟩
      · exact ⟨_,by simp [P],e.symm⟩
    omega
  · have i := inside_universal G (S:=P) (x:=x) (fun y hy => cross y hy x ht)
    exact (i.trans pc).ge.trans (inside_mono G subset_union_left x)

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable [Fintype V]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable [Fintype V]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace BudOrder
end BudOrder
end
section
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
namespace BudOrder
end BudOrder
namespace BudOrder
end BudOrder
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
structure Level (A S : Finset V) (k : ℕ) : Prop where
  size : S.card = A.card + k
  edges : twice G S = twice G A + 10*k

structure LevelBounds (A : Finset V) : Prop where
  ord : A.card = (Fintype.card V+1)/2
  top : ∀ k ≤ 3, ∀ S : Finset V, S.card = A.card+k → twice G S ≤ twice G A+10*k

lemma make_bounds {A U J : Finset V} (l : Layers G A U J)
    (three : ∀ H : Finset V, H.card = A.card+3 → twice G H ≤ twice G A+30) :
    LevelBounds G A := by
  refine ⟨l.order,?_⟩
  intro k hk S sc
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with e|e|e|e
  · subst k;simpa using l.max₀ S (by omega)
  · have := l.max₁ S (by have := l.first;omega)
    rw [l.edges₁] at this
    omega
  · have := l.max₂ S (by have := l.second;omega)
    rw [l.edges₂] at this
    omega
  · have := three S (by omega)
    omega

lemma Level.strong_deg {A S : Finset V} (b : LevelBounds G A) {k : ℕ}
    (s : Level G A S (k+1)) (lim : k ≤ 3) :
    ∀ x ∈ S, 5 ≤ inside G S x := by
  intro x hx
  obtain ⟨c,e⟩ := delete_data G hx
  have := s.size
  have := s.edges
  have := b.top k lim (S.erase x) (by omega)
  omega

lemma down_level {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A S : Finset V} {k : ℕ} (s : Level G A S (k+1))
    {x : V} (hx : x ∈ roots G S) :
    Level G A (S.erase x) k := by
  obtain ⟨sx,dx⟩ := mem_filter.mp hx
  obtain ⟨c,e⟩ := delete_data G sx
  have := s.size
  have := s.edges
  exact ⟨by omega,by omega⟩

lemma up_level (h : Eight G) {A S : Finset V} (b : LevelBounds G A)
    {k : ℕ} (s : Level G A S k) (lim : k ≤ 2)
    {x : V} (hx : x ∈ Sᶜ) (low : inside G Sᶜ x ≤ 3) :
    inside G Sᶜ x = 3 ∧ Level G A (insert x S) (k+1) ∧ x ∈ roots G (insert x S) := by
  have xo := mem_compl.mp hx
  have c : (insert x S).card = A.card + (k+1) := by
    rw [card_insert_of_notMem xo,s.size];omega
  have cap := b.top _ (by omega : k+1 ≤ 3) _ c
  have i := inside_add G h x S
  have j := twice_insert G xo
  have e := s.edges
  have t := inside_erase G (mem_insert_self x S) x
  simp [erase_insert xo] at t
  exact ⟨by omega,⟨c,by omega⟩,mem_filter.mpr ⟨mem_insert_self _ _,by omega⟩⟩

lemma level_core {A S : Finset V} (b : LevelBounds G A) {k : ℕ}
    (s : Level G A S (k+1)) (lim : k ≤ 3) : Core G S := by
  exact ⟨card_pos.mp (by rw [s.size];omega),fun x hx =>
    le_trans (by decide) (Level.strong_deg G b s lim _ hx)⟩

lemma level_grow (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A S : Finset V} (b : LevelBounds G A)
    {k : ℕ} (s : Level G A S (k+1)) (lim : k ≤ 1) :
    ∃ x ∈ Sᶜ, inside G Sᶜ x = 3 ∧ Level G A (insert x S) (k+2) ∧ x ∈ roots G (insert x S) := by
  have w := strong_weak G h hn (level_core G b s (by omega))
  have ord := b.ord
  obtain ⟨x,hx,dx⟩ := weak_point G w (card_pos.mp (by rw [card_compl,s.size];omega))
  exact ⟨x,hx,up_level G h b s (by omega) hx (by omega)⟩

lemma level_from_fan (h : Eight G) {A X U T : Finset V} {v : V}
    (p : FirstPivot G X v) (cut' : cut G X = cut G A)
    (f : Fan G U T) (size : U.card = A.card+1) :
    Level G A U 1 := by
  have a := degree_count G h U
  have b := degree_count G h A
  have := (fan_height G h p f).2
  exact ⟨size,by omega⟩

lemma initial_level (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A X : Finset V} {v : V}
    (p : FirstPivot G X v) (ord : X.card = A.card) (cut' : cut G X = cut G A) :
    ∃ U T, Level G A U 1 ∧ Fan G U T := by
  obtain ⟨U,T,f,s,_⟩ := initial_fan G h hn n p
  exact ⟨U,T,level_from_fan G h p cut' f (by omega),f⟩

lemma opposing_level (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A X U T : Finset V} {v : V}
    (p : FirstPivot G X v) (cut' : cut G X = cut G A) (odd : Fintype.card V + 1 = 2*A.card)
    (s : Level G A U 1) (f : Fan G U T) :
    Level G A (Uᶜ ∪ T) 1 ∧ Fan G (Uᶜ ∪ T) T := by
  have rev := fan_reverse G h hn f
  have dis : Disjoint Uᶜ T := disjoint_left.mpr fun _ a b => mem_compl.mp a (f.sub b)
  have sz : (Uᶜ ∪ T).card = A.card+1 := by
    have := card_le_univ U;have := s.size
    rw [card_union_of_disjoint dis,card_compl,f.size,s.size];omega
  exact ⟨level_from_fan G h p cut' rev sz,rev⟩

lemma level_cover (h : Eight G)
    {A U : Finset V} (b : LevelBounds G A) (s : Level G A U 1)
    {r : V} (out : r ∈ Uᶜ) (low : inside G Uᶜ r ≤ 3) :
    ∀ x ∈ roots G U, ∀ y ∈ roots G U, G.Adj x y → G.Adj r x ∨ G.Adj r y := by
  obtain ⟨_,j,_⟩ := up_level G h b s (by decide) out low
  have hm : Densest G A := b.top 0 (by decide)
  intro x hx y hy xy
  by_contra! bad
  have stay : ∀ z ∈ roots G U, ¬ G.Adj r z → inside G (insert r U) z = 5 := by
    intro z hz no
    have i := inside_erase G (mem_insert_self r U) z
    rw [if_neg no,erase_insert (mem_compl.mp out),zero_add,(mem_filter.mp hz).2] at i
    exact i
  exact independent_roots G hm j.size j.edges (mem_insert_of_mem (mem_filter.mp hx).1)
    (mem_insert_of_mem (mem_filter.mp hy).1) (stay _ hx bad.1) (stay _ hy bad.2) xy

structure OrderedLayers (A : Finset V) : Prop where
  bounds : LevelBounds G A
  maximal : Densest G A
  count : twice G A + 12 = 6*A.card ∨
    (Fintype.card V + 1 = 2*A.card ∧ twice G A + 10 = 6*A.card)
  least : ∃ X v, FirstPivot G X v ∧ X.card = A.card ∧ cut G X = cut G A
  limit : A.card + 3 ≤ 45

namespace Nineteen
end Nineteen
namespace Nineteen
end Nineteen
namespace Nineteen
variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V}
end Nineteen
namespace Nineteen
variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V} {a b : ℕ}
end Nineteen
namespace Nineteen
variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V} {a b : ℕ}
end Nineteen
namespace Nineteen
variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V} {a b : ℕ}
end Nineteen
namespace Nineteen
end Nineteen
namespace Nineteen
end Nineteen
namespace Proof20
open Nineteen
variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V}
end Proof20
namespace Proof20
open Nineteen
variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V} {a b : ℕ}
end Proof20
namespace Proof20
open Nineteen
variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V} {a b : ℕ}
end Proof20
namespace Proof20
open Nineteen
variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V} {a b : ℕ}
end Proof20
namespace Proof20
open Nineteen
variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V} {a m : ℕ} {v : V}
end Proof20
namespace Proof20
open Nineteen
variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V} {a m : ℕ} {v : V}
end Proof20
namespace Proof20
open Nineteen
variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V} {a m : ℕ} {v : V}
end Proof20
namespace Proof20
open Nineteen
variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V} {a m : ℕ} {v : V}
end Proof20
namespace Proof20
open Nineteen
variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V} {a m : ℕ} {v : V}
end Proof20
namespace Proof20
open Nineteen
end Proof20
namespace Proof20
open Nineteen
end Proof20
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
structure MarkGraph (R I : Finset V) : Prop where
  sub : I ⊆ R
  deg : ∀ x ∈ I, inside G R x ≤ 5
  hits : ∀ x ∈ I, 1 ≤ inside G I x
  pair : ∀ x ∈ I, ∀ u ∈ links G (R \ I) x, ∀ v ∈ links G (R \ I) x,
    inside G R x = 5 ∨ u = v → ∃ y ∈ links G I x, G.Adj y u ∧ G.Adj y v
  cap : ∀ K ⊆ R, K.card = 6 → twice G K ≤ 20

lemma shared_links {R I : Finset V} (m : MarkGraph G R I)
    {x : V} (hx : x ∈ I) (d : inside G I x ≤ 2)
    (k : inside G R x = 5 ∨ inside G I x ≤ 1) :
    ∃ y ∈ links G I x, links G (R \ I) x ⊆ links G (R \ I) y := by
  obtain ⟨y,hy,xy⟩ := (inside_pos G).mp (m.hits x hx)
  have a := mem_filter.mpr (show y ∈ I ∧ G.Adj x y from ⟨hy,xy⟩)
  by_cases all : links G (R \ I) x ⊆ links G (R \ I) y
  · exact ⟨y,a,all⟩
  obtain ⟨u,ux,uy⟩ := not_subset.mp all
  have ne : ∀ z ∈ links G I x, G.Adj z u → z ≠ y := by
    rintro z _ zu rfl
    exact uy (mem_filter.mpr ⟨(mem_filter.mp ux).1,zu⟩)
  obtain ⟨z,hz,zu,_⟩ := m.pair _ hx _ ux _ ux (.inr rfl)
  have zn := ne z hz zu
  have full := k.resolve_right (fun b => zn (adjacent_unique G b (mem_filter.mp hz).1 hy
    (mem_filter.mp hz).2 xy))
  refine ⟨z,hz,?_⟩
  intro v vx
  obtain ⟨w,hw,wu,wv⟩ := m.pair _ hx _ ux _ vx (.inl full)
  have wz := card_two_unique (show (links G I x).card ≤ 2 by rw [link_card];exact d)
    a hw (ne w hw wu) hz zn
  exact mem_filter.mpr ⟨(mem_filter.mp vx).1,wz ▸ wv⟩

lemma mark_triple {R I : Finset V} (m : MarkGraph G R I)
    {K N : Finset V} (ki : K ⊆ I) (kn : N ⊆ R \ I)
    (kc : K.card = 3) (nc : N.card = 3) (e : 4 ≤ twice G K)
    (full : ∀ x ∈ K, N ⊆ links G (R \ I) x) : False := by
  have up := m.cap (K ∪ N) (union_subset (ki.trans m.sub) (kn.trans sdiff_subset))
  have dis : Disjoint K N := disjoint_left.mpr fun _ x y => (mem_sdiff.mp (kn y)).2 (ki x)
  specialize up (by rw [card_union_of_disjoint dis,kc,nc])
  have many : ∀ x ∈ K, 3 ≤ inside G N x := by
    intro x hx
    have d := inside_universal G (S := N) (x := x) (fun u hu => (mem_filter.mp (full x hx hu)).2.symm)
    omega
  have l := sum_le_sum many
  rw [sum_const,smul_eq_mul,kc] at l
  rw [twice_union G dis] at up
  unfold across at up
  omega

lemma all_twos {R I : Finset V} (m : MarkGraph G R I)
    (ic : I.card = 5) (d : ∀ x ∈ I, inside G I x = 2 ∧ inside G R x = 5) : False := by
  let N := links G (R \ I)
  let F : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ N x = N y
    symm := ⟨fun x y h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩ }
  have nc : ∀ x ∈ I, (N x).card = 3 := by
    intro x hx
    unfold N
    rw [link_card]
    have a := inside_split G m.sub x
    rw [(d x hx).1,(d x hx).2] at a
    omega
  have each : ∀ x ∈ I, inside F I x = 1 := by
    intro x hx
    obtain ⟨y,hy,s⟩ := shared_links G m hx (d x hx).1.le (.inl (d x hx).2)
    obtain ⟨yi,xy⟩ := mem_filter.mp hy
    have eq : N x = N y := eq_of_subset_of_card_le s (by rw [nc x hx,nc y yi])
    rw [← link_card]
    refine card_eq_one.mpr ⟨y,?_⟩
    ext z
    rw [mem_singleton]
    refine ⟨?_,fun e => e.symm ▸ mem_filter.mpr ⟨yi,show F.Adj x y from ⟨xy,eq⟩⟩⟩
    intro hz
    obtain ⟨zi,xz⟩ := mem_filter.mp hz
    by_contra! ne
    change z ≠ y at ne
    have zx := xz.1.ne.symm
    let K : Finset V := {x,y,z}
    have ki : K ⊆ I := by simp [Finset.subset_iff,K,hx,yi,zi]
    have kc : K.card = 3 := by simp [K,xy.ne,xz.1.ne,ne.symm]
    apply mark_triple G m ki (show N x ⊆ R \ I from filter_subset _ _) kc (nc x hx)
    · have p : ∀ w ∈ K, (if w = x then 2 else 1) ≤ inside G K w := by
        intro w hw
        simp only [K,mem_insert,mem_singleton] at hw
        rcases hw with rfl|rfl|rfl
        · have a : ({y,z} : Finset V) ⊆ links G K w := by
            simp [Finset.subset_iff,links,K,xy,xz.1]
          have l := card_le_card a
          rw [link_card] at l
          simpa [ne.symm] using l
        · simp only [if_neg xy.ne.symm]
          exact (inside_pos G).mpr ⟨x,by simp [K],xy.symm⟩
        · simp only [if_neg zx]
          exact (inside_pos G).mpr ⟨x,by simp [K],xz.1.symm⟩
      have a := sum_le_sum p
      unfold twice
      simpa [K,xy.ne,xz.1.ne,ne.symm,zx,xy.ne.symm] using a
    · intro w hw
      change N x ⊆ N w
      simp only [K,mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      · exact Subset.rfl
      · exact eq.subset
      · exact xz.2.subset
  obtain ⟨k,hk⟩ := twice_even F I
  rw [twice,ten_uniform each,ic] at hk
  omega

lemma mark_leaf {R I : Finset V} (m : MarkGraph G R I)
    {x : V} (hx : x ∈ I) (dx : inside G I x ≤ 1) (fx : inside G R x = 5) :
    ∃ y ∈ I, G.Adj x y ∧ inside G I y = 1 ∧ inside G R y = 5 := by
  obtain ⟨y,hy,s⟩ := shared_links G m hx (by omega) (.inl fx)
  obtain ⟨yi,xy⟩ := mem_filter.mp hy
  have a := inside_split G m.sub x
  have b := inside_split G m.sub y
  have c := m.hits y yi
  have d := m.deg y yi
  have l := card_le_card s
  rw [link_card,link_card] at l
  exact ⟨y,yi,xy,by omega,by omega⟩

lemma residual_marks {R I K : Finset V} (m : MarkGraph G R I) (ki : K ⊆ I) (kc : K.card = 3)
    (closed : ∀ x ∈ K, ∀ y ∈ I, G.Adj x y → y ∈ K)
    (dense : 22 + twice G K ≤ 2 * across G K R) : False := by
  have eq : ∀ x ∈ K, links G I x = links G K x := by
    intro x hx
    ext y
    simp only [links,mem_filter]
    exact ⟨fun h => ⟨closed x hx y h.1 h.2,h.2⟩,fun h => ⟨ki h.1,h.2⟩⟩
  have dd : ∀ x ∈ K, inside G I x = inside G K x := by
    intro x hx
    rw [← link_card,eq x hx,link_card]
  have sum := sum_le_sum (show ∀ z ∈ K, 1 ≤ inside G K z from
    fun z hz => by rw [← dd z hz];exact m.hits z (ki hz))
  rw [sum_const,smul_eq_mul,kc] at sum
  obtain ⟨k,hk⟩ := twice_even G K
  change 3 * 1 ≤ twice G K at sum
  obtain ⟨x,hx,fx⟩ : ∃ x ∈ K, inside G R x = 5 := by
    by_contra! no
    have a := ten_sum (show ∀ z ∈ K, inside G R z ≤ 4 from fun z hz =>
      by have := m.deg z (ki hz);have := no z hz;omega)
    rw [kc] at a
    unfold across at dense
    omega
  have d : inside G I x = 2 := by
    have sub : links G I x ⊆ K.erase x := fun _ a =>
      mem_erase.mpr ⟨(mem_filter.mp a).2.ne.symm,(mem_filter.mp ((eq x hx) ▸ a)).1⟩
    have l := card_le_card sub
    rw [card_erase_of_mem hx,kc,link_card] at l
    by_contra ne
    have xl : inside G I x ≤ 1 := by omega
    obtain ⟨y,yi,xy,dy,_⟩ := mark_leaf G m (ki hx) xl fx
    have yk := closed x hx y yi xy
    obtain ⟨z,hz,zx,zy,all⟩ := three_other kc hx yk xy.ne
    obtain ⟨w,wi,zw⟩ := (inside_pos G).mp (m.hits z (ki hz))
    rcases all w (closed z hz w wi zw) with rfl|rfl|rfl
    · exact zy (adjacent_unique G xl (ki hz) yi zw.symm xy)
    · exact zx (adjacent_unique G dy.le (ki hz) (ki hx) zw.symm xy.symm)
    · exact zw.ne rfl
  obtain ⟨y,hy,sub⟩ := shared_links G m (ki hx) d.le (.inl fx)
  obtain ⟨yi,xy⟩ := mem_filter.mp hy
  have yk := closed x hx y yi xy
  let N := links G (R \ I) x
  have nc : N.card = 3 := by
    unfold N
    rw [link_card]
    have := inside_split G m.sub x
    omega
  have all : ∀ w ∈ K, links G (R \ I) w ⊆ N := by
    have yx : ∀ u ∈ R \ I, G.Adj y u → G.Adj x u := by
      intro u hu yu
      obtain ⟨v,hv,vu,_⟩ := m.pair y yi u (mem_filter.mpr ⟨hu,yu⟩)
        u (mem_filter.mpr ⟨hu,yu⟩) (.inr rfl)
      by_cases f : v = x
      · exact f ▸ vu
      have l := card_le_card sub
      rw [link_card,link_card] at l
      have c := inside_split G m.sub y
      have e := m.deg y yi
      have t := inside_split G m.sub x
      have up : inside G I y ≤ 2 := by omega
      have h : inside G I y ≠ 1 := fun b =>
        f (adjacent_unique G b.le (mem_filter.mp hv).1 (ki hx) (mem_filter.mp hv).2 xy.symm)
      have := m.hits y yi
      have same : N = links G (R \ I) y := eq_of_subset_of_card_le sub (by rw [nc,link_card];omega)
      exact (mem_filter.mp (show u ∈ N by rw [same];exact mem_filter.mpr ⟨hu,yu⟩)).2
    intro w hw u hu
    obtain ⟨ud,wu⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨ud,?_⟩
    by_cases wx : w = x
    · exact wx ▸ wu
    by_cases wy : w = y
    · exact yx _ ud (wy ▸ wu)
    obtain ⟨v,hv,vu,_⟩ := m.pair w (ki hw) u hu u hu (.inr rfl)
    have vw := (mem_filter.mp hv).2.ne.symm
    obtain ⟨z,hz,zx,zy,zall⟩ := three_other kc hx yk xy.ne
    have wz := ((zall w hw).resolve_left wx).resolve_left wy
    rcases zall v (closed w hw v (mem_filter.mp hv).1 (mem_filter.mp hv).2) with e|e|e
    · exact e ▸ vu
    · exact yx _ ud (e ▸ vu)
    · exact (vw (e.trans wz.symm)).elim
  have nr : N ⊆ R \ I := filter_subset _ _
  have kr := ki.trans m.sub
  have dis : Disjoint K N := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (nr b)).2 (ki a)
  have cap := m.cap (K ∪ N) (union_subset kr (nr.trans sdiff_subset))
    (by rw [card_union_of_disjoint dis,kc,nc])
  have bound : across G K R ≤ across G K N + twice G K := by
    rw [across,across,twice,← sum_add_distrib]
    apply sum_le_sum
    intro w hw
    rw [inside_split G m.sub w,dd w hw]
    apply Nat.add_le_add_right
    rw [← link_card,← link_card]
    exact card_le_card fun u hu => mem_filter.mpr
      ⟨all w hw hu,(mem_filter.mp hu).2⟩
  rw [twice_union G dis] at cap
  omega

lemma mark_bound {R I : Finset V} (m : MarkGraph G R I)
    (ic : I.card ≤ 5) (none : twice G (R \ I) = 0) : twice G R ≤ 38 := by
  have one := sum_le_sum m.hits
  rw [sum_const,smul_eq_mul,mul_one] at one
  change I.card ≤ twice G I at one
  have mx : across G I R ≤ I.card*5 := ten_sum m.deg
  have count := twice_diff G m.sub
  obtain ⟨k,hk⟩ := twice_even G R
  by_contra! bad
  have five : I.card = 5 := by omega
  obtain ⟨x,hx,dx,fx⟩ : ∃ x ∈ I, inside G I x ≤ 1 ∧ inside G R x = 5 := by
    by_contra! no
    have wt : ∀ x ∈ I, 2*inside G R x ≤ 8 + inside G I x := by
      intro x hx
      have := m.deg x hx
      have l := m.hits x hx
      have a := no x hx
      omega
    apply all_twos G m five
    intro x hx
    have a := wt x hx
    have eq : 2*inside G R x = 8 + inside G I x := by
      by_contra! ne
      have t := sum_lt_sum wt ⟨x,hx,lt_of_le_of_ne a ne⟩
      rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at t
      change 2*across G I R < I.card*8 + twice G I at t
      omega
    have := m.deg x hx
    have l := m.hits x hx
    omega
  obtain ⟨y,yi,xy,dy,fy⟩ := mark_leaf G m hx dx fx
  let K := (I.erase x).erase y
  have yi' := mem_erase.mpr ⟨xy.ne.symm,yi⟩
  have kc : K.card = 3 := by
    unfold K
    rw [card_erase_of_mem yi',card_erase_of_mem hx,five]
  have ki : K ⊆ I := (erase_subset _ _).trans (erase_subset _ _)
  have cl : ∀ z ∈ K, ∀ w ∈ I, G.Adj z w → w ∈ K := by
    intro z hz w hw zw
    obtain ⟨zy,z'⟩ := mem_erase.mp hz
    have zx := (mem_erase.mp z').1
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,hw⟩⟩
    · rintro rfl
      exact zx (adjacent_unique G dy.le (ki hz) hx zw.symm xy.symm)
    · rintro rfl
      exact zy (adjacent_unique G dx (ki hz) yi zw.symm xy)
  apply residual_marks G m ki kc cl
  have c : twice G K ≤ across G K I :=
    sum_le_sum (fun z _ => inside_mono G ki z)
  have e : ∀ S, across G K S + inside G S y + inside G S x = across G I S := by
    intro S
    unfold across K
    rw [sum_erase_add _ _ yi',sum_erase_add _ _ hx]
  have a := e R
  have b := e I
  change _ + _ + _ = twice G I at b
  have l := m.hits x hx
  omega

end
lemma mark_data (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 19 ≤ Fintype.card V) {A U : Finset V} (b : LevelBounds G A)
    (edges : 6*A.card ≤ twice G A+12) (s : Level G A U 1) : 
    ∃ r ∈ Uᶜ, inside G Uᶜ r = 3 ∧ ∃ M : Finset V, M = links G U r ∧ M.card = 5 ∧
      MarkGraph G (liveLow G U) (liveLow G U ∩ M) ∧
      twice G (liveLow G U \ (liveLow G U ∩ M)) = 0 := by
  let D := roots G U
  let R := liveLow G U
  have rd : R ⊆ D := filter_subset _ _
  have ord := b.ord
  have hm : Densest G A := b.top 0 (by decide)
  have deg := Level.strong_deg G b s (by decide)
  have tri : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ∃ w ∈ R, G.Adj x w ∧ G.Adj y w := by
    intro x hx y hy xy
    obtain ⟨xu,dx⟩ := mem_filter.mp (rd hx)
    obtain ⟨yu,dy⟩ := mem_filter.mp (rd hy)
    obtain ⟨w,wu,dw,xw,yw⟩ := low_triangle G h hn hm (by omega) (by rw [card_compl];omega)
      s.size s.edges deg xu yu dx dy xy
    exact ⟨w,live_edge G (mem_filter.mpr ⟨wu,dw⟩) (rd hx) xw.symm,xw,yw⟩
  obtain ⟨r,hr,dr,j,_⟩ := level_grow G h hn (by omega) b s (by decide)
  let M := links G U r
  have mc : M.card = 5 := by
    unfold M;rw [link_card];have := inside_add G h r U;omega
  have cv : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → x ∈ M ∨ y ∈ M :=
    fun _ hx _ hy xy => (level_cover G h b s hr dr.le _ (rd hx) _ (rd hy) xy).imp
      (fun rx => mem_filter.mpr ⟨(mem_filter.mp (rd hx)).1,rx⟩)
      (fun ry => mem_filter.mpr ⟨(mem_filter.mp (rd hy)).1,ry⟩)

  let I := R ∩ M
  have ir : I ⊆ R := inter_subset_left
  have ru : R ⊆ U := rd.trans (filter_subset _ _)
  have cover : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → x ∈ I ∨ y ∈ I :=
    fun x hx y hy xy => (cv x hx y hy xy).imp (fun t => mem_inter.mpr ⟨hx,t⟩)
      (fun t => mem_inter.mpr ⟨hy,t⟩)
  have ind : ∀ x ∈ R \ I, ∀ y ∈ R \ I, ¬ G.Adj x y := by
    intro x hx y hy xy
    obtain ⟨xr,xi⟩ := mem_sdiff.mp hx
    obtain ⟨yr,yi⟩ := mem_sdiff.mp hy
    exact yi ((cover x xr y yr xy).resolve_left xi)
  refine ⟨r,hr,dr,M,rfl,mc,?_,zero_away G ind⟩
  refine ⟨ir,fun x hx => (inside_mono G ru x).trans (mem_filter.mp (rd (ir hx))).2.le,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,yd,xy⟩ := (inside_pos G).mp (mem_filter.mp (ir hx)).2
    have yr := live_edge G yd (rd (ir hx)) xy.symm
    obtain ⟨w,wr,xw,yw⟩ := tri _ (ir hx) _ yr xy
    apply (inside_pos G).mpr
    rcases cover _ yr _ wr yw with yi|wi
    · exact ⟨y,yi,xy⟩
    · exact ⟨w,wi,xw⟩
  · intro x hx u hu v hv alt
    obtain ⟨ud,xu⟩ := mem_filter.mp hu
    obtain ⟨vd,xv⟩ := mem_filter.mp hv
    obtain ⟨ur,ui⟩ := mem_sdiff.mp ud
    obtain ⟨vr,vi⟩ := mem_sdiff.mp vd
    by_cases eq : u = v
    · subst v
      obtain ⟨y,yr,xy,uy⟩ := tri x (ir hx) u ur xu
      exact ⟨y,mem_filter.mpr ⟨(cover u ur y yr uy).resolve_left ui,xy⟩,uy.symm,uy.symm⟩
    have full := alt.resolve_right eq
    let J := insert r U
    have rj : r ∈ J := mem_insert_self _ _
    have uj : u ∈ J := mem_insert_of_mem (ru ur)
    have vj : v ∈ J := mem_insert_of_mem (ru vr)
    have xj : x ∈ J := mem_insert_of_mem (ru (ir hx))
    have rx := (mem_filter.mp (mem_inter.mp hx).2).2
    have away : ∀ z ∈ R \ I, ¬ G.Adj r z := fun z hz rz =>
      (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨(mem_sdiff.mp hz).1,
        mem_filter.mpr ⟨ru (mem_sdiff.mp hz).1,rz⟩⟩)
    have dj : ∀ z ∈ R, inside G J z = (if G.Adj r z then 1 else 0)+5 := by
      intro w hw
      rw [inside_erase G rj w]
      have e : J.erase r = U := erase_insert (mem_compl.mp hr)
      rw [e,(mem_filter.mp (rd hw)).2]
    have uj5 := dj u ur
    have vj5 := dj v vr
    have xj6 := dj x (ir hx)
    rw [if_neg (away u ud),zero_add] at uj5
    rw [if_neg (away v vd)] at vj5
    rw [if_pos rx] at xj6
    have t : Level G A (J.erase u) 1 := down_level G j (mem_filter.mpr ⟨uj,uj5⟩)
    have dx := inside_erase G uj x
    have dv := inside_erase G uj v
    rw [if_pos xu.symm] at dx
    rw [if_neg (ind u ud v vd)] at dv
    obtain ⟨y,ye,dy,xy,vy⟩ := low_triangle G h hn hm (by omega) (by rw [card_compl];omega)
      t.size t.edges (Level.strong_deg G b t (by decide)) (mem_erase.mpr ⟨xu.ne,xj⟩)
      (mem_erase.mpr ⟨Ne.symm eq,vj⟩) (by omega) (by omega) xv
    have yj := (mem_erase.mp ye).2
    have uy : G.Adj u y := by
      have a := inside_erase G uj y
      have b' := Level.strong_deg G b (down_level G j
        (x := v) (mem_filter.mpr ⟨vj,by omega⟩)) (by decide) y (mem_erase.mpr ⟨vy.ne.symm,yj⟩)
      change 5 ≤ inside G (J.erase v) y at b'
      have c := inside_erase G vj y
      rw [if_pos vy] at c
      by_contra bad
      rw [if_neg bad] at a
      omega
    have yu := (mem_insert.mp yj).resolve_left (fun a => away u ud (a ▸ uy.symm))
    have sub : links G R x ⊆ links G U x := fun _ a =>
      mem_filter.mpr ⟨ru (mem_filter.mp a).1,(mem_filter.mp a).2⟩
    have all := eq_of_subset_of_card_le sub (by
      rw [link_card,link_card,full,(mem_filter.mp (rd (ir hx))).2])
    have yr : y ∈ R := (mem_filter.mp (show y ∈ links G R x by
      rw [all];exact mem_filter.mpr ⟨yu,xy⟩)).1
    exact ⟨y,mem_filter.mpr ⟨(cover u ur y yr uy).resolve_left ui,xy⟩,uy.symm,vy.symm⟩
  · intro K kr kc
    have ku := kr.trans ru
    have c : (U \ K).card = A.card - 5 := by
      rw [card_sdiff_of_subset ku,s.size,kc];omega
    have a := small_set_cap G h hn (U \ K) (by omega) (by rw [card_compl];omega)
    have d : across G K U = K.card*5 := ten_uniform
      (show ∀ z ∈ K, inside G U z = 5 from fun z hz => (mem_filter.mp (rd (kr hz))).2)
    have t := twice_diff G ku
    have se := s.edges
    omega

lemma low_cap19 (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 19 ≤ Fintype.card V) {A U : Finset V} (b : LevelBounds G A)
    (edges : 6*A.card ≤ twice G A+12) (s : Level G A U 1) : twice G (roots G U) ≤ 38 := by
  let D := roots G U
  let R := liveLow G U
  have rd : R ⊆ D := filter_subset _ _
  have no : ∀ z ∈ D \ R, inside G D z = 0 := by
    intro z hz
    obtain ⟨zd,zl⟩ := mem_sdiff.mp hz
    exact Nat.eq_zero_of_not_pos (fun t => zl (mem_filter.mpr ⟨zd,t⟩))
  have z : twice G (D \ R) = 0 := by
    apply sum_eq_zero
    intro x hx
    exact Nat.eq_zero_of_le_zero (le_trans (inside_mono G sdiff_subset x) (no x hx).le)
  have e := walk_split G rd (fun x hx =>
    Nat.eq_zero_of_le_zero (le_trans (inside_mono G rd x) (no x hx).le))
  rw [z,add_zero] at e
  change twice G D ≤ 38
  rw [e]
  obtain ⟨_,_,_,M,_,mc,m,z'⟩ := mark_data G h hn n b edges s
  exact mark_bound G m ((card_le_card (show R ∩ M ⊆ M from inter_subset_right)).trans mc.le) z'

def Incident16 (U L : Finset V) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, G.Adj x y → ∃ B, Fan G U B ∧ x ∈ B ∧ y ∈ B

lemma boxed16 {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {C S : Finset V} (closed : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → x ∈ C) :
    twice G S ≤ twice G C := by
  have z : ∀ x ∈ S \ (S ∩ C), inside G S x = 0 := by
    intro x hx
    obtain ⟨xs,xc⟩ := mem_sdiff.mp hx
    by_contra bad
    obtain ⟨y,ys,xy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
    exact xc (mem_inter.mpr ⟨xs,closed x xs y ys xy⟩)
  have max := twice_mono G (show S ∩ C ⊆ C from inter_subset_right)
  have r : twice G (S \ (S ∩ C)) = 0 := sum_eq_zero fun x hx =>
    Nat.eq_zero_of_le_zero ((inside_mono G sdiff_subset x).trans (z _ hx).le)
  have e := walk_split G (show S ∩ C ⊆ S from inter_subset_left) (fun x hx =>
    Nat.eq_zero_of_le_zero ((inside_mono G inter_subset_left x).trans (z _ hx).le))
  omega

section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def NoTwins (E P : Finset V) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, G.Adj x y →
    (∀ z ∈ E, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z)) → False

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable [Fintype V]
lemma five_active {U T P R I : Finset V}
    (f : Fan G U T) (nt : NoTwins G (U \ T) P)
    (sub : R ⊆ P ∪ T) (ru : R ⊆ roots G U) (tr : T ⊆ R)
    (m : MarkGraph G R I) (ic : I.card ≤ 5) (empty : twice G (R \ I) = 0)
    (many : 36 ≤ twice G R) : I.card = 5 := by
  have full : across G I R ≤ I.card*5 := ten_sum m.deg
  have one := sum_le_sum m.hits
  rw [sum_const,smul_eq_mul,mul_one] at one
  change I.card ≤ twice G I at one
  have e := twice_diff G m.sub
  by_contra bad
  have four : I.card = 4 := by omega
  have reg : ∀ x ∈ I, inside G I x = 1 ∧ inside G R x = 5 := by
    intro x hx
    have l := m.hits x hx
    have r := m.deg x hx
    have q := sum_le_sum (show ∀ y ∈ I.erase x, 1 ≤ inside G I y from
      fun _ t => m.hits _ (mem_erase.mp t).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx] at q
    have u := ten_sum (show ∀ y ∈ I.erase x, inside G R y ≤ 5 from
      fun _ t => m.deg _ (mem_erase.mp t).2)
    rw [card_erase_of_mem hx] at u
    have a := sum_erase_add I (inside G R) hx
    have b := sum_erase_add I (inside G I) hx
    unfold twice at one e many empty
    unfold across at e full
    omega
  have independent : ∀ x ∈ R \ I, ∀ y ∈ R \ I, ¬ G.Adj x y := by
    intro x hx y hy xy
    have l := single_le_sum (f:=inside G (R \ I)) (fun _ _ => Nat.zero_le _) hx
    have a := (inside_pos G).mpr (show ∃ z ∈ R \ I, G.Adj x z from ⟨y,hy,xy⟩)
    unfold twice at empty
    omega
  obtain ⟨x,hx,xt⟩ := not_subset.mp (show ¬ I ⊆ T from fun t => by
    have := card_le_card t
    have := f.size
    omega)
  obtain ⟨y,hy,le⟩ := shared_links G m hx (by rw [(reg x hx).1];decide) (.inl (reg x hx).2)
  obtain ⟨yi,xy⟩ := mem_filter.mp hy
  have yt : y ∉ T := by
    intro yt
    obtain ⟨u,hu,v,hv,vu⟩ := two_in (show 2 ≤ (T.erase y).card by
      rw [card_erase_of_mem yt,f.size])
    obtain ⟨uy,ut⟩ := mem_erase.mp hu
    obtain ⟨vy,vt⟩ := mem_erase.mp hv
    have away : ∀ z ∈ T, z ≠ y → z ∈ R \ I := by
      intro z zt zy
      exact mem_sdiff.mpr ⟨tr zt,fun zi => xt
        ((adjacent_unique G (reg y yi).1.le zi hx (f.adj _ yt _ zt zy.symm) xy.symm) ▸ zt)⟩
    exact independent v (away v vt vy) u (away u ut uy) (f.adj _ vt _ ut vu)


  have xp := (mem_union.mp (sub (m.sub hx))).resolve_right xt
  have yp := (mem_union.mp (sub (m.sub yi))).resolve_right yt
  have size : ∀ z ∈ I, (links G (R \ I) z).card = 4 := by
    intro z hz
    rw [link_card]
    have u := inside_split G m.sub z
    rw [(reg z hz).1,(reg z hz).2] at u
    omega
  have same := eq_of_subset_of_card_le le (by rw [size _ hx,size _ yi])
  have link : ∀ z ∈ I, links G R z = links G U z := by
    intro z hz
    have l : R ⊆ U := ru.trans (filter_subset _ _)
    apply eq_of_subset_of_card_le (fun _ t => mem_filter.mpr
      ⟨l (mem_filter.mp t).1,(mem_filter.mp t).2⟩)
    change (links G U z).card ≤ (links G R z).card
    rw [link_card,link_card,(reg z hz).2,(mem_filter.mp (ru (m.sub hz))).2]
  apply nt x xp y yp xy
  intro z hz zx zy
  have uz := (mem_sdiff.mp hz).1
  constructor
  · intro xz
    have zr := (mem_filter.mp (show z ∈ links G R x by
      rw [link x hx];exact mem_filter.mpr ⟨uz,xz⟩)).1
    have zi : z ∉ I := fun h => zy (adjacent_unique G (reg x hx).1.le h yi xz xy)
    exact (mem_filter.mp (le (mem_filter.mpr ⟨mem_sdiff.mpr ⟨zr,zi⟩,xz⟩))).2
  · intro yz
    have zr := (mem_filter.mp (show z ∈ links G R y by
      rw [link y yi];exact mem_filter.mpr ⟨uz,yz⟩)).1
    have zi : z ∉ I := fun h => zx (adjacent_unique G (reg y yi).1.le h hx yz xy.symm)
    exact (mem_filter.mp (same.ge (mem_filter.mpr ⟨mem_sdiff.mpr ⟨zr,zi⟩,yz⟩))).2

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
structure FlowData (M X B : Finset V) : Prop where
  size : M.card = 5
  touch : ∀ x ∈ X, 2 ≤ inside G M x
  strong : ∀ i ∈ M, 1 ≤ inside G M i
  cost : ∀ i ∈ M, inside G M i + inside G X i + inside G B i ≤ 5
  cap : ∀ x ∈ X, inside G B x ≤ 2
  shared : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ i ∈ M, G.Adj x i → G.Adj y i →
    inside G B x + inside G B y ≤ 2
  tight : ∀ x ∈ X, inside G B x = 2 → ∀ i ∈ M, G.Adj x i → inside G B i = 0

lemma flow_sum {M X B : Finset V} (f : FlowData G M X B)
    {Z S : Finset V} (z : Z = X.filter (fun x => inside G B x = 0))
    (s : S = X.filter (fun x => inside G B x = 2)) :
    across G X B + Z.card = X.card + S.card ∧
    twice G M + across G M X + across G M B ≤ 25 ∧ 6 ≤ twice G M := by
  have eq : ∀ x ∈ X, inside G B x + (if inside G B x = 0 then 1 else 0) =
      1 + (if inside G B x = 2 then 1 else 0) := by
    intro x hx
    have := f.cap x hx
    split_ifs <;> omega
  have t := sum_congr rfl eq
  rw [sum_add_distrib,sum_add_distrib,sum_boole,sum_boole,Nat.cast_id,Nat.cast_id,
    sum_const,smul_eq_mul,mul_one,← z,← s] at t
  have cap := sum_le_sum f.cost
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,f.size] at cap
  have u := sum_le_sum f.strong
  rw [sum_const,smul_eq_mul,f.size] at u
  obtain ⟨k,hk⟩ := twice_even G M
  unfold twice at hk
  exact ⟨t,cap,by unfold twice;omega⟩

lemma flow_double {M X B : Finset V} (f : FlowData G M X B)
    {Z S : Finset V} (z : Z = X.filter (fun x => inside G B x = 0))
    (s : S = X.filter (fun x => inside G B x = 2)) :
    S.card ≤ 2 ∧ (2 ≤ S.card → X.card ≤ Z.card + 2) := by
  have sub : S ⊆ X := by rw [s];exact filter_subset _ _
  have deg : ∀ i ∈ M, inside G S i ≤ 1 := by
    intro i hi
    by_contra! bad
    obtain ⟨x,hx,y,hy,yx⟩ := two_in (show 2 ≤ (links G S i).card by rw [link_card];omega)
    obtain ⟨xs,ix⟩ := mem_filter.mp hx
    obtain ⟨ys,iy⟩ := mem_filter.mp hy
    have u := f.shared y (sub ys) x (sub xs) yx i hi iy.symm ix.symm
    rw [s] at xs ys
    rw [(mem_filter.mp xs).2,(mem_filter.mp ys).2] at u
    omega
  have many := sum_le_sum (show ∀ x ∈ S, 2 ≤ inside G M x from fun _ h => f.touch _ (sub h))
  rw [sum_const,smul_eq_mul] at many
  change S.card*2 ≤ across G S M at many
  rw [across_sym G S M] at many
  have t : across G M S ≤ M.card*1 := ten_sum deg
  have mc := f.size
  refine ⟨by omega,?_⟩
  intro big
  have s' : X \ Z ⊆ S := by
    intro x hx
    obtain ⟨xx,xz⟩ := mem_sdiff.mp hx
    rw [z] at xz
    have nx : inside G B x ≠ 0 := fun h => xz (mem_filter.mpr ⟨xx,h⟩)
    by_contra xs
    have lim : ∀ i ∈ M, inside G S i + (if G.Adj x i then 1 else 0) ≤ 1 := by
      intro i hi
      have d := deg i hi
      split
      · rename_i xi
        by_contra! high
        obtain ⟨y,ys,iy⟩ := (inside_pos G).mp (show 0 < inside G S i by omega)
        have b := f.shared x xx y (sub ys) (fun h => xs (h.symm ▸ ys)) i hi xi iy.symm
        rw [s] at ys
        rw [(mem_filter.mp ys).2] at b
        omega
      · omega
    have u := sum_le_sum lim
    rw [sum_add_distrib,sum_const,smul_eq_mul] at u
    change across G M S + inside G M x ≤ _ at u
    have := f.touch x xx
    omega
  have u := card_le_card s'
  have c := card_sdiff_add_card_inter X Z
  have l := card_le_card (show X ∩ Z ⊆ Z from inter_subset_right)
  omega

lemma flow_single {M X B : Finset V} (f : FlowData G M X B)
    {Z S : Finset V} (z : Z = X.filter (fun x => inside G B x = 0))
    (s : S = X.filter (fun x => inside G B x = 2)) (big : 1 ≤ S.card) :
    twice G M + 2*across G M X + 2*across G M B ≤ 36 + 4*Z.card := by
  obtain ⟨x,hx⟩ := card_pos.mp big
  rw [s] at hx
  obtain ⟨xx,dx⟩ := mem_filter.mp hx
  obtain ⟨i,hi,j,hj,ji⟩ := two_in (show 2 ≤ (links G M x).card by
    rw [link_card];exact f.touch x xx)
  obtain ⟨im,xi⟩ := mem_filter.mp hi
  obtain ⟨jm,xj⟩ := mem_filter.mp hj
  have lim : ∀ k ∈ M, G.Adj x k → inside G X k ≤ Z.card+1 := by
    intro k km xk
    have l : links G X k ⊆ insert x Z := by
      intro v hv
      obtain ⟨vx,kv⟩ := mem_filter.mp hv
      by_cases eq : v = x
      · exact mem_insert.mpr (.inl eq)
      have t := f.shared v vx x xx eq k km kv.symm xk
      rw [z]
      exact mem_insert_of_mem (mem_filter.mpr ⟨vx,by omega⟩)
    have a := (card_le_card l).trans (card_insert_le _ _)
    rw [link_card] at a
    exact a
  have b1 := f.tight x xx dx i im xi
  have b2 := f.tight x xx dx j jm xj
  have l1 := lim i im xi
  have l2 := lim j jm xj
  let P : Finset V := {i,j}
  have pc : P.card = 2 := by simp [P,ji.symm]
  have pm : P ⊆ M := by simp [Finset.subset_iff,P,im,jm]
  have pcap := twice_cap G P
  rw [pc] at pcap
  have cost := ten_sum (show ∀ k ∈ M \ P,
      inside G M k + inside G X k + inside G B k ≤ 5 from
    fun _ q => f.cost _ (mem_sdiff.mp q).1)
  rw [sum_add_distrib,sum_add_distrib,card_sdiff_of_subset pm,pc,f.size] at cost
  change across G (M \ P) M + across G (M \ P) X + across G (M \ P) B ≤ _ at cost
  have parts : ∀ A : Finset V, across G M A = across G (M \ P) A + inside G A i + inside G A j := by
    intro A
    have r := across_diff G pm A
    rw [across_sym G A M,across_sym G A P,across_sym G A (M \ P)] at r
    have p : across G P A = inside G A i + inside G A j := by simp [across,P,ji.symm]
    omega
  have u := twice_diff G pm
  have h : across G P M = inside G M i + inside G M j := by simp [across,P,ji.symm]
  have t := parts M
  change twice G M = _ at t
  have a := parts X
  have b := parts B
  omega

end
lemma flow_impossible {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M X B : Finset V} (f : FlowData G M X B)
    (many : 6 ≤ X.card)
    (low : twice G M + 2*across G M X ≤ 38)
    (budget : 18 + 6*X.card ≤ twice G M + 2*across G M X +
      2*across G M B + 2*across G X B)
    (rotation : X.card = 6 → twice G M + 2*across G M X +
      2*across G M B + 2*across G X B ≤ 56 →
      ∀ x ∈ X, 0 < inside G B x → 5 ≤ inside G M x + inside G B x) : False := by
  let Z := X.filter (fun x => inside G B x = 0)
  let S := X.filter (fun x => inside G B x = 2)
  obtain ⟨p,q,d⟩ := flow_sum G f (Z:=Z) (S:=S) rfl rfl
  obtain ⟨s,t⟩ := flow_double G f (Z:=Z) (S:=S) rfl rfl
  have u := flow_single G f (Z:=Z) (S:=S) rfl rfl
  have ls : S.card ≤ 1 := by omega
  have xc : X.card = 6 := by omega
  have good := rotation xc (by omega)
  have point : ∀ x ∈ X, 5 ≤ inside G M x + inside G B x + (if inside G B x = 0 then 3 else 0) := by
    intro x hx
    have a := f.touch x hx
    have b := good x hx
    split <;> omega
  have l := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul] at l
  change X.card * 5 ≤ across G X M + across G X B + Z.card*3 at l
  rw [across_sym G X M] at l
  omega

lemma fan_live {U T : Finset V} (f : Fan G U T) : T ⊆ liveLow G U := by
  intro x xt
  have tl : T ⊆ roots G U := fun _ a => mem_filter.mpr ⟨f.sub a,f.low _ a⟩
  have d := inside_mono G tl x
  rw [fan_pair_deg G f x xt] at d
  exact mem_filter.mpr ⟨tl xt,by omega⟩

section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def PrefixSparse (R : Finset V) : Prop :=
  ∀ S ⊆ R, 4 ≤ S.card → ∃ x ∈ S, inside G S x ≤ 2

lemma prefix_sparse {R : Finset V} (sp : PrefixSparse G R)
    (S : Finset V) (sr : S ⊆ R) (c : 3 ≤ S.card) :
    twice G S + 6 ≤ 4*S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hi : 4 ≤ S.card
    · obtain ⟨x,xs,dx⟩ := sp S sr hi
      have sz := card_erase_of_mem xs
      have := ih _ (erase_ssubset xs) ((erase_subset _ _).trans sr) (by omega)
      have := (delete_data G xs).2
      omega
    have := twice_cap G S
    rw [show S.card = 3 by omega] at this
    omega
lemma small_three {R I K : Finset V} (m : MarkGraph G R I) (sp : PrefixSparse G R) (ki : K ⊆ I) (kc : K.card = 3)
    (closed : ∀ x ∈ K, ∀ y ∈ I, G.Adj x y → y ∈ K)
    (dense : 20 + twice G K ≤ 2 * across G K R) : False := by
  have eq : ∀ x ∈ K, links G I x = links G K x := by
    intro x hx
    ext y
    simp only [links,mem_filter]
    exact ⟨fun h => ⟨closed x hx y h.1 h.2,h.2⟩,fun h => ⟨ki h.1,h.2⟩⟩
  have dd : ∀ x ∈ K, inside G I x = inside G K x := by
    intro x hx
    rw [← link_card,eq x hx,link_card]
  have sum := sum_le_sum (show ∀ z ∈ K, 1 ≤ inside G K z from
    fun z hz => by rw [← dd z hz];exact m.hits z (ki hz))
  rw [sum_const,smul_eq_mul,kc] at sum
  obtain ⟨k,hk⟩ := twice_even G K
  change 3 * 1 ≤ twice G K at sum
  obtain ⟨x,hx,fx⟩ : ∃ x ∈ K, inside G R x = 5 := by
    by_contra! no
    have a := ten_sum (show ∀ z ∈ K, inside G R z ≤ 4 from fun z hz =>
      by have := m.deg z (ki hz);have := no z hz;omega)
    rw [kc] at a
    have bound : ∀ z ∈ K, inside G R z ≤ 4 := fun z hz =>
      by have := m.deg z (ki hz);have := no z hz;omega
    change across G K R ≤ 3*4 at a
    have lo : ∀ z ∈ K, 2 ≤ inside G K z := by
      intro z hz
      by_contra! low
      obtain ⟨y,hy,sub⟩ := shared_links G m (ki hz) (by rw [dd z hz];omega)
        (.inr (by rw [dd z hz];omega))
      obtain ⟨yi,zy⟩ := mem_filter.mp hy
      have yk := closed _ hz _ yi zy
      have b := card_le_card sub
      rw [link_card,link_card] at b
      have u := inside_split G m.sub z
      have v := inside_split G m.sub y
      have yz := bound y yk
      have dz : inside G R z = 4 := by
        by_contra! ne
        have g := sum_lt_sum bound ⟨z,hz,lt_of_le_of_ne (bound z hz) ne⟩
        rw [sum_const,smul_eq_mul,kc] at g
        change across G K R < 3*4 at g
        omega
      have di := dd z hz
      have dy : inside G I y ≤ 1 := by omega
      obtain ⟨w,hw,wz,wy,all⟩ := three_other kc hz yk zy.ne
      obtain ⟨i,ii,wi⟩ := (inside_pos G).mp (m.hits w (ki hw))
      rcases all i (closed _ hw _ ii wi) with rfl|rfl|rfl
      · exact wy (adjacent_unique G (by omega : inside G I i ≤ 1) (ki hw) yi wi.symm zy)
      · exact wz (adjacent_unique G dy (ki hw) (ki hz) wi.symm zy.symm)
      · exact wi.ne rfl
    have dl := sum_le_sum lo
    rw [sum_const,smul_eq_mul,kc] at dl
    change 3*2 ≤ twice G K at dl
    omega
  have d : inside G I x = 2 := by
    have sub : links G I x ⊆ K.erase x := fun _ a =>
      mem_erase.mpr ⟨(mem_filter.mp a).2.ne.symm,(mem_filter.mp ((eq x hx) ▸ a)).1⟩
    have l := card_le_card sub
    rw [card_erase_of_mem hx,kc,link_card] at l
    by_contra ne
    have xl : inside G I x ≤ 1 := by omega
    obtain ⟨y,yi,xy,dy,_⟩ := mark_leaf G m (ki hx) xl fx
    have yk := closed x hx y yi xy
    obtain ⟨z,hz,zx,zy,all⟩ := three_other kc hx yk xy.ne
    obtain ⟨w,wi,zw⟩ := (inside_pos G).mp (m.hits z (ki hz))
    rcases all w (closed z hz w wi zw) with rfl|rfl|rfl
    · exact zy (adjacent_unique G xl (ki hz) yi zw.symm xy)
    · exact zx (adjacent_unique G dy.le (ki hz) (ki hx) zw.symm xy.symm)
    · exact zw.ne rfl
  obtain ⟨y,hy,sub⟩ := shared_links G m (ki hx) d.le (.inl fx)
  obtain ⟨yi,xy⟩ := mem_filter.mp hy
  have yk := closed x hx y yi xy
  let N := links G (R \ I) x
  have nc : N.card = 3 := by
    unfold N
    rw [link_card]
    have := inside_split G m.sub x
    omega
  have all : ∀ w ∈ K, links G (R \ I) w ⊆ N := by
    have yx : ∀ u ∈ R \ I, G.Adj y u → G.Adj x u := by
      intro u hu yu
      obtain ⟨v,hv,vu,_⟩ := m.pair y yi u (mem_filter.mpr ⟨hu,yu⟩)
        u (mem_filter.mpr ⟨hu,yu⟩) (.inr rfl)
      by_cases f : v = x
      · exact f ▸ vu
      have l := card_le_card sub
      rw [link_card,link_card] at l
      have c := inside_split G m.sub y
      have e := m.deg y yi
      have t := inside_split G m.sub x
      have up : inside G I y ≤ 2 := by omega
      have h : inside G I y ≠ 1 := fun b =>
        f (adjacent_unique G b.le (mem_filter.mp hv).1 (ki hx) (mem_filter.mp hv).2 xy.symm)
      have := m.hits y yi
      have same : N = links G (R \ I) y := eq_of_subset_of_card_le sub (by rw [nc,link_card];omega)
      exact (mem_filter.mp (show u ∈ N by rw [same];exact mem_filter.mpr ⟨hu,yu⟩)).2
    intro w hw u hu
    obtain ⟨ud,wu⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨ud,?_⟩
    by_cases wx : w = x
    · exact wx ▸ wu
    by_cases wy : w = y
    · exact yx _ ud (wy ▸ wu)
    obtain ⟨v,hv,vu,_⟩ := m.pair w (ki hw) u hu u hu (.inr rfl)
    have vw := (mem_filter.mp hv).2.ne.symm
    obtain ⟨z,hz,zx,zy,zall⟩ := three_other kc hx yk xy.ne
    have wz := ((zall w hw).resolve_left wx).resolve_left wy
    rcases zall v (closed w hw v (mem_filter.mp hv).1 (mem_filter.mp hv).2) with e|e|e
    · exact e ▸ vu
    · exact yx _ ud (e ▸ vu)
    · exact (vw (e.trans wz.symm)).elim
  have nr : N ⊆ R \ I := filter_subset _ _
  have kr := ki.trans m.sub
  have dis : Disjoint K N := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (nr b)).2 (ki a)
  have size : (K ∪ N).card = 6 := by rw [card_union_of_disjoint dis,kc,nc]
  have cap := prefix_sparse G sp (K ∪ N) (union_subset kr (nr.trans sdiff_subset)) (by omega)
  have bound : across G K R ≤ across G K N + twice G K := by
    rw [across,across,twice,← sum_add_distrib]
    apply sum_le_sum
    intro w hw
    rw [inside_split G m.sub w,dd w hw]
    apply Nat.add_le_add_right
    rw [← link_card,← link_card]
    exact card_le_card fun u hu => mem_filter.mpr
      ⟨all w hw hu,(mem_filter.mp hu).2⟩
  rw [twice_union G dis] at cap
  omega

lemma mark_three {R I : Finset V} (m : MarkGraph G R I) (sp : PrefixSparse G R)
    (five : I.card = 5) (none : twice G (R \ I) = 0) (e : twice G R = 38) :
    ∀ x ∈ I, inside G (R \ I) x ≤ 3 := by
  intro x hx
  have p := m.deg x hx
  have t := inside_split G m.sub x
  have one := m.hits x hx
  by_contra! bad
  have dx : inside G I x ≤ 1 := by omega
  have fx : inside G R x = 5 := by omega
  have count := twice_diff G m.sub
  obtain ⟨y,yi,xy,dy,fy⟩ := mark_leaf G m hx dx fx
  let K := (I.erase x).erase y
  have yi' := mem_erase.mpr ⟨xy.ne.symm,yi⟩
  have kc : K.card = 3 := by
    unfold K
    rw [card_erase_of_mem yi',card_erase_of_mem hx,five]
  have ki : K ⊆ I := (erase_subset _ _).trans (erase_subset _ _)
  have cl : ∀ z ∈ K, ∀ w ∈ I, G.Adj z w → w ∈ K := by
    intro z hz w hw zw
    obtain ⟨zy,z'⟩ := mem_erase.mp hz
    have zx := (mem_erase.mp z').1
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,hw⟩⟩
    · rintro rfl
      exact zx (adjacent_unique G dy.le (ki hz) hx zw.symm xy.symm)
    · rintro rfl
      exact zy (adjacent_unique G dx (ki hz) yi zw.symm xy)
  apply small_three G m sp ki kc cl
  have c : twice G K ≤ across G K I :=
    sum_le_sum (fun z _ => inside_mono G ki z)
  have e : ∀ S, across G K S + inside G S y + inside G S x = across G I S := by
    intro S
    unfold across K
    rw [sum_erase_add _ _ yi',sum_erase_add _ _ hx]
  have a := e R
  have b := e I
  change _ + _ + _ = twice G I at b
  have l := m.hits x hx
  omega

lemma mark_fours {R I : Finset V} (m : MarkGraph G R I) (sp : PrefixSparse G R)
    (five : I.card = 5) (none : twice G (R \ I) = 0) (e : twice G R = 38) :
    ∃ C ⊆ I, C.card = 4 ∧ (∀ z ∈ C, inside G (R \ I) z = 3) ∧
      (∀ z ∈ I \ C, inside G (R \ I) z ≤ 2) ∧
      ∀ z ∈ C, ∃ y ∈ C, G.Adj z y ∧ links G (R \ I) z = links G (R \ I) y := by
  let N := links G (R \ I)
  let C := I.filter fun z => inside G (R \ I) z = 3
  have ci : C ⊆ I := filter_subset _ _
  have nc : ∀ z ∈ C, inside G (R \ I) z = 3 := fun _ a => (mem_filter.mp a).2
  have cap := mark_three G m sp five none e
  have out : ∀ z ∈ I \ C, inside G (R \ I) z ≤ 2 := by
    intro z hz
    obtain ⟨zi,zc⟩ := mem_sdiff.mp hz
    have ne : inside G (R \ I) z ≠ 3 := fun a => zc (mem_filter.mpr ⟨zi,a⟩)
    have := cap z zi
    omega
  have partner : ∀ z ∈ C, ∃ y ∈ C, G.Adj z y ∧ N z = N y := by
    intro z hz
    have a := nc z hz
    have b := m.deg z (ci hz)
    have d := inside_split G m.sub z
    obtain ⟨y,hy,sub⟩ := shared_links G m (ci hz) (by omega) (by omega)
    obtain ⟨yi,zy⟩ := mem_filter.mp hy
    have k := card_le_card sub
    rw [link_card,link_card] at k
    have := cap y yi
    exact ⟨y,mem_filter.mpr ⟨yi,by omega⟩,zy,eq_of_subset_of_card_le sub (by rw [link_card,link_card];omega)⟩
  refine ⟨C,ci,?_,nc,out,partner⟩
  let F : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ N x = N y
    symm := ⟨fun x y h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩ }
  have each : ∀ x ∈ C, inside F C x = 1 := by
    intro x hx
    obtain ⟨y,hy,xy,eq⟩ := partner x hx
    have yi := ci hy
    have nz : (N x).card = 3 := by unfold N;rw [link_card,nc x hx]
    rw [← link_card]
    refine card_eq_one.mpr ⟨y,?_⟩
    ext z
    rw [mem_singleton]
    refine ⟨?_,fun e => e.symm ▸ mem_filter.mpr ⟨hy,show F.Adj x y from ⟨xy,eq⟩⟩⟩
    intro hz
    obtain ⟨zc,xz⟩ := mem_filter.mp hz
    have zi := ci zc
    have xi := ci hx
    by_contra! ne
    change z ≠ y at ne
    have zx := xz.1.ne.symm
    let K : Finset V := {x,y,z}
    have ki : K ⊆ I := by simp [Finset.subset_iff,K,xi,yi,zi]
    have kc : K.card = 3 := by simp [K,xy.ne,xz.1.ne,ne.symm]
    apply mark_triple G m ki (show N x ⊆ R \ I from filter_subset _ _) kc nz
    · have p : ∀ w ∈ K, (if w = x then 2 else 1) ≤ inside G K w := by
        intro w hw
        simp only [K,mem_insert,mem_singleton] at hw
        rcases hw with rfl|rfl|rfl
        · have a : ({y,z} : Finset V) ⊆ links G K w := by
            simp [Finset.subset_iff,links,K,xy,xz.1]
          have l := card_le_card a
          rw [link_card] at l
          simpa [ne.symm] using l
        · simp only [if_neg xy.ne.symm]
          exact (inside_pos G).mpr ⟨x,by simp [K],xy.symm⟩
        · simp only [if_neg zx]
          exact (inside_pos G).mpr ⟨x,by simp [K],xz.1.symm⟩
      have a := sum_le_sum p
      unfold twice
      simpa [K,xy.ne,xz.1.ne,ne.symm,zx,xy.ne.symm] using a
    · intro w hw
      change N x ⊆ N w
      simp only [K,mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      · exact Subset.rfl
      · exact eq.subset
      · exact xz.2.subset
  obtain ⟨k,hk⟩ := twice_even F C
  rw [twice,ten_uniform each] at hk
  have count := twice_diff G m.sub
  have t := across_diff G m.sub I
  change across G I R = twice G I + _ at t
  have total := across_diff G ci (R \ I)
  rw [across_sym G (R \ I) I,across_sym G (R \ I) C,across_sym G (R \ I) (I \ C)] at total
  have cc : across G C (R \ I) = C.card*3 := ten_uniform nc
  have rem : across G (I \ C) (R \ I) ≤ (I \ C).card*2 := ten_sum out
  rw [card_sdiff_of_subset ci] at rem
  have mx : across G I R ≤ I.card*5 := ten_sum m.deg
  have := card_le_card ci
  omega

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma mark_share_false {R I N : Finset V} (sp : PrefixSparse G R)
    (ir : I ⊆ R) (nr : N ⊆ R \ I) (p : 1 ≤ N.card)
    {y i j : V} (yi : y ∈ I) (ii : i ∈ I) (ji : j ∈ I)
    (jy : j ≠ y) (iy : G.Adj i y) (ij : G.Adj i j)
    (all : N.card = 1 → G.Adj y j)
    (yn : ∀ x ∈ N, G.Adj y x) (ni : ∀ x ∈ N, G.Adj i x)
    (nj : ∀ x ∈ N, G.Adj j x) : False := by
  let K : Finset V := {i,y,j}
  have ki : K ⊆ I := by simp [Finset.subset_iff,K,yi,ii,ji]
  have kc : K.card = 3 := by simp [K,iy.ne,ij.ne,jy.symm]
  have dis : Disjoint K N := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (nr b)).2 (ki a)
  have c := card_union_of_disjoint dis
  have cap := prefix_sparse G sp (K ∪ N) (union_subset (ki.trans ir) (nr.trans sdiff_subset)) (by omega)
  have edges : across G K N = 3*N.card := by
    rw [across,ten_uniform (show ∀ z ∈ K, inside G N z = N.card by
      intro z hz
      apply inside_universal G
      intro x hx
      simp only [K,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact (ni x hx).symm
      · exact (yn x hx).symm
      · exact (nj x hx).symm),kc]
  rw [twice_union G dis,edges] at cap
  have yi' := iy.symm
  have ji' := ij.symm
  by_cases t : N.card = 1
  · have yj := all t
    have jy' := yj.symm
    have u : twice G K = 6 := by
      simp [-sum_boole,twice,inside,K,iy.ne,ij.ne,jy.symm,iy,ij,yi',ji',yj,jy']
    omega
  have u : 4 ≤ twice G K := by
    simp [-sum_boole,twice,inside,K,iy.ne,ij.ne,jy.symm,iy,ij,yi',ji']
    omega
  omega

lemma mark_complete {R I : Finset V} (m : MarkGraph G R I) (sp : PrefixSparse G R)
    (five : I.card = 5) (none : twice G (R \ I) = 0) (e : twice G R = 38) : False := by
  obtain ⟨C,ci,cc,deg,rest,pair⟩ := mark_fours G m sp five none e
  obtain ⟨y,ys⟩ := card_eq_one.mp (show (I \ C).card = 1 by rw [card_sdiff_of_subset ci,five,cc])
  have yr : y ∈ I \ C := ys.symm ▸ mem_singleton_self y
  obtain ⟨yi,yc⟩ := mem_sdiff.mp yr
  have other : ∀ z ∈ I, z ≠ y → z ∈ C := by
    intro z zi zy
    by_contra bad
    have t : z ∈ I \ C := mem_sdiff.mpr ⟨zi,bad⟩
    rw [ys] at t
    exact zy (mem_singleton.mp t)
  let N := links G (R \ I) y
  have nr : N ⊆ R \ I := filter_subset _ _
  have nc : N.card = inside G (R \ I) y := link_card G _ _
  have p := rest y yr
  have t := across_diff G ci I
  rw [ys,across_sym G I C,across_sym G I {y},show across G {y} I = inside G I y by simp [across]] at t
  change twice G I = _ at t
  have u := across_diff G ci (R \ I)
  rw [ys,across_sym G (R \ I) I,across_sym G (R \ I) C,across_sym G (R \ I) {y},
    show across G {y} (R \ I) = inside G (R \ I) y by simp [across]] at u
  have w : across G C (R \ I) = C.card*3 := ten_uniform deg
  have v := twice_diff G m.sub
  have q := across_diff G m.sub I
  change across G I R = twice G I + _ at q
  have lim : ∀ z ∈ C, inside G I z ≤ 2 := by
    intro z zc
    have := deg _ zc
    have := m.deg z (ci zc)
    have := inside_split G m.sub z
    omega
  have top : across G C I ≤ C.card*2 := ten_sum lim
  have lo := m.deg y yi
  have diff := inside_split G m.sub y
  have ydegree : inside G C y = inside G I y := by
    have h := inside_split G ci y
    rw [ys,show inside G {y} y = 0 by simp [inside]] at h
    omega
  have cy := inside_card G C y
  have pos : 1 ≤ N.card := by omega
  have miss : ∀ i ∈ C, G.Adj y i → ¬ N ⊆ links G (R \ I) i := by
    intro i ic yj sub
    obtain ⟨j,jc,ij,eq⟩ := pair _ ic
    apply mark_share_false G sp m.sub nr pos yi (ci ic) (ci jc)
      (fun a => yc (a ▸ jc)) yj.symm ij
    · intro one
      exact all_links G (by omega : inside G C y = C.card) j jc
    · exact fun _ a => (mem_filter.mp a).2
    · exact fun _ a => (mem_filter.mp (sub a)).2
    · rw [eq] at sub
      exact fun _ a => (mem_filter.mp (sub a)).2
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨i,hi,ix,_⟩ := m.pair y yi x hx x hx (.inr rfl)
  obtain ⟨ii,yadj⟩ := mem_filter.mp hi
  have ic := other _ ii yadj.ne.symm
  obtain ⟨z,hz,no⟩ := not_subset.mp (miss _ ic yadj)
  have zx : z ≠ x := by
    rintro rfl
    exact no (mem_filter.mpr ⟨nr hx,ix⟩)
  have zn : ({x,z} : Finset V) ⊆ N := by simp [Finset.subset_iff,hx,hz]
  have zz : ({x,z} : Finset V).card = 2 := by simp [zx.symm]
  have := card_le_card zn
  have eq : N = {x,z} := (eq_of_subset_of_card_le zn (by omega)).symm
  have n2 : N.card = 2 := by omega
  have noFull : inside G R y ≠ 5 := by
    intro full
    obtain ⟨j,hj,jx,jz⟩ := m.pair y yi x hx z hz (.inl full)
    obtain ⟨ji,yj⟩ := mem_filter.mp hj
    apply miss _ (other _ ji yj.ne.symm) yj
    intro l hl
    refine mem_filter.mpr ⟨nr hl,?_⟩
    rw [eq] at hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact jx
    · exact jz
  have reg : ∀ z ∈ C, inside G I z = 2 := by
    intro z h
    by_contra ne
    have l := sum_lt_sum lim ⟨z,h,lt_of_le_of_ne (lim z h) ne⟩
    rw [sum_const,smul_eq_mul] at l
    change across G C I < _ at l
    omega
  have ext : ∀ w ∈ N, 2 ≤ inside G C w := by
    intro a ha
    obtain ⟨b,hb,ba,_⟩ := m.pair y yi a ha a ha (.inr rfl)
    obtain ⟨bi,yb⟩ := mem_filter.mp hb
    have bc := other _ bi yb.ne.symm
    obtain ⟨d,dc,bd,eq'⟩ := pair _ bc
    have da : a ∈ links G (R \ I) d := eq' ▸ (show a ∈ links G (R \ I) b from mem_filter.mpr ⟨nr ha,ba⟩)
    by_contra! le
    exact bd.ne (adjacent_unique G (by omega : inside G C a ≤ 1) bc dc ba.symm (mem_filter.mp da).2.symm)
  obtain ⟨j,jc,ij,same⟩ := pair _ ic
  have avoid : ∀ a ∈ C, ¬G.Adj a z → G.Adj a x := by
    intro a ac az
    have iz : ¬G.Adj i z := fun t => no (mem_filter.mpr ⟨nr hz,t⟩)
    have jz : ¬G.Adj j z := fun t => no (same.symm ▸ (show z ∈ links G (R \ I) j from mem_filter.mpr ⟨nr hz,t⟩))
    have sub : links G C z ⊆ (C.erase i).erase j := fun _ a =>
      mem_erase.mpr ⟨fun e => jz (e ▸ (mem_filter.mp a).2.symm),
        mem_erase.mpr ⟨fun e => iz (e ▸ (mem_filter.mp a).2.symm),(mem_filter.mp a).1⟩⟩
    have all := eq_of_subset_of_card_le sub (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ij.ne.symm,jc⟩),card_erase_of_mem ic,cc,link_card]
      exact ext _ hz)
    by_cases ai : a = i
    · exact ai.symm ▸ ix
    by_cases aj : a = j
    · subst a
      exact (mem_filter.mp (show x ∈ links G (R \ I) j from same ▸
        (show x ∈ links G (R \ I) i from mem_filter.mpr ⟨nr hx,ix⟩))).2
    have f : a ∈ links G C z := all.symm ▸ mem_erase.mpr ⟨aj,mem_erase.mpr ⟨ai,ac⟩⟩
    exact (az (mem_filter.mp f).2.symm).elim
  let S := I ∪ N
  have dis : Disjoint I N := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (nr b)).2 a
  have sc : S.card = 7 := by unfold S;rw [card_union_of_disjoint dis,five,n2]
  obtain ⟨w,ws,dw⟩ := sp S (union_subset m.sub (nr.trans sdiff_subset)) (by omega)
  have sw := inside_split G (show I ⊆ S from subset_union_left) w
  rw [show S \ I = N by ext a;have u : a ∈ N → a ∉ I := fun q => (mem_sdiff.mp (nr q)).2;simp [S];tauto] at sw
  rcases mem_union.mp ws with wi|wn
  · by_cases wy : w = y
    · subst w
      have := inside_universal G (S:=N) (x:=y) (fun _ t => (mem_filter.mp t).2.symm)
      omega
    have wc := other _ wi wy
    have := reg w wc
    have t : 0 < inside G N w := by
      by_cases wz : G.Adj w z
      · exact (inside_pos G).mpr ⟨z,hz,wz⟩
      exact (inside_pos G).mpr ⟨x,hx,avoid w wc wz⟩
    omega
  · have l := inside_split G ci w
    rw [ys,show inside G {y} w = 1 by simp [-sum_boole,inside,(mem_filter.mp wn).2.symm]] at l
    have := ext w wn
    omega

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def FinalThree (E P : Finset V) : Prop :=
  ∀ Z ⊆ P, Z.Nonempty → ∃ z ∈ Z, 3 ≤ inside G (E \ Z) z

lemma ordered_peel {E : Finset V} (w : Weak G E) (k : ℕ) (size : k ≤ E.card) :
    ∃ P, P.card = k ∧ Peel G E P ∧ PeelCapacity G E P ∧
      (twice G E = twice G (E \ P) + 6*k → FinalThree G E P ∧ NoTwins G E P) := by
  induction k generalizing E with
  | zero =>
    obtain ⟨P,p,q,r⟩ := peel_with_capacity G w 0 (Nat.zero_le _)
    refine ⟨P,p,q,r,fun _ => ⟨?_,?_⟩⟩
    · intro Z zp ne
      have := card_le_card zp
      have := card_pos.mpr ne
      omega
    · intro x hx
      rw [card_eq_zero.mp p] at hx
      exact (notMem_empty _ hx).elim
  | succ k ih =>
    obtain ⟨x,hx,dx⟩ := weak_point G w (card_pos.mp (by omega))
    have next : Weak G (E.erase x) := fun a => w (strong_mono G a (erase_subset _ _))
    obtain ⟨P,pc,p,cap,ok⟩ := ih next (by rw [card_erase_of_mem hx];omega)
    have nx : x ∉ P := fun a => notMem_erase x E (p.sub a)
    have sz := card_insert_of_notMem nx
    have eq : E \ insert x P = E.erase x \ P := by ext; simp;tauto
    have e := (delete_data G hx).2
    have dd := inside_erase G hx x
    simp at dd
    refine ⟨insert x P,by omega,⟨?_,?_,?_⟩,capacity_step G hx (by omega) p.sub cap,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|h'
      · exact hx
      · exact (mem_erase.mp (p.sub h')).2
    · rw [eq]
      have := p.cap
      omega
    · rw [eq]
      intro z hz
      rcases mem_insert.mp hz with rfl|h'
      · exact le_trans (inside_mono G (show E.erase z \ P ⊆ E from
          fun _ a => (mem_erase.mp (mem_sdiff.mp a).1).2) z) (by omega)
      · exact p.ends _ h'
    intro exactE
    rw [eq] at exactE
    have lim := p.cap
    obtain ⟨last,nt⟩ := ok (by omega)
    have first : inside G (E.erase x) x = 3 := by omega
    constructor
    · intro Z zp ne
      by_cases left : (Z.erase x).Nonempty
      · obtain ⟨z,ze,dz⟩ := last (Z.erase x) (by
          intro v hv
          exact (mem_insert.mp (zp (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1) left
        refine ⟨z,(mem_erase.mp ze).2,dz.trans (inside_mono G ?_ _)⟩
        intro i hi
        obtain ⟨ie,iz⟩ := mem_sdiff.mp hi
        exact mem_sdiff.mpr ⟨(mem_erase.mp ie).2,fun a =>
          iz (mem_erase.mpr ⟨(mem_erase.mp ie).1,a⟩)⟩
      obtain ⟨z,zz⟩ := ne
      have all : ∀ v ∈ Z, v = x := fun v a => by
        by_contra no
        exact left ⟨v,mem_erase.mpr ⟨no,a⟩⟩
      refine ⟨z,zz,?_⟩
      rw [all z zz]
      exact first.ge.trans (inside_mono G (fun i hi => mem_sdiff.mpr
        ⟨(mem_erase.mp hi).2,fun a => (mem_erase.mp hi).1 (all i a)⟩) x)
    · have sep : ∀ y ∈ P, G.Adj x y →
          (∀ z ∈ E, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z)) → False := by
        intro y yp xy same
        have hy := p.sub yp
        obtain ⟨z,zs,dz⟩ := last {y} (singleton_subset_iff.mpr yp) (singleton_nonempty y)
        have zy := mem_singleton.mp zs
        subst z
        have b := dz.trans (inside_mono G sdiff_subset y)
        have sub : links G (E.erase x) y ⊆ (links G (E.erase x) x).erase y := by
          intro v hv
          obtain ⟨ve,yv⟩ := mem_filter.mp hv
          obtain ⟨vx,vu⟩ := mem_erase.mp ve
          exact mem_erase.mpr ⟨yv.ne.symm,mem_filter.mpr ⟨ve,(same v vu vx yv.ne.symm).mpr yv⟩⟩
        have le := card_le_card sub
        rw [card_erase_of_mem (show y ∈ links G (E.erase x) x from mem_filter.mpr ⟨hy,xy⟩),link_card,link_card] at le
        omega
      intro u hu v hv uv same
      rcases mem_insert.mp hu with rfl|up
      · exact sep v ((mem_insert.mp hv).resolve_left uv.ne.symm) uv same
      rcases mem_insert.mp hv with rfl|vp
      · exact sep u up uv.symm (fun z hz zv zu => (same z hz zu zv).symm)
      exact nt u up v vp uv (fun z hz => same z (mem_erase.mp hz).2)

end
lemma ordered_sparse {U T P R : Finset V}
    (f : Fan G U T) (last : FinalThree G (U \ T) P)
    (sub : R ⊆ P ∪ T) (low : R ⊆ roots G U) :
    PrefixSparse G R := by
  intro S sr sc
  have st : ¬ S ⊆ T := fun a => by have := card_le_card a;rw [f.size] at this;omega
  obtain ⟨x,xs,xt⟩ := not_subset.mp st
  have zp : S \ T ⊆ P := fun i hi =>
    (mem_union.mp (sub (sr (mem_sdiff.mp hi).1))).resolve_right (mem_sdiff.mp hi).2
  obtain ⟨z,zt,d⟩ := last (S \ T) zp ⟨x,mem_sdiff.mpr ⟨xs,xt⟩⟩
  have zs := (mem_sdiff.mp zt).1
  have su : S ⊆ U := (sr.trans low).trans (filter_subset _ _)
  have a := inside_split G su z
  rw [(mem_filter.mp (low (sr zs))).2] at a
  have b := d.trans (inside_mono G (show (U \ T) \ (S \ T) ⊆ U \ S from by
    intro i hi
    obtain ⟨it,ns⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp it).1,fun r => ns (mem_sdiff.mpr ⟨r,(mem_sdiff.mp it).2⟩)⟩) z)
  exact ⟨z,zs,by omega⟩

def Opp13 (W T : Finset V) (k : ℕ) : Prop :=
  ∃ Q ⊆ W \ T, Q.card = 13 ∧ twice G (W \ T) ≤ twice G ((W \ T) \ Q) + 78 ∧
    65+k ≤ across G Q W

def Charge14 (U : Finset V) (k : ℕ) : Prop :=
  ∀ R ⊆ U, R.card = 17 → ∀ T ⊆ R, Fan G U T →
    twice G R + 14 + k + across G T (U \ R) ≤ across G R U

lemma limited14 {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {L D : Finset V} {j q : ℕ}
    (t : j = 99 ∨ j = 100) (q1 : q ≤ 2)
    (len' : 14 ≤ L.card + q) (len'' : j = 99 → 15 ≤ L.card + q)
    (max : twice G L ≤ 36) (non : 0 < twice G L)
    (pay : 10*L.card + 4*q + 120 ≤ 2*j + twice G L + 2*across G L D)
    (deg : ∀ x ∈ L, inside G L x ≤ 5)
    (bound : ∀ M ⊆ L, twice G M ≤ 4*M.card ∧ (3 ≤ M.card → twice G M + 6 ≤ 4*M.card))
    (pair : ∀ x ∈ L, ∀ y ∈ L, G.Adj x y → inside G D x + inside G D y + j ≤ 100)
    (no : ∀ x ∈ L, inside G D x < 3) : False := by
  let M := activeSet G L
  let C := M.filter (fun x => inside G (D) x = 0)
  have cm : C ⊆ M := filter_subset _ _
  have ml : M ⊆ L := filter_subset _ _
  have cl := cm.trans ml
  have zero : twice G (L \ C) = 0 := by
    apply zero_away
    intro x hx y hy xy
    obtain ⟨xl,xc⟩ := mem_sdiff.mp hx
    obtain ⟨yl,yc⟩ := mem_sdiff.mp hy
    have u := pair x xl y yl xy
    have w : inside G (D) x ≠ 0 := fun e => xc (mem_filter.mpr
      ⟨mem_filter.mpr ⟨xl,(inside_pos G).mpr ⟨y,yl,xy⟩⟩,e⟩)
    have z : inside G (D) y ≠ 0 := fun e => yc (mem_filter.mpr
      ⟨mem_filter.mpr ⟨yl,(inside_pos G).mpr ⟨x,xl,xy.symm⟩⟩,e⟩)
    omega
  have cov := twice_diff G cl
  have ce : across G C L ≤ C.card*5 := ten_sum (fun _ t => deg _ (cl t))
  have cost : ∀ x ∈ M, inside G (D) x + j ≤ 100 := by
    intro x hx
    obtain ⟨xl,live⟩ := mem_filter.mp hx
    obtain ⟨y,yl,xy⟩ := (inside_pos G).mp live
    have u := pair x xl y yl xy
    omega
  have outside : across G (L \ M) (D) ≤ (L.card-M.card)*2 := by
    rw [← card_sdiff_of_subset ml]
    apply ten_sum
    intro x hx
    have xl := (mem_sdiff.mp hx).1
    have := no x xl
    omega
  have part := across_diff G ml (D)
  rw [across_sym G (D) L,across_sym G (D) M,across_sym G (D) (L \ M)] at part

  have len := card_le_card ml
  have active : twice G M = twice G L := active_twice G L
  have sparse := bound M ml
  have trivial := twice_cap G M
  have short : 3 ≤ M.card ∨ twice G M ≤ M.card := by
    by_cases h : 3 ≤ M.card
    · exact .inl h
    · right;exact trivial.trans (by simpa using Nat.mul_le_mul_left M.card (show M.card-1 ≤ 1 by omega))
  rcases t with t|t
  · have u : across G (M \ C) (D) ≤ (M.card-C.card)*1 := by
      rw [← card_sdiff_of_subset cm]
      exact ten_sum (fun x hx => by have := cost x (mem_sdiff.mp hx).1;omega)
    have c : across G C (D) = 0 :=
      sum_eq_zero (fun _ h => (mem_filter.mp (show _ ∈ C from h)).2)
    have m := across_diff G cm (D)
    rw [across_sym G (D) M,across_sym G (D) C,across_sym G (D) (M \ C)] at m
    have g := card_le_card cm
    omega
  · have c : across G M (D) = 0 :=
      sum_eq_zero (fun x hx => by have := cost x hx;omega)
    omega

structure Turn14 (A : Finset V) : Prop where
  bound : LevelBounds G A
  cap : ∀ U, Level G A U 1 → Charge14 G U 4
  tri : ∀ U, Level G A U 1 → Incident16 G U (roots G U)

lemma fan14 {A U R : Finset V} (a : Turn14 G A) (s : Level G A U 1)
    (sub : R ⊆ U) (rc : R.card = 17) {x y v : V}
    (hx : x ∈ roots G U) (hy : y ∈ roots G U)
    (xr : x ∈ R) (yr : y ∈ R) (xy : G.Adj x y)
    (vr : v ∈ R) (xv : x ≠ v) (yv : y ≠ v)
    (avoid : across G R (U \ R) + inside G U v < 20 + 2 * inside G (U \ R) v) :
    ∃ B ⊆ R, Fan G U B ∧ x ∈ B ∧ y ∈ B := by
  obtain ⟨B,f,xb,yb⟩ := a.tri U s x hx y hy xy
  by_cases br : B ⊆ R
  · exact ⟨B,br,f,xb,yb⟩
  obtain ⟨w,wb,wr⟩ := not_subset.mp br
  obtain ⟨z,zb,zx,zy,all⟩ := three_other f.size xb yb xy.ne
  have wz : w = z := ((all w wb).resolve_left (fun t => wr (t.symm ▸ xr))).resolve_left
    (fun t => wr (t.symm ▸ yr))
  subst z
  let S := insert w (R.erase v)
  have ws : w ∈ S := mem_insert_self _ _
  have fresh : w ∉ R.erase v := fun t => wr (mem_erase.mp t).2
  have su : S ⊆ U := insert_subset (f.sub wb) ((erase_subset _ _).trans sub)
  have sc : S.card = 17 := by unfold S;rw [card_insert_of_notMem fresh,card_erase_of_mem vr,rc]
  have xe := mem_erase.mpr ⟨xv,xr⟩
  have ye := mem_erase.mpr ⟨yv,yr⟩
  have bs : B ⊆ S := by
    intro t ht
    rcases all t ht with rfl|rfl|rfl
    · exact mem_insert_of_mem xe
    · exact mem_insert_of_mem ye
    · exact mem_insert_self _ _
  have h := a.cap U s S su sc B bs f
  have m : 2 ≤ inside G (R.erase v) w := by
    have l := card_le_card (show ({x,y} : Finset V) ⊆ links G (R.erase v) w by
      simp [Finset.subset_iff,links,xv,yv,xr,yr,f.adj _ wb _ xb zx,f.adj _ wb _ yb zy])
    rw [link_card] at l
    simpa [xy.ne] using l
  have q := single_le_sum (f := inside G (U \ S)) (fun _ _ => Nat.zero_le _) wb
  change inside G (U \ S) w ≤ across G B (U \ S) at q
  have i := inside_split G su w
  rw [inside_erase G ws w,show S.erase w = R.erase v from erase_insert fresh] at i
  simp only [G.loopless.irrefl,if_false,zero_add] at i
  have e := twice_insert G fresh
  change twice G S = _ at e
  have l := (delete_data G vr).2
  have d := inside_split G sub v
  have t := sum_insert (f:=inside G U) fresh
  change across G S U = inside G U w + across G (R.erase v) U at t
  have u := sum_erase_add R (inside G U) vr
  change across G (R.erase v) U + inside G U v = across G R U at u
  have val := f.low w wb
  have c := across_diff G sub R
  change across G R U = twice G R + _ at c
  omega

structure Spin14 (A U D M : Finset V) (r : V) : Prop where
  turn : Turn14 G A
  lev : Level G A U 1
  sub : D ⊆ U
  size : D.card = 17
  deg : across G D (U \ D) = 20
  out : r ∈ Uᶜ
  term : inside G Uᶜ r = 3
  marks : M = links G U r

lemma spin14 (h : Eight G) {A U D M : Finset V} {r : V} (s : Spin14 G A U D M r)
    {x : V} (xd : x ∈ D) (dx : inside G U x = 5) (xm : x ∉ M) :
    ∃ U' D', Level G A U' 1 ∧ D' ⊆ U' ∧ D'.card = 17 ∧
      across G D' (U' \ D') + inside G (U \ D) x = 20 + inside G (U \ D) r ∧
      U' \ D' = U \ D ∧
      ∀ y ∈ D, y ≠ x → y ∈ D' ∧ inside G U' y + (if G.Adj x y then 1 else 0) =
        inside G U y + (if y ∈ M then 1 else 0) := by
  have xu := s.sub xd
  have ro := mem_compl.mp s.out
  have rd : r ∉ D := fun a => ro (s.sub a)
  have rx : ¬G.Adj r x := fun a => xm (s.marks.symm ▸ (show x ∈ links G U r from mem_filter.mpr ⟨xu,a⟩))
  obtain ⟨_,j,_⟩ := up_level G h s.turn.bound s.lev (by decide) s.out s.term.le
  have xi : x ∈ insert r U := mem_insert_of_mem xu
  have di : ∀ y ∈ D, inside G (insert r U) y = inside G U y + (if y ∈ M then 1 else 0) := by
    intro y hy
    rw [s.marks,links,inside,sum_insert ro]
    simp [s.sub hy,G.adj_comm r y,inside,add_comm]
  have xu' : x ∈ roots G (insert r U) := mem_filter.mpr ⟨xi,by rw [di x xd,dx,if_neg xm]⟩
  let U' := (insert r U).erase x
  let D' := (insert r D).erase x
  have sub : D' ⊆ U' := erase_subset_erase x (insert_subset_insert r s.sub)
  have xi' : x ∈ insert r D := mem_insert_of_mem xd
  have eq : U' \ D' = U \ D := by
    ext y
    by_cases a : y = x
    · simp [U',D',a,xd]
    by_cases b : y = r
    · simp [U',D',b,ro]
    simp [U',D',a,b]
  refine ⟨U',D',down_level G j xu',sub,?_,?_,eq,?_⟩
  · unfold D'
    rw [card_erase_of_mem xi',card_insert_of_notMem rd,s.size]
  · have g := sum_erase_add (insert r D) (inside G (U \ D)) xi'
    rw [sum_insert rd] at g
    change across G D' (U \ D) + _ = _ + across G D (U \ D) at g
    rw [eq]
    have := s.deg
    omega
  · intro y yd yx
    refine ⟨mem_erase.mpr ⟨yx,mem_insert_of_mem yd⟩,?_⟩
    have l := inside_erase G xi y
    rw [di y yd] at l
    unfold U'
    omega

lemma spin_isolate (h : Eight G) {A U D M : Finset V} {r : V} (s : Spin14 G A U D M r)
    {x y z w : V} (xd : x ∈ D) (yd : y ∈ D) (zd : z ∈ D) (wd : w ∈ D)
    (dx : inside G U x = 5) (dy : inside G U y = 6)
    (dz : inside G U z = 5) (dw : inside G U w = 5)
    (xm : x ∉ M) (ym : y ∉ M) (zm : z ∉ M)
    (xy : G.Adj x y) (yz : G.Adj y z)
    (xz : ¬G.Adj x z) (zx : z ≠ x) (wx : w ≠ x) (zw : z ≠ w)
    (cost : inside G (U \ D) r + (if w ∈ M then 1 else 0) ≤ 1)
    (bx : 2 ≤ inside G (U \ D) x) (bz : 2 ≤ inside G (U \ D) z)
    (swap : 7 ≤ inside G (U \ D) x + 2 * inside G (U \ D) w) : False := by
  obtain ⟨W,R,lev,sub,rc,bill,eq,low⟩ := spin14 G h s xd dx xm
  obtain ⟨yr,ay⟩ := low y yd xy.ne.symm
  obtain ⟨zr,az⟩ := low z zd zx
  obtain ⟨wr,aw⟩ := low w wd wx
  rw [if_pos xy,dy,if_neg ym] at ay
  rw [if_neg xz,dz,if_neg zm] at az
  have yw : y ≠ w := by rintro rfl;omega
  have yl : y ∈ roots G W := mem_filter.mpr ⟨sub yr,by omega⟩
  have zl : z ∈ roots G W := mem_filter.mpr ⟨sub zr,by omega⟩
  obtain ⟨B,br,f,_,zb⟩ := fan14 G s.turn lev sub rc yl zl yr zr yz wr yw zw (by rw [eq] at bill ⊢;omega)
  have cap := s.turn.cap W lev R sub rc B br f
  have c := across_diff G sub R
  change across G R W = twice G R + _ at c
  have t := single_le_sum (f:=inside G (W \ R)) (fun _ _ => Nat.zero_le _) zb
  change inside G (W \ R) z ≤ across G B (W \ R) at t
  rw [eq] at t cap
  omega

lemma iso_count {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {H M : Finset V} {x : V} (d : 2 ≤ inside G H x) :
    2 ≤ (links G (H \ M) x).card + (H ∩ M).card := by
  rw [link_card]
  have p := inside_split G (show H ∩ M ⊆ H from inter_subset_left) x
  have c := card_le_card (show links G (H ∩ M) x ⊆ H ∩ M from filter_subset _ _)
  rw [link_card] at c
  rw [show H \ (H ∩ M) = H \ M by ext;simp] at p
  omega

structure Isolate14 (U D H : Finset V) (x : V) : Prop where
  mem : x ∈ D
  low : inside G U x = 5
  out : 2 ≤ inside G (U \ D) x
  reach : 2 ≤ inside G H x

lemma no_pair14 (h : Eight G) {A U D H M : Finset V} {r : V} (s : Spin14 G A U D M r)
    (high : ∀ i ∈ H, i ∈ D ∧ inside G U i = 6)
    {x z w : V} (a : Isolate14 G U D H x) (b : Isolate14 G U D H z)
    (wd : w ∈ D) (dw : inside G U w = 5) (xm : x ∉ M) (zm : z ∉ M)
    (xz : ¬ G.Adj x z) (zx : z ≠ x) (wx : w ≠ x) (zw : z ≠ w)
    (cost : inside G (U \ D) r + (if w ∈ M then 1 else 0) ≤ 1)
    (swap : 7 ≤ inside G (U \ D) x + 2 * inside G (U \ D) w) :
    Disjoint (links G (H \ M) x) (links G (H \ M) z) := by
  apply disjoint_left.mpr
  intro y u v
  obtain ⟨ym,xy⟩ := mem_filter.mp u
  obtain ⟨yh,yn⟩ := mem_sdiff.mp ym
  obtain ⟨yd,dy⟩ := high y yh
  exact spin_isolate G h s a.mem yd b.mem wd a.low dy b.low dw xm yn zm xy
    (mem_filter.mp v).2.symm xz zx wx zw cost a.out b.out swap

lemma no_triple14 (h : Eight G) {A U D H M : Finset V} {r : V} (s : Spin14 G A U D M r)
    (high : ∀ i ∈ H, i ∈ D ∧ inside G U i = 6) (hc : H.card = 3)
    {x z w : V} (a : Isolate14 G U D H x) (b : Isolate14 G U D H z)
    (wd : w ∈ D) (dw : inside G U w = 5) (wb : inside G (U \ D) w = 3)
    (iso : w ∉ M → inside G (U \ D) r = 0 → 2 ≤ inside G H w)
    (xz : ¬ G.Adj x z) (wx' : ¬ G.Adj w x) (wz : ¬ G.Adj w z)
    (zx : z ≠ x) (wx : w ≠ x) (zw : z ≠ w)
    (cost : inside G (U \ D) r + (if w ∈ M then 1 else 0) +
      (if x ∈ M then 1 else 0) + (if z ∈ M then 1 else 0) + (H ∩ M).card ≤ 1) : False := by
  let X := links G (H \ M) x
  let Z := links G (H \ M) z
  let W := links G (H \ M) w
  have sx : X ⊆ H \ M := filter_subset _ _
  have sz : Z ⊆ H \ M := filter_subset _ _
  have sw : W ⊆ H \ M := filter_subset _ _
  have q : (H \ M).card + (H ∩ M).card = H.card := by
    exact card_sdiff_add_card_inter H M
  have u := iso_count G (M:=M) a.reach
  have v := iso_count G (M:=M) b.reach
  have d : x ∉ M → z ∉ M → Disjoint X Z := fun xm zm =>
    no_pair14 G h s high a b wd dw xm zm xz zx wx zw (by omega) (by have := a.out;omega)
  by_cases small : (H ∩ M).card = 0 ∧ x ∉ M ∧ z ∉ M
  · have p := card_le_card (union_subset sx sz)
    rw [card_union_of_disjoint (d small.2.1 small.2.2)] at p
    have := small.1
    unfold X Z at p
    omega
  have wm : w ∉ M := by
    intro q
    rw [if_pos q] at cost
    have xm : x ∉ M := by intro e;rw [if_pos e] at cost;omega
    have zm : z ∉ M := by intro e;rw [if_pos e] at cost;omega
    exact small ⟨by omega,xm,zm⟩
  have rb : inside G (U \ D) r = 0 := by
    by_contra ne
    have xm : x ∉ M := by intro q;rw [if_pos q] at cost;omega
    have zm : z ∉ M := by intro q;rw [if_pos q] at cost;omega
    exact small ⟨by omega,xm,zm⟩
  have c : Isolate14 G U D H w := ⟨wd,dw,by omega,iso wm rb⟩
  have t := iso_count G (M:=M) c.reach
  have dx : x ∉ M → Disjoint W X := fun xm =>
    no_pair14 G h s high c a b.mem b.low wm xm wx' wx.symm zw zx.symm (by omega)
      (by have := b.out;omega)
  have dz : z ∉ M → Disjoint W Z := fun zm =>
    no_pair14 G h s high c b a.mem a.low wm zm wz zw wx.symm zx (by omega)
      (by have := a.out;omega)
  by_cases xm : x ∈ M
  · rw [if_pos xm] at cost
    have zm : z ∉ M := by intro q;rw [if_pos q] at cost;omega
    have p := card_le_card (union_subset sw sz)
    rw [card_union_of_disjoint (dz zm)] at p
    unfold W Z at p
    omega
  by_cases zm : z ∈ M
  · rw [if_pos zm] at cost
    have p := card_le_card (union_subset sw sx)
    rw [card_union_of_disjoint (dx xm)] at p
    unfold W X at p
    omega
  have p := card_le_card (union_subset sw (union_subset sx sz))
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨dx xm,dz zm⟩),
    card_union_of_disjoint (d xm zm)] at p
  unfold W X Z at p
  omega

structure Region14 (A U D H L M : Finset V) (r v : V) : Prop extends Spin14 G A U D M r where
  lc : L.card = 14
  hc : H.card = 3
  ld : L ⊆ D
  high : ∀ x ∈ H, x ∈ D ∧ inside G U x = 6
  low : ∀ x ∈ D, x ∈ L ↔ inside G U x = 5
  rest : H = D \ L
  edge : 32 ≤ twice G L
  bound : ∀ x ∈ L, inside G (U \ D) x ≤ 3
  vl : v ∈ L
  outv : inside G (U \ D) v = 3
  mc : M.card = 5

structure Active14 (U D S I : Finset V) : Prop where
  sub : S ⊆ D
  low : S ⊆ roots G U
  ms : I ⊆ S
  seen : ∀ i ∈ I, 1 ≤ inside G I i
  touch : ∀ x ∈ S \ I, 2 ≤ inside G I x
  nil : twice G (S \ I) = 0
  cap : ∀ x ∈ S, inside G (U \ D) x ≤ 2
  share : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → inside G (U \ D) x + inside G (U \ D) y ≤ 2

lemma cover14 (h : Eight G) {A U D M : Finset V} {r : V} (s : Spin14 G A U D M r)
    {x y : V} (xl : x ∈ roots G U) (yl : y ∈ roots G U) (xy : G.Adj x y) :
    x ∈ M ∨ y ∈ M := by
  rw [s.marks]
  exact (level_cover G h s.turn.bound s.lev s.out s.term.le _ xl _ yl xy).imp
    (fun rx => mem_filter.mpr ⟨(mem_filter.mp xl).1,rx⟩)
    (fun ry => mem_filter.mpr ⟨(mem_filter.mp yl).1,ry⟩)

lemma low_active14 (h : Eight G) {A U D H L M S : Finset V} {r v : V}
    (s : Region14 G A U D H L M r v) (eq : S = activeSet G (L.erase v)) :
    Active14 G U D S (S ∩ M) ∧ 4 ≤ (S ∩ M).card ∧ 28 ≤ twice G S := by
  let I := S ∩ M
  let Q := L.erase v
  have vl := s.vl
  have vd := s.ld vl
  have dv := (s.low _ vd).mp vl
  have bv := s.outv
  have sq : S ⊆ Q := eq.symm ▸ active_sub G _
  have ql : Q ⊆ L := erase_subset _ _
  have ld := s.ld
  have sd := (sq.trans ql).trans ld
  have ll : L ⊆ roots G U := fun _ y => mem_filter.mpr ⟨s.sub (ld y),(s.low _ (ld y)).mp y⟩
  have sl := (sq.trans ql).trans ll
  have is : I ⊆ S := inter_subset_left
  have cv : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → a ∈ I ∨ b ∈ I :=
    fun _ a _ b e => (cover14 G h s.toSpin14 (sl a) (sl b) e).imp
      (fun t => mem_inter.mpr ⟨a,t⟩) (fun t => mem_inter.mpr ⟨b,t⟩)
  have nil : twice G (S \ I) = 0 := by
    apply zero_away
    intro x hx y hy xy
    exact (mem_sdiff.mp hy).2 ((cv _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1 xy).resolve_left
      (mem_sdiff.mp hx).2)
  have adj : ∀ x ∈ S, ∃ y ∈ S, G.Adj x y := by
    intro x xs
    have t : x ∈ activeSet G Q := eq ▸ xs
    obtain ⟨y,yq,xy⟩ := (inside_pos G).mp (mem_filter.mp t).2
    exact ⟨y,eq.symm ▸ (show y ∈ activeSet G Q from mem_filter.mpr
      ⟨yq,(inside_pos G).mpr ⟨x,sq xs,xy.symm⟩⟩),xy⟩
  have tr : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
      inside G (U \ D) x + inside G (U \ D) y ≤ 2 ∧ ∃ z ∈ S, G.Adj x z ∧ G.Adj y z := by
    intro x xs y ys xy
    have bill := s.deg
    obtain ⟨B,bd,f,xb,yb⟩ := fan14 G s.turn s.lev s.sub s.size (sl xs) (sl ys)
      (sd xs) (sd ys) xy vd (mem_erase.mp (sq xs)).1 (mem_erase.mp (sq ys)).1 (by omega)
    have cap := s.turn.cap U s.lev D s.sub s.size B bd f
    have cost := across_diff G s.sub D
    change across G D U = twice G D + _ at cost
    have c : across G B (U \ D) ≤ 2 := by omega
    obtain ⟨z,zb,zx,zy,_⟩ := three_other f.size xb yb xy.ne
    have zv : z ≠ v := by
      rintro rfl
      have t := single_le_sum (f:=inside G (U \ D)) (fun _ _ => Nat.zero_le _) zb
      unfold across at c
      omega
    have xz := f.adj x xb z zb zx.symm
    have yz := f.adj y yb z zb zy.symm
    have zl := (s.low _ (bd zb)).mpr (f.low _ zb)
    have zs : z ∈ S := by
      rw [eq]
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨zv,zl⟩,(inside_pos G).mpr ⟨x,sq xs,xz.symm⟩⟩
    have t := single_le_sum (f:=inside G (U \ D)) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨xy.ne.symm,yb⟩)
    have l := sum_erase_add B (inside G (U \ D)) xb
    unfold across at c
    exact ⟨by omega,z,zs,xz,yz⟩
  have hits : ∀ x ∈ I, 1 ≤ inside G I x := by
    intro x xi
    obtain ⟨y,ys,xy⟩ := adj x (is xi)
    obtain ⟨z,zs,xz,yz⟩ := (tr _ (is xi) _ ys xy).2
    apply (inside_pos G).mpr
    rcases cv _ ys _ zs yz with yi|zi
    · exact ⟨y,yi,xy⟩
    · exact ⟨z,zi,xz⟩
  have touch : ∀ x ∈ S \ I, 2 ≤ inside G I x := by
    intro x hx
    obtain ⟨xs,xi⟩ := mem_sdiff.mp hx
    obtain ⟨y,ys,xy⟩ := adj x xs
    obtain ⟨z,zs,xz,yz⟩ := (tr _ xs _ ys xy).2
    by_contra! bad
    exact yz.ne (adjacent_unique G (by omega : inside G I x ≤ 1)
      ((cv _ xs _ ys xy).resolve_left xi) ((cv _ xs _ zs xz).resolve_left xi) xy xz)
  have many : 28 ≤ twice G S := by
    rw [eq,active_twice]
    have := s.edge
    have := (delete_data G vl).2
    have := inside_split G s.sub v
    have := inside_mono G ld v
    omega
  have count := sum_le_sum hits
  rw [sum_const,smul_eq_mul,mul_one] at count
  change I.card ≤ twice G I at count
  have cs : across G I S ≤ I.card*5 :=
    ten_sum (fun x hx => (inside_mono G sd x).trans ((inside_mono G s.sub x).trans
      (mem_filter.mp (sl (is hx))).2.le))
  have := twice_diff G is
  refine ⟨⟨sd,sl,is,hits,touch,nil,?_,fun _ a _ b e => (tr _ a _ b e).1⟩,?_,many⟩
  · intro x xs
    obtain ⟨y,ys,xy⟩ := adj x xs
    have := (tr _ xs _ ys xy).1
    omega
  · change 4 ≤ I.card
    omega

lemma outside14 (h : Eight G) {A U D H L M S : Finset V} {r v : V}
    (s : Region14 G A U D H L M r v) (eq : S = activeSet G (L.erase v))
    (many : 4 ≤ (S ∩ M).card) {x : V} (xl : x ∈ L) (vx : G.Adj v x) :
    x ∈ S ∧ (v ∉ M → 0 < inside G (U \ D) r) := by
  have vd := s.ld s.vl
  have xd := s.ld xl
  have vl : v ∈ roots G U := mem_filter.mpr ⟨s.sub vd,(s.low v vd).mp s.vl⟩
  have xr : x ∈ roots G U := mem_filter.mpr ⟨s.sub xd,(s.low x xd).mp xl⟩
  obtain ⟨T,f,vt,xt⟩ := s.turn.tri U s.lev v vl x xr vx
  obtain ⟨z,zt,zv,zx,all⟩ := three_other f.size vt xt vx.ne
  have zr : z ∈ roots G U := mem_filter.mpr ⟨f.sub zt,f.low _ zt⟩
  have zd : z ∉ D := by
    intro a
    have sub : T ⊆ D := by
      intro y hy
      rcases all y hy with rfl|rfl|rfl <;> assumption
    have cap := s.turn.cap U s.lev D s.sub s.size T sub f
    have c := across_diff G s.sub D
    change across G D U = twice G D + _ at c
    have k := single_le_sum (f:=inside G (U \ D)) (fun _ _ => Nat.zero_le _) vt
    change inside G (U \ D) v ≤ across G T (U \ D) at k
    have := s.outv
    have := s.deg
    omega
  have cv := cover14 G h s.toSpin14 vl zr (f.adj v vt z zt zv.symm)
  have sq : S ⊆ L.erase v := eq.symm ▸ active_sub G _
  have sd := (sq.trans (erase_subset _ _)).trans s.ld
  have vs : v ∉ S := fun a => (mem_erase.mp (sq a)).1 rfl
  have zs : z ∉ S := fun a => zd (sd a)
  have unique : ∀ a ∈ M, a ∉ S → ∀ b ∈ M, b ∉ S → a = b := by
    intro a am an b bm bn
    by_contra ne
    have sub : S ∩ M ⊆ (M.erase a).erase b := fun _ q =>
      mem_erase.mpr ⟨fun e => bn (e ▸ (mem_inter.mp q).1),
        mem_erase.mpr ⟨fun e => an (e ▸ (mem_inter.mp q).1),(mem_inter.mp q).2⟩⟩
    have le := card_le_card sub
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne,bm⟩),card_erase_of_mem am,s.mc] at le
    omega
  constructor
  · by_contra xs
    by_cases vm : v ∈ M
    · rcases cover14 G h s.toSpin14 xr zr (f.adj _ xt _ zt zx.symm) with xm|zm
      · exact vx.ne (unique _ vm vs _ xm xs)
      · exact zv (unique _ zm zs _ vm vs)
    · have xm := (cover14 G h s.toSpin14 vl xr vx).resolve_left vm
      exact zx (unique _ (cv.resolve_left vm) zs _ xm xs)
  · intro vm
    have t := cv.resolve_left vm
    rw [s.marks] at t
    exact (inside_pos G).mpr ⟨z,mem_sdiff.mpr ⟨f.sub zt,zd⟩,(mem_filter.mp t).2⟩

lemma mark_charge14 {A U D H L M : Finset V} {r v : V}
    (s : Region14 G A U D H L M r v) {Q : Finset V} (ql : Q ⊆ L) :
    inside G Q r + (H ∩ M).card + inside G (U \ D) r ≤ 5 := by
  have hh : H ∩ M = links G H r := by
    ext i
    have t : i ∈ H → i ∈ U := fun a => s.sub (s.high _ a).1
    simp only [s.marks,links,mem_inter,mem_filter]
    tauto
  rw [hh,link_card,s.rest]
  have mc := s.mc
  rw [s.marks,link_card] at mc
  have := inside_split G s.ld r
  have := inside_split G s.sub r
  have := inside_mono G ql r
  omega

lemma mark_test14 {A U D H L M : Finset V} {r v x : V}
    (s : Region14 G A U D H L M r v) {Q : Finset V} (xl : x ∈ L) (xq : x ∉ Q) :
    inside G (insert x Q) r = (if x ∈ M then 1 else 0) + inside G Q r := by
  rw [s.marks,inside,sum_insert xq]
  simp [links,s.sub (s.ld xl),G.adj_comm r x,inside]

lemma many14 (h : Eight G) {A U D H L M S : Finset V} {r v : V}
    (s : Region14 G A U D H L M r v) (eq : S = activeSet G (L.erase v))
    (many : 4 ≤ (S ∩ M).card) : 12 ≤ S.card := by
  have sq : S ⊆ L.erase v := eq.symm ▸ active_sub G _
  have sl := sq.trans (erase_subset _ _)
  have vs : v ∉ S := fun a => (mem_erase.mp (sq a)).1 rfl
  have count : 4 ≤ inside G S r := by
    have e : S ∩ M = links G S r := by
      ext i
      have t : i ∈ S → i ∈ U := fun a => s.sub (s.ld (sl a))
      simp only [s.marks,links,mem_inter,mem_filter]
      tauto
    rw [e,link_card] at many
    exact many
  have clean : ∀ i ∈ (L.erase v) \ S, ∀ j ∈ L, ¬ G.Adj i j := by
    intro i hi j jl ij
    obtain ⟨iq,ns⟩ := mem_sdiff.mp hi
    by_cases jv : j = v
    · subst j
      exact ns (outside14 G h s eq many (mem_erase.mp iq).2 ij.symm).1
    rw [eq] at ns
    exact ns (mem_filter.mpr ⟨iq,(inside_pos G).mpr ⟨j,mem_erase.mpr ⟨jv,jl⟩,ij⟩⟩)
  have iso : ∀ i ∈ L, (∀ j ∈ L, ¬G.Adj i j) → Isolate14 G U D H i := by
    intro i il no
    have id' := s.ld il
    have di := (s.low i id').mp il
    have a := s.bound i il
    have b := inside_split G s.sub i
    have c := inside_split G s.ld i
    rw [← s.rest] at c
    have e := card_le_card (show links G H i ⊆ H from filter_subset _ _)
    rw [link_card,s.hc] at e
    have d : inside G L i = 0 :=
      Nat.eq_zero_of_not_pos fun p => by obtain ⟨j,jl,ij⟩ := (inside_pos G).mp p; exact no _ jl ij
    exact ⟨id',di,by omega,by omega⟩
  by_contra! bad
  have big : 2 ≤ ((L.erase v) \ S).card := by
    rw [card_sdiff_of_subset sq,card_erase_of_mem s.vl,s.lc]
    omega
  obtain ⟨x,hx,z,hz,zx⟩ := two_in big
  obtain ⟨xq,xs⟩ := mem_sdiff.mp hx
  obtain ⟨zq,zs⟩ := mem_sdiff.mp hz
  obtain ⟨xv,xl⟩ := mem_erase.mp xq
  obtain ⟨zv,zl⟩ := mem_erase.mp zq
  have a := iso x xl (clean _ hx)
  have b := iso z zl (clean _ hz)
  refine no_triple14 G h s.toSpin14 s.high s.hc a b (s.ld s.vl) ((s.low _ (s.ld s.vl)).mp s.vl)
    s.outv ?_ (clean x hx z zl) (fun e => clean x hx v s.vl e.symm)
    (fun e => clean z hz v s.vl e.symm) zx xv.symm zv ?_
  · intro vm br
    refine (iso v s.vl ?_).reach
    intro i il vi
    have := (outside14 G h s eq many il vi).2 vm
    omega
  · have t := mark_charge14 G s (insert_subset s.vl (insert_subset xl (insert_subset zl sl)))
    rw [mark_test14 G s s.vl (by simp [vs,xv.symm,zv.symm]),
      mark_test14 G s xl (by simp [xs,zx.symm]),mark_test14 G s zl zs] at t
    omega

lemma double14 (h : Eight G) {A U D M S : Finset V} {r : V}
    (s : Spin14 G A U D M r) (a : Active14 G U D S M)
    (br : inside G (U \ D) r = 0)
    {x y i : V} (xx : x ∈ S \ M) (yy : y ∈ S \ M)
    (xy : x ≠ y) (im : i ∈ M) (xi : G.Adj x i) (yi : G.Adj y i)
    (bx : inside G (U \ D) x = 2) : inside G (U \ D) y = 0 := by
  obtain ⟨xs,xm⟩ := mem_sdiff.mp xx
  obtain ⟨ys,ym⟩ := mem_sdiff.mp yy
  have no : ¬ G.Adj x y := fun e => ym ((cover14 G h s (a.low xs) (a.low ys) e).resolve_left xm)
  have bi := a.share x xs i (a.ms im) xi
  obtain ⟨W,R,w,sw,sc,bill,eq,keep⟩ := spin14 G h s (a.sub xs) (mem_filter.mp (a.low xs)).2 xm
  obtain ⟨id',ip⟩ := keep i (a.sub (a.ms im)) xi.ne.symm
  obtain ⟨yd',yp⟩ := keep y (a.sub ys) xy.symm
  rw [(mem_filter.mp (a.low (a.ms im))).2,if_pos im,if_pos xi] at ip
  rw [(mem_filter.mp (a.low ys)).2,if_neg ym,if_neg no] at yp
  have ir : i ∈ roots G W := mem_filter.mpr ⟨sw id',by omega⟩
  have yr : y ∈ roots G W := mem_filter.mpr ⟨sw yd',by omega⟩
  obtain ⟨T,f,it,yt⟩ := s.turn.tri W w i ir y yr yi.symm
  have tr : T ⊆ R := by
    intro z zt
    by_contra zn
    have iz := f.adj i it z zt (fun p => zn (p ▸ id'))
    have p := (inside_pos G).mpr (show ∃ q ∈ W \ R, G.Adj i q from
      ⟨z,mem_sdiff.mpr ⟨f.sub zt,zn⟩,iz⟩)
    rw [eq] at p
    omega
  have c := across_diff G sw R
  change across G R W = twice G R + _ at c
  have t := single_le_sum (f:=inside G (W \ R)) (fun _ _ => Nat.zero_le _) yt
  change inside G (W \ R) y ≤ across G T (W \ R) at t
  have cost := s.turn.cap W w R sw sc T tr f
  rw [eq] at t cost bill c
  omega

lemma small14 (h : Eight G) {A U D H L M S : Finset V} {r v : V}
    (s : Region14 G A U D H L M r v)
    (a : Active14 G U D S M) (sl : S ⊆ L)
    (sc : 12 ≤ S.card) (degree : across G D U = 88)
    (cap : twice G L ≤ 36) (zero : twice G S = twice G L) : False := by
  have mc := s.mc
  have br : inside G (U \ D) r = 0 := by
    have eq : M = links G D r := by
      ext y
      constructor
      · intro ym
        have t := ym
        rw [s.marks] at t
        exact mem_filter.mpr ⟨a.sub (a.ms ym),(mem_filter.mp t).2⟩
      · intro yd
        rw [s.marks]
        exact mem_filter.mpr ⟨s.sub (mem_filter.mp yd).1,(mem_filter.mp yd).2⟩
    have m := mc
    rw [s.marks,link_card] at m
    have := inside_split G s.sub r
    rw [eq,link_card] at mc
    omega
  let X := S \ M
  have xc : 7 ≤ X.card := by unfold X;rw [card_sdiff_of_subset a.ms];omega
  have f : FlowData G M X (U \ D) := by
    refine ⟨mc,a.touch,a.seen,?_,fun _ g => a.cap _ (mem_sdiff.mp g).1,?_,?_⟩
    · intro i im
      have u := inside_split G a.ms i
      have l := inside_mono G a.sub i
      have d := inside_split G s.sub i
      have e := (mem_filter.mp (a.low (a.ms im))).2
      unfold X
      omega
    · intro x xx y yy xy i im xi yi
      have p := a.cap x (mem_sdiff.mp xx).1
      have q := a.cap y (mem_sdiff.mp yy).1
      have u := double14 G h s.toSpin14 a br xx yy xy im xi yi
      have t := double14 G h s.toSpin14 a br yy xx xy.symm im yi xi
      omega
    · intro x xx bx i im xi
      have := a.share x (mem_sdiff.mp xx).1 i (a.ms im) xi
      omega
  have sum : twice G M + 2*across G M X = twice G S := by
    have := twice_diff G a.ms
    have := across_diff G a.ms M
    change across G M S = twice G M + _ at this
    have := a.nil
    unfold X
    omega
  refine flow_impossible G f (by omega) (by omega) ?_ (fun j => by omega)
  have ld := s.ld
  have bound := ten_sum (show ∀ x ∈ L \ S, inside G (U \ D) x ≤ 3 from
    fun _ y => s.bound _ (mem_sdiff.mp y).1)
  rw [card_sdiff_of_subset sl,s.lc] at bound
  change across G (L \ S) (U \ D) ≤ (14 - S.card)*3 at bound
  have r := across_diff G sl (U \ D)
  rw [across_sym G (U \ D) L,across_sym G (U \ D) S,across_sym G (U \ D) (L \ S)] at r
  have z := across_diff G a.ms (U \ D)
  rw [across_sym G (U \ D) S,across_sym G (U \ D) M,across_sym G (U \ D) (S \ M)] at z
  have t := twice_diff G ld
  have low : across G L U = L.card*5 := ten_uniform (fun _ y => (s.low _ (ld y)).mp y)
  have p := across_diff G s.sub L
  have l := across_diff G s.sub D
  change across G D U = twice G D + _ at l
  have := s.deg
  have := s.lc
  have := card_le_card sl
  unfold X at sum ⊢
  rw [card_sdiff_of_subset a.ms]
  omega

lemma collect14 {A U L : Finset V} (t : Turn14 G A) (s : Level G A U 1)
    (top : twice G (roots G U) ≤ 38) (lr : L ⊆ roots G U) (many : 36 ≤ twice G L) :
    liveLow G U ⊆ L := by
  intro x xl
  obtain ⟨xr,p⟩ := mem_filter.mp xl
  obtain ⟨y,yr,xy⟩ := (inside_pos G).mp p
  obtain ⟨T,f,xt,_⟩ := t.tri _ s _ xr _ yr xy
  have sub : T ⊆ roots G U := fun _ a => mem_filter.mpr ⟨f.sub a,f.low _ a⟩
  have d := inside_mono G sub x
  rw [fan_pair_deg G f x xt] at d
  by_contra bad
  have l := twice_mono G (show L ⊆ (roots G U).erase x from
    fun _ a => mem_erase.mpr ⟨fun e => bad (e ▸ a),lr a⟩)
  have := (delete_data G xr).2
  omega

lemma three14 (h : Eight G) {A U D H L M T P : Finset V} {r v : V}
    (s : Region14 G A U D H L M r v) (degree : across G D U = 88)
    (cap : twice G L ≤ 36) (top : twice G (roots G U) ≤ 38)
    (m : MarkGraph G (liveLow G U) (liveLow G U ∩ M))
    (nil : twice G (liveLow G U \ (liveLow G U ∩ M)) = 0)
    (eq : D = P ∪ T) (f : Fan G U T) (nt : NoTwins G (U \ T) P) : False := by
  let S := activeSet G (L.erase v)
  have sq : S ⊆ L.erase v := active_sub _ _
  have sl := sq.trans (erase_subset _ _)
  obtain ⟨a,many,_⟩ := low_active14 G h s (S:=S) rfl
  have big := many14 G h s (S:=S) rfl many
  have le := card_le_card (show S ∩ M ⊆ M from inter_subset_right)
  have mc := s.mc
  have mx : (S ∩ M).card = 5 := by
    by_contra bad
    have count := sum_le_sum a.seen
    rw [sum_const,smul_eq_mul,mul_one] at count
    change (S ∩ M).card ≤ twice G (S ∩ M) at count
    have u := sum_le_sum a.touch
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset a.ms] at u
    change _ ≤ across G (S \ (S ∩ M)) (S ∩ M) at u
    rw [across_sym] at u
    have x := twice_diff G a.ms
    have y := across_diff G a.ms (S ∩ M)
    change across G (S ∩ M) S = twice G (S ∩ M) + _ at y
    have z := a.nil
    have high : 36 ≤ twice G S := by omega
    have sub := collect14 G s.turn s.lev top a.low high
    have ll : liveLow G U ⊆ P ∪ T := eq ▸ sub.trans a.sub
    have many' : 36 ≤ twice G (liveLow G U) := high.trans ((twice_mono G a.low).trans (active_twice G (roots G U)).ge)
    have lm : liveLow G U ∩ M ⊆ S ∩ M := inter_subset_inter sub Subset.rfl
    have c := card_le_card lm
    have := five_active G f nt ll (filter_subset _ _) (fan_live G f) m (by omega) nil many'
    omega
  have eqm : S ∩ M = M := eq_of_subset_of_card_le inter_subset_right (by omega)
  rw [eqm] at a
  have zero : twice G S = twice G L := by
    unfold S
    rw [active_twice]
    have ev := (delete_data G s.vl).2
    have none : inside G L v = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro p
      obtain ⟨x,xl,vx⟩ := (inside_pos G).mp p
      have vs : v ∉ S := fun a => (mem_erase.mp (sq a)).1 rfl
      have vm : v ∉ M := fun m => vs (a.ms m)
      have p := (outside14 G h s (S:=S) rfl many xl vx).2 vm
      have e : M = links G D r := by
        ext i
        constructor
        · intro im
          have t := im
          rw [s.marks] at t
          exact mem_filter.mpr ⟨a.sub (a.ms im),(mem_filter.mp t).2⟩
        · intro it
          rw [s.marks]
          exact mem_filter.mpr ⟨s.sub (mem_filter.mp it).1,(mem_filter.mp it).2⟩
      have t := mc
      rw [s.marks,link_card] at t
      rw [e,link_card] at mc
      have := inside_split G s.sub r
      omega
    omega
  exact small14 G h s a sl big degree cap zero

lemma slack14 (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 59 ≤ Fintype.card V) {A U D L : Finset V}
    (edges : 6*A.card ≤ twice G A+12) (a : Turn14 G A) (s : Level G A U 1)
    (du : D ⊆ U) (dc : D.card = 17) (ld : L ⊆ D) (lc : L.card = 14)
    (ll : L ⊆ roots G U) (bound : ∀ x ∈ L, inside G (U \ D) x ≤ 3)
    (sum : across G D (U \ D) = 18) (pay : 16 ≤ across G L (U \ D))
    (e : 34 ≤ twice G L) : False := by
  obtain ⟨v,vl,big⟩ := exists_max_image L (inside G (U \ D)) (card_pos.mp (by omega))
  have bill := ten_sum big
  change across G L (U \ D) ≤ _ at bill
  rw [lc] at bill
  have hi := bound v vl
  let C := L.filter (fun x => inside G (U \ D) x = 0)
  have cl : C ⊆ L := filter_subset _ _
  have all : twice G (L.erase v) ≤ twice G C := by
    apply boxed16
    intro x hx y hy xy
    obtain ⟨xv,xl⟩ := mem_erase.mp hx
    obtain ⟨yv,yl⟩ := mem_erase.mp hy
    obtain ⟨B,bd,f,xb,_⟩ := fan14 G a s du dc (ll xl) (ll yl)
      (ld xl) (ld yl) xy (ld vl) xv yv (by rw [(mem_filter.mp (ll vl)).2];omega)
    have cap := a.cap U s D du dc B bd f
    have cost := across_diff G du D
    change across G D U = twice G D + _ at cost
    have p := single_le_sum (f:=inside G (U \ D)) (fun _ _ => Nat.zero_le _) xb
    change inside G (U \ D) x ≤ across G B (U \ D) at p
    exact mem_filter.mpr ⟨xl,by omega⟩
  have cost := inside_split G du v
  have cv := inside_mono G ld v
  have dv := (mem_filter.mp (ll vl)).2
  have de := (delete_data G vl).2
  have cc := card_le_card cl
  have cu := (cl.trans ld).trans du
  have t := card_sdiff_of_subset cu
  have ord := a.bound.ord
  have sz := s.size
  have c3 : 3 ≤ C.card := by
    by_contra! bad
    have t := (twice_cap G C).trans (Nat.mul_le_mul (show C.card ≤ 2 by omega) (show C.card-1 ≤ 1 by omega))
    omega
  have sm := small_set_cap G h hn (U \ C) (by omega) (by rw [card_compl];omega)
  have low : across G C U = C.card*5 := ten_uniform (fun _ q => (mem_filter.mp (ll (cl q))).2)
  have tw := twice_diff G cu
  have se := s.edges
  have zero : across G C (U \ D) = 0 := sum_eq_zero (fun _ t => (mem_filter.mp (show _ ∈ C from t)).2)
  have p := across_diff G cl (U \ D)
  rw [across_sym G (U \ D) L,across_sym G (U \ D) C,across_sym G (U \ D) (L \ C)] at p
  have q : across G (L \ C) (U \ D) ≤ (L \ C).card * inside G (U \ D) v :=
    ten_sum (fun i t => big i (mem_sdiff.mp t).1)
  rw [card_sdiff_of_subset cl,lc] at q
  rcases show inside G (U \ D) v = 2 ∨ inside G (U \ D) v = 3 by omega with u|u <;> rw [u] at q <;> omega
structure Prefix61 (U T R L : Finset V) : Prop where
  fan : Fan G U T
  size : R.card = 17
  sub : R ⊆ U
  marks : T ⊆ R
  low : ∀ x, x ∈ L ↔ x ∈ R ∧ inside G U x = 5
  bound : ∀ x ∈ R, inside G (U \ R) x ≤ 3
  last : ∃ x ∈ R, inside G (U \ R) x = 3
  count : 12 ≤ L.card ∧ L.card ≤ 14
  charge : across G R U = 89 ∨ across G R U = 90
  dense : twice G R + 108 = 2*across G R U
  max : twice G L ≤ 36
  sparse : PrefixSparse G L
  boundary : 10*L.card ≤ twice G R + twice G L + 2*across G L (U \ R)
  excess : ∀ x ∈ R, inside G U x + 96 ≤ across G R U + L.card

lemma sparse61 (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 59 ≤ Fintype.card V) {A U T R L : Finset V}
    (b : LevelBounds G A) (edges : 6*A.card ≤ twice G A+12)
    (s : Level G A U 1) (a : Prefix61 G U T R L)
    {K : Finset V} (kl : K ⊆ L) :
    twice G K ≤ 4*K.card ∧ (3 ≤ K.card → twice G K + 4 ≤ 4*K.card) := by
  have kc := (card_le_card kl).trans a.count.2
  have ku : K ⊆ U := fun _ q => a.sub ((a.low _).mp (kl q)).1
  by_cases sm : K.card ≤ 2
  · have := twice_cap G K
    have w := Nat.mul_le_mul sm (show K.card-1 ≤ 1 by omega)
    rcases show K.card = 0 ∨ K.card = 1 ∨ K.card = 2 by omega with e|e|e <;> rw [e] at this ⊢ <;> omega
  have c := card_sdiff_of_subset ku
  have ord := b.ord
  have sz := s.size
  have e := small_set_cap G h hn (U \ K) (by omega) (by rw [card_compl];omega)
  have d : across G K U = K.card*5 := ten_uniform (fun _ q => ((a.low _).mp (kl q)).2)
  have t := twice_diff G ku
  have se := s.edges
  omega

lemma transfer61 {A U T R L : Finset V} (turn : Turn14 G A) (s : Level G A U 1)
    (a : Prefix61 G U T R L) {k : ℕ} (cap : Charge14 G U k)
    {v : V} (vr : v ∈ R) (dv : inside G (U \ R) v = 3)
    {x y : V} (hx : x ∈ L) (hy : y ∈ L) (xy : G.Adj x y) (xv : x ≠ v) (yv : y ≠ v) :
    inside G (U \ R) x + inside G (U \ R) y + across G R U + k ≤ 94 := by
  have lr : L ⊆ R := fun _ t => ((a.low _).mp t).1
  have ll : L ⊆ roots G U := fun _ t => mem_filter.mpr ⟨a.sub (lr t),((a.low _).mp t).2⟩
  have e := a.dense
  have l := a.count
  have t := across_diff G a.sub R
  change across G R U = twice G R + _ at t
  have avoid : across G R (U \ R) + inside G U v < 20 + 2 * inside G (U \ R) v := by
    have d := a.excess v vr
    by_cases vl : v ∈ L
    · have := ((a.low _).mp vl).2
      have := a.charge
      omega
    have u := single_le_sum (f:=inside G (U \ R)) (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨vr,vl⟩)
    change inside G (U \ R) v ≤ across G (R \ L) (U \ R) at u
    have z := across_diff G lr (U \ R)
    rw [across_sym G (U \ R) R,across_sym G (U \ R) L,across_sym G (U \ R) (R \ L)] at z
    have := a.boundary
    have := a.max
    omega
  obtain ⟨B,br,f,xb,yb⟩ := fan14 G turn s a.sub a.size (ll hx) (ll hy)
    (lr hx) (lr hy) xy vr xv yv avoid
  have b := cap R a.sub a.size B br f
  have c := single_le_sum (f:=inside G (U \ R)) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨xy.ne.symm,yb⟩)
  have z := sum_erase_add B (inside G (U \ R)) xb
  unfold across at b e ⊢
  omega

lemma terminal61 (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 59 ≤ Fintype.card V) {A U T R L : Finset V}
    (b : LevelBounds G A) (edges : 6*A.card ≤ twice G A+12)
    (s : Level G A U 1) (a : Prefix61 G U T R L)
    (cap : Charge14 G U 4) (turn : Turn14 G A) :
    ∃ v ∈ L, inside G (U \ R) v = 3 := by
  by_contra! no
  obtain ⟨v,vr,dv⟩ := a.last
  have away : ∀ x ∈ L, x ≠ v := fun _ l t => no _ l (t.symm ▸ dv)
  have lr : L ⊆ R := fun _ t => ((a.low _).mp t).1
  have deg : ∀ x ∈ L, inside G L x ≤ 5 := fun _ q =>
    (inside_mono G (lr.trans a.sub) _).trans ((a.low _).mp q).2.le
  have l := a.count
  have min : 0 < twice G L := by
    have sub : T ⊆ L := fun _ t => (a.low _).mpr ⟨a.marks t,a.fan.low _ t⟩
    have p := twice_mono G sub
    have y := a.fan.size
    have z : twice G T = 6 := by rw [twice,ten_uniform (fan_pair_deg G a.fan),y]
    omega
  refine limited14 G (D:=U \ R) (j:=across G R U + 10) (q:=2) (by have := a.charge;omega)
    (by decide) (by omega) ?_ a.max min (by have := a.dense;have := a.boundary;omega)
    deg (fun M u => ⟨(sparse61 G h hn n b edges s a u).1,prefix_sparse G a.sparse M u⟩) ?_ ?_
  · intro ch
    by_contra bad
    have rl : R ⊆ L := by
      intro x hx
      have g := Level.strong_deg G b s (by decide) x (a.sub hx)
      have t := a.excess x hx
      exact (a.low _).mpr ⟨hx,by omega⟩
    have := card_le_card rl
    have := a.size
    omega
  · intro x xl y yl xy
    have u := transfer61 G turn s a cap vr dv xl yl xy (away x xl) (away y yl)
    omega
  · intro x xl
    have := no x xl
    have := a.bound x (lr xl)
    omega

lemma next61 {U T R L : Finset V} (a : Prefix61 G U T R L)
    (cap : Charge14 G U 4) {v : V} (vl : v ∈ L) (dv : inside G (U \ R) v = 3) :
    Opp13 G U T 4 := by
  have ch := a.charge
  have rc := a.size
  have tr := a.marks
  have f := a.fan
  have sc := f.size
  have de := a.dense
  have u := cap R a.sub rc T tr f
  have vt : v ∉ T := by
    intro vt
    have t := single_le_sum (f := inside G (U \ R)) (fun _ _ => Nat.zero_le _) vt
    change inside G (U \ R) v ≤ across G T (U \ R) at t
    omega
  let P := R \ T
  have vp : v ∈ P := mem_sdiff.mpr ⟨((a.low _).mp vl).1,vt⟩
  have pc : P.card = 14 := by unfold P;rw [card_sdiff_of_subset tr,rc,sc]
  have pe : P ⊆ U \ T := fun _ q => mem_sdiff.mpr ⟨a.sub (mem_sdiff.mp q).1,(mem_sdiff.mp q).2⟩
  refine ⟨P.erase v,(erase_subset _ _).trans pe,by rw [card_erase_of_mem vp,pc],?_,?_⟩
  · have eq : (U \ T) \ P.erase v = insert v (U \ R) := by
      ext y
      have yl : y ∈ T → y ∈ R := fun h => tr h
      have vv := a.sub ((a.low _).mp vl).1
      have vl' := ((a.low _).mp vl).1
      simp [P]
      grind
    rw [eq,twice_insert G (show v ∉ U \ R from fun q =>
      (mem_sdiff.mp q).2 ((a.low _).mp vl).1)]
    have e := twice_diff G a.sub
    have l := twice_diff G f.sub
    have te := (fan_contacts G f pe).1
    have t : across G T U = 15 := by rw [across,ten_uniform f.low,sc]
    omega
  · have t : across G T U = 15 := by rw [across,ten_uniform f.low,sc]
    have r := across_diff G tr U
    rw [across_sym G U R,across_sym G U T,across_sym G U (R \ T)] at r
    have e := sum_erase_add P (inside G U) vp
    rw [((a.low _).mp vl).2] at e
    change across G (P.erase v) U + 5 = across G (R \ T) U at e
    omega

lemma close61 (_h : Eight G) (_hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (_n : 59 ≤ Fintype.card V) {A U T R L : Finset V}
    (b : LevelBounds G A) (_edges : 6*A.card ≤ twice G A+12)
    (s : Level G A U 1) (a : Prefix61 G U T R L)
    (cap : Charge14 G U 5) (turn : Turn14 G A)
    {v : V} (vl : v ∈ L) (dv : inside G (U \ R) v = 3) : False := by
  let C := L.filter (fun x => inside G (U \ R) x = 0)
  have cl : C ⊆ L := filter_subset _ _
  have lr : L ⊆ R := fun _ t => ((a.low _).mp t).1
  have d := cap R a.sub a.size T a.marks a.fan
  have score := a.dense
  have split := a.charge
  have ch : across G R U = 89 := by omega
  have zero : across G T (U \ R) = 0 := by omega
  have tc : T ⊆ C := by
    intro x hx
    have l := single_le_sum (f := inside G (U \ R)) (fun _ _ => Nat.zero_le _) hx
    unfold across at zero
    exact mem_filter.mpr ⟨(a.low x).mpr ⟨a.marks hx,a.fan.low _ hx⟩,by omega⟩
  have sc := a.fan.size
  have sparse := prefix_sparse G a.sparse C cl (sc.ge.trans (card_le_card tc))
  have count := a.count
  have len : 13 ≤ L.card := by
    by_contra bad
    have rl : R ⊆ L := by
      intro x hx
      have g := Level.strong_deg G b s (by decide) x (a.sub hx)
      have t := a.excess x hx
      exact (a.low _).mpr ⟨hx,by omega⟩
    have := card_le_card rl
    have := a.size
    omega
  have limit : 22 ≤ twice G L := by
    have q := twice_diff G lr
    have z := across_diff G lr R
    have rr := across_diff G lr U
    rw [across_sym G U R,across_sym G U L,across_sym G U (R \ L)] at rr
    have le : across G (R \ L) R ≤ across G (R \ L) U :=
      sum_le_sum (fun z _ => inside_mono G a.sub z)
    rw [across_sym G R (R \ L)] at z
    change twice G R = across G R L + _ at z
    rw [across_sym G R L] at z
    have low : across G L U = L.card*5 := ten_uniform (fun _ u => ((a.low _).mp u).2)
    omega


  have van : across G C (U \ R) = 0 :=
    sum_eq_zero (fun _ q => (mem_filter.mp (show _ ∈ C from q)).2)
  have part := across_diff G cl (U \ R)
  rw [across_sym G (U \ R) L,across_sym G (U \ R) C,across_sym G (U \ R) (L \ C)] at part
  have pc := card_sdiff_of_subset cl
  have up := card_le_card cl
  have pay := a.boundary
  have terminal : ∀ x ∈ L, ∀ y ∈ L, G.Adj x y → ∀ w ∈ L, inside G (U \ R) w = 3 →
      x ≠ w → y ≠ w → x ∈ C := by
    intro x hx y hy xy w hw dw xw yw
    have l := transfer61 G turn s a cap (lr hw) dw hx hy xy xw yw
    exact mem_filter.mpr ⟨hx,by omega⟩
  by_cases all : ∀ x ∈ L, ∀ y ∈ L, G.Adj x y → x ∈ C
  · have l := boxed16 G all
    have u : across G (L \ C) (U \ R) ≤ (L \ C).card*3 :=
      ten_sum (fun _ q => a.bound _ (lr (mem_sdiff.mp q).1))
    omega
  push Not at all
  obtain ⟨x,xl,y,yl,xy,xc⟩ := all
  have t := boxed16 G (S:=L.erase v) (C:=C) (fun u hu w hw uw =>
    terminal u (mem_erase.mp hu).2 w (mem_erase.mp hw).2 uw v vl dv
      (mem_erase.mp hu).1 (mem_erase.mp hw).1)
  have md : inside G L v ≤ 2 := by
    have i := inside_mono G lr v
    have j := inside_split G a.sub v
    have k := ((a.low _).mp vl).2
    omega
  have de := (delete_data G vl).2
  have small : ∀ w ∈ L \ C, inside G (U \ R) w ≤ 2 + (if w ∈ ({x,y} : Finset V) then 1 else 0) := by
    intro w hw
    have wl := (mem_sdiff.mp hw).1
    have r := a.bound w (lr wl)
    split
    · omega
    · rename_i miss
      have low : inside G (U \ R) w ≠ 3 := fun l => xc
        (terminal x xl y yl xy w wl l (fun f => miss (f ▸ mem_insert_self _ _))
          (fun f => miss (f ▸ mem_insert_of_mem (mem_singleton_self _))))
      omega
  have u := sum_le_sum small
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_boole,Nat.cast_id] at u
  have l := card_le_card (show (L \ C).filter (fun z => z ∈ ({x,y} : Finset V)) ⊆ {x,y} from
    fun _ q => (mem_filter.mp q).2)
  rw [card_insert_of_notMem (by simpa using xy.ne),card_singleton] at l
  unfold across at part van pay
  omega

lemma prefix61 (h : Eight G)
    {A U : Finset V}
    (small : ∀ Z : Finset V, Z.card = 30 → twice G Z ≤ 168)
    (b : LevelBounds G A) (s : Level G A U 1) {k : ℕ}
    (other : ∀ T, Fan G U T → Opp13 G (Uᶜ ∪ T) T k) :
    Charge14 G U (k+1) := by
  intro R ru rc T tr f
  obtain ⟨Q,qc⟩ := other T f
  have eq : (Uᶜ ∪ T) \ T = Uᶜ := by
    ext z
    have a : z ∈ T → z ∈ U := fun b => f.sub b
    simp
    tauto
  rw [eq] at qc
  obtain ⟨q,qs,qe,qk⟩ := qc
  let P := R \ T
  have pc : P.card = 14 := by unfold P;rw [card_sdiff_of_subset tr,rc,f.size]
  have p : P ⊆ U \ T := fun _ a => mem_sdiff.mpr ⟨ru (mem_sdiff.mp a).1,(mem_sdiff.mp a).2⟩
  have pu : P ⊆ U := p.trans sdiff_subset
  have d : Disjoint P T := disjoint_left.mpr fun _ a t => (mem_sdiff.mp a).2 t
  have pt : P ∪ T = R := sdiff_union_of_subset tr
  have e := swap_identity G h f.sub p q
  rw [pt] at e
  have a₁ : Disjoint (U \ P) Q :=
    disjoint_left.mpr fun _ a t => mem_compl.mp (q t) (mem_sdiff.mp a).1
  have a₂ : Disjoint R Q :=
    disjoint_left.mpr fun _ a t => mem_compl.mp (q t) (ru a)
  have a := b.top 0 (by decide) ((U \ P) ∪ Q) (by
    rw [card_union_of_disjoint a₁,card_sdiff_of_subset pu,s.size]
    have := s.size
    have := card_le_card pu
    omega)
  have z := small (R ∪ Q) (by rw [card_union_of_disjoint a₂,rc,qs])
  have te := (fan_contacts G f p).1
  have t : across G T U = 15 := by rw [across,ten_uniform f.low,f.size]
  have a' := across_sum G d U
  have b' := across_sum G d T
  rw [pt] at a' b'
  change across G R T = across G P T + twice G T at b'
  have c' := across_diff G ru T
  rw [across_sym G T R] at c'
  have diff : (U \ T) \ P = U \ R := by rw [← pt];ext;simp;tauto
  rw [diff] at e
  have u := twice_diff G f.sub
  have v := twice_diff G ru
  have l := s.edges
  omega

lemma all61 (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 59 ≤ Fintype.card V) {A X U : Finset V} {v : V}
    (p : FirstPivot G X v) (cut' : cut G X = cut G A)
    (b : LevelBounds G A) (s : Level G A U 1) :
    Incident16 G U (roots G U) := by
  intro x hx y hy xy
  have hm : Densest G A := b.top 0 (by decide)
  have ord := b.ord
  obtain ⟨xr,dx⟩ := mem_filter.mp hx
  obtain ⟨yr,dy⟩ := mem_filter.mp hy
  have deg := Level.strong_deg G b s (by decide)
  obtain ⟨z,zu,dz,xz,yz⟩ := low_triangle G h hn hm (by omega) (by rw [card_compl];omega)
    s.size s.edges deg xr yr dx dy xy
  let B : Finset V := {x,y,z}
  have sub : B ⊆ roots G U := by
    have u := xr
    have w := yr
    simp [Finset.subset_iff,roots,B,u,w,zu,dx,dy,dz]
  have cl : ∀ r ∈ B, ∀ t ∈ B, r ≠ t → G.Adj r t := by
    intro r hr t ht rt
    have := xy.symm
    have := xz.symm
    have := yz.symm
    simp [B] at hr ht
    grind
  have cu : cut G U + 2 = cut G X := by
    have := degree_count G h U
    have := degree_count G h A
    have := s.size
    have := s.edges
    omega
  refine ⟨B,⟨sub.trans (filter_subset _ _),by simp [B,xy.ne,xz.ne,yz.ne],cl,
    fun _ t => (mem_filter.mp (sub t)).2,?_⟩,by simp [B],by simp [B]⟩
  exact fun _ t _ u ne => (all_active G h (by omega) hn p hm (gap:=0) (by omega) cu
    (by have := s.size;omega) deg (sub t) (sub u) (cl _ t _ u ne)).2

lemma opp61 (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 59 ≤ Fintype.card V) {A W T : Finset V}
    (b : LevelBounds G A) (edges : 6*A.card ≤ twice G A+12)
    (s : Level G A W 1) (f : Fan G W T) (wk : Weak G (W \ T)) :
    Opp13 G W T 3 := by
  have ord := b.ord
  obtain ⟨Q,qs,q,_,ok⟩ := ordered_peel G wk 13 (by rw [card_sdiff_of_subset f.sub,f.size,s.size];omega)
  have lo := q.cap
  refine ⟨Q,q.sub,qs,by omega,?_⟩
  by_contra! bad
  let D := Q ∪ T
  let H := D \ roots G W
  let L := D \ H
  have hd : H ⊆ D := sdiff_subset
  have ld : L ⊆ D := sdiff_subset
  have lr : L ⊆ roots G W := by
    intro i il
    obtain ⟨id',nh⟩ := mem_sdiff.mp il
    exact by_contra fun a => nh (mem_sdiff.mpr ⟨id',a⟩)
  have dw : D ⊆ W := union_subset (q.sub.trans sdiff_subset) f.sub
  have dis : Disjoint Q T := disjoint_left.mpr fun _ a t => (mem_sdiff.mp (q.sub a)).2 t
  have dc : D.card = 16 := by unfold D;rw [card_union_of_disjoint dis,qs,f.size]
  have tl : across G T W = 15 := by rw [across,ten_uniform f.low,f.size]
  have dg : across G D W = across G Q W + across G T W := across_sum G dis _
  have ll : across G L W = 5*L.card := by
    rw [across,ten_uniform (show ∀ i ∈ L, inside G W i = 5 from
      fun _ a => (mem_filter.mp (lr a)).2),mul_comm]
  have lc : L.card = D.card - H.card := card_sdiff_of_subset hd
  have hmin : ∀ i ∈ H, 6 ≤ inside G W i := by
    intro i ih
    obtain ⟨id',ir⟩ := mem_sdiff.mp ih
    have min := Level.strong_deg G b s (by decide) i (dw id')
    have ne : inside G W i ≠ 5 := fun a => ir (mem_filter.mpr ⟨dw id',a⟩)
    omega
  have min := sum_le_sum hmin
  rw [sum_const,smul_eq_mul] at min
  change H.card*6 ≤ across G H W at min
  have a := across_diff G hd W
  rw [across_sym G W D,across_sym G W H,across_sym G W (D \ H)] at a
  change across G D W = across G H W + across G L W at a
  have t := twice_diff G hd
  change twice G L + _ = _ at t
  have c := across_diff G dw H
  have top := low_cap19 G h hn (by omega) b edges s
  have l := twice_mono G lr
  have p := twice_diff G dw
  rw [show W \ D = (W \ T) \ Q by ext;simp [D];tauto] at p
  have tt := twice_diff G f.sub
  have te := (fan_contacts G f q.sub).1
  obtain ⟨last,nt⟩ := ok (by omega)
  have r : liveLow G W ⊆ L := by
    intro x hx
    obtain ⟨xr,dx⟩ := mem_filter.mp hx
    by_contra miss
    have u := twice_mono G (show L ⊆ (roots G W).erase x from
      fun _ g => mem_erase.mpr ⟨fun w => miss (w ▸ g),lr g⟩)
    have v := (delete_data G xr).2
    omega
  have rt : twice G (liveLow G W) = twice G (roots G W) := active_twice G _
  have rd := r.trans ld
  obtain ⟨_,_,_,M,_,mc,m,nil⟩ := mark_data G h hn (by omega) b edges s
  have sub : liveLow G W ∩ M ⊆ M := inter_subset_right
  have five := five_active G f nt rd (filter_subset _ _) (fan_live G f) m
    ((card_le_card sub).trans mc.le) nil (by omega)
  exact mark_complete G m (ordered_sparse G f last rd (filter_subset _ _)) five nil (by omega)

section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
structure LeafCover (R I : Finset V) : Prop where
  sub : I ⊆ R
  deg : ∀ x ∈ I, inside G R x ≤ 5
  hits : ∀ x ∈ I, 1 ≤ inside G I x
  nil : twice G (R \ I) = 0
  pair : ∀ x ∈ I, ∀ u ∈ links G (R \ I) x, ∃ y ∈ links G I x, G.Adj y u

lemma leaf_subset {R I : Finset V} (m : LeafCover G R I)
    {x y : V} (hx : x ∈ I) (hy : y ∈ I) (xy : G.Adj x y)
    (d : inside G I x ≤ 1) :
    links G (R \ I) x ⊆ links G (R \ I) y := by
  intro u hu
  obtain ⟨v,hv,vu⟩ := m.pair x hx u hu
  have vy := adjacent_unique G d (mem_filter.mp hv).1 hy (mem_filter.mp hv).2 xy
  exact mem_filter.mpr ⟨(mem_filter.mp hu).1,vy ▸ vu⟩

lemma leaf_next {R I : Finset V} (m : LeafCover G R I)
    {x : V} (hx : x ∈ I) (dx : inside G I x ≤ 1) (fx : inside G R x = 5) :
    ∃ y ∈ I, G.Adj x y ∧ inside G I y = 1 ∧ inside G R y = 5 := by
  obtain ⟨y,yi,xy⟩ := (inside_pos G).mp (m.hits x hx)
  have l := card_le_card (leaf_subset G m hx yi xy dx)
  rw [link_card,link_card] at l
  have a := inside_split G m.sub x
  have b := inside_split G m.sub y
  have c := m.hits y yi
  have d := m.deg y yi
  exact ⟨y,yi,xy,by omega,by omega⟩

lemma dense_four {R I : Finset V} (m : LeafCover G R I)
    (ic : I.card ≤ 4) (many : 34 ≤ twice G R) : 36 ≤ twice G R := by
  have one := sum_le_sum m.hits
  rw [sum_const,smul_eq_mul,mul_one] at one
  change I.card ≤ twice G I at one
  have mx : across G I R ≤ I.card*5 := ten_sum m.deg
  have count := twice_diff G m.sub
  have nil := m.nil
  have four : I.card = 4 := by omega
  obtain ⟨x,hx,dx,fx⟩ : ∃ x ∈ I, inside G I x ≤ 1 ∧ inside G R x = 5 := by
    by_contra! no
    have wt : ∀ x ∈ I, 2*inside G R x ≤ 8 + inside G I x := by
      intro x hx
      have := m.deg x hx
      have := m.hits x hx
      have := no x hx
      omega
    have t := sum_le_sum wt
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at t
    change 2*across G I R ≤ I.card*8 + twice G I at t
    omega
  obtain ⟨y,yi,xy,dy,fy⟩ := leaf_next G m hx dx fx
  let K := (I.erase x).erase y
  have yi' := mem_erase.mpr ⟨xy.ne.symm,yi⟩
  have kc : K.card = 2 := by
    unfold K
    rw [card_erase_of_mem yi',card_erase_of_mem hx,four]
  have ki : K ⊆ I := (erase_subset _ _).trans (erase_subset _ _)
  have cl : ∀ z ∈ K, ∀ w ∈ I, G.Adj z w → w ∈ K := by
    intro z hz w hw zw
    obtain ⟨zy,z'⟩ := mem_erase.mp hz
    have zx := (mem_erase.mp z').1
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,hw⟩⟩
    · rintro rfl
      exact zx (adjacent_unique G dy.le (ki hz) hx zw.symm xy.symm)
    · rintro rfl
      exact zy (adjacent_unique G dx (ki hz) yi zw.symm xy)
  have d : ∀ z ∈ K, inside G I z = 1 := by
    intro z hz
    have t := card_le_card (show links G I z ⊆ K.erase z from fun _ a =>
      mem_erase.mpr ⟨(mem_filter.mp a).2.ne.symm,cl z hz _ (mem_filter.mp a).1 (mem_filter.mp a).2⟩)
    rw [link_card,card_erase_of_mem hz,kc] at t
    have := m.hits z (ki hz)
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < K.card by omega)
  obtain ⟨w,wi,zw⟩ := (inside_pos G).mp (m.hits z (ki hz))
  have wk := cl z hz w wi zw
  have l := leaf_subset G m (ki hz) wi zw (d z hz).le
  have r := leaf_subset G m wi (ki hz) zw.symm (d w wk).le
  have t := card_le_card l
  have u := card_le_card r
  rw [link_card,link_card] at t u
  have g := inside_split G m.sub z
  have h := inside_split G m.sub w
  have i := d z hz
  have j := d w wk
  have e : inside G R z = inside G R w := by omega
  have K' : K = {z,w} := by
    exact (eq_of_subset_of_card_le (show ({z,w} : Finset V) ⊆ K by
      simp [Finset.subset_iff,hz,wk]) (by simp [kc,zw.ne])).symm
  have a := sum_erase_add I (inside G R) hx
  have b := sum_erase_add (I.erase x) (inside G R) yi'
  change across G (I.erase x) R + _ = across G I R at a
  change across G K R + _ = across G (I.erase x) R at b
  have zc : across G K R = inside G R z + inside G R w := by simp [across,K',zw.ne]
  have f := twice_diff G m.sub
  have di := sum_erase_add I (inside G I) hx
  have dj := sum_erase_add (I.erase x) (inside G I) yi'
  change across G (I.erase x) I + _ = twice G I at di
  change across G K I + _ = across G (I.erase x) I at dj
  have k : across G K I = 2 := by rw [across,ten_uniform d,kc]
  omega

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma leaf_of_marks {R I : Finset V} (m : MarkGraph G R I)
    (nil : twice G (R \ I) = 0) : LeafCover G R I := by
  refine ⟨m.sub,m.deg,m.hits,nil,?_⟩
  intro x hx u hu
  obtain ⟨y,hy,a,_⟩ := m.pair x hx u hu u hu (.inr rfl)
  exact ⟨y,hy,a⟩

lemma marked_small_degree {R I : Finset V} (m : MarkGraph G R I)
    (nil : twice G (R \ I) = 0) (ic : I.card = 5)
    (edges : twice G R = 36) :
    ∃ x ∈ I, inside G R x = 5 ∧ inside G I x ≤ 2 := by
  by_contra! no
  have wt : ∀ x ∈ I, 2*inside G R x ≤ 7 + inside G I x := by
    intro x hx
    have := m.deg x hx
    have := m.hits x hx
    have := no x hx
    omega
  have q := sum_le_sum wt
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at q
  change 2*across G I R ≤ I.card*7 + twice G I at q
  have := twice_diff G m.sub
  omega

lemma marked_link {R I : Finset V} (m : MarkGraph G R I)
    {x y : V} (hx : x ∈ I) (hy : y ∈ I) (xy : G.Adj x y)
    (dx : inside G I x = 2) (fx : inside G R x = 5)
    (le : links G (R \ I) x ⊆ links G (R \ I) y)
    (nil : twice G (R \ I) = 0) :
    links G (R \ I) x = links G (R \ I) y ∧ inside G I y ≤ 2 := by
  have p := inside_split G m.sub x
  have q := inside_split G m.sub y
  have r := m.deg y hy
  have t := card_le_card le
  rw [link_card,link_card] at t
  refine ⟨?_,by omega⟩
  by_cases dy : inside G I y ≤ 1
  · exact Subset.antisymm le (leaf_subset G (leaf_of_marks G m nil) hy hx xy.symm dy)
  exact eq_of_subset_of_card_le le (by rw [link_card,link_card];omega)

lemma touch_two {R I : Finset V} (m : LeafCover G R I)
    (active : ∀ x ∈ R, 0 < inside G R x) :
    ∀ x ∈ R \ I, 2 ≤ inside G I x := by
  intro x hx
  obtain ⟨xr,xi⟩ := mem_sdiff.mp hx
  obtain ⟨y,yr,xy⟩ := (inside_pos G).mp (active _ xr)
  have yi : y ∈ I := by
    by_contra bad
    have u := single_le_sum (f:=inside G (R \ I)) (fun _ _ => Nat.zero_le _) hx
    change inside G (R \ I) x ≤ twice G (R \ I) at u
    have t := (inside_pos G).mpr (show ∃ z ∈ R \ I, G.Adj x z from ⟨y,mem_sdiff.mpr ⟨yr,bad⟩,xy⟩)
    have := m.nil
    omega
  obtain ⟨z,hz,zx⟩ := m.pair y yi x (mem_filter.mpr ⟨hx,xy.symm⟩)
  obtain ⟨zi,yz⟩ := mem_filter.mp hz
  by_contra! bad
  exact yz.ne (adjacent_unique G (by omega : inside G I x ≤ 1) yi zi xy zx.symm)

lemma edge_unique59 {K : Finset V} (b : twice G K ≤ 2)
    {x y : V} (hx : x ∈ K) (hy : y ∈ K) (xy : G.Adj x y) :
    ∀ z ∈ K, ∀ u ∈ K, G.Adj z u → z = x ∨ z = y := by
  intro z hz u hu zu
  by_contra! ne
  have p := (inside_pos G).mpr (show ∃ t ∈ K, G.Adj x t from ⟨y,hy,xy⟩)
  have q := (inside_pos G).mpr (show ∃ t ∈ K, G.Adj y t from ⟨x,hx,xy.symm⟩)
  have r := (inside_pos G).mpr (show ∃ t ∈ K, G.Adj z t from ⟨u,hu,zu⟩)
  have y' := mem_erase.mpr ⟨xy.ne.symm,hy⟩
  have z' := mem_erase.mpr ⟨ne.2,mem_erase.mpr ⟨ne.1,hz⟩⟩
  have f := single_le_sum (f:=inside G K) (fun _ _ => Nat.zero_le _) z'
  have g := sum_erase_add K (inside G K) hx
  have t := sum_erase_add (K.erase x) (inside G K) y'
  unfold twice at b
  omega

lemma small_rest59 {R I : Finset V} (m : MarkGraph G R I)
    (nil : twice G (R \ I) = 0)
    (active : ∀ x ∈ R, 0 < inside G R x)
    (tri : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ∃ z ∈ R, G.Adj x z ∧ G.Adj y z)
    (edges : twice G R = 36) (many : 7 ≤ (R \ I).card) {x y : V}
    (hx : x ∈ I) (hy : y ∈ I) (xy : G.Adj x y)
    (dx : inside G I x = 2) (eq : links G (R \ I) x = links G (R \ I) y) :
    twice G ((I.erase x).erase y) ≤ 2 := by
  have two := touch_two G (leaf_of_marks G m nil) active
  have p := sum_le_sum two
  rw [sum_const,smul_eq_mul] at p
  change _ ≤ across G (R \ I) I at p
  rw [across_sym] at p
  have q := across_diff G m.sub I
  change across G I R = twice G I + _ at q
  have cost := twice_diff G m.sub
  have a := (delete_data G hx).2
  have b := (delete_data G (mem_erase.mpr ⟨xy.ne.symm,hy⟩)).2
  have cy := inside_erase G hx y
  rw [if_pos xy] at cy
  by_contra! bad
  have dy : inside G I y = 1 := by omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((links G I x).erase y).card by
    rw [card_erase_of_mem (show y ∈ links G I x from mem_filter.mpr ⟨hy,xy⟩),link_card,dx]
    decide)
  obtain ⟨zy,zt⟩ := mem_erase.mp hz
  obtain ⟨zi,xz⟩ := mem_filter.mp zt
  obtain ⟨w,wr,xw,zw⟩ := tri _ (m.sub hx) _ (m.sub zi) xz
  have wi : w ∉ I := by
    intro wi
    have wy := card_two_unique (show (links G I x).card ≤ 2 by rw [link_card,dx])
      zt (show y ∈ links G I x from mem_filter.mpr ⟨hy,xy⟩) zy.symm
      (show w ∈ links G I x from mem_filter.mpr ⟨wi,xw⟩) zw.ne.symm
    subst w
    exact xz.ne (adjacent_unique G dy.le hx zi xy.symm zw.symm)
  have wo := mem_sdiff.mpr ⟨wr,wi⟩
  have yw : G.Adj y w := (mem_filter.mp (eq.le (show w ∈ links G (R \ I) x from
    mem_filter.mpr ⟨wo,xw⟩))).2
  have val : 3 ≤ inside G I w := by
    have sub : ({x,y,z} : Finset V) ⊆ links G I w := by
      simp [Finset.subset_iff,links,hx,hy,zi,xw.symm,yw.symm,zw.symm]
    have c := card_le_card sub
    rw [link_card] at c
    simpa [xy.ne,xz.ne,zy.symm] using c
  have k := sum_lt_sum two ⟨w,wo,by omega⟩
  rw [sum_const,smul_eq_mul] at k
  change _ < across G (R \ I) I at k
  rw [across_sym] at k
  omega

lemma book59 {R I : Finset V} (m : MarkGraph G R I)
    (nil : twice G (R \ I) = 0) (ic : I.card = 5)
    (active : ∀ x ∈ R, 0 < inside G R x)
    (tri : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ∃ z ∈ R, G.Adj x z ∧ G.Adj y z)
    (edges : twice G R = 36) (many : 7 ≤ (R \ I).card) :
    ∃ x ∈ I, inside G I x = 1 ∧ inside G R x = 5 := by
  obtain ⟨x,hx,fx,dx⟩ := marked_small_degree G m nil ic edges
  have t := m.hits _ hx
  by_cases l : inside G I x = 1
  · exact ⟨x,hx,l,fx⟩
  have d : inside G I x = 2 := by omega
  obtain ⟨y,hy,le⟩ := shared_links G m hx dx (.inl fx)
  obtain ⟨yi,xy⟩ := mem_filter.mp hy
  obtain ⟨eq,_⟩ := marked_link G m hx yi xy d fx le nil
  let K := (I.erase x).erase y
  have rest := small_rest59 G m nil active tri edges many hx yi xy d eq
  let Z := (R \ I) \ links G (R \ I) x
  have zc : 4 ≤ Z.card := by
    unfold Z
    rw [card_sdiff_of_subset (show links G (R \ I) x ⊆ R \ I from filter_subset _ _),link_card]
    have := inside_split G m.sub x
    omega
  have p := leaf_of_marks G m nil
  have two := touch_two G p active
  have pair : ∀ z ∈ Z, ∃ u ∈ K, ∃ w ∈ K, G.Adj u w ∧ G.Adj z u ∧ G.Adj z w := by
    intro z hz
    obtain ⟨zo,zx⟩ := mem_sdiff.mp hz
    have sub : ∀ u ∈ I, G.Adj z u → u ∈ K := by
      intro u ui zu
      refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,ui⟩⟩
      · rintro rfl
        exact zx (eq.ge (mem_filter.mpr ⟨zo,zu.symm⟩))
      · rintro rfl
        exact zx (mem_filter.mpr ⟨zo,zu.symm⟩)
    obtain ⟨u,ui,zu⟩ := (inside_pos G).mp (show 0 < inside G I z from by have := two z zo;omega)
    obtain ⟨w,ww,wz⟩ := p.pair u ui z (mem_filter.mpr ⟨zo,zu.symm⟩)
    exact ⟨u,sub u ui zu,w,sub w (mem_filter.mp ww).1 wz.symm,(mem_filter.mp ww).2,zu,wz.symm⟩
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Z.card by omega)
  obtain ⟨a,ak,b,bk,ab,_,_⟩ := pair z hz
  have sub : Z ⊆ links G (R \ I) a := by
    intro w hw
    obtain ⟨u,uk,v,vk,uv,wu,wv⟩ := pair w hw
    have unique := edge_unique59 G rest ak bk ab
    refine mem_filter.mpr ⟨(mem_sdiff.mp hw).1,?_⟩
    rcases unique _ uk _ vk uv with rfl|e
    · exact wu.symm
    have va := (unique _ vk _ uk uv.symm).resolve_right (fun q => uv.ne (e.trans q.symm))
    exact va ▸ wv.symm
  have ai := (mem_erase.mp (mem_erase.mp ak).2).2
  have u := card_le_card sub
  rw [link_card] at u
  have := m.deg a ai
  have := m.hits a ai
  have := inside_split G m.sub a
  exact ⟨a,ai,by omega,by omega⟩

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
structure Star59 (D R I Z : Finset V) (a b : V) : Prop where
  pair : G.Adj a b
  left : a ∈ I
  right : b ∈ I
  leaves : Z ⊆ R \ I
  inD : R ⊆ D
  sub : I ⊆ R
  linkA : ∀ x ∈ D, G.Adj a x ↔ x = b ∨ x ∈ Z
  linkB : ∀ x ∈ D, G.Adj b x ↔ x = a ∨ x ∈ Z

lemma star59 {R I U : Finset V} (m : MarkGraph G R I)
    (active : ∀ x ∈ R, 0 < inside G R x)
    (tri : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ∃ z ∈ R, G.Adj x z ∧ G.Adj y z)
    (edges : twice G R = 36) (many : 7 ≤ (R \ I).card)
    (nil : twice G (R \ I) = 0) (ic : I.card = 5)
    (low : R ⊆ roots G U) : ∃ a b Z, Star59 G U R I Z a b := by
  obtain ⟨x,hx,dx,fx⟩ := book59 G m nil ic active tri edges many
  obtain ⟨y,hy,xy,dy,fy⟩ := mark_leaf G m hx dx.le fx
  let Z := links G (R \ I) x
  have p := leaf_of_marks G m nil
  have eq : Z = links G (R \ I) y := Subset.antisymm (leaf_subset G p hx hy xy dx.le)
    (leaf_subset G p hy hx xy.symm dy.le)
  have ru := low.trans (filter_subset _ _)
  have both : ∀ u ∈ I, ∀ v ∈ I, G.Adj u v → inside G I u = 1 → inside G R u = 5 →
      ∀ z ∈ U, G.Adj u z ↔ z = v ∨ z ∈ links G (R \ I) u := by
    intro u ui v vi uv du fu z zu
    constructor
    · intro uz
      by_cases zi : z ∈ I
      · exact .inl (adjacent_unique G du.le zi vi uz uv)
      have e : links G R u = links G U u := by
        apply eq_of_subset_of_card_le (fun _ t => mem_filter.mpr
          ⟨ru (mem_filter.mp t).1,(mem_filter.mp t).2⟩)
        change (links G U u).card ≤ (links G R u).card
        rw [link_card,link_card,fu,(mem_filter.mp (low (m.sub ui))).2]
      have zr := (mem_filter.mp (e.ge (mem_filter.mpr ⟨zu,uz⟩))).1
      exact .inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨zr,zi⟩,uz⟩)
    · rintro (rfl|h)
      · exact uv
      · exact (mem_filter.mp h).2
  exact ⟨x,y,Z,xy,hx,hy,filter_subset _ _,ru,m.sub,both _ hx _ hy xy dx fx,
    fun z zu => by rw [eq];exact both _ hy _ hx xy.symm dy fy z zu⟩

lemma tip59 {R I U Z : Finset V} {a b : V} (s : Star59 G U R I Z a b)
    (m : MarkGraph G R I) (nil : twice G (R \ I) = 0) (ic : I.card = 5)
    (active : ∀ x ∈ R, 0 < inside G R x)
    (edges : twice G R = 36) (many : 7 ≤ (R \ I).card)
    {z : V} (zi : z ∈ I) (za : z ≠ a) (zb : z ≠ b) :
    inside G Z z ≤ 1 := by
  have two := touch_two G (leaf_of_marks G m nil) active
  have extra : ∀ x ∈ R \ I, 2 + (if x ∈ links G Z z then 1 else 0) ≤ inside G I x := by
    intro x xx
    split
    · rename_i hx
      obtain ⟨xz,zx⟩ := mem_filter.mp hx
      have xu := s.inD (mem_sdiff.mp xx).1
      have xa := ((s.linkA x xu).mpr (.inr xz)).symm
      have xb := ((s.linkB x xu).mpr (.inr xz)).symm
      have ai := s.left
      have bi := s.right
      have sub : ({a,b,z} : Finset V) ⊆ links G I x := by
        simp [Finset.subset_iff,links,ai,bi,zi,xa,xb,zx.symm]
      have c := card_le_card sub
      rw [link_card] at c
      simpa [s.pair.ne,za.symm,zb.symm] using c
    · exact two _ xx
  have p := sum_le_sum extra
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_boole,Nat.cast_id,
    show (R \ I).filter (fun x => x ∈ links G Z z) = links G Z z by
      exact filter_mem_eq_inter.trans (inter_eq_right.mpr ((filter_subset _ _).trans s.leaves)),
    link_card] at p
  change _ ≤ across G (R \ I) I at p
  rw [across_sym] at p
  have q := across_diff G m.sub I
  change across G I R = twice G I + _ at q
  have cost := twice_diff G m.sub
  have t := sum_le_sum m.hits
  rw [sum_const,smul_eq_mul,ic] at t
  change _ ≤ twice G I at t
  omega

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def FirstThree (E P : Finset V) : Prop :=
  ∀ Z ⊆ P, Z.Nonempty → ∃ z ∈ Z, inside G (Z ∪ (E \ P)) z ≤ 3

lemma ordered59 {E : Finset V} (w : Weak G E) (k : ℕ) (size : k ≤ E.card) :
    ∃ P, P.card = k ∧ Peel G E P ∧ FirstThree G E P ∧
      (twice G E = twice G (E \ P) + 6*k → FinalThree G E P ∧ NoTwins G E P) := by
  induction k generalizing E with
  | zero =>
    obtain ⟨P,p,q,_⟩ := peel_with_capacity G w 0 (Nat.zero_le _)
    refine ⟨P,p,q,?_,fun _ => ⟨?_,?_⟩⟩
    · intro Z zp ne
      have := card_le_card zp
      have := card_pos.mpr ne
      omega
    · intro Z zp ne
      have := card_le_card zp
      have := card_pos.mpr ne
      omega
    · intro x hx
      rw [card_eq_zero.mp p] at hx
      exact (notMem_empty _ hx).elim
  | succ k ih =>
    obtain ⟨x,hx,dx⟩ := weak_point G w (card_pos.mp (by omega))
    have next : Weak G (E.erase x) := fun a => w (strong_mono G a (erase_subset _ _))
    obtain ⟨P,pc,p,cap,ok⟩ := ih next (by rw [card_erase_of_mem hx];omega)
    have nx : x ∉ P := fun a => notMem_erase x E (p.sub a)
    have sz := card_insert_of_notMem nx
    have eq : E \ insert x P = E.erase x \ P := by ext; simp;tauto
    have e := (delete_data G hx).2
    have dd := inside_erase G hx x
    simp at dd
    refine ⟨insert x P,by omega,⟨?_,?_,?_⟩,?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|h'
      · exact hx
      · exact (mem_erase.mp (p.sub h')).2
    · rw [eq]
      have := p.cap
      omega
    · rw [eq]
      intro z hz
      rcases mem_insert.mp hz with rfl|h'
      · exact le_trans (inside_mono G (show E.erase z \ P ⊆ E from
          fun _ a => (mem_erase.mp (mem_sdiff.mp a).1).2) z) (by omega)
      · exact p.ends _ h'
    · intro Z zp ne
      by_cases xz : x ∈ Z
      · have sub : Z ∪ (E \ insert x P) ⊆ E :=
          union_subset (zp.trans (insert_subset hx (p.sub.trans (erase_subset _ _)))) sdiff_subset
        exact ⟨x,xz,(inside_mono G sub x).trans (by omega)⟩
      rw [eq]
      exact cap Z (fun _ a => (mem_insert.mp (zp a)).resolve_left (fun q => xz (q ▸ a))) ne
    intro exactE
    rw [eq] at exactE
    have lim := p.cap
    obtain ⟨last,nt⟩ := ok (by omega)
    have first : inside G (E.erase x) x = 3 := by omega
    constructor
    · intro Z zp ne
      by_cases left : (Z.erase x).Nonempty
      · obtain ⟨z,ze,dz⟩ := last (Z.erase x) (by
          intro v hv
          exact (mem_insert.mp (zp (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1) left
        refine ⟨z,(mem_erase.mp ze).2,dz.trans (inside_mono G ?_ _)⟩
        intro i hi
        obtain ⟨ie,iz⟩ := mem_sdiff.mp hi
        exact mem_sdiff.mpr ⟨(mem_erase.mp ie).2,fun a =>
          iz (mem_erase.mpr ⟨(mem_erase.mp ie).1,a⟩)⟩
      obtain ⟨z,zz⟩ := ne
      have all : ∀ v ∈ Z, v = x := fun v a => by
        by_contra no
        exact left ⟨v,mem_erase.mpr ⟨no,a⟩⟩
      refine ⟨z,zz,?_⟩
      rw [all z zz]
      exact first.ge.trans (inside_mono G (fun i hi => mem_sdiff.mpr
        ⟨(mem_erase.mp hi).2,fun a => (mem_erase.mp hi).1 (all i a)⟩) x)
    · have sep : ∀ y ∈ P, G.Adj x y →
          (∀ z ∈ E, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z)) → False := by
        intro y yp xy same
        have hy := p.sub yp
        obtain ⟨z,zs,dz⟩ := last {y} (singleton_subset_iff.mpr yp) (singleton_nonempty y)
        have zy := mem_singleton.mp zs
        subst z
        have b := dz.trans (inside_mono G sdiff_subset y)
        have sub : links G (E.erase x) y ⊆ (links G (E.erase x) x).erase y := by
          intro v hv
          obtain ⟨ve,yv⟩ := mem_filter.mp hv
          obtain ⟨vx,vu⟩ := mem_erase.mp ve
          exact mem_erase.mpr ⟨yv.ne.symm,mem_filter.mpr ⟨ve,(same v vu vx yv.ne.symm).mpr yv⟩⟩
        have le := card_le_card sub
        rw [card_erase_of_mem (show y ∈ links G (E.erase x) x from mem_filter.mpr ⟨hy,xy⟩),link_card,link_card] at le
        omega
      intro u hu v hv uv same
      rcases mem_insert.mp hu with rfl|up
      · exact sep v ((mem_insert.mp hv).resolve_left uv.ne.symm) uv same
      rcases mem_insert.mp hv with rfl|vp
      · exact sep u up uv.symm (fun z hz zv zu => (same z hz zu zv).symm)
      exact nt u up v vp uv (fun z hz => same z (mem_erase.mp hz).2)

end
lemma held59 {U D P T R I Z : Finset V} {a b : V}
    (s : Star59 G U R I Z a b)
    (eq : D = P ∪ T) (f : Fan G U T)
    (nt : NoTwins G (U \ T) P) (rd : R ⊆ D) :
    T ⊆ insert a (insert b Z) := by
  have one : a ∈ T ∨ b ∈ T := by
    by_contra! bad
    have ap : a ∈ P := (mem_union.mp (show a ∈ P ∪ T from eq ▸ rd (s.sub s.left))).resolve_right bad.1
    have bp : b ∈ P := (mem_union.mp (show b ∈ P ∪ T from eq ▸ rd (s.sub s.right))).resolve_right bad.2
    apply nt a ap b bp s.pair
    intro z hz za zb
    have zu := (mem_sdiff.mp hz).1
    rw [s.linkA z zu,s.linkB z zu,or_iff_right za,or_iff_right zb]
  intro x hx
  by_cases xa : x = a
  · exact mem_insert.mpr (.inl xa)
  by_cases xb : x = b
  · exact mem_insert_of_mem (mem_insert.mpr (.inl xb))
  refine mem_insert_of_mem (mem_insert_of_mem ?_)
  rcases one with at'|bt
  · exact ((s.linkA x (f.sub hx)).mp (f.adj _ at' _ hx (Ne.symm xa))).resolve_left xb
  · exact ((s.linkB x (f.sub hx)).mp (f.adj _ bt _ hx (Ne.symm xb))).resolve_left xa

lemma book_stop59 (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 28 ≤ Fintype.card V) {U D P T R I Z L : Finset V} {a b u v : V}
    (s : Star59 G U R I Z a b)
    (eq : D = P ∪ T) (f : Fan G U T)
    (nt : NoTwins G (U \ T) P) (first : FirstThree G (U \ T) P)
    (du : D ⊆ U) (rd : R ⊆ D)
    (tip : ∀ z ∈ I, z ≠ a → z ≠ b → inside G Z z ≤ 1)
    (rl : R ⊆ L) (low : ∀ x ∈ L, inside G U x = 5)
    (cv : ∀ x ∈ L, ∀ y ∈ L, G.Adj x y → x ∈ I ∨ y ∈ I)
    (rest : ∀ x ∈ D, x ∉ L → x = u ∨ x = v)
    (ud : u ∈ D) (hu : inside G U u = 6) (hv : inside G U v = 6)
    (uv : G.Adj u v) (same : ∀ z ∈ Z, G.Adj u z ↔ G.Adj v z) : False := by
  let B := insert a (insert b Z)
  have bl : B ⊆ L := insert_subset (rl (s.sub s.left)) (insert_subset (rl (s.sub s.right))
    (s.leaves.trans (sdiff_subset.trans rl)))
  have tb : T ⊆ B := held59 G s eq f nt rd
  have up : u ∈ P \ B := by
    have ub : u ∉ B := fun q => by have := low _ (bl q);omega
    exact mem_sdiff.mpr ⟨(mem_union.mp (show u ∈ P ∪ T from eq ▸ ud)).resolve_right
      (fun a => ub (tb a)),ub⟩
  obtain ⟨x,hx,bound⟩ := first (P \ B) sdiff_subset ⟨u,up⟩
  obtain ⟨xp,xb⟩ := mem_sdiff.mp hx
  have xd : x ∈ D := eq.symm ▸ mem_union_left _ xp
  have xu := du xd
  have sub : U \ B ⊆ (P \ B) ∪ ((U \ T) \ P) := by
    intro y hy
    obtain ⟨yu,yb⟩ := mem_sdiff.mp hy
    by_cases yp : y ∈ P
    · exact mem_union_left _ (mem_sdiff.mpr ⟨yp,yb⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨yu,fun t => yb (tb t)⟩,yp⟩)
  have c := (inside_mono G sub x).trans bound
  have sub' : B ⊆ U := by
    intro z hz
    rcases mem_insert.mp hz with rfl|t
    · exact s.inD (s.sub s.left)
    rcases mem_insert.mp t with rfl|q
    · exact s.inD (s.sub s.right)
    exact s.inD (mem_sdiff.mp (s.leaves q)).1
  have d := inside_split G sub' x
  simp only [B,mem_insert,not_or] at xb
  have xa : ¬ G.Adj a x := fun e => Or.elim ((s.linkA x xu).mp e) xb.2.1 xb.2.2
  have xb' : ¬ G.Adj b x := fun e => Or.elim ((s.linkB x xu).mp e) xb.1 xb.2.2
  have p : links G B x ⊆ Z := by
    intro z hz
    obtain ⟨zb,xz⟩ := mem_filter.mp hz
    rcases mem_insert.mp zb with rfl|t
    · exact (xa xz.symm).elim
    rcases mem_insert.mp t with rfl|q
    · exact (xb' xz.symm).elim
    exact q
  have q := card_le_card (show links G B x ⊆ links G Z x from
    fun _ t => mem_filter.mpr ⟨p t,(mem_filter.mp t).2⟩)
  rw [link_card,link_card] at q
  by_cases xl : x ∈ L
  · have l := low _ xl
    obtain ⟨z,zz,xz⟩ := (inside_pos G).mp (show 0 < inside G Z x by omega)
    have xi := (cv x xl z (bl (mem_insert_of_mem (mem_insert_of_mem zz))) xz).resolve_right
      (mem_sdiff.mp (s.leaves zz)).2
    have := tip _ xi xb.1 xb.2.1
    omega
  have alt := rest x xd xl
  have dx : inside G U x = 6 := by rcases alt with rfl|rfl <;> assumption
  have ua : u ≠ a := fun t => by have := low a (rl (s.sub s.left));rw [t] at hu;omega
  have ub : u ≠ b := fun t => by have := low b (rl (s.sub s.right));rw [t] at hu;omega
  have va : v ≠ a := fun t => by have := low a (rl (s.sub s.left));rw [t] at hv;omega
  have vb : v ≠ b := fun t => by have := low b (rl (s.sub s.right));rw [t] at hv;omega
  obtain ⟨W,w,wc⟩ := exists_subset_card_eq (show 3 ≤ (links G Z x).card by rw [link_card];omega)
  refine pair_obstacle G h hn n (T:=W) s.pair ua ub va vb uv.ne ?_ (.inr ⟨wc,uv⟩)
  intro z zw
  obtain ⟨zz,xz⟩ := mem_filter.mp (w zw)
  have zu := s.inD (mem_sdiff.mp (s.leaves zz)).1
  refine ⟨(s.linkA z zu).mpr (.inr zz),(s.linkB z zu).mpr (.inr zz),?_⟩
  rcases alt with rfl|rfl
  · exact ⟨xz,(same _ zz).mp xz⟩
  · exact ⟨(same _ zz).mpr xz,xz⟩

def Charge12 (U : Finset V) : Prop :=
  ∀ R ⊆ U, R.card = 15 → ∀ T ⊆ R, Fan G U T → 14 + across G T (U \ R) ≤ across G R (U \ R)

structure Turn12 (A : Finset V) : Prop where
  bound : LevelBounds G A
  cap : ∀ U, Level G A U 1 → Charge12 G U
  tri : ∀ U, Level G A U 1 → Incident16 G U (roots G U)

lemma prefix12 (h : Eight G)
    {A U : Finset V}
    (small : ∀ Z : Finset V, Z.card = 28 → twice G Z ≤ 156)
    (b : LevelBounds G A) (s : Level G A U 1)
    (other : ∀ T, Fan G U T → Opp13 G (Uᶜ ∪ T) T 3) :
    Charge12 G U := by
  intro R ru rc T tr f
  obtain ⟨Q,qc⟩ := other T f
  have eq : (Uᶜ ∪ T) \ T = Uᶜ := by
    ext z
    have a : z ∈ T → z ∈ U := fun b => f.sub b
    simp
    tauto
  rw [eq] at qc
  obtain ⟨q,qs,qe,qk⟩ := qc
  let P := R \ T
  have pc : P.card = 12 := by unfold P;rw [card_sdiff_of_subset tr,rc,f.size]
  have p : P ⊆ U \ T := fun _ a => mem_sdiff.mpr ⟨ru (mem_sdiff.mp a).1,(mem_sdiff.mp a).2⟩
  have pu : P ⊆ U := p.trans sdiff_subset
  have d : Disjoint P T := disjoint_left.mpr fun _ a t => (mem_sdiff.mp a).2 t
  have pt : P ∪ T = R := sdiff_union_of_subset tr
  have e := swap_identity G h f.sub p q
  rw [pt] at e
  have a₁ : Disjoint (U \ P) Q :=
    disjoint_left.mpr fun _ a t => mem_compl.mp (q t) (mem_sdiff.mp a).1
  have a₂ : Disjoint R Q :=
    disjoint_left.mpr fun _ a t => mem_compl.mp (q t) (ru a)
  have a := b.top 2 (by decide) ((U \ P) ∪ Q) (by
    rw [card_union_of_disjoint a₁,card_sdiff_of_subset pu,s.size]
    have := s.size
    have := card_le_card pu
    omega)
  have z := small (R ∪ Q) (by rw [card_union_of_disjoint a₂,rc,qs])
  have te := (fan_contacts G f p).1
  have t : across G T U = 15 := by rw [across,ten_uniform f.low,f.size]
  have a' := across_sum G d U
  have b' := across_sum G d T
  rw [pt] at a' b'
  change across G R T = across G P T + twice G T at b'
  have c' := across_diff G ru T
  rw [across_sym G T R] at c'
  have diff : (U \ T) \ P = U \ R := by rw [← pt];ext;simp;tauto
  rw [diff] at e
  have u := twice_diff G f.sub
  have v := twice_diff G ru
  have l := s.edges
  have c := across_diff G ru R
  change across G R U = twice G R + _ at c
  omega

structure Raw12 (A U D L M : Finset V) (r u v : V) : Prop where
  turn : Turn12 G A
  lev : Level G A U 1
  sub : D ⊆ U
  size : D.card = 15
  deg : across G D (U \ D) = 19
  out : r ∈ Uᶜ
  term : inside G Uᶜ r = 3
  marks : M = links G U r
  mc : M.card = 5
  ml : M ⊆ L
  ld : L ⊆ D
  low : ∀ x ∈ L, inside G U x = 5
  bd : ∀ x ∈ L, inside G (U \ D) x ≤ 3
  side : ∀ x ∈ D, x ∉ L → x = u ∨ x = v
  ud : u ∈ D
  vd : v ∈ D
  du : inside G U u = 6
  dv : inside G U v = 6
  diff : u ≠ v
  lower : 34 ≤ twice G L
  mx : twice G L ≤ 36

lemma raw_cover (h : Eight G) {A U D L M : Finset V} {r u v : V} (s : Raw12 G A U D L M r u v)
    {x y : V} (xl : x ∈ L) (yl : y ∈ L) (xy : G.Adj x y) : x ∈ M ∨ y ∈ M := by
  rw [s.marks]
  have root : L ⊆ roots G U := fun _ a => mem_filter.mpr ⟨s.sub (s.ld a),s.low _ a⟩
  exact (level_cover G h s.turn.bound s.lev s.out s.term.le _ (root xl) _ (root yl) xy).imp
    (fun rx => mem_filter.mpr ⟨s.sub (s.ld xl),rx⟩)
    (fun ry => mem_filter.mpr ⟨s.sub (s.ld yl),ry⟩)

lemma isolate_hit {A U D L M : Finset V} {r u v : V} (s : Raw12 G A U D L M r u v)
    {x : V} (xl : x ∈ L) (no : ∀ y ∈ L, ¬G.Adj x y) :
    G.Adj x u ∧ G.Adj x v ∧ inside G (U \ D) x = 3 := by
  have sub : links G D x ⊆ {u,v} := by
    intro i hi
    obtain ⟨id',xi⟩ := mem_filter.mp hi
    have := s.side i id' (fun l => no _ l xi)
    simpa using this
  have le := card_le_card sub
  rw [link_card,card_insert_of_notMem (by simpa using s.diff),card_singleton] at le
  have l := inside_split G s.sub x
  have := s.low x xl
  have := s.bd x xl
  have eq := eq_of_subset_of_card_le sub (by
    rw [link_card,card_insert_of_notMem (by simpa using s.diff),card_singleton];omega)
  exact ⟨(mem_filter.mp (show u ∈ links G D x by rw [eq];simp)).2,
    (mem_filter.mp (show v ∈ links G D x by rw [eq];simp)).2,by omega⟩

lemma swap12 (h : Eight G) {A U D L M : Finset V} {r u v : V} (s : Raw12 G A U D L M r u v)
    {x : V} (xl : x ∈ L) (xm : x ∉ M) (no : ∀ y ∈ L, ¬G.Adj x y) :
    ∃ W R, Level G A W 1 ∧ R ⊆ W ∧ R.card = 15 ∧ W \ R = U \ D ∧
      across G R (W \ R) = 16 ∧
      (∀ y ∈ D, y ≠ x → y ∈ R) ∧
      ∀ y ∈ R, y ∈ roots G W ↔ y = r ∨ y ∈ D ∧ y ∉ M := by
  have xd := s.ld xl
  have dx := s.low x xl
  obtain ⟨xu',xv',bx⟩ := isolate_hit G s xl no
  have xu := s.sub xd
  have ro := mem_compl.mp s.out
  have rd : r ∉ D := fun a => ro (s.sub a)
  have rx : ¬G.Adj r x := fun a => xm (s.marks.symm ▸ (show x ∈ links G U r from mem_filter.mpr ⟨xu,a⟩))
  obtain ⟨_,j,_⟩ := up_level G h s.turn.bound s.lev (by decide) s.out s.term.le
  have xi : x ∈ insert r U := mem_insert_of_mem xu
  have di : ∀ y ∈ D, inside G (insert r U) y = inside G U y + (if y ∈ M then 1 else 0) := by
    intro y hy
    rw [s.marks,links,inside,sum_insert ro]
    simp [s.sub hy,G.adj_comm r y,inside,add_comm]
  have xu' : x ∈ roots G (insert r U) := mem_filter.mpr ⟨xi,by rw [di x xd,dx,if_neg xm]⟩
  let U' := (insert r U).erase x
  let D' := (insert r D).erase x
  have sub : D' ⊆ U' := erase_subset_erase x (insert_subset_insert r s.sub)
  have xi' : x ∈ insert r D := mem_insert_of_mem xd
  have eq : U' \ D' = U \ D := by
    ext y
    by_cases a : y = x
    · simp [U',D',a,xd]
    by_cases b : y = r
    · simp [U',D',b,ro]
    simp [U',D',a,b]
  have lev := down_level G j xu'
  have mr : M = links G D r := by
    ext y
    constructor
    · intro a
      exact mem_filter.mpr ⟨s.ld (s.ml a),(mem_filter.mp (show y ∈ links G U r from s.marks ▸ a)).2⟩
    · intro a
      rw [s.marks]
      exact mem_filter.mpr ⟨s.sub (mem_filter.mp a).1,(mem_filter.mp a).2⟩
  have mc := s.mc
  rw [mr,link_card] at mc
  have br : inside G (U \ D) r = 0 := by
    have a := s.mc
    rw [s.marks,link_card] at a
    have := inside_split G s.sub r
    omega
  refine ⟨U',D',lev,sub,?_,eq,?_,fun _ a b => mem_erase.mpr ⟨b,mem_insert_of_mem a⟩,?_⟩
  · unfold D'
    rw [card_erase_of_mem xi',card_insert_of_notMem rd,s.size]
  · have g := sum_erase_add (insert r D) (inside G (U \ D)) xi'
    rw [sum_insert rd] at g
    change across G D' (U \ D) + _ = _ + across G D (U \ D) at g
    rw [eq]
    have := s.deg
    omega
  intro y yd
  have dy := inside_erase G xi y
  rw [show (insert r U).erase x = U' from rfl] at dy
  rcases mem_insert.mp (mem_erase.mp yd).2 with rfl|z
  · have e := inside_erase G (mem_insert_self y U) y
    rw [erase_insert ro] at e
    have a := s.mc
    rw [s.marks,link_card] at a
    rw [if_neg (fun t => rx t.symm)] at dy
    simp only [G.loopless.irrefl,if_false,zero_add] at e
    exact iff_of_true (mem_filter.mpr ⟨sub yd,by omega⟩) (.inl rfl)
  have yr : y ≠ r := fun p => rd (p ▸ z)
  rw [di y z]
    at dy
  have g : inside G U y = 5 + (if G.Adj x y then 1 else 0) := by
    by_cases yl : y ∈ L
    · rw [s.low _ yl,if_neg (no _ yl)]
    rcases s.side y z yl with rfl|rfl
    · rw [s.du,if_pos xu']
    · rw [s.dv,if_pos xv']
  simp only [roots,mem_filter,sub yd,true_and,yr,false_or,z]
  rw [g] at dy
  by_cases ym : y ∈ M <;> simp [ym] at dy ⊢ <;> omega

lemma raw59 (h : Eight G) {A U D L M : Finset V} {r u v : V} (s : Raw12 G A U D L M r u v)
    {x : V} (xl : x ∈ L) (xm : x ∉ M) (no : ∀ y ∈ L, ¬G.Adj x y)
    {i z : V} (id' : i ∈ D) (di : inside G U i = 6) (bi : inside G (U \ D) i = 0)
    (zl : z ∈ L) (zm : z ∉ M) (zx : z ≠ x) (iz : G.Adj i z) :
    inside G (U \ D) z ≤ 2 ∧ ∃ w ∈ D, w ∉ L ∧ G.Adj i w ∧ G.Adj z w := by
  obtain ⟨W,R,l,sub,rc,eq,cost,keep,low⟩ := swap12 G h s xl xm no
  have im : i ∉ M := fun t => by have := s.low i (s.ml t);omega
  have ix : i ≠ x := fun t => by have := s.low x xl;rw [t] at di;omega
  have ir := keep i id' ix
  have zr := keep z (s.ld zl) zx
  have il := (low _ ir).mpr (.inr ⟨id',im⟩)
  have z' := (low _ zr).mpr (.inr ⟨s.ld zl,zm⟩)
  obtain ⟨T,f,it,zt⟩ := s.turn.tri _ l i il z z' iz
  have tr : T ⊆ R := by
    intro y yt
    by_contra out
    have iy := f.adj i it y yt (by rintro rfl;exact out ir)
    have p := (inside_pos G).mpr (show ∃ q ∈ W \ R, G.Adj i q from
      ⟨y,mem_sdiff.mpr ⟨f.sub yt,out⟩,iy⟩)
    rw [eq,bi] at p
    omega
  have cap := s.turn.cap _ l R sub rc T tr f
  have t := single_le_sum (f:=inside G (W \ R)) (fun _ _ => Nat.zero_le _) zt
  change inside G (W \ R) z ≤ across G T (W \ R) at t
  obtain ⟨w,wt,wi,wz,_⟩ := three_other f.size it zt iz.ne
  have iw := f.adj i it w wt wi.symm
  have zw := f.adj z zt w wt wz.symm
  refine ⟨by rw [← eq];omega,w,?_⟩
  have wr := tr wt
  have wl := (low _ wr).mp (mem_filter.mpr ⟨f.sub wt,f.low _ wt⟩)
  rcases wl with e|⟨wd,wm⟩
  · subst w
    exact (im (s.marks.symm ▸ (show i ∈ links G U r from mem_filter.mpr ⟨s.sub id',iw.symm⟩))).elim
  exact ⟨wd,fun q => wm ((raw_cover G h s zl q zw).resolve_left zm),iw,zw⟩

lemma high_marks59 (h : Eight G) {A U D L M : Finset V} {r u v : V} (s : Raw12 G A U D L M r u v)
    {x : V} (xl : x ∈ L) (xm : x ∉ M) (no : ∀ y ∈ L, ¬G.Adj x y)
    (miss : ¬ G.Adj u v)
    {i : V} (id' : i ∈ D) (di : inside G U i = 6) (bi : inside G (U \ D) i = 0) :
    inside G M i = 5 := by
  have il : i ∉ L := fun q => by have := s.low i q;omega
  have away : ∀ z ∈ D, G.Adj i z → z ∈ L := by
    intro z zd iz
    by_contra bad
    rcases s.side _ id' il with rfl|rfl <;> rcases s.side _ zd bad with rfl|rfl <;> grind [SimpleGraph.Adj.ne,SimpleGraph.Adj.symm]
  have sub : links G D i ⊆ insert x (links G M i) := by
    intro z hz
    obtain ⟨zd,iz⟩ := mem_filter.mp hz
    by_cases zx : z = x
    · exact mem_insert.mpr (.inl zx)
    apply mem_insert_of_mem
    refine mem_filter.mpr ⟨?_,iz⟩
    by_contra zm
    obtain ⟨_,w,wd,wl,iw,_⟩ := raw59 G h s xl xm no id' di bi (away _ zd iz) zm zx iz
    exact wl (away _ wd iw)
  have l := card_le_card sub
  have c := card_le_card (show links G M i ⊆ M from filter_subset _ _)
  have n : x ∉ links G M i := fun q => xm (mem_filter.mp q).1
  rw [link_card,card_insert_of_notMem n,link_card] at l
  rw [link_card,s.mc] at c
  have := inside_split G s.sub i
  omega

lemma endpoints59 (h : Eight G) {A U D L M : Finset V} {r u v : V} (s : Raw12 G A U D L M r u v)
    {x : V} (xl : x ∈ L) (xm : x ∉ M) (no : ∀ y ∈ L, ¬G.Adj x y)
    (pay : twice G D = 58) (hit : 6 ≤ twice G M) (nil : twice G (L \ M) = 0) :
    G.Adj u v ∧ twice G L = 36 ∧
    (∀ z ∈ L, z ∉ M → (G.Adj u z ↔ G.Adj v z)) ∧
    ∀ z ∈ L, z ∉ M → z ≠ x → (∀ w ∈ L, ¬G.Adj z w) → False := by
  have ul : u ∉ L := by intro a;have := s.low u a;have := s.du;omega
  have vl : v ∉ L := by intro a;have := s.low v a;have := s.dv;omega
  have e : D \ L = {u,v} := by
    ext z
    constructor
    · intro t
      have := s.side z (mem_sdiff.mp t).1 (mem_sdiff.mp t).2
      simpa using this
    · intro t
      rcases mem_insert.mp t with rfl|q
      · exact mem_sdiff.mpr ⟨s.ud,ul⟩
      obtain rfl := mem_singleton.mp q
      exact mem_sdiff.mpr ⟨s.vd,vl⟩
  have low : twice G L = 34 + 2*inside G (U \ D) u + 2*inside G (U \ D) v +
      2 * (if G.Adj u v then 1 else 0) := by
    have a := twice_diff G (show D \ L ⊆ D from sdiff_subset)
    rw [show D \ (D \ L) = L by ext i;have := @s.ld i;simp;tauto,e] at a
    have t := inside_split G s.sub u
    have q := inside_split G s.sub v
    rw [s.du] at t
    rw [s.dv] at q
    have b : twice G ({u,v} : Finset V) = 2 * (if G.Adj u v then 1 else 0) := by
      rw [twice,sum_pair s.diff,inside,inside,sum_pair s.diff,sum_pair s.diff,two_mul]
      simp [G.adj_comm v u]
    rw [b,across,sum_pair s.diff] at a
    omega
  have cap := s.mx
  have slots : 2*inside G M u + 2*inside G M v + twice G L ≤ 44 := by
    have t : across G M U = M.card*5 := ten_uniform (fun _ q => s.low _ (s.ml q))
    have d := twice_diff G s.ml
    have k := across_diff G s.ld M
    rw [e,across_sym G M ({u,v} : Finset V)] at k
    have y : across G ({u,v} : Finset V) M = inside G M u + inside G M v := by rw [across,sum_pair s.diff]
    rw [y] at k
    have := across_diff G s.sub M
    have := s.mc
    omega
  have uv : G.Adj u v := by
    by_contra bad
    have tu := high_marks59 G h s xl xm no bad s.ud s.du
    have tv := high_marks59 G h s xl xm no bad s.vd s.dv
    omega
  rw [if_pos uv] at low
  have bu : inside G (U \ D) u = 0 := by omega
  have bv : inside G (U \ D) v = 0 := by omega
  refine ⟨uv,by omega,?_,?_⟩
  · intro z zl zm
    by_cases zx : z = x
    · subst z
      have t := isolate_hit G s xl no
      exact iff_of_true t.1.symm t.2.1.symm
    constructor
    · intro uz
      obtain ⟨_,w,wd,wl,uw,zw⟩ := raw59 G h s xl xm no s.ud s.du bu zl zm zx uz
      have wv := (s.side _ wd wl).resolve_left uw.ne.symm
      exact wv ▸ zw.symm
    · intro vz
      obtain ⟨_,w,wd,wl,vw,zw⟩ := raw59 G h s xl xm no s.vd s.dv bv zl zm zx vz
      have wu := (s.side _ wd wl).resolve_right vw.ne.symm
      exact wu ▸ zw.symm
  · intro z zl zm zx nz
    obtain ⟨zu,_,bz⟩ := isolate_hit G s zl nz
    have := (raw59 G h s xl xm no s.ud s.du bu zl zm zx zu.symm).1
    omega

lemma collect59 {A U D P T L M : Finset V} (t : Turn12 G A) (s : Level G A U 1)
    (top : twice G (roots G U) ≤ 38)
    (lr : L ⊆ roots G U) (ld : L ⊆ D)
    (many : 34 ≤ twice G L)
    (eq : D = P ∪ T) (f : Fan G U T)
    (nt : NoTwins G (U \ T) P) (last : FinalThree G (U \ T) P)
    (m : MarkGraph G (liveLow G U) (liveLow G U ∩ M)) (mc : M.card = 5)
    (nil : twice G (liveLow G U \ (liveLow G U ∩ M)) = 0) :
    twice G L ≤ 36 ∧ liveLow G U ⊆ L ∧ liveLow G U ∩ M = M := by
  let R := liveLow G U
  let I := R ∩ M
  have sp : PrefixSparse G R := by
    intro K kr kc
    by_cases sub : K ⊆ D
    · have p := ordered_sparse G f last (eq ▸ sub) (kr.trans (filter_subset _ _))
      exact p _ Subset.rfl kc
    obtain ⟨x,xk,xd⟩ := not_subset.mp sub
    have xr := (mem_filter.mp (kr xk)).1
    have a := (delete_data G xr).2
    have b := twice_mono G (show L ⊆ (roots G U).erase x from
      fun _ w => mem_erase.mpr ⟨fun q => xd (q ▸ ld w),lr w⟩)
    have c := inside_mono G (show K ⊆ roots G U from kr.trans (filter_subset _ _)) x
    exact ⟨x,xk,by omega⟩
  have im : I ⊆ M := inter_subset_right
  have lim := card_le_card im
  have live : twice G R = twice G (roots G U) := active_twice G _
  have ub : twice G R ≤ 36 := by
    by_contra! bad
    obtain ⟨j,hj⟩ := twice_even G R
    have full : across G I R ≤ I.card*5 := ten_sum m.deg
    have one := sum_le_sum m.hits
    rw [sum_const,smul_eq_mul,mul_one] at one
    change I.card ≤ twice G I at one
    have e := twice_diff G m.sub
    change twice G (R \ I) + 2*across G I R = twice G R + twice G I at e
    change twice G (R \ I) = 0 at nil
    exact mark_complete G m sp (show I.card = 5 by omega) nil (by change twice G R = 38;omega)
  have rl : R ⊆ L := by
    intro x xl
    obtain ⟨xr,p⟩ := mem_filter.mp xl
    obtain ⟨y,yr,xy⟩ := (inside_pos G).mp p
    obtain ⟨T,f,xt,_⟩ := t.tri _ s _ xr _ yr xy
    have sub : T ⊆ roots G U := fun _ a => mem_filter.mpr ⟨f.sub a,f.low _ a⟩
    have d := inside_mono G sub x
    rw [fan_pair_deg G f x xt] at d
    by_contra bad
    have l := twice_mono G (show L ⊆ (roots G U).erase x from
      fun _ a => mem_erase.mpr ⟨fun e => bad (e ▸ a),lr a⟩)
    have := (delete_data G xr).2
    omega
  have lo := twice_mono G lr
  refine ⟨by omega,rl,eq_of_subset_of_card_le im ?_⟩
  by_contra! bad
  change I.card < M.card at bad
  have a := dense_four G (leaf_of_marks G m nil) (show I.card ≤ 4 by omega)
    (show 34 ≤ twice G R by omega)
  have sub : R ⊆ P ∪ T := eq ▸ rl.trans ld
  have b : I.card = 5 := five_active G f nt sub (filter_subset _ _) (fan_live G f) m
    (lim.trans mc.le) nil a
  omega

lemma stop_raw59 (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 59 ≤ Fintype.card V) {A U D P T L M : Finset V} {r u v : V}
    (s : Raw12 G A U D L M r u v)
    (eq : D = P ∪ T) (f : Fan G U T)
    (nt : NoTwins G (U \ T) P) (first : FirstThree G (U \ T) P)
    (m : MarkGraph G (liveLow G U) M) (nil : twice G (liveLow G U \ M) = 0)
    (rl : liveLow G U ⊆ L) (pay : twice G D = 58) (lc : L.card = 13) : False := by
  let R := liveLow G U
  change MarkGraph G R M at m
  have rr : R ⊆ roots G U := filter_subset _ _
  have lr : L ⊆ roots G U := fun _ t => mem_filter.mpr ⟨s.sub (s.ld t),s.low _ t⟩
  have live : twice G R = twice G (roots G U) := active_twice G _
  have e : twice G R = twice G L := le_antisymm (twice_mono G rl)
    ((twice_mono G lr).trans live.ge)
  have hit : 6 ≤ twice G M := by
    have a := sum_le_sum m.hits
    rw [sum_const,smul_eq_mul,s.mc] at a
    change _ ≤ twice G M at a
    obtain ⟨k,hk⟩ := twice_even G M
    omega
  have active : ∀ x ∈ R, 0 < inside G R x := by
    intro x xr
    obtain ⟨y,yr,xy⟩ := (inside_pos G).mp (mem_filter.mp xr).2
    exact (inside_pos G).mpr ⟨y,live_edge G yr (rr xr) xy.symm,xy⟩
  have rc : R.card ≤ 12 := by
    have two := touch_two G (leaf_of_marks G m nil) active
    have a := sum_le_sum two
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset m.sub,s.mc] at a
    change (R.card-5)*2 ≤ across G (R \ M) M at a
    rw [across_sym] at a
    have q := across_diff G m.sub M
    change across G M R = twice G M + _ at q
    have cost := twice_diff G m.sub
    change twice G (R \ M) + 2*across G M R = twice G R + twice G M at cost
    change twice G (R \ M) = 0 at nil
    have := s.mx
    omega
  obtain ⟨x,xl,xr⟩ := not_subset.mp (show ¬ L ⊆ R from fun a => by have := card_le_card a;omega)
  have xm : x ∉ M := fun a => xr (m.sub a)
  have no : ∀ y ∈ L, ¬G.Adj x y := fun _ yl xy => xr (live_edge G (lr xl) (lr yl) xy)
  have cv : ∀ x ∈ L, ∀ y ∈ L, G.Adj x y → x ∈ M ∨ y ∈ M :=
    fun _ a _ b t => raw_cover G h s a b t
  have nil' : twice G (L \ M) = 0 := by
    apply zero_away
    intro z hz w hw zw
    exact (mem_sdiff.mp hw).2 ((cv _ (mem_sdiff.mp hz).1 _ (mem_sdiff.mp hw).1 zw).resolve_left
      (mem_sdiff.mp hz).2)
  obtain ⟨uv,ed,same,alone⟩ := endpoints59 G h s xl xm no pay hit nil'
  have sub : L.erase x ⊆ R := by
    intro z hz
    obtain ⟨zx,zl⟩ := mem_erase.mp hz
    by_contra bad
    exact alone z zl (fun a => bad (m.sub a)) zx (fun _ t zw => bad (live_edge G (lr zl) (lr t) zw))
  have many : 7 ≤ (R \ M).card := by
    have a := card_le_card sub
    rw [card_erase_of_mem xl,lc] at a
    rw [card_sdiff_of_subset m.sub,s.mc]
    omega
  have tri : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ∃ z ∈ R, G.Adj x z ∧ G.Adj y z := by
    intro i ii j jj ij
    obtain ⟨B,b,ib,jb⟩ := s.turn.tri U s.lev i (rr ii) j (rr jj) ij
    obtain ⟨z,zb,zi,zj,_⟩ := three_other b.size ib jb ij.ne
    exact ⟨z,fan_live G b zb,b.adj _ ib _ zb zi.symm,b.adj _ jb _ zb zj.symm⟩
  obtain ⟨a,b,Z,star⟩ := star59 G m active tri (e.trans ed) many nil s.mc rr
  exact book_stop59 G h hn (by omega) star eq f nt first s.sub (rl.trans s.ld)
    (fun _ i za zb => tip59 G star m nil s.mc active (e.trans ed) many i za zb)
    rl s.low cv s.side s.ud s.du s.dv uv
    (fun _ zz => same _ (rl (mem_sdiff.mp (star.leaves zz)).1) (mem_sdiff.mp (star.leaves zz)).2)
def Opp12 (W T : Finset V) (k : ℕ) : Prop :=
  ∃ Q ⊆ W \ T, Q.card = 12 ∧ twice G (W \ T) ≤ twice G ((W \ T) \ Q) + 72 ∧
    60+k ≤ across G Q W

lemma three_opp12 (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 59 ≤ Fintype.card V) {A W T : Finset V}
    (turn : Turn12 G A) (b : LevelBounds G A) (edges : 6*A.card ≤ twice G A+10)
    (s : Level G A W 1) (f : Fan G W T) (wk : Weak G (W \ T)) :
    Opp12 G W T 3 := by
  have ord := b.ord
  obtain ⟨Q,qs,q,first,ok⟩ := ordered59 G wk 12 (by rw [card_sdiff_of_subset f.sub,f.size,s.size];omega)
  have lo := q.cap
  refine ⟨Q,q.sub,qs,by omega,?_⟩
  by_contra! bad
  let D := Q ∪ T
  let H := D \ roots G W
  let L := D \ H
  have hd : H ⊆ D := sdiff_subset
  have ld : L ⊆ D := sdiff_subset
  have lr : L ⊆ roots G W := by
    intro i il
    obtain ⟨id',nh⟩ := mem_sdiff.mp il
    exact by_contra fun a => nh (mem_sdiff.mpr ⟨id',a⟩)
  have dw : D ⊆ W := union_subset (q.sub.trans sdiff_subset) f.sub
  have dis : Disjoint Q T := disjoint_left.mpr fun _ a t => (mem_sdiff.mp (q.sub a)).2 t
  have dc : D.card = 15 := by unfold D;rw [card_union_of_disjoint dis,qs,f.size]
  have tl : across G T W = 15 := by rw [across,ten_uniform f.low,f.size]
  have dg : across G D W = across G Q W + across G T W := across_sum G dis _
  have ll : across G L W = 5*L.card := by
    rw [across,ten_uniform (show ∀ i ∈ L, inside G W i = 5 from
      fun _ a => (mem_filter.mp (lr a)).2),mul_comm]
  have lc : L.card = D.card - H.card := card_sdiff_of_subset hd
  have hmin : ∀ i ∈ H, 6 ≤ inside G W i := by
    intro i ih
    obtain ⟨id',ir⟩ := mem_sdiff.mp ih
    have min := Level.strong_deg G b s (by decide) i (dw id')
    have ne : inside G W i ≠ 5 := fun a => ir (mem_filter.mpr ⟨dw id',a⟩)
    omega
  have min := sum_le_sum hmin
  rw [sum_const,smul_eq_mul] at min
  change H.card*6 ≤ across G H W at min
  have a := across_diff G hd W
  rw [across_sym G W D,across_sym G W H,across_sym G W (D \ H)] at a
  change across G D W = across G H W + across G L W at a
  have t := twice_diff G hd
  change twice G L + _ = _ at t
  have c := across_diff G dw H
  have top := low_cap19 G h hn (by omega) b (by omega) s
  have l := twice_mono G lr
  have p := twice_diff G dw
  rw [show W \ D = (W \ T) \ Q by ext;simp [D];tauto] at p
  have tt := twice_diff G f.sub
  have te := (fan_contacts G f q.sub).1
  have sz := s.size
  have se := s.edges
  have size := card_sdiff_of_subset dw
  have sm := small_set_cap G h hn (W \ D) (by omega) (by rw [card_compl];omega)
  have bound := across_diff G dw D
  change across G D W = twice G D + _ at bound
  rw [show W \ D = (W \ T) \ Q by ext;simp [D];tauto] at sm size
  obtain ⟨last,nt⟩ := ok (by omega)
  have pay : twice G D = 58 := by omega
  obtain ⟨r,ro,rt,M,mr,mc,m,nil⟩ := mark_data G h hn (by omega) b (by omega) s
  obtain ⟨ub,rl,e⟩ := collect59 G turn s top lr ld (by omega) (P:=Q) rfl f nt last m mc nil
  rw [e] at m nil
  have full : ∀ i ∈ H, inside G W i = 6 := by
    intro i ih
    have u := sum_erase_add H (inside G W) ih
    have y := sum_le_sum (show ∀ z ∈ H.erase i, 6 ≤ inside G W z from
      fun _ q => hmin _ (mem_erase.mp q).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem ih] at y
    change _ + _ = across G H W at u
    have := hmin i ih
    omega
  have bd : ∀ x ∈ L, inside G (W \ D) x ≤ 3 := by
    intro x xl
    rcases mem_union.mp (ld xl) with xq|xt
    · rw [show W \ D = (W \ T) \ Q by ext;simp [D];tauto];exact q.ends x xq
    have a := inside_mono G (show T ⊆ D from subset_union_right) x
    rw [fan_pair_deg G f x xt] at a
    have := inside_split G dw x
    have := f.low x xt
    omega
  have hc : H.card = 2 := by omega
  obtain ⟨u,uh,v,vh,vu⟩ := two_in hc.ge
  have side : ∀ x ∈ D, x ∉ L → x = u ∨ x = v := by
    intro x xd xl
    have xh : x ∈ H := by_contra fun a => xl (mem_sdiff.mpr ⟨xd,a⟩)
    by_cases xu : x = u
    · exact .inl xu
    · exact .inr (card_two_unique hc.le uh xh xu vh vu)
  have raw : Raw12 G A W D L M r u v :=
    ⟨turn,s,dw,dc,by omega,ro,rt,mr,mc,m.sub.trans rl,ld,
      fun _ g => (mem_filter.mp (lr g)).2,bd,side,hd uh,hd vh,full _ uh,full _ vh,vu.symm,by omega,ub⟩
  exact stop_raw59 G h hn n raw rfl f nt first m nil rl pay (by omega)

section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable [Fintype V]
lemma leaf_five {U T P R I : Finset V}
    (f : Fan G U T) (nt : NoTwins G (U \ T) P)
    (sub : R ⊆ P ∪ T) (ru : R ⊆ roots G U) (tr : T ⊆ R)
    (m : LeafCover G R I) (ic : I.card ≤ 5) (empty : twice G (R \ I) = 0)
    (many : 36 ≤ twice G R) : I.card = 5 := by
  have full : across G I R ≤ I.card*5 := ten_sum m.deg
  have one := sum_le_sum m.hits
  rw [sum_const,smul_eq_mul,mul_one] at one
  change I.card ≤ twice G I at one
  have e := twice_diff G m.sub
  by_contra bad
  have four : I.card = 4 := by omega
  have reg : ∀ x ∈ I, inside G I x = 1 ∧ inside G R x = 5 := by
    intro x hx
    have l := m.hits x hx
    have r := m.deg x hx
    have q := sum_le_sum (show ∀ y ∈ I.erase x, 1 ≤ inside G I y from
      fun _ t => m.hits _ (mem_erase.mp t).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx] at q
    have u := ten_sum (show ∀ y ∈ I.erase x, inside G R y ≤ 5 from
      fun _ t => m.deg _ (mem_erase.mp t).2)
    rw [card_erase_of_mem hx] at u
    have a := sum_erase_add I (inside G R) hx
    have b := sum_erase_add I (inside G I) hx
    unfold twice at one e many empty
    unfold across at e full
    omega
  have independent : ∀ x ∈ R \ I, ∀ y ∈ R \ I, ¬ G.Adj x y := by
    intro x hx y hy xy
    have l := single_le_sum (f:=inside G (R \ I)) (fun _ _ => Nat.zero_le _) hx
    have a := (inside_pos G).mpr (show ∃ z ∈ R \ I, G.Adj x z from ⟨y,hy,xy⟩)
    unfold twice at empty
    omega
  obtain ⟨x,hx,xt⟩ := not_subset.mp (show ¬ I ⊆ T from fun t => by
    have := card_le_card t
    have := f.size
    omega)
  obtain ⟨y,yi,xy,_,_⟩ := leaf_next G m hx (reg x hx).1.le (reg x hx).2
  have le := leaf_subset G m hx yi xy (reg x hx).1.le
  have yt : y ∉ T := by
    intro yt
    obtain ⟨u,hu,v,hv,vu⟩ := two_in (show 2 ≤ (T.erase y).card by
      rw [card_erase_of_mem yt,f.size])
    obtain ⟨uy,ut⟩ := mem_erase.mp hu
    obtain ⟨vy,vt⟩ := mem_erase.mp hv
    have away : ∀ z ∈ T, z ≠ y → z ∈ R \ I := by
      intro z zt zy
      exact mem_sdiff.mpr ⟨tr zt,fun zi => xt
        ((adjacent_unique G (reg y yi).1.le zi hx (f.adj _ yt _ zt zy.symm) xy.symm) ▸ zt)⟩
    exact independent v (away v vt vy) u (away u ut uy) (f.adj _ vt _ ut vu)


  have xp := (mem_union.mp (sub (m.sub hx))).resolve_right xt
  have yp := (mem_union.mp (sub (m.sub yi))).resolve_right yt
  have size : ∀ z ∈ I, (links G (R \ I) z).card = 4 := by
    intro z hz
    rw [link_card]
    have u := inside_split G m.sub z
    rw [(reg z hz).1,(reg z hz).2] at u
    omega
  have same := eq_of_subset_of_card_le le (by rw [size _ hx,size _ yi])
  have link : ∀ z ∈ I, links G R z = links G U z := by
    intro z hz
    have l : R ⊆ U := ru.trans (filter_subset _ _)
    apply eq_of_subset_of_card_le (fun _ t => mem_filter.mpr
      ⟨l (mem_filter.mp t).1,(mem_filter.mp t).2⟩)
    change (links G U z).card ≤ (links G R z).card
    rw [link_card,link_card,(reg z hz).2,(mem_filter.mp (ru (m.sub hz))).2]
  apply nt x xp y yp xy
  intro z hz zx zy
  have uz := (mem_sdiff.mp hz).1
  constructor
  · intro xz
    have zr := (mem_filter.mp (show z ∈ links G R x by
      rw [link x hx];exact mem_filter.mpr ⟨uz,xz⟩)).1
    have zi : z ∉ I := fun h => zy (adjacent_unique G (reg x hx).1.le h yi xz xy)
    exact (mem_filter.mp (le (mem_filter.mpr ⟨mem_sdiff.mpr ⟨zr,zi⟩,xz⟩))).2
  · intro yz
    have zr := (mem_filter.mp (show z ∈ links G R y by
      rw [link y yi];exact mem_filter.mpr ⟨uz,yz⟩)).1
    have zi : z ∉ I := fun h => zx (adjacent_unique G (reg y yi).1.le h hx yz xy.symm)
    exact (mem_filter.mp (same.ge (mem_filter.mpr ⟨mem_sdiff.mpr ⟨zr,zi⟩,yz⟩))).2

end
lemma critical59 {U T R K : Finset V} {j : ℕ}
    (f : Fan G U T) (nt : NoTwins G (U \ T) (R \ T))
    (kr : K ⊆ R) (tk : T ⊆ K) (kl : K ⊆ roots G U)
    (jv : j = 89 ∨ j = 90) (len : 101 ≤ K.card+j)
    (mx : twice G K ≤ 36) (sp : PrefixSparse G K)
    (B : Finset V)
    (pay : 10*K.card+112 ≤ 2*j+twice G K+2*across G K B)
    (tri : ∀ x ∈ K, ∀ y ∈ K, G.Adj x y →
      inside G B x+inside G B y+j ≤ 90 ∧ ∃ z ∈ K, G.Adj x z ∧ G.Adj y z)
    (no : ∀ x ∈ K, inside G B x < 3) : False := by
  let S := activeSet G K
  let M := S.filter (fun i => inside G B i = 0)
  have sk : S ⊆ K := active_sub G _
  have ts : T ⊆ S := by
    intro x xt
    have d := inside_mono G tk x
    rw [fan_pair_deg G f x xt] at d
    exact mem_filter.mpr ⟨tk xt,by omega⟩
  have sc := (card_le_card ts)
  rw [f.size] at sc
  have ms : M ⊆ S := filter_subset _ _
  have deg : ∀ i ∈ M, inside G S i ≤ 5 := fun _ a =>
    (inside_mono G (sk.trans (kl.trans (filter_subset _ _))) _).trans
      (mem_filter.mp (kl (sk (ms a)))).2.le
  have cover : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → x ∈ M ∨ y ∈ M := by
    intro x xs y ys xy
    have l := (tri x (sk xs) y (sk ys) xy).1
    by_cases z : inside G B x = 0
    · exact .inl (mem_filter.mpr ⟨xs,z⟩)
    exact .inr (mem_filter.mpr ⟨ys,by omega⟩)
  have localtri : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ z ∈ S, G.Adj x z ∧ G.Adj y z := by
    intro x xs y ys xy
    obtain ⟨z,zk,xz,yz⟩ := (tri x (sk xs) y (sk ys) xy).2
    exact ⟨z,mem_filter.mpr ⟨zk,(inside_pos G).mpr ⟨x,sk xs,xz.symm⟩⟩,xz,yz⟩
  have nil : twice G (S \ M) = 0 := by
    apply zero_away
    intro x hx y hy xy
    exact (mem_sdiff.mp hy).2 ((cover x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 xy).resolve_left
      (mem_sdiff.mp hx).2)
  have m : LeafCover G S M := by
    refine ⟨ms,deg,?_,nil,?_⟩
    · intro x xm
      obtain ⟨y,yk,xy⟩ := (inside_pos G).mp (mem_filter.mp (ms xm)).2
      have ys : y ∈ S := mem_filter.mpr ⟨yk,(inside_pos G).mpr ⟨x,sk (ms xm),xy.symm⟩⟩
      obtain ⟨z,zs,xz,yz⟩ := localtri _ (ms xm) _ ys xy
      apply (inside_pos G).mpr
      rcases cover _ ys _ zs yz with a|a
      · exact ⟨y,a,xy⟩
      · exact ⟨z,a,xz⟩
    · intro i im x hx
      obtain ⟨xq,ix⟩ := mem_filter.mp hx
      obtain ⟨xs,xm⟩ := mem_sdiff.mp xq
      obtain ⟨z,zs,iz,xz⟩ := localtri _ (ms im) _ xs ix
      exact ⟨z,mem_filter.mpr ⟨(cover _ xs _ zs xz).resolve_left xm,iz⟩,xz.symm⟩
  have l : across G (K \ S) B ≤ (K.card-S.card)*2 := by
    rw [← card_sdiff_of_subset sk]
    exact ten_sum (fun _ a => Nat.le_of_lt_succ (no _ (mem_sdiff.mp a).1))
  have p := across_diff G sk B
  rw [across_sym G B K,across_sym G B S,across_sym G B (K \ S)] at p
  have e : twice G S = twice G K := active_twice G _
  have h := prefix_sparse G sp S sk sc
  have a := card_le_card sk
  have b := card_le_card ms
  have u : across G M B = 0 := sum_eq_zero (fun _ t => (mem_filter.mp (show _ ∈ M from t)).2)
  have v := across_diff G ms B
  rw [across_sym G B S,across_sym G B M,across_sym G B (S \ M)] at v
  have point : ∀ x ∈ S, inside G B x+j ≤ 90 := by
    intro x xs
    obtain ⟨y,yk,xy⟩ := (inside_pos G).mp (mem_filter.mp xs).2
    have := (tri _ (sk xs) _ yk xy).1
    omega
  have zero := sum_le_sum m.hits
  rw [sum_const,smul_eq_mul,mul_one] at zero
  change M.card ≤ twice G M at zero
  have count := twice_diff G ms
  have full : across G M S ≤ M.card*5 := ten_sum deg
  rcases jv with jv|jv
  · have d : across G (S \ M) B ≤ (S.card-M.card)*1 := by
      rw [← card_sdiff_of_subset ms]
      exact ten_sum (fun _ q => by have := point _ (mem_sdiff.mp q).1;omega)
    have many := dense_four G m (by omega) (by omega)
    have sub : S ⊆ (R \ T) ∪ T := by
      rw [sdiff_union_of_subset (tk.trans kr)]
      exact sk.trans kr
    have := leaf_five G f nt sub (sk.trans kl) ts m (by omega) nil many
    omega
  · have w : across G S B = 0 := sum_eq_zero (fun _ t => by have := point _ t;omega)
    omega

lemma prefix13same (h : Eight G)
    {A U : Finset V}
    (small : ∀ Z : Finset V, Z.card = 29 → twice G Z ≤ 162)
    (b : LevelBounds G A) (s : Level G A U 1) {k : ℕ}
    (other : ∀ T, Fan G U T → Opp13 G (Uᶜ ∪ T) T k) :
    ∀ R ⊆ U, R.card = 16 → ∀ T ⊆ R, Fan G U T →
    twice G R + 13 + k + across G T (U \ R) ≤ across G R U := by
  intro R ru rc T tr f
  obtain ⟨Q,qc⟩ := other T f
  have eq : (Uᶜ ∪ T) \ T = Uᶜ := by
    ext z
    have a : z ∈ T → z ∈ U := fun b => f.sub b
    simp
    tauto
  rw [eq] at qc
  obtain ⟨q,qs,qe,qk⟩ := qc
  let P := R \ T
  have pc : P.card = 13 := by unfold P;rw [card_sdiff_of_subset tr,rc,f.size]
  have p : P ⊆ U \ T := fun _ a => mem_sdiff.mpr ⟨ru (mem_sdiff.mp a).1,(mem_sdiff.mp a).2⟩
  have pu : P ⊆ U := p.trans sdiff_subset
  have d : Disjoint P T := disjoint_left.mpr fun _ a t => (mem_sdiff.mp a).2 t
  have pt : P ∪ T = R := sdiff_union_of_subset tr
  have e := swap_identity G h f.sub p q
  rw [pt] at e
  have a₁ : Disjoint (U \ P) Q :=
    disjoint_left.mpr fun _ a t => mem_compl.mp (q t) (mem_sdiff.mp a).1
  have a₂ : Disjoint R Q :=
    disjoint_left.mpr fun _ a t => mem_compl.mp (q t) (ru a)
  have a := b.top 1 (by decide) ((U \ P) ∪ Q) (by
    rw [card_union_of_disjoint a₁,card_sdiff_of_subset pu,s.size]
    have := s.size
    have := card_le_card pu
    omega)
  have z := small (R ∪ Q) (by rw [card_union_of_disjoint a₂,rc,qs])
  have te := (fan_contacts G f p).1
  have t : across G T U = 15 := by rw [across,ten_uniform f.low,f.size]
  have a' := across_sum G d U
  have b' := across_sum G d T
  rw [pt] at a' b'
  change across G R T = across G P T + twice G T at b'
  have c' := across_diff G ru T
  rw [across_sym G T R] at c'
  have diff : (U \ T) \ P = U \ R := by rw [← pt];ext;simp;tauto
  rw [diff] at e
  have u := twice_diff G f.sub
  have v := twice_diff G ru
  have l := s.edges
  omega

lemma second59 {A U T R L : Finset V}
    (s : Level G A U 1) (a : Prefix61 G U T R L)
    (turn : Turn14 G A) (nt : NoTwins G (U \ T) (R \ T))
    (cap' : ∀ Y ⊆ U, Y.card = 16 → ∀ C ⊆ Y, Fan G U C →
      twice G Y + 13 + 4 + across G C (U \ Y) ≤ across G Y U)
    {v : V} (vl : v ∈ L) (dv : inside G (U \ R) v = 3) :
    Opp12 G U T 4 := by
  have cap := turn.cap U s
  let Y := R.erase v
  let K := L.erase v
  have kl : K ⊆ L := erase_subset _ _
  have lr : L ⊆ R := fun _ t => ((a.low _).mp t).1
  have ky : K ⊆ Y := fun _ q => mem_erase.mpr ⟨(mem_erase.mp q).1,lr (kl q)⟩
  have yu : Y ⊆ U := (erase_subset _ _).trans a.sub
  have ch := a.charge
  have vl5 := ((a.low v).mp vl).2
  have vr := lr vl
  have rc := a.size
  have eq := a.dense
  have len := a.count
  have yc : Y.card = 16 := by unfold Y;rw [card_erase_of_mem vr,rc]
  have ec : K.card + 1 = L.card := by unfold K;rw [card_erase_of_mem vl];omega
  have deg : ∀ x ∈ K, inside G K x ≤ 5 := fun _ q =>
    (inside_mono G (ky.trans yu) _).trans ((a.low _).mp (kl q)).2.le
  have delta := inside_split G a.sub v
  have drop : twice G Y + 4 = twice G R := by
    have := (delete_data G vr).2
    unfold Y
    omega
  have cost : across G Y U + 5 = across G R U := by
    rw [← vl5];exact sum_erase_add R (inside G U) vr
  have capY : ∀ B ⊆ Y, Fan G U B → across G B (U \ Y) + across G R U ≤ 90 := by
    intro B by' f
    have e := cap' Y yu yc B by' f
    omega

  have ty : T ⊆ Y := by
    intro z hz
    refine mem_erase.mpr ⟨?_,a.marks hz⟩
    rintro rfl
    have t := cap R a.sub rc T a.marks a.fan
    have l := single_le_sum (f := inside G (U \ R)) (fun _ _ => Nat.zero_le _) hz
    unfold across at t eq ch
    omega
  have tk : T ⊆ K := by
    intro x xt
    exact mem_erase.mpr ⟨(mem_erase.mp (ty xt)).1,(a.low _).mpr ⟨a.marks xt,a.fan.low _ xt⟩⟩
  obtain ⟨w,wk,dw⟩ : ∃ w ∈ K, 3 ≤ inside G (U \ Y) w := by
    by_contra! no
    refine critical59 G a.fan nt (kl.trans lr) tk
      (fun _ q => mem_filter.mpr ⟨a.sub (lr (kl q)),((a.low _).mp (kl q)).2⟩)
      ch ?_ ((twice_mono G kl).trans a.max)
      (fun _ q => a.sparse _ (q.trans kl)) (U \ Y) ?_ ?_ no
    · by_contra bad
      have rl : R ⊆ L := by
        intro x hx
        have t := a.excess x hx
        have g := Level.strong_deg G turn.bound s (by decide) x (a.sub hx)
        exact (a.low _).mpr ⟨hx,by omega⟩
      have := card_le_card rl
      omega
    · have i := twice_diff G ky
      have u := across_diff G yu K
      have d : across G K U = K.card*5 := ten_uniform (fun _ t => ((a.low _).mp (kl t)).2)
      omega
    · intro x hx y hy xy
      have xk := kl hx
      have yk := kl hy
      have p := across_diff G a.sub R
      change across G R U = twice G R + _ at p
      obtain ⟨B,br,f,xb,yb⟩ := fan14 G turn s a.sub rc
        (mem_filter.mpr ⟨a.sub (lr xk),((a.low _).mp xk).2⟩)
        (mem_filter.mpr ⟨a.sub (lr yk),((a.low _).mp yk).2⟩)
        (lr xk) (lr yk) xy vr (mem_erase.mp hx).1 (mem_erase.mp hy).1 (by omega)
      have by' : B ⊆ Y := by
        intro z zb
        refine mem_erase.mpr ⟨?_,br zb⟩
        rintro rfl
        have t := cap R a.sub rc B br f
        have l := single_le_sum (f := inside G (U \ R)) (fun _ _ => Nat.zero_le _) zb
        unfold across at t eq ch
        omega
      obtain ⟨z,zb,zx,zy,_⟩ := three_other f.size xb yb xy.ne
      have zk : z ∈ K := mem_erase.mpr ⟨(mem_erase.mp (by' zb)).1,
        (a.low _).mpr ⟨br zb,f.low _ zb⟩⟩
      refine ⟨?_,z,zk,f.adj _ xb _ zb zx.symm,f.adj _ yb _ zb zy.symm⟩
      have t := capY B by' f
      have y' := mem_erase.mpr ⟨xy.ne.symm,yb⟩
      have l := single_le_sum (f := inside G (U \ Y)) (fun _ _ => Nat.zero_le _) y'
      have e := sum_erase_add B (inside G (U \ Y)) xb
      unfold across at t ⊢
      omega

  have wt : w ∉ T := by
    intro wt
    have t := capY T ty a.fan
    have l := single_le_sum (f := inside G (U \ Y)) (fun _ _ => Nat.zero_le _) wt
    unfold across at t ch
    omega
  let Q := Y \ T
  have tq := a.fan.size
  have qc : Q.card = 13 := by unfold Q;rw [card_sdiff_of_subset ty,yc,tq]
  have wq : w ∈ Q := mem_sdiff.mpr ⟨ky wk,wt⟩
  have qu : Q ⊆ U \ T := fun _ q => mem_sdiff.mpr ⟨yu (mem_sdiff.mp q).1,(mem_sdiff.mp q).2⟩
  have t : across G T U = 15 := by rw [across,ten_uniform a.fan.low,tq]
  refine ⟨Q.erase w,(erase_subset _ _).trans qu,by rw [card_erase_of_mem wq,qc],?_,?_⟩
  · have e : (U \ T) \ Q.erase w = insert w (U \ Y) := by
      ext x
      have xy : x ∈ T → x ∈ Y := fun t => ty t
      have wy := ky wk
      have wu := yu wy
      simp [Q]
      grind
    rw [e,twice_insert G (show w ∉ U \ Y from fun q => (mem_sdiff.mp q).2 (ky wk))]
    have e := twice_diff G yu
    have l := twice_diff G a.fan.sub
    have te := (fan_contacts G a.fan qu).1
    omega
  · have r := across_diff G ty U
    rw [across_sym G U Y,across_sym G U T,across_sym G U (Y \ T)] at r
    have e := sum_erase_add Q (inside G U) wq
    rw [((a.low _).mp (kl wk)).2] at e
    change across G (Q.erase w) U + 5 = across G (Y \ T) U at e
    omega

lemma prefix59 (h : Eight G)
    {A U : Finset V}
    (small : ∀ Z : Finset V, Z.card = 29 → twice G Z ≤ 162)
    (odd : Fintype.card V + 1 = 2*A.card)
    (b : LevelBounds G A) (s : Level G A U 1) {k : ℕ}
    (other : ∀ T, Fan G U T → Opp12 G (Uᶜ ∪ T) T k) :
    Charge14 G U (k+1) := by
  intro R ru rc T tr f
  obtain ⟨Q,qc⟩ := other T f
  have eq : (Uᶜ ∪ T) \ T = Uᶜ := by
    ext z
    have a : z ∈ T → z ∈ U := fun b => f.sub b
    simp
    tauto
  rw [eq] at qc
  obtain ⟨q,qs,qe,qk⟩ := qc
  let P := R \ T
  have pc : P.card = 14 := by unfold P;rw [card_sdiff_of_subset tr,rc,f.size]
  have p : P ⊆ U \ T := fun _ a => mem_sdiff.mpr ⟨ru (mem_sdiff.mp a).1,(mem_sdiff.mp a).2⟩
  have pu : P ⊆ U := p.trans sdiff_subset
  have d : Disjoint P T := disjoint_left.mpr fun _ a t => (mem_sdiff.mp a).2 t
  have pt : P ∪ T = R := sdiff_union_of_subset tr
  have e := swap_identity G h f.sub p q
  rw [pt] at e
  have a₁ : Disjoint (U \ P) Q :=
    disjoint_left.mpr fun _ a t => mem_compl.mp (q t) (mem_sdiff.mp a).1
  have a₂ : Disjoint R Q :=
    disjoint_left.mpr fun _ a t => mem_compl.mp (q t) (ru a)
  have hm : Densest G A := b.top 0 (by decide)
  let Z := (U \ P) ∪ Q
  have zc : Z.card + 1 = A.card := by
    unfold Z
    rw [card_union_of_disjoint a₁,card_sdiff_of_subset pu,s.size]
    have := s.size
    have := card_le_card pu
    omega
  have a := hm Zᶜ (by rw [card_compl];omega)
  have z1 := degree_count G h Z
  have z2 := degree_count G h Zᶜ
  rw [card_compl,cut_symm] at z2
  change twice G Z + _ + _ = _ at e
  have z := small (R ∪ Q) (by rw [card_union_of_disjoint a₂,rc,qs])
  have te := (fan_contacts G f p).1
  have t : across G T U = 15 := by rw [across,ten_uniform f.low,f.size]
  have a' := across_sum G d U
  have b' := across_sum G d T
  rw [pt] at a' b'
  change across G R T = across G P T + twice G T at b'
  have c' := across_diff G ru T
  rw [across_sym G T R] at c'
  have diff : (U \ T) \ P = U \ R := by rw [← pt];ext;simp;tauto
  rw [diff] at e
  have u := twice_diff G f.sub
  have v := twice_diff G ru
  have l := s.edges
  omega

lemma make59 (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 59 ≤ Fintype.card V) {A U T : Finset V}
    (b : LevelBounds G A) (edges : 6*A.card ≤ twice G A+12)
    (turn : Turn14 G A) (s : Level G A U 1) (f : Fan G U T) (wk : Weak G (U \ T)) :
    ∃ R L, Prefix61 G U T R L ∧ NoTwins G (U \ T) (R \ T) := by
  have ord := b.ord
  have su := s.size
  have sz := card_sdiff_of_subset f.sub
  have ts := f.size
  obtain ⟨P,pc,p,_,ok⟩ := ordered_peel G wk 14 (by omega)
  let R := P ∪ T
  let L := R.filter (fun z => inside G U z = 5)
  have lr : L ⊆ R := filter_subset _ _
  have d : Disjoint P T := disjoint_left.mpr fun _ a t => (mem_sdiff.mp (p.sub a)).2 t
  have rc : R.card = 17 := by unfold R;rw [card_union_of_disjoint d,pc,ts]
  have ru : R ⊆ U := union_subset (p.sub.trans sdiff_subset) f.sub
  have tr : T ⊆ R := subset_union_right
  have ub := turn.cap U s R ru rc T tr f
  have eq : (U \ T) \ P = U \ R := by ext z;simp [R];tauto
  have lo := p.cap
  rw [eq] at lo
  have a := twice_diff G ru
  have a' := twice_diff G f.sub
  have t : across G T U = 15 := by rw [across,ten_uniform f.low,f.size]
  have te := (fan_contacts G f p.sub).1
  have max := (twice_mono G (show L ⊆ roots G U from fun _ y =>
    mem_filter.mpr ⟨ru (lr y),(mem_filter.mp y).2⟩)).trans (low_cap19 G h hn (by omega) b edges s)
  have low : across G L U = L.card*5 :=
    ten_uniform (fun _ a => (mem_filter.mp (show _ ∈ L from a)).2)
  have q := twice_diff G lr
  have r := across_diff G ru L
  have vl : 10*L.card ≤ twice G R + twice G L + 2*across G L (U \ R) := by omega
  have z := across_diff G lr R
  have vr : 10*L.card ≤ twice G L + 108 := by
    have g := high_charge G ru (Level.strong_deg G b s (by decide))
    have v := twice_diff G (show R \ L ⊆ R from sdiff_subset)
    have w := across_diff G (show R \ L ⊆ R from sdiff_subset) (R \ L)
    have rr := across_diff G lr U
    rw [across_sym G U R,across_sym G U L,across_sym G U (R \ L)] at rr
    have le : across G (R \ L) R ≤ across G (R \ L) U :=
      sum_le_sum (fun z _ => inside_mono G ru z)
    rw [across_sym G R (R \ L)] at z
    change twice G R = across G R L + _ at z
    rw [across_sym G R L] at z
    omega


  have deg := Level.strong_deg G b s (by decide)
  have high : ∀ y ∈ R \ L, 6 ≤ inside G U y := by
    intro y hy
    obtain ⟨yr,yl⟩ := mem_sdiff.mp hy
    have := deg y (ru yr)
    have no : inside G U y ≠ 5 := fun u => yl (mem_filter.mpr ⟨yr,u⟩)
    omega
  have g := sum_le_sum high
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset lr,rc] at g
  change (17-L.card)*6 ≤ across G (R \ L) U at g
  have rr := across_diff G lr U
  rw [across_sym G U R,across_sym G U L,across_sym G U (R \ L)] at rr
  obtain ⟨j,hj⟩ := twice_even G R
  have bound : ∀ y ∈ R, inside G (U \ R) y ≤ 3 := by
    intro y hy
    rcases mem_union.mp hy with yp|yt
    · rw [← eq];exact p.ends y yp
    · have b' := single_le_sum (f := inside G (U \ R)) (fun _ _ => Nat.zero_le _) yt
      change inside G (U \ R) y ≤ across G T (U \ R) at b'
      omega
  have budget := across_diff G ru R
  change across G R U = twice G R + _ at budget
  have dense : twice G R + 108 = 2 * across G R U := by
    by_contra ne
    have ll : L ⊆ roots G U := fun _ a => mem_filter.mpr ⟨ru (lr a),(mem_filter.mp a).2⟩
    have u := across_diff G lr (U \ R)
    rw [across_sym G (U \ R) R,across_sym G (U \ R) L,across_sym G (U \ R) (R \ L)] at u
    exact slack14 G h hn n edges turn s ru rc lr (by omega) ll (fun _ t => bound _ (lr t))
      (by omega) (by omega) (by omega)
  obtain ⟨last,nt⟩ := ok (by rw [eq];omega)
  have improved : twice G L ≤ 36 := by
    by_contra! high
    obtain ⟨k,hk⟩ := twice_even G L
    have lr' : L ⊆ roots G U := fun _ a => mem_filter.mpr ⟨ru (lr a),(mem_filter.mp a).2⟩
    have top := low_cap19 G h hn (by omega) b edges s
    have cnt := twice_mono G lr'
    have rd := (collect14 G turn s top lr' (by omega)).trans lr
    have rt : twice G (liveLow G U) = twice G (roots G U) := active_twice G _
    obtain ⟨_,_,_,M,_,mc,m,nil⟩ := mark_data G h hn (by omega) b edges s
    have sub : liveLow G U ∩ M ⊆ M := inter_subset_right
    have five := five_active G f nt rd (filter_subset _ _) (fan_live G f) m
      ((card_le_card sub).trans mc.le) nil (by omega)
    exact mark_complete G m (ordered_sparse G f last rd (filter_subset _ _)) five nil (by omega)
  obtain ⟨x,xp,dx'⟩ := last P Subset.rfl (card_pos.mp (by omega))
  have dx : inside G (U \ R) x = 3 := le_antisymm (by rw [← eq];exact p.ends x xp) (by rw [← eq];exact dx')
  have excess : ∀ y ∈ R, inside G U y + 96 ≤ across G R U + L.card := by
    intro y hy
    by_cases yl : y ∈ L
    · have v : inside G U y = 5 := (mem_filter.mp yl).2
      omega
    have yd := mem_sdiff.mpr ⟨hy,yl⟩
    have u := sum_erase_add (R \ L) (inside G U) yd
    have w := sum_le_sum (show ∀ z ∈ (R \ L).erase y, 6 ≤ inside G U z from
      fun _ q => high _ (mem_erase.mp q).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem yd,card_sdiff_of_subset lr,rc] at w
    change _ + _ = across G (R \ L) U at u
    omega

  have miss : across G R U ≠ 88 := by
    intro e
    have lc : L.card = 14 := by omega
    have hp : ∀ y ∈ R \ L, y ∈ R ∧ inside G U y = 6 := by
      intro y hy
      have yr := (mem_sdiff.mp hy).1
      have u := high _ hy
      have v := excess y yr
      exact ⟨yr,by omega⟩
    have xl : x ∈ L := by
      by_contra bad
      have xd : x ∈ R \ L := mem_sdiff.mpr ⟨mem_union_left _ xp,bad⟩
      have sum := single_le_sum (f:=inside G (U \ R)) (fun _ _ => Nat.zero_le _) xd
      change inside G (U \ R) x ≤ across G (R \ L) (U \ R) at sum
      have u := across_diff G lr (U \ R)
      rw [across_sym G (U \ R) R,across_sym G (U \ R) L,across_sym G (U \ R) (R \ L)] at u
      omega
    obtain ⟨w,wo,wt,M,mw,mc,m,nil⟩ := mark_data G h hn (by omega) b edges s
    have data : Region14 G A U R (R \ L) L M w x :=
      ⟨⟨turn,s,ru,rc,by omega,wo,wt,mw⟩,lc,by rw [card_sdiff_of_subset lr];omega,
        lr,hp,fun _ t => ⟨fun a => (mem_filter.mp a).2,fun e => mem_filter.mpr ⟨t,e⟩⟩,rfl,
        by omega,fun _ y => bound _ (lr y),xl,dx,mc⟩
    exact three14 G h data e improved (low_cap19 G h hn (by omega) b edges s) m nil rfl f nt
  have ent : NoTwins G (U \ T) (R \ T) := by
    intro i hi j hj
    have sub : R \ T ⊆ P := fun _ t => (mem_union.mp (mem_sdiff.mp t).1).resolve_right (mem_sdiff.mp t).2
    exact nt _ (sub hi) _ (sub hj)
  exact ⟨R,L,⟨f,rc,ru,tr,fun _ => mem_filter,bound,⟨x,mem_union_left _ xp,dx⟩,
    by omega,by omega,dense,improved,ordered_sparse G f last lr
      (fun _ a => mem_filter.mpr ⟨ru (lr a),(mem_filter.mp a).2⟩),vl,excess⟩,ent⟩
theorem internal_odd_59 (h : Eight G) (n : 59 ≤ Fintype.card V)
    (upper : Fintype.card V ≤ 84) (parity : Fintype.card V % 2 = 1) {A : Finset V} (l : OrderedLayers G A) :
    ∃ part : V → Bool, IsInternal G part := by
  by_contra hn
  have n' : 16 ≤ Fintype.card V := by omega
  obtain ⟨X,v,p,bal,cut'⟩ := l.least
  have ord := l.bounds.ord
  have bounds := l.count
  have b := l.bounds
  obtain ⟨U,T,s,f⟩ := initial_level G h hn n' p bal cut'
  have edges : 6*A.card ≤ twice G A+12 := by omega
  obtain ⟨op,_⟩ := opposing_level G h hn p cut' (by omega) s f
  have wk := strong_weak G h hn (level_core G b op (by decide))
  rw [show (Uᶜ ∪ T)ᶜ = U \ T by ext;simp] at wk

  have odd : Fintype.card V + 1 = 2*A.card := by omega
  have opp : ∀ W, Level G A W 1 → ∀ C, Fan G W C → Weak G ((Wᶜ ∪ C) \ C) := by
    intro W w C c
    have eq : (Wᶜ ∪ C) \ C = Wᶜ := by
      ext z
      have a : z ∈ C → z ∈ W := fun b => c.sub b
      simp
      tauto
    rw [eq]
    exact strong_weak G h hn (level_core G b w (by decide))
  have basic : ∀ W, Level G A W 1 → ∀ C, Fan G W C → Opp13 G (Wᶜ ∪ C) C 3 := by
    intro W w C c
    obtain ⟨w',f'⟩ := opposing_level G h hn p cut' odd w c
    exact opp61 G h hn (by omega) b edges w' f' (opp _ w _ c)
  have small : ∀ Z : Finset V, Z.card = 29 → twice G Z ≤ 162 := by
    intro Z hz
    have := small_set_cap G h hn Z (by omega) (by rw [card_compl];omega)
    omega
  have base : Turn12 G A := by
    refine ⟨b,?_,fun W w => all61 G h hn (by omega) p cut' b w⟩
    intro W w
    refine prefix12 G h ?_ b w (basic _ w)
    intro Z hz
    have := small_set_cap G h hn Z (by omega) (by rw [card_compl];omega)
    omega
  have strong : 6*A.card ≤ twice G A+10 ∨ ∀ Z : Finset V, Z.card = 30 → twice G Z ≤ 168 := by
    by_cases c : 61 ≤ Fintype.card V
    · right
      intro Z hz
      have := small_set_cap G h hn Z (by omega) (by rw [card_compl];omega)
      omega
    by_cases d : twice G A ≤ 168
    · right
      intro Z hz
      have hm : Densest G A := b.top 0 (by decide)
      exact (hm Z (by omega)).trans d
    · left;omega
  have turn : Turn14 G A := by
    refine ⟨b,?_,base.tri⟩
    intro W w
    rcases strong with hi|other
    · apply prefix59 G h small odd b w
      intro C c
      obtain ⟨w',f'⟩ := opposing_level G h hn p cut' odd w c
      exact three_opp12 G h hn n base b hi w' f' (opp _ w _ c)
    · exact prefix61 G h other b w (basic _ w)
  have improved : ∀ W, Level G A W 1 → ∀ C, Fan G W C → Opp13 G (Wᶜ ∪ C) C 4 := by
    intro W w C c
    obtain ⟨w',f'⟩ := opposing_level G h hn p cut' odd w c
    obtain ⟨R,L,a,_⟩ := make59 G h hn n b edges turn w' f' (opp _ w _ c)
    obtain ⟨v,vl,dv⟩ := terminal61 G h hn n b edges w' a (turn.cap _ w') turn
    exact next61 G a (turn.cap _ w') vl dv
  have cap : Charge14 G U 5 := by
    apply prefix59 G h small odd b s
    intro C c
    obtain ⟨w',f'⟩ := opposing_level G h hn p cut' odd s c
    obtain ⟨R,L,a,nt⟩ := make59 G h hn n b edges turn w' f' (opp _ s _ c)
    obtain ⟨v,vl,dv⟩ := terminal61 G h hn n b edges w' a (turn.cap _ w') turn
    exact second59 G w' a turn nt (prefix13same G h small b w' (improved _ w')) vl dv
  obtain ⟨R,L,a,_⟩ := make59 G h hn n b edges turn s f wk
  obtain ⟨u,ul,du⟩ := terminal61 G h hn n b edges s a (turn.cap _ s) turn
  exact close61 G h hn n b edges s a cap turn ul du

section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
end
variable {G}
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
variable {G}
end
variable {x y z r : V}
section
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
variable {G}
variable {x y z r : V}
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
variable {G}
variable {x y z r : V}
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
variable {G}
variable {x y z r : V}
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
variable {G}
variable {x y z r : V}
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
variable {G}
variable {x y z r : V}
end
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
variable {G} {A H D T U F : Finset V}
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D T U F : Finset V}
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D T U F : Finset V}
end
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
variable {G} {A U F Q : Finset V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
variable {G} {A H D K Q : Finset V} {x y i j : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D T K : Finset V} {x y r i j z v w : V}
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D T K : Finset V} {x y r i j z v w : V}
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D T K : Finset V} {x y r i j z v w : V}
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D T K : Finset V} {x y r i j z v w : V}
end
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D Q : Finset V} {x y r i j z w : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D T X : Finset V} {x y r z : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D B T U : Finset V} {x y z i j k v w : V}
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D B T U : Finset V} {x y z i j k v w : V}
end
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B D C : Finset V} {x y z i j r : V}
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B D C : Finset V} {x y z i j r : V}
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B D C : Finset V} {x y z i j r : V}
end
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H L Q : Finset V} {z : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D Q L M : Finset V} {x y r i j z w : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D : Finset V} {x y r i j z w : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D Q : Finset V} {x y r z w i j u v : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D Q : Finset V} {x y r z w i j u v : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D Q : Finset V} {x y r z w i j u v : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D Q : Finset V} {x y r z w i j u v : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D Q : Finset V} {x y r z w i j u v : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D Q : Finset V} {x y r i j z w : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D T X : Finset V} {x y r z : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D B R : Finset V} {x y z i j : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H L C X : Finset V} {x y i j : V}
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H L C X : Finset V} {x y i j : V}
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H L C X : Finset V} {x y i j : V}
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H L C X : Finset V} {x y i j : V}
end
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
variable {G} {A H L C X Y : Finset V} {x y i : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {H A L C P Q : Finset V} {i : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H L C K : Finset V} {x y i j r : V}
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H L C K : Finset V} {x y i j r : V}
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H L C K : Finset V} {x y i j r : V}
end
section
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H L C K : Finset V} {x y i j r : V}
end
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H L C : Finset V} {x y i j r : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {H A L C B D K : Finset V} {x y : V}
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {H A L C B D K : Finset V} {x y : V}
end
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B C D X : Finset V} {x y z i j : V}
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B C D X : Finset V} {x y z i j : V}
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B C D X : Finset V} {x y z i j : V}
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B C D X : Finset V} {x y z i j : V}
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B C D X : Finset V} {x y z i j : V}
end
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {H A B D C L K : Finset V} {x y i j z : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B D C : Finset V} {x z i j : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B D C : Finset V} {x z i t j : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B D C J P : Finset V} {x z t : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {H A B C : Finset V} {x y i j w : V}
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {H A B C : Finset V} {x y i j w : V}
end
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B D C : Finset V} {x y z i j r : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H W B D : Finset V} {x y z i j c u v : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B : Finset V} {x y : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B : Finset V} {x y i j u v w : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B : Finset V} {x y i j u v : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B Q : Finset V} {x y i j u : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B C : Finset V} {x y i j u v k : V}
end
namespace Ring
variable {F T U : Finset V}
end Ring
namespace Ring
variable {A H T U : Finset V}
end Ring
namespace Ring
variable {H T : Finset V} {f : ℕ → V} {n : ℕ}
end Ring
namespace Ring
variable {A H T : Finset V}
end Ring
namespace Ring
section
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
end
end Ring
namespace Ring
variable {A H : Finset V}
end Ring
namespace Ring
section
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable [Fintype V]
end
end Ring
namespace Ring
variable {A H T : Finset V} {f : ℕ → V} {n : ℕ}
end Ring
namespace Ring
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {H C : Finset V} {x y : V}
end
end Ring
namespace Ring
variable {A H C : Finset V} {x z y : V}
end Ring
namespace Ring
variable {A H T C : Finset V} {x y z r : V}
end Ring
namespace Ring
variable {A H C : Finset V} {r s x y w : V}
end Ring
namespace Ring
variable {A H C X : Finset V} {r x y z : V}
end Ring
namespace Ring
variable {A H C : Finset V} {r x y : V}
end Ring
namespace Ring
variable {A H T C : Finset V} {r s x y z : V}
end Ring
namespace Ring
variable {A H T C : Finset V} {r x y z : V}
end Ring
namespace Ring
variable {A H C D : Finset V} {x y : V}
end Ring
namespace Ring
variable {A H C D : Finset V} {r x y : V}
end Ring
namespace Ring
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {H C X P Q : Finset V}
end
variable {A H C X P Q : Finset V}
end Ring
namespace Ring
variable {A H X P Q : Finset V}
end Ring
namespace Ring
variable {A H : Finset V} {r s x y z w : V}
end Ring
namespace Ring
variable {A H : Finset V} {r s x y w : V}
end Ring
namespace Ring
variable {A H : Finset V} {r s x y w l z : V}
end Ring
namespace Ring
variable {A H W X Y : Finset V}
end Ring
namespace Ring
variable {A H W X Y P : Finset V}
end Ring
namespace Ring
section
variable {α : Type}
variable [LinearOrder α]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
end Ring
namespace Ring
variable {A H W X Y : Finset V} {x y : V}
end Ring
namespace Ring
variable {A H W X Y P : Finset V} {x y : V}
end Ring
namespace Ring
variable {A H W X Y : Finset V}
end Ring
namespace Ring
variable {A H W X Y : Finset V}
end Ring
namespace Ring
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
end Ring
namespace Ring
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
variable {A H W X Y : Finset V} {x z : V}
end Ring
namespace Ring
variable {A H W X Y : Finset V} {z x y : V}
end Ring
namespace Ring
variable {A H W X Y : Finset V} {x z : V}
end Ring
namespace Ring
variable {A H W X Y L R : Finset V} {z x y : V}
end Ring
namespace Ring
variable {A H W X Y L R D : Finset V} {z x y : V}
end Ring
namespace Ring
variable {A H W X Y L R : Finset V} {z x y : V}
end Ring
namespace Ring
variable {A H W X Y L R : Finset V} {z x y : V}
end Ring
namespace Ring
variable {A H W X Y L R : Finset V} {z : V}
end Ring
namespace Ring
variable {A H W X Y L R : Finset V} {z : V}
end Ring
namespace Ring
variable {A H W X Y L R : Finset V} {z : V}
end Ring
namespace Ring
variable {A H W X Y : Finset V} {z : V}
end Ring
namespace Ring
variable {A H S : Finset V} {u v z : V}
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {H S : Finset V} {u v z : V}
end
end Ring
namespace Ring
variable {A H S : Finset V} {u v z w : V}
end Ring
namespace Ring
variable {A H S T : Finset V} {u v z w : V}
end Ring
namespace Ring
variable {A H S T : Finset V} {u v z w : V}
end Ring
namespace Ring
variable {A H S : Finset V} {u v y r t : V}
end Ring
namespace Ring
variable {A H S T U : Finset V} {u v z w r t y : V}
end Ring
namespace Ring
variable {A H W X Y : Finset V}
variable {u v z w r t : V} {S T : Finset V}
end Ring
namespace Ring
variable {A H W X Y : Finset V} {z : V}
end Ring
namespace Ring
variable {A H S W X Y : Finset V} {u v z x : V}
end Ring
namespace Ring
variable {A H W X Y : Finset V} {z x y v : V}
end Ring
namespace Ring
variable {A H W X Y : Finset V} {z x y v : V}
end Ring
namespace Ring
variable {A H W X Y : Finset V} {z x y v : V}
end Ring
namespace Ring
variable {A H S W X Y : Finset V} {u v z x : V}
end Ring
namespace Ring
variable {A H S W X Y : Finset V} {u v z x : V}
end Ring
namespace Ring
variable {A H S T W X Y : Finset V} {u v r t z w : V}
end Ring
namespace Ring
variable {A H S T W X Y D : Finset V} {u v r t z w : V}
end Ring
end
end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular Finset
open scoped Classical
theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1.H3 := by
  intro V _ _ G _
  dsimp only
  intro h range A r
  have g := eight_of_card G h
  obtain ⟨ord,cap,count,pivot,limit⟩ := r
  have z : OrderedLayers G A := ⟨⟨ord,cap⟩,cap 0 (by decide),count,pivot,limit⟩
  exact internal_odd_59 G g range.1 (by omega) range.2.2 z
