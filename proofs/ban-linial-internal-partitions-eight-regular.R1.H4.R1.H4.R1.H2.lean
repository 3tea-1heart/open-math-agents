import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1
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

lemma cross_sum {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    ∑ x ∈ S, inside G T x = ∑ y ∈ T, inside G S y := by
  unfold inside
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [G.adj_comm y x]

lemma inside_split {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {U S : Finset V} (hs : S ⊆ U) (x : V) :
    inside G U x = inside G (U \ S) x + inside G S x := by
  unfold inside
  rw [sum_sdiff hs]

lemma inside_pos {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {x : V} :
    0 < inside G S x ↔ ∃ y ∈ S, G.Adj x y := by
  rw [inside,sum_boole,Nat.cast_id,card_pos]
  simp [Finset.Nonempty]

def roots (S : Finset V) : Finset V := S.filter fun x => inside G S x = 5

def links (S : Finset V) (x : V) : Finset V := S.filter (fun y => G.Adj x y)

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

lemma prefix_exchange (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A U T P Q : Finset V} (hm : Densest G A) (f : Fan G U T)
    (p : Peel G (U \ T) P) (q : Peel G Uᶜ Q)
    (gap g : ℕ) (cu : cut G U + 2 = cut G A + 2*gap)
    (size : U.card + g = A.card+1)
    (balance : Q.card + 1 = P.card + g)
    (lower : 2 ≤ P.card + Q.card)
    (upper : 2*(P.card + Q.card + 3) ≤ Fintype.card V) :
    across G P U + across G Q (Uᶜ ∪ T) + 1 ≤
      5*(P.card + Q.card) + gap + across G P T := by
  obtain ⟨et,_⟩ := fan_contacts G f p.sub
  have pu : P ⊆ U := fun _ a => (mem_sdiff.mp (p.sub a)).1
  have d : Disjoint P T := disjoint_left.mpr fun _ a => (mem_sdiff.mp (p.sub a)).2
  have d₁ : Disjoint (U \ P) Q :=
    disjoint_left.mpr fun _ a t => mem_compl.mp (q.sub t) (mem_sdiff.mp a).1
  have d₂ : Disjoint (P ∪ T) Q :=
    disjoint_left.mpr fun _ a t => mem_compl.mp (q.sub t) ((mem_union.mp a).elim
      (fun v => pu v) (fun v => f.sub v))
  have a := hm ((U \ P) ∪ Q) (by
    rw [card_union_of_disjoint d₁,card_sdiff_of_subset pu]
    have := card_le_card pu
    omega)
  have z : ((P ∪ T) ∪ Q).card = P.card + Q.card + 3 := by
    rw [card_union_of_disjoint d₂,card_union_of_disjoint d,f.size];omega
  have b := small_set_cap G h hn ((P ∪ T) ∪ Q) (by omega) (by rw [card_compl];omega)
  have e := swap_identity G h f.sub p.sub q.sub
  have c := degree_count G h U
  have d' := degree_count G h A
  have ep := p.cap
  have eq := q.cap
  omega
end
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma ten_uniform {V : Type} {P : Finset V} {f : V → ℕ} {n : ℕ} (h : ∀ x ∈ P, f x = n) :
    ∑ x ∈ P, f x = P.card*n := by
  rw [sum_congr rfl h,sum_const,smul_eq_mul]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

def sees (w x : V) : ℕ := if G.Adj w x then 1 else 0

lemma sees_le {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (w x : V) : sees G w x ≤ 1 := by unfold sees;split <;> decide
end
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

structure Level (A S : Finset V) (k : ℕ) : Prop where
  size : S.card = A.card + k
  edges : twice G S = twice G A + 10*k

structure LevelBounds (A : Finset V) : Prop where
  ord : A.card = (Fintype.card V+1)/2
  top : ∀ k ≤ 3, ∀ S : Finset V, S.card = A.card+k → twice G S ≤ twice G A+10*k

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

lemma starting_layers (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A : Finset V} (l : OrderedLayers G A) :
    ∃ U T x y, Level G A U 1 ∧ Fan G U T ∧ x ∈ Uᶜ ∧
      Level G A (insert x U) 2 ∧ x ∈ roots G (insert x U) ∧
      y ∈ (insert x U)ᶜ ∧ Level G A (insert y (insert x U)) 3 ∧
      y ∈ roots G (insert y (insert x U)) := by
  obtain ⟨X,v,p,c,t⟩ := l.least
  obtain ⟨U,T,s,f⟩ := initial_level G h hn n p c t
  obtain ⟨x,xo,_,j,xr⟩ := level_grow G h hn n l.bounds s (by decide)
  obtain ⟨y,yo,_,u,yr⟩ := level_grow G h hn n l.bounds j (by decide)
  exact ⟨U,T,x,y,s,f,xo,j,xr,yo,u,yr⟩

lemma level_indep {A H : Finset V} (b : LevelBounds G A) {k : ℕ}
    (s : Level G A H (k+2)) (lim : k ≤ 1)
    {x y : V} (xR : x ∈ roots G H) (yR : y ∈ roots G H) : ¬ G.Adj x y := by
  intro xy
  have j := down_level G s xR
  obtain ⟨yh,dy⟩ := mem_filter.mp yR
  have := Level.strong_deg G b j (by omega) y (mem_erase.mpr ⟨xy.ne.symm,yh⟩)
  have h := inside_erase G (mem_filter.mp xR).1 y
  rw [if_pos xy] at h
  omega

lemma still_root {A H : Finset V} (b : LevelBounds G A) {k : ℕ}
    (s : Level G A H (k+2)) (lim : k ≤ 1)
    {x y : V} (xR : x ∈ roots G H) (yR : y ∈ roots G H) (xy : x ≠ y) :
    y ∈ roots G (H.erase x) := by
  obtain ⟨yh,dy⟩ := mem_filter.mp yR
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨xy.symm,yh⟩,?_⟩
  have h := inside_erase G (mem_filter.mp xR).1 y
  rwa [if_neg (level_indep G b s lim xR yR),zero_add,dy,eq_comm] at h

lemma light_root {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {H : Finset V} {x y : V} (xh : x ∈ H) (yh : y ∈ H)
    (dy : inside G H y = 6) (xy : G.Adj x y) : y ∈ roots G (H.erase x) := by
  have h := inside_erase G xh y
  rw [if_pos xy] at h
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨xy.ne.symm,yh⟩,by omega⟩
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

lemma insert30 {S : Finset V} {x : V} (xo : x ∉ S) (v : V) :
    inside G (insert x S) v = (if G.Adj x v then 1 else 0) + inside G S v := by
  simpa only [erase_insert xo] using inside_erase G (mem_insert_self x S) v
end
variable {G}
variable {x y z r : V}
end
namespace Ring
section
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

    {H T : Finset V} {f : ℕ → V} {n : ℕ}
end
end Ring
namespace Ring
section
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

    {H T : Finset V} {f : ℕ → V} {n : ℕ}
variable [Fintype V]
end
end Ring
end
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}

structure Platform (A : Finset V) (τ : ℕ) : Prop where
  eight : Eight G
  bad : ¬ ∃ part : V → Bool, IsInternal G part
  b : LevelBounds G A
  n : Fintype.card V + 1 = 2*A.card
  ae : twice G A + 10 + 2*τ = 6*A.card
  ac : 11 ≤ A.card
  hi : A.card ≤ 29
  tau : τ ≤ 1
  strict : ∀ {K : Finset V}, A.card ≤ K.card + 5 → K.card < A.card →
    twice G K + 12 + 2*τ ≤ 6*K.card
  noTwin : ∀ {H : Finset V} {i j x y : V}, Level G A H 3 →
    i ∈ H → j ∈ H → x ∈ H → y ∈ H →
    inside G H i = 6 → inside G H j = 6 → inside G H x = 6 → inside G H y = 6 →
    G.Adj i j → G.Adj i x → G.Adj i y → G.Adj j x → G.Adj j y → x = y
end Orbit
namespace Orbit
variable {S A : Finset V} {τ : ℕ}

structure Crystal (A U : Finset V) (i j a b : V) : Prop where
  s : Level G A U 1
  ri : i ∈ roots G U
  rj : j ∈ roots G U
  ra : a ∈ roots G U
  rb : b ∈ roots G U
  ij : G.Adj i j
  ia : G.Adj i a
  ib : G.Adj i b
  ja : G.Adj j a
  jb : G.Adj j b
  ab : a ≠ b
  miss : ¬ G.Adj a b
end Orbit
namespace Orbit
variable {S A : Finset V} {τ : ℕ}

lemma Platform.headBound (p : Platform G A τ) (m : S.card ≤ A.card + 3) (co : Strong G S) :
    twice G S + 4*A.card + 10 + 2*τ ≤ 10*S.card := by
  by_cases h : S.card ≤ A.card
  · have hm : Densest G A := p.b.top 0 (by decide)
    have := extend_core_bound G p.eight p.bad hm S co h
    have := p.ae
    omega
  have := p.b.top (S.card-A.card) (by omega) S (by omega)
  have := p.ae
  omega
end Orbit
namespace Orbit
variable {τ : ℕ}
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}

structure Triad (U T : Finset V) : Prop where
  low : T ⊆ roots G U
  size : T.card = 3
  edge : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → G.Adj a b

structure Bare (A : Finset V) (τ : ℕ) : Prop where
  p : Platform G A τ
  single : ∀ U, Level G A U 1 →
    ∀ i ∈ roots G U, ∀ j ∈ roots G U, ∀ a ∈ roots G U, ∀ b ∈ roots G U,
      G.Adj i j → G.Adj i a → G.Adj i b → G.Adj j a → G.Adj j b → a = b

lemma weave {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {x y z : V} (rx : x ∈ roots G U) (ry : y ∈ roots G U)
    (rz : z ∈ roots G U) (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    Triad G U {x,y,z} := by
  refine ⟨insert_subset rx (insert_subset ry (singleton_subset_iff.mpr rz)),
    by simp [xy.ne,xz.ne,yz.ne],?_⟩
  intro i hi j hj ne
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | exact False.elim (ne rfl) | assumption | apply SimpleGraph.Adj.symm; assumption
namespace Triad
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

    {T U : Finset V} {x : V}
lemma sub {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {U T : Finset V} (t : Triad G U T) : T ⊆ U := fun _ h => (mem_filter.mp (t.low h)).1
lemma deg (t : Triad G U T) (hx : x ∈ T) : inside G T x = 2 := by
  have l : links G T x = T.erase x := by
    ext z
    exact ⟨fun h => mem_erase.mpr ⟨(mem_filter.mp h).2.ne.symm,(mem_filter.mp h).1⟩,
      fun h => mem_filter.mpr ⟨(mem_erase.mp h).2,
        t.edge _ hx _ (mem_erase.mp h).2 (mem_erase.mp h).1.symm⟩⟩
  rw [← link_card,l,card_erase_of_mem hx,t.size]
lemma mass (t : Triad G U T) : twice G T = 6 := by
  have v : across G T T = T.card * 2 := ten_uniform (fun _ h => t.deg h)
  rw [t.size] at v
  exact v
lemma total {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {U T : Finset V} (t : Triad G U T) : across G T U = 15 := by
  have v : across G T U = T.card*5 := ten_uniform (fun _ h => (mem_filter.mp (t.low h)).2)
  rw [t.size] at v
  exact v
end Triad
namespace Bare
variable {G}

lemma tri (m : Bare G A τ) (s : Level G A U 1) (rx : x ∈ roots G U) (ry : y ∈ roots G U) (xy : G.Adj x y) :
    ∃ z, Triad G U {x,y,z} := by
  have := m.p.ac
  have := m.p.n
  have := m.p.ac
  obtain ⟨z,zu,dz,xz,yz⟩ := low_triangle G m.p.eight m.p.bad (A:=A) (m.p.b.top 0 (by decide))
    (by omega) (by rw [card_compl];omega) s.size s.edges
    (Level.strong_deg G m.p.b s (by decide)) (mem_filter.mp rx).1 (mem_filter.mp ry).1
    (mem_filter.mp rx).2 (mem_filter.mp ry).2 xy
  exact ⟨z,weave G rx ry (mem_filter.mpr ⟨zu,dz⟩) xy xz yz⟩

lemma rev (m : Bare G A τ) (s : Level G A U 1) (t : Triad G U T) :
    Level G A (Uᶜ ∪ T) 1 ∧ Triad G (Uᶜ ∪ T) T := by
  have d : Disjoint Uᶜ T := disjoint_left.mpr fun _ h b => mem_compl.mp h (t.sub b)
  have e : (Uᶜ ∪ T) \ T = Uᶜ := by
    ext z
    have f : z ∈ T → z ∈ U := fun a => t.sub a
    simp
    tauto
  have l : T ⊆ Uᶜ ∪ T := subset_union_right
  have low : T ⊆ roots G (Uᶜ ∪ T) := by
    intro z h
    refine mem_filter.mpr ⟨l h,?_⟩
    rw [inside_split G l z,e,t.deg h]
    have := inside_add G m.p.eight z U
    have := (mem_filter.mp (t.low h)).2
    omega
  have r : Triad G (Uᶜ ∪ T) T := ⟨low,t.size,t.edge⟩
  have := degree_count G m.p.eight U
  have q := degree_count G m.p.eight Uᶜ
  rw [cut_symm,card_compl] at q
  have p := twice_diff G l
  rw [e] at p
  have := r.total
  have := t.mass
  have := s.edges
  have := s.size
  have := t.size
  have := m.p.n
  have := m.p.ac
  exact ⟨⟨by rw [card_union_of_disjoint d,card_compl];omega, by omega⟩,r⟩
end Bare
end Orbit
namespace Orbit
variable {τ : ℕ}
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
namespace Bare
variable {G}

lemma meet (m : Bare G A τ) (s : Level G A U 1) (t : Triad G U T) (yo : y ∈ Uᶜ)
    (dy : inside G Uᶜ y = 3) (xt : x ∈ T) : G.Adj y x := by
  by_contra no
  obtain ⟨l,r⟩ := m.rev s t
  have h : ∀ z ∈ T, z ≠ x → G.Adj y z := fun z hz ne =>
    (level_cover G m.p.eight m.p.b s yo dy.le _ (t.low xt) _ (t.low hz)
      (t.edge _ xt _ hz ne.symm)).resolve_left no
  obtain ⟨a,at',an⟩ : ∃ a ∈ T, a ≠ x := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (T.erase x).card by
      rw [card_erase_of_mem xt,t.size];decide)
    exact ⟨a,(mem_erase.mp ha).2,(mem_erase.mp ha).1⟩
  obtain ⟨b,bt,bx,ba,all⟩ := three_other t.size xt at' an.symm
  have e : links G T y = T.erase x := by
    ext z
    exact ⟨fun k => mem_erase.mpr ⟨fun eq => no (eq ▸ (mem_filter.mp k).2),(mem_filter.mp k).1⟩,
      fun k => mem_filter.mpr ⟨(mem_erase.mp k).2,h _ (mem_erase.mp k).2 (mem_erase.mp k).1⟩⟩
  have c : (Uᶜ ∪ T) \ T = Uᶜ := by
    ext z
    have f : z ∈ T → z ∈ U := fun a => t.sub a
    simp
    tauto
  have ry : y ∈ roots G (Uᶜ ∪ T) := by
    refine mem_filter.mpr ⟨mem_union_left _ yo,?_⟩
    rw [inside_split G (show T ⊆ Uᶜ ∪ T from subset_union_right) y,c,dy,
      ← link_card G T y,e,card_erase_of_mem xt,t.size]
  have xy := m.single _ l _ (r.low at') _ (r.low bt) _ (r.low xt) _ ry
    (r.edge _ at' _ bt ba.symm) (r.edge _ at' _ xt an) (h _ at' an).symm
    (r.edge _ bt _ xt bx) (h _ bt bx).symm
  exact mem_compl.mp yo (xy ▸ t.sub xt)

lemma privateRoot (m : Bare G A τ) {J : Finset V} (s : Level G A J 2)
    (rx : x ∈ roots G J) (ry : y ∈ roots G J)
    (zj : z ∈ J) (dz : inside G J z = 6) (xz : G.Adj x z) (yz : G.Adj y z) :
    x = y := by
  by_contra ne
  have xj := (mem_filter.mp rx).1
  have no := level_indep G m.p.b s (by decide) rx ry
  have u := down_level G s rx
  have r : y ∈ roots G (J.erase x) := by
    have b := inside_erase G xj y
    rw [if_neg no,(mem_filter.mp ry).2] at b
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm ne,(mem_filter.mp ry).1⟩,by omega⟩
  have q : z ∈ roots G (J.erase x) := by
    have b := inside_erase G xj z
    rw [if_pos xz,dz] at b
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨xz.ne.symm,zj⟩,by omega⟩
  obtain ⟨w,t⟩ := m.tri u r q yz
  have j := inside_add G m.p.eight x (J.erase x)
  have k := inside_erase G xj x
  simp only [G.irrefl,if_false,zero_add] at k
  have := (mem_filter.mp rx).2
  exact no (m.meet u t (mem_compl.mpr (notMem_erase _ _)) (by omega) (mem_insert_self _ _))

lemma outside (m : Bare G A τ) (s : Level G A U 1) (t : Triad G U T) :
    ∃ y ∈ U \ T, ∀ x ∈ T, G.Adj y x := by
  obtain ⟨l,r⟩ := m.rev s t
  have := m.p.ac
  have := m.p.n
  obtain ⟨y,yo,d,_,_⟩ := level_grow G m.p.eight m.p.bad (by omega) m.p.b l (by decide)
  have e : ((Uᶜ ∪ T)ᶜ : Finset V) = U \ T := by ext; simp
  exact ⟨y,e ▸ yo,fun _ h => m.meet l r yo d h⟩
end Bare
end Orbit
namespace Orbit
variable {τ : ℕ}
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
namespace Bare
variable {G}

lemma third (m : Bare G A τ) (s : Level G A U 1) (t : Triad G U T)
    (xt : x ∈ T) (yt : y ∈ T) (n : x ≠ y) (zr : z ∈ roots G U)
    (xz : G.Adj x z) (yz : G.Adj y z) : z ∈ T := by
  obtain ⟨w,wt,wx,wy,_⟩ := three_other t.size xt yt n
  have e := m.single _ s _ (t.low xt) _ (t.low yt) _ (t.low wt) _ zr
    (t.edge _ xt _ yt n) (t.edge _ xt _ wt wx.symm) xz
    (t.edge _ yt _ wt wy.symm) yz
  exact e ▸ wt

lemma apart (m : Bare G A τ) (s : Level G A U 1) (t : Triad G U T) (r : Triad G U C)
    (xt : x ∈ T) (xc : x ∈ C) (n : T ≠ C) : (T ∪ C).card = 5 := by
  have e : T ∩ C = {x} := by
    ext y
    rw [mem_inter,mem_singleton]
    refine ⟨fun ⟨yt,yc⟩ => ?_,fun e => e.symm ▸ ⟨xt,xc⟩⟩
    by_contra ne
    apply n
    apply eq_of_subset_of_card_le _ (by rw [t.size,r.size])
    intro z zt
    by_cases xz : x = z
    · exact xz ▸ xc
    by_cases yz : y = z
    · exact yz ▸ yc
    exact m.third s r xc yc (Ne.symm ne) (t.low zt)
      (t.edge _ xt _ zt xz) (t.edge _ yt _ zt yz)
  have a := card_union_add_card_inter T C
  rw [e,card_singleton,t.size,r.size] at a
  omega

lemma center (m : Bare G A τ) (s : Level G A U 1) (t : Triad G U T) (r : Triad G U C)
    (xt : x ∈ T) (xc : x ∈ C) (n : T ≠ C) :
    ∃ y ∈ U \ (T ∪ C), ∀ z ∈ T ∪ C, G.Adj y z := by
  obtain ⟨y,yo,hy⟩ := m.outside s t
  obtain ⟨z,zo,hz⟩ := m.outside s r
  let D := T ∪ C
  have cd := m.apart s t r xt xc n
  have dx : x ∈ D := mem_union_left _ xt
  have out : ∀ w ∈ U, ∀ R, Triad G U R → w ∉ R → (∀ i ∈ R, G.Adj w i) → w ∉ D := by
    intro w _ R d wr all wd
    obtain ⟨i,j,k,ij,ik,jk,e⟩ := card_eq_three.mp d.size
    have iR : i ∈ R := by rw [e];simp
    have jR : j ∈ R := by rw [e];simp
    have a := (mem_union.mp wd).elim (fun h => t.low h) (fun h => r.low h)
    exact wr (m.third s d iR jR ij a (all _ iR).symm (all _ jR).symm)
  have ye := mem_sdiff.mp yo
  have ze := mem_sdiff.mp zo
  have yn := out y ye.1 T t ye.2 hy
  have zn := out z ze.1 C r ze.2 hz
  have yz : y = z := by
    by_contra ne
    have sub : insert y (insert z (D.erase x)) ⊆ links G U x := by
      refine insert_subset (mem_filter.mpr ⟨ye.1,(hy _ xt).symm⟩)
        (insert_subset (mem_filter.mpr ⟨ze.1,(hz _ xc).symm⟩) ?_)
      intro i hi
      obtain ⟨nx,h⟩ := mem_erase.mp hi
      rcases mem_union.mp h with h|h
      · exact mem_filter.mpr ⟨t.sub h,t.edge _ xt _ h nx.symm⟩
      exact mem_filter.mpr ⟨r.sub h,r.edge _ xc _ h nx.symm⟩
    have b := card_le_card sub
    rw [card_insert_of_notMem (by simp [ne,yn]),card_insert_of_notMem (by simp [zn]),
      card_erase_of_mem dx,link_card,(mem_filter.mp (t.low xt)).2] at b
    unfold D at b
    omega
  subst z
  exact ⟨y,mem_sdiff.mpr ⟨ye.1,yn⟩,fun w hw =>
    (mem_union.mp hw).elim (fun k => hy _ k) (fun k => hz _ k)⟩
lemma unique (m : Bare G A τ) (s : Level G A U 1) (t : Triad G U T) (r : Triad G U C) :
    T = C := by
  by_contra ne
  have := m.p.ac
  have := m.p.n
  obtain ⟨v,vo,dv,_,_⟩ := level_grow G m.p.eight m.p.bad (by omega) m.p.b s (by decide)
  let D := T ∪ C
  have sub : D ⊆ U := union_subset t.sub r.sub
  have out : v ∉ D := fun d => mem_compl.mp vo (sub d)
  have all : ∀ z ∈ D, G.Adj v z := fun z zd => (mem_union.mp zd).elim
    (m.meet s t vo dv) (m.meet s r vo dv)
  have t5 : D.card ≤ 5 := by
    have sub' : D ⊆ links G U v := fun _ h => mem_filter.mpr ⟨sub h,all _ h⟩
    have h := card_le_card sub'
    rw [link_card] at h
    have := inside_add G m.p.eight v U
    omega
  have a := card_union_add_card_inter T C
  rw [t.size,r.size] at a
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T ∩ C).card by unfold D at t5;omega)
  obtain ⟨xt,xc⟩ := mem_inter.mp hx
  have d5 : D.card = 5 := m.apart s t r xt xc ne
  obtain ⟨y,hy,hy'⟩ := m.center s t r xt xc ne
  obtain ⟨yu,yn⟩ := mem_sdiff.mp hy
  have vy : v ≠ y := fun eq => mem_compl.mp vo (eq.symm ▸ yu)
  have vout : v ∉ insert y D := by simp [vy,out]
  let K := insert v (insert y D)
  have ck : K.card = 7 := by unfold K; rw [card_insert_of_notMem vout,
    card_insert_of_notMem yn,d5]
  have d : ∀ z ∈ K, 4 ≤ inside G K z := by
    intro z hz
    have high : ∀ i, (∀ j ∈ D, G.Adj i j) → 4 ≤ inside G K i := by
      intro i adj
      have a : D ⊆ links G K i := fun _ h =>
        mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem h),adj _ h⟩
      rw [← link_card]
      exact le_trans (by omega) (card_le_card a)
    rcases mem_insert.mp hz with rfl|hy
    · exact high _ all
    rcases mem_insert.mp hy with rfl|h
    · exact high _ hy'
    unfold K
    rw [insert30 G vout,insert30 G yn,if_pos (all z h),if_pos (hy' z h)]
    have l : 2 ≤ inside G (T ∪ C) z := by
      rcases mem_union.mp h with h|h
      · exact le_trans (t.deg h).ge (inside_mono G subset_union_left _)
      exact le_trans (r.deg h).ge (inside_mono G subset_union_right _)
    omega
  have q := Platform.headBound G m.p (S:=K) (by omega)
    ⟨K,Subset.rfl,card_pos.mp (by omega),d⟩
  have low := sum_le_sum (f:=fun _ => 4) (g:=inside G K) (s:=K) d
  rw [sum_const,smul_eq_mul] at low
  unfold twice at q
  omega
end Bare
end Orbit
namespace Orbit
variable {τ : ℕ}
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {P I : Finset V}

structure Fees (A U T P I : Finset V) (τ : ℕ) (y : V) : Prop extends Bare G A τ where
  first : Level G A U 1
  triad : Triad G U T
  ps : P ⊆ U \ T
  yo : y ∈ Uᶜ
  dy : inside G Uᶜ y = 3
  next : Level G A (insert y U) 2
  label : I = P.filter (fun z => inside G (insert y U) z = 5)
namespace Fees
variable {G}

lemma mark (f : Fees G A U T P I τ y) : inside G P y ≤ 2 := by
  have d : T ⊆ links G T y := fun z h =>
    mem_filter.mpr ⟨h,f.toBare.meet f.first f.triad f.yo f.dy h⟩
  have e := card_le_card d
  rw [link_card,f.triad.size] at e
  have := inside_split G f.triad.sub y
  have := inside_add G f.p.eight y U
  have := f.dy
  have := inside_mono G f.ps y
  omega

lemma sub (f : Fees G A U T P I τ y) : I ⊆ P := by rw [f.label];exact filter_subset _ _

lemma low (f : Fees G A U T P I τ y) (xi : x ∈ I) : x ∈ roots G U ∧ x ∈ roots G (insert y U) := by
  have xu := (mem_sdiff.mp (f.ps (f.sub xi))).1
  rw [f.label] at xi
  have b := (mem_filter.mp xi).2
  refine ⟨mem_filter.mpr ⟨xu,?_⟩,mem_filter.mpr ⟨mem_insert_of_mem xu,b⟩⟩
  have := Level.strong_deg G f.p.b f.first (by decide) x xu
  rw [insert30 G (mem_compl.mp f.yo)] at b
  omega

lemma isolated (f : Fees G A U T P I τ y) (xi : x ∈ I) (zr : z ∈ roots G U) : ¬ G.Adj x z := by
  intro xz
  obtain ⟨w,r⟩ := f.toBare.tri f.first (f.low xi).1 zr xz
  have e := f.toBare.unique f.first r f.triad
  exact (mem_sdiff.mp (f.ps (f.sub xi))).2 (e ▸ mem_insert_self _ _)

lemma off (f : Fees G A U T P I τ y) (xi : x ∈ I) : inside G (U \ T) x = 5 := by
  have a : inside G T x = 0 := by
    by_contra! h
    obtain ⟨z,hz,xz⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero h)
    exact f.isolated xi (f.triad.low hz) xz
  have := inside_split G f.triad.sub x
  have := (mem_filter.mp (f.low xi).1).2
  omega

lemma light (f : Fees G A U T P I τ y) (xp : x ∈ P) (dx : inside G (insert y U) x = 6) : inside G I x ≤ 1 := by
  rw [← link_card]
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ai,xa⟩ := mem_filter.mp ha
  obtain ⟨bi,xb⟩ := mem_filter.mp hb
  exact f.toBare.privateRoot f.next (f.low ai).2 (f.low bi).2
    (mem_insert_of_mem (mem_sdiff.mp (f.ps xp)).1) dx xa.symm xb.symm

lemma prices (f : Fees G A U T P I τ y) (xp : x ∈ P) :
    (inside G I x + 35 ≤ 6*inside G U x + 5*sees G y x + 5*(if x ∈ I then 1 else 0)) ∧
    (min (inside G I x) 3 + 17 ≤ 3*inside G U x + 2*sees G y x + 2*(if x ∈ I then 1 else 0)) := by
  have xu := (mem_sdiff.mp (f.ps xp)).1
  have := Level.strong_deg G f.p.b f.first (by decide) x xu
  have hj : inside G (insert y U) x = sees G y x + inside G U x :=
    insert30 G (mem_compl.mp f.yo) x
  have := sees_le G y x
  have ip : I ⊆ U := Subset.trans f.sub (Subset.trans f.ps sdiff_subset)
  have := inside_mono G ip x
  by_cases d : inside G U x = 5
  · have b : inside G I x = 0 := by
      by_contra! h
      obtain ⟨z,hz,xz⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero h)
      exact f.isolated hz (mem_filter.mpr ⟨xu,d⟩) xz.symm
    by_cases dx : inside G (insert y U) x = 5
    · have a : x ∈ I := by rw [f.label];exact mem_filter.mpr ⟨xp,dx⟩
      rw [if_pos a]
      omega
    omega
  by_cases l : inside G (insert y U) x = 6
  · have := f.light xp l
    omega
  omega
lemma counts (f : Fees G A U T P I τ y) :
    (across G I P + 35*P.card ≤ 6*across G P U + 10 + 5*I.card) ∧
    ((∑ z ∈ P, min (inside G I z) 3) + 17*P.card ≤ 3*across G P U + 4 + 2*I.card) := by
  have h : P.filter (fun x => x ∈ I) = I := by
    ext x
    exact ⟨fun hx => (mem_filter.mp hx).2,fun hx => mem_filter.mpr ⟨f.sub hx,hx⟩⟩
  have l := sum_le_sum (s:=P) (fun z hz => (f.prices (x:=z) hz).1)
  have r := sum_le_sum (s:=P) (fun z hz => (f.prices (x:=z) hz).2)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,sum_boole,Nat.cast_id,h] at l r
  have a : (∑ z ∈ P, sees G y z) ≤ 2 := f.mark
  rw [across_sym G I P]
  unfold across
  omega
end Fees

lemma fees {G : SimpleGraph V} [DecidableRel G.Adj] (m : Bare G A τ) (s : Level G A U 1) (t : Triad G U T) (ps : P ⊆ U \ T) :
    ∃ I y, Fees G A U T P I τ y := by
  have := m.p.ac
  have := m.p.n
  obtain ⟨y,yo,d,h,_⟩ := level_grow G m.p.eight m.p.bad (by omega) m.p.b s (by decide)
  exact ⟨_,y,m,s,t,ps,yo,d,h,rfl⟩

lemma many {G : SimpleGraph V} [DecidableRel G.Adj] (m : Bare G A τ) (s : Level G A U 1) (t : Triad G U T) :
    10 + 12*τ ≤ A.card := by
  obtain ⟨I,y,f⟩ := fees m s t Subset.rfl
  have b := f.counts.1
  have q : across G I (U \ T) = I.card*5 := ten_uniform (fun _ h => f.off h)
  have a : across G (U \ T) U + across G T U = twice G U := sum_sdiff t.sub
  have := t.total
  have := s.size
  have := s.edges
  have := m.p.ae
  have := t.size
  have := m.p.ac
  have := card_sdiff_of_subset t.sub
  omega
end Orbit
namespace Orbit
variable {τ : ℕ}
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

def SoftCapacity (E P : Finset V) : Prop :=
  ∀ I ⊆ P, across G I E ≤ 3*I.card + ∑ v ∈ P, min (inside G I v) 3

lemma soft_step {E P : Finset V} {x : V} (xe : x ∈ E) (dx : inside G E x ≤ 3)
    (ps : P ⊆ E.erase x) (cap : SoftCapacity G (E.erase x) P) :
    SoftCapacity G E (insert x P) := by
  intro I ip
  have ii : I.erase x ⊆ P := by
    intro z hz
    obtain ⟨ne,zs⟩ := mem_erase.mp hz
    exact (mem_insert.mp (ip zs)).resolve_left ne
  have a := cap _ ii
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
  have g := inside_mono G (Subset.trans ii (Subset.trans ps (erase_subset _ _))) x
  have h := inside_mono G (erase_subset x I) x
  have z := sum_le_sum (s:=P) (f:=fun v => min (inside G (I.erase x) v) 3)
    (g:=fun v => min (inside G I v) 3)
    (fun v _ => by have := inside_mono G (erase_subset x I) v; omega)
  have xn : x ∉ P := fun hx => notMem_erase x E (ps hx)
  rw [sum_insert xn]
  omega

lemma soft_peel {E : Finset V} (w : Weak G E)
    (k : ℕ) (size : k ≤ E.card) : ∃ P, P.card = k ∧ Peel G E P ∧ SoftCapacity G E P := by
  induction k generalizing E with
  | zero =>
    refine ⟨∅,rfl,⟨empty_subset _,by simp,by simp⟩,?_⟩
    intro I hi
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
    refine ⟨insert x P,by omega,⟨?_,?_,?_⟩,soft_step G hx (by omega) p.sub cap⟩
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
variable {A U T P : Finset V}

lemma heavy {G : SimpleGraph V} [DecidableRel G.Adj] (m : Bare G A τ) (s : Level G A U 1) (t : Triad G U T)
    (p : Peel G (U \ T) P) (cap : SoftCapacity G (U \ T) P) :
    17*P.card ≤ 3*across G P U + 4 := by
  obtain ⟨I,y,f⟩ := fees m s t p.sub
  have b := f.counts.2
  have q : across G I (U \ T) = I.card*5 := ten_uniform (fun _ h => f.off h)
  have := cap I f.sub
  omega

lemma launch {G : SimpleGraph V} [DecidableRel G.Adj] (m : Bare G A τ) (s : Level G A U 1) (t : Triad G U T) :
    Weak G (U \ T) := by
  obtain ⟨l,_⟩ := m.rev s t
  have w := strong_weak G m.p.eight m.p.bad (level_core G m.p.b l (by decide))
  rwa [show ((Uᶜ ∪ T)ᶜ : Finset V) = U \ T by ext; simp] at w

lemma strike {G : SimpleGraph V} [DecidableRel G.Adj] (m : Bare G A τ) (s : Level G A U 1) (f : Fan G U T) (ac : 21 ≤ A.card) :
    False := by
  have t : Triad G U T :=
    ⟨fun z hz => mem_filter.mpr ⟨f.sub hz,f.low z hz⟩,f.size,f.adj⟩
  have : 21 ≤ A.card := ac
  have n := m.p.n
  have sc := s.size
  have tc := f.size
  obtain ⟨r,d⟩ := m.rev s t
  have e : (Uᶜ ∪ T) \ T = Uᶜ := by
    ext z
    have h : z ∈ T → z ∈ U := fun h => f.sub h
    simp
    tauto
  obtain ⟨P,pc,p,b⟩ := soft_peel G (launch m s t) 9 (by rw [card_sdiff_of_subset f.sub];omega)
  obtain ⟨Q,qc,q,c⟩ := soft_peel G (launch m r d) 8 (by rw [e,card_compl];omega)
  have h := heavy m s t p b
  have k := heavy m r d q c
  rw [e] at q
  have cu : cut G U + 2 = cut G A + 2*0 := by
    have := degree_count G m.p.eight U
    have := degree_count G m.p.eight A
    have := s.edges
    omega
  have hm : Densest G A := m.p.b.top 0 (by decide)
  have v := prefix_exchange G m.p.eight m.p.bad hm f p q 0 0 cu
    (by omega) (by omega) (by omega) (by omega)
  have := fan_contacts G f p.sub
  omega
structure Source (A U : Finset V) (τ : ℕ) (i j a b : V) : Prop where
  p : Platform G A τ
  s : Level G A U 1
  ri : i ∈ roots G U
  rj : j ∈ roots G U
  ra : a ∈ roots G U
  rb : b ∈ roots G U
  ij : G.Adj i j
  ia : G.Adj i a
  ib : G.Adj i b
  ja : G.Adj j a
  jb : G.Adj j b
  ab : a ≠ b

lemma Source.miss {G : SimpleGraph V} [DecidableRel G.Adj] {i j a b : V} (d : Source G A U τ i j a b) : ¬G.Adj a b := by
  intro ab
  let D : Finset V := {i,j,a,b}
  obtain ⟨iu,di⟩ := mem_filter.mp d.ri
  obtain ⟨ju,dj⟩ := mem_filter.mp d.rj
  obtain ⟨au,da⟩ := mem_filter.mp d.ra
  obtain ⟨bu,db⟩ := mem_filter.mp d.rb
  have sub : D ⊆ U := insert_subset iu (insert_subset ju (insert_subset au (singleton_subset_iff.mpr bu)))
  have k : D.card=4 := by simp [D,d.ij.ne,d.ia.ne,d.ib.ne,d.ja.ne,d.jb.ne,d.ab]
  have h : across G D U=20 := by
    simp [D,across,d.ij.ne,d.ia.ne,d.ib.ne,d.ja.ne,d.jb.ne,d.ab,di,dj,da,db]
  have g : twice G D=12 := by
    simp [-sum_boole,D,twice,inside,d.ij.ne,d.ia.ne,d.ib.ne,d.ja.ne,d.jb.ne,d.ab,
       d.ij,d.ia,d.ib,d.ja,d.jb,ab,d.ij.symm,d.ia.symm,d.ib.symm,d.ja.symm,d.jb.symm,ab.symm]
  have := d.p.n
  have := d.p.ac
  have := d.p.ae
  have := d.s.size
  have := d.s.edges
  have := twice_diff G sub
  have := card_sdiff_of_subset sub
  have c : (U \ D)ᶜ.card=A.card+2 := by rw [card_compl];omega
  have := d.p.b.top 2 (by decide) _ c
  have := degree_count G d.p.eight (U \ D)
  have w := degree_count G d.p.eight (U \ D)ᶜ
  rw [cut_symm] at w
  omega
lemma bare_of (p : Platform G A τ) (bad : ¬ ∃ U i j a b, Crystal G A U i j a b) :
    Bare G A τ := by
  refine ⟨p,?_⟩
  intro U s i ri j rj a ra b rb ij ia ib ja jb
  by_contra ne
  have h : Source G A U τ i j a b := ⟨p,s,ri,rj,ra,rb,ij,ia,ib,ja,jb,ne⟩
  exact bad ⟨U,i,j,a,b,s,ri,rj,ra,rb,ij,ia,ib,ja,jb,ne,h.miss⟩
lemma bare_range (m : Bare G A τ) (ord : OrderedLayers G A) :
    τ = 0 ∧ A.card ≤ 20 := by
  have := m.p.ac
  have := m.p.n
  obtain ⟨U,T,x,y,s,f,_⟩ := starting_layers G m.p.eight (by omega) m.p.bad ord
  have t : Triad G U T :=
    ⟨fun z hz => mem_filter.mpr ⟨f.sub hz,f.low z hz⟩,f.size,f.adj⟩
  have := many m s t
  have h : ¬ 21 ≤ A.card := strike m s f
  omega
end Orbit
namespace Orbit
variable {τ : ℕ}
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {i j : V} {S K J : Finset V}

structure Hinge (A H S : Finset V) (τ : ℕ) : Prop where
  p : Platform G A τ
  s : Level G A H 3
  sub : S ⊆ H
  size : S.card = 7
  dual : Level G A (H \ S)ᶜ 3
namespace Hinge
variable {G}

lemma rev (d : Hinge G A H S τ) : Hinge G A (H \ S)ᶜ S τ := by
  have e : ((H \ S)ᶜ : Finset V) \ S = Hᶜ := by
    ext z
    have u : z ∈ S → z ∈ H := fun h => d.sub h
    simp
    tauto
  refine ⟨d.p,d.dual,?_,d.size,?_⟩
  · intro z h
    exact mem_compl.mpr fun a => (mem_sdiff.mp a).2 h
  rw [e,compl_compl]
  exact d.s

lemma degree (d : Hinge G A H S τ) (z : V) :
    inside G H z + inside G (H \ S)ᶜ z = 8 + inside G S z := by
  have := inside_split G d.sub z
  have := inside_add G d.p.eight z (H \ S)
  omega
end Hinge
namespace Source
variable {G}

lemma dual (d : Source G A U τ i j a b) : Level G A (U \ {i,j,a,b})ᶜ 2 := by
  let D : Finset V := {i,j,a,b}
  obtain ⟨iu,di⟩ := mem_filter.mp d.ri
  obtain ⟨ju,dj⟩ := mem_filter.mp d.rj
  obtain ⟨au,da⟩ := mem_filter.mp d.ra
  obtain ⟨bu,db⟩ := mem_filter.mp d.rb
  have sub : D ⊆ U := insert_subset iu (insert_subset ju (insert_subset au (singleton_subset_iff.mpr bu)))
  have k : D.card=4 := by simp [D,d.ij.ne,d.ia.ne,d.ib.ne,d.ja.ne,d.jb.ne,d.ab]
  have h : across G D U=20 := by
    simp [D,across,d.ij.ne,d.ia.ne,d.ib.ne,d.ja.ne,d.jb.ne,d.ab,di,dj,da,db]
  have g : twice G D=10 := by
    have ba : ¬G.Adj b a := fun e => d.miss e.symm
    simp [-sum_boole,D,twice,inside,d.ij.ne,d.ia.ne,d.ib.ne,d.ja.ne,d.jb.ne,d.ab,
       d.ij,d.ia,d.ib,d.ja,d.jb,d.miss,d.ij.symm,d.ia.symm,d.ib.symm,d.ja.symm,d.jb.symm,ba]
  have := d.p.n
  have := d.p.ac
  have := d.p.ae
  have := d.s.size
  have := d.s.edges
  have := twice_diff G sub
  have := card_sdiff_of_subset sub
  have c : (U \ D)ᶜ.card=A.card+2 := by rw [card_compl];omega
  have := degree_count G d.p.eight (U \ D)
  have w := degree_count G d.p.eight (U \ D)ᶜ
  rw [cut_symm] at w
  change Level G A (U \ D)ᶜ 2
  exact ⟨c,by omega⟩
end Source

structure Gate (A U : Finset V) (τ : ℕ) (i j a b x y z : V) : Prop extends Source G A U τ i j a b where
  xo : x ∈ Uᶜ
  dx : inside G Uᶜ x = 3
  yo : y ∈ (insert x U)ᶜ
  dy : inside G (insert x U)ᶜ y = 3
  zr : z ∈ U \ {i,j,a,b}
  dz : inside G (U \ {i,j,a,b}) z = 3

lemma gates (p : Platform G A τ) (cr : ∃ U i j a b, Crystal G A U i j a b) :
    ∃ U i j a b x y z, Gate G A U τ i j a b x y z := by
  obtain ⟨U,i,j,a,b,c⟩ := cr
  have d : Source G A U τ i j a b := ⟨p,c.s,c.ri,c.rj,c.ra,c.rb,c.ij,c.ia,c.ib,c.ja,c.jb,c.ab⟩
  have := p.ac
  have := p.n
  obtain ⟨x,xo,dx,r,_⟩ := level_grow G p.eight p.bad (by omega) p.b d.s (by decide)
  obtain ⟨y,yo,dy,_,_⟩ := level_grow G p.eight p.bad (by omega) p.b r (by decide)
  obtain ⟨z,zr,dz,_,_⟩ := level_grow G p.eight p.bad (by omega) p.b d.dual (by decide)
  rw [compl_compl] at zr dz
  exact ⟨U,i,j,a,b,x,y,z,d,xo,dx,yo,dy,zr,dz⟩
namespace Gate
variable {G}

lemma stage (d : Gate G A U τ i j a b x y z) : Level G A (insert x U) 2 :=
  (up_level G d.p.eight d.p.b d.s (by decide) d.xo d.dx.le).2.1
lemma high (d : Gate G A U τ i j a b x y z) : Level G A (insert y (insert x U)) 3 :=
  (up_level G d.p.eight d.p.b d.stage (by decide) d.yo d.dy.le).2.1
lemma cover (d : Gate G A U τ i j a b x y z) : (G.Adj x i ∧ G.Adj x j) ∨
    ((G.Adj x i ∨ G.Adj x j) ∧ G.Adj x a ∧ G.Adj x b) := by
  have h := level_cover G d.p.eight d.p.b d.s d.xo d.dx.le
  have := h _ d.ri _ d.rj d.ij
  have := h _ d.ri _ d.ra d.ia
  have := h _ d.ri _ d.rb d.ib
  have := h _ d.rj _ d.ra d.ja
  have := h _ d.rj _ d.rb d.jb
  tauto

lemma flip (d : Gate G A U τ i j a b x y z) :
    insert y (insert x U) \ {z,y,x,i,j,a,b} = (U \ {i,j,a,b}).erase z := by
  ext k
  have := mem_compl.mp d.xo
  have c := mem_compl.mp d.yo
  have h : k ∈ U → k ≠ x ∧ k ≠ y := by
    intro r
    exact ⟨fun e => this (e ▸ r),fun e => c (mem_insert_of_mem (e ▸ r))⟩
  simp
  tauto

lemma hinge (d : Gate G A U τ i j a b x y z) : Hinge G A (insert y (insert x U)) {z,y,x,i,j,a,b} τ := by
  have su : ({i,j,a,b} : Finset V) ⊆ U := insert_subset (mem_filter.mp d.ri).1
    (insert_subset (mem_filter.mp d.rj).1 (insert_subset (mem_filter.mp d.ra).1
      (singleton_subset_iff.mpr (mem_filter.mp d.rb).1)))
  have xu : x ∉ ({i,j,a,b} : Finset V) := fun h => mem_compl.mp d.xo (su h)
  have yx : y ∉ ({x,i,j,a,b} : Finset V) :=
    fun h => mem_compl.mp d.yo (insert_subset_insert x su h)
  have zn : z ∉ ({y,x,i,j,a,b} : Finset V) := by
    obtain ⟨zu,zo⟩ := mem_sdiff.mp d.zr
    have zx : z ≠ x := fun e => mem_compl.mp d.xo (e ▸ zu)
    have zy : z ≠ y := fun e => mem_compl.mp d.yo (mem_insert_of_mem (e ▸ zu))
    simp only [mem_insert,zy,zx,false_or] 
    simpa using zo
  have k : ({i,j,a,b} : Finset V).card=4 := by
    simp [d.ij.ne,d.ia.ne,d.ib.ne,d.ja.ne,d.jb.ne,d.ab]
  refine ⟨d.p,d.high,?_,?_,?_⟩
  · exact insert_subset (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mp d.zr).1))
      (insert_subset_insert y (insert_subset_insert x su))
  · rw [card_insert_of_notMem zn,card_insert_of_notMem yx,card_insert_of_notMem xu,k]
  rw [d.flip,show ((U \ {i,j,a,b}).erase z)ᶜ = insert z (U \ {i,j,a,b})ᶜ by
    ext; simp]
  exact (up_level G d.p.eight d.p.b d.dual (by decide)
    (by rw [compl_compl];exact d.zr) (by rw [compl_compl];exact d.dz.le)).2.1
end Gate
end Orbit
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
namespace LaneCover

def pack (xs : List Nat) := xs.foldr (fun x q => x ||| (q <<< 2048)) 0
end LaneCover
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
namespace LaneCover

abbrev Planes := List Nat

def digit (i v : Nat) := (v.testBit i).toNat

def value (i : Nat) : Planes → Nat
  | [] => 0
  | a :: as => digit i a + 2 * value i as
end LaneCover
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
namespace LaneCover

abbrev Matrix := Nat → Nat → Nat
end LaneCover
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
namespace LaneCover

abbrev Mask := Nat → Nat
end LaneCover
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover

/-- Carry a set of live lanes and the bit planes of their adjacency matrices. -/
structure Batch where
  active : Nat
  data : Matrix
variable {n i : Nat} {A : Matrix} {b : Batch} {r : Route}
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover

def width (n : Nat) := (1 <<< n) - 1
variable {n i u m t w yes : Nat} {A : Matrix} {a b : Batch} {cs : Tape} {S : Mask}
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover

def table (size : Nat) (xs : List Nat) : Batch :=
  ⟨width size, fun x y => if x=y then 0 else
    (xs[(max x y*(max x y-1))/2 + min x y]?).getD 0⟩
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot

/-- A single mathematical state. The surplus field includes an offset of 32. -/
structure State where
  a : Matrix
  hi : Mask
  b : Mask
  cap : Bool → ℕ
  loss : ℕ
  sur : ℕ
  prev : Bool
  rank : ℕ

/-- Parallel columns of a family of states. -/
structure Bank where
  active : ℕ
  a : Matrix
  hi : ℕ → Planes
  b : ℕ → Planes
  cap : Bool → Planes
  loss : Planes
  sur : Planes
  prev : ℕ
  rank : Planes
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot

def field (f : Mask) (off k : ℕ) : Planes :=
  (List.range k).map fun j => f (off+j)

def unpack (n : ℕ) (D : Batch) : Bank where
  active := D.active
  a := D.data
  hi x := field (D.data x) n 2
  b x := field (D.data x) (n+2) 3
  cap p := field (D.data n) (if p then 5 else 0) 5
  loss := field (D.data (n+1)) 0 3
  sur := field (D.data (n+1)) 3 6
  prev := D.data n 10
  rank := field (D.data (n+2)) 0 7
variable {n i j : ℕ} {s : State} {b : Bank} {w : Mask} {D : Batch}
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
variable {n i k d : ℕ} {s : State} {b : Bank} {w t W : Mask} {cs : Tape}

  {O : Matrix} {force : ℕ → Matrix} {r : Row}
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
variable {n i k d : ℕ} {s : State} {b : Bank} {w t W : Mask} {cs : Tape}

  {O allow : Matrix} {force : ℕ → Matrix} {r : Row}
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
variable {n i k d active : ℕ} {s : State} {b : Bank} {w t W T : Mask}

  {O : Matrix} {h : Bool → ℕ} {cap : Bool → Planes}
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot

/-- Dense input for one chunk. In order, the strict lower triangle,
five columns per known vertex, two caps, the comparison flag, loss,
surplus and rank. All declarations below accept arbitrary payloads. -/
def archive (n size : ℕ) (xs : List ℕ) : Batch :=
  let head := n*(n-1)/2
  let tail := head+5*n
  let get := fun (j : ℕ) => xs[j]?.getD 0
  ⟨width size, fun x y =>
    if x<n then
      if y<n then (table size xs).data x y
      else if y<n+5 then get (head+5*x+(y-n)) else 0
    else if x=n then (if y<11 then get (tail+y) else 0)
    else if x=n+1 then (if y<9 then get (tail+11+y) else 0)
    else if x=n+2 then (if y<7 then get (tail+20+y) else 0)
    else 0⟩
variable {n i j depth w : ℕ} {s : State} {b : Bank} {D : Batch}
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace Orbit

abbrev Shape := List ℕ × List ℕ

structure Display (H : Finset V) (l : List V) (s : Shape) : Prop where
  nodup : l.Nodup
  rows : s.1.length = l.length
  degrees : s.2.length = l.length
  bound : ∀ i, i < l.length → s.1[i]?.getD 0 < 2^l.length
  deg : ∀ i (hi : i < l.length), inside G H l[i] = s.2[i]?.getD 0
  adj : ∀ i (hi : i < l.length) j (hj : j < l.length),
    (s.1[i]?.getD 0).testBit j = true ↔ G.Adj l[i] l[j]

def Realized (A : Finset V) (τ : ℕ) (s : Shape) : Prop :=
  ∃ (H : Finset V) (l : List V), Hinge G A H l.toFinset τ ∧ Display G H l s
namespace Display
variable {G} {H A : Finset V} {l : List V} {s : Shape} {τ : ℕ}
section
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {H : Finset V} {l : List V} {s : Shape}

lemma card (d : Display G H l s) : l.toFinset.card = l.length := List.toFinset_card_of_nodup d.nodup
end

lemma length (d : Display G H l s) (g : Hinge G A H l.toFinset τ) : l.length = 7 :=
  d.card.symm.trans g.size

lemma mem (g : Hinge G A H l.toFinset τ) (i : ℕ) (hi : i < l.length) : l[i] ∈ H :=
  g.sub (List.mem_toFinset.mpr (List.getElem_mem hi))
section
variable {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {H : Finset V} {l : List V} {s : Shape}

lemma inj (d : Display G H l s) (i : ℕ) (hi : i < l.length) (j : ℕ) (hj : j < l.length) :
    l[i] = l[j] ↔ i = j := by
  constructor
  · intro e
    exact d.nodup.getElem_inj_iff |>.mp e
  · rintro rfl
    rfl
end
end Display
end Orbit
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace Orbit.Seven

def lit (n i : ℕ) := if n.testBit i then 1 else 0
def cnt (n : ℕ) := lit n 0 + lit n 1 + lit n 2 + lit n 3 + lit n 4 + lit n 5 + lit n 6

def rowBits (x : V) : List V → ℕ
  | [] => 0
  | y::r => (if G.Adj x y then 1 else 0) + 2*rowBits x r
section
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] 

lemma small (x : V) (l : List V) : rowBits G x l < 2^l.length := by
  induction l with
  | nil => simp [rowBits]
  | cons y l ih =>
    rw [List.length_cons,pow_succ,rowBits]
    split <;> omega
end
section
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] 

lemma bit (x : V) (l : List V) (i : ℕ) (hi : i < l.length) :
    (rowBits G x l).testBit i = true ↔ G.Adj x l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons y l ih =>
    rw [rowBits]
    cases i with
    | zero =>
      rw [Nat.testBit_zero,decide_eq_true_eq,List.getElem_cons_zero]
      split
      · exact iff_of_true (by omega) (by assumption)
      · exact iff_of_false (by omega) (by assumption)
    | succ i =>
      rw [Nat.testBit_succ,List.getElem_cons_succ]
      have h : ((if G.Adj x y then 1 else 0)+2*rowBits G x l)/2 = rowBits G x l := by split <;> omega
      rw [h,ih i (by simpa using hi)]
end
section
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] 

lemma digit (x : V) (l : List V) (i : ℕ) (hi : i < l.length) :
    lit (rowBits G x l) i = if G.Adj x l[i] then 1 else 0 := by
  simp only [lit,bit G x l i hi]
end
section
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] 

lemma lastDigit (x : V) (l : List V) (i : ℕ) (hi : l.length ≤ i) :
    lit (rowBits G x l) i = 0 := by
  have h := (small G x l).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  exact if_neg (by rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt h];decide)
end

def shape (H : Finset V) (l : List V) : Shape :=
  (l.map (fun x => rowBits G x l),l.map (inside G H))
section
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] 

lemma display (H : Finset V) (l : List V) (nd : l.Nodup) :
    Display G H l (shape G H l) := by
  refine ⟨nd,by simp [shape],by simp [shape],?_,?_,?_⟩
  · intro i hi
    simpa [shape,List.getElem?_eq_getElem hi] using small G l[i] l
  · intro i hi
    simp [shape,List.getElem?_eq_getElem hi]
  · intro i hi j hj
    simpa [shape,List.getElem?_eq_getElem hi] using bit G l[i] l j hj
end

def gateShape (X Y Z : ℕ) : Shape :=
  let f := fun i n => n + 16*lit X i + 32*lit Y i + 64*lit Z i
  let d := fun i => 5 + lit X i + lit Y i
  ([f 0 14,f 1 13,f 2 3,f 3 3,X + 32*lit Y 4 + 64*lit Z 4,Y + 64*lit Z 5,Z],
   [d 0,d 1,d 2,d 3,5+lit Y 4,5,3+cnt Z])
end Orbit.Seven
namespace Orbit.Seven
variable {A U : Finset V} {τ : ℕ} {i j a b x y z : V}

def validX (X : ℕ) : Prop := X = 3 ∨ X = 7 ∨ X = 11 ∨ X = 13 ∨ X = 14 ∨ X = 15
section
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {i j a b x : V}

lemma gateX (p : (G.Adj x i ∧ G.Adj x j) ∨
    ((G.Adj x i ∨ G.Adj x j) ∧ G.Adj x a ∧ G.Adj x b)) :
    validX (rowBits G x [i,j,a,b]) := by
  simp only [validX,rowBits]
  split_ifs <;> first | decide | tauto
end
section
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] 

lemma cut6 (i j a b x y z : V) : cnt (rowBits G z [i,j,a,b,x,y]) =
   (if G.Adj z i then 1 else 0) + (if G.Adj z j then 1 else 0) +
   (if G.Adj z a then 1 else 0) + (if G.Adj z b then 1 else 0) +
   (if G.Adj z x then 1 else 0) + (if G.Adj z y then 1 else 0) := by
  rw [cnt,digit G _ _ 0 (by simp),digit G _ _ 1 (by simp),
    digit G _ _ 2 (by simp),digit G _ _ 3 (by simp),digit G _ _ 4 (by simp),
    digit G _ _ 5 (by simp),lastDigit G _ _ 6 (by simp),add_zero]
  rfl
end

lemma gateRows (g : Gate G A U τ i j a b x y z) :
    (shape G (insert y (insert x U)) [i,j,a,b,x,y,z]).1 =
    (gateShape (rowBits G x [i,j,a,b]) (rowBits G y [i,j,a,b,x])
      (rowBits G z [i,j,a,b,x,y])).1 := by
  have ba : ¬G.Adj b a := fun e => g.toSource.miss e.symm
  simp only [shape,gateShape,List.map_cons,List.map_nil,digit G x [i,j,a,b] 0 (by simp),
    digit G x [i,j,a,b] 1 (by simp),
    digit G x [i,j,a,b] 2 (by simp),
    digit G x [i,j,a,b] 3 (by simp),
    digit G y [i,j,a,b,x] 0 (by simp),
    digit G y [i,j,a,b,x] 1 (by simp),
    digit G y [i,j,a,b,x] 2 (by simp),
    digit G y [i,j,a,b,x] 3 (by simp),
    digit G y [i,j,a,b,x] 4 (by simp),
    digit G z [i,j,a,b,x,y] 0 (by simp),
    digit G z [i,j,a,b,x,y] 1 (by simp),
    digit G z [i,j,a,b,x,y] 2 (by simp),
    digit G z [i,j,a,b,x,y] 3 (by simp),
    digit G z [i,j,a,b,x,y] 4 (by simp),
    digit G z [i,j,a,b,x,y] 5 (by simp)]
  simp only [rowBits,G.irrefl,g.ij,g.ia,g.ib,g.ja,g.jb,g.ij.symm,g.ia.symm,g.ib.symm,
    g.ja.symm,g.jb.symm,g.toSource.miss,ba,if_pos,if_false,G.adj_comm i x,G.adj_comm j x,
    G.adj_comm a x,G.adj_comm b x,G.adj_comm i y,G.adj_comm j y,G.adj_comm a y,
    G.adj_comm b y,G.adj_comm x y,G.adj_comm i z,G.adj_comm j z,G.adj_comm a z,
    G.adj_comm b z,G.adj_comm x z,G.adj_comm y z,List.getElem_cons_zero,
    List.getElem_cons_succ,List.cons.injEq]
  repeat' first | exact True.intro | apply And.intro | omega

lemma gateZ (g : Gate G A U τ i j a b x y z) :
    inside G (insert y (insert x U)) z = 3 + cnt (rowBits G z [i,j,a,b,x,y]) := by
  have sub : ({i,j,a,b} : Finset V) ⊆ U :=
    insert_subset (mem_filter.mp g.ri).1 (insert_subset (mem_filter.mp g.rj).1
      (insert_subset (mem_filter.mp g.ra).1 (singleton_subset_iff.mpr (mem_filter.mp g.rb).1)))
  have e : inside G {i,j,a,b} z =
      (if G.Adj z i then 1 else 0) + (if G.Adj z j then 1 else 0) +
      (if G.Adj z a then 1 else 0) + (if G.Adj z b then 1 else 0) := by
    simp only [inside,sum_insert (by simp [g.ij.ne,g.ia.ne,g.ib.ne] :
      i ∉ ({j,a,b} : Finset V)),sum_insert (by simp [g.ja.ne,g.jb.ne] :
      j ∉ ({a,b} : Finset V)),sum_insert (by simp [g.ab] : a ∉ ({b} : Finset V)),sum_singleton]
    omega
  rw [insert30 G (mem_compl.mp g.yo),insert30 G (mem_compl.mp g.xo),inside_split G sub,e,g.dz,cut6]
  simp only [G.adj_comm y z,G.adj_comm x z]
  omega

lemma gateDegrees (g : Gate G A U τ i j a b x y z) :
    (shape G (insert y (insert x U)) [i,j,a,b,x,y,z]).2 =
    (gateShape (rowBits G x [i,j,a,b]) (rowBits G y [i,j,a,b,x])
      (rowBits G z [i,j,a,b,x,y])).2 := by
  have rx := (mem_filter.mp (up_level G g.p.eight g.p.b g.s (by decide) g.xo g.dx.le).2.2).2
  have ry := (mem_filter.mp (up_level G g.p.eight g.p.b g.stage (by decide) g.yo g.dy.le).2.2).2
  simp only [shape,gateShape,List.map_cons,List.map_nil,digit G x [i,j,a,b] 0 (by simp),
    digit G x [i,j,a,b] 1 (by simp), digit G x [i,j,a,b] 2 (by simp),
    digit G x [i,j,a,b] 3 (by simp),digit G y [i,j,a,b,x] 0 (by simp),
    digit G y [i,j,a,b,x] 1 (by simp),digit G y [i,j,a,b,x] 2 (by simp),
    digit G y [i,j,a,b,x] 3 (by simp),digit G y [i,j,a,b,x] 4 (by simp),gateZ G g,ry]
  simp only [insert30 G (mem_compl.mp g.yo),rx,
    List.getElem_cons_zero,List.getElem_cons_succ,List.cons.injEq]
  simp only [insert30 G (mem_compl.mp g.xo),(mem_filter.mp g.ri).2,(mem_filter.mp g.rj).2,
    (mem_filter.mp g.ra).2,(mem_filter.mp g.rb).2]
  repeat' first | exact True.intro | apply And.intro | omega

lemma gateStart (g : Gate G A U τ i j a b x y z) :
    ∃ X Y Z : ℕ, validX X ∧ Y < 32 ∧ Z < 64 ∧ 2 ≤ cnt Z ∧ cnt Z ≤ 5 ∧
      Realized G A τ (gateShape X Y Z) := by
  let l := [i,j,a,b,x,y,z]
  have e : l.toFinset = ({z,y,x,i,j,a,b} : Finset V) := by ext; simp [l]; tauto
  have h : Hinge G A (insert y (insert x U)) l.toFinset τ := e.symm ▸ g.hinge
  have n : l.Nodup := (Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset V))).mp h.size
  have zs : z ∈ insert y (insert x U) :=
    mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mp g.zr).1)
  have := Level.strong_deg G g.p.b g.high (by decide) z zs
  have := inside_add G g.p.eight z (insert y (insert x U))
  have := gateZ G g
  refine ⟨_,_,_,gateX G g.cover,small G y [i,j,a,b,x],small G z [i,j,a,b,x,y],
    by omega,by omega,_,l,h,?_⟩
  have id := Prod.ext (gateRows G g) (gateDegrees G g)
  rw [← id]
  exact display G _ _ n
end Orbit.Seven
namespace Orbit.Seven
variable {A H : Finset V} {τ : ℕ} {s : Shape} {l : List V}

def row (s : Shape) (i : ℕ) := s.1[i]?.getD 0
def deg (s : Shape) (i : ℕ) := s.2[i]?.getD 0
def edge (s : Shape) (i j : ℕ) := (row s i).testBit j
def dual (s : Shape) : Shape :=
  (s.1,(List.range 7).map (fun i => 8 + cnt (row s i) - deg s i))

def sevenSet (m : ℕ) := (range 7).filter (fun i => m.testBit i)

lemma sevenMem {m i : ℕ} : i ∈ sevenSet m ↔ i < 7 ∧ m.testBit i = true := by
  simp [sevenSet]

lemma sevenCnt (n m : ℕ) :
    cnt (n &&& m) = ∑ j ∈ sevenSet m, if n.testBit j then 1 else 0 := by
  rw [sevenSet,sum_filter]
  have e : ∀ j : ℕ, lit (n &&& m) j =
      if m.testBit j then (if n.testBit j then 1 else 0) else 0 := by
    intro j
    simp only [lit,Nat.testBit_and,Bool.and_eq_true]
    split_ifs <;> tauto
  simp only [cnt,e,sum_range_succ,sum_range_zero,zero_add]

structure Shown (A H : Finset V) (l : List V) (τ : ℕ) (s : Shape) : Prop where
  g : Hinge G A H l.toFinset τ
  d : Display G H l s
namespace Shown
variable {G}

lemma len (a : Shown G A H l τ s) : l.length = 7 := a.d.length a.g

def atV (a : Shown G A H l τ s) (i : ℕ) : V := l[i]?.getD (l[0]'(by rw [a.len];decide))

lemma read (a : Shown G A H l τ s) (i : ℕ) (h : i < 7) : a.atV i = l[i]'(by rwa [a.len]) := by
  simp [atV,List.getElem?_eq_getElem (show i < l.length by rwa [a.len])]

lemma mem (a : Shown G A H l τ s) (i : ℕ) (h : i < 7) : a.atV i ∈ H := by
  rw [a.read i h];exact Display.mem a.g _ _

lemma inject (a : Shown G A H l τ s) {i j : ℕ} (hi : i < 7) (hj : j < 7) : a.atV i = a.atV j ↔ i = j := by
  rw [a.read _ hi,a.read _ hj];exact a.d.inj _ _ _ _

lemma degree (a : Shown G A H l τ s) (i : ℕ) (hi : i < 7) : inside G H (a.atV i) = deg s i := by
  rw [a.read _ hi];exact a.d.deg _ _

lemma links (a : Shown G A H l τ s) {i j : ℕ} (hi : i < 7) (hj : j < 7) : edge s i j ↔ G.Adj (a.atV i) (a.atV j) := by
  rw [a.read _ hi,a.read _ hj];exact a.d.adj _ _ _ _

lemma count (a : Shown G A H l τ s) (m i : ℕ) (hi : i < 7) :
    inside G ((sevenSet m).image a.atV) (a.atV i) = cnt (row s i &&& m) := by
  have inj : Set.InjOn a.atV (sevenSet m) := fun _ hj _ hk =>
    (a.inject (sevenMem.mp hj).1 (sevenMem.mp hk).1).mp
  rw [inside,sum_image inj,sevenCnt]
  exact sum_congr rfl fun j hj => if_congr (a.links hi (sevenMem.mp hj).1).symm rfl rfl

lemma whole (a : Shown G A H l τ s) : (range 7).image a.atV = l.toFinset := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [a.read _ (mem_range.mp hi)]
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  have inj : Set.InjOn a.atV (range 7) :=
    fun _ hj _ hk => (a.inject (mem_range.mp hj) (mem_range.mp hk)).mp
  rw [card_image_of_injOn inj,card_range,a.g.size]

lemma dualDeg (a : Shown G A H l τ s) (i : ℕ) (hi : i < 7) :
    inside G (H \ l.toFinset)ᶜ (a.atV i) = 8 + cnt (row s i) - deg s i := by
  have b := a.count 127 i hi
  have e : sevenSet 127 = range 7 := by
    ext j
    rw [sevenMem,mem_range,show (127:ℕ) = 2^7-1 by decide,
      Nat.testBit_two_pow_sub_one,decide_eq_true_eq,and_self]
  have k : row s i &&& 127 = row s i := by
    rw [show (127:ℕ) = 2^7-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by rw [← a.len];exact a.d.bound i (by rwa [a.len]))
  rw [e,a.whole,k] at b
  have := a.g.degree (a.atV i)
  have := a.degree i hi
  omega
end Shown
end Orbit.Seven
namespace Orbit.Seven
variable {A H : Finset V} {τ : ℕ} {s : Shape} {l : List V}

lemma duality (r : Realized G A τ s) : Realized G A τ (dual s) := by
  obtain ⟨H,l,h,d⟩ := r
  have a : Shown G A H l τ s := ⟨h,d⟩
  refine ⟨_,l,h.rev,d.nodup,d.rows,by simp [dual,a.len],d.bound,?_,d.adj⟩
  intro i hi
  have k : i < 7 := by rwa [← a.len]
  have e := a.dualDeg i k
  rw [a.read _ k] at e
  simpa [dual,List.getElem?_eq_getElem (show i < (List.range 7).length by simpa using k)] using e

def fault (s : Shape) (op m : ℕ) : Bool :=
  let i := m%7
  let j := m/7%7
  let k := m/49%7
  let u := m/343%7
  if op = 0 then decide (deg s i < 5 ∨ 8 < deg s i)
  else if op = 1 then decide (deg s i = 6 ∧ deg s j = 5 ∧ deg s k = 5 ∧
    edge s i j ∧ edge s i k ∧ j ≠ k)
  else if op = 2 then decide (deg s i = 5 ∧ deg s j = 6 ∧ deg s k = 6 ∧
    edge s i j ∧ edge s i k ∧ edge s j k)
  else if op = 3 then decide (deg s i = 6 ∧ deg s j = 6 ∧ deg s k = 6 ∧ deg s u = 6 ∧
    edge s i j ∧ edge s i k ∧ edge s i u ∧ edge s j k ∧ edge s j u ∧ k ≠ u)
  else decide (0 < m ∧ m < 128) &&
    (List.range 7).all (fun v => !m.testBit v || decide (4 ≤ cnt (row s v &&& m)))
namespace Shown
variable {G}

lemma forbidCore (a : Shown G A H l τ s) {m : ℕ} (pos : 0 < m) (lo : m < 128)
    (test : (List.range 7).all (fun v => !m.testBit v || decide (4 ≤ cnt (row s v &&& m)))) :
    False := by
  have ex : (sevenSet m).Nonempty := by
    by_contra bad
    have e : m = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      apply Bool.eq_false_iff.mpr
      intro b
      by_cases h : i < 7
      · exact bad ⟨i,sevenMem.mpr ⟨h,b⟩⟩
      have le : m < 2^i := Nat.lt_of_lt_of_le lo (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ i))
      rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt le] at b
      contradiction
    omega
  let C := (sevenSet m).image a.atV
  have c : C.card ≤ 7 := by
    exact card_image_le.trans ((card_le_card (filter_subset _ _)).trans (card_range 7).le)
  have core : Core G C := by
    refine ⟨ex.image _,?_⟩
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨hi,bit⟩ := sevenMem.mp hj
    have w := List.all_eq_true.mp test j (List.mem_range.mpr hi)
    rw [a.count m j hi]
    simpa [bit] using w
  have p := a.g.p
  have := p.ac
  have low : 4*C.card ≤ twice G C := by
    calc
      _ = ∑ _v ∈ C, (4:ℕ) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum core.2
  have := Platform.headBound G p (by omega : C.card ≤ A.card+3) ⟨C,subset_rfl,core⟩
  omega

lemma forbid (a : Shown G A H l τ s) (op m : ℕ) (test : fault s op m) : False := by
  have p := a.g.p
  let i := m%7
  let j := m/7%7
  let k := m/49%7
  let u := m/343%7
  have hi : i < 7 := Nat.mod_lt _ (by decide)
  have hj : j < 7 := Nat.mod_lt _ (by decide)
  have hk : k < 7 := Nat.mod_lt _ (by decide)
  have hu : u < 7 := Nat.mod_lt _ (by decide)
  have im := a.mem i hi
  have jm := a.mem j hj
  have km := a.mem k hk
  have um := a.mem u hu
  dsimp only [i,j,k,u] at hi hj hk hu
  unfold fault at test
  dsimp only at test
  split_ifs at test <;> simp only [← a.degree (m%7) hi,← a.degree (m/7%7) hj,← a.degree (m/49%7) hk,← a.degree (m/343%7) hu,
    a.links hi hj,a.links hi hk,a.links hi hu,a.links hj hk,a.links hj hu,
    decide_eq_true_eq,Bool.and_eq_true] at test

  · have := Level.strong_deg G p.b a.g.s (by decide) _ im
    change inside G H (a.atV i) < 5 ∨ 8 < inside G H (a.atV i) at test
    have := inside_add G p.eight (a.atV i) H
    omega
  · obtain ⟨di,dj,dk,ij,ik,ne⟩ := test
    have r := light_root G jm im di ij.symm
    have jR : a.atV j ∈ roots G H := mem_filter.mpr ⟨jm,dj⟩
    have kR : a.atV k ∈ roots G H := mem_filter.mpr ⟨km,dk⟩
    have w := still_root G p.b a.g.s (by decide) jR kR (fun e => ne ((a.inject hj hk).mp e))
    exact level_indep G p.b (down_level G a.g.s jR) (by decide) r w ik
  · obtain ⟨di,dj,dk,ij,ik,jk⟩ := test
    have ir : a.atV i ∈ roots G H := mem_filter.mpr ⟨im,di⟩
    exact level_indep G p.b (down_level G a.g.s ir) (by decide)
      (light_root G im jm dj ij) (light_root G im km dk ik) jk
  · obtain ⟨di,dj,dk,du,ij,ik,iu,jk,ju,ne⟩ := test
    exact ne ((a.inject hk hu).mp (p.noTwin a.g.s im jm km um di dj dk du ij ik iu jk ju))
  exact a.forbidCore test.1.1 test.1.2 test.2
end Shown
end Orbit.Seven
namespace Orbit.Seven
variable {A H : Finset V} {τ : ℕ} {s t : Shape} {l : List V}

def action (n i : ℕ) := (n >>> (3*i)) &&& 7
def fits (s t : Shape) (n : ℕ) : Bool :=
  decide (t.1.length = 7 ∧ t.2.length = 7) &&
  (List.range 7).all (fun i =>
    decide (action n i < 7 ∧ row t i < 128 ∧ deg t i = deg s (action n i)) &&
    (List.range 7).all (fun j => decide ((action n i = action n j → i = j) ∧
      edge t i j = edge s (action n i) (action n j))))

lemma fitResult (r : Realized G A τ s) {n : ℕ} (test : fits s t n) : Realized G A τ t := by
  obtain ⟨H,l,h,d⟩ := r
  have a : Shown G A H l τ s := ⟨h,d⟩
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at test
  let f := fun i => a.atV (action n i)
  let L := (List.range 7).map f
  have ll : L.length = 7 := by simp [L]
  have get (i : ℕ) (hi : i < L.length) : L[i] = f i := by simp [L]
  have b (i : ℕ) (hi : i < 7) : action n i < 7 := (test.2 i hi).1.1
  have nd : L.Nodup := by
    apply List.nodup_iff_injective_getElem.mpr
    rintro ⟨i, hi⟩ ⟨j,hj⟩ e
    apply Fin.ext
    change L[i] = L[j] at e
    rw [get,get] at e
    rw [ll] at hi hj
    exact ((test.2 i hi).2 j hj).1 ((a.inject (b i hi) (b j hj)).mp e)
  have eq : L.toFinset = l.toFinset := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      exact a.whole ▸ mem_image_of_mem a.atV (mem_range.mpr (b i (List.mem_range.mp hi)))
    rw [List.toFinset_card_of_nodup nd,ll,h.size]
  refine ⟨H,L,eq.symm ▸ h,nd,test.1.1.trans ll.symm,test.1.2.trans ll.symm,?_,?_,?_⟩
  · intro i hi
    rw [ll] at hi ⊢
    exact (test.2 i hi).1.2.1
  · intro i hi
    rw [get]
    rw [ll] at hi
    exact (a.degree _ (b i hi)).trans (test.2 i hi).1.2.2.symm
  intro i hi j hj
  rw [get,get]
  rw [ll] at hi hj
  change edge t i j ↔ _
  rw [((test.2 i hi).2 j hj).2]
  exact a.links (b i hi) (b j hj)
end Orbit.Seven
namespace Orbit.Seven

def orient (s : Shape) (r : ℕ) := if r%2 = 1 then dual s else s
def verify (book : List Shape) (s : Shape) (r : ℕ) : Bool :=
  let k := r/2%8
  let q := r/16
  let t := orient s r
  if k = 5 then
    match book[q%128]? with
    | none => false
    | some b => fits t b (q/128)
  else fault t k q
def line (book : List Shape) (x y r : ℕ) : Bool :=
  (List.range 64).all (fun z => verify book (gateShape x y z) ((r >>> (32*z)) &&& 4294967295))
def slice (book : List Shape) (x : ℕ) : ℕ → List ℕ → Bool
  | _,[] => true
  | y,r::rs => line book x y r && slice book x (y+1) rs
end Orbit.Seven
namespace Orbit.Seven

def book : List Shape :=
  [
    ([94, 125, 19, 51, 47, 90, 35],[7, 7, 5, 5, 7, 7, 5]),
    ([94, 125, 99, 19, 43, 22, 7],[7, 7, 6, 5, 6, 6, 5]),
    ([14, 93, 51, 115, 110, 28, 26],[6, 7, 5, 6, 7, 6, 5]),
    ([30, 125, 35, 83, 43, 86, 42],[6, 7, 5, 6, 6, 7, 5]),
    ([94, 61, 35, 115, 43, 94, 41],[6, 7, 6, 7, 6, 5, 6]),
    ([94, 61, 19, 115, 47, 90, 41],[7, 6, 5, 6, 7, 7, 5]),
    ([30, 125, 83, 51, 47, 90, 38],[6, 7, 6, 5, 7, 7, 5]),
    ([30, 93, 51, 115, 47, 92, 42],[6, 7, 5, 6, 7, 7, 5]),
    ([94, 61, 99, 115, 43, 30, 13],[6, 7, 6, 7, 6, 5, 6]),
    ([30, 93, 115, 115, 47, 28, 14],[6, 7, 6, 6, 7, 6, 5]),
    ([62, 125, 83, 115, 15, 11, 14],[7, 7, 6, 7, 5, 5, 6]),
    ([62, 125, 19, 115, 79, 11, 26],[7, 7, 6, 7, 5, 5, 6]),
    ([30, 125, 3, 83, 43, 18, 10],[6, 7, 5, 6, 6, 5, 5]),
    ([30, 125, 35, 115, 43, 94, 42],[6, 7, 6, 7, 6, 5, 6]),
    ([30, 125, 99, 83, 43, 22, 14],[6, 7, 6, 6, 6, 5, 6]),
    ([62, 125, 99, 83, 43, 23, 14],[7, 7, 6, 6, 6, 5, 6]),
    ([30, 125, 99, 115, 43, 30, 14],[6, 7, 6, 7, 6, 5, 6]),
    ([30, 125, 19, 115, 111, 26, 26],[6, 7, 5, 6, 8, 6, 5]),
    ([94, 125, 19, 115, 47, 26, 11],[7, 7, 5, 6, 7, 6, 5]),
    ([30, 125, 83, 115, 47, 26, 14],[6, 7, 6, 6, 7, 6, 5]),
    ([94, 125, 35, 83, 43, 86, 43],[7, 7, 5, 6, 6, 7, 5]),
    ([94, 125, 19, 51, 47, 26, 3],[7, 7, 5, 5, 7, 6, 5]),
    ([30, 125, 83, 51, 47, 26, 6],[6, 7, 6, 5, 7, 6, 5]),
    ([94, 61, 19, 115, 47, 26, 9],[6, 7, 6, 7, 6, 5, 5]),
    ([30, 93, 51, 115, 47, 28, 10],[6, 7, 5, 6, 7, 6, 5]),
    ([30, 125, 35, 115, 43, 30, 10],[6, 7, 6, 7, 6, 5, 5]),
    ([94, 125, 99, 51, 43, 30, 7],[7, 7, 6, 5, 6, 7, 5]),
    ([46, 125, 83, 51, 110, 27, 22],[6, 7, 6, 5, 7, 7, 5]),
    ([30, 125, 19, 115, 47, 90, 42],[6, 7, 5, 6, 7, 7, 5]),
    ([14, 125, 83, 51, 110, 26, 22],[6, 7, 6, 5, 7, 6, 5]),
    ([30, 125, 19, 115, 47, 26, 10],[6, 7, 5, 6, 7, 6, 5]),
    ([30, 125, 35, 83, 43, 22, 10],[6, 7, 6, 6, 6, 5, 5]),
    ([94, 125, 35, 19, 43, 86, 35],[7, 7, 5, 5, 6, 7, 5]),
    ([14, 125, 83, 115, 46, 26, 14],[5, 7, 6, 7, 6, 5, 6]),
    ([14, 125, 19, 115, 46, 26, 10],[5, 7, 6, 7, 6, 5, 5]),
    ([46, 125, 19, 115, 46, 91, 42],[6, 7, 5, 6, 6, 8, 5]),
    ([30, 125, 51, 115, 79, 14, 26],[6, 7, 5, 6, 8, 6, 5]),
    ([46, 125, 83, 51, 46, 91, 38],[6, 7, 6, 5, 6, 8, 5]),
    ([94, 125, 35, 35, 35, 94, 35],[6, 7, 6, 6, 6, 5, 6]),
    ([126, 125, 35, 19, 43, 87, 35],[7, 7, 6, 6, 6, 5, 6]),
    ([126, 125, 19, 51, 79, 11, 19],[7, 7, 5, 5, 8, 6, 5]),
    ([62, 125, 19, 115, 15, 75, 42],[7, 7, 6, 7, 5, 5, 6]),
    ([126, 125, 19, 51, 15, 75, 35],[7, 7, 6, 7, 5, 5, 6]),
    ([94, 125, 35, 51, 43, 94, 35],[7, 7, 5, 5, 6, 8, 5]),
    ([94, 125, 51, 51, 15, 78, 35],[6, 7, 7, 7, 5, 5, 6]),
    ([62, 125, 83, 83, 15, 67, 46],[6, 7, 6, 6, 7, 6, 5]),
    ([46, 125, 19, 115, 110, 27, 26],[6, 7, 5, 6, 7, 7, 5]),
    ([126, 125, 99, 19, 43, 23, 7],[7, 7, 6, 6, 6, 5, 6]),
    ([126, 125, 35, 83, 43, 23, 11],[7, 7, 6, 6, 6, 5, 6]),
    ([14, 125, 83, 115, 46, 90, 46],[5, 7, 6, 7, 6, 5, 7]),
    ([94, 125, 51, 115, 15, 14, 11],[7, 7, 5, 6, 7, 6, 5]),
    ([126, 125, 19, 83, 15, 67, 43],[7, 7, 6, 6, 5, 5, 7]),
    ([126, 125, 83, 51, 15, 11, 7],[7, 7, 6, 5, 7, 6, 5]),
    ([62, 125, 83, 51, 15, 75, 38],[7, 7, 6, 7, 5, 5, 6]),
    ([126, 125, 19, 19, 47, 83, 35],[7, 7, 6, 6, 6, 5, 6]),
    ([94, 125, 35, 115, 43, 30, 11],[6, 7, 6, 7, 6, 5, 6]),
    ([30, 125, 51, 115, 15, 78, 42],[6, 7, 7, 7, 5, 5, 6]),
    ([126, 125, 19, 115, 15, 11, 11],[7, 7, 6, 7, 5, 5, 6]),
    ([62, 125, 19, 83, 47, 83, 42],[6, 7, 5, 6, 7, 7, 5]),
    ([126, 125, 19, 19, 79, 3, 19],[7, 7, 6, 6, 5, 5, 6]),
    ([46, 125, 19, 83, 46, 83, 42],[6, 7, 6, 6, 6, 5, 6]),
    ([126, 125, 19, 19, 111, 19, 19],[7, 7, 5, 5, 8, 6, 5]),
    ([126, 125, 19, 51, 15, 11, 3],[7, 7, 6, 7, 5, 5, 5]),
    ([78, 125, 19, 19, 110, 18, 19],[5, 7, 6, 6, 6, 5, 6]),
    ([110, 125, 19, 51, 110, 27, 19],[7, 7, 5, 5, 7, 7, 5]),
    ([126, 125, 19, 83, 47, 19, 11],[7, 7, 5, 6, 7, 6, 5]),
    ([62, 125, 83, 83, 47, 19, 14],[6, 7, 6, 6, 7, 6, 5]),
    ([126, 125, 19, 19, 15, 67, 35],[7, 7, 6, 6, 5, 5, 6]),
    ([126, 125, 67, 19, 43, 19, 7],[7, 7, 6, 5, 6, 6, 5]),
    ([30, 125, 51, 115, 15, 14, 10],[6, 7, 5, 6, 7, 6, 5]),
    ([78, 125, 19, 51, 110, 26, 19],[7, 7, 5, 5, 7, 6, 5]),
    ([30, 125, 115, 115, 15, 14, 14],[6, 7, 7, 7, 5, 5, 6]),
    ([94, 61, 51, 115, 15, 78, 41],[6, 7, 7, 7, 5, 5, 6]),
    ([14, 125, 83, 51, 46, 90, 38],[5, 7, 6, 7, 6, 5, 6]),
    ([126, 125, 35, 19, 11, 7, 3],[7, 7, 5, 5, 6, 6, 5]),
    ([126, 125, 19, 83, 15, 3, 11],[7, 7, 5, 6, 7, 5, 5]),
    ([126, 125, 3, 19, 11, 3, 3],[7, 7, 5, 6, 5, 5, 5]),
    ([14, 93, 115, 115, 110, 28, 30],[5, 6, 7, 7, 6, 5, 7]),
    ([46, 125, 83, 115, 46, 27, 14],[6, 7, 6, 7, 6, 5, 6]),
    ([46, 125, 83, 51, 46, 27, 6],[6, 7, 6, 7, 6, 5, 5]),
    ([46, 125, 83, 83, 46, 19, 14],[6, 7, 6, 6, 6, 5, 6]),
    ([14, 93, 51, 115, 46, 92, 42],[5, 6, 7, 7, 6, 5, 6]),
    ([62, 125, 19, 83, 15, 67, 42],[7, 7, 6, 6, 5, 5, 6]),
    ([62, 125, 19, 83, 47, 19, 10],[6, 7, 5, 6, 7, 6, 5]),
    ([62, 125, 83, 83, 15, 3, 14],[7, 7, 6, 6, 5, 5, 6]),
    ([126, 125, 19, 19, 15, 3, 3],[7, 7, 6, 6, 5, 5, 5]),
    ([126, 125, 3, 3, 3, 3, 3],[7, 7, 5, 5, 5, 5, 5]),
    ([14, 125, 19, 83, 46, 82, 42],[5, 7, 6, 6, 6, 5, 6]),
    ([46, 125, 19, 83, 46, 19, 10],[6, 7, 5, 6, 6, 6, 5]),
    ([110, 125, 19, 19, 110, 19, 19],[7, 7, 5, 5, 7, 6, 5]),
    ([14, 125, 19, 115, 110, 26, 26],[5, 7, 6, 7, 6, 5, 6]),
    ([126, 125, 19, 19, 47, 19, 3],[7, 7, 6, 6, 6, 5, 5]),
    ([126, 125, 3, 19, 43, 19, 3],[7, 7, 5, 5, 6, 6, 5]),
    ([126, 125, 3, 83, 43, 19, 11],[7, 7, 5, 6, 6, 5, 6])
  ]
end Orbit.Seven
namespace Orbit.Seven
variable {A : Finset V} {τ : ℕ} {s : Shape}

lemma verifyResult {B : List Shape} {r : ℕ} (v : Realized G A τ s) (e : verify B s r) :
    ∃ t ∈ B, Realized G A τ t := by
  have g : Realized G A τ (orient s r) := by
    unfold orient
    split
    · exact duality G v
    exact v
  dsimp only [verify] at e
  split at e
  · split at e
    · contradiction
    · rename_i b eq
      exact ⟨b,List.mem_of_getElem? eq,fitResult G g e⟩
  obtain ⟨H,l,h,d⟩ := g
  exact False.elim ((show Shown G A H l τ (orient s r) from ⟨h,d⟩).forbid _ _ e)

lemma sliceResult {B : List Shape} {x y z start : ℕ} {data : List ℕ}
    (v : Realized G A τ (gateShape x y z)) (hz : z < 64)
    (e : slice B x start data) (lo : start ≤ y) (hi : y < start + data.length) :
    ∃ t ∈ B, Realized G A τ t := by
  induction data generalizing start with
  | nil => simp only [List.length_nil] at hi;omega
  | cons r rs ih =>
    simp only [slice,Bool.and_eq_true] at e
    by_cases eq : start = y
    · subst start
      exact verifyResult G v (List.all_eq_true.mp e.1 z (List.mem_range.mpr hz))
    simp only [List.length_cons] at hi
    exact ih e.2 (by omega) (by omega)
end Orbit.Seven
namespace Orbit
variable {A U T : Finset V} {x y z w : V}

structure BareArm (A U T : Finset V) (x y : V) : Prop where
  first : x ∈ Uᶜ
  second : y ∈ (insert x U)ᶜ
  twiceLevel : Level G A (insert x U) 2
  thirdLevel : Level G A (insert y (insert x U)) 3
  rx : x ∈ roots G (insert x U)
  ry : y ∈ roots G (insert y (insert x U))
  dx : inside G Uᶜ x = 3
  dy : inside G (insert x U)ᶜ y = 3
  xt : ∀ a ∈ T, G.Adj x a
  yt : 3 ≤ inside G (insert x T) y

structure BareStart (A U T : Finset V) (x y z w : V) : Prop where
  hi : A.card ≤ 20
  first : Level G A U 1
  triad : Triad G U T
  opp : Level G A (Uᶜ ∪ T) 1
  oppTriad : Triad G (Uᶜ ∪ T) T
  out : BareArm G A U T x y
  inn : BareArm G A (Uᶜ ∪ T) T z w
  yhit : inside G (insert x T) y = 3
  whit : inside G (insert z T) w = 3
  xz : ¬ G.Adj x z
  xw : ¬ G.Adj x w
  yz : ¬ G.Adj y z
  yw : ¬ G.Adj y w
  mass : twice G (insert w (insert z (insert y (insert x T)))) = 30
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] {x : V}

lemma bareInside {S : Finset V} (hx : x ∉ S) (z : V) :
    inside G (insert x S) z = (if G.Adj z x then 1 else 0) + inside G S z := by
  rw [inside, sum_insert hx, inside]
end

lemma bareArm (m : Bare G A 0) (s : Level G A U 1) (t : Triad G U T) :
    ∃ x y, BareArm G A U T x y := by
  have := m.p.ac
  have := m.p.n
  obtain ⟨x,xo,dx,j,rx⟩ := level_grow G m.p.eight m.p.bad (by omega) m.p.b s (by decide)
  obtain ⟨y,yo,dy,h,ry⟩ := level_grow G m.p.eight m.p.bad (by omega) m.p.b j (by decide)
  refine ⟨x,y,xo,yo,j,h,rx,ry,dx,dy,fun _ h => m.meet s t xo dx h,?_⟩
  obtain ⟨l,r⟩ := m.rev s t
  have c : (Uᶜ ∪ T) \ T = Uᶜ := by
    ext a
    have f : a ∈ T → a ∈ U := fun a => t.sub a
    simp
    tauto
  have yU : y ∈ Uᶜ := mem_compl.mpr fun e => mem_compl.mp yo (mem_insert_of_mem e)
  have yT : y ∉ T := fun e => mem_compl.mp yU (t.sub e)
  have xT : x ∉ T := fun e => mem_compl.mp xo (t.sub e)
  have hy : y ∈ Uᶜ ∪ T := mem_union_left _ yU
  have d := Level.strong_deg G m.p.b l (by decide) y hy
  have e := inside_split G (show T ⊆ Uᶜ ∪ T from subset_union_right) y
  rw [c] at e
  have a := inside_add G m.p.eight y U
  have b := inside_add G m.p.eight y (insert x U)
  rw [bareInside G (mem_compl.mp xo)] at b
  rw [bareInside G xT]
  have ind : (if G.Adj y x then 1 else 0) ≤ (1 : ℕ) := by split <;> decide
  by_contra! bad
  have low : y ∈ roots G (Uᶜ ∪ T) := mem_filter.mpr ⟨hy,by omega⟩
  obtain ⟨i,it,yi⟩ := (inside_pos G).mp (show 0 < inside G T y by omega)
  obtain ⟨v,tri⟩ := m.tri l low (r.low it) yi
  exact yT (by rw [m.unique l r tri];simp)
section
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {U T : Finset V}

lemma bareFull {i : V} (t : Triad G U T) (a : ∀ j ∈ T, G.Adj i j) :
    inside G T i = 3 := by
  have e : links G T i = T := by
    ext j
    exact ⟨fun h => (mem_filter.mp h).1, fun h => mem_filter.mpr ⟨h, a j h⟩⟩
  rw [← link_card,e,t.size]
end

lemma bareSeven (p : Platform G A 0) (m : Bare G A 0) (ord : OrderedLayers G A) :
    ∃ U T x y z w, BareStart G A U T x y z w := by
  have := p.ac
  have := p.n
  obtain ⟨U,T,_,_,s,f,_⟩ := starting_layers G p.eight (by omega) p.bad ord
  have t : Triad G U T :=
    ⟨fun z hz => mem_filter.mpr ⟨f.sub hz,f.low z hz⟩,f.size,f.adj⟩
  obtain ⟨opp,r⟩ := m.rev s t
  obtain ⟨x,y,a⟩ := bareArm G m s t
  obtain ⟨z,w,b⟩ := bareArm G m opp r
  have xo := mem_compl.mp a.first
  have yo := mem_compl.mp a.second
  have zo := mem_compl.mp b.first
  have wo := mem_compl.mp b.second
  have xT : x ∉ T := fun h => xo (t.sub h)
  have yT : y ∉ insert x T := fun h => yo ((insert_subset_insert x t.sub) h)
  have zT : z ∉ T := fun h => zo (mem_union_right _ h)
  have wT : w ∉ insert z T :=
    fun h => wo ((insert_subset_insert z (show T ⊆ Uᶜ ∪ T from subset_union_right)) h)
  have zU : z ∈ U := by
    by_contra no
    exact zo (mem_union_left _ (mem_compl.mpr no))
  have wU : w ∈ U := by
    by_contra no
    exact wo (mem_insert_of_mem (mem_union_left _ (mem_compl.mpr no)))
  have zL : z ∉ insert y (insert x T) := by
    have n : z ≠ x := fun e => xo (e ▸ zU)
    have k : z ≠ y := fun e => yo (mem_insert_of_mem (e ▸ zU))
    simp [n,k,zT]
  have wL : w ∉ insert z (insert y (insert x T)) := by
    have n : w ≠ x := fun e => xo (e ▸ wU)
    have k : w ≠ y := fun e => yo (mem_insert_of_mem (e ▸ wU))
    simp [n,k] at wT ⊢
    exact wT
  have sz : (insert w (insert z (insert y (insert x T)))).card = 7 := by
    rw [card_insert_of_notMem wL,card_insert_of_notMem zL,card_insert_of_notMem yT,
      card_insert_of_notMem xT,t.size]
  have bound := small_set_cap G p.eight p.bad _ (show 5 ≤ (insert w (insert z (insert y (insert x T)))).card by omega)
    (by rw [card_compl];omega)
  have edges : twice G (insert w (insert z (insert y (insert x T)))) =
      18 + 2 * inside G (insert x T) y + 2 * inside G (insert z T) w +
      2 * ((if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0)
        + (if G.Adj x w then 1 else 0) + (if G.Adj y w then 1 else 0)) := by
    rw [twice_insert G wL,twice_insert G zL,twice_insert G yT,twice_insert G xT,t.mass,
      bareInside G zL w,bareInside G yT w,bareInside G xT w,bareInside G zT w,
      bareInside G yT z,bareInside G xT z,bareFull G t a.xt,bareFull G t b.xt]
    simp only [G.adj_comm z x,G.adj_comm z y,G.adj_comm w x,G.adj_comm w y]
    omega
  have yb := a.yt
  have wb := b.yt
  refine ⟨U,T,x,y,z,w,(bare_range G m ord).2,s,t,opp,r,a,b,by omega,by omega,?_,?_,?_,?_,by omega⟩
  all_goals intro h; rw [if_pos h] at edges; omega
end Orbit
namespace Orbit
namespace BareStart
variable {G} {A U T : Finset V} {x y z w : V}

lemma zu (b : BareStart G A U T x y z w) : z ∈ U := by
  by_contra g
  exact mem_compl.mp b.inn.first (mem_union_left _ (mem_compl.mpr g))

lemma wu (b : BareStart G A U T x y z w) : w ∈ U := by
  by_contra g
  exact mem_compl.mp b.inn.second (mem_insert_of_mem (mem_union_left _ (mem_compl.mpr g)))

lemma hinge (b : BareStart G A U T x y z w) (p : Platform G A 0) :
    Hinge G A (insert y (insert x U)) (insert w (insert z (insert y (insert x T)))) 0 := by
  have xT : x ∉ T := fun h => mem_compl.mp b.out.first (b.triad.sub h)
  have yT : y ∉ insert x T := fun h => mem_compl.mp b.out.second ((insert_subset_insert x b.triad.sub) h)
  have zT : z ∉ T := fun h => mem_compl.mp b.inn.first (mem_union_right _ h)
  have wT : w ∉ insert z T := fun h => mem_compl.mp b.inn.second
    ((insert_subset_insert z (show T ⊆ Uᶜ ∪ T from subset_union_right)) h)
  have h : ∀ i ∈ U, i ≠ x ∧ i ≠ y := fun _ i =>
    ⟨fun e => mem_compl.mp b.out.first (e ▸ i),fun e => mem_compl.mp b.out.second (mem_insert_of_mem (e ▸ i))⟩
  have zL : z ∉ insert y (insert x T) := by simp [(h _ b.zu).1,(h _ b.zu).2,zT]
  have wL : w ∉ insert z (insert y (insert x T)) := by
    simpa [(h _ b.wu).1,(h _ b.wu).2] using wT
  refine ⟨p,b.out.thirdLevel,insert_subset (mem_insert_of_mem (mem_insert_of_mem b.wu))
    (insert_subset (mem_insert_of_mem (mem_insert_of_mem b.zu))
      (insert_subset_insert y (insert_subset_insert x b.triad.sub))),?_,?_⟩
  · rw [card_insert_of_notMem wL,card_insert_of_notMem zL,card_insert_of_notMem yT,
      card_insert_of_notMem xT,b.triad.size]
  have a : (insert y (insert x U) \ insert w (insert z (insert y (insert x T))))ᶜ =
      insert w (insert z (Uᶜ ∪ T)) := by
    ext i
    specialize h i
    clear * - h
    simp
    tauto
  rw [a]
  exact b.inn.thirdLevel

lemma six (b : BareStart G A U T x y z w) :
    inside G (insert y (insert x U)) z = 6 ∧ inside G (insert y (insert x U)) w = 6 := by
  have c : (Uᶜ ∪ T)ᶜ = U \ T := by ext; simp
  have d : (insert z (Uᶜ ∪ T))ᶜ = U \ insert z T := by ext; simp; tauto
  have u := b.inn.dx
  have v := b.inn.dy
  rw [c] at u
  rw [d] at v
  have mz := bareFull G b.triad b.inn.xt
  simp only [insert30 G (mem_compl.mp b.out.second), insert30 G (mem_compl.mp b.out.first),
    b.xz,b.xw,b.yz,b.yw,if_false,zero_add]
  rw [inside_split G b.triad.sub z,inside_split G (insert_subset b.zu b.triad.sub) w,
    u,v,mz,b.whit]
  exact ⟨rfl,rfl⟩
end BareStart
end Orbit
namespace Orbit.Seven
variable {A U T : Finset V} {i j a x y z w : V}

def armShape (Y W : ℕ) : Shape :=
  let f := fun i n => n + 16*lit Y i + 64*lit W i
  ([f 0 46,f 1 45,f 2 43,7+16*lit Y 3,Y,7+64*lit W 3,
    lit W 0+2*lit W 1+4*lit W 2+32*lit W 3],
   [6+lit Y 0,6+lit Y 1,6+lit Y 2,5+lit Y 3,5,6,6])

def armMask (Y : ℕ) := Y = 7 ∨ Y = 11 ∨ Y = 13 ∨ Y = 14
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] {i j a x y : V}

lemma validArm (ij : i ≠ j) (ia : i ≠ a) (ja : j ≠ a)
    (ext : x ∉ ({i,j,a} : Finset V)) (hit : inside G {x,i,j,a} y = 3) :
    armMask (rowBits G y [i,j,a,x]) := by
  simp only [insert30 G ext,G.adj_comm x y] at hit
  simp [-sum_boole,inside,ij,ia,ja] at hit
  simp only [armMask,rowBits]
  split_ifs at * <;> omega
end

lemma armRows (b : BareStart G A U {i,j,a} x y z w) (ij : i ≠ j) (ia : i ≠ a) (ja : j ≠ a) :
    (shape G (insert y (insert x U)) [i,j,a,x,y,z,w]).1 =
    (armShape (rowBits G y [i,j,a,x]) (rowBits G w [i,j,a,z])).1 := by
  have ii : i ∈ ({i,j,a} : Finset V) := by simp
  have jj : j ∈ ({i,j,a} : Finset V) := by simp
  have aa : a ∈ ({i,j,a} : Finset V) := by simp
  have e := b.triad.edge _ ii _ jj ij
  have f := b.triad.edge _ ii _ aa ia
  have g := b.triad.edge _ jj _ aa ja
  have n : ¬G.Adj z x := fun e => b.xz e.symm
  have m : ¬G.Adj z y := fun e => b.yz e.symm
  have p : ¬G.Adj w x := fun e => b.xw e.symm
  have q : ¬G.Adj w y := fun e => b.yw e.symm
  simp only [shape,armShape,List.map_cons,List.map_nil,digit G y [i,j,a,x] 0 (by simp),
    digit G y [i,j,a,x] 1 (by simp),digit G y [i,j,a,x] 2 (by simp),digit G y [i,j,a,x] 3 (by simp),
    digit G w [i,j,a,z] 0 (by simp),digit G w [i,j,a,z] 1 (by simp),
    digit G w [i,j,a,z] 2 (by simp),digit G w [i,j,a,z] 3 (by simp)]
  simp only [rowBits,G.irrefl,e,f,g,e.symm,f.symm,g.symm,b.xz,b.xw,b.yz,b.yw,n,m,p,q,
    b.inn.xt _ ii,b.inn.xt _ jj,b.inn.xt _ aa,b.out.xt _ ii,b.out.xt _ jj,b.out.xt _ aa,
    (b.inn.xt _ ii).symm,(b.inn.xt _ jj).symm,(b.inn.xt _ aa).symm,(b.out.xt _ ii).symm,
    (b.out.xt _ jj).symm,(b.out.xt _ aa).symm,if_pos,if_false,G.adj_comm i y,G.adj_comm j y,
    G.adj_comm a y,G.adj_comm i w,G.adj_comm j w,G.adj_comm a w,G.adj_comm x y,G.adj_comm z w,
    List.getElem_cons_zero,List.getElem_cons_succ,List.cons.injEq]
  repeat' first | exact True.intro | apply And.intro | omega

lemma armDegrees (b : BareStart G A U {i,j,a} x y z w) :
    (shape G (insert y (insert x U)) [i,j,a,x,y,z,w]).2 =
    (armShape (rowBits G y [i,j,a,x]) (rowBits G w [i,j,a,z])).2 := by
  have ii : i ∈ ({i,j,a} : Finset V) := by simp
  have jj : j ∈ ({i,j,a} : Finset V) := by simp
  have aa : a ∈ ({i,j,a} : Finset V) := by simp
  simp only [shape,armShape,List.map_cons,List.map_nil,digit G y [i,j,a,x] 0 (by simp),
    digit G y [i,j,a,x] 1 (by simp),digit G y [i,j,a,x] 2 (by simp),digit G y [i,j,a,x] 3 (by simp),
    b.six.1,b.six.2,(mem_filter.mp b.out.ry).2]
  simp only [insert30 G (mem_compl.mp b.out.second),(mem_filter.mp b.out.rx).2,
    List.getElem_cons_zero,List.getElem_cons_succ,List.cons.injEq]
  simp only [insert30 G (mem_compl.mp b.out.first),b.out.xt _ ii,b.out.xt _ jj,b.out.xt _ aa,
    (mem_filter.mp (b.triad.low ii)).2,(mem_filter.mp (b.triad.low jj)).2,
    (mem_filter.mp (b.triad.low aa)).2,if_pos]
  repeat' first | exact True.intro | apply And.intro | omega

lemma armStart (p : Platform G A 0) (b : BareStart G A U T x y z w) :
    ∃ Y W : ℕ, armMask Y ∧ armMask W ∧ Realized G A 0 (armShape Y W) := by
  obtain ⟨i,j,a,ij,ia,ja,rfl⟩ := card_eq_three.mp b.triad.size
  let l := [i,j,a,x,y,z,w]
  have eq : l.toFinset = ({w,z,y,x,i,j,a} : Finset V) := by ext; simp [l]; tauto
  have h : Hinge G A (insert y (insert x U)) l.toFinset 0 := eq.symm ▸ b.hinge p
  have n : l.Nodup := (Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset V))).mp h.size
  have xt : x ∉ ({i,j,a} : Finset V) := fun e => mem_compl.mp b.out.first (b.triad.sub e)
  have zt : z ∉ ({i,j,a} : Finset V) := fun e => mem_compl.mp b.inn.first (mem_union_right _ e)
  refine ⟨_,_,validArm G ij ia ja xt b.yhit,validArm G ij ia ja zt b.whit,_,l,h,?_⟩
  rw [← Prod.ext (armRows G b ij ia ja) (armDegrees G b)]
  exact display G _ _ n
end Orbit.Seven
namespace Orbit.Seven

def bareBook : List Shape :=
  [
    ([126, 125, 123, 7, 7, 7, 7],[7, 7, 7, 5, 5, 6, 6]),
    ([126, 125, 59, 7, 7, 71, 35],[7, 7, 7, 5, 5, 6, 6]),
    ([126, 125, 43, 23, 11, 71, 35],[7, 7, 6, 6, 5, 6, 6]),
    ([126, 61, 107, 23, 11, 71, 37],[7, 7, 6, 6, 5, 6, 6])
  ]

lemma bareEnter {A U T : Finset V} {x y z w : V} (p : Platform G A 0)
    (b : BareStart G A U T x y z w) : ∃ t ∈ bareBook, Realized G A 0 t := by
  obtain ⟨Y,W,hy,hw,r⟩ := armStart G p b
  rcases hy with h|h|h|h <;> subst Y <;> rcases hw with g|g|g|g <;> subst W
  · exact verifyResult G (r:=3593748490) r (by decide +kernel)
  · exact verifyResult G (r:=3593748506) r (by decide +kernel)
  · exact verifyResult G (r:=3593633818) r (by decide +kernel)
  · exact verifyResult G (r:=3593504794) r (by decide +kernel)
  · exact verifyResult G (r:=2404663323) r (by decide +kernel)
  · exact verifyResult G (r:=3593748522) r (by decide +kernel)
  · exact verifyResult G (r:=3593748538) r (by decide +kernel)
  · exact verifyResult G (r:=3593734202) r (by decide +kernel)
  · exact verifyResult G (r:=2404548635) r (by decide +kernel)
  · exact verifyResult G (r:=3593633850) r (by decide +kernel)
  · exact verifyResult G (r:=3593633834) r (by decide +kernel)
  · exact verifyResult G (r:=3593605178) r (by decide +kernel)
  · exact verifyResult G (r:=2404419611) r (by decide +kernel)
  · exact verifyResult G (r:=3593504826) r (by decide +kernel)
  · exact verifyResult G (r:=3593490490) r (by decide +kernel)
  · exact verifyResult G (r:=3593504810) r (by decide +kernel)
end Orbit.Seven
namespace Orbit.Seven
set_option maxHeartbeats 2000000 in

theorem checked3x0 : slice book 3 0 [722341375298642608406727773549235129436314603307207848645186497992789186472815132155043747352407869352881554803652887364667221322337492407564370251578025211375668357103098565102952943511419568283007295769049853537071006607425488516124663864104916737415346944379451167928083447970189349006163524239815862831423278549800243001235459788262855326348544693298296241380369458703691758684221969170348738132123934182689809534639139762960391104659300930371404081430522603434699770356849984463498023266472108748883108103780346926658524353105417337070925826109129892179513720007092086390024166922182066109321676406653024,
   722341379701188442598586906874928826428537302567134536357599523918229262000596740017365948663394120002189199350177086638069482968330868140467397188956110212136891827037856920500422243188700671640283669694019859186874678650058348873483020827049820684236122787622038332773303048983693004283977941738773064375998570888571383701158545655013840794687259242571025684420282062246003572859147634482482458292985548093273240919151248451812427060686155034964785579381627430443775462878249083684439016979136558047893559120004855016501342791697753988240183109642584723732800986233909642397437830321373796019385514556653664,
   722341379673157908039466434876038615862729279014345508501093909746002027138501831252623746028704195604899536671010995436965449467998240201061727299979568485112546592052199883617668757794814281805935710289801984101161642934705334243273019350166765187559189873379347765866210524663670696888655605614625306626411143639299462391489317889845509808816419834378282480644460891670326299072120650540980612084241502799771714893623117238512931407961750074489857563477442123148850985727297079869263905200623772059519437665066696588551686963994818299255420627932861175262903415099954576382269259444180374738621081046745184,
   727814314343944293132854824111150154152971210748178088612642307716141115486170262654070539669398765778404632309277998623140127097079326225851226380536107979841882751141599816451308530241237914206474705077082898291784011557419784187533349953514381147169732315976647344165237730498487659158011173826283199934039179798166834810133851470519073894098295876595876085924942080746829508930596389184550982733648786906545834438621330736597890140972482391451754796808907579222195223536272051626214242297082864781089346445675795341670053365225439416271099742502487145350992339095164902664833854562801398698038771889209440] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked3x4 : slice book 3 4 [722341381242867843350212866813890407547978597970531068465408303390727179415816722078187093571339961853120646704312102698791325486625404807779241082665905198475879751248993949051863939852452112529421436926002988901091642994474153535033102055617873001467433070970019512663391886584919911026706428566899740603307069598527055732966072739272045017583426693171901892090446443908253631145631751265083999773908039235857172323198465183284687960528427861085826454111819331664621706180609293519070164797339787408470239141603568553732413315359216882402119603677379889577167398601438273231709228567011966461429357601620064,
   722341381270898377909333338812780618113786621523320096321913917562954414277911630842929296206029886250410309383478193899895358986958032747184910971642446925500224986234650985934617425246338502363769396330220863986804678709827168165243103532500928498144365985212710079570484410904942218422028764691047498353037183286968838868776381781181501579752832154152581938734618989594159932141340375079096958827362882332068967465334987230968596387201172343451832500853248564482789353602377075728993187538320027273598729107987457860881934436889993145371005985456788467045910571985451024246487213386770015207561939786924128,
   722341381242867843350212866813890407547978597970531068465408303390727179415816722078187093571339961853120646704312102698791325486625404807779241082665905198475879751248993949051863939852452112529421436926002988901091642994474153535033102055617873001467433070970019512663391886584919911026706428566899740603449086344817270217007342546248471852544129132922406353179421573198076772629661321252596527166722277119282206970500392464324967380301591838139633364827797225269891309210494285039568745582218658339484487413629196266588131397482379999893504875879328057190274799139556702449566295597555170037256324001038432,
   726848277315116376706435603076880451174435516566838651562833900473222524815553733076554731665231092505897165577185065391662798690763830269791893490795139807877061474356670096979504029732031392366268819489706752898396973160595139095636769606592041799041381257656737112250371638272953160771417475819710283993648282070139629926823967674011145684979353200232225530325020015738143822913731751437036107198902993085390969024411383905546620340872135022210645726506216884009043433246153696801961014480317491903522283267693856696486627846438944532716341150902155721287396654982144341784024424627743511524012622434271328] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked3x8 : slice book 3 8 [722341381046654101436369562821658933587322433101007873469869004185136535381152360724991675128510491072093007950149464291063090984297009231939551859830113109305463106349394690872589542095247383688985721096477863301100392987003051123563091717436484524728902671271185544313744216344763759259450075697865436356195078853623606565281478383093728116487550835822699465659698249878512714636442863674571076312699722181346490144501546690188218391457593137761330342782522180600150366123945266812844382347750285489851388957036459558084822521438667059508782231709315050287884400663752811125529232426658017496078323032260704,
   722341381074684635995490034820549144153130456653796901326374618357363770243247269489733877763200415469382670629315555492167124484629637171345221748806654836329808341335051727755343027489133773523333680500695738386813428702356065753773093194319540021405835585513876111220836740664786066654772411822013194105920504691907858306393107136650293489291911005541352839848237074821577815559586998293593937202878645842561644001492823864463193338904108806266438548675089189992503042859197540903022093845610444734799037247479626700825313161036701127028498218414565598056460162064190771668040788862266099015422629285724256,
   722341381046654101436369562821658933587322433101007873469869004185136535381152360724991675128510491072093007950149464291063090984297009231939551859830113109305463106349394690872589542095247383688985721096477863301100392987003051123563091717436484524728902671271185544313744216344763759259450075697865436356332407749756289654624067901717263762083207984311177254293039658425494656047907944467093505542238040629774883506658229097819564332004528300954239412649637850779604998467314750213597651889509075800684795553121365106531510121629087981550997108837105188200824389218296449871119871073051253845117013499838560,
   726862743761880200545551558091290456918029436724407823124817014357001502840454084656189185919198393196116802517119594659155259508382161940579498558673556097061799067725811085691095564456229245118929256469194201262254169877659021251901113661242737894247415833692558268941556771517933003969307229254726950408306670214514984271627095824839799290015528582233126106145708783093128395012422575895952241605187557319138117665326327307457048563613415514650530186231586973358083654588501381736149500272495099213753313706455455229730660389502977538192155859518741301231787398643226045142653177226096497834980807089848416] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked3x12 : slice book 3 12 [722341376649363992474345517995757151076188738257229128480550780917997716123436606744396507955068488420762018309467116299543358644246366334031177188194014973037553826923636466690420058390220325701716467326371470023113439816157315249815911918714548383581633289814838287166646450565973538754845549182627152243353322000243037206398544420407843320134969403276486279523229558926051612851463483570994753308329347411786005120399862058031779621847994939339359042583535309110175319112957128929979708154690275854564959306938636785942572849207890744371207420757493447767768002033008594914606748463785951907605247472697440,
   722341378283195284462299471676628205165134185819062094095856435408793412118454725418619163811942550273146338788475801070963141636562187026785149172649334327607683905192406667867676512396080807605335042954996708233810374662771777955168786895195415678248821859917570274410087564318641124551421259329660327813439887367607094803986852848302831108910000640539431945429574318648627959786501987169247432729425846963126381273110469951923673015875501720487436381574351877753828400699234791059540012935832762948309851726626032897442688881660323668147714944049005622263405821507662165202973447742547621826591011593257056,
   726862291516183022405296622779908607612727612349228184653825821119807436805297753278107813257693852793950034301412316467630871986006566824021753543376311033145361453736705378087813912615413063862262454740775790749689701086026417143216991071677810394574799670993447229906899153608267650182087883640953434803459041775075384242759009871651388028282589315514652815893770754749137233919505092785854805317584726338995679835640651699632906249815916817514207873220618882342793359260110167129983252556818054279948773905821246254653386110921289814480138241635953006252691549700869171446039116716359795569812524343754848,
   722341378282142630543113013485504649707073937405750017527338981783842046166225845069348055041637477901287375170157968814045787836778470436766495148424888422004785263606149425797739016461219262777361865585687305935206829309852371823599978977014544080259281956732913847033029097271439984288209393739894438722247668036096969450732800110755711685243672619876574301375170353424267469614985101166785911064024525336272596338492636813873477072515655911062554814234435587323926574480655191018786826427514571617783214793924816453773024541010626148386542744605722432054634193806549936080782190455454020866492340119797856] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked3x16 : slice book 3 16 [722341379673157908039466434876038615862729279014345508501093909746002027138501831252623746028704195604899536671010995436965449467998240201061727299979568485112546592052199883617668757794814281805935710289801984101161642934705334243273019350166765187559189873379347765866210524663670696888655605614625306626411143639299462391489317889845509808816419834378282480644460891670326299072120650540980612084241502799771714893623117238512931407961750074489857563477442123148850985727297079869263905200623772059519437665066696588551686963994818299255420627932861175262903415099954576382269259444180374738621081046745184,
   722341379701188442598586906874928826428537302567134536357599523918229262000596740017365948663394120002189199350177086638069482968330868140467397188956110212136891827037856920500422243188700671640283669694019859186874678650058348873483020827049820684236122787622038332773303048983693004283977941738773064376103754526480994369710184624931836856065462965262749147643563671413502999487313360795072785831488990416010379754597680298925372000824664045968680883427973568560498867656940797121224437996643366963201194223924808580428964230063656998630943849119005515130307292615369003618915817190738685670447455777325152,
   722341379673157908039466434876038615862729279014345508501093909746002027138501831252623746028704195604899536671010995436965449467998240201061727299979568485112546592052199883617668757794814281805935710289801984101161642934705334243273019350166765187559189873379347765866210524663670696888655605614625306626515657584329425717941145389998807128856759944032573562088366255017419839975634306968572354170848385203223619259763085532281742993925083540656481747402522229347600823265058006431799996040541998029086952529566546986135161190656043853153442739541545105274671519769474681821994899401523840500141839991439456,
   725936891168995474842130437165741844271175971488308326015204956950855119676828675202228973496835472695575779749224180335554545427574024413392779698675205951309434217493118424274575299354256391538952100243980472231053188707062190876029354335986478027436892472161697851040973679141535304151436011080233169434743612671214817796607599963038107106920227930500711754195399649954935749491961211125708169710175902324227970319755897839602615525866575225730660695934168517448768699481847833205518840757084006671328480132578169440904453210765183743270075609623912116976016834450758903562441138137045176137958096103276640] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked3x20 : slice book 3 20 [722341376621333457915225045996866940510380714704440100624045166745743688130625424151519154343682429776470426233348848685466853248842261646647561341272803013069599485830684112474626361827264023150770707719226668461617106693730660542349916088932126547978900557409049614956264769864194612699928179042336368912113841113256371191793715270116759647940294711479779640246403027338615044185719598557943020618142874391755126191979368197230166852737436559595958319056133223670897529536844631100036164121574511422943210637940078655223732172827408131909693108051081397141373413161176903622735339432017881262828395526357088,
   722341378507223994027972544208722638524520530402509968128523395239895674447289881127371534726183167414590633287841323155031895764295126002286111738089831052813001713662485380059271338367729557495699270572248456937751689653196026325981365809491481826428612419117140386489000002069495614655540127423392934858343306289612236334417167203395501476828644286346505132386843247921016879492987978205608307719688316784260876828829116171815937958956602013999673990539801168368120774130276460146416200829096418283713551561542565047668023832928736031109938116310523139572671382508839836281882448638968557540862634210885728,
   725936438923513863609166205301207196848427035999412523219929052446211961991271002885815042789787895753181070242182744159000944913967002243996083245025112399685578074285920164692085072761119661832382269925419401473866142744001163641275857619072802320281149533795852719901003099294583179108266890627021526611542464333191487466939274695663246285588079196848552981244147874758854556498708800062740697494685319428843627483353460596473913846365957255127253567652460669136529798762177223871463467730218828368934755539812399287755283575727023501485779871531059318286840880009815749097784685463286497189012973796982880,
   722341378506386907016076789464470027650396770235033484948890100765529871951118598087026458357002394855640328329638335571119148987631676525081477448108704765328270965332258898198221897505311063881336698026439001108212841423159035321919184818241277894827446259084682838283076903377738775994995006231831972840523625855153660938446886013208203658469898514305642220166785663787348682419150368200471112679382169471733770029151931581008472852506896690262580289612987121813608253445240108984433347890550083826414383992083861706786313627542201277494710731466174202493807126814962000172358169508712856748956839334379616] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked3x24 : slice book 3 24 [722341376593302923356104573997976729944572691151651072767539552572534596665823730726574231542148752452700656476926728629407379300854979061957796222777322486162929611218388707627491542852608855508275141353637001714981639844212434421619325668725100189961073421893963448309816881309407192438456432901453320590808604102270829547126576051189457205545035113283172360425655462101231353021799075198366625915958223169075110965466598086401399455544265717131330067733333253921342804107325899429545624557374931782010374989826746925083190435103996717805696505910047138566349581031851936601976860409459736101705139078824032,
   722341378619127144522531848584485252689975151745057346054562199558069254703303448798032166246749722526448442586741599121507013623484230265465139910866536872964002376742595942642866424406816006325054776031389397582969629062556762880560498634310761173974198613551601441268605629064224449199621922299947480640371089887850238747017818742016163703048897143069048690135222225040953785305920967141065256951389579141666278748251484500578507470051215761909040721013730328331326479541225717458618066074630310705174809735588467365404252686471690411265617924306553540608013696541046230060177847805930583881816013149306976,
   724995893845853617061065526177736555140133255960121247620011678533585330787795953961724569680525074128334713357958222218887996391976721549250492386951329476791972183663270489512672504004441043712246753018222396586219690343032683229086255868397587832182536671555218095662031023948700404546696985709757029715833069003734171924552214143293095104151487822058685362574134889689195227462174837239206348995398161465452217232143355838392201299707241280005432959541185180735369606595863672829294107348248824764819228221894206630859050414594761946580834861845224041439437616187075175679762908989871464811723537883594848,
   722341378618509045252558677453952716623466755074133380681009566116281619379608840938174910110621355452032212703941949295432842983439712202268320913997211639061593250686319238933971041558478466558247104853738106122914101861059727027571100949842623127623809191865216810086808719544469408141945992413867028113988910068398778125716822662184446834043503019191001998574217080044937530011630347817781869105859956457427151455082641744482845922894746699007835729746120594455228514915432125693388939748996406943787084971862174283498672413423961431539286509091979781481747572063629992077948799182454587742542562693480544] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked3x28 : slice book 3 28 [722341406953875667703465807795936049035388201766266869845182902862522863748307381482884162090216399627380867309186379208167183534508456310447781236471228091034272140190815479899223400739840101624819327527006927853240017399620792179121785461228555338365836183866505631581187667867323960771424612981772027622591570727291010584618219028235099356751708807724597121472199597876522780936508724414469906566061601746671590331770719818726565422205799278814337050254862974497000663349315369447611918507691605114769940736966073733497113628240456657336397145640703384083012787237638556459163449690183469483601122362916960,
   722341378730631183489040565443435405593713163891908413716183589216359826461461996476277979501152362262611361197113348601268983714178663748658309577539456468471562619256887963951578432092059314100279655929058884854605406662343069503469007967469900920653860045527505866999552959237398915870193459487767712377309426609793803827559935402142922430278979872990618030185478194587760740208399049584952802376447138067158795682240634780786754814157895992367574859546588546214968387996220903527818232867806229041336801090953654947044284132521591939432961974512319092659610919297986285446530326828584693908203542346203232,
   722341378730631183489040565443435405593720624706517745340514666802968344906807990967035000472076547496300423218050582700926830830828385984458089728753009932178312151039585517680138368531199983266104053870655826246942691857574185754543006122736909668258118224745011985791936417417379606167056923728510102702801289222266827214378785977177732603944700862453267200492104341630703256487512295476906505917797339531771610692416814083184042977359711123235460008960087302164254696993161429136393819356415889666863498824358146016483340138087810807342363840039221563636079210915920554753795394962874330267090123409588320,
   722341375298642608406727773549235129436314603307207848645186497992789186472815132155043747352407869352881554803652887364667221322337492407564370251578025211375668357103098565102952943511419568283007295769049853537071006607425488516124663864104916737415346944379451167928083447970189349006163524239815862831505274071752064449581126617586668822094339686495438043588442361718391170896063334505769345305098202288254998197178714264585087335446333661137856688869817568313205191212730974732810276172559432259664973516886475978875985734564462643584582472022800654781750185475799027703375947867380740062371418208206944] = true := by decide +kernel
lemma pass3 {A : Finset V} {τ y z : ℕ} (hy : y < 32) (hz : z < 64)
    (r : Realized G A τ (gateShape 3 y z)) : ∃ t ∈ book, Realized G A τ t := by
  by_cases e0 : y < 4
  · exact sliceResult G r hz checked3x0 (by omega) (by change y < 0+4; omega)
  by_cases e4 : y < 8
  · exact sliceResult G r hz checked3x4 (by omega) (by change y < 4+4; omega)
  by_cases e8 : y < 12
  · exact sliceResult G r hz checked3x8 (by omega) (by change y < 8+4; omega)
  by_cases e12 : y < 16
  · exact sliceResult G r hz checked3x12 (by omega) (by change y < 12+4; omega)
  by_cases e16 : y < 20
  · exact sliceResult G r hz checked3x16 (by omega) (by change y < 16+4; omega)
  by_cases e20 : y < 24
  · exact sliceResult G r hz checked3x20 (by omega) (by change y < 20+4; omega)
  by_cases e24 : y < 28
  · exact sliceResult G r hz checked3x24 (by omega) (by change y < 24+4; omega)
  exact sliceResult G r hz checked3x28 (by omega) (by change y < 28+4; omega)
set_option maxHeartbeats 2000000 in

theorem checked7x0 : slice book 7 0 [722341375298642608406727773549235129436314603307207848645186497992789186472815132155043747352407869352881554803652887364667221322337492407564370251578025211375668357103098565102952943511419568283007295769049853537071006607425488516124663864104916737415346944379451167928083447970189349006163524239815862831423278549800243001235459788262855326348544693298296241380369458703691758684221969170348738132123934182689809534639139762960391104659300930371404081430522603434699770356849984463498023266472108748883108103780346926658524353105417337070925826109129892179513720007092086390024166922182066109321676406653024,
   722341381270898377909333338812780618113786621523320096321913917562954414277911630842929296206029886250410309383478193899895358986958032747184910971642446925500224986234650985934617425246338502363769396330220863986804678709827168165243103532500928498144365985212710079570484410904942218422028764691047498352894496847798977042635300504440376003454266101364645095866267614483930904932658735206585845982652084529358698348726596396584183613252832821560754470016004638959546183331561297334245276575852573396844360596541726981682069143062152571386882085387103438047064969735393339246877799444205387742193791111528544,
   722341381242867843350212866813890407547978597970531068465408303390727179415816722078187093571339961853120646704312102698791325486625404807779241082665905198475879751248993949051863939852452112529421436926002988901091642994474153535033102055617873001467433070970019512663391886584919911026706428566899740603307069598527055732966072739272045017583426693171901892090446443908253631145631751265083999773908039235857172323198465183284687960528427861085826454111819331664621706180609293519070164797339787408470239141603568553732413315359216882402119603677379889577167398601438273231709228567011966461429357601620064,
   727786988971791168044626461793073531651089105645123140321055892146618993740037981779247604469662393099786685315057194159311907205555756521981650664014250333378995536139844862928944998811847887508431129391057570403139905261710849722644673166069395423494932058794115897544138968078300675292279597082448076090882537283437349832023649108565964393740720399037639483250215947890861940933239379905922976696087529936876352392837026724941674594928190710991924788298261944837316645455828694229366068893354430966042111023957263891020905398974838758823679661403693706759821718483918642345327691510384600868390860656476256] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked7x4 : slice book 7 4 [722341381242867843350212866813890407547978597970531068465408303390727179415816722078187093571339961853120646704312102698791325486625404807779241082665905198475879751248993949051863939852452112529421436926002988901091642994474153535033102055617873001467433070970019512663391886584919911026706428566899740603307069598527055732966072739272045017583426693171901892090446443908253631145631751265083999773908039235857172323198465183284687960528427861085826454111819331664621706180609293519070164797339787408470239141603568553732413315359216882402119603677379889577167398601438273231709228567011966461429357601620064,
   722341381270898377909333338812780618113786621523320096321913917562954414277911630842929296206029886250410309383478193899895358986958032747184910971642446925500224986234650985934617425246338502363769396330220863986804678709827168165243103532500928498144365985212710079570484410904942218422028764691047498353037183286968838868776381781181501579752832154152581938734618989594159932141340375079096958827362882332068967465334987230968596387201172343451832500853248564482789353602377075728993187538320027273598729107987457860881934436889993145371005985456788467045910571985451024246487213386770015207561939786924128,
   722341381242867843350212866813890407547978597970531068465408303390727179415816722078187093571339961853120646704312102698791325486625404807779241082665905198475879751248993949051863939852452112529421436926002988901091642994474153535033102055617873001467433070970019512663391886584919911026706428566899740603449086344817270217007342546248471852544129132922406353179421573198076772629661321252596527166722277119282206970500392464324967380301591838139633364827797225269891309210494285039568745582218658339484487413629196266588131397482379999893504875879328057190274799139556702449566295597555170037256324001038432,
   722341378506386907016076789464470027651815647148940642465975443335576168785023684838215769376466584275595260768031019027361238888837234398227048136727147533239378274755927342990398801550867413080572465969625984655095120165233164850830330777771426749124801992608431901831768307985103000612820606000208251305160257498205891580621061996325319305150769809379750903086804852820493270816355278806840056014295940500209540230506506416438453064460325315780782444531863088834723956037159258705482884434362002485554443453704047604261523263586416690549190180959839684748222615805847081456363943858773770502483652993089632] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked7x8 : slice book 7 8 [722341376649363992474345517995757151076188738257229128480550780917997716123436606744396507955068488420762018309467116299543358644246366334031177188194014973037553826923636466690420058390220325701716467326371470023113439816157315249815911918714548383581633289807986986487447578785105910658294507780003941104055681680983146381020873067959123389876537788961520541790162128685403053946084611288592733225748981523123602543836067959896678350768122662980687441975006374416738724211817922043026340686382621124337431570173864944991672016752537854509858138634474522719185161109064887217662440107857703556935575488430176,
   722341378219073927785091949933608942761438057213414688444865174562472799180732941840698446381873668363658717865309896105148629065178786301475017509685896451081042073221018873194729781243384799712596792059183101920235473607767336315368689971219192493800326169115945305062731585900271963726311867427819890581427045915830533222104559148611569516396663131980581104661063289425643209706140441338132014487352940287324009922673028785518008573390565303134972066002627237704311677774566532928893669510875710775840237892514269790255412368058134022250506454854512677942415675730671179393890939271529204916526455992615008,
   722341378022860185871248645941377468800781892343891493449325875356913413798570899953660704078523020870796630420829548629447970262562233805544537469499411266325606042433846072381691065886739240461236751467581647933095219383816083682174592714656111980022989559202450515240821084999156902891837981075349252578137714918561254045178165778478248805330160035393883257294299261595378940372445179385965391839115483163690439712006177442611563527139184281092674637821544357582012255322142056263680305048772632273429234156480563261637196020426087682657817996284894430730285380373692642825747937184486659050127455957287008,
   722341378730631183489040565443435405588059572678485539048195864042015002492262471229666833186662017642105576184625613086838933708625598345284782541577387046520583043055973775066273484174646546698446037359362960391870061783381970853645814583634486687809428336362386952795399586810756712002078603018014491982276167353806882164309985311885625741693827542493587767211423945680309463691383212694413695805723815282791055553911653834633394249692074463444164206114861050127006204296762693615147066076452572443768027223680279165990612691935256059002518309094909725303658293491280455979452452286985203221008752886939744] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked7x12 : slice book 7 12 [722341376649363992474345517995757151076188738257229128480550780917997716123436606744396507955068488420762018309467116299543358644246366334031177188194014973037553826923636466690420058390220325701716467326371470023113439816157315249815911918714548383581633289542866119133448379693317516279256887789209324340015529423074299606089568018982996621470572334226143690886984881366430391914798732424504027516946086717909543035546229278548991895072939901911195306614405279230157022419250907431875674448752307098438252372666988185773306296110390875486874548636724690601575567654202443660274423449217619253584375303897184,
   722341378730631183489040565443435405595128344235339420830495384725584734036740051299134961262753417971110172248719463870785363619574947646475717052792449300417039474853997606905621826775201524829070824923087830651325642198093568762727703427375386521830897675414493136494442738491216112809127692545759680217265096166402019261971459581746884443773039503184056462623956144532884496624603279687114195169791077259485566027793985977062736894605003284618288804952821188115341539739770404925401336302975021964390490289534799803928601720218130371279482894418028085953821316734074841242607173829079130611187694920794208,
   722341378730631183489040565443435405595128344235339420830495384725584734036740051382203243065798226929412092759954873754927074493133798269898850268234306783612930171529408549845360504098393126188136084905277629713056837881399382367789909694590522464495587883880885239344725525589394565745379763576482976778516032433987435699511743031482226376121494382095458896202694872891819089036812562878106153415846259966500946471958853374427881307948557756027912423483880678910721529897461673481640588511684763433580161353624237380372429125186986684809305542791937129098660765880929103636782156163900392959826245906858080,
   722341378730631183489040565443435405595128344235339420830495384725584734036773292064103268007659238197707349006600943409223658780393646323623601551327840656376435190529223874698413895252039486941051059243595594664616430238777657393584563715494921017792380246311608971083299504442394172399584377248068887474507844201262780354490154328393674914256628784468680448567980000426851386994566469050296335953461574737325929435194800079786067893503945417926213902446865064898561871663607214153243247829812127001120144396872852013254933838312819568990720899171796400028362209556061259041660872402847259112673682424594528] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked7x16 : slice book 7 16 [722341376621333457915225045996866940510380714704440100624045166745743688130625424151519154343682429776470426233348848685466853248842261646647561341272803013069599485830684112474626361827264023150770707719226668461617106693730660542349916088932126547978900557136098689683181145879986071924832226019972367988849394618526148275015169974432719759246868579215068987718788238018607968856017156193446405891164204149879968056989982610251813080624938943166309578447343617076161596456093196361441005154133394746584057198572032329584650720295369718618776768309640826963831518685886410758422944732943698996478837744730208,
   727786987880352228707610390012035642131512681013920339563175612296737898452697778506371049720859126438417463389068738165648192213595164457941288841908131606151808939724056685919350023504073925791283195806164053332639039826370594375450366590464368383399360075319343860654839922612419921915193548860472493687817806592069644094415017745760279123197912418410191085864805464593338778608721917773004047463747732657912459292066293487622891627587396259123017913131188094768112280006538740648079144583518589889420341784075126330653824990702227115436997923207439431128874763644474696806550800247613949198249340511977568,
   727786988132627039622220024755206370126744714508133511633038013480283212549628015486503462932247062008826613690454513711849041862394679565346000552321463395089439504083862467882885054628828223454809151960116485660431733544669051882205778076331558625493759532570787077372920056880555316059024098528422623691452098986573044440966318775959069353833062027924514784452436534633744996398880257420519638987243654708204879495938463593077517906940815695438462986593173294293003707837873861281301396241938754771741574280794622456227577450045141339749931051048256063534283094016482847965751613455216181891895667671957600,
   722341378506386907016076789464470027650396770236186725674757226262946132554391276114973420554685837514156983790203103081230759623358860686204254064389705635107669781264190228101316326513793342452707199342055117020382481055613263204136464504078173534519322688920144865647250259374649069103031309078773072517101368693268708331005717118180109341370259871195106572454520244320589355969381480965025570873450560954792304607081928159249827977881633289015808954980335938058302400478977753651386877464560696474818900783286630640160744850272346813555473217578999502552096049352178452723694633313568013527292308348731488] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked7x20 : slice book 7 20 [722341376621333457915225045996866940510380714704440100624045166745743688130625424151519154343682429776470426233348848685466853248842261646647561341272803013069599485830684112474626361827264023150770707719226668461617106693730660542349916088932126547978900557136098689683181145879986071924832226019972367988880995751284507230350023703954441616127307819418909502933104837669017678504343503277771716416354275827635314526757789562393878248279075316920092184570465807847979119713823678106933551519106362282430304614692699775355637334392776232244581944099402219843109766293595887156769157617008930292809590300999776,
   722341378506386907003024054660784991817946425202376404377751840462099985979002817563559802053296932605784598025374202351424105611980213681483722302668571436145709743552811429449392591378921516631674471703171792419056107284523709823667115393927375806089786779953854066651873239717415473560917797063118973903601966799070552315250403082536090774892143540016835260727397672337897979317068264644342386240426638798835642458988721675609574137520710456330201320157054528180496409595312345893148985717763691933322754251616315919474166994902424470978388206613212890001955083184600072998886123342139692190518296444928096,
   722341378478356372463482684868941873326188642929570507902548556675450462455333943530452457143634737909479533510437416811105486328688273010301269154938091226956560330867676259725855170725593760848320478901604381590051641688627251436327015048107237026100232043925572802222663791408747486085515749814702809832063373617673093356138180912909223224291371318237103668474478598295462055928407797965212390746542713401918381364254076554739423407455433820664214254144341482355829615738936255078678480627091370474238036330239623198314597472868240103227755791179262151889342937057952990145465638774228580771021358924562528,
   722341378506386907016076789464470027651805165907655382927559745232677051288087266367718938420977927795052112724952216823953522971115517151393794897015850632769236702715188559713903651798469689992775741304018046072846817249876559808427815979610420987648346294465933154678005017958255476154201483904073201657477671327308476284736110985935486362251633763351871810296594166284393179569174965336796182802110387258579185659359811836584312948681027329490245425013726635932731759006027809250237329473204428892205614958357656144023252752187207397312951430210240504723213086152665635948674545954453249866444123058208864] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked7x24 : slice book 7 24 [722341406953875667703465807795936049035388201766266869845182902862522863748307381482884162090216399627381051031033533175636343321985530638178074723088211056859669110554116828319001207677137588024594435329922024670882110117025945547995970399961913602918939117009363314089079364338135849342830685119503677065596220864794564887916179380675564682085032884218316271994833226389126895449028609750341038464169739112901816399515674530679172832702993139679661064728461191613518497741659106262225437967086877993539289501574217834336490062318831409314828057668313896603079149897511566776409372086187712626933178006765664,
   722341378730631183489040565443435405593713163891908413715991796516053411216726758856189787581364476569827615690413063723527920586993000261300067111917116613486801357351972741382822700849078137823306946447226859884090954109797732358309010281209555847771339993143992516857746904391751998085883229398414865718248017692710493525453631650640643465806671191896700005234314973787501454710399614714695982262511635579676350900066614958868103720367230948814491853231835427399117027761579405237357053413216911952924417611685780254718122240861574060452396243603998914915081582228047890652878058497408560881851092164411488,
   722341378730631183489040565443435405593720624705694001965087084147977431149139089929121249969382487648274340260337770602422448874190929972946126416283033895550346585172024198673805050147910133553773988221951196243152511884747575617269240423096919893182236366426056175528753709626888323269642077132560474810834916108519456724541986025203043944823750675607478087216800797040284024127148900424472662326095576334646432757859942729902399520540132755899540023184855761581916599307062547181660605097898998925129553799685184439151075215579980753772721632295516570544109919015805588306170818232883159705876098843672672,
   722341378730631183489040565443435405593713163891906676472438504277168846036523626853939376986100980348946873225996284807316624798280601704800714430285777509341897885562974075051382166650744244640714528557268229360162871631638803076557193148407099646206290207799566378829703924705550832142506294274592111680997440871434316046052195476935840585592553174847876701199892367282740109604618134961399761938853270625077579408744903138139974344277814018679294979118891350025006630686183692127084868945735053607377783164037765108563964202355952414399673674111425678079339816150258460234312180108288155558025834191126624] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked7x28 : slice book 7 28 [722341417941845214878690831360898590832133434459565789595383658373848445149381727156997731077852659227657947921932991814873236268512470410284941856051839754447691260144440664263053038574158291040727811117254875248253618574978227356463689279004789910121459805572645840449748341774723842717648077140206315681543800951606824375738275844883781926559783570449780240320081896401969960996751212635593951369569003899857926848963228307116211201116936842347726317958160353869022678509478450830841599270496945017078043443837989405477988100656539609488022983313960493538378029620735290709218259230735507005293665061961824,
   722341378730631183489040565443435405595128344235339420830495384725768378620224418927779615327097212290062185240342738307789915948678080114007395336764984899455854819394740798914957667168549864803165373676334916298543392554328840236678157893319458425148928218381076467764105538563977063722323801587242201269667107967307974210253002655590499768446288883480879185219392299849041026297273198608404285103536774421141726354411617067188643697972755300938171905076244653668625650146589622625667533959194431547445219478603706277116355228895496644019564688192197038649631465929925718933850649193779132524663275830378592,
   722341378730631183489040565443435405595128344235339420830495384725768378620224418927779373250676239414146933331725750030348406206230231125824434856797203632885675699379156532112010407285637752516198078500388308713738495159842942252807514735263408134650997681623511361466239817289079183634675658468747095397425130141531206108772911855977324599976250669224336723811368487480049539779885762294838467129789812900675447857851888905249098283247091752258473057470404498040386284347178593570030216269514553706153360099686873705175026593065164114421074052938377830125180861821311703623181309924034895201184685544702048,
   722341375298642608406727773549235129436314603307207848645186497992789186472815132155043747352407869352881554803652887364667221322337492407564370251578025211375668357103098565102952943511419568283007295769049853537071006607425488516124663864104916737415346944379451167928083447970189349006163524239815862831505274071752064449581126617586668822094347517352873039750216790679333456279096542407071278377913877496457749004751055617581943985011922211397162916008234874745818532985675631021886160567060298239844755836910313323083342457096045322403407354897954667141463742500293629182100041519562977076479193631424608] = true := by decide +kernel
lemma pass7 {A : Finset V} {τ y z : ℕ} (hy : y < 32) (hz : z < 64)
    (r : Realized G A τ (gateShape 7 y z)) : ∃ t ∈ book, Realized G A τ t := by
  by_cases e0 : y < 4
  · exact sliceResult G r hz checked7x0 (by omega) (by change y < 0+4; omega)
  by_cases e4 : y < 8
  · exact sliceResult G r hz checked7x4 (by omega) (by change y < 4+4; omega)
  by_cases e8 : y < 12
  · exact sliceResult G r hz checked7x8 (by omega) (by change y < 8+4; omega)
  by_cases e12 : y < 16
  · exact sliceResult G r hz checked7x12 (by omega) (by change y < 12+4; omega)
  by_cases e16 : y < 20
  · exact sliceResult G r hz checked7x16 (by omega) (by change y < 16+4; omega)
  by_cases e20 : y < 24
  · exact sliceResult G r hz checked7x20 (by omega) (by change y < 20+4; omega)
  by_cases e24 : y < 28
  · exact sliceResult G r hz checked7x24 (by omega) (by change y < 24+4; omega)
  exact sliceResult G r hz checked7x28 (by omega) (by change y < 28+4; omega)
set_option maxHeartbeats 2000000 in

theorem checked11x0 : slice book 11 0 [722341375298642608406727773549235129436314603307207848645186497992789186472815132155043747352407869352881554803652887364667221322337492407564370251578025211375668357103098565102952943511419568283007295769049853537071006607425488516124663864104916737415346944379451167928083447970189349006163524239815862831423278549800243001235459788262855326348544693298296241380369458703691758684221969170348738132123934182689809534639139762960391104659300930371404081430522603434699770356849984463498023266472108748883108103780346926658524353105417337070925826109129892179513720007092086390024166922182066109321676406653024,
   722341381074684635995490034820549144153130456653796901326374618357363770243247269489733877763200415469382670629315555492167124484629637171345221748806654836329808341335051727755343027489133773523333680500695738386813428702356065753773093194319540021405835585513876111220836740664786066654772411822013194105782506102895527874950706148262059102358390244015442669435519420454189988423469847616072922521443767474848016170029677903487714044181998098236258358686707487895074843274897270628019494126263071478225510411974617986034478349141602748493544713419038598757781971797707877140697803303851438776842756542169184,
   722341381046654101436369562821658933587322433101007873469869004185136535381152360724991675128510491072093007950149464291063090984297009231939551859830113109305463106349394690872589542095247383688985721096477863301100392987003051123563091717436484524728902671271185544313744216344763759259450075697865436356195078853623606565281478383093728116487550835822699465659698249878512714636442863674571076312699722181346490144501546690188218391457593137761330342782522180600150366123945266812844382347750285489851388957036459558084822521438667059508782231709315050287884400663752811125529232426658017496078323032260704,
   727801455418554991883742416807471689182186990880715777155691983719609145185331852714599342437525887277360568597820262182681976796913204288469914185368188269565732678048104179178916656755879975789875900482478673489031380404180252890145003461582011596843664168825725985667053498697006193451406421009563450090895493911053541330485394670192019497754870399062013919326831774849290611382277376843131771672184747247133438052341032174561229994167845651839863523718682714212491975228643823706038847591048676483338232259772553124557432931740918911993410298598519935800889937916087061941923292311181353279170339420504160] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked11x4 : slice book 11 4 [722341376649363992474345517995757151076188738257229128480550780917997716123436606744396507955068488420762018309467116299543358644246366334031177188194014973037553826923636466690420058390220325701716467326371470023113439813825938438211086524363294550252078129165019543778904574174492372264437343815794445488579416226564413504261437695362476976646747710410757243106197633783516216264059010121171424645393276290632477314732378730019990309297034699995615068531955979262453146137640962877707689335750696879513778683568284902051833956631233972600134452442686092602834413236186670511666043193404213654312774973522016,
   722341379592570121181995077879229260486031211300077053413640269001388496855867235049962642505328200813693329976672328435053240683494653772988377790991292744369094288731228478886000788739903714472117076200393279830217253173094727936122545372809502256912127277867441391107562087515428721769876283086220392610174995010352441155897077788156667490239339989045450738133001729785678705264179577052820622698811534441982211737533203561246950770816227067218857110485151613701977742283485732554702054348922636883250527861373299284900014398958311539349389360565414090414523099535622494434017992170078196814183240107556960,
   722341379396356379268151773886997786525375046430553858418100969795829111473705193162924900201977553320831242532191980959352581880878101277057897750804807559613658257944055678072962073383258155220757035608791825843076998949143475302928448116246421743134790667953946601285651586616913529213055657831239959715166568199348946829700129806308906657296375225309640203818260259037497640036802816831556012942798055568195083925403944945180051516295218605772121504017903929407444351479357012456180561398769660241892079479652119604507968195474864877240736307221822979320516603759784322935283942992917139197037454477492320,
   722341378730631183489040565443435405582399153621209392728705737504312182874125098999837830611951062584606197611553140101749159010573718052373859565009538844192591299630150427236615265244593609756544279762781923173831487092414156077372646574620411057278887611823783969390749303664222985536765986014389979009784168282237276042496682678456510275996021310321538011818859161337392488910247511684960189482857973352106396507405319148964690975681913279209450540863977191404837895240308299240370848349176510788696351843428282545755248563595148482954616122255876108819254902112899455023610609978835707737356807520125024] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked11x8 : slice book 11 8 [722341381046654101436369562821658933587322433101007873469869004185136535381152360724991675128510491072093007950149464291063090984297009231939551859830113109305463106349394690872589542095247383688985721096477863301100392987003051123563091717436484524728902671271185544313744216344763759259450075697865436356195078853623606565281478383093728116487550835822699465659698249878512714636442863674571076312699722181346490144501546690188218391457593137761330342782522180600150366123945266812844382347750285489851388957036459558084822521438667059508782231709315050287884400663752811125529232426658017496078323032260704,
   722341381074684635995490034820549144153130456653796901326374618357363770243247269489733877763200415469382670629315555492167124484629637171345221748806654836329808341335051727755343027489133773523333680500695738386813428702356065753773093194319540021405835585513876111220836740664786066654772411822013194105920504691907858306393107136650293489291911005541352839848237074821577815559586998293593937202878645842561644001492823864463193338904108806266438548675089189992503042859197540903022093845610444734799037247479626700825313161036701127028498218414565598056460162064190771668040788862266099015422629285724256,
   722341381046654101436369562821658933587322433101007873469869004185136535381152360724991675128510491072093007950149464291063090984297009231939551859830113109305463106349394690872589542095247383688985721096477863301100392987003051123563091717436484524728902671271185544313744216344763759259450075697865436356332407749756289654624067901717263762083207984311177254293039658425494656047907944467093505542238040629774883506658229097819564332004528300954239412649637850779604998467314750213597651889509075800684795553121365106531510121629087981550997108837105188200824389218296449871119871073051253845117013499838560,
   722341378618509045252558677453952716623466755074133380681009566116097974796166027517023609553201192657176958210278427579170385847009234154074250040695856027369454421339723756604876141340443930814043636248974401980563040211769578944128739812861061263178390504291261176427978356869479127409013431150515721261670462294129917501409978145621075074905202521360843740017341916678573763800285908817269038546709347917328256747629132735541555312755588262127311584890782009082243756056428836189873625600144412935987015524172972166882490170958572643063553291295369746484286650025011133858080817773732979068972496448389216] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked11x12 : slice book 11 12 [722341376649363992474345517995757151076188738257229128480550780917997716123436606744396507955068488420762018309467116299543358644246366334031177188194014973037553826923636466690420058390220325701716467326371470023113439723276928344630814511613703702184533943212237992558572767898214923753047224657559852782128543980982011672628061492404129789828024203237885439282703009861634197180803896018323752881963615345412844474301618390169001918499947835265847020143364574922947055108860600158809875429214733472255102963733612581561951415727945525442192746222089862610362360064472309886472483602051847025848442484162656,
   722341378730631183489040565443435405582399153770142200505035446902115361776915206916056775168342525253333653658507284648090012299485818764514022301364155155717265843752746754323489533732831397499698913279318538762465467480234060357084848186399744997546229265814390373843504686006931410026593691286051623528924036752386871207150019841346372879659918550058916129750717269327389324650571612342474933132914079090307130154873873478763983989521440663856236911427405281725899328704260365102894311368863546979025899169427500771123842784372894100416461942242959778064289910679372568458285404016613474865701341466984544,
   722341378730631183489040565443435405582399181963006342079518069550044701628829910271688429250130068943343379208048084148309629441423177689705597258306124577422945550525539889080613532610313630588965218865443594997721148004954611078368077537562729420937646968138204395501778602482896451638372296696281467858083963379249757831229930566724905354675929184441305615659117828727644040401831774964629680234478211310451763288184457262539955303751511704801865309577385554530773014898958591277831533604674966314266324546046356694974187051342622978358396285031674345781776380402556838546073540627935135331990903183114336,
   722341378730631183489040565443435405593713163891906676472438504276985201453080817672758529345241982991132923164337019576668757767542156305394154235149959909254872234197534794707397143060560037761531877651803600672578513674914099188877583398752126339444352764461770642928695262168222257613735264918094399455715254035334048876655746370015946978649565138714407609076482096791692026309359171569923005503358626729445953110870467692841592068083949086660428045544008686056442049892499301175853089614840268697564291837273069421176892791537390124128714689649414448790238977917000434540131462930452458680227527827390560] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked11x16 : slice book 11 16 [722341376593302923356104573997976729944572691151651072767539552572534596665823730726574231542148752452700656476926728629407379300854979061957796222777322486162929611218388707627491542852608855508275141353637001714981639750665939855975706720381040127612672600819986369876674091101225387010827192557290962056769570372262344570206067570354736061046966046185461632629234536443468511936048767608727433033292764652292047241046932923012320996847507541790729867723780268843176418350238158888606656670240024689083160267863313176750753739697996933631369964452594504382267117664675862634734870312036428535017756795338848,
   727801454327116052546726345026433799989856010814083134812622713707371547280384260973538779593084219981206617837139479224386168147020231212111603822541106274886429929140454756652848376132302626245992802303593989728558169316606352353082973703386737431831260716646444301727204892975132284250680706341770969147451827033443755936317042714699037622399182171692201580637257214322250996542096083816261936393331747264177935106588058985249676167754116393570611785529761926052346755907826160080036631431838775952781822069522902671572436210370193447826777870215818239083222170834388992769083436117330424482229785404112992,
   727801454579390863461335979769604527668087647450780121345056135370677195551212510627519714181491997368310824945146871218497002244802931777783000152003326696703130232238659059212191040221625424575448178202316694502317900439352025110068008587517593478580831902222105962981239263349902666973987143365377320109581999918266969174233160423162239228854409854637336252734270576717059937140297260113803053996702679860505744912008357526546059557087244476717086575042173983155140760252526413131562718324323441105917706399737586719304332592447984658010430985490811366255629866248870594968724194790682574900881038044561504,
   722341378618509045252558677453952716623466755074133380681009566116312878032111160404335975319996166240986459876208566655344003965980646659398237942190092939950211141669445782238219982643480448394774884392957577994312392106152523739646947384585446771516694045855102984106502608840736834012769536352647818754493788315875549219078420405962979761096669475799500667496581250004520671568763212117392122816382415803720001197238584403798301492776506319735015196431527036342662036694285017246317202772808790907381298045317701722679063914209410281000533003526844640961875281968470070832974337793679501594140432433938528] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked11x20 : slice book 11 20 [722341406953875667703465807795936049035388201766266869845182902862554122400809700949041838229695222915546326757945093156460174360691115632510984995887674614387474236457262626676082248362265446246273141186392825521037744719058160499208279257195737311776162496943872279105756504968696863152968622085785055022905446097977154028434663063990490714843688905362020281166360874099262865372054103185707224021002958786605519431741211427444419644635310347128300683120124678747354018010163431453945494794421182350146050558432205059407470887545740754612683285401513053834136604647786516294923598470587891328084952469209184,
   722341378730631183489040565443435405582399153617178204083329543275048036876089012332220257389886400380502012757457500820329745692080575465817772475388210994966246477034020254394390678576916369239586980902824258896580908319497163076714936891619252336990532531688989498391170250424384245737564868921686491523520197523945154719290960300081714960612246342498423089229329970944711693513672991411675881216366401532958077717091976352364656824066169642914452360550615984288768293096733541531637430855513101752701782632887918814025091289183185072560739654428479670578132273044716768960717663944879349182620607610617952,
   722341378730631183489040565443435405582399181959139896558305521773416801643692482539120019998154709313039072579428167907712057491846452830339583446343053373701206056609314288177182062265113981075770693619842710859991774498539609709813110528592900362692759141134938259899932378709735584271265741884377865902216112318400949304442700041069705518843726086678658268673933109553878584355499749243730608387420971924943408294308005718297820216323344960348539832623369118997996423024114936035568907127743496098983229421330711480235104846866205615063690915156613683915052667801932670341959128074278536568413965632143456,
   722341378730631183489040565443435405593713163891906676472438504277200104689025946320097053125579803637112148952907844788140455836986186699133624703085241066869703011466119873408463207335872103285143454982694662669639943805929915565103041034209514449611332652175248906214608308985313265122753329187800521812690836924159471649042303176078208142085667546907578138657763551954158606979653850459057662165569668751547832916381308437098781397140887716336841057901924150041101126492039216715644179132368647133358960867374262676670685596169735826193725160029390961215016065715248588947991991608992250467461215301927008] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked11x24 : slice book 11 24 [722341376593302923356104573997976729944572691151651072767539552572534596665823730726574231542148752452700656476926728629407379300854979061957796222777322486162929611218388707627491542852608855508275141353637001714981639750665939855975706720381040127612672600819986369876674091101225387010827192557290962056800501812141056183441109830111759176589541673351869766064174890273472360700012521619397120490258091810803043424683600070911154509674103931780844993504552104644800560360621326056523251574185348446732916506846214788055999652524694545786592525783367211398819281942583435925403546796239114127608531159875680,
   722341378618509045239505942650267680789597553791336464332556308831630380913794365587078428535283785336107245174801061218243731609923029357163297988500356154195131281060714252517962539630939793165873442602655095861411851135096618551924785853502395807797195149416348842770953933753286033573419539459807928956854637863664393168688870476545024284049846098180097858016153650969008543928752165244243070930932813158188041554933693111478107867984301925834632381487842072474347269293137737108625530978728839938026349622478851640492072732923731095627082516288513476764369541899556739773131984058849200780852932764500064,
   722341378590478510699964572858424562297839753511006140569817022682902587026820601692233528693439395770541419438159282661373980080289234652402337397402739056857139063373893902536160307587196796351251223208952420437224785294700996952462450258023656011637412614599748161412089603203522866596840716091111154331769403654722118589076710300748553164335948066276109875752640721455055897186377554159496007951246927795174716050334154316307453995711132719073818910090681672287519042799689043591029117752548043983816258302762289584992327792303801017102080797620244511515350775274734734954552743030172975998239286902128736,
   722341378618509045252558677453952716623466755074133380681009566116312878032119451041077849571730661263967778488028160769923823785197219018491024246186920840784858885484298661591767717516662514178571120393066911745863667725226939385757160831804730139065060502651219445735472434880976684552574879618312759289183305040742975904463016883679910071728850755043494049585029874386997096152121433813027773167975990847672427181096957139910919497370473818293264641563060385838947579320866063373691534423063185160248980150710151364901962834131435791481263050944897822235839991113479282237484876725456209178162226876383328] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked11x28 : slice book 11 28 [722341416568349021481787703415278273107540280372903424626608563934964006126749753413891211093876950065788611537482119465792455688902187933104493737230849724776993617348795983127127600397158561385389847107618328036587935234054836092635233060816078285861428767421868889568449247398456712628137214624332821677052237139987970578217430352379844268577759716689966393596528661568106738841949310691016386790910406625959537579591763108403075257868995448649189683392578356977637008686155466411617416784102851358760893743089131136224631181678842289098148541317530655769188910219572870611200856713489732932896007802323040,
   722341378730631183489040565443435405593713163891906676472400145737138821640093864631615101230663512477490086352859207017037025969706577040131711977920761868896638722540112636807001267400230315107904286621938930414963783384092140321990128118313796439035598226169426014720726205859339787609038082605628279665200347425725903633782735987513660765621551106045725665955437322097656434093987919643213349887380323853060189038312816606872429613416371618867245175258740492981454984432483650582708035645980665288266758615808353553599922060428758537294675662625548587431034091885923196386457676641061442323606294927245408,
   722341378730631183489040565443435405593713163891824302134895746011701013313270700971799352719643480360124423029923990603055083327933422648465630266802576283315473187472619331918137451412803235094552339929163940102813378539345144530174675258346242243689385966626133911313426670897950138100045385290765704231079525109755899397503634327830034860649780639811439525163409717424757164251948830928713403555070588427887514150685368868101962288536006995607301751680792228798937342836765568919740381154744764824780648941515736102965102987932611239926460338442700312010749111242609768854244058151993633447807493873860704,
   722341375298642608406727773549235129436314603307207848645186497992789186472815132155043747352407869352881554803652887364667221322337492407564370251578025211375668357103098565102952943511419568283007295769049853537071006607425488516124663864104916737415346944379451167928083447970189349006163524239815862831505274071752064449581126617586668822094339645150908591922719657593122541917708754947609392210985887971609446746355255110375989173140120996636563166481798327814716689116177953808484177149805102301752298015717097111522529029434104727453072243891451431031661200537378757455129855639932907320094014738268256] = true := by decide +kernel
lemma pass11 {A : Finset V} {τ y z : ℕ} (hy : y < 32) (hz : z < 64)
    (r : Realized G A τ (gateShape 11 y z)) : ∃ t ∈ book, Realized G A τ t := by
  by_cases e0 : y < 4
  · exact sliceResult G r hz checked11x0 (by omega) (by change y < 0+4; omega)
  by_cases e4 : y < 8
  · exact sliceResult G r hz checked11x4 (by omega) (by change y < 4+4; omega)
  by_cases e8 : y < 12
  · exact sliceResult G r hz checked11x8 (by omega) (by change y < 8+4; omega)
  by_cases e12 : y < 16
  · exact sliceResult G r hz checked11x12 (by omega) (by change y < 12+4; omega)
  by_cases e16 : y < 20
  · exact sliceResult G r hz checked11x16 (by omega) (by change y < 16+4; omega)
  by_cases e20 : y < 24
  · exact sliceResult G r hz checked11x20 (by omega) (by change y < 20+4; omega)
  by_cases e24 : y < 28
  · exact sliceResult G r hz checked11x24 (by omega) (by change y < 24+4; omega)
  exact sliceResult G r hz checked11x28 (by omega) (by change y < 28+4; omega)
set_option maxHeartbeats 2000000 in

theorem checked13x0 : slice book 13 0 [722341375298642608406727773549235129436314603307207848645186497992789186472815132155043747352407869352881554803652887364667221322337492407564370251578025211375668357103098565102952943511419568283007295769049853537071006607425488516124663864104916737415346944379451167928083447970189349006163524239815862831423278549800243001235459788262855326348544693298296241380369458703691758684221969170348738132123934182689809534639139762960391104659300930371404081430522603434699770356849984463498023266472108748883108103780346926658524353105417337070925826109129892179513720007092086390024166922182066109321676406653024,
   722341380906501428640767202827207880758282315337062734187340933324000361070677816901280661955060869085644694554319008285542923482633869534911202414947404474183736931421109506458822115125815434517245924075388487872535214410237977972513084333021207041344238100057732709778281594744652222282838395077126647608257942607264000016935339557252073187133353794858983446780592397000126345701307943967061845268979495713838860016860890623690740127835568335386690263261595644125527980369185247736968823455186355547980781682345667418336543382923988614584969823160697307938396544993977481049686378040690911092256155482718304,
   722341378022860185871248645941377468800781892343891493449325875356913413798570899953660704078523020870796630420829548629447970262562233805544537469499411266325606042433846072381691065886739240461236751467581647933095219381484706870569767320304858146693434398552631771853079208619766450358739494474300782414634428458399877782086675522226078501100113823669469907328177857506561321271736620602828925447910874283800700221816624828084841683201266915843578648604247997516463214690101724052896069478603106946971856060249966437132031297243448838435183669064138760814811993325684806509354924692810582642610137661964384,
   722341377834925292459971892439087963929641397545456818434852547916857386585845307083692544295249634810053096584890332033590656842080673197915974530611118077599380294239995441263672024585488385000619221968928831297804073582726714311437560733853997931372327782525492969861714441228644190353506449005979238364529349736263377387825075583668100527653676945726967668652932754140396040650738557282477567460053899759557241086034403792072079397371008713146010712972672197887233146999934456590490829113735033558547882876783253302851717023366288106158225987963188476668513421996980210045583236734134980685175228362391648] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked13x4 : slice book 13 4 [722341380850440359522526258829427459626666268231484678474329704979545891346487999371796256685681020291065369195986825883334856481968613656099862636994321020135046461449795432693315144338042654848550005266952737701109142979531948712093081379255096047990372271572351575964096546104607607492193722828831132109083088108720157397596884026915411215391674978473497039228950055848771798127253976084058152851491405126835807965804628197091748822386758414436834231453225029535679026067281240106618599898160783571232538772469350562437231727518117236615444859741250210998601402726067349019349236286304068530727288462901344,
   722341380934531963199887674826098091324090338889851762043846547496227595932772725666022864589750793482934357233485099486646956982966497474316872303923946201208082166406766543341575600519701824351593883479606362958248250125590992602723085809904262538021171014300423276685374119064674529678160731201274405357980019981150015047547910961985144853248395899390474912072249992841162018001191729161091778899675619778627841527319850031245048304406206279705442868547832493928012820899783587455899884065103600064227828775688318729356297963998635399640992670527263548778281297834719162683436199916191873163894550356295776,
   722341379396356379268151773886997786525375046430553858418100969795829111473705193162924900201977553320831242532191980959352581880878101277057897750804807559613658257944055678072962073383258155220757035608791825843076998949143475302928448116246421743134790667777892642761237720685895145768232704738198893884503473729085809881136825734166659041668881083416583740606949256082696420282663020418064513242612718781396031080325234489309351700650943289238815643653095919607796209542413336840570701122556358557321159955580817436012754076786524903696471447326410007246983200452684479749577864044547288177958044638904416,
   722341378730631183489040565443435405595128344235339420830495384725584734036756685775697748583425918685985792213531926161168213056983013056298086109672226060647632891665503147887538164709217065985395049411357015687546917860636311774360070010762545954173139562149724270012016531573703927309328701687987680006375226339636664533302746684339248504184508912188659742452737685224982014844865546259489989534482522069568266387720621775779249496873618925106984307677152572046091183127476945495426426280726741154576473605897031262168294056323714750515823451164575320125016161485454184092204611460465322154148094501978208] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked13x8 : slice book 13 8 [722341380850440359522526258829427459626666268231484678474329704979545891346487999371796256685681020291065369195986825883334856481968613656099862636994321020135046461449795432693315144338042654848550005266952737701109142979531948712093081379255096047990372271572351575964096546104607607492193722828831132109083088108720157397596884026915411215391674978473497039228950055848771798127253976084058152851491405126835807965804628197091748822386758414436834231453225029535679026067281240106618599898160783571232538772469350562437231727518117236615444859741250210998601402726067349019349236286304068530727288462901344,
   722341380906501428640767202827207880758282315337062734187340933324000361070677816901280661955060869085644694554319008285542923482633869534911202414947404474183736931421109506458822115125815434517245924075388487872535214410237977972513084333021207041344238100057732709778281594744652222282838395077126647608391923038998446395778871727052115126039692878160299326517052576445078858489512675334591347239035014565841081032485255264601419297506625774393243732522381154715114776507900796766475442109002231130113587081330057135062494924591022254163491560949803138922645524988824840886515282126977027993588934570410080,
   722341378022860185871248645941377468800781892343891493449325875356913413798570899953660704078523020870796630420829548629447970262562233805544537469499411266325606042433846072381691065886739240461236751467581647933095219307255334458223273068014044131932776337148581424346940537083857167280206812883895136991407815800204517546261152018050589856726139232701977786657492836486606658961468001587209442999764141652920559431056156631387095558227678972961336645564573367263928521008125186446024850578134915435797872584502052783562645142453877897132814474055376636812137090011462093724359396097740962097128060414328928,
   722341378730631183489040565443435405588059572827418346824525573439818181395069213622448565063725981025708652185178728275981614147361079587222428452640966093435549305584200348092393529722192182806038411395919578553201105050742573192203779829479427743551792808099294881300207241880486598703529350675063133300049367556780854201551895755939800394705435084277914521528804832392205052708803354726709581030121085365893719596415724912575429168368414256208621462063886157953303784432848937050606719561974052231527942959977847468102189750913963669939576320128148170813399696031238946119459197348287000794947865844645984] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked13x12 : slice book 13 12 [722341380850440359522526258829427459626666268231484678474329704979545891346487999371796256685681020291065369195986825883334856481968613656099862636994321020135046461449795432693315144338042654848550005266952737701109142979531948712093081379255096047990372271572351575964096546104607607492193722828831132109215729154695309092240793257186055671622286835699948155406657743652912539466154567681590483917753804140267560042816065731314161283707464763768845460471478476289318687724135215387626558196799493261885103692613533946474888845775795963208489341794882319211373979297036197292673446548547337652977702998638688,
   722341378730631183475987830639750369761259142952543376170643387326581579509834077855504635574951013742584915638324892756507917867398286736506225371122125446854138103927659759609274841748555884504065375477821975517252919608202908688447848272402236809034580476256376452222468462077996849903963269890706076845212304289177494969220871965456918326330497014268824653817971073299148915848733533646119673116667425024189039999961037978640154871306196163954964634519098504128603260529943858016114295146385103640902873251916000308876322973211184384000148356044140459064311885772750610580352264251346423138081529611157600,
   722341378730631183489040565443435405595128344235339420830495384725584734036781609746598767686238327657866104750248714387972383858991462776529657358259048104215668569077754197281640160787242615699158528016703691605990767922105410064805709564511251322975051116464168560562289280564432831645914716877724605870399331683041815388857298874668570723156895186724161450321125939288644246131953172136626081010200905801984172670903526115630783770792389149746771052895914852498766338449854759529283697458806762812136176264642150707670925084899044036874097423634729240606967106715776283617216746834426900937864110403485792,
   722341378730631183489040565443435405595128344235339420830495384725584734036781609746598767686238327657866104750248714387972383858991462776529657358259048104215668569077754197281640160783395503514370155564080669381724482717246705962158874791220366522924111039799092947461659258236534722457799814167655756844598784648253338038710348456340488413632602470045643567443656380188977036601956183728057196052096538703744968677393312697393420588305464051744685249222360845465004820349529520841314639168333143053822391723536544681205619560167231687895584375702343305875516246078061382189716382909335155067036225199145056] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked13x16 : slice book 13 16 [722341377938768582193887229944706837103357821685524409879809032839441870046379351434199958007265123522601658397609102368653489658379571223397336021686505209125222456605140338836257327224132045436075064218898319109262977848186711426293756632568454578442857597093109111080401073871386842708497287059093935699999952404556177306508773939285923945618520412566550485825253875744138512591763292481694023742409774066868427152478959446422910190247386096547912596022124670550890094893735748628671579993529542035839181693945962758618991698755900305202069060336456172481593190440766393094584263118581936679087763911344224,
   722341377834925292446919157635402988959847356191120042634255789427173091437268926588620644912720475760752417211722938821614703623173886363103615132497196029454476478468957332183744580259942414148431392605052869162153670470610224457971548382493488949975249099947488787136283055318514570166639094383482799739965982157881436615946010499369867815423049078039732869272166497221766124511542641213630078172702408556348449836495485408650028502848584893903181429852404297539753332091502675940943816738923742939768316654006759960192988545746239402339479631643939882223936898237437926008091761922418436130905076204044384,
   722341406953875667703465807795936049035388201766266869845182902862554122400809700949041838229695222915546510479792247123929319208796253656642286156855131566378461091557767896781848823043299343889118696686589357982534551773778164575510186356019129295231636399705429943014331349894748096656890497157597365421891704695111804103381643559785991547512031942447055229941917075037692943749760769542072668704602998178946160722894732990722229031185799075683970286659078448720904684678360323415509868638061614244474124606874699372135727264964754637985092184124895908760091547334435044941785313266119241526260984436490336,
   722341378730631183489040565443435405593713163891910412236857551608323477895896373147468339975382434781593061593921980659359994231572774075516977098809236522008962055962086857699975837322726027784869309665432684610388543109092662563363034349617309028635686915593150885365933243877892819493169570273515119895950000715416114836234082790892166800063544221961043283222808940877911205211123046589656151747993371856729737014595566719376123695302745371824704272573673116637868338228008137522614239874469933243752893386890862341604861052610586310720435543763172249872490687440967676819641696502845549708788220005711968] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked13x20 : slice book 13 20 [722341379312264775590790357890327154827950975772186774848584127278576378289029880906567887107071418989795129676747571222751096316143822212544176598669879761614965921811058503826887164556553255011460509723944027396480720999036081880778679884913404637745683723642485719989533986212012727348557634512229388300376076058030870851233015238428320331204720429762334198437474747830498463621802712924549360994031702103199074286263570619923545634154079708770203496374301888164994922208065462139439328527264355432332642513159716922609448823889909532098215169326597343813891905259771359495461137239980484083337151293423712,
   722341378730631183423776891425010226425782337821355710622494772251494146860779851188876212929691237599491789971030816238591298379739447159088243839721826398568888568439767831012512277263820377750552695589599706730813350438615553878801125183807545418714948784056403907465938047490238450218718150696208897258369495865396815457266010585253777446013708994919503793519010474535878634697463223943239466854538220995054981058854272210948960218440471751832348791736942733055249859166732555920350643428967412670120736139633646521038847377065167443006155191306948610698524682331814345417008058210546438841735611255095392,
   722341415587280311912571183454120903304259456025287449648912067907167079215939543978702499577123712601478358036927536054758306523924563477583396047040839828769049923378736625023603867940178074593808180346183118973851936916408490245452060430969555375417653937079299968647265831507993106887617567040821192235805528117017093651924613478899786467301527611252763931265214127905285111234275849144699979981171731090798690626662439153827212266676462391019529111274532197283547008199373063802241483413519639305874175195990907518564343174464062714187499390357300464414015295927848488245647212415040679955525298882084960,
   722341378730631183489040565443435405595128344235339420830495384725799637272726738393937291466576035578227644689101452256082891835488803132471606770531905408974648949417661998029380915795470527204379777493234304525365925331485604149139635243541281042506401400846435950372124067040752511711911647743387360847809518447689125845525697019685026328050330588460793689439403800845738982667127958310273867068109747671479865914291183151449738559941128773113948272233899504926345146063738156505199329486053081092927344987550221960625025090282606364794725267460275617061069277291489112676646205037804603284489433799196768] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked13x24 : slice book 13 24 [722341377938768582193887229944706837103357821685524409879809032839441870046379351434199958007265123522601658397609102368653489658379571223397336021686505209125222456605140338836257327224132045436075064218898319109262977779952307958073956251466578992243912805931449817999884370199286273462442847840543821931821249105540605513618665663482199565067889141521077006905026322133108762074538450472105031585172797767766477979716879628688754648496419121956071370652095673694810504478851367614386691005793865884302141350029909730233829384256691720067949719724875522133011740527886557402183886294930360957936587581161568,
   722341378730631183449882361032380298091404063702478682243678727207160899563580269506938612502045474278378783354754162190969151186645858807823535146413247089203424731778330423660455173522425047375046692175307513547236571486973877136857929288494372827532179911922698390769482677620956332881856042849595275014761720947944514960840793778568201117422511991374796398932623170165624468607543036985015751023794284434661186673876673177930380051742713588795965243025756179895526064065942024944783024300410271793479570628762509972153037229775339024612586715648380576865262419526449234515552285829322535442937582855389280,
   722341415391066569998727879461889429343603291155764254653372768701607693833777502091664757273773065108616270592447188579057647721308010981652916276809346459169263813564623699381745798737976285259610692081192351678594723617712346480226108747447954782686153538502621104428335502380419356655101042725293377990034759402882882525821364162556291128215402709688997824416957376703748925609627779153731177452158805342802042219758627233708094461160814670306567019034231694778846293762685894974702324870413753279087842531145876546381868293345088440103850613053767229396806806226138477772901364708979792060010972605055072,
   722341378730631183489040565443435405593713163891906676472400145737138821640093864631615101230663512477490270074706360984506170817811715064263013138888218820887627726659888037564343475342023118863864163995731858740333175444050780292735825413612230059901853381768134203374385382374715991395655090839625916207831986688694117979897073913649822033484892019285114420372719554203903923493997767806874568317342705087511758373671216805297485647861821796456454412228258614840209168891810728389283291937467139168441276082637838396602470044212918201772033275271826392877839470703443955643036172925208726883272139642765408] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked13x28 : slice book 13 28 [722341378730631183475987830639750369761259142952543370122192073383562759725733909718819647117486234692815226604885774377827150646734399657359829267914239102013730770657141654274090356593108288572624855422394513203278409934612069782876081357267787902657571184261086091707418915763698407253248619266365898056372423690934551045813338201569427870314938234411731299519487726111658114817576968328798123716935704441509478248797322888507435252285795200631631415099845898300872178981442147262728166168550409154248680688918747218133294663010163076910320345706510694969713465944584282083977222972260322651614041155305568,
   722341378730631183475987830639750369761259142952542504481965410360994574056529149135424037904857933064204866940708863924000358351907710087929003374142543924528877406284517896786104062714949773883359206334379917962294127433757971437375366764413712289527173193665663746207390056821551212702513717746328568551224306843368585003326236576658591747519722103529873004722604531867086767091065889165400223370786269240317848396039158350049565251356261255890582304220981199724540350603488216387439272448259840000800725928254705295097153215020133202374746024557570737300968678257109494380687718185717989688684313617367136,
   722341378730631183489040565443435405595128344235339420830495384725799637272735056076432791145155237764004270004314464545661951855138447647306484794092993661660717364076495915323363550433490708276383618507859631768644176636677922326535573591920487058569130988521583068268592402078737776816875064277350998692804181328069474402723403309457511876294201268224643439258197759113886602357036320498673360216464482279321067819707586424236265837107708185382141370456350013384416066406138566571615131358418871734836221954028793264206592470229460229981754019349398886762584548429716341988318825722221617496562769116266592,
   722341375298642608406727773549235129436314603307207848645186497992789186472815132155043747352407869352881554803652887364667221322337492407564370251578025211375668357103098565102952943511419568283007295769049853537071006607425488516124663864104916737415346944379451167928083447970189349006163524239815862831505274071752064449581126617586668822094347517352876705529919208980215055345076658087414975713391564162584126623463277162277043668545443585429121645570408547347964321363423440889171928790640274695846277910886073189558157780634949100341029035985349247926577188749495679987808221068325267017468223583944800] = true := by decide +kernel
lemma pass13 {A : Finset V} {τ y z : ℕ} (hy : y < 32) (hz : z < 64)
    (r : Realized G A τ (gateShape 13 y z)) : ∃ t ∈ book, Realized G A τ t := by
  by_cases e0 : y < 4
  · exact sliceResult G r hz checked13x0 (by omega) (by change y < 0+4; omega)
  by_cases e4 : y < 8
  · exact sliceResult G r hz checked13x4 (by omega) (by change y < 4+4; omega)
  by_cases e8 : y < 12
  · exact sliceResult G r hz checked13x8 (by omega) (by change y < 8+4; omega)
  by_cases e12 : y < 16
  · exact sliceResult G r hz checked13x12 (by omega) (by change y < 12+4; omega)
  by_cases e16 : y < 20
  · exact sliceResult G r hz checked13x16 (by omega) (by change y < 16+4; omega)
  by_cases e20 : y < 24
  · exact sliceResult G r hz checked13x20 (by omega) (by change y < 20+4; omega)
  by_cases e24 : y < 28
  · exact sliceResult G r hz checked13x24 (by omega) (by change y < 24+4; omega)
  exact sliceResult G r hz checked13x28 (by omega) (by change y < 28+4; omega)
set_option maxHeartbeats 2000000 in

theorem checked14x0 : slice book 14 0 [722341375298642608406727773549235129436314603307207848645186497992789186472815132155043747352407869352881554803652887364667221322337492407564370251578025211375668357103098565102952943511419568283007295769049853537071006607425488516124663864104916737415346944379451167928083447970189349006163524239815862831423278549800243001235459788262855326348544693298296241380369458703691758684221969170348738132123934182689809534639139762960391104659300930371404081430522603434699770356849984463498023266472108748883108103780346926658524353105417337070925826109129892179513720007092086390024166922182066109321676406653024,
   722341378219073927785091949933608942761438057213414688444865174562472799180732941840698446381873668363658717865309896105148629065178786301475017509685896451081042073221018873194729781243384799712596792059183101920235473605435959503763864576867938660470771008466126561674989709508790797238619921548654720582612641391173759368696446906714432805554222059231117076813864973454502489724404373218382535789515930667151063145957637659375224648117713521186114385449163881026064176212779015105129917897481113678184585678524862124362440130541104299492814768336990495373415777883447764595040220347365232015518409542336608,
   722341380710287686726923898834976406797626150467539539191801634118409717036013455548085243512231398304617055800156369877814688980305473959071513192111612385013320286521510248279547717368610705676810208245863362272543964402766875561043073994839818564605707700358898741428633924504496070515582042208092343361145951862360550849250745201073756286037477937509781020349844202970385429192119056376548921807771178659328177838163972130594270558764733612062194151932298493061056640312521221030743041005596853629361931497778558422688952589003438791691632451192632468649113547056292018943506381900336962126905120913358944,
   727801003172639252799887508775723062226768559514836764625355251860427958636523145948531618680425800762576683376748301470303719524109339468816957912232943611769180268240020003497736955639233455299578668272864993454890674114272669397846298490299802182903746804322011687927383817765001223617621666090532116764805541877189718489052200513049676003840680029007807224412893464473308834569276499370546557158701320721118725536439250887243401172038000248167923244370291930734082460693078705759573183650941087211887272533717021089134272907676365064608553084327871114332783636397069262542391030617722698063195305924362336] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked14x4 : slice book 14 4 [722341380682257152167803426836086196231818126914750511335296019946182482173918546783343040877541473907327393120990278676710655479972846019665843303135070657988975051535853211396794231974724315842462248841645487186830928687413860930833072517956763067928774786116208174521541400184473763120259706083944585611558524613088629539581517435905425300166638529317037816574023032394708155405092072435047075599027133365826651812635840917294774906040328651587266136028113185766132163161569217215567929227084067640987810042840399994739296761300503102706869969482908920179215975922336952928337811023143540846140687403450464,
   722341379592570121181995077879229260486031211300077053413640269001388496855867235049962642505328200813693329976672328435053240683494653772988377790991292744369094288731228478886000788739903714472117076200393279830217253173094727936122545372809502256912127277698238733262347093355787120744664173215176043191751744005639107390388283560170203867528163371313950423287644677543311628138848333484971533934628351891160436595216796096794050185511645578825919610339590174720337492750522673859641015591791155990280787413821416089967156010283816222487202502174826501375690148484811818774817061461145178125698926905393248,
   722341380738318221286044370833866617363434174020328567048307248290636951898108364312827446146921322701906718479322461078918722480638101898477183081088154112037665521507167285162301202762497095511158167650081237358257000118119890191253075471722874061282640614601589308335726448824518377910904378332240101110863341386089034485164636317453936762787474750779245813185868078068579901419438352375588757275191383289120518063477686664739645256109142742520048916369673119437726510156604052629928790372394017525428136915180487569299676688145343381298484903485040679788830887913458910104989775391687956971755239855095904,
   722341378730631183489040565443435405595128344235339420830495384725584734036756685858766030386470727644287712724767336045309923930541863679721219325114083543972499883668669757715159771636237616513999329098684733733079364228272350226808831745622768601733613934844140413615698292383480697530370890172850395571727181422404035908568763601005543353166763349194005138681306330783533824695542515402167224592352191537605184299752181806567189935626548468517868975037603282194749890979626198568935851056959070760942544617159693198201864692518192582662689387739097982036643980413297643885059020660196254204512450635628640] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked14x8 : slice book 14 8 [722341380682257152167803426836086196231818126914750511335296019946182482173918546783343040877541473907327393120990278676710655479972846019665843303135070657988975051535853211396794231974724315842462248841645487186830928687413860930833072517956763067928774786116208174521541400184473763120259706083944585611558524613088629539581517435905425300166638529317037816574023032394708155405092072435047075599027133365826651812635840917294774906040328651587266136028113185766132163161569217215567929227084067640987810042840399994739296761300503102706869969482908920179215975922336952928337811023143540846140687403450464,
   722341378219073927785091949933608942761438057213414688444865174562472799180732941840698446381873668363658717865309896105148629065178786301475017509685896451081042073221018873194729781243384799712596792059183101920235473533537963903022195718928378479039668107711894957556592914364362680650495445325081781914132351531176547932272045216650781095815211599150107768022152752849108878381705253500938508957838187795462278435291975365083065170576508304807585471863794264073831965826379932537433167706333439668311226242963298032693017505786445199655654756235947386471117716054298994688101158323618032664429838974582880,
   722341380710287686726923898834976406797626150467539539191801634118409717036013455548085243512231398304617055800156369877814688980305473959071513192111612385013320286521510248279547717368610705676810208245863362272543964402766875561043073994839818564605707700358898741428633924504496070515582042208092343361275244443937465833395597082520907035578771729549070227630670661672496741907759298549088325614550778076333757568643091898096016249209562237207849780344221780224828465764721261940504348416292648591313895220822225975005873648737730235820983793907580269933195115067564588308068857602473111801449624069210208,
   722341378730631183489040565443435405588059601020282488399008196087747521246983916978080219145513524715718377734719527776201231289298438512414003409582935515269229376191470876164746529242020669592480768134320723388572251697198442509170321677650615526136121102888342485005854834900770341632128391102810024268773538873354122694668849139024747189563250833204535456205749895874559484510722725581962488218064272513756928183417507100498414096549080250202597599376623751362207856413560224518785373360656629848828196093827815368237061863780094237570483943504344139284023031336477841971182831854701241043479608049008736] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked14x12 : slice book 14 12 [722341380682257152167803426836086196231818126914750511335296019946182482173918546783343040877541473907327393120990278676710655479972846019665843303135070657988975051535853211396794231974724315842462248841645487186830928687413860930833072517956763067928774786116208174521541400184473763120259706083944585611687147501785897181626557847587877308370068708318894642075473245276413582396080244722587893953910172863546997073808497131452387242309981731895650644318770441011930421372838471251079906460191279657199653526463964380712070609330117090343482684330119860077559342221670266511147939813258266631144008283324512,
   722341378730631183489040565443435405595128344235339420830495384725584734036781609746598767686238327657866104750248714387972383858991462776529657358259048104215666386608680163914122777886921067837476000444662763559706702335309241426221411111252232525080921376890619606451018112429034402990530930596088114471714000593442003735077820749857943841259688986564152079523150556318848728748529032590652019631555726095419765630361953742776474932636555985243450229606505942018413650362269347829652468113326448898168456103845729132991007244158835411435205338918502407000342095537994363101958682805709337635822441255141472,
   722341378702600648936446460847907251269502322606408211689621894862861657344244658858590683835211967612647956886652342391675791142692811667874905376657710702752298880663898003980199119451459992047795996678333633155975941783627841425125902754602036362495623585985862623735655628824938887144110665352312895952431615494294686410116771396204382589292584996923147443164162169664390707734516365204239521938836980013063218359074500675637554603692102046140001630965477578814926189862860328657092926682109214777996247159579562111820081185704437825397434959000875424304790744477389107310414992046829072797531040825475168,
   722341378730631183489040565443435405595128344235339420830495384725584734036781609746598767686238327657866104750248714387972383858991462776529657358259048104215666386608680163914122777883072253358858357990578185413793737507838223869514203177261093691912325096831587370798480110281876234215858726567605993604371977033561077555612487518490557766483797482496545376139829018740504385331299223948001580182935806172519668774980192633167941365694073421954465637574131389603948434839086768586668151997897276553621884110901394122138519375077462249464601530935703665302243038364244545662668020467940502215206442312400992] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked14x16 : slice book 14 16 [722341378106951789548610061938048100498205963002258577018842717872805279218948804022653173815404669906339634472605649575277577636912678248835182198451423840969054251798827173289787922147033729436946756476304904770403200933302037426543312808601342981538269715507976535916611021842234514975480111598086067044564678398249025479120236443145755250337883496789872183317110405653108169020667072745894220081188397416535250702710447479588583454456655440925001170111902336933924748171019058675664062683388568638062449167498500723536607850645868556172165212797225530275257031821503146078251735919248468869350852344676448,
   722341406953875667703465807795936049035388201766266869845182902862554122400809700949041838229695222915546510479792247123929334148168185322449833530339883339395764563180310867329923520105611680430746508393839680600586873909564172332394687217450490823145351521782659729484830577633448890128343595978379559247858676827660221380270865478628728544574106240209833407689872322801402852382998103912256940700049536561801159602761394088911823628068018511914279574421619470279464439072575675447899856497277736949331694745398795682725990655594271930686824619491356399061703037315734366066064393929669297959927538323030112,
   727801003116578183694699299584666834727610048979532731473880140134754159525133675207347075793691737550180491082866312971205167768090872925570501305253220248477717005433691004043870865519835891139363769199992024054835733254332283886043860672001881779739794920149907302909203062081033197361608007072922859254492340724059907133039987843256827322269698002208013291918995610059829056971930133603814294735837502114593538578847998784210764944333740135662517138591127205593380984720997885295475032508649449499061028261242514454006456157533601080382704071028586491168936281766208197645284388960704233454063032234672224,
   722341378730631183489040565443435405593729208287452793692598228044424248948926856262040808353055491962671137061989790557217876270518161372115537894608461018327253460549934722074856997212112379755546265024933013050935569397982295991612701657115436732684773837237450505083453373780901871949256614123116689021382463854791836793594284478837614803464046196354832670962664873241110778590345446321140384399623558235861897987546141951551713869611415302038646496137482306245087266665364222129852471921023849866148488701617160463333773091138144702355381920099341463049088270307726154415989567561875446779618200981078112] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked14x20 : slice book 14 20 [722341379480447982945513189883668418222799117088920941987617812311939787461599333495021102915210965373533105751744118429375219153211439163577976202328670837642484692914159915756055085310227903682062538620271296835313856065232964663702837906355755502989530500324825292604997579240801028109765820710417844859555931343091750312558141485049686669001923166183381957419307576793380058217062363202790195457124169903879825145569147455374435450181408948612605368065381518991221248047081055749679891351022264716333559083689819848192116810388762976237144601634334335510644206104268040348877168515641585756714463794298976,
   722341414241814653074788527507390796145474325491414112536642587640474150881114113896157980925576415507566901274776581935668089673925849457010510710366779924530677213418790962598937519044535284272367502690874031137414628737486429805865246092742124716735007632017260262756486667087677893774468540462993235238589598653388608711788444038075242951538320834258527634396418123920186446422420455176926106506510775641472346923022540108342175358150222944336208139398226403091711215836231948685688536098559095704866371057944114810822933189125619795204088809223928064678289705147698345245945500531530092529151475437273184,
   722341378478356372515693624083682016664486309438523996593505784924605931768406057933114615850305662554078507151929536153967342459581166244353936139510993668430001002577446252994002678176816726155228256242685207939235768707649841585382273986186884414252901452200131416650349844209677219564437075259598063128466473099435106535016467081740898615048183668956170566933177098208217765004578626286642066586616296090465881377941280581662993014916816611211265369583650501886241539373385884851602199733183310314048188744698478188378581089619792432247862495754595410467518875674392070893352926061818566714750324059406432,
   722341378730631183489040565443435405595128344235339420830495384725799637272726738393937049390155062702312392780484463978641397032412885810096193664048875915421771152005351071967231327009321338795730168416527088363634301443415926039683102289900361594734167826900600333568355324687330920020912527985885498838390319362478015964014724005991576234170837204603046719973510743306325175251818122884411500646573989647461446927675216568345381722216688372095536903288352936029252515872017780336403592433426884701502854911584619464946169986487779225931334279565714445902794718268749488717926117590127376745416674508800096] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked14x24 : slice book 14 24 [722341378106951789548610061938048100498205963002258577018842717872805279218948804022653173815404669906339634472605649575277577636912678248835182198451423840969054251798827173289787922147033729436946756476304904770403200869397333751303902445580367371522784508410266337699043517182884683497326625203653837249481601017158198633276388390911122559029997463271554396859341474926279021186055665084154630174944161692118159732492976261466914501341364329075124598743090136842223393022296000181164271470700085077578219141233214080143518978709072905734408331067482714067062175401786914679978042774341601052806284224495712,
   722341414045600911160945223515159322184818160621890917541103288434914765498952072009120238622225768014704813830296234459967430871309296961080030940135286554930891103604678036957079449842333494938170014382876952469115419953657753643117961815330426881138363044434021017629942080063910189830149791957638251654223766142695921360555278461474759871350822749034139712908088766898298293986072611772893289333848103124810018932813709692462788308918451409153502035448229574308727215271068370081410076243346711342734782740667897383327958446669692285881674630741014522006979095260153855451199277501283172103339067352023136,
   722341378590478510726070042465794633965224360990825501158419152019566689964948350341694393721286299620227253023110654751626093598416243346045185070338704398275868993874825247921666780115409750580400020541593736669169051749936122934656035055681555076499404720067124922675868346024019952054483267361331831505501136882197559799761049825164992102465729001029020484863391459976156442722409723153159128225487721904360192005589245970845742543487389422850285523313299529707032766711025977735702045578636862274895082255654513433607667329009713450539760722879794854769865167861065039388108872363138229990159341116719200,
   722341378730631183489040565443435405593713163891824302134895746011701013313270700971799352719643480360124606751771144570524243115410492338404478801254785008323763514195668073416277330451358962728830250137509823055180015936696250877561636625132098257574727004992809266389403275292668660924970830584550093769096360426258146462033634872587532901685670117644608397564675811006337565636390662757255690353542112383165146297716371077841835834399348432253293559323185484526563254380598396599896622703284228316878003782616003068576739598688344901102403842830018962240367967234498615561023737881637145848828192935116896] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked14x28 : slice book 14 28 [722341378702600648936446460847907251269502301942640890413625477885006767538884704591871752051647623262977537591625817269534771493803875788617090189893402854853730670547034302997637754053807435094283767912944895229885695001004841854605962151567431731290925505653041862082475314359722431484335085520897387235202070520358668295326610539756777073534259842659044213738565849916062637829837914832432378050237279655822796660896518128619832180040521529990953015009135103160273911370441151046733038587027099940409868220227259669650865004409612683477300691725188329776471645870521382187876109216814935034250191486058592,
   722341378730631183489040565443435405595128344235339420830495384725799637272735056076432791145155237764004270004314464545661966794510379313114032167577745434678018686679769256064161221530253632153321711840108309627337599184463964912068642699152543244559331532293435535275719471396993721029485327249071466617799181848876559322364351638443592332577199219866760056030850008602440944144739839159898312633437065483273997582565952488727974753445282545319041865972901123386310626828645258690498989268525633198477154488804069192775032512384449687549072394640507745388827848652875431292287275296104166465144931919855712,
   722341378702600648936446460847907251269501342671882683369131808230392980764381931806439946169147302924324689494085462748475846851893014070278244983793829006303002061829060926885089083926517169252192680551861222242902002644306051466417695853348538515333284699269731595965916429806907083645001728116860998011813264580487150504415991344547709270971041932839459079934292269996938014467940092684091607282149539724752122826100379790926392400644146941579063676304878843164429413714369020293445627371183144575177105911335522875713768522068876093016762644699093281212699894232733261589602159821808470421393801759162464,
   722341375298642608406727773549235129436314603307207848645186497992789186472815132155043747352407869352881554803652887364667221322337492407564370251578025211375668357103098565102952943511419568283007295769049853537071006607425488516124663864104916737415346944379451167928083447970189349006163524239815862831505274071752064449581126617586668822094347517352876705529919208980215055345076658087414975713391564162584126623463277162277043680417302852452629099984743079492636284854772509752067126481680389674715504080899214428107784415346873787861221550736504341424829394434302531143525066455939934735556698215284832] = true := by decide +kernel
lemma pass14 {A : Finset V} {τ y z : ℕ} (hy : y < 32) (hz : z < 64)
    (r : Realized G A τ (gateShape 14 y z)) : ∃ t ∈ book, Realized G A τ t := by
  by_cases e0 : y < 4
  · exact sliceResult G r hz checked14x0 (by omega) (by change y < 0+4; omega)
  by_cases e4 : y < 8
  · exact sliceResult G r hz checked14x4 (by omega) (by change y < 4+4; omega)
  by_cases e8 : y < 12
  · exact sliceResult G r hz checked14x8 (by omega) (by change y < 8+4; omega)
  by_cases e12 : y < 16
  · exact sliceResult G r hz checked14x12 (by omega) (by change y < 12+4; omega)
  by_cases e16 : y < 20
  · exact sliceResult G r hz checked14x16 (by omega) (by change y < 16+4; omega)
  by_cases e20 : y < 24
  · exact sliceResult G r hz checked14x20 (by omega) (by change y < 20+4; omega)
  by_cases e24 : y < 28
  · exact sliceResult G r hz checked14x24 (by omega) (by change y < 24+4; omega)
  exact sliceResult G r hz checked14x28 (by omega) (by change y < 28+4; omega)
set_option maxHeartbeats 2000000 in

theorem checked15x0 : slice book 15 0 [722341375298642608406727773549235129436314603307207848645186497992789186472815132155043747352407869352881554803652887364667221322337492407564370251578025211375668357103098565102952943511419568283007295769049853537071006607425488516124663864104916737415346944379451167928083447970189349006163524239815862831423278549800243001235459788262855326348544693298296241380369458703691758684221969170348738132123934182689809534639139762960391104659300930371404081430522603434699770356849984463498023266472108748883108103780346926658524353105417337070925826109129892179513720007092086390024166922182066109321676406653024,
   722341378219073927785091949933608942761438057213414688444865174562472799180732941840698446381873668363658717865309896105148629065178786301475017509685896451081042073221018873194729781243384799712596792059183101920235473605435959503763864576867938660470771008466126561674989709508790797235903662060987183826615637340891658362378010116743073657988079109018638688598961598340379603594430755763593794003831176088486866604655065593571112629564864408088357814232731464948661750688319423855734537141609847690021048360531435176812667466761871056668375609666648426567305576557531825614054578198711629284513634177777760,
   722341378022860185871248645941377468800781892343891493449325875356913413798570899953660704078523020870796630420829548629447970262562233805544537469499411266325606042433846072381691065886739240461236751467581647933095219381484706870569767320304858146693434398552631771853079208607675736401429775708516545823330994193779910580150297034962644136286621303693967513687831291252956360451273645327016532833166930599563748396906192880367289847264867082143456785889325470752687349363957122666516747807298639948635473835266232825459074493457213490769303420124698556020867319310840286527916541203460501327353703261274208,
   722341377833654077597185461527573893820427883077380688042133102602590319920412587405387635816839115872710693583046273767458478823803626067362844448721989395546530160599450926265353127096331521234795899269040147889937091287279937532415231037161589333433341012711236918856992637628785205815901492981215405835878473016654265722958802221732004779198776835007554892864135899231230190144324914474943617641768221760205977301433711309821143207119989651949443864681531895086976564508249510763276813862434633185754486018763939011039513736648047817809537010616936734595293410042773811860815287075298505211246100869021792] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked15x4 : slice book 15 4 [722341376649363992474345517995757151076188738257229128480550780917997716123436606744396507955068488420762018309467116299543358644246366334031177188194014973037553826923636466690420058390220325701716467326371470023113439813825938438211086524363294550252078128893047375745706503301836349788848682422376617585241623649395675903952461293937630277982350641360414654469952956223894995327394258974680698854010015596756035514489731898817144661170938606062681807856769176479886204533869321556997065408842701312603877115143587503988633783387361597369545668832084872300937915477706117843027663838645299206044583360200800,
   722341379592570121181995077879229260486031211300077053413640269001388496855867235049962642505328200813693329976672328435053240683494653772988377790991292744369094288731228478886000788739903714472117076200393279830217253173094727936122545372809502256912127277698238733262347093355787120742553242732150731795817744837511971474733193684166310772176874336100500760587375823773552682522205959942790629999988750123659608470168122979139575410433905377266922586488162485800913727741247449004599544846181835389234690818709760821984350042625831203103153729200190326837262205477185412304231412290881451713915337110978656,
   722341379396356379268151773886997786525375046430553858418100969795829111473705193162924900201977553320831242532191980959352581880878101277057897750804807559613658257944055678072962073383258155220757035608791825843076998949143475302928448116246421743134790667777892642761237720676404300089181576074547087761543948532886592620593239549156250607193780811290997385533259768255538604081849790785761971371137906158168890070206294216580981998153381359321771699222772074707783384793687533042877950282188179284135772332763023633027658042946787852265818858000816793294955696508090853978944094220152695416206128666640480,
   722341378730631183489040565443435405595128344235339420830495384725584734036773292064103268007659238197707349006600943409223658780393646323623601551327840800042251228316851004117533612151568799485633095893207148970955638231654272167453152986518622718341485114068119785540045134908125027034952482532203144885467007096176892254168517742616521293310586573855732627347897439724928258048954544661970338787669631252944745715051036520601026459842852075368255461549633637103603746243862076913687414471764748816095685394000257697487468503336046921219776115797108761531259528940842509765463200106130534264676432409002080] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked15x8 : slice book 15 8 [722341376649363992474345517995757151076188738257229128480550780917997716123436606744396507955068488420762018309467116299543358644246366334031177188194014973037553826923636466690420058390220325701716467326371470023113439723276928344630814511613703702184533943205386691879373896117347295656496183254936641642830903661722120847250390139955409859569592588922919701549635579620992565611152869499190367545860769143151998123146198992312803097613747798258062033201644019689703880792336469526227106809553016332184415528783465150432284333515722913683848496377636221266267711401338925691930538129690082557840497750048864,
   722341378219073927785091949933608942761438057213414688444865174562472799180732941840698446381873668363658717865309896105148629065178786301475017509685896451081042073221018873194729781243384799712596792059183101920235473533537963903022195718928378479039668107711894957556592914364362680647779185837414245158135347480894446925953608426679421948249068648937629379807249377734985992251731636046149767172153433216798081893989403299278953152023658989121941166849411451484756323799082843642028670967835418499883951984878878414026266081787871017081727044786515410492170099974823528187586628845568646994676731403567200,
   722341378022860185871248645941377468800781892343891493449325875356913413798570899953660704078523020870796630420829548629447970262562233805544537469499411266325606042433846072381691065886739240461236751467581647933095219307255334458223273068014044131932776337148581424346940537071766453322897094118110900400104381535584550344324773530787155491912646712726475393017146270233001698141005026311397050385020197968683607606145724683669542820524635368322083598257459202866497787593081762041277202232927933734178751936542807465323780886113361335662727960429841866662324213001464094165198454933739385327192055572594784,
   722341378730631183489040565443435405593713163891906676472438504276985201453080817672758529345241982991132923164337019576668757767542156305394154235149960052920688271985161924126516860753415769414492831982751771246864833032947055943183300285357787046263895296270543471554354460845561447964378406175116072799187105557172187733250422885256453659619889261378620753450873119435484761836442882843910742500441678210796158650613270316532244726015781493217664865788679990823321568724460355782392935036564423787595799219034190571577173278095112001813870988875010817221275706732230061664272309475838752262822705890328672] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked15x12 : slice book 15 12 [722341376649363992474345517995757151076188738257229128480550780917997716123436606744396507955068488420762018309467116299543358644246366334031177188194014973037553826923636466690420058390220325701716467326371470023113439723276928344630814511613703702184533942940265824525374697025558901277458563264142024878790751403813274072319085090979283091163627134187542850646458332302012976244139144871833027090580354651536382389447985610686214191724892797837683284174234545042928758415154378660705841547465013067816229784272887054551880064364649031741036841716035935699759381265112410501684129290989925092653477566349408,
   722341378730631183489040565443435405595128344235339420830495384725584734036781609746598767686238327657866104750248714387972383858991462776529657358259048247881482424396306784700804304030405185067290477807623650509942898525469976136160264304400102698464308788706909295751212158459229273014826695792226015098348409382305846588369830045513357981028372720020078365076883021004847498191016575607197251591108769491634493593777081107039401036259730269744300927001379809113012795362895645134793135342406508889801530501645462396837244088272502161568047964167318979832774928099213666257569835582880090317252341559984224,
   722341378730631183489040565443435405595128344235339420830495384725584734036781609746598767686238327657866104750248714387972383858991462776529657358259048247881482424396306784700804304030405185067290483214131368541455386886116505166821722469894181202250337201882744598720852237938153695360488971429454963810548455485527641795908576597056514057311091233253706637942972351563467401715585826125157258378329177742555460089291190929345001300183142232960952338136418603095795155689547063223781060340315319456878015917681329816596743633831145747878509268087306111145437996776791093913678898579414916470191950946893920,
   722341378730631183489040565443435405595128344235339420830495384725584734036781609746598767686238327657866104750248714387972383858991462776529657358259048247881482424396306784700804304030405185065910538022447869560627802796737493751816635789718215437675080709985390093439114081324315306989325999562716780265005027558544932343714753500879883958152995653383729620438750694140478082207305073521693285286289514644120167912179537084736150007989255726595593189897257283779973423585571360647386606510714129524929594274909659942960389383018894524357526134659694517519078460296988508322905622613071368502632739139223648] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked15x16 : slice book 15 16 [722341406953875667703465807795936049035388201766266869845182902862554122400809700949041838229695222915546510479792247123929334148168189960241278482504657580212871206820563975095860147566258845126630144209541887454133450286173353535947664895183689861066666456502693733198297175855985402766231716766057996772894994970684357692120177330042462474573322585688338121173437127879536242895487128488435130441431550408743004982080708419607724184561137725555554194551973048257565344950969130687319067448698283633934411211225143249424600660462893912939928358145797410833397000130863969239089915284677580361037755252211808,
   722341407570547428004116191771520681483164719927625482688306414651455047887604689736874742611654400750255928162444767761845690384963069233165643474660779598955056123379204598541699793630321611605536542915685384589087346554530986429716287153748878068835104569176848776967225434671272675416375443930176044861024846023189567539261475440617008549667538093975388871808717205875692245668085678677712049873470992724836349989662417081624579111269056102388671695501753555489617412289016999102886231630065802101976530842102826378132321157201961256318639691084989122863520180284190687043491588165474636830807175999783008,
   722341407542516893444995719772630470917356696374836454831800800479232278547295826610155065139747165394132772813233289551031310556017847448032717793199137689012229536262902752021434355172864213129222609133533125091180583798422352182406468898865878823320241042353653478515397387718445516219090846149932222753378525619618873068497572947271932741971880068193873197182435401555384491799834761033122992242054480831857250350827515422955494287038603621243699841978169285530299316719469026847646199534913765847897448259790935270947494794856182150491522297862952898964442507869394934849793712729493761284241376766066784,
   722341378730631183489040565443435405593713163891906676472438504277200104689025946320097053125579803637112332674754998755609615624463261026863918189702224032695099981829421221828241106546948773770232142617980585964731954797976116485847226132831515828060190582398324467889316681010979540246563187097657532859217168768041579615325723178343257231824044340075967702100855780390583411393035313712558089132275147424352737873050767710869579129593838683599401851294526871827096912299962695025915425684392697691151974647961384832523894808708400449842740402093924533153206165572467156304038056503077976028082412904775776] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked15x20 : slice book 15 20 [722341417941845214878690831360898590832133434459565789595383658373879703801884046623155407217331482515823407370691705763166227094695129732348145615468286277800893356410887811039912022889559047841689489457378293439627623168326005943416132071962924148390491878865894957894676121355865007948730842714914896640523923629412568615723858615070723495092405494437028173734498276524941224195708725109725875393614275341808523162390584176728437837082369375777685556299924527721772928986836740995262546761630967872358735173177695204910934597444266096941288650814832119306165979590040726592455363042450178135027119506325600,
   722341378730631183489040565443435405595128344235339420830495384725799637272726738393937291466576035578227644689101452256082906774860739436070599096181431422809056915661187945691816607064754393509107168329950439102759915819067316750729982110162413995629397192662212187275502376771317019245646952955038283709524665200581657981472513067359781801048078594948636919774790354228174607887124319681406227565728232728927844972965669490044788845431040934995007976262413913827898282754386459731415162209049709607231469008734305771424372677623691222365853373363900351084788403248400556478179340517710068107983995088666720,
   722341378730631183489040565443435405595128344235339420830495384725799637272726738393937049390155062702312392780484463978641397032412890447887638616213650156238877795645603678888869347181842281223519452135167840483103325617174937222492166923972661736152435875153383453417429969053827762047180029343079503931080294853624034389522646095285100091283169334062078490013632994281905633885010616209988108756616138816791407254747300430463384299832213209100565506386700717479732629736455282432617822569994620057450540884760980885428560186097967653456917874729810570539881768544643173856917366665182076220017962710466656,
   722341378730631183489040565443435405595128344235339420830495384725799637272726738393937291466576148303845514260666693566913241715912567497999421312811312227655894134240566082402528549823938188999453960705265500320031919624016320530757736118012368864542604158800602930476094172867343115518463160792362541148306063698942522659915960319504016702552415657104709654875935142427957026474009141532415589235497388838236416204596520058900454725985565410526014022517620179001018117102828726100812216100636992263147003860109586765420664839013420517674050581153410985516863706618535369469371983687098028481282678504554592] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked15x24 : slice book 15 24 [722341416568349021481787703415278273107540280372903424626608563934964006126749753413891211093876950065788795259329273433261615476379262260834787223847832690602390587712097331546905538474146522502307071301398742691440851558056924392482573674865519862475013701070494804807628753168380057300918451971307784157164844114589884628410066010522984283417032818135361498192095208951403341425580697646304085178077901545806320871030283159444484847920928645079748220340474064922737940239287032193383340274479071868645768244740357492301758127945197232503834457100522343183900621683668861858956150060054542876701961423421536,
   722341378730631183489040565443435405593713163891906676472400145737138821640093864631615101230663512477490270074706360984506185757183651367862005464537744834722035692903413985226779166611306985592167368409117673261516568312150504571180901647730531651084882088620846379524477679909212343931825350606251271554210797429715693472220600120608215001347203412132987378582975049740403686874767493071365187480946667264584569006834235165931462163812310015179765299058193780639322877156955521448548546281791334560534544936300804934044495841240130299949140258217524731067268765401963346587204824620637671790853268875247712,
   722341378730631183489040565443435405593713163891824302134895746011701013313270700971799352719643480360124606751771144570524243115410496976195923753419559249140870157835920680337915350623879905578815421802355305695450154437668573574412169229003252287394531084998371077529480071554388485569332413094837348832922579838906856451882775761869556630183958021451326528595970619924007105853174382750642368001088945062748407678707672749463333893399298966576810213858985395622333697516373160896028698319924841483996110768068462570363909258241699267696065003564863782329247666240650775965970139666006336450516032235241568,
   722341378730631183489040565443435405593713163891906676472438504277200104689034264002592552804158893097271088418402769734358340703061077479769973996633431480534331177908877002411511798425785159350509232383840560681221224638060454152147749878051156594842311865206261656957544114767538716926890379772949311132012982231481558292758012523216258543743198034950985119332341442564799429335192731726421356411126446064550908487648032855046265268112890020517750688692514177343886348800774146117284248111859719059354546454594272818809191550932099743722608689570147335457352792952774643274506855642433127457005768819081312] = true := by decide +kernel
set_option maxHeartbeats 2000000 in

theorem checked15x28 : slice book 15 28 [722341378730631183489040565443435405595128344235339420830495384725799637272735056076432791145155237764004270004314464545661966794510383950905477119742519675495125330320021862985799241702774574582490940640228883269988817966814512124892222375669452941314619850077680605446038227374971913538982203677641927914137948410812982696935748780656862809802888357473753513917910833048974295108486296367714104444482457013773011589480842648938738918557040507517100552372544317729150556815564678950210735307456542993576346579584792929139814889405307232528981769624565003027467272936981221397251183220057157732291120038150240,
   722341378730631183489040565443435405595128344235339420830495384725799637272735056076432791145155237764004270004314464545661966794510383950905477119742519675495125330320021862985799241702774574581110995749205580422062667843013286050581682948661836726448635008146161802366198141853693610092012410538726597838258411947101451427570075301044841256768756979704041147859910711560239932430662646282153054842881133783105931659438203350530160021528994154692364817677712705113401496857878543673525573468009542798330796404243320399887152675152224363648421401594985326690744003164969045215863760584867675112517701610766432,
   722341378730631183489040565443435405595128344235339420830495384725799637272735056076432791145155237764004270004314464545661966794510383950905477119742519675495125330320021862985799241702774574581110995749205580422062667843013286050581682948661836726448635008146161802366198141853693610092012410538726597838258411947101451427570075301044841256768756979704041147859910711560239932430662646282153054842881133783105931659438203350530160021528994154692364817677712705113401496857878543673525573468009542798330796404243320399887152675152224363648421401594985326690744003164969045215863760584867675112517701610766432,
   722341375298642608406727773549235129436314603307207848645186497992789186472815132155043747352407869352881554803652887364667221322337492407564370251578025211375668357103098565102952943511419568283007295769049853537071006607425488516124663864104916737415346944379451167928083447970189349006163524239815862831505274071752064449581126617586668822094347517352876705529919208980215055345076658087414975713391564162584126623463277162277043680417302856138139280474529556291029430351128845578792259878430719543585863322835364101372975130888676117560945534663003496531611518577696869698677440430211563843354340599267424] = true := by decide +kernel
lemma pass15 {A : Finset V} {τ y z : ℕ} (hy : y < 32) (hz : z < 64)
    (r : Realized G A τ (gateShape 15 y z)) : ∃ t ∈ book, Realized G A τ t := by
  by_cases e0 : y < 4
  · exact sliceResult G r hz checked15x0 (by omega) (by change y < 0+4; omega)
  by_cases e4 : y < 8
  · exact sliceResult G r hz checked15x4 (by omega) (by change y < 4+4; omega)
  by_cases e8 : y < 12
  · exact sliceResult G r hz checked15x8 (by omega) (by change y < 8+4; omega)
  by_cases e12 : y < 16
  · exact sliceResult G r hz checked15x12 (by omega) (by change y < 12+4; omega)
  by_cases e16 : y < 20
  · exact sliceResult G r hz checked15x16 (by omega) (by change y < 16+4; omega)
  by_cases e20 : y < 24
  · exact sliceResult G r hz checked15x20 (by omega) (by change y < 20+4; omega)
  by_cases e24 : y < 28
  · exact sliceResult G r hz checked15x24 (by omega) (by change y < 24+4; omega)
  exact sliceResult G r hz checked15x28 (by omega) (by change y < 28+4; omega)

lemma enter {A U : Finset V} {τ : ℕ} {i j a b x y z : V}
    (g : Gate G A U τ i j a b x y z) : ∃ t ∈ book, Realized G A τ t := by
  obtain ⟨X,Y,Z,h,hy,hz,_,_,r⟩ := gateStart G g
  rcases h with e|e|e|e|e|e <;> subst X
  · exact pass3 G hy hz r
  · exact pass7 G hy hz r
  · exact pass11 G hy hz r
  · exact pass13 G hy hz r
  · exact pass14 G hy hz r
  exact pass15 G hy hz r
end Orbit.Seven
namespace Orbit.Seven

lemma initial {A : Finset V} {τ : ℕ} (p : Platform G A τ) (ord : OrderedLayers G A) :
    (∃ t ∈ book, Realized G A τ t) ∨ (τ = 0 ∧ ∃ t ∈ bareBook, Realized G A 0 t) := by
  by_cases cr : ∃ U i j a b, Crystal G A U i j a b
  · obtain ⟨U,i,j,a,b,x,y,z,g⟩ := gates G p cr
    exact Or.inl (enter G g)
  have m := bare_of G p cr
  obtain ⟨e,_⟩ := bare_range G m ord
  subst τ
  obtain ⟨U,T,x,y,z,w,h⟩ := bareSeven G p m ord
  exact Or.inr ⟨rfl,bareEnter G p h⟩
end Orbit.Seven
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot
open Orbit
namespace Echo
open Orbit.Seven

def Earlier (A : Finset V) (τ r : ℕ) : Prop :=
  ∀ k < r, ∀ c, book[k]? = some c → ¬Realized G A τ c
variable {A H K R : Finset V} {n τ : ℕ} {s : State} {f : ℕ → V} {c : Shape} {q : ℕ → ℕ}
end Echo
end LaneCover.Pivot
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
open Finset Orbit
open scoped Classical

def atLane (b : Bank) (j : ℕ) : State where
  a x y := digit j (b.a x y)
  hi x := value j (b.hi x)
  b x := value j (b.b x)
  cap p := value j (b.cap p)
  loss := value j b.loss
  sur := value j b.sur
  prev := b.prev.testBit j
  rank := value j b.rank
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

  {A H S : Finset V} {f : ℕ → V} {τ j : ℕ} {s : State}
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
open Finset Orbit
open scoped Classical

def openingBatch : Batch := archive 7 98 [pack [0x3ffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffff],
pack [0x3c00000000000000000000000],
pack [0x3f87c1dbe6ffdbfd1d7fffffb],
pack [0x3ffffffffffffffffffffffff],
pack [0xcfbfebefff7e773e79ee0ee5],
pack [0x33fbfffffffffffbfffffffff],
pack [0x3fb7ddc1f7e79e7a808008c00],
pack [0x3fffddffffffffffffefffd7b],
pack [0x3c00225a0018598d18711e39e],
pack [0x402e3e143b65f7e7fef2ff5],
pack [0x3f8be257b4c3c8effffff3ff],
pack [0x3fa601d5beadd9dc104b40133],
pack [0x1fffffeffffffffffff7ffecf],
pack [0x24011e2940032a0222c49c742],
pack [0x259f69a6178f621ed39fffbc],
pack [0x6002041a800411028020804],
pack [0x380860308156a3ee9101020f9],
pack [0x109c1a415807078fbcb73dc],
pack [0x3fa741c5b6a7d8f8104348c23],
pack [0x3f8681d5eeed9b5c020800114],
pack [0x797e2e111264a3fff7ffeef],
pack [0x0],
pack [0x220000000000000000020],
pack [0x3fffddfffffffffffffffffdf],
pack [0x1fffffefffffffffffe7ffc6b],
pack [0x2000001000000000001800394],
pack [0x0],
pack [0x30cb5c21cdafba6e6aec9ef52],
pack [0xc00221800100100000000000],
pack [0x27ce61138dbcd16d483803a94],
pack [0x1bfffffdffffbffeffefffd7b],
pack [0x0],
pack [0x329bd182e9c4de0d8d11ed2ac],
pack [0x402e38043a2160602812d10],
pack [0x8609269c874ddf87d6e02e5],
pack [0x3ffffff9effebb6c78291fd1a],
pack [0x0],
pack [0x3d83e610b0c389ff8693f11a],
pack [0x208086724146110796e02e5],
pack [0xc742da8c37c375000800400],
pack [0x3f3cbde773497e9ffff7ff3ff],
pack [0x0],
pack [0x3d308047620142938616e0206],
pack [0x1040048291c1000e9],
pack [0x537adf77bdf7ff397f7f93ef],
pack [0x3fffd3cffee1c693ffdfe5eef],
pack [0x0],
pack [0x3e49743889be196c20001ed10],
pack [0x2000000a000000000000],
pack [0x3fdfff7a8dbebb6c6c3f1fd10],
pack [0x3ffffffffffffdfffffefffff],
pack [0x0],
pack [0x3ffffffffffffffffffffffff],
pack [0x0],
pack [0x3ffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffff],
pack [0x0],
pack [0x3ffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffff],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x3d1e06587a7ffffbc9c1faff1],
pack [0x3c040718727ffffb81c1fbff1],
pack [0x3c000618727ffffb81c1faff1],
pack [0x3c000618727ffffb81c1faff1],
pack [0x3c000618727ffffb81c1faff1],
pack [0x3fff9e78d8000047e3e0500e],
pack [0x2aaaaaaaaaaaaaaaaaaaaaaa],
pack [0x3cccccccccccccccccccccccc],
pack [0x3f0f0f0f0f0f0f0f0f0f0f0f0],
pack [0x3ff00ff00ff00ff00ff00ff00],
pack [0x3ffff0000ffff0000ffff0000],
pack [0xffffffff00000000],
pack [0x3ffffffff0000000000000000]]
def openingBank := unpack 7 openingBatch
def openingState (j : ℕ) := atLane openingBank j
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

  {A H S : Finset V} {f : ℕ → V} {τ j : ℕ}
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
open Finset Orbit
open scoped Classical

def catalogue := Seven.book ++ Seven.bareBook

def agrees (j : ℕ) (t : Shape) : Bool :=
  let s := openingState j
  (List.range 7).all fun x =>
    ((s.hi x + 5) == t.2[x]?.getD 0) &&
    (List.range 7).all fun y => s.a x y == (if (t.1[x]?.getD 0).testBit y then 1 else 0)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in

theorem catalogue_check :
    (List.range 98).all (fun j => agrees j (catalogue[j]?.getD ([],[]))) = true := by
  decide +kernel

theorem catalogue_length : catalogue.length = 98 := by decide +kernel
theorem book_length : Seven.book.length = 94 := by decide +kernel
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

  {A H S : Finset V} {f : ℕ → V} {τ j : ℕ}

theorem first_realized (p : Platform G A τ) (ord : OrderedLayers G A) :
    ∃ j < 98, ∃ t, catalogue[j]? = some t ∧ Realized G A τ t ∧
      Echo.Earlier G A τ (min j 94) := by
  have ex : ∃ t ∈ catalogue, Realized G A τ t := by
    rcases Seven.initial G p ord with ⟨t,m,r⟩|⟨rfl,t,m,r⟩
    · exact ⟨t,List.mem_append.mpr (Or.inl m),r⟩
    · exact ⟨t,List.mem_append.mpr (Or.inr m),r⟩
  let occurs : ℕ → Prop := fun j => ∃ t, catalogue[j]? = some t ∧ Realized G A τ t
  let J := (range 98).filter occurs
  have non : J.Nonempty := by
    obtain ⟨t,m,r⟩ := ex
    obtain ⟨j,u⟩ := List.mem_iff_getElem?.mp m
    have b : j < catalogue.length := List.getElem?_eq_some_iff.mp u |>.choose
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr (catalogue_length ▸ b),t,u,r⟩⟩
  obtain ⟨j,hj,le⟩ := exists_min_image J id non
  obtain ⟨m,t,eq,r⟩ := mem_filter.mp hj
  refine ⟨j,mem_range.mp m,t,eq,r,?_⟩
  intro i hi u lut hu
  have h : i < Seven.book.length := by rw [book_length]; omega
  have a : catalogue[i]? = some u := by
    rw [catalogue,List.getElem?_append_left h,lut]
  have e := le i (mem_filter.mpr ⟨mem_range.mpr (by omega),u,a,hu⟩)
  exact not_lt_of_ge e (lt_of_lt_of_le hi (min_le_left _ _))
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
open Finset Orbit
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

  {A H K R : Finset V} {f : ℕ → V} {n τ i : ℕ} {b : Bank} {s : State} {a : SpreadInput}
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
open Finset Orbit
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

  {A : Finset V} {τ n i : ℕ} {b : Bank} {D : Batch}
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
open Finset Orbit
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

  {A : Finset V} {τ n : ℕ} {b : Bank} {c : Veto}
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
open Orbit Finset
open scoped Classical
def token (j : ℕ) := (0x516a53dd45a8cf750aa33bd42a1cef4528b9d850a0e76056839f91986b5c182939f05492a7c4562a97000a0c66016831f905a387e1924a9f905aa87e4692ae711593a7c06646df11993b7c8691ee7004a0c760928b1f850a0cf646626d710a9a5de42a4e77860a4f5c1924a77851a1e76416a31f86593a7e1928b9f8a0a4f7c4561397009a0d7e1c2939f9159aa7c416931f8a49aa7e4268b5f90a9a9de4664bf5915a8e7e426a65f861a1d7e816ab1f864a2dde8662ed7115a2ef645687bd8a496b7c1966e1f90a98dde342a3f5909a8d7e426aa5f870a4d7e456a3bd91598fc634666df074969de3526adf01982b5c4660ed7090a8ed60564ab586492b5e18656d70a49ab5e28656df091a1fd60664af586492b9e06649d786191b5e18283d7894aaed61964ed7864a2f5e1d25ad791993bd64568ebd91593ad64666af581492a564269a5f909a397e1964ee7919937d62926ae78a199b5e291a9d79199a7d62526ab586496b9c14687b58a0a8f5e >>> (30*j))*32+31
def grade (j x : ℕ) := 5 + (token j >>> (21+2*x))%4
def wire (j x y : ℕ) := (token j).testBit (x*(x-1)/2+y)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem token_check :
    (List.range 98).all (fun j =>
      let t := catalogue[j]?.getD ([],[])
      (List.range 7).all fun x => (grade j x == Seven.deg t x) &&
        (List.range x).all fun y => wire j x y == Seven.edge t x y) = true := by
  decide +kernel

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A H S : Finset V} {t j : ℕ} {s : Shape} {l : List V}
def Match7 (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (j : ℕ) (H : Finset V) (f : ℕ → V) :=
  H.card=A.card+3 ∧ twice G H=twice G A+30 ∧ Set.InjOn f ↑(range 7) ∧
    ∀ x<7,f x∈H ∧ inside G H (f x)=grade j x ∧
    ∀ y<x, wire j x y=true ↔ G.Adj (f x) (f y)

lemma described (a : Seven.Shown G A H l t s) (b : j<98) (m : catalogue[j]?=some s) :
    Match7 G A j H a.atV := by
  have chk := List.all_eq_true.mp token_check j (List.mem_range.mpr b)
  simp only [m,Option.getD_some,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at chk
  refine ⟨a.g.s.size,a.g.s.edges,?_,?_⟩
  · intro x hx y hy
    exact (a.inject (mem_range.mp hx) (mem_range.mp hy)).mp
  intro x hx
  refine ⟨a.g.sub ?_,(a.degree x hx).trans (chk x hx).1.symm,?_⟩
  · rw [← a.whole]
    exact mem_image_of_mem _ (mem_range.mpr hx)
  intro y hy
  rw [(chk x hx).2 y hy]
  exact a.links hx (hy.trans hx)
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical
theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1.H2 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin first
  by_cases c : ∃ f,IsInternal G f
  · exact Or.inl c
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,c,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {H i j x y} l a b d e i6 j6 x6 y6 =>
      twin H l.size l.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  have z : OrderedLayers G A := by
    refine ⟨p.b,cap 0 (by decide),?_,first,by omega⟩
    have := p.ae
    omega
  obtain ⟨j,hj,s,m,⟨H,l,u,d⟩,_⟩ := first_realized p z
  have a : Seven.Shown G A H l t s := ⟨u,d⟩
  exact Or.inr ⟨j,hj,H,a.atV,described a hj m⟩
