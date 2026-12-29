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

lemma complete_links {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Finset V} (adj : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) :
    ∀ x ∈ X, inside G Y x = Y.card := by
  intro x hx
  have a : Y.filter (fun y => G.Adj x y) = Y := by ext y; simp; exact fun hy => adj x hx y hy
  rw [inside, sum_boole, Nat.cast_id,a]

lemma no_four_four (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 19 ≤ Fintype.card V)
    {X Y : Finset V} (hx : 4 ≤ X.card) (hy : 4 ≤ Y.card)
    (adj : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) : False := by
  obtain ⟨U,hu,cu⟩ := exists_subset_card_eq hx
  obtain ⟨W,hw,cw⟩ := exists_subset_card_eq hy
  have a : ∀ x ∈ U, ∀ y ∈ W, G.Adj x y :=
    fun x u y w => adj x (hu u) y (hw w)
  have b : ∀ y ∈ W, ∀ x ∈ U, G.Adj y x := fun y w x u => (a x u y w).symm
  have dis : Disjoint U W := disjoint_left.mpr fun x u w => (a x u x w).ne rfl
  have sz : (U ∪ W).card = 8 := by rw [card_union_of_disjoint dis,cu,cw]
  have co : Core G (U ∪ W) := by
    refine ⟨card_pos.mp (by omega),?_⟩
    intro x hx'
    rcases mem_union.mp hx' with u|w
    · have := inside_mono G (show W ⊆ U ∪ W from fun _ h => mem_union.mpr (.inr h)) x
      rw [complete_links G a x u,cw] at this
      exact this
    · have := inside_mono G (show U ⊆ U ∪ W from fun _ h => mem_union.mpr (.inl h)) x
      rw [complete_links G b x w,cu] at this
      exact this
  have bd := core_cap G h hn (U ∪ W) ⟨_,Subset.rfl,co⟩ (by rw [card_compl]; omega)
  have lo := sum_le_sum co.2
  rw [sum_const,smul_eq_mul,sz] at lo
  unfold twice at bd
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
lemma no_seven (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V)
    {K : Finset V} (le : K.card ≤ 7) (c : Core G K) : False := by
  have top := core_cap G h hn K ⟨_,Subset.rfl,c⟩ (by rw [card_compl];omega)
  have b := sum_le_sum c.2
  rw [sum_const,smul_eq_mul] at b
  unfold twice at top
  omega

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

lemma lower_inside {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (sub : T ⊆ S) (x : V) :
    inside G S x + T.card ≤ inside G T x + S.card := by
  have a := inside_split G sub x
  have b := inside_card G (S \ T) x
  rw [card_sdiff_of_subset sub] at b
  have := card_le_card sub
  omega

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

structure Peel (E P : Finset V) : Prop where
  sub : P ⊆ E
  cap : twice G E ≤ twice G (E \ P) + 6*P.card
  ends : ∀ w ∈ P, inside G (E \ P) w ≤ 3

lemma peel_exists {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {E : Finset V} (w : Weak G E)
    (k : ℕ) (size : k ≤ E.card) : ∃ P, P.card = k ∧ Peel G E P := by
  induction k generalizing E with
  | zero =>
    refine ⟨∅,rfl,empty_subset _,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨x,hx,dx⟩ := weak_point G w (card_pos.mp (by omega))
    have next : Weak G (E.erase x) := fun a => w (strong_mono G a (erase_subset _ _))
    obtain ⟨P,pc,p⟩ := ih next (by rw [card_erase_of_mem hx];omega)
    have nx : x ∉ P := fun a => notMem_erase x E (p.sub a)
    have sz := card_insert_of_notMem nx
    have eq : E \ insert x P = E.erase x \ P := by ext; simp;tauto
    have e := twice_insert G (notMem_erase x E)
    rw [insert_erase hx] at e
    have dd := inside_erase G hx x
    simp at dd
    refine ⟨insert x P,by omega,?_,?_,?_⟩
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

lemma color_min {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {F : Finset V} (fc : 4 ≤ F.card) (fe : twice G F + 12 = 6*F.card)
    (w : Weak G F) {x : V} (hx : x ∈ F) : 3 ≤ inside G F x := by
  obtain ⟨c,e⟩ := delete_data G hx
  have cap := weak_cap G (F.erase x) (fun s => w (strong_mono G s (erase_subset _ _))) (by omega)
  omega

lemma color_peel {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {F T : Finset V} (fc : 3 ≤ F.card) (fe : twice G F + 12 = 6*F.card)
    (dis : Disjoint F T) (w : Weak G (F ∪ T))
    (tri : ∀ z ∈ T, inside G T z = 2) (extD : ∀ z ∈ T, inside G F z = 2) :
    ∃ P ⊆ F, P.card = 3 ∧ (∀ x ∈ P, 2 ≤ inside G P x) ∧
      (∀ z ∈ T, inside G P z = 2) ∧ ∃ x ∈ P, inside G T x ≤ 1 := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    have sub : F ⊆ F ∪ T := fun _ hz => mem_union.mpr (.inl hz)
    have ne : F.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,hx,dx⟩ := weak_point G w (ne.mono sub)
    have add : inside G (F ∪ T) x = inside G F x + inside G T x := by
      unfold inside
      rw [sum_union dis]
    have xf : x ∈ F := by
      rcases mem_union.mp hx with xf|xt
      · exact xf
      · rw [extD x xt,tri x xt] at add
        omega
    by_cases c : F.card = 3
    · have deg : ∀ y ∈ F, 2 ≤ inside G F y := by
        intro y hy
        obtain ⟨d,e⟩ := delete_data G hy
        have cap := twice_cap G (F.erase y)
        rw [show (F.erase y).card = 2 by omega] at cap
        omega
      have low := deg x xf
      exact ⟨F,Subset.rfl,c,deg,extD,x,xf,by omega⟩
    have low := color_min G (by omega : 4 ≤ F.card) fe (fun s => w (strong_mono G s sub)) xf
    obtain ⟨d,e⟩ := delete_data G xf
    have sub' : F.erase x ∪ T ⊆ F ∪ T := union_subset_union (erase_subset _ _) Subset.rfl
    have de : ∀ z ∈ T, inside G (F.erase x) z = 2 := by
      intro z hz
      have nx : ¬ G.Adj x z := by
        intro xz
        have a := (inside_pos G).mpr (show ∃ y ∈ T, G.Adj x y from ⟨z,hz,xz⟩)
        omega
      have a := inside_erase G xf z
      rw [if_neg nx,zero_add,extD z hz] at a
      exact a.symm
    obtain ⟨P,hp,rest⟩ := ih (F.erase x) (erase_ssubset xf) (by omega) (by omega)
      (Disjoint.mono_left (erase_subset _ _) dis) (fun s => w (strong_mono G s sub')) de
    exact ⟨P,Subset.trans hp (erase_subset _ _),rest⟩

namespace Seventeen
end Seventeen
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
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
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
def sees (w x : V) : ℕ := if G.Adj w x then 1 else 0

lemma sees_le {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (w x : V) : sees G w x ≤ 1 := by unfold sees;split <;> decide
lemma sees_one {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {w x : V} : sees G w x = 1 ↔ G.Adj w x := by simp [sees]
lemma sees_zero {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {w x : V} : sees G w x = 0 ↔ ¬ G.Adj w x := by simp [sees]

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

lemma common_light (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A J : Finset V} (b : LevelBounds G A)
    (s : Level G A J 2) {x y i : V}
    (xR : x ∈ roots G J) (yR : y ∈ roots G J) (xy : x ≠ y)
    (ij : i ∈ J) (di : inside G J i = 6) (xi : G.Adj x i) (yi : G.Adj y i) :
    ∃ j ∈ J, inside G J j = 6 ∧ G.Adj x j ∧ G.Adj y j ∧ G.Adj i j := by
  have u := down_level G s xR
  obtain ⟨yU,dy⟩ := mem_filter.mp (still_root G b s (by decide) xR yR xy)
  obtain ⟨iU,ei⟩ := mem_filter.mp (light_root G (mem_filter.mp xR).1 ij di xi)
  have hm : Densest G A := b.top 0 (by decide)
  have ord := b.ord
  obtain ⟨j,jU,dj,yj,ij'⟩ := low_triangle G h hn hm (by omega)
    (by rw [card_compl];omega) u.size u.edges (Level.strong_deg G b u (by decide)) yU iU dy ei yi
  have jJ := (mem_erase.mp jU).2
  have eq := inside_erase G (mem_filter.mp xR).1 j
  have xj : G.Adj x j := by
    by_contra bad
    rw [if_neg bad] at eq
    exact level_indep G b s (by decide) yR (mem_filter.mpr ⟨jJ,by omega⟩) yj
  rw [if_pos xj] at eq
  exact ⟨j,jJ,by omega,xj,yj,ij'⟩

lemma leaf_unique {A H : Finset V} (b : LevelBounds G A) (s : Level G A H 3)
    {x y i : V} (xR : x ∈ roots G H) (yR : y ∈ roots G H)
    (ih : i ∈ H) (di : inside G H i = 6) (xi : G.Adj x i) (yi : G.Adj y i) :
    x = y := by
  by_contra xy
  exact level_indep G b (down_level G s xR) (by decide)
    (still_root G b s (by decide) xR yR xy)
    (light_root G (mem_filter.mp xR).1 ih di xi) yi

lemma common_heavy (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A H : Finset V} (b : LevelBounds G A)
    (s : Level G A H 3) {x y z i : V}
    (xR : x ∈ roots G H) (yR : y ∈ roots G H) (zR : z ∈ roots G H)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ih : i ∈ H) (di : inside G H i = 7) (xi : G.Adj x i) (yi : G.Adj y i) (zi : G.Adj z i) :
    ∃ j ∈ H, inside G H j = 7 ∧ G.Adj x j ∧ G.Adj y j ∧ G.Adj z j ∧ G.Adj i j := by
  have xh := (mem_filter.mp xR).1
  have deg := inside_erase G xh i
  rw [if_pos xi] at deg
  obtain ⟨j,jJ,dj,yj,zj,ij⟩ := common_light G h hn n b (down_level G s xR)
    (still_root G b s (by decide) xR yR xy) (still_root G b s (by decide) xR zR xz)
    yz (mem_erase.mpr ⟨xi.ne.symm,ih⟩) (by omega) yi zi
  have jh := (mem_erase.mp jJ).2
  have dg := inside_erase G xh j
  have xj : G.Adj x j := by
    by_contra bad
    rw [if_neg bad] at dg
    exact yz (leaf_unique G b s yR zR jh (by omega) yj zj)
  rw [if_pos xj] at dg
  exact ⟨j,jh,by omega,xj,yj,zj,ij⟩

lemma leaf_edge (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A H : Finset V} (b : LevelBounds G A)
    (s : Level G A H 3) {x y i j : V}
    (xR : x ∈ roots G H) (yR : y ∈ roots G H)
    (ih : i ∈ H) (di : inside G H i = 6) (xi : G.Adj x i)
    (jh : j ∈ H) (dj : inside G H j = 6) (yj : G.Adj y j)
    (ij : G.Adj i j) :
    x ≠ y ∧ ∃ z ∈ H, inside G H z = 7 ∧ G.Adj x z ∧ G.Adj y z ∧ G.Adj i z ∧ G.Adj j z := by
  have xh := (mem_filter.mp xR).1
  have iR := light_root G xh ih di xi
  have J := down_level G s xR
  have xy : x ≠ y := by
    rintro rfl
    exact level_indep G b J (by decide) iR (light_root G xh jh dj yj) ij
  have dy := (mem_filter.mp yR).2
  have yi : y ≠ i := fun e => by rw [e] at dy;omega
  have xj := mt (fun h' => leaf_unique G b s xR yR jh dj h' yj) xy
  have deg := inside_erase G xh j
  rw [if_neg xj] at deg
  have xne : j ≠ x := by
    intro e
    have dx := (mem_filter.mp xR).2
    rw [e] at dj
    omega
  obtain ⟨z,zJ,dz,yz,iz,jz⟩ := common_light G h hn n b J
    (still_root G b s (by decide) xR yR xy) iR yi
    (mem_erase.mpr ⟨xne,jh⟩) (by omega) yj ij
  have zh := (mem_erase.mp zJ).2
  have dg := inside_erase G xh z
  have xz : G.Adj x z := by
    by_contra bad
    rw [if_neg bad] at dg
    have yh := (mem_filter.mp yR).1
    exact level_indep G b (down_level G s yR) (by decide)
      (light_root G yh jh dj yj) (light_root G yh zh (by omega) yz) jz
  rw [if_pos xz] at dg
  exact ⟨xy,z,zh,by omega,xz,yz,iz,jz⟩

lemma heavy_mate19 (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A H : Finset V} (b : LevelBounds G A)
    (s : Level G A H 3) {i : V} (ih : i ∈ H) (di : inside G H i = 7)
    (many : 4 ≤ inside G (roots G H) i) :
    ∃ j ∈ H, inside G H j = 7 ∧ G.Adj i j ∧ links G (roots G H) i ⊆ links G (roots G H) j := by
  let K := links G (roots G H) i
  let B := H \ roots G H
  let N := (links G B i).filter (fun j => inside G H j = 7)
  have kc : 3 ≤ K.card := by unfold K;rw [link_card];omega
  have nc : N.card ≤ 3 := by
    have d : N.card ≤ (links G B i).card := card_filter_le _ _
    rw [link_card] at d
    have sp := inside_split G (show roots G H ⊆ H from filter_subset _ _) i
    unfold B at d
    omega
  by_contra bad
  have miss (j : ↥N) : ∃ x ∈ K, x ∉ links G (roots G H) j.val := by
    obtain ⟨jB,dj⟩ := mem_filter.mp j.property
    obtain ⟨jb,ij⟩ := mem_filter.mp jB
    exact not_subset.mp (fun sub => bad ⟨j.val,(mem_sdiff.mp jb).1,dj,ij,sub⟩)
  choose f fk fm using miss
  have sub : N.attach.image f ⊆ K := image_subset_iff.mpr fun j _ => fk j
  have cnt : (N.attach.image f).card ≤ 3 := card_image_le.trans (by simpa using nc)
  obtain ⟨T,it,tk,tc⟩ := exists_subsuperset_card_eq sub cnt kc
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp tc
  obtain ⟨xr,ix⟩ := mem_filter.mp (tk (show x ∈ ({x,y,z} : Finset V) by simp))
  obtain ⟨yr,iy⟩ := mem_filter.mp (tk (show y ∈ ({x,y,z} : Finset V) by simp))
  obtain ⟨zr,iz⟩ := mem_filter.mp (tk (show z ∈ ({x,y,z} : Finset V) by simp))
  obtain ⟨j,jh,dj,xj,yj,zj,ij⟩ := common_heavy G h hn n b s xr yr zr xy xz yz ih di ix.symm iy.symm iz.symm
  have jb : j ∈ B := mem_sdiff.mpr ⟨jh,fun a => by have := (mem_filter.mp a).2;omega⟩
  let q : ↥N := ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨jb,ij⟩,dj⟩⟩
  have hit : {x,y,z} ⊆ links G (roots G H) j := insert_subset (mem_filter.mpr ⟨xr,xj.symm⟩)
    (insert_subset (mem_filter.mpr ⟨yr,yj.symm⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨zr,zj.symm⟩)))
  exact fm q (hit (it (mem_image_of_mem _ (mem_attach N q))))
structure Grade (S R L H E : Finset V) : Prop where
  rs : R ⊆ S
  ls : L ⊆ S \ R
  hs : H ⊆ (S \ R) \ L
  eq : E = ((S \ R) \ L) \ H
  rd : ∀ x ∈ R, inside G S x = 5
  ld : ∀ x ∈ L, inside G S x = 6
  hd : ∀ x ∈ H, inside G S x = 7
  ed : ∀ x ∈ E, inside G S x = 8
  ind : ∀ x ∈ R, ∀ y ∈ R, ¬G.Adj x y

lemma grades (h : Eight G) {A S : Finset V} (b : LevelBounds G A)
    {k : ℕ} (s : Level G A S (k+2)) (lim : k ≤ 1) :
    ∃ L H E, Grade G S (roots G S) L H E := by
  let R := roots G S
  let L := (S \ R).filter fun x => inside G S x = 6
  let H := ((S \ R) \ L).filter fun x => inside G S x = 7
  refine ⟨L,H,((S \ R) \ L) \ H,filter_subset _ _,filter_subset _ _,filter_subset _ _,rfl,
    fun _ t => (mem_filter.mp t).2,fun _ t => (mem_filter.mp t).2,fun _ t => (mem_filter.mp t).2,?_,
    fun _ a _ c => level_indep G b s lim a c⟩
  intro x xe
  obtain ⟨xl,xh⟩ := mem_sdiff.mp xe
  obtain ⟨xr,nl⟩ := mem_sdiff.mp xl
  obtain ⟨xs,nr⟩ := mem_sdiff.mp xr
  have n5 : inside G S x ≠ 5 := fun e => nr (mem_filter.mpr ⟨xs,e⟩)
  have n6 : inside G S x ≠ 6 := fun e => nl (mem_filter.mpr ⟨xr,e⟩)
  have n7 : inside G S x ≠ 7 := fun e => xh (mem_filter.mpr ⟨xl,e⟩)
  have lower := Level.strong_deg G b s (by omega) x xs
  have := inside_add G h x S
  omega

lemma grade_count {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S R L H E : Finset V} (d : Grade G S R L H E) :
    S.card = R.card+L.card+H.card+E.card ∧
    twice G S + R.card = 6*S.card + H.card + 2*E.card ∧
    R.card*5 = across G L R + across G H R + across G E R := by
  have mass : ∀ f : V → ℕ, ∑ x ∈ S, f x =
      ∑ x ∈ R, f x + ∑ x ∈ L, f x + ∑ x ∈ H, f x + ∑ x ∈ E, f x := by
    intro f
    have p := sum_sdiff (f:=f) d.rs
    have q := sum_sdiff (f:=f) d.ls
    have r := sum_sdiff (f:=f) d.hs
    rw [d.eq]
    omega
  have c := mass (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at c
  have a := mass (inside G S)
  rw [ten_uniform d.rd,ten_uniform d.ld,ten_uniform d.hd,ten_uniform d.ed] at a
  have u : across G S R = twice G R + across G L R + across G H R + across G E R :=
    mass (inside G R)
  rw [across_sym G S R,zero_away G d.ind,zero_add] at u
  change ∑ x ∈ R, inside G S x = _ at u
  rw [ten_uniform d.rd] at u
  exact ⟨c,by unfold twice;omega,u⟩

lemma no_bridge (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {a b x y : V}
    (ab : G.Adj a b) (xy : G.Adj x y)
    (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y)
    {T : Finset V} (tc : T.card = 3)
    (adj : ∀ z ∈ T, G.Adj a z ∧ G.Adj b z ∧ G.Adj x z ∧ G.Adj y z) : False := by
  let P : Finset V := {a,b,x,y}
  have pc : P.card = 4 := by simp [P,ab.ne,xy.ne,ax,ay,bx,by']
  have hit : ∀ w ∈ P, ∀ z ∈ T, G.Adj w z := by
    intro w hw z hz
    obtain ⟨u,v,p,q⟩ := adj z hz
    simp only [P,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> assumption
  have private' : ∀ w ∈ P, 0 < inside G P w := by
    intro w hw
    apply (inside_pos G).mpr
    simp only [P,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact ⟨b,by simp [P],ab⟩
    · exact ⟨a,by simp [P],ab.symm⟩
    · exact ⟨y,by simp [P],xy⟩
    · exact ⟨x,by simp [P],xy.symm⟩
  have dis : Disjoint P T := disjoint_left.mpr fun w wp wt => (hit _ wp _ wt).ne rfl
  have c : (P ∪ T).card = 7 := by rw [card_union_of_disjoint dis,pc,tc]
  apply no_seven G h hn n c.le
  refine ⟨card_pos.mp (by omega),?_⟩
  intro z hz
  rcases mem_union.mp hz with zp|zt
  · have u := private' z zp
    have v := complete_links G hit z zp
    have d : inside G (P ∪ T) z = inside G P z + inside G T z := sum_union dis
    omega
  · have u := inside_mono G (show P ⊆ P ∪ T from subset_union_left) z
    have v := inside_universal G (show ∀ x ∈ P, G.Adj x z from fun _ p => hit _ p _ zt)
    omega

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
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable [Fintype V]
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
structure Even30 (A : Finset V) : Prop where
  eight : Eight G
  bad : ¬ ∃ part : V → Bool, IsInternal G part
  b : LevelBounds G A
  n : Fintype.card V = 2*A.card
  ae : twice G A + 12 = 6*A.card
  ac : 11 ≤ A.card

structure Bright30 (H D : Finset V) : Prop where
  sub : D ⊆ H
  mass : twice G D + 12 = 6*D.card
  deg : ∀ x ∈ D, inside G H x = 6

def Have30 (A : Finset V) : Prop :=
  ∀ H : Finset V, Level G A H 3 → (roots G H).Nonempty →
  ∃ K : Finset V, Bright30 G H K ∧ K.card = 4

variable {G} {A H D K : Finset V}
lemma Even30.cap (p : Even30 G A) (d : 5 ≤ D.card) (l : D.card ≤ A.card) :
    twice G D + 12 ≤ 6*D.card :=
  small_set_cap G p.eight p.bad D d (by rw [card_compl,p.n];omega)

lemma Even30.limit (p : Even30 G A) (d : 4 ≤ D.card) (l : D.card < A.card)
    (e : twice G D + 12 = 6*D.card) {x : V} (xo : x ∉ D) : inside G D x ≤ 3 := by
  have c := card_insert_of_notMem xo
  have := p.cap (D:=insert x D) (by omega) (by omega)
  rw [twice_insert G xo] at this
  omega

lemma Even30.other (p : Even30 G A) {k : ℕ} (s : Level G A H k) :
    Hᶜ.card + k = A.card ∧ twice G Hᶜ + 12 = 6*Hᶜ.card := by
  have := card_le_univ H
  have hc := s.size
  have he := s.edges
  have n := p.n
  have e := p.ae
  have c := degree_count G p.eight Hᶜ
  rw [cut_symm,card_compl] at c
  have := degree_count G p.eight H
  rw [card_compl]
  omega

lemma Bright30.turn (d : Bright30 G H D) (p : Even30 G A) (s : Level G A H 3)
    {k : ℕ} (dc : D.card = k+3) : Level G A (Hᶜ ∪ D) k := by
  obtain ⟨fc,fe⟩ := p.other s
  have df : Disjoint Hᶜ D := disjoint_left.mpr fun _ x y => mem_compl.mp x (d.sub y)
  have af : across G D Hᶜ = D.card*2 := ten_uniform (fun z hz => by
    have := inside_add G p.eight z H
    rw [d.deg z hz] at this
    omega)
  have de := d.mass
  have ae := p.ae
  constructor
  · rw [card_union_of_disjoint df];omega
  · rw [twice_union G df,across_sym G Hᶜ,af];omega

lemma Even30.residue (p : Even30 G A) {k : ℕ} (s : Level G A (Hᶜ ∪ D) (k+1))
    (lim : k ≤ 2) :
    (H \ D).card + (k+1) = A.card ∧ twice G (H \ D) + 12 = 6*(H \ D).card ∧
    Weak G (H \ D) := by
  have eq : (Hᶜ ∪ D)ᶜ = H \ D := by ext; simp
  rw [← eq]
  exact ⟨(p.other s).1,(p.other s).2,strong_weak G p.eight p.bad (level_core G p.b s (by omega))⟩

variable (G)
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
lemma add30 {X Y : Finset V} (d : Disjoint X Y) (v : V) :
    inside G (X ∪ Y) v = inside G X v + inside G Y v := by
  unfold inside
  rw [sum_union d]

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
lemma insert30 {S : Finset V} {x : V} (xo : x ∉ S) (v : V) :
    inside G (insert x S) v = (if G.Adj x v then 1 else 0) + inside G S v := by
  simpa only [erase_insert xo] using inside_erase G (mem_insert_self x S) v

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
lemma deg30 {S : Finset V} {x : V} (xs : x ∈ S) : inside G S x < S.card := by
  have d := inside_erase G xs x
  simp at d
  have := inside_card G (S.erase x) x
  rw [card_erase_of_mem xs] at this
  have := card_pos.mpr (show S.Nonempty from ⟨x,xs⟩)
  omega

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
lemma all30 {S : Finset V} {x y : V} (xs : x ∈ S)
    (dx : S.card ≤ inside G S x + 1) (ys : y ∈ S) (ne : y ≠ x) : G.Adj x y := by
  have d := inside_erase G xs x
  simp at d
  have eq : inside G (S.erase x) x = (S.erase x).card := by
    have := inside_card G (S.erase x) x
    rw [card_erase_of_mem xs] at this ⊢
    omega
  exact all_links G eq _ (mem_erase.mpr ⟨ne,ys⟩)

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
lemma heavy30 {S : Finset V} (sc : S.card = 4) (se : twice G S = 12)
    {x : V} (xs : x ∈ S) : inside G S x = 3 := by
  obtain ⟨c,e⟩ := delete_data G xs
  have := twice_cap G (S.erase x)
  rw [show (S.erase x).card = 3 by omega] at this
  have := deg30 G xs
  omega

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
lemma triple30 {S : Finset V} (sc : S.card = 3) (se : twice G S = 6)
    {x : V} (xs : x ∈ S) : inside G S x = 2 := by
  obtain ⟨c,e⟩ := delete_data G xs
  have := twice_cap G (S.erase x)
  rw [show (S.erase x).card = 2 by omega] at this
  have := deg30 G xs
  omega

end
variable {G}
lemma Bright30.ext (d : Bright30 G H D) (p : Even30 G A) {x : V} (hx : x ∈ D) :
    inside G Hᶜ x = 2 := by
  have := inside_add G p.eight x H
  rw [d.deg _ hx] at this
  omega

lemma Bright30.shift (d : Bright30 G H D) (p : Even30 G A) {x : V} (hx : x ∈ D) :
    inside G (Hᶜ ∪ D) x = 2 + inside G D x := by
  have df : Disjoint Hᶜ D := disjoint_left.mpr fun _ x y => mem_compl.mp x (d.sub y)
  rw [add30 G df,d.ext p hx]

section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
variable {G}
lemma Bright30.join (d : Bright30 G H D) {x : V} (xh : x ∈ H)
    (xo : x ∉ D) (dx : inside G H x = 6) (xd : inside G D x = 3) :
    Bright30 G H (insert x D) := by
  refine ⟨insert_subset xh d.sub,?_,?_⟩
  · rw [twice_insert G xo,card_insert_of_notMem xo,xd]
    have := d.mass
    omega
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact dx
    · exact d.deg _ hz

end
lemma Even30.next (p : Even30 G A) {k : ℕ} (s : Level G A (Hᶜ ∪ D) (k+1))
    (lim : k ≤ 2) :
    ∃ x ∈ H \ D, inside G (H \ D) x = 3 := by
  obtain ⟨c,e,w⟩ := p.residue s lim
  have := p.ac
  obtain ⟨x,hx,dx⟩ := weak_point G w (card_pos.mp (by omega))
  exact ⟨x,hx,le_antisymm (by omega) (color_min G (by omega) e w hx)⟩

lemma Even30.no_sib (p : Even30 G A) (s : Level G A H 3)
    {r x y : V} (hr : r ∈ roots G H) (xh : x ∈ H) (yh : y ∈ H)
    (dx : inside G H x = 6) (dy : inside G H y = 6)
    (rx : G.Adj r x) (ry : G.Adj r y) : ¬ G.Adj x y :=
  level_indep G p.b (down_level G s hr) (by decide)
    (light_root G (mem_filter.mp hr).1 xh dx rx) (light_root G (mem_filter.mp hr).1 yh dy ry)

lemma Bright30.grow (d : Bright30 G H K) (p : Even30 G A) (s : Level G A H 3)
    (kc : K.card = 4) : ∃ x ∈ H \ K, inside G K x = 3 ∧ Bright30 G H (insert x K) := by
  obtain ⟨x,hx,dx⟩ := p.next (d.turn p s (k:=1) kc) (by decide)
  obtain ⟨xh,xo⟩ := mem_sdiff.mp hx
  have := inside_split G d.sub x
  have := p.limit (by omega) (by have := p.ac;omega) d.mass xo
  have := Level.strong_deg G p.b s (by decide) _ xh
  have xt : inside G K x = 3 := by
    by_contra! bad
    have r : x ∈ roots G H := mem_filter.mpr ⟨xh,by omega⟩
    obtain ⟨i,hi,j,hj,ne⟩ := two_in (S:=links G K x) (by rw [link_card];omega)
    obtain ⟨ik,xi⟩ := mem_filter.mp hi
    obtain ⟨jk,xj⟩ := mem_filter.mp hj
    have de := d.mass
    have di := heavy30 G kc (by omega) ik
    exact p.no_sib s r (d.sub ik) (d.sub jk) (d.deg _ ik) (d.deg _ jk) xi xj
      (all30 G ik (by omega) jk ne)
  exact ⟨x,hx,xt,d.join xh xo (by omega) xt⟩

structure Pair30 (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) (x y : V) : Prop where
  light : Bright30 G H D
  size : D.card = 5
  left : x ∈ D
  right : y ∈ D
  sep : x ≠ y
  miss : ¬ G.Adj x y

variable {x y z r : V}
section
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
variable {G}
variable {x y z r : V}
lemma Pair30.symm (d : Pair30 G H D x y) : Pair30 G H D y x :=
  ⟨d.light,d.size,d.right,d.left,d.sep.symm,mt SimpleGraph.Adj.symm d.miss⟩

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
variable {G}
variable {x y z r : V}
lemma Pair30.tip (d : Pair30 G H D x y) : inside G D x = 3 := by
  have c := d.size
  have e := d.light.mass
  have := inside_erase G d.right x
  rw [if_neg d.symm.miss] at this
  have hi := deg30 G (mem_erase.mpr ⟨d.sep,d.left⟩ : x ∈ D.erase y)
  rw [card_erase_of_mem d.right] at hi
  obtain ⟨l,t⟩ := delete_data G d.left
  have h := twice_cap G (D.erase x)
  rw [show (D.erase x).card = 4 by omega] at h
  omega

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
variable {G}
variable {x y z r : V}
lemma Pair30.clique (d : Pair30 G H D x y) :
    Bright30 G H (D.erase x) ∧ (D.erase x).card = 4 := by
  obtain ⟨l,t⟩ := delete_data G d.left
  have e := d.light.mass
  have c := d.size
  have := d.tip
  exact ⟨⟨(erase_subset _ _).trans d.light.sub,by omega,
    fun i h => d.light.deg _ (mem_erase.mp h).2⟩,by omega⟩

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
variable {G}
variable {x y z r : V}
lemma Pair30.edge (d : Pair30 G H D x y) (zi : z ∈ D) (zx : z ≠ x) (zy : z ≠ y) :
    G.Adj x z := by
  obtain ⟨k,c⟩ := d.symm.clique
  have e := k.mass
  have h := mem_erase.mpr ⟨d.sep,d.left⟩
  have := heavy30 G c (by omega) h
  exact all30 G h (by omega) (mem_erase.mpr ⟨zy,zi⟩) zx

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
variable {G}
variable {x y z r : V}
lemma Pair30.center (d : Pair30 G H D x y) (zi : z ∈ D) (zx : z ≠ x) (zy : z ≠ y) :
    inside G D z = 4 := by
  have t := inside_erase G d.left z
  rw [if_pos (d.edge zi zx zy)] at t
  obtain ⟨k,c⟩ := d.clique
  have e := k.mass
  have := heavy30 G c (by omega) (mem_erase.mpr ⟨zx,zi⟩)
  omega

end
lemma Bright30.five (d : Bright30 G H K) (p : Even30 G A) (s : Level G A H 3)
    (kc : K.card = 4) : ∃ S x y, Pair30 G H S x y ∧ K ⊆ S := by
  obtain ⟨x,hx,dx,l⟩ := d.grow p s kc
  have xo := (mem_sdiff.mp hx).2
  obtain ⟨y,yk,miss⟩ : ∃ y ∈ K, ¬ G.Adj x y := by
    by_contra! all
    have sub : K ⊆ links G K x := fun z h => mem_filter.mpr ⟨h,all z h⟩
    have := card_le_card sub
    rw [link_card] at this
    omega
  exact ⟨insert x K,x,y,⟨l,by rw [card_insert_of_notMem xo,kc],mem_insert_self _ _,
    mem_insert_of_mem yk,fun h => xo (h.symm ▸ yk),miss⟩,subset_insert _ _⟩

lemma Pair30.children (d : Pair30 G H D x y) (p : Even30 G A) (s : Level G A H 3)
    (hr : r ∈ roots G H) (rd : 2 ≤ inside G D r) :
    G.Adj r x ∧ G.Adj r y ∧ inside G D r = 2 := by
  have one : ∀ i ∈ D, G.Adj r i → i = x ∨ i = y := by
    intro i hi ri
    by_contra! bad
    have di := d.center hi bad.1 bad.2
    have c := d.size
    have := inside_erase G hi r
    rw [if_pos ri.symm] at this
    obtain ⟨j,hj,rj⟩ := (inside_pos G).mp (show 0 < inside G (D.erase i) r by omega)
    obtain ⟨ne,jd⟩ := mem_erase.mp hj
    exact p.no_sib s hr (d.light.sub hi) (d.light.sub jd) (d.light.deg i hi)
      (d.light.deg j jd) ri rj (all30 G hi (by omega) jd ne)
  have sub : links G D r ⊆ {x,y} := by
    intro i hi
    obtain ⟨id,ri⟩ := mem_filter.mp hi
    simpa only [mem_insert,mem_singleton] using one _ id ri
  have eq := eq_of_subset_of_card_le sub (by rw [link_card];simpa [d.sep] using rd)
  have a : x ∈ links G D r := by rw [eq];simp
  have b : y ∈ links G D r := by rw [eq];simp
  exact ⟨(mem_filter.mp a).2,(mem_filter.mp b).2,by rw [← link_card,eq];simp [d.sep]⟩

lemma Pair30.next (d : Pair30 G H D x y) (p : Even30 G A) (s : Level G A H 3) :
    ∃ r ∈ H \ D, inside G (H \ D) r = 3 ∧
      ((r ∈ roots G H ∧ G.Adj r x ∧ G.Adj r y) ∨ Bright30 G H (insert r D)) := by
  obtain ⟨r,hr,dr⟩ := p.next (d.light.turn p s (k:=2) d.size) (by decide)
  refine ⟨r,hr,dr,?_⟩
  obtain ⟨rh,ro⟩ := mem_sdiff.mp hr
  have := Level.strong_deg G p.b s (by decide) _ rh
  have e := inside_split G d.light.sub r
  have c := d.size
  have := p.limit (by omega) (by have := p.ac;omega) d.light.mass ro
  by_cases a : inside G H r = 5
  · have b : r ∈ roots G H := mem_filter.mpr ⟨rh,a⟩
    obtain ⟨rx,ry,_⟩ := d.children p s b (by omega)
    exact Or.inl ⟨b,rx,ry⟩
  exact Or.inr (d.light.join rh ro (by omega) (by omega))

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma thirty_clique {T : Finset V} (tc : T.card = 3)
    (tt : ∀ z ∈ T, 2 ≤ inside G T z)
    {x y : V} (hx : x ∈ T) (hy : y ∈ T) (ne : y ≠ x) : G.Adj x y := by
  have di := inside_erase G hx x
  simp at di
  have eq : inside G (T.erase x) x = (T.erase x).card := by
    have u := inside_card G (T.erase x) x
    have t := tt x hx
    rw [card_erase_of_mem hx] at u ⊢
    omega
  exact all_links G eq y (mem_erase.mpr ⟨ne,hy⟩)

end
lemma thirty_weak (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A H : Finset V} (b : LevelBounds G A) (s : Level G A H 3)
    {T : Finset V} (ts : T ⊆ H) (tc : T.card = 3)
    (tt : ∀ z ∈ T, inside G T z = 2) (tl : ∀ z ∈ T, inside G H z = 6)
    (tk : ∀ z ∈ H, inside G H z = 6 → inside G T z ≤ 2) :
    Weak G (Hᶜ ∪ T) := by
  have d : Core G (H \ T) := by
    refine ⟨card_pos.mp ?_,?_⟩
    · rw [card_sdiff_of_subset ts,s.size]
      have a := b.ord
      have ub := card_le_univ H
      have sz := s.size
      omega
    intro x hx
    obtain ⟨xh,xo⟩ := mem_sdiff.mp hx
    have c := inside_card G T x
    have l := Level.strong_deg G b s (by decide) x xh
    have t := inside_split G ts x
    by_cases low : inside G H x = 5
    · have r : x ∈ roots G H := mem_filter.mpr ⟨xh,low⟩
      by_contra! bad
      obtain ⟨p,hp,q,hq,ne⟩ := two_in (S:=links G T x) (by rw [link_card];omega)
      obtain ⟨pt,xp⟩ := mem_filter.mp hp
      obtain ⟨qt,xq⟩ := mem_filter.mp hq
      exact level_indep G b (down_level G s r) (by decide)
        (light_root G xh (ts pt) (tl _ pt) xp)
        (light_root G xh (ts qt) (tl _ qt) xq)
        (thirty_clique G tc (fun z hz => (tt z hz).ge) pt qt ne)
    · by_cases li : inside G H x = 6
      · have := tk x xh li
        omega
      omega
  intro w
  apply hn
  apply disjoint_cores G h (A:=H \ T) ⟨_,Subset.rfl,d⟩
  exact strong_mono G w (fun x hx => mem_compl.mpr fun a => by
    obtain ⟨xh,xo⟩ := mem_sdiff.mp a
    exact (mem_union.mp hx).elim (fun m => mem_compl.mp m xh) xo)

section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma thirty_terminal {F T : Finset V}
    (fc : 4 ≤ F.card) (fe : twice G F + 12 = 6*F.card)
    (dis : Disjoint F T) (w : Weak G (F ∪ T))
    (tri : ∀ z ∈ T, inside G T z = 2) (extD : ∀ z ∈ T, inside G F z = 2) :
    ∃ p ∈ F, inside G F p = 3 ∧ inside G T p = 0 := by
  have sub : F ⊆ F ∪ T := fun _ hz => mem_union.mpr (.inl hz)
  have ne : F.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx,dx⟩ := weak_point G w (ne.mono sub)
  rw [add30 G dis] at dx
  have xf : x ∈ F := by
    rcases mem_union.mp hx with xf|xt
    · exact xf
    · rw [extD x xt,tri x xt] at dx
      omega
  have low := color_min G fc fe (fun a => w (strong_mono G a sub)) xf
  exact ⟨x,xf,by omega,by omega⟩

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma thirty_support {F T : Finset V}
    (fc : 3 ≤ F.card) (fe : twice G F + 12 = 6*F.card)
    (dis : Disjoint F T) (w : Weak G (F ∪ T))
    (tri : ∀ z ∈ T, inside G T z = 2) (extD : ∀ z ∈ T, inside G F z = 2)
    {x p : V} (xt : x ∈ T) (pf : p ∈ F) (pt : 0 < inside G T p) (px : ¬ G.Adj x p) :
    (∀ z ∈ insert p (links G F x), 2 ≤ inside G (insert p (links G F x)) z) ∧
    (∀ z ∈ T, inside G (insert p (links G F x)) z = 2) := by
  obtain ⟨P,pf',pc,pd,ps,_⟩ := color_peel G fc fe dis w tri extD
  have lk : ∀ z ∈ T, links G F z ⊆ P := by
    intro z hz
    have eq : links G P z = links G F z := by
      apply eq_of_subset_of_card_le (show links G P z ⊆ links G F z from filter_subset_filter _ pf')
      rw [link_card,link_card,ps _ hz,extD _ hz]
    rw [← eq]
    exact filter_subset _ _
  obtain ⟨z,zt,pz⟩ := (inside_pos G).mp pt
  have pp : p ∈ P := lk z zt (mem_filter.mpr ⟨pf,pz.symm⟩)
  have pn : p ∉ links G F x := fun i => px (mem_filter.mp i).2
  have eq : insert p (links G F x) = P := by
    apply eq_of_subset_of_card_le (insert_subset pp (lk x xt))
    rw [pc,card_insert_of_notMem pn,link_card,extD x xt]
  rw [eq]
  exact ⟨pd,ps⟩

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma thirty_triangle_pair {T U : Finset V} (tc : T.card = 3) (uc : U.card = 3)
    (tt : ∀ z ∈ T, inside G T z = 2) (ut : ∀ z ∈ U, inside G U z = 2)
    (ne : T ≠ U) (i : (T ∩ U).Nonempty) :
    4 ≤ (T ∪ U).card ∧ (T ∪ U).card ≤ 5 ∧
    2*(T ∪ U).card+2 ≤ twice G (T ∪ U) := by
  have hi := card_pos.mpr i
  have uni := card_union_add_card_inter T U
  have lo : 4 ≤ (T ∪ U).card := by
    by_contra! bad
    have a := eq_of_subset_of_card_le (show T ⊆ T ∪ U from subset_union_left) (by omega)
    have b := eq_of_subset_of_card_le (show U ⊆ T ∪ U from subset_union_right) (by omega)
    exact ne (a.trans b.symm)
  refine ⟨lo,by omega,?_⟩
  have te : twice G T = T.card*2 := ten_uniform tt
  have ue : twice G U = U.card*2 := ten_uniform ut
  have inter := twice_cap G (T ∩ U)
  have t := twice_diff G (show T ⊆ T ∪ U from subset_union_left)
  have u := twice_diff G (show T ∩ U ⊆ U from inter_subset_right)
  have eq : (T ∪ U) \ T = U \ (T ∩ U) := by ext; simp; tauto
  rw [eq] at t
  have calc1 : across G (T ∩ U) U = (T ∩ U).card*2 :=
    ten_uniform (fun z hz => ut z (mem_inter.mp hz).2)
  have calc2 : across G T (T ∪ U) ≥ twice G T +
      (across G (T ∩ U) U - twice G (T ∩ U)) := by
    rw [across_diff G (show T ⊆ T ∪ U from subset_union_left),eq,
        across_diff G (show T ∩ U ⊆ U from inter_subset_right)]
    have k : across G (T ∩ U) (U \ (T ∩ U)) ≤ across G T (U \ (T ∩ U)) :=
      sum_le_sum_of_subset inter_subset_left
    change across G T T + _ ≥ across G T T +
      (across G (T ∩ U) (T ∩ U) + _ - across G (T ∩ U) (T ∩ U))
    omega
  rcases show (T ∩ U).card = 1 ∨ (T ∩ U).card = 2 by omega with c|c <;>
    rw [c] at inter <;> omega

end
lemma thirty_four (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 20 ≤ Fintype.card V)
    {F D R : Finset V} (fc : 6 ≤ F.card) (ft : twice G F + 12 = 6*F.card)
    (fw : Weak G F) (df : Disjoint D F)
    (dc : D.card ≤ 5) (fd : 11 ≤ F.card+D.card) (de : 2*D.card+2 ≤ twice G D)
    (dd : ∀ z ∈ D, 2 ≤ inside G D z)
    {p q : V} (pn : p ∉ R) (qn : q ∉ R) (ne : p ≠ q)
    (sf : insert p (insert q R) ⊆ F)
    (rc : R.card = 2) (dp : inside G F p = 3) (dq : inside G F q = 3)
    (pd : inside G D p + 3 ≤ D.card) (qd : inside G D q + 3 ≤ D.card)
    (rd : ∀ z ∈ R, 1 ≤ inside G D z)
    (dr : ∀ z ∈ D, inside G (insert p (insert q R)) z = 2)
    (sr : ∀ z ∈ R, 3 ≤ inside G (insert p (insert q R)) z)
    (sp : 2 ≤ inside G (insert p (insert q R)) p)
    (sq : 2 ≤ inside G (insert p (insert q R)) q) : False := by
  let S := insert p (insert q R)
  have po : p ∉ insert q R := by simp [ne,pn]
  have sc : S.card = 4 := by unfold S;rw [card_insert_of_notMem po,card_insert_of_notMem qn,rc]
  have sd : Disjoint S D := (Disjoint.mono_right sf df).symm
  have ds : across G D S = D.card*2 := ten_uniform dr
  have se : 10 ≤ twice G S := by
    have c : 6 ≤ ∑ z ∈ R, inside G S z := by
      have e := sum_le_sum sr
      rw [sum_const,smul_eq_mul,rc] at e
      exact e
    change 10 ≤ ∑ z ∈ S, inside G S z
    unfold S at c ⊢
    rw [sum_insert po,sum_insert qn]
    omega
  have a : across G S D = inside G D p + (inside G D q + across G R D) := by
    unfold across S
    rw [sum_insert po,sum_insert qn]
  have c : across G S F = 3 + (3 + across G R F) := by
    unfold across S
    rw [sum_insert po,sum_insert qn,dp,dq]
  have d : across G R F + across G R D ≤ 16 := by
    have u := across_compl G h R F
    rw [rc] at u
    have sub : D ⊆ Fᶜ := fun _ hz => mem_compl.mpr (disjoint_left.mp df hz)
    have le : across G R D ≤ across G R Fᶜ := sum_le_sum (fun z _ => inside_mono G sub z)
    omega
  rw [across_sym G D S] at ds
  have edges := twice_diff G sf
  have size := card_sdiff_of_subset sf
  change twice G (F \ S) + 2 * across G S F = twice G F + twice G S at edges
  change (F \ S).card = F.card - S.card at size
  have p2 : 2 ≤ inside G D p ∧ 2 ≤ inside G D q := by
    by_cases big : 3 ≤ (F \ S).card
    · have w := weak_cap G (F \ S) (fun v => fw (strong_mono G v sdiff_subset)) big
      omega
    have b := twice_cap G (F \ S)
    rw [show (F \ S).card = 2 by omega] at b
    omega
  have sz : (S ∪ D).card = 9 := by rw [card_union_of_disjoint sd]; omega
  have core : Core G (S ∪ D) := by
    refine ⟨card_pos.mp (by omega),?_⟩
    intro z hz
    rw [add30 G sd]
    rcases mem_union.mp hz with zs|zd
    · rcases mem_insert.mp zs with rfl|zs
      · exact add_le_add sp p2.1
      rcases mem_insert.mp zs with rfl|zr
      · exact add_le_add sq p2.2
      exact add_le_add (sr z zr) (rd z zr)
    exact add_le_add (dr z zd).ge (dd z zd)
  have cap := core_cap G h hn (S ∪ D) ⟨_,Subset.rfl,core⟩ (by rw [card_compl];omega)
  rw [twice_union G sd] at cap
  omega

section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma thirty_pair_limit {T D : Finset V} (sub : T ⊆ D) (tc : T.card = 3)
    {p : V} (pd : inside G T p = 0) : inside G D p + 3 ≤ D.card := by
  have t := inside_split G sub p
  have cap := inside_card G (D \ T) p
  rw [card_sdiff_of_subset sub] at cap
  have := card_le_card sub
  omega

end
lemma thirty_jam (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 20 ≤ Fintype.card V)
    {F T U : Finset V} (tc : T.card = 3) (uc : U.card = 3)
    (tt : ∀ z ∈ T, inside G T z = 2) (ut : ∀ z ∈ U, inside G U z = 2)
    (df : Disjoint (T ∪ U) F) (fc : 11 ≤ F.card + (T ∪ U).card)
    (ft : twice G F + 12 = 6*F.card)
    (fd : ∀ z ∈ T ∪ U, inside G F z = 2)
    (wt : Weak G (F ∪ T)) (wu : Weak G (F ∪ U))
    (ne : T ≠ U) (i : (T ∩ U).Nonempty)
    (jam : ∀ p ∈ F, inside G F p = 3 → inside G T p = 0 → inside G U p = 0 → False) :
    False := by
  obtain ⟨lo,up,de⟩ := thirty_triangle_pair G tc uc tt ut ne i
  have sz : 6 ≤ F.card := by omega
  have td : ∀ z ∈ T, inside G F z = 2 := fun _ hz => fd _ (mem_union.mpr (.inl hz))
  have ud : ∀ z ∈ U, inside G F z = 2 := fun _ hz => fd _ (mem_union.mpr (.inr hz))
  have dt : Disjoint F T := Disjoint.mono_right subset_union_left df.symm
  have du : Disjoint F U := Disjoint.mono_right subset_union_right df.symm
  obtain ⟨p,pf,dp,pu⟩ := thirty_terminal G (by omega) ft du wu ut ud
  obtain ⟨q,qf,dq,qt⟩ := thirty_terminal G (by omega) ft dt wt tt td
  have pt : 0 < inside G T p := Nat.pos_of_ne_zero fun c => jam p pf dp c pu
  have qu : 0 < inside G U q := Nat.pos_of_ne_zero (jam q qf dq qt)
  have pq : p ≠ q := by intro eq;subst q;omega
  obtain ⟨x,hx⟩ := i
  obtain ⟨xt,xu⟩ := mem_inter.mp hx
  have xp : ¬ G.Adj x p := fun a => by
    have v := (inside_pos G).mpr (show ∃ z ∈ U, G.Adj p z from ⟨x,xu,a.symm⟩)
    omega
  have xq : ¬ G.Adj x q := fun a => by
    have v := (inside_pos G).mpr (show ∃ z ∈ T, G.Adj q z from ⟨x,xt,a.symm⟩)
    omega
  let R := links G F x
  let S := insert p (insert q R)
  have pn : p ∉ R := fun v => xp (mem_filter.mp v).2
  have qn : q ∉ R := fun v => xq (mem_filter.mp v).2
  have sf : S ⊆ F := insert_subset pf (insert_subset qf (filter_subset _ _))
  have rc : R.card = 2 := (link_card G F x).trans (td x xt)
  obtain ⟨pr,prx⟩ := thirty_support G (by omega) ft dt wt tt td xt pf pt xp
  obtain ⟨qr,qrx⟩ := thirty_support G (by omega) ft du wu ut ud xu qf qu xq
  have ps : insert p R ⊆ S := insert_subset (mem_insert_self _ _)
    (Subset.trans (subset_insert _ _) (subset_insert _ _))
  have qs : insert q R ⊆ S := subset_insert _ _
  refine thirty_four G h hn n sz ft (fun u => wt (strong_mono G u subset_union_left))
    df up fc de ?_ pn qn pq sf rc dp dq
    (thirty_pair_limit G subset_union_right uc pu)
    (thirty_pair_limit G subset_union_left tc qt) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    rcases mem_union.mp hz with a|a
    · exact (tt z a).ge.trans (inside_mono G subset_union_left _)
    exact (ut z a).ge.trans (inside_mono G subset_union_right _)
  · intro z hz
    exact (inside_pos G).mpr ⟨x,mem_union.mpr (.inl xt),(mem_filter.mp hz).2.symm⟩
  · intro z hz
    refine le_antisymm ((inside_mono G sf _).trans (fd z hz).le) ?_
    rcases mem_union.mp hz with a|a
    · exact (prx z a).ge.trans (inside_mono G ps _)
    exact (qrx z a).ge.trans (inside_mono G qs _)
  · intro z hz
    have v : 2 ≤ inside G (insert q R) z := qr z (mem_insert_of_mem hz)
    have pz := thirty_clique G (T:=insert p R) (by rw [card_insert_of_notMem pn,rc]) pr
      (mem_insert_self _ _) (mem_insert_of_mem hz) (fun eq => pn (eq ▸ hz))
    have po : p ∉ insert q R := by simp [pq,pn]
    have r := inside_erase G (mem_insert_self p (insert q R)) z
    rw [if_pos pz,erase_insert po] at r
    omega
  · exact (pr p (mem_insert_self _ _)).trans (inside_mono G ps _)
  exact (qr q (mem_insert_self _ _)).trans (inside_mono G qs _)

lemma thirty_reduce (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 20 ≤ Fintype.card V)
    (cap : ∀ X : Finset V, X.card = Fintype.card V / 2 → twice G X + 12 ≤ 6*X.card)
    {T U : Finset V} (tc : T.card = 3) (uc : U.card = 3)
    (tt : ∀ z ∈ T, inside G T z = 2) (ut : ∀ z ∈ U, inside G U z = 2)
    (ne : T ≠ U) (i : (T ∩ U).Nonempty)
    {F : Finset V} (df : Disjoint (T ∪ U) F) (fc : Fintype.card V / 2 ≤ F.card + (T ∪ U).card)
    (ft : twice G F + 12 = 6*F.card)
    (fd : ∀ z ∈ T ∪ U, inside G F z = 2)
    (wt : Weak G (F ∪ T)) (wu : Weak G (F ∪ U)) : False := by
  obtain ⟨lo,up,de⟩ := thirty_triangle_pair G tc uc tt ut ne i
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases eq : F.card + (T ∪ U).card = Fintype.card V / 2
    · have t := cap ((T ∪ U) ∪ F) (by rw [card_union_of_disjoint df];omega)
      have a : across G (T ∪ U) F = (T ∪ U).card*2 := ten_uniform fd
      rw [twice_union G df,a,card_union_of_disjoint df] at t
      omega
    by_cases jam : ∀ p ∈ F, inside G F p = 3 → inside G T p = 0 → inside G U p = 0 → False
    · exact thirty_jam G h hn n tc uc tt ut df (by omega) ft fd wt wu ne i jam
    push Not at jam
    obtain ⟨p,pf,dp,pt,pu,_⟩ := jam
    obtain ⟨c,d⟩ := delete_data G pf
    apply ih (F.erase p) (erase_ssubset pf) (Disjoint.mono_right (erase_subset _ _) df)
      (by omega) (by omega)
    · intro z hz
      have miss : ¬ G.Adj p z := by
        intro pz
        rcases mem_union.mp hz with zt|zu
        · exact (Nat.ne_of_gt ((inside_pos G).mpr ⟨z,zt,pz⟩)) pt
        exact (Nat.ne_of_gt ((inside_pos G).mpr ⟨z,zu,pz⟩)) pu
      have a := inside_erase G pf z
      rw [if_neg miss,zero_add,fd z hz] at a
      exact a.symm
    · exact fun u => wt (strong_mono G u (union_subset_union (erase_subset _ _) Subset.rfl))
    exact fun u => wu (strong_mono G u (union_subset_union (erase_subset _ _) Subset.rfl))

lemma thirty_overlap (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 20 ≤ Fintype.card V) {A H : Finset V} (b : LevelBounds G A) (ev : Fintype.card V = 2*A.card)
    (s : Level G A H 3) (e : twice G A + 12 = 6 * A.card)
    {T U : Finset V} (ts : T ⊆ H) (tc : T.card = 3)
    (tt : ∀ z ∈ T, inside G T z = 2) (tl : ∀ z ∈ T, inside G H z = 6)
    (tk : ∀ z ∈ H, inside G H z = 6 → inside G T z ≤ 2)
    (us : U ⊆ H) (uc : U.card = 3)
    (ut : ∀ z ∈ U, inside G U z = 2) (ul : ∀ z ∈ U, inside G H z = 6)
    (uk : ∀ z ∈ H, inside G H z = 6 → inside G U z ≤ 2)
    (ne : T ≠ U) : Disjoint T U := by
  apply disjoint_left.mpr
  intro x xt xu
  have i : (T ∩ U).Nonempty := ⟨x,mem_inter.mpr ⟨xt,xu⟩⟩
  have fc : Hᶜ.card + 3 = A.card := by rw [card_compl,s.size]; omega
  have fe : twice G Hᶜ + 12 = 6*Hᶜ.card := by
    have c := degree_count G h Hᶜ
    rw [cut_symm] at c
    have := degree_count G h H
    have := s.edges
    have := s.size
    omega
  have df : Disjoint (T ∪ U) Hᶜ := disjoint_left.mpr fun _ hz hf =>
    mem_compl.mp hf (union_subset ts us hz)
  refine thirty_reduce G h hn n ?_ tc uc tt ut ne i df ?_ (by omega) ?_
    (thirty_weak G h hn b s ts tc tt tl tk) (thirty_weak G h hn b s us uc ut ul uk)
  · intro X xc
    have := b.top 0 (by decide) X (by have := b.ord;omega)
    omega
  · have := card_le_card (show T ⊆ T ∪ U from subset_union_left)
    omega
  intro z hz
  have a := inside_add G h z H
  rcases mem_union.mp hz with u|u
  · rw [tl z u] at a
    omega
  rw [ul z u] at a
  omega

structure Open30 (H T : Finset V) : Prop where
  light : Bright30 G H T
  size : T.card = 3
  free : ∀ z ∈ H, inside G H z = 6 → inside G T z ≤ 2

variable {G} {A H D T U F : Finset V}
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D T U F : Finset V}
lemma Open30.deg (t : Open30 G H T) : ∀ z ∈ T, inside G T z = 2 := by
  have := t.size
  have := t.light.mass
  exact fun _ h => triple30 G t.size (by omega) h

end
lemma Open30.weak (t : Open30 G H T) (p : Even30 G A) (s : Level G A H 3) :
    Weak G (Hᶜ ∪ T) :=
  thirty_weak G p.eight p.bad p.b s t.light.sub t.size t.deg t.light.deg t.free

lemma Open30.sep (t : Open30 G H T) (u : Open30 G H U) (p : Even30 G A)
    (s : Level G A H 3) (ne : T ≠ U) : Disjoint T U :=
  thirty_overlap G p.eight p.bad (by rw [p.n]; have := p.ac;omega) p.b p.n s p.ae
    t.light.sub t.size t.deg t.light.deg t.free
    u.light.sub u.size u.deg u.light.deg u.free ne

section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D T U F : Finset V}
lemma avoid30 (G : SimpleGraph V) [DecidableRel G.Adj] {F T : Finset V}
    (fe : twice G F + 12 = 6*F.card)
    (dis : Disjoint F T) (w : Weak G (F ∪ T))
    (tri : ∀ z ∈ T, inside G T z = 2) (extD : ∀ z ∈ T, inside G F z = 2)
    (k : ℕ) (size : 3 + k ≤ F.card) :
    ∃ R ⊆ F, R.card + k = F.card ∧ twice G R + 12 = 6*R.card ∧
      (∀ z ∈ T, inside G R z = 2) ∧
      (0 < k → ∃ u ∈ F \ R, inside G F u = 3) := by
  induction k generalizing F with
  | zero => exact ⟨F,Subset.rfl,rfl,fe,extD,by omega⟩
  | succ k ih =>
    obtain ⟨u,uf,du,ut⟩ := thirty_terminal G (by omega) fe dis w tri extD
    obtain ⟨c,e⟩ := delete_data G uf
    have sub := erase_subset u F
    have reduced : ∀ z ∈ T, inside G (F.erase u) z = 2 := by
      intro z hz
      have miss : ¬ G.Adj u z := fun a => by
        have := (inside_pos G).mpr (show ∃ i ∈ T, G.Adj u i from ⟨z,hz,a⟩)
        omega
      have := inside_erase G uf z
      rw [if_neg miss,extD _ hz] at this
      omega
    obtain ⟨R,rs,rc,re,rt,_⟩ := ih (F:=F.erase u) (by omega) (Disjoint.mono_left sub dis)
      (fun b => w (strong_mono G b (union_subset_union sub Subset.rfl))) reduced (by omega)
    exact ⟨R,rs.trans sub,by omega,re,rt,fun _ => ⟨u,
      mem_sdiff.mpr ⟨uf,fun h => notMem_erase _ _ (rs h)⟩,du⟩⟩

end
lemma Open30.peel (t : Open30 G H T) (p : Even30 G A) (s : Level G A H 3)
    (k : ℕ) (lo : 0 < k) (hi : k ≤ 5) :
    ∃ Q ⊆ Hᶜ, Q.card = k ∧ twice G (Hᶜ \ Q) + 12 = 6*(Hᶜ \ Q).card ∧
      (∀ z ∈ T, inside G Q z = 0) ∧ ∃ u ∈ Q, inside G Hᶜ u = 3 := by
  obtain ⟨fc,fe⟩ := p.other s
  have := p.ac
  have dis : Disjoint Hᶜ T := disjoint_left.mpr fun _ a b => mem_compl.mp a (t.light.sub b)
  obtain ⟨R,rf,rc,re,rt,term⟩ := avoid30 G fe dis (t.weak p s) t.deg
    (fun _ h => t.light.ext p h) k (by omega)
  refine ⟨Hᶜ \ R,sdiff_subset,by rw [card_sdiff_of_subset rf];omega,?_,?_,term lo⟩
  · rwa [Finset.sdiff_sdiff_eq_self rf]
  · intro z hz
    have := inside_split G rf z
    rw [t.light.ext p hz,rt _ hz] at this
    omega

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma four_nonisolated30 {Q : Finset V} (qc : Q.card = 4) (qe : twice G Q = 8)
    {x : V} (xq : x ∈ Q) : ∃ y ∈ Q, G.Adj x y := by
  obtain ⟨c,e⟩ := delete_data G xq
  have := twice_cap G (Q.erase x)
  rw [show (Q.erase x).card = 3 by omega] at this
  exact (inside_pos G).mp (by omega)

end
variable {G} {A U F Q : Finset V}
lemma Even30.four (p : Even30 G A) (s : Level G A U 1)
    (fu : F ⊆ U) (qf : Q ⊆ F) (qc : Q.card = 4) (qe : twice G Q = 8)
    (low : ∀ z ∈ Q, inside G U z = 5)
    {k t r : V} (ro : r ∉ U) (dr : inside G U r = 5) (rf : inside G F r = 2)
    (tq : t ∈ Q) (dt : inside G F t = 3) (tk : G.Adj t k) (tr : G.Adj t r)
    (dk : inside G Q k ≤ 2)
    (only : ∀ x ∈ Q, ¬ G.Adj r x → ∀ w ∈ U, G.Adj x w → w ∈ F ∨ w = k) : False := by
  have ac := p.ac
  have nn := p.n
  have rr := inside_add G p.eight r U
  obtain ⟨_,j,hr⟩ := up_level G p.eight p.b s (by decide) (mem_compl.mpr ro) (by omega)
  have cover := level_cover G p.eight p.b s (mem_compl.mpr ro) (by omega)
  have qu := qf.trans fu
  have qlo : ∀ z ∈ Q, z ∈ roots G U := fun z hz => mem_filter.mpr ⟨qu hz,low z hz⟩
  have lift : ∀ x ∈ Q, ¬ G.Adj r x → x ∈ roots G (insert r U) := by
    intro x hx no
    exact mem_filter.mpr ⟨mem_insert_of_mem (qu hx),by rw [insert30 G ro,if_neg no,low _ hx]⟩
  have pair : ∀ x ∈ Q, ¬ G.Adj r x → ∀ y ∈ Q, G.Adj x y →
      ∃ w ∈ U, G.Adj x w ∧ G.Adj y w ∧ G.Adj r w := by
    intro x xq no y yq xy
    have hm : Densest G A := p.b.top 0 (by decide)
    obtain ⟨w,wu,dw,xw,yw⟩ := low_triangle G p.eight p.bad hm (by omega)
      (by rw [card_compl];omega) s.size s.edges (Level.strong_deg G p.b s (by decide))
      (qu xq) (qu yq) (low _ xq) (low _ yq) xy
    exact ⟨w,wu,xw,yw,(cover _ (qlo x xq) w (mem_filter.mpr ⟨wu,dw⟩) xw).resolve_left no⟩
  let L := Q \ links G F r
  have lc : 2 ≤ L.card := by
    have le : Q ⊆ L ∪ links G F r := by
      intro x hx
      by_cases h : x ∈ links G F r
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
    have a := (card_le_card le).trans (card_union_le _ _)
    rw [link_card,rf] at a
    omega
  have lit : ∀ x ∈ L, x ∈ Q ∧ ¬ G.Adj r x := fun _ h =>
    ⟨(mem_sdiff.mp h).1,fun a => (mem_sdiff.mp h).2
      (mem_filter.mpr ⟨qf (mem_sdiff.mp h).1,a⟩)⟩
  have kt : t ∈ links G Q k := mem_filter.mpr ⟨tq,tk.symm⟩
  have dk' : (links G Q k).card ≤ 2 := by rw [link_card]; exact dk
  obtain ⟨c,cl,ck⟩ : ∃ c ∈ L, ¬ G.Adj c k := by
    by_contra! bad
    have le : insert t L ⊆ links G Q k := by
      refine insert_subset kt ?_
      exact fun i h => mem_filter.mpr ⟨(lit i h).1,(bad i h).symm⟩
    have := (card_le_card le).trans dk'
    rw [card_insert_of_notMem (show t ∉ L from fun h => (lit t h).2 tr.symm)] at this
    omega
  obtain ⟨cq,rc⟩ := lit _ cl
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (L.erase c).card by rw [card_erase_of_mem cl];omega)
  obtain ⟨bc,bl⟩ := mem_erase.mp hb
  obtain ⟨bq,rb⟩ := lit _ bl
  obtain ⟨x,xq,cx⟩ := four_nonisolated30 G qc qe cq
  have rx := (cover _ (qlo _ cq) _ (qlo _ xq) cx).resolve_left rc
  obtain ⟨w,wu,cw,xw,rw⟩ := pair _ cq rc _ xq cx
  have wf : w ∈ F := (only _ cq rc _ wu cw).resolve_right (fun e => ck (e ▸ cw))
  have two : ∀ z ∈ F, G.Adj r z → z = x ∨ z = w := by
    intro z zf rz
    by_cases eq : z = x
    · exact Or.inl eq
    exact Or.inr (card_two_unique (S:=links G F r) (by rw [link_card,rf])
      (mem_filter.mpr ⟨qf xq,rx⟩) (mem_filter.mpr ⟨zf,rz⟩) eq
      (mem_filter.mpr ⟨wf,rw⟩) xw.ne.symm)
  obtain ⟨a,aq,ba⟩ := four_nonisolated30 G qc qe bq
  have ra := (cover _ (qlo _ bq) _ (qlo _ aq) ba).resolve_left rb
  have ca : G.Adj c a := (two a (qf aq) ra).elim (fun e => e.symm ▸ cx) (fun e => e.symm ▸ cw)
  obtain ⟨u,uu,bu,au,ru⟩ := pair _ bq rb _ aq ba
  have marked : ∀ z ∈ F, G.Adj r z → z ∈ Q := by
    intro z zf rz
    by_contra zo
    have empt : twice G (Q.erase x) = 0 := by
      unfold twice
      apply sum_eq_zero
      intro i hi
      apply Nat.eq_zero_of_not_pos
      intro hp
      obtain ⟨l,hl,il⟩ := (inside_pos G).mp hp
      have deny : ∀ j ∈ Q.erase x, ¬ G.Adj r j := by
        intro j hj rj
        obtain ⟨jx,jq⟩ := mem_erase.mp hj
        have eq := card_two_unique (S:=links G F r) (by rw [link_card,rf])
          (mem_filter.mpr ⟨qf xq,rx⟩) (mem_filter.mpr ⟨qf jq,rj⟩) jx
          (mem_filter.mpr ⟨zf,rz⟩) (show z ≠ x from fun e => zo (e.symm ▸ xq))
        exact zo (eq ▸ jq)
      exact (cover _ (qlo _ (mem_erase.mp hi).2) _ (qlo _ (mem_erase.mp hl).2) il).elim
        (deny i hi) (deny l hl)
    have := deg30 G xq
    obtain ⟨_,e⟩ := delete_data G xq
    omega
  have no_common : ∀ z ∈ Q, G.Adj b z → G.Adj a z → G.Adj c z → False := by
    intro z zq bz az cz
    have b' := mem_erase.mpr ⟨ba.ne,bq⟩
    have c' := mem_erase.mpr ⟨ca.ne,cq⟩
    have z' := mem_erase.mpr ⟨az.ne.symm,zq⟩
    have ae : inside G Q a = 3 := by
      have sb : ({b,c,z} : Finset V) ⊆ links G Q a := by
        refine insert_subset (mem_filter.mpr ⟨bq,ba.symm⟩) ?_
        exact insert_subset (mem_filter.mpr ⟨cq,ca.symm⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨zq,az⟩))
      have le := card_le_card sb
      simp [link_card,bc,bz.ne,cz.ne] at le
      have := deg30 G aq
      omega
    have sb : ({b,c} : Finset V) ⊆ links G (Q.erase a) z :=
      insert_subset (mem_filter.mpr ⟨b',bz.symm⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨c',cz.symm⟩))
    have le := card_le_card sb
    simp [link_card,bc] at le
    obtain ⟨_,e⟩ := delete_data G aq
    obtain ⟨_,f⟩ := delete_data G z'
    omega
  have uk : u = k := by
    rcases only b bq rb u uu bu with uf|eq
    · have cu := (two u uf ru).elim (fun e => e.symm ▸ cx) (fun e => e.symm ▸ cw)
      exact False.elim (no_common _ (marked u uf ru) bu au cu)
    exact eq
  subst u
  have bt : b ≠ t := fun e => rb (e.symm ▸ tr.symm)
  have at' : a = t := by
    by_contra ne
    exact ba.ne (card_two_unique dk' kt (mem_filter.mpr ⟨bq,bu.symm⟩) bt
      (mem_filter.mpr ⟨aq,au.symm⟩) ne)
  subst a
  have dt' : inside G (insert r U) t = 6 := by rw [insert30 G ro,if_pos tr.symm,low _ tq]
  obtain ⟨v,vj,dv,bv,cv,tv⟩ := common_light G p.eight p.bad (by omega) p.b j
    (lift _ bq rb) (lift _ cq rc) bc (mem_insert_of_mem (qu tq)) dt' ba ca
  have vu := (mem_insert.mp vj).resolve_left (fun e => rb (e ▸ bv.symm))
  have vf := (only _ cq rc v vu cv).resolve_right (fun e => ck (e ▸ cv))
  have tq3 : 3 ≤ inside G Q t := by
    obtain ⟨l,lq,rl,tl⟩ : ∃ l ∈ Q, G.Adj r l ∧ G.Adj t l := by
      rcases two t (qf tq) tr.symm with eq|eq
      · exact ⟨w,marked w wf rw,rw,eq.symm ▸ xw⟩
      exact ⟨x,xq,rx,eq.symm ▸ xw.symm⟩
    have lb : b ≠ l := fun e => rb (e.symm ▸ rl)
    have lc' : c ≠ l := fun e => rc (e.symm ▸ rl)
    have sb : ({b,c,l} : Finset V) ⊆ links G Q t :=
      insert_subset (mem_filter.mpr ⟨bq,ba.symm⟩) (insert_subset (mem_filter.mpr ⟨cq,ca.symm⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨lq,tl⟩)))
    simpa [link_card,bc,lb,lc'] using card_le_card sb
  have eq : links G Q t = links G F t := by
    apply eq_of_subset_of_card_le (show links G Q t ⊆ links G F t from filter_subset_filter _ qf)
    rw [link_card,link_card,dt]
    exact tq3
  exact no_common v (mem_filter.mp (eq.symm ▸ (show v ∈ links G F t from
    mem_filter.mpr ⟨vf,tv⟩) : v ∈ links G Q t)).1 bv tv cv

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma excess30 {V : Type} {Q : Finset V} {f : V → ℕ} {m : ℕ}
    (lo : ∀ z ∈ Q, m ≤ f z) (hi : ∑ z ∈ Q, f z ≤ Q.card * m) :
    ∀ z ∈ Q, f z = m := by
  intro z hz
  by_contra! bad
  have a := lo z hz
  have b := sum_lt_sum lo ⟨z,hz,show m < f z by omega⟩
  rw [sum_const,smul_eq_mul] at b
  omega

end
variable {G} {A H D K Q : Finset V} {x y i j : V}
lemma Even30.cross (p : Even30 G A) (s : Level G A H 3)
    (qf : Q ⊆ Hᶜ) (qc : Q.card = 4)
    (re : twice G (Hᶜ \ Q) + 12 = 6*(Hᶜ \ Q).card) :
    2 * across G Q Hᶜ = twice G Q + 24 := by
  have fe := (p.other s).2
  rw [card_sdiff_of_subset qf] at re
  have := card_le_card qf
  have := twice_diff G qf
  omega

lemma Pair30.avoid (d : Pair30 G H D x y) (p : Even30 G A) (s : Level G A H 3)
    (iK : i ∈ D.erase y) (jK : j ∈ D.erase y) (ij : i ≠ j)
    (ix : i ≠ x) (jx : j ≠ x)
    (qf : Q ⊆ Hᶜ) (qc : Q.card = 4)
    (re : twice G (Hᶜ \ Q) + 12 = 6*(Hᶜ \ Q).card)
    (iq : inside G Q i = 0) (jq : inside G Q j = 0)
    (term : ∃ t ∈ Q, inside G Hᶜ t = 3) : 8 < twice G Q := by
  let K := D.erase y
  let U := Hᶜ ∪ K
  obtain ⟨l,kc⟩ := d.symm.clique
  have lev : Level G A U 1 := l.turn p s kc
  have ds : Disjoint Hᶜ K := disjoint_left.mpr fun _ h k => mem_compl.mp h (l.sub k)
  have fu : Hᶜ ⊆ U := subset_union_left
  have ku : K ⊆ U := subset_union_right
  have xk : x ∈ K := mem_erase.mpr ⟨d.sep,d.left⟩
  have xe : inside G U x = 5 := by
    have e := l.mass
    have := heavy30 G kc (by omega) xk
    have := l.shift p xk
    unfold U K at *
    omega
  have yo : y ∉ U := fun h => (mem_union.mp h).elim (fun m => mem_compl.mp m (d.light.sub d.right))
    (notMem_erase _ _)
  have dy : inside G U y = 5 := by
    rw [show U = Hᶜ ∪ D.erase y from rfl,add30 G ds,d.light.ext p d.right]
    have := inside_erase G d.right y
    simp at this
    rw [← this,d.symm.tip]
  have qbound : ∀ z ∈ K, inside G Q z ≤ 2 := fun z hz =>
    (inside_mono G qf z).trans (l.ext p hz).le
  let E := (K.erase i).erase j
  have ji : j ∈ K.erase i := mem_erase.mpr ⟨ij.symm,jK⟩
  have ec : E.card = 2 := by
    unfold E K at *
    rw [card_erase_of_mem ji,card_erase_of_mem iK,kc]
  have xe' : x ∈ E := mem_erase.mpr ⟨jx.symm,mem_erase.mpr ⟨ix.symm,xk⟩⟩
  have ek : E ⊆ K := (erase_subset _ _).trans (erase_subset _ _)
  have sub : ∀ z ∈ Q, links G K z ⊆ E := by
    intro z hz w hw
    obtain ⟨wk,zw⟩ := mem_filter.mp hw
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,wk⟩⟩
    · intro eq
      exact (Nat.ne_of_gt ((inside_pos G).mpr ⟨z,hz,eq ▸ zw.symm⟩)) jq
    · intro eq
      exact (Nat.ne_of_gt ((inside_pos G).mpr ⟨z,hz,eq ▸ zw.symm⟩)) iq
  have bnd : across G K Q ≤ 4 := by
    have h : across G E Q ≤ E.card * 2 := ten_sum (fun z hz => qbound z (ek hz))
    unfold across E at h
    rw [ec] at h
    have b := sum_erase_add (K.erase i) (inside G Q) ji
    have a := sum_erase_add K (inside G Q) iK
    change ∑ z ∈ K, inside G Q z ≤ 4
    omega
  have total := p.cross s qf qc re
  have sum : across G Q U = across G Q Hᶜ + across G K Q := by
    rw [across_sym G K Q]
    exact across_union G ds Q
  have lo : ∀ z ∈ Q, 5 ≤ inside G U z := fun z hz =>
    Level.strong_deg G p.b lev (by decide) z (fu (qf hz))
  have sl : 20 ≤ across G Q U := by
    have := sum_le_sum lo
    rw [sum_const,smul_eq_mul,qc] at this
    exact this
  by_contra! bad
  have low : ∀ z ∈ Q, inside G U z = 5 := excess30 lo (by
    change across G Q U ≤ Q.card*5
    omega)
  obtain ⟨t,tq,dt⟩ := term
  have te : links G K t = E := by
    apply eq_of_subset_of_card_le (sub _ tq)
    rw [link_card,ec]
    have := low _ tq
    rw [add30 G ds,dt] at this
    omega
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (E.erase x).card by rw [card_erase_of_mem xe',ec];omega)
  obtain ⟨kx,ke⟩ := mem_erase.mp hk
  have tk : G.Adj t k := (mem_filter.mp (te.symm ▸ ke : k ∈ links G K t)).2
  have tx : G.Adj t x := (mem_filter.mp (te.symm ▸ xe' : x ∈ links G K t)).2
  have adj : inside G Uᶜ y ≤ 3 := by have := inside_add G p.eight y U; omega
  have mark : ∀ z ∈ Q, G.Adj z x → G.Adj y z := by
    intro z hz zx
    exact (level_cover G p.eight p.b lev (mem_compl.mpr yo) adj z
      (mem_filter.mpr ⟨fu (qf hz),low _ hz⟩) x (mem_filter.mpr ⟨ku xk,xe⟩) zx).resolve_right d.symm.miss
  apply p.four lev fu qf qc (by omega) low yo dy (d.light.ext p d.right) tq dt tk
    (mark t tq tx).symm (qbound k (ek ke))
  intro z zq no w wu zw
  rcases mem_union.mp wu with wf|wk
  · exact Or.inl wf
  have we := sub z zq (show w ∈ links G K z from mem_filter.mpr ⟨wk,zw⟩)
  exact Or.inr (card_two_unique ec.le xe' we (fun a => no (mark z zq (a ▸ zw))) ke kx)

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D T K : Finset V} {x y r i j z v w : V}
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D T K : Finset V} {x y r i j z v w : V}
lemma trio30 (xh : x ∈ H) (yh : y ∈ H) (zh : z ∈ H)
    (xl : inside G H x = 6) (yl : inside G H y = 6) (zl : inside G H z = 6)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    Bright30 G H {x,y,z} := by
  refine ⟨insert_subset xh (insert_subset yh (singleton_subset_iff.mpr zh)),?_,?_⟩
  · simp [twice,inside,-sum_boole,xy.ne,xz.ne,yz.ne,xy,xz,yz,xy.symm,xz.symm,yz.symm]
  intro w hw
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl <;> assumption

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D T K : Finset V} {x y r i j z v w : V}
lemma closed30 (b : Bright30 G H T) (tc : T.card = 3) :
    Open30 G H T ∨ ∃ v ∈ H \ T, (∀ i ∈ T, G.Adj v i) ∧ Bright30 G H (insert v T) := by
  by_cases h : ∀ v ∈ H, inside G H v = 6 → inside G T v ≤ 2
  · exact Or.inl ⟨b,tc,h⟩
  push Not at h
  obtain ⟨v,vh,dv,vt⟩ := h
  have vo : v ∉ T := fun hv => by have := deg30 G hv;omega
  have := inside_card G T v
  exact Or.inr ⟨v,mem_sdiff.mpr ⟨vh,vo⟩,all_links G (by omega),b.join vh vo dv (by omega)⟩

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D T K : Finset V} {x y r i j z v w : V}
lemma saturated30 (ds : D ⊆ H) (di : inside G H i = inside G D i + 2)
    (zo : z ∈ H \ D) (vo : v ∈ H \ D) (vz : v ≠ z)
    (iz : G.Adj i z) (iv : G.Adj i v)
    (wh : w ∈ H) (wi : G.Adj w i) (wz : w ≠ z) (wv : w ≠ v) : w ∈ D := by
  by_contra bad
  have le : ({z,v,w} : Finset V) ⊆ links G (H \ D) i :=
    insert_subset (mem_filter.mpr ⟨zo,iz⟩) (insert_subset (mem_filter.mpr ⟨vo,iv⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨wh,bad⟩,wi.symm⟩)))
  have c := card_le_card le
  simp [link_card,vz.symm,wz.symm,wv.symm] at c
  have := inside_split G ds i
  omega

end
lemma trap30 (p : Even30 G A) (s : Level G A H 3)
    (d : Bright30 G H D) (id' : i ∈ D) (jd : j ∈ D) (ij : G.Adj i j)
    (di : inside G D i = 4) (dj : inside G D j = 4)
    (zo : z ∈ H \ D) (vo : v ∈ H \ D)
    (iz : G.Adj i z) (iv : G.Adj i v) (jz : G.Adj j z) (jv : G.Adj j v)
    (zv : G.Adj z v) (dz : inside G D z = 2) (dv : inside G D v = 2)
    (k : Bright30 G H {v,i,j,z}) : False := by
  have kc : ({v,i,j,z} : Finset V).card = 4 := by
    simp [iv.ne.symm,jv.ne.symm,zv.ne.symm,ij.ne,iz.ne,jz.ne]
  obtain ⟨w,hw,dw,_⟩ := k.grow p s kc
  obtain ⟨wh,wo⟩ := mem_sdiff.mp hw
  simp only [mem_insert,mem_singleton,not_or] at wo
  have t : G.Adj w i ∨ G.Adj w j := by
    by_contra! no
    simp [inside,-sum_boole,iv.ne.symm,jv.ne.symm,zv.ne.symm,ij.ne,iz.ne,jz.ne,no.1,no.2] at dw
    split_ifs at dw <;> omega
  have wd : w ∈ D := by
    rcases t with a|a
    · exact saturated30 d.sub (by rw [di,d.deg _ id']) zo vo zv.ne.symm iz iv wh a wo.2.2.2 wo.1
    exact saturated30 d.sub (by rw [dj,d.deg _ jd]) zo vo zv.ne.symm jz jv wh a wo.2.2.2 wo.1
  have deny : ∀ u, inside G D u = 2 → G.Adj i u → G.Adj j u → ¬ G.Adj w u := by
    intro u du iu ju wu
    exact wo.2.2.1 (card_two_unique (S:=links G D u) (by rw [link_card,du])
      (mem_filter.mpr ⟨id',iu.symm⟩) (mem_filter.mpr ⟨wd,wu.symm⟩) wo.2.1
      (mem_filter.mpr ⟨jd,ju.symm⟩) ij.ne.symm)
  simp [inside,-sum_boole,iv.ne.symm,jv.ne.symm,zv.ne.symm,ij.ne,iz.ne,jz.ne,
    deny _ dz iz jz, deny _ dv iv jv] at dw
  split_ifs at dw <;> omega

structure Zero30 (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) (x y r : V) : Prop where
  pair : Pair30 G H D x y
  root : r ∈ roots G H
  out : r ∉ D
  deg : inside G D r = 2
  left : G.Adj r x
  right : G.Adj r y

lemma Zero30.turn (d : Zero30 G H D x y r) (p : Even30 G A) (s : Level G A H 3) :
    Level G A (Hᶜ ∪ insert r D) 3 := by
  have a := d.pair.light.turn p s (k:=2) d.pair.size
  have rh := (mem_filter.mp d.root).1
  have ro : r ∉ Hᶜ ∪ D := fun h => (mem_union.mp h).elim (fun u => mem_compl.mp u rh) d.out
  have size := a.size
  have edges := a.edges
  have dis : Disjoint Hᶜ D := disjoint_left.mpr fun _ h i => mem_compl.mp h (d.pair.light.sub i)
  have h := inside_add G p.eight r H
  rw [(mem_filter.mp d.root).2] at h
  rw [union_insert]
  constructor
  · rw [card_insert_of_notMem ro]; omega
  · rw [twice_insert G ro,add30 G dis,d.deg];omega

lemma Zero30.opened (d : Zero30 G H D x y r) (p : Even30 G A) (s : Level G A H 3)
    (zo : z ∈ H \ D) (dz : inside G H z = 6) (zd : inside G D z = 2) (rz : G.Adj r z)
    (id' : i ∈ D) (jd : j ∈ D) (ij : G.Adj i j)
    (di : inside G D i = 4) (dj : inside G D j = 4)
    (iz : G.Adj i z) (jz : G.Adj j z) : Open30 G H {i,j,z} := by
  have a := d.pair.light
  have b := trio30 (a.sub id') (a.sub jd) (mem_sdiff.mp zo).1 (a.deg _ id') (a.deg _ jd) dz ij iz jz
  rcases closed30 b (by simp [ij.ne,iz.ne,jz.ne]) with t | ⟨v,hv,all,k⟩
  · exact t
  have vi := all i (by simp)
  have vj := all j (by simp)
  have vz := all z (by simp)
  obtain ⟨vh,vt⟩ := mem_sdiff.mp hv
  have vd : v ∉ D := by
    intro vd
    have ne : v ≠ i := vi.ne
    exact vj.ne (card_two_unique (S:=links G D z) (by rw [link_card,zd])
      (mem_filter.mpr ⟨id',iz.symm⟩) (mem_filter.mpr ⟨vd,vz.symm⟩) ne
      (mem_filter.mpr ⟨jd,jz.symm⟩) ij.ne.symm)
  have dl := k.deg v (mem_insert_self _ _)
  have dr : inside G H r = 5 := (mem_filter.mp d.root).2
  have vr : v ≠ r := fun e => by subst v;omega
  let B := insert r D
  have sub : B ⊆ H := insert_subset (mem_filter.mp d.root).1 a.sub
  have zh := (mem_sdiff.mp zo).1
  have zy : z ∈ H \ B := mem_sdiff.mpr ⟨zh,fun h => (mem_insert.mp h).elim rz.ne.symm (mem_sdiff.mp zo).2⟩
  have vy : v ∈ H \ B := mem_sdiff.mpr ⟨vh,fun h => (mem_insert.mp h).elim vr vd⟩
  have dy := inside_split G sub z
  unfold B at dy
  rw [insert30 G d.out,if_pos rz,zd] at dy
  obtain ⟨c,e,w⟩ := p.residue (d.turn p s) (by decide)
  obtain ⟨sc,se⟩ := delete_data G zy
  have vi' : v ∈ (H \ B).erase z := mem_erase.mpr ⟨vz.ne,vy⟩
  change (H \ B).card + 3 = A.card at c
  change twice G (H \ B) + 12 = 6*(H \ B).card at e
  change inside G H z = inside G (H \ B) z + _ at dy
  have := p.ac
  have lo := color_min G (by omega) (show twice G ((H \ B).erase z) + 12 =
    6*((H \ B).erase z).card by omega) (fun h => w (strong_mono G h (erase_subset _ _))) vi'
  have ev := inside_erase G zy v
  rw [if_pos vz.symm] at ev
  have splitv := inside_split G sub v
  have lm := inside_mono G (subset_insert r D) v
  change inside G D v ≤ inside G B v at lm
  have lo' : 2 ≤ inside G D v := by
    have le : ({i,j} : Finset V) ⊆ links G D v :=
      insert_subset (mem_filter.mpr ⟨id',vi⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨jd,vj⟩))
    simpa [ij.ne,link_card] using card_le_card le
  exact False.elim (trap30 p s a id' jd ij di dj zo (mem_sdiff.mpr ⟨vh,vd⟩)
    iz vi.symm jz vj.symm vz.symm zd (by omega) k)

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D Q : Finset V} {x y r i j z w : V}
lemma Even30.swap (p : Even30 G A) (s : Level G A H 3) (d : 12 ≤ A.card)
    (sub : D ⊆ H) (dc : D.card = 8) (de : 34 ≤ twice G D)
    (df : twice G D + 2*across G D Hᶜ = 68)
    (qf : Q ⊆ Hᶜ) (qc : Q.card = 4)
    (re : twice G (Hᶜ \ Q) + 12 = 6*(Hᶜ \ Q).card) (qe : 8 < twice G Q) :
    twice G D = 34 ∧ across G D Q = 8 ∧
      ∀ u ∈ D, inside G Q u + 5 ≤ inside G D u + inside G Hᶜ u := by
  let R := Hᶜ \ Q
  have sep : Disjoint D Hᶜ := disjoint_left.mpr fun _ a b => mem_compl.mp b (sub a)
  have dq : Disjoint D Q := Disjoint.mono_right qf sep
  have dr : Disjoint D R := Disjoint.mono_right sdiff_subset sep
  have M : (D ∪ Q).card = 12 := by rw [card_union_of_disjoint dq,dc,qc]
  have c := (p.other s).1
  have cr : R.card + 7 = A.card := by unfold R;rw [card_sdiff_of_subset qf];omega
  have Z : (D ∪ R).card = A.card + 1 := by rw [card_union_of_disjoint dr];omega
  have a := p.cap (D:=D ∪ Q) (by omega) (by omega)
  rw [twice_union G dq] at a
  have b := p.b.top _ (by decide : 1 ≤ 3) _ Z
  have t := twice_union G dr
  have f := across_diff G qf D
  change across G D Hᶜ = across G D Q + across G D R at f
  change twice G R + 12 = 6*R.card at re
  have g := p.ae
  obtain ⟨k,hk⟩ := twice_even G Q
  have l : Level G A (D ∪ R) 1 := ⟨Z,by omega⟩
  refine ⟨by omega,by omega,?_⟩
  intro u ud
  have h := Level.strong_deg G p.b l (by decide) u (mem_union_left _ ud)
  rw [add30 G dr] at h
  rw [inside_split G qf]
  unfold R at h
  omega

lemma Zero30.sign (d : Zero30 G H D x y r) (p : Even30 G A) (s : Level G A H 3)
    (zo : z ∈ H \ D) (dz : inside G H z = 6) (zd : inside G D z = 2) (rz : G.Adj r z) :
    ∃ i ∈ D.erase y, ∃ j ∈ D.erase y, i ≠ j ∧ i ≠ x ∧ j ≠ x ∧
    Open30 G H {i,j,z} := by
  have a := d.pair.light
  have zl := (mem_sdiff.mp zo).1
  have nx := p.no_sib s d.root (a.sub d.pair.left) zl (a.deg _ d.pair.left) dz d.left rz
  have ny := p.no_sib s d.root (a.sub d.pair.right) zl (a.deg _ d.pair.right) dz d.right rz
  obtain ⟨i,hi,j,hj,ne⟩ := two_in (S:=links G D z) (by rw [link_card,zd])
  obtain ⟨iD,zi⟩ := mem_filter.mp hi
  obtain ⟨jD,zj⟩ := mem_filter.mp hj
  have ix : i ≠ x := fun e => nx (e ▸ zi.symm)
  have iy : i ≠ y := fun e => ny (e ▸ zi.symm)
  have jx : j ≠ x := fun e => nx (e ▸ zj.symm)
  have jy : j ≠ y := fun e => ny (e ▸ zj.symm)
  have di := d.pair.center iD ix iy
  have dj := d.pair.center jD jx jy
  have c := d.pair.size
  exact ⟨i,mem_erase.mpr ⟨iy,iD⟩,j,mem_erase.mpr ⟨jy,jD⟩,ne.symm,ix,jx,
    d.opened p s zo dz zd rz iD jD (all30 G iD (by omega) jD ne) di dj zi.symm zj.symm⟩

lemma Zero30.unique (d : Zero30 G H D x y r) (p : Even30 G A) (s : Level G A H 3)
    (zo : z ∈ H \ D) (dz : inside G H z = 6) (zd : inside G D z = 2) (rz : G.Adj r z)
    (wo : w ∈ H \ D) (dw : inside G H w = 6) (wd : inside G D w = 2) (rw : G.Adj r w) :
    z = w := by
  obtain ⟨i,hi,j,hj,ij,ix,jx,t⟩ := d.sign p s zo dz zd rz
  obtain ⟨k,hk,l,hl,kl,kx,lx,u⟩ := d.sign p s wo dw wd rw
  by_contra ne
  have zz : z ∈ ({i,j,z} : Finset V) := by simp
  have sep := t.sep u p s (fun eq => by
    rw [eq] at zz
    rcases mem_insert.mp zz with e|a
    · exact (mem_sdiff.mp zo).2 (e.symm ▸ (mem_erase.mp hk).2)
    rcases mem_insert.mp a with e|a
    · exact (mem_sdiff.mp zo).2 (e.symm ▸ (mem_erase.mp hl).2)
    exact ne (mem_singleton.mp a))
  have ab : Disjoint ({i,j} : Finset V) {k,l} := by
    exact Disjoint.mono (by simp) (by simp) sep
  have sub : ({i,j} ∪ {k,l} : Finset V) ⊆ (D.erase y).erase x :=
    union_subset (insert_subset (mem_erase.mpr ⟨ix,hi⟩) (singleton_subset_iff.mpr
      (mem_erase.mpr ⟨jx,hj⟩))) (insert_subset (mem_erase.mpr ⟨kx,hk⟩)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨lx,hl⟩)))
  have := card_le_card sub
  rw [card_union_of_disjoint ab,card_erase_of_mem (mem_erase.mpr ⟨d.pair.sep,d.pair.left⟩),
    card_erase_of_mem d.pair.right,d.pair.size] at this
  simp [ij,kl] at this

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D T X : Finset V} {x y r z : V}
lemma Zero30.flip (d : Zero30 G H D x y r) (p : Even30 G A) :
    Zero30 G (Hᶜ ∪ insert r D) D x y r := by
  let W := Hᶜ ∪ insert r D
  have h := d.pair.light
  have rh := (mem_filter.mp d.root).1
  have df : Disjoint Hᶜ (insert r D) :=
    disjoint_left.mpr fun _ a b => mem_compl.mp a (insert_subset rh h.sub b)
  have rr : r ∈ roots G W := by
    refine mem_filter.mpr ⟨mem_union_right _ (mem_insert_self _ _),?_⟩
    have := inside_add G p.eight r H
    rw [(mem_filter.mp d.root).2] at this
    unfold W
    rw [add30 G df,insert30 G d.out,d.deg]
    simp
    omega
  refine ⟨⟨⟨fun i hi => mem_union_right _ (mem_insert_of_mem hi),h.mass,?_⟩,
    d.pair.size,d.pair.left,d.pair.right,d.pair.sep,d.pair.miss⟩,rr,d.out,d.deg,d.left,d.right⟩
  intro i hi
  rw [add30 G df,insert30 G d.out,h.ext p hi]
  by_cases ix : i = x
  · subst i;rw [if_pos d.left,d.pair.tip]
  by_cases iy : i = y
  · subst i;rw [if_pos d.right,d.pair.symm.tip]
  have miss : ¬ G.Adj r i := fun a => iy (card_two_unique (S:=links G D r)
    (by rw [link_card,d.deg]) (mem_filter.mpr ⟨d.pair.left,d.left⟩)
    (mem_filter.mpr ⟨hi,a⟩) ix (mem_filter.mpr ⟨d.pair.right,d.right⟩) d.pair.sep.symm)
  rw [if_neg miss,d.pair.center hi ix iy]

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D B T U : Finset V} {x y z i j k v w : V}
lemma forks30 (p : Even30 G A) (s : Level G A H 3)
    (t : Bright30 G H T) (u : Bright30 G H U) (tc : T.card = 3) (uc : U.card = 3)
    (ne : T ≠ U) (a : (T ∩ U).Nonempty) :
    ∃ w ∈ H, ∃ J : Finset V, (J = T ∨ J = U) ∧ w ∉ J ∧
      (∀ i ∈ J, G.Adj w i) ∧ Bright30 G H (insert w J) := by
  rcases closed30 t tc with ht|⟨w,hw,r,b⟩
  · rcases closed30 u uc with hu|⟨w,hw,r,b⟩
    · obtain ⟨i,hi⟩ := a
      exact False.elim (disjoint_left.mp (ht.sep hu p s ne) (mem_inter.mp hi).1 (mem_inter.mp hi).2)
    exact ⟨w,(mem_sdiff.mp hw).1,U,Or.inr rfl,(mem_sdiff.mp hw).2,r,b⟩
  exact ⟨w,(mem_sdiff.mp hw).1,T,Or.inl rfl,(mem_sdiff.mp hw).2,r,b⟩

lemma Bright30.bridge (d : Bright30 G H B) (p : Even30 G A) (s : Level G A H 3)
    (bc : B.card = 6) (wh : w ∈ H) (wb : w ∉ B) (dw : inside G H w = 6)
    (ts : T ⊆ B) (tc : T.card = 3) (wt : ∀ i ∈ T, G.Adj w i)
    (us : U ⊆ B) (uc : U.card = 3)
    (cross : (T ∩ U).card ≤ 1)
    (k : Bright30 G (Hᶜ ∪ B) (insert v U)) (vb : v ∉ B) (vu : ∀ i ∈ U, G.Adj v i) :
    False := by
  have b := d.mass
  have wo : w ∉ Hᶜ ∪ B := fun h => (mem_union.mp h).elim (fun a => mem_compl.mp a wh) wb
  have vo : v ∉ U := fun a => vb (us a)
  have vh : v ∉ H := mem_compl.mp ((mem_union.mp (k.sub (mem_insert_self _ _))).resolve_right vb)
  have vw : v ≠ w := fun e => vh (e.symm ▸ wh)
  have c : (insert v (insert w B)).card = 8 := by
    rw [card_insert_of_notMem (show v ∉ insert w B from fun h =>
      (mem_insert.mp h).elim vw vb),card_insert_of_notMem wb,bc]
  have ge (X : Finset V) (z : V) (xs : X ⊆ B) (xc : X.card = 3)
      (all : ∀ i ∈ X, G.Adj z i) : 3 ≤ inside G B z := by
    have sub : X ⊆ links G B z := fun i hi => mem_filter.mpr ⟨xs hi,all _ hi⟩
    have := card_le_card sub
    rwa [link_card,xc] at this
  have wt' := ge T w ts tc wt
  have vu' := ge U v us uc vu
  have miss : ¬ G.Adj w v := by
    intro adj
    have a := p.cap (D:=insert v (insert w B)) (by omega) (by have := p.ac;omega)
    rw [twice_insert G (show v ∉ insert w B from fun h =>
      (mem_insert.mp h).elim vw vb),twice_insert G wb,insert30 G wb,if_pos adj] at a
    omega
  have eq : links G B w = T := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (show T ⊆ links G B w from fun i hi =>
      mem_filter.mpr ⟨ts hi,wt _ hi⟩)
    rw [link_card,tc]
    exact p.limit (by omega) (by have := p.ac;omega) b wb
  have ht : inside G U w ≤ 1 := by
    have a : links G U w ⊆ T ∩ U := by
      intro i hi
      obtain ⟨iu,wi⟩ := mem_filter.mp hi
      exact mem_inter.mpr ⟨eq ▸ (show i ∈ links G B w from mem_filter.mpr ⟨us iu,wi⟩),iu⟩
    rw [← link_card]
    exact (card_le_card a).trans cross
  have l := k.turn p (d.turn p s (k:=3) bc) (k:=1) (by rw [card_insert_of_notMem vo,uc])
  have h := Level.strong_deg G p.b l (by decide) w (mem_union_left _ (mem_compl.mpr wo))
  have dis : Disjoint (Hᶜ ∪ B)ᶜ (insert v U) :=
    disjoint_left.mpr fun _ a b => mem_compl.mp a (k.sub b)
  rw [add30 G dis,insert30 G vo,if_neg (mt SimpleGraph.Adj.symm miss)] at h
  have a := inside_add G p.eight w (Hᶜ ∪ B)
  have e := inside_add G p.eight w H
  have dd : Disjoint Hᶜ B := disjoint_left.mpr fun _ a b => mem_compl.mp a (d.sub b)
  rw [add30 G dd] at a
  omega

section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D B T U : Finset V} {x y z i j k v w : V}
lemma choose30 (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {z : V}
    (sc : S.card = 5) (dz : inside G S z = 3) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∀ u ∈ S, ¬ G.Adj z u ↔ u = i ∨ u = j := by
  have sub : links G S z ⊆ S := filter_subset _ _
  have c : (S \ links G S z).card = 2 := by
    rw [card_sdiff_of_subset sub,link_card,dz,sc]
  obtain ⟨i,hi,j,hj,ji⟩ := two_in c.ge
  obtain ⟨is',ni⟩ := mem_sdiff.mp hi
  obtain ⟨js,nj⟩ := mem_sdiff.mp hj
  refine ⟨i,is',j,js,ji.symm,?_⟩
  intro u us
  constructor
  · intro no
    by_cases a : u = i
    · exact Or.inl a
    exact Or.inr (card_two_unique c.le hi (mem_sdiff.mpr ⟨us,fun h => no (mem_filter.mp h).2⟩)
      a hj ji)
  rintro (rfl|rfl) h
  · exact ni (mem_filter.mpr ⟨is',h⟩)
  exact nj (mem_filter.mpr ⟨js,h⟩)

end
lemma Pair30.lacks (d : Pair30 G H D x y) (p : Even30 G A) (s : Level G A H 3)
    (zo : z ∉ D) (b : Bright30 G H (insert z D)) (zx : G.Adj z x) (zy : G.Adj z y) :
    False := by
  have dc := d.size
  have a := d.light
  have bc : (insert z D).card = 6 := by rw [card_insert_of_notMem zo,dc]
  have dz : inside G D z = 3 := by
    have e := b.mass
    rw [twice_insert G zo,bc] at e
    have := a.mass
    omega
  obtain ⟨i,id',j,jd,ij,miss⟩ := choose30 G dc dz
  have ni : ¬ G.Adj z i := (miss i id').mpr (Or.inl rfl)
  have nj : ¬ G.Adj z j := (miss j jd).mpr (Or.inr rfl)
  have ix : i ≠ x := fun e => ni (e.symm ▸ zx)
  have iy : i ≠ y := fun e => ni (e.symm ▸ zy)
  have jx : j ≠ x := fun e => nj (e.symm ▸ zx)
  have jy : j ≠ y := fun e => nj (e.symm ▸ zy)
  have di := d.center id' ix iy
  have dj := d.center jd jx jy
  have q : ({x,y} : Finset V) ⊆ links G D z :=
    insert_subset (mem_filter.mpr ⟨d.left,zx⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨d.right,zy⟩))
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (links G D z \ {x,y}).card by
    rw [card_sdiff_of_subset q, link_card,dz]; simp [d.sep])
  obtain ⟨km,ko⟩ := mem_sdiff.mp hk
  obtain ⟨kd,zk⟩ := mem_filter.mp km
  simp only [mem_insert,mem_singleton,not_or] at ko
  have ki : k ≠ i := fun e => ni (e ▸ zk)
  have kj : k ≠ j := fun e => nj (e ▸ zk)
  have zh := b.sub (mem_insert_self z D)
  have dl := b.deg z (mem_insert_self z D)
  have xx := trio30 zh (a.sub kd) (a.sub d.left) dl (a.deg _ kd) (a.deg _ d.left)
    zk zx (d.edge kd ko.1 ko.2).symm
  have yy := trio30 zh (a.sub kd) (a.sub d.right) dl (a.deg _ kd) (a.deg _ d.right)
    zk zy (d.symm.edge kd ko.2 ko.1).symm
  obtain ⟨w,wh,T,shape,wo,wt,wb⟩ := forks30 p s xx yy
    (by simp [zk.ne,zx.ne,ko.1]) (by simp [zk.ne,zy.ne,ko.2])
    (fun e => by have h : x ∈ ({z,k,y} : Finset V) := e ▸ (show x ∈ ({z,k,x} : Finset V) by simp)
                 simp [zx.ne.symm,Ne.symm ko.1,d.sep] at h)
    ⟨z,by simp⟩
  let M := Hᶜ ∪ insert z D
  have ms := b.turn p s (k:=3) bc
  have into : ∀ u ∈ D, u ∈ M := fun _ h => mem_union_right _ (mem_insert_of_mem h)
  have run : ∀ u ∈ D, inside G M u = 2 + ((if G.Adj z u then 1 else 0) + inside G D u) := by
    intro u ud
    have := b.shift p (mem_insert_of_mem ud)
    rw [insert30 G zo] at this
    exact this
  have li : inside G M i = 6 := by rw [run i id',if_neg ni,di]
  have lj : inside G M j = 6 := by rw [run j jd,if_neg nj,dj]
  have lx : inside G M x = 6 := by rw [run x d.left,if_pos zx,d.tip]
  have ly : inside G M y = 6 := by rw [run y d.right,if_pos zy,d.symm.tip]
  have edge := all30 G id' (by omega) jd ij.symm
  have aa := trio30 (into i id') (into j jd) (into x d.left) li lj lx edge
    (d.edge id' ix iy).symm (d.edge jd jx jy).symm
  have cc := trio30 (into i id') (into j jd) (into y d.right) li lj ly edge
    (d.symm.edge id' iy ix).symm (d.symm.edge jd jy jx).symm
  obtain ⟨v,vh,U,other,vo,vu,vb⟩ := forks30 p ms aa cc
    (by simp [ij,ix,jx]) (by simp [ij,iy,jy])
    (fun e => by have h : x ∈ ({i,j,y} : Finset V) := e ▸ (show x ∈ ({i,j,x} : Finset V) by simp)
                 simp [ix.symm,jx.symm,d.sep] at h)
    ⟨i,by simp⟩
  have wm : w ∉ insert z D := by
    intro h
    have wz := wt z (by rcases shape with rfl|rfl <;> simp)
    obtain ⟨wd,zw⟩ := And.intro ((mem_insert.mp h).resolve_left wz.ne) wz.symm
    have e : links G D z = {k,x,y} := by
      apply Eq.symm
      apply eq_of_subset_of_card_le (insert_subset km q)
      simp [link_card,dz,ko.1,ko.2,d.sep]
    have ww : w ∈ ({k,x,y} : Finset V) := e ▸ (show w ∈ links G D z from mem_filter.mpr ⟨wd,zw⟩)
    simp only [mem_insert,mem_singleton] at ww
    rcases shape with rfl | rfl
    · have wx := wt x (by simp)
      rcases ww with rfl|rfl|rfl
      · exact wo (by simp)
      · exact wo (by simp)
      exact d.symm.miss wx
    · have wy := wt y (by simp)
      rcases ww with rfl|rfl|rfl
      · exact wo (by simp)
      · exact d.miss wy
      exact wo (by simp)
  have vm : v ∉ insert z D := by
    intro h
    have vi := vu i (by rcases other with rfl|rfl <;> simp)
    have vd := (mem_insert.mp h).resolve_left (fun e => ni (e ▸ vi))
    have vx : v ≠ x := by
      intro eq
      rcases other with rfl|rfl
      · exact vo (by simp [eq])
      exact d.miss (eq ▸ vu y (by simp))
    have vy : v ≠ y := by
      intro eq
      rcases other with rfl|rfl
      · exact d.symm.miss (eq ▸ vu x (by simp))
      exact vo (by simp [eq])
    have zv : G.Adj z v := by
      by_contra bad
      rcases (miss v vd).mp bad with e|e <;> rcases other with rfl|rfl <;> exact vo (by simp [e])
    have h := run v vd
    rw [if_pos zv,d.center vd vx vy] at h
    have t : inside G M v = 6 := vb.deg v (mem_insert_self _ _)
    omega
  have si : T ⊆ insert z D := by
    rcases shape with rfl|rfl
    · exact insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem kd)
        (singleton_subset_iff.mpr (mem_insert_of_mem d.left)))
    exact insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem kd)
      (singleton_subset_iff.mpr (mem_insert_of_mem d.right)))
  have su : U ⊆ insert z D := by
    rcases other with rfl|rfl
    · exact insert_subset (mem_insert_of_mem id') (insert_subset (mem_insert_of_mem jd)
        (singleton_subset_iff.mpr (mem_insert_of_mem d.left)))
    exact insert_subset (mem_insert_of_mem id') (insert_subset (mem_insert_of_mem jd)
      (singleton_subset_iff.mpr (mem_insert_of_mem d.right)))
  refine b.bridge p s bc wh wm (wb.deg w (mem_insert_self _ _)) si ?_ wt su ?_ ?_ vb vm vu
  · rcases shape with rfl|rfl <;> simp [zk.ne,zx.ne,zy.ne,ko.1,ko.2]
  · rcases other with rfl|rfl <;> simp [ij,ix,iy,jx,jy]
  have zi : z ≠ i := fun e => zo (e.symm ▸ id')
  have zj : z ≠ j := fun e => zo (e.symm ▸ jd)
  have sub : T ∩ U ⊆ ({x} : Finset V) ∨ T ∩ U ⊆ ({y} : Finset V) := by
    have zn : z ∉ U := by rcases other with rfl|rfl <;> simp [zi,zj,zx.ne,zy.ne]
    have kn : k ∉ U := by rcases other with rfl|rfl <;> simp [ki,kj,ko.1,ko.2]
    rcases shape with rfl|rfl
    · left
      intro a h
      obtain ⟨at',au⟩ := mem_inter.mp h
      exact (mem_insert.mp ((mem_insert.mp at').resolve_left (fun e => zn (e ▸ au)))).resolve_left
        (fun e => kn (e ▸ au))
    right
    intro a h
    obtain ⟨at',au⟩ := mem_inter.mp h
    exact (mem_insert.mp ((mem_insert.mp at').resolve_left (fun e => zn (e ▸ au)))).resolve_left
      (fun e => kn (e ▸ au))
  rcases sub with h|h <;> simpa using card_le_card h

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B D C : Finset V} {x y z i j r : V}
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B D C : Finset V} {x y z i j r : V}
lemma size30 {R : Finset V} (iR : i ∈ R) (jR : j ∈ R) (ij : i ≠ j)
    (xi : G.Adj x i) (xj : G.Adj x j) : 2 ≤ inside G R x := by
  have h : ({i,j} : Finset V) ⊆ links G R x :=
    insert_subset (mem_filter.mpr ⟨iR,xi⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨jR,xj⟩))
  have := card_le_card h
  simpa [link_card,ij] using this

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B D C : Finset V} {x y z i j r : V}
lemma sizeThree30 {R : Finset V} (iR : i ∈ R) (jR : j ∈ R) (yR : y ∈ R)
    (ij : i ≠ j) (iy : i ≠ y) (jy : j ≠ y)
    (xi : G.Adj x i) (xj : G.Adj x j) (xy : G.Adj x y) : 3 ≤ inside G R x := by
  have h : ({i,j,y} : Finset V) ⊆ links G R x :=
    insert_subset (mem_filter.mpr ⟨iR,xi⟩) (insert_subset (mem_filter.mpr ⟨jR,xj⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨yR,xy⟩)))
  have := card_le_card h
  simpa [link_card,ij,iy,jy] using this

end
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H L Q : Finset V} {z : V}
lemma Even30.thin (p : Even30 G A) (s : Level G A H 3)
    (sub : L ⊆ H) (lc : L.card = 7) (le : twice G L = 28)
    (lf : across G L Hᶜ = 15)
    (qf : Q ⊆ Hᶜ) (qc : Q.card = 4)
    (re : twice G (Hᶜ \ Q) + 12 = 6*(Hᶜ \ Q).card) (qe : 8 < twice G Q) :
    twice G Q = 10 ∧ across G L Q = 8 ∧
    (L ∪ Q).card = 11 ∧ twice G (L ∪ Q) = 54 ∧
    (L ∪ (Hᶜ \ Q)).card = A.card ∧ twice G (L ∪ (Hᶜ \ Q)) = twice G A := by
  have sep : Disjoint L Hᶜ := disjoint_left.mpr fun _ h u => mem_compl.mp u (sub h)
  have m := Disjoint.mono_right qf sep
  have d := Disjoint.mono_right (show Hᶜ \ Q ⊆ Hᶜ from sdiff_subset) sep
  have n := p.ac
  have ae := p.ae
  have fc := (p.other s).1
  have c := card_sdiff_of_subset qf
  have k : (L ∪ Q).card = 11 := by rw [card_union_of_disjoint m,lc,qc]
  have b : (L ∪ (Hᶜ \ Q)).card = A.card := by rw [card_union_of_disjoint d];omega
  have u := p.b.top 0 (by decide) _ (show (L ∪ (Hᶜ \ Q)).card = A.card + 0 from b)
  have v := p.cap (D:=L ∪ Q) (by omega) (by omega)
  have := twice_union G m
  have := twice_union G d
  have := across_diff G qf L
  obtain ⟨x,hx⟩ := twice_even G Q
  omega

lemma Even30.swapLeaf (p : Even30 G A) (s : Level G A H 3)
    (sub : L ⊆ H) (lc : L.card = 8) (le : twice G L = 34)
    (lf : across G L Hᶜ = 17)
    (qf : Q ⊆ Hᶜ) (qc : Q.card = 4)
    (re : twice G (Hᶜ \ Q) + 12 = 6*(Hᶜ \ Q).card) (qe : 8 < twice G Q)
    (zl : z ∈ L) (dz : inside G L z = 3) (zf : inside G Hᶜ z = 2)
    (zq : inside G Q z = 0) :
    across G L Q = 8 ∧
      ∀ u ∈ L, inside G Q u + 5 ≤ inside G L u + inside G Hᶜ u := by
  obtain ⟨c,e⟩ := delete_data G zl
  have g := sum_erase_add L (inside G Hᶜ) zl
  change across G (L.erase z) Hᶜ + _ = across G L Hᶜ at g
  obtain ⟨_,a,_,_,_,_⟩ := p.thin s ((erase_subset z L).trans sub) (by omega)
    (by omega) (by omega) qf qc re qe
  have q := sum_erase_add L (inside G Q) zl
  change across G (L.erase z) Q + _ = across G L Q at q
  have d : Disjoint L (Hᶜ \ Q) := disjoint_left.mpr fun _ h u =>
    mem_compl.mp (mem_sdiff.mp u).1 (sub h)
  have ae := p.ae
  have fc := (p.other s).1
  have u := card_sdiff_of_subset qf
  have k := across_diff G qf L
  have lev : Level G A (L ∪ (Hᶜ \ Q)) 1 := by
    constructor
    · rw [card_union_of_disjoint d];omega
    rw [twice_union G d];omega
  refine ⟨by omega,fun i hi => ?_⟩
  have := Level.strong_deg G p.b lev (by decide) i (mem_union_left _ hi)
  rw [add30 G d] at this
  rw [inside_split G qf]
  omega

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D Q L M : Finset V} {x y r i j z w : V}
lemma Even30.trade (p : Even30 G A) (c : M.card = A.card) (e : twice G M = twice G A)
    (zm : z ∈ M) (wo : w ∉ M) :
    inside G M w ≤ inside G M z + (if G.Adj z w then 1 else 0) := by
  have sub : z ∈ insert w M := mem_insert_of_mem zm
  obtain ⟨u,v⟩ := delete_data G sub
  have d := card_insert_of_notMem wo
  have := p.b.top 0 (by decide) ((insert w M).erase z) (by omega)
  rw [twice_insert G wo,insert30 G wo] at v
  simp only [G.adj_comm w z] at v
  omega

lemma Even30.over (p : Even30 G A) (s : Level G A H 3)
    (sub : L ⊆ H) (lc : L.card = 7) (le : twice G L = 28)
    (lf : across G L Hᶜ = 15)
    (qf : Q ⊆ Hᶜ) (qc : Q.card = 4)
    (re : twice G (Hᶜ \ Q) + 12 = 6*(Hᶜ \ Q).card) (qe : 8 < twice G Q)
    (sz : A.card = 11) (zf : inside G Hᶜ z = 2) (zl : z ∈ L) (dz : inside G L z = 3) (zq : inside G Q z = 0)
    (il : i ∈ L) (jl : j ∈ L) (ij : i ≠ j)
    (di : inside G L i = 5) (dj : inside G L j = 5)
    (ix : inside G Hᶜ i = 2) (jx : inside G Hᶜ j = 2)
    (iq : inside G Q i = 0) (jq : inside G Q j = 0)
    (wh : w ∈ H) (wo : w ∉ L) (wt : inside G (H \ L) w = 3) (wl : 6 ≤ inside G H w) :
    G.Adj z w ∧ inside G H w = 6 ∧ inside G (L ∪ (Hᶜ \ Q)) w = 4 := by
  let R := Hᶜ \ Q
  let Z := L ∪ R
  let M := L ∪ Q
  have ae := p.ae
  obtain ⟨_,a,mc,me,zc,ze⟩ := p.thin s sub lc le lf qf qc re qe
  have sep : Disjoint L Hᶜ := disjoint_left.mpr fun _ h u => mem_compl.mp u (sub h)
  have m := Disjoint.mono_right qf sep
  have d := Disjoint.mono_right (show R ⊆ Hᶜ from sdiff_subset) sep
  have wm : w ∉ M := fun h => mem_compl.mp (qf ((mem_union.mp h).resolve_left wo)) wh
  have wz : w ∉ Z := fun h =>
    mem_compl.mp (mem_sdiff.mp ((mem_union.mp h).resolve_left wo)).1 wh
  change M.card = _ at mc
  change twice G M = _ at me
  have e := p.trade (M:=M) (by omega) (by omega) (mem_union_left _ zl) wm
  have g := inside_split G sub w
  have b := inside_add G p.eight w H
  have h := inside_split G qf w
  rw [add30 G m,add30 G m,dz,zq] at e
  change inside G Hᶜ w = inside G R w + _ at h
  have k : inside G M w ≤ 4 := by rw [add30 G m];split at e <;> omega
  have cap : inside G Z w ≤ 4 := by
    by_contra! bad
    have c := card_insert_of_notMem wz
    change Z.card = _ at zc
    change twice G Z = _ at ze
    have lim := p.b.top 1 (by decide) (insert w Z) (by omega)
    rw [twice_insert G wz] at lim
    have t : Level G A (insert w Z) 1 := ⟨by omega,by rw [twice_insert G wz];omega⟩
    have i7 : 7 ≤ inside G (insert w Z) i := by
      rw [insert30 G wz,add30 G d]
      have := inside_split G qf i
      unfold R;omega
    have j7 : 7 ≤ inside G (insert w Z) j := by
      rw [insert30 G wz,add30 G d]
      have := inside_split G qf j
      unfold R;omega
    have ci := card_erase_of_mem il
    have jm : j ∈ L.erase i := mem_erase.mpr ⟨ij.symm,jl⟩
    have cj := card_erase_of_mem jm
    have zm : z ∈ (L.erase i).erase j := mem_erase.mpr
      ⟨fun d => by subst z;omega,mem_erase.mpr ⟨fun d => by subst z;omega,zl⟩⟩
    have ck := card_erase_of_mem zm
    have l5 := sum_le_sum (s:=((L.erase i).erase j).erase z) (f:=fun _ => 5) (g:=inside G (insert w Z))
      fun u hu => Level.strong_deg G p.b t (by decide) u
        (mem_insert_of_mem (mem_union_left _ (mem_erase.mp (mem_erase.mp (mem_erase.mp hu).2).2).2))
    rw [sum_const,smul_eq_mul] at l5
    have k5 := sum_erase_add ((L.erase i).erase j) (inside G (insert w Z)) zm
    have y := across_diff G qf L
    change across G L Hᶜ = _ + across G L R at y
    rw [add30 G d] at bad lim
    have z7 : 5 + (if G.Adj z w then 1 else 0) ≤ inside G (insert w Z) z := by
      rw [insert30 G wz,add30 G d]
      simp only [G.adj_comm w z]
      have := inside_split G qf z
      unfold R;omega
    have i5 := sum_erase_add L (inside G (insert w Z)) il
    have j5 := sum_erase_add (L.erase i) (inside G (insert w Z)) jm
    have z5 : 39 + (if G.Adj z w then 1 else 0) ≤ across G L (insert w Z) := by unfold across;omega
    rw [across_sym] at z5
    unfold across at z5
    rw [sum_insert wz] at z5
    change 39 + (if G.Adj z w then 1 else 0) ≤ inside G L w + across G Z L at z5
    rw [across_sym G Z,across_union G d] at z5
    change 39 + (if G.Adj z w then 1 else 0) ≤ inside G L w + (twice G L + across G L R) at z5
    split_ifs at z5 e <;> omega
  rw [add30 G d] at cap
  change _ ∧ _ ∧ inside G Z w = _
  rw [add30 G d]
  split at e <;> first | exact ⟨by assumption,by omega,by omega⟩ | omega

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D : Finset V} {x y r i j z w : V}
lemma Zero30.baseTerm (d : Zero30 G H D x y r) (p : Even30 G A) (s : Level G A H 3)
    (zo : z ∉ insert r D) (zh : z ∈ H) (dz : inside G (H \ insert r D) z = 3) :
    3 ≤ inside G (insert r D) z ∧ inside G H z = 3 + inside G (insert r D) z := by
  have zr : z ≠ r := fun e => zo (mem_insert.mpr (.inl e))
  have c := d.pair.size
  have l := d.pair.light
  have lo := Level.strong_deg G p.b s (by decide) z zh
  have eq := inside_split G (insert_subset (mem_filter.mp d.root).1 l.sub) z
  rw [dz] at eq
  have high : inside G H z ≠ 5 := by
    intro e
    have q : z ∈ roots G H := mem_filter.mpr ⟨zh,e⟩
    rw [insert30 G d.out,if_neg (level_indep G p.b s (by decide) d.root q)] at eq
    obtain ⟨zx,_⟩ := d.pair.children p s q (by omega)
    exact zr (leaf_unique G p.b s q d.root (l.sub d.pair.left) (l.deg _ d.pair.left) zx d.left)
  exact ⟨by omega,eq⟩

lemma Zero30.trigger (d : Zero30 G H D x y r) (p : Even30 G A) (s : Level G A H 3)
    (zo : z ∈ H \ D) (dz : inside G H z = 6) (zd : inside G D z = 2) (rz : G.Adj r z) :
    ∃ u ∈ Hᶜ, 4 ≤ inside G (insert r D) u := by
  obtain ⟨i,hi,j,hj,ij,ix,jx,t⟩ := d.sign p s zo dz zd rz
  obtain ⟨Q,qf,_,_,miss,u,uq,du⟩ := t.peel p s 1 (by decide) (by decide)
  have uf := qf uq
  have b := insert_subset (mem_filter.mp d.root).1 d.pair.light.sub
  have o : u ∉ insert r D := fun h => mem_compl.mp uf (b h)
  have f := d.flip p
  have lev := d.turn p s
  have uh := mem_union_left (insert r D) uf
  have eq : (Hᶜ ∪ insert r D) \ insert r D = Hᶜ := by
    ext w
    simp only [mem_sdiff,mem_union,mem_compl]
    have m := @b w
    tauto
  obtain ⟨lo,m⟩ := f.baseTerm p lev o uh (by rw [eq,du])
  refine ⟨u,uf,?_⟩
  by_contra! bad
  have light : inside G (Hᶜ ∪ insert r D) u = 6 := by omega
  have no : ∀ a ∈ ({i,j,z} : Finset V), ¬ G.Adj u a := by
    intro a h ua
    have l := miss a h
    exact (Nat.ne_of_gt ((inside_pos G).mpr ⟨u,uq,ua.symm⟩)) l
  have off : u ∉ D := fun h => o (mem_insert_of_mem h)
  rw [insert30 G d.out] at lo
  have high : 2 ≤ inside G D u := by split at lo <;> omega
  by_cases a : G.Adj r u
  · have nx := p.no_sib lev f.root uh (f.pair.light.sub f.pair.left)
      light (f.pair.light.deg _ f.pair.left) a f.left
    have ny := p.no_sib lev f.root uh (f.pair.light.sub f.pair.right)
      light (f.pair.light.deg _ f.pair.right) a f.right
    have sub : links G D u ⊆ (((D.erase y).erase i).erase j).erase x := by
      intro w hw
      obtain ⟨wd,uw⟩ := mem_filter.mp hw
      exact mem_erase.mpr ⟨fun h => nx (h ▸ uw),mem_erase.mpr
        ⟨fun h => no j (by simp) (h ▸ uw),mem_erase.mpr
          ⟨fun h => no i (by simp) (h ▸ uw),mem_erase.mpr ⟨fun h => ny (h ▸ uw),wd⟩⟩⟩⟩
    have := card_le_card sub
    rw [link_card,card_erase_of_mem (mem_erase.mpr ⟨jx.symm,mem_erase.mpr
      ⟨ix.symm,mem_erase.mpr ⟨d.pair.sep,d.pair.left⟩⟩⟩),card_erase_of_mem
      (mem_erase.mpr ⟨ij.symm,hj⟩),card_erase_of_mem hi,card_erase_of_mem d.pair.right,d.pair.size] at this
    omega
  rw [insert30 G d.out,if_neg a] at bad
  rw [if_neg a] at lo
  have k := f.pair.light.join uh off light (by omega)
  have sub : links G D u ⊆ (D.erase i).erase j := by
    intro w hw
    obtain ⟨wd,uw⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨fun h => no j (by simp) (h ▸ uw),
      mem_erase.mpr ⟨fun h => no i (by simp) (h ▸ uw),wd⟩⟩
  have same := eq_of_subset_of_card_le sub (by
    rw [link_card,card_erase_of_mem (mem_erase.mpr ⟨ij.symm,(mem_erase.mp hj).2⟩),
      card_erase_of_mem (mem_erase.mp hi).2,d.pair.size];omega)
  apply f.pair.lacks p lev off k
  · exact (mem_filter.mp (same.symm ▸ (mem_erase.mpr ⟨jx.symm,mem_erase.mpr
      ⟨ix.symm,d.pair.left⟩⟩ : x ∈ (D.erase i).erase j) : x ∈ links G D u)).2
  exact (mem_filter.mp (same.symm ▸ (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,mem_erase.mpr
    ⟨(mem_erase.mp hi).1.symm,d.pair.right⟩⟩ : y ∈ (D.erase i).erase j) : y ∈ links G D u)).2

lemma Zero30.threeTerm (d : Zero30 G H D x y r) (p : Even30 G A) (s : Level G A H 3)
    (zo : z ∈ H \ D) (dz : inside G H z = 6) (zd : inside G D z = 2) (rz : G.Adj r z)
    (wf : w ∈ Hᶜ) (dw : inside G Hᶜ w = 3) : 3 ≤ inside G D w := by
  by_contra! bad
  have b := insert_subset (mem_filter.mp d.root).1 d.pair.light.sub
  have o : w ∉ insert r D := fun h => mem_compl.mp wf (b h)
  have f := d.flip p
  have lev := d.turn p s
  have wh := mem_union_left (insert r D) wf
  have eq : (Hᶜ ∪ insert r D) \ insert r D = Hᶜ := by
    ext g
    simp only [mem_sdiff,mem_union,mem_compl]
    have m := @b g
    tauto
  obtain ⟨lo,m⟩ := f.baseTerm p lev o wh (by rw [eq,dw])
  rw [insert30 G d.out] at lo m
  have rw' : G.Adj r w := by by_contra miss;rw [if_neg miss] at lo;omega
  rw [if_pos rw'] at lo m
  obtain ⟨u,uf,du⟩ := d.trigger p s zo dz zd rz
  obtain ⟨v,vf,dv⟩ := f.trigger p lev (mem_sdiff.mpr ⟨wh,fun h => o (mem_insert_of_mem h)⟩)
    (by omega) (by omega) rw'
  have vo : v ∉ insert r D := fun h => mem_compl.mp vf (mem_union_right _ h)
  have uo : u ∉ insert r D := fun h => mem_compl.mp uf (b h)
  have vu : v ≠ u := fun e => mem_compl.mp vf (mem_union_left _ (e.symm ▸ uf))
  have no : v ∉ insert u (insert r D) := by simp [vo,vu]
  have c : (insert v (insert u (insert r D))).card = 8 := by
    rw [card_insert_of_notMem no,card_insert_of_notMem uo,card_insert_of_notMem d.out,d.pair.size]
  have ac := p.ac
  have a := p.cap (D:=insert v (insert u (insert r D))) (by omega) (by omega)
  rw [twice_insert G no,twice_insert G uo,twice_insert G d.out,d.deg] at a
  have l := d.pair.light.mass
  rw [d.pair.size] at l
  have := inside_mono G (subset_insert u (insert r D)) v
  omega

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
structure Soft30 (A H D Q : Finset V) (x y r z w i j : V) : Prop where
  p : Even30 G A
  lev : Level G A H 3
  b : Zero30 G H D x y r
  iD : i ∈ D
  jD : j ∈ D
  di : inside G D i = 4
  dj : inside G D j = 4
  ne : i ≠ j
  zD : z ∈ H \ D
  dz : inside G H z = 6
  zd : inside G D z = 2
  rz : G.Adj r z
  tri : Open30 G H {i,j,z}
  qf : Q ⊆ Hᶜ
  iq : inside G Q i = 0
  jq : inside G Q j = 0
  all : across G D Q = 6
  wh : w ∈ H
  wo : w ∉ insert z (insert r D)
  dw : inside G H w = 6
  wd : inside G D w = 2
  zw : G.Adj z w
  rw : ¬ G.Adj r w

variable {G} {A H D Q : Finset V} {x y r z w i j u v : V}
abbrev Pod30 (D : Finset V) (r z w : V) := insert w (insert z (insert r D))

lemma Soft30.pack (a : Soft30 G A H D Q x y r z w i j) :
    Pod30 D r z w ⊆ H ∧ (Pod30 D r z w).card = 8 ∧
    twice G (H \ Pod30 D r z w) + 12 = 6*(H \ Pod30 D r z w).card := by
  have zo : z ∉ insert r D := by simp [a.rz.ne.symm,(mem_sdiff.mp a.zD).2]
  have b := a.b
  have l := b.pair.light
  have c := b.pair.size
  have sub : Pod30 D r z w ⊆ H := insert_subset a.wh (insert_subset
    (mem_sdiff.mp a.zD).1 (insert_subset (mem_filter.mp b.root).1 l.sub))
  have card : (Pod30 D r z w).card = 8 := by
    rw [Pod30,card_insert_of_notMem a.wo,card_insert_of_notMem zo,card_insert_of_notMem b.out,c]
  have pe : twice G (Pod30 D r z w) = 34 := by
    rw [Pod30,twice_insert G a.wo,twice_insert G zo,twice_insert G b.out,
      insert30 G zo,insert30 G b.out,insert30 G b.out,b.deg,if_pos a.rz,if_pos a.zw,
      if_neg a.rw,a.zd,a.wd]
    have := l.mass
    omega
  have ph : across G (Pod30 D r z w) H = 47 := by
    have d : across G D H = D.card * 6 := ten_uniform l.deg
    unfold Pod30 across
    rw [sum_insert a.wo,sum_insert zo,sum_insert b.out,a.dw,a.dz,(mem_filter.mp b.root).2]
    unfold across at d
    omega
  have n := a.p.ae
  have m := a.lev.edges
  have h := a.lev.size
  have f := twice_diff G sub
  exact ⟨sub,card,by rw [card_sdiff_of_subset sub];omega⟩

lemma Soft30.lo (a : Soft30 G A H D Q x y r z w i j)
    (hu : u ∈ H \ Pod30 D r z w) :
    3 + inside G (Pod30 D r z w) u ≤ inside G H u := by
  obtain ⟨sub,c,e⟩ := a.pack
  have n := a.p.ac
  have s := a.lev.size
  have g := card_sdiff_of_subset sub
  obtain ⟨dc,de⟩ := delete_data G hu
  have cap := a.p.cap (D:=(H \ Pod30 D r z w).erase u) (by omega) (by omega)
  have := inside_split G sub u
  omega

lemma Soft30.indep (a : Soft30 G A H D Q x y r z w i j)
    (hu : u ∈ H \ Pod30 D r z w) (hv : v ∈ H \ Pod30 D r z w)
    (du : inside G H u = 6) (dv : inside G H v = 6)
    (pu : 3 ≤ inside G (Pod30 D r z w) u)
    (pv : 3 ≤ inside G (Pod30 D r z w) v) : ¬ G.Adj u v := by
  intro uv
  obtain ⟨sub,c,e⟩ := a.pack
  have n := a.p.ac
  have s := a.lev.size
  have g := card_sdiff_of_subset sub
  obtain ⟨dc,de⟩ := delete_data G hu
  obtain ⟨fc,fe⟩ := delete_data G (mem_erase.mpr ⟨uv.ne.symm,hv⟩ :
    v ∈ (H \ Pod30 D r z w).erase u)
  have cap := twice_cap G (((H \ Pod30 D r z w).erase u).erase v)
  by_cases big : 12 ≤ A.card
  · have b := a.p.cap (D:=((H \ Pod30 D r z w).erase u).erase v) (by omega) (by omega)
    have h := inside_erase G hu v
    rw [if_pos uv] at h
    have := inside_split G sub u
    have := inside_split G sub v
    omega
  rw [show (((H \ Pod30 D r z w).erase u).erase v).card = 4 by omega] at cap
  have h := inside_erase G hu v
  rw [if_pos uv] at h
  have := inside_split G sub u
  have := inside_split G sub v
  omega

lemma Soft30.direct (a : Soft30 G A H D Q x y r z w i j)
    (ud : u ∈ D) (du : inside G D u = 4) (zu : G.Adj z u) : ¬ G.Adj w u := by
  intro wu
  have b := a.b.pair.light
  have h := b.sub ud
  have d := b.deg _ ud
  have l := trio30 (mem_sdiff.mp a.zD).1 a.wh h a.dz a.dw d a.zw zu wu
  have n : ({z,w,u} : Finset V) ≠ {i,j,z} := by
    intro e
    have h : w ∈ ({i,j,z} : Finset V) := e ▸ (show w ∈ ({z,w,u} : Finset V) by simp)
    exact a.wo (by
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact mem_insert_of_mem (mem_insert_of_mem a.iD)
      · exact mem_insert_of_mem (mem_insert_of_mem a.jD)
      exact mem_insert_self _ _)
  rcases closed30 l (by simp [a.zw.ne,zu.ne,wu.ne]) with o|⟨v,hv,adj,k⟩
  · exact disjoint_left.mp (o.sep a.tri a.p a.lev n) (mem_insert_self _ _) (by simp)
  obtain ⟨vh,vo⟩ := mem_sdiff.mp hv
  simp only [mem_insert,mem_singleton,not_or] at vo
  have vd : v ∈ D := saturated30 b.sub (by rw [d,du])
    a.zD (mem_sdiff.mpr ⟨a.wh,fun g => a.wo (mem_insert_of_mem (mem_insert_of_mem g))⟩)
    a.zw.ne.symm zu.symm wu.symm vh (adj _ (by simp)) vo.1 vo.2.1
  have vz := adj z (by simp)
  have same : ({u,v} : Finset V) = links G D z := by
    apply eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨ud,zu⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨vd,vz.symm⟩)))
    change (links G D z).card ≤ _
    rw [link_card,a.zd]
    simp [Ne.symm vo.2.2]
  have h' : ({i,j,z} : Finset V) ⊆ links G H w := by
    intro k hk
    refine mem_filter.mpr ⟨a.tri.light.sub hk,?_⟩
    by_cases kz : k = z
    · exact kz.symm ▸ a.zw.symm
    have zk := thirty_clique G a.tri.size (fun _ g => (a.tri.deg _ g).ge)
      (show z ∈ ({i,j,z} : Finset V) by simp) hk kz
    have kd : k ∈ D := by
      simp [kz] at hk
      rcases hk with rfl|rfl
      · exact a.iD
      exact a.jD
    have e : k ∈ ({u,v} : Finset V) := same.symm ▸ (show k ∈ links G D z from mem_filter.mpr ⟨kd,zk⟩)
    rcases mem_insert.mp e with rfl|e
    · exact wu
    rw [mem_singleton.mp e]
    exact (adj w (by simp)).symm
  have sub : ({i,j,z} : Finset V) ⊆ links G {i,j,z} w :=
    fun _ h => mem_filter.mpr ⟨h,(mem_filter.mp (h' h)).2⟩
  have := card_le_card sub
  rw [a.tri.size,link_card] at this
  have := a.tri.free w a.wh a.dw
  omega

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D Q : Finset V} {x y r z w i j u v : V}
lemma trap11 (p : Even30 G A) (s : Level G A H 3)
    (ds : D ⊆ H) (hi : inside G H i = 6) (hj : inside G H j = 6) (id' : i ∈ D) (jd : j ∈ D) (ij : G.Adj i j)
    (di : inside G D i = 4) (dj : inside G D j = 4)
    (zo : z ∈ H \ D) (vo : v ∈ H \ D)
    (iz : G.Adj i z) (iv : G.Adj i v) (jz : G.Adj j z) (jv : G.Adj j v)
    (zv : G.Adj z v) (dz : inside G D z = 2) (dv : inside G D v = 2)
    (k : Bright30 G H {v,i,j,z}) : False := by
  have kc : ({v,i,j,z} : Finset V).card = 4 := by
    simp [iv.ne.symm,jv.ne.symm,zv.ne.symm,ij.ne,iz.ne,jz.ne]
  obtain ⟨w,hw,dw,_⟩ := k.grow p s kc
  obtain ⟨wh,wo⟩ := mem_sdiff.mp hw
  simp only [mem_insert,mem_singleton,not_or] at wo
  have t : G.Adj w i ∨ G.Adj w j := by
    by_contra! no
    simp [inside,-sum_boole,iv.ne.symm,jv.ne.symm,zv.ne.symm,ij.ne,iz.ne,jz.ne,no.1,no.2] at dw
    split_ifs at dw <;> omega
  have wd : w ∈ D := by
    rcases t with a|a
    · exact saturated30 ds (by rw [di,hi]) zo vo zv.ne.symm iz iv wh a wo.2.2.2 wo.1
    exact saturated30 ds (by rw [dj,hj]) zo vo zv.ne.symm jz jv wh a wo.2.2.2 wo.1
  have deny : ∀ u, inside G D u = 2 → G.Adj i u → G.Adj j u → ¬ G.Adj w u := by
    intro u du iu ju wu
    exact wo.2.2.1 (card_two_unique (S:=links G D u) (by rw [link_card,du])
      (mem_filter.mpr ⟨id',iu.symm⟩) (mem_filter.mpr ⟨wd,wu.symm⟩) wo.2.1
      (mem_filter.mpr ⟨jd,ju.symm⟩) ij.ne.symm)
  simp [inside,-sum_boole,iv.ne.symm,jv.ne.symm,zv.ne.symm,ij.ne,iz.ne,jz.ne,
    deny _ dz iz jz, deny _ dv iv jv] at dw
  split_ifs at dw <;> omega

lemma Soft30.notZ (a : Soft30 G A H D Q x y r z w i j) (ud : u ∈ D)
    (wu : G.Adj w u) : ¬ G.Adj z u := by
  intro zu
  have b := a.b.pair.light
  have zz := (mem_sdiff.mp a.zD).1
  have no : ¬ G.Adj r u := fun g => a.p.no_sib a.lev a.b.root zz (b.sub ud)
    a.dz (b.deg _ ud) a.rz g zu
  have d := a.b.pair.center ud (fun e => no (e.symm ▸ a.b.left)) (fun e => no (e.symm ▸ a.b.right))
  exact a.direct ud d zu wu

lemma Soft30.full (a : Soft30 G A H D Q x y r z w i j)
    (ud : u ∈ D) (wu : G.Adj w u) (tf : v ∈ Hᶜ) (dt : inside G Hᶜ v = 3) : G.Adj u v := by
  have h := a.b.threeTerm a.p a.lev a.zD a.dz a.zd a.rz tf dt
  have vq : v ∈ Q := by
    by_contra no
    have jm := mem_erase.mpr ⟨a.ne.symm,a.jD⟩
    have sub : (D.erase i).erase j ⊆ D := (erase_subset _ _).trans (erase_subset _ _)
    have upper : ∀ z ∈ (D.erase i).erase j, inside G (insert v Q) z ≤ 2 :=
      fun _ h => (inside_mono G (insert_subset tf a.qf) _).trans
        (a.b.pair.light.ext a.p (sub h)).le
    have u := ten_sum upper
    rw [card_erase_of_mem jm,card_erase_of_mem a.iD,a.b.pair.size] at u
    have e := sum_erase_add D (inside G (insert v Q)) a.iD
    have f := sum_erase_add (D.erase i) (inside G (insert v Q)) jm
    rw [insert30 G no,a.iq] at e
    rw [insert30 G no,a.jq] at f
    have lim : across G D (insert v Q) ≤ 8 := by unfold across;split_ifs at e f <;> omega
    rw [across_sym] at lim
    unfold across at lim
    rw [sum_insert no] at lim
    have t := a.all
    rw [across_sym] at t
    unfold across at t
    omega
  have miss : ∀ g, inside G Q g = 0 → ¬ G.Adj v g := by
    intro g hg vg
    exact (Nat.ne_of_gt ((inside_pos G).mpr ⟨v,vq,vg.symm⟩)) hg
  have sub : links G D v ⊆ (D.erase i).erase j := fun s hs =>
    mem_erase.mpr ⟨fun eq => miss j a.jq (eq ▸ (mem_filter.mp hs).2),
      mem_erase.mpr ⟨fun eq => miss i a.iq (eq ▸ (mem_filter.mp hs).2),(mem_filter.mp hs).1⟩⟩
  have e := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem (mem_erase.mpr ⟨a.ne.symm,a.jD⟩),card_erase_of_mem a.iD,
      a.b.pair.size,link_card];exact h)
  have h3 : z ∈ ({i,j,z} : Finset V) := by simp
  have ne : ∀ g ∈ ({i,j,z} : Finset V), u ≠ g := by
    intro g hg eq
    have hu : u ∈ ({i,j,z} : Finset V) := eq.symm ▸ hg
    exact a.notZ ud wu (thirty_clique G a.tri.size (fun _ k => (a.tri.deg _ k).ge)
      h3 hu (fun r => (mem_sdiff.mp a.zD).2 (r ▸ ud)))
  have uv : u ∈ links G D v := e.symm ▸ (show u ∈ (D.erase i).erase j from
    mem_erase.mpr ⟨ne _ (by simp),mem_erase.mpr ⟨ne _ (by simp),ud⟩⟩)
  exact (mem_filter.mp uv).2.symm

lemma Zero30.degree (d : Zero30 G H D x y r) (p : Even30 G A)
    (ud : u ∈ D) : inside G (insert r D) u = 4 := by
  have e := d.flip p
  have h := e.pair.light.deg _ ud
  have dis : Disjoint Hᶜ (insert r D) := disjoint_left.mpr fun _ q h =>
    mem_compl.mp q (insert_subset (mem_filter.mp d.root).1 d.pair.light.sub h)
  rw [add30 G dis,d.pair.light.ext p ud] at h
  omega

lemma Soft30.tips (a : Soft30 G A H D Q x y r z w i j)
    (ud : u ∈ D) (vd : v ∈ D) (wu : G.Adj w u) (wv : G.Adj w v) : ¬ G.Adj u v := by
  intro uv
  have b := a.b.pair.light
  have s := trio30 (b.sub ud) (b.sub vd) a.wh (b.deg _ ud) (b.deg _ vd) a.dw uv wu.symm wv.symm
  rcases closed30 s (by simp [uv.ne,wu.ne.symm,wv.ne.symm]) with o|⟨k,hk,adj,c⟩
  · obtain ⟨P,f,_,_,h,t,ht,d⟩ := o.peel a.p a.lev 1 (by decide) (by decide)
    have lim := h u (by simp)
    exact (Nat.ne_of_gt ((inside_pos G).mpr ⟨t,ht,a.full ud wu (f ht) d⟩)) lim
  obtain ⟨kh,ko⟩ := mem_sdiff.mp hk
  have ku := adj u (by simp)
  have kv := adj v (by simp)
  have kw := adj w (by simp)
  have kd : k ∉ D := by
    intro h
    have lim := sizeThree30 ud vd h uv.ne ku.ne.symm kv.ne.symm wu wv kw.symm
    have := a.wd
    omega
  have kr : k ≠ r := fun h => a.rw (h ▸ kw)
  have kz : k ≠ z := fun h => a.notZ ud wu (h ▸ ku)
  have kb : k ∉ insert r D := by simp [kr,kd]
  have ko' : k ∉ Pod30 D r z w := by simp [Pod30,kw.ne,kz,kr,kd]
  have low := a.lo (mem_sdiff.mpr ⟨kh,ko'⟩)
  have hi := c.deg _ (mem_insert_self _ _)
  have zo : z ∉ insert r D := by simp [a.rz.ne.symm,(mem_sdiff.mp a.zD).2]
  rw [Pod30,insert30 G a.wo,insert30 G zo,if_pos kw.symm] at low
  have lim := size30 (mem_insert_of_mem ud : u ∈ insert r D) (mem_insert_of_mem vd) uv.ne ku kv
  have wo : w ∉ insert r D := fun h => a.wo (mem_insert_of_mem h)
  apply trap11 a.p a.lev (insert_subset (mem_filter.mp a.b.root).1 b.sub) (b.deg _ ud)
    (b.deg _ vd) (mem_insert_of_mem ud) (mem_insert_of_mem vd) uv (a.b.degree a.p ud)
    (a.b.degree a.p vd) (mem_sdiff.mpr ⟨a.wh,wo⟩) (mem_sdiff.mpr ⟨kh,kb⟩) wu.symm ku.symm
    wv.symm kv.symm kw.symm _ _ c
  · rw [insert30 G a.b.out,if_neg a.rw,a.wd]
  omega

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D Q : Finset V} {x y r z w i j u v : V}
lemma Soft30.child (a : Soft30 G A H D Q x y r z w i j)
    (h : u ∈ links G (Pod30 D r z w) w) :
    u ∈ H ∧ inside G H u = 6 ∧ G.Adj r u := by
  obtain ⟨m,wu⟩ := mem_filter.mp h
  have m' := (mem_insert.mp m).resolve_left wu.ne.symm
  rcases mem_insert.mp m' with e|m'
  · subst u
    exact ⟨(mem_sdiff.mp a.zD).1,a.dz,a.rz⟩
  have ud := (mem_insert.mp m').resolve_left (fun e => a.rw (e ▸ wu.symm))
  have b := a.b.pair
  refine ⟨b.light.sub ud,b.light.deg _ ud,?_⟩
  by_contra no
  have d := b.center ud (fun e => no (e.symm ▸ a.b.left)) (fun e => no (e.symm ▸ a.b.right))
  obtain ⟨v,hv,t,ht,ne⟩ := two_in (S:=links G D w) (by rw [link_card,a.wd])
  have c := b.size
  have bad : ∀ v ∈ links G D w, v = u := by
    intro k hk
    by_contra h
    exact a.tips ud (mem_filter.mp hk).1 wu (mem_filter.mp hk).2 (all30 G ud (by omega)
      (mem_filter.mp hk).1 h)
  exact ne ((bad _ ht).trans (bad _ hv).symm)

lemma Soft30.outside (a : Soft30 G A H D Q x y r z w i j)
    (h : u ∈ links G (Pod30 D r z w) w) (vh : v ∈ H) (wv : G.Adj w v)
    (uv : G.Adj u v) : v ∈ links G (H \ Pod30 D r z w) w := by
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨vh,?_⟩,wv⟩
  intro vp
  obtain ⟨uh,du,ru⟩ := a.child h
  obtain ⟨_,dv,rv⟩ := a.child (mem_filter.mpr ⟨vp,wv⟩)
  exact a.p.no_sib a.lev a.b.root uh vh du dv ru rv uv

lemma Soft30.spawn (a : Soft30 G A H D Q x y r z w i j)
    (h : u ∈ links G (Pod30 D r z w) w) (g : v ∈ links G (Pod30 D r z w) w)
    (uv : u ≠ v) :
    ∃ t ∈ links G (H \ Pod30 D r z w) w, inside G (H.erase r) t = 6 ∧
      G.Adj u t ∧ G.Adj v t ∧ 3 ≤ inside G (Pod30 D r z w) t := by
  obtain ⟨uh,du,ru⟩ := a.child h
  obtain ⟨vh,dv,rv⟩ := a.child g
  have rh := (mem_filter.mp a.b.root).1
  have wu := (mem_filter.mp h).2
  have wv := (mem_filter.mp g).2
  have d := inside_erase G rh w
  rw [if_neg a.rw,a.dw] at d
  have n := a.p.n
  have ac := a.p.ac
  obtain ⟨t,ht,dt,ut,vt,wt⟩ := common_light G a.p.eight a.p.bad (by omega) a.p.b
    (down_level G a.lev a.b.root) (light_root G rh uh du ru) (light_root G rh vh dv rv)
    uv (mem_erase.mpr ⟨fun e => a.wo (by simp [e]),a.wh⟩) (by omega) wu.symm wv.symm
  exact ⟨t,a.outside h (mem_erase.mp ht).2 wt ut,dt,ut,vt,
    sizeThree30 (mem_filter.mp h).1 (mem_filter.mp g).1 (mem_insert_self _ _) uv wu.ne.symm
      wv.ne.symm ut.symm vt.symm wt.symm⟩

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D Q : Finset V} {x y r z w i j u v : V}
lemma Soft30.force (a : Soft30 G A H D Q x y r z w i j)
    (h : u ∈ links G (Pod30 D r z w) w) (g : v ∈ links G (Pod30 D r z w) w)
    (uv : u ≠ v) {t : V} (ht : t ∈ links G (H \ Pod30 D r z w) w)
    (dt : inside G (H.erase r) t = 6)
    (ut : G.Adj u t) (vt : G.Adj v t)
    (hi : ∀ k ∈ links G (H \ Pod30 D r z w) w, 3 ≤ inside G (Pod30 D r z w) k) :
    G.Adj r t := by
  by_contra no
  have e := inside_erase G (mem_filter.mp a.b.root).1 t
  rw [if_neg no,dt] at e
  obtain ⟨uh,du,_⟩ := a.child h
  obtain ⟨vh,dv,_⟩ := a.child g
  obtain ⟨to',wt⟩ := mem_filter.mp ht
  have th := (mem_sdiff.mp to').1
  have wu := (mem_filter.mp h).2
  have wv := (mem_filter.mp g).2
  have e₁ := trio30 a.wh th uh a.dw e du wt wu ut.symm
  have e₂ := trio30 a.wh th vh a.dw e dv wt wv vt.symm
  have sep : ({w,t,u} : Finset V) ≠ {w,t,v} := by
    intro eq
    have h : u ∈ ({w,t,v} : Finset V) := eq ▸ (show u ∈ ({w,t,u} : Finset V) by simp)
    simp [wu.ne.symm,ut.ne,uv] at h
  obtain ⟨k,kh,T,b,_,edges,c⟩ := forks30 a.p a.lev e₁ e₂
    (by simp [wt.ne,wu.ne,ut.ne.symm]) (by simp [wt.ne,wv.ne,vt.ne.symm]) sep ⟨w,by simp⟩
  have wk := (edges w (by rcases b with rfl|rfl <;> simp)).symm
  have kt := edges t (by rcases b with rfl|rfl <;> simp)
  have ko : k ∈ links G (H \ Pod30 D r z w) w := by
    rcases b with rfl|rfl
    · exact a.outside h kh wk (edges u (by simp)).symm
    exact a.outside g kh wk (edges v (by simp)).symm
  exact a.indep (mem_filter.mp ko).1 to' (c.deg _ (mem_insert_self _ _)) e (hi _ ko) (hi _ ht) kt

lemma Soft30.count (a : Soft30 G A H D Q x y r z w i j) :
    (links G (Pod30 D r z w) w).card = 3 ∧
    (links G (H \ Pod30 D r z w) w).card = 3 := by
  have zo : z ∉ insert r D := by simp [a.rz.ne.symm,(mem_sdiff.mp a.zD).2]
  have eq : inside G (Pod30 D r z w) w = 3 := by
    rw [Pod30,insert30 G a.wo,insert30 G zo,insert30 G a.b.out,if_pos a.zw,if_neg a.rw,a.wd]
    simp
  have s := inside_split G a.pack.1 w
  rw [a.dw,eq] at s
  rw [link_card,link_card]
  omega

lemma Soft30.avoid (a : Soft30 G A H D Q x y r z w i j)
    {t : V} (ht : t ∈ links G (H \ Pod30 D r z w) w)
    (dt : inside G (H.erase r) t = 6)
    (all : ∀ k ∈ links G (Pod30 D r z w) w, G.Adj k t) : False := by
  have rh := (mem_filter.mp a.b.root).1
  have rp : r ∈ Pod30 D r z w := by simp [Pod30]
  have wp : w ∈ Pod30 D r z w := by simp [Pod30]
  have wr : w ≠ r := fun e => a.wo (by simp [e])
  have ww := mem_erase.mpr ⟨wr,wp⟩
  have sub : links G (Pod30 D r z w) w ⊆ links G (((Pod30 D r z w).erase r).erase w) t := by
    intro k hk
    obtain ⟨kp,wk⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨wk.ne.symm,mem_erase.mpr
      ⟨fun e => a.rw (e ▸ wk.symm),kp⟩⟩,(all k hk).symm⟩
  have m := card_le_card sub
  rw [a.count.1,link_card] at m
  have l := a.lo (mem_filter.mp ht).1
  have e := inside_erase G rh t
  have f := inside_erase G rp t
  have g := inside_erase G ww t
  rw [if_pos (mem_filter.mp ht).2] at g
  omega

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D Q : Finset V} {x y r z w i j u v : V}
lemma Soft30.deny (a : Soft30 G A H D Q x y r z w i j) : False := by
  obtain ⟨b,c,d,bc,bd,cd,eq⟩ := card_eq_three.mp a.count.1
  have mb : b ∈ links G (Pod30 D r z w) w := by rw [eq];simp
  have mc : c ∈ links G (Pod30 D r z w) w := by rw [eq];simp
  have md : d ∈ links G (Pod30 D r z w) w := by rw [eq];simp
  obtain ⟨t,ht,et,bt,ct,gt⟩ := a.spawn mb mc bc
  obtain ⟨u,hu,eu,bu,du,gu⟩ := a.spawn mb md bd
  obtain ⟨v,hv,ev,cv,dv,gv⟩ := a.spawn mc md cd
  have nt : ¬ G.Adj d t := by
    intro dt
    apply a.avoid ht et
    rw [eq]
    simp [dt,bt,ct]
  have nu : ¬ G.Adj c u := by
    intro cu
    apply a.avoid hu eu
    rw [eq]
    simp [cu,bu,du]
  have tu : t ≠ u := fun e => nt (e.symm ▸ du)
  have tv : t ≠ v := fun e => nt (e.symm ▸ dv)
  have uv : u ≠ v := fun e => nu (e.symm ▸ cv)
  have full : ({t,u,v} : Finset V) = links G (H \ Pod30 D r z w) w := by
    apply eq_of_subset_of_card_le (insert_subset ht (insert_subset hu (singleton_subset_iff.mpr hv)))
    rw [a.count.2]
    simp [tu,tv,uv]
  have hi : ∀ k ∈ links G (H \ Pod30 D r z w) w, 3 ≤ inside G (Pod30 D r z w) k := by
    rw [← full]
    simp [gt,gu,gv]
  have rt := a.force mb mc bc ht et bt ct hi
  have ru := a.force mb md bd hu eu bu du hi
  have rv := a.force mc md cd hv ev cv dv hi
  have o := sizeThree30 (mem_filter.mp ht).1 (mem_filter.mp hu).1 (mem_filter.mp hv).1
    tu tv uv rt ru rv
  have l := sizeThree30 (mem_filter.mp mb).1 (mem_filter.mp mc).1 (mem_filter.mp md).1
    bc bd cd (a.child mb).2.2 (a.child mc).2.2 (a.child md).2.2
  have s := inside_split G a.pack.1 r
  rw [(mem_filter.mp a.b.root).2] at s
  omega

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D Q : Finset V} {x y r i j z w : V}
lemma Zero30.deny (d : Zero30 G H D x y r) (p : Even30 G A) (s : Level G A H 3)
    (size : 11 ≤ A.card)
    (zo : z ∈ H \ D) (dz : inside G H z = 6) (zd : inside G D z = 2) (rz : G.Adj r z) :
    False := by
  obtain ⟨i,hi,j,hj,ij,ix,jx,t⟩ := d.sign p s zo dz zd rz
  obtain ⟨Q,qf,qc,re,qt,term⟩ := t.peel p s 4 (by decide) (by decide)
  have iq := qt i (by simp)
  have jq := qt j (by simp)
  have zq := qt z (by simp)
  have mass := d.pair.avoid p s hi hj ij ix jx qf qc re iq jq term
  have dl := d.pair.light
  have bound : across G D Q ≤ 6 := by
    have iD := (mem_erase.mp hi).2
    have je : j ∈ D.erase i := mem_erase.mpr ⟨ij.symm,(mem_erase.mp hj).2⟩
    have b : ∀ u ∈ (D.erase i).erase j, inside G Q u ≤ 2 := fun u um =>
      (inside_mono G qf u).trans (dl.ext p (mem_erase.mp (mem_erase.mp um).2).2).le
    have a := ten_sum b
    rw [card_erase_of_mem je,card_erase_of_mem iD,d.pair.size] at a
    have := sum_erase_add (D.erase i) (inside G Q) je
    have := sum_erase_add D (inside G Q) iD
    unfold across
    omega
  have rh := (mem_filter.mp d.root).1
  have dr := (mem_filter.mp d.root).2
  have zh := (mem_sdiff.mp zo).1
  have zB : z ∉ insert r D := fun h => (mem_insert.mp h).elim rz.ne.symm (mem_sdiff.mp zo).2
  let L := insert z (insert r D)
  have ls : L ⊆ H := insert_subset zh (insert_subset rh dl.sub)
  have lc : L.card = 7 := by unfold L;rw [card_insert_of_notMem zB,card_insert_of_notMem d.out,d.pair.size]
  have le : twice G L = 28 := by
    unfold L
    rw [twice_insert G zB,twice_insert G d.out,d.deg,insert30 G d.out,if_pos rz,zd]
    have := dl.mass
    rw [d.pair.size] at this
    omega
  have lf : across G L Hᶜ = 15 := by
    have a : across G D Hᶜ = D.card * 2 := ten_uniform (fun _ h => dl.ext p h)
    have rf := inside_add G p.eight r H
    have zf := inside_add G p.eight z H
    unfold L across
    rw [sum_insert zB,sum_insert d.out]
    unfold across at a
    rw [d.pair.size] at a
    omega
  obtain ⟨c,e,u⟩ := p.residue (d.turn p s) (by decide)
  have eh := delete_data G (show z ∈ H \ insert r D from mem_sdiff.mpr ⟨zh,zB⟩)
  have uz : inside G (H \ insert r D) z = 3 := by
    have a := inside_split G (insert_subset rh dl.sub) z
    rw [insert30 G d.out,if_pos rz,zd] at a
    omega
  have eq : H \ L = (H \ insert r D).erase z := by ext; simp [L];tauto
  have wm : Weak G (H \ L) := fun h => u (strong_mono G h
    (sdiff_subset_sdiff Subset.rfl (subset_insert z _)))
  have ce : twice G (H \ L) + 12 = 6*(H \ L).card := by rw [eq];omega
  have cs : 4 ≤ (H \ L).card := by rw [card_sdiff_of_subset ls,s.size,lc];omega
  obtain ⟨w,whl,wt⟩ := weak_point G wm (card_pos.mp (by omega))
  have w3 : inside G (H \ L) w = 3 := le_antisymm (by omega) (color_min G cs ce wm whl)
  obtain ⟨wh,wo⟩ := mem_sdiff.mp whl
  have ws := inside_split G ls w
  have wz : w ≠ z := fun e => wo (e.symm ▸ mem_insert_self _ _)
  have wb : w ∉ insert r D := fun h => wo (mem_insert_of_mem h)
  have wd : w ∈ H \ D := mem_sdiff.mpr ⟨wh,fun h => wb (mem_insert_of_mem h)⟩
  have splitw : inside G L w = (if G.Adj z w then 1 else 0) +
      ((if G.Adj r w then 1 else 0) + inside G D w) := by
    unfold L
    rw [insert30 G zB,insert30 G d.out]
  have lo : 6 ≤ inside G H w := by
    have := Level.strong_deg G p.b s (by decide) _ wh
    by_contra! bad
    have wr : w ∈ roots G H := mem_filter.mpr ⟨wh,by omega⟩
    rw [if_neg (level_indep G p.b s (by decide) d.root wr),
        if_neg (show ¬ G.Adj z w from fun a =>
          wb (mem_insert.mpr (.inl (leaf_unique G p.b s wr d.root zh dz a.symm rz))))] at splitw
    obtain ⟨wx,_⟩ := d.pair.children p s wr (by omega)
    exact wb (mem_insert.mpr (.inl (leaf_unique G p.b s wr d.root (dl.sub d.pair.left)
      (dl.deg _ d.pair.left) wx d.left)))
  by_cases big : 12 ≤ A.card
  · let P := insert w L
    have pc : P.card = 8 := by unfold P;rw [card_insert_of_notMem wo,lc]
    have pe : twice G P = 28 + 2*inside G L w := by unfold P;rw [twice_insert G wo,le]
    have pf : across G P Hᶜ = inside G Hᶜ w + 15 := by
      unfold P across;rw [sum_insert wo];rw [← lf];rfl
    have whf := inside_add G p.eight w H
    unfold P at pe pf pc
    obtain ⟨m,eight,keep⟩ := p.swap s big (insert_subset wh ls) pc (by omega) (by omega) qf qc re mass
    have dw : inside G H w = 6 := by omega
    have miss : ¬ G.Adj r w := by
      intro rw
      have zw := p.no_sib s d.root zh wh dz dw rz rw
      rw [if_pos rw,if_neg zw] at splitw
      exact wz (d.unique p s wd dw (by omega) rw zo dz zd rz)
    have wq := keep w (mem_insert_self _ _)
    rw [insert30 G wo] at wq
    simp only [SimpleGraph.irrefl,if_false] at wq
    have rq := keep r (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
    unfold L at rq
    rw [insert30 G wo,if_neg (mt SimpleGraph.Adj.symm miss),insert30 G zB,if_pos rz.symm,
      insert30 G d.out,d.deg] at rq
    simp at rq
    have := inside_add G p.eight r H
    unfold L across at eight
    rw [sum_insert wo,sum_insert zB,sum_insert d.out] at eight
    unfold across at bound
    omega
  have small : A.card = 11 := by omega
  have iD := (mem_erase.mp hi).2
  have jD := (mem_erase.mp hj).2
  have di := d.pair.center iD ix (mem_erase.mp hi).1
  have dj := d.pair.center jD jx (mem_erase.mp hj).1
  have deg : ∀ u ∈ D, u ∈ ({i,j,z} : Finset V) → inside G D u = 4 → inside G L u = 5 := by
    intro u ud uh d4
    have zu := thirty_clique G t.size (fun _ h => (t.deg _ h).ge) (by simp : z ∈ ({i,j,z} : Finset V))
      uh (fun e => (mem_sdiff.mp zo).2 (e ▸ ud))
    have ru : ¬ G.Adj r u := fun h => p.no_sib s d.root zh (dl.sub ud) dz (dl.deg _ ud) rz h zu
    unfold L
    rw [insert30 G zB,insert30 G d.out,if_pos zu,if_neg ru,d4]
  have il : i ∈ L := mem_insert_of_mem (mem_insert_of_mem iD)
  have jl : j ∈ L := mem_insert_of_mem (mem_insert_of_mem jD)
  have dlz : inside G L z = 3 := by
    unfold L
    rw [insert30 G zB,insert30 G d.out,if_pos rz,zd]
    simp
  have zf := inside_add G p.eight z H
  obtain ⟨zw,dw,w4⟩ := p.over s ls lc le lf qf qc re mass small (by omega)
    (show z ∈ L from mem_insert_self _ _) dlz zq il jl ij (deg _ iD (by simp) di)
    (deg _ jD (by simp) dj) (dl.ext p iD) (dl.ext p jD) iq jq wh wo w3 lo
  have rw : ¬ G.Adj r w := fun h => p.no_sib s d.root zh wh dz dw rz h zw
  rw [if_pos zw,if_neg rw] at splitw
  obtain ⟨_,eight,_,_,zc,ze⟩ := p.thin s ls lc le lf qf qc re mass
  have rL : r ∈ L := by simp [L]
  have no : w ∉ L ∪ (Hᶜ \ Q) := fun h =>
    mem_compl.mp (mem_sdiff.mp ((mem_union.mp h).resolve_left wo)).1 wh
  have g := p.trade zc ze (mem_union_left _ rL) no
  have dis : Disjoint L (Hᶜ \ Q) := disjoint_left.mpr fun _ h u =>
    mem_compl.mp (mem_sdiff.mp u).1 (ls h)
  have rl : inside G L r = 3 := by
    unfold L
    rw [insert30 G zB,insert30 G d.out,if_pos rz.symm,d.deg]
    simp
  rw [w4,if_neg rw,add30 G dis,rl] at g
  have := inside_split G qf r
  have := inside_add G p.eight r H
  unfold L across at eight
  rw [sum_insert zB,sum_insert d.out] at eight
  unfold across at bound
  have all : across G D Q = 6 := by unfold across;omega
  exact Soft30.deny ⟨p,s,d,iD,jD,di,dj,ij,zo,dz,zd,rz,t,qf,iq,jq,all,wh,wo,dw,by omega,zw,rw⟩

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D T X : Finset V} {x y r z : V}
lemma Zero30.terminal (d : Zero30 G H D x y r) (p : Even30 G A) (s : Level G A H 3)
    (size : 11 ≤ A.card) {z : V} (zo : z ∈ H \ insert r D)
    (dz : inside G (H \ insert r D) z = 3) :
    inside G D z = 3 ∧ (G.Adj r z ∨ Bright30 G H (insert z D)) := by
  obtain ⟨zh,zb⟩ := mem_sdiff.mp zo
  have zr : z ≠ r := fun e => zb (mem_insert.mpr (.inl e))
  have no : z ∉ D := fun a => zb (mem_insert_of_mem a)
  have c := d.pair.size
  have l := d.pair.light
  have lo := Level.strong_deg G p.b s (by decide) z zh
  have up := p.limit (by omega) (by omega) l.mass no
  have eq := inside_split G (insert_subset (mem_filter.mp d.root).1 l.sub) z
  rw [dz,insert30 G d.out] at eq
  have high : inside G H z ≠ 5 := by
    intro e
    have r' : z ∈ roots G H := mem_filter.mpr ⟨zh,e⟩
    rw [if_neg (level_indep G p.b s (by decide) d.root r')] at eq
    obtain ⟨zx,_⟩ := d.pair.children p s r' (by omega)
    exact zr (leaf_unique G p.b s r' d.root (l.sub d.pair.left) (l.deg _ d.pair.left) zx d.left)
  by_cases rz : G.Adj r z
  · rw [if_pos rz] at eq
    exact ⟨by
      by_contra! bad
      exact d.deny p s size (mem_sdiff.mpr ⟨zh,no⟩) (by omega) (by omega) rz,Or.inl rz⟩
  rw [if_neg rz] at eq
  exact ⟨by omega,Or.inr (l.join zh no (by omega) (by omega))⟩

lemma Zero30.somewhere (d : Zero30 G H D x y r) (p : Even30 G A) (s : Level G A H 3)
    (size : 11 ≤ A.card) :
    (∃ z, Bright30 G H (insert z D) ∧ z ∉ D) ∨
    (∃ z, Bright30 G (Hᶜ ∪ insert r D) (insert z D) ∧ z ∉ D) := by
  have f := d.flip p
  have s' := d.turn p s
  obtain ⟨u,hu,du⟩ := p.next s' (by decide)
  obtain ⟨v,hv,dv⟩ := p.next (f.turn p s') (by decide)
  obtain ⟨ud,ru|a⟩ := d.terminal p s size hu du
  · obtain ⟨vd,rv|a⟩ := f.terminal p s' size hv dv
    · obtain ⟨uh,uo⟩ := mem_sdiff.mp hu
      obtain ⟨vw,vo⟩ := mem_sdiff.mp hv
      have vf := (mem_union.mp vw).resolve_right vo
      have vu : v ≠ u := fun e => mem_compl.mp vf (e.symm ▸ uh)
      have l := d.pair.light.mass
      rw [d.pair.size] at l
      have out : v ∉ insert u (insert r D) := fun a => (mem_insert.mp a).elim vu vo
      have c : (insert v (insert u (insert r D))).card = 8 := by
        rw [card_insert_of_notMem out,card_insert_of_notMem uo,card_insert_of_notMem d.out,d.pair.size]
      have a := p.cap (D:=insert v (insert u (insert r D))) (by omega) (by omega)
      have le := inside_mono G (subset_insert u (insert r D)) v
      rw [insert30 G d.out,if_pos rv,vd] at le
      rw [twice_insert G out,twice_insert G uo,twice_insert G d.out,d.deg,insert30 G d.out,if_pos ru,ud] at a
      omega
    exact Or.inr ⟨v,a,fun h => (mem_sdiff.mp hv).2 (mem_insert_of_mem h)⟩
  exact Or.inl ⟨u,a,fun h => (mem_sdiff.mp hu).2 (mem_insert_of_mem h)⟩

lemma Pair30.off (d : Pair30 G H D x y) (p : Even30 G A) (s : Level G A H 3)
    (size : 11 ≤ A.card) (sub : D ⊆ H \ X)
    (lim : ∀ z ∈ X, inside G (H \ X) z ≤ 2) :
    ∃ v ∈ (H \ X) \ D, inside G (H \ D) v = 3 := by
  obtain ⟨r,hr,dr,a⟩ := d.next p s
  obtain ⟨rh,ro⟩ := mem_sdiff.mp hr
  by_cases rx : r ∈ X
  · have rd := inside_split G d.light.sub r
    have := (inside_mono G sub r).trans (lim r rx)
    rcases a with ⟨rr,xr,yr⟩|b
    · have g : Zero30 G H D x y r := ⟨d,rr,ro,by rw [(mem_filter.mp rr).2,dr] at rd;omega,xr,yr⟩
      obtain ⟨v,hv,dv⟩ := p.next (g.turn p s) (by decide)
      have vD := (g.terminal p s size hv dv).1
      obtain ⟨vh,vo⟩ := mem_sdiff.mp hv
      have vx : v ∉ X := by
        intro h
        have := (inside_mono G sub v).trans (lim v h)
        omega
      have vd : v ∉ D := fun a => vo (mem_insert_of_mem a)
      have vr : ¬ G.Adj r v := by
        intro adj
        have le := inside_mono G (insert_subset (mem_sdiff.mpr ⟨vh,vx⟩) sub) r
        rw [insert30 G vd,if_pos adj.symm,g.deg] at le
        have := lim _ rx
        omega
      have split := inside_split G (insert_subset rh d.light.sub) v
      rw [insert30 G ro,if_neg vr,dv] at split
      have := inside_split G d.light.sub v
      exact ⟨v,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨vh,vx⟩,vd⟩,by omega⟩
    rw [b.deg r (mem_insert_self _ _),dr] at rd
    omega
  exact ⟨r,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨rh,rx⟩,ro⟩,dr⟩

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
structure Slab30 (H B : Finset V) : Prop where
  light : Bright30 G H B
  size : B.card = 6
  start : ∃ D x y z, Pair30 G H D x y ∧ z ∉ D ∧ B = insert z D

variable {G} {A H D B R : Finset V} {x y z i j : V}
lemma Slab30.orient (a : Slab30 G H B) (p : Even30 G A) (s : Level G A H 3) :
    ∃ D x y z, Pair30 G H D x y ∧ z ∉ D ∧ B = insert z D ∧
      inside G D z = 3 ∧ ¬ G.Adj z x := by
  obtain ⟨D,x,y,z,d,zo,rfl⟩ := a.start
  have dz : inside G D z = 3 := by
    have t := a.light.mass
    rw [twice_insert G zo,card_insert_of_notMem zo] at t
    have := d.light.mass
    omega
  by_cases zx : G.Adj z x
  · exact ⟨D,y,x,z,d.symm,zo,rfl,dz,d.lacks p s zo a.light zx⟩
  exact ⟨D,x,y,z,d,zo,rfl,dz,zx⟩

lemma Slab30.locate (a : Slab30 G H B) (p : Even30 G A) (s : Level G A H 3) :
    (roots G (Hᶜ ∪ B)).Nonempty ∧
    (B.filter (fun i => inside G (Hᶜ ∪ B) i = 6)).card ≤ 2 := by
  obtain ⟨D,x,y,z,d,zo,rfl,dz,zx⟩ := a.orient p s
  have k := a.light
  have ex : x ∈ insert z D := mem_insert_of_mem d.left
  have eq : inside G (Hᶜ ∪ insert z D) x = 5 := by
    rw [k.shift p ex,insert30 G zo,if_neg zx,d.tip]
  refine ⟨⟨x,mem_filter.mpr ⟨mem_union_right _ ex,eq⟩⟩,?_⟩
  have h : x ∈ D \ links G D z := mem_sdiff.mpr ⟨d.left,fun m => zx (mem_filter.mp m).2⟩
  let T := (D \ links G D z).erase x
  have tc : T.card = 1 := by
    unfold T
    have sub : links G D z ⊆ D := filter_subset _ _
    rw [card_erase_of_mem h,card_sdiff_of_subset sub,link_card,dz,d.size]
  have sub : (insert z D).filter (fun i => inside G (Hᶜ ∪ insert z D) i = 6) ⊆ insert y T := by
    intro i hi
    obtain ⟨ib,di⟩ := mem_filter.mp hi
    have ix : i ≠ x := by rintro rfl;omega
    rw [k.shift p ib,insert30 G zo] at di
    have id' : i ∈ D := (mem_insert.mp ib).resolve_left (by
      rintro rfl
      simp [dz] at di)
    by_cases iy : i = y
    · exact mem_insert.mpr (Or.inl iy)
    rw [d.center id' ix iy] at di
    refine mem_insert_of_mem (mem_erase.mpr ⟨ix,mem_sdiff.mpr ⟨id',?_⟩⟩)
    intro m
    rw [if_pos (mem_filter.mp m).2] at di
    omega
  have := card_le_card sub
  have := card_insert_le y T
  omega

lemma Slab30.disjoint (a : Slab30 G H B) (p : Even30 G A) (s : Level G A H 3)
    (d : Pair30 G (Hᶜ ∪ B) R x y) : Disjoint B R := by
  let L := B.filter (fun i => inside G (Hᶜ ∪ B) i = 6)
  have size : L.card ≤ 2 := (a.locate p s).2
  have sub : R ⊆ Hᶜ ∪ L := by
    intro i ir
    rcases mem_union.mp (d.light.sub ir) with f|b
    · exact mem_union_left _ f
    exact mem_union_right _ (mem_filter.mpr ⟨b,d.light.deg i ir⟩)
  have dis : Disjoint Hᶜ L := disjoint_left.mpr fun _ h j =>
    mem_compl.mp h (a.light.sub (mem_filter.mp j).1)
  have tip : ∀ i ∈ B, i ∈ R → i = x ∨ i = y := by
    intro i ib ir
    have l : i ∈ L := mem_filter.mpr ⟨ib,d.light.deg i ir⟩
    have le := inside_mono G sub i
    rw [add30 G dis,a.light.ext p ib] at le
    have := deg30 G l
    by_contra! bad
    rw [d.center ir bad.1 bad.2] at le
    omega
  refine disjoint_left.mpr ?_
  intro i ib ir
  have di : inside G R i = 3 := by
    rcases tip i ib ir with rfl|rfl
    · exact d.tip
    exact d.symm.tip
  have le := inside_split G (show R ∩ B ⊆ R from inter_subset_left) i
  have sf : R \ (R ∩ B) ⊆ Hᶜ := by
    intro j hj
    obtain ⟨jr,no⟩ := mem_sdiff.mp hj
    exact (mem_union.mp (d.light.sub jr)).resolve_right (fun b => no (mem_inter.mpr ⟨jr,b⟩))
  have cap := (inside_mono G sf i).trans (a.light.ext p ib).le
  obtain ⟨j,hj,ij⟩ := (inside_pos G).mp (show 0 < inside G (R ∩ B) i by omega)
  obtain ⟨jr,jb⟩ := mem_inter.mp hj
  rcases tip i ib ir with rfl|rfl <;> rcases tip j jb jr with rfl|rfl
  · exact ij.ne rfl
  · exact d.miss ij
  · exact d.symm.miss ij
  exact ij.ne rfl

structure Bridge30 (G : SimpleGraph V) [DecidableRel G.Adj] (A H B R : Finset V) (x y v : V) : Prop where
  outer : insert v R ⊆ Hᶜ
  vo : v ∉ R
  turn : Level G A ((H \ B) ∪ insert v R) 3
  pair : Pair30 G (Hᶜ ∪ B) R x y
  left : Level G A ((H \ B) ∪ R.erase x) 1
  right : Level G A ((H \ B) ∪ R.erase y) 1
  shape : Zero30 G ((H \ B) ∪ insert v R) R x y v ∨
    Slab30 G (Hᶜ ∪ B) (insert v R)

lemma Slab30.bridge (a : Slab30 G H B) (p : Even30 G A) (s : Level G A H 3)
    (size : 11 ≤ A.card) (all : Have30 G A) :
    ∃ R x y v, Bridge30 G A H B R x y v := by
  let T := Hᶜ ∪ B
  have lev : Level G A T 3 := a.light.turn p s a.size
  obtain ⟨K,d,kc⟩ := all T lev (a.locate p s).1
  obtain ⟨R,x,y,t,_⟩ := d.five p lev kc
  have sub : R ⊆ T \ B := fun _ h => mem_sdiff.mpr
    ⟨t.light.sub h,fun b => disjoint_left.mp (a.disjoint p s t) b h⟩
  have ext : T \ B ⊆ Hᶜ := fun _ h => (mem_union.mp (mem_sdiff.mp h).1).resolve_right
    (mem_sdiff.mp h).2
  have lim : ∀ z ∈ B, inside G (T \ B) z ≤ 2 := fun z h =>
    (inside_mono G ext z).trans (a.light.ext p h).le
  obtain ⟨v,hv,dv⟩ := t.off p lev size sub lim
  obtain ⟨vu,vo⟩ := mem_sdiff.mp hv
  have vt := (mem_sdiff.mp vu).1
  have eq : Tᶜ = H \ B := by ext;simp [T]
  have cl := t.clique
  have cr := t.symm.clique
  have l := cl.1.turn p lev (k:=1) cl.2
  have r := cr.1.turn p lev (k:=1) cr.2
  rw [eq] at l r
  have tc := t.size
  have up := p.limit (by omega) (by omega) t.light.mass vo
  have lo := Level.strong_deg G p.b lev (by decide) _ vt
  have vd := inside_split G t.light.sub v
  refine ⟨R,x,y,v,insert_subset (ext vu) (sub.trans ext),vo,?_,t,l,r,?_⟩
  all_goals rw [← eq]
  all_goals
    by_cases z : inside G T v = 5
    · have vr : v ∈ roots G T := mem_filter.mpr ⟨vt,z⟩
      obtain ⟨vx,vy,e⟩ := t.children p lev vr (by omega)
      have zero : Zero30 G T R x y v := ⟨t,vr,vo,e,vx,vy⟩
      first | exact zero.turn p lev | exact Or.inl (zero.flip p)
    have b := t.light.join vt vo (by omega) (by omega)
    have bc : (insert v R).card = 6 := by rw [card_insert_of_notMem vo,tc]
    first | exact b.turn p lev (k:=3) bc | exact Or.inr ⟨b,bc,R,x,y,v,t,vo,rfl⟩

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
structure Tree30 (H L C : Finset V) : Prop where
  light : Bright30 G H L
  size : L.card = 7
  sub : C ⊆ L
  two : C.card = 2
  top : ∀ i ∈ C, inside G L i = 6

variable {G} {A H L C X : Finset V} {x y i j : V}
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H L C X : Finset V} {x y i j : V}
lemma Tree30.count (t : Tree30 G H L C) : (L \ C).card = 5 := by
  rw [card_sdiff_of_subset t.sub,t.size,t.two]

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H L C X : Finset V} {x y i j : V}
lemma Tree30.touch (t : Tree30 G H L C) (iD : i ∈ L \ C) : inside G C i = 2 := by
  have eq : links G C i = C := by
    apply Subset.antisymm (filter_subset _ _)
    intro r hr
    have d := t.top r hr
    have hi := mem_sdiff.mp iD
    have e : r ≠ i := fun a => hi.2 (a ▸ hr)
    exact mem_filter.mpr ⟨hr,(all30 G (t.sub hr) (by rw [t.size,d]) hi.1 e.symm).symm⟩
  rw [← link_card,eq,t.two]

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H L C X : Finset V} {x y i j : V}
lemma Tree30.mass (t : Tree30 G H L C) : twice G (L \ C) = 8 := by
  have ac : across G C L = C.card*6 := ten_uniform t.top
  have ad : across G (L \ C) C = (L \ C).card*2 := ten_uniform (fun _ h => t.touch h)
  rw [t.count,across_sym] at ad
  have a := across_diff G t.sub C
  have b := twice_diff G t.sub
  change across G C L = twice G C + _ at a
  have d := t.light.mass
  rw [t.size] at d
  rw [t.two] at ac
  omega

end
lemma Tree30.forest (t : Tree30 G H L C) (p : Even30 G A)
    (sub : X ⊆ L \ C) (lo : 3 ≤ X.card) :
    twice G X + 2 ≤ 2*X.card := by
  have dis : Disjoint X C := disjoint_left.mpr fun _ a => (mem_sdiff.mp (sub a)).2
  have xc : across G X C = X.card*2 := ten_uniform (fun _ h => t.touch (sub h))
  have a := twice_diff G t.sub
  have e := t.mass
  have ac : across G C L = C.card*6 := ten_uniform t.top
  rw [t.two] at ac
  have d := t.light.mass
  rw [t.size] at d
  have u := card_le_card sub
  rw [t.count] at u
  have m := card_union_of_disjoint dis
  rw [t.two] at m
  have n := p.ac
  have b := p.cap (D:=X ∪ C) (by omega) (by omega)
  rw [twice_union G dis] at b
  omega

lemma Tree30.min (t : Tree30 G H L C) (p : Even30 G A) (iD : i ∈ L \ C) :
    1 ≤ inside G (L \ C) i := by
  have c := t.count
  obtain ⟨dc,de⟩ := delete_data G iD
  have := t.forest p (erase_subset i _) (by omega)
  have := t.mass
  omega

lemma Tree30.leaves (t : Tree30 G H L C) (p : Even30 G A) :
    ∃ x ∈ L \ C, ∃ y ∈ L \ C, x ≠ y ∧ inside G (L \ C) x = 1 ∧ inside G (L \ C) y = 1 := by
  let D := L \ C
  have low : ∀ E ⊆ D, across G E D < E.card*2 → ∃ x ∈ E, inside G D x = 1 := by
    intro E sub lt
    by_contra! h
    have f : ∀ x ∈ E, 2 ≤ inside G D x := by
      intro x hx
      have lo := t.min p (sub hx)
      have ne := h x hx
      unfold D at *
      omega
    have := sum_le_sum f
    rw [sum_const,smul_eq_mul] at this
    exact (not_lt_of_ge this) lt
  have a : across G D D = 8 := t.mass
  have dc : D.card = 5 := t.count
  obtain ⟨x,hx,dx⟩ := low D Subset.rfl (by omega)
  have b : across G (D.erase x) D + inside G D x = across G D D :=
    sum_erase_add D _ hx
  obtain ⟨y,hy,dy⟩ := low _ (erase_subset x D) (by rw [card_erase_of_mem hx];omega)
  exact ⟨x,hx,y,(mem_erase.mp hy).2,(mem_erase.mp hy).1.symm,dx,dy⟩

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma union30 (X Y : Finset V) :
    twice G X + twice G Y ≤ twice G (X ∪ Y) + twice G (X ∩ Y) := by
  have a := twice_diff G (show Y \ X ⊆ X ∪ Y from sdiff_subset.trans subset_union_right)
  have b := twice_diff G (show Y \ X ⊆ Y from sdiff_subset)
  have e : (X ∪ Y) \ (Y \ X) = X := by ext;simp;tauto
  have f : Y \ (Y \ X) = X ∩ Y := by ext;simp;tauto
  rw [e] at a
  rw [f] at b
  have m : across G (Y \ X) Y ≤ across G (Y \ X) (X ∪ Y) :=
    sum_le_sum fun z _ => inside_mono G subset_union_right z
  omega

end
structure Shoot30 (H L X : Finset V) (x : V) : Prop where
  tree : Tree30 G (Hᶜ ∪ L.erase x) X (links G Hᶜ x)
  sub : X ⊆ Hᶜ

variable {G} {A H L C X Y : Finset V} {x y i : V}
def Leaves30 (G : SimpleGraph V) [DecidableRel G.Adj] (H L C : Finset V) : Prop :=
  ∀ x ∈ L \ C, inside G (L \ C) x = 1 → ∃ X, Shoot30 G H L X x

lemma Shoot30.center (t : Tree30 G H L C) (u : Shoot30 G H L X x) (h : i ∈ links G Hᶜ x) :
    inside G Hᶜ i = 6 ∧ inside G (L.erase x) i = 0 := by
  have a := u.tree.top _ h
  have d := u.tree.light.deg i (u.tree.sub h)
  have b := inside_mono G u.sub i
  have dis : Disjoint Hᶜ (L.erase x) :=
    disjoint_left.mpr fun _ a b => mem_compl.mp a (t.light.sub (mem_erase.mp b).2)
  rw [add30 G dis] at d
  omega

lemma Shoot30.share (t : Tree30 G H L C) (p : Even30 G A) (s : Level G A H 3)
    (u : Shoot30 G H L X x) (v : Shoot30 G H L Y y)
    (xl : x ∈ L) (ne : x ≠ y) :
    (X ∩ Y).card ≤ 2 := by
  have sub : X ∩ Y ⊆ X \ links G Hᶜ x := by
    intro i h
    obtain ⟨ix,iy⟩ := mem_inter.mp h
    refine mem_sdiff.mpr ⟨ix,fun z => ?_⟩
    have d := v.tree.light.deg i iy
    have s : Disjoint Hᶜ (L.erase y) :=
      disjoint_left.mpr fun _ a b => mem_compl.mp a (t.light.sub (mem_erase.mp b).2)
    rw [add30 G s,(u.center t z).1] at d
    have := (inside_pos G).mpr (show ∃ j ∈ L.erase y, G.Adj i j from
      ⟨x,mem_erase.mpr ⟨ne,xl⟩,(mem_filter.mp z).2.symm⟩)
    omega
  by_contra! bad
  have e := u.tree.forest p sub bad
  have a := card_union_add_card_inter X Y
  have b := card_le_card (union_subset u.sub v.sub)
  have l := card_le_card (show X ⊆ X ∪ Y from subset_union_left)
  have c := u.tree.size
  have d := v.tree.size
  have g := u.tree.light.mass
  have h := v.tree.light.mass
  have m := union30 G X Y
  have f := p.cap (D:=X ∪ Y) (by omega) (by have := (p.other s).1;omega)
  omega

lemma Shoot30.total (t : Tree30 G H L C) (u : Shoot30 G H L X x) (xl : x ∈ L) :
    across G X (Hᶜ ∪ L) = 44 := by
  have a : x ∉ Hᶜ ∪ L.erase x := by simp [t.light.sub xl]
  have e : Hᶜ ∪ L = insert x (Hᶜ ∪ L.erase x) := by ext; simp; grind
  have q : links G Hᶜ x ⊆ X := u.tree.sub
  have k : links G X x = links G Hᶜ x := by
    ext i
    simp only [links,mem_filter]
    exact ⟨fun b => ⟨u.sub b.1,b.2⟩, fun b => ⟨q (mem_filter.mpr b),b.2⟩⟩
  have h : across G X (Hᶜ ∪ L.erase x) = X.card*6 := ten_uniform u.tree.light.deg
  rw [e,across_sym]
  unfold across
  rw [sum_insert a,← link_card,k,u.tree.two]
  change 2 + across G (Hᶜ ∪ L.erase x) X = 44
  rw [across_sym,h,u.tree.size]

lemma Tree30.range (t : Tree30 G H L C) (p : Even30 G A) (s : Level G A H 3)
    (le : Leaves30 G H L C) : 17 ≤ A.card := by
  obtain ⟨x,xd,y,yd,ne,dx,dy⟩ := t.leaves p
  obtain ⟨X,u⟩ := le _ xd dx
  obtain ⟨Y,v⟩ := le _ yd dy
  have xl := (mem_sdiff.mp xd).1
  have yl := (mem_sdiff.mp yd).1
  have sh := u.share t p s v xl ne
  have ax := u.total t xl
  have ay := v.total t yl
  have hi : across G (X ∩ Y) (Hᶜ ∪ L) = (X ∩ Y).card*6 := by
    apply ten_uniform
    intro i h
    obtain ⟨ix,iy⟩ := mem_inter.mp h
    have e : Hᶜ ∪ L = insert x (Hᶜ ∪ L.erase x) := by ext; simp; grind
    have a : x ∉ Hᶜ ∪ L.erase x := by simp [t.light.sub xl]
    have no : ¬ G.Adj x i := by
      intro h
      have di := u.center t (mem_filter.mpr ⟨u.sub ix,h⟩)
      have d := v.tree.light.deg i iy
      have dis : Disjoint Hᶜ (L.erase y) :=
        disjoint_left.mpr fun _ a b => mem_compl.mp a (t.light.sub (mem_erase.mp b).2)
      rw [add30 G dis,di.1] at d
      have := (inside_pos G).mpr (show ∃ j ∈ L.erase y, G.Adj i j from
        ⟨x,mem_erase.mpr ⟨ne,xl⟩,h.symm⟩)
      omega
    rw [e,insert30 G a,if_neg no,u.tree.light.deg i ix,zero_add]
  have hu : across G (X ∪ Y) (Hᶜ ∪ L) + across G (X ∩ Y) (Hᶜ ∪ L) =
      across G X (Hᶜ ∪ L) + across G Y (Hᶜ ∪ L) := sum_union_inter
  have hc := card_union_add_card_inter X Y
  rw [u.tree.size,v.tree.size] at hc
  have sub := union_subset u.sub v.sub
  let Q := Hᶜ \ (X ∪ Y)
  have qc : Q.card = Hᶜ.card - (X ∪ Y).card := card_sdiff_of_subset sub
  have lev := t.light.turn p s (k:=4) t.size
  have bound : Q.card*5 ≤ across G Q (Hᶜ ∪ L) := by
    have j := sum_le_sum (s:=Q) (f:=fun _ => 5) (g:=inside G (Hᶜ ∪ L)) fun z hz =>
      Level.strong_deg G p.b lev (by decide) z (mem_union_left _ (mem_sdiff.mp hz).1)
    rwa [sum_const,smul_eq_mul] at j
  have sum := across_diff G sub (Hᶜ ∪ L)
  rw [across_sym,across_sym G _ (X ∪ Y),across_sym G _ (Hᶜ \ (X ∪ Y)),across_union G
    (show Disjoint Hᶜ L from disjoint_left.mpr fun _ a b => mem_compl.mp a (t.light.sub b)),
    across_sym G Hᶜ L] at sum
  have af : across G L Hᶜ = L.card * 2 := ten_uniform fun _ hl => t.light.ext p hl
  rw [t.size] at af
  change twice G Hᶜ + _ = _ + across G Q _ at sum
  obtain ⟨cf,ef⟩ := p.other s
  omega

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {H A L C P Q : Finset V} {i : V}
lemma Even30.parent (p : Even30 G A) (s : Level G A H 3)
    (sub : P ⊆ roots G H) (ih : i ∈ H) (d : inside G H i = 6) :
    inside G P i ≤ 1 := by
  rw [← link_card]
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xp,ix⟩ := mem_filter.mp hx
  obtain ⟨yp,iy⟩ := mem_filter.mp hy
  by_contra ne
  have xr := sub xp
  have ir := light_root G (mem_filter.mp xr).1 ih d ix.symm
  have yr := still_root G p.b s (by decide) xr (sub yp) ne
  exact level_indep G p.b (down_level G s xr) (by decide) ir yr iy

lemma Tree30.peel (t : Tree30 G H L C) (p : Even30 G A) (s : Level G A H 3)
    (pe : Peel G (H \ L) P) (pc : P.card = 3) :
    16 ≤ across G P H := by
  have ph := pe.sub.trans (show H \ L ⊆ H from sdiff_subset)
  by_contra! bad
  have d := excess30 (fun z hz => Level.strong_deg G p.b s (by decide) z (ph hz))
    (by change across G P H ≤ _;omega)
  have sub : P ⊆ roots G H := fun _ h => mem_filter.mpr ⟨ph h,d _ h⟩
  have need : ∀ z ∈ P, 2 ≤ inside G (L \ C) z := by
    intro z hz
    have no : inside G P z = 0 := by
      by_contra! ne
      obtain ⟨w,hw,zw⟩ := (inside_pos G).mp (by omega : 0 < inside G P z)
      exact level_indep G p.b s (by decide) (sub hz) (sub hw) zw
    have dz := d _ hz
    have a := inside_split G pe.sub z
    have b := inside_split G t.light.sub z
    have e := pe.ends z hz
    have two : 2 ≤ inside G L z := by omega
    have none : inside G C z = 0 := by
      by_contra! ne
      obtain ⟨w,hw,zw⟩ := (inside_pos G).mp (by omega : 0 < inside G C z)
      have wl := t.sub hw
      have ee := inside_erase G wl z
      obtain ⟨v,hv,zv⟩ := (inside_pos G).mp (show 0 < inside G (L.erase w) z by split at ee <;> omega)
      obtain ⟨vw,vl⟩ := mem_erase.mp hv
      have edge := all30 G wl (by rw [t.size,t.top _ hw]) vl vw
      exact p.no_sib s (sub hz) (t.light.sub wl) (t.light.sub vl)
        (t.light.deg _ wl) (t.light.deg _ vl) zw zv edge
    have := inside_split G t.sub z
    omega
  have a : P.card * 2 ≤ across G P (L \ C) := by
    have := sum_le_sum need
    rwa [sum_const,smul_eq_mul] at this
  have b : across G (L \ C) P ≤ (L \ C).card*1 :=
    ten_sum fun _ h => p.parent s sub (t.light.sub (mem_sdiff.mp h).1) (t.light.deg _ (mem_sdiff.mp h).1)
  rw [across_sym,t.count] at b
  omega

lemma Tree30.headBound (t : Tree30 G H L C) (p : Even30 G A) (s : Level G A H 3)
    (sz : 17 ≤ A.card) :
    ∃ Q ⊆ Hᶜ, Q.card = 7 ∧ across G Q Hᶜ ≤ 30 := by
  have lev := t.light.turn p s (k:=4) t.size
  have w := strong_weak G p.eight p.bad (level_core G p.b lev (by decide))
  have eq : (Hᶜ ∪ L)ᶜ = H \ L := by ext; simp
  rw [eq] at w
  obtain ⟨fc,fe⟩ := p.other s
  obtain ⟨_,le⟩ := p.other lev
  rw [eq] at le
  have hc := s.size
  have lc := t.size
  have hcl := card_sdiff_of_subset t.light.sub
  obtain ⟨P,pc,pe⟩ := peel_exists G w 3 (by omega)
  obtain ⟨Q,qc,qe⟩ := peel_exists G (strong_weak G p.eight p.bad
    (level_core G p.b s (by decide))) 7 (by omega)
  refine ⟨Q,qe.sub,qc,?_⟩
  let D := L ∪ P
  have ph := pe.sub.trans (show H \ L ⊆ H from sdiff_subset)
  have dp : Disjoint L P := disjoint_right.mpr fun _ a => (mem_sdiff.mp (pe.sub a)).2
  have dh : D ⊆ H := union_subset t.light.sub ph
  have dc : D.card = 10 := by unfold D;rw [card_union_of_disjoint dp,lc,pc]
  have fd : Disjoint Hᶜ D := disjoint_left.mpr fun _ a b => mem_compl.mp a (dh b)
  have peq : (H \ L) \ P = H \ D := by ext;simp [D];tauto
  have loss := pe.cap
  rw [peq] at loss
  have de : 44 ≤ twice G D := by
    have b : across G L H = L.card*6 := ten_uniform t.light.deg
    have a := t.peel p s pe pc
    have m := twice_diff G dh
    rw [show across G D H = _ from across_sum G dp H,b] at m
    have he := s.edges
    have ae := p.ae
    omega
  have M : 6*A.card + 58 ≤ twice G (Hᶜ ∪ D) := by
    have h := degree_count G p.eight (Hᶜ ∪ D)
    have i := degree_count G p.eight (Hᶜ ∪ D)ᶜ
    rw [cut_symm] at i
    have r : (Hᶜ ∪ D)ᶜ = H \ D := by ext;simp
    rw [r] at i
    rw [card_union_of_disjoint fd] at h
    have c := card_sdiff_of_subset dh
    omega
  have j := qe.cap
  have qf := twice_diff G qe.sub
  have qd := Disjoint.mono_left qe.sub fd
  have rd := Disjoint.mono_left (show Hᶜ \ Q ⊆ Hᶜ from sdiff_subset) fd
  have small := p.b.top 0 (by decide) ((Hᶜ \ Q) ∪ D) (by
    rw [card_union_of_disjoint rd,card_sdiff_of_subset qe.sub];omega)
  rw [twice_union G rd] at small
  rw [twice_union G fd,across_sym G Hᶜ,across_diff G qe.sub,across_sym G D Q,
    across_sym G D (Hᶜ \ Q)] at M
  have dcq := card_union_of_disjoint qd
  have cap := p.cap (D:=Q ∪ D) (by omega) (by omega)
  rw [twice_union G qd] at cap
  have ae := p.ae
  omega

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
structure Forced30 (A H L C : Finset V) (x : V) : Prop where
  p : Even30 G A
  level : Level G A H 3
  tree : Tree30 G H L C
  leaves : Leaves30 G H L C
  term : x ∈ Hᶜ
  deg : inside G Hᶜ x = 3
  pair : links G L x = C

variable {G} {A H L C K : Finset V} {x y i j r : V}
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H L C K : Finset V} {x y i j r : V}
lemma Tree30.center (t : Tree30 G H L C) (iC : i ∈ C) (jL : j ∈ L) (ne : j ≠ i) :
    G.Adj i j := all30 G (t.sub iC) (by rw [t.size,t.top i iC]) jL ne

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H L C K : Finset V} {x y i j r : V}
lemma Tree30.edge (t : Tree30 G H L C) (di : i ∈ L \ C) (dj : j ∈ L \ C)
    (ij : G.Adj i j) :
    Bright30 G H (insert i (insert j C)) ∧ (insert i (insert j C)).card = 4 := by
  obtain ⟨il,ic⟩ := mem_sdiff.mp di
  obtain ⟨jl,jc⟩ := mem_sdiff.mp dj
  have sub : insert i (insert j C) ⊆ L := insert_subset il (insert_subset jl t.sub)
  have no : i ∉ insert j C := by simp [ij.ne,ic]
  have kc : (insert i (insert j C)).card = 4 := by
    rw [card_insert_of_notMem no,card_insert_of_notMem jc,t.two]
  refine ⟨⟨sub.trans t.light.sub,?_,fun _ h => t.light.deg _ (sub h)⟩,kc⟩
  have tc : twice G C = 2 := by
    have e := t.light.mass
    rw [t.size] at e
    have a : across G C L = C.card*6 := ten_uniform t.top
    have f := twice_diff G t.sub
    have := t.mass
    rw [t.two] at a
    omega
  rw [twice_insert G no,twice_insert G jc,insert30 G jc,if_pos ij.symm,t.touch di,t.touch dj,kc,tc]

end
def Poor30 (G : SimpleGraph V) [DecidableRel G.Adj] (H C : Finset V) (r : V) : Prop :=
  r ∈ Hᶜ ∧ inside G Hᶜ r + inside G C r < 5

lemma Forced30.miss (a : Forced30 G A H L C x) (dy : y ∈ L \ C)
    (leaf : inside G (L \ C) y = 1) (rf : r ∈ Hᶜ) (low : inside G Hᶜ r ≤ 5) :
    ¬ G.Adj y r := by
  intro yr
  obtain ⟨X,u⟩ := a.leaves y dy leaf
  have := (u.center a.tree (mem_filter.mpr ⟨rf,yr⟩)).1
  omega

abbrev Row30 (H C : Finset V) (i j : V) := Hᶜ ∪ insert i (insert j C)

lemma Forced30.row (a : Forced30 G A H L C x) (di : i ∈ L \ C) (dj : j ∈ L \ C)
    (ij : G.Adj i j) :
    Level G A (Row30 H C i j) 1 ∧
    (∀ z ∈ insert i (insert j C), inside G (Row30 H C i j) z = 5) ∧
    ∀ z, inside G (Row30 H C i j) z = inside G Hᶜ z + ((if G.Adj i z then 1 else 0) +
      ((if G.Adj j z then 1 else 0) + inside G C z)) := by
  obtain ⟨b,k⟩ := a.tree.edge di dj ij
  have no : i ∉ insert j C := by simp [ij.ne,(mem_sdiff.mp di).2]
  refine ⟨b.turn a.p a.level k,fun z hz => ?_,fun z => ?_⟩
  · rw [Row30,b.shift a.p hz,heavy30 G k (by have := b.mass;omega) hz]
  · have d : Disjoint Hᶜ (insert i (insert j C)) :=
      disjoint_left.mpr fun _ h v => mem_compl.mp h (b.sub v)
    rw [Row30,add30 G d,insert30 G no,insert30 G (mem_sdiff.mp dj).2]

lemma Forced30.cover (a : Forced30 G A H L C x) (poor : Poor30 G H C r)
    (di : i ∈ L \ C) (dj : j ∈ L \ C) (ij : G.Adj i j) :
    G.Adj i r ∨ G.Adj j r := by
  by_contra! h
  obtain ⟨s,_,d⟩ := a.row di dj ij
  have t := Level.strong_deg G a.p.b s (by decide) r (mem_union_left _ poor.1)
  rw [d,if_neg h.1,if_neg h.2] at t
  have := poor.2
  omega

section
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H L C K : Finset V} {x y i j r : V}
lemma one30 {w : V} (d : inside G K w ≤ 1) (iK : i ∈ K) (jK : j ∈ K)
    (wi : G.Adj w i) (wj : G.Adj w j) : i = j := by
  rw [← link_card] at d
  exact card_le_one.mp d i (mem_filter.mpr ⟨iK,wi⟩) j (mem_filter.mpr ⟨jK,wj⟩)

end
lemma Even30.tri (p : Even30 G A) (s : Level G A K 1)
    (ik : i ∈ K) (jk : j ∈ K) (di : inside G K i = 5) (dj : inside G K j = 5)
    (ij : G.Adj i j) : ∃ z ∈ K, inside G K z = 5 ∧ G.Adj i z ∧ G.Adj j z := by
  have := p.ac
  have := p.n
  have m : Densest G A := p.b.top 0 (by decide)
  exact low_triangle G p.eight p.bad m (by omega) (by rw [card_compl];omega)
    s.size s.edges (Level.strong_deg G p.b s (by decide)) ik jk di dj ij

lemma Forced30.low (a : Forced30 G A H L C x) (poor : Poor30 G H C r)
    (di : i ∈ L \ C) (dj : j ∈ L \ C) (ij : G.Adj i j)
    (no : ¬ G.Adj j r) :
    G.Adj i r ∧ inside G (Row30 H C i j) r = 5 ∧ inside G C r ≤ 1 := by
  have ir := (a.cover poor di dj ij).resolve_right no
  obtain ⟨s,_,e⟩ := a.row di dj ij
  have v := Level.strong_deg G a.p.b s (by decide) r (mem_union_left _ poor.1)
  rw [e,if_pos ir,if_neg no] at v ⊢
  have f := strong_weak G a.p.eight a.p.bad (level_core G a.p.b a.level (by decide))
  obtain ⟨fc,fe⟩ := a.p.other a.level
  have ac := a.p.ac
  have := color_min G (by omega) fe f poor.1
  have := poor.2
  exact ⟨ir,by omega,by omega⟩

lemma Forced30.none (a : Forced30 G A H L C x) (di : i ∈ L \ C) : ¬ G.Adj i x :=
  fun h => (mem_sdiff.mp di).2 (a.pair ▸ (mem_filter.mpr ⟨(mem_sdiff.mp di).1,h.symm⟩ :
    i ∈ links G L x))

lemma Forced30.step (a : Forced30 G A H L C x) (poor : Poor30 G H C r)
    (dy : y ∈ L \ C) (leaf : inside G (L \ C) y = 1) (di : i ∈ L \ C)
    (dj : j ∈ L \ C) (yi : G.Adj y i) (ij : G.Adj i j) (ne : y ≠ j) :
    G.Adj j r := by
  by_contra no
  obtain ⟨ir,dr,rc⟩ := a.low poor di dj ij no
  let U := Row30 H C i j
  obtain ⟨s,k,e⟩ := a.row di dj ij
  have yj : ¬ G.Adj y j := fun h => ij.ne (one30 leaf.le di dj yi h)
  have yo : y ∉ U := by
    have yh := a.tree.light.sub (mem_sdiff.mp dy).1
    simp [U,yh,yi.ne,ne,(mem_sdiff.mp dy).2]
  have yu : inside G U y = 5 := by
    rw [e,if_pos yi.symm,if_neg (fun h => yj h.symm),a.tree.touch dy,
      a.tree.light.ext a.p (mem_sdiff.mp dy).1]
  have yc : inside G Uᶜ y ≤ 3 := by have := inside_add G a.p.eight y U;omega
  have yr := a.miss dy leaf poor.1 (by have := poor.2;omega)
  have ru : r ∈ U := mem_union_left _ poor.1
  have iu : i ∈ U := mem_union_right _ (mem_insert_self _ _)
  have di' := k i (mem_insert_self _ _)
  have dis : ∀ z ∈ Hᶜ, inside G U z = 5 → ¬ G.Adj r z := by
    intro z zf dz rz
    have mark := level_cover G a.p.eight a.p.b s (mem_compl.mpr yo) yc r
      (mem_filter.mpr ⟨ru,dr⟩) z (mem_filter.mpr ⟨mem_union_left _ zf,dz⟩) rz
    exact a.miss dy leaf zf ((inside_mono G (show Hᶜ ⊆ U from subset_union_left) z).trans dz.le)
      (mark.resolve_left yr)
  by_cases h : inside G C r = 0
  · obtain ⟨z,hz,dz,rz,iz⟩ := a.p.tri s ru iu dr di' ir.symm
    rcases mem_union.mp hz with zf|zk
    · exact dis _ zf dz rz
    have zc := (mem_insert.mp ((mem_insert.mp zk).resolve_left iz.ne.symm)).resolve_left
      (fun e => no (e ▸ rz.symm))
    exact (Nat.ne_of_gt ((inside_pos G).mpr ⟨z,zc,rz⟩)) h
  obtain ⟨b,bc,rb⟩ := (inside_pos G).mp (show 0 < inside G C r by omega)
  have bl := a.tree.sub bc
  have bx := (mem_filter.mp (a.pair.symm ▸ bc : b ∈ links G L x)).2.symm
  have by' := a.tree.center bc (mem_sdiff.mp dy).1 (fun eq => (mem_sdiff.mp dy).2 (eq ▸ bc))
  have xc : inside G C x = 2 := by
    have f : links G C x = C := Subset.antisymm (filter_subset _ _)
      fun i hi => mem_filter.mpr ⟨hi,(mem_filter.mp (a.pair.symm ▸ hi : i ∈ links G L x)).2⟩
    rw [← link_card,f,a.tree.two]
  have dx : inside G U x = 5 := by rw [e,if_neg (a.none di),if_neg (a.none dj),xc,a.deg]
  have xr : ¬ G.Adj x r := fun h => dis _ a.term dx h.symm
  have rx : r ≠ x := by intro eq;subst r;omega
  have bk : b ∈ insert i (insert j C) := mem_insert_of_mem (mem_insert_of_mem bc)
  have bu : b ∈ U := mem_union_right _ bk
  obtain ⟨_,lev,_⟩ := up_level G a.p.eight a.p.b s (by decide) (mem_compl.mpr yo) yc
  have xu : x ∈ insert y U := mem_insert_of_mem (mem_union_left _ a.term)
  have v := down_level G lev (mem_filter.mpr ⟨xu,by rw [insert30 G yo,if_neg (a.none dy),dx]⟩)
  have dr' := inside_erase G xu r
  rw [insert30 G yo,if_neg yr,if_neg xr,dr] at dr'
  have db' := inside_erase G xu b
  rw [insert30 G yo,if_pos by'.symm,if_pos bx.symm,k b bk] at db'
  simp at dr' db'
  obtain ⟨z,hz,dz,rz,bz⟩ := a.p.tri v (mem_erase.mpr ⟨rx,mem_insert_of_mem ru⟩)
    (mem_erase.mpr ⟨bx.ne,mem_insert_of_mem bu⟩) dr'.symm (by change inside G ((insert y U).erase x) b = 5; omega) rb
  obtain ⟨zx,zv⟩ := mem_erase.mp hz
  have zu := (mem_insert.mp zv).resolve_left (fun eq => yr (eq ▸ rz.symm))
  rcases mem_union.mp zu with zf|zk
  · have f := a.tree.light.ext a.p bl
    have eq := inside_erase G a.term b
    rw [if_pos bx.symm] at eq
    exact rz.ne (one30 (by omega : inside G (Hᶜ.erase x) b ≤ 1)
      (mem_erase.mpr ⟨rx,poor.1⟩) (mem_erase.mpr ⟨zx,zf⟩) rb.symm bz)
  rcases mem_insert.mp zk with eq|h'
  · subst z
    have h := inside_erase G xu i
    rw [insert30 G yo,if_pos yi,if_neg (fun h => a.none di h.symm),di'] at h
    simp at h; exact (by decide : (6:ℕ) ≠ 5) (h.trans dz)
  rcases mem_insert.mp h' with eq|zc
  · exact no (eq ▸ rz.symm)
  exact bz.ne (one30 rc bc zc rb rz)

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H L C : Finset V} {x y i j r : V}
lemma Forced30.contacts (a : Forced30 G A H L C x) (poor : Poor30 G H C r) :
    3 ≤ inside G (L \ C) r := by
  let D := L \ C
  obtain ⟨y,dy,z,dz,ne,ly,lz⟩ := a.tree.leaves a.p
  have yr := a.miss dy ly poor.1 (by have := poor.2;omega)
  have zr := a.miss dz lz poor.1 (by have := poor.2;omega)
  obtain ⟨i,di,yi⟩ := (inside_pos G).mp (show 0 < inside G D y from ly.symm ▸ Nat.zero_lt_one)
  obtain ⟨j,dj,zj⟩ := (inside_pos G).mp (show 0 < inside G D z from lz.symm ▸ Nat.zero_lt_one)
  have ir := (a.cover poor dy di yi).resolve_left yr
  have jr := (a.cover poor dz dj zj).resolve_left zr
  have diff : i ≠ j := by
    intro e
    subst j
    exact zr (a.step poor dy ly di dz yi zj.symm ne)
  by_contra! bad
  have le : (links G D r).card ≤ 2 := by rw [link_card];exact Nat.le_of_lt_succ bad
  let S := insert y (insert z (links G D r))
  have sc : S.card ≤ 4 := by
    have h := card_insert_le y (insert z (links G D r))
    have m := card_insert_le z (links G D r)
    unfold S
    omega
  have dc : D.card = 5 := a.tree.count
  obtain ⟨w,dw,wo⟩ := not_subset.mp (show ¬ D ⊆ S from fun h => by have := card_le_card h;omega)
  simp only [S,mem_insert,not_or,links,mem_filter,dw,true_and] at wo
  obtain ⟨wy,wz,rw⟩ := wo
  obtain ⟨k,dk,wk⟩ := (inside_pos G).mp (a.tree.min a.p dw)
  have rk := ((a.cover poor dw dk wk).resolve_left (fun h => rw h.symm)).symm
  have il : i ∈ links G D r := mem_filter.mpr ⟨di,ir.symm⟩
  have jl : j ∈ links G D r := mem_filter.mpr ⟨dj,jr.symm⟩
  have kl : k ∈ links G D r := mem_filter.mpr ⟨dk,rk⟩
  by_cases h : k = i
  · subst k; exact rw (a.step poor dy ly di dw yi wk.symm (Ne.symm wy)).symm
  have e := card_two_unique le il kl h jl diff.symm
  subst k
  exact rw (a.step poor dz lz dj dw zj wk.symm (Ne.symm wz)).symm

lemma Forced30.other (a : Forced30 G A H L C x) (poor : Poor30 G H C r) :
    ∃ w, Poor30 G H C w ∧ G.Adj r w := by
  obtain ⟨y,dy,_,_,_,ly,_⟩ := a.tree.leaves a.p
  have yr := a.miss dy ly poor.1 (by have := poor.2;omega)
  obtain ⟨i,di,yi⟩ := (inside_pos G).mp (by omega : 0 < inside G (L \ C) y)
  have up := a.p.limit (D:=L) (by rw [a.tree.size];decide)
    (by rw [a.tree.size];have := a.p.ac;omega) a.tree.light.mass
    (fun h => mem_compl.mp poor.1 (a.tree.light.sub h))
  have zero : inside G C r = 0 := by
    have := inside_split G a.tree.sub r
    have := a.contacts poor
    omega
  obtain ⟨ir,dr,_⟩ := a.low poor di dy yi.symm yr
  obtain ⟨s,k,e⟩ := a.row di dy yi.symm
  obtain ⟨w,wh,dw,rw,iw⟩ := a.p.tri s (mem_union_left _ poor.1)
    (mem_union_right _ (mem_insert_self _ _)) dr (k _ (mem_insert_self _ _)) ir.symm
  rcases mem_union.mp wh with wf|wk
  · rw [e,if_pos iw] at dw
    exact ⟨w,⟨wf,by omega⟩,rw⟩
  rcases mem_insert.mp wk with h|wk
  · exact False.elim (iw.ne h.symm)
  rcases mem_insert.mp wk with h|wc
  · exact False.elim (yr (h ▸ rw.symm))
  exact False.elim ((Nat.ne_of_gt ((inside_pos G).mpr ⟨w,wc,rw⟩)) zero)

lemma Forced30.bound (a : Forced30 G A H L C x) (rf : r ∈ Hᶜ) :
    5 ≤ inside G Hᶜ r + inside G C r := by
  by_contra! bad
  have pr : Poor30 G H C r := ⟨rf,bad⟩
  obtain ⟨w,pw,rw⟩ := a.other pr
  have rl : r ∉ L := fun h => mem_compl.mp rf (a.tree.light.sub h)
  have wl : w ∉ L := fun h => mem_compl.mp pw.1 (a.tree.light.sub h)
  have wo : w ∉ insert r L := by simp [wl,rw.ne.symm]
  have c : (insert w (insert r L)).card = 9 := by
    rw [card_insert_of_notMem wo,card_insert_of_notMem rl,a.tree.size]
  have n := a.p.ac
  have b := a.p.cap (D:=insert w (insert r L)) (by omega) (by omega)
  rw [twice_insert G wo,twice_insert G rl,insert30 G rl,if_pos rw] at b
  have e := a.tree.light.mass
  rw [a.tree.size] at e
  have lo := (a.contacts pr).trans (inside_mono G sdiff_subset r)
  have low := (a.contacts pw).trans (inside_mono G sdiff_subset w)
  omega

lemma Forced30.deny (a : Forced30 G A H L C x) : False := by
  have n := a.tree.range a.p a.level a.leaves
  obtain ⟨Q,qf,qc,small⟩ := a.tree.headBound a.p a.level n
  have low : Q.card * 5 ≤ across G Q Hᶜ + across G Q C := by
    have h := sum_le_sum (s:=Q) (f:=fun _ => 5)
      (g:=fun r => inside G Hᶜ r + inside G C r) fun _ hz => a.bound (qf hz)
    rwa [sum_const,smul_eq_mul,sum_add_distrib] at h
  have lim : across G C Q ≤ C.card * 2 := ten_sum fun z hz =>
    (inside_mono G qf z).trans (a.tree.light.ext a.p (a.tree.sub hz)).le
  rw [across_sym,a.tree.two] at lim
  omega

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {H A L C B D K : Finset V} {x y : V}
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {H A L C B D K : Finset V} {x y : V}
lemma Bright30.pair (a : Bright30 G H D) (dc : D.card = 5) :
    ∃ x y, Pair30 G H D x y := by
  by_contra! h
  have hi : ∀ z ∈ D, 4 ≤ inside G D z := by
    intro z hz
    have sub : D.erase z ⊆ links G D z := by
      intro w hw
      obtain ⟨wz,wd⟩ := mem_erase.mp hw
      exact mem_filter.mpr ⟨wd,by
        by_contra no
        exact h z w ⟨a,dc,hz,wd,wz.symm,no⟩⟩
    have := card_le_card sub
    rwa [card_erase_of_mem hz,dc,link_card] at this
  have b := sum_le_sum hi
  rw [sum_const,smul_eq_mul] at b
  change D.card * 4 ≤ twice G D at b
  have := a.mass
  omega

end
lemma Bright30.slab (a : Bright30 G H B) (p : Even30 G A) (bc : B.card = 6) :
    Slab30 G H B := by
  have n := p.n
  have ac := p.ac
  have mass := a.mass
  have w : Weak G B := fun h => by
    have := core_cap G p.eight p.bad B h (by rw [card_compl];omega)
    omega
  obtain ⟨z,zb,dz⟩ := weak_point G w (card_pos.mp (by omega))
  have := color_min G (by omega) mass w zb
  obtain ⟨ec,ee⟩ := delete_data G zb
  have b : Bright30 G H (B.erase z) :=
    ⟨(erase_subset _ _).trans a.sub,by omega,fun _ h => a.deg _ (mem_erase.mp h).2⟩
  obtain ⟨x,y,d⟩ := b.pair (by omega)
  exact ⟨a,bc,B.erase z,x,y,z,d,notMem_erase _ _,(insert_erase zb).symm⟩

def First30 (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Prop :=
  ∀ H B : Finset V, Level G A H 3 → Slab30 G H B →
    ∃ x ∈ H \ B, inside G (H \ B) x = 3 ∧ inside G H x = 6

def Force30 (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Prop :=
  ∀ H B : Finset V, Level G A H 3 → Slab30 G H B →
    ∀ x ∈ H \ B, inside G (H \ B) x = 3 → inside G H x = 6 →
      ∃ X ⊆ Hᶜ, Tree30 G (Hᶜ ∪ B) X (links G Hᶜ x)

lemma Tree30.allLeaves (t : Tree30 G H L C) (p : Even30 G A) (s : Level G A H 3)
    (force : Force30 G A) : Leaves30 G H L C := by
  intro y hd dy
  have yl := (mem_sdiff.mp hd).1
  have de := inside_split G t.sub y
  rw [dy,t.touch hd] at de
  obtain ⟨ec,ee⟩ := delete_data G yl
  have l := t.size
  have e := t.light.mass
  have b : Bright30 G H (L.erase y) :=
    ⟨(erase_subset _ _).trans t.light.sub,by omega,fun _ h => t.light.deg _ (mem_erase.mp h).2⟩
  have yb : y ∈ H \ L.erase y := mem_sdiff.mpr ⟨t.light.sub yl,notMem_erase _ _⟩
  have eq := inside_split G b.sub y
  have d := inside_erase G yl y
  simp at d
  have a := t.light.deg _ yl
  obtain ⟨X,xf,u⟩ := force _ _ s (b.slab p (by omega)) _ yb (by omega) a
  exact ⟨X,u,xf⟩

lemma Slab30.deny (a : Slab30 G H B) (p : Even30 G A) (s : Level G A H 3)
    (fst : First30 G A) (force : Force30 G A) : False := by
  obtain ⟨x,hx,dx,xh⟩ := fst _ _ s a
  obtain ⟨L,lf,t⟩ := force _ _ s a x hx dx xh
  have lev := a.light.turn p s (k:=3) a.size
  have eq : (Hᶜ ∪ B)ᶜ = H \ B := by ext;simp
  have same : links G L x = links G Hᶜ x := by
    apply Subset.antisymm
    · intro i hi
      exact mem_filter.mpr ⟨lf (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
    intro i hi
    exact mem_filter.mpr ⟨t.sub hi,(mem_filter.mp hi).2⟩
  exact Forced30.deny (x:=x)
    ⟨p,lev,t,t.allLeaves p lev force,eq.symm ▸ hx,by rw [eq,dx],same⟩

lemma Bright30.deny (a : Bright30 G H K) (p : Even30 G A) (s : Level G A H 3)
    (kc : K.card = 4) (size : 11 ≤ A.card)
    (fst : First30 G A) (force : Force30 G A) : False := by
  obtain ⟨D,x,y,d,_⟩ := a.five p s kc
  obtain ⟨r,hr,dr,z|b⟩ := d.next p s
  · obtain ⟨rr,rx,ry⟩ := z
    have ro := (mem_sdiff.mp hr).2
    have e := inside_split G d.light.sub r
    have h := (mem_filter.mp rr).2
    have u : Zero30 G H D x y r := ⟨d,rr,ro,by omega,rx,ry⟩
    rcases u.somewhere p s size with ⟨w,hw,wo⟩|⟨w,hw,wo⟩
    · exact (hw.slab p (by rw [card_insert_of_notMem wo,d.size])).deny p s fst force
    exact (hw.slab p (by rw [card_insert_of_notMem wo,d.size])).deny p (u.turn p s) fst force
  exact (b.slab p (by rw [card_insert_of_notMem (mem_sdiff.mp hr).2,d.size])).deny p s fst force

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
structure Board30 (H B C : Finset V) : Prop where
  light : Bright30 G H B
  size : B.card = 6
  sub : C ⊆ B
  two : C.card = 2
  top : ∀ i ∈ C, inside G B i = 5

variable {G} {A H B C D X : Finset V} {x y z i j : V}
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B C D X : Finset V} {x y z i j : V}
lemma Board30.count (b : Board30 G H B C) : (B \ C).card = 4 := by
  rw [card_sdiff_of_subset b.sub,b.size,b.two]

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B C D X : Finset V} {x y z i j : V}
lemma Board30.adj (b : Board30 G H B C) (ic : i ∈ C) (jb : j ∈ B) (ne : j ≠ i) :
    G.Adj i j := all30 G (b.sub ic) (by rw [b.size,b.top i ic]) jb ne

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B C D X : Finset V} {x y z i j : V}
lemma Board30.touch (b : Board30 G H B C) (di : i ∈ B \ C) : inside G C i = 2 := by
  have f : C ⊆ links G C i := fun j jc => mem_filter.mpr
    ⟨jc,(b.adj jc (mem_sdiff.mp di).1 (fun eq => (mem_sdiff.mp di).2 (eq ▸ jc))).symm⟩
  have e : links G C i = C := Subset.antisymm (filter_subset _ _) f
  rw [← link_card,e,b.two]

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B C D X : Finset V} {x y z i j : V}
lemma Board30.mass (b : Board30 G H B C) : twice G (B \ C) = 6 := by
  have c : across G C B = C.card*5 := ten_uniform b.top
  have d : across G (B \ C) C = (B \ C).card*2 := ten_uniform (fun _ h => b.touch h)
  rw [b.count,across_sym] at d
  have a := across_diff G b.sub C
  have e := twice_diff G b.sub
  change across G C B = twice G C + _ at a
  have h := b.light.mass
  rw [b.size] at h
  rw [b.two] at c
  omega

end
lemma Board30.min (b : Board30 G H B C) (p : Even30 G A) (di : i ∈ B \ C) :
    1 ≤ inside G (B \ C) i := by
  have t := b.size
  have m := b.light.mass
  have a := p.ac
  obtain ⟨d,e⟩ := delete_data G (mem_sdiff.mp di).1
  have := p.cap (D:=B.erase i) (by omega) (by omega)
  have h := inside_split G b.sub i
  rw [b.touch di] at h
  omega

lemma Slab30.board (a : Slab30 G H B) (p : Even30 G A) (s : Level G A H 3)
    (two : C.card = 2)
    (cover : ∀ K, Bright30 G H K → K.card = 4 → C ⊆ K) :
    Board30 G H B C := by
  obtain ⟨D,x,y,z,d,zo,rfl,dz,zx⟩ := a.orient p s
  obtain ⟨k,kc⟩ := d.clique
  obtain ⟨l,lc⟩ := d.symm.clique
  have h := cover _ k kc
  have g := cover _ l lc
  have zd : links G D z ⊆ D.erase x := fun w hw => mem_erase.mpr
    ⟨fun eq => zx (eq ▸ (mem_filter.mp hw).2),(mem_filter.mp hw).1⟩
  have tc : (links G D z).card = 3 := by rw [link_card,dz]
  have te : twice G (links G D z) = 6 := by
    have all : ∀ u ∈ links G D z, inside G (links G D z) u = 2 := by
      intro u hu
      have e := k.mass
      have d := heavy30 G kc (by omega) (zd hu)
      have sub : (links G D z).erase u ⊆ links G (links G D z) u := fun w hw =>
        mem_filter.mpr ⟨(mem_erase.mp hw).2,all30 G (zd hu) (by omega)
          (zd (mem_erase.mp hw).2) (mem_erase.mp hw).1⟩
      have := card_le_card sub
      rw [link_card,card_erase_of_mem hu] at this
      have := deg30 G hu
      omega
    have e : twice G (links G D z) = (links G D z).card * 2 := ten_uniform all
    omega
  have vt : Bright30 G H (links G D z) := ⟨zd.trans k.sub,by omega,fun _ h => k.deg _ (zd h)⟩
  have no : z ∉ links G D z := fun h => zo (mem_filter.mp h).1
  have zb := mem_insert_self z D
  have vz : inside G (links G D z) z = 3 := by
    have e : links G (links G D z) z = links G D z := Subset.antisymm (filter_subset _ _)
      fun _ h => mem_filter.mpr ⟨h,(mem_filter.mp h).2⟩
    rw [← link_card,e,tc]
  have cl := vt.join (a.light.sub zb) no (a.light.deg _ zb) vz
  have m := cover _ cl (by rw [card_insert_of_notMem no,tc])
  refine ⟨a.light,a.size,h.trans ((erase_subset _ _).trans (subset_insert _ _)),two,?_⟩
  intro i hi
  obtain ⟨ix,id'⟩ := mem_erase.mp (h hi)
  have zi := (mem_filter.mp ((mem_insert.mp (m hi)).resolve_left (fun eq => zo (eq ▸ id')))).2
  rw [insert30 G zo,if_pos zi,d.center id' ix (mem_erase.mp (g hi)).1]

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
structure Tower30 (A H B D C : Finset V) (x : V) : Prop where
  p : Even30 G A
  level : Level G A H 3
  slab : Slab30 G H B
  out : x ∈ H \ B
  deg : inside G (H \ B) x = 3
  light : inside G H x = 6
  sub : D ⊆ Hᶜ
  board : Board30 G (Hᶜ ∪ B) D C
  pair : C = links G Hᶜ x
  cover : ∀ K, Bright30 G (Hᶜ ∪ B) K → K.card = 4 → C ⊆ K

variable {G} {H A B D C L K : Finset V} {x y i j z : V}
lemma Slab30.lock (a : Slab30 G H B) (p : Even30 G A) (s : Level G A H 3)
    (size : 11 ≤ A.card) (all : Have30 G A) (xo : x ∈ H \ B)
    (xd : inside G (H \ B) x = 3) (xh : inside G H x = 6) :
    ∃ D, Tower30 G A H B D (links G Hᶜ x) x := by
  let T := Hᶜ ∪ B
  have lev : Level G A T 3 := a.light.turn p s a.size
  have fe : inside G Hᶜ x = 2 := by have := inside_add G p.eight x H;omega
  have two : (links G Hᶜ x).card = 2 := by rw [link_card,fe]
  have cov : ∀ K, Bright30 G T K → K.card = 4 → links G Hᶜ x ⊆ K := by
    intro K k kc
    obtain ⟨R,u,v,d,kr⟩ := k.five p lev kc
    have ds := a.disjoint p s d
    have kf : K ⊆ Hᶜ := fun _ h =>
      (mem_union.mp (k.sub h)).resolve_right (fun b => disjoint_left.mp ds b (kr h))
    have l := k.turn p lev (k:=1) kc
    have eq : Tᶜ = H \ B := by ext;simp [T]
    rw [eq] at l
    have e := Level.strong_deg G p.b l (by decide) x (mem_union_left _ xo)
    have dis : Disjoint (H \ B) K := disjoint_left.mpr fun _ h j =>
      mem_compl.mp (kf j) (mem_sdiff.mp h).1
    rw [add30 G dis,xd] at e
    have sub : links G K x ⊆ links G Hᶜ x := filter_subset_filter _ kf
    have u := eq_of_subset_of_card_le sub (by rw [two,link_card];omega)
    rw [← u]
    exact filter_subset _ _
  obtain ⟨R,u,v,w,g⟩ := a.bridge p s size all
  rcases g.shape with f|b
  · obtain ⟨k,kc⟩ := g.pair.clique
    have h := cov _ k kc
    have d : inside G (insert w R) x ≤ 2 := (inside_mono G g.outer _).trans fe.le
    have ds : Disjoint (H \ B) (insert w R) := disjoint_left.mpr fun _ y z =>
      mem_compl.mp (g.outer z) (mem_sdiff.mp y).1
    have xw := mem_union_left (insert w R) xo
    have lo := Level.strong_deg G p.b g.turn (by decide) x xw
    have xr : x ∈ roots G ((H \ B) ∪ insert w R) :=
      mem_filter.mpr ⟨xw,by rw [add30 G ds] at lo ⊢;omega⟩
    obtain ⟨i,hi,j,hj,ne⟩ := two_in (S:=links G Hᶜ x) (by omega)
    have ir := (mem_erase.mp (h hi)).2
    have jr := (mem_erase.mp (h hj)).2
    have l := f.pair.light
    have e := k.mass
    have m := heavy30 G kc (by omega) (h hi)
    have ij := all30 G (h hi) (by omega) (h hj) ne
    exact False.elim (p.no_sib g.turn xr (l.sub ir) (l.sub jr) (l.deg _ ir) (l.deg _ jr)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2 ij)
  exact ⟨_,p,s,a,xo,xd,xh,g.outer,b.board p lev two cov,rfl,cov⟩

lemma Tower30.lev (g : Tower30 G A H B D C x) : Level G A (Hᶜ ∪ B) 3 :=
  g.slab.light.turn g.p g.level g.slab.size

lemma Tower30.no (g : Tower30 G A H B D C x) (iD : i ∈ D \ C) : ¬ G.Adj x i :=
  fun h => (mem_sdiff.mp iD).2 (g.pair.symm ▸
    (show i ∈ links G Hᶜ x from mem_filter.mpr ⟨g.sub (mem_sdiff.mp iD).1,h⟩))

lemma Tower30.next (g : Tower30 G A H B D C x) (first : First30 G A) :
    ∃ z ∈ Hᶜ, z ∉ D ∧ Bright30 G (Hᶜ ∪ B) (insert z D) ∧ inside G D z = 3 := by
  obtain ⟨z,hz,dz,zl⟩ := first _ _ g.lev (g.board.light.slab g.p g.board.size)
  obtain ⟨zt,zo⟩ := mem_sdiff.mp hz
  have d := inside_split G g.board.light.sub z
  have k : inside G D z = 3 := by omega
  refine ⟨z,(mem_union.mp zt).resolve_right ?_,zo,g.board.light.join zt zo zl k,k⟩
  intro zb
  have := (inside_mono G g.sub z).trans (g.slab.light.ext g.p zb).le
  omega

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
structure Fail30 (A H B D C : Finset V) (x z : V) : Prop extends Tower30 G A H B D C x where
  ext : z ∈ Hᶜ
  zo : z ∉ D
  plus : Bright30 G (Hᶜ ∪ B) (insert z D)
  dz : inside G D z = 3
  miss : ¬ ∀ c ∈ C, G.Adj z c

variable {G} {A H B D C : Finset V} {x z i j : V}
lemma Fail30.one (f : Fail30 G A H B D C x z) (mi : i ∈ links G D z) :
    inside G (links G D z) i ≤ 1 := by
  by_contra! bad
  let N := links G D z
  obtain ⟨a,ha,b,hb,ne⟩ := two_in (S:=links G N i) (by rw [link_card];exact bad)
  have tri : ∀ j ∈ links G N i, Open30 G (Hᶜ ∪ B) {z,i,j} := by
    intro j hj
    obtain ⟨id',zi⟩ := mem_filter.mp mi
    obtain ⟨jn,ij⟩ := mem_filter.mp hj
    obtain ⟨jd,zj⟩ := mem_filter.mp jn
    have b := f.board.light
    have h := mem_insert_self z D
    have t := trio30 (f.plus.sub h) (b.sub id') (b.sub jd)
      (f.plus.deg _ h) (b.deg _ id') (b.deg _ jd) zi zj ij
    have c : ({z,i,j} : Finset V).card = 3 := by simp [zi.ne,zj.ne,ij.ne]
    rcases closed30 t c with u|⟨w,hw,all,k⟩
    · exact u
    have cov := f.cover _ k (by rw [card_insert_of_notMem (mem_sdiff.mp hw).2,c])
    apply False.elim
    apply f.miss
    intro q hq
    have eq := cov hq
    simp only [mem_insert,mem_singleton] at eq
    rcases eq with rfl|e|rfl|rfl
    · exact (all z (mem_insert_self _ _)).symm
    · exact False.elim (f.zo (e ▸ f.board.sub hq))
    · exact zi
    exact zj
  have za := (mem_filter.mp (mem_filter.mp ha).1).2
  have ia := (mem_filter.mp ha).2
  have nt : ({z,i,a} : Finset V) ≠ {z,i,b} := by
    intro e
    have h : a ∈ ({z,i,b} : Finset V) := e ▸ (show a ∈ ({z,i,a} : Finset V) by simp)
    simp [za.ne.symm,ia.ne.symm,ne.symm] at h
  exact disjoint_left.mp ((tri _ ha).sep (tri _ hb) f.p f.toTower30.lev nt)
    (mem_insert_self z _) (mem_insert_self z _)

lemma Fail30.subset (f : Fail30 G A H B D C x z) :
    links G D z ⊆ D \ C := by
  intro i hi
  refine mem_sdiff.mpr ⟨(mem_filter.mp hi).1,fun h => ?_⟩
  have sub : (links G D z).erase i ⊆ links G (links G D z) i := fun j hj =>
    mem_filter.mpr ⟨(mem_erase.mp hj).2,f.board.adj h
      (mem_filter.mp (mem_erase.mp hj).2).1 (mem_erase.mp hj).1⟩
  have a := card_le_card sub
  rw [card_erase_of_mem hi,link_card,f.dz,link_card] at a
  have := f.one hi
  omega

lemma Board30.strong (b : Board30 G H B C) (_p : Even30 G A) (di : i ∈ B \ C)
    (dj : j ∈ B \ C) (ij : G.Adj i j) (leaf : inside G (B \ C) i = 1) :
    2 ≤ inside G (B \ C) j := by
  have ib := (mem_sdiff.mp di).1
  have jb := (mem_sdiff.mp dj).1
  have a := inside_split G b.sub i
  have d := inside_split G b.sub j
  rw [b.touch di,leaf] at a
  rw [b.touch dj] at d
  obtain ⟨c,e⟩ := delete_data G ib
  obtain ⟨g,h⟩ := delete_data G (mem_erase.mpr ⟨ij.ne.symm,jb⟩ : j ∈ B.erase i)
  have m := inside_erase G ib j
  rw [if_pos ij] at m
  have l := twice_cap G ((B.erase i).erase j)
  have r := b.size
  have := b.light.mass
  rw [show ((B.erase i).erase j).card = 4 by omega] at l
  omega

lemma Fail30.isolate (f : Fail30 G A H B D C x z) :
    ∃ t ∈ links G D z, inside G (D \ C) t = 1 ∧
    ∀ j ∈ D \ C, G.Adj t j → 3 ≤ inside G (D \ C) j + (if G.Adj z j then 1 else 0) := by
  let N := links G D z
  let T := D \ C
  have sub : N ⊆ T := f.subset
  have nc : N.card = 3 := by rw [link_card,f.dz]
  have tc : T.card = 4 := f.board.count
  have q : (T \ N).card = 1 := by rw [card_sdiff_of_subset sub,tc,nc]
  obtain ⟨u,h⟩ := card_eq_one.mp q
  obtain ⟨ut,uo⟩ := mem_sdiff.mp (h.symm ▸ (mem_singleton_self u) : u ∈ T \ N)
  have e : T = insert u N := by
    ext i
    have r := congrArg (fun S : Finset V => i ∈ S) h
    simp at r
    specialize sub (x:=i)
    simp; tauto
  by_cases yes : ∀ i ∈ N, G.Adj u i
  · have all : N ⊆ links G N u := fun _ a => mem_filter.mpr ⟨a,yes _ a⟩
    have a := card_le_card all
    rw [nc,link_card] at a
    have m : twice G T = 6 := f.board.mass
    rw [e,twice_insert G uo] at m
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < N.card by omega)
    have d : inside G T i = 1 := by
      have b : inside G N i ≤ twice G N :=
        single_le_sum (f:=inside G N) (fun _ _ => Nat.zero_le _) hi
      rw [e,insert30 G uo,if_pos (yes i hi)]
      omega
    refine ⟨i,hi,d,fun j hj ij => ?_⟩
    have ju := one30 d.le hj ut ij (yes i hi).symm
    subst j
    have := inside_mono G sub u
    change 3 ≤ inside G T u + _
    omega
  push Not at yes
  obtain ⟨i,hi,no⟩ := yes
  have d : inside G T i = 1 := by
    refine le_antisymm ?_ (f.board.min f.p (sub hi))
    rw [e,insert30 G uo,if_neg no,zero_add]
    exact f.one hi
  refine ⟨i,hi,d,fun j hj ij => ?_⟩
  have ju : j ∈ insert u N := e ▸ (show j ∈ T from hj)
  have jn : j ∈ N := (mem_insert.mp ju).resolve_left (fun eq => no (eq ▸ ij.symm))
  have zj := (mem_filter.mp jn).2
  have b := f.board.strong f.p (sub hi) hj ij d
  rw [if_pos zj]
  omega

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
abbrev Back30 (H B D : Finset V) (x z : V) :=
  ((Hᶜ ∪ B)ᶜ ∪ insert z D).erase x

variable {G} {A H B D C : Finset V} {x z i t j : V}
lemma Fail30.xout (f : Fail30 G A H B D C x z) :
    x ∈ (Hᶜ ∪ B)ᶜ ∧ ¬ G.Adj x z ∧ x ∉ D := by
  obtain ⟨xh,xb⟩ := mem_sdiff.mp f.out
  have xo := mem_compl.mpr (show x ∉ Hᶜ ∪ B by simp [xh,xb])
  exact ⟨xo,fun h => f.zo (f.board.sub (f.pair.symm ▸
    (show z ∈ links G Hᶜ x from mem_filter.mpr ⟨f.ext,h⟩))),
    fun a => mem_compl.mp (f.sub a) xh⟩

lemma Fail30.rev (f : Fail30 G A H B D C x z) :
    Level G A (Back30 H B D x z) 3 := by
  have c : (insert z D).card = 7 := by rw [card_insert_of_notMem f.zo,f.board.size]
  have s := f.plus.turn f.p f.toTower30.lev (k:=4) c
  obtain ⟨xo,xz,_⟩ := f.xout
  have eq : (Hᶜ ∪ B)ᶜ = H \ B := by ext; simp
  have a : inside G (Hᶜ ∪ B)ᶜ x = 3 := by rw [eq,f.deg]
  have ds : Disjoint (Hᶜ ∪ B)ᶜ (insert z D) :=
    disjoint_left.mpr fun _ a b => mem_compl.mp a (f.plus.sub b)
  have v : links G D x = C := by
    rw [f.pair]
    apply Subset.antisymm (filter_subset_filter _ f.sub)
    change links G Hᶜ x ⊆ links G D x
    rw [←f.pair]
    intro i hi
    exact mem_filter.mpr ⟨f.board.sub hi,(mem_filter.mp (f.pair ▸ hi : i ∈ links G Hᶜ x)).2⟩
  apply down_level G s
  exact mem_filter.mpr ⟨mem_union_left _ xo,by
    rw [add30 G ds,a,insert30 G f.zo,if_neg (fun h => xz h.symm),← link_card,v,f.board.two]⟩

lemma Fail30.keep (f : Fail30 G A H B D C x z) : D ⊆ Back30 H B D x z :=
  fun _ h => mem_erase.mpr ⟨fun eq => f.xout.2.2 (eq ▸ h),
    mem_union_right _ (mem_insert_of_mem h)⟩

lemma Fail30.mass (f : Fail30 G A H B D C x z) (id' : i ∈ D) :
    (if G.Adj x i then 1 else 0) + inside G (Back30 H B D x z) i =
      2 + ((if G.Adj z i then 1 else 0) + inside G D i) := by
  have a := f.plus.shift f.p (mem_insert_of_mem id')
  rw [inside_erase G (mem_union_left (insert z D) f.xout.1) i,insert30 G f.zo] at a
  exact a

lemma Fail30.cent (f : Fail30 G A H B D C x z) (ic : i ∈ C) :
    G.Adj x i ∧ inside G (Back30 H B D x z) i = 6 := by
  have xi := (mem_filter.mp (f.pair ▸ ic : i ∈ links G Hᶜ x)).2
  have id' := f.board.sub ic
  have no : ¬ G.Adj z i := fun h => (mem_sdiff.mp (f.subset (mem_filter.mpr ⟨id',h⟩))).2 ic
  have a := f.mass id'
  rw [if_pos xi,if_neg no,f.board.top i ic] at a
  exact ⟨xi,by omega⟩

lemma Fail30.lightAt (f : Fail30 G A H B D C x z) (id' : i ∈ D \ C) :
    inside G (Back30 H B D x z) i =
      4 + inside G (D \ C) i + (if G.Adj z i then 1 else 0) := by
  have a := f.mass (mem_sdiff.mp id').1
  have m := inside_split G f.board.sub i
  rw [f.board.touch id'] at m
  rw [if_neg (f.toTower30.no id')] at a
  omega

lemma Fail30.stuck (f : Fail30 G A H B D C x z) :
    ∃ t ∈ links G D z, Open30 G (Back30 H B D x z) (insert t C) := by
  obtain ⟨t,tn,dt,block⟩ := f.isolate
  obtain ⟨id',tc⟩ := mem_sdiff.mp (f.subset tn)
  let W := Back30 H B D x z
  have tw := f.keep id'
  have cw := f.board.sub.trans f.keep
  have td : inside G W t = 6 := by rw [f.lightAt (f.subset tn),dt,if_pos (mem_filter.mp tn).2]
  have n : ∀ j ∈ D \ C, G.Adj t j → inside G W j ≠ 6 := by
    intro j hj tj
    have := block j hj tj
    rw [f.lightAt hj]
    omega
  have three : (insert t C).card = 3 := by rw [card_insert_of_notMem tc,f.board.two]
  have tcc : twice G C = 2 := by
    have a : across G C D = C.card*5 := ten_uniform f.board.top
    have b := twice_diff G f.board.sub
    have c := f.board.light.mass
    rw [f.board.two] at a
    rw [f.board.size] at c
    have := f.board.mass
    omega
  have k : Bright30 G W (insert t C) := by
    refine ⟨insert_subset tw cw,?_,?_⟩
    · rw [three,twice_insert G tc,tcc,f.board.touch (f.subset tn)]
    intro j hj
    rcases mem_insert.mp hj with rfl|jc
    · exact td
    exact (f.cent jc).2
  refine ⟨t,tn,?_⟩
  rcases closed30 k three with a|⟨v,hv,all,cl⟩
  · exact a
  obtain ⟨vw,vo⟩ := mem_sdiff.mp hv
  have vt := all t (mem_insert_self _ _)
  have vd : v ∉ D := fun h => n v (mem_sdiff.mpr ⟨h,fun c => vo (mem_insert_of_mem c)⟩)
    vt.symm (cl.deg _ (mem_insert_self _ _))
  have e : links G D v = insert t C := by
    symm
    apply eq_of_subset_of_card_le (show insert t C ⊆ links G D v from fun a ha =>
      mem_filter.mpr ⟨insert_subset id' f.board.sub ha,all _ ha⟩)
    rw [three,link_card]
    have d := f.board.size
    have ac := f.p.ac
    exact f.p.limit (by omega) (by omega) f.board.light.mass vd
  obtain ⟨w,hw,dw,ext⟩ := cl.grow f.p f.rev (by rw [card_insert_of_notMem vo,three])
  obtain ⟨ww,wo⟩ := mem_sdiff.mp hw
  obtain ⟨wv,wt⟩ := not_or.mp (mt mem_insert.mpr wo)
  rw [insert30 G vo,insert30 G tc] at dw
  have wd : w ∈ D := by
    by_contra h
    obtain ⟨i,ic,wi⟩ := (inside_pos G).mp (show 0 < inside G C w by split_ifs at dw <;> omega)
    have a := inside_split G f.keep i
    rw [f.board.top i ic,(f.cent ic).2] at a
    exact wv (one30 (by omega : inside G (Back30 H B D x z \ D) i ≤ 1)
      (mem_sdiff.mpr ⟨ww,h⟩) (mem_sdiff.mpr ⟨vw,vd⟩) wi.symm
      (all _ (mem_insert_of_mem ic)).symm)
  have wvc : ¬ G.Adj v w := fun h => wt (e ▸ (show w ∈ links G D v from mem_filter.mpr ⟨wd,h⟩))
  have wtc : ¬ G.Adj t w := fun h =>
    n w (mem_sdiff.mpr ⟨wd,fun c => wt (mem_insert_of_mem c)⟩) h (ext.deg _ (mem_insert_self _ _))
  rw [if_neg wvc,if_neg wtc] at dw
  have b := inside_card G C w
  rw [f.board.two] at b
  omega

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B D C J P : Finset V} {x z t : V}
lemma Even30.six (p : Even30 G A) (s : Level G A H 3)
    (tri : Bright30 G H P) (pc : P.card = 3) (jf : J ⊆ Hᶜ) (jc : J.card = 3)
    (deg : ∀ i ∈ J, inside G P i = 2) (high : ∀ i ∈ J, 4 ≤ inside G Hᶜ i) :
    False := by
  have sub : ∀ i ∈ Hᶜ, 0 < inside G P i → i ∈ J := by
    have a : across G J P = J.card * 2 := ten_uniform deg
    have b : across G P Hᶜ = P.card * 2 := ten_uniform fun _ h => tri.ext p h
    rw [across_diff G jf,across_sym G P J,across_sym G P (Hᶜ \ J)] at b
    intro i hi h
    by_contra no
    have le : inside G P i ≤ across G (Hᶜ \ J) P :=
      single_le_sum (f:=inside G P) (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hi,no⟩)
    omega
  obtain ⟨fc,fe⟩ := p.other s
  have n := p.ac
  rcases closed30 tri pc with o|⟨w,wo,_,k⟩
  · have dis : Disjoint Hᶜ P := disjoint_left.mpr fun _ h a => mem_compl.mp h (tri.sub a)
    obtain ⟨R,rf,rc,_,h,r,hr,d⟩ := color_peel G (by omega) fe dis (o.weak p s)
      o.deg (fun _ t => tri.ext p t)
    have eq : J = R := by
      apply eq_of_subset_of_card_le _ (by omega)
      intro i hi
      obtain ⟨u,hu,iu⟩ := (inside_pos G).mp (show 0 < inside G P i by rw [deg _ hi];decide)
      have e : links G Hᶜ u = links G R u := by
        symm
        apply eq_of_subset_of_card_le (show links G R u ⊆ links G Hᶜ u from filter_subset_filter _ rf)
        rw [link_card,link_card,tri.ext p hu,h _ hu]
      exact (mem_filter.mp (e ▸ (show i ∈ links G Hᶜ u from mem_filter.mpr ⟨jf hi,iu.symm⟩))).1
    have := deg r (eq.symm ▸ hr)
    omega
  have l := k.turn p s (k:=1) (by rw [card_insert_of_notMem (mem_sdiff.mp wo).2,pc])
  have weak := strong_weak G p.eight p.bad (level_core G p.b s (by decide))
  obtain ⟨u,uf,du⟩ := weak_point G weak (card_pos.mp (by omega))
  have d := Level.strong_deg G p.b l (by decide) u (mem_union_left _ uf)
  have dis : Disjoint Hᶜ (insert w P) := disjoint_left.mpr fun _ h a => mem_compl.mp h (k.sub a)
  rw [add30 G dis,insert30 G (mem_sdiff.mp wo).2] at d
  have := high u (sub u uf (by split at d <;> omega))
  omega

lemma Fail30.deny (f : Fail30 G A H B D C x z) : False := by
  obtain ⟨t,tn,o⟩ := f.stuck
  let W := Back30 H B D x z
  let J := insert t C
  let P := insert x (links G Wᶜ t)
  obtain ⟨td,zt⟩ := mem_filter.mp tn
  have xt := f.toTower30.no (f.subset tn)
  have xo : x ∈ Wᶜ := mem_compl.mpr (notMem_erase _ _)
  have xp : x ∈ P := mem_insert_self _ _
  have tt : t ∈ J := mem_insert_self _ _
  have no : x ∉ links G Wᶜ t := fun h => xt (mem_filter.mp h).2.symm
  have pc : P.card = 3 := by
    unfold P
    rw [card_insert_of_notMem no,link_card,o.light.ext f.p tt]
  have d : Disjoint Wᶜ J := disjoint_left.mpr fun _ h a => mem_compl.mp h (o.light.sub a)
  obtain ⟨fc,fe⟩ := f.p.other f.rev
  have n := f.p.ac
  have pos : 0 < inside G J x := by
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < C.card by rw [f.board.two];decide)
    exact (inside_pos G).mpr ⟨c,mem_insert_of_mem hc,(f.cent hc).1⟩
  obtain ⟨pd,deg⟩ := thirty_support G (by omega) fe d (o.weak f.p f.rev) o.deg
    (fun _ h => o.light.ext f.p h) tt xo pos (fun a => xt a.symm)
  have ps : P ⊆ insert x B := by
    intro u hu
    by_cases h : u = x
    · exact mem_insert.mpr (Or.inl h)
    have xu := thirty_clique G pc pd xp hu h
    have ou : u ∉ W := mem_compl.mp (mem_filter.mp ((mem_insert.mp hu).resolve_left h)).1
    have uh : u ∈ H := by
      by_contra no
      have uc : u ∈ C := f.pair.symm ▸ (show u ∈ links G Hᶜ x from mem_filter.mpr ⟨mem_compl.mpr no,xu⟩)
      exact ou (f.keep (f.board.sub uc))
    exact mem_insert_of_mem (by
      by_contra no
      have m : u ∈ (Hᶜ ∪ B)ᶜ := mem_compl.mpr (by simp [uh,no])
      exact ou (mem_erase.mpr ⟨h,mem_union_left _ m⟩))
  have b := f.slab.light
  have tri : Bright30 G H P := by
    refine ⟨ps.trans (insert_subset (mem_sdiff.mp f.out).1 b.sub),?_,?_⟩
    · have e : twice G P = P.card*2 := ten_uniform fun i hi =>
        le_antisymm (by have := deg30 G hi;omega) (pd i hi)
      omega
    intro i hi
    rcases mem_insert.mp (ps hi) with rfl|h
    · exact f.light
    exact b.deg _ h
  have jf : J ⊆ Hᶜ := (insert_subset td f.board.sub).trans f.sub
  apply f.p.six f.level tri pc jf o.size deg
  intro i h
  have iz : i ∈ insert z D := mem_insert_of_mem (insert_subset td f.board.sub h)
  have sub : insert z D ⊆ Hᶜ := insert_subset f.ext f.sub
  apply le_trans _ (inside_mono G sub i)
  rw [insert30 G f.zo]
  rcases mem_insert.mp h with rfl|hc
  · have a := inside_split G f.board.sub i
    have := f.board.min f.p (f.subset tn)
    rw [f.board.touch (f.subset tn)] at a
    rw [if_pos zt]
    omega
  rw [f.board.top _ hc]
  omega

lemma force30 (p : Even30 G A) (size : 11 ≤ A.card) (all : Have30 G A)
    (first : First30 G A) : Force30 G A := by
  intro H B s a x hx dx dh
  obtain ⟨D,t⟩ := a.lock p s size all hx dx dh
  obtain ⟨z,zf,zo,b,dz⟩ := t.next first
  have h : ∀ i ∈ links G Hᶜ x, G.Adj z i := by
    by_contra bad
    exact Fail30.deny ⟨t,zf,zo,b,dz,bad⟩
  refine ⟨insert z D,insert_subset zf t.sub,b,?_,t.board.sub.trans (subset_insert _ _),t.board.two,?_⟩
  · rw [card_insert_of_notMem zo,t.board.size]
  intro i hi
  rw [insert30 G zo,if_pos (h i hi),t.board.top _ hi]

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {H A B C : Finset V} {x y i j w : V}
lemma Slab30.base (a : Slab30 G H B) (p : Even30 G A) (s : Level G A H 3) :
    ∃ C, Board30 G H B C := by
  obtain ⟨D,x,y,z,d,zo,rfl,dz,zx⟩ := a.orient p s
  have n : 2 ≤ ((links G D z).erase y).card := by
    by_cases h : y ∈ links G D z
    · rw [card_erase_of_mem h,link_card,dz]
    rw [erase_eq_of_notMem h,link_card,dz];decide
  obtain ⟨C,csub,cc⟩ := exists_subset_card_eq n
  have m : ∀ i ∈ C, i ∈ D ∧ G.Adj z i ∧ i ≠ y := by
    intro i hi
    obtain ⟨iy,u⟩ := mem_erase.mp (csub hi)
    exact ⟨(mem_filter.mp u).1,(mem_filter.mp u).2,iy⟩
  refine ⟨C,a.light,a.size,fun i hi => mem_insert_of_mem (m i hi).1,cc,?_⟩
  intro i hi
  obtain ⟨id',zi,iy⟩ := m i hi
  have ix : i ≠ x := fun e => zx (e ▸ zi)
  rw [insert30 G zo,if_pos zi,d.center id' ix iy]

lemma Board30.not_parent (b : Board30 G H B C) (p : Even30 G A) (s : Level G A H 3)
    (xr : x ∈ roots G H) (lo : 2 ≤ inside G B x) :
    links G B x ⊆ B \ C := by
  intro i hi
  obtain ⟨ib,xi⟩ := mem_filter.mp hi
  refine mem_sdiff.mpr ⟨ib,fun h => ?_⟩
  have z := inside_erase G ib x
  obtain ⟨j,hj,xj⟩ := (inside_pos G).mp (show 0 < inside G (B.erase i) x by split at z <;> omega)
  obtain ⟨ji,jb⟩ := mem_erase.mp hj
  have d := b.light
  exact p.no_sib s xr (d.sub ib) (d.sub jb) (d.deg _ ib) (d.deg _ jb) xi xj (b.adj h jb ji)

lemma Board30.edge_wit (b : Board30 G H B C) (p : Even30 G A) (s : Level G A H 3)
    (all : ∀ i ∈ B \ C, ∃ x ∈ roots G H, G.Adj x i)
    (di : i ∈ B \ C) (dj : j ∈ B \ C) (ij : G.Adj i j) :
    ∃ w ∈ H \ B, inside G H w = 7 ∧ G.Adj i w ∧ G.Adj j w := by
  obtain ⟨x,xr,xi⟩ := all i di
  obtain ⟨y,yr,yj⟩ := all j dj
  have ib := (mem_sdiff.mp di).1
  have jb := (mem_sdiff.mp dj).1
  have d := b.light
  have n := p.n
  have l := p.ac
  obtain ⟨_,w,wh,dw,_,_,iw,jw⟩ := leaf_edge G p.eight p.bad (by omega) p.b s xr yr
    (d.sub ib) (d.deg _ ib) xi (d.sub jb) (d.deg _ jb) yj ij
  exact ⟨w,mem_sdiff.mpr ⟨wh,fun h => by have := d.deg _ h;omega⟩,dw,iw,jw⟩

section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {H A B C : Finset V} {x y i j w : V}
lemma Board30.same (b : Board30 G H B C)
    (all : ∀ i ∈ B \ C, ∃ x ∈ roots G H, G.Adj x i)
    (di : i ∈ B \ C) (high : 2 ≤ inside G (B \ C) i)
    (yw : y ∈ H \ B) (ww : w ∈ H \ B) (dy : inside G H y = 7)
    (dw : inside G H w = 7) (iy : G.Adj i y) (iw : G.Adj i w) :
    y = w := by
  obtain ⟨x,xr,xi⟩ := all i di
  obtain ⟨xh,dx⟩ := mem_filter.mp xr
  have lim : (links G (H \ B) i).card ≤ 2 := by
    have h := inside_split G b.light.sub i
    rw [b.light.deg _ (mem_sdiff.mp di).1] at h
    have a := inside_split G b.sub i
    rw [b.touch di] at a
    rw [link_card];omega
  have xo : x ∉ B := fun h => by have := b.light.deg _ h;omega
  exact card_two_unique lim (mem_filter.mpr ⟨mem_sdiff.mpr ⟨xh,xo⟩,xi.symm⟩)
    (mem_filter.mpr ⟨yw,iy⟩) (by intro e;subst y;omega)
    (mem_filter.mpr ⟨ww,iw⟩) (by intro e;subst w;omega)

end
lemma Board30.four (b : Board30 G H B C) (p : Even30 G A) (s : Level G A H 3)
    (all : ∀ i ∈ B \ C, ∃ x ∈ roots G H, G.Adj x i) : False := by
  let T := B \ C
  obtain ⟨i,di,high⟩ : ∃ i ∈ T, 2 ≤ inside G T i := by
    by_contra! bad
    have a : twice G T ≤ T.card*1 := ten_sum (fun _ h => Nat.le_of_lt_succ (bad _ h))
    have m : twice G T = 6 := b.mass
    have c : T.card = 4 := b.count
    omega
  obtain ⟨j,dj,ij⟩ := (inside_pos G).mp (show 0 < inside G T i by omega)
  obtain ⟨w,wo,dw,iw,_⟩ := b.edge_wit p s all di dj ij
  have sees : ∀ k ∈ T, G.Adj i k → G.Adj k w := by
    intro k dk ik
    obtain ⟨v,vo,dv,iv,kv⟩ := b.edge_wit p s all di dk ik
    exact b.same all di high vo wo dv dw iv iw ▸ kv
  have top : T ⊆ links G B w := by
    intro k dk
    refine mem_filter.mpr ⟨(mem_sdiff.mp dk).1,?_⟩
    by_cases e : k = i
    · exact e.symm ▸ iw.symm
    by_cases h : G.Adj i k
    · exact (sees k dk h).symm
    obtain ⟨v,tv,kv⟩ := (inside_pos G).mp (b.min p dk)
    have vi : v ≠ i := fun a => h (a ▸ kv.symm)
    have iv : G.Adj i v := by
      have s : links G T i ⊆ (T.erase i).erase k := fun u hu => by
        obtain ⟨ut,iu⟩ := mem_filter.mp hu
        exact mem_erase.mpr ⟨fun a => h (a ▸ iu),mem_erase.mpr ⟨iu.ne.symm,ut⟩⟩
      have c : T.card = 4 := b.count
      have eq := eq_of_subset_of_card_le s (by
        rw [card_erase_of_mem (mem_erase.mpr ⟨e,dk⟩),card_erase_of_mem di,link_card,c];omega)
      exact (mem_filter.mp (eq.symm ▸ (mem_erase.mpr ⟨kv.ne.symm,mem_erase.mpr ⟨vi,tv⟩⟩ :
        v ∈ (T.erase i).erase k) : v ∈ links G T i)).2
    have vh : 2 ≤ inside G T v := by
      by_contra! lt
      exact e (one30 (Nat.le_of_lt_succ lt) dk di kv.symm iv.symm)
    obtain ⟨u,uo,du,vu,ku⟩ := b.edge_wit p s all tv dk kv.symm
    exact (b.same all tv vh uo wo du dw vu (sees _ tv iv) ▸ ku).symm
  have d := card_le_card top
  have bc := b.size
  have a := p.ac
  have := p.limit (by omega) (by omega) b.light.mass (mem_sdiff.mp wo).2
  rw [link_card,show T.card = 4 from b.count] at d
  omega

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B D C : Finset V} {x y z i j r : V}
lemma Slab30.two (a : Slab30 G H B) (p : Even30 G A) (s : Level G A H 3)
    (xr : x ∈ roots G H) (yr : y ∈ roots G H) (ne : x ≠ y)
    (dx : 2 ≤ inside G B x) (dy : 2 ≤ inside G B y) : False := by
  obtain ⟨C,b⟩ := a.base p s
  have d : Disjoint (links G B x) (links G B y) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨ib,xi⟩ := mem_filter.mp hi
    exact ne (leaf_unique G p.b s xr yr (a.light.sub ib) (a.light.deg _ ib)
      xi (mem_filter.mp hj).2)
  have e := eq_of_subset_of_card_le
    (union_subset (b.not_parent p s xr dx) (b.not_parent p s yr dy))
    (by rw [card_union_of_disjoint d,b.count,link_card,link_card];omega)
  apply b.four p s
  intro i hi
  rcases mem_union.mp (e.symm ▸ hi : i ∈ links G B x ∪ links G B y) with h|h
  · exact ⟨x,xr,(mem_filter.mp h).2⟩
  exact ⟨y,yr,(mem_filter.mp h).2⟩

lemma rewind30 (p : Even30 G A) (s : Level G A H 3)
    (a : Zero30 G H D i j z) (xh : x ∈ H) (xo : x ∉ insert z D)
    (xl : inside G H x = 6) (dx : inside G (insert z D) x = 3)
    (yr : y ∈ roots G H) (yo : y ∉ insert z D) (yx : G.Adj y x)
    (dy : inside G (insert z D) y = 1) : False := by
  have yz : y ≠ z := fun e => yo (mem_insert.mpr (Or.inl e))
  have miss : ¬ G.Adj z x := fun h =>
    yz (leaf_unique G p.b s yr a.root xh xl yx h)
  rw [insert30 G a.out,if_neg miss,zero_add] at dx
  have xn : x ∉ D := fun h => xo (mem_insert_of_mem h)
  have b := a.pair.light.join xh xn xl dx
  have l := b.slab p (by rw [card_insert_of_notMem xn,a.pair.size])
  have n := level_indep G p.b s (by decide) a.root yr
  rw [insert30 G a.out,if_neg n,zero_add] at dy
  apply l.two p s yr a.root yz
  · rw [insert30 G xn,if_pos yx.symm,dy]
  rw [insert30 G xn,if_neg (fun h => miss h.symm),a.deg]

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H W B D : Finset V} {x y z i j c u v : V}
lemma split30 (p : Even30 G A) (a : Bright30 G H B) (bc : B.card = 6)
    (xo : x ∉ B) (yo : y ∉ B) (yx : G.Adj y x)
    (dx : inside G B x = 3) (dy : inside G B y = 1)
    (uo : u ∉ B) (ux : u ≠ x) (uy : G.Adj u y) (uw : 3 ≤ inside G B u)
    (vo : v ∉ B) (vx : G.Adj v x) (vy : G.Adj v y) (vw : 2 ≤ inside G B v)
    (vu : v ≠ u) : False := by
  have yo' : y ∉ insert x B := by simp [yx.ne,yo]
  have uo' : u ∉ insert y (insert x B) := by simp [uy.ne,ux,uo]
  have vo' : v ∉ insert u (insert y (insert x B)) := by simp [vu,vy.ne,vx.ne,vo]
  have n := p.ac
  have ec : (insert v (insert u (insert y (insert x B)))).card = 10 := by
    rw [card_insert_of_notMem vo',card_insert_of_notMem uo',card_insert_of_notMem yo',
      card_insert_of_notMem xo,bc]
  have cap := p.cap (D:=insert v (insert u (insert y (insert x B)))) (by omega) (by omega)
  rw [twice_insert G vo',twice_insert G uo',twice_insert G yo',twice_insert G xo,
    insert30 G uo',insert30 G yo',insert30 G yo',insert30 G xo,insert30 G xo,insert30 G xo,
    if_pos yx.symm,if_pos uy.symm,if_pos vy.symm,if_pos vx.symm] at cap
  have := a.mass
  omega

lemma reversed30 (p : Even30 G A) (s : Level G A W 3)
    (d : Pair30 G H D i j) (zo : z ∉ D) (zi : ¬ G.Adj z i)
    (a : Bright30 G H (insert z D))
    (sub : insert z D ⊆ W) (rev : ∀ l ∈ insert z D, inside G W l = 2 + inside G (insert z D) l)
    (xh : x ∈ W) (xo : x ∉ insert z D)
    (xl : inside G W x = 6) (dx : inside G (insert z D) x = 3)
    (yr : y ∈ roots G W) (yo : y ∉ insert z D) (yx : G.Adj y x)
    (dy : inside G (insert z D) y = 1) : False := by
  let R := insert z D
  have n := p.n
  have ac := p.ac
  have b : R.card = 6 := by unfold R; rw [card_insert_of_notMem zo,d.size]
  have ib : i ∈ R := mem_insert_of_mem d.left
  have jb : j ∈ R := mem_insert_of_mem d.right
  have zb : z ∈ R := mem_insert_self _ _
  have ij := d.sep
  have iz : i ≠ z := fun e => zo (e ▸ d.left)
  have jz : j ≠ z := fun e => zo (e ▸ d.right)
  have dz : inside G D z = 3 := by
    have m := a.mass
    rw [twice_insert G zo,card_insert_of_notMem zo] at m
    have := d.light.mass
    omega
  have ir : i ∈ roots G W := mem_filter.mpr ⟨sub ib,by
    rw [rev _ ib,insert30 G zo,if_neg zi,d.tip]⟩
  have zr : z ∈ roots G W := mem_filter.mpr ⟨sub zb,by
    rw [rev _ zb,insert30 G zo,if_neg (G.loopless.irrefl z),dz]⟩
  have yi : y ≠ i := fun e => yo (e.symm ▸ ib)
  have yz : y ≠ z := fun e => yo (e.symm ▸ zb)
  have no : ∀ r ∈ roots G W, r ∈ R → ¬ G.Adj x r := by
    intro r rr rb xr
    exact yo ((leaf_unique G p.b s yr rr xh xl yx xr.symm).symm ▸ rb)
  obtain ⟨c,cb,yc⟩ := (inside_pos G).mp (show 0 < inside G R y by exact dy.symm ▸ Nat.zero_lt_one)
  have single : ∀ l ∈ R, G.Adj y l → c = l := fun _ h yh => one30 dy.le cb h yc yh
  have cz : c ≠ z := fun e => level_indep G p.b s (by decide) yr zr (e ▸ yc)
  have ci : c ≠ i := fun e => level_indep G p.b s (by decide) yr ir (e ▸ yc)
  have cd := (mem_insert.mp cb).resolve_left cz
  have cj : c ≠ j := by
    intro e
    subst c
    have h := rev _ jb
    rw [insert30 G zo,d.symm.tip] at h
    by_cases zj : G.Adj z j
    · rw [if_pos zj] at h
      exact yz (leaf_unique G p.b s yr zr (sub jb) (by omega) yc zj)
    rw [if_neg zj] at h
    exact level_indep G p.b s (by decide) yr (mem_filter.mpr ⟨sub jb,by omega⟩) yc
  have ic := d.edge cd ci cj
  have zc : G.Adj z c := by
    by_contra miss
    have h := rev _ cb
    rw [insert30 G zo,d.center cd ci cj,if_neg miss] at h
    exact yi (leaf_unique G p.b s yr ir (sub cb) (by omega) yc ic)
  have dc := rev _ cb
  rw [insert30 G zo,d.center cd ci cj,if_pos zc] at dc
  obtain ⟨u,uw,du,yu,iu,zu,cu⟩ := common_heavy G p.eight p.bad (by omega) p.b s
    yr ir zr yi yz iz (sub cb) (by omega) yc ic zc
  have uo : u ∉ R := fun h => cu.ne (single u h yu)
  have ux : u ≠ x := fun h => by subst u;omega
  have xc : ¬ G.Adj x c := by
    intro h
    have e := inside_split G sub c
    rw [insert30 G zo,d.center cd ci cj,if_pos zc] at e
    have yh := (mem_filter.mp yr).1
    exact ux (card_two_unique (S:=links G (W \ R) c)
      (by rw [link_card];change inside G (W \ insert z D) c ≤ 2;omega)
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨yh,yo⟩,yc.symm⟩)
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨uw,uo⟩,cu⟩) yu.ne.symm
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨xh,xo⟩,h.symm⟩) yx.ne.symm)
  have xj : G.Adj x j := by
    by_contra xj
    have sub' : links G R x ⊆ ((D.erase i).erase j).erase c := by
      intro r hr
      obtain ⟨rb,xr⟩ := mem_filter.mp hr
      have rd := (mem_insert.mp rb).resolve_left (fun e => no _ zr zb (e ▸ xr))
      refine mem_erase.mpr ⟨fun e => xc (e ▸ xr),mem_erase.mpr ⟨?_,
        mem_erase.mpr ⟨fun e => no _ ir ib (e ▸ xr),rd⟩⟩⟩
      exact fun e => xj (e ▸ xr)
    have := card_le_card sub'
    rw [link_card,card_erase_of_mem (mem_erase.mpr ⟨cj,mem_erase.mpr ⟨ci,cd⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨ij.symm,d.right⟩),card_erase_of_mem d.left,d.size] at this
    exact False.elim (by unfold R at this;omega)
  have h := rev _ jb
  rw [insert30 G zo,d.symm.tip] at h
  have zj : G.Adj z j := by
    by_contra miss
    rw [if_neg miss] at h
    exact no _ (mem_filter.mpr ⟨sub jb,by omega⟩) jb xj
  rw [if_pos zj] at h
  obtain ⟨_,v,vw,dv,yv,zv,xv,jv⟩ := leaf_edge G p.eight p.bad (by omega) p.b s
    yr zr xh xl yx (sub jb) (by omega) zj xj
  have vo : v ∉ R := by
    intro h
    exact xc ((single v h yv).symm ▸ xv)
  have vu : v ≠ u := by
    intro e
    subst v
    have q := p.limit (by omega : 4 ≤ R.card) (by omega) a.mass uo
    have lo := sizeThree30 ib jb cb ij ci.symm cj.symm iu.symm jv.symm cu.symm
    have r := insert30 G zo u
    rw [if_pos zu] at r
    have lo' := sizeThree30 d.left d.right cd ij ci.symm cj.symm iu.symm jv.symm cu.symm
    unfold R at q
    omega
  exact split30 p a b xo yo yx dx dy uo ux yu.symm
    (sizeThree30 ib zb cb iz ci.symm cz.symm iu.symm zu.symm cu.symm)
    vo xv.symm yv.symm (size30 zb jb jz.symm zv.symm jv.symm) vu

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
structure Child30 (A H B : Finset V) (x y : V) : Prop where
  p : Even30 G A
  level : Level G A H 3
  size : 11 ≤ A.card
  slab : Slab30 G H B
  xr : x ∈ roots G H
  xo : x ∉ B
  xb : inside G B x = 2
  yh : y ∈ H
  yo : y ∉ B
  yb : inside G B y = 2
  yl : inside G H y = 6
  xy : G.Adj x y

variable {G} {A H B : Finset V} {x y : V}
lemma Slab30.last (a : Slab30 G H B) (p : Even30 G A) (s : Level G A H 3)
    (size : 11 ≤ A.card) (all : Have30 G A)
    (xr : x ∈ roots G H) (xo : x ∈ H \ B) (dx : inside G (H \ B) x = 3)
    (yo : y ∈ H \ B) (dy : inside G (H \ B) y = 4)
    (yx : G.Adj y x) (h : 7 ≤ inside G H y) : False := by
  obtain ⟨D,i,j,z,b⟩ := a.bridge p s size all
  let R := insert z D
  let W := (H \ B) ∪ R
  have d : Disjoint (H \ B) R := disjoint_left.mpr fun _ a c =>
    mem_compl.mp (b.outer c) (mem_sdiff.mp a).1
  have xw : x ∈ W := mem_union_left _ xo
  have yw : y ∈ W := mem_union_left _ yo
  have xo' := disjoint_left.mp d xo
  have yo' := disjoint_left.mp d yo
  have dl := Level.strong_deg G p.b b.turn (by decide) y yw
  have u := inside_add G p.eight y H
  have v := inside_mono G b.outer y
  rw [add30 G d] at dl
  have ey : inside G R y = 1 := by change inside G R y ≤ _ at v;omega
  have yr : y ∈ roots G W := mem_filter.mpr ⟨yw,by rw [add30 G d,dy,ey]⟩
  have xl := Level.strong_deg G p.b b.turn (by decide) x xw
  have l := inside_add G p.eight x H
  have m := inside_mono G b.outer x
  have q := (mem_filter.mp xr).2
  have ex : inside G R x = 3 := by
    by_contra n
    rw [add30 G d] at xl
    have xx : x ∈ roots G W :=
      mem_filter.mpr ⟨xw,by rw [add30 G d];unfold R at *;omega⟩
    exact level_indep G p.b b.turn (by decide) yr xx yx
  have xh : inside G W x = 6 := by rw [add30 G d,dx,ex]
  rcases b.shape with f|f
  · exact rewind30 p b.turn f xw xo' xh ex yr yo' yx ey
  obtain ⟨T,k,r,w,t,wo,e,_,wk⟩ := f.orient p (a.light.turn p s a.size)
  have rel : (Hᶜ ∪ B)ᶜ = H \ B := by ext;simp
  have rw' : ∀ u ∈ R, inside G W u = 2 + inside G R u := by
    intro u hu
    unfold W
    rw [←rel]
    exact f.light.shift p hu
  have sub : R ⊆ W := subset_union_right
  change R = _ at e
  rw [e] at sub rw' xo' yo' ex ey
  exact reversed30 p b.turn t wo wk (e ▸ (show Bright30 G (Hᶜ ∪ B) R from f.light))
    sub rw' xw xo' xh ex yr yo' yx ey

lemma first30 (p : Even30 G A) (size : 11 ≤ A.card) (all : Have30 G A)
    (child : ∀ H B x y, Child30 G A H B x y → False) : First30 G A := by
  intro H B s a
  by_contra! bad
  have lev := a.light.turn p s (k:=3) a.size
  obtain ⟨x,xo,dx⟩ := p.next lev (by decide)
  have root : ∀ x ∈ H \ B, inside G (H \ B) x = 3 →
      x ∈ roots G H ∧ inside G B x = 2 := by
    intro r hr dr
    obtain ⟨rh,ro⟩ := mem_sdiff.mp hr
    have := bad _ hr dr
    have b := inside_split G a.light.sub r
    have c := a.size
    have := p.limit (by omega) (by omega) a.light.mass ro
    have := Level.strong_deg G p.b s (by decide) r rh
    exact ⟨mem_filter.mpr ⟨rh,by omega⟩,by omega⟩
  obtain ⟨xr,xb⟩ := root _ xo dx
  obtain ⟨c,e,w⟩ := p.residue lev (by decide)
  obtain ⟨ec,ee⟩ := delete_data G xo
  have we : Weak G ((H \ B).erase x) := fun t => w (strong_mono G t (erase_subset _ _))
  obtain ⟨y,hy,d⟩ := weak_point G we (card_pos.mp (by omega))
  have := color_min G (by omega) (by omega) we hy
  obtain ⟨ne,yo⟩ := mem_erase.mp hy
  have eq := inside_erase G xo y
  by_cases xy : G.Adj x y
  · rw [if_pos xy] at eq
    have dy : inside G (H \ B) y = 4 := by omega
    have yh := (mem_sdiff.mp yo).1
    have l := Level.strong_deg G p.b s (by decide) y yh
    have m := inside_split G a.light.sub y
    by_cases h : 7 ≤ inside G H y
    · exact a.last p s size all xr xo dx yo dy xy.symm h
    have z : inside G H y ≠ 5 := fun t =>
      level_indep G p.b s (by decide) xr (mem_filter.mpr ⟨yh,t⟩) xy
    exact child H B x y ⟨p,s,size,a,xr,(mem_sdiff.mp xo).2,xb,yh,
      (mem_sdiff.mp yo).2,by omega,by omega,xy⟩
  rw [if_neg xy] at eq
  obtain ⟨yr,yb⟩ := root _ yo (by omega)
  exact a.two p s xr yr ne.symm xb.ge yb.ge

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B : Finset V} {x y i j u v w : V}
abbrev Block30 (B : Finset V) (x y : V) := insert y (insert x B)

lemma Child30.data (a : Child30 G A H B x y) :
    Block30 B x y ⊆ H ∧ (Block30 B x y).card = 8 ∧ twice G (Block30 B x y) = 34 ∧
    across G (Block30 B x y) H = 47 ∧ across G (Block30 B x y) Hᶜ = 17 := by
  have yo : y ∉ insert x B := by simp [a.xy.ne.symm,a.yo]
  have d := a.slab.light
  have c := a.slab.size
  obtain ⟨xh,dx⟩ := mem_filter.mp a.xr
  have dc : (Block30 B x y).card = 8 := by
    rw [Block30,card_insert_of_notMem yo,card_insert_of_notMem a.xo,c]
  have b : across G B H = B.card*6 := ten_uniform d.deg
  have m : across G (Block30 B x y) H = 47 := by
    unfold Block30 across
    rw [sum_insert yo,sum_insert a.xo,dx,a.yl]
    change 6 + (5 + across G B H) = 47
    rw [b,c]
  have q := across_compl G a.p.eight (Block30 B x y) H
  refine ⟨insert_subset a.yh (insert_subset xh d.sub),dc,?_,m,by omega⟩
  rw [Block30,twice_insert G yo,twice_insert G a.xo,insert30 G a.xo,if_pos a.xy,a.yb,a.xb]
  have := d.mass
  omega

lemma Child30.demand (a : Child30 G A H B x y)
    (wh : w ∈ H) (wo : w ∉ Block30 B x y) :
    inside G (Block30 B x y) w + 3 ≤ inside G H w := by
  obtain ⟨sub,c,e,m,_⟩ := a.data
  have n := a.size
  have s := a.level.size
  have h := a.level.edges
  have eq := a.p.ae
  have dc := card_sdiff_of_subset sub
  have fe := twice_diff G sub
  obtain ⟨r,t⟩ := delete_data G (mem_sdiff.mpr ⟨wh,wo⟩ : w ∈ H \ Block30 B x y)
  have b := a.p.cap (D:=(H \ Block30 B x y).erase w) (by omega) (by omega)
  have := inside_split G sub w
  omega

lemma Child30.skip (a : Child30 G A H B x y) (ii : i ∈ links G B y)
    (uu : u ∈ links G B x) : i ≠ u := by
  intro h
  subst u
  obtain ⟨ib,yi⟩ := mem_filter.mp ii
  have b := a.slab.light
  exact a.p.no_sib a.level a.xr a.yh (b.sub ib) a.yl (b.deg _ ib) a.xy
    (mem_filter.mp uu).2 yi

lemma Child30.heavy (a : Child30 G A H B x y)
    (ii : i ∈ links G B y) (uu : u ∈ links G B x) (iu : G.Adj i u)
    (d : 4 ≤ inside G B i)
    (wh : w ∈ H) (wb : w ∉ B) (wx : w ≠ x)
    (iw : G.Adj i w) (uw : G.Adj u w) (yw : G.Adj y w) :
    inside G H w ≠ 6 := by
  intro dw
  obtain ⟨ib,yi⟩ := mem_filter.mp ii
  obtain ⟨ub,xu⟩ := mem_filter.mp uu
  have b := a.slab.light
  have h := b.sub ib
  have k := b.deg i ib
  have yo : y ∉ insert x B := by simp [a.xy.ne.symm,a.yo]
  have wo : w ∉ Block30 B x y := by simp [Block30,yw.ne.symm,wx,wb]
  have uw' := trio30 h wh (b.sub ub) k dw (b.deg _ ub) iw iu uw.symm
  have yw' := trio30 h wh a.yh k dw a.yl iw yi.symm yw.symm
  have ne : ({i,w,u} : Finset V) ≠ {i,w,y} := by
    intro e
    have m : u ∈ ({i,w,y} : Finset V) := e ▸ (show u ∈ ({i,w,u} : Finset V) by simp)
    have uy : u ≠ y := fun h => a.yo (h ▸ ub)
    simp [iu.ne.symm,uw.ne,uy] at m
  obtain ⟨v,vh,T,ht,vo,all,_⟩ := forks30 a.p a.level uw' yw'
    (by simp [iw.ne,iu.ne,uw.ne.symm]) (by simp [iw.ne,yi.ne.symm,yw.ne.symm])
    ne ⟨i,by simp⟩
  have ti : i ∈ T := by rcases ht with rfl|rfl <;> simp
  have tw : w ∈ T := by rcases ht with rfl|rfl <;> simp
  have vi := all _ ti
  have vw := all _ tw
  have vb : v ∈ B := by
    by_contra no
    have sub : ({y,w,v} : Finset V) ⊆ links G (H \ B) i := by
      refine insert_subset (mem_filter.mpr ⟨mem_sdiff.mpr ⟨a.yh,a.yo⟩,yi.symm⟩)
        (insert_subset (mem_filter.mpr ⟨mem_sdiff.mpr ⟨wh,wb⟩,iw⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨vh,no⟩,vi.symm⟩)))
    have vy : v ≠ y := by
      intro e
      subst v
      rcases ht with rfl|rfl
      · exact a.p.no_sib a.level a.xr a.yh (b.sub ub) a.yl (b.deg _ ub) a.xy xu
          (all _ (by simp))
      exact vo (by simp)
    have l := card_le_card sub
    simp [link_card,yw.ne,vy.symm,vw.ne.symm] at l
    have := inside_split G b.sub i
    omega
  have vu : v ≠ u := by
    intro e
    subst v
    rcases ht with rfl|rfl
    · exact vo (by simp)
    exact a.p.no_sib a.level a.xr a.yh (b.sub ub) a.yl (b.deg _ ub) a.xy xu
      (all _ (by simp)).symm
  have high := sizeThree30 ib ub vb iu.ne vi.ne.symm vu.symm iw.symm uw.symm vw.symm
  have l := a.demand wh wo
  rw [Block30,insert30 G yo,insert30 G a.xo,if_pos yw] at l
  omega

lemma Child30.support (a : Child30 G A H B x y)
    (ii : i ∈ links G B y) (jj : j ∈ links G B y) (ij : i ≠ j)
    (uu : u ∈ links G B x) (iu : G.Adj i u) (d : 4 ≤ inside G B i)
    (no : ¬ (G.Adj i j ∧ G.Adj j u)) :
    ∃ w ∈ H \ Block30 B x y, inside G H w = 7 ∧ G.Adj x w ∧ G.Adj y w ∧
      G.Adj i w ∧ G.Adj u w := by
  obtain ⟨ib,yi⟩ := mem_filter.mp ii
  obtain ⟨ub,xu⟩ := mem_filter.mp uu
  have b := a.slab.light
  have xi : ¬ G.Adj x i := fun h => a.p.no_sib a.level a.xr a.yh (b.sub ib)
    a.yl (b.deg _ ib) a.xy h yi
  have uy : u ≠ y := fun e => a.yo (e ▸ ub)
  have xr := (mem_filter.mp a.xr).1
  have tr := light_root G xr (b.sub ub) (b.deg _ ub) xu
  have yr := light_root G xr a.yh a.yl a.xy
  have di := inside_erase G xr i
  rw [if_neg xi,b.deg _ ib] at di
  have n := a.p.n
  have ac := a.size
  obtain ⟨w,h,dw,uw,yw,iw⟩ := common_light G a.p.eight a.p.bad (by omega)
    a.p.b (down_level G a.level a.xr) tr yr uy (mem_erase.mpr ⟨fun e => a.xo (e ▸ ib),b.sub ib⟩)
    (by omega) iu.symm yi
  obtain ⟨wx,wh⟩ := mem_erase.mp h
  have wb : w ∉ B := by
    intro wb
    have g : (links G B y).card ≤ 2 := by rw [link_card,a.yb]
    have wj := card_two_unique g ii (mem_filter.mpr ⟨wb,yw⟩) iw.ne.symm jj ij.symm
    exact no ⟨wj ▸ iw,wj ▸ uw.symm⟩
  have m := a.heavy ii uu iu d wh wb wx iw uw yw
  have t := inside_erase G xr w
  rw [dw] at t
  have xw : G.Adj x w := by by_contra bad;rw [if_neg bad] at t;omega
  rw [if_pos xw] at t
  exact ⟨w,mem_sdiff.mpr ⟨wh,by simp [Block30,yw.ne.symm,wx,wb]⟩,t,xw,yw,iw,uw⟩

lemma Child30.joint (a : Child30 G A H B x y)
    (ii : i ∈ links G B y) (jj : j ∈ links G B y) (ne : i ≠ j)
    (uu : u ∈ links G B x) (vv : v ∈ links G B x) (uv : u ≠ v)
    (iu : G.Adj i u) (iv : G.Adj i v) (d : 4 ≤ inside G B i) :
    G.Adj i j := by
  by_contra no
  obtain ⟨w,hw,dw,xw,yw,iw,uw⟩ := a.support ii jj ne uu iu d (fun h => no h.1)
  obtain ⟨z,hz,_,_,_,iz,vz⟩ := a.support ii jj ne vv iv d (fun h => no h.1)
  have m := a.slab.light
  have b := (mem_filter.mp ii).1
  have hi := m.deg _ b
  have wo : w ∉ B := fun h => (mem_sdiff.mp hw).2 (mem_insert_of_mem (mem_insert_of_mem h))
  have zo : z ∉ B := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem (mem_insert_of_mem h))
  have lim := inside_split G m.sub i
  have wz : w = z := card_two_unique (S:=links G (H \ B) i) (by rw [link_card];omega)
    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨a.yh,a.yo⟩,(mem_filter.mp ii).2.symm⟩)
    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1,wo⟩,iw⟩) yw.ne.symm
    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,zo⟩,iz⟩)
    (by intro e;exact (mem_sdiff.mp hz).2 (mem_insert.mpr (Or.inl e)))
  subst z
  have lo := sizeThree30 b (mem_filter.mp uu).1 (mem_filter.mp vv).1 iu.ne iv.ne uv
    iw.symm uw.symm vz.symm
  have high := a.demand (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2
  have yo : y ∉ insert x B := by simp [a.xy.ne.symm,a.yo]
  rw [Block30,insert30 G yo,insert30 G a.xo,if_pos xw,if_pos yw] at high
  omega

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B : Finset V} {x y i j u v : V}
lemma Child30.hit (a : Child30 G A H B x y)
    (ii : i ∈ links G B y) (jj : j ∈ links G B y) (ne : i ≠ j)
    (uu : u ∈ links G B x) (vv : v ∈ links G B x)
    (iu : G.Adj i u) (jv : G.Adj j v)
    (ju : ¬ G.Adj j u) (iv : ¬ G.Adj i v)
    (di : 4 ≤ inside G B i) (dj : 4 ≤ inside G B j) : False := by
  obtain ⟨w,hw,dw,xw,yw,iw,uw⟩ := a.support ii jj ne uu iu di (fun h => ju h.2)
  obtain ⟨r,hr,_,xr,yr,jr,vr⟩ := a.support jj ii ne.symm vv jv dj (fun h => iv h.2)
  have yo : y ∉ insert x B := by simp [a.xy.ne.symm,a.yo]
  have wo := (mem_sdiff.mp hw).2
  have ro := (mem_sdiff.mp hr).2
  have ib := (mem_filter.mp ii).1
  have jb := (mem_filter.mp jj).1
  have ub := (mem_filter.mp uu).1
  have vb := (mem_filter.mp vv).1
  have rw' : r ≠ w := by
    intro e
    subst r
    have lo := sizeThree30 ib jb ub ne iu.ne (a.skip jj uu) iw.symm jr.symm uw.symm
    have high := a.demand (mem_sdiff.mp hw).1 wo
    rw [Block30,insert30 G yo,insert30 G a.xo,if_pos xw,if_pos yw] at high
    omega
  have rc : r ∉ insert w (Block30 B x y) := by simp [rw',ro]
  obtain ⟨_,c,e,_,_⟩ := a.data
  have size := a.size
  have m : (insert r (insert w (Block30 B x y))).card = 10 := by
    rw [card_insert_of_notMem rc,card_insert_of_notMem wo,c]
  have cap := a.p.cap (D:=insert r (insert w (Block30 B x y))) (by omega) (by omega)
  rw [m,twice_insert G rc,twice_insert G wo,insert30 G wo,e,Block30,
    insert30 G yo,insert30 G yo,insert30 G a.xo,insert30 G a.xo,if_pos xr,if_pos yr,
    if_pos xw,if_pos yw] at cap
  have := size30 ib ub iu.ne iw.symm uw.symm
  have := size30 jb vb jv.ne jr.symm vr.symm
  omega

lemma Child30.nonuniv (a : Child30 G A H B x y)
    (ii : i ∈ links G B y) (jj : j ∈ links G B y) (ij : i ≠ j)
    (di : inside G B i ≤ 4) (dj : inside G B j ≤ 4) : False := by
  obtain ⟨u,uu,v,vv,vu⟩ := two_in (S:=links G B x) (by rw [link_card,a.xb])
  obtain ⟨C,b⟩ := a.slab.base a.p a.level
  have ut := b.not_parent a.p a.level a.xr a.xb.ge uu
  have vt := b.not_parent a.p a.level a.xr a.xb.ge vv
  have it : i ∈ B \ C := mem_sdiff.mpr ⟨(mem_filter.mp ii).1,fun h => by have := b.top _ h;omega⟩
  have jt : j ∈ B \ C := mem_sdiff.mpr ⟨(mem_filter.mp jj).1,fun h => by have := b.top _ h;omega⟩
  have iu := a.skip ii uu
  have ju := a.skip jj uu
  have iv := a.skip ii vv
  have jv := a.skip jj vv
  have uv := vu.symm
  have t : B \ C = {i,j,u,v} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset it (insert_subset jt
      (insert_subset ut (singleton_subset_iff.mpr vt))))
    simp [b.count,ij,iu,iv,ju,jv,uv]
  obtain ⟨ub,xu⟩ := mem_filter.mp uu
  obtain ⟨vb,xv⟩ := mem_filter.mp vv
  have no := a.p.no_sib a.level a.xr (b.light.sub ub) (b.light.sub vb)
    (b.light.deg _ ub) (b.light.deg _ vb) xu xv
  have de := b.mass
  rw [t] at de
  have e := inside_split G b.sub i
  have f := inside_split G b.sub j
  rw [b.touch it,t] at e
  rw [b.touch jt,t] at f
  have g := b.min a.p ut
  have h := b.min a.p vt
  rw [t] at g h
  simp [twice,inside,-sum_boole,ij,iu,iv,ju,jv,uv,no,mt SimpleGraph.Adj.symm no] at de e f g h
  simp only [G.adj_comm j i,G.adj_comm u i,G.adj_comm v i,G.adj_comm u j,G.adj_comm v j] at de e f g h
  change inside G B i = _ at e
  change inside G B j = _ at f
  have j1 := a.joint ii jj ij uu vv uv
  have j2 := a.joint jj ii ij.symm uu vv uv
  have h1 := a.hit ii jj ij uu vv
  have h2 := a.hit ii jj ij vv uu
  clear t ut vt it jt ub vb b iu ju iv jv
  split_ifs at e f g h de <;>
    first
    | omega
    | exact (by assumption : ¬G.Adj i j) (j1 (by assumption) (by assumption) (by omega))
    | exact (by assumption : ¬G.Adj i j) (j2 (by assumption) (by assumption) (by omega)).symm
    | exact h1 (by assumption) (by assumption) (by assumption) (by assumption) (by omega) (by omega)
    | exact h2 (by assumption) (by assumption) (by assumption) (by assumption) (by omega) (by omega)

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B Q : Finset V} {x y i j u : V}
lemma Child30.limit (a : Child30 G A H B x y)
    (ii : i ∈ links G B y) (jj : j ∈ links G B y) (ij : i ≠ j)
    (hi : inside G B i = 5) (high : 4 ≤ inside G B j)
    (qf : Q ⊆ Hᶜ) (qc : Q.card = 4)
    (re : twice G (Hᶜ \ Q) + 12 = 6*(Hᶜ \ Q).card)
    (iq : inside G Q i = 0) (jq : inside G Q j = 0) (qe : 8 < twice G Q)
    (yq : inside G Q y = 0) : False := by
  obtain ⟨ib,yi⟩ := mem_filter.mp ii
  obtain ⟨jb,yj⟩ := mem_filter.mp jj
  obtain ⟨sub,c,e,_,f⟩ := a.data
  let T := Block30 B x y
  have yo' : y ∉ insert x B := by simp [a.xy.ne.symm,a.yo]
  have ty : inside G (Block30 B x y) y = 3 := by
    rw [Block30,insert30 G yo',insert30 G a.xo,if_pos a.xy,a.yb]
    simp
  have yf := inside_add G a.p.eight y H
  rw [a.yl] at yf
  obtain ⟨m,deg⟩ := a.p.swapLeaf a.level sub c e f qf qc re qe
    (mem_insert_self _ _) ty (by omega) yq
  let cost (v : V) := inside G Q v + 5
  let cap (v : V) := inside G T v + inside G Hᶜ v
  have it : i ∈ T := mem_insert_of_mem (mem_insert_of_mem ib)
  have jt : j ∈ T.erase i := mem_erase.mpr ⟨ij.symm,mem_insert_of_mem (mem_insert_of_mem jb)⟩
  have l : ∑ v ∈ (T.erase i).erase j, cost v ≤ ∑ v ∈ (T.erase i).erase j, cap v :=
    sum_le_sum fun _ h => deg _ (mem_erase.mp (mem_erase.mp h).2).2
  have a1 := sum_erase_add (T.erase i) cost jt
  have a2 := sum_erase_add T cost it
  have a3 := sum_erase_add (T.erase i) cap jt
  have a4 := sum_erase_add T cap it
  have total : ∑ v ∈ T, cost v = 48 := by
    unfold cost
    rw [sum_add_distrib,sum_const,smul_eq_mul]
    change across G T Q + T.card*5 = 48
    rw [m,c]
  have upper : ∑ v ∈ T, cap v = 51 := by
    unfold cap
    rw [sum_add_distrib]
    change twice G T + across G T Hᶜ = 51
    rw [e,f]
  have yo : y ∉ insert x B := by simp [a.xy.ne.symm,a.yo]
  have ci : cost i = 5 := by unfold cost;rw [iq]
  have cj : cost j = 5 := by unfold cost;rw [jq]
  have hi' : 8 ≤ cap i := by
    unfold cap T;rw [Block30,insert30 G yo,insert30 G a.xo,if_pos yi,hi,a.slab.light.ext a.p ib]
    omega
  have hj' : 7 ≤ cap j := by
    unfold cap T;rw [Block30,insert30 G yo,insert30 G a.xo,if_pos yj,a.slab.light.ext a.p jb]
    omega
  omega

lemma Child30.full (a : Child30 G A H B x y)
    (ii : i ∈ links G B y) (jj : j ∈ links G B y) (ij : i ≠ j)
    (hi : inside G B i = 5) (uu : u ∈ links G B x) : G.Adj j u := by
  have b := a.slab.light
  have ib := (mem_filter.mp ii).1
  have yi := (mem_filter.mp ii).2
  have iu := all30 G ib (by rw [a.slab.size,hi]) (mem_filter.mp uu).1 (a.skip ii uu).symm
  by_contra bad
  obtain ⟨w,hw,_,_,yw,iw,_⟩ := a.support ii jj ij uu iu (by omega) (fun h => bad h.2)
  have wb : w ∉ B := fun h => (mem_sdiff.mp hw).2 (mem_insert_of_mem (mem_insert_of_mem h))
  have l := size30 (mem_sdiff.mpr ⟨a.yh,a.yo⟩ : y ∈ H \ B)
    (mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1,wb⟩) yw.ne yi.symm iw
  have := inside_split G b.sub i
  have := b.deg _ ib
  omega

lemma Child30.open (a : Child30 G A H B x y)
    (ii : i ∈ links G B y) (jj : j ∈ links G B y) (ij : i ≠ j)
    (hi : inside G B i = 5) : Open30 G H {y,i,j} := by
  obtain ⟨ib,yi⟩ := mem_filter.mp ii
  obtain ⟨jb,yj⟩ := mem_filter.mp jj
  have e := all30 G ib (by rw [a.slab.size,hi]) jb ij.symm
  have b := a.slab.light
  have t := trio30 a.yh (b.sub ib) (b.sub jb) a.yl (b.deg _ ib) (b.deg _ jb) yi yj e
  rcases closed30 t (by simp [yi.ne,yj.ne,ij]) with o|⟨w,hw,h,_⟩
  · exact o
  obtain ⟨wh,wo⟩ := mem_sdiff.mp hw
  have wy := h _ (mem_insert_self _ _)
  have wi := h i (by simp)
  have wb : w ∈ B := by
    by_contra no
    have l := size30 (mem_sdiff.mpr ⟨a.yh,a.yo⟩ : y ∈ H \ B)
      (mem_sdiff.mpr ⟨wh,no⟩) wy.ne.symm yi.symm wi.symm
    have := inside_split G b.sub i
    have := b.deg _ ib
    omega
  have e' := card_two_unique (S:=links G B y) (by rw [link_card,a.yb]) ii
    (mem_filter.mpr ⟨wb,wy.symm⟩) wi.ne jj ij.symm
  exact False.elim (wo (by simp [e']))

end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H B C : Finset V} {x y i j u v k : V}
lemma Child30.both (a : Child30 G A H B x y)
    (ii : i ∈ links G B y) (jj : j ∈ links G B y) (ij : i ≠ j)
    (hi : inside G B i = 5) (hj : inside G B j = 5) : False := by
  obtain ⟨Q,qf,_,_,miss,t,tq,dt⟩ := (a.open ii jj ij hi).peel a.p a.level 4
    (by decide) (by decide)
  have tf := qf tq
  have b := a.slab.light
  have ib := (mem_filter.mp ii).1
  have jb := (mem_filter.mp jj).1
  have board : Board30 G H B {i,j} := by
    refine ⟨b,a.slab.size,insert_subset ib (singleton_subset_iff.mpr jb),by simp [ij],?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|zj
    · exact hi
    rwa [mem_singleton.mp zj]
  have no : ∀ z ∈ ({i,j} : Finset V), ¬ G.Adj z t := by
    intro z hz zt
    have d := miss z (mem_insert_of_mem hz)
    exact (Nat.ne_of_gt ((inside_pos G).mpr ⟨t,tq,zt⟩)) d
  have sub : B \ ({i,j} : Finset V) ⊆ links G B t := by
    intro w hw
    obtain ⟨z,hz,wz⟩ := (inside_pos G).mp (board.min a.p hw)
    obtain ⟨wb,wc⟩ := mem_sdiff.mp hw
    obtain ⟨zb,zc⟩ := mem_sdiff.mp hz
    simp only [mem_insert,mem_singleton,not_or] at wc zc
    have ai {r : V} := board.adj (j:=r) (mem_insert_self _ _)
    have aj {r : V} := board.adj (j:=r) (show j ∈ ({i,j} : Finset V) by simp)
    have l := trio30 (b.sub ib) (b.sub jb) (b.sub zb)
      (b.deg _ ib) (b.deg _ jb) (b.deg _ zb) (ai jb ij.symm) (ai zb zc.1) (aj zb zc.2)
    have wo : w ∉ ({i,j,z} : Finset V) := by simp [wc.1,wc.2,wz.ne]
    have h := l.join (b.sub wb) wo (b.deg _ wb) (by
      simp [inside,-sum_boole,ij,Ne.symm zc.1,Ne.symm zc.2,(ai wb wc.1).symm,(aj wb wc.2).symm,wz])
    have lev := h.turn a.p a.level (k:=1) (by
      rw [card_insert_of_notMem wo];simp [ij,Ne.symm zc.1,Ne.symm zc.2])
    have up := Level.strong_deg G a.p.b lev (by decide) t (mem_union_left _ tf)
    have d : Disjoint Hᶜ ({w,i,j,z} : Finset V) :=
      disjoint_left.mpr fun _ u v => mem_compl.mp u (h.sub v)
    rw [add30 G d,dt] at up
    refine mem_filter.mpr ⟨wb,?_⟩
    by_contra n
    have ti := mt SimpleGraph.Adj.symm (no i (by simp))
    have tj := mt SimpleGraph.Adj.symm (no j (by simp))
    rw [insert30 G wo,if_neg (mt SimpleGraph.Adj.symm n)] at up
    simp [inside,-sum_boole,ij,Ne.symm zc.1,Ne.symm zc.2,ti,tj] at up
    split_ifs at up <;> omega
  have high := card_le_card sub
  rw [link_card,board.count] at high
  have m := a.slab.size
  have ac := a.size
  have := a.p.limit (by omega) (by omega) b.mass (fun h => mem_compl.mp tf (b.sub h))
  omega

lemma Child30.one (a : Child30 G A H B x y)
    (ii : i ∈ links G B y) (jj : j ∈ links G B y) (ij : i ≠ j)
    (hi : inside G B i = 5) : False := by
  by_cases hj : inside G B j = 5
  · exact a.both ii jj ij hi hj
  obtain ⟨C,b⟩ := a.slab.base a.p a.level
  obtain ⟨k,kh⟩ := card_pos.mp (show 0 < (C.erase i).card by
    by_cases h : i ∈ C
    · rw [card_erase_of_mem h,b.two];decide
    rw [erase_eq_of_notMem h,b.two];decide)
  obtain ⟨ki,kc⟩ := mem_erase.mp kh
  have kj : k ≠ j := fun e => hj (b.top _ (e ▸ kc))
  obtain ⟨u,uu,v,vv,vu⟩ := two_in (S:=links G B x) (by rw [link_card,a.xb])
  have uv := vu.symm
  have uk : u ≠ k := fun eq => (mem_sdiff.mp (b.not_parent a.p a.level a.xr a.xb.ge uu)).2
    (eq.symm ▸ kc)
  have vk : v ≠ k := fun eq => (mem_sdiff.mp (b.not_parent a.p a.level a.xr a.xb.ge vv)).2
    (eq.symm ▸ kc)
  obtain ⟨ub,xu⟩ := mem_filter.mp uu
  obtain ⟨vb,xv⟩ := mem_filter.mp vv
  have ib := (mem_filter.mp ii).1
  have jb := (mem_filter.mp jj).1
  have kb := b.sub kc
  have m := b.light
  have ai {r : V} := all30 G (y:=r) ib (by rw [b.size,hi])
  have ak {r : V} := b.adj (j:=r) kc
  have iu := a.skip ii uu
  have iv := a.skip ii vv
  have ju := a.skip jj uu
  have jv := a.skip jj vv
  have core := trio30 (m.sub ib) (m.sub jb) (m.sub kb)
    (m.deg _ ib) (m.deg _ jb) (m.deg _ kb) (ai jb ij.symm) (ai kb ki) (ak jb kj.symm).symm
  have tu := a.full ii jj ij hi uu
  have tv := a.full ii jj ij hi vv
  have uo : u ∉ ({i,j,k} : Finset V) := by simp [iu.symm,ju.symm,uk]
  have vo : v ∉ ({u,i,j,k} : Finset V) := by simp [vu,iv.symm,jv.symm,vk]
  have no := a.p.no_sib a.level a.xr (m.sub ub) (m.sub vb) (m.deg _ ub) (m.deg _ vb) xu xv
  have cu := core.join (m.sub ub) uo (m.deg _ ub) (by
    simp [inside,-sum_boole,ij,ki.symm,kj.symm,(ai ub iu.symm).symm,tu.symm,(ak ub uk).symm])
  have cv := cu.join (m.sub vb) vo (m.deg _ vb) (by
    rw [insert30 G uo,if_neg no]
    simp [inside,-sum_boole,ij,ki.symm,kj.symm,(ai vb iv.symm).symm,tv.symm,(ak vb vk).symm])
  let S : Finset V := {v,u,i,j,k}
  have sc : S.card = 5 := by
    unfold S
    rw [card_insert_of_notMem vo,card_insert_of_notMem uo]
    simp [ij,ki.symm,kj.symm]
  have d : Pair30 G H S u v := ⟨cv,sc,by simp [S],by simp [S],uv,no⟩
  have iS : i ∈ S.erase v := by simp [S,iv]
  have jS : j ∈ S.erase v := by simp [S,jv]
  obtain ⟨Q,qf,qc,re,miss,term⟩ := (a.open ii jj ij hi).peel a.p a.level 4
    (by decide) (by decide)
  have iq := miss i (by simp)
  have jq := miss j (by simp)
  have qe := d.avoid a.p a.level iS jS ij iu ju qf qc re iq jq term
  have sub : S ⊆ B := insert_subset vb (insert_subset ub (insert_subset ib
    (insert_subset jb (singleton_subset_iff.mpr kb))))
  have high := inside_mono G sub j
  rw [d.center (mem_erase.mp jS).2 ju jv] at high
  exact a.limit ii jj ij hi high qf qc re iq jq qe (miss y (by simp))

lemma Child30.deny (a : Child30 G A H B x y) : False := by
  obtain ⟨i,ii,j,jj,ji⟩ := two_in (S:=links G B y) (by rw [link_card,a.yb])
  have s := a.slab.size
  have := deg30 G (mem_filter.mp ii).1
  have := deg30 G (mem_filter.mp jj).1
  by_cases h : inside G B i = 5
  · exact a.one ii jj ji.symm h
  by_cases m : inside G B j = 5
  · exact a.one jj ii ji m
  exact a.nonuniv ii jj ji.symm (by omega) (by omega)

lemma Even30.no_clique (p : Even30 G A) (size : 11 ≤ A.card) (all : Have30 G A)
    (s : Level G A H 3) (k : Bright30 G H C) (c : C.card = 4) : False := by
  have f := first30 p size all (fun _ _ _ _ h => h.deny)
  exact k.deny p s c size f (force30 p size all f)

end
namespace Ring
variable {F T U : Finset V}
lemma exclusive {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] {F T U : Finset V} (fc : 3 ≤ F.card) (fe : twice G F + 12 = 6*F.card)
    (dis : Disjoint F T) (w : Weak G (F ∪ T))
    (tri : ∀ z ∈ T, inside G T z = 2) (extD : ∀ z ∈ T, inside G F z = 2)
    (i : 2 ≤ (T ∩ U).card)
    {p : V} (pf : p ∈ F) (pt : 0 < inside G T p) (pu : inside G U p = 0) :
    inside G (T ∪ U) p ≤ 1 := by
  obtain ⟨P,sub,pc,_,all,z,zp,zl⟩ := color_peel G fc fe dis w tri extD
  have lk : ∀ x ∈ T, links G F x ⊆ P := by
    intro x hx
    have eq : links G P x = links G F x := by
      apply eq_of_subset_of_card_le (show links G P x ⊆ links G F x from filter_subset_filter _ sub)
      rw [link_card,link_card,all _ hx,extD _ hx]
    rw [← eq]
    exact filter_subset _ _
  obtain ⟨t,tt,tg⟩ := (inside_pos G).mp pt
  have pp : p ∈ P := lk t tt (mem_filter.mpr ⟨pf,tg.symm⟩)
  have eq : p = z := by
    by_contra ne
    have inc : T ∩ U ⊆ links G T z := by
      intro x hx
      obtain ⟨xt,xu⟩ := mem_inter.mp hx
      have po : p ∉ links G F x := fun h =>
        (Nat.ne_of_gt ((inside_pos G).mpr ⟨x,xu,(mem_filter.mp h).2.symm⟩)) pu
      have eq : insert p (links G F x) = P := by
        apply eq_of_subset_of_card_le (insert_subset pp (lk x xt))
        rw [pc,card_insert_of_notMem po,link_card,extD x xt]
      rw [← eq,mem_insert] at zp
      exact mem_filter.mpr ⟨xt,(mem_filter.mp (zp.resolve_left (Ne.symm ne))).2.symm⟩
    have := card_le_card inc
    rw [link_card] at this
    omega
  subst z
  have e := inside_split G (show T ⊆ T ∪ U from subset_union_left) p
  have l := inside_mono G (show (T ∪ U) \ T ⊆ U from fun x hx =>
    (mem_union.mp (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2) p
  omega
lemma four (h : Eight G)
    {F D R : Finset V} (fc : 4 ≤ F.card) (ft : twice G F + 12 = 6*F.card)
    (fw : Weak G F) (df : Disjoint D F)
    (dc : 4 ≤ D.card) (fd : 12 ≤ F.card+D.card) (small : ∀ z ∈ F, inside G D z ≤ 5)
    {p q : V} (pn : p ∉ R) (qn : q ∉ R) (ne : p ≠ q)
    (sf : insert p (insert q R) ⊆ F)
    (rc : R.card = 2) (dp : inside G F p = 3) (dq : inside G F q = 3)
    (pd : inside G D p ≤ 1) (qd : inside G D q ≤ 1)
    (dr : ∀ z ∈ D, inside G (insert p (insert q R)) z = 2)
    (sr : ∀ z ∈ R, 3 ≤ inside G (insert p (insert q R)) z)
    (sp : 2 ≤ inside G (insert p (insert q R)) p)
    (sq : 2 ≤ inside G (insert p (insert q R)) q) : False := by
  let S := insert p (insert q R)
  have po : p ∉ insert q R := by simp [ne,pn]
  have sc : S.card = 4 := by unfold S;rw [card_insert_of_notMem po,card_insert_of_notMem qn,rc]
  have sd : Disjoint S D := (Disjoint.mono_right sf df).symm
  have ds : across G D S = D.card*2 := ten_uniform dr
  have se : 10 ≤ twice G S := by
    have c : 6 ≤ ∑ z ∈ R, inside G S z := by
      have e := sum_le_sum sr
      rw [sum_const,smul_eq_mul,rc] at e
      exact e
    change 10 ≤ ∑ z ∈ S, inside G S z
    unfold S at c ⊢
    rw [sum_insert po,sum_insert qn]
    omega
  have a : across G S D = inside G D p + (inside G D q + across G R D) := by
    unfold across S
    rw [sum_insert po,sum_insert qn]
  have c : across G S F = 3 + (3 + across G R F) := by
    unfold across S
    rw [sum_insert po,sum_insert qn,dp,dq]
  have d : across G R F + across G R D ≤ 16 := by
    have u := across_compl G h R F
    rw [rc] at u
    have sub : D ⊆ Fᶜ := fun _ hz => mem_compl.mpr (disjoint_left.mp df hz)
    have le : across G R D ≤ across G R Fᶜ := sum_le_sum (fun z _ => inside_mono G sub z)
    omega
  rw [across_sym G D S] at ds
  have edges := twice_diff G sf
  have size := card_sdiff_of_subset sf
  change twice G (F \ S) + 2 * across G S F = twice G F + twice G S at edges
  change (F \ S).card = F.card - S.card at size

  have rf : R ⊆ F := Subset.trans (Subset.trans (subset_insert q R) (subset_insert p _)) sf
  have bd : across G R D ≤ 10 := by
    have := sum_le_sum (s:=R) (f:=fun x => inside G D x) (g:=fun _ => 5)
      (fun z hz => small z (rf hz))
    rw [sum_const,smul_eq_mul,rc] at this
    exact this
  have c6 : D.card ≤ 6 := by omega
  by_cases big : 3 ≤ (F \ S).card
  · have w := weak_cap G (F \ S) (fun v => fw (strong_mono G v sdiff_subset)) big
    omega
  have b := twice_cap G (F \ S)
  rw [show (F \ S).card = 2 by omega] at b
  omega

lemma jammed (h : Eight G)
    {F T U : Finset V} (lo : 4 ≤ (T ∪ U).card)
    (tt : ∀ z ∈ T, inside G T z = 2) (ut : ∀ z ∈ U, inside G U z = 2)
    (df : Disjoint (T ∪ U) F) (fc : 12 ≤ F.card + (T ∪ U).card)
    (ft : twice G F + 12 = 6*F.card)
    (fd : ∀ z ∈ T ∪ U, inside G F z = 2)
    (wt : Weak G (F ∪ T)) (wu : Weak G (F ∪ U))
    (small : ∀ z ∈ F, inside G (T ∪ U) z ≤ 5) (ov : 2 ≤ (T ∩ U).card) (sz : 4 ≤ F.card)
    (jam : ∀ p ∈ F, inside G F p = 3 → inside G T p = 0 → inside G U p = 0 → False) :
    False := by
  have i := card_pos.mp (show 0 < (T ∩ U).card by omega)
  have td : ∀ z ∈ T, inside G F z = 2 := fun _ hz => fd _ (mem_union.mpr (.inl hz))
  have ud : ∀ z ∈ U, inside G F z = 2 := fun _ hz => fd _ (mem_union.mpr (.inr hz))
  have dt : Disjoint F T := Disjoint.mono_right subset_union_left df.symm
  have du : Disjoint F U := Disjoint.mono_right subset_union_right df.symm
  obtain ⟨p,pf,dp,pu⟩ := thirty_terminal G (by omega) ft du wu ut ud
  obtain ⟨q,qf,dq,qt⟩ := thirty_terminal G (by omega) ft dt wt tt td
  have pt : 0 < inside G T p := Nat.pos_of_ne_zero fun c => jam p pf dp c pu
  have qu : 0 < inside G U q := Nat.pos_of_ne_zero (jam q qf dq qt)
  have pq : p ≠ q := by intro eq;subst q;omega
  obtain ⟨x,hx⟩ := i
  obtain ⟨xt,xu⟩ := mem_inter.mp hx
  have xp : ¬ G.Adj x p := fun a => by
    have v := (inside_pos G).mpr (show ∃ z ∈ U, G.Adj p z from ⟨x,xu,a.symm⟩)
    omega
  have xq : ¬ G.Adj x q := fun a => by
    have v := (inside_pos G).mpr (show ∃ z ∈ T, G.Adj q z from ⟨x,xt,a.symm⟩)
    omega
  let R := links G F x
  let S := insert p (insert q R)
  have pn : p ∉ R := fun v => xp (mem_filter.mp v).2
  have qn : q ∉ R := fun v => xq (mem_filter.mp v).2
  have sf : S ⊆ F := insert_subset pf (insert_subset qf (filter_subset _ _))
  have rc : R.card = 2 := (link_card G F x).trans (td x xt)
  obtain ⟨pr,prx⟩ := thirty_support G (by omega) ft dt wt tt td xt pf pt xp
  obtain ⟨qr,qrx⟩ := thirty_support G (by omega) ft du wu ut ud xu qf qu xq
  have ps : insert p R ⊆ S := insert_subset (mem_insert_self _ _)
    (Subset.trans (subset_insert _ _) (subset_insert _ _))
  have qs : insert q R ⊆ S := subset_insert _ _
  have pd := exclusive G (by omega) ft dt wt tt td ov pf pt pu
  have qd := exclusive G (by omega) ft du wu ut ud (by rw [inter_comm];exact ov) qf qu qt
  rw [union_comm] at qd
  refine four G h sz ft (fun u => wt (strong_mono G u subset_union_left))
    df lo fc small pn qn pq sf rc dp dq pd qd ?_ ?_ ?_ ?_
  · intro z hz
    refine le_antisymm ((inside_mono G sf _).trans (fd z hz).le) ?_
    rcases mem_union.mp hz with a|a
    · exact (prx z a).ge.trans (inside_mono G ps _)
    exact (qrx z a).ge.trans (inside_mono G qs _)
  · intro z hz
    have v : 2 ≤ inside G (insert q R) z := qr z (mem_insert_of_mem hz)
    have pz := thirty_clique G (T:=insert p R) (by rw [card_insert_of_notMem pn,rc]) pr
      (mem_insert_self _ _) (mem_insert_of_mem hz) (fun eq => pn (eq ▸ hz))
    have po : p ∉ insert q R := by simp [pq,pn]
    have r := inside_erase G (mem_insert_self p (insert q R)) z
    rw [if_pos pz,erase_insert po] at r
    omega
  · exact (pr p (mem_insert_self _ _)).trans (inside_mono G ps _)
  exact (qr q (mem_insert_self _ _)).trans (inside_mono G qs _)

lemma reduce (h : Eight G)
    (n : 22 ≤ Fintype.card V)
    (cap : ∀ X : Finset V, X.card = Fintype.card V / 2 → twice G X + 12 ≤ 6*X.card)
    {T U : Finset V} (lo : 4 ≤ (T ∪ U).card) (de : 2*(T ∪ U).card+2 ≤ twice G (T ∪ U))
    (tt : ∀ z ∈ T, inside G T z = 2) (ut : ∀ z ∈ U, inside G U z = 2)
    (ov : 2 ≤ (T ∩ U).card)
    {F : Finset V} (df : Disjoint (T ∪ U) F) (fc : Fintype.card V / 2 ≤ F.card + (T ∪ U).card)
    (ft : twice G F + 12 = 6*F.card)
    (fd : ∀ z ∈ T ∪ U, inside G F z = 2)
    (small : ∀ z ∈ F, inside G (T ∪ U) z ≤ 5) (sz : 3 ≤ F.card)
    (wt : Weak G (F ∪ T)) (wu : Weak G (F ∪ U)) : False := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases eq : F.card + (T ∪ U).card = Fintype.card V / 2
    · have t := cap ((T ∪ U) ∪ F) (by rw [card_union_of_disjoint df];omega)
      have a : across G (T ∪ U) F = (T ∪ U).card*2 := ten_uniform fd
      rw [twice_union G df,a,card_union_of_disjoint df] at t
      omega
    have f4 : 4 ≤ F.card := by
      have a : across G (T ∪ U) F = (T ∪ U).card*2 := ten_uniform fd
      rw [across_sym] at a
      have c := sum_le_sum small
      rw [sum_const,smul_eq_mul] at c
      unfold across at a
      omega
    by_cases jam : ∀ p ∈ F, inside G F p = 3 → inside G T p = 0 → inside G U p = 0 → False
    · exact jammed G h lo tt ut df (by omega) ft fd wt wu small ov f4 jam
    push Not at jam
    obtain ⟨p,pf,dp,pt,pu,_⟩ := jam
    obtain ⟨c,d⟩ := delete_data G pf
    apply ih (F.erase p) (erase_ssubset pf) (Disjoint.mono_right (erase_subset _ _) df)
      (by omega) (by omega)
    · intro z hz
      have miss : ¬ G.Adj p z := by
        intro pz
        rcases mem_union.mp hz with zt|zu
        · exact (Nat.ne_of_gt ((inside_pos G).mpr ⟨z,zt,pz⟩)) pt
        exact (Nat.ne_of_gt ((inside_pos G).mpr ⟨z,zu,pz⟩)) pu
      have a := inside_erase G pf z
      rw [if_neg miss,zero_add,fd z hz] at a
      exact a.symm
    · exact fun z hz => small z (mem_erase.mp hz).2
    · omega
    · exact fun u => wt (strong_mono G u (union_subset_union (erase_subset _ _) Subset.rfl))
    exact fun u => wu (strong_mono G u (union_subset_union (erase_subset _ _) Subset.rfl))

end Ring
namespace Ring
structure Zone (A H : Finset V) : Prop where
  p : Even30 G A
  s : Level G A H 3
  roots_exist : (roots G H).Nonempty
  absent : ∀ D : Finset V, Bright30 G H D → D.card = 4 → False

structure Cycle (H T : Finset V) : Prop where
  sub : T ⊆ H
  light : ∀ z ∈ T, inside G H z = 6
  large : 3 ≤ T.card
  deg : ∀ z ∈ T, inside G T z = 2
  conn : ∀ I ⊆ T, I.Nonempty → (∀ x ∈ I, ∀ y ∈ T, G.Adj x y → y ∈ I) → T ⊆ I
  weak : Weak G (Hᶜ ∪ T)

variable {A H T U : Finset V}
lemma Cycle.strict (t : Cycle G H T) (u : Cycle G H U) (ne : T ≠ U)
    (hi : 2 ≤ (T ∩ U).card) :
    4 ≤ (T ∪ U).card ∧ 2*(T ∪ U).card+2 ≤ twice G (T ∪ U) := by
  have exceed : twice G (T ∩ U) < 2*(T ∩ U).card := by
    by_contra! le
    have sat : ∀ z ∈ T ∩ U, inside G (T ∩ U) z = 2 := by
      have cap : ∀ z ∈ T ∩ U, inside G (T ∩ U) z ≤ 2 := fun z hz =>
        (inside_mono G inter_subset_left z).trans (t.deg z (mem_inter.mp hz).1).le
      intro z hz
      by_contra nz
      have lt := sum_lt_sum cap ⟨z,hz,lt_of_le_of_ne (cap z hz) nz⟩
      rw [sum_const,smul_eq_mul] at lt
      unfold twice at le
      omega
    have cover : ∀ S : Finset V, Cycle G H S → T ∩ U ⊆ S → S ⊆ T ∩ U := by
      intro S c sub
      apply c.conn _ sub (card_pos.mp (by omega))
      intro x hx y hy xy
      have eq : links G (T ∩ U) x = links G S x :=
        eq_of_subset_of_card_le (filter_subset_filter _ sub)
          (by rw [link_card,link_card,c.deg _ (sub hx),sat _ hx])
      exact (mem_filter.mp (show y ∈ links G (T ∩ U) x from eq.symm ▸ mem_filter.mpr ⟨hy,xy⟩)).1
    exact ne (Subset.antisymm ((cover T t inter_subset_left).trans inter_subset_right)
      ((cover U u inter_subset_right).trans inter_subset_left))
  have lo : 4 ≤ (T ∪ U).card := by
    by_contra! small
    have := t.large
    have := u.large
    exact ne ((eq_of_subset_of_card_le (show T ⊆ T ∪ U from subset_union_left) (by omega)).trans
      (eq_of_subset_of_card_le (show U ⊆ T ∪ U from subset_union_right) (by omega)).symm)
  refine ⟨lo,?_⟩
  have te : twice G T = T.card*2 := ten_uniform t.deg
  have ue : twice G U = U.card*2 := ten_uniform u.deg
  have a := twice_diff G (show T ⊆ T ∪ U from subset_union_left)
  have b := twice_diff G (show T ∩ U ⊆ U from inter_subset_right)
  have eq : (T ∪ U) \ T = U \ (T ∩ U) := by ext; simp; tauto
  rw [eq] at a
  rw [across_diff G (show T ⊆ T ∪ U from subset_union_left),eq] at a
  rw [across_diff G (show T ∩ U ⊆ U from inter_subset_right)] at b
  have c : across G (T ∩ U) (U \ (T ∩ U)) ≤ across G T (U \ (T ∩ U)) :=
    sum_le_sum_of_subset inter_subset_left
  have := card_union_add_card_inter T U
  obtain ⟨k,e⟩ := twice_even G (T ∩ U)
  change across G T T = T.card*2 at te
  change across G (T ∩ U) (T ∩ U) < 2*(T ∩ U).card at exceed
  unfold twice at *
  unfold across at *
  omega

lemma Zone.distinct (p : Zone G A H) (t : Cycle G H T) (u : Cycle G H U)
    (hi : 2 ≤ (T ∩ U).card) : T = U := by
  by_contra ne
  obtain ⟨lo,de⟩ := Cycle.strict G t u ne hi
  obtain ⟨fc,ft⟩ := p.p.other p.s
  have ac := p.p.ac
  have n := p.p.n
  have sub := union_subset t.sub u.sub
  have df : Disjoint (T ∪ U) Hᶜ := disjoint_left.mpr fun _ h z => mem_compl.mp z (sub h)
  refine reduce G p.p.eight (by omega) ?_ lo de t.deg u.deg hi df (by omega) ft ?_ ?_
    (by omega) t.weak u.weak
  · intro X xc
    exact p.p.cap (by omega) (by omega)
  · intro z hz
    have := inside_add G p.p.eight z H
    rcases mem_union.mp hz with v|v
    · have := t.light z v
      omega
    have := u.light z v
    omega
  intro z hz
  have := color_min G (by omega) ft (fun h => t.weak (strong_mono G h subset_union_left)) hz
  have := inside_add G p.p.eight z H
  have := inside_mono G sub z
  omega

end Ring
namespace Ring
def Lit (H : Finset V) (x : V) : Prop := x ∈ H ∧ inside G H x = 6
def Pure (H : Finset V) (x : V) : Prop :=
  Lit G H x ∧ ∀ z ∈ H, G.Adj x z → inside G H z = 6

structure Route (H T : Finset V) (f : ℕ → V) (n : ℕ) : Prop where
  inj : ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j
  step : ∀ i < n, G.Adj (f i) (f (i+1))
  mem : ∀ z, z ∈ T ↔ ∃ i ≤ n, f i = z
  light : ∀ z ∈ T, Lit G H z
  inner : ∀ i, 0 < i → i < n → Pure G H (f i)

variable {H T : Finset V} {f : ℕ → V} {n : ℕ}
lemma Route.atIndex {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H T : Finset V} {f : ℕ → V} {n : ℕ} (r : Route G H T f n)
    {i : ℕ} (hi : i ≤ n) : f i ∈ T := (r.mem _).mpr ⟨i,hi,rfl⟩

lemma Route.size {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H T : Finset V} {f : ℕ → V} {n : ℕ} (r : Route G H T f n) : T.card = n+1 := by
  have eq : T = (range (n+1)).image f := by
    ext x
    simp only [r.mem,mem_image,mem_range,Nat.lt_succ_iff]
  rw [eq,card_image_of_injOn,card_range]
  exact fun i hi j hj ij => r.inj i (Nat.le_of_lt_succ (mem_range.mp hi)) j
    (Nat.le_of_lt_succ (mem_range.mp hj)) ij

lemma Route.conn {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H T : Finset V} {f : ℕ → V} {n : ℕ} (r : Route G H T f n) :
    ∀ I ⊆ T, I.Nonempty → (∀ x ∈ I, ∀ y ∈ T, G.Adj x y → y ∈ I) → T ⊆ I := by
  rintro I sub ⟨x,xi⟩ closed
  have down : ∀ i ≤ n, f i ∈ I → f 0 ∈ I := by
    intro i
    induction i with
    | zero => exact fun _ t => t
    | succ i ih => exact fun hi t => ih (by omega) (closed _ t _ (r.atIndex (by omega : i ≤ n))
        (r.step i hi).symm)
  obtain ⟨i,hi,rfl⟩ := (r.mem x).mp (sub xi)
  have base := down i hi xi
  intro z hz
  obtain ⟨j,hj,rfl⟩ := (r.mem z).mp hz
  clear hz
  induction j with
  | zero => exact base
  | succ j ih => exact closed _ (ih (by omega)) _ (r.atIndex hj) (r.step j hj)

lemma two_hits {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset V} {x y z : V} (yt : y ∈ T) (zt : z ∈ T) (ne : y ≠ z)
    (xy : G.Adj x y) (xz : G.Adj x z) : 2 ≤ inside G T x := by
  rw [← link_card]
  by_contra! bd
  exact ne (card_le_one.mp (show (links G T x).card ≤ 1 by omega) _
    (mem_filter.mpr ⟨yt,xy⟩) _ (mem_filter.mpr ⟨zt,xz⟩))

lemma Route.minimum {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H T : Finset V} {f : ℕ → V} {n : ℕ} (r : Route G H T f n)
    (len : 2 ≤ n) (close : G.Adj (f 0) (f n)) : ∀ z ∈ T, 2 ≤ inside G T z := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (r.mem z).mp hz
  have step : ∀ j, 0 < j → j ≤ n → G.Adj (f j) (f (j-1)) := by
    rintro (_|j) hj lim
    · omega
    exact (r.step j lim).symm
  by_cases a : i = 0
  · subst i
    have h1 : 1 ≤ n := by omega
    exact two_hits (r.atIndex h1) (r.atIndex le_rfl)
      (fun eq => by have := r.inj 1 h1 n le_rfl eq;omega) (r.step 0 (by omega)) close
  have hl : i-1 ≤ n := by omega
  by_cases b : i = n
  · subst i
    exact two_hits (r.atIndex hl) (r.atIndex (Nat.zero_le _))
      (fun eq => by have := r.inj _ hl _ (Nat.zero_le _) eq;omega) (step n (by omega) le_rfl) close.symm
  have hr : i+1 ≤ n := by omega
  exact two_hits (r.atIndex hl) (r.atIndex hr)
    (fun eq => by have := r.inj _ hl _ hr eq;omega) (step i (by omega) hi) (r.step i hr)

end Ring
namespace Ring
variable {A H T : Finset V}
lemma Zone.score (p : Zone G A H) (sub : T ⊆ H)
    (live : Core G (H \ T)) :
    twice G T + 2 * across G T Hᶜ ≤ 6 * T.card ∧ Weak G (Hᶜ ∪ T) := by
  have w : Weak G (Hᶜ ∪ T) := by
    intro u
    apply p.p.bad
    apply disjoint_cores G p.p.eight (A:=H \ T) ⟨_,Subset.rfl,live⟩
    exact strong_mono G u (fun x hx => mem_compl.mpr fun a => by
      obtain ⟨xh,xo⟩ := mem_sdiff.mp a
      exact (mem_union.mp hx).elim (fun m => mem_compl.mp m xh) xo)
  obtain ⟨hc,he⟩ := p.p.other p.s
  have ac := p.p.ac
  have df : Disjoint Hᶜ T := disjoint_left.mpr fun _ h z => mem_compl.mp h (sub z)
  have cap := weak_cap G (Hᶜ ∪ T) w (by rw [card_union_of_disjoint df];omega)
  rw [twice_union G df,across_sym G Hᶜ,card_union_of_disjoint df] at cap
  exact ⟨by omega,w⟩

lemma Zone.cycle (p : Zone G A H) (li : ∀ z ∈ T, Lit G H z) (tc : 3 ≤ T.card)
    (min : ∀ z ∈ T, 2 ≤ inside G T z)
    (conn : ∀ I ⊆ T, I.Nonempty → (∀ x ∈ I, ∀ y ∈ T, G.Adj x y → y ∈ I) → T ⊆ I)
    (safe : ∀ z ∈ H \ T, inside G T z + 4 ≤ inside G H z) : Cycle G H T := by
  have sub : T ⊆ H := fun _ t => (li _ t).1
  have co : Core G (H \ T) := by
    obtain ⟨x,xr⟩ := p.roots_exist
    obtain ⟨xh,dx⟩ := mem_filter.mp xr
    refine ⟨⟨x,mem_sdiff.mpr ⟨xh,fun u => by have := (li _ u).2;omega⟩⟩,?_⟩
    intro z hz
    have := safe z hz
    have := inside_split G sub z
    omega
  obtain ⟨bd,w⟩ := Zone.score G p sub co
  have ext : across G T Hᶜ = T.card * 2 := by
    apply ten_uniform
    intro z hz
    have := inside_add G p.p.eight z H
    have := (li _ hz).2
    omega
  refine ⟨sub,fun _ t => (li _ t).2,tc,?_,conn,w⟩
  intro z hz
  by_contra neq
  have strict := sum_lt_sum min ⟨z,hz,lt_of_le_of_ne (min z hz) (Ne.symm neq)⟩
  rw [sum_const,smul_eq_mul] at strict
  unfold twice at bd
  omega

lemma Zone.siblings (p : Zone G A H) {x y z : V}
    (xr : x ∈ roots G H) (yl : Lit G H y) (zl : Lit G H z)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) : False :=
  level_indep G p.p.b (down_level G p.s xr) (by decide)
    (light_root G (mem_filter.mp xr).1 yl.1 yl.2 xy)
    (light_root G (mem_filter.mp xr).1 zl.1 zl.2 xz) yz

lemma Zone.triangle (p : Zone G A H) (li : ∀ z ∈ T, Lit G H z)
    (tc : T.card = 3) (min : ∀ z ∈ T, 2 ≤ inside G T z) : Cycle G H T := by
  refine Zone.cycle G p li tc.ge min ?_ ?_
  · rintro I sub ⟨x,xi⟩ d z zt
    by_cases eq : z = x
    · exact eq.symm ▸ xi
    exact d _ xi _ zt (thirty_clique G tc min (sub xi) zt eq)
  intro x hx
  obtain ⟨xh,xo⟩ := mem_sdiff.mp hx
  have bound := inside_card G T x
  have d := Level.strong_deg G p.p.b p.s (by decide) x xh
  by_contra! z
  by_cases r : inside G H x = 5
  · obtain ⟨y,yt,u,ut,ne⟩ := two_in (S:=links G T x) (by rw [link_card];omega)
    obtain ⟨a,b⟩ := mem_filter.mp yt
    obtain ⟨c,e⟩ := mem_filter.mp ut
    exact Zone.siblings G p (mem_filter.mpr ⟨xh,r⟩) (li _ a) (li _ c) b e
      (thirty_clique G tc min a c ne)
  apply p.absent (insert x T) _ (by rw [card_insert_of_notMem xo,tc])
  refine ⟨insert_subset xh (fun _ t => (li _ t).1),?_,?_⟩
  · have e : twice G T = T.card*2 := ten_uniform (fun z h =>
      le_antisymm (by have := deg30 G h;omega) (min z h))
    rw [twice_insert G xo,card_insert_of_notMem xo]
    omega
  intro y hy
  rcases mem_insert.mp hy with rfl|u
  · omega
  exact (li _ u).2

end Ring
namespace Ring
section
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
lemma Route.seg (r : Route G H T f n) {i j : ℕ} (a : i ≤ j) (b : j ≤ n) :
    ∃ S, Route G H S (fun k => f (i+k)) (j-i) ∧ S ⊆ T ∧
      ∀ x ∈ S, ∃ k, i ≤ k ∧ k ≤ j ∧ f k = x := by
  let S := (range (j-i+1)).image (fun k => f (i+k))
  have desc : ∀ x ∈ S, ∃ k, i ≤ k ∧ k ≤ j ∧ f k = x := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    rw [mem_range] at hk
    exact ⟨i+k,by omega,by omega,rfl⟩
  have sub : S ⊆ T := by
    intro x hx
    obtain ⟨k,_,hk,rfl⟩ := desc x hx
    exact r.atIndex (by omega)
  refine ⟨S,⟨?_,?_,?_,fun _ u => r.light _ (sub u),?_⟩,sub,desc⟩
  · intro k hk l hl eq
    exact Nat.add_left_cancel (r.inj (i+k) (by omega) (i+l) (by omega) eq)
  · intro k hk
    exact r.step (i+k) (by omega)
  · simp only [S,mem_image,mem_range,Nat.lt_succ_iff,implies_true]
  intro k h h'
  exact r.inner _ (by omega) (by omega)

lemma Route.rev {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {H T : Finset V} {f : ℕ → V} {n : ℕ} (r : Route G H T f n) : Route G H T (fun k => f (n-k)) n := by
  refine ⟨?_,?_,?_,r.light,?_⟩
  · intro i hi j hj eq
    have := r.inj (n-i) (by omega) (n-j) (by omega) eq
    omega
  · intro i hi
    have t := r.step (n-(i+1)) (by omega)
    rw [show n-(i+1)+1=n-i by omega] at t
    exact t.symm
  · intro x
    rw [r.mem]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨n-i,by omega,by rw [show n-(n-i)=i by omega]⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨n-i,by omega,rfl⟩
  intro i a b
  exact r.inner _ (by omega) (by omega)

lemma Route.push (r : Route G H T f n) {x : V} (xl : Lit G H x) (xo : x ∉ T)
    (ax : G.Adj (f n) x) (pure : 0 < n → Pure G H (f n)) :
    ∃ g : ℕ → V, Route G H (insert x T) g (n+1) ∧ g 0 = f 0 ∧ g (n+1) = x := by
  let g := fun k => if k ≤ n then f k else x
  have endp : g (n+1) = x := by simp [g]
  refine ⟨g,⟨?_,?_,?_,?_,?_⟩,by simp [g],endp⟩
  · intro i hi j hj eq
    by_cases a : i ≤ n
    · rw [show g i = f i from if_pos a] at eq
      by_cases b : j ≤ n
      · rw [show g j = f j from if_pos b] at eq
        exact r.inj _ a _ b eq
      rw [show j = n+1 by omega,endp] at eq
      exact False.elim (xo (eq ▸ r.atIndex a))
    rw [show i = n+1 by omega,endp] at eq
    by_cases b : j ≤ n
    · rw [show g j = f j from if_pos b] at eq
      exact False.elim (xo (eq.symm ▸ r.atIndex b))
    omega
  · intro i hi
    by_cases b : i = n
    · subst i
      rw [endp,show g n = f n from if_pos le_rfl]
      exact ax
    rw [show g i=f i from if_pos (by omega),show g (i+1)=f (i+1) from if_pos (by omega)]
    exact r.step i (by omega)
  · intro z
    rw [mem_insert,r.mem]
    constructor
    · rintro (rfl|⟨i,hi,rfl⟩)
      · exact ⟨_,le_rfl,endp⟩
      exact ⟨i,by omega,if_pos hi⟩
    rintro ⟨i,hi,rfl⟩
    by_cases a : i ≤ n
    · exact Or.inr ⟨i,a,(show g i = f i from if_pos a).symm⟩
    exact Or.inl (by rw [show i=n+1 by omega,endp])
  · intro z hz
    rcases mem_insert.mp hz with rfl|zt
    · exact xl
    exact r.light _ zt
  intro i hi lim
  rw [show g i = f i from if_pos (by omega)]
  by_cases h : i = n
  · subst i
    exact pure hi
  exact r.inner _ hi (by omega)

end
end Ring
namespace Ring
variable {A H : Finset V}
lemma Zone.trio (p : Zone G A H) {x y z : V} (xl : Lit G H x) (yl : Lit G H y)
    (zl : Lit G H z) (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    Cycle G H {x,y,z} := by
  have xn : x ∉ ({y,z} : Finset V) := by simp [xy.ne,xz.ne]
  apply Zone.triangle G p
  · intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl <;> assumption
  · rw [card_insert_of_notMem xn]
    simp [yz.ne]
  intro w hw
  have a : x ∈ ({x,y,z} : Finset V) := by simp
  have b : y ∈ ({x,y,z} : Finset V) := by simp
  have c : z ∈ ({x,y,z} : Finset V) := by simp
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl
  · exact two_hits b c yz.ne xy xz
  · exact two_hits a c xz.ne xy.symm yz
  exact two_hits a b xy.ne xz.symm yz.symm

lemma Zone.fork (p : Zone G A H) {x y z w : V} (xl : Lit G H x) (yl : Lit G H y)
    (zl : Lit G H z) (wl : Lit G H w) (xy : G.Adj x y)
    (xz : G.Adj x z) (yz : G.Adj y z) (xw : G.Adj x w) (yw : G.Adj y w) : z = w := by
  have eq := Zone.distinct G p (Zone.trio G p xl yl zl xy xz yz)
    (Zone.trio G p xl yl wl xy xw yw) (by
      have sub : ({x,y} : Finset V) ⊆ {x,y,z} ∩ {x,y,w} := by simp
      have := card_le_card sub
      simpa [xy.ne] using this)
  have t : z ∈ ({x,y,w} : Finset V) := eq ▸ (by simp : z ∈ ({x,y,z} : Finset V))
  simpa [xz.ne.symm,yz.ne.symm] using t

lemma Route.few {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H T : Finset V} {f : ℕ → V} {n : ℕ} (r : Route G H T f n)
    {x : V} (xh : x ∈ H) (d : inside G H x ≠ 6) :
    links G T x ⊆ {f 0,f n} := by
  intro z hz
  obtain ⟨zt,xz⟩ := mem_filter.mp hz
  obtain ⟨i,hi,rfl⟩ := (r.mem z).mp zt
  by_cases a : i=0
  · simp [a]
  by_cases b : i=n
  · simp [b]
  exact False.elim (d ((r.inner i (by omega) (by omega)).2 x xh xz.symm))

lemma Zone.unlit (p : Zone G A H) {T : Finset V} {f : ℕ → V} {n : ℕ}
    (r : Route G H T f n) (close : G.Adj (f 0) (f n)) {x : V} (xh : x ∈ H)
    (d : inside G H x ≠ 6) : inside G T x + 4 ≤ inside G H x := by
  have k := card_le_card (r.few xh d)
  rw [link_card] at k
  simp only [card_insert_of_notMem (show f 0 ∉ ({f n} : Finset V) by simp [close.ne]),
    card_singleton] at k
  have low := Level.strong_deg G p.p.b p.s (by decide) x xh
  by_contra! bad
  have eq : links G T x = {f 0,f n} := eq_of_subset_of_card_le (r.few xh d)
    (by rw [link_card]; simp [close.ne];omega)
  have a : f 0 ∈ links G T x := by rw [eq];simp
  have b : f n ∈ links G T x := by rw [eq];simp
  obtain ⟨za,xa⟩ := mem_filter.mp a
  obtain ⟨zb,xb⟩ := mem_filter.mp b
  exact Zone.siblings G p (mem_filter.mpr ⟨xh,by omega⟩) (r.light _ za) (r.light _ zb) xa xb close

end Ring
namespace Ring
section
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
lemma Route.three (r : Route G H T f n) {x : V} (many : 3 ≤ inside G T x) :
    ∃ i j k, i < j ∧ j < k ∧ k ≤ n ∧ G.Adj x (f i) ∧ G.Adj x (f j) ∧ G.Adj x (f k) := by
  rw [← link_card] at many
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (links G T x).card by omega)
  obtain ⟨b,hb,c,hc,cb⟩ := two_in (S:=(links G T x).erase a) (by rw [card_erase_of_mem ha];omega)
  obtain ⟨ba,hb⟩ := mem_erase.mp hb
  obtain ⟨ca,hc⟩ := mem_erase.mp hc
  obtain ⟨at',xa⟩ := mem_filter.mp ha
  obtain ⟨bt,xb⟩ := mem_filter.mp hb
  obtain ⟨ct,xc⟩ := mem_filter.mp hc
  obtain ⟨i,hi,rfl⟩ := (r.mem a).mp at'
  obtain ⟨j,hj,rfl⟩ := (r.mem b).mp bt
  obtain ⟨k,hk,rfl⟩ := (r.mem c).mp ct
  have := mt (congrArg f) ba
  have := mt (congrArg f) ca
  have := mt (congrArg f) cb
  rcases show (i < j ∧ j < k) ∨ (i < k ∧ k < j) ∨ (j < i ∧ i < k) ∨ (j < k ∧ k < i) ∨
      (k < i ∧ i < j) ∨ (k < j ∧ j < i) by omega with u|u|u|u|u|u
  · exact ⟨i,j,k,u.1,u.2,hk,xa,xb,xc⟩
  · exact ⟨i,k,j,u.1,u.2,hj,xa,xc,xb⟩
  · exact ⟨j,i,k,u.1,u.2,hk,xb,xa,xc⟩
  · exact ⟨j,k,i,u.1,u.2,hi,xb,xc,xa⟩
  · exact ⟨k,i,j,u.1,u.2,hj,xc,xa,xb⟩
  exact ⟨k,j,i,u.1,u.2,hi,xc,xb,xa⟩

variable [Fintype V]
def UpTo (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (n : ℕ) :=
  ∀ m < n, ∀ {S : Finset V} {g : ℕ → V}, Route G H S g m →
    2 ≤ m → G.Adj (g 0) (g m) → Cycle G H S

lemma Route.arc (r : Route G H T f n) {x : V} (xl : Lit G H x) (xo : x ∉ T)
    (ih : UpTo G H n) {i j : ℕ} (ij : i < j) (jn : j < n) (short : j-i+1 < n)
    (xi : G.Adj x (f i)) (xj : G.Adj x (f j)) :
    ∃ S, Cycle G H S ∧ x ∈ S ∧ f i ∈ S ∧ f j ∈ S ∧
      ∀ k ≤ n, k < i ∨ j < k → f k ∉ S := by
  obtain ⟨S,t,sub,d⟩ := r.seg ij.le jn.le
  have e : i+(j-i)=j := by omega
  have sx : x ∉ S := fun z => xo (sub z)
  obtain ⟨g,u,hg,gl⟩ := t.push xl sx (by rw [e];exact xj.symm)
    (fun _ => r.inner _ (by omega) (by omega))
  have cc := ih _ short u (by omega) (by rw [hg,gl];exact xi.symm)
  have a : f i ∈ S := t.atIndex (Nat.zero_le _)
  have b : f j ∈ S := by
    have w := t.atIndex le_rfl
    rw [e] at w
    exact w
  refine ⟨_,cc,mem_insert_self _ _,mem_insert_of_mem a,mem_insert_of_mem b,?_⟩
  intro k lim hk z
  rcases mem_insert.mp z with eq|m
  · exact xo (eq ▸ r.atIndex (show k ≤ n by omega))
  obtain ⟨l,h,l',eq⟩ := d _ m
  have := r.inj l (by omega) k (by omega) eq
  omega

end
end Ring
namespace Ring
variable {A H T : Finset V} {f : ℕ → V} {n : ℕ}
lemma Zone.short (p : Zone G A H) (r : Route G H T f n) (close : G.Adj (f 0) (f n))
    {x : V} (xl : Lit G H x)
    {i j k : ℕ} (ij : i < j) (jk : j < k) (kn : k ≤ n)
    (xi : G.Adj x (f i)) (xj : G.Adj x (f j)) (xk : G.Adj x (f k)) :
    j-i+1 < n := by
  by_contra! long
  have a : i = 0 := by omega
  have c : k = n := by omega
  have b : j+1 = n := by omega
  subst i k
  have edge := r.step j jk
  rw [b] at edge
  have eq := Zone.fork G p xl (r.light _ (r.atIndex le_rfl))
    (r.light _ (r.atIndex (Nat.zero_le _))) (r.light _ (r.atIndex jk.le)) xk
    xi close.symm xj edge.symm
  have := r.inj _ (Nat.zero_le _) _ jk.le eq
  omega

lemma Zone.no_three (p : Zone G A H) (r : Route G H T f n)
    (close : G.Adj (f 0) (f n)) (ih : UpTo G H n)
    {x : V} (xl : Lit G H x) (xo : x ∉ T) : inside G T x ≤ 2 := by
  by_contra! many
  obtain ⟨i,j,k,ij,jk,kn,xi,xj,xk⟩ := r.three many
  have left := Zone.short G p r close xl ij jk kn xi xj xk
  have rc : G.Adj (f (n-0)) (f (n-n)) := by simpa using close.symm
  have a : n-k < n-j := by omega
  have b : n-j < n-i := by omega
  have fi : G.Adj x (f (n-(n-i))) := by rw [show n-(n-i)=i by omega];exact xi
  have fj : G.Adj x (f (n-(n-j))) := by rw [show n-(n-j)=j by omega];exact xj
  have fk : G.Adj x (f (n-(n-k))) := by rw [show n-(n-k)=k by omega];exact xk
  have right := Zone.short G p r.rev rc xl a b (by omega) fk fj fi
  obtain ⟨S,s,xs,_,js,skip⟩ := r.arc xl xo ih ij (by omega) left xi xj
  obtain ⟨U,u,xu,ku,ju,_⟩ := r.rev.arc xl xo ih a (by omega) right fk fj
  rw [show n-(n-k)=k by omega] at ku
  rw [show n-(n-j)=j by omega] at ju
  have sub : ({x,f j} : Finset V) ⊆ S ∩ U :=
    insert_subset (mem_inter.mpr ⟨xs,xu⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨js,ju⟩))
  have eq := Zone.distinct G p s u (by simpa [xj.ne] using card_le_card sub)
  exact skip _ kn (Or.inr jk) (eq.symm ▸ ku)

lemma Zone.all (p : Zone G A H) (N : ℕ) : UpTo G H N := by
  intro n lim T f r len close
  clear lim
  induction n using Nat.strong_induction_on generalizing T f with
  | h n ih =>
    have c : UpTo G H n := fun m l {_ _} t d e => ih m l t d e
    have sz := r.size
    apply Zone.cycle G p r.light (by omega) (r.minimum len close) r.conn
    intro x hx
    obtain ⟨xh,xo⟩ := mem_sdiff.mp hx
    by_cases d : inside G H x = 6
    · have := Zone.no_three G p r close c (show Lit G H x from ⟨xh,d⟩) xo
      omega
    exact Zone.unlit G p r close xh d

end Ring
namespace Ring
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
structure Cluster (H C : Finset V) : Prop where
  nonempty : C.Nonempty
  pure : ∀ z ∈ C, Pure G H z
  connected : ∀ I ⊆ C, I.Nonempty → (∀ x ∈ I, ∀ y ∈ C, G.Adj x y → y ∈ I) → C ⊆ I

variable {H C : Finset V} {x y : V}
lemma Route.single {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {H : Finset V} {x : V} (xl : Lit G H x) : Route G H {x} (fun _ => x) 0 := by
  refine ⟨fun i hi j hj _ => by omega, fun _ h => by omega,?_,?_,fun _ _ h => by omega⟩
  · simp [eq_comm]
  intro z hz
  exact (mem_singleton.mp hz).symm ▸ xl

lemma Cluster.path (c : Cluster G H C) (xc : x ∈ C) (yc : y ∈ C) :
    ∃ S ⊆ C, ∃ f n, Route G H S f n ∧ f 0 = x ∧ f n = y := by
  let I := C.filter fun z => ∃ S ⊆ C, ∃ f n, Route G H S f n ∧ f 0 = x ∧ f n = z
  have base : x ∈ I := mem_filter.mpr ⟨xc,{x},singleton_subset_iff.mpr xc,_,_,
    Route.single G (c.pure x xc).1,rfl,rfl⟩
  have sub : C ⊆ I := by
    apply c.connected I (filter_subset _ _) ⟨x,base⟩
    intro z hz w wc zw
    obtain ⟨zc,S,sc,f,n,r,fx,rfl⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨wc,?_⟩
    by_cases ws : w ∈ S
    · obtain ⟨i,hi,rfl⟩ := (r.mem _).mp ws
      obtain ⟨U,t,us,_⟩ := r.seg (Nat.zero_le i) hi
      exact ⟨U,us.trans sc,_,_,t,by simpa,by simp⟩
    obtain ⟨g,t,a,b⟩ := r.push (c.pure _ wc).1 ws zw (fun _ => c.pure _ zc)
    exact ⟨_,insert_subset wc sc,_,_,t,a.trans fx,b⟩
  exact (mem_filter.mp (sub yc)).2

lemma Route.cluster {T : Finset V} {f : ℕ → V} {n : ℕ} (r : Route G H T f n)
    (pu : ∀ z ∈ T, Pure G H z) : Cluster G H T := ⟨⟨_,r.atIndex le_rfl⟩,pu,r.conn⟩

lemma Cluster.tree (c : Cluster G H C) : 2*C.card ≤ twice G C + 2 := by
  obtain ⟨x,xc⟩ := c.nonempty
  have u : ∀ S ⊆ C, x ∈ S → 2*S.card ≤ twice G S + 2 → 2*C.card ≤ twice G C + 2 := by
    intro S sc xs bound
    induction d : C.card - S.card using Nat.strong_induction_on generalizing S with
    | h k ih =>
      by_cases a : C ⊆ S
      · rw [Subset.antisymm a sc];exact bound
      have step : ∃ z ∈ S, ∃ y ∈ C, G.Adj z y ∧ y ∉ S := by
        by_contra! bad
        exact a (c.connected S sc ⟨x,xs⟩ bad)
      obtain ⟨z,zs,y,yc,zy,yo⟩ := step
      have l := (card_lt_card (show S ⊂ C from ⟨sc,a⟩))
      have e := card_insert_of_notMem yo
      have ne := (inside_pos G).mpr (show ∃ v ∈ S, G.Adj y v from ⟨z,zs,zy.symm⟩)
      exact ih _ (show C.card-(insert y S).card < k by omega) _ (insert_subset yc sc)
        (mem_insert_of_mem xs) (by rw [twice_insert G yo];omega) rfl
  exact u {x} (singleton_subset_iff.mpr xc) (by simp) (by simp)

end
end Ring
namespace Ring
variable {A H C : Finset V} {x z y : V}
lemma Zone.reach (p : Zone G A H) (c : Cluster G H C)
    (xl : Lit G H x) (xo : x ∉ C) (zc : z ∈ C) (xz : G.Adj x z)
    (yl : Lit G H y) (xy : G.Adj x y) (ne : y ≠ z)
    (touch : y ∈ C ∨ 0 < inside G C y) :
    ∃ S, Cycle G H S ∧ x ∈ S ∧ z ∈ S ∧ y ∈ S := by
  have path : ∃ T, ∃ f n, Route G H T f n ∧ f 0 = z ∧ f n = y ∧ x ∉ T := by
    by_cases yc : y ∈ C
    · obtain ⟨T,sub,f,n,r,a,b⟩ := Cluster.path G c zc yc
      exact ⟨T,f,n,r,a,b,fun v => xo (sub v)⟩
    obtain ⟨w,wc,yw⟩ := (inside_pos G).mp (touch.resolve_left yc)
    obtain ⟨T,sub,f,n,r,a,b⟩ := Cluster.path G c zc wc
    obtain ⟨g,u,d,e⟩ := r.push yl (fun v => yc (sub v)) (by rw [b];exact yw.symm)
      (fun _ => c.pure _ (sub (r.atIndex le_rfl)))
    exact ⟨_,g,_,u,d.trans a,e,fun h => (mem_insert.mp h).elim xy.ne (fun v => xo (sub v))⟩
  obtain ⟨T,f,n,r,rfl,rfl,out⟩ := path
  have pos : 0 < n := Nat.pos_of_ne_zero (fun h => ne (congrArg f h))
  have rev := r.rev
  obtain ⟨g,s,a,b⟩ := rev.push xl out (by rw [Nat.sub_self];exact xz.symm)
    (fun _ => by rw [Nat.sub_self];exact c.pure _ zc)
  have cy := Zone.all G p (n+2) (n+1) (by omega) s (by omega)
    (by rw [a,b,Nat.sub_zero];exact xy.symm)
  exact ⟨_,cy,mem_insert_self _ _,mem_insert_of_mem (r.atIndex (Nat.zero_le _)),
    mem_insert_of_mem (r.atIndex le_rfl)⟩

lemma Zone.limit (p : Zone G A H) (c : Cluster G H C)
    (xl : Lit G H x) (xo : x ∉ C) (zc : z ∈ C) (xz : G.Adj x z)
    {D : Finset V} (s : ∀ w ∈ D, Lit G H w ∧ (w ∈ C ∨ 0 < inside G C w)) :
    inside G D x ≤ 2 := by
  let E := (links G D x).erase z
  have one : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy w hw
    obtain ⟨yz,hy⟩ := mem_erase.mp hy
    obtain ⟨wz,hw⟩ := mem_erase.mp hw
    obtain ⟨yd,xy⟩ := mem_filter.mp hy
    obtain ⟨wd,xw⟩ := mem_filter.mp hw
    obtain ⟨S,q,xs,zs,ys⟩ := Zone.reach G p c xl xo zc xz (s _ yd).1 xy yz (s _ yd).2
    obtain ⟨T,t,xt,zt,wt⟩ := Zone.reach G p c xl xo zc xz (s _ wd).1 xw wz (s _ wd).2
    have sub : ({x,z} : Finset V) ⊆ S ∩ T :=
      insert_subset (mem_inter.mpr ⟨xs,xt⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨zs,zt⟩))
    have eq := Zone.distinct G p q t (by simpa [xz.ne] using card_le_card sub)
    subst T
    have zm : z ∈ links G S x := mem_filter.mpr ⟨zs,xz⟩
    have bd : ((links G S x).erase z).card ≤ 1 := by rw [card_erase_of_mem zm,link_card,q.deg _ xs]
    exact card_le_one.mp bd _ (mem_erase.mpr ⟨yz,mem_filter.mpr ⟨ys,xy⟩⟩)
      _ (mem_erase.mpr ⟨wz,mem_filter.mpr ⟨wt,xw⟩⟩)
  rw [← link_card]
  unfold E at one
  by_cases a : z ∈ links G D x
  · rw [card_erase_of_mem a] at one
    omega
  rw [erase_eq_of_notMem a] at one
  omega

end Ring
namespace Ring
variable {A H T C : Finset V} {x y z r : V}
lemma Zone.profit (p : Zone G A H) (sub : T ⊆ H)
    (light : ∀ z ∈ T, inside G H z ≤ 6)
    (gain : 6*T.card < twice G T + 2*across G T Hᶜ) :
    ∃ z ∈ H \ T, inside G H z ≤ inside G T z + 3 := by
  by_contra! bad
  have ne : (H \ T).Nonempty := by
    by_contra empty
    have eq := Subset.antisymm sub (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp empty))
    subst T
    have he := p.s.edges
    have hc := p.s.size
    have ae := p.p.ae
    obtain ⟨x,xr⟩ := p.roots_exist
    obtain ⟨xh,dx⟩ := mem_filter.mp xr
    have d := sum_lt_sum light ⟨x,xh,by omega⟩
    rw [sum_const,smul_eq_mul] at d
    unfold twice at he ae
    omega
  have co : Core G (H \ T) := by
    refine ⟨ne,fun z hz => ?_⟩
    have := inside_split G sub z
    have := bad z hz
    omega
  exact gain.not_ge (Zone.score G p sub co).1

lemma Zone.clusterCap (p : Zone G A H) (c : Cluster G H C) : twice G C ≤ 2*C.card := by
  by_contra! excess
  have ext : across G C Hᶜ = C.card * 2 := by
    apply ten_uniform
    intro z hz
    have := inside_add G p.p.eight z H
    have := (c.pure _ hz).1.2
    omega
  obtain ⟨z,hz,d⟩ := Zone.profit G p (T:=C) (fun _ u => (c.pure _ u).1.1) (fun _ u => (c.pure _ u).1.2.le) (by omega)
  obtain ⟨zh,zo⟩ := mem_sdiff.mp hz
  have low := Level.strong_deg G p.p.b p.s (by decide) z zh
  obtain ⟨x,xc,zx⟩ := (inside_pos G).mp (show 0 < inside G C z by omega)
  have zl := (c.pure _ xc).2 z zh zx.symm
  have := Zone.limit G p c (show Lit G H z from ⟨zh,zl⟩) zo xc zx
    (D:=C) (fun _ h => ⟨(c.pure _ h).1,Or.inl h⟩)
  omega

lemma Zone.parent (p : Zone G A H) (li : ∀ z ∈ T, Lit G H z)
    (rr : r ∈ roots G H) (gain : 2*T.card < twice G T + 2*inside G T r) :
    ∃ z ∈ H \ insert r T, inside G H z ≤ inside G (insert r T) z + 3 := by
  obtain ⟨rh,rd⟩ := mem_filter.mp rr
  have rt : r ∉ T := fun t => by have := (li _ t).2;omega
  have ext : across G T Hᶜ = T.card * 2 := by
    apply ten_uniform
    intro z hz
    have := inside_add G p.p.eight z H
    have := (li _ hz).2
    omega
  apply Zone.profit G p (insert_subset rh (fun _ u => (li _ u).1))
  · intro z hz
    rcases mem_insert.mp hz with rfl|u
    · omega
    exact (li _ u).2.le
  rw [card_insert_of_notMem rt,twice_insert G rt]
  unfold across at *
  rw [sum_insert rt]
  have := inside_add G p.p.eight r H
  omega

lemma Pure.miss {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : Finset V} {x y : V} (u : Pure G H x) (d : y ∈ H) (e : inside G H y ≠ 6) :
    ¬ G.Adj y x := fun h => e (u.2 y d h.symm)

lemma Cluster.miss {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H C : Finset V} {y : V} (c : Cluster G H C) (d : y ∈ H) (e : inside G H y ≠ 6) :
    inside G C y = 0 := by
  by_contra! bad
  obtain ⟨x,hx,xy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
  exact (c.pure _ hx).miss d e xy

end Ring
namespace Ring
structure Child (H : Finset V) (r x : V) : Prop where
  root : r ∈ roots G H
  light : Lit G H x
  edge : G.Adj r x

variable {A H C : Finset V} {r s x y w : V}
lemma Child.out {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H C : Finset V} {r x : V} (a : Child G H r x) (c : Cluster G H C) : x ∉ C := by
  intro t
  obtain ⟨h,d⟩ := mem_filter.mp a.root
  exact (c.pure _ t).miss h (by omega) a.edge

lemma Zone.uniq (p : Zone G A H) (a : Child G H r x) (b : Child G H s x) : r = s :=
  leaf_unique G p.p.b p.s a.root b.root a.light.1 a.light.2 a.edge b.edge

lemma Zone.sep (p : Zone G A H) (a : Child G H r x) (b : Child G H r y) : ¬G.Adj x y :=
  Zone.siblings G p a.root a.light b.light a.edge b.edge

lemma Zone.shared (p : Zone G A H) (a : Child G H r x) (b : Child G H r y)
    (ne : x ≠ y) (wl : Lit G H w) (xw : G.Adj x w) (yw : G.Adj y w) :
    ∃ z ∈ H, inside G H z = 7 ∧ G.Adj r z ∧ G.Adj x z ∧ G.Adj y z ∧ G.Adj w z := by
  have hit := (mem_filter.mp a.root).1
  have wx : ¬G.Adj r w := fun t => Zone.siblings G p a.root a.light wl a.edge t xw
  have d := inside_erase G hit w
  rw [if_neg wx,wl.2] at d
  have e := p.p.n
  have l := p.p.ac
  obtain ⟨z,zj,dj,xz,yz,wz⟩ := common_light G p.p.eight p.p.bad (by omega) p.p.b
    (down_level G p.s a.root)
    (light_root G hit a.light.1 a.light.2 a.edge) (light_root G hit b.light.1 b.light.2 b.edge)
    ne (mem_erase.mpr ⟨fun t => by have := (mem_filter.mp a.root).2;have := wl.2;subst w;omega,
      wl.1⟩) (by omega) xw yw
  have zh := (mem_erase.mp zj).2
  have zh' := inside_erase G hit z
  rw [dj] at zh'
  by_cases rz : G.Adj r z
  · rw [if_pos rz] at zh'
    exact ⟨z,zh,by omega,rz,xz,yz,wz⟩
  rw [if_neg rz] at zh'
  exact False.elim (ne (Zone.fork G p wl ⟨zh,by omega⟩ a.light b.light wz
    xw.symm xz.symm yw.symm yz.symm))

lemma Zone.not_common (p : Zone G A H) (a : Child G H r x) (b : Child G H r y)
    (ne : x ≠ y) (wc : Pure G H w) (xw : G.Adj x w) (yw : G.Adj y w) : False := by
  obtain ⟨z,zh,d,_,_,_,wz⟩ := Zone.shared G p a b ne wc.1 xw yw
  have := wc.2 z zh wz
  omega

end Ring
namespace Ring
variable {A H C X : Finset V} {r x y z : V}
lemma Zone.demand (p : Zone G A H) (c : Cluster G H C)
    (xs : ∀ x ∈ X, Child G H r x ∧ 0 < inside G C x) (xr : r ∈ roots G H)
    (sz : X.card ≤ 2) (gain : 2*C.card < twice G C + 2*across G X C) :
    ∃ y ∉ X ∪ C, Child G H r y ∧ 2 ≤ inside G C y := by
  have dis : Disjoint X C := disjoint_left.mpr fun _ t => (xs _ t).1.out c
  have all : ∀ x ∈ X ∪ C, Lit G H x ∧ (x ∈ C ∨ 0 < inside G C x) := by
    intro x hx
    rcases mem_union.mp hx with u|v
    · exact ⟨(xs _ u).1.light,Or.inr (xs _ u).2⟩
    exact ⟨(c.pure _ v).1,Or.inl v⟩
  have rl : r ∉ X ∪ C := by
    intro v
    have := (all _ v).1.2
    have := (mem_filter.mp xr).2
    omega
  have deg : X.card ≤ inside G (X ∪ C) r := by
    rw [← link_card]
    exact card_le_card (fun w h => mem_filter.mpr ⟨mem_union.mpr (.inl h),(xs w h).1.edge⟩)
  obtain ⟨y,hy,d⟩ := Zone.parent G p (T:=X ∪ C) (fun _ t => (all _ t).1) xr (by
    rw [card_union_of_disjoint dis,twice_union G dis];omega)
  obtain ⟨yh,yo⟩ := mem_sdiff.mp hy
  have yt : y ∉ X ∪ C := fun h => yo (mem_insert_of_mem h)
  have yr : y ≠ r := fun h => yo (mem_insert.mpr (.inl h))
  have low := Level.strong_deg G p.p.b p.s (by decide) y yh
  rw [insert30 G rl] at d
  have cap := inside_card G X y
  have sum := add30 G dis y
  have dl : inside G H y = 6 := by
    by_contra ne
    have m := c.miss yh ne
    have eq : inside G H y = 5 := by split at d <;> omega
    have root : y ∈ roots G H := mem_filter.mpr ⟨yh,eq⟩
    have miss := level_indep G p.p.b p.s (by decide) xr root
    rw [if_neg miss] at d
    obtain ⟨w,wx,yw⟩ := (inside_pos G).mp (show 0 < inside G X y by omega)
    exact yr (Zone.uniq G p ⟨root,(xs _ wx).1.light,yw⟩ (xs _ wx).1)
  have ylight : Lit G H y := ⟨yh,dl⟩
  have bound : inside G (X ∪ C) y ≤ 2 := by
    by_cases hit : 0 < inside G C y
    · obtain ⟨w,wc,yw⟩ := (inside_pos G).mp hit
      exact Zone.limit G p c ylight (fun h => yt (mem_union.mpr (.inr h))) wc yw all
    omega
  have ry : G.Adj r y := by
    by_contra ne
    rw [if_neg ne] at d
    omega
  have child : Child G H r y := ⟨xr,ylight,ry⟩
  have miss : inside G X y = 0 := by
    by_contra! ne
    obtain ⟨w,wx,yw⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero ne)
    exact Zone.sep G p child (xs _ wx).1 yw
  exact ⟨y,yt,child,by rw [if_pos ry] at d;omega⟩

end Ring
namespace Ring
variable {A H C : Finset V} {r x y : V}
lemma Zone.one (p : Zone G A H) (c : Cluster G H C) (a : Child G H r x) :
    inside G C x ≤ 1 := by
  induction C using Finset.strongInductionOn generalizing x with
  | _ C ih =>
    by_contra! many
    obtain ⟨z,hz,w,hw,ne⟩ := two_in (S:=links G C x) (by rw [link_card];omega)
    obtain ⟨zc,xz⟩ := mem_filter.mp hz
    obtain ⟨wc,xw⟩ := mem_filter.mp hw
    obtain ⟨S,sub,f,n,t,rfl,rfl⟩ := Cluster.path G c zc wc
    have d := Route.cluster G t (fun _ u => c.pure _ (sub u))
    have high := two_hits (t.atIndex le_rfl) (t.atIndex (Nat.zero_le _)) ne xw xz
    by_cases eq : S = C
    · subst S
      have lo := Cluster.tree G c
      obtain ⟨y,yo,b,yy⟩ := Zone.demand G p c (X:={x})
        (fun z hz => by rw [mem_singleton] at hz;subst z;exact ⟨a,by omega⟩) a.root
        (by simp) (by simp only [across,sum_singleton];omega)
      have yx : y ≠ x := fun h => yo (mem_union.mpr (.inl (mem_singleton.mpr h)))
      have miss : ¬G.Adj (f 0) y :=
        fun u => Zone.not_common G p b a yx (c.pure _ zc) u.symm xz
      have pos : 1 ≤ n := Nat.pos_of_ne_zero (fun h => ne (congrArg f h))
      obtain ⟨U,u,uc,v⟩ := t.seg pos le_rfl
      have drop : U = C.erase (f 0) := by
        apply eq_of_subset_of_card_le
        · intro z hz
          obtain ⟨i,hi,lim,eq⟩ := v z hz
          exact mem_erase.mpr ⟨fun h => by
            have := t.inj _ lim 0 (by omega) (eq.trans h);omega,uc hz⟩
        rw [card_erase_of_mem zc,t.size,u.size]
        omega
      have h := ih U (by rw [drop];exact erase_ssubset zc)
        (Route.cluster G u (fun _ k => c.pure _ (uc k))) b
      rw [drop] at h
      have e := inside_erase G zc y
      rw [if_neg miss] at e
      omega
    have h := ih S (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩) d a
    omega

lemma Zone.touched (p : Zone G A H) (c : Cluster G H C) (a : Child G H r x)
    (hit : 0 < inside G C x) : twice G C + 2 = 2*C.card := by
  have lo := Cluster.tree G c
  obtain ⟨k,ke⟩ := twice_even G C
  by_contra! bad
  obtain ⟨y,_,b,m⟩ := Zone.demand G p c (X:={x})
    (fun z hz => by rw [mem_singleton] at hz;subst z;exact ⟨a,hit⟩) a.root
    (by simp) (by simp only [across,sum_singleton];omega)
  have := Zone.one G p c b
  omega

lemma Zone.only (p : Zone G A H) (c : Cluster G H C) (a : Child G H r x)
    (b : Child G H r y) (hx : 0 < inside G C x) (hy : 0 < inside G C y) : x = y := by
  by_contra ne
  have lo := Cluster.tree G c
  have no : x ∉ ({y} : Finset V) := by simp [ne]
  obtain ⟨z,_,d,m⟩ := Zone.demand G p c (X:={x,y})
    (fun z hz => by simp only [mem_insert,mem_singleton] at hz;rcases hz with rfl|rfl
                    · exact ⟨a,hx⟩
                    exact ⟨b,hy⟩) a.root
    (by simp [ne]) (by simp only [across,sum_insert no,sum_singleton];omega)
  have := Zone.one G p c d
  omega

end Ring
namespace Ring
variable {A H T C : Finset V} {r s x y z : V}
lemma Zone.parents (p : Zone G A H) (li : ∀ z ∈ T, Lit G H z)
    (rr : r ∈ roots G H) (sr : s ∈ roots G H) (ne : r ≠ s)
    (gain : 2*T.card < twice G T + 2*inside G T r + 2*inside G T s) :
    ∃ z ∈ H \ insert r (insert s T),
      inside G H z ≤ (if G.Adj r z then 1 else 0) + (if G.Adj s z then 1 else 0) + inside G T z + 3 := by
  obtain ⟨rh,rd⟩ := mem_filter.mp rr
  obtain ⟨sh,sd⟩ := mem_filter.mp sr
  have rt : r ∉ insert s T := by
    simp only [mem_insert,ne,false_or]
    exact fun t => by have := (li _ t).2;omega
  have st : s ∉ T := fun t => by have := (li _ t).2;omega
  have ext : across G T Hᶜ = T.card * 2 := by
    apply ten_uniform
    intro z hz
    have := inside_add G p.p.eight z H
    have := (li _ hz).2
    omega
  have sub := insert_subset rh (insert_subset sh (show T ⊆ H from fun _ u => (li _ u).1))
  obtain ⟨z,hz,d⟩ := Zone.profit G p sub (by
    intro z hz
    simp only [mem_insert] at hz
    rcases hz with rfl|rfl|u
    · omega
    · omega
    exact (li _ u).2.le) (by
      rw [card_insert_of_notMem rt,card_insert_of_notMem st,twice_insert G rt,
        twice_insert G st,insert30 G st]
      unfold across at *
      rw [sum_insert rt,sum_insert st]
      have := inside_add G p.p.eight r H
      have := inside_add G p.p.eight s H
      omega)
  rw [insert30 G rt,insert30 G st] at d
  exact ⟨_,hz,by omega⟩

lemma Zone.young (p : Zone G A H) (a : Child G H r x)
    (zr : z ∈ roots G H) (ne : z ≠ r) : ¬G.Adj x z :=
  fun xz => ne (Zone.uniq G p ⟨zr,a.light,xz.symm⟩ a)

lemma Zone.clean (p : Zone G A H) (c : Cluster G H C)
    (a : Child G H r x) (hx : 0 < inside G C x) (zl : Lit G H z)
    (zx : z ≠ x) (rz : G.Adj r z) : inside G C z = 0 := by
  by_contra! h
  exact zx (Zone.only G p c ⟨a.root,zl,rz⟩ a (Nat.pos_of_ne_zero h) hx)

lemma Zone.witness (p : Zone G A H) (c : Cluster G H C) (a : Child G H r x)
    (b : Child G H s y) (ne : x ≠ y) (hx : 0 < inside G C x) (hy : 0 < inside G C y) :
    r ≠ s ∧ ∃ z ∈ H, inside G H z = 7 ∧ G.Adj r z ∧ G.Adj s z ∧
      G.Adj x z ∧ G.Adj y z := by
  have rs : r ≠ s := fun eq => ne (Zone.only G p c a (eq.symm ▸ b) hx hy)
  have yo := b.out c
  have xo : x ∉ insert y C := by simp [ne,a.out c]
  let T := insert x (insert y C)
  have all : ∀ w ∈ T, Lit G H w ∧ (w ∈ C ∨ 0 < inside G C w) := by
    intro w hw
    simp only [T,mem_insert] at hw
    rcases hw with rfl|rfl|u
    · exact ⟨a.light,Or.inr hx⟩
    · exact ⟨b.light,Or.inr hy⟩
    exact ⟨(c.pure _ u).1,Or.inl u⟩
  have gain : 2*T.card < twice G T + 2*inside G T r + 2*inside G T s := by
    have tx : x ∈ T := by simp [T]
    have ty : y ∈ T := by simp [T]
    have := (inside_pos G).mpr (show ∃ w ∈ T, G.Adj r w from ⟨_,tx,a.edge⟩)
    have := (inside_pos G).mpr (show ∃ w ∈ T, G.Adj s w from ⟨_,ty,b.edge⟩)
    have := Cluster.tree G c
    rw [show T = insert x (insert y C) from rfl,card_insert_of_notMem xo,
      card_insert_of_notMem yo,twice_insert G xo,twice_insert G yo,insert30 G yo x]
    unfold T at *
    omega
  obtain ⟨z,hz,d⟩ := Zone.parents G p (fun _ h => (all _ h).1) a.root b.root rs gain
  obtain ⟨zh,zo⟩ := mem_sdiff.mp hz
  simp only [T,mem_insert,not_or] at zo
  obtain ⟨zr,zs,zx,zy,zc⟩ := zo
  have low := Level.strong_deg G p.p.b p.s (by decide) z zh
  have t : inside G T z =
      (if G.Adj x z then 1 else 0) + ((if G.Adj y z then 1 else 0) + inside G C z) := by
    unfold T
    rw [insert30 G xo,insert30 G yo]
  refine ⟨rs,z,zh,?_⟩
  have single : ∀ w, (if G.Adj w z then 1 else 0) ≤ 1 := by intro w;split <;> omega
  have := single x
  have := single y
  have := single r
  have := single s
  by_cases l : inside G H z = 6
  · have zl : Lit G H z := ⟨zh,l⟩
    by_cases adj : G.Adj r z
    · have sb : ¬G.Adj s z := fun e => rs (Zone.uniq G p ⟨a.root,zl,adj⟩ ⟨b.root,zl,e⟩)
      have xz := Zone.sep G p a ⟨a.root,zl,adj⟩
      have := Zone.clean G p c a hx zl zx adj
      rw [if_neg xz] at t
      rw [if_neg sb] at d
      omega
    rw [if_neg adj] at d
    by_cases sz : G.Adj s z
    · have yz := Zone.sep G p b ⟨b.root,zl,sz⟩
      have := Zone.clean G p c b hy zl zy sz
      rw [if_neg yz] at t
      omega
    rw [if_neg sz] at d
    obtain ⟨w,wc,zw⟩ := (inside_pos G).mp (show 0 < inside G C z by omega)
    have := Zone.limit G p c zl zc wc zw all
    omega
  have := c.miss zh l
  by_cases q : inside G H z = 5
  · have rr : z ∈ roots G H := mem_filter.mpr ⟨zh,q⟩
    rw [if_neg (Zone.young G p a rr zr),if_neg (Zone.young G p b rr zs)] at t
    rw [if_neg (level_indep G p.p.b p.s (by decide) a.root rr)] at d
    omega
  split_ifs at t d <;> first | omega | exact ⟨by omega,by assumption,by assumption,by assumption,by assumption⟩

end Ring
namespace Ring
variable {A H T C : Finset V} {r x y z : V}
structure Touch (H C : Finset V) (x y : V) : Prop where
  c : Cluster G H C
  xl : Lit G H x
  yl : Lit G H y
  xo : x ∉ C
  yo : y ∉ C
  ne : x ≠ y
  xh : 0 < inside G C x
  yh : 0 < inside G C y

lemma Zone.pairDemand (p : Zone G A H) (a : Child G H r x) (yl : Lit G H y)
    (ne : x ≠ y) (pure : ∀ w ∈ T, Pure G H w)
    (xo : x ∉ T) (yo : y ∉ T)
    (free : ∀ w, Child G H r w → w ≠ x → inside G T w = 0)
    (gain : 2*T.card+2 < twice G T + 2*inside G T y + 2*inside G (insert y T) x) :
    ∃ z ∉ insert x (insert y T), Lit G H z ∧ 3 ≤ inside G (insert x (insert y T)) z := by
  let U := insert x (insert y T)
  have xno : x ∉ insert y T := by simp [ne,xo]
  have li : ∀ w ∈ U, Lit G H w := by
    intro w hw
    simp only [U,mem_insert] at hw
    rcases hw with rfl|rfl|v
    · exact a.light
    · exact yl
    exact (pure _ v).1
  have xr : 0 < inside G U r := (inside_pos G).mpr ⟨x,mem_insert_self _ _,a.edge⟩
  have rn : r ∉ U := by
    intro h
    have := (li _ h).2
    have := (mem_filter.mp a.root).2
    omega
  obtain ⟨z,hz,d⟩ := Zone.parent G p li a.root (by
    unfold U at *
    rw [twice_insert G xno,twice_insert G yo,card_insert_of_notMem xno,card_insert_of_notMem yo]
    omega)
  obtain ⟨zh,zo⟩ := mem_sdiff.mp hz
  have zr : z ≠ r := fun h => zo (mem_insert.mpr (.inl h))
  have zu : z ∉ U := fun h => zo (mem_insert_of_mem h)
  have zx : z ≠ x := fun h => zu (mem_insert.mpr (.inl h))
  have e : inside G U z =
      (if G.Adj x z then 1 else 0) + ((if G.Adj y z then 1 else 0) + inside G T z) := by
    unfold U
    rw [insert30 G xno,insert30 G yo]
  have b : ∀ v, (if G.Adj v z then 1 else 0) ≤ 1 := by intro v;split <;> omega
  have := b x
  have := b y
  have := b r
  have lo := Level.strong_deg G p.p.b p.s (by decide) z zh
  rw [insert30 G rn] at d
  have dl : inside G H z = 6 := by
    by_contra l
    have no : inside G T z = 0 := by
      by_contra! u
      obtain ⟨w,wt,zw⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero u)
      exact (pure _ wt).miss zh l zw
    have root : z ∈ roots G H := mem_filter.mpr ⟨zh,by omega⟩
    rw [if_neg (Zone.young G p a root zr)] at e
    rw [if_neg (level_indep G p.p.b p.s (by decide) a.root root)] at d
    omega
  have lit : Lit G H z := ⟨zh,dl⟩
  have rz : ¬ G.Adj r z := by
    intro hit
    have u : Child G H r z := ⟨a.root,lit,hit⟩
    rw [if_neg (Zone.sep G p a u),free z u zx] at e
    omega
  rw [if_neg rz] at d
  exact ⟨z,zu,lit,show 3 ≤ inside G U z by omega⟩

lemma Zone.common_bound (p : Zone G A H) (t : Touch G H C x y)
    (zl : Lit G H z) (zo : z ∉ C) : inside G (insert x (insert y C)) z ≤ 2 := by
  by_cases hit : 0 < inside G C z
  · obtain ⟨w,wc,zw⟩ := (inside_pos G).mp hit
    apply Zone.limit G p t.c zl zo wc zw
    intro v hv
    simp only [mem_insert] at hv
    rcases hv with rfl|rfl|u
    · exact ⟨t.xl,Or.inr t.xh⟩
    · exact ⟨t.yl,Or.inr t.yh⟩
    exact ⟨(t.c.pure _ u).1,Or.inl u⟩
  rw [insert30 G (show x ∉ insert y C by simp [t.ne,t.xo]),insert30 G t.yo]
  split_ifs <;> omega

lemma Zone.noEdge (p : Zone G A H) (a : Child G H r x) (u : Touch G H C x y) :
    ¬G.Adj x y := by
  intro xy
  obtain ⟨z,zo,zl,m⟩ := Zone.pairDemand G p a u.yl u.ne
    u.c.pure u.xo u.yo (fun w d ne => Zone.clean G p u.c a u.xh d.light ne d.edge) (by
      rw [insert30 G u.yo,if_pos xy.symm]
      have := Cluster.tree G u.c
      have := u.xh
      have := u.yh
      omega)
  have := Zone.common_bound G p u zl (fun h => zo (mem_insert_of_mem (mem_insert_of_mem h)))
  omega

end Ring
namespace Ring
variable {A H C D : Finset V} {x y : V}
lemma Zone.cross (p : Zone G A H) (u : Touch G H C x y) (xy : G.Adj x y) :
    ∃ S, Cycle G H S ∧ x ∈ S ∧ y ∈ S ∧ S ⊆ insert x (insert y C) := by
  obtain ⟨z,zc,xz⟩ := (inside_pos G).mp u.xh
  obtain ⟨w,wc,yw⟩ := (inside_pos G).mp u.yh
  obtain ⟨T,sub,f,n,t,rfl,rfl⟩ := Cluster.path G u.c zc wc
  obtain ⟨g,r,a,b⟩ := t.push u.yl (fun h => u.yo (sub h)) yw.symm (fun _ => u.c.pure _ wc)
  have xo : x ∉ insert y T := by simp [u.ne,show x ∉ T from fun h => u.xo (sub h)]
  obtain ⟨h,s,i,j⟩ := r.rev.push u.xl xo (by rw [Nat.sub_self,a];exact xz.symm)
    (fun _ => by rw [Nat.sub_self,a];exact u.c.pure _ zc)
  have q := Zone.all G p (n+3) (n+2) (by omega) s (by omega)
    (by rw [i,Nat.sub_zero,b,j];exact xy.symm)
  exact ⟨_,q,mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _),
    insert_subset_insert x (insert_subset_insert y sub)⟩

lemma Zone.double (p : Zone G A H) (u : Touch G H C x y) (v : Touch G H D x y)
    (dis : Disjoint C D) : ¬ G.Adj x y := by
  intro xy
  obtain ⟨S,q,xs,ys,sc⟩ := Zone.cross G p u xy
  obtain ⟨T,t,xt,yt,td⟩ := Zone.cross G p v xy
  have sub : ({x,y} : Finset V) ⊆ S ∩ T :=
    insert_subset (mem_inter.mpr ⟨xs,xt⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ys,yt⟩))
  have eq := Zone.distinct G p q t (by simpa [u.ne] using card_le_card sub)
  subst T
  have bd : S ⊆ {x,y} := by
    intro w hw
    have a := sc hw
    have b := td hw
    simp only [mem_insert,mem_singleton] at a b ⊢
    exact a.elim Or.inl (fun l => l.elim Or.inr (fun wc => b.elim Or.inl (fun k =>
      k.elim Or.inr (fun wd => False.elim (disjoint_left.mp dis wc wd)))))
  have z := card_le_card bd
  simp [u.ne] at z
  have := q.large
  omega

lemma Touch.shrink {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H C : Finset V} {x y z : V} (u : Touch G H C x y) (zl : Lit G H z)
    (zo : z ∉ C) (ne : x ≠ z) (many : 2 ≤ inside G C z) :
    ∃ S ⊂ C, Touch G H S x y ∨ Touch G H S x z := by
  obtain ⟨v,vc,xv⟩ := (inside_pos G).mp u.xh
  obtain ⟨w,wc,yw⟩ := (inside_pos G).mp u.yh
  obtain ⟨T,sub,f,n,t,rfl,rfl⟩ := Cluster.path G u.c vc wc
  by_cases eq : T = C
  · subst T
    have pos : 1 ≤ n := by have := t.size;have := inside_card G C z;omega
    obtain ⟨S,d,sc,desc⟩ := t.seg (Nat.zero_le (n-1)) (by omega)
    have ss : S ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨sc,fun h => by
      have := congrArg Finset.card h;rw [d.size,t.size] at this;omega⟩
    have small := lower_inside G sc z
    rw [d.size,t.size] at small
    exact ⟨S,ss,Or.inr ⟨Route.cluster G d (fun _ h => u.c.pure _ (sc h)),u.xl,zl,
      fun k => u.xo (sc k),fun k => zo (sc k),ne,
      (inside_pos G).mpr ⟨_,d.atIndex (Nat.zero_le _),xv⟩,by omega⟩⟩
  exact ⟨T,Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩,Or.inl ⟨Route.cluster G t
    (fun _ h => u.c.pure _ (sub h)),u.xl,u.yl,fun h => u.xo (sub h),fun h => u.yo (sub h),
    u.ne,(inside_pos G).mpr ⟨_,t.atIndex (Nat.zero_le _),xv⟩,(inside_pos G).mpr ⟨_,t.atIndex le_rfl,yw⟩⟩⟩

end Ring
namespace Ring
variable {A H C D : Finset V} {r x y : V}
lemma Zone.change (p : Zone G A H) (a : Child G H r x)
    (u : Touch G H C x y) (v : Touch G H D x y) (dis : Disjoint C D) :
    ∃ z, Touch G H C x z ∧ Touch G H D x z ∧
      (2 ≤ inside G C z ∨ 2 ≤ inside G D z) := by
  have xo : x ∉ C ∪ D := by simp [u.xo,v.xo]
  have yo : y ∉ C ∪ D := by simp [u.yo,v.yo]
  have pure : ∀ w ∈ C ∪ D, Pure G H w := fun _ hw =>
    (mem_union.mp hw).elim (u.c.pure _) (v.c.pure _)
  have free : ∀ w, Child G H r w → w ≠ x → inside G (C ∪ D) w = 0 := by
    intro w b ne
    rw [add30 G dis,Zone.clean G p u.c a u.xh b.light ne b.edge,
      Zone.clean G p v.c a v.xh b.light ne b.edge]
  obtain ⟨z,out,zl,d⟩ := Zone.pairDemand G p a u.yl u.ne pure xo yo free (by
    have := u.xh
    have := u.yh
    have := v.xh
    have := v.yh
    have := Cluster.tree G u.c
    have := Cluster.tree G v.c
    rw [card_union_of_disjoint dis,twice_union G dis,add30 G dis,insert30 G yo,add30 G dis]
    omega)
  simp only [mem_insert,mem_union,not_or] at out
  obtain ⟨zx,zy,zc,zd⟩ := out
  have bc := Zone.common_bound G p u zl zc
  have bd := Zone.common_bound G p v zl zd
  rw [insert30 G (show x ∉ insert y C by simp [u.ne,u.xo]),insert30 G u.yo] at bc
  rw [insert30 G (show x ∉ insert y D by simp [u.ne,v.xo]),insert30 G v.yo] at bd
  rw [insert30 G (show x ∉ insert y (C ∪ D) by simp [u.ne,xo]),insert30 G yo,add30 G dis] at d
  have c : 0 < inside G C z := by omega
  have e : 0 < inside G D z := by omega
  have uc : Touch G H C x z := ⟨u.c,a.light,zl,u.xo,zc,Ne.symm zx,u.xh,c⟩
  have vd : Touch G H D x z := ⟨v.c,a.light,zl,v.xo,zd,Ne.symm zx,v.xh,e⟩
  have nz := Zone.double G p (show Touch G H C y z from ⟨u.c,u.yl,zl,u.yo,zc,Ne.symm zy,u.yh,c⟩)
    ⟨v.c,v.yl,zl,v.yo,zd,Ne.symm zy,v.yh,e⟩ dis
  rw [if_neg (Zone.noEdge G p a uc),if_neg nz] at d
  exact ⟨z,uc,vd,by omega⟩

lemma Zone.noRepeat (p : Zone G A H) (a : Child G H r x)
    (u : Touch G H C x y) (v : Touch G H D x y) (dis : Disjoint C D) : False := by
  induction value : C.card + D.card using Nat.strong_induction_on generalizing C D y with
  | h k ih =>
    obtain ⟨z,b,c,m⟩ := Zone.change G p a u v dis
    rcases m with m|m
    · obtain ⟨S,ss,g⟩ := u.shrink b.yl b.yo b.ne m
      have := card_lt_card ss
      rcases g with g|g
      · exact ih _ (show S.card+D.card < k by omega) g v (Disjoint.mono_left ss.1 dis) rfl
      exact ih _ (show S.card+D.card < k by omega) g c (Disjoint.mono_left ss.1 dis) rfl
    obtain ⟨S,ss,g⟩ := v.shrink c.yl c.yo c.ne m
    have := card_lt_card ss
    rcases g with g|g
    · exact ih _ (show C.card+S.card < k by omega) u g (Disjoint.mono_right ss.1 dis) rfl
    exact ih _ (show C.card+S.card < k by omega) b g (Disjoint.mono_right ss.1 dis) rfl

end Ring
namespace Ring
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
def Joined (H P : Finset V) (t : V × V) : Prop := ∃ C ⊆ P, Touch G H C t.1 t.2
def joins (H P X : Finset V) [DecidablePred (Joined G H P)] : Finset (V × V) :=
  (X ×ˢ X).filter (Joined G H P)

def Eligible (H : Finset V) (x y z : V) : Prop :=
  x ≠ y ∧ z ∈ H ∧ inside G H z = 7 ∧ G.Adj x z ∧ G.Adj y z ∧
    ∃ r s, Child G H r x ∧ Child G H s y ∧ r ≠ s ∧ G.Adj r z ∧ G.Adj s z

variable {H C X P Q : Finset V}
lemma joins_mono {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {H X P Q : Finset V} (sub : P ⊆ Q) : joins G H P X ⊆ joins G H Q X := by
  intro t ht
  obtain ⟨hx,D,d,u⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨hx,D,d.trans sub,u⟩

lemma joints_lower (c : Cluster G H C) (ch : ∀ x ∈ X, ∃ r, Child G H r x)
    (L : Finset V) (sub : L ⊆ X) (hit : ∀ x ∈ L, 0 < inside G C x) :
    L.card * L.card ≤ (joins G H C X).card + L.card := by
  have i : L ×ˢ L ⊆ joins G H C X ∪ L.diag := by
    rintro ⟨x,y⟩ t
    obtain ⟨xl,yl⟩ := mem_product.mp t
    by_cases eq : x = y
    · exact mem_union.mpr (.inr (by simp [eq,yl]))
    obtain ⟨r,a⟩ := ch x (sub xl)
    obtain ⟨s,b⟩ := ch y (sub yl)
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_product.mpr ⟨sub xl,sub yl⟩,C,Subset.rfl,
      c,a.light,b.light,a.out c,b.out c,eq,hit _ xl,hit _ yl⟩))
  simpa only [card_product,diag_card] using (card_le_card i).trans (card_union_le _ _)

end
variable {A H C X P Q : Finset V}
lemma Zone.chargeJoin (p : Zone G A H) (ch : ∀ x ∈ X, ∃ r, Child G H r x)
    {x y : V} (t : (x,y) ∈ joins G H P X) : ¬G.Adj x y ∧ ∃ z, Eligible G H x y z := by
  obtain ⟨hx,C,_,u⟩ := mem_filter.mp t
  obtain ⟨xx,yx⟩ := mem_product.mp hx
  obtain ⟨r,a⟩ := ch x xx
  obtain ⟨s,b⟩ := ch y yx
  obtain ⟨rs,z,zh,dz,rz,sz,xz,yz⟩ := Zone.witness G p u.c a b u.ne u.xh u.yh
  exact ⟨Zone.noEdge G p a u,z,u.ne,zh,dz,xz,yz,r,s,a,b,rs,rz,sz⟩

lemma Zone.count (p : Zone G A H) (c : Cluster G H C)
    (ch : ∀ x ∈ X, ∃ r, Child G H r x) :
    twice G C + 2*across G X C ≤ 2*C.card + (joins G H C X).card ∧
    2*twice G C + 4*across G X C ≤ 6*C.card + (joins G H C X).card := by
  let L := X.filter fun x => 0 < inside G C x
  have hit : ∀ x ∈ L, 0 < inside G C x := fun _ h => (mem_filter.mp h).2
  have sub : L ⊆ X := filter_subset _ _
  have d : across G X C = L.card := by
    have a : ∀ x ∈ X, inside G C x = if 0 < inside G C x then 1 else 0 := by
      intro x hx
      obtain ⟨r,b⟩ := ch x hx
      have := Zone.one G p c b
      split <;> omega
    unfold across
    rw [sum_congr rfl a,sum_boole,Nat.cast_id]
  have lo := joints_lower G c ch L sub hit
  have base := card_pos.mpr c.nonempty
  by_cases z : L.card = 0
  · have := Zone.clusterCap G p c
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
  obtain ⟨r,a⟩ := ch x (sub hx)
  have tree := Zone.touched G p c a (hit _ hx)
  have q : 5*L.card ≤ L.card*L.card + 6 ∧ 3*L.card ≤ L.card*L.card + 2 := by
    rcases show L.card = 1 ∨ L.card = 2 ∨ L.card = 3 ∨ L.card = 4 ∨ 5 ≤ L.card by omega with v|v|v|v|v
    · rw [v];decide
    · rw [v];decide
    · rw [v];decide
    · rw [v];decide
    have := Nat.mul_le_mul_right L.card v
    omega
  omega

end Ring
namespace Ring
variable {A H X P Q : Finset V}
lemma Zone.join_add (p : Zone G A H) (ch : ∀ x ∈ X, ∃ r, Child G H r x)
    (dis : Disjoint P Q) :
    (joins G H P X).card + (joins G H Q X).card ≤ (joins G H (P ∪ Q) X).card := by
  have d : Disjoint (joins G H P X) (joins G H Q X) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ u v
    obtain ⟨hx,C,cp,c⟩ := mem_filter.mp u
    obtain ⟨_,D,dq,b⟩ := mem_filter.mp v
    obtain ⟨r,a⟩ := ch x (mem_product.mp hx).1
    exact Zone.noRepeat G p a c b (dis.mono cp dq)
  rw [← card_union_of_disjoint d]
  exact card_le_card (union_subset (joins_mono G subset_union_left) (joins_mono G subset_union_right))

lemma Zone.sum (p : Zone G A H) (pu : ∀ z ∈ P, Pure G H z)
    (ch : ∀ x ∈ X, ∃ r, Child G H r x) :
    twice G P + 2*across G X P ≤ 2*P.card + (joins G H P X).card ∧
    2*twice G P + 4*across G X P ≤ 6*P.card + (joins G H P X).card := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases h : P.Nonempty
    · by_cases c : Cluster G H P
      · exact Zone.count G p c ch
      have bad : ¬ ∀ I ⊆ P, I.Nonempty → (∀ x ∈ I, ∀ y ∈ P, G.Adj x y → y ∈ I) → P ⊆ I :=
        fun a => c ⟨h,pu,a⟩
      push Not at bad
      obtain ⟨I,sub,ne,close,strict⟩ := bad
      have left := ih I ⟨sub,strict⟩ (fun _ k => pu _ (sub k))
      have right := ih (P \ I) ⟨sdiff_subset,by
        intro h
        obtain ⟨z,hz⟩ := ne
        exact (mem_sdiff.mp (h (sub hz))).2 hz⟩ (fun _ k => pu _ (mem_sdiff.mp k).1)
      have dis : Disjoint I (P \ I) := disjoint_left.mpr fun _ t u => (mem_sdiff.mp u).2 t
      have q := Zone.join_add G p ch dis
      have eq : I ∪ (P \ I) = P := union_sdiff_of_subset sub
      rw [eq] at q
      have a := twice_union G dis
      have b := across_union G dis X
      have d := card_union_of_disjoint dis
      rw [eq] at a b d
      have z : across G I (P \ I) = 0 := by
        apply sum_eq_zero
        intro x hx
        by_contra! pos
        obtain ⟨y,hy,xy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero pos)
        exact (mem_sdiff.mp hy).2 (close x hx y (mem_sdiff.mp hy).1 xy)
      omega
    rw [not_nonempty_iff_eq_empty.mp h]
    simp [twice,across,inside]

end Ring
namespace Ring
structure Neutral (H : Finset V) (w : V) : Prop where
  light : Lit G H w
  no : ∀ r ∈ roots G H, ¬ G.Adj r w

def Free (H : Finset V) (x w : V) : Prop :=
  G.Adj x w ∧ ∀ z ∈ H, 7 ≤ inside G H z → G.Adj x z → ¬ G.Adj w z

structure Via (H : Finset V) (r s x y w : V) : Prop where
  a : Child G H r x
  b : Child G H s y
  n : Neutral G H w
  ne : x ≠ y
  l : Free G H x w
  u : Free G H y w

variable {A H : Finset V} {r s x y z w : V}
lemma Zone.openFree (p : Zone G A H) (a : Child G H r x) (wl : Lit G H w)
    (f : Free G H x w) (zl : Lit G H z) (ne : z ≠ x) (rz : G.Adj r z) : ¬ G.Adj w z := by
  intro wz
  obtain ⟨t,th,dt,_,xt,_,wt⟩ := Zone.shared G p a ⟨a.root,zl,rz⟩ ne.symm wl f.1 wz.symm
  exact f.2 _ th dt.ge xt wt

lemma Via.swap {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : Finset V} {r s x y w : V} (u : Via G H r s x y w) : Via G H s r y x w :=
  ⟨u.b,u.a,u.n,u.ne.symm,u.u,u.l⟩

lemma Via.separate (p : Zone G A H) (u : Via G H r s x y w) : r ≠ s := by
  intro e
  subst s
  exact Zone.openFree G p u.a u.n.light u.l u.b.light u.ne.symm u.b.edge u.u.1.symm

lemma Via.light {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : Finset V} {r s x y w : V} (u : Via G H r s x y w) :
    ∀ z ∈ ({x,y,w} : Finset V), Lit G H z := by
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact u.a.light
  · exact u.b.light
  exact u.n.light

lemma triple_degree {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y w : V} (xy : x ≠ y) (xw : x ≠ w) (yw : y ≠ w) (z : V) :
    inside G {x,y,w} z = sees G x z + (sees G y z + sees G w z) := by
  rw [insert30 G (show x ∉ ({y,w} : Finset V) by simp [xy,xw]),
    insert30 G (show y ∉ ({w} : Finset V) by simp [yw])]
  have d := insert30 G (show w ∉ (∅ : Finset V) by simp) z
  rw [show inside G ∅ z = 0 by simp [inside],add_zero] at d
  rw [show ({w} : Finset V) = insert w ∅ by rfl,d]
  rfl

lemma Via.bound (p : Zone G A H) (u : Via G H r s x y w) (zh : z ∈ H)
    (zx : z ≠ x) :
    inside G {x,y,w} z + sees G r z + 4 ≤ inside G H z := by
  rw [triple_degree G u.ne u.l.1.ne u.u.1.ne]
  have := sees_le G x z
  have := sees_le G y z
  have := sees_le G w z
  have := sees_le G r z
  have low := Level.strong_deg G p.p.b p.s (by decide) z zh
  by_cases d : inside G H z = 5
  · have zr : z ∈ roots G H := mem_filter.mpr ⟨zh,d⟩
    have := (sees_zero G).mpr (u.n.no z zr)
    rw [(sees_zero G).mpr (fun t => u.n.no z zr t.symm),
      (sees_zero G).mpr (level_indep G p.p.b p.s (by decide) u.a.root zr)]
    by_cases xz : G.Adj x z
    · have eq := Zone.uniq G p u.a ⟨zr,u.a.light,xz.symm⟩
      have yz := Zone.young G p u.b zr (by rw [← eq];exact Via.separate G p u)
      rw [(sees_zero G).mpr yz]
      omega
    rw [(sees_zero G).mpr xz]
    omega
  by_cases l : inside G H z = 6
  · have zl : Lit G H z := ⟨zh,l⟩
    by_cases rz : G.Adj r z
    · rw [(sees_zero G).mpr (Zone.sep G p u.a ⟨u.a.root,zl,rz⟩),
        (sees_zero G).mpr (Zone.openFree G p u.a u.n.light u.l zl zx rz)]
      omega
    rw [(sees_zero G).mpr rz]
    by_contra! b
    exact u.ne (Zone.fork G p u.n.light zl u.a.light u.b.light
      ((sees_one G).mp (by omega)) u.l.1.symm ((sees_one G).mp (by omega)).symm
      u.u.1.symm ((sees_one G).mp (by omega)).symm)
  by_contra! b
  exact u.l.2 z zh (by omega) ((sees_one G).mp (by omega)) ((sees_one G).mp (by omega))

end Ring
namespace Ring
variable {A H : Finset V} {r s x y w : V}
lemma Via.noEdge (p : Zone G A H) (u : Via G H r s x y w) : ¬ G.Adj x y := by
  intro xy
  have cyc := Zone.trio G p u.a.light u.b.light u.n.light xy u.l.1 u.u.1
  have e : twice G {x,y,w} = ({x,y,w} : Finset V).card*2 := ten_uniform cyc.deg
  have hit : 0 < inside G {x,y,w} r :=
    (inside_pos G).mpr ⟨x,mem_insert_self _ _,u.a.edge⟩
  obtain ⟨z,hz,d⟩ := Zone.parent G p u.light u.a.root (by omega)
  obtain ⟨zh,zo⟩ := mem_sdiff.mp hz
  have rt : r ∉ ({x,y,w} : Finset V) := fun h => by
    have := (u.light _ h).2
    have := (mem_filter.mp u.a.root).2
    omega
  rw [insert30 G rt] at d
  have b := Via.bound G p u zh (fun h => zo (by simp [h]))
  unfold sees at b
  omega

lemma Via.witness (p : Zone G A H) (u : Via G H r s x y w) :
    ∃ z, Eligible G H x y z := by
  have ne := Via.separate G p u
  have xu : x ∉ ({y,w} : Finset V) := by simp [u.ne,u.l.1.ne]
  have yu : y ∉ ({w} : Finset V) := by simp [u.u.1.ne]
  have hr : 0 < inside G {x,y,w} r := (inside_pos G).mpr ⟨x,by simp,u.a.edge⟩
  have hs : 0 < inside G {x,y,w} s := (inside_pos G).mpr ⟨y,by simp,u.b.edge⟩
  obtain ⟨z,hz,d⟩ := Zone.parents G p u.light u.a.root u.b.root ne (by
    have := (inside_pos G).mpr (show ∃ t ∈ ({w} : Finset V), G.Adj y t from ⟨w,by simp,u.u.1⟩)
    have := (inside_pos G).mpr (show ∃ t ∈ ({y,w} : Finset V), G.Adj x t from ⟨w,by simp,u.l.1⟩)
    rw [twice_insert G xu,twice_insert G yu,card_insert_of_notMem xu,card_insert_of_notMem yu,
      card_singleton]
    omega)
  obtain ⟨zh,zo⟩ := mem_sdiff.mp hz
  have a := Via.bound G p u zh (fun h => zo (by simp [h]))
  have b := Via.bound G p u.swap zh (fun h => zo (by simp [h]))
  rw [show ({y,x,w} : Finset V) = {x,y,w} from insert_comm _ _ _] at b
  change inside G H z ≤ sees G r z + sees G s z + inside G {x,y,w} z + 3 at d
  have := sees_le G r z
  have := sees_le G s z
  have rz := (sees_one G).mp (show sees G r z = 1 by omega)
  have sz := (sees_one G).mp (show sees G s z = 1 by omega)
  have lo := Level.strong_deg G p.p.b p.s (by decide) z zh
  have high : 7 ≤ inside G H z := by
    by_contra! small
    have dl : inside G H z = 6 := by
      by_contra low
      exact level_indep G p.p.b p.s (by decide) u.a.root (mem_filter.mpr ⟨zh,by omega⟩) rz
    exact ne (leaf_unique G p.p.b p.s u.a.root u.b.root zh dl rz sz)
  rw [triple_degree G u.ne u.l.1.ne u.u.1.ne] at d
  have := sees_le G x z
  have := sees_le G y z
  have := sees_le G w z
  have deny : ¬ G.Adj w z := by
    intro wz
    rw [(sees_zero G).mpr (show ¬G.Adj x z from fun t => u.l.2 z zh high t wz),
      (sees_zero G).mpr (show ¬G.Adj y z from fun t => u.u.2 z zh high t wz)] at d
    omega
  rw [(sees_zero G).mpr deny] at d
  exact ⟨z,u.ne,zh,by omega,(sees_one G).mp (by omega),(sees_one G).mp (by omega),r,s,
    u.a,u.b,ne,rz,sz⟩

end Ring
namespace Ring
variable {A H : Finset V} {r s x y w l z : V}
lemma Via.four (p : Zone G A H) (u : Via G H r s x y w)
    (v : Via G H r s x y l) : l = w := by
  by_contra lw
  have ll := v.n.light
  have xl := v.l.1
  have yl := v.u.1
  let T : Finset V := {l,x,y,w}
  have lt : l ∈ T := by simp [T]
  have xt : x ∈ T := by simp [T]
  have yt : y ∈ T := by simp [T]
  have wt : w ∈ T := by simp [T]
  have lo : l ∉ ({x,y,w} : Finset V) := by simp [xl.ne.symm,yl.ne.symm,lw]
  have ct : T.card = 4 := by
    unfold T
    rw [card_insert_of_notMem lo]
    simp [u.ne,u.l.1.ne,u.u.1.ne]
  have li : ∀ z ∈ T, Lit G H z := by
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact ll
    exact u.light _ h
  have min : ∀ z ∈ T, 2 ≤ inside G T z := by
    intro z hz
    simp only [T,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact two_hits xt yt u.ne xl.symm yl.symm
    · exact two_hits lt wt lw xl u.l.1
    · exact two_hits lt wt lw yl u.u.1
    exact two_hits xt yt u.ne u.l.1.symm u.u.1.symm
  have hr : 0 < inside G T r := (inside_pos G).mpr ⟨x,xt,u.a.edge⟩
  have rt : r ∉ T := by
    intro h
    have := (li _ h).2
    have := (mem_filter.mp u.a.root).2
    omega
  obtain ⟨z,hz,bad⟩ := Zone.parent G p li u.a.root (by
    have b := sum_le_sum min
    rw [sum_const,smul_eq_mul] at b
    unfold twice
    omega)
  obtain ⟨zh,zo⟩ := mem_sdiff.mp hz
  rw [insert30 G rt] at bad
  unfold T at bad
  rw [insert30 G lo,triple_degree G u.ne u.l.1.ne u.u.1.ne] at bad
  change inside G H z ≤ sees G r z + (sees G l z + (sees G x z + (sees G y z + sees G w z))) + 3 at bad
  have := sees_le G x z
  have := sees_le G y z
  have := sees_le G w z
  have := sees_le G l z
  have := sees_le G r z
  have low := Level.strong_deg G p.p.b p.s (by decide) z zh
  by_cases d : inside G H z = 5
  · have zr : z ∈ roots G H := mem_filter.mpr ⟨zh,d⟩
    have no : ¬G.Adj w z := fun e => u.n.no z zr e.symm
    have no' : ¬G.Adj l z := fun e => v.n.no z zr e.symm
    rw [(sees_zero G).mpr no,(sees_zero G).mpr no',
      (sees_zero G).mpr (level_indep G p.p.b p.s (by decide) u.a.root zr)] at bad
    have a : Child G H z x := ⟨zr,u.a.light,((sees_one G).mp (by omega)).symm⟩
    have b : Child G H z y := ⟨zr,u.b.light,((sees_one G).mp (by omega)).symm⟩
    exact Via.separate G p u ((Zone.uniq G p u.a a).trans (Zone.uniq G p b u.b))
  by_cases e : inside G H z = 6
  · have zl : Lit G H z := ⟨zh,e⟩
    by_cases rz : G.Adj r z
    · have ne : z ≠ x := fun h => zo (mem_insert_of_mem (h.symm ▸ xt))
      rw [(sees_zero G).mpr (Zone.openFree G p u.a u.n.light u.l zl ne rz),
        (sees_zero G).mpr (Zone.openFree G p u.a v.n.light v.l zl ne rz),
        (sees_zero G).mpr (Zone.sep G p u.a ⟨u.a.root,zl,rz⟩)] at bad
      omega
    rw [(sees_zero G).mpr rz] at bad
    by_cases xz : G.Adj x z
    · by_cases yz : G.Adj y z
      · by_cases lz : G.Adj l z
        · exact u.ne (Zone.fork G p ll zl u.a.light u.b.light lz xl.symm xz.symm yl.symm yz.symm)
        rw [(sees_zero G).mpr lz] at bad
        exact u.ne (Zone.fork G p u.n.light zl u.a.light u.b.light ((sees_one G).mp (by omega))
          u.l.1.symm xz.symm u.u.1.symm yz.symm)
      rw [(sees_zero G).mpr yz] at bad
      exact lw (Zone.fork G p u.a.light zl ll u.n.light xz xl ((sees_one G).mp (by omega)).symm
        u.l.1 ((sees_one G).mp (by omega)).symm)
    rw [(sees_zero G).mpr xz] at bad
    exact lw (Zone.fork G p u.b.light zl ll u.n.light ((sees_one G).mp (by omega))
      yl ((sees_one G).mp (by omega)).symm u.u.1 ((sees_one G).mp (by omega)).symm)
  by_cases xz : G.Adj x z
  · rw [(sees_zero G).mpr (u.l.2 z zh (by omega) xz),
      (sees_zero G).mpr (v.l.2 z zh (by omega) xz)] at bad
    omega
  rw [(sees_zero G).mpr xz] at bad
  exact u.u.2 z zh (by omega) ((sees_one G).mp (by omega)) ((sees_one G).mp (by omega))

end Ring
namespace Ring
structure Census (A H W X Y : Finset V) : Prop extends Zone G A H where
  children : ∀ x ∈ X, ∃ r, Child G H r x
  neutral : ∀ y ∈ Y, Neutral G H y
  heavy : ∀ z, z ∈ W ↔ z ∈ H ∧ 7 ≤ inside G H z
  degrees : ∀ z, inside G H z =
    inside G (roots G H) z + inside G X z + inside G Y z + inside G W z
  weight : X.card + 30*W.card + across G W (roots G H) = 5 * across G W H

variable {A H W X Y : Finset V}
lemma Zone.onlyParent (p : Zone G A H) {r x : V} (a : Child G H r x) :
    inside G (roots G H) x = 1 := by
  have pos := (inside_pos G).mpr (show ∃ r ∈ roots G H, G.Adj x r from ⟨r,a.root,a.edge.symm⟩)
  have one : (links G (roots G H) x).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨yr,xy⟩ := mem_filter.mp hy
    obtain ⟨zr,xz⟩ := mem_filter.mp hz
    exact Zone.uniq G p ⟨yr,a.light,xy.symm⟩ ⟨zr,a.light,xz.symm⟩
  rw [link_card] at one
  omega

lemma Neutral.zero {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : Finset V} {y : V} (u : Neutral G H y) : inside G (roots G H) y = 0 := by
  by_contra! d
  obtain ⟨r,rr,yr⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero d)
  exact u.no r rr yr.symm

lemma Zone.census (p : Zone G A H) : ∃ W X Y, Census G A H W X Y := by
  obtain ⟨L,B,E,d⟩ := grades G p.p.eight p.p.b p.s (by decide)
  let R := roots G H
  let W := (H \ R) \ L
  let X := L.filter fun x => 0 < inside G R x
  let Y := L \ X
  have xl : X ⊆ L := filter_subset _ _
  have li : ∀ x ∈ L, Lit G H x := fun x h => ⟨(mem_sdiff.mp (d.ls h)).1,d.ld _ h⟩
  have ch : ∀ x ∈ X, ∃ r, Child G H r x := by
    intro x hx
    obtain ⟨t,ht⟩ := mem_filter.mp hx
    obtain ⟨r,rr,xr⟩ := (inside_pos G).mp ht
    exact ⟨r,rr,li _ t,xr.symm⟩
  have ne : ∀ y ∈ Y, Neutral G H y := by
    intro y hy
    obtain ⟨l,k⟩ := mem_sdiff.mp hy
    exact ⟨li _ l,fun r rr ry => k (mem_filter.mpr ⟨l,(inside_pos G).mpr ⟨r,rr,ry.symm⟩⟩)⟩
  refine ⟨W,X,Y,p,ch,ne,?_,?_,?_⟩
  · intro z
    constructor
    · intro zw
      have zh := (mem_sdiff.mp (mem_sdiff.mp zw).1).1
      refine ⟨zh,?_⟩
      by_cases zb : z ∈ B
      · exact (d.hd z zb).ge
      have ze : z ∈ E := by rw [d.eq];exact mem_sdiff.mpr ⟨zw,zb⟩
      have := d.ed z ze
      omega
    rintro ⟨zh,dz⟩
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨zh,fun zr => by have := d.rd _ zr;omega⟩,
      fun zl => by have := d.ld _ zl;omega⟩
  · intro z
    have a := inside_split G d.rs z
    have b := inside_split G d.ls z
    have c := inside_split G xl z
    unfold W R Y X at *
    omega
  obtain ⟨_,bal,ct⟩ := grade_count G d
  have mass : twice G H = 6*H.card := by
    have := p.s.edges
    have := p.s.size
    have := p.p.ae
    omega
  have lr : across G L R = X.card := by
    have l : across G X R = X.card * 1 := ten_uniform fun x hx => by
      obtain ⟨r,a⟩ := ch x hx
      exact Zone.onlyParent G p a
    have v : across G Y R = Y.card * 0 := ten_uniform fun y hy => (ne _ hy).zero
    have k := sum_sdiff (f:=fun x => inside G R x) xl
    unfold across Y at *
    omega
  have ds : Disjoint B E := by
    rw [d.eq]
    exact disjoint_left.mpr fun _ hb he => (mem_sdiff.mp he).2 hb
  have wb : W = B ∪ E := by rw [d.eq,union_sdiff_of_subset d.hs]
  have b : across G B H = B.card*7 := ten_uniform d.hd
  have e : across G E H = E.card*8 := ten_uniform d.ed
  rw [wb,card_union_of_disjoint ds,across_sum G ds,across_sum G ds]
  unfold R at lr
  omega

end Ring
namespace Ring
variable {A H W X Y P : Finset V}
lemma Census.childDegree (p : Census G A H W X Y) {x : V} (hx : x ∈ X) :
    inside G X x + inside G Y x + inside G W x = 5 := by
  obtain ⟨r,c⟩ := p.children _ hx
  have h := p.degrees x
  have := Zone.onlyParent G p.toZone c
  have := c.light.2
  omega

lemma Census.first (p : Census G A H W X Y) :
    twice G X + across G X Y + across G W X = 5*X.card := by
  have h := ten_uniform (fun x t => Census.childDegree G p t)
  rw [sum_add_distrib,sum_add_distrib] at h
  rw [across_sym G W X,mul_comm 5]
  exact h

lemma Census.second (p : Census G A H W X Y) (sub : P ⊆ Y) :
    across G X P + across G P Y + across G W P = 6*P.card := by
  have h : ∀ x ∈ P, inside G X x + inside G Y x + inside G W x = 6 := by
    intro x hx
    have a := p.neutral x (sub hx)
    have := a.light.2
    have := a.zero
    have := p.degrees x
    omega
  have k := ten_uniform h
  rw [sum_add_distrib,sum_add_distrib] at k
  rw [across_sym G W P,across_sym G X P,mul_comm 6]
  exact k

lemma Census.balance (p : Census G A H W X Y) :
    ∃ P, (5*X.card + 4*Y.card ≤
          across G W X + 9*across G W Y + twice G X + (joins G H P X).card) ∧
      (10*X.card + 6*Y.card ≤
          2*across G W X + 16*across G W Y + 2*twice G X + (joins G H P X).card) := by
  let P := Y.filter fun z => inside G W z = 0
  let D := Y \ P
  have sub : P ⊆ Y := filter_subset _ _
  have pu : ∀ z ∈ P, Pure G H z := by
    intro z hz
    obtain ⟨zy,e⟩ := mem_filter.mp hz
    have u := p.neutral z zy
    refine ⟨u.light,?_⟩
    intro w wh zw
    have lo := Level.strong_deg G p.p.b p.s (by decide) w wh
    have notR : inside G H w ≠ 5 := fun t => u.no w (mem_filter.mpr ⟨wh,t⟩) zw.symm
    by_contra! bad
    have wm := (p.heavy w).mpr ⟨wh,by omega⟩
    have := (inside_pos G).mpr (show ∃ x ∈ W, G.Adj z x from ⟨_,wm,zw⟩)
    omega
  have lo : D.card ≤ across G W D := by
    have h : ∀ z ∈ D, 1 ≤ inside G W z := by
      intro z hz
      obtain ⟨zy,zp⟩ := mem_sdiff.mp hz
      exact Nat.pos_of_ne_zero (fun d => zp (mem_filter.mpr ⟨zy,d⟩))
    have s := sum_le_sum h
    rw [sum_const,smul_eq_mul,mul_one] at s
    rw [across_sym]
    exact s
  have zero : across G W P = 0 := by
    rw [across_sym]
    exact sum_eq_zero fun z hz => (mem_filter.mp hz).2
  have big := Census.first G p
  have mid := Census.second G p sub
  have sm := Census.second G p (show D ⊆ Y from sdiff_subset)
  rw [across_diff G sub P] at mid
  rw [across_diff G sub D,across_sym G D P] at sm
  have u := across_diff G sub X
  have v := across_diff G sub W
  have c : P.card + D.card = Y.card := by
    unfold D
    rw [card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  obtain ⟨f,g⟩ := Zone.sum G p.toZone pu p.children
  change across G P P + _ ≤ _ at f
  change 2 * across G P P + _ ≤ _ at g
  refine ⟨P,?_⟩
  unfold D at *
  omega

end Ring
namespace Ring
section
variable {α : Type}
def point (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

lemma point_one {p : Prop} [Decidable p] (h : p) : point p = 1 := if_pos h
lemma point_nil {p : Prop} [Decidable p] (h : ¬p) : point p = 0 := if_neg h
lemma point_le {p q : Prop} [Decidable p] [Decidable q] (h : p → q) : point p ≤ point q := by
  unfold point
  split_ifs <;> first | omega | contradiction | exact False.elim (by tauto)
lemma point_sum (T : Finset α) (p : α → Prop) [DecidablePred p] :
    ∑ x ∈ T, point (p x) = (T.filter p).card := by
  unfold point
  rw [sum_boole,Nat.cast_id]

variable [LinearOrder α]
def Chosen (W : Finset α) (p : α → Prop) (z : α) : Prop :=
  p z ∧ ∀ y ∈ W, p y → z ≤ y

lemma choose_count (W : Finset α) (p : α → Prop) :
    ∑ z ∈ W, point (Chosen W p z) = point (∃ z ∈ W, p z) := by
  rw [point_sum]
  by_cases h : ∃ z ∈ W, p z
  · have ne : (W.filter p).Nonempty := by
      obtain ⟨z,t,m⟩ := h
      exact ⟨z,mem_filter.mpr ⟨t,m⟩⟩
    let a := (W.filter p).min' ne
    obtain ⟨aw,ap⟩ := mem_filter.mp (min'_mem (W.filter p) ne)
    have first : Chosen W p a := ⟨ap,fun y yw yp => min'_le _ y (mem_filter.mpr ⟨yw,yp⟩)⟩
    rw [point_one h,card_eq_one]
    refine ⟨a,?_⟩
    ext z
    rw [mem_singleton,mem_filter]
    exact ⟨fun t => le_antisymm (t.2.2 a aw ap) (first.2 z t.1 t.2.1),fun eq => eq.symm ▸ ⟨aw,first⟩⟩
  rw [point_nil h,card_eq_zero]
  exact eq_empty_iff_forall_notMem.mpr fun z t =>
    h ⟨z,(mem_filter.mp t).1,(mem_filter.mp t).2.1⟩

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
def AEdge (H W : Finset V) (z x y : V) : Prop :=
  G.Adj x y ∧ Chosen W (Eligible G H x y) z

def NEdge (W : Finset V) (z x y : V) : Prop :=
  G.Adj x y ∧ Chosen W (fun t => G.Adj x t ∧ G.Adj y t) z

def Along (H Y : Finset V) (x y : V) : Prop :=
  x ≠ y ∧ ∃ w ∈ Y, Free G H x w ∧ Free G H y w

def QEdge (H Y : Finset V) (z x y : V) : Prop :=
  Eligible G H x y z ∧ Along G H Y x y

def rateA (H W X : Finset V) (z x : V) [DecidablePred (AEdge G H W z x)] :=
  ∑ y ∈ X, point (AEdge G H W z x y)
def rateN (W Y : Finset V) (z x : V) [DecidablePred (NEdge G W z x)] :=
  ∑ y ∈ Y, point (NEdge G W z x y)
def rateQ (H X Y : Finset V) (z x : V) [DecidablePred (QEdge G H Y z x)] :=
  ∑ y ∈ X, point (QEdge G H Y z x y)
def rateC (H X : Finset V) (z x : V) [DecidablePred (fun y => Eligible G H x y z)] :=
  ∑ y ∈ X, point (Eligible G H x y z)

end
end Ring
namespace Ring
variable {A H W X Y : Finset V} {x y : V}
lemma Census.edge (p : Census G A H W X Y) (hx : x ∈ X) (hy : y ∈ X)
    (xy : G.Adj x y) : ∃ z ∈ W, Eligible G H x y z := by
  obtain ⟨r,a⟩ := p.children x hx
  obtain ⟨s,b⟩ := p.children y hy
  have n := p.p.n
  have c := p.p.ac
  obtain ⟨rs,z,zh,dz,rz,sz,xz,yz⟩ := leaf_edge G p.p.eight p.p.bad (by omega) p.p.b p.s
    a.root b.root a.light.1 a.light.2 a.edge b.light.1 b.light.2 b.edge xy
  exact ⟨z,(p.heavy z).mpr ⟨zh,dz.ge⟩,xy.ne,zh,dz,xz,yz,r,s,a,b,rs,rz,sz⟩

lemma Census.via {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {A H W X Y : Finset V} {x y : V} (p : Census G A H W X Y) (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y)
    {w : V} (hw : w ∈ Y) (xw : Free G H x w) (yw : Free G H y w) :
    ∃ r s, Via G H r s x y w := by
  obtain ⟨r,a⟩ := p.children x hx
  obtain ⟨s,b⟩ := p.children y hy
  exact ⟨r,s,a,b,p.neutral w hw,ne,xw,yw⟩

lemma Census.a (p : Census G A H W X Y) (hx : x ∈ X) :
    ∑ z ∈ W, rateA G H W X z x = inside G X x := by
  unfold rateA inside
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  by_cases a : G.Adj x y
  · have eq : ∀ z, AEdge G H W z x y ↔ Chosen W (Eligible G H x y) z :=
      fun _ => and_iff_right a
    simp only [point,eq,if_pos a]
    have d := choose_count W (Eligible G H x y)
    rw [point_one (Census.edge G p hx hy a)] at d
    exact d
  simp [point,AEdge,a]

lemma point_eq {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    point p = point q := le_antisymm (point_le h.mp) (point_le h.mpr)

lemma Census.n (p : Census G A H W X Y) (x : V) :
    (∑ z ∈ W, rateN G W Y z x) + (∑ y ∈ Y, point (Free G H x y)) = inside G Y x := by
  unfold rateN inside
  rw [sum_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases a : G.Adj x y
  · have eq : ∀ z, NEdge G W z x y ↔ Chosen W (fun t => G.Adj x t ∧ G.Adj y t) z :=
      fun _ => and_iff_right a
    have d : ∑ z ∈ W, point (NEdge G W z x y) = point (∃ z ∈ W, G.Adj x z ∧ G.Adj y z) := by
      have e := choose_count W (fun z => G.Adj x z ∧ G.Adj y z)
      exact (sum_congr rfl (fun z _ => point_eq (eq z))).trans (e.trans (by unfold point;split_ifs <;> simp_all))
    rw [d,if_pos a]
    by_cases hit : ∃ z ∈ W, G.Adj x z ∧ G.Adj y z
    · rw [point_one hit,point_nil]
      obtain ⟨z,zw,xz,yz⟩ := hit
      obtain ⟨zh,dz⟩ := (p.heavy z).mp zw
      exact fun t => t.2 z zh dz xz yz
    rw [point_nil hit,point_one (show Free G H x y from
      ⟨a,fun z zh dz xz yz => hit ⟨z,(p.heavy z).mpr ⟨zh,dz⟩,xz,yz⟩⟩)]
  simp [point,NEdge,Free,a]

lemma Census.load (p : Census G A H W X Y) (hx : x ∈ X) :
    (∑ z ∈ W, (sees G x z + rateA G H W X z x + rateN G W Y z x)) +
      (∑ y ∈ Y, point (Free G H x y)) = 5 := by
  rw [sum_add_distrib,sum_add_distrib,Census.a G p hx,
    show (∑ z ∈ W, sees G x z) = inside G W x from rfl]
  have := Census.childDegree G p hx
  have := Census.n G p x
  omega

end Ring
namespace Ring
variable {A H W X Y P : Finset V} {x y : V}
lemma Census.cover (p : Census G A H W X Y) (P : Finset V) :
    twice G X + (joins G H P X).card ≤ ∑ z ∈ W, ∑ x ∈ X, rateC G H X z x := by
  have j : (joins G H P X).card = ∑ x ∈ X, ∑ y ∈ X, point (Joined G H P (x,y)) := by
    unfold joins
    rw [← point_sum,sum_product]
  rw [j]
  unfold twice inside rateC
  rw [← sum_add_distrib,sum_comm (s:=W)]
  apply sum_le_sum
  intro x hx
  rw [← sum_add_distrib,sum_comm (s:=W)]
  apply sum_le_sum
  intro y hy
  have lo : ∀ z ∈ W, Eligible G H x y z → 1 ≤ ∑ g ∈ W, point (Eligible G H x y g) := by
    intro z zw ez
    have t := single_le_sum (f:=fun g => point (Eligible G H x y g)) (fun _ _ => Nat.zero_le _) zw
    rw [point_one ez] at t
    exact t
  by_cases a : Joined G H P (x,y)
  · obtain ⟨ne,z,ez⟩ := Zone.chargeJoin G p.toZone p.children
      (show (x,y) ∈ joins G H P X from mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,a⟩)
    rw [if_neg ne,point_one a,zero_add]
    exact lo z ((p.heavy z).mpr ⟨ez.2.1,ez.2.2.1.ge⟩) ez
  rw [point_nil a,add_zero]
  split
  · rename_i adj
    obtain ⟨z,zw,ez⟩ := Census.edge G p hx hy adj
    exact lo z zw ez
  exact Nat.zero_le _

def OnPair (H : Finset V) (x y w : V) := x ≠ y ∧ Free G H x w ∧ Free G H y w

lemma Census.uni (p : Census G A H W X Y) (hx : x ∈ X) (hy : y ∈ X) :
    (∑ w ∈ Y, point (OnPair G H x y w)) ≤ ∑ z ∈ W, point (QEdge G H Y z x y) := by
  rw [point_sum]
  by_cases h : ∃ w ∈ Y, OnPair G H x y w
  · obtain ⟨w,wy,ne,fx,fy⟩ := h
    obtain ⟨r,s,u⟩ := Census.via G p hx hy ne wy fx fy
    have sub : Y.filter (OnPair G H x y) ⊆ {w} := by
      intro l hl
      obtain ⟨ly,_,lx,ly'⟩ := mem_filter.mp hl
      exact mem_singleton.mpr (Via.four G p.toZone u ⟨u.a,u.b,p.neutral _ ly,ne,lx,ly'⟩)
    obtain ⟨z,e⟩ := Via.witness G p.toZone u
    have zw := (p.heavy z).mpr ⟨e.2.1,e.2.2.1.ge⟩
    have hz : QEdge G H Y z x y := ⟨e,ne,w,wy,fx,fy⟩
    have lim := single_le_sum (f:=fun g => point (QEdge G H Y g x y)) (fun _ _ => Nat.zero_le _) zw
    rw [point_one hz] at lim
    exact (card_le_card sub).trans ((card_singleton w).le.trans lim)
  have emp : Y.filter (OnPair G H x y) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun z t => h ⟨z,(mem_filter.mp t).1,(mem_filter.mp t).2⟩
  rw [emp,card_empty]
  exact Nat.zero_le _

end Ring
namespace Ring
variable {A H W X Y : Finset V}
lemma pair_surplus {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H X : Finset V) (w : V) :
    2*(∑ x ∈ X, point (Free G H x w)) ≤ 2 + ∑ x ∈ X, ∑ y ∈ X, point (OnPair G H x y w) := by
  let T := X.filter fun x => Free G H x w
  have j : (∑ x ∈ X, ∑ y ∈ X, point (OnPair G H x y w)) =
      ((X ×ˢ X).filter fun t => OnPair G H t.1 t.2 w).card := by
    rw [← point_sum,sum_product]
  rw [j,point_sum]
  have sub : T ×ˢ T ⊆ ((X ×ˢ X).filter fun t => OnPair G H t.1 t.2 w) ∪ T.diag := by
    rintro ⟨x,y⟩ h
    obtain ⟨xt,yt⟩ := mem_product.mp h
    by_cases eq : x = y
    · exact mem_union.mpr (.inr (by simp [eq,yt]))
    obtain ⟨a,b⟩ := mem_filter.mp xt
    obtain ⟨c,d⟩ := mem_filter.mp yt
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_product.mpr ⟨a,c⟩,eq,b,d⟩))
  have t := (card_le_card sub).trans (card_union_le _ _)
  rw [card_product,diag_card] at t
  have e : 3*T.card ≤ T.card*T.card + 2 := by
    rcases show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ 3 ≤ T.card by omega with v|v|v|v
    · rw [v];decide
    · rw [v]
    · rw [v]
    have := Nat.mul_le_mul_right T.card v
    omega
  unfold T at *
  omega

lemma Census.freeSum (p : Census G A H W X Y) :
    2*(∑ x ∈ X, ∑ y ∈ Y, point (Free G H x y)) ≤ 2*Y.card +
      ∑ z ∈ W, ∑ x ∈ X, rateQ G H X Y z x := by
  have a := sum_le_sum (s:=Y) (fun w _ => pair_surplus G H X w)
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_comm Y.card] at a
  rw [sum_comm]
  apply a.trans
  apply Nat.add_le_add_left
  unfold rateQ
  rw [sum_comm,sum_comm (s:=W)]
  apply sum_le_sum
  intro x hx
  rw [sum_comm,sum_comm (s:=W)]
  exact sum_le_sum (fun y hy => Census.uni G p hx hy)

end Ring
namespace Ring
variable {A H W X Y : Finset V}
lemma Census.global (p : Census G A H W X Y) :
    220*X.card ≤ 44*across G W X + 84*across G W Y +
      37*(∑ z ∈ W, ∑ x ∈ X, rateA G H W X z x) +
      7*(∑ z ∈ W, ∑ x ∈ X, rateC G H X z x) +
      34*(∑ z ∈ W, ∑ x ∈ X, rateN G W Y z x) +
      17*(∑ z ∈ W, ∑ x ∈ X, rateQ G H X Y z x) := by
  obtain ⟨P,u,v⟩ := Census.balance G p
  have d := Census.cover G p P
  have a : (∑ z ∈ W, ∑ x ∈ X, rateA G H W X z x) = twice G X := by
    rw [sum_comm]
    exact sum_congr rfl (fun _ t => Census.a G p t)
  have n : (∑ z ∈ W, ∑ x ∈ X, rateN G W Y z x) +
      (∑ x ∈ X, ∑ y ∈ Y, point (Free G H x y)) = across G X Y := by
    rw [sum_comm,← sum_add_distrib]
    exact sum_congr rfl (fun x _ => Census.n G p x)
  have q := Census.freeSum G p
  have f := Census.first G p
  omega

end Ring
namespace Ring
def price (m q : ℕ) : ℕ :=
  if m = 0 then 0 else if m = 1 then (if q = 0 then 0 else 5)
  else if m = 2 then (if q = 0 then 10 else 25)
  else if m = 3 then (if q = 0 then 40 else 45)
  else 50

lemma price_le (m q : ℕ) : price m q ≤ 50 := by
  unfold price;split_ifs <;> omega

lemma price_add (a b k l : ℕ) (bound : a+b ≤ 5)
    (mark : k+l ≠ 0 → a+b ≤ 4) :
    price a k + price b l ≤ price (a+b) (k+l) := by
  have ordinary : ∀ i j : Fin 6, i.val + j.val ≤ 5 →
      price i 0 + price j 0 ≤ price (i.val+j.val) 0 := by decide +kernel
  have special : ∀ i j : Fin 6, i.val + j.val ≤ 4 →
      price i 1 + price j 1 ≤ price (i.val+j.val) 1 := by decide +kernel
  by_cases empty : k+l = 0
  · have h : k = 0 := by omega
    have t : l = 0 := by omega
    subst k l
    exact ordinary ⟨a,by omega⟩ ⟨b,by omega⟩ bound
  have upper : ∀ m q, price m q ≤ price m 1 := by
    intro m q
    simp only [price,if_neg (by decide : (1 : ℕ) ≠ 0)]
    split_ifs <;> omega
  have eq : price (a+b) (k+l) = price (a+b) 1 := by simp only [price,if_neg empty,if_neg (by decide : (1 : ℕ) ≠ 0)]
  rw [eq]
  exact (Nat.add_le_add (upper a k) (upper b l)).trans
    (special ⟨a,by omega⟩ ⟨b,by omega⟩ (mark empty))

lemma budget {V : Type} [DecidableEq V] (S : Finset V) (m q : V → ℕ)
    (bound : ∑ z ∈ S, m z ≤ 5)
    (mark : ∀ z ∈ S, q z ≠ 0 → ∑ z ∈ S, m z ≤ 4) :
    ∑ z ∈ S, price (m z) (q z) ≤ price (∑ z ∈ S, m z) (∑ z ∈ S, q z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert z S zo ih =>
    rw [sum_insert zo] at bound
    rw [sum_insert zo,sum_insert zo,sum_insert zo]
    have small := ih (by omega) (by
      intro t ht ne
      have a := mark t (mem_insert_of_mem ht) ne
      rw [sum_insert zo] at a
      omega)
    apply (Nat.add_le_add_left small _).trans
    apply price_add _ _ _ _ bound
    intro h
    by_contra! bad
    have miss : ∀ t ∈ insert z S, q t = 0 := by
      intro t ht
      by_contra! ne
      have a := mark _ ht ne
      rw [sum_insert zo] at a
      omega
    have e := sum_eq_zero miss
    rw [sum_insert zo] at e
    exact h e

section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
def load (H W X Y : Finset V) (z x : V) [DecidablePred (AEdge G H W z x)]
    [DecidablePred (NEdge G W z x)] :=
  sees G x z + rateA G H W X z x + rateN G W Y z x

def cost (H W X Y : Finset V) (z x : V) [DecidablePred (AEdge G H W z x)]
    [DecidablePred (NEdge G W z x)] [DecidablePred (QEdge G H Y z x)] :=
  price (load G H W X Y z x) (rateQ G H X Y z x)

end
end Ring
namespace Ring
def unit (a n q : ℕ) : ℕ := 37*a + 34*n + 17*q - price (1+a+n) q

section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
def due (H W X Y : Finset V) (z x : V) [DecidablePred (AEdge G H W z x)]
    [DecidablePred (NEdge G W z x)] [DecidablePred (QEdge G H Y z x)]
    [DecidablePred (fun y => Eligible G H x y z)] :=
  7 * rateC G H X z x + unit (rateA G H W X z x) (rateN G W Y z x) (rateQ G H X Y z x)

def bill (H W X Y : Finset V) (z : V) [∀ x, DecidablePred (AEdge G H W z x)]
    [∀ x, DecidablePred (NEdge G W z x)] [∀ x, DecidablePred (QEdge G H Y z x)]
    [∀ x, DecidablePred (fun y => Eligible G H x y z)] :=
  170*inside G (roots G H) z + 44*inside G X z + 84*inside G Y z +
    ∑ x ∈ X, due G H W X Y z x

def slack (H W X Y : Finset V) (x : V) [∀ z, DecidablePred (AEdge G H W z x)]
    [∀ z, DecidablePred (NEdge G W z x)] [∀ z, DecidablePred (QEdge G H Y z x)] :=
  50 - ∑ z ∈ W, cost G H W X Y z x

end
variable {A H W X Y : Finset V} {x z : V}
lemma Census.cap (p : Census G A H W X Y) (hx : x ∈ X) :
    (∑ z ∈ W, Ring.load G H W X Y z x) ≤ 5 ∧
      ∀ z, rateQ G H X Y z x ≠ 0 → (∑ z ∈ W, Ring.load G H W X Y z x) ≤ 4 := by
  have l := Census.load G p hx
  unfold Ring.load
  refine ⟨by omega,?_⟩
  intro z ne
  have nn : 0 < ∑ y ∈ Y, point (Free G H x y) := by
    rw [point_sum]
    unfold rateQ at ne
    rw [point_sum] at ne
    obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
    obtain ⟨_,_,_,w,wy,fx,_⟩ := mem_filter.mp hu
    exact card_pos.mpr ⟨w,mem_filter.mpr ⟨wy,fx⟩⟩
  omega

lemma Census.slackEq (p : Census G A H W X Y) (hx : x ∈ X) :
    slack G H W X Y x + (∑ z ∈ W, cost G H W X Y z x) = 50 := by
  obtain ⟨h,m⟩ := Census.cap G p hx
  have b := budget W (fun z => Ring.load G H W X Y z x) (fun z => rateQ G H X Y z x)
    h (fun z _ => m z)
  have c := b.trans (price_le _ _)
  unfold slack cost
  omega

lemma dormant {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x z : V} {H W X Y : Finset V} (ne : ¬ G.Adj x z) :
    rateA G H W X z x = 0 ∧ rateN G W Y z x = 0 ∧ rateQ G H X Y z x = 0 ∧
    rateC G H X z x = 0 := by
  refine ⟨sum_eq_zero ?_,sum_eq_zero ?_,sum_eq_zero ?_,sum_eq_zero ?_⟩
  · exact fun _ _ => point_nil fun h => ne h.2.1.2.2.2.1
  · exact fun _ _ => point_nil fun h => ne h.2.1.1
  · exact fun _ _ => point_nil fun h => ne h.1.2.2.2.1
  exact fun _ _ => point_nil fun h => ne h.2.2.2.1

lemma dueTotal {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H W X Y : Finset V) (z x : V) :
    37*rateA G H W X z x + 7*rateC G H X z x + 34*rateN G W Y z x + 17*rateQ G H X Y z x ≤
    due G H W X Y z x + cost G H W X Y z x := by
  unfold due cost load unit
  by_cases t : G.Adj x z
  · rw [(sees_one G).mpr t]
    omega
  obtain ⟨a,b,c,d⟩ := dormant G (H:=H) (W:=W) (X:=X) (Y:=Y) t
  rw [a,b,c,d]
  omega

end Ring
namespace Ring
variable {A H W X Y : Finset V} {z x y : V}
lemma Census.fund (p : Census G A H W X Y) (zh : z ∈ H) (dz : inside G H z = 7)
    (big : 3 ≤ inside G (roots G H) z) :
    inside G X z + inside G Y z + inside G (roots G H) z ≤ 6 := by
  obtain ⟨T,sub,tc⟩ := exists_subset_card_eq (show 3 ≤ (links G (roots G H) z).card by
    rw [link_card];exact big)
  obtain ⟨r,rt,s,st,sr⟩ := two_in (S:=T) (by omega)
  obtain ⟨t,tt,tr,ts,_⟩ := three_other tc rt st sr.symm
  obtain ⟨rr,zr⟩ := mem_filter.mp (sub rt)
  obtain ⟨rs,zs⟩ := mem_filter.mp (sub st)
  obtain ⟨rd,zt⟩ := mem_filter.mp (sub tt)
  have n := p.p.n
  have m := p.p.ac
  obtain ⟨g,gh,dg,_,_,_,zg⟩ := common_heavy G p.p.eight p.p.bad (by omega)
    p.p.b p.s rr rs rd sr.symm tr.symm ts.symm zh dz zr.symm zs.symm zt.symm
  have := (inside_pos G).mpr (show ∃ v ∈ W, G.Adj z v from ⟨g,(p.heavy g).mpr ⟨gh,dg.ge⟩,zg⟩)
  have := p.degrees z
  omega

lemma Census.line (p : Census G A H W X Y) (zw : z ∈ W)
    (hx : x ∈ X) (zx : G.Adj z x) :
    rateA G H W X z x + rateN G W Y z x ≤ 4 ∧
    (0 < rateQ G H X Y z x → rateA G H W X z x + rateN G W Y z x ≤ 3) := by
  obtain ⟨a,b⟩ := Census.cap G p hx
  have l := single_le_sum (f:=fun i => Ring.load G H W X Y i x) (fun _ _ => Nat.zero_le _) zw
  have d : Ring.load G H W X Y z x = 1 + rateA G H W X z x + rateN G W Y z x := by
    unfold Ring.load
    rw [(sees_one G).mpr zx.symm]
  exact ⟨by omega,fun t => by have := b z (Nat.ne_of_gt t);omega⟩

lemma Census.limitN {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W Y : Finset V) (z x : V) : rateN G W Y z x ≤ inside G Y z := by
  rw [rateN,point_sum,← link_card]
  exact card_le_card fun y hy =>
    mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.2.1.2.symm⟩

lemma Census.limitC (p : Census G A H W X Y) (z x : V) :
    rateA G H W X z x + rateQ G H X Y z x ≤ rateC G H X z x := by
  unfold rateA rateQ rateC
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  by_cases a : AEdge G H W z x y
  · have deny : ¬QEdge G H Y z x y := by
      rintro ⟨⟨_,_,_,_,_,r,s,b,c,_⟩,ne,w,wy,f,g⟩
      exact Via.noEdge G p.toZone (show Via G H r s x y w from ⟨b,c,p.neutral _ wy,ne,f,g⟩) a.1
    rw [point_nil deny,point_one a,point_one a.2.1]
  rw [point_nil a,zero_add]
  exact point_le fun h => h.1

lemma Census.limitS {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H X : Finset V) (z x : V) (hx : x ∈ X) (zx : G.Adj z x) :
    rateC G H X z x + 1 ≤ inside G X z := by
  have sub : insert x (X.filter fun y => Eligible G H x y z) ⊆ links G X z := by
    apply insert_subset (mem_filter.mpr ⟨hx,zx⟩)
    intro y hy
    obtain ⟨yx,e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨yx,e.2.2.2.2.1.symm⟩
  have no : x ∉ X.filter fun y => Eligible G H x y z := fun t => (mem_filter.mp t).2.1 rfl
  have b := card_le_card sub
  rw [card_insert_of_notMem no,link_card] at b
  rw [rateC,point_sum]
  exact b

lemma Census.zeroS {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H X : Finset V) (z x : V)
    (bad : inside G H z ≠ 7 ∨ inside G (roots G H) z ≤ 1) :
    rateC G H X z x = 0 := by
  apply sum_eq_zero
  intro y _
  apply point_nil
  rintro ⟨_,_,d,_,_,r,s,a,b,ne,rz,sz⟩
  have := two_hits a.root b.root ne rz.symm sz.symm
  omega

lemma Census.billEq {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H W X Y : Finset V) (z : V) :
    bill G H W X Y z =
      170*inside G (roots G H) z + 44*inside G X z + 84*inside G Y z +
        ∑ x ∈ links G X z, due G H W X Y z x := by
  unfold bill
  congr 1
  symm
  apply sum_subset (filter_subset _ _)
  intro x hx xo
  have no : ¬G.Adj x z := fun h => xo (mem_filter.mpr ⟨hx,h.symm⟩)
  obtain ⟨a,b,c,d⟩ := dormant G (H:=H) (W:=W) (X:=X) (Y:=Y) no
  rw [due,a,b,c,d];rfl

end Ring
namespace Ring
def box (s v : ℕ) : ℕ :=
  if s = 0 then (if v = 0 then 0 else if v = 1 then 24 else if v = 2 then 28
    else if v = 3 then 52 else 86)
  else if s = 1 then (if v = 0 then 34 else if v = 1 then 38 else if v = 2 then 62 else 96)
  else if s = 2 then (if v = 0 then 48 else if v = 1 then 72 else 106)
  else if s = 3 then (if v = 0 then 82 else 116)
  else 126

lemma unit_check (s v a n q : ℕ) (as : a+q ≤ s) (nv : n ≤ v) (sv : s+v ≤ 4) :
    7*s + unit a n q ≤ box s v := by
  have tab : ∀ i j k l m : Fin 5, i.val+j.val ≤ 4 → k.val+m.val ≤ i.val → l.val ≤ j.val →
      7*i.val + unit k.val l.val m.val ≤ box i.val j.val := by decide +kernel
  exact tab ⟨s,by omega⟩ ⟨v,by omega⟩ ⟨a,by omega⟩ ⟨n,by omega⟩ ⟨q,by omega⟩ sv as nv

variable {A H W X Y : Finset V} {x z : V}
lemma Census.box (p : Census G A H W X Y) {s v : ℕ}
    (c : rateC G H X z x ≤ s) (n : rateN G W Y z x ≤ v)
    (small : s+v ≤ 4) : due G H W X Y z x ≤ Ring.box s v := by
  have k := Census.limitC G p z x
  have b := unit_check s v _ _ _ (k.trans c) n small
  unfold due
  omega

lemma Census.simple (p : Census G A H W X Y) (zw : z ∈ W)
    (no : inside G H z ≠ 7 ∨ inside G (roots G H) z ≤ 1) :
    bill G H W X Y z ≤ 170*inside G (roots G H) z + 44*inside G X z +
      84*inside G Y z + inside G X z * Ring.box 0 (min 4 (inside G Y z)) := by
  rw [Census.billEq G]
  apply Nat.add_le_add_left
  rw [← link_card G X]
  apply ten_sum
  intro x hx
  obtain ⟨xx,zx⟩ := mem_filter.mp hx
  have a := Census.line G p zw xx zx
  have b := Census.limitN G W Y z x
  exact Census.box G p (Census.zeroS G H X z x no).le (by omega) (by omega)

lemma Census.heavyBound (p : Census G A H W X Y) (zw : z ∈ W)
    (no : inside G H z ≠ 7 ∨ inside G (roots G H) z ≤ 1) :
    (inside G H z = 7 → bill G H W X Y z ≤ 766) ∧
    (inside G H z = 8 → bill G H W X Y z ≤ 1360) := by
  have d := p.degrees z
  have bound := Census.simple G p zw no
  have tab : ∀ r u v : Fin 9,
      (r.val + u.val + v.val ≤ 7 → r.val ≤ 1 →
        170*r.val + 44*u.val + 84*v.val + u.val * Ring.box 0 (min 4 v.val) ≤ 766) ∧
      (r.val + u.val + v.val ≤ 8 →
        170*r.val + 44*u.val + 84*v.val + u.val * Ring.box 0 (min 4 v.val) ≤ 1360) := by decide +kernel
  have := inside_add G p.p.eight z H
  have t := tab ⟨inside G (roots G H) z,by omega⟩ ⟨inside G X z,by omega⟩ ⟨inside G Y z,by omega⟩
  dsimp only at t
  exact ⟨fun _ => bound.trans (t.1 (by omega) (by omega)),fun _ => bound.trans (t.2 (by omega))⟩

lemma Census.star (p : Census G A H W X Y) (zh : z ∈ H) (dz : inside G H z = 7)
    (big : 3 ≤ inside G (roots G H) z) :
    bill G H W X Y z ≤ 170*inside G (roots G H) z + 44*inside G X z +
      84*inside G Y z + inside G X z * Ring.box (inside G X z - 1) (inside G Y z) := by
  rw [Census.billEq G]
  apply Nat.add_le_add_left
  have size := Census.fund G p zh dz big
  have e := link_card G X z
  conv => rhs; lhs; rw [← e]
  apply ten_sum
  intro x hx
  obtain ⟨xx,zx⟩ := mem_filter.mp hx
  have t := Census.limitS G H X z x xx zx
  exact Census.box G p (by omega) (Census.limitN G W Y z x) (by omega)

end Ring
namespace Ring
structure Divide (H X : Finset V) (z : V) (L R : Finset V) : Prop where
  union : L ∪ R = links G X z
  dis : Disjoint L R
  out : ∀ x ∈ L, ∀ y ∈ X, Eligible G H x y z → y ∈ R
  back : ∀ y ∈ R, ∀ x ∈ X, Eligible G H y x z → x ∈ L

variable {A H W X Y L R : Finset V} {z x y : V}
lemma Divide.swap {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H X L R : Finset V} {z : V} (u : Divide G H X z L R) : Divide G H X z R L :=
  ⟨by rw [union_comm,u.union],u.dis.symm,u.back,u.out⟩

lemma Divide.mem {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H X L R : Finset V} {z x : V} (u : Divide G H X z L R) (hx : x ∈ L) :
    x ∈ X ∧ G.Adj z x := mem_filter.mp (show x ∈ links G X z by rw [← u.union];exact mem_union.mpr (.inl hx))

lemma Eligible.swap {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : Finset V} {x y z : V} (a : Eligible G H x y z) : Eligible G H y x z := by
  obtain ⟨n,h,d,xz,yz,r,s,p,q,t,rz,sz⟩ := a
  exact ⟨n.symm,h,d,yz,xz,s,r,q,p,t.symm,sz,rz⟩

lemma AEdge.swap {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H W : Finset V} {x y z : V} (a : AEdge G H W z x y) : AEdge G H W z y x :=
  ⟨a.1.symm,a.2.1.swap,fun t h e => a.2.2 t h e.swap⟩

lemma Zone.divide (p : Zone G A H) (X : Finset V) (two : inside G (roots G H) z = 2) :
    ∃ L R, Divide G H X z L R ∧ L.card ≤ R.card := by
  have cc : (links G (roots G H) z).card = 2 := by rw [link_card,two]
  obtain ⟨r,hr,_⟩ := two_in (S:=links G (roots G H) z) cc.ge
  let L := (links G X z).filter fun w => G.Adj r w
  let R := links G X z \ L
  have test : ∀ a b, Eligible G H a b z → (G.Adj r a ↔ ¬ G.Adj r b) := by
    rintro a b ⟨_,_,_,_,_,v,w,i,j,ne,vz,wz⟩
    have h := (mem_filter.mp hr).1
    have e := card_two_unique cc.le (show v ∈ links G (roots G H) z from mem_filter.mpr ⟨i.root,vz.symm⟩)
      (mem_filter.mpr ⟨j.root,wz.symm⟩) ne.symm hr
    constructor
    · intro ra rb
      exact ne ((Zone.uniq G p i ⟨h,i.light,ra⟩).trans (Zone.uniq G p ⟨h,j.light,rb⟩ j))
    intro miss
    by_cases t : r = v
    · exact t.symm ▸ i.edge
    exact False.elim (miss (e t ▸ j.edge))
  have d : Divide G H X z L R := by
    refine ⟨union_sdiff_of_subset (filter_subset _ _),
      disjoint_left.mpr (fun _ t v => (mem_sdiff.mp v).2 t),?_,?_⟩
    · intro x hx y hy e
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hy,e.2.2.2.2.1.symm⟩,
        fun k => (test x y e).mp (mem_filter.mp hx).2 (mem_filter.mp k).2⟩
    intro y hy x hx e
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,e.2.2.2.2.1.symm⟩,
      (test x y e.swap).mpr (fun t => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,t⟩))⟩
  rcases le_total L.card R.card with k|k
  · exact ⟨L,R,d,k⟩
  exact ⟨R,L,d.swap,k⟩

end Ring
namespace Ring
variable {A H W X Y L R D : Finset V} {z x y : V}
lemma Zone.small (p : Zone G A H) (co : Core G D) (sz : D.card ≤ 9) : False := by
  have ac := p.p.ac
  have n := p.p.n
  have b := core_cap G p.p.eight p.p.bad D ⟨_,Subset.rfl,co⟩ (by rw [card_compl];omega)
  have t := sum_le_sum co.2
  rw [sum_const,smul_eq_mul] at t
  unfold twice at b
  omega

lemma Zone.biclique (p : Zone G A H) (d : Disjoint D R) (dc : D.card = 4)
    (rc : R.card = 3) (touch : ∀ x ∈ D, 0 < inside G D x)
    (all : ∀ x ∈ D, ∀ y ∈ R, G.Adj x y) : False := by
  have c : (D ∪ R).card = 7 := by rw [card_union_of_disjoint d,dc,rc]
  apply Zone.small G p (D:=D ∪ R) _ (by omega)
  refine ⟨card_pos.mp (by omega),?_⟩
  intro x hx
  rw [add30 G d]
  rcases mem_union.mp hx with u|u
  · have a : R ⊆ links G R x := fun y hy => mem_filter.mpr ⟨hy,all _ u _ hy⟩
    have h := card_le_card a
    rw [link_card] at h
    have := touch x u
    omega
  have a : D ⊆ links G D x := fun y hy => mem_filter.mpr ⟨hy,(all _ hy _ u).symm⟩
  have h := card_le_card a
  rw [link_card] at h
  omega

lemma Census.imperfect (p : Census G A H W X Y) (d : Divide G H X z L R)
    (lc : L.card = 2) (rc : R.card = 3) (two : inside G (roots G H) z = 2) :
    ∃ i ∈ L, ∃ j ∈ R, ¬AEdge G H W z i j := by
  by_contra! all
  obtain ⟨i,il⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨j,jr⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨_,_,dz,_,_,r,s,a,b,rs,rz,sz⟩ := (all i il j jr).2.1
  have parent : ∀ t ∈ R, G.Adj s t := by
    intro t tr
    obtain ⟨_,_,_,_,_,r',s',a',b',ne,_,s'z⟩ := (all i il t tr).2.1
    have eq := Zone.uniq G p.toZone a a'
    subst r'
    have k := card_two_unique (show (links G (roots G H) z).card ≤ 2 by rw [link_card,two])
      (mem_filter.mpr ⟨a.root,rz.symm⟩) (mem_filter.mpr ⟨b.root,sz.symm⟩) rs.symm
      (mem_filter.mpr ⟨b'.root,s'z.symm⟩) ne.symm
    exact k.symm ▸ b'.edge
  have sl : s ∉ L := by
    intro h
    obtain ⟨_,a'⟩ := p.children _ (d.mem h).1
    have := a'.light.2
    have := (mem_filter.mp b.root).2
    omega
  have zl : z ∉ L := fun h => (d.mem h).2.ne rfl
  let D := insert z (insert s L)
  have zn : z ∉ insert s L := by simp [zl,sz.ne.symm]
  have dc : D.card = 4 := by unfold D;rw [card_insert_of_notMem zn,card_insert_of_notMem sl,lc]
  have edges : ∀ u ∈ D, ∀ v ∈ R, G.Adj u v := by
    intro u hu v hv
    simp only [D,mem_insert] at hu
    rcases hu with rfl|rfl|u
    · exact (d.swap.mem hv).2
    · exact parent _ hv
    exact (all _ u _ hv).1
  have dis : Disjoint D R := disjoint_left.mpr fun _ x y => (edges _ x _ y).ne rfl
  refine Zone.biclique G p.toZone dis dc rc ?_ edges
  intro u hu
  apply (inside_pos G).mpr
  simp only [D,mem_insert] at hu
  rcases hu with rfl|rfl|u
  · exact ⟨s,by simp [D],sz.symm⟩
  · exact ⟨z,by simp [D],sz⟩
  exact ⟨z,by simp [D],(d.mem u).2.symm⟩

end Ring
namespace Ring
variable {A H W X Y L R : Finset V} {z x y : V}
lemma Divide.max {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H W X L R : Finset V} {z x : V} (d : Divide G H X z L R) (xl : x ∈ L)
    (full : R.card ≤ rateA G H W X z x) : ∀ y ∈ R, AEdge G H W z x y := by
  have sub : X.filter (AEdge G H W z x) ⊆ R := by
    intro y hy
    obtain ⟨yx,e⟩ := mem_filter.mp hy
    exact d.out x xl y yx e.2.1
  rw [rateA,point_sum] at full
  intro y yr
  rw [← eq_of_subset_of_card_le sub full] at yr
  exact (mem_filter.mp yr).2

lemma Divide.ceiling {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H X L R : Finset V} {z x : V} (d : Divide G H X z L R) (xl : x ∈ L) :
    rateC G H X z x ≤ R.card := by
  rw [rateC,point_sum]
  exact card_le_card (fun y hy => d.out _ xl _ (mem_filter.mp hy).1 (mem_filter.mp hy).2)

lemma Census.side (p : Census G A H W X Y) (d : Divide G H X z L R) (xl : x ∈ L)
    {v : ℕ} (n : rateN G W Y z x ≤ v) (lim : R.card + v ≤ 4) :
    due G H W X Y z x ≤ Ring.box R.card v :=
  Census.box G p (d.ceiling xl) n lim

lemma Census.block (p : Census G A H W X Y) (d : Divide G H X z L R)
    {v : ℕ} (n : inside G Y z ≤ v) (lim : R.card + v ≤ 4) :
    ∑ x ∈ L, due G H W X Y z x ≤ L.card * Ring.box R.card v :=
  ten_sum (fun _ xl => Census.side G p d xl ((Census.limitN G W Y _ _).trans n) lim)

lemma Census.more (p : Census G A H W X Y) (d : Divide G H X z L R)
    (xl : x ∈ L) (yr : y ∈ R) (miss : ¬ AEdge G H W z x y)
    {v : ℕ} (n : inside G Y z ≤ v) (lim : R.card+v ≤ 4) :
    due G H W X Y z x + (if R.card = 3 ∧ v = 0 then 15 else
      if R.card = 2 ∧ v = 0 then 5 else if R.card = 1 ∧ v = 3 then 20
      else if R.card = 1 ∧ v = 2 then 15 else 0) ≤ Ring.box R.card v := by
  have tab : ∀ i j k l m : Fin 5, i.val+j.val ≤ 4 → k.val < i.val →
      k.val+m.val ≤ i.val → l.val ≤ j.val →
      7*i.val + unit k.val l.val m.val + (if i.val = 3 ∧ j.val = 0 then 15 else
        if i.val = 2 ∧ j.val = 0 then 5 else if i.val = 1 ∧ j.val = 3 then 20
        else if i.val = 1 ∧ j.val = 2 then 15 else 0) ≤ Ring.box i.val j.val := by decide +kernel
  have a : rateA G H W X z x < R.card := lt_of_not_ge fun f => miss (d.max xl f _ yr)
  have b := (Census.limitC G p z x).trans (d.ceiling xl)
  have c := (Census.limitN G W Y z x).trans n
  have t := tab ⟨R.card,by omega⟩ ⟨v,by omega⟩ ⟨rateA G H W X z x,by omega⟩
    ⟨rateN G W Y z x,by omega⟩ ⟨rateQ G H X Y z x,by omega⟩ lim a b c
  dsimp only at t
  have := d.ceiling xl
  unfold due
  omega

lemma save_one {V : Type} [DecidableEq V] {T : Finset V} {f : V → ℕ} {m n : ℕ}
    (bd : ∀ x ∈ T, f x ≤ m) {x : V} (hx : x ∈ T) (good : f x + n ≤ m) :
    (∑ z ∈ T, f z) + n ≤ T.card * m := by
  have t := ten_sum (P:=T.erase x) (f:=f) (n:=m) (fun _ h => bd _ (mem_erase.mp h).2)
  rw [← add_sum_erase T _ hx]
  have eq : T.card = (T.erase x).card + 1 := by
    rw [card_erase_of_mem hx];have := card_pos.mpr (show T.Nonempty from ⟨_,hx⟩);omega
  rw [eq,Nat.succ_mul]
  omega

end Ring
namespace Ring
variable {A H W X Y L R : Finset V} {z x y : V}
lemma Census.clash (p : Census G A H W X Y) (xx : x ∈ X) (yx : y ∈ X)
    (xy : G.Adj x y) (z : V) :
    rateN G W Y z x + rateN G W Y z y ≤ inside G Y z + 1 := by
  let T := Y.filter (NEdge G W z x)
  let S := Y.filter (NEdge G W z y)
  have sub : T ∪ S ⊆ links G Y z := by
    intro t ht
    rcases mem_union.mp ht with t1|t1
    · exact mem_filter.mpr ⟨(mem_filter.mp t1).1,(mem_filter.mp t1).2.2.1.2.symm⟩
    exact mem_filter.mpr ⟨(mem_filter.mp t1).1,(mem_filter.mp t1).2.2.1.2.symm⟩
  obtain ⟨r,a⟩ := p.children x xx
  obtain ⟨s,b⟩ := p.children y yx
  have cap : (T ∩ S).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨it,is'⟩ := mem_inter.mp hi
    obtain ⟨jt,js⟩ := mem_inter.mp hj
    exact Zone.fork G p.toZone a.light b.light (p.neutral i (mem_filter.mp it).1).light
      (p.neutral j (mem_filter.mp jt).1).light xy (mem_filter.mp it).2.1 (mem_filter.mp is').2.1
      (mem_filter.mp jt).2.1 (mem_filter.mp js).2.1
  have lim := card_le_card sub
  rw [link_card] at lim
  rw [rateN,rateN,point_sum,point_sum,← card_union_add_card_inter]
  exact Nat.add_le_add lim cap

lemma Census.marked (p : Census G A H W X Y) (d : Divide G H X z L R)
    (xl : x ∈ L) (rc : R.card = 2) (small : inside G Y z ≤ 1)
    (high : 57 < due G H W X Y z x) :
    0 < rateN G W Y z x ∧ ∀ y ∈ R, G.Adj x y := by
  have a := d.ceiling xl
  have c := Census.limitC G p z x
  have n := Census.limitN G W Y z x
  have bound : ∀ i j k : Fin 3, i.val+k.val ≤ 2 → j.val ≤ 1 →
      57 < 14 + unit i.val j.val k.val → 0 < j.val ∧ i.val = 2 := by decide +kernel
  have b := bound ⟨rateA G H W X z x,by omega⟩ ⟨rateN G W Y z x,by omega⟩
    ⟨rateQ G H X Y z x,by omega⟩ (by dsimp;omega) (by dsimp;omega)
  dsimp only at b
  unfold due at high
  obtain ⟨t,e⟩ := b (by omega)
  exact ⟨t,fun y yr => (d.max xl (W:=W) (by omega) y yr).1⟩

lemma Census.markedWitness (p : Census G A H W X Y) (z : V)
    (small : inside G Y z ≤ 1) {x y t : V} (xx : x ∈ X) (yx : y ∈ X) (tx : t ∈ X)
    (xn : 0 < rateN G W Y z x) (yn : 0 < rateN G W Y z y) (tn : 0 < rateN G W Y z t)
    (xt : G.Adj x t) (yt : G.Adj y t) : x = y := by
  rw [rateN,point_sum] at xn yn tn
  obtain ⟨i,hi⟩ := card_pos.mp xn
  obtain ⟨j,hj⟩ := card_pos.mp yn
  obtain ⟨k,hk⟩ := card_pos.mp tn
  have one := card_le_one.mp (show (links G Y z).card ≤ 1 by rw [link_card];exact small)
  have a : i ∈ links G Y z := mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.2.1.2.symm⟩
  have eq := one i a j (mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.2.1.2.symm⟩)
  have et := one i a k (mem_filter.mpr ⟨(mem_filter.mp hk).1,(mem_filter.mp hk).2.2.1.2.symm⟩)
  subst j k
  obtain ⟨_,u⟩ := p.children x xx
  obtain ⟨_,v⟩ := p.children y yx
  obtain ⟨_,w⟩ := p.children t tx
  exact Zone.fork G p.toZone w.light (p.neutral i (mem_filter.mp hi).1).light u.light v.light
    (mem_filter.mp hk).2.1 xt.symm (mem_filter.mp hi).2.1.symm yt.symm (mem_filter.mp hj).2.1.symm

end Ring
namespace Ring
variable {A H W X Y L R : Finset V} {z : V}
lemma two_charge {V : Type} [DecidableEq V] {S : Finset V} (c : S.card = 2) (f : V → ℕ)
    (h : ∀ x ∈ S, f x ≤ 72) :
    (114 < ∑ x ∈ S, f x → ∃ x ∈ S, 57 < f x) ∧
    (120 < ∑ x ∈ S, f x → ∀ x ∈ S, 48 < f x) ∧
    (129 < ∑ x ∈ S, f x → ∀ x ∈ S, 57 < f x) ∧
    (∑ x ∈ S, f x) ≤ 144 := by
  obtain ⟨a,b,n,rfl⟩ := card_eq_two.mp c
  have l := h a (by simp)
  have r := h b (by simp)
  rw [sum_insert (by simp [n]),sum_singleton]
  constructor
  · intro u
    by_cases h : 57 < f a
    · exact ⟨a,by simp,h⟩
    exact ⟨b,by simp,by omega⟩
  simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
  omega

lemma Census.both (p : Census G A H W X Y) (d : Divide G H X z L R)
    (lc : L.card = 2) (rc : R.card = 2) (small : inside G Y z ≤ 1)
    (large : 114 < ∑ x ∈ L, due G H W X Y z x) :
    (∑ y ∈ R, due G H W X Y z y) ≤ 120 ∧
    (129 < ∑ x ∈ L, due G H W X Y z x → (∑ y ∈ R, due G H W X Y z y) ≤ 96) := by
  have bound : ∀ x ∈ L, due G H W X Y z x ≤ 72 := by
    intro x xl
    have := Census.side G p d xl ((Census.limitN G W Y z x).trans small) (by omega)
    rw [rc] at this
    exact this
  have back : ∀ x ∈ R, due G H W X Y z x ≤ 72 := by
    intro x xr
    have := Census.side G p d.swap xr ((Census.limitN G W Y z x).trans small) (by omega)
    rw [lc] at this
    exact this
  obtain ⟨x,xl,hi⟩ := (two_charge lc _ bound).1 large
  obtain ⟨xn,t⟩ := Census.marked G p d xl rc small hi
  have pos : ∀ y ∈ R, 48 < due G H W X Y z y → 0 < rateN G W Y z y := by
    intro y yr e
    by_contra! v
    have h := Census.side G p d.swap yr v (by omega)
    rw [lc,show Ring.box 2 0 = 48 by decide] at h
    omega
  constructor
  · by_contra! b
    have u := (two_charge rc _ back).2.1 b
    obtain ⟨i,ir,j,jr,ne⟩ := two_in rc.ge
    exact ne (Census.markedWitness G p z small (d.swap.mem jr).1 (d.swap.mem ir).1 (d.mem xl).1
      (pos _ jr (u _ jr)) (pos _ ir (u _ ir)) xn (t _ jr).symm (t _ ir).symm)
  intro k
  have h := (two_charge lc _ bound).2.2.1 k
  suffices ∀ y ∈ R, due G H W X Y z y ≤ 48 by
    have b := ten_sum this
    rw [rc] at b
    exact b
  intro y yr
  by_contra! b
  obtain ⟨i,il,j,jl,ne⟩ := two_in lc.ge
  obtain ⟨in',u⟩ := Census.marked G p d il rc small (h _ il)
  obtain ⟨jn,v⟩ := Census.marked G p d jl rc small (h _ jl)
  exact ne (Census.markedWitness G p z small (d.mem jl).1 (d.mem il).1 (d.swap.mem yr).1
    jn in' (pos _ yr b) (v _ yr) (u _ yr))

lemma Census.square (p : Census G A H W X Y) (d : Divide G H X z L R)
    (lc : L.card = 2) (rc : R.card = 2) (small : inside G Y z ≤ 1) :
    (∑ x ∈ L, due G H W X Y z x) + (∑ y ∈ R, due G H W X Y z y) ≤ 248 := by
  have left := Census.block G p d small (by omega)
  have right := Census.block G p d.swap small (by omega)
  have a := Census.both G p d lc rc small
  have b := Census.both G p d.swap rc lc small
  rw [lc,rc,show Ring.box 2 1 = 72 by decide] at left right
  omega

end Ring
namespace Ring
variable {A H W X Y L R : Finset V} {z : V}
lemma Census.pair (p : Census G A H W X Y) (d : Divide G H X z L R)
    (lc : L.card = 1) (rc : R.card = 1) (small : inside G Y z ≤ 3) :
    (∑ x ∈ L, due G H W X Y z x) + (∑ y ∈ R, due G H W X Y z y) ≤ 168 := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp lc
  obtain ⟨y,rfl⟩ := card_eq_one.mp rc
  have xl := mem_singleton_self x
  have yr := mem_singleton_self y
  rw [sum_singleton,sum_singleton]
  by_cases h : AEdge G H W z x y
  · have k := Census.clash G p (d.mem xl).1 (d.swap.mem yr).1 h.1 z
    have first := (Census.limitN G W Y z x).trans small
    have last := (Census.limitN G W Y z y).trans small
    have m := Census.side G p d xl first (by omega)
    have n := Census.side G p d.swap yr last (by omega)
    rw [rc,show Ring.box 1 3 = 96 by decide] at m
    rw [lc,show Ring.box 1 3 = 96 by decide] at n
    by_cases l : rateN G W Y z x ≤ 2
    · have b := Census.side G p d xl l (by omega)
      rw [rc,show Ring.box 1 2 = 62 by decide] at b
      omega
    have b := Census.side G p d.swap yr (show rateN G W Y z y ≤ 1 by omega) (by omega)
    rw [lc,show Ring.box 1 1 = 38 by decide] at b
    omega
  have u := Census.more G p d xl yr h small (by omega)
  have v := Census.more G p d.swap yr xl (fun e => h e.swap) small (by omega)
  simp only [rc,lc,show Ring.box 1 3 = 96 by decide] at u v
  change due G H W X Y z x + 20 ≤ 96 at u
  change due G H W X Y z y + 20 ≤ 96 at v
  omega

lemma Census.missing (p : Census G A H W X Y) (d : Divide G H X z L R)
    (rc : R.card = 2) (small : inside G Y z ≤ 2) {x y : V} (xl : x ∈ L) (yr : y ∈ R)
    (miss : ¬ AEdge G H W z x y) : due G H W X Y z x ≤ 86 := by
  have tab : ∀ i j k : Fin 3, i.val+k.val ≤ 2 → i.val < 2 →
      14 + unit i.val j.val k.val ≤ 86 := by decide +kernel
  have a : rateA G H W X z x < R.card := lt_of_not_ge fun f => miss (d.max xl f _ yr)
  have b := (Census.limitC G p z x).trans (d.ceiling xl)
  have c := (Census.limitN G W Y z x).trans small
  have t := tab ⟨rateA G H W X z x,by omega⟩ ⟨rateN G W Y z x,by omega⟩
    ⟨rateQ G H X Y z x,by omega⟩ (by dsimp;omega) (by dsimp;omega)
  dsimp only at t
  have := d.ceiling xl
  unfold due
  omega

lemma Census.triple (p : Census G A H W X Y) (d : Divide G H X z L R)
    (lc : L.card = 1) (rc : R.card = 2) (small : inside G Y z ≤ 2) :
    (∑ x ∈ L, due G H W X Y z x) + (∑ y ∈ R, due G H W X Y z y) ≤ 208 := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp lc
  have xl := mem_singleton_self x
  rw [sum_singleton]
  have bd : ∀ y ∈ R, due G H W X Y z y ≤ 62 := by
    intro y yr
    have b := Census.side G p d.swap yr ((Census.limitN G W Y _ _).trans small) (by omega)
    rw [lc] at b
    exact b
  by_cases ok : ∀ y ∈ R, AEdge G H W z x y
  · by_cases l : rateN G W Y z x ≤ 1
    · have h := Census.side G p d xl l (by omega)
      rw [rc,show Ring.box 2 1 = 72 by decide] at h
      have t := ten_sum bd
      rw [rc] at t
      omega
    have h := Census.side G p d xl ((Census.limitN G W Y _ _).trans small) (by omega)
    rw [rc,show Ring.box 2 2 = 106 by decide] at h
    have t : ∀ y ∈ R, due G H W X Y z y ≤ 38 := by
      intro y yr
      have := Census.clash G p (d.mem xl).1 (d.swap.mem yr).1 (ok y yr).1 z
      have v := Census.side G p d.swap yr (show rateN G W Y z y ≤ 1 by omega) (by omega)
      rw [lc] at v
      exact v
    have v := ten_sum t
    rw [rc] at v
    omega
  push Not at ok
  obtain ⟨y,yr,h⟩ := ok
  have k := Census.more G p d.swap yr xl (fun t => h t.swap) small (by omega)
  rw [lc] at k
  have v := save_one bd yr (show due G H W X Y z y + 15 ≤ 62 from k)
  rw [rc] at v
  have := Census.missing G p d rc small xl yr h
  omega

end Ring
namespace Ring
variable {A H W X Y L R : Finset V} {z : V}
lemma Census.five (p : Census G A H W X Y) (d : Divide G H X z L R)
    (lc : L.card = 2) (rc : R.card = 3) (small : inside G Y z ≤ 0)
    (two : inside G (roots G H) z = 2) :
    (∑ x ∈ L, due G H W X Y z x) + (∑ y ∈ R, due G H W X Y z y) ≤ 288 := by
  obtain ⟨i,il,j,jr,no⟩ := Census.imperfect G p d lc rc two
  have l := Census.more G p d il jr no small (by omega)
  have r := Census.more G p d.swap jr il (fun t => no t.swap) small (by omega)
  rw [rc] at l
  rw [lc] at r
  have left := save_one (T:=L) (f:=fun x => due G H W X Y z x) (m:=82)
    (fun x xl => by
      have t := Census.side G p d xl ((Census.limitN G W Y z x).trans small) (by omega)
      rw [rc] at t
      exact t)
    il (show due G H W X Y z i + 15 ≤ 82 from l)
  have right := save_one (T:=R) (f:=fun x => due G H W X Y z x) (m:=48)
    (fun x xr => by
      have t := Census.side G p d.swap xr ((Census.limitN G W Y z x).trans small) (by omega)
      rw [lc] at t
      exact t)
    jr (show due G H W X Y z j + 5 ≤ 48 from r)
  rw [lc] at left
  rw [rc] at right
  omega

lemma Census.couple (p : Census G A H W X Y) (_zh : z ∈ H)
    (dz : inside G H z = 7) (two : inside G (roots G H) z = 2) :
    bill G H W X Y z ≤ 848 := by
  obtain ⟨L,R,d,s⟩ := Zone.divide G p.toZone X two
  have c : L.card + R.card = inside G X z := by
    rw [← card_union_of_disjoint d.dis,d.union,link_card]
  have max := p.degrees z
  have u : L.card + R.card + inside G Y z ≤ 5 := by omega
  rw [Census.billEq G,← d.union,sum_union d.dis]
  by_cases l : L.card = 0
  · have e := card_eq_zero.mp l
    rw [e,sum_empty]
    by_cases v : R.card = 0
    · rw [card_eq_zero.mp v,sum_empty]
      omega
    have b := Census.block G p d.swap (le_refl (inside G Y z)) (by omega)
    rw [l] at b
    have tab : ∀ i j : Fin 6, i.val+j.val ≤ 5 →
        i.val*Ring.box 0 j.val ≤ 88+40*i.val := by decide +kernel
    have h := tab ⟨R.card,by omega⟩ ⟨inside G Y z,by omega⟩ (by dsimp;omega)
    dsimp only at h
    omega
  by_cases a : L.card = 1 ∧ R.card = 1
  · have := Census.pair G p d a.1 a.2 (by omega)
    omega
  by_cases b : L.card = 1 ∧ R.card = 2
  · have := Census.triple G p d b.1 b.2 (by omega)
    omega
  by_cases g : L.card = 2 ∧ R.card = 2
  · have := Census.square G p d g.1 g.2 (by omega)
    omega
  by_cases h : L.card = 2 ∧ R.card = 3
  · have := Census.five G p d h.1 h.2 (by omega) two
    omega
  have lc : L.card = 1 := by omega
  rcases show R.card = 3 ∨ R.card = 4 by omega with rc|rc
  · have f := Census.block G p d (show inside G Y z ≤ 1 by omega) (by omega)
    have t := Census.block G p d.swap (show inside G Y z ≤ 1 by omega) (by omega)
    rw [lc,rc,show Ring.box 3 1 = 116 by decide] at f
    rw [lc,rc,show Ring.box 1 1 = 38 by decide] at t
    omega
  have f := Census.block G p d (show inside G Y z ≤ 0 by omega) (by omega)
  have t := Census.block G p d.swap (show inside G Y z ≤ 0 by omega) (by omega)
  rw [lc,rc,show Ring.box 4 0 = 126 by decide] at f
  rw [lc,rc,show Ring.box 1 0 = 34 by decide] at t
  omega

end Ring
namespace Ring
variable {A H W X Y : Finset V} {z : V}
lemma Census.credit (p : Census G A H W X Y) (zw : z ∈ W)
    (dz : inside G H z = 7) (big : 3 ≤ inside G (roots G H) z) :
    (inside G (roots G H) z = 3 → bill G H W X Y z ≤ 786 ∧
      (inside G X z + inside G Y z ≤ 2 → bill G H W X Y z ≤ 678)) ∧
    (inside G (roots G H) z = 4 → bill G H W X Y z ≤ 848 ∧
      (inside G X z = 1 → inside G Y z = 0 → bill G H W X Y z ≤ 724)) ∧
    (inside G (roots G H) z = 5 → bill G H W X Y z ≤ 934 ∧
      (inside G X z = 0 → inside G Y z = 0 → bill G H W X Y z ≤ 850) ∧
      (inside G X z = 1 → bill G H W X Y z ≤ 894)) := by
  have zh := ((p.heavy z).mp zw).1
  have high := Census.star G p zh dz big
  have u := Census.fund G p zh dz big
  let B := fun r x y => 170*r + 44*x + 84*y + x * Ring.box (x-1) y
  have tab : ∀ i j : Fin 4,
      (i.val+j.val ≤ 3 → B 3 i j ≤ 786) ∧
      (i.val+j.val ≤ 2 → B 3 i j ≤ 678 ∧ B 4 i j ≤ 848) ∧
      (i.val+j.val ≤ 1 → B 5 i j ≤ 934) := by
    unfold B
    decide +kernel
  have e := tab ⟨inside G X z,by omega⟩ ⟨inside G Y z,by omega⟩
  dsimp only [B] at e
  refine ⟨?_,?_,?_⟩
  · intro r
    rw [r] at high
    exact ⟨high.trans (e.1 (by omega)),fun t => high.trans (e.2.1 t).1⟩
  · intro r
    rw [r] at high
    refine ⟨high.trans (e.2.1 (by omega)).2,fun x y => ?_⟩
    rw [x,y] at high
    exact high
  intro r
  rw [r] at high
  refine ⟨high.trans (e.2.2 (by omega)),fun x y => ?_,fun x => ?_⟩
  · rw [x,y] at high
    exact high
  rw [x,show inside G Y z = 0 by omega] at high
  exact high

lemma Census.noncenter (p : Census G A H W X Y) (zw : z ∈ W)
    (dz : inside G H z = 7) (small : inside G (roots G H) z ≤ 4) :
    bill G H W X Y z ≤ 848 := by
  by_cases a : inside G (roots G H) z ≤ 1
  · exact ((Census.heavyBound G p zw (Or.inr a)).1 dz).trans (by decide)
  by_cases b : inside G (roots G H) z = 2
  · exact Census.couple G p ((p.heavy _).mp zw).1 dz b
  have t := Census.credit G p zw dz (by omega)
  rcases show inside G (roots G H) z = 3 ∨ inside G (roots G H) z = 4 by omega with c|c
  · exact (t.1 c).1.trans (by decide)
  exact (t.2.1 c).1

end Ring
namespace Ring
structure Duo (H S : Finset V) (u v : V) : Prop where
  uh : u ∈ H
  vh : v ∈ H
  du : inside G H u = 7
  dv : inside G H v = 7
  uv : G.Adj u v
  sub : S ⊆ roots G H
  left : ∀ t ∈ S, G.Adj u t
  right : ∀ t ∈ S, G.Adj v t
  many : 5 ≤ S.card

variable {A H S : Finset V} {u v z : V}
lemma Zone.size19 {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {A H : Finset V} (p : Zone G A H) : 19 ≤ Fintype.card V := by
  have := p.p.n
  have := p.p.ac
  omega

lemma Zone.duo (p : Zone G A H) (uh : u ∈ H) (du : inside G H u = 7)
    (r : 5 ≤ inside G (roots G H) u) :
    ∃ v, Duo G H (links G (roots G H) u) u v := by
  have := Zone.size19 G p
  obtain ⟨v,vh,dv,uv,sub⟩ := heavy_mate19 G p.p.eight p.p.bad (by omega) p.p.b p.s uh du (by omega)
  exact ⟨v,uh,vh,du,dv,uv,filter_subset _ _,fun _ h => (mem_filter.mp h).2,
    fun _ h => (mem_filter.mp (sub h)).2,by rwa [link_card]⟩

section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {H S : Finset V} {u v z : V}
lemma Duo.flip {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {H S : Finset V} {u v : V} (q : Duo G H S u v) : Duo G H S v u :=
  ⟨q.vh,q.uh,q.dv,q.du,q.uv.symm,q.sub,q.right,q.left,q.many⟩

lemma Duo.out {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {H S : Finset V} {u v : V} (q : Duo G H S u v) : u ∉ S := fun h => (q.left u h).ne rfl

lemma Duo.out' (q : Duo G H S u v) : u ∉ insert v S := by
  simp [q.uv.ne,Duo.out G q]

lemma Duo.within (q : Duo G H S u v) : insert u (insert v S) ⊆ H :=
  insert_subset q.uh (insert_subset q.vh (fun _ h => (mem_filter.mp (q.sub h)).1))

lemma Duo.full {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {H S : Finset V} {u v : V} (q : Duo G H S u v) : inside G S u = S.card := by
  rw [← link_card]
  exact congrArg Finset.card (filter_true_of_mem q.left)

lemma Duo.spare (q : Duo G H S u v) :
    inside G (H \ insert u (insert v S)) u + (1+S.card) = 7 := by
  have d := inside_split G (Duo.within G q) u
  rw [insert30 G (Duo.out' G q),insert30 G (Duo.out G (Duo.flip G q)),
    if_pos q.uv.symm,if_neg (G.loopless.irrefl u),zero_add,Duo.full G q] at d
  exact d.symm.trans q.du

lemma Duo.cap (q : Duo G H S u v) : S.card ≤ 6 := by
  have := Duo.spare G q
  omega

lemma Duo.mass (q : Duo G H S u v) :
    across G (insert u (insert v S)) H = 14+5*S.card := by
  have e : ∑ t ∈ S, inside G H t = S.card*5 := ten_uniform fun t ht => (mem_filter.mp (q.sub ht)).2
  unfold across
  rw [sum_insert (Duo.out' G q),sum_insert (Duo.out G (Duo.flip G q)),q.du,q.dv,e]
  omega

lemma Duo.size (q : Duo G H S u v) : (insert u (insert v S)).card = S.card + 2 := by
  rw [card_insert_of_notMem (Duo.out' G q),card_insert_of_notMem (Duo.out G (Duo.flip G q))]

end
lemma Duo.edges (p : Zone G A H) (q : Duo G H S u v) :
    twice G (insert u (insert v S)) = 4*S.card+2 := by
  have d : twice G S = 0 := by
    apply sum_eq_zero
    intro x hx
    by_contra nz
    obtain ⟨y,hy,xy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero nz)
    exact level_indep G p.p.b p.s (by decide) (q.sub hx) (q.sub hy) xy
  rw [twice_insert G (Duo.out' G q),twice_insert G (Duo.out G (Duo.flip G q)),
    insert30 G (Duo.out G (Duo.flip G q)),if_pos q.uv.symm,d,Duo.full G q,
    Duo.full G (Duo.flip G q)]
  omega

lemma Duo.weak (p : Zone G A H) (q : Duo G H S u v) :
    Weak G (H \ insert u (insert v S)) := by
  have d := twice_diff G (Duo.within G q)
  rw [Duo.mass G q,Duo.edges G p q] at d
  have c := card_sdiff_of_subset (Duo.within G q)
  rw [Duo.size G q] at c
  have := p.s.size
  have := p.s.edges
  have := p.p.ae
  have := p.p.ac
  have := p.p.n
  have := q.many
  have := Duo.cap G q
  intro strong
  have := core_cap G p.p.eight p.p.bad _ strong (by rw [card_compl];omega)
  omega

end Ring
namespace Ring
variable {A H S : Finset V} {u v z w : V}
lemma Duo.peels (p : Zone G A H) (q : Duo G H S u v) :
    ∃ z ∈ H \ insert u (insert v S), ∃ w ∈ H \ insert u (insert v S), z ≠ w ∧
      inside G H z ≤ inside G S z + sees G u z + sees G v z + 3 ∧
      inside G H w ≤ inside G S w + sees G u w + sees G v w + sees G z w + 3 := by
  let B := H \ insert u (insert v S)
  have wc : Weak G B := Duo.weak G p q
  have bc : 2 ≤ B.card := by
    unfold B
    rw [card_sdiff_of_subset (Duo.within G q),Duo.size G q,p.s.size]
    have := p.p.ac
    have := Duo.cap G q
    omega
  obtain ⟨z,hz,dz⟩ := weak_point G wc (card_pos.mp (by omega))
  have wk : Weak G (B.erase z) := fun s => wc (strong_mono G s (erase_subset _ _))
  obtain ⟨w,hw,dw⟩ := weak_point G wk (card_pos.mp (by rw [card_erase_of_mem hz];omega))
  obtain ⟨wz,wb⟩ := mem_erase.mp hw
  have split : ∀ x, inside G H x = inside G B x + (sees G u x + (sees G v x + inside G S x)) := by
    intro x
    rw [inside_split G (Duo.within G q) x,insert30 G (Duo.out' G q),insert30 G (Duo.out G (Duo.flip G q))]
    rfl
  change inside G B z < 4 at dz
  have dw' : inside G B w = sees G z w + inside G (B.erase z) w := inside_erase G hz w
  refine ⟨z,hz,w,wb,wz.symm,?_,?_⟩ <;> rw [split] <;> omega

lemma Duo.bridge (p : Zone G A H) (q : Duo G H S u v)
    (zh : z ∈ H) (uz : u ≠ z) (vz : v ≠ z) (dz : inside G H z = 7) (r : 3 ≤ inside G S z) :
    G.Adj u z ∨ G.Adj v z := by
  have n : 16 ≤ Fintype.card V := by have := Zone.size19 G p;omega
  obtain ⟨T,sub,tc⟩ := exists_subset_card_eq (show 3 ≤ (links G S z).card by rwa [link_card])
  obtain ⟨a,b,c,ab,ac,bc,et⟩ := card_eq_three.mp tc
  have on : ∀ t ∈ T, t ∈ S ∧ G.Adj z t := fun _ h => mem_filter.mp (sub h)
  obtain ⟨as',za⟩ := on a (by simp [et])
  obtain ⟨bs,zb⟩ := on b (by simp [et])
  obtain ⟨cs,zc⟩ := on c (by simp [et])
  obtain ⟨j,_,_,aj,bj,cj,zj⟩ := common_heavy G p.p.eight p.p.bad n p.p.b p.s
    (q.sub as') (q.sub bs) (q.sub cs) ab ac bc zh dz za.symm zb.symm zc.symm
  by_contra! bad
  have uj : u ≠ j := fun e => bad.1 (e.symm ▸ zj.symm)
  have vj : v ≠ j := fun e => bad.2 (e.symm ▸ zj.symm)
  apply no_bridge G p.p.eight p.p.bad n q.uv zj uz uj vz vj tc
  intro t ht
  obtain ⟨ts,zt⟩ := on t ht
  refine ⟨q.left _ ts,q.right _ ts,zt,?_⟩
  simp only [et,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl <;> apply SimpleGraph.Adj.symm <;> assumption

lemma Zone.thin (p : Zone G A H) (sub : S ⊆ roots G H)
    (zh : z ∈ H) (dz : inside G H z ≤ 6) :
    inside G S z + 5 ≤ inside G H z := by
  have lo := Level.strong_deg G p.p.b p.s (by decide) z zh
  by_cases root : inside G H z = 5
  · by_contra! bad
    obtain ⟨t,ht,zt⟩ := (inside_pos G).mp (show 0 < inside G S z by omega)
    exact level_indep G p.p.b p.s (by decide) (mem_filter.mpr ⟨zh,root⟩) (sub ht) zt
  have cap : (links G S z).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xs,zx⟩ := mem_filter.mp hx
    obtain ⟨ys,zy⟩ := mem_filter.mp hy
    exact leaf_unique G p.p.b p.s (sub xs) (sub ys) zh (by omega) zx.symm zy.symm
  rw [link_card] at cap
  omega

end Ring
namespace Ring
variable {A H S T : Finset V} {u v z w : V}
lemma Duo.shared (p : Zone G A H) (q : Duo G H S u v)
    (uz : u ≠ z) (vz : v ≠ z) (uw : u ≠ w) (vw : v ≠ w) (zw : z ≠ w)
    (sub : T ⊆ S) (l : ∀ t ∈ T, G.Adj z t) (r : ∀ t ∈ T, G.Adj w t) :
    T.card + sees G z w ≤ 3 := by
  have n := Zone.size19 G p
  by_cases a : G.Adj z w
  · have := sees_le G z w
    by_contra! bad
    obtain ⟨D,d,e⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
    exact no_bridge G p.p.eight p.p.bad (by omega) q.uv a uz uw vz vw e
      fun t ht => ⟨q.left _ (sub (d ht)),q.right _ (sub (d ht)),l _ (d ht),r _ (d ht)⟩
  rw [(sees_zero G).mpr a]
  by_contra! bad
  apply no_four_four G p.p.eight p.p.bad n
    (show 4 ≤ ({u,v,z,w} : Finset V).card by simp [q.uv.ne,uz,vz,uw,vw,zw])
    (show 4 ≤ T.card by omega)
  intro x hx t ht
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact q.left _ (sub ht)
  · exact q.right _ (sub ht)
  · exact l _ ht
  · exact r _ ht

lemma Duo.five (p : Zone G A H) (q : Duo G H S u v) : S.card = 5 := by
  have := q.many
  have := Duo.cap G q
  by_contra ne
  have six : S.card = 6 := by omega
  have off : ∀ x ∈ H \ insert u (insert v S), sees G u x = 0 ∧ sees G v x = 0 := by
    intro x hx
    have a := Duo.spare G q
    have b := Duo.spare G (Duo.flip G q)
    rw [insert_comm v u] at b
    constructor
    · apply (sees_zero G).mpr
      intro h
      have := (inside_pos G).mpr (show ∃ t ∈ H \ insert u (insert v S), G.Adj u t from ⟨x,hx,h⟩)
      omega
    · apply (sees_zero G).mpr
      intro h
      have := (inside_pos G).mpr (show ∃ t ∈ H \ insert u (insert v S), G.Adj v t from ⟨x,hx,h⟩)
      omega
  have large : ∀ x ∈ H \ insert u (insert v S), inside G H x ≤ inside G S x + 4 →
      8 ≤ inside G H x := by
    intro x hx d
    obtain ⟨xh,xo⟩ := mem_sdiff.mp hx
    by_contra! low
    have high : 7 ≤ inside G H x := by
      by_contra! small
      have := Zone.thin G p q.sub xh (by omega)
      omega
    obtain ⟨a,b⟩ := off x hx
    rcases Duo.bridge G p q xh (by rintro rfl;exact xo (by simp)) (by rintro rfl;exact xo (by simp))
      (by omega) (by omega) with e|e
    · exact (sees_zero G).mp a e
    · exact (sees_zero G).mp b e
  obtain ⟨z,hz,w,hw,zw,dz,dw⟩ := Duo.peels G p q
  obtain ⟨a,b⟩ := off z hz
  obtain ⟨c,d⟩ := off w hw
  have := sees_le G z w
  have highz := large z hz (by omega)
  have highw := large w hw (by omega)
  let T := links G S z ∩ links G S w
  have zo := (mem_sdiff.mp hz).2
  have wo := (mem_sdiff.mp hw).2
  simp only [mem_insert,not_or] at zo wo
  have cap := Duo.shared G p q (Ne.symm zo.1) (Ne.symm zo.2.1) (Ne.symm wo.1) (Ne.symm wo.2.1) zw
    (show T ⊆ S from inter_subset_left.trans (filter_subset _ _))
    (fun _ h => (mem_filter.mp (mem_inter.mp h).1).2)
    (fun _ h => (mem_filter.mp (mem_inter.mp h).2).2)
  have eq := card_union_add_card_inter (links G S z) (links G S w)
  have ub := card_le_card (show links G S z ∪ links G S w ⊆ S from union_subset
    (filter_subset _ _) (filter_subset _ _))
  rw [link_card,link_card] at eq
  unfold T at cap
  omega

lemma Duo.exactly (p : Zone G A H) (q : Duo G H S u v) : links G (roots G H) u = S := by
  have sub : S ⊆ links G (roots G H) u := fun t ht => mem_filter.mpr ⟨q.sub ht,q.left t ht⟩
  have := card_le_card sub
  rw [link_card] at this
  obtain ⟨w,q'⟩ := Zone.duo G p q.uh q.du (q.many.trans this)
  exact (eq_of_subset_of_card_le sub ((Duo.five G p q').le.trans q.many)).symm

end Ring
namespace Ring
variable {A H S T : Finset V} {u v z w : V}
lemma Duo.third (p : Zone G A H) (q : Duo G H S u v)
    (zh : z ∈ H) (uz : u ≠ z) (vz : v ≠ z) (dz : inside G H z = 7)
    (all : ∀ t ∈ S, G.Adj z t) : False := by
  let D := insert u (insert v S)
  have sc := Duo.five G p q
  have zo : z ∉ D := by
    have zs : z ∉ S := fun h => (all z h).ne rfl
    simp [D,Ne.symm uz,Ne.symm vz,zs]
  have ds : inside G S z = 5 := by
    rw [← link_card,← sc]
    exact congrArg Finset.card (filter_true_of_mem all)
  have hit := Duo.bridge G p q zh uz vz dz (by omega)
  have dd : 6 ≤ inside G D z := by
    unfold D
    rw [insert30 G (Duo.out' G q),insert30 G (Duo.out G (Duo.flip G q)),ds]
    rcases hit with h|h <;> rw [if_pos h] <;> omega
  have sub : insert z D ⊆ H := insert_subset zh (Duo.within G q)
  have eq := twice_diff G sub
  have e : twice G D = 4*S.card+2 := Duo.edges G p q
  have m : across G D H = 14+5*S.card := Duo.mass G q
  rw [twice_insert G zo] at eq
  unfold across at eq m
  rw [sum_insert zo] at eq
  have dc : D.card = S.card+2 := Duo.size G q
  have hc := card_sdiff_of_subset sub
  rw [card_insert_of_notMem zo] at hc
  have := p.s.size
  have := p.s.edges
  have := p.p.ac
  have := p.p.ae
  have := p.p.cap (D:=H \ insert z D) (by omega) (by omega)
  omega

lemma Duo.unique (p : Zone G A H) (q : Duo G H S u v) (t : Duo G H T u w) : v = w := by
  have eq := (Duo.exactly G p q).symm.trans (Duo.exactly G p t)
  subst T
  by_contra ne
  exact Duo.third G p q t.vh t.uv.ne ne t.dv t.right

lemma Duo.separate (p : Zone G A H) (q : Duo G H S u v) (t : Duo G H T z w)
    (uz : u ≠ z) (vz : v ≠ z) : u ≠ w ∧ v ≠ w ∧ (S ∩ T).card ≤ 2 := by
  have uw : u ≠ w := by
    rintro rfl
    exact vz (Duo.unique G p q (Duo.flip G t))
  have vw : v ≠ w := by
    rintro rfl
    exact uz (Duo.unique G p (Duo.flip G q) (Duo.flip G t))
  have d := Duo.shared G p q uz vz uw vw t.uv.ne (show S ∩ T ⊆ S from inter_subset_left)
    (fun x hx => t.left x (mem_inter.mp hx).2) (fun x hx => t.right x (mem_inter.mp hx).2)
  rw [(sees_one G).mpr t.uv] at d
  exact ⟨uw,vw,by omega⟩

lemma Duo.low (p : Zone G A H) (q : Duo G H S u v)
    (zh : z ∈ H) (uz : u ≠ z) (vz : v ≠ z) (dz : inside G H z = 7)
    (r : 3 ≤ inside G S z) : inside G (roots G H) z ≤ 4 := by
  by_contra! hi
  obtain ⟨w,t⟩ := Zone.duo G p zh dz hi
  have cap := (Duo.separate G p q t uz vz).2
  have sub : links G S z ⊆ S ∩ links G (roots G H) z := fun x hx =>
    mem_inter.mpr ⟨(mem_filter.mp hx).1,filter_subset_filter _ q.sub hx⟩
  have := card_le_card sub
  rw [link_card] at this
  omega

end Ring
namespace Ring
variable {A H S : Finset V} {u v y r t : V}
structure Stamp (A H : Finset V) (y : V) : Prop where
  p : Zone G A H
  out : y ∉ H
  dy : inside G H y = 5

lemma Zone.stamp (p : Zone G A H) : ∃ y, Stamp G A H y := by
  have wc := strong_weak G p.p.eight p.p.bad (level_core G p.p.b p.s (by decide))
  obtain ⟨hc,he⟩ := p.p.other p.s
  have := p.p.ac
  obtain ⟨y,hy,dy⟩ := weak_point G wc (card_pos.mp (by omega))
  obtain ⟨c,e⟩ := delete_data G hy
  have := weak_cap G _ (show Weak G (Hᶜ.erase y) from
    fun h => wc (strong_mono G h (erase_subset _ _))) (by omega)
  have := inside_add G p.p.eight y H
  exact ⟨y,p,mem_compl.mp hy,by omega⟩

lemma Stamp.level (a : Stamp G A H y) : Level G A (insert y H) 4 := by
  constructor
  · rw [card_insert_of_notMem a.out,a.p.s.size]
  · rw [twice_insert G a.out,a.dy,a.p.s.edges]

lemma Stamp.remain (a : Stamp G A H y) (tr : t ∈ roots G H) (miss : ¬G.Adj y t) :
    t ∈ roots G (insert y H) := by
  obtain ⟨th,d⟩ := mem_filter.mp tr
  exact mem_filter.mpr ⟨mem_insert_of_mem th,by rw [insert30 G a.out,if_neg miss,d]⟩

lemma Stamp.other (a : Stamp G A H y) (rr : r ∈ roots G H) (tr : t ∈ roots G H)
    (miss : ¬G.Adj y t) (ne : t ≠ r) :
    t ∈ roots G ((insert y H).erase r) := by
  obtain ⟨th,d⟩ := mem_filter.mp (Stamp.remain G a tr miss)
  have rh : r ∈ insert y H := mem_insert_of_mem (mem_filter.mp rr).1
  have eq := inside_erase G rh t
  rw [if_neg (level_indep G a.p.p.b a.p.s (by decide) rr tr)] at eq
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,th⟩,by omega⟩

lemma Stamp.lit (a : Stamp G A H y) (rr : r ∈ roots G H) (uh : u ∈ H)
    (du : inside G H u = 7) (ur : G.Adj u r) (miss : ¬ G.Adj y u) :
    Lit G ((insert y H).erase r) u := by
  have rh : r ∈ insert y H := mem_insert_of_mem (mem_filter.mp rr).1
  have eq := inside_erase G rh u
  rw [insert30 G a.out,if_neg miss,if_pos ur.symm,du] at eq
  exact ⟨mem_erase.mpr ⟨ur.ne,mem_insert_of_mem uh⟩,by omega⟩

lemma Stamp.demand (a : Stamp G A H y) (q : Duo G H S u v) (no : ¬ G.Adj y u) :
    3 ≤ (links G S y).card ∧ (¬G.Adj y v → 4 ≤ (links G S y).card) := by
  by_cases all : S ⊆ links G S y
  · have := q.many.trans (card_le_card all)
    exact ⟨by omega,fun _ => by omega⟩
  obtain ⟨r,hr,miss⟩ := not_subset.mp all
  have yr : ¬G.Adj y r := fun e => miss (mem_filter.mpr ⟨hr,e⟩)
  have j := down_level G (Stamp.level G a) (Stamp.remain G a (q.sub hr) yr)
  have lu := Stamp.lit G a (q.sub hr) q.uh q.du (q.left r hr) no
  let B := (S \ links G S y).erase r
  have sub : B ⊆ roots G ((insert y H).erase r) := by
    intro t ht
    obtain ⟨ne,h⟩ := mem_erase.mp ht
    obtain ⟨ts,nt⟩ := mem_sdiff.mp h
    exact Stamp.other G a (q.sub hr) (q.sub ts) (fun e => nt (mem_filter.mpr ⟨ts,e⟩)) ne
  have left : ∀ t ∈ B, G.Adj t u := fun _ h => (q.left _ (mem_sdiff.mp (mem_erase.mp h).2).1).symm
  have bc : B.card = S.card - (links G S y).card - 1 := by
    unfold B
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hr,miss⟩),card_sdiff_of_subset (show links G S y ⊆ S from filter_subset _ _)]
  have := q.many
  constructor
  · have cap : B.card ≤ 1 := card_le_one.mpr fun x hx t ht =>
      leaf_unique G a.p.p.b j (sub hx) (sub ht) lu.1 lu.2 (left x hx) (left t ht)
    omega
  intro yv
  by_contra! low
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < B.card by omega)
  have lv := Stamp.lit G a (q.sub hr) q.vh q.dv (q.right r hr) yv
  have tv := (q.right t (mem_sdiff.mp (mem_erase.mp ht).2).1).symm
  have th := (mem_filter.mp (sub ht)).1
  exact level_indep G a.p.p.b (down_level G j (sub ht)) (by decide)
    (light_root G th lu.1 lu.2 (left t ht)) (light_root G th lv.1 lv.2 tv) q.uv

end Ring
namespace Ring
variable {A H S T U : Finset V} {u v z w r t y : V}
lemma Stamp.bound (a : Stamp G A H y) (q : Duo G H S u v) :
    (links G S y).card ≤ inside G (roots G H) y ∧
    ((links G S y).card < 3 → 2 ≤ sees G u y + sees G v y) ∧
    ((links G S y).card < 4 → 1 ≤ sees G u y + sees G v y) := by
  refine ⟨by rw [link_card];exact inside_mono G q.sub y,?_,?_⟩
  · intro low
    have uy : G.Adj y u := by
      by_contra n
      exact (Nat.not_le.mpr low) (Stamp.demand G a q n).1
    have vy : G.Adj y v := by
      by_contra n
      exact (Nat.not_le.mpr low) (Stamp.demand G a (Duo.flip G q) n).1
    rw [(sees_one G).mpr uy.symm,(sees_one G).mpr vy.symm]
  intro low
  by_cases h : G.Adj y u
  · rw [(sees_one G).mpr h.symm]; omega
  have vy : G.Adj y v := by
    by_contra n
    exact (Nat.not_le.mpr low) ((Stamp.demand G a q h).2 n)
  rw [(sees_one G).mpr vy.symm]; omega

lemma Stamp.two (a : Stamp G A H y) (q : Duo G H S u v) (b : Duo G H T z w)
    (uz : u ≠ z) (vz : v ≠ z) :
    (links G S y).card + (links G T y).card ≤ inside G (roots G H) y + 2 := by
  have sub : links G S y ∪ links G T y ⊆ links G (roots G H) y :=
    union_subset (filter_subset_filter _ q.sub) (filter_subset_filter _ b.sub)
  have cap := card_le_card sub
  rw [link_card] at cap
  have meet : links G S y ∩ links G T y ⊆ S ∩ T :=
    fun _ h => mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp h).1).1,(mem_filter.mp (mem_inter.mp h).2).1⟩
  have := (card_le_card meet).trans (Duo.separate G a.p q b uz vz).2.2
  have := card_union_add_card_inter (links G S y) (links G T y)
  omega

lemma Duo.notroot {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {H S : Finset V} {u v : V}
    (q : Duo G H S u v) : u ∉ roots G H := by
  intro h
  have := (mem_filter.mp h).2
  have := q.du
  omega

lemma Duo.trio (p : Zone G A H) (q : Duo G H S u v) (b : Duo G H T z w) (c : Duo G H U r t)
    (uz : u ≠ z) (vz : v ≠ z) (ur : u ≠ r) (vr : v ≠ r) (zr : z ≠ r) (wr : w ≠ r) : False := by
  obtain ⟨y,a⟩ := Zone.stamp G p
  obtain ⟨uw,vw,_⟩ := Duo.separate G p q b uz vz
  obtain ⟨ut,vt,_⟩ := Duo.separate G p q c ur vr
  obtain ⟨zt,wt,_⟩ := Duo.separate G p b c zr wr
  let R := roots G H
  let B := insert u (insert v (insert z (insert w (insert r (insert t R)))))
  have sub : B ⊆ H :=
    insert_subset q.uh (insert_subset q.vh (insert_subset b.uh (insert_subset b.vh
      (insert_subset c.uh (insert_subset c.vh (filter_subset _ _))))))
  have cap := inside_mono G sub y
  unfold B R at cap
  rw [a.dy,insert30 G (by simp [q.uv.ne,uz,uw,ur,ut,Duo.notroot G q]),
    insert30 G (by simp [vz,vw,vr,vt,Duo.notroot G (Duo.flip G q)]),
    insert30 G (by simp [b.uv.ne,zr,zt,Duo.notroot G b]),
    insert30 G (by simp [wr,wt,Duo.notroot G (Duo.flip G b)]),
    insert30 G (by simp [c.uv.ne,Duo.notroot G c]),
    insert30 G (Duo.notroot G (Duo.flip G c))] at cap
  have qa := Stamp.bound G a q
  have ba := Stamp.bound G a b
  have ca := Stamp.bound G a c
  have := Stamp.two G a q b uz vz
  have := Stamp.two G a q c ur vr
  have := Stamp.two G a b c zr wr
  unfold sees at qa ba ca
  omega

end Ring
namespace Ring
variable {A H W X Y : Finset V}
lemma Census.floor (p : Census G A H W X Y) :
    (∑ z ∈ W, bill G H W X Y z) +
      5100*W.card ≥ 850*across G W H + (∑ x ∈ X, slack G H W X Y x) := by
  have d := sum_le_sum (s:=W) (fun z _ => sum_le_sum (s:=X) (fun x _ =>
    dueTotal G H W X Y z x))
  simp only [sum_add_distrib,← mul_sum] at d
  have s := ten_uniform (fun x hx => Census.slackEq G p (show x ∈ X from hx))
  rw [sum_add_distrib,sum_comm (s:=X)] at s
  have g := Census.global G p
  have w := p.weight
  unfold bill
  simp only [sum_add_distrib,← mul_sum]
  unfold across at *
  omega

def centers {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (H W : Finset V) :=
  W.filter fun z => inside G H z = 7 ∧ 5 ≤ inside G (roots G H) z

variable {u v z w r t : V} {S T : Finset V}
lemma Census.center (p : Census G A H W X Y) (q : Duo G H S u v) :
    u ∈ centers G H W := by
  have e := Duo.exactly G p.toZone q
  have b := q.many
  rw [← e,link_card] at b
  exact mem_filter.mpr ⟨(p.heavy u).mpr ⟨q.uh,q.du.ge⟩,q.du,b⟩

lemma Census.matching (p : Census G A H W X Y) (h : u ∈ centers G H W) :
    ∃ S v, Duo G H S u v := by
  obtain ⟨hw,du,m⟩ := mem_filter.mp h
  exact ⟨_,Zone.duo G p.toZone ((p.heavy u).mp hw).1 du m⟩

lemma Census.groups (p : Census G A H W X Y) :
    centers G H W = ∅ ∨ ∃ S u v, Duo G H S u v ∧
    (centers G H W = {u,v} ∨ ∃ T z w, Duo G H T z w ∧ u ≠ z ∧ v ≠ z ∧
      centers G H W = {u,v,z,w}) := by
  rcases eq_empty_or_nonempty (centers G H W) with h|⟨u,hu⟩
  · exact Or.inl h
  obtain ⟨S,v,q⟩ := Census.matching G p hu
  have hv := Census.center G p (Duo.flip G q)
  refine Or.inr ⟨S,u,v,q,?_⟩
  by_cases sub : centers G H W ⊆ {u,v}
  · exact Or.inl (Subset.antisymm sub (insert_subset hu (singleton_subset_iff.mpr hv)))
  obtain ⟨z,hz,zo⟩ := not_subset.mp sub
  obtain ⟨T,w,b⟩ := Census.matching G p hz
  have hw := Census.center G p (Duo.flip G b)
  have uz : u ≠ z := by rintro rfl; exact zo (by simp)
  have vz : v ≠ z := by rintro rfl; exact zo (by simp)
  refine Or.inr ⟨T,z,w,b,uz,vz,Subset.antisymm ?_ (insert_subset hu
    (insert_subset hv (insert_subset hz (singleton_subset_iff.mpr hw))))⟩
  intro r hr
  obtain ⟨U,t,c⟩ := Census.matching G p hr
  by_contra no
  simp only [mem_insert,mem_singleton,not_or] at no
  exact Duo.trio G p.toZone q b c uz vz (Ne.symm no.1) (Ne.symm no.2.1)
    (Ne.symm no.2.2.1) (Ne.symm no.2.2.2)

lemma Census.four (p : Census G A H W X Y) : (centers G H W).card ≤ 4 := by
  rcases Census.groups G p with e|⟨S,u,v,q,e|⟨T,z,w,b,uz,vz,e⟩⟩
  · simp [e]
  · simp [e,q.uv.ne]
  obtain ⟨uw,vw,_⟩ := Duo.separate G p.toZone q b uz vz
  simp [e,q.uv.ne,uz,uw,vz,vw,b.uv.ne]

end Ring
namespace Ring
structure Plain (A H W X Y : Finset V) : Prop extends Census G A H W X Y where
  seven : ∀ z ∈ W, inside G H z = 7

variable {A H W X Y : Finset V} {z : V}
lemma Census.plain (p : Census G A H W X Y) : Plain G A H W X Y := by
  have bound : ∀ z ∈ W, bill G H W X Y z + 5100 + 340*point (inside G H z ≠ 7) ≤
      850*inside G H z + 84*point (inside G H z = 7 ∧ 5 ≤ inside G (roots G H) z) := by
    intro z hz
    obtain ⟨zh,d⟩ := (p.heavy z).mp hz
    by_cases e : inside G H z = 7
    · rw [point_nil (not_not_intro e)]
      by_cases r : 5 ≤ inside G (roots G H) z
      · obtain ⟨v,q⟩ := Zone.duo G p.toZone zh e r
        have sc := Duo.five G p.toZone q
        rw [link_card] at sc
        have := ((Census.credit G p hz e (by omega)).2.2 sc).1
        rw [point_one (And.intro e r)]
        omega
      have := Census.noncenter G p hz e (by omega)
      omega
    have := inside_add G p.p.eight z H
    have := (Census.heavyBound G p hz (Or.inl e)).2 (by omega)
    rw [point_one e]
    omega
  have ub := sum_le_sum bound
  simp only [sum_add_distrib,← mul_sum,point_sum,sum_const,smul_eq_mul] at ub
  have cap := Census.four G p
  unfold centers at cap
  have total := Census.floor G p
  unfold across at total
  refine ⟨p,?_⟩
  intro z hz
  by_contra ne
  have := card_pos.mpr (show (W.filter (fun x => inside G H x ≠ 7)).Nonempty from
    ⟨z,mem_filter.mpr ⟨hz,ne⟩⟩)
  omega

lemma Plain.card (p : Plain G A H W X Y) : W.card = (roots G H).card := by
  obtain ⟨L,B,E,d⟩ := grades G p.p.eight p.p.b p.s (by decide)
  have eq : B = W := by
    ext z
    constructor
    · intro h
      exact (p.heavy _).mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (d.hs h)).1).1,(d.hd z h).ge⟩
    intro hz
    have zh := ((p.heavy z).mp hz).1
    have dz := p.seven z hz
    have zl : z ∈ (H \ roots G H) \ L := mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨zh,fun a => by have := (mem_filter.mp a).2;omega⟩,fun a => by have := d.ld _ a;omega⟩
    by_contra no
    have ze : z ∈ E := by rw [d.eq];exact mem_sdiff.mpr ⟨zl,no⟩
    have := d.ed _ ze
    omega
  have empty : E = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    have e := d.ed z hz
    rw [d.eq] at hz
    have zh := (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hz).1).1).1
    have := p.seven z ((p.heavy z).mpr ⟨zh,by omega⟩)
    omega
  obtain ⟨_,bal,_⟩ := grade_count G d
  rw [empty,card_empty,eq] at bal
  have := p.s.edges
  have := p.s.size
  have := p.p.ae
  omega

lemma Plain.total (p : Plain G A H W X Y) :
    850*W.card + (∑ x ∈ X, slack G H W X Y x) ≤ ∑ z ∈ W, bill G H W X Y z := by
  have m : across G W H = W.card*7 := ten_uniform p.seven
  have := Census.floor G p.toCensus
  omega

end Ring
namespace Ring
variable {A H S W X Y : Finset V} {u v z x : V}
lemma Duo.last {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] {H S : Finset V} {u v z x : V} (q : Duo G H S u v)
    (hz : z ∈ H \ insert u (insert v S)) (hx : x ∈ H \ insert u (insert v S))
    (uz : G.Adj u z) (ux : G.Adj u x) : z = x := by
  by_contra ne
  have := two_hits hz hx ne uz ux
  have := Duo.spare G q
  have := q.many
  omega

lemma Plain.force (p : Plain G A H W X Y) (q : Duo G H S u v)
    (hz : z ∈ H \ insert u (insert v S)) (d : inside G H z ≤ inside G S z + 4) :
    z ∈ W ∧ 3 ≤ inside G S z ∧ (G.Adj u z ∨ G.Adj v z) := by
  obtain ⟨zh,zo⟩ := mem_sdiff.mp hz
  have zw : z ∈ W := by
    apply (p.heavy z).mpr
    refine ⟨zh,?_⟩
    by_contra! low
    have := Zone.thin G p.toZone q.sub zh (by omega)
    omega
  have dz := p.seven z zw
  refine ⟨zw,by omega,?_⟩
  exact Duo.bridge G p.toZone q zh (by rintro rfl;exact zo (by simp))
    (by rintro rfl;exact zo (by simp)) dz (by omega)

lemma Plain.steps (p : Plain G A H W X Y) (q : Duo G H S u v) :
    ∃ z ∈ H \ insert u (insert v S), ∃ x ∈ H \ insert u (insert v S),
      z ∈ W ∧ 3 ≤ inside G S z ∧ z ≠ x ∧
      ((G.Adj u z ∧ G.Adj v x) ∨ (G.Adj v z ∧ G.Adj u x)) ∧
      (x ∈ W ∨ (G.Adj z x ∧ 1 ≤ inside G S x ∧ inside G H x = 6)) := by
  obtain ⟨z,hz,x,hx,zx,dz,dx⟩ := Duo.peels G p.toZone q
  have := sees_le G u z
  have := sees_le G v z
  have := sees_le G u x
  have := sees_le G v x
  have := sees_le G z x
  have first : G.Adj u z ∨ G.Adj v z := by
    by_contra! bad
    rw [(sees_zero G).mpr bad.1,(sees_zero G).mpr bad.2] at dz
    exact (Plain.force G p q hz (by omega)).2.2.elim bad.1 bad.2
  have second : G.Adj u x ∨ G.Adj v x := by
    by_contra! bad
    rw [(sees_zero G).mpr bad.1,(sees_zero G).mpr bad.2] at dx
    exact (Plain.force G p q hx (by omega)).2.2.elim bad.1 bad.2
  have l : G.Adj u z → ¬G.Adj u x := fun a b => zx (Duo.last G q hz hx a b)
  have r : G.Adj v z → ¬G.Adj v x := fun a b => zx (Duo.last G (Duo.flip G q)
    (by rw [insert_comm];exact hz) (by rw [insert_comm];exact hx) a b)
  have rich : inside G H z ≤ inside G S z + 4 := by
    rcases second with h|h
    · rw [(sees_zero G).mpr (fun a => l a h)] at dz
      omega
    rw [(sees_zero G).mpr (fun a => r a h)] at dz
    omega
  obtain ⟨zw,rz,_⟩ := Plain.force G p q hz rich
  refine ⟨z,hz,x,hx,zw,rz,zx,by tauto,?_⟩
  by_cases xw : x ∈ W
  · exact Or.inl xw
  have xh := (mem_sdiff.mp hx).1
  have lo := Level.strong_deg G p.p.b p.s (by decide) x xh
  have up : inside G H x ≤ 6 := by
    by_contra! bad
    exact xw ((p.heavy x).mpr ⟨xh,bad⟩)
  have k := Zone.thin G p.toZone q.sub xh up
  have c : sees G u x + sees G v x ≤ 1 := by
    rcases first with h|h
    · rw [(sees_zero G).mpr (l h)] at dx ⊢
      omega
    rw [(sees_zero G).mpr (r h)] at dx ⊢
    omega
  have edge : sees G z x = 1 := by omega
  have pos : 1 ≤ inside G S x := by
    by_contra! zero
    have eq : inside G H x = 5 := by omega
    have root : x ∈ roots G H := mem_filter.mpr ⟨xh,eq⟩
    have outside := (mem_sdiff.mp hx).2
    rcases second with a|a
    · have xs : x ∈ S := by rw [← Duo.exactly G p.toZone q];exact mem_filter.mpr ⟨root,a⟩
      exact outside (by simp [xs])
    have xs : x ∈ S := by rw [← Duo.exactly G p.toZone (Duo.flip G q)];exact mem_filter.mpr ⟨root,a⟩
    exact outside (by simp [xs])
  exact Or.inr ⟨(sees_one G).mp edge,pos,by omega⟩

end Ring
namespace Ring
variable {A H W X Y : Finset V} {z x y v : V}
lemma Census.spare30 (p : Census G A H W X Y) (hx : x ∈ X) (vw : v ∈ W) (zw : z ∈ W)
    (ne : v ≠ z) (a : Ring.load G H W X Y v x = 1) (b : Ring.load G H W X Y z x = 2)
    (c : rateQ G H X Y v x = 0) (d : rateQ G H X Y z x = 0) :
    30 ≤ slack G H W X Y x := by
  let T := (W.erase v).erase z
  let f := fun u => Ring.load G H W X Y u x
  let g := fun u => rateQ G H X Y u x
  have zv : z ∈ W.erase v := mem_erase.mpr ⟨ne.symm,zw⟩
  have split : ∀ m : V → ℕ, (∑ u ∈ W, m u) = ((∑ u ∈ T, m u) + m z) + m v := by
    intro m
    rw [← sum_erase_add W m vw,← sum_erase_add (W.erase v) m zv]
  obtain ⟨lo,mark⟩ := Census.cap G p hx
  rw [split f,show f z = 2 from b,show f v = 1 from a] at lo
  have small : ∀ u, g u ≠ 0 → ∑ w ∈ T, f w ≤ 1 := by
    intro u h
    have t := mark u h
    rw [split f,show f z = 2 from b,show f v = 1 from a] at t
    omega
  have cap := budget T f g (by omega) (fun u _ h => by have := small u h;omega)
  have lim : (∑ u ∈ T, g u) ≠ 0 → ∑ w ∈ T, f w ≤ 1 := by
    intro h
    by_contra! bad
    exact h (sum_eq_zero fun u _ => by by_contra no;have := small u no;omega)
  have bd : price (∑ w ∈ T, f w) (∑ w ∈ T, g w) ≤ 10 := by
    unfold price
    split_ifs <;> omega
  have eq := Census.slackEq G p hx
  unfold cost at eq
  rw [split,b,a,c,d,show price 2 0 = 10 by decide,show price 1 0 = 0 by decide] at eq
  have k : (∑ u ∈ T, price (Ring.load G H W X Y u x) (rateQ G H X Y u x)) ≤ 10 := cap.trans bd
  omega

lemma Census.unitLoad (p : Census G A H W X Y) (hx : x ∈ X) (zx : G.Adj z x)
    (xy : inside G X z + inside G Y z ≤ 1) :
    Ring.load G H W X Y z x = 1 ∧ rateQ G H X Y z x = 0 := by
  have := Census.limitN G W Y z x
  have := Census.limitC G p z x
  have := Census.limitS G H X z x hx zx
  unfold Ring.load
  rw [(sees_one G).mpr zx.symm]
  omega

end Ring
namespace Ring
variable {A H W X Y : Finset V} {z x y v : V}
lemma Census.bothLow (p : Census G A H W X Y) (hx : x ∈ X) (zx : G.Adj z x)
    (dx : inside G X z = 2) (dy : inside G Y z = 0) (a : rateA G H W X z x = 0) :
    ∀ t ∈ links G X z, due G H W X Y z t ≤ 19 := by
  have no : ∀ t ∈ X, ¬ AEdge G H W z x t := by
    intro t ht e
    have b := single_le_sum (f:=fun j => point (AEdge G H W z x j)) (fun _ _ => Nat.zero_le _) ht
    rw [point_one e] at b
    unfold rateA at a
    omega
  intro t ht
  have zero : rateA G H W X z t = 0 := by
    apply sum_eq_zero
    intro j hj
    apply point_nil
    intro e
    have jt : j ∈ links G X z := mem_filter.mpr ⟨hj,e.2.1.2.2.2.2.1.symm⟩
    by_cases tx : t = x
    · subst t
      exact no j hj e
    by_cases jx : j = x
    · subst j
      exact no t (mem_filter.mp ht).1 e.swap
    have cap : ((links G X z).erase x).card ≤ 1 := by
      rw [card_erase_of_mem (show x ∈ links G X z from mem_filter.mpr ⟨hx,zx⟩),link_card,dx]
    exact e.1.ne (card_le_one.mp cap t (mem_erase.mpr ⟨tx,ht⟩) j (mem_erase.mpr ⟨jx,jt⟩))
  obtain ⟨tx,zt⟩ := mem_filter.mp ht
  have := Census.limitS G H X z t tx zt
  have := Census.limitN G W Y z t
  have := Census.limitC G p z t
  unfold due
  rw [zero,show rateN G W Y z t = 0 by omega]
  rcases show rateQ G H X Y z t = 0 ∨ rateQ G H X Y z t = 1 by omega with e|e
  · rw [e,show unit 0 0 0 = 0 by decide]
    omega
  rw [e,show unit 0 0 1 = 12 by decide]
  omega

lemma Census.fourCost (p : Census G A H W X Y) (hx : x ∈ X) (zx : G.Adj z x)
    (r : inside G (roots G H) z = 4)
    (xy : inside G X z + inside G Y z ≤ 2) :
    bill G H W X Y z ≤ 806 ∨ (bill G H W X Y z ≤ 808 ∧
      Ring.load G H W X Y z x = 1 ∧ rateQ G H X Y z x = 0) ∨ (bill G H W X Y z ≤ 836 ∧
      Ring.load G H W X Y z x = 2 ∧ rateQ G H X Y z x = 0) := by
  have u := Census.limitS G H X z x hx zx
  have n := Census.limitN G W Y z x
  have c := Census.limitC G p z x
  have l : Ring.load G H W X Y z x = 1 + rateA G H W X z x + rateN G W Y z x := by
    unfold Ring.load
    rw [(sees_one G).mpr zx.symm]
  rw [Census.billEq G,r]
  by_cases d : inside G X z = 2
  · have y : inside G Y z = 0 := by omega
    by_cases e : rateA G H W X z x = 0
    · have k := ten_sum (Census.bothLow G p hx zx d y e)
      rw [link_card] at k
      left
      omega
    have k := ten_sum (show ∀ t ∈ links G X z, due G H W X Y z t ≤ 34 by
      intro t ht
      obtain ⟨h,b⟩ := mem_filter.mp ht
      have i := Census.limitS G H X z t h b
      have j := Census.limitN G W Y z t
      exact Census.box G p (s:=1) (v:=0) (by omega) (by omega) (by decide))
    rw [link_card] at k
    right;right
    omega
  have eq : links G X z = {x} := eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (show x ∈ links G X z from mem_filter.mpr ⟨hx,zx⟩))
    (by rw [link_card,card_singleton];omega) |>.symm
  rw [eq,sum_singleton]
  have a : rateA G H W X z x = 0 := by omega
  have b : rateC G H X z x = 0 := by omega
  have q : rateQ G H X Y z x = 0 := by omega
  unfold due
  rw [a,b,q]
  rcases show rateN G W Y z x = 0 ∨ rateN G W Y z x = 1 by omega with e|e
  · rw [e,show unit 0 0 0 = 0 by decide]
    right;left
    omega
  rw [e,show unit 0 1 0 = 24 by decide]
  right;right
  omega

end Ring
namespace Ring
variable {A H W X Y : Finset V} {z x y v : V}
lemma Census.spare10 (p : Census G A H W X Y) (hx : x ∈ X) (vw : v ∈ W) (zw : z ∈ W)
    (ne : v ≠ z) (a : Ring.load G H W X Y v x = 1) (b : Ring.load G H W X Y z x = 1)
    (c : rateQ G H X Y v x = 0) (d : rateQ G H X Y z x = 0) :
    10 ≤ slack G H W X Y x := by
  let T := (W.erase v).erase z
  let f := fun u => Ring.load G H W X Y u x
  let g := fun u => rateQ G H X Y u x
  have zv : z ∈ W.erase v := mem_erase.mpr ⟨ne.symm,zw⟩
  have split : ∀ m : V → ℕ, (∑ u ∈ W, m u) = ((∑ u ∈ T, m u) + m z) + m v := by
    intro m
    rw [← sum_erase_add W m vw,← sum_erase_add (W.erase v) m zv]
  obtain ⟨lo,mark⟩ := Census.cap G p hx
  rw [split f,show f z = 1 from b,show f v = 1 from a] at lo
  have small : ∀ u, g u ≠ 0 → ∑ w ∈ T, f w ≤ 2 := by
    intro u h
    have t := mark u h
    rw [split f,show f z = 1 from b,show f v = 1 from a] at t
    omega
  have cap := budget T f g (by omega) (fun u _ h => by have := small u h;omega)
  have lim : (∑ u ∈ T, g u) ≠ 0 → ∑ w ∈ T, f w ≤ 2 := by
    intro h
    by_contra! bad
    exact h (sum_eq_zero fun u _ => by by_contra no;have := small u no;omega)
  have bd : price (∑ w ∈ T, f w) (∑ w ∈ T, g w) ≤ 40 := by
    unfold price
    split_ifs <;> omega
  have eq := Census.slackEq G p hx
  unfold cost at eq
  rw [split,b,a,c,d,show price 1 0 = 0 by decide] at eq
  have k : (∑ u ∈ T, price (Ring.load G H W X Y u x) (rateQ G H X Y u x)) ≤ 40 := cap.trans bd
  omega

end Ring
namespace Ring
structure Ticket (H W X Y : Finset V) (u v z : V) : Prop where
  zw : z ∈ W
  low : inside G (roots G H) z ≤ 4
  near : G.Adj u z ∨ G.Adj v z
  centerSum : bill G H W X Y u + bill G H W X Y v ≤ 1744
  shared : 2 ≤ inside G W z → 1700 < bill G H W X Y u + bill G H W X Y v →
    bill G H W X Y z ≤ 724
  pay : let s := bill G H W X Y u + bill G H W X Y v + bill G H W X Y z
        s ≤ 2550 ∨ (s ≤ 2552 ∧ 0 < ∑ x ∈ X, slack G H W X Y x) ∨
        (s ≤ 2580 ∧ ∃ x ∈ X, ∃ c : V, (c = u ∨ c = v) ∧
          30 ≤ slack G H W X Y x ∧ Ring.load G H W X Y z x = 2 ∧ Ring.load G H W X Y c x = 1)

variable {A H S W X Y : Finset V} {u v z x : V}
lemma Ticket.flip {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {H W X Y : Finset V} {u v z : V} (a : Ticket G H W X Y u v z) :
    Ticket G H W X Y v u z := by
  refine ⟨a.zw,a.low,a.near.symm,?_,?_,?_⟩
  · rw [add_comm]
    exact a.centerSum
  · rw [add_comm (bill G H W X Y v)]
    exact a.shared
  dsimp
  rw [add_comm (bill G H W X Y v)]
  rcases a.pay with b|b|⟨b,x,hx,c,h,k⟩
  · exact Or.inl b
  · exact Or.inr (Or.inl b)
  exact Or.inr (Or.inr ⟨b,x,hx,c,h.symm,k⟩)

lemma Plain.noLight (p : Plain G A H W X Y) (q : Duo G H S u v)
    (zw : z ∈ W) (vz : v ≠ z) (uz : G.Adj u z) : bill G H W X Y u ≤ 850 := by
  have uw := (p.heavy u).mpr ⟨q.uh,q.du.ge⟩
  have vw := (p.heavy v).mpr ⟨q.vh,q.dv.ge⟩
  have := two_hits vw zw vz q.uv uz
  have d := p.degrees u
  have e := q.du
  have r : inside G (roots G H) u = 5 := by
    rw [← link_card,Duo.exactly G p.toZone q,Duo.five G p.toZone q]
  exact ((Census.credit G p.toCensus uw e (by omega)).2.2 r).2.1 (by omega) (by omega)

lemma Plain.lastLight (p : Plain G A H W X Y) (q : Duo G H S u v)
    (hx : x ∈ H \ insert u (insert v S)) (vx : G.Adj v x)
    (hit : 1 ≤ inside G S x) :
    bill G H W X Y v ≤ 850 ∨
      (x ∈ X ∧ bill G H W X Y v ≤ 894 ∧ Ring.load G H W X Y v x = 1 ∧ rateQ G H X Y v x = 0) := by
  have vd := q.dv
  have vw := (p.heavy v).mpr ⟨q.vh,q.dv.ge⟩
  have r : inside G (roots G H) v = 5 := by
    rw [← link_card,Duo.exactly G p.toZone (Duo.flip G q),Duo.five G p.toZone q]
  have k := ((Census.credit G p.toCensus vw vd (by omega)).2.2 r).2
  have f := Census.fund G p.toCensus q.vh vd (by omega)
  have only : ∀ y ∈ H, inside G H y = 6 → G.Adj v y → x = y := by
    intro y yh dy vy
    have ny : y ∉ S := fun h => by have := (mem_filter.mp (q.sub h)).2;omega
    have yu : y ≠ u := by rintro rfl;have := q.du;omega
    exact Duo.last G (Duo.flip G q) (by rw [insert_comm];exact hx)
      (mem_sdiff.mpr ⟨yh,by simp [vy.ne.symm,yu,ny]⟩) vx vy
  have none : inside G Y v = 0 := by
    by_contra ne
    obtain ⟨y,hy,vy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero ne)
    have a := p.neutral y hy
    have ex := only y a.light.1 a.light.2 vy
    subst y
    obtain ⟨t,ht,xt⟩ := (inside_pos G).mp hit
    exact a.no t (q.sub ht) xt.symm
  by_cases d : inside G X v = 0
  · exact Or.inl (k.1 d none)
  obtain ⟨y,hy,vy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero d)
  obtain ⟨t,a⟩ := p.children y hy
  have ex := only y a.light.1 a.light.2 vy
  subst y
  exact Or.inr ⟨hy,k.2 (by omega),Census.unitLoad G p.toCensus hy vx (by omega)⟩

end Ring
namespace Ring
variable {A H S W X Y : Finset V} {u v z x : V}
lemma Plain.issue (p : Plain G A H W X Y) (q : Duo G H S u v)
    (hz : z ∈ H \ insert u (insert v S)) (hx : x ∈ H \ insert u (insert v S))
    (zw : z ∈ W) (rz : 3 ≤ inside G S z) (uz : G.Adj u z) (vx : G.Adj v x)
    (choice : x ∈ W ∨ (G.Adj z x ∧ 1 ≤ inside G S x ∧ inside G H x = 6)) :
    Ticket G H W X Y u v z := by
  have vz : v ≠ z := by rintro rfl;exact (mem_sdiff.mp hz).2 (by simp)
  have ux : u ≠ x := by rintro rfl;exact (mem_sdiff.mp hx).2 (by simp)
  have dz := p.seven z zw
  have low := Duo.low G p.toZone q (mem_sdiff.mp hz).1 uz.ne vz dz rz
  have hi := rz.trans (inside_mono G q.sub z)
  have d := p.degrees z
  have vw := (p.heavy v).mpr ⟨q.vh,q.dv.ge⟩
  have uw := (p.heavy u).mpr ⟨q.uh,q.du.ge⟩
  have h := (inside_pos G).mpr (show ∃ y ∈ W, G.Adj z y from ⟨u,uw,uz.symm⟩)
  have cu := Plain.noLight G p q zw vz uz
  have cz := Census.noncenter G p.toCensus zw dz low
  have enough : bill G H W X Y v ≤ 850 → Ticket G H W X Y u v z := by
    intro cv
    exact ⟨zw,low,Or.inl uz,by omega,fun _ _ => by omega,Or.inl (by omega)⟩
  rcases choice with xw|⟨zx,hit,_⟩
  · exact enough (Plain.noLight G p (Duo.flip G q) xw ux vx)
  rcases Plain.lastLight G p q hx vx hit with cv|⟨xx,cv,l1,q1⟩
  · exact enough cv
  have ch := (inside_pos G).mpr (show ∃ y ∈ X, G.Adj z y from ⟨x,xx,zx⟩)
  have b := Census.credit G p.toCensus zw dz hi
  refine ⟨zw,low,Or.inl uz,by omega,?_,?_⟩
  · intro hh _
    rcases show inside G (roots G H) z = 3 ∨ inside G (roots G H) z = 4 by omega with e|e
    · exact ((b.1 e).2 (by omega)).trans (by decide)
    exact (b.2.1 e).2 (by omega) (by omega)
  dsimp
  by_cases three : inside G (roots G H) z = 3
  · have := (b.1 three).1
    left
    omega
  rcases Census.fourCost G p.toCensus xx zx (by omega) (by omega) with c|⟨c,l,k⟩|⟨c,l,k⟩
  · exact Or.inl (by omega)
  · have free := Census.spare10 G p.toCensus xx vw zw vz l1 l q1 k
    have cap := single_le_sum (f:=fun t => slack G H W X Y t) (fun _ _ => Nat.zero_le _) xx
    exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  have free := Census.spare30 G p.toCensus xx vw zw vz l1 l q1 k
  exact Or.inr (Or.inr ⟨by omega,x,xx,v,Or.inr rfl,free,l,l1⟩)

lemma Plain.ticket (p : Plain G A H W X Y) (q : Duo G H S u v) :
    ∃ z, Ticket G H W X Y u v z := by
  obtain ⟨z,hz,x,hx,zw,rz,_,a,k⟩ := Plain.steps G p q
  rcases a with ⟨uz,vx⟩|⟨vz,ux⟩
  · exact ⟨z,Plain.issue G p q hz hx zw rz uz vx k⟩
  exact ⟨z,Ticket.flip G (Plain.issue G p (Duo.flip G q) (by rw [insert_comm];exact hz)
    (by rw [insert_comm];exact hx) zw rz vz ux k)⟩

end Ring
namespace Ring
variable {A H S T W X Y : Finset V} {u v r t z w : V}
lemma Ticket.out {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {H W X Y : Finset V} {u v z : V} (a : Ticket G H W X Y u v z) : z ∉ centers G H W := by
  intro h
  have := a.low
  have := (mem_filter.mp h).2.2
  omega

lemma Ticket.one {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {H W X Y : Finset V} {u v z : V} (a : Ticket G H W X Y u v z) :
    bill G H W X Y u + bill G H W X Y v + bill G H W X Y z ≤
      2552 + ∑ x ∈ X, slack G H W X Y x := by
  rcases a.pay with b|⟨b,_⟩|⟨b,x,hx,_,_,d,_⟩
  · omega
  · omega
  have := single_le_sum (f:=fun t => slack G H W X Y t) (fun _ _ => Nat.zero_le _) hx
  omega

lemma Plain.shared (p : Plain G A H W X Y) (q : Duo G H S u v) (b : Duo G H T r t)
    (ur : u ≠ r) (vr : v ≠ r) (a : Ticket G H W X Y u v z) (c : Ticket G H W X Y r t z) :
    bill G H W X Y u + bill G H W X Y v + bill G H W X Y r + bill G H W X Y t +
      bill G H W X Y z ≤ 4250 := by
  obtain ⟨ut,vt,_⟩ := Duo.separate G p.toZone q b ur vr
  have uw := (p.heavy u).mpr ⟨q.uh,q.du.ge⟩
  have vw := (p.heavy v).mpr ⟨q.vh,q.dv.ge⟩
  have rw' := (p.heavy r).mpr ⟨b.uh,b.du.ge⟩
  have tw := (p.heavy t).mpr ⟨b.vh,b.dv.ge⟩
  have k : 2 ≤ inside G W z := by
    rcases a.near with h|h <;> rcases c.near with l|l
    · exact two_hits uw rw' ur h.symm l.symm
    · exact two_hits uw tw ut h.symm l.symm
    · exact two_hits vw rw' vr h.symm l.symm
    exact two_hits vw tw vt h.symm l.symm
  have := a.shared k
  have := c.shared k
  have := a.centerSum
  have := c.centerSum
  have := Census.noncenter G p.toCensus a.zw (p.seven z a.zw) a.low
  omega

lemma Plain.splitSlack (p : Plain G A H W X Y) (q : Duo G H S u v) (b : Duo G H T r t)
    (ur : u ≠ r) (vr : v ≠ r) (a : Ticket G H W X Y u v z) (c : Ticket G H W X Y r t w)
    (zw : z ≠ w) :
    bill G H W X Y u + bill G H W X Y v + bill G H W X Y r + bill G H W X Y t +
      bill G H W X Y z + bill G H W X Y w < 5104 + ∑ x ∈ X, slack G H W X Y x := by
  obtain ⟨ut,vt,_⟩ := Duo.separate G p.toZone q b ur vr
  have aa := Ticket.one G a
  have cc := Ticket.one G c
  rcases a.pay with h|⟨h,k⟩|⟨h,x,hx,i,ii,sx,zx,ix⟩
  · omega
  · rcases c.pay with e|⟨e,_⟩|⟨e,y,hy,j,jj,sy,wy,jy⟩
    · omega
    · omega
    have := single_le_sum (f:=fun t => slack G H W X Y t) (fun _ _ => Nat.zero_le _) hy
    omega
  have := single_le_sum (f:=fun t => slack G H W X Y t) (fun _ _ => Nat.zero_le _) hx
  rcases c.pay with e|⟨e,_⟩|⟨e,y,hy,j,jj,sy,wy,jy⟩
  · omega
  · omega
  by_cases xy : x = y
  · subst y
    have ic : i ∈ centers G H W := by
      rcases ii with rfl|rfl
      · exact Census.center G p.toCensus q
      exact Census.center G p.toCensus (Duo.flip G q)
    have jc : j ∈ centers G H W := by
      rcases jj with rfl|rfl
      · exact Census.center G p.toCensus b
      exact Census.center G p.toCensus (Duo.flip G b)
    have ij : i ≠ j := by rcases ii with rfl|rfl <;> rcases jj with rfl|rfl <;> assumption
    have iz : i ≠ z := by rintro rfl;exact Ticket.out G a ic
    have iw : i ≠ w := by rintro rfl;exact Ticket.out G c ic
    have jz : j ≠ z := by rintro rfl;exact Ticket.out G a jc
    have jw : j ≠ w := by rintro rfl;exact Ticket.out G c jc
    have sub : ({i,j,z,w} : Finset V) ⊆ W := insert_subset (mem_filter.mp ic).1
      (insert_subset (mem_filter.mp jc).1 (insert_subset a.zw (singleton_subset_iff.mpr c.zw)))
    have d := (sum_le_sum_of_subset_of_nonneg (f:=fun t => Ring.load G H W X Y t x) sub
      (fun _ _ _ => Nat.zero_le _)).trans (Census.cap G p.toCensus hx).1
    simp [ij,iz,iw,jz,jw,zw,ix,jy,zx,wy] at d
  have sub : ({x,y} : Finset V) ⊆ X := insert_subset hx (singleton_subset_iff.mpr hy)
  have d := sum_le_sum_of_subset_of_nonneg (f:=fun t => slack G H W X Y t) sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair xy] at d
  omega

end Ring
namespace Ring
variable {A H S T W X Y D : Finset V} {u v r t z w : V}
lemma Plain.reserve (p : Plain G A H W X Y) (sub : centers G H W ⊆ D) (dw : D ⊆ W) :
    850*D.card + 2*(W.card-D.card) + (∑ x ∈ X, slack G H W X Y x) ≤
      ∑ i ∈ D, bill G H W X Y i := by
  have d : ∀ i ∈ W \ D, bill G H W X Y i ≤ 848 := by
    intro i hi
    obtain ⟨iw,io⟩ := mem_sdiff.mp hi
    refine Census.noncenter G p.toCensus iw (p.seven i iw) ?_
    by_contra! large
    exact io (sub (mem_filter.mpr ⟨iw,p.seven i iw,large⟩))
  have k := ten_sum d
  rw [card_sdiff_of_subset dw] at k
  have := Plain.total G p
  have := card_le_card dw
  have := sum_sdiff (f:=fun i => bill G H W X Y i) dw
  omega

lemma Plain.singlePair (p : Plain G A H W X Y) (q : Duo G H S u v)
    (e : centers G H W = {u,v}) : False := by
  obtain ⟨z,a⟩ := Plain.ticket G p q
  have zo := Ticket.out G a
  have uw := (p.heavy u).mpr ⟨q.uh,q.du.ge⟩
  have vw := (p.heavy v).mpr ⟨q.vh,q.dv.ge⟩
  have sub : centers G H W ⊆ insert z {u,v} := by rw [e];exact subset_insert _ _
  have all := Plain.reserve G p sub (insert_subset a.zw (insert_subset uw (singleton_subset_iff.mpr vw)))
  rw [e] at zo
  rw [card_insert_of_notMem zo,card_pair q.uv.ne,sum_insert zo,sum_pair q.uv.ne] at all
  have large := q.many.trans (card_le_card q.sub)
  rw [← Plain.card G p] at large
  have := Ticket.one G a
  omega

lemma Plain.doublePair (p : Plain G A H W X Y) (q : Duo G H S u v) (b : Duo G H T r t)
    (ur : u ≠ r) (vr : v ≠ r) (e : centers G H W = {u,v,r,t}) : False := by
  obtain ⟨z,a⟩ := Plain.ticket G p q
  obtain ⟨w,c⟩ := Plain.ticket G p b
  obtain ⟨ut,vt,meet⟩ := Duo.separate G p.toZone q b ur vr
  have large : 8 ≤ W.card := by
    rw [Plain.card G p]
    have := card_union_add_card_inter S T
    have := card_le_card (union_subset q.sub b.sub)
    have := q.many
    have := b.many
    omega
  have zo := Ticket.out G a
  have wo := Ticket.out G c
  have sub : centers G H W ⊆ W := filter_subset _ _
  have cnt : (centers G H W).card = 4 := by simp [e,q.uv.ne,b.uv.ne,ur,ut,vr,vt]
  have eq : (∑ i ∈ centers G H W, bill G H W X Y i) = bill G H W X Y u +
      (bill G H W X Y v + (bill G H W X Y r + bill G H W X Y t)) := by
    rw [e,sum_insert (by simp [q.uv.ne,ur,ut]),sum_insert (by simp [vr,vt]),sum_pair b.uv.ne]
  by_cases zw : z = w
  · subst w
    have k := Plain.reserve G p (subset_insert z _) (insert_subset a.zw sub)
    rw [card_insert_of_notMem zo,cnt,sum_insert zo,eq] at k
    have := Plain.shared G p q b ur vr a c
    omega
  have nz : z ∉ insert w (centers G H W) := by simp [zw,zo]
  have k := Plain.reserve G p ((subset_insert w _).trans (subset_insert z _))
    (insert_subset a.zw (insert_subset c.zw sub))
  rw [card_insert_of_notMem nz,card_insert_of_notMem wo,cnt,sum_insert nz,sum_insert wo,eq] at k
  have := Plain.splitSlack G p q b ur vr a c zw
  omega

lemma Plain.impossible (p : Plain G A H W X Y) : False := by
  rcases Census.groups G p.toCensus with e|⟨S,u,v,q,e|⟨T,r,t,b,ur,vr,e⟩⟩
  · have k := Plain.reserve G p (show centers G H W ⊆ ∅ by rw [e]) (empty_subset W)
    have h := card_pos.mpr p.roots_exist
    rw [← Plain.card G p] at h
    rw [card_empty,sum_empty] at k
    omega
  · exact Plain.singlePair G p q e
  exact Plain.doublePair G p q b ur vr e

lemma have30 (p : Even30 G A) : Have30 G A := by
  intro H s r
  by_contra! no
  have a : Zone G A H := ⟨p,s,r,fun K h e => no K h e⟩
  obtain ⟨W,X,Y,c⟩ := Zone.census G a
  exact Plain.impossible G (Census.plain G c)

end Ring
lemma internal_even22 (h : Eight G) (lo : 22 ≤ Fintype.card V) (hi : Fintype.card V ≤ 85)
    (even : Fintype.card V % 2 = 0) {A : Finset V} (l : OrderedLayers G A) : ∃ part : V → Bool, IsInternal G part := by
  by_contra hn
  have n := l.bounds.ord
  have e := l.count
  have p : Even30 G A := ⟨h,hn,l.bounds,by omega,by omega,by omega⟩
  obtain ⟨U,T,x,y,_,_,_,_,_,_,s,yr⟩ := starting_layers G h (by omega) hn l
  have all := Ring.have30 G p
  obtain ⟨K,k,c⟩ := all _ s ⟨y,yr⟩
  exact p.no_clique p.ac all s k c

end
end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular Finset
open scoped Classical
theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1.H2 := by
  intro V _ _ G _
  dsimp only
  intro h range A r
  have g := eight_of_card G h
  obtain ⟨ord,cap,count,pivot,limit⟩ := r
  have z : OrderedLayers G A := ⟨⟨ord,cap⟩,cap 0 (by decide),count,pivot,limit⟩
  exact internal_even22 G g range.1 range.2.1 range.2.2 z
