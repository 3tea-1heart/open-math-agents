import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H1_R1_H1_R1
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

lemma independent_count {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S R : Finset V} (hr : R ⊆ S)
    (deg : ∀ x ∈ R, inside G S x = 5)
    (ind : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y) : 10*R.card ≤ twice G S := by
  have c : ∑ x ∈ R, inside G S x = R.card * 5 := by
    rw [sum_congr rfl deg,sum_const,smul_eq_mul]
  have d : ∑ x ∈ R, inside G (S \ R) x = R.card * 5 := by
    rw [← c]
    apply sum_congr rfl
    intro x hx
    have z : inside G R x = 0 := by
      by_contra bad
      obtain ⟨y,hy,xy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
      exact ind x hx y hy xy
    rw [inside_split G hr x,z,add_zero]
  rw [cross_sum] at d
  have e : ∑ x ∈ S \ R, inside G R x ≤ ∑ x ∈ S \ R, inside G S x :=
    sum_le_sum fun x _ => inside_mono G hr x
  have b := sum_sdiff (f := inside G S) hr
  unfold twice
  omega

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

lemma card_two_unique {W : Type} [DecidableEq W] {S : Finset W} (hc : S.card ≤ 2)
    {a b c : W} (ha : a ∈ S) (hb : b ∈ S) (hba : b ≠ a) (hc' : c ∈ S) (hca : c ≠ a) :
    b = c := by
  by_contra ne
  have be : b ∈ S.erase a := mem_erase.mpr ⟨hba,hb⟩
  have ce : c ∈ (S.erase a).erase b := mem_erase.mpr ⟨Ne.symm ne,mem_erase.mpr ⟨hca,hc'⟩⟩
  have lc := card_pos.mpr (show ((S.erase a).erase b).Nonempty from ⟨_,ce⟩)
  rw [card_erase_of_mem be,card_erase_of_mem ha] at lc
  omega

lemma two_cover {R L : Finset V} (cr : 2 ≤ R.card) (cl : L.card ≤ 2)
    (pair : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → ∃ z ∈ L, G.Adj r z ∧ G.Adj s z) :
    ∃ z ∈ L, ∀ r ∈ R, G.Adj r z := by
  obtain ⟨x,hx,y,hy,yx⟩ := two_in cr
  obtain ⟨a,ha,_⟩ := pair _ hy _ hx yx
  by_cases all : ∀ r ∈ R, G.Adj r a
  · exact ⟨a,ha,all⟩
  push Not at all
  obtain ⟨r,hr,ra⟩ := all
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (R.erase r).card by rw [card_erase_of_mem hr];omega)
  obtain ⟨sr,hs'⟩ := mem_erase.mp hs
  obtain ⟨b,hb,rb,_⟩ := pair _ hr _ hs' sr.symm
  have ba : b ≠ a := fun eq => ra (eq ▸ rb)
  refine ⟨b,hb,?_⟩
  intro t ht
  by_cases rt : r = t
  · exact rt ▸ rb
  obtain ⟨c,hc,rc,tc⟩ := pair _ hr _ ht rt
  have ca : c ≠ a := fun eq => ra (eq ▸ rc)
  rw [card_two_unique cl ha hb ba hc ca]
  exact tc

lemma inside_universal {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {x : V}
    (a : ∀ r ∈ S, G.Adj r x) : inside G S x = S.card := by
  rw [inside,sum_boole,Nat.cast_id]
  congr 1
  ext y
  exact ⟨fun t => (mem_filter.mp t).1,fun hy => mem_filter.mpr ⟨hy,(a y hy).symm⟩⟩

lemma link_card {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : (links G S x).card = inside G S x := by
  rw [inside,sum_boole,Nat.cast_id]
  rfl

structure PairLayer (R B : Finset V) : Prop where
  roots : ∀ r ∈ R, inside G B r = 5
  pairs : ∀ x ∈ B, inside G B x + inside G R x = 6 →
    ∀ r ∈ R, ∀ s ∈ R, r ≠ s → G.Adj r x → G.Adj s x →
      ∃ y ∈ B, inside G B y + inside G R y = 6 ∧ G.Adj x y ∧ G.Adj r y ∧ G.Adj s y

lemma pair_mate {R B : Finset V} (p : PairLayer G R B) {x : V}
    (xb : x ∈ B) (light : inside G B x + inside G R x = 6)
    (many : 4 ≤ inside G R x) :
    ∃ y ∈ B, inside G B y + inside G R y = 6 ∧ G.Adj x y ∧
      ∀ r ∈ R, G.Adj r x → G.Adj r y := by
  let L := (links G B x).filter (fun y => inside G B y + inside G R y = 6)
  have c : L.card ≤ 2 := by
    have d : L.card ≤ (links G B x).card := card_filter_le _ _
    rw [link_card] at d
    omega
  have ht : 2 ≤ (links G R x).card := by rw [link_card];omega
  have pair : ∀ r ∈ links G R x, ∀ s ∈ links G R x, r ≠ s →
      ∃ z ∈ L, G.Adj r z ∧ G.Adj s z := by
    intro r hr s hs ne
    obtain ⟨yr,rx⟩ := mem_filter.mp hr
    obtain ⟨ys,sx⟩ := mem_filter.mp hs
    obtain ⟨y,hy,d,xy,ry,sy⟩ := p.pairs x xb light r yr s ys ne rx.symm sx.symm
    exact ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨hy,xy⟩,d⟩,ry,sy⟩
  obtain ⟨y,hy,d⟩ := two_cover G ht c pair
  obtain ⟨yn,dy⟩ := mem_filter.mp hy
  obtain ⟨yb,xy⟩ := mem_filter.mp yn
  exact ⟨y,yb,dy,xy,fun r hr rx => d r (mem_filter.mpr ⟨hr,rx.symm⟩)⟩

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

lemma internal_bound {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {x : V} (hx : x ∈ S) : inside G S x + 1 ≤ S.card := by
  have a := inside_erase G hx x
  simp at a
  have b := inside_card G (S.erase x) x
  rw [card_erase_of_mem hx] at b
  have := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  omega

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
def touches (S T : Finset V) := S.filter (fun x => 0 < inside G T x)

lemma ten_sum {V : Type} {P : Finset V} {f : V → ℕ} {n : ℕ} (h : ∀ x ∈ P, f x ≤ n) :
    ∑ x ∈ P, f x ≤ P.card*n := by
  have s := sum_le_sum h
  rw [sum_const,smul_eq_mul] at s
  exact s

lemma ten_uniform {V : Type} {P : Finset V} {f : V → ℕ} {n : ℕ} (h : ∀ x ∈ P, f x = n) :
    ∑ x ∈ P, f x = P.card*n := by
  rw [sum_congr rfl h,sum_const,smul_eq_mul]

lemma touches_sum (S T : Finset V) : across G (touches G S T) T = across G S T := by
  have z : ∀ x ∈ S \ touches G S T, inside G T x = 0 := by
    intro x hx
    obtain ⟨xs,xt⟩ := mem_sdiff.mp hx
    exact Nat.eq_zero_of_not_pos fun t => xt (mem_filter.mpr ⟨xs,t⟩)
  have a := sum_sdiff (f := inside G T) (show touches G S T ⊆ S from filter_subset _ _)
  rw [sum_congr rfl z,sum_const_zero,zero_add] at a
  exact a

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

lemma grade_rank {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S R L H E : Finset V} (d : Grade G S R L H E)
    (x : V) (xs : x ∈ S) :
    (inside G S x = 5 → x ∈ R) ∧ (inside G S x = 6 → x ∈ L) ∧
      (inside G S x = 7 → x ∈ H) ∧ (inside G S x = 8 → x ∈ E) := by
  by_cases xr : x ∈ R
  · have := d.rd x xr;exact ⟨fun _ => xr,by omega,by omega,by omega⟩
  by_cases xl : x ∈ L
  · have := d.ld x xl
    exact ⟨by omega,fun _ => xl,by omega,by omega⟩
  by_cases xh : x ∈ H
  · have := d.hd x xh
    exact ⟨by omega,by omega,fun _ => xh,by omega⟩
  have xe : x ∈ E := by rw [d.eq];simp [xs,xr,xl,xh]
  have := d.ed x xe
  exact ⟨by omega,by omega,by omega,fun _ => xe⟩

lemma grade_private {A S L H E : Finset V} (b : LevelBounds G A) (s : Level G A S 3)
    (d : Grade G S (roots G S) L H E) :
    across G L (roots G S) ≤ L.card := by
  rw [← mul_one L.card]
  apply ten_sum
  intro x xl
  rw [← link_card,card_le_one]
  intro y hy z hz
  obtain ⟨yr,xy⟩ := mem_filter.mp hy
  obtain ⟨zr,xz⟩ := mem_filter.mp hz
  exact leaf_unique G b s yr zr (mem_sdiff.mp (d.ls xl)).1 (d.ld x xl) xy.symm xz.symm

lemma grade_contact (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A S L H E : Finset V}
    (b : LevelBounds G A) (s : Level G A S 3)
    (d : Grade G S (roots G S) L H E)
    {i : V} (ih : i ∈ H) (many : 4 ≤ inside G (roots G S) i) :
    ∃ j ∈ H, G.Adj i j ∧ links G (roots G S) i ⊆ links G (roots G S) j := by
  have xi := (mem_sdiff.mp (mem_sdiff.mp (d.hs ih)).1).1
  obtain ⟨j,js,dj,ij,le⟩ := heavy_mate19 G h hn n b s xi (d.hd i ih) many
  exact ⟨j,(grade_rank G d _ js).2.2.1 dj,ij,le⟩

lemma grade_degree {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S R L H E : Finset V} (d : Grade G S R L H E)
    {i : V} (ih : i ∈ H) : inside G R i + inside G H i + inside G L i ≤ 7 := by
  have a := inside_split G d.rs i
  have b := inside_split G d.ls i
  have c := inside_split G d.hs i
  rw [d.hd i ih] at a
  omega

lemma grade_six (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A S L H E : Finset V}
    (b : LevelBounds G A) (s : Level G A S 3)
    (d : Grade G S (roots G S) L H E)
    (i : V) (ih : i ∈ H) : inside G (roots G S) i ≤ 6 := by
  by_contra! bad
  obtain ⟨j,jh,ij,_⟩ := grade_contact G h hn n b s d ih (by omega)
  have a := (inside_pos G).mpr (show ∃ j ∈ H, G.Adj i j from ⟨j,jh,ij⟩)
  have := grade_degree G d ih
  omega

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

lemma bridge_hit (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A S L H E : Finset V}
    (b : LevelBounds G A) (s : Level G A S 3)
    (d : Grade G S (roots G S) L H E)
    {p q i : V} (pq : G.Adj p q) (link : links G (roots G S) p ⊆ links G (roots G S) q)
    (ih : i ∈ H) (pi : p ≠ i) (qi : q ≠ i)
    (many : (roots G S).card + 3 ≤ inside G (roots G S) p + inside G (roots G S) i) :
    G.Adj p i ∨ G.Adj q i := by
  let R := roots G S
  have c : 3 ≤ (links G R p ∩ links G R i).card := by
    have eq := card_union_add_card_inter (links G R p) (links G R i)
    have ub := card_le_card (show links G R p ∪ links G R i ⊆ R from
      union_subset (filter_subset _ _) (filter_subset _ _))
    rw [link_card,link_card] at eq
    unfold R at *
    omega
  obtain ⟨T,sub,tc⟩ := exists_subset_card_eq c
  obtain ⟨x,y,z,xy,xz,yz,et⟩ := card_eq_three.mp tc
  have on : ∀ t ∈ T, t ∈ R ∧ G.Adj p t ∧ G.Adj q t ∧ G.Adj i t := by
    intro t ht
    obtain ⟨tp,ti⟩ := mem_inter.mp (sub ht)
    exact ⟨(mem_filter.mp tp).1,(mem_filter.mp tp).2,(mem_filter.mp (link tp)).2,(mem_filter.mp ti).2⟩
  obtain ⟨xr,_,_,ix⟩ := on x (by simp [et])
  obtain ⟨yr,_,_,iy⟩ := on y (by simp [et])
  obtain ⟨zr,_,_,iz⟩ := on z (by simp [et])
  have is' := (mem_sdiff.mp (mem_sdiff.mp (d.hs ih)).1).1
  obtain ⟨j,_,_,xj,yj,zj,ij⟩ := common_heavy G h hn n b s xr yr zr xy xz yz is'
    (d.hd i ih) ix.symm iy.symm iz.symm
  by_contra! bad
  have pj : p ≠ j := fun e => bad.1 (e.symm ▸ ij.symm)
  have qj : q ≠ j := fun e => bad.2 (e.symm ▸ ij.symm)
  apply no_bridge G h hn n pq ij pi pj qi qj tc
  intro u hu
  obtain ⟨_,pu,qu,iu⟩ := on u hu
  refine ⟨pu,qu,iu,?_⟩
  simp only [et,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl <;> apply SimpleGraph.Adj.symm <;> assumption
lemma no_complete_mass (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 19 ≤ Fintype.card V)
    {X R : Finset V} (cx : 4 ≤ X.card) (cr : 4 ≤ R.card) :
    across G X R < X.card*R.card := by
  by_contra! bad
  apply no_four_four G h hn n cx cr
  intro x hx y hy
  have ub := ten_sum (fun z (_ : z ∈ X.erase x) => inside_card G R z)
  have eq := sum_erase_add X (inside G R) hx
  have dx := inside_card G R x
  unfold across at bad
  rw [card_erase_of_mem hx,Nat.sub_mul,one_mul] at ub
  have extra : R.card ≤ X.card * R.card := by
    simpa using Nat.mul_le_mul_right R.card (show 1 ≤ X.card by omega)
  exact all_links G (by omega : inside G R x = R.card) y hy

lemma rank_bound {e l w r a d k u v : ℕ} (total : r+l+w+e=13) (budget : w+2*e=r)
    (lower : 5 ≤ r) (upper : r ≤ 7) (rd : d ≤ r) (many : 5 ≤ d) (few : d ≤ 6)
    (kw : k ≤ w) (small : k+2*d≤14)
    (hits : r*5 ≤ l+a+e*r) (split : a=u+v)
    (big : u ≤ k*d) (rest : v ≤ (w-k)*(r+2-d))
    (rel : 4 ≤ k → u < k*r) : False := by
  rcases (show r = 5 ∨ r = 6 ∨ r = 7 by omega) with rfl|rfl|rfl <;>
    rcases (show d = 5 ∨ d = 6 by omega) with rfl|rfl <;> omega

lemma rank_four (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 19 ≤ Fintype.card V) {A S L H E : Finset V}
    (b : LevelBounds G A) (s : Level G A S 3)
    (d : Grade G S (roots G S) L H E)
    (sc : S.card = 13) (se : twice G S = 78) : (roots G S).card ≤ 4 := by
  let R := roots G S
  change R.card ≤ 4
  by_contra! lower
  obtain ⟨total,mass,hits⟩ := grade_count G d
  rw [sc] at total mass
  rw [se] at mass
  have count : R.card + L.card + H.card + E.card = 13 := total.symm
  have budget : H.card + 2 * E.card = R.card := by unfold R;omega
  have ru : R.card ≤ 7 := by
    have ll : across G L R ≤ L.card*6 := ten_sum (fun x xl =>
      (inside_mono G d.rs x).trans (d.ld x xl).le)
    have hh : across G H R ≤ H.card*7 := ten_sum (fun x xh =>
      (inside_mono G d.rs x).trans (d.hd x xh).le)
    have ee : across G E R ≤ E.card*8 := ten_sum (fun x xe =>
      (inside_mono G d.rs x).trans (d.ed x xe).le)
    unfold R at *
    omega
  have load : R.card*5 ≤ L.card + across G H R + E.card*R.card := by
    have ll := grade_private G b s d
    have ee : across G E R ≤ E.card*R.card := ten_sum (fun x _ => inside_card G R x)
    unfold R at *
    omega
  have big : ∃ x ∈ H, 5 ≤ inside G R x := by
    by_contra! bad
    have u : across G H R ≤ H.card*4 := ten_sum (fun x xh => Nat.le_of_lt_succ (bad x xh))
    rcases (show R.card=5 ∨ R.card=6 ∨ R.card=7 by omega) with e|e|e <;>
      rw [e] at load <;> omega
  obtain ⟨x,xh,x5⟩ := big
  obtain ⟨p,ph,top⟩ := exists_max_image H (inside G R) ⟨x,xh⟩
  let m := inside G R p
  have many : 5 ≤ m := x5.trans (top x xh)
  have few : m ≤ 6 := grade_six G h hn (by omega) b s d p ph
  obtain ⟨q,qh,pq,link⟩ := grade_contact G h hn (by omega) b s d ph (show 4 ≤ m by omega)
  have eq : inside G R q = m := by
    apply Nat.le_antisymm (top q qh)
    rw [← link_card,← link_card]
    exact card_le_card link
  let X := H.filter fun i => R.card+3 ≤ m+inside G R i
  have xh' : X ⊆ H := filter_subset _ _
  have small : X.card+2*m ≤ 14 := by
    have sub : X ⊆ links G H p ∪ links G H q := by
      intro i ix
      obtain ⟨ih,ci⟩ := mem_filter.mp ix
      apply mem_union.mpr
      by_cases pi : p = i
      · exact .inr (mem_filter.mpr ⟨ih,pi ▸ pq.symm⟩)
      by_cases qi : q = i
      · exact .inl (mem_filter.mpr ⟨ih,qi ▸ pq⟩)
      rcases bridge_hit G h hn (by omega) b s d pq link ih pi qi ci with a|a
      · exact .inl (mem_filter.mpr ⟨ih,a⟩)
      · exact .inr (mem_filter.mpr ⟨ih,a⟩)
    have le := (card_le_card sub).trans (card_union_le _ _)
    rw [link_card,link_card] at le
    have p' := grade_degree G d ph
    have q' := grade_degree G d qh
    unfold m R at *
    omega
  have a := across_diff G xh' R
  rw [across_sym G R H,across_sym G R X,across_sym G R (H \ X)] at a
  apply rank_bound count budget lower ru (inside_card G R p) many few (card_le_card xh')
    small load a (ten_sum (fun _ ix => top _ (xh' ix))) _ (fun k => no_complete_mass G h hn n k (by omega))
  rw [← card_sdiff_of_subset xh']
  apply ten_sum
  intro z zh
  obtain ⟨zH,zX⟩ := mem_sdiff.mp zh
  have z : ¬R.card+3 ≤ m+inside G R z := fun bad => zX (mem_filter.mpr ⟨zH,bad⟩)
  omega
lemma cover_twice {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T H : Finset V} (W : V → Finset V)
    (sub : ∀ h ∈ H, W h ⊆ T)
    (cover : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → ∃ h ∈ H, x ∈ W h ∧ y ∈ W h) :
    twice G T ≤ ∑ h ∈ H, twice G (W h) := by
  have step : ∀ x ∈ T, inside G T x ≤
      ∑ h ∈ H, if x ∈ W h then inside G (W h) x else 0 := by
    intro x hx
    have s : links G T x ⊆ (H.filter (fun h => x ∈ W h)).biUnion (fun h => links G (W h) x) := by
      intro y hy
      obtain ⟨yt,xy⟩ := mem_filter.mp hy
      obtain ⟨z,zh,xz,yz⟩ := cover x hx y yt xy
      exact mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨zh,xz⟩,mem_filter.mpr ⟨yz,xy⟩⟩
    have d := (card_le_card s).trans card_biUnion_le
    simpa only [link_card,sum_filter] using d
  have a := sum_le_sum step
  rw [sum_comm (s:=T) (t:=H)] at a
  apply a.trans
  apply le_of_eq
  apply sum_congr rfl
  intro z zh
  rw [← sum_filter]
  have eq : T.filter (fun v => v ∈ W z) = W z := by
    ext v
    simp only [mem_filter]
    exact ⟨fun a => a.2,fun h => ⟨sub _ zh h,h⟩⟩
  rw [eq]
  rfl

lemma short_wing (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {T : Finset V} {z : V}
    (all : ∀ x ∈ T, G.Adj z x) (size : T.card ≤ 4) :
    twice G T ≤ 10 ∧ (T.card ≤ 3 → twice G T ≤ 6) ∧ (T.card ≤ 2 → twice G T ≤ 2) := by
  have b : twice G T ≤ T.card * (T.card-1) :=
    ten_sum (fun _ xt => by have := internal_bound G xt;omega)
  have m : T.card ≤ 3 → twice G T ≤ 6 := fun a =>
    b.trans (Nat.mul_le_mul a (show T.card-1 ≤ 2 by omega))
  have p : T.card ≤ 2 → twice G T ≤ 2 := fun a =>
    b.trans (Nat.mul_le_mul a (show T.card-1 ≤ 1 by omega))
  refine ⟨?_,m,p⟩
  by_contra! bad
  have c : T.card = 4 := by omega
  obtain ⟨a,ha⟩ := twice_even G T
  have out : z ∉ T := fun e => (all _ e).ne rfl
  apply no_seven G h hn n (show (insert z T).card ≤ 7 by rw [card_insert_of_notMem out,c];decide)
  refine ⟨insert_nonempty _ _,?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|xt
  · have eq := inside_universal G (fun y yt => (all y yt).symm)
    have := inside_mono G (subset_insert x T) x
    omega
  have mx : twice G T ≤ (T.erase x).card * 3 + inside G T x := by
    have u : ∑ i ∈ T.erase x, inside G T i ≤ (T.erase x).card * 3 :=
      ten_sum (fun _ t => by have := internal_bound G (mem_erase.mp t).2;omega)
    unfold twice
    rw [← sum_erase_add T (inside G T) xt]
    omega
  rw [card_erase_of_mem xt] at mx
  have d := inside_erase G (mem_insert_self z T) x
  rw [if_pos (all _ xt),erase_insert out] at d
  omega

def guarded {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (L R : Finset V) (z : V) :=
  L.filter fun x => G.Adj z x ∧ ∃ y ∈ R, G.Adj y x ∧ G.Adj y z

lemma guarded_bound {A S L H E : Finset V}
    (b : LevelBounds G A) (s : Level G A S 3)
    (d : Grade G S (roots G S) L H E) (empty : E = ∅)
    (lc : L.card ≤ 7) (hc : H.card = 3)
    {z : V} (zh : z ∈ H) (small : inside G (roots G S) z < (roots G S).card) :
    (guarded G L (roots G S) z).card ≤ 4 := by
  let R := roots G S
  let W := guarded G L R z
  obtain ⟨x,xr,nx⟩ : ∃ x ∈ R, ¬ G.Adj x z := by
    by_contra! all
    have := inside_universal G all
    exact small.ne this
  have xs := d.rs xr
  have ex : inside G R x = 0 :=
    Nat.eq_zero_of_not_pos fun pos => by
      obtain ⟨y,yr,xy⟩ := (inside_pos G).mp pos
      exact d.ind _ xr _ yr xy
  have eh : inside G H x < 3 := by
    have a := inside_card G H x
    by_contra! bad
    exact nx (all_links G (show inside G H x = H.card by omega) _ zh)
  have eq := inside_split G d.hs x
  rw [← d.eq,empty] at eq
  simp only [inside,sum_empty] at eq
  change inside G ((S \ R) \ L) x = 0 + inside G H x at eq
  have deg : 3 ≤ inside G L x := by
    have u := inside_split G d.rs x
    have v := inside_split G d.ls x
    have := d.rd x xr
    unfold R at *
    omega
  have sub : W ⊆ L \ links G L x := by
    intro i iw
    obtain ⟨il,_,y,yr,yi,yz⟩ := mem_filter.mp iw
    refine mem_sdiff.mpr ⟨il,fun hi => ?_⟩
    have e := leaf_unique G b s xr yr (mem_sdiff.mp (d.ls il)).1 (d.ld i il)
      (mem_filter.mp hi).2 yi
    exact nx (e.symm ▸ yz)
  have le := card_le_card sub
  rw [card_sdiff_of_subset (show links G L x ⊆ L from filter_subset _ _),link_card] at le
  change W.card ≤ 4
  omega

lemma high_nonempty (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A S L H E : Finset V}
    (b : LevelBounds G A) (s : Level G A S 3)
    (d : Grade G S (roots G S) L H E)
    {i : V} (ih : i ∈ H) (many : 3 ≤ inside G (roots G S) i) :
    1 ≤ inside G H i := by
  rw [← link_card] at many
  obtain ⟨T,sub,tc⟩ := exists_subset_card_eq many
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp tc
  obtain ⟨xr,ix⟩ := mem_filter.mp (sub (show x ∈ ({x,y,z} : Finset V) by simp))
  obtain ⟨yr,iy⟩ := mem_filter.mp (sub (show y ∈ ({x,y,z} : Finset V) by simp))
  obtain ⟨zr,iz⟩ := mem_filter.mp (sub (show z ∈ ({x,y,z} : Finset V) by simp))
  obtain ⟨j,jh,dj,_,_,_,ij⟩ := common_heavy G h hn n b s xr yr zr xy xz yz ((mem_sdiff.mp (mem_sdiff.mp (d.hs ih)).1).1) (d.hd i ih) ix.symm iy.symm iz.symm
  exact (inside_pos G).mpr ⟨j,(grade_rank G d _ jh).2.2.1 dj,ij⟩

lemma small_rank (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 19 ≤ Fintype.card V) {A S L H E : Finset V}
    (b : LevelBounds G A) (s : Level G A S 3)
    (d : Grade G S (roots G S) L H E)
    (sc : S.card = 13) (se : twice G S = 78)
    (rc : 3 ≤ (roots G S).card) :
    E = ∅ ∧ ((roots G S).card = 3 ∧ H.card = 3 ∧ L.card = 7 ∧
      (across G H (roots G S) = 8 ∨ across G H (roots G S) = 9) ∨
      (roots G S).card = 4 ∧ H.card = 4 ∧ L.card = 5 ∧ across G H (roots G S) = 15) := by
  let R := roots G S
  have ru := rank_four G h hn n b s d sc se
  obtain ⟨total,mass,hits⟩ := grade_count G d
  rw [sc] at total mass
  rw [se] at mass
  have ll := grade_private G b s d
  have ee : across G E R ≤ E.card*R.card := ten_sum (fun x _ => inside_card G R x)
  have hh : across G H R ≤ H.card*R.card := ten_sum (fun x _ => inside_card G R x)
  have loose : 4 ≤ H.card → 4 ≤ R.card → across G H R < H.card*R.card :=
    fun a c => no_complete_mass G h hn n a c
  rw [← card_eq_zero]
  rcases (show R.card = 3 ∨ R.card = 4 by unfold R;omega) with eq|eq <;>
    rw [eq] at ee hh loose <;> unfold R at * <;> omega

lemma wing_pressure (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A S L H T : Finset V}
    (b : LevelBounds G A) (s : Level G A S 3)
    (d : Grade G S (roots G S) L H ∅)
    (eq : T = touches G L (roots G S)) :
    T.card + across G H (roots G S) = (roots G S).card * 5 ∧
    5*T.card ≤ 6*(L.card-T.card) +
      ∑ z ∈ H, (inside G L z + twice G (guarded G L (roots G S) z)) := by
  let R := roots G S
  let W := guarded G L R
  have tl : T ⊆ L := by rw [eq];exact filter_subset _ _
  have ts : T ⊆ S := tl.trans (d.ls.trans sdiff_subset)
  have just : ∀ x ∈ T, inside G R x = 1 := by
    intro x xt
    have xl := tl xt
    rw [eq] at xt
    have p : 0 < inside G R x := (mem_filter.mp xt).2
    have q : inside G R x ≤ 1 := by
      rw [← link_card,card_le_one]
      intro y hy z hz
      obtain ⟨yr,xy⟩ := mem_filter.mp hy
      obtain ⟨zr,xz⟩ := mem_filter.mp hz
      exact leaf_unique G b s yr zr (mem_sdiff.mp (d.ls xl)).1 (d.ld x xl) xy.symm xz.symm
    omega
  have tj : across G T R = T.card := by rw [across,ten_uniform just,mul_one]
  have count : T.card + across G H R = R.card * 5 := by
    have a := (grade_count G d).2.2
    rw [← touches_sum G L _,← eq] at a
    have e : across G ∅ R = 0 := sum_empty
    unfold R at *
    omega
  refine ⟨count,?_⟩
  have upper : twice G T ≤ ∑ z ∈ H, twice G (W z) := by
    apply cover_twice
    · intro z _ x hx
      obtain ⟨xl,_,y,yr,yx,_⟩ := mem_filter.mp hx
      rw [eq]
      exact mem_filter.mpr ⟨xl,(inside_pos G).mpr ⟨y,yr,yx.symm⟩⟩
    intro x xt y yt xy
    obtain ⟨p,pr,xp⟩ := (inside_pos G).mp (show 0 < inside G R x by rw [just x xt];decide)
    obtain ⟨q,qr,yq⟩ := (inside_pos G).mp (show 0 < inside G R y by rw [just y yt];decide)
    obtain ⟨_,z,zs,dz,pz,qz,xz,yz⟩ := leaf_edge G h hn n b s pr qr
      (ts xt) (d.ld x (tl xt)) xp.symm (ts yt) (d.ld y (tl yt)) yq.symm xy
    exact ⟨z,(grade_rank G d z zs).2.2.1 dz,
      mem_filter.mpr ⟨tl xt,xz.symm,p,pr,xp.symm,pz⟩,mem_filter.mpr ⟨tl yt,yz.symm,q,qr,yq.symm,qz⟩⟩
  have a := across_diff G d.rs T
  have u := across_diff G d.ls T
  have v := across_diff G d.hs T
  rw [← d.eq] at v
  have e : across G T ∅ = 0 := by simp [across,inside]
  have p := across_diff G tl T
  rw [across_sym G T (L \ T)] at p
  have l : across G (L \ T) T ≤ (L.card-T.card)*6 := by
    rw [← card_sdiff_of_subset tl]
    exact ten_sum (fun _ t => (inside_mono G ts _).trans (d.ld _ (mem_sdiff.mp t).1).le)
  have q : across G T H ≤ across G H L := by
    rw [across_sym G T H]
    exact sum_le_sum (fun _ _ => inside_mono G tl _)
  have t : across G T S = T.card*6 := ten_uniform (fun _ xt => d.ld _ (tl xt))
  rw [sum_add_distrib]
  change 5*T.card ≤ 6*(L.card-T.card) + (across G H L + ∑ z ∈ H, twice G (W z))
  change across G T T ≤ _ at upper
  unfold R at tj
  omega

lemma third_two (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 19 ≤ Fintype.card V) {A S : Finset V}
    (b : LevelBounds G A) (s : Level G A S 3)
    (sc : S.card = 13) (se : twice G S = 78) : (roots G S).card ≤ 2 := by
  by_contra! low
  obtain ⟨L,H,E,d⟩ := grades G h b s (by decide)
  obtain ⟨rfl,cases19⟩ := small_rank G h hn n b s d sc se low
  let R := roots G S
  let T := touches G L R
  let W := guarded G L R
  let u := fun x => inside G L x + twice G (W x)
  obtain ⟨tc,press⟩ := wing_pressure G h hn (by omega) b s d (T:=T) rfl
  change T.card + across G H R = R.card*5 at tc
  change 5*T.card ≤ 6*(L.card-T.card) + ∑ z ∈ H, u z at press
  have rc : R.card = 3 ∨ R.card = 4 := cases19.imp And.left And.left
  have lb : ∀ z ∈ H, 2 ≤ inside G R z ∧
      (inside G R z = 2 → H.card=3) ∧ (across G H R = 9 → 3 ≤ inside G R z) := by
    intro z zh
    have t := ten_sum (fun i (_ : i ∈ H.erase z) => inside_card G R i)
    rw [card_erase_of_mem zh] at t
    have eq : across G H R = _ := (sum_erase_add H (inside G R) zh).symm
    rcases rc with c|c <;> rw [c] at t <;> unfold R at * <;> omega
  have local19 : ∀ z ∈ H, 2*u z + 11*inside G R z ≤ 52 ∧
      (3 ≤ inside G R z → u z ≤ 9) ∧
      (3 ≤ inside G R z → 2 ≤ inside G H z → u z ≤ 4) := by
    intro z zh
    obtain ⟨m,t,_⟩ := lb z zh
    have a := grade_degree G d zh
    have k := inside_card G R z
    have big : 3 ≤ inside G R z → 1 ≤ inside G H z :=
      fun hz => high_nonempty G h hn (by omega) b s d zh hz
    have sub : W z ⊆ links G L z := fun _ i =>
      mem_filter.mpr ⟨(mem_filter.mp i).1,(mem_filter.mp i).2.1⟩
    have le := card_le_card sub
    rw [link_card] at le
    change inside G R z + _ + _ ≤ 7 at a
    have cap : (W z).card ≤ 4 := by
      by_cases p : inside G R z = 2
      · exact guarded_bound G b s d rfl (by omega) (t p) zh (by unfold R at *;omega)
      omega
    obtain ⟨w1,w2,w3⟩ := short_wing G h hn (by omega)
      (fun _ v => (mem_filter.mp (sub v)).2) cap
    unfold u
    omega
  have sum := sum_le_sum (fun z zh => (local19 z zh).1)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,smul_eq_mul] at sum
  change 2*(∑ z∈H,u z)+11*across G H R ≤ H.card*52 at sum
  have C : across G H R = 9 := by unfold R at *; omega
  have heavy : ∃ z ∈ H, 2 ≤ inside G H z := by
    by_contra! no
    have q : twice G H = H.card*1 := by
      apply ten_uniform
      intro z zh
      exact le_antisymm (Nat.le_of_lt_succ (no z zh))
        (high_nonempty G h hn (by omega) b s d zh ((lb z zh).2.2 C))
    obtain ⟨k,kp⟩ := twice_even G H
    unfold R at *
    omega
  obtain ⟨z,zh,big⟩ := heavy
  have m := (local19 z zh).2.2 ((lb z zh).2.2 C) big
  have t := ten_sum (fun i (hi : i ∈ H.erase z) =>
    (local19 i (mem_of_mem_erase hi)).2.1 ((lb i (mem_of_mem_erase hi)).2.2 C))
  rw [card_erase_of_mem zh] at t
  have eq := sum_erase_add H u zh
  unfold R at *
  omega
lemma book19 (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 19) {A J : Finset V}
    (b : LevelBounds G A) (s : Level G A J 2) (e : twice G A = 48)
    {T : Finset V} (sub : T ⊆ roots G J) (tc : T.card = 4)
    {x y : V} (xj : x ∈ J) (yj : y ∈ J) (dx : inside G J x = 6)
    (dy : inside G J y = 6) (xy : G.Adj x y)
    (ax : ∀ z ∈ T, G.Adj x z) (ay : ∀ z ∈ T, G.Adj y z) : False := by
  have tj : T ⊆ J := sub.trans (filter_subset _ _)
  have deg : ∀ z ∈ T, inside G J z = 5 := fun _ hz => (mem_filter.mp (sub hz)).2
  have ind : ∀ a ∈ T, ∀ r ∈ T, ¬ G.Adj a r :=
    fun _ ha _ hr => level_indep G b s (by decide) (sub ha) (sub hr)
  have xd : x ∈ J \ T := mem_sdiff.mpr ⟨xj,fun i => by have := deg x i;omega⟩
  have yd : y ∈ (J \ T).erase x := mem_erase.mpr ⟨xy.ne.symm,
    mem_sdiff.mpr ⟨yj,fun i => by have := deg y i;omega⟩⟩
  let D := ((J \ T).erase x).erase y
  have data : D.card = 6 ∧ twice G D = 22 := by
    have size := card_sdiff_of_subset tj
    have a := b.ord
    have q := s.size
    have w := s.edges
    have eq := twice_diff G tj
    have pe : across G T J = T.card * 5 := ten_uniform deg
    rw [pe,zero_away G ind] at eq
    have m := inside_split G tj x
    have l := inside_split G tj y
    rw [inside_universal G (S:=T) (x:=x) (fun z hz => (ax z hz).symm)] at m
    rw [inside_universal G (S:=T) (x:=y) (fun z hz => (ay z hz).symm)] at l
    have j := inside_erase G xd y
    rw [if_pos xy] at j
    have p := delete_data G xd
    have t := delete_data G yd
    unfold D
    omega
  have dc : Dᶜ.card = 13 := by rw [card_compl,n,data.1]
  have de : twice G Dᶜ = 78 := by
    have t := degree_count G h Dᶜ
    rw [cut_symm] at t
    have := degree_count G h D
    omega
  have a := b.ord
  have l : Level G A Dᶜ 3 := ⟨by omega,by omega⟩
  have bound := third_two G h hn (by omega) b l dc de
  have tr : T ⊆ roots G Dᶜ := by
    intro z hz
    refine mem_filter.mpr ⟨mem_compl.mpr (fun zd =>
      (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase zd))).2 hz),?_⟩
    have no : inside G T z = 0 := Nat.eq_zero_of_not_pos (fun p => by
      obtain ⟨w,hw,zw⟩ := (inside_pos G).mp p
      exact ind _ hz _ hw zw)
    have m := inside_split G tj z
    have u := deg z hz
    have q := inside_erase G xd z
    have p := inside_erase G yd z
    rw [if_pos (ax z hz)] at q
    rw [if_pos (ay z hz)] at p
    have := inside_add G h z D
    unfold D at *
    omega
  have := card_le_card tr
  omega

lemma cap19 (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 19) {A J : Finset V}
    (b : LevelBounds G A) (s : Level G A J 2) (e : twice G A = 48)
    {x : V} (xj : x ∈ J) (dx : inside G J x = 6) :
    inside G (roots G J) x ≤ 3 := by
  let R := roots G J
  have sub : R ⊆ J := filter_subset _ _
  have p : PairLayer G R (J \ R) := by
    constructor
    · intro i hi
      have no : inside G R i = 0 := Nat.eq_zero_of_not_pos (fun t => by
        obtain ⟨r,hr,ir⟩ := (inside_pos G).mp t
        exact level_indep G b s (by decide) hi hr ir)
      have t := inside_split G sub i
      rw [no,add_zero] at t
      exact t.symm.trans (mem_filter.mp hi).2
    · intro a ha da i hi j hj ne ia ja
      obtain ⟨y,yj,dy,iy,jy,ay⟩ := common_light G h hn (by omega) b s hi hj ne
        (mem_sdiff.mp ha).1 ((inside_split G sub a).trans da) ia ja
      have yr : y ∉ R := fun hy => by
        have : inside G J y = 5 := (mem_filter.mp hy).2
        omega
      exact ⟨y,mem_sdiff.mpr ⟨yj,yr⟩,(inside_split G sub y).symm.trans dy,ay,iy,jy⟩
  have xr : x ∉ R := fun hx => by
    have : inside G J x = 5 := (mem_filter.mp hx).2
    omega
  by_contra! low
  obtain ⟨y,yb,dy,xy,t⟩ := pair_mate G p (mem_sdiff.mpr ⟨xj,xr⟩)
    ((inside_split G sub x).symm.trans dx) low
  obtain ⟨T,ts,tc⟩ := exists_subset_card_eq (show 4 ≤ (links G R x).card by rw [link_card];exact low)
  exact book19 G h hn n b s e (ts.trans (filter_subset _ _)) tc xj (mem_sdiff.mp yb).1 dx
    ((inside_split G sub y).trans dy) xy (fun _ hz => (mem_filter.mp (ts hz)).2)
    (fun z hz => (t z (mem_filter.mp (ts hz)).1 (mem_filter.mp (ts hz)).2.symm).symm)

lemma four19 (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 19) {A J : Finset V}
    (b : LevelBounds G A) (s : Level G A J 2) (e : twice G A = 48) :
    (roots G J).card = 4 ∧ ∀ x ∈ J \ roots G J, inside G J x = 6 := by
  obtain ⟨L,H,E,d⟩ := grades G h b s (by decide)
  have m := independent_count G d.rs d.rd d.ind
  obtain ⟨sz,eq,c⟩ := grade_count G d
  have a := b.ord
  have u := s.size
  have j := s.edges
  have l : across G L (roots G J) ≤ L.card*3 :=
    ten_sum (fun x hx => cap19 G h hn n b s e (mem_sdiff.mp (d.ls hx)).1 (d.ld x hx))
  have r : (roots G J).card ≤ 6 := by omega
  have p : across G H (roots G J) ≤ H.card*6 :=
    ten_sum (fun x _ => (inside_card G (roots G J) x).trans r)
  have q : across G E (roots G J) ≤ E.card*6 :=
    ten_sum (fun x _ => (inside_card G (roots G J) x).trans r)
  refine ⟨by omega,?_⟩
  intro x xj
  apply d.ld
  have := card_sdiff_of_subset d.rs
  exact (eq_of_subset_of_card_le d.ls (by omega)).symm ▸ xj

namespace Nineteen
def val (f : V → Fin 8) (x : V) : ℕ := 2^(f x).val

def wt (f : V → Fin 8) (S : Finset V) (x : V) : ℕ :=
  ∑ y ∈ S, if G.Adj x y then val f y else 0

def energy (W : V → ℕ) (f : V → Fin 8) (S : Finset V) : ℕ :=
  ∑ x ∈ S, val f x * (2 * W x + wt G f S x)

lemma energy_step {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℕ) (f : V → Fin 8) {S : Finset V} {x : V}
    (hx : x ∉ S) :
    energy G W f (insert x S) =
      energy G W f S + 2 * (val f x * (W x + wt G f S x)) := by
  have a : ∀ y, wt G f (insert x S) y = wt G f S y +
      if G.Adj x y then val f x else 0 := by
    intro y
    unfold wt
    rw [sum_insert hx,add_comm]
    simp only [G.adj_comm y x]
  have b : (∑ y ∈ S, val f y * (2 * W y + wt G f (insert x S) y)) =
      energy G W f S + val f x * wt G f S x := by
    unfold energy
    conv => rhs; rhs; rw [wt,mul_sum]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [a,← add_assoc,mul_add]
    split <;> simp [mul_comm]
  unfold energy
  rw [sum_insert hx,b,a,if_neg (G.loopless.irrefl x),add_zero]
  change val f x * _ + (energy G W f S + _) = energy G W f S + _
  rw [mul_add (val f x),mul_left_comm (val f x),mul_add (val f x)]
  omega

lemma energy_two {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℕ) (f : V → Fin 8) {S : Finset V} {x y : V}
    (hx : x ∉ S) (hy : y ∉ S) (ne : x ≠ y) :
    energy G W f (insert x (insert y S)) =
      energy G W f S + 2 * (val f y * (W y + wt G f S y)) +
      2 * (val f x * (W x + wt G f S x)) +
      (if G.Adj x y then 2 * (val f x * val f y) else 0) := by
  rw [energy_step G W f (show x ∉ insert y S by simp [ne,hx]),energy_step G W f hy]
  have a : wt G f (insert y S) x = wt G f S x + if G.Adj x y then val f y else 0 := by
    rw [wt,sum_insert hy,add_comm,wt]
  rw [a,← add_assoc (W x),mul_add (val f x)]
  split <;> simp [mul_add,add_assoc]

lemma energy_max_order {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℕ) {S : Finset V} {f : V → Fin 8}
    (opt : ∀ g : V → Fin 8, Set.InjOn g ↑S → energy G W g S ≤ energy G W f S)
    (inj : Set.InjOn f ↑S) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (lt : f x < f y) :
    W x + wt G f ((S.erase x).erase y) x ≤ W y + wt G f ((S.erase x).erase y) y := by
  let T := (S.erase x).erase y
  let g := f ∘ Equiv.swap x y
  have ne : x ≠ y := fun e => (ne_of_lt lt) (congrArg f e)
  have hy' : y ∈ S.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
  have tx : x ∉ T := fun h => (notMem_erase _ _) (mem_erase.mp h).2
  have ty : y ∉ T := notMem_erase _ _
  have eq : insert x (insert y T) = S := by
    dsimp [T]
    rw [insert_erase hy',insert_erase hx]
  have st : ∀ z ∈ S, Equiv.swap x y z ∈ S := by
    intro z hz
    by_cases zx : z=x
    · simpa [zx] using hy
    by_cases zy : z=y
    · simpa [zy] using hx
    rwa [Equiv.swap_apply_of_ne_of_ne zx zy]
  have gi : Set.InjOn g ↑S := by
    intro i hi j hj e
    exact (Equiv.swap x y).injective (inj (st i hi) (st j hj) e)
  have same : ∀ z ∈ T, val g z = val f z := by
    intro z hz
    obtain ⟨zy,hz'⟩ := mem_erase.mp hz
    have zx := (mem_erase.mp hz').1
    simp [val,g,Equiv.swap_apply_of_ne_of_ne zx zy]
  have sw : ∀ i, wt G g T i = wt G f T i := by
    intro i
    exact sum_congr rfl fun z hz => by rw [same z hz]
  have se : energy G W g T = energy G W f T := by
    exact sum_congr rfl fun z hz => by rw [same z hz,sw]
  have s := opt g gi
  rw [← eq,energy_two G W g tx ty ne,energy_two G W f tx ty ne,se,sw,sw] at s
  have gx : val g x = val f y := by simp [val,g]
  have gy : val g y = val f x := by simp [val,g]
  rw [gx,gy,mul_comm (val f y) (val f x)] at s
  have l : val f x < val f y := Nat.pow_lt_pow_right (by decide : 1 < 2) lt
  by_contra! bad
  let A := W x + wt G f T x
  let B := W y + wt G f T y
  have b : B < A := bad
  have q := Nat.mul_lt_mul_of_pos_left b (show 0 < val f y - val f x by omega)
  rw [Nat.sub_mul,Nat.sub_mul] at q
  have l₁ := Nat.mul_le_mul_right A l.le
  have l₂ := Nat.mul_le_mul_right B l.le
  change energy G W f T + 2 * (val f x * B) + 2 * (val f y * A) + _ ≤
    energy G W f T + 2 * (val f y * B) + 2 * (val f x * A) + _ at s
  omega

lemma optimal_label (W : V → ℕ) {U : Finset V} (u : U.card = 8) :
    ∃ f : V → Fin 8, Set.InjOn f ↑U ∧ ∀ x ∈ U, ∀ y ∈ U, f x < f y →
      W x + wt G f ((U.erase x).erase y) x ≤ W y + wt G f ((U.erase x).erase y) y := by
  let e := Finset.equivFinOfCardEq u
  let f : V → Fin 8 := fun x => if h : x ∈ U then e ⟨x,h⟩ else 0
  have i : Set.InjOn f ↑U := by
    intro a ha b hb h
    dsimp [f] at h
    rw [dif_pos (show a ∈ U from ha),dif_pos (show b ∈ U from hb)] at h
    exact congrArg Subtype.val (e.injective h)
  obtain ⟨g,hg,hmax⟩ := exists_max_image
    (univ.filter (fun g : V → Fin 8 => Set.InjOn g ↑U))
    (fun g => energy G W g U) ⟨f,mem_filter.mpr ⟨mem_univ _,i⟩⟩
  have j := (mem_filter.mp hg).2
  exact ⟨g,j,fun _ hx _ hy lt =>
    energy_max_order G W (fun a ha => hmax a (mem_filter.mpr ⟨mem_univ _,ha⟩)) j hx hy lt⟩

def pack (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2^i

def indices (m : ℕ) : Finset ℕ := (range 12).filter (fun i => m.testBit i)

def pick {V : Type} [DecidableEq V] (e : ℕ → V) (m : ℕ) : Finset V := (indices m).image e

def rowCode (e : ℕ → V) (i : ℕ) : ℕ :=
  pack ((range 12).filter (fun j => G.Adj (e i) (e j)))

lemma bit_pack (S : Finset ℕ) (j : ℕ) : (pack S).testBit j = true ↔ j ∈ S := by
  induction S using Finset.strongInductionOn generalizing j with
  | _ S ih =>
    by_cases pos : S.Nonempty
    · obtain ⟨i,hi,le⟩ := exists_max_image S id pos
      have h := ih (S.erase i) (erase_ssubset hi)
      have small : pack (S.erase i) < 2^i := by
        apply Nat.lt_pow_two_of_testBit
        intro k ge
        apply Bool.eq_false_iff.mpr
        intro q
        obtain ⟨ne,hk⟩ := mem_erase.mp ((h k).mp q)
        have a : k ≤ i := le k hk
        omega
      have e : pack S = pack (S.erase i) ||| 2^i := by
        rw [Nat.or_two_pow_eq_add_of_lt small,add_comm]
        unfold pack
        exact (add_sum_erase _ _ hi).symm
      rw [e,Nat.testBit_or,Bool.or_eq_true,h,Nat.testBit_two_pow,decide_eq_true_eq,mem_erase]
      exact ⟨by rintro (a|rfl); exact a.2; exact hi,
        fun hj => if he : j=i then Or.inr he.symm else Or.inl ⟨he,hj⟩⟩
    · rw [not_nonempty_iff_eq_empty.mp pos]
      simp [pack]

lemma bit_row {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (e : ℕ → V) (i j : ℕ) :
    (rowCode G e i).testBit j = true ↔ j < 12 ∧ G.Adj (e i) (e j) := by
  rw [rowCode,bit_pack,mem_filter,mem_range]

lemma idx (m i : ℕ) : i ∈ indices m ↔ i < 12 ∧ m.testBit i = true := by
  rw [indices,mem_filter,mem_range]

lemma idx_range {n : ℕ} (le : n ≤ 12) : indices (2^n-1) = range n := by
  ext i
  rw [idx,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,mem_range]
  omega

lemma pick_card {V : Type} [DecidableEq V] {e : ℕ → V} (inj : Set.InjOn e ↑(range 12)) (m : ℕ) :
    (pick e m).card = (indices m).card :=
  card_image_of_injOn (inj.mono (show (indices m : Set ℕ) ⊆ ↑(range 12) from
    fun _ hi => (mem_filter.mp hi).1))

lemma idx_row {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (e : ℕ → V) (i m : ℕ) :
    indices (rowCode G e i &&& m) = (indices m).filter (fun j => G.Adj (e i) (e j)) := by
  ext j
  simp only [idx,Nat.testBit_and,Bool.and_eq_true,bit_row,mem_filter]
  tauto

lemma idx_deg {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} (inj : Set.InjOn e ↑(range 12)) (i m : ℕ) :
    (indices (rowCode G e i &&& m)).card = inside G (pick e m) (e i) := by
  rw [idx_row,inside,pick,sum_image]
  · rw [sum_boole,Nat.cast_id]
  · exact inj.mono (show (indices m : Set ℕ) ⊆ ↑(range 12) from fun _ hi => (mem_filter.mp hi).1)

lemma pack_row {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (e : ℕ → V) (i m : ℕ) :
    pack (indices (rowCode G e i &&& m)) = rowCode G e i &&& m := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [bit_pack,idx]
  simp only [Nat.testBit_and,Bool.and_eq_true,bit_row]
  tauto

lemma pick_degree_weight {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} (inj : Set.InjOn e ↑(range 12))
    {f : V → Fin 8} (inv : ∀ i < 8, (f (e i)).val = i) (i m : ℕ)
    (sub : indices m ⊆ range 8) :
    wt G f (pick e m) (e i) = rowCode G e i &&& m := by
  rw [← pack_row G e i m,idx_row,pack,sum_filter,wt,pick,sum_image]
  · apply sum_congr rfl
    intro j hj
    simp only [val,inv j (mem_range.mp (sub hj))]
  · exact inj.mono (show (indices m : Set ℕ) ⊆ ↑(range 12) from fun _ hi => (mem_filter.mp hi).1)

def avoid (i j : ℕ) : ℕ := (2^8-1) ^^^ (2^i ||| 2^j)

lemma irange : indices 255 = range 8 := idx_range (by decide : 8 ≤ 12)

lemma avoid_indices {i j : ℕ} (hi : i<8) (hj : j<8) :
    indices (avoid i j) = ((range 8).erase i).erase j := by
  ext k
  unfold avoid
  rw [idx,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow,
    Nat.testBit_two_pow,mem_erase,mem_erase,mem_range]
  by_cases a : k=i
  · subst k
    simp [hi]
  by_cases b : k=j
  · subst k
    simp [hj]
  simp [a,b,Ne.symm a,Ne.symm b]
  omega

lemma pick_inj {V : Type} [DecidableEq V] {e : ℕ → V} (inj : Set.InjOn e ↑(range 12))
    {i : ℕ} (hi : i<12) {m : ℕ} :
    e i ∈ pick e m ↔ i ∈ indices m := by
  refine ⟨fun h => ?_,fun h => mem_image_of_mem e h⟩
  obtain ⟨j,hj,he⟩ := mem_image.mp h
  exact (inj (mem_filter.mp hj).1 (mem_range.mpr hi) he) ▸ hj

lemma pick_avoid {V : Type} [DecidableEq V] {e : ℕ → V} (inj : Set.InjOn e ↑(range 12))
    {i j : ℕ} (hi : i<8) (hj : j<8) :
    pick e (avoid i j) = ((pick e 255).erase (e i)).erase (e j) := by
  unfold pick
  rw [irange,avoid_indices hi hj]
  ext x
  simp only [mem_image,mem_erase,mem_range]
  constructor
  · rintro ⟨k,⟨kj,ki,hk⟩,rfl⟩
    have lt : ∀ l, l<8 → l ∈ range 12 := fun l e => mem_range.mpr (by omega)
    exact ⟨fun eq => kj (inj (lt k hk) (lt j hj) eq),
      fun eq => ki (inj (lt k hk) (lt i hi) eq),k,hk,rfl⟩
  · rintro ⟨xj,xi,k,hk,rfl⟩
    exact ⟨k,⟨fun a => xj (congrArg e a),fun a => xi (congrArg e a),hk⟩,rfl⟩

def tally (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,m => tally f n m + if m.testBit n then f n else 0

def count6 (m : ℕ) : ℕ :=
  (5266721624626081916652898579601397356032429460333936579656 >>> ((m % 64)*3)) &&& 7

def pop (m : ℕ) := count6 m + count6 (m >>> 6)

lemma tally_sum (f : ℕ → ℕ) (n m : ℕ) :
    tally f n m = ∑ i ∈ (range n).filter (fun i => m.testBit i), f i := by
  rw [sum_filter]
  induction n with
  | zero => simp [tally]
  | succ n h => rw [tally,h,sum_range_succ]

lemma count6_correct : ∀ k : Fin 64, count6 k = tally (fun _ => 1) 6 k := by
  decide +kernel

lemma tally_mod (m : ℕ) : tally (fun _ => 1) 6 m = count6 m := by
  have q := count6_correct (⟨m%64,Nat.mod_lt _ (by decide)⟩ : Fin 64)
  change count6 (m%64) = tally _ 6 (m%64) at q
  have h : count6 (m%64) = count6 m := by simp [count6]
  rw [← h,q,tally_sum,tally_sum]
  apply sum_congr _ (fun i _ => rfl)
  ext i
  simp only [mem_filter,mem_range]
  rw [show (64:ℕ) = 2^6 by decide,Nat.testBit_mod_two_pow]
  simp

lemma pop_count (m : ℕ) : pop m = (indices m).card := by
  have h : tally (fun _ => 1) 12 m = (indices m).card := by
    rw [tally_sum,indices,sum_const,smul_eq_mul,mul_one]
  rw [← h,pop,← tally_mod,← tally_mod]
  simp only [tally,Nat.testBit_shiftRight,← add_assoc,add_zero]

def row (a i : ℕ) := (a >>> (12*i)) &&& (2^12-1)

def cnt (a m i : ℕ) := pop (row a i &&& m)

def mass (a m : ℕ) := tally (cnt a m) 12 m

def Below (a b : ℕ) : Prop := ∀ i : ℕ, a.testBit i = true → b.testBit i = true

lemma Below.and_right {a b : ℕ} (h : Below a b) (m : ℕ) :
    Below (a &&& m) (b &&& m) := by
  intro i
  simp only [Nat.testBit_and,Bool.and_eq_true]
  exact fun e => ⟨h i e.1,e.2⟩

lemma Below.le {a b : ℕ} (h : Below a b) : a ≤ b := Nat.le_of_testBit h

lemma Below.sub {a b : ℕ} (h : Below a b) : indices a ⊆ indices b := by
  intro i hi
  rw [idx] at hi ⊢
  exact ⟨hi.1,h i hi.2⟩

lemma Below.count {a b : ℕ} (h : Below a b) : pop a ≤ pop b := by
  rw [pop_count,pop_count]
  exact card_le_card h.sub

lemma row_bit (a i j : ℕ) : (row a i).testBit j = true ↔
    j<12 ∧ a.testBit (12*i+j) = true := by
  simp only [row,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq,and_comm]

def Fits (e : ℕ → V) (a b : ℕ) : Prop :=
  ∀ i < 12, Below (row a i) (rowCode G e i) ∧ Below (rowCode G e i) (row b i)

lemma fits_degrees {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} {a b : ℕ} (inj : Set.InjOn e ↑(range 12))
    (h : Fits G e a b) (m i : ℕ) (hi : i<12) :
    cnt a m i ≤ inside G (pick e m) (e i) ∧ inside G (pick e m) (e i) ≤ cnt b m i := by
  rw [← idx_deg G inj i m,← pop_count]
  exact ⟨((h i hi).1.and_right m).count,((h i hi).2.and_right m).count⟩

lemma fits_mass {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} {a b : ℕ} (inj : Set.InjOn e ↑(range 12))
    (h : Fits G e a b) (m : ℕ) :
    mass a m ≤ twice G (pick e m) ∧ twice G (pick e m) ≤ mass b m := by
  have q : twice G (pick e m) = ∑ i ∈ indices m, inside G (pick e m) (e i) := by
    unfold twice pick
    rw [sum_image]
    exact fun i hi j hj eq => inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 eq
  have w := fun i (hi : i ∈ indices m) => fits_degrees G inj h m i ((idx m i).mp hi).1
  rw [q,mass,mass,tally_sum,tally_sum]
  exact ⟨sum_le_sum fun i hi => (w i hi).1,sum_le_sum fun i hi => (w i hi).2⟩

def edgeMask (i j : ℕ) : ℕ := 2^(12*i+j) ||| 2^(12*j+i)

lemma mask_bit {i j r t : ℕ} (hi : i<12) (hj : j<12) (ht : t<12) :
    (edgeMask i j).testBit (12*r+t) = true ↔ r=i ∧ t=j ∨ r=j ∧ t=i := by
  simp only [edgeMask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
  omega

def strip (b m : ℕ) : ℕ := b ^^^ (b &&& m)

lemma strip_bit (b m i : ℕ) :
    (strip b m).testBit i = true ↔ b.testBit i = true ∧ ¬ m.testBit i = true := by
  unfold strip
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases b.testBit i <;> cases m.testBit i <;> decide

lemma fits_branch {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} {a b : ℕ} (h : Fits G e a b)
    {i j : ℕ} (hi : i<12) (hj : j<12) :
    Fits G e (a ||| edgeMask i j) b ∨ Fits G e a (strip b (edgeMask i j)) := by
  by_cases adj : G.Adj (e i) (e j)
  · left
    intro r hr
    refine ⟨?_,(h r hr).2⟩
    intro t ht
    rw [row_bit,Nat.testBit_or,Bool.or_eq_true] at ht
    rcases ht with ⟨u,w|w⟩
    · exact (h r hr).1 t ((row_bit _ _ _).mpr ⟨u,w⟩)
    rw [bit_row]
    refine ⟨u,?_⟩
    rcases (mask_bit hi hj u).mp w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact adj
    · exact adj.symm
  right
  intro r hr
  refine ⟨(h r hr).1,?_⟩
  intro t ht
  have u := (h r hr).2 t ht
  rw [bit_row] at ht
  rw [row_bit] at u
  rw [row_bit,strip_bit,mask_bit hi hj ht.1]
  refine ⟨ht.1,u.2,?_⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact adj ht.2
  exact adj ht.2.symm

def fullBoard := (2^144-1) ^^^ ((2^156-1)/8191)

lemma start_ok : (List.range 12).all (fun i =>
    (List.range 12).all (fun j => decide (i = j) || (row fullBoard i).testBit j)) = true := by
  decide +kernel

lemma fits_start {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (e : ℕ → V) : Fits G e 0 fullBoard := by
  intro i hi
  constructor
  · intro j hj
    simp [row] at hj
  · intro j hj
    obtain ⟨le,adj⟩ := (bit_row G e i j).mp hj
    have q := List.all_eq_true.mp (List.all_eq_true.mp start_ok i (List.mem_range.mpr hi)) j
      (List.mem_range.mpr le)
    obtain ij|y := (Bool.or_eq_true _ _).mp q
    · exact (adj.ne (congrArg e (of_decide_eq_true ij))).elim
    exact y

def readCode (chunks : ℕ → ℕ) (pos : ℕ) : ℕ :=
  (chunks (pos/256) >>> (24*(pos%256))) % 16777216

lemma pick_subtract {V : Type} [DecidableEq V] (e : ℕ → V) (inj : Set.InjOn e ↑(range 12)) (m n : ℕ) :
    pick e (strip m n) = pick e m \ pick e n := by
  have s : indices (strip m n) = indices m \ indices n := by
    ext i
    simp only [idx,strip_bit,mem_sdiff]
    tauto
  unfold pick
  rw [s]
  ext x
  constructor
  · rintro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨mi,ni⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ mi,?_⟩
    rintro h
    obtain ⟨j,hj,eq⟩ := mem_image.mp h
    exact ni ((inj (mem_filter.mp hj).1 (mem_filter.mp mi).1 eq) ▸ hj)
  · rintro hx
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨j,mem_sdiff.mpr ⟨hj,fun h => hn (mem_image_of_mem _ h)⟩,rfl⟩

def each (m : ℕ) (p : ℕ → Bool) : Bool :=
  (List.range 12).all (fun i => (!m.testBit i) || p i)

lemma each_true {m : ℕ} {p : ℕ → Bool} :
    each m p = true ↔ ∀ i ∈ indices m, p i = true := by
  simp only [each,List.all_eq_true,List.mem_range,idx,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · rintro h i ⟨hi,hj⟩
    exact (h i hi).resolve_left (by simp [hj])
  intro h i hi
  cases w : m.testBit i
  · exact Or.inl rfl
  exact Or.inr (h i ⟨hi,w⟩)

end Nineteen
namespace Nineteen
def mark (r : Fin 4 → V) (x : V) : ℕ :=
  (if G.Adj x (r 0) then 1 else 0) + (if G.Adj x (r 1) then 2 else 0) +
    (if G.Adj x (r 2) then 4 else 0) + (if G.Adj x (r 3) then 8 else 0)

def marks (U : Finset V) (r : Fin 4 → V) :=
  ∑ x ∈ U, 9^(15 - mark G r x)

structure Canon (U R : Finset V) (e : ℕ → V) (r : Fin 4 → V) : Prop where
  inj : Set.InjOn e ↑(range 12)
  main : pick e 255 = U
  more : ∀ i : Fin 4, e (8+i.val) = r i
  root : ∀ i : Fin 4, r i ∈ R
  peak : ∀ i j : Fin 4, marks G U (r ∘ Equiv.swap i j) ≤ marks G U r
  order : ∀ i j : ℕ, i < j → j < 8 →
    256*mark G r (e i) + (rowCode G e i &&& avoid i j) ≤
    256*mark G r (e j) + (rowCode G e j &&& avoid i j)

lemma canon_exists {U R : Finset V} (u : U.card = 8) (rc : R.card = 4)
    (dis : Disjoint U R) : ∃ e r, Canon G U R e r := by
  let ρ := (Finset.equivFinOfCardEq rc).symm
  let rs := (univ : Finset (Fin 4 → V)).filter (fun r => Function.Injective r ∧ ∀ i, r i ∈ R)
  have ex : rs.Nonempty :=
    ⟨fun i => (ρ i).val,mem_filter.mpr ⟨mem_univ _,
      fun _ _ h => ρ.injective (Subtype.ext h),fun i => (ρ i).property⟩⟩
  obtain ⟨r,hr,optR⟩ := exists_max_image rs (marks G U) ex
  obtain ⟨ri,rr⟩ := (mem_filter.mp hr).2
  obtain ⟨f,inj,opt⟩ := optimal_label G (fun x => 256*mark G r x) u
  have sur : U.image f = univ := eq_univ_of_card _
    (by rw [card_image_of_injOn inj,u,Fintype.card_fin])
  have ev : ∀ i : ℕ, ∃ z : V, i<8 → z ∈ U ∧ (f z).val = i := by
    intro i
    by_cases h : i<8
    · obtain ⟨z,hz,eq⟩ := mem_image.mp (show (⟨i,h⟩ : Fin 8) ∈ U.image f by rw [sur];simp)
      exact ⟨z,fun _ => ⟨hz,congrArg Fin.val eq⟩⟩
    exact ⟨r 0,fun w => (h w).elim⟩
  choose g hg using ev
  let e := fun i => if i<8 then g i else r ⟨(i-8)%4,by omega⟩
  have h : ∀ i < 8, e i ∈ U ∧ (f (e i)).val = i := by
    intro i hi
    simpa [e,hi] using hg i hi
  have m : ∀ i : Fin 4, e (8+i.val) = r i := by
    intro i
    unfold e
    rw [if_neg (by omega)]
    apply congrArg r
    apply Fin.ext
    dsimp
    omega
  have t : ∀ i, 8 ≤ i → i<12 → ∃ j : Fin 4, i = 8+j.val ∧ e i = r j := by
    intro i lo hi
    let j : Fin 4 := ⟨i-8,by omega⟩
    have a : i = 8+j.val := by unfold j;dsimp;omega
    exact ⟨j,a,by rw [a,m]⟩
  have ie : Set.InjOn e ↑(range 12) := by
    intro i hi j hj eq
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    by_cases l : i<8
    · by_cases k : j<8
      · exact (h i l).2.symm.trans ((congrArg (fun z => (f z).val) eq).trans (h j k).2)
      obtain ⟨v,_,z⟩ := t j (by omega) b
      exact (disjoint_left.mp dis (h i l).1 ((eq.trans z).symm ▸ rr v)).elim
    obtain ⟨w,aw,q⟩ := t i (by omega) a
    by_cases k : j<8
    · exact (disjoint_left.mp dis (h j k).1 ((eq.symm.trans q).symm ▸ rr w)).elim
    obtain ⟨v,av,z⟩ := t j (by omega) b
    have wv := ri (q.symm.trans (eq.trans z))
    rw [aw,av,wv]
  have p : pick e 255 = U := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      rw [irange] at hi
      exact (h i (mem_range.mp hi)).1
    rw [pick_card ie,irange,card_range,u]
  refine ⟨e,r,ie,p,m,rr,fun i j => optR _ (mem_filter.mpr ⟨mem_univ _,
    ri.comp (Equiv.swap i j).injective,fun _ => rr _⟩),?_⟩
  intro i j ij hj
  have hi := ij.trans hj
  have l : f (e i) < f (e j) := by
    change (f (e i)).val < (f (e j)).val
    rw [(h i hi).2,(h j hj).2]
    exact ij
  have z := opt _ (h i hi).1 _ (h j hj).1 l
  have a := pick_avoid ie hi hj
  rw [p] at a
  have sub : indices (avoid i j) ⊆ range 8 := by
    rw [avoid_indices hi hj]
    exact (erase_subset _ _).trans (erase_subset _ _)
  have w := pick_degree_weight G ie (f:=f) (fun k hk => (h k hk).2)
  rw [← a,w i _ sub,w j _ sub] at z
  exact z

end Nineteen
namespace Nineteen
structure State (A J : Finset V) (e : ℕ → V) (r : Fin 4 → V) : Prop
    extends Canon G (J \ roots G J) (roots G J) e r where
  regular : Eight G
  none : ¬ ∃ part : V → Bool, IsInternal G part
  n : Fintype.card V = 19
  b : LevelBounds G A
  s : Level G A J 2
  ed : twice G A = 48

variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V}
lemma high (p : State G A J e r) {i : ℕ} (lo : 8 ≤ i) (hi : i < 12) :
    e i ∈ roots G J := by
  let j : Fin 4 := ⟨i-8,by omega⟩
  have a : i = 8+j.val := by dsimp [j];omega
  rw [a,p.more]
  exact p.root _

lemma low (p : State G A J e r) {i : ℕ} (hi : i < 8) :
    e i ∈ J \ roots G J := by
  rw [← p.main,pick_inj p.inj (by omega : i<12),irange,mem_range]
  exact hi

lemma main_j (p : State G A J e r) : pick e 4095 = J := by
  have m : indices 4095 = range 12 := idx_range (by decide : 12 ≤ 12)
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [m,mem_range] at hi
    by_cases k : i<8
    · exact (mem_sdiff.mp (low G p k)).1
    exact (mem_filter.mp (high G p (by omega) hi)).1
  have := p.n
  have := p.b.ord
  have := p.s.size
  rw [pick_card p.inj,m,card_range]
  omega

lemma main_r (p : State G A J e r) : pick e 3840 = roots G J := by
  have q := pick_subtract e p.inj 4095 255
  rw [main_j G p,p.main,Finset.sdiff_sdiff_eq_self (show roots G J ⊆ J from filter_subset _ _)] at q
  exact q

lemma deg_lo (p : State G A J e r) {i : ℕ} (hi : i<8) : inside G J (e i) = 6 :=
  (four19 G p.regular p.none p.n p.b p.s p.ed).2 _ (low G p hi)

lemma deg_all (p : State G A J e r) {i : ℕ} (hi : i<12) :
    inside G J (e i) = if i < 8 then 6 else 5 := by
  split
  · exact deg_lo G p ‹_›
  · exact (mem_filter.mp (high G p (by omega) hi)).2

lemma deg_high (p : State G A J e r) {i : ℕ} (lo : 8 ≤ i) (hi : i<12) :
    inside G (pick e 255) (e i) = 5 := by
  have q := high G p lo hi
  have no : inside G (roots G J) (e i) = 0 := Nat.eq_zero_of_not_pos (fun t => by
    obtain ⟨x,hx,ix⟩ := (inside_pos G).mp t
    exact level_indep G p.b p.s (by decide) q hx ix)
  have d := inside_split G (show roots G J ⊆ J from filter_subset _ _) (e i)
  rw [p.main,← Nat.add_zero (inside G (J \ roots G J) (e i)),← no,← d]
  exact (mem_filter.mp q).2

lemma no_diamond (p : State G A J e r) {D : Finset V}
    (dj : D ⊆ J) (dc : D.card = 5) (dt : 18 ≤ twice G D)
    {x : V} (xr : x ∈ roots G J) (xd : x ∈ D) (xs : 4 ≤ inside G D x) : False := by
  have c : ∀ y ∈ D.erase x, inside G J y ≤ 6 := by
    intro y hy
    have yj := dj (mem_of_mem_erase hy)
    by_cases m : y ∈ roots G J
    · exact le_trans (mem_filter.mp m).2.le (by decide)
    exact ((four19 G p.regular p.none p.n p.b p.s p.ed).2 _ (mem_sdiff.mpr ⟨yj,m⟩)).le
  have a : across G D J ≤ 29 := by
    have t := ten_sum c
    have q := sum_erase_add D (inside G J) xd
    rw [card_erase_of_mem xd] at t
    rw [(mem_filter.mp xr).2] at q
    unfold across
    omega
  have n := p.n
  have ord := p.b.ord
  have m := p.s.size
  have z := p.s.edges
  have v := p.ed
  have q := twice_diff G dj
  have w := degree_count G p.regular (J \ D)
  have t := degree_count G p.regular (J \ D)ᶜ
  rw [cut_symm] at t
  have rj := card_sdiff_of_subset dj
  have sc : (J \ D)ᶜ.card = A.card+2 := by rw [card_compl];omega
  have top := p.b.top 2 (by decide) _ sc
  have new : Level G A (J \ D)ᶜ 2 := ⟨sc,by omega⟩
  have g := inside_split G dj x
  have y := inside_add G p.regular x (J \ D)
  have old := (mem_filter.mp xr).2
  have newdeg : 7 ≤ inside G (J \ D)ᶜ x := by omega
  have sub : x ∈ (J \ D)ᶜ := mem_compl.mpr (fun h => (mem_sdiff.mp h).2 xd)
  have notr : x ∉ roots G (J \ D)ᶜ := fun h => by have := (mem_filter.mp h).2;omega
  have := (four19 G p.regular p.none n p.b new v).2 x (mem_sdiff.mpr ⟨sub,notr⟩)
  omega

end Nineteen
namespace Nineteen
variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V} {a b : ℕ}
lemma pick_core (p : State G A J e r) (h : Fits G e a b) {m : ℕ}
    (mc : pop m = 4)
    (t : each (strip 4095 m) (fun i =>
      decide (4 ≤ cnt a (strip 4095 m) i ∨ cnt b m i + 4 ≤ if i<8 then 6 else 5)) = true) :
    False := by
  let D := pick e m
  have dj : D ⊆ J := by
    rw [← main_j G p]
    exact image_mono e (show indices m ⊆ indices 4095 by
      rw [show indices 4095 = range 12 from idx_range (by decide : 12 ≤ 12)]
      exact filter_subset _ _)
  have dc : D.card = 4 := by rw [pop_count] at mc;exact (pick_card p.inj _).trans mc
  have n := p.n
  have := p.s.size
  have := p.b.ord
  have sz : (J \ D).card = 8 := by rw [card_sdiff_of_subset dj];omega
  have q := pick_subtract e p.inj 4095 m
  rw [main_j G p] at q
  have c : Core G (J \ D) := by
    refine ⟨card_pos.mp (by omega),?_⟩
    intro z hz
    rw [← show pick e (strip 4095 m) = J \ D from q] at hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have l := (idx _ _).mp hi |>.1
    rcases of_decide_eq_true (each_true.mp t i hi) with s|s
    · have v := (fits_degrees G p.inj h (strip 4095 m) i l).1
      rw [q] at v
      exact s.trans v
    have d := (fits_degrees G p.inj h m i l).2
    have g := inside_split G dj (e i)
    rw [deg_all G p l] at g
    change inside G D (e i) ≤ _ at d
    omega
  have cap := core_cap G p.regular p.none (J \ D) ⟨_,Subset.rfl,c⟩ (by rw [card_compl];omega)
  have le : (J \ D).card*4 ≤ twice G (J \ D) := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum c.2
  omega

lemma pick_diamond (p : State G A J e r) (h : Fits G e a b) {m i : ℕ}
    (lo : 8 ≤ i) (hi : i<12) (mi : m.testBit i = true)
    (mc : pop m = 5) (deg : 4 ≤ cnt a m i) (t : 18 ≤ mass a m) : False := by
  have dj : pick e m ⊆ J := by
    rw [← main_j G p]
    exact image_mono e (show indices m ⊆ indices 4095 by
      rw [show indices 4095 = range 12 from idx_range (by decide : 12 ≤ 12)]
      exact filter_subset _ _)
  exact no_diamond G p dj ((pick_card p.inj _).trans ((pop_count m).symm.trans mc))
    (t.trans (fits_mass G p.inj h _).1) (high G p lo hi) ((pick_inj p.inj hi).mpr
      ((idx _ _).mpr ⟨hi,mi⟩)) (deg.trans (fits_degrees G p.inj h _ _ hi).1)

lemma known {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} {a b : ℕ} (h : Fits G e a b) {i j : ℕ} (hi : i<12)
    (k : (row a i).testBit j = true) : G.Adj (e i) (e j) :=
  ((bit_row G e i j).mp ((h i hi).1 j k)).2

lemma possible {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} {a b : ℕ} (h : Fits G e a b) {i j : ℕ} (hi : i<12) (hj : j<12)
    (k : G.Adj (e i) (e j)) : (row b i).testBit j = true :=
  (h i hi).2 j ((bit_row G e i j).mpr ⟨hj,k⟩)

lemma pick_pair (p : State G A J e r) (h : Fits G e a b) {x i j : ℕ}
    (hx : x<8) (li : 8 ≤ i) (hi : i<12) (lj : 8 ≤ j) (hj : j<12) (ne : i ≠ j)
    (xi : (row a x).testBit i = true) (xj : (row a x).testBit j = true)
    (no : row b x &&& row b i &&& row b j &&& 255 = 0) : False := by
  have hx' : x<12 := by omega
  obtain ⟨z,zj,dz,iz,jz,xz⟩ := common_light G p.regular p.none (by have := p.n;omega)
    p.b p.s (high G p li hi) (high G p lj hj)
    (fun eq => ne (p.inj (mem_range.mpr hi) (mem_range.mpr hj) eq))
    (mem_sdiff.mp (low G p hx)).1 (deg_lo G p hx)
    (known G h hx' xi).symm (known G h hx' xj).symm
  have zL : z ∈ J \ roots G J := mem_sdiff.mpr ⟨zj,fun hz => by
    have := (mem_filter.mp hz).2
    omega⟩
  rw [← p.main] at zL
  obtain ⟨t,ht,rfl⟩ := mem_image.mp zL
  obtain ⟨lt,tb⟩ := (idx _ _).mp ht
  have q := congrArg (fun w : ℕ => w.testBit t) no
  simp only [Nat.testBit_and,possible G h hx' lt xz,possible G h hi lt iz,
    possible G h hj lt jz,tb,Nat.zero_testBit] at q
  exact Bool.noConfusion q

lemma pick_tri (p : State G A J e r) (h : Fits G e a b) {x y i : ℕ}
    (hx : x<8) (hy : y<8) (li : 8 ≤ i) (hi : i<12)
    (xi : (row a x).testBit i = true) (yi : (row a y).testBit i = true)
    (xy : (row a x).testBit y = true)
    (no : row b x &&& row b y &&& (row b i ||| strip 3840 (2^i)) = 0) : False := by
  have hx' : x<12 := by omega
  have hy' : y<12 := by omega
  have ir := high G p li hi
  have ij := (mem_filter.mp ir).1
  have xx := light_root G ij (mem_sdiff.mp (low G p hx)).1 (deg_lo G p hx) (known G h hx' xi).symm
  have yy := light_root G ij (mem_sdiff.mp (low G p hy)).1 (deg_lo G p hy) (known G h hy' yi).symm
  have u := down_level G p.s ir
  have hm : Densest G A := p.b.top 0 (by decide)
  have := p.b.ord
  have := p.n
  obtain ⟨z,zu,dz,xz,yz⟩ := low_triangle G p.regular p.none hm (by omega)
    (by rw [card_compl];omega) u.size u.edges (Level.strong_deg G p.b u (by decide))
    (mem_filter.mp xx).1 (mem_filter.mp yy).1 (mem_filter.mp xx).2 (mem_filter.mp yy).2 (known G h hx' xy)
  obtain ⟨zi,zj⟩ := mem_erase.mp zu
  rw [← main_j G p] at zj
  obtain ⟨t,ht,rfl⟩ := mem_image.mp zj
  have lt := ((idx _ _).mp ht).1
  have tb : (row b i ||| strip 3840 (2^i)).testBit t = true := by
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases a : G.Adj (e i) (e t)
    · exact Or.inl (possible G h hi lt a)
    have k := inside_erase G ij (e t)
    rw [if_neg a] at k
    have m : e t ∈ roots G J := mem_filter.mpr ⟨mem_of_mem_erase zu,by omega⟩
    rw [← main_r G p] at m
    have bt := ((idx _ _).mp ((pick_inj p.inj lt).mp m)).2
    have it : i ≠ t := fun h => zi (congrArg e h.symm)
    right
    rw [strip_bit,Nat.testBit_two_pow,decide_eq_true_eq]
    exact ⟨bt,it⟩
  have q := congrArg (fun w : ℕ => w.testBit t) no
  simp only [Nat.testBit_and,possible G h hx' lt xz,possible G h hy' lt yz,tb,Nat.zero_testBit] at q
  exact Bool.noConfusion q

end Nineteen
namespace Nineteen
variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V} {a b : ℕ}
def tag (w : ℕ) (s : Fin 4 → Fin 4) : ℕ :=
  (if w.testBit (8+(s 0).val) then 1 else 0) +
  (if w.testBit (8+(s 1).val) then 2 else 0) +
  (if w.testBit (8+(s 2).val) then 4 else 0) +
  (if w.testBit (8+(s 3).val) then 8 else 0)

lemma tag_mono {u v : ℕ} (h : Below u v) (s : Fin 4 → Fin 4) : tag u s ≤ tag v s := by
  have l : ∀ i : Fin 4, ∀ n : ℕ,
      (if u.testBit (8+(s i).val) then n else 0) ≤
      (if v.testBit (8+(s i).val) then n else 0) := by
    intro i n
    split
    · rw [if_pos (h _ ‹_›)]
    exact Nat.zero_le _
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (l _ _) (l _ _)) (l _ _)) (l _ _)

lemma tag_eq (p : State G A J e r) (i : ℕ) (s : Fin 4 → Fin 4) :
    tag (rowCode G e i) s = mark G (r ∘ s) (e i) := by
  have l : ∀ j : Fin 4, (rowCode G e i).testBit (8+j.val) = true ↔ G.Adj (e i) (r j) := by
    intro j
    rw [bit_row,p.more,and_iff_right (by omega)]
  simp only [tag,mark,l,Function.comp_apply]

def price (a : ℕ) (s : Fin 4 → Fin 4) := tally (fun i => 9^(15 - tag (row a i) s)) 8 255

lemma price_bound (p : State G A J e r) (h : Fits G e a b) (s : Fin 4 → Fin 4) :
    price b s ≤ marks G (J \ roots G J) (r ∘ s) ∧
    marks G (J \ roots G J) (r ∘ s) ≤ price a s := by
  have q : (range 8).filter (fun i => (255:ℕ).testBit i) = indices 255 := by decide
  rw [price,price,tally_sum,tally_sum,q,← p.main,marks,pick,sum_image]
  · constructor
    · apply sum_le_sum
      intro i hi
      rw [← tag_eq G p]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (tag_mono (h i ((idx _ _).mp hi).1).2 _) _)
    apply sum_le_sum
    intro i hi
    rw [← tag_eq G p]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (tag_mono (h i ((idx _ _).mp hi).1).1 _) _)
  exact p.inj.mono (show (indices 255 : Set ℕ) ⊆ ↑(range 12) from fun _ hi => (mem_filter.mp hi).1)

lemma swap_bound (p : State G A J e r) (h : Fits G e a b) (i j : Fin 4) :
    price b (Equiv.swap i j) ≤ price a id :=
  (price_bound G p h _).1.trans ((p.peak i j).trans (price_bound G p h id).2)

lemma order_bound (p : State G A J e r) (h : Fits G e a b) {i j : ℕ} (ij : i < j) (hj : j<8) :
    256*tag (row a i) id + (row a i &&& avoid i j) ≤
    256*tag (row b j) id + (row b j &&& avoid i j) := by
  have l := (h i (by omega)).1
  have u := (h j (by omega)).2
  have d := tag_mono l id
  have f := tag_mono u id
  rw [tag_eq G p] at d f
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ d) (l.and_right _).le).trans
    ((p.order i j ij hj).trans (Nat.add_le_add (Nat.mul_le_mul_left _ f) (u.and_right _).le))

end Nineteen
namespace Nineteen
def conflict (a b op z : ℕ) : Bool :=
  let x := z % 12
  let y := z / 12 % 12
  let i := z / 144
  if op = 144 then decide (x<8 ∧ (6 < cnt a 4095 x ∨ cnt b 4095 x < 6))
  else if op = 145 then decide (x<y ∧ y<8 ∧
    256*tag (row b y) id + (row b y &&& avoid x y) <
    256*tag (row a x) id + (row a x &&& avoid x y))
  else if op = 146 then decide (8 ≤ x ∧ (5 < cnt a 255 x ∨ cnt b 255 x < 5))
  else if op = 147 then decide (x<8 ∧ 4 ≤ cnt a 3840 x)
  else if op = 148 then decide (price a id < price b
    (Equiv.swap (⟨x%4,by omega⟩ : Fin 4) ⟨y%4,by omega⟩))
  else if op = 149 then decide (x<8 ∧ 8 ≤ y ∧ 8 ≤ i ∧ i<12 ∧ y ≠ i ∧
    (row a x).testBit y = true ∧ (row a x).testBit i = true ∧
    row b x &&& row b y &&& row b i &&& 255 = 0)
  else if op = 150 then decide (x<8 ∧ y<8 ∧ 8 ≤ i ∧ i<12 ∧
    (row a x).testBit i = true ∧ (row a y).testBit i = true ∧ (row a x).testBit y = true ∧
    row b x &&& row b y &&& (row b i ||| strip 3840 (2^i)) = 0)
  else if op = 151 then
    let m := z/12
    decide (8 ≤ x ∧ m.testBit x = true ∧ pop m = 5 ∧ 4 ≤ cnt a m x ∧ 18 ≤ mass a m)
  else if op = 152 then (pop z == 4) && each (strip 4095 z) (fun j =>
    decide (4 ≤ cnt a (strip 4095 z) j ∨ cnt b z j + 4 ≤ if j<8 then 6 else 5))
  else decide (8 ≤ x ∧ 8 ≤ y ∧ (row a x).testBit y = true)

variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V} {a b : ℕ}
lemma conflict_false (p : State G A J e r) (h : Fits G e a b) {op z : ℕ}
    (v : conflict a b op z = true) : False := by
  have lx : z%12<12 := by omega
  have ly : z/12%12<12 := by omega
  unfold conflict at v
  dsimp only at v
  split at v
  · obtain ⟨t,u⟩ := of_decide_eq_true v
    have d := fits_degrees G p.inj h 4095 _ lx
    rw [main_j G p,deg_lo G p t] at d
    omega
  split at v
  · obtain ⟨xy,t,u⟩ := of_decide_eq_true v
    exact u.not_ge (order_bound G p h xy t)
  split at v
  · obtain ⟨t,u⟩ := of_decide_eq_true v
    have d := fits_degrees G p.inj h 255 _ lx
    rw [deg_high G p t lx] at d
    omega
  split at v
  · obtain ⟨t,u⟩ := of_decide_eq_true v
    have d := fits_degrees G p.inj h 3840 _ lx
    rw [main_r G p] at d
    have := cap19 G p.regular p.none p.n p.b p.s p.ed
      (mem_sdiff.mp (low G p t)).1 (deg_lo G p t)
    omega
  split at v
  · exact (of_decide_eq_true v).not_ge (swap_bound G p h _ _)
  split at v
  · obtain ⟨t,l,j,k,d,u,w,m⟩ := of_decide_eq_true v
    exact pick_pair G p h t l ly j k d u w m
  split at v
  · obtain ⟨t,l,j,k,d,u,w,m⟩ := of_decide_eq_true v
    exact pick_tri G p h t l j k d u w m
  split at v
  · obtain ⟨t,l,j,k,d⟩ := of_decide_eq_true v
    exact pick_diamond G p h t lx l j k d
  split at v
  · obtain ⟨u,w⟩ := Bool.and_eq_true_iff.mp v
    exact pick_core G p h (eq_of_beq u) w
  obtain ⟨u,w,t⟩ := of_decide_eq_true v
  exact level_indep G p.b p.s (by decide) (high G p u lx) (high G p w ly) (known G h lx t)

end Nineteen
namespace Nineteen
def scan (tape : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => false
  | fuel+1,pos,a,b =>
    let code := tape pos
    let op := code % 256
    let z := code / 256
    if op < 144 then
      let m := edgeMask (op / 12) (op % 12)
      scan tape fuel (pos+1) (a ||| m) b &&
        scan tape fuel (pos+z) a (strip b m)
    else conflict a b op z

lemma scan_sound {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V} (p : State G A J e r)
    {tape : ℕ → ℕ} {fuel pos a b : ℕ} (fits : Fits G e a b)
    (verified : scan tape fuel pos a b = true) : False := by
  induction fuel generalizing pos a b with
  | zero => simp [scan] at verified
  | succ fuel ih =>
    rw [scan] at verified
    dsimp only at verified
    split at verified
    · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp verified
      rcases fits_branch G fits (show (tape pos % 256)/12 < 12 by omega)
        (show (tape pos % 256)%12 < 12 by omega) with f|f
      · exact ih f l
      exact ih f r
    exact conflict_false G p fits verified

def Branch (a b : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V},
       State G A J e r → Fits G e a b → False

lemma joinBranch (a b i j : ℕ) (hi : i<12) (hj : j<12)
    (l : Branch (a ||| edgeMask i j) b) (r : Branch a (strip b (edgeMask i j))) :
    Branch a b := by
  intro V _ _ G _ A J e ρ p f
  rcases fits_branch G f hi hj with q|q
  · exact l G p q
  exact r G p q

lemma checkedBranch (a b : ℕ) (tape : ℕ → ℕ)
    (q : scan (readCode tape) 67 0 a b = true) : Branch a b := by
  intro V _ _ G _ A J e ρ p f
  exact scan_sound G p f q

lemma finish (v : Branch 0 fullBoard)
    (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 19) {A J : Finset V} (b : LevelBounds G A)
    (s : Level G A J 2) (ed : twice G A = 48) : False := by
  have rc := (four19 G h hn n b s ed).1
  have sub : roots G J ⊆ J := filter_subset _ _
  have c : (J \ roots G J).card = 8 := by
    have := b.ord
    have := s.size
    rw [card_sdiff_of_subset sub];omega
  obtain ⟨e,r,p⟩ := canon_exists G c rc (disjoint_left.mpr (fun _ t => (mem_sdiff.mp t).2))
  exact v G (show State G A J e r from ⟨p,h,hn,n,b,s,ed⟩) (fits_start G e)

end Nineteen
namespace Nineteen
def bitsblock_1 (_j : ℕ) : ℕ := 0x7499

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_1 : PLift (Branch 0x100200000000000000000000000000 0x7ffbffdffefff7ffbffdffefff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_1 (by decide +kernel)⟩

def bitsblock_3 (_j : ℕ) : ℕ := 0x8099

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_3 : PLift (Branch 0x100000400000000000000000000000000 0x7ffbffcffcfff7ffbffdffefff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_3 (by decide +kernel)⟩

def bitsblock_5 (_j : ℕ) : ℕ := 0x8c99

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5 : PLift (Branch 0x100000000800000000000000000000000000 0x7ffaffcff8fff7ffbffdffefff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_5 (by decide +kernel)⟩

def bitsblock_7 (_j : ℕ) : ℕ := 0x8199

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_7 : PLift (Branch 0x200400000000000000000000000000000 0x6ffaffcff0fff7ffbffdffefff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_7 (by decide +kernel)⟩

def bitsblock_9 (_j : ℕ) : ℕ := 0x8d99

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_9 : PLift (Branch 0x200000800000000000000000000000000000 0x6ff8ff8ff0fff7ffbffdffefff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_9 (by decide +kernel)⟩

def bitsblock_11 (_j : ℕ) : ℕ := 0x8e99

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_11 : PLift (Branch 0x400800000000000000000000000000000000 0x4ff8ff0ff0fff7ffbffdffefff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_11 (by decide +kernel)⟩

def bitsblock_18 (_j : ℕ) : ℕ := 0xb92

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_18 : PLift (Branch 0xfc000000000800800800800800800000000 0xff0ff0ff0fff7ffbffdffefff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_18 (by decide +kernel)⟩

def bitsblock_20 (_j : ℕ) : ℕ := 0x1991

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_20 : PLift (Branch 0xfa000000000800800800800800000800000 0xfb0ff0ff0fff7ffbffdffefff77fbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_20 (by decide +kernel)⟩

def bitsblock_22 (_j : ℕ) : ℕ := 0xc91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_22 : PLift (Branch 0xf9000000000800800800800800000000800 0xf90ff0ff0fff7ffbffdffefff77fb7fdffe) :=
  ⟨checkedBranch _ _ bitsblock_22 (by decide +kernel)⟩

def bitsblock_29 (_j : ℕ) : ℕ := 0xa92

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_29 : PLift (Branch 0xf80fc000000c00c00c00c00c00400000000 0xf80ff0ff0fff7ffbffdffefff77fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_29 (by decide +kernel)⟩

def bitsblock_31 (_j : ℕ) : ℕ := 0x1991

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_31 : PLift (Branch 0xf80fa000000c00c00c00c00c00000400000 0xf80fb0ff0fff7ffbffdffefff73fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_31 (by decide +kernel)⟩

def bitsblock_33 (_j : ℕ) : ℕ := 0xc91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_33 : PLift (Branch 0xf80f9000000c00c00c00c00c00000000400 0xf80f90ff0fff7ffbffdffefff73fb3fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_33 (by decide +kernel)⟩

def bitsblock_37 (j : ℕ) : ℕ := (if j < 3 then (if j < 1 then 0x339100023f004d91000240001001001202001403001604000590054d9600023d054e9600059000023d00043e00339100023f004d91000240000c0500069000024800264900284a00339100024b000690000290000290057195000290000590054d9600023d0005900001900603950d709700023300041000063c054d9600023d000a3f06039500049000023300043500121800141900161b00181c054e9606039500029005719500029000049000019004b0960cbc9700022400040f000630001991000231000a18000c19000e1b00019000019000009000009004b2960cbc9700022600040300060c00080e000a0f00049000023000049000023100103200202800059000023c00243d054e9600059000023d00043f004d91000240002c1d004648055996000249055a9600069000024900044a000290000290057195000290000590054d9600023d00339100023f060395000490000233000435000a18000c19000e1b00101c054e960000900000900000900000900603950002900d64970002260d4c970002310d6497000232000833000a01000c02000e0300100400059000023c00143d00339100023f054e9600059000023d00059000023f000640001e1d00069000024805599600024900069000024a00364b00844c0006900002900002900571950002900005900001900001900d709700020f00041000063c054d9600023d000a18000c19000e1b00101c004d9100023e00339100023f004d91000240001848001991000249005a9100024a00339100024b005a9100024c00224d00199100025500079000025600339100025700079000025800dc5900f25a00f607052808052a14052c20052e2c05303800059300024400069300025000079300025c000992000209053a15053e2100339100022d000992000c9100020900199100021500089200049300023800059300024400069300025000079300025c000c91000209000992000215000e2100089200049300023800059300024400069300025000079300025c000c9100020900199100021500099200022100102d002439 else (if j < 2 then 0x22500039000022900039000022b000819000a1b000c1d000e1f0d4c9700023100049000023200143306039500049000023300043506039500049000023300049000023500063700069000024900069000024a00069000024b00264c005a9100029005669600079000025500339100025700079000025800081f00059000023d00059000023e00059000023f00059000024000124300069000024900069000024a00069000024b00069000024c001c4d00864f008a01061395004d91000259000690061195001991055996001991000255000456003391000257001991000790000256000790000257000658000e59001049000190000190000190000190061195054d9600059000023e00059000023f000590000240000843000a0e000c0f000e10001011061195001991000790000256003391000257000790000258000859000a13000690000249001e4a06039500019000019000019000019000339100049000023700040e000610000811000a130003900002250d649700022600102806039500039000022800042900339100022b00069000024900069000024a001c4b0603950001900001900001900001900498960cbc9700022600039000022900039000022b00080e000a0f000c11000e130004900002310d649700023200143306039500049000023300043506039500049000023300049000023500063700069000024900069000024a00069000024b00264c005a9100019005659600079000025600339100025700079000025800081300059000023d00059000023e00059000023f00059000024000124300069000024900069000024a00069000024b00069000024c001c4d008e4f00009000020100940201200301c204028005032806061395004d91000259000790001991000255061195005a9100024d000790000255000656003391000257061195005a9100024d001991000255000790000256000790000257000a58000690055996000249055a96000090000090000090000090000590054e960603950004900d4c970002310d649700023200063300083d000a3e else 0x23f00059000024000264300069000024900069000024a00069000024b00069000024c00304d00b44f00b80100ba0200bc03000090000090061395004d91000259000690061195001991055996001991000255000456003391000257001991000790000256000790000257000658000e59001049061195055a96000390000390000390000590054d9600023d00029000021d000625000826000a2800339100023f004d91000240000790000255001256003391000257055a96000790000256000790000257000658001c5900069000024900204a061195003391000590054d9600023d054e9600059000023d00043e00029006039500049000023300041c054d9600023d00059000023e000a3f004d91000240001991000255000790000256003391000257001a58001c5900069000024900069000024a00224b06039504b09600049000023100049000023200063306039500049000023300043506039500049000023300049000023500063700069000024900069000024a00069000024b00184c005a91000390000390000390000790056596000255056696000790000255000456000825000a26000c28003391000257000390000290000490000232000428056596000255000790000256000790000257000c5800059000023d00059000023e00059000023f00059000024000244300069000024900069000024a00069000024b00069000024c002e4d009a4f009e0100a002000090061395004d91000259000690001991061195055996001991000255003391000257000790000258000859000a1f000c49061195055a96000590054d9600023d22b99700023e00339100023f004d91000240000790000255000c56003391000257055a96000790000256000790000257000658001659000690000249001a4a06039500029000029000029005719500339100049000023700041900061c00081d000a1f0d4c9700022500039000022600102806039500039000022800042900339100022b00069000024900069000024a001c4b060395000290000290000290057195048c960cbc97)) else (if j < 4 then 0x611950007900019910002550001900001900d4c9700020f000411000790000255000856003391000257000e430d4c970002310d649700023200143306039500049000023300043506039500049000023300049000023500063700069000024900069000024a00069000024b00264c005a9100079000199100025505669622b99700023e00339100023f004d91000240000790000255000a56003391000257000590054d9600023d004d9100023e004d9100023f3b4a9700024000199100025500079000025600079000025700105800205900069000024900069000024a00069000024b00069000024c002a4d009c4f00a00100a20200a40300a604000090000090000090061395004d91000259000690061195001991055996001991000255000456003391000257001991000790000256000790000257000658000e59001049061195055a960603950004900004900498960d1c970002190d649700021b00029000021d000831000a32000c33004d91000240000790000255001256003391000257055a96000790000256000790000257000658001c5900069000024900204a06039504a49600039000022500039000022600062806039500039000022800042900339100022b00069000024900069000024a00124b0611950007900019910002550566960001900001900001900cbc9700020e00040f00061000059000023d000a3e05669600059000023e00043f05669600059000023e00059000023f000640000790000255001856003391000257000590054d9600023d054e9600059000023d00043e00029006039500049000023300041c054d9600023d00059000023e000a3f3b4a97000240001991000255000790000256000790000257001a5800385900069000024900069000024a00069000024b00404c005a91060395000490000490000790056596000255056696000790000255000456003391000257000a31000c32000e330002900002900001900cbc9700021900041b00061c056596000255000790000256000790000257000e5800059000023d00059000023e000590 else (if j < 5 then 0x4e5800585a000590004d91054d96001991000255054d96000790000255000456003391000257054d9600199100025500079000025600079000025700085800125a00143d004d91054e9600069000339100024b0006900559960002490001900603950d4c9700023300041005599600024900084b000c4c22b99700021e000790000255001456003391000257054e96000790000256000790000257000658001e5a00059000023d00223e060395004d910007900019910002550001900001900d4c97000210000412000790000255000856004d9100049000023600199100025500079000025600085800144f0d4c970002250d6497000226001a2806039500039000022800042a06039500039000022800039000022a00062b00059000023d00059000023e002a3f004d91060395000490000233000436004d9100049000023600043700059000023d00059000023e00059000023f001040004d9100079000199100025505669622b99700024a00339100024b005a9100024c000790000255000a56003391000257000690055996000249055a9600069000024900044a0002900603950d649700023300041c05599600024900069000024a000a4b3b4a9700024c001991000255000790000256000790000257001a58002a5a00059000023d00059000023e00059000023f00059000024000344200a643010001010202010403010604010805000090000090000090000090061395004d91000259000690061195001991055996001991000255000456003391000257001991000790000256000790000257000658000e59001049061195055a9600059000339100023f004d9100024022b99700021d000790000255000a56003391000257055a9600079000025600079000025700065800145900069000024900184a0603950611950033910002900001900002900d649700023200043d00063e000490000235001991000255000790000256000e580010430d4c970002250d649700022600162806039500039000022800042900339100022b00069000024900069000024a00224b060395 else 0x992001991000215000992000c91000209000892000892000892000892000892000090000090000090000090000090061395000790000790061195005a9100024d000455000656003391000257000790001991000255060395061195005a9100024d00019006119500069000024d0004120d4c970002250d6497000226000390000229000c2a0d4c970002310d6497000232001433060395000490000233000435060395000490000233000490000235000636000790000255002256060395000290000290048c960001900611951cd19700024d00041200061900081d000a1e0d4c970002250d649700022600039000022900039000022a0d4c970002310d64970002320018330603950004900002330004350603953a2a97000233000490000235000636001991000255000790000256002857)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_37 : PLift (Branch 0xf80f80e0000e00e00e00c00c00000000000 0xf80f80ff0fff7ffbffdffefff73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_37 (by decide +kernel)⟩

def bitsblock_1420 (j : ℕ) : ℕ := (if j < 2 then (if j < 1 then 0x2a02002c03002e0406049500039000039000039000049000199100023104bc9600019004b2960e849700021800040e00063004bc96000490000230000431000c3200102400122500142600029005599600029004bc960001900000901b5d9700020c00039000022400060f000830001991000231000c18000e1900101b04bc9600049000023000049000023100063200182800199100023d00059000023e00059000023f003440003605000690000248006849006c4a000690055896000248001991000249055a96000c9100024800069000024900064a000c4b000690055896000248001991000249055a96000c9100024800069000024900064a00029000029000029000029006049504b2960004900002300004900002313a2a97000233000835000a18000c19000e1b00101c06049500019004be960004900002323a2a97000233000610000c9100023c00059000023d3aea9700023f000e4000101d05589600024800199100024900069000024a00284b00344c000690055896000248001991000249055a96000c9100024800069000024900064a3aea9700024b005a9100024c00104d000c9100025400199100025500079000025600c657000690001991000249055a96000c9100024800039000409100022806049500009004b09600199100023100049000023238aa9700023300080400059000023c00199100023d00059000023e001040001229000690000248001849001c4a000690055896000248001991000249055a96000c9100024800069000024900064a000c4b00409100024c000690055896000248001991000249055a96000c9100024800069000024900064a0604953b4a9700024005589600024800199100024900069000024a000a4b3b4a9700024c00184d000c91000254001991000255000790000256000790000257004e58021859041a5a041c08041e14042020000892001991000214000892000c91000208000c94000892000208000414000820000c2c042e3804324400069300025000079300025c043a09043c15043e2100339100022d004091000239 else 0x9000009000009000009000039000039004b0960559960d1c9700021900043103039800021c000825000a2604b09600049000023100049000023200063300120100140200160300180400059000023c00059000023d00059000023e00204000222900069000024800504900544a056696000190000190000190000190060495000590000c9100023c0000900000900000900d1c970002180003900002260006030d1c97000232000490000233000c04000c9100023c00103f00144004be9600029000021800029000021b00029000021c00081d001e0c00200e00220f00241006049500009000009000009000009000039000039004b0960e6c9700023103039800021c00062500082604b0960e6c9700023100049000023200063300100100120200140300160400059000023c00059000023e00059000023f001e40002011000c91000248000690000249004a4a004c4b05669600039000039000039000039006049500019000009000059000023c00059000023e000611000490000230000490000231000490000232000e35001024001225001426001628060495000190000090000490000230000490000232000490000233000810000c9100023c00059000023d00059000023e001040001229000c91000248000690000249002e4a05669600069000024a00044b00344c056696060495000390000390000190000090000190000090000490000230000490000232000610000824000a25000c26000e28000c9100023c00059000023d00059000023e00059000023f001840000c91000248000690000249001e4a005a9100024b005a9100024c00244d000c9100025400079000025500fe56000690001991000249055a96000c9100024800009000009000009000009006049500059000199100023d00039000039004be9603039800021c00042500062604be960e849700023200043300059000023d000e3e04b0960019910002310001900001900d1c9700021900039000022600060f0d1c97000231000a3238aa9700023300199100023d00059000023e00143f002640002801) else (if j < 3 then 0xe6c970002310004900002320008330e6c9700023d00059000023e00143f00244000260104bc9600059000039000039004bd960305980002310e849700021c000625000826004091000233000c3d00019004b1960e849700023200049000023300061000059000023d000a3f00184005719521519700021900029000021b0e849700021c00081d000090000201002402004c03007004008e0500069000024800bc4900c04a056696000190000190000190000190060495000590000590000c9100023c00043e000090000c91000205000390000224000390000226000390000228000a3f00104000120c00140e00160f00181000019000019000019006049504bd9600049000409100023200409100023300063c00049000409100023303039800021c0ddc9700023c00083e04bd9600059000023c00059000023e00063f00163500180c001a0e001c0f0001900001900604950005900e6c9700023c0000900e6c970002040e6c9700023c00063f000a400000900ddc970002050ddc9700021800029000021b0e909700021c000a1d00160c00180e0001900604950005900e6c9700023c0000900e6c970002040e6c9700023c00063e000a400000900604950e6c97000240000405000390000224000390000226000390000228000c2900180c00009000009000009000009004bc960e6c970002400ddc9700021d000290000226000390000228000390000229000c02000e0300100400120500019000020c00160e00300f004a10006811000c9100024800069000024900864a00884b00409100024c005a9100024d000c91000254000790000255015256015857004091000258000790000c91000254001991000255056696000690000c910002480003900003900003900003900c189800059004bc9600019021519700020e00043004bc9600049000023000043104bc9600049000023000049000023100063200103c00009004b0960004900002310004900002320006040c189800023c000a3d001c4005599621519700021900029000021c00061d002424002625002826002a28060495 else (if j < 4 then 0x2825002a2600039000039006049500059005659621519700021900409100023200063c05659621519700021900409100023200059000023c00083d04be9600019021519700021900049000023000049000023100083200059000023c00059000023d000e3e001e4000202400222500039006049500059000019000409100021000043c04bd9600009021459700020200049000023000063100409100023200059000023c000c3d00124005659621519700021900029000021c00061d001a2406049500059004bc9600019021519700020e000430004091000231004091000232000a3c00009004b09600049000023100049000023200060400059000023c000a3d00164005659621519700021900029000021c00061d000390000224002025003c26006028008c2900904821519700024900944a005a9100024b00409100024c005a9100024d00079000025400a05500a456000790000c91000254001991000255056696000690000c910002480000900000900000900000900604950005900005900559960ddc9700021900029000021b03039800021c00083d000a3e00059004b0960e6c9700023104bd960d1c9700023100043204b0960e6c97000231000490000232000633000e3d04be9603039800021c00059000023d00063e00163f002240002401002602002803002a0400009000009000009006049504bc9600049000409100023200409100023300063d00049000409100023303039800021c0ddc9700023d00083e04bc9600059000023d00059000023e00063f001635001801001a02001c030000900000900003900040910002280604950003900003900004900e6c9700023103039800021c0006250008260001900001901b5d9700021900039000022600060f0e6c970002310e8497000232000c330e6c9700023d0e849700023e001a40001c290020010022020000900604950005900e6c9700023d00039000039004be9603039800021c0004250006260040910002330e6c9700023d000c3e0004900e6c9700023104b2960e6c97000231000432000290000390000226 else 0x99200099200099200089200409100023800089200339100022c000892000892000892061295000790001991000255000790000c910002540006900019910002490006900003900040910002280003900003900003900c289800059000049004bc96055896000090000202000430000631056596215197000219000432000c3c04bd9600049005659600019000020e00043000063105659621519700021900043200059000023c000e3d04be9600029000021c00059000023c00059000023d00083e002435002624)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_1420 : PLift (Branch 0xf80f80c0000e00e00c00c00c00000000000 0xf80f80df0fff7ffbfddffefff73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_1420 (by decide +kernel)⟩

def bitsblock_2511 (_j : ℕ) : ℕ := 0x99200339100022d004091000239004d91000245

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_2511 : PLift (Branch 0xf80f8080000e00c00c00c00c00000000000 0xf80f80bf0fff7fdbffdffefff73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_2511 (by decide +kernel)⟩

def bitsblock_2518 (_j : ℕ) : ℕ := 0x992004091000239004d91000245005a91000251

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_2518 : PLift (Branch 0xf80f8000000c00c00c00c00c00000000000 0xf80f807f0ffd7ffbffdffefff73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_2518 (by decide +kernel)⟩

def bitsblock_2527 (_j : ℕ) : ℕ := 0xa92

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_2527 : PLift (Branch 0xf80f6000000c00c00c00c00800400400000 0xf80f70ff0fff7ffbffdffefbf77fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_2527 (by decide +kernel)⟩

def bitsblock_2529 (_j : ℕ) : ℕ := 0xc91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_2529 : PLift (Branch 0xf80f5000000c00c00c00c00800400000400 0xf80f50ff0fff7ffbffdffefbf77fb3fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_2529 (by decide +kernel)⟩

def bitsblock_2534 (_j : ℕ) : ℕ := 0x992000c9100020900089200049300023800059300024400069300025000079300025c000992000209000c1500089200049300023800059300024400069300025000079300025c000c91000209000992000215000e2100089200049300023800059300024400069300025000079300025c000c9100020900099200021500099200022100102d

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_2534 : PLift (Branch 0xf80f40f0000e00e00e00e00800400000000 0xf80f40ff0fff7ffbffdffefbf77fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_2534 (by decide +kernel)⟩

def bitsblock_2581 (j : ℕ) : ℕ := (if j < 3 then (if j < 1 then 0x804000a0500019000020c000e0e00160f002010002c1100069000024900069000024a003e4b06ad9506939500049000023300043500069000024900069000024a00069000024b000c4c005a9100024d00c00600079000025400079000025600079000025700e05800009000009000009000009000009000059006ac95069f95060e9500069000024a00044b00064c00083d06ac95069f950001900693950d4c9700023300041000069000024900084b000a4c06029500029000021c00041e00059000023d00123e06ac95060e950001900693950d4c9700023300041000069000024900084a000a4c06939500039000022800042a00059000023d00059000023e00143f004d9106939500049000023300043600059000023d00059000023e00059000023f000c4006ac95005a9100024c00059000023d00059000023e00059000023f000590000240000c42004801004a02004c03004e0400500500069000009000009000009000009006ac95004d91000240000401000602000803000a0406ac95004d9100024000040500104900019000019000019000019006ac95004d9100024006029500029000021c00041d00080c000a0e000c0f000e1006ac95004d9100024000041100069000024900164a00019000019000019000019006ac95004d9100024006939500039000022800042900080c000a0e000c0f000e1006ac95004d9100024000041100069000024900069000024a00184b000190000190000190000190069f95060e950000900693950d4c9700023300040400059000023c00083e000a3f06939500049000023300043500100c00120e00140f001610069f95060e9500059000023e00043f004d9100024000081100069000024900069000024a00069000024b00264c06ac95004d9100024000069000024900069000024a00069000024b00069000024c000c4d00720600079000025400079000025600079000025700079000025800cc5902e25a02ec1306ce0806d01406d22006d42c06d63800059300024400069300025000079300025c000c91000209000992000215 else (if j < 2 then 0x80f000a1000019000019000019006ac950c309800023500040c00060e00080f00019000019006119506029500029000021c00041d00060c00080e00019006a19506939500039000022800042900060c00009000009000009000009006a195000390000229000402000603000804000a0500019000020c000e0e00160f002010002a1100069000024900384a06a19506939500039000022800042900069000024900069000024a000a4b005a9100024c005a9100024d00820600079000025400079000025600a0570000900000900000900000900000900693950602950d649700023200043306939500049000023300043506939500049000023300049000023500063600100100120200140300160400180500069000009000009000009000009006ad95069395000490000233000440000601000802000a03000c0400009000009000009006ad95069f95060e9500059000023e00043f000640000801000a02000c0300009000009006ad9506939500049000023300043500060100080200009006ad9506939500049000023300043500060106ad95069395000490000233000435000090000201000802001003001a0400280500364900019000019000019000019006ad9506939500049000023300044000060c00080e000a0f000c1000019000019000019006119506029500029000021c00041d00060c00080e000a0f00019000019006ad9506939500049000023300043500060c00080e00019006ad9506939500049000023300043500060c00009000009000009000009006ad95000490000235000402000603000804000a0500019000020c000e0e00160f002010002c11000690000249003c4a00019000019000019000019006ad9506939500049000023300044000060c00080e000a0f000c1000019000019000019006a19506939500039000022800042900060c00080e000a0f00019000019006ad9506939500049000023300043500060c00080e00019006ad9506939500049000023300043500060c00009000009000009000009006ad95000490000235000402000603 else 0x3c0e00ea0f019c1002501102f81206af9506a395061395000790000256000457000658004d9100025900079000069000069006ac95069f95060e9500019000019000019006939505729500039000022600043300060c00080e000a0f069395060295000490000232000433000610000c9100023c00059000023d00163e00183f001a40001c48001e49005a9100024a005a9100024b005a9100024c005a9100024d0028540000900000900000900000900000900602950572950d649700021b00041c06029500029000021c00041d06029500029000021c00029000021d00061e00100100120200140300160400180500069000009000009000009000009006ac95069f9506119506029500029000021c00059000023d00063e00083f000a40000c01000e0200100300120400009000009000009006ac95069f9506119500059000023e00043f000635000801000a02000c03000090000090069f950a289806119500059000023e000440000629000801000a0200009006ac95069f9506119500059000023e00043f00064000080106119506029500029000021c00041d000090000201000802001203001e04002c0500404906119506029500029000021c00041d00069000024900084a005a9100024b005a9100024c005a9100024d005006000790000254006c560000900000900000900000900000900693950572950d649700022600042806939500039000022800042906939500039000022800039000022900062a00100100120200140300160400180500069000009000009000009000009006ac9506a19506939500039000022800043f000640000801000a02000c03000e0400009000009000009006ac9506a195060e9500059000023e00043f000635000801000a02000c0300009000009006ac9506a195060e9500059000023e00043f000640000801000a0200009006a19506939500039000022800042900060106a195069395000390000228000429000090000201000802001003001c04002a05003a4900019000019000019000019006ac950c309800024000040c00060e)) else (if j < 5 then (if j < 4 then 0x90000c9100020700059000023c00059000023e00059000023f000590000240000c4300069000024800069000024a00069000024b00069000024c00164d00964f00ae0c00b00e00019006af9506a395061395069395060295000490000232000433004d91000235069395000490000233000490000235000636000c91000254001056001257001458004d91000259000690000790000790000c91000254000456000790000c9100025406a195069395000390000228000429000c91000254000856000c57000790000c9100025406ad95069395000490000233000435000c9100025400085606ad95069395000490000233000435000c91000254000790000256000a57001658000790000c9100025406ac95004d91000240000c9100025400065606ac95004d91000240000c91000254000790000256000857069f95004d9100023f004d91000240000c91000254000790000256000790000257000c58001e590046480000900000900000900d4c97000203000404000605000c91000207000690000248000c4a06939505729500039000022600042806939500039000022800042906939500039000022800039000022900062b00069000024800069000024a00144b06939506029500049000023200043306939500049000023300043506939500049000023300049000023500063700069000024800069000024a00069000024b00164c005a91000090000c9100020700059000023c00059000023e00059000023f000590000240000c4300069000024800069000024a00069000024b00069000024c00164d00944f00ac0c0000900000900000900000900000900007900007900007900c9098000490000235000490000236000656000857000a58004d9100025900079000079006a19500039000022900045600065706ad9500049000023500045806ac95069f9500079000025700045800059000023e00059000023f000590000240000c4300069000024a00069000024b00069000024c00069000024d00204f002e02003003003204003405003606000c9100020700019000020c else 0x4d91000240000c91000254000790000256000857069f95004d9100023f004d91000240000c91000254000790000256000790000257000c58001e5900444806029505729500029000021b00041c06029500029000021c00041d06029500029000021c00029000021d00061f00069000024800124a06939505729500039000022600042806939500039000022800042906939500039000022800039000022900062b00069000024800069000024a00144b0000900000900000900000900cbc97000202000403000604000805000c9100020700069000024800069000024a00069000024b00124c005a91000090000c9100020700059000023c00059000023e00059000023f000590000240000c4300069000024800069000024a00069000024b00069000024c00164d00944f00ae0c00b00e00b20f00019000019006af9506a395061395069395060295000490000232000433004d91000235069395000490000233000490000235000636000c91000254001056001257001458004d91000259000690000790000790000c91000254000456000790000c9100025406119506029500029000021c00041d000c91000254000856000c57000790000c9100025406ad95069395000490000233000435000c9100025400085606ad95069395000490000233000435000c91000254000790000256000a57001658000790000c9100025406ac95004d91000240000c9100025400065606ac95004d91000240000c91000254000790000256000857069f95004d9100023f004d91000240000c91000254000790000256000790000257000c58001e5900464806029505729500029000021b00041c06029500029000021c00041d06029500029000021c00029000021d00061f00069000024800124a0000900000900000900000900d1c97000202000403000604000805000c9100020700069000024800069000024a00104b06939506029500049000023200043306939500049000023300043506939500049000023300049000023500063700069000024800069000024a00069000024b00164c005a91) else (if j < 6 then 0x59000023e00059000023f000590000240000e4200884300e00c00e20e00e40f00e61000e81100019000019000019000019006af9506a3950613950693950602950d7097000232000433004d91000235069395000490000233000490000235000636000c91000254001056001257001458004d9100025900069006ad9506a195061195000790000790000c91000254000456069395000390000228000457069395000490000233000437000c9100023c00103e00123f001440000790000c9100025406ac95004d91000240004d9100021d000c9100025400085606ac95004d91000240004d91000229000c91000254000790000256000a57069f95004d9100023f004d91000235000c91000254000790000256000790000257000c580022590038480602950572950d709700021b00041c06029500029000021c00041d06029500029000021c00029000021d00061f00069000024800124a0693950572950d709700022600042806939500039000022800042906939500039000022800039000022900062b00069000024800069000024a00144b0693950602950d709700023200043306939500049000023300043506939500049000023300049000023500063700069000024800069000024a00069000024b00164c0000900000900000900d4c97000203000404000605000c9100020700069000024800069000024a00069000024b00069000024c00124d00884f00a00c00a20e00a40f00a61000019000019000019006af9506a39506139506939505729500039000022600042806939500039000022800042906939500039000022800039000022900062a000c91000254001256001457001658004d91000259000690000790000790000c91000254000456000790000c9100025406ac950c3098000235000c91000254000656000a57000790000c9100025406119506029500029000021c00041d000c9100025400085606a195069395000390000228000429000c91000254000790000256000a57001658000790000c9100025406ac95004d91000240000c9100025400065606ac95 else 0x89200089200089200089200089200019000019000019000019000019006af9506a39506139506ae9500599100024d069395000490000233000490000235000636000c91000254000c56000e57001058000790000790000c91000254000456000790000c910002540693950572950d709700022600042806939500039000022800042906939500039000022800039000022900062a000c91000254001256001657000790000c910002540693950602950d7097000232000433069395000490000233000435069395000490000233000490000235000636000c910002540012560693950602950d70970002320004330693950004900002330004350693956a2b97000233000490000235000636000c91000254000790000256001457002a5800465a000590004d91000790000c9100025406ac95069f950000900693950d4c97000233000404000c9100024800084b000a4c06029500029000021c00041e000c9100025400125606ac95060e950000900693950d4c97000233000404000c9100024800084a000a4c06939500039000022800042a000c91000254000790000256001457069f95060e950000900693950d4c97000233000404000c9100024800084a000a4b069395000490000233000436000c9100025400079000025600079000025700165800405a00423c0602950572950d709700021b00041c06029500029000021c00041e06029500029000021c00029000021e00061f00059000023c00123e0693950572950d709700022600042806939500039000022800042a06939500039000022800039000022a00062b00059000023c00059000023e00143f004d91069395000490000233000436004d9100049000023600043700059000023c00059000023e00059000023f001040000090000c91000206000c9100020700059000023c)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_2581 : PLift (Branch 0xf80f40ec000e00e00e00c00a00600000000 0xf80f40ef0fff7ffbffdfdefbf77fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_2581 (by decide +kernel)⟩

def bitsblock_4342 (j : ℕ) : ℕ := (if j < 3 then (if j < 1 then 0x61395004d91000259000790061195005a9100024d000455061195005a9100024d000790000255000656061195005a9100024d000790000255000790000256000857061195005a9100024d000790000255000790000256000790000257000a5800069005599600024905ea9600024a00069000029000029000029000029006ac95004d91000240069395000390000228000429000818000a19000c1b000e1c05de96004d9100024000041d00144800029000029000029000029006ac95004d91000240069395000390000228000429000818000a19000c1b000e1c05de96004d9100024000041d00069000024800164905ea9600024a002e4b000690000290000290000290000290069f950005900001900693950d709700023300041000063c0693950001900d70970002250d64970002300d709700023100083300059000023c000c3d00143f069395000490000233000435001a18001c19001e1b00201c05de96004d9100024000041d002648055996000249000190000190000190000190069f950005900693950602950d709700023200043300063c05de9600023e000a3f06939500049000023300043500100c00120e00140f001610054d960000900000900000900000900693950602950d6497000232000433000601000802000a03000c0400059000023c05de9600023e00123f054d9600059000023f00044000181100069000024805599600024900344a000290000290000290000290000590054d9600023d06939500039000022800043f069395000490000233000435000c18000e1900101b00121c05de9600019006939500049000023300041000059000023c054d9600023d00059000023f000c40000e1d00069000024800069000024900069000024a00284b00864c00069006ac95004d91000240000448005a91000249005a9100024a005a9100024b005a9100024c000e4d00079000025500079000025600079000025700079000025800d05900ee5a00f20704ee0804f01404f22004f42c04f63800059300024400069300025000079300025c000992000209050015 else (if j < 2 then 0x924f009601009802000090061395004d91000259000690000290000290000290000290061195004d9100024300041900061b00081c000a1d061195055996000790000255000790000257000790000258000859000a1f00164906119505ea9606ac95004d9100024000079000025500065605ea9600079000025600045705ea9600079000025600079000025700065800125900069000024900164a0693950571950d4c9700022500039000022600062806939500039000022800042906939500039000022800039000022900062b00069000024900069000024a00164b06939506029500049000023200043306939500049000023300043506939500049000023300049000023500063700069000024900069000024a00069000024b00164c005a9100029005f69600079000025800041f00059000023d00059000023e00059000023f000590000240000e4300069000024900069000024a00069000024b00069000024c00184d00724f007601061395004d9100025900069006119505599606ac95004d91000240000455055996000790000255000456055996000790000255000790000256000657055996000790000255000790000256000790000257000858001859001a49000190000190000190000190061195054d9600059000023f00059000024000064300080e000a0f000c10000e1106119505ea96000790000256000790000257000790000258000859000a13000690000249001c4a0693950571950003900002250d649700022600062806939500039000022800042906939500039000022800039000022900062b00069000024900069000024a00164b0693950602950d649700023200043306939500049000023300043506939500049000023300049000023500063700069000024900069000024a00069000024b00164c005a9100019006ac9500079000025800041300059000023d00059000023e00059000023f000590000240000e4300069000024900069000024a00069000024b00069000024c00184d007c4f00009000020100820200fa0301940402520502ec06 else 0x5de9600023e00063f069f9500059000023f000440000c55069f9505f69600059000023e00043f069f9500059000023f000440000790000255000c56000590054d9600023d05de9600023e06939500039000022800059000023d05de9600023e00083f00029006939500049000023300041c054d9600023d00059000023e00059000023f000c40000790000255000790000256001e57069f9500029006939500049000023300041c00059000023d05de9600023e000a3f3b4a97000240000790000255000790000256000790000257001458004c5900069000024900069000024a00069000024b00544c005a9106ac95069f9500079000025700045800059000023d00059000023e00059000023f000590000240000e4300069000024900069000024a00069000024b00069000024c00184d00b44f00b80100ba0200bc03000090000090061395004d9100025900069006119505599606ac95004d91000240000455055996000790000255000456055996000790000255000790000256000657055996000790000255000790000256000790000257000858001859001a4906119505ea9606ac95004d9100024000079000025500065605ea9600079000025600045705ea9600079000025600079000025700065800125900069000024900164a06119500079006ac95004d9100024000045506ac95004d9100024000079000025500065606ac95004d91000240000790000255000790000256000857000590054d9600023d05de9600023e00029006939500049000023300041c00059000023d05de9600023e000a3f004d91000240000790000255000790000256000790000257001858002c5900069000024900069000024a00324b06939506029500049000023200043306939500049000023300043506939500049000023300049000023500063700069000024900069000024a00069000024b00164c005a9106ac95069f9500079000025700045800059000023d00059000023e00059000023f000590000240000e4300069000024900069000024a00069000024b00069000024c00184d)) else (if j < 4 then 0x25600079000025700145800285a00059000023d00059000023e00059000023f000590000240003242009c43010601010802010a03010c04010e05000090000090000090000090061395004d910002590006900611950559960002900002900d649700021b00041c004d9100021d000855055996000790000255000456055996000790000255000790000256000657055996000790000255000790000256000790000257000858001c59001e4906119505ea9606ac95004d910002403aba9700021d00079000025500085605ea9600079000025600045705ea9600079000025600079000025700065800145900069000024900184a0693950571950d4c970002250d649700022600062806939500039000022800042906939500039000022800039000022900062b00069000024900069000024a00164b0693950602950d649700023200043306939500049000023300043506939500049000023300049000023500063700069000024900069000024a00069000024b00164c005a9100079006ac95004d9100024000045506ac95004d9100024000079000025500065606ac95004d91000240000790000255000790000256000857069f95004d9100023f3b4a97000240000790000255000790000256000790000257000c5800205900069000024900069000024a00069000024b00069000024c002a4d008e4f009201009402009603009804000090000090000090061395004d9100025900069006119505599606ac95004d91000240000455055996000790000255000456055996000790000255000790000256000657055996000790000255000790000256000790000257000858001859001a4906119505ea9606ac95004d9100024000079000025500065605ea9600079000025600045705ea9600079000025600079000025700065800125900069000024900164a06939504a49600039000022500039000022600062806939500039000022800042906939500039000022800039000022900062b00069000024900069000024a00164b061195000790069f9505659600059000023d else (if j < 5 then 0x892000892000892000892000892000090000090000090000090000090061395000790000790061195005a9100024d0004550006560007900693950571950d4c970002250d649700022600062806939500039000022800042906939500039000022800039000022900062a0012550693950571950d4c970002250d649700022600062806939500039000022800042906939500039000022800039000022900062a0007900002550014560028570007900693950602950d64970002320004330693950004900002330004350693950004900002330004900002350006360010550693950602950d64970002320004330693950004900002330004350693950004900002330004900002350006360007900002550012560693950602950d64970002320004330693950004900002330004350693956a2b9700023300049000023500063600079000025500079000025600145700385800685a000590004d91054d960002900002900d649700021b00041c05ea96069f9500069000024b00044c00061e000c55054d96000790000255000456054d96000790000255000790000256000657054d9600079000025500079000025600079000025700085800205a00223d004d9105de9606ac95069f950001900693950d4c9700023300041000069000024900084b000a4c3aba9700021e00079000025500105605de9600079000025600045705de96000790000256000790000257000658001c5a00059000023d00203e0693950571950d4c970002250d649700022600062806939500039000022800042a06939500039000022800039000022a00062b00059000023d00059000023e00163f004d91069395000490000233000436004d9100049000023600043700059000023d00059000023e00059000023f001040004d9100079006ac95005a9100024c00045506ac95005a9100024c00079000025500065606ac95005a9100024c000790000255000790000256000857069f950002900693950d649700023300041c00069000024905ea9600024a000a4b3b4a9700024c000790000255000790 else 0x992000c91000209)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_4342 : PLift (Branch 0xf80f40e8000e00e00e00c00a00400000000 0xf80f40eb0fff7ffbffdfdefbf75fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_4342 (by decide +kernel)⟩

def bitsblock_5625 (j : ℕ) : ℕ := (if j < 1 then 0x5589600024800069000024900244a000290000290000290000290000590054d960693956a2b9700023300043c00063d6aeb9700023f0693956a2b97000233000435000e1800101900121b00141c05de960001900693956a2b97000233000410054c9600023c00059000023d6aeb9700023f000c40000e1d05589600024800069000024900069000024a002a4b00564c000690000c9100024806ac95004d9100024000069000024800064906ac95004d91000240000c9100024800069000024900084a6aeb9700024b005a9100024c00164d000c91000254000790000255000790000256009057000690055996000390000390000390000390000590054d960002900002900d70970002190d64970002300d709700023100081c000a3c000c3d05de9600023e004d91000235001224001425001626001828004d91000229001c48001e4905ea9600024a067b9600024b00069005589600024805599600069000024800044906939506029539fa970002320004333b4a97000235055896000248000690000249000c4a0693956a2b970002333b4a9700023505589600024800069000024900069000024a000c4b00204c000690000c910002480003900003900003900003900002900002900d70970002190d64970002300d709700023100081c05de9600023e000c24000e25001026001228066f9600023f3b4a97000240000690000248001a4900039000039000039000039005ea963aba9700023e000424000625000826000a28066f9600023f3b4a97000240000c9100024800069000024900144a067b966aeb9700023f3b4a97000240000c9100024800069000024900069000024a000c4b3b4a9700024c00404d000c91000254000790000255000790000256000790000257008c5802325902725a027608027814027a20027c2c027e3800059300024400069300025000079300025c028609028815000992000c9100020900089200089200089200089200089200269400020800041400062000082c000a3800059300024400069300025000079300025c000992000209001415001821 else (if j < 2 then 0x69000024900244a0002900002900002900002900565960005900693950000900d64970002030d64970002300d7097000231000833000a3c000c3d066f9600023f06939500049000023300043500141800161900181b001a1c05de9605659600059000023d00059000023f00064000081d05589600024800069000024900069000024a002a4b006a4c00069006ac95004d9100024000044822a197000249005a9100024a005a9100024b005a9100024c000e4d00079000025400945500069005599600039000039000039000039006ac95004d91000240000424000625000826000a28004d91000229000e4800104900069005589600024805599600069000024800044900084a067b9600024b000690055896000248055996000690000248000449000390000390000390000390000590054d9606029539fa9700023200043c00063d3aba9700023e06029539fa97000232000435000e24001025001226001428066f96004d91000240000429055896000248000690000249001e4a00019000019000019005709505f696000590054c9600023c00043e066f9600023f069395000490000233000435000c0c000e0e00100f00121005f696054d9600059000023c00043e066f9600023f05f69600059000023e00059000023f000640000e1105589600024800069000024900069000024a00284b004e4c000690000c9100024806ac95004d910002400006900002480006493aba9700024a005a9100024b005a9100024c00104d000c91000254000790000255007e5600069005599600029000029000029000029006ac95004d9100024000041800061900081b000a1c004d9100021d000e4800104905ea9600024a00069005589600024805599600069000024800044905ea9600024a000a4b000690055896000248055996000690000248000449000190000190000190057095068796000590054c9600023c05de9600023e00063f069395000490000233000435000c0c000e0e00100f001210068796054d9600059000023c05de9600023e00063f06879600059000023f000440000c11 else 0x992000992000892000892000892000892000892061395004d91000259000790000790061195005a9100024d000454000655000790000c91000254061195005a9100024d000790000254000655000a56000790000c91000254061195005a9100024d000790000254000655061195005a9100024d000c91000254000790000255000856001257000790000c91000254061195005a9100024d000790000254000655061195005a9100024d000c91000254000790000255000856061195005a9100024d000c91000254000790000255000790000256000a57001c58000790000c910002540006900006900003900003900003900003900002900002900d709700021900041c004d9100021d000824000a25000c26000e28004d9100022900124800144905ea9600024a067b9600024b00069005589600024800039000039000039000039000059022a19700023d05de9600023e060295000490000232000435000a24000c25000e26001028066f96004d910002400004290006900002480018490003900003900003900003900565960005900602950000900d64970002020d64970002300d7097000231000832000a3c000c3d05de9600023e060295000490000232000435001424001625001826001a28066f96004d91000240000429055896000248))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5625 : PLift (Branch 0xf80f40e0000e00e00e00c00800400000000 0xf80f40e70fff7ffbffdfdef9f77fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_5625 (by decide +kernel)⟩

def bitsblock_6299 (_j : ℕ) : ℕ := 0x4091

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_6299 : PLift (Branch 0xf80f40d0000e00e00c00e00800400000000 0xf80f40df0fff7ffbfddffefbf77fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_6299 (by decide +kernel)⟩

def bitsblock_6304 (_j : ℕ) : ℕ := 0x992

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_6304 : PLift (Branch 0xf80f40cf000e00e00c00c00a00600200200 0xf80f40cf0fff7ffbfddfdefbf77fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_6304 (by decide +kernel)⟩

def bitsblock_6306 (_j : ℕ) : ℕ := 0x793

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_6306 : PLift (Branch 0xf80f40ce080f00e00c00c00a00600200000 0xf80f40ce0fff7ffbfddfdefbf77fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_6306 (by decide +kernel)⟩

def bitsblock_6308 (_j : ℕ) : ℕ := 0x693

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_6308 : PLift (Branch 0xf80f40ce040e00f00c00c00a00600200000 0xf80f40ce07fe7ffbfddfdefbf77fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_6308 (by decide +kernel)⟩

def bitsblock_6313 (j : ℕ) : ℕ := (if j < 3 then (if j < 1 then 0xa3f00104005729500029000021900029000021b00029000021c00081d0a8898000249001c4a060e9500069000024a00044b00409100024c005a9100024d000790000255000790000256002a57004091000258069f95060e9500069000024a00044b069f9500069000024b00044c069f9500069000024b00069000024c00064d00079000025500079000025600079000025700079000025800185900585a00660100680200009006af9500409100025806a39506139500079000025600045706a395000790000257000458000a59000790069f95005a9100024b00409100024c005a9100024d000855069f95005a9100024b00409100024c005a9100024d000790000255000a56060e9506ac9500059006939500409100023300043d00019006939505249800023300041000059000023d00083e000e400573950003900002250003900002260003900002280008290a8898000249001a4a060e9500069000024a00044b00409100024c005a9100024d000790000255000790000256002857004091000258069f95060e9500069000024a00044b069f9500069000024b00044c069f9500069000024b00069000024c00064d00079000025500079000025600079000025700079000025800185900565a00640106af9500409100025806a39506139500079000025600045706a395000790000257000458000a59000790069f95005a9100024b00409100024c005a9100024d000855069f95005a9100024b00409100024c005a9100024d000790000255000a56060e9500019000019000019000019006939500039000022800039000022900060e00080f000a10000c110a889800024900104a060e9500069000024a00044b00409100024c005a9100024d000790000255000790000256001e57004091000258069f95060e9500069000024a00044b069f9500069000024b00044c069f9500069000024b00069000024c00064d000790000255000790000256000790000257000790000258001859004c5a000090000201005c0200c203012c04019e05020806028807000892000208032e14 else (if j < 2 then 0x6a395000790000257000458000a59000790069f95005a9100024b00409100024c005a9100024d000855069f95005a9100024b00409100024c005a9100024d000790000255000a56060e9506ac9500059000059005729500029000021900029000021b00029000021c00083d000a3e05739500039000022500039000022600039000022800083f0014400a889800024900184a060e9500069000024a00044b00409100024c005a9100024d000790000255000790000256002657004091000258069f95060e9500069000024a00044b069f9500069000024b00044c069f9500069000024b00069000024c00064d00079000025500079000025600079000025700079000025800185900545a00620100640200660300680400009000009000009006af9500409100025806a39506139500079000025600045706a395000790000257000458000a59000790069f95005a9100024b00409100024c005a9100024d000855069f95005a9100024b00409100024c005a9100024d000790000255000a56060e9506ac9500059006939500409100023300043d06939500409100023300029000021c00059000023d00083e060295000190000190030a9800022500029000022600063100083200039000022800059000023d00059000023e00103f001e350a889800024900224a060e9500069000024a00044b00409100024c005a9100024d000790000255000790000256003057004091000258069f95060e9500069000024a00044b069f9500069000024b00044c069f9500069000024b00069000024c00064d000790000255000790000256000790000257000790000258001859005e5a006c01006e0200700300009000009006af9500409100025806a39506139500079000025600045706a395000790000257000458000a59000790069f95005a9100024b00409100024c005a9100024d000855069f95005a9100024b00409100024c005a9100024d000790000255000a56060e9506ac9500059006939500409100023300043d00019004b19609289800023200049000023300061000059000023d else 0x55996000790000255000456000657004091000258069f95060e95000790000256000457069f95000790000257000458000a5900144906029505729500029000021900029000021b00061c05729500029000021900029000021b00029000021c00081d06029500029000021c00029000021d00061f00069000024900184a06939505739500039000022500039000022600062805739500039000022500039000022600039000022800082906939500039000022800039000022900062b00069000024900069000024a001a4b06949506049500049000023200043300409106939500059000023f000443000490000231000490000232000490000233000c3500409100023700069000024900069000024a00069000024b001a4c005a9106959500059000023f00059000024000064300069000024900069000024a00069000024b00069000024c00104d00724f009801009a02009c03009e0400a00500a20600009000009000009000009000009006af9500409100025806a39506139500079000025600045706a395000790000257000458000a59000790069f95005a9100024b00409100024c005a9100024d00085506029505729500029000021900029000021b00061c05729500029000021900029000021b00029000021c00081d06029500029000021c00029000021d00061e00079000025500185606939505739500039000022500039000022600062805739500039000022500039000022600039000022800082906939500039000022800039000022900062a000790000255000790000256001a5700409100025806959506059500059000023e00043f069f95060e9500019006939500049000023300041000069000024900084a000a4b06939500049000023300043600059000023d00059000023e00059000023f00164006959500059000023f000590000240000642000790000255000790000256000790000257000790000258002a5900685a007601007802007a03007c04007e0500009000009000009000009006af9500409100025806a395061395000790000256000457)) else (if j < 5 then (if j < 4 then 0xd64970002260004280572950e24970002260eb49700022800062906939500039000022800039000022900062a001201001402001603001804001a05060e9500019000019000019000019006ac950005900005900529961eb19700021b00029000021c00063c00083e0529961eb19700022600039000022800063f00104000120c00140e00160f00181000019000019000019006ac9500059006939500409100023300043c06939500409100023300029000021c00059000023c00083e0602950000900529961eb19700022600043000063200039000022800059000023c00059000023e000e3f001c35001e0c00200e00220f05659600019006ac9500059006939500409100023300043c00009006939505249800023300040400059000023c00083e000e4005729500039000022600039000022800062900160c000090000090000090000090069395000390000228000390000229000602000803000a04000c0500019000020c00100e00280f002a10004e11000690000249006a4a060e9500069000024a00044b00409100024c005a9100024d0074060007900002540007900002560094570040910002580000900000900000900000900000900695950605950e249700023e00043f069f95060e9505659600069000024900044a00064b0693950eb49700023300043600059000023d0e849700023e0eb49700023f00124006959500059000023f000590000240000642001e01002002002203002404002605069f95060e9500069000024a00044b069f9500069000024b00044c069f9500069000024b00069000024c00064d00100600079000025400079000025600079000025700079000025800405901065a011413038a0800009000009000009000009000009000009006af9500409100025806959506059500059000023e00043f06a39506139506ae95069395000490000233000436000790000255000856000a5706ae9500049000023600043700059000023d00059000023e00059000023f00164006959500059000023f000590000240000642002259000690069f95060e95 else 0x69000024800069000024a00124b05359600069000024b00044c05359600069000024b00069000024c00064d001e4f004a0c00009000009000009000009000009000079000409100025806959500059000023f00059000024000059000024200085905599600069000024a00069000024b00069000024c00069000024d000a4f001602001803001a04001c05001e0600009000009000009000009006ad950693950eb4970002330004900002360004900002370e849700023e0eb49700023f000c40005a9100024206959500059000023f000590000240000590000242000843001802001a03001c04001e0500009000009000009006ae9506a29500069000024b00044c06a29500069000024b00069000024c00064d05599600069000024a00069000024b00069000024c00069000024d000a4f001602001803001a0400009000009006ae9506a29500069000024b00044c06a29500069000024b00069000024c00064d05599600069000024a00069000024b00069000024c00069000024d000a4f00160200180300009006ae9506a29500069000024b00044c06a29500069000024b00069000024c00064d05599600069000024a00069000024b00069000024c00069000024d000a4f00160206ae9506a29500069000024b00044c06a29500069000024b00069000024c00064d05599600069000024a00069000024b00069000024c00069000024d000a4f000090000202001803003004004a0500660600860700019000020c00a80e00f40f01481001b41102061206af9500409100025806a39506139500079000025600045706a395000790000257000458000a59000790069f95005a9100024b00409100024c005a9100024d0008540000900000900000900000900000900602950572950d649700021b00041c0572950e249700021b0e849700021c00061d06029500029000021c00029000021d00061e001201001402001603001804001a05069f95005a9100024b00409100024c005a9100024d000806000790000254002656000090000090000090000090000090069395057295) else (if j < 6 then 0x69000024c00084d00324f004a0c004c0e004e0f00501000019000019000019006af9500409100025806959506059500059000023e00043f0000900000900000900000900007900007900a889806849800022a00045600065706ae95000490000236000458000c02000e0300100400120606a39506139500079000025600045706a395000790000257000458000a0700059000023c00059000023e00059000023f00244006959500059000023f0005900002400006420030590559960602950535961bb19700021b00041c0535961bb19700021b00029000021c00061d21519700021f00069000024800104a0693950529961bb1970002260004280529961bb19700022600039000022800062921819700022b0006900002481bb19700024a00124b05599600069000024a00069000024b00064c05599600069000024a00069000024b00069000024c00084d00324f00660c00680e006a0f00019000019006af9500409100025806959506059500059000023e00043f06a39506139500009000009000009000009006ae950a8898000236000402000603000804000a06000790000254000e5600105706ae9500049000023600043700059000023c00059000023e00059000023f001c4006959500059000023f00059000024000064200285905299606029505729500029000021b00041c05729500029000021b00029000021c00061d21519700021f00069000024800104a05299600069000024a00044b05299600069000024a00069000024b00064c05299600069000024a00069000024b00069000024c00084d00244f00500c00520e00019006af9500409100025806959506059500059000023e00043f06a39506139500009000009000009000009006ae95068498000236000402000603000804000a06000790000254000e5600105706ae9500049000023600043700059000023c00059000023e00059000023f001c4006959500059000023f00059000024000064200285905359606939505729500039000022600042805729500039000022600039000022800062921819700022b else 0x89200019000019000019000019000019006af9500409100025800079000079006029505299600029000021b00041c05299600029000021b00029000021c00061d06029500029000021c00029000021d00061e00125400145600079006939505299600039000022600042805299600039000022600039000022800062906939500039000022800039000022900062a0012540693950529961eb1970002260004280529961eb19700022600039000022800062906939500039000022800039000022900062a00079000025400145600285700409100025800405a06959506059500059000023e00043f06939506029500049000023200043306939500049000023300043606939500049000023300049000023600063700059000023c00059000023e00059000023f00164006959500059000023f00059000024000064200224300660c00680e006a0f006c10006e1100019000019000019000019006af9500409100025806a39506139506a29506939500039000022800039000022900062a000790000254000a56000c5706a3950613950007900002560004570006580014590559960602950535961bb19700021b00041c0535961bb19700021b00029000021c00061d21519700021f00069000024800104a0693950529961bb1970002260004280529961bb19700022600039000022800062921819700022b0006900002481bb19700024a00124b05599600069000024a00069000024b00064c05599600069000024a00069000024b)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_6313 : PLift (Branch 0xf80f40ce03ce00e00d00d00b00700200000 0xf80f40ce03fe7febfddfdefbf77fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_6313 (by decide +kernel)⟩

def bitsblock_8034 (j : ℕ) : ℕ := (if j < 3 then (if j < 1 then 0x40400059000023c00083e000e400529960003900002260ec09700022800062900019000020c00180e00320f00341000501100684800009000009000009000009006049500059000059006939500409100023300043d00063e04a4960003900002250003900002260eb49700022800083f00104000120100140200160300180400009000009000009006049504bc9606939500409100023300043d04bc9600059000023d00043e00049005d2960002320eb4970002280e0c9700023d00059000023e000a3f001435001601001802001a030000900000900604950005900e6c9700023d0693950040910002330e6c9700023d00063e048c960e6c9700023105d2960002320eb4970002330e6c9700023d00059000023e000c3f001640001801001a020000900604950005900e6c9700023d0693950eb4970002330e6c9700023d00063e000a400571950e0c970002250003900002260eb49700022800082900140104bc9600059004a4960eb49700023300043d00019004a4960eb49700023300041000059000023d00083e000e400571950003900002250003900002260eb497000228000829000090000201001a02003003004c040068050a889800024800844900ee4a060e95005a9100024a00044b00409100024c005a9100024d00079000025500079000025600fc57004091000258069f95060e9500019000019000019000019006049500059006939504bc960d4c9700023005d29600023200063300083c0000900693950d4c9700023300040400059000023c00083e0012400529961bb197000226000390000228000629001a0c001c0e001e0f00201006049500009000009000009000009006939504bd960d4c9700023105d296000232000633000801000a02000c03000e0400059000023c00059000023e00059000023f001640001811000690000248000690000249003e4a00404b069f95060e9500069000024a00044b00064c069f95005a9100024b005a9100024c00064d00079000025500079000025600079000025700079000025800565901685a01760705de0805e014 else (if j < 2 then 0x190000190069f9500079004a4960d4c970002280e0c970002290006560008570040910002580604950e6c9700024000044300100e00120f001410001611069f9504bc9600059004a4960eb49700023300043d00019004a4960eb49700023300041000059000023d00083e000e400571950003900002250003900002260eb497000228000829000790000256001a57004091000258069f95064498000257064498000258000659002413000690000249003e4a04a4960571950003900002250003900002260006280571950003900002250003900002260eb49700022800082904a49600039000022800039000022900062b00069000024900069000024a001a4b06049500019000019000019000019000409100059000024300040e00060f000811000a130004900002310004900002320eb49700023300123500409100023700069000024900069000024a00069000024b001c4c005a9106049500059000024000044300069000024900069000024a00069000024b00069000024c000e4d00984f00009000020100c00201800302600403100504020606af9500409100025806a39506139500079000025600045706a395000790000257000458000a59000790069f95005a9100024b00409100024c005a9100024d000855069f95005a9100024b00409100024c005a9100024d000790000255000a56060e9500069000019000019000019000019006049500059000059006939500409100023300043c00063e0529960003900002260ec09700022800063f000e4000100c00120e00140f00161000019000019000019006049504bd9606939500409100023300043c04bd9600059000023c00043e00049005d2960002320ec0970002280e0c9700023c00059000023e000a3f00143500160c00180e001a0f0571950001900604950005900e6c9700023c0693950ec0970002330e6c9700023c00063e000a4000029005de96030a9800024000041d0e0c970002240536960002260ec097000228000c2900180c04bd960005900693950ec09700023300043c00009004b0960ec097000233 else 0x24c000e4d00bc4f00dc0100de0200009006af9500409100025806049506a39506139506ae950693950eb497000233000436000790000255000856000a5706ae950004900002360004370e6c9700023d00059000023e0eb49700023f001640060495000590000240000442001c59000690060e95069f95055996000790000255000457004091000258069f95000790000257000790000258000659000e1f001049069f950007900604950005900e6c9700023d0693950eb4970002330e6c9700023d00063e000a400571950e0c970002250003900002260eb4970002280008290014550604950005900e6c9700023d0001900e6c970002100e6c9700023d00063e000a400571950e0c970002252199970002260eb497000228000829000790000255001656002c57004091000258069f9506049500029005d29600021c0e6c9700023d00059000023e0eb49700023f000a40064498000255000790000256001057069f9506449800025700045800165900069000024900484a0693950571950d4c970002250003900002260006280571950e0c970002250003900002260eb49700022800082906939500039000022800039000022900062b00069000024900069000024a001a4b06049500029000029000029000029005de9600059000024300041900061b00081d000a1f0e6c970002310004900002320eb49700023300123500409100023700069000024900069000024a00069000024b001c4c005a9106049500059000024000044300069000024900069000024a00069000024b00069000024c000e4d009e4f00be0106af9500409100025806049506a39506139500019000019000019000019006ae9506849800023600040e00060f000810000a12000790000255000e5600105706ae9500049000023600043700059000023d00059000023e0eb49700023f001c40060495000590000240000442002259000690069f95060e95055996000790000255000456000657004091000258069f95060e95000790000256000457069f95000790000257000458000a59001449000190000190)) else (if j < 4 then 0x24900069000024a001a4b004091069f95060e9500079000025600045700409100025800085900069000024900069000024a00069000024b00104c005a9106049500059000024000044300069000024900069000024a00069000024b00069000024c000e4d00984f00aa0100ac0200ae0300009000009006af9500409100025806049506a39506139506ae95069395000490000233000436000790000255000856000a5706ae950004900002360004370e6c9700023d00059000023e00059000023f001640060495000590000240000442001c59000690069f95060e95055996000790000255000456000657004091000258069f95060e95000790000256000457069f95000790000257000458000a59001449069f950007900604950005900e6c9700023d0693950040910002330e6c9700023d00063e048c960e6c9700023105d2960002320eb4970002330e6c9700023d00059000023e000c3f0016400018550604950005900e6c9700023d048c960e6c970002100e6c9700023d00063f000a4005de9600029000021c00041d000790000255001256002c57004091000258069f95060495048c960e6c970002100e6c9700023d00059000023e00059000023f000a40064498000255000790000256001057069f9506449800025700045800165900069000024900484a005a91060e950604950005900e6c9700023d048c960e6c970002100e6c9700023d00063e000a40057195000390000225219997000226000390000228000829000790000255001656001857004091000258060e95060495048c960e6c970002100e6c9700023d00059000023e00059000023f000a400a4898000255000e56060e95000790000256000457060e950a4898000256000790000257000658001a5900069000024900069000024a003a4b06049500409106939500059000023f0004430e6c97000231000490000232000490000233000c3500409100023700069000024900069000024a00069000024b00164c005a9106049500059000024000044300069000024900069000024a00069000024b000690 else (if j < 5 then 0x22800085700409100023700059000023d000e3e001c3f003040069f9506049500059006939504bd960d4c9700023105d29600023200063300083d0001900693950d4c9700023300041000059000023d00083e00124004a496000390000225000390000226000390000228000829064498000255000790000256002057069f95064498000257000458002659000690000249005a4a0693950571950d4c9700022500039000022600062804a49600039000022500039000022600039000022800082906939500039000022800039000022900062b00069000024900069000024a001a4b06049504b09600049000023100049000023200049000023300083500409100023700069000024900069000024a00069000024b00124c005a91069f95060e95000790000256000457069f95000790000257000458000a5900069000024900069000024a00069000024b00069000024c00144d00d24f00ea0100ec0200ee0300f00400009000009000009006af9500409100025806049504bc9600059000023d00059000023e00059000023f000840060495000590000240000442000e59000690069f95060e95055996000790000255000456000657004091000258069f95060e95000790000256000457069f95000790000257000458000a59001449069f9500079006049504bc9606939500409100023300043d04bc9600059000023d00043e00049005d2960002320eb4970002280e0c9700023d00059000023e000a3f00143500165506049504bc9606939500409100023300043d04bc9600059000023d00043e00049005d2960002320eb4970002280e0c9700023d00059000023e000a3f001435000790000255001856003057004091000258069f9506049504bc9600059000023d00059000023e00059000023f000840064498000255000790000256000e57069f95064498000257000458001459000690000249004a4a06939504a4960003900002250003900002260006280571950e0c9700022500039000022600039000022800082906939500039000022800039000022900062b000690 else 0x89200089200009000009000009000009000009006af95004091000258000790000790069f95005a9100024b00409100024c005a9100024d000855000a560007900693950571950d4c970002250003900002260006280571950e0c970002250003900002260eb49700022800082906939500039000022800039000022900062a0016550693950571950d4c970002250003900002260006280571950e0c970002250003900002260eb49700022800082906939500039000022800039000022900062a000790000255001856003057004091000258003e5a0604950693950eb4970002330693950eb4970002330004360693950eb4970002330004900002360006370e6c9700023d00059000023e0eb49700023f001440060495000590000240000442001a43005c01005e0200600300620400640500009000009000009000009006af9500409100025806a39506139506a29506939500039000022800039000022900062a000790000255000a56000c5706a395061395000790000256000457000658001459000690060495000590000590069f95060e95055996000790000255000456000657004091000237000a3d000c3e000590069f9504a4960e0c970002250003900002260eb497000228000857004091000237000c3d069f9504a4960003900002250003900002260eb49700022800085700409100023700059000023d000e3e001c3f002a40069f95060e95000790000256000457069f95000790000257000458000a59003649060495000590000590069f9500079006939500409100023300045505de9600029000021c000790000255000656000c5700409100023700103d00123e000590069f9504a4960e0c970002250003900002260eb497000228000857004091000237000c3d069f9504a4960003900002250003900002260eb497)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_8034 : PLift (Branch 0xf80f40ce038e00e00d00d00b00600200000 0xf80f40ce03be7febfddfdefbf76fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_8034 (by decide +kernel)⟩

def bitsblock_9539 (_j : ℕ) : ℕ := 0x892000892000892002694000208000414000620

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_9539 : PLift (Branch 0xf80f40ce030e00e00d00d00a00600200000 0xf80f40ce037e7febfddfdefaf77fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_9539 (by decide +kernel)⟩

def bitsblock_9546 (j : ℕ) : ℕ := (if j < 3 then (if j < 1 then 0x24c005a9100024d00079000025500305606ac95000490000490000490060e9500069006029505729500029000021900029000021b00061d00084806029505599600029000021900029000021b00061d0a8898000248000a4900144a060e95005a9100024a00044b001a30001c31001e32000490000490060e950006900693950573950003900002250003900002260006290008480693950573950003900002250003900002260006290a8898000248000a4900144a0c309800022a001830001a31000490060e950006900001900001900001900c309800020e00040f0006110008480693950573950003900002250003900002260006290a8898000248000a4900144a06939500039000022900042a001a30060e950006900693950573950003900002250003900002260006290008480000900000900000900c30980002020004030006050a8898000248000a4900144a06939500039000022900042a000490000230001c31003832005433007435005a9100024c005a9100024d000790000255000790000256007e57069f95060e9500019000019000019000019006ad950693950928980003900002241bb19700022600039000022800083f000a40000c0c000e0e00100f00121000019000019000019006ad950693950602950e309700023e00043f00063500080c000a0e000c0f00019000019006029505739500029000021b00029000021c00061d00080c000a0e00019006939505729500039000022600039000022800062900080c0000900000900000900000900693950e0c97000229000402000603000804000a0500019000020c000e0e00180f002410003211000690000248000690000249004a4a004c4b069f95005a9100024b00044c005a9100024d000790000255000790000256000790000257005a5806ac9506939506029500059000023e00043f000635069f95060e9500069000024a00044b00064c069f95005a9100024b005a9100024c00064d000790000255000790000256000790000257000790000258001c5901565a016807052a08052c14052e2005302c else (if j < 2 then 0x6139506a29506939500039000022900042a000790000255000856000a57000c580693950602950e249700023e00043f06939500059000023f00044006939500059000023f000590000240000642001059000690069f95060e95055996000790000255000456000657069f95060e95000790000256000457000658069f95060e95000790000256000457069f95000790000257000458000a590018490602950572950002900002190e249700021b00029000021c00081d06029500029000021d00041f00069000024900104a0693950573950003900002250e249700022600039000022800082906939500039000022900042b00069000024900069000024a00124b000190000190000190000190005a9106ad950004900002350004580693950e0c9700023f000590000240000643000c0e000e0f001010001211005a91069f95000790000257000458069f95000790000257000790000258000659000c1300069000024900069000024a00069000024b00264c005a9106939500059000023f00059000024000064300069000024900069000024a00069000024b00069000024c00104d00724f000090000201009202013a0301e20402960503360606af9506a39506139500079000025600045700065806a39506139500079000025600045706a395000790000257000458000a5900079006ac95000490000490000490069f95005a9100024b000430000631000832000490000490069f95005a9100024b000430000631000490069f95005a9100024b000430000090000090000090000090069f95005a9100024b000401000602000803000a05069f95005a9100024b000406000490000230001231001832002033002a35005a9100024c005a9100024d00305506ac95000490000490000490069f95005a9100024b0c309800021e000630000831000a32000490000490069f95005a9100024b000430000631000490069f95005a9100024b06029500029000021d00041e000830069f95005a9100024b06029500029000021d00041e000490000230000a31001432001c33002835005a91 else 0x857060e950602950572950ddc9700021900029000021b00029000021c00081d0a4898000255000c56060e95000790000256000457001258060e9506ac9506939500059000023f0004400a4898000255000856060e95000790000256000457060e950a489800025600079000025700065800145900069000024900069000024a00344b005a91069f95060e95000790000256000457000658069f95060e95000790000256000457069f95000790000257000458000a5900069000024900069000024a00069000024b00184c005a9106939500059000023f00059000024000064300069000024900069000024a00069000024b00069000024c00104d00864f00a40100a60200009006af9506a39506139506a29506939500039000022900042a000790000255000856000a57000c5806939506029500059000023e00043f06939500059000023f00044006939500059000023f000590000240000642001059000690069f95060e95055996000790000255000456000657069f95060e95000790000256000457000658069f95060e95000790000256000457069f95000790000257000458000a59001849069f9500079006ac9506939506029500059000023e00043f00063500085506ac950c3098000235000790000255000656001057069f950693950573950e0c97000225000390000226000390000228000829064498000255000790000256000e57001058069f9506ac9506939500059000023f000440064498000255000790000256000a57069f9506449800025700045800105900069000024900344a0693950573950e0c9700022500039000022600039000022800082906939500039000022900042b00069000024900069000024a00124b005a91069f95060e95000790000256000457000658069f95060e95000790000256000457069f95000790000257000458000a5900069000024900069000024a00069000024b00184c005a9106939500059000023f00059000024000064300069000024900069000024a00069000024b00069000024c00104d00884f00a60106af9506a395)) else (if j < 4 then 0x6af9506a39506139506a29506939500039000022900042a000790000255000856000a57000c580693950602950e249700023e00043f06939500059000023f00044006939500059000023f000590000240000642001059000690000490000490000490000490069f9506939500039000022900045706939500059000023f000443000a31000c32000e33001035069f95060e95000790000256000457069f95000790000257000459000a37001c4900049000049000049000049006029500029000021d00029000021f000631000832000a33000c35069f9506ad950693950602950e249700023e00043f000635064498000255000790000256000c57069f9506449800025700045900123700069000024900224a00049000049000049000049006939500039000022900039000022b000631000832000a33000c35060e9506ad950693950602950e249700023e00043f0006350a4898000255000a56060e95000790000256000457060e950a489800025600079000025700065900163700069000024900069000024a00284b005a91069f95060e95000790000256000457000658069f95060e95000790000256000457069f95000790000257000458000a5900069000024900069000024a00069000024b00184c005a9106939500059000023f00059000024000064300069000024900069000024a00069000024b00069000024c00104d00904f00ae0100b00200b20300009000009006af9506a39506139506129506029500029000021d00041e000790000255000856000a57000c5806939506029500059000023e00043f06939500059000023f00044006939500059000023f000590000240000642001059000690069f95060e95055996000790000255000456000657069f95060e95000790000256000457000658069f95060e95000790000256000457069f95000790000257000458000a590018490602950572950ddc9700021900029000021b00029000021c00081d06029500029000021d00041f00069000024900104a005a91060e9506ac950c3098000235000790000255000656 else (if j < 5 then 0x6939500039000022900042a000e550693950573950e0c970002250e249700022600039000022800082906939500039000022900042a000790000255001056002057000790069f95060e9505659600069000024900044a00064b069f95005a9100024b00044c005a9100024d000e550602950572950ddc970002190e249700021b00029000021c00081d06029500029000021d00041e0007900002550010560693950573950e0c970002250e249700022600039000022800082906939500039000022900042a00079000025500079000025600125700325800645a0693950602950e249700023e00043f06939500059000023f00044006939500059000023f000590000240000642001043008201008402008603008804008a0500009000009000009000009006af9506a39506139506a29506939500039000022900042a000790000255000856000a57000c5806a39506139506a29506939500039000022900042a000790000255000856000a5706a39506139500079000025600045700065800125900069006ad95069395060295069f950928980e249700022600039000022800062b00059000023d000a3e000c3f000e40069f95060e95000790000256000457069f95000790000257000458000a59001a4906029504989600029000021900029000021b00029000021c00081d06029500029000021d00041f00069000024900104a06939504a49600039000022500039000022600039000022800082906939500039000022900042b00069000024900069000024a00124b06ad95069395060295005a91000190069f95052498000257000413000490000231092898000232052498000233000c3700059000023d00103e00123f001440069f95060e95000790000256000457069f95000790000257000458000a5900069000024900069000024a00069000024b00264c005a91069f95060e95000790000256000457069f95000790000257000458000a5900069000024900069000024a00069000024b00069000024c00144d00784f009801009a02009c03009e04000090000090000090 else 0x89200089200089200089200009000009000009000009000009006af9506a39506139506a29506939500039000022900042a000790000255000856000a57000c580007900007900602950572950ddc970002190e249700021b00029000021c00081d06029500029000021d00041e000e550010560007900693950573950e0c970002250e2497000226000390000228000829)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_9546 : PLift (Branch 0xf80f40ce020e00e00d00c00a00600200000 0xf80f40ce02fe7febfddfcefbf77fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_9546 (by decide +kernel)⟩

def bitsblock_10875 (_j : ℕ) : ℕ := 0x892004091000238

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_10875 : PLift (Branch 0xf80f40ce000e00e00c00c00a00600200000 0xf80f40ce01fe7febfcdfdefbf77fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_10875 (by decide +kernel)⟩

def bitsblock_10878 (_j : ℕ) : ℕ := 0x992000c91000209

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_10878 : PLift (Branch 0xf80f40cc000e00e00c00c00a00600000000 0xf80f40cd0fff7ffbfddfdefbf77fb1fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_10878 (by decide +kernel)⟩

def bitsblock_10884 (_j : ℕ) : ℕ := 0x793

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_10884 : PLift (Branch 0xf80f40cb080f00e00c00c00a00400200200 0xf80f40cb0fff7ffbfddfdefbf75fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_10884 (by decide +kernel)⟩

def bitsblock_10886 (_j : ℕ) : ℕ := 0x693

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_10886 : PLift (Branch 0xf80f40cb040e00f00c00c00a00400200200 0xf80f40cb07fe7ffbfddfdefbf75fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_10886 (by decide +kernel)⟩

def bitsblock_10889 (j : ℕ) : ℕ := (if j < 2 then (if j < 1 then 0x6aeb97000229001a18001c19001e1b00201c06949500009000009000009000009004b0960002900534961b8d9700022500041b0006310e8497000232066396000233000c01000e0200100300120400059000023c00059000023d6aeb9700023f001a40001c1d00069000024800404905ea9600024a00464b00069005589600024805599600069000024800044900019000019000019005709506949505ea9600049000023200049000023300063500080c000a0e000c0f000e1006949500009006029500049000023206639600023300060400059000023c00059000023e00059000023f000e4000101105589600024800069000024900244a00029000029000029000029006949500019000009005149800023c05149800023f0006110004900002300004900002316a2b97000233000e3500101800121900141b00161c069495000190000090052498000230000490000232052498000233000810000c9100023c00059000023d6aeb9700023f00104000121d000c9100024800069000024900069000024a00304b005c4c00069005589600024805599600069000024800044906949505ea963aba9700023e6aeb9700023f000640055896000248000690000249000c4a6aeb9700024b005a9100024c00184d000c91000254000790000255000790000256011a57069f95000690000c9100024800029000029000029000029006949500009000409105149800023f000405000490000230000490000231000490000233000c35000e1800101900121b00141c06949500009004b096052498000231387a9700023205249800023300080400059000023c00059000023d00059000023f00104000121d000690000248002a4905ea9600024a00304b00409100024c069f950694953b4a97000240000c9100024800069000024900069000024a000a4b3b4a9700024c000e4d000c91000254000790000255000790000256000790000257004a5802465903f85a03fa0803fc1403fe20000892000892001894000208000414000892000c91000208000c94000892000208000414000820000e2c else 0x24800009000009000009000009006949505f6960003900534961b8d9700022500042606639600023300059000023d000a3e05f69600059000023e00043f00104000120100140200160300180406949505f69600059000023e00059000023f000640000805000690000248002449000190000190000190057095069495000590000c9100023c000090066f96000490000233000404000c9100023c00083f000c403aba9700021d00100c00120e00140f00161006949500009000009000009000009000039005349606029500029000021c000425000626066396000233000a01000c02000e0300100400059000023c3aba9700023e00059000023f001840001a11000c9100024800069000024900364a005e4b069f9500019000019000019005709506949504b196000490000230000490000232000490000233000835000a0c000c0e000e0f00101006949505f69600059000023e00059000023f000640000811000c9100024800069000024900069000024a00204b00224c069f95005a9100024b005a9100024c00064d000c91000254000790000255008c56000690055996000290000290000290000290069495000590000c9100023c00039005359604bd9600019000021000042400062506639600023300059000023c000c3d000490000c910002300000900534960003900002250004030d1c9700023000083168ab97000233000c9100023c00059000023d00123f00224000241800261900281b002a1c06949500039000039005359600049004b19600029004999605709500009000020c000418000619000830000a31000490000c910002300000900498960e9097000219000402000490000230000831000c32001824001a25001c26066396000228000c9100023c00059000023d00059000023f00264000281d00544800564905ea9600024a000690000c9100024800029000029000029000029006949500059004bc960e849700023004bc960d1c97000230000431066396000233000a3c00009004bd960d1c9700023106639600023300060400059000023c000a3d001640) else (if j < 3 then 0xe849700023c00083d000c40066f960003900002280004290012180694950005900499960e909700023106639600023300063c0e909700023d000a40066f9600039000022800042900029000021800121900261b00401c00621d00724821819700024905ea9600024a00784b00409100024c005a9100024d00079000025401185505f6960006900558960002480559960a889800024800044900084a05f696000190000190000190057095069495000590000590000c9100023c00043e066f9600039000022800043f000a40000c0c000e0e00100f00121000019000019005709506949504bd9606029500409100023206639600023300063c0004900303980002330e909700021c0ddc9700023c00083e04bd9600059000023c03039800023e00063f00163500180c001a0e001c0f0001900570950694950005900e6c9700023c0000900e6c970002040e6c9700023c00063f000a400000900ddc970002050ddc9700021800029000021b0e909700021c000a1d00160c00180e0570950694950005900e6c9700023c0000900e6c970002040e6c9700023c00063e000a40066f9600039000022800042900100c05709500019000020c00040e00160f003010004e11000c9100024800069000024900664a00684b00409100024c005a9100024d000c91000254000790000255007a56019657004091000258000790000c91000254069f9505659600029000029000029000029006949500059000039021819700022506639600023300063c000090066f9600049000023300040400059000023c00083f00104005709500019000020c00019000020f000190000210000811001a18001c19001e1b00201c0694950000900000900000900000900003900534961b8d97000225000426066396000233000801000a02000c03000e0400059000023c00059000023d00059000023f00164000181d000690000248003c4905ea9600024a00404b069f9505659600069000024900069000024a00064b00084c069f95005a9100024b005a9100024c00064d000790000254005255069f95000690000c91 else (if j < 4 then 0x854000a55000790000c91000254069f95005a9100024b00409100024c005a9100024d000790000254000a55000e56000790000c91000254000690000690000290000290000290000290069495004091000590066f9600409100023300043c04bd9600019000021000059000023c00063d000c3f000e4000101800121900141b00161c00029000029000029006049500059000049004b1960e849700023000043106639600023300083c0004900663960002330001900002100ddc9700023c00083d066f9600009004b096052498000231000404053496000224218197000225000a3300059000023c00059000023d00103f00223500241800261900281b000290000290000390066396000228066f96066f960000900534962181970002250004030e84970002300e9097000231000a330e849700023c0e909700023d0010400012290016180018190002900694950005900e849700023c0003902181970002250663960002330e849700023c00083d066f960498960e84970002300004900002310006330e849700023c00059000023d000c3f001840001a1806949500059000039021819700022506639600023300063c000090066f9600049000023300040400059000023c00083f001040057095212d9700020c00019000020f000190000210000811000290000218001c1900381b00521c007c1d00944800964905ea9600024a000690000290000290000290000290069495004091066f9600039000022800043f000640000818000a19000c1b000e1c00029000029000029006049500059000049004b1960e849700023000043106639600023300083c0004900e90970002310663960002330ddc9700023c00083d066f9600039000022800059000023c00059000023d00083f001a35001c18001e1900201b0002900002900694950005900e849700023c0e909700023d066f960001902181970002250e84970002300e90970002310008330e849700023c0e909700023d000e3f0014400016180018190002900694950005900e849700023c04bd960e9097000231066396000233 else 0x892000892000892061295000790000790069f95005a9100024b00409100024c005a9100024d)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_10889 : PLift (Branch 0xf80f40cb030e00e00d00d00a00400200200 0xf80f40cb03fe7febfddfdefbf75fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_10889 (by decide +kernel)⟩

def bitsblock_11926 (j : ℕ) : ℕ := (if j < 2 then (if j < 1 then 0x25500079000025600b85701c258000790000c9100025406ac9506939506029500059000023e00043f000635069f9505659600069000024900069000024a00064b00084c069f95005a9100024b005a9100024c00064d00079000025400185506ac9506939506029500059000023e00043f000635069f95000190000190000190000190069395092898000390000224000390000226000390000228000829000a0c000c0e000e0f00101006939506029500059000023e00043f06939500059000023f000440000a11000c9100024800069000024900069000024a00224b00244c069f95005a9100024b005a9100024c00064d000c9100025400079000025500365606ac9506939506029500059000023e00043f000635000690055896000248055996000690000248000449000190000190000190000190069395000090000c91000205000390000224000390000226000390000228000a29000c0c000e0e00100f00121006939506029500059000023e00043f06939500059000023f000440000a1105589600024800069000024900224a0693956aeb97000229000c9100024800069000024900069000024a000a4b00344c00069005589600024805599600069000024800044906ac950693956aeb9700023f000440055896000248000690000249000a4a6aeb9700024b005a9100024c00164d000c91000254000790000255000790000256005857069f95000690000c9100024806029506939500009000009005249800020300040400059000023c00059000023d000a3f06939500059000023f00044000101d00069000024800144905ea9600024a001a4b069f9506029506939500019000019005249800020f000410000c9100023c00059000023d000a3f3b4a97000240000e1d000c9100024800069000024900069000024a00164b00184c069f950693956aeb9700023f3b4a97000240000c9100024800069000024900069000024a000c4b3b4a9700024c00104d000c91000254000790000255000790000256000790000257004c5800f65903ee5a03f00803f21403f42003f62c else 0x121000019000019000019006ad950693950602950e309700023e00043f00063500080c000a0e000c0f0001900001900602950000900ddc970002050ddc9700021800029000021b00029000021c000a1d000c0c000e0e0001900693950000900e0c970002050e0c97000224000390000226000390000228000a29000c0c0000900000900000900000900693950e0c97000229000402000603000804000a0500019000020c000e0e001c0f002c10003a11000c9100024800069000024900524a009e4b069f95005a9100024b00044c005a9100024d000c9100025400079000025500aa5600069005599606029500029000029000029006ad950693950004900004900573950e24970002240e30970002250006300008310524980002280e249700023c0e309700023d00103f00123500141800161900181b00029000029005d29606939509289868ab97000233000c9100023c00059000023d00083f000a40000c18000e190002900693950573950e2497000224000390000225000390000228000829000a180693950573950003900002240e3097000225000390000228000829000290000218000c1900181b00281c00421d00444800464905ea9600024a000690000c91000248069395055996218197000225000390000226000390000228000829000690000248000c4905ea9600024a00124b00069005589600024805599600069000024800044900019000019000019000019006ad9505ea9639fa970002326a2b9700023300064000080c000a0e000c0f000e100001900001900001900693950000900e0c970002050e0c970002240e3097000226000390000228000a29000c0c000e0e00100f00019000019006ad9505ea9639fa970002326a2b9700023300063500080c000a0e00019006ad9505ea9639fa970002326a2b9700023300063500080c00009000009000009000009006ad95000490000235000402000603000804000a0500019000020c000e0e00180f002410003611055896000248000690000249004a4a6a2b9700024b00544c005a9100024d000c91000254000790) else (if j < 3 then 0x248000690000249000e4a00104b001a30001c31001e3200049000049005f6960006900558960002480559960a889800024800044900084a0c309800022a000c30000e3100049005f6960006900558960002480559960a889800024800044900084a06939500039000022900042a000e3005f6960006900558960002480559960a889800024800044900084a06939500039000022900042a000490000230001031002032003033005035005a9100024c005a9100024d000c91000254000790000255005a5600ce57000790000c91000254069f9505659606029500029000029000029006ad950693950004900000900000900e24970002240001900002250006300008310524980002280e249700023c0e309700023d00103f00123500141800161900181b00029000029005d29606939500009009289800020400059000023c00063f0008400571950ddc9700020c00019000020f0001900002100008110012180014190002900693950573950e2497000224218197000225000390000228000829000a18000090000090000090000090069395030398000229000401000603000804000a05000290000218000e19001a1b00301c004a1d000690000248004e4905ea9600024a00524b069f95005a9100024b00044c005a9100024d000790000254005c55069f95000690000c9100024800009000009000009000009006ad950693950559961b8d9700022500039000022600039000022800083f000a40000c01000e0200100300120400009000009000009006ad950693950602950e249700023e00043f000635000801000a02000c0300009000009006ad9506939506029500059000023e00043f000640000801000a020000900693950559960e0c97000225000390000226000390000228000829000a010693950571950003900002250e2497000226000390000228000829000090000201000c0200180300240400320500069000024800484900019000019000019000019006ad9506939509289800039000022403039800022600039000022800083f000a40000c0c000e0e00100f else 0x89200089200089200089206129500079000079006ac95000490000490000490069f95005a9100024b000430000631000832000490000490000290000290000290000290069f950c309800024b00041800061900081b000a1d05ea9600021e000e30001031000490069f95005a9100024b000430069f95005a9100024b000490000230000631000c32001e33002835005a9100024c005a9100024d002e54003055000790000c9100025406ac95000490000490000490069f95005a9100024b000430000631000832000490000490069f95005a9100024b000430000631000490069f95005a9100024b000430000090000090000090000090069f95005a9100024b000401000602000803000a05069f95005a9100024b000406000490000230001231001832002033002a35005a9100024c005a9100024d000790000254003255003656000790000c9100025406ac9500049000049000049000069000069006029506939509289805739500039000022421819700022500062600059000023c00059000023d000c3f000e1d00104800124905ea9600024a00069006939505659621819700022500039000022600062900084821819700024905ea9600024a000e4b0024300026310028320004900004900006900006900002900002900c309800021b00041d00064800084905ea9600024a0c309800022a000e30001031000490000690000690069395057395000390000224218197000225000390000226000829000a48000c4905ea9600024a06939500039000022900042a001430000690000690069395057395000390000224218197000225000390000226000829000a48000c4905ea9600024a06939500039000022900042a000490000230001631002c32003e33006835005a9100024c005a9100024d00079000025400705506ac9500049000049000049005f6960006900558960002480559960a889800024800044900084a05f696069395057395000390000224000390000225000390000226000829000c91))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_11926 : PLift (Branch 0xf80f40cb020e00e00d00c00a00400200200 0xf80f40cb02fe7febfddfcefbf75fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_11926 (by decide +kernel)⟩

def bitsblock_12941 (_j : ℕ) : ℕ := 0x892004091000238

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_12941 : PLift (Branch 0xf80f40cb000e00e00c00c00a00400200200 0xf80f40cb01fe7febfcdfdefbf75fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_12941 (by decide +kernel)⟩

def bitsblock_12944 (_j : ℕ) : ℕ := 0x992

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_12944 : PLift (Branch 0xf80f40ca000e00e00c00c00a00400200000 0xf80f40ca0fff7ffbfddfdefbf75fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_12944 (by decide +kernel)⟩

def bitsblock_12945 (_j : ℕ) : ℕ := 0x992

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_12945 : PLift (Branch 0xf80f40c8000e00e00c00c00a00400000000 0xf80f40c90fff7ffbfddfdefbf75fb1fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_12945 (by decide +kernel)⟩

def bitsblock_12946 (_j : ℕ) : ℕ := 0x99200099200099200089200409100023800089200089200089200089200269400020800041400062000082c000892000892000892002494000208000414000620000892000892000c94000208000414000892000c91000208000c94000892000208000414000820000e2c00163800204400069300025000079300025c002809002a15002c21

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_12946 : PLift (Branch 0xf80f40c0000e00e00c00c00800400000000 0xf80f40c70fff7ffbfddfdef9f77fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_12946 (by decide +kernel)⟩

def bitsblock_12991 (_j : ℕ) : ℕ := 0x992000992000992000992000892004091000238004d9100024400089200089200089200089206af95004091000258069f95060e9506ac9500049000049000049006029505d29600029000021d00041e000630000831000a3200049000049006939506639600039000022900042a00063000083100049006939506639600039000022900042a00063006939506639600039000022900042a000490000230000831001032001a330026350693950602950005900a889800023e000590000590000490000490054498000190000290000219000c91000224054498000225000826000a30000c3109489800023206849800022800123c00143d0a889800023e001840094898000390000226000390000228000629000c9100024800069000024900264a00284b06939506029500069000024a00044b00064d003036000c91000254000790000255005c56005e57069f95060e95000790000256000457000658006659069f95060e9506ad9500059000059000059006029505de9600029000021c00041e00063c00083d000a3e000590000590069395066f9600039000022800042a00063c00083d000590069395066f9600039000022800042a00063c069395066f9600039000022800042a00059000023c00083d00103e001a3f00264006939506029500069000024a00044b06939500069000024b00044c000a4d000c91000254000790000255003656003857004091000258069f95060e95000790000256000457069f95000790000257000458000a5900465a00b00800b21400b42000b62c004091000238000892000892000892000c94000208000414000620000892000892000c94000208000414000892000c91000208000c94000892000208000414000820000e2c000892000892000c94000208000414000892000c91000208000c94000892000208000414000820000892000c91000208000c94000892000208000414000c94000c91000208000892000214000620000e2c001c3800324400ec5000079300025c00f40900f61500f82100fa2d004091000239004d91000245

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_12991 : PLift (Branch 0xf80f4080000e00c00c00c00800400000000 0xf80f40bf0fff7fdbffdffefbf77fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_12991 (by decide +kernel)⟩

def bitsblock_13246 (_j : ℕ) : ℕ := 0x992004091000239004d91000245005a91000251

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_13246 : PLift (Branch 0xf80f4000000c00c00c00c00800400000000 0xf80f407f0ffd7ffbffdffefbf77fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_13246 (by decide +kernel)⟩

def bitsblock_13253 (_j : ℕ) : ℕ := 0xa92000c9100020a001991000216

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_13253 : PLift (Branch 0xf80f0000000c00c00c00c00800000000000 0xf80f30ff0fff7ffbffdffefbf73fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_13253 (by decide +kernel)⟩

def bitsblock_13259 (_j : ℕ) : ℕ := 0x3391

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_13259 : PLift (Branch 0xf80e8000000c00c00c00800c00000000000 0xf80ef0ff0fff7ffbffdfbefff77fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_13259 (by decide +kernel)⟩

def bitsblock_13263 (_j : ℕ) : ℕ := 0xa92

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_13263 : PLift (Branch 0xf80e7000000c00c00c00800800400400400 0xf80e70ff0fff7ffbffdfbefbf77fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_13263 (by decide +kernel)⟩

def bitsblock_13265 (j : ℕ) : ℕ := (if j < 4 then (if j < 2 then (if j < 1 then 0x23e0900089200089200089200089200089200199400020800041400062000082c000a3800089200089200089200089200259400020800041400062000082c000892000892000892002594000208000414000620000892001991000214000892002594000208002594000892000208000414000820000c2c001438001e4400069300025000079300025c00099200020900301502702100099200089200089200089200089200089200199400020800041400062000082c000a3800089200339100022c000892000892000892001994000208000414000620000892001991000214000892001894000208000c94000892000208000414000820000c2c00143800184400069300025000079300025c00280900199100021500089200089200089200089200089200199400020800041400062000082c000a3800089200339100022c000892000892000892001994000208000414000620000892000892001994000208000414000892001994000208001994000892000208000414000820000e2c001638001a4400069300025000079300025c000992000209000992000215002e21005a2d02ce3900099200199100021500099200089200089200089200089200089200259400020800041400062000082c000a3800059300024400069300025000079300025c00120900089200089200089200089200089200259400020800041400062000082c000a3800059300024400069300025000079300025c00099200020900141500282100339100022d00099200089200089200089200089200089200199400020800041400062000082c000a3800059300024400069300025000079300025c00120900199100021500089200089200089200089200089200199400020800041400062000082c000a3800059300024400069300025000079300025c00099200020900099200021500162100089200089200089200089200089200199400020800041400062000082c000a3800059300024400069300025000079300025c00099200020900199100021500099200022100182d004439007245037051 else 0x52298000233000401000602000803000a0400059000023c00059000023e00103f00009005229800020400059000023c00059000023e00059000023f000a40001c1100069000024805e99600024900069000024a00244b00864c06a095005a9100024c00044d00079000025400079000025500905606a095060e95060195068796000090000090000090000090069495052298000233000401000602000803000a0400059000023c00059000023e00103f06879600059000023f000440001611000690000248000690000249001c4a060e9500069000024a00044b00224c06a095005a9100024c00044d000790000254000790000255000790000256002e57060e95000690000390000390000390000390069595057095000490000230000490000231000490000232000835000a24000c25000e2600102806019506949500029000029005b99600021900041b057095000490000230000490000231000632000c2800059000023c00103d06019500059000023d00043e06019500059000023d00059000023e000640001c29002e48000390000390000390000390069595057095000490000230000490000231000490000232000835000a24000c25000e26001028060195000090000090000090000090069495052896000490000232000433000601000802000a03000c0400059000023c00103d06019500059000023d00043e06019500059000023d00059000023e000640001c2900069000024800304900604a067b9600024b060e9506949505709500049000023000049000023121f9970002320008336b4b9700023500069000024800069000024900104a060e9500069000024a00044b00164c060e9506959506019500059000023d3aba9700023e00063f6b4b97000240000690000248000690000249000e4a060e9500069000024a00044b6b4b9700024c00164d00079000025400079000025500079000025600079000025700985801aa5901f05a021008021214000892001894000208000c94000892000208000414000820021c2c022438022e4400069300025000079300025c) else (if j < 3 then 0x79006ad95005a9100024d00045400065500079006ad95005a9100024d00045406ad95005a9100024d000790000254000655000c5600079006ad95005a9100024d00045406ad95005a9100024d00079000025400065506ad95005a9100024d00079000025400079000025500085600145700079006ad95005a9100024d00045406ad95005a9100024d00079000025400065506ad95005a9100024d00079000025400079000025500085606ad95005a9100024d000790000254000790000255000790000256000a57001e5800079006a095060e950564960ca0980002480ca09800024900064a060e950ca09800024a00044b000c4c06a095005a9100024c00044d00125406a095060e95000390000390000390000390069595057095000490000230000490000231000490000232000835000a24000c25000e260010280601950000900000900000900000900694950528961c0597000232000433000601000802000a03000c0400059000023c00103d06019500059000023d00043e06019500059000023d00059000023e000640001c2900069000024800069000024900324a060e9500069000024a00044b00384c06a095005a9100024c00044d00079000025400405506a095000690000390000390000390000390069595057095000490000230000490000231000490000232000835000a24000c25000e2600102806019506949500029000029005b99600021900041b057095000490000230000490000231000632000c2800059000023c00103d06019500059000023d00043e06019500059000023d00059000023e000640001c29002e4805e99600024900039000039000039000039006959505709500049000023000049000023121f997000232000835000a24000c25000e260010280601950000900000900000900000900694950528961c0597000232000433000601000802000a03000c0400059000023c00103d3aba9700023e06019500059000023d3aba9700023e000640001a2900069000024800069000024900304a060195069595000090000090000090000090067b96 else 0x69000024b11549700024c00104d00124f00160100180200009006af95004d9100025906059500059005dd9600023d05de9600059000023d00043e10f49700023f11549700024000029006a39500339100025700079000025800061f00059000023d00059000023e10f49700023f11549700024000104300069000024900069000024a10f49700024b11549700024c00244d00264f002a0106af95004d9100025906059500059005dd9600023d05de9600059000023d00043e10f49700023f11549700024000019006a39500339100025700079000025800061300059000023d00059000023e10f49700023f11549700024000104300069000024900069000024a10f49700024b11549700024c00244d00264f000090000201002c0200580300720400940500a80606af95004d9100025906a39500339100025706139500199100025500079000025600079000025700085806a39500339100025700079000025800065900125a001607010608001991000214000c9400089200020800089200021400062001102c025e3802684402805000079300025c00099200020902921503be2103c22d042239004d9100024500099200099200099200089200089200089200089200089200259400020800041400062000082c000a3800089200339100022c000892000892000892002494000208000414000620000892001991000214000892000c94000208000c94000892000208000414000820000c2c00143800184400069300025000079300025c002809002a15002c2100339100022d00099200199100021500099200089200089200089200089200089200199400020800041400062000082c000a3800089200089200089200089200269400020800041400062000082c00089200089200089200249400020800041400062000089200089206af9506a39506139506ae9506959506019500059000023d00059000023e00063f06019500059000023d00059000023e00059000023f000840001042000790000254000790000255001656061395000790000256000457001c58001e59000790)) else (if j < 6 then (if j < 5 then 0x64c06949511549700024006949511549700024000044300069000024910c49700024a00069000024b11549700024c00104d00184f001c01001e0200009006af95004d9100025904c89606069500069000024a00069000024b00064c04b09611549700024004b09611549700024000044300069000024900069000024a00069000024b11549700024c00104d00184f001c0106af95004d9100025906969506069510049700024a00069000024b00064c06949511549700024006949511549700024000044300069000024910c49700024a00069000024b11549700024c00104d00184f000090000201001e02003c03005c04008205009e0606af95004d9100025906a39506139500079000025500079000025600065706139500079000025500079000025600079000025700085806a39500079000025700079000025800065900165a001a07014408000c94000892000208000414014a2000089200009000009000009000009000009006af9506a39500339100025700079000199100025504b09606059500069004bc960eb49700023f00044900019004bc960eb49700023f00041100069000024900084a000e4d04bc960eb49700022900042a0004900002310004900002320018330573950eb49700023300043504b09600049000023300049000023500063600079000025500265606139500199100025500079000025600065700305800345a06059504bc9600059000023f000590000240000642000843003e0100400200420300440400460500009000009000009000009006af95004d9100025906059504c89600069000024b00069000024c00064d00084f000c01000e0200100300120400009000009000009006af95004d9100025906059504a49610f49700023f04a49610f49700023f00044004a49610f49700023f00059000024000064300069000024900069000024a10f49700024b00069000024c00164d00184f001c01001e0200200300009000009006af95004d9100025906059504b09611549700024004b09611549700024000044300069000024900069000024a else 0x41400062000082c000a38004d9100024400089200339100022c000892000892000892002594000208000414000620000892001991000214000892001994000208001894000892000208000414000820000c2c00143800089200089200089200269400020800041400062000339100022c00089200199100021400089200009000009000009000009000009006af9506a39500079006ad950006900694950602950e849700023e00059000023f00064000084906949506a0950498960e849700023200043305dd9600023d0e849700023e05449800023f000c4000069000024900104a0694950602950e849700023e6aeb9700023f00064000069000024900069000024a000c4b04bc9606a09504b0960e849700023200043309509800023d00083e066f9600023f11549700024000069000024900069000024a00069000024b00144c003a4d003c550602950572950e849700021c00041d04989600029000021c00029000021d00061e000790000255000e56004c57000790069495069f95000490000233000435069f95000490000233000490000235000636000c55069495069f95000490000233000435069f95000490000233000490000235000636000790000255000e5606139500079000025500079000025600065700225800705a0695950605950e849700023e00059000023f00064004bc9600059000023e00059000023f000590000240000842001043008201008402008603008804008a0500009000009000009000009006af95004d9100025906969506069510049700024a00069000024b00064c04c89600069000024a00069000024b00069000024c00084d00104f001401001602001803001a0400009000009000009006af95004d9100025906969504c89600069000024a00069000024b00064c06949504989610c49700023e00059000023f00064006949500059000024000044300069000024910c49700024a00069000024b00069000024c00144d001c4f00200100220200240300009000009006af95004d9100025906969506069510049700024a00069000024b) else (if j < 7 then 0x21b05429800021c00059000023d000a3e00103f06a09500049000023300043500200100220200240300260400059006a095095098057495000490000230000431095098000490000231000432000a28000c3d06a09509509805749500049000023000043105429800023200082800059000023d000c3e09509806a09505749500049000023000049000023200063300081000059000023d00059000023e000e3f06a09505749500049000023000049000023100049000023200083300059000023d00059000023e00059000023f00104000380500069000024800624906069500069000024900044b00684c006a4d06849805729500029000021800029000021900061b06849800029000021b00041c05729500029000021800029000021900029000021b00029000021c000a1d00161e000790000254000790000255008656008857060e95069495069f95057495000490000230000490000231000490000232000833069f95000490000233000435000e36000790000254000790000255001456060e95000790000256000457001a5800a45906a395060e9506ad9506949506069500069000024900069000024a00069000024b00084c000a4d000790000254000790000255001056001257060e9506ad9506949506069500069000024900069000024a00069000024b00084c000a4d000790000254000790000255001056060e9500079000025600045700165806a395060e95000790000256000457060e95000790000256000790000257000658000c5900365a00dc0800de1400e020000892000892001894000208000414000892001894000208000c94000892000208000414000820000e2c00f03800089200089200089200249400020800041400062000339100022c000892000892000c94000208000414000892000c94000208000c94000892000208000414000820000892000c94000208000c94000892000208000414000c94000892000208000892000214000620000e2c001c38002644011a5000079300025c012a09000892000892000892000892000892001994000208 else 0x99200339100022d00099200099200099200089200089200089200089200089200259400020800041400062000082c000a38004d9100024400089200089200089200089200249400020800041400062000082c000892000892000892002494000208000414000620000892001991000214000892000c94000208000c94000892000208000414000820000c2c001438000892000892000892000c94000208000414000620000892001991000214000892000c94000208000c94000892000208000414000820000c2c000892001991000214000892000c94000208000c94000892000208000414000820000892000c94000208001991000214000c94000892000208000892000214000620000c2c001838002c44004a5000079300025c005a09005c15005e2100099200199100021500099200089200089200089200089200089200199400020800041400062000082c000a38004d9100024400089200339100022c00089200089200089206af9506a395060e9506ae9506949506069500009000009000009000009000059000059006029534d2970002191ea59700021b00029000021c00083d000a3e00059006a09506849800023300043d0602950002900002191ea597)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_13265 : PLift (Branch 0xf80e6080000e00c00c00800800400400000 0xf80e60ff0fff7ffbffdfbefbf77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_13265 (by decide +kernel)⟩

def bitsblock_15208 (j : ℕ) : ℕ := (if j < 1 then 0x29000021d00064900084a6b4b9700024d6a2b9700022a000e0100100200120300140500069005e9960002490005903aba9700023e066f9600023f00069000024900084a6a2b9700024b6b4b9700024d001006000490000230000490000231000490000232002c336b4b9700023500303600079000025400079000025500665600069005ea9600069000059005de9600059006939500049000039006019534d297000219000090000202000624001991000225003391000226000c3000199100023100103306019534d29700021900029000021b00061c00183c001a3d001c3e00339100023f004d9100024000224800244900264a00339100024b00069000199100024900069005ea963aba9700023e6aeb9700023f6b4b970002400008480000900000900000900000900005903aba9700023e6aeb9700023f6b4b97000235000801000a02000c03000e040005903aa29700023d3aba9700023e6aeb9700023f6b4b97000240000a05000690000248001c4900264a6aeb9700024b002c4d0693956a2b970002336b4b97000235000636000790000254001991000255000790000256006257011e5801ea5902165a021a08021c14021e2002202c022238004d91000244005a9100025000089200339100022c000892000892000892000c94000208000414000620000892001991000214000892000c94000208000c94000892000208000414000820000c2c001438004d91000244000892000892000892000c9400020800041400062000339100022c000892001991000214000892000c94000208000c94000892000208000414000820000892000c94000208001991000214000c94000892000208000892000214000620000c2c001838000892001991000214000892000c94000208000c9400089200020800041400082000339100022c000892000c94000208001991000214000c94000892000208000892000214000620000c9400089200020800199100021400089200022000082c001438002244004450005e5c028609028815028a21028c2d028e39004d91000245005a91000251 else (if j < 2 then 0x631000c32001433004d91000240001848001a4900339100024b005a9100024c00204d060195000590066f9600023f067096000590004d91067c9606939565ab970002330ca09800024839529700024900084b000a4c000c3c05dd9600023d00103f0012403aba9700024d000290000218001a1906019500029000021900041b06019500029000021900029000021b00061c3aba9700021d00281e008c54000690067b9600024b067c9600069000059000059037d29700023d00043e066f9600023f06939506709665ab97000229000490000230000490000231000490000232000a33000c4000144800199100024900184b001a4c0006903aa29700024900339100024b005a9100024c00084d06019539529700021906019539529700021900041b06019539529700021900029000021b00061c3aba9700021d00101e00079000025400385500c65600339100025700079000069005ea96000690068896004d9100024000044800064900084a067b9600024b0006900019910002490006900688966b4b970002400004480688966b4b97000240000690000248000649000c4a0006900688966b4b970002400004480019910002490688966b4b9700024000069000024800069000024900084a00104b00204d06939500059005de9600059000069005e99600024905ea9600039000199100022506019534d2970002190004260ca098000248000a49000c4a6a2b9700024b00123c00143d00163e066f9600023f6b4b9700024d0004900002300004900002310004900002320022336b4b97000235002636005254001991000255000690000690000690068896004d910002403aba9700021d000648000849000a4a067b9600024b0006900006900688966b4b970002400004480006493aba9700024a0006900688966b4b970002400004480000900000900000900000900688966b4b97000235000401000602000803000a040688966b4b970002400004050006900002480012493aba9700024a001a4b00244d069395000090000090000090000090000690000690000590066f9600023f else 0x99200099200099200099200099200089200089200089200089200089206af95004d9100025900079000079000079006ad95005a9100024200045400065500085600339100025700079000199100025500079006ad95005a9100024200045406ad95005a91000242000790000254000655000c5600079006ad95005a9100024200045400199100025506ad95005a91000242000790000254000790000255000856001057002058000790001991000255000790000690067b9600024b067c9600069005f69600059000059006939500049000019000339100020f000090000201000090000202000090000203000a3000039006019537d29700021900009000020200062406019500019000020e000390000224000625003391000226000490000230001231001e3306019537d29700021900029000021b00061c00263c00283d002a3e066f9600023f06939506709665ab97000229000490000230000490000231000490000232000a33000c40003a4805e996000249003e4b00404c00069000069006939500049000049005e9963aa29700021100043000063100049005f6963aba9700021d00043005f6963aba9700021d000490000230))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_15208 : PLift (Branch 0xf80e6000000c00c00c00800800400400000 0xf80e607f0ffd7ffbffdfbefbf77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_15208 (by decide +kernel)⟩

def bitsblock_15867 (_j : ℕ) : ℕ := 0xa92000c9100020a

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_15867 : PLift (Branch 0xf80e4000000c00c00c00800800400000000 0xf80e50ff0fff7ffbffdfbefbf77fb3fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_15867 (by decide +kernel)⟩

def bitsblock_15870 (_j : ℕ) : ℕ := 0xa92001991000216

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_15870 : PLift (Branch 0xf80e0000000c00c00c00800800000000000 0xf80e30ff0fff7ffbffdfbefbf73fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_15870 (by decide +kernel)⟩

def bitsblock_15873 (j : ℕ) : ℕ := (if j < 2 then (if j < 1 then 0x414000892000c91000208001894000892000208000414000820000e2c001638001a4400089200339100022c00409100023800089200089200089200249400020800041400062000339100022c000892000892001894000208000414000892000c91000208001894000892000208000414000820000892000c91000208001894000892000208000414001894000c91000208000892000214000620000e2c001c38002644002c5000079300025c000c9100020900099200021500502100562d00bc3901244500099200099200099200089200409100023800089200339100022c000892000892000892002494000208000414000620000892001991000214000892000c91000208000c94000892000208000414000820000c2c00143800184400069300025000079300025c00200900221500242100339100022d004091000239000992001991000215000992000c9100020900089200089200089200089200089200249400020800041400062000082c000a3800089200339100022c000892000892000892002494000208000414000620000892001991000214000892001894000208001894000892000208000414000820000c2c00143800184400069300025000079300025c000992000209002a15002e2100339100022d000992000c9100020900199100021500089200409100023800089200089200089200089200249400020800041400062000082c000892000892000892002494000208000414000620000892000892001894000208000414000892000c91000208001894000892000208000414000820000e2c00163800204400069300025000079300025c000c91000209000992000215002c2100089200409100023800089200339100022c000892000892000892002494000208000414000620000892001991000214000892000c91000208001894000892000208000414000820000c2c00143800184400069300025000079300025c000c9100020900199100021500099200022100262d005839008c4500b65101e05d030c0a030e1603102200339100022e00409100023a else 0x208000892000214000620000c9400089200020800199100021400089200022000082c001438002244002e5000565c000992000209007615007a21007e2d012239012645005a9100025100099200339100022d00409100023900099200099200099200089200089200089200089200089200249400020800041400062000082c000a3800089200339100022c000892000892000892002494000208000414000620000892001991000214000892000c91000208000c94000892000208000414000820000c2c00143800184400089200339100022c000892000892000892002494000208000414000620000892001991000214000892000c91000208000c94000892000208000414000820000c2c00143800089200089200089200249400020800041400062000339100022c000892001991000214000892000c91000208000c94000892000208000414000820000892000c91000208001991000214000c94000c91000208000892000214000620000c2c001838002244003a5000079300025c00600900621500642100339100022d000992001991000215000992000c9100020900089200409100023800089200089200089200089200249400020800041400062000082c000892000892000892001894000208000414000620000892001991000214000892001894000208001894000892000208000414000820000c2c001438001e4400089200089200089200089200249400020800041400062000082c004091000238000892000892000892002494000208000414000620000892001991000214000892001894000208001894000892000208000414000820000c2c000892001991000214000892001894000208001894000892000208000414000820000892000c94000208001991000214000c94000892000208000892000214000620000c2c001838002c4400385000079300025c000992000209005e15006221000992000c9100020900199100021500089200409100023800089200339100022c000892000892000892001894000208000414000620000892000892001894000208) else (if j < 3 then 0x41400062000082c000892000892000892001894000208000414000620000892001991000214000892000c91000208000c94000892000208000414000820000c2c001438001e44005a91000250000892000892000892000892000c9400020800041400062000082c004091000238000892000892000892000c94000208000414000620000892001991000214000892000c91000208000c94000892000208000414000820000c2c000892001991000214000892000c91000208000c94000892000208000414000820000892000c91000208001991000214000c94000c91000208000892000214000620000c2c001838002c44000892000892000892000c94000208000414000620000892001991000214000892000c91000208000c94000892000208000414000820000c2c004091000238000892001991000214000892000c91000208000c94000892000208000414000820000892000c91000208001991000214000c94000c91000208000892000214000620000c2c000892000c91000208001991000214000c94000c91000208000892000214000620000c94000c9100020800199100021400089200022000082c001438002c44004250007a5c009e0900a01500a221000992001991000215000992000c9100020900089200409100023800089200339100022c000892000892000892001894000208000414000620000892001991000214000892001894000208001894000892000208000414000820000c2c001438001844005a9100025000089200339100022c00409100023800089200089200089200189400020800041400062000339100022c000892001991000214000892000c94000208000c94000892000208000414000820000892000c94000208001991000214000c94000892000208000892000214000620000c2c00183800224400089200089200089200249400020800041400062000339100022c004091000238000892001991000214000892000c94000208000c9400089200020800041400082000339100022c000892000c94000208001991000214000c94000892 else 0xa92000a92000a9200099200409100023900099200339100022d000992000992000992000892004091000238000892000892000892000892001894000208))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_15873 : PLift (Branch 0xf80c0000000c00c00800800800000000000 0xf80df0ff0fff7ffbfbdffefff77fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_15873 (by decide +kernel)⟩

def bitsblock_16662 (_j : ℕ) : ℕ := 0xa9200339100022e00409100023a004d91000246

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_16662 : PLift (Branch 0xf8080000000c00800800800800000000000 0xf80bf0ff0fff7fbbffdffefff77fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_16662 (by decide +kernel)⟩

def bitsblock_16669 (_j : ℕ) : ℕ := 0xa9200409100023a004d91000246005a91000252

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_16669 : PLift (Branch 0xf8000000000800800800800800000000000 0xf807f0ff0ffb7ffbffdffefff77fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_16669 (by decide +kernel)⟩

def bitsblock_16676 (_j : ℕ) : ℕ := 0xb92000c9100020b001991000217002691000223

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_16676 : PLift (Branch 0xf0000000000800800800800000000000000 0xf70ff0ff0fff7ffbffdffef7f7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_16676 (by decide +kernel)⟩

def bitsblock_16683 (_j : ℕ) : ℕ := 0xb9200199100021700269100022300339100022f

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_16683 : PLift (Branch 0xe0000000000800800800000000000000000 0xef0ff0ff0fff7ffbffdf7efff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_16683 (by decide +kernel)⟩

def bitsblock_16690 (_j : ℕ) : ℕ := 0xb9200269100022300339100022f00409100023b

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_16690 : PLift (Branch 0xc0000000000800800000000000000000000 0xdf0ff0ff0fff7ffbf7dffefff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_16690 (by decide +kernel)⟩

def bitsblock_16697 (_j : ℕ) : ℕ := 0xb9200339100022f00409100023b004d91000247

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_16697 : PLift (Branch 0x80000000000800000000000000000000000 0xbf0ff0ff0fff7f7bffdffefff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_16697 (by decide +kernel)⟩

def bitsblock_16704 (_j : ℕ) : ℕ := 0xb9200409100023b004d91000247005a91000253

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_16704 : PLift (Branch 0x0 0x7f0ff0ff0ff77ffbffdffefff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_16704 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem complete : Branch 0 fullBoard :=
 (joinBranch 0x0 0x7ffbffdffefff7ffbffdffefff7ffbffdffe 8 9 (by decide) (by decide)
 block_1.down
 (joinBranch 0x0 0x7ffbffcffcfff7ffbffdffefff7ffbffdffe 8 10 (by decide) (by decide)
 block_3.down
 (joinBranch 0x0 0x7ffaffcff8fff7ffbffdffefff7ffbffdffe 8 11 (by decide) (by decide)
 block_5.down
 (joinBranch 0x0 0x6ffaffcff0fff7ffbffdffefff7ffbffdffe 9 10 (by decide) (by decide)
 block_7.down
 (joinBranch 0x0 0x6ff8ff8ff0fff7ffbffdffefff7ffbffdffe 9 11 (by decide) (by decide)
 block_9.down
 (joinBranch 0x0 0x4ff8ff0ff0fff7ffbffdffefff7ffbffdffe 10 11 (by decide) (by decide)
 block_11.down
 (joinBranch 0x0 0xff0ff0ff0fff7ffbffdffefff7ffbffdffe 7 11 (by decide) (by decide)
 (joinBranch 0x80000000000800000000000000000000000 0xff0ff0ff0fff7ffbffdffefff7ffbffdffe 6 11 (by decide) (by decide)
 (joinBranch 0xc0000000000800800000000000000000000 0xff0ff0ff0fff7ffbffdffefff7ffbffdffe 5 11 (by decide) (by decide)
 (joinBranch 0xe0000000000800800800000000000000000 0xff0ff0ff0fff7ffbffdffefff7ffbffdffe 4 11 (by decide) (by decide)
 (joinBranch 0xf0000000000800800800800000000000000 0xff0ff0ff0fff7ffbffdffefff7ffbffdffe 3 11 (by decide) (by decide)
 (joinBranch 0xf8000000000800800800800800000000000 0xff0ff0ff0fff7ffbffdffefff7ffbffdffe 2 11 (by decide) (by decide)
 block_18.down
 (joinBranch 0xf8000000000800800800800800000000000 0xfb0ff0ff0fff7ffbffdffefff77fbffdffe 1 11 (by decide) (by decide)
 block_20.down
 (joinBranch 0xf8000000000800800800800800000000000 0xf90ff0ff0fff7ffbffdffefff77fb7fdffe 0 11 (by decide) (by decide)
 block_22.down
 (joinBranch 0xf8000000000800800800800800000000000 0xf80ff0ff0fff7ffbffdffefff77fb7fd7fe 7 10 (by decide) (by decide)
 (joinBranch 0xf8080000000c00800800800800000000000 0xf80ff0ff0fff7ffbffdffefff77fb7fd7fe 6 10 (by decide) (by decide)
 (joinBranch 0xf80c0000000c00c00800800800000000000 0xf80ff0ff0fff7ffbffdffefff77fb7fd7fe 5 10 (by decide) (by decide)
 (joinBranch 0xf80e0000000c00c00c00800800000000000 0xf80ff0ff0fff7ffbffdffefff77fb7fd7fe 4 10 (by decide) (by decide)
 (joinBranch 0xf80f0000000c00c00c00c00800000000000 0xf80ff0ff0fff7ffbffdffefff77fb7fd7fe 3 10 (by decide) (by decide)
 (joinBranch 0xf80f8000000c00c00c00c00c00000000000 0xf80ff0ff0fff7ffbffdffefff77fb7fd7fe 2 10 (by decide) (by decide)
 block_29.down
 (joinBranch 0xf80f8000000c00c00c00c00c00000000000 0xf80fb0ff0fff7ffbffdffefff73fb7fd7fe 1 10 (by decide) (by decide)
 block_31.down
 (joinBranch 0xf80f8000000c00c00c00c00c00000000000 0xf80f90ff0fff7ffbffdffefff73fb3fd7fe 0 10 (by decide) (by decide)
 block_33.down
 (joinBranch 0xf80f8000000c00c00c00c00c00000000000 0xf80f80ff0fff7ffbffdffefff73fb3fd3fe 7 9 (by decide) (by decide)
 (joinBranch 0xf80f8080000e00c00c00c00c00000000000 0xf80f80ff0fff7ffbffdffefff73fb3fd3fe 6 9 (by decide) (by decide)
 (joinBranch 0xf80f80c0000e00e00c00c00c00000000000 0xf80f80ff0fff7ffbffdffefff73fb3fd3fe 5 9 (by decide) (by decide)
 block_37.down
 block_1420.down)
 block_2511.down)
 block_2518.down))))
 (joinBranch 0xf80f0000000c00c00c00c00800000000000 0xf80f70ff0fff7ffbffdffefbf77fb7fd7fe 2 10 (by decide) (by decide)
 (joinBranch 0xf80f4000000c00c00c00c00800400000000 0xf80f70ff0fff7ffbffdffefbf77fb7fd7fe 1 10 (by decide) (by decide)
 block_2527.down
 (joinBranch 0xf80f4000000c00c00c00c00800400000000 0xf80f50ff0fff7ffbffdffefbf77fb3fd7fe 0 10 (by decide) (by decide)
 block_2529.down
 (joinBranch 0xf80f4000000c00c00c00c00800400000000 0xf80f40ff0fff7ffbffdffefbf77fb3fd3fe 7 9 (by decide) (by decide)
 (joinBranch 0xf80f4080000e00c00c00c00800400000000 0xf80f40ff0fff7ffbffdffefbf77fb3fd3fe 6 9 (by decide) (by decide)
 (joinBranch 0xf80f40c0000e00e00c00c00800400000000 0xf80f40ff0fff7ffbffdffefbf77fb3fd3fe 5 9 (by decide) (by decide)
 (joinBranch 0xf80f40e0000e00e00e00c00800400000000 0xf80f40ff0fff7ffbffdffefbf77fb3fd3fe 4 9 (by decide) (by decide)
 block_2534.down
 (joinBranch 0xf80f40e0000e00e00e00c00800400000000 0xf80f40ef0fff7ffbffdfdefbf77fb3fd3fe 3 9 (by decide) (by decide)
 (joinBranch 0xf80f40e8000e00e00e00c00a00400000000 0xf80f40ef0fff7ffbffdfdefbf77fb3fd3fe 2 9 (by decide) (by decide)
 block_2581.down
 block_4342.down)
 block_5625.down))
 (joinBranch 0xf80f40c0000e00e00c00c00800400000000 0xf80f40df0fff7ffbfddffefbf77fb3fd3fe 4 9 (by decide) (by decide)
 block_6299.down
 (joinBranch 0xf80f40c0000e00e00c00c00800400000000 0xf80f40cf0fff7ffbfddfdefbf77fb3fd3fe 3 9 (by decide) (by decide)
 (joinBranch 0xf80f40c8000e00e00c00c00a00400000000 0xf80f40cf0fff7ffbfddfdefbf77fb3fd3fe 2 9 (by decide) (by decide)
 (joinBranch 0xf80f40cc000e00e00c00c00a00600000000 0xf80f40cf0fff7ffbfddfdefbf77fb3fd3fe 1 9 (by decide) (by decide)
 (joinBranch 0xf80f40ce000e00e00c00c00a00600200000 0xf80f40cf0fff7ffbfddfdefbf77fb3fd3fe 0 9 (by decide) (by decide)
 block_6304.down
 (joinBranch 0xf80f40ce000e00e00c00c00a00600200000 0xf80f40ce0fff7ffbfddfdefbf77fb3fd1fe 7 8 (by decide) (by decide)
 block_6306.down
 (joinBranch 0xf80f40ce000e00e00c00c00a00600200000 0xf80f40ce07fe7ffbfddfdefbf77fb3fd1fe 6 8 (by decide) (by decide)
 block_6308.down
 (joinBranch 0xf80f40ce000e00e00c00c00a00600200000 0xf80f40ce03fe7febfddfdefbf77fb3fd1fe 5 8 (by decide) (by decide)
 (joinBranch 0xf80f40ce020e00e00d00c00a00600200000 0xf80f40ce03fe7febfddfdefbf77fb3fd1fe 4 8 (by decide) (by decide)
 (joinBranch 0xf80f40ce030e00e00d00d00a00600200000 0xf80f40ce03fe7febfddfdefbf77fb3fd1fe 3 8 (by decide) (by decide)
 (joinBranch 0xf80f40ce038e00e00d00d00b00600200000 0xf80f40ce03fe7febfddfdefbf77fb3fd1fe 2 8 (by decide) (by decide)
 block_6313.down
 block_8034.down)
 block_9539.down)
 block_9546.down)
 block_10875.down))))
 block_10878.down)
 (joinBranch 0xf80f40c8000e00e00c00c00a00400000000 0xf80f40cb0fff7ffbfddfdefbf75fb3fd3fe 1 9 (by decide) (by decide)
 (joinBranch 0xf80f40ca000e00e00c00c00a00400200000 0xf80f40cb0fff7ffbfddfdefbf75fb3fd3fe 0 9 (by decide) (by decide)
 (joinBranch 0xf80f40cb000e00e00c00c00a00400200200 0xf80f40cb0fff7ffbfddfdefbf75fb3fd3fe 7 8 (by decide) (by decide)
 block_10884.down
 (joinBranch 0xf80f40cb000e00e00c00c00a00400200200 0xf80f40cb07fe7ffbfddfdefbf75fb3fd3fe 6 8 (by decide) (by decide)
 block_10886.down
 (joinBranch 0xf80f40cb000e00e00c00c00a00400200200 0xf80f40cb03fe7febfddfdefbf75fb3fd3fe 5 8 (by decide) (by decide)
 (joinBranch 0xf80f40cb020e00e00d00c00a00400200200 0xf80f40cb03fe7febfddfdefbf75fb3fd3fe 4 8 (by decide) (by decide)
 block_10889.down
 block_11926.down)
 block_12941.down)))
 block_12944.down)
 block_12945.down))
 block_12946.down)))
 block_12991.down)
 block_13246.down)))
 block_13253.down))
 (joinBranch 0xf80e0000000c00c00c00800800000000000 0xf80ef0ff0fff7ffbffdfbefff77fb7fd7fe 3 10 (by decide) (by decide)
 block_13259.down
 (joinBranch 0xf80e0000000c00c00c00800800000000000 0xf80e70ff0fff7ffbffdfbefbf77fb7fd7fe 2 10 (by decide) (by decide)
 (joinBranch 0xf80e4000000c00c00c00800800400000000 0xf80e70ff0fff7ffbffdfbefbf77fb7fd7fe 1 10 (by decide) (by decide)
 (joinBranch 0xf80e6000000c00c00c00800800400400000 0xf80e70ff0fff7ffbffdfbefbf77fb7fd7fe 0 10 (by decide) (by decide)
 block_13263.down
 (joinBranch 0xf80e6000000c00c00c00800800400400000 0xf80e60ff0fff7ffbffdfbefbf77fb7fd3fe 7 9 (by decide) (by decide)
 block_13265.down
 block_15208.down))
 block_15867.down)
 block_15870.down)))
 block_15873.down)
 block_16662.down)
 block_16669.down))))
 block_16676.down)
 block_16683.down)
 block_16690.down)
 block_16697.down)
 block_16704.down)))))))

end Nineteen
lemma require_zero19 (h : Eight G) (n : Fintype.card V = 19)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part) {A : Finset V} (l : OrderedLayers G A) :
    twice G A = 50 := by
  obtain ⟨U,T,x,y,_,_,_,j,_⟩ := starting_layers G h (by omega) hn l
  have c := l.count
  have b := l.bounds.ord
  by_contra bad
  exact Nineteen.finish G Nineteen.complete h hn n l.bounds j (by omega)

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
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
namespace Block19
variable {V : Type} (K : V → V → ℕ) {n : ℕ}
end Block19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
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
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
def Paired19 (U : Finset V) (x y : V) : Prop :=
  x ∉ U ∧ y ∉ U ∧ x ≠ y ∧ inside G U x = 5 ∧ inside G U y = 5

end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
namespace Lane19
end Lane19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular.Lane19
open Finset
open scoped Classical
end OMA.S_ban_linial_internal_partitions_eight_regular.Lane19
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {U A : Finset V} {e : ℕ → V} {a l d i j : ℕ} {w : V}
end
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {U A : Finset V} {e : ℕ → V} {a l d i j : ℕ} {w : V}
end
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {U A : Finset V} {e : ℕ → V} {a l d i j : ℕ} {w : V}
end
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {U A : Finset V} {e : ℕ → V} {a l d i j : ℕ} {w : V}
end
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
section
open OMA.S_ban_linial_internal_partitions_eight_regular
open Nineteen Lane19 Project19
namespace OMA.S_ban_linial_internal_partitions_eight_regular.Project19.Cache
end OMA.S_ban_linial_internal_partitions_eight_regular.Project19.Cache
end
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {U : Finset V} {e : ℕ → V} {a l d i j : ℕ} {w : V}
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {U A : Finset V} {e : ℕ → V} {a l d i j : ℕ} {w : V}
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {U A : Finset V} {e : ℕ → V} {a l d : ℕ} {w : V}
end
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {U A : Finset V} {e : ℕ → V} {a l d : ℕ} {w : V}
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {U A : Finset V} {e : ℕ → V} {a l d : ℕ} {w : V}
end
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {U A : Finset V} {e : ℕ → V} {a l d : ℕ} {w : V}
end
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {U A : Finset V} {e : ℕ → V} {a l d : ℕ} {w : V}
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V)
variable {H U : Finset V} {e : ℕ → V} {f : ℕ → ℕ} {n i j a l d : ℕ} {w z : V}
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {H U : Finset V} {e : ℕ → V} {f : ℕ → ℕ} {n i j a l d : ℕ} {w z : V}
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V)
variable {H U : Finset V} {e : ℕ → V} {f : ℕ → ℕ} {n i j a l d : ℕ} {w z : V}
end
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {H U A : Finset V} {e : ℕ → V} {f : ℕ → ℕ} {r i j a l d : ℕ} {w z : V}
end
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {H U A : Finset V} {e : ℕ → V} {f : ℕ → ℕ} {r i j a l d : ℕ} {w z : V}
end
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {H U A : Finset V} {e : ℕ → V} {f : ℕ → ℕ} {n i j m : ℕ}
end
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {H U A : Finset V} {e : ℕ → V} {f : ℕ → ℕ} {n i j m : ℕ}
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V)
variable {H U A : Finset V} {e : ℕ → V} {f : ℕ → ℕ} {n i j m : ℕ}
end
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {H A : Finset V} {e : ℕ → V} {f : ℕ → ℕ} {i j x y : ℕ}
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {H U A : Finset V} {e : ℕ → V} {a m z l d : ℕ} {w v : V} {extra : TailRule}
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {H A : Finset V} {e : ℕ → V} {f : ℕ → ℕ} {i j x y : ℕ}
end
section
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
variable {H A : Finset V} {e : ℕ → V} {f : ℕ → ℕ} {i j x y : ℕ}
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {H A : Finset V} {e : ℕ → V} {f : ℕ → ℕ} {i j x y : ℕ}
end
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {H : Finset V} {e : ℕ → V} {f : ℕ → ℕ} {w : V}
end
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {H : Finset V} {e : ℕ → V} {f : ℕ → ℕ} {w : V}
end
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {H A : Finset V} {e : ℕ → V} {f : ℕ → ℕ} {w : V} {i j m r t : ℕ}
end
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {H A : Finset V} {e : ℕ → V} {f : ℕ → ℕ} {w : V} {i j m r t : ℕ}
end
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular.Project19
end OMA.S_ban_linial_internal_partitions_eight_regular.Project19
namespace OMA.S_ban_linial_internal_partitions_eight_regular.Project19
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end OMA.S_ban_linial_internal_partitions_eight_regular.Project19
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
def Goal (A U : Finset V) :=
  (∀ S, Level G A S 1 → ∀ x y, ¬ Paired19 G S x y) ∨ ∃ x y, Paired19 G U x y

end
section
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma choose {A U : Finset V} (s : Level G A U 1) :
    ∃ W, Level G A W 1 ∧ Goal G A W := by
  by_cases no : ∀ S, Level G A S 1 → ∀ x y, ¬ Paired19 G S x y
  · exact ⟨U,s,Or.inl no⟩
  push Not at no
  obtain ⟨W,lv,x,y,p⟩ := no
  exact ⟨W,lv,Or.inr ⟨x,y,p⟩⟩

end
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular.Project19
end OMA.S_ban_linial_internal_partitions_eight_regular.Project19
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {A U : Finset V} {x y : V}
end
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {A U : Finset V} {x y : V}
end
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {A U : Finset V} {e : ℕ → V} {t i j : ℕ}
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {A U : Finset V} {e : ℕ → V} {t d q i : ℕ}
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
section
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
variable {A U : Finset V} {e : ℕ → V} {t d q i a b m : ℕ}
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {A U : Finset V} {e : ℕ → V} {t d q i a b m : ℕ}
end
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {A U : Finset V} {e : ℕ → V} {t d q i j a b : ℕ}
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {A U : Finset V} {e : ℕ → V} {t d q i j z a b : ℕ}
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {A U : Finset V} {e : ℕ → V} {t d q i j z a b m : ℕ}
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {A U : Finset V} {e : ℕ → V} {t d q i j z a b m : ℕ} {book : Book}
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset Nineteen
open scoped Classical
namespace Project19
end Project19
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular.Project19
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end OMA.S_ban_linial_internal_partitions_eight_regular.Project19
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular Finset
open scoped Classical
theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro V _ _ G _
  dsimp only
  intro h n A l
  by_cases done : ∃ c, IsInternal G c
  · exact Or.inl done
  have k := eight_of_card G h
  have ord : OrderedLayers G A :=
    ⟨⟨l.1,l.2.1⟩,l.2.1 0 (by decide),l.2.2.1,l.2.2.2.1,l.2.2.2.2⟩
  obtain ⟨U,T,x,y,s,_⟩ := starting_layers G k (by omega) done ord
  obtain ⟨W,w,g⟩ := Project19.choose G s
  refine Or.inr ⟨require_zero19 G k n done ord,W,w.size,w.edges,?_⟩
  rcases g with no|yes
  · exact Or.inl (fun S r => no S ⟨r.1,r.2⟩)
  exact Or.inr yes
