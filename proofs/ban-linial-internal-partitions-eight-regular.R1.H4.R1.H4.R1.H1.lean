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

lemma regular_lower {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {f : V → ℕ} {d : ℕ} (h : ∀ x ∈ S, d ≤ f x)
    (eq : ∑ x ∈ S, f x = S.card*d) : ∀ x ∈ S, f x = d := by
  intro x hx
  have b : ∑ _y ∈ S.erase x, d ≤ ∑ y ∈ S.erase x, f y :=
    sum_le_sum fun _ hy => h _ (mem_erase.mp hy).2
  have a := sum_erase_add S f hx
  rw [sum_const,smul_eq_mul,card_erase_of_mem hx] at b
  have z := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  have c : S.card*d = (S.card-1)*d+d := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel z]
  have := h x hx
  omega

lemma almost_regular {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {f : V → ℕ} {d : ℕ} (h : ∀ x ∈ S, d ≤ f x)
    (eq : ∑ x ∈ S, f x = S.card*d+1) :
    ∃ x ∈ S, f x = d+1 ∧ ∀ y ∈ S.erase x, f y = d := by
  have a : ∃ x ∈ S, f x ≠ d := by
    by_contra! bad
    rw [sum_congr rfl bad,sum_const,smul_eq_mul] at eq
    omega
  obtain ⟨x,hx,ne⟩ := a
  have l : ∀ y ∈ S.erase x, d ≤ f y := fun _ hy => h _ (mem_erase.mp hy).2
  have b := sum_le_sum l
  rw [sum_const,smul_eq_mul] at b
  have a := sum_erase_add S f hx
  have z := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  have c : S.card*d = (S.erase x).card*d+d := by
    rw [card_erase_of_mem hx,← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel z]
  have := h x hx
  exact ⟨_,hx,by omega,regular_lower G l (by omega)⟩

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
end
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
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
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

def sees (w x : V) : ℕ := if G.Adj w x then 1 else 0

lemma sees_le {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (w x : V) : sees G w x ≤ 1 := by unfold sees;split <;> decide
lemma sees_one {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {w x : V} : sees G w x = 1 ↔ G.Adj w x := by simp [sees]
lemma sees_zero {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {w x : V} : sees G w x = 0 ↔ ¬ G.Adj w x := by simp [sees]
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
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

structure Bright30 (H D : Finset V) : Prop where
  sub : D ⊆ H
  mass : twice G D + 12 = 6*D.card
  deg : ∀ x ∈ D, inside G H x = 6
variable {G} {A H D K : Finset V}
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
variable {G}
variable {x y z r : V}
end
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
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
variable {G} {A H D T U F : Finset V}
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
namespace Triad
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

    {T U : Finset V} {x : V}
end Triad
end Orbit
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {τ : ℕ} {K S J P Q B : Finset V} {i j : V}

structure Peak (A S : Finset V) (τ : ℕ) : Prop where
  p : Platform G A τ
  size : S.card = A.card
  edges : twice G S = twice G A
namespace Peak
variable {G}

lemma min (m : Peak G A S τ) (xs : x ∈ S) : 4 ≤ inside G S x := by
  have := m.p.n
  have := m.p.ac
  have := m.size
  have := m.edges
  obtain ⟨e,t⟩ := delete_data G xs
  have r : (S.erase x)ᶜ.card = A.card := by rw [card_compl];omega
  have := m.p.b.top 0 (by decide) _ r
  have := degree_count G m.p.eight (S.erase x)
  have u := degree_count G m.p.eight (S.erase x)ᶜ
  rw [cut_symm] at u
  omega

lemma weak (m : Peak G A S τ) : Weak G Sᶜ := by
  have := m.p.ac
  have := m.size
  exact strong_weak G m.p.eight m.p.bad ⟨card_pos.mp (by omega),fun _ h => m.min h⟩

lemma mate (m : Peak G A S τ) (xs : x ∈ S) (dx : inside G S x = 4) :
    ∃ y ∈ S, inside G S y = 4 ∧ G.Adj x y := by
  by_contra! no
  obtain ⟨c,e⟩ := delete_data G xs
  have := m.p.ae
  have := m.p.ac
  have := m.size
  have := m.edges
  have co : Core G (S.erase x) := by
    refine ⟨card_pos.mp (by omega),?_⟩
    intro y hy
    have ys := (mem_erase.mp hy).2
    have := m.min ys
    have o := inside_erase G xs y
    split at o
    · have := no y ys
      by_contra! h
      exact (no y ys (by omega)) (by assumption)
    omega
  have := Platform.headBound G m.p (S:=S.erase x) (by omega) ⟨_,Subset.rfl,co⟩
  omega
end Peak

lemma Platform.clique {G : SimpleGraph V} [DecidableRel G.Adj] (p : Platform G A τ)
    (s : Level G A H 3) (sub : C ⊆ H) (size : C.card=4)
    (high : 12 ≤ twice G C) (low : ∀ z ∈ C, inside G H z = 6) : False := by
  have l : across G C H = C.card*6 := ten_uniform low
  have := p.ac
  have := p.n
  have := card_sdiff_of_subset sub
  have := s.size
  have := s.edges
  have := twice_diff G sub
  have c : (H \ C)ᶜ.card=A.card := by rw [card_compl];omega
  have := p.b.top 0 (by decide) _ c
  have := degree_count G p.eight (H \ C)
  have e := degree_count G p.eight (H \ C)ᶜ
  rw [cut_symm] at e
  omega

lemma Platform.deletable {G : SimpleGraph V} [DecidableRel G.Adj] (p : Platform G A τ)
    (s : Level G A H 3) (sub : T ⊆ H) (size : T.card=3)
    (mass : twice G T=6) (low : ∀ z ∈ T, inside G H z = 6) :
    Weak G (Hᶜ ∪ T) := by
  have l : across G T H = T.card*6 := ten_uniform low
  have := p.ac
  have := card_sdiff_of_subset sub
  have := s.size
  have := s.edges
  have := twice_diff G sub
  have r : Peak G A (H \ T) τ := ⟨p,by omega,by omega⟩
  rw [show Hᶜ ∪ T = (H \ T)ᶜ by ext;simp;tauto]
  exact r.weak
end Orbit
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {τ : ℕ} {K S J P Q B : Finset V} {i j : V}

structure Dune (A H : Finset V) (i j x y : V) : Prop where
  p : Platform G A 0
  s : Level G A H 3
  ih : i ∈ H
  jh : j ∈ H
  xh : x ∈ H
  yh : y ∈ H
  di : inside G H i = 6
  dj : inside G H j = 6
  dx : inside G H x = 6
  dy : inside G H y = 6
  ij : G.Adj i j
  ix : G.Adj i x
  iy : G.Adj i y
  jx : G.Adj j x
  jy : G.Adj j y
  xy : x ≠ y
  gap : ¬G.Adj x y
namespace Dune

lemma flip {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {A H : Finset V}
    {i j x y : V} (d : Dune G A H i j x y) : Dune G A H i j y x :=
  ⟨d.p,d.s,d.ih,d.jh,d.yh,d.xh,d.di,d.dj,d.dy,d.dx,d.ij,d.iy,d.ix,d.jy,d.jx,
    d.xy.symm,fun a => d.gap a.symm⟩
variable {G}

lemma size (d : Dune G A H i j x y) : Hᶜ.card + 4 = A.card := by
  rw [card_compl,d.s.size]
  have := d.p.n
  have := d.p.ac
  omega
lemma mass (d : Dune G A H i j x y) : twice G Hᶜ + 12 = 6*Hᶜ.card := by
  have := d.size
  have := d.p.ae
  have := d.s.size
  have := d.s.edges
  have := degree_count G d.p.eight H
  have e := degree_count G d.p.eight Hᶜ
  rw [cut_symm] at e
  omega
lemma weak (d : Dune G A H i j x y) : Weak G Hᶜ :=
  strong_weak G d.p.eight d.p.bad (level_core G d.p.b d.s (by decide))
lemma sub (d : Dune G A H i j x y) : ({i,j,x,y} : Finset V) ⊆ H :=
  insert_subset d.ih (insert_subset d.jh (insert_subset d.xh (singleton_subset_iff.mpr d.yh)))
lemma hc (d : Dune G A H i j x y) (hz : z ∈ ({i,j,x,y} : Finset V)) : inside G H z = 6 := by
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact d.di
  · exact d.dj
  · exact d.dx
  exact d.dy

lemma peak (d : Dune G A H i j x y) : Peak G A (Hᶜ ∪ {i,j,x,y}) 0 := by
  let D : Finset V := {i,j,x,y}
  have c : D.card=4 := by simp [D,d.ij.ne,d.ix.ne,d.iy.ne,d.jx.ne,d.jy.ne,d.xy]
  have h : across G D H = D.card*6 := ten_uniform (fun _ h => d.hc h)
  have a : twice G D = 10 := by
    simp [-sum_boole,twice,inside,D,d.ij.ne,d.ix.ne,d.iy.ne,d.jx.ne,d.jy.ne,d.xy,
      d.ij,d.ix,d.iy,d.jx,d.jy,d.gap,d.flip.gap,d.ij.symm,d.ix.symm,d.iy.symm,d.jx.symm,d.jy.symm]
  have sub : D ⊆ H := d.sub
  have := d.p.n
  have := d.p.ac
  have := d.s.size
  have := d.s.edges
  have := twice_diff G sub
  have := card_sdiff_of_subset sub
  have := degree_count G d.p.eight (H \ D)
  have q := degree_count G d.p.eight (H \ D)ᶜ
  rw [cut_symm,card_compl] at q
  change Peak G A (Hᶜ ∪ D) 0
  rw [show Hᶜ ∪ D = (H \ D)ᶜ by ext; simp; tauto]
  exact ⟨d.p,by rw [card_compl];omega,by omega⟩

lemma out (d : Dune G A H i j x y) (hz : z ∈ ({i,j,x,y} : Finset V)) : inside G Hᶜ z = 2 := by
  have := d.hc hz
  have := inside_add G d.p.eight z H
  omega

lemma single (d : Dune G A H i j x y) :
    ∃ u ∈ Hᶜ, inside G Hᶜ u = 3 ∧ G.Adj x u ∧ ¬G.Adj i u ∧ ¬G.Adj j u ∧ ¬G.Adj y u := by
  let D : Finset V := {i,j,x,y}
  have dis : Disjoint Hᶜ D := disjoint_left.mpr fun _ l r => mem_compl.mp l (d.sub r)
  have xi : x ∈ D := by simp [D]
  have tip : inside G (Hᶜ ∪ D) x = 4 := by
    rw [add30 G dis,d.out xi]
    simp [-sum_boole,D,inside,d.ij.ne,d.ix.ne,d.iy.ne,d.jx.ne,d.jy.ne,d.xy,d.gap,d.ix.symm,d.jx.symm]
  obtain ⟨u,hu,du,xu⟩ := d.peak.mate (mem_union_right _ xi) tip
  rw [add30 G dis] at du
  have fu : u ∈ Hᶜ := by
    rcases mem_union.mp hu with f|c
    · exact f
    rw [d.out c] at du
    simp only [mem_insert,mem_singleton] at c
    rcases c with rfl|rfl|rfl|rfl
    · simp [-sum_boole,inside,D,d.ij.ne,d.ix.ne,d.iy.ne,d.jx.ne,d.jy.ne,d.xy,d.ij,d.ix,d.iy] at du
    · simp [-sum_boole,inside,D,d.ij.ne,d.ix.ne,d.iy.ne,d.jx.ne,d.jy.ne,d.xy,d.ij.symm,d.jx,d.jy] at du
    · exact False.elim (xu.ne rfl)
    exact False.elim (d.gap xu)
  have := d.size
  have := d.p.ac
  have := color_min G (by omega : 4 ≤ Hᶜ.card) d.mass d.weak fu
  have l : 0 < inside G D u := (inside_pos G).mpr ⟨x,xi,xu.symm⟩
  have only : ∀ z ∈ D, z ≠ x → ¬G.Adj z u := by
    intro z hz ne zu
    have c : (links G D u).card ≤ 1 := by rw [link_card];omega
    exact ne (card_le_one.mp c _ (mem_filter.mpr ⟨hz,zu.symm⟩) _ (mem_filter.mpr ⟨xi,xu.symm⟩))
  exact ⟨u,fu,by omega,xu,only _ (by simp [D]) d.ix.ne,only _ (by simp [D]) d.jx.ne,
    only _ (by simp [D]) d.xy.symm⟩
end Dune
end Orbit
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {τ : ℕ} {K S J P Q B : Finset V} {i j : V}
namespace Dune
variable {G}

lemma camp (d : Dune G A H i j x y) (fu : u ∈ Hᶜ) (xu : G.Adj x u) (iu : ¬ G.Adj i u) (ju : ¬ G.Adj j u) :
    (∀ z ∈ insert u (links G Hᶜ i), 2 ≤ inside G (insert u (links G Hᶜ i)) z) ∧
    inside G (links G Hᶜ i) u = 2 ∧ inside G (links G Hᶜ i) j = 2 ∧
    inside G (links G Hᶜ i) x = 1 := by
  let T : Finset V := {i,j,x}
  have sz : T.card=3 := by simp [T,d.ij.ne,d.ix.ne,d.jx.ne]
  have th : T ⊆ H := insert_subset d.ih (insert_subset d.jh (singleton_subset_iff.mpr d.xh))
  have td : T ⊆ ({i,j,x,y} : Finset V) := by simp [T]
  have dl : ∀ z ∈ T, inside G H z = 6 := fun _ h => d.hc (td h)
  have du : ∀ z ∈ T, inside G Hᶜ z = 2 := fun _ h => d.out (td h)
  have dt : ∀ z ∈ T, inside G T z = 2 := by
    intro z hz
    simp only [T,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;>
      simp [-sum_boole,T,inside,d.ij.ne,d.ix.ne,d.jx.ne,d.ij,d.ij.symm,d.ix,d.ix.symm,d.jx,d.jx.symm]
  have dis : Disjoint Hᶜ T := disjoint_left.mpr fun _ h t => mem_compl.mp h (th t)
  have m : twice G T = T.card*2 := ten_uniform dt
  have w := d.p.deletable d.s th sz (by omega) dl
  have := d.p.ac
  have := d.size
  have a : x ∈ T := by simp [T]
  obtain ⟨first,second⟩ := thirty_support G (by omega : 3 ≤ Hᶜ.card) d.mass dis w dt du
    (show i ∈ T by simp [T]) fu ((inside_pos G).mpr ⟨x,a,xu.symm⟩) iu
  have no : u ∉ links G Hᶜ i := fun h => iu (mem_filter.mp h).2
  have h := first _ (mem_insert_self _ _)
  have g := second j (by simp [T])
  have k := second x a
  rw [insert30 G no,if_neg (G.irrefl : ¬G.Adj u u)] at h
  rw [insert30 G no,if_neg (fun e => ju e.symm)] at g
  rw [insert30 G no,if_pos xu.symm] at k
  have s := inside_card G (links G Hᶜ i) u
  rw [link_card,d.out (by simp)] at s
  exact ⟨first,by omega,by omega,by omega⟩

lemma count (d : Dune G A H i j x y) : False := by
  obtain ⟨u,hu,du,xu,iu,ju,yu⟩ := d.single
  obtain ⟨v,hv,dv,yv,iv,jv,xv⟩ := d.flip.single
  obtain ⟨t,su,sj,sx⟩ := d.camp hu xu iu ju
  obtain ⟨_,sv,_,sy⟩ := d.flip.camp hv yv iv jv
  let R := links G Hᶜ i
  have uv : u ≠ v := fun e => xv (e ▸ xu)
  have un : u ∉ R := fun h => iu (mem_filter.mp h).2
  have vn : v ∉ R := fun h => iv (mem_filter.mp h).2
  have c : R.card=2 := (link_card G Hᶜ i).trans (d.out (by simp))
  have rf : R ⊆ Hᶜ := filter_subset _ _
  let S := insert v (insert u R)
  have sf : S ⊆ Hᶜ := insert_subset hv (insert_subset hu rf)
  have cs : S.card=4 := by
    unfold S
    rw [card_insert_of_notMem (by simp [uv.symm,vn]),card_insert_of_notMem un,c]
  have rs : 2 ≤ twice G R := by
    have lo : ∀ z ∈ R, 1 ≤ inside G R z := by
      intro z hz
      have b := t z (mem_insert_of_mem hz)
      rw [insert30 G un] at b
      change 2 ≤ _ + inside G R z at b
      split at b <;> omega
    have l := sum_le_sum (s:=R) (f:=fun _ => 1) (g:=inside G R) lo
    rw [sum_const,smul_eq_mul,c] at l
    exact l
  have ss : 10 ≤ twice G S := by
    have a := twice_insert G un
    have b := twice_insert G (show v ∉ insert u R by simp [uv.symm,vn])
    rw [insert30 G un] at b
    change inside G R u = 2 at su
    change inside G R v = 2 at sv
    unfold S
    omega
  have h : across G S Hᶜ = 3+(3+across G R Hᶜ) := by
    unfold across S
    rw [sum_insert (by simp [uv.symm,vn]),sum_insert un,dv,du]
  have a := d.size
  have := d.p.ac
  have w := weak_cap G (Hᶜ \ S) (fun c => d.weak (strong_mono G c sdiff_subset))
    (by rw [card_sdiff_of_subset sf];omega)
  have := twice_diff G sf
  have := card_sdiff_of_subset sf
  have := d.mass
  have l : 11 ≤ across G R Hᶜ := by omega
  have di : inside G R i = 2 := by
    rw [← link_card,show links G R i = R from
      eq_of_subset_of_card_le (filter_subset _ _) (card_le_card
        (fun _ hz => mem_filter.mpr ⟨hz,(mem_filter.mp hz).2⟩)),c]
  have hits : across G {i,j,x,y} R = 6 := by
    unfold R at di ⊢
    simp [across,d.ij.ne,d.ix.ne,d.iy.ne,d.jx.ne,d.jy.ne,d.xy,di,sj,sx,sy]
  have g : across G R H + across G R Hᶜ = R.card * 8 := by
    unfold across
    rw [← sum_add_distrib]
    exact ten_uniform (fun z _ => inside_add G d.p.eight z H)
  have b : across G R {i,j,x,y} ≤ across G R H := sum_le_sum (fun z _ => inside_mono G d.sub z)
  rw [across_sym] at hits
  omega
end Dune

lemma Platform.zeroTwin {G : SimpleGraph V} [DecidableRel G.Adj] (p : Platform G A 0)
    (s : Level G A H 3) (ih : i ∈ H) (jh : j ∈ H) (xh : x ∈ H) (yh : y ∈ H)
    (di : inside G H i = 6) (dj : inside G H j = 6) (dx : inside G H x = 6)
    (dy : inside G H y = 6) (ij : G.Adj i j) (ix : G.Adj i x) (iy : G.Adj i y)
    (jx : G.Adj j x) (jy : G.Adj j y) : x = y := by
  by_contra ne
  by_cases xy : G.Adj x y
  · let D : Finset V := {i,j,x,y}
    have sub : D ⊆ H := insert_subset ih (insert_subset jh (insert_subset xh (singleton_subset_iff.mpr yh)))
    have c : D.card=4 := by simp [D,ij.ne,ix.ne,iy.ne,jx.ne,jy.ne,xy.ne]
    apply p.clique s sub c
    · simp [-sum_boole,twice,inside,D,ij.ne,ix.ne,iy.ne,jx.ne,jy.ne,xy.ne,ij,ix,iy,jx,jy,
        xy,ij.symm,ix.symm,iy.symm,jx.symm,jy.symm,xy.symm]
    intro z hz
    simp only [D,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  exact Dune.count (show Dune G A H i j x y from
    ⟨p,s,ih,jh,xh,yh,di,dj,dx,dy,ij,ix,iy,jx,jy,ne,xy⟩)
end Orbit
namespace Ring

structure Side (A : Finset V) : Prop where
  eight : Eight G
  bad : ¬ ∃ part : V → Bool, IsInternal G part
  b : LevelBounds G A
  n : Fintype.card V + 1 = 2*A.card
  ae : twice G A + 12 = 6*A.card
  ac : 11 ≤ A.card
variable {A H S : Finset V}

lemma Side.cap {G : SimpleGraph V} [DecidableRel G.Adj] (p : Side G A)
    (d : 5 ≤ S.card) (l : S.card ≤ A.card) : twice G S + 12 ≤ 6*S.card := by
  by_cases e : S.card = A.card
  · have := p.b.top 0 (by decide) S (by omega)
    have := p.ae
    omega
  exact small_set_cap G p.eight p.bad S d (by rw [card_compl];have := p.n;omega)

lemma Side.headBound (p : Side G A) (m : S.card ≤ A.card + 3) (co : Strong G S) :
    twice G S + 4*A.card + 12 ≤ 10*S.card := by
  by_cases h : S.card ≤ A.card
  · have hm : Densest G A := p.b.top 0 (by decide)
    have := extend_core_bound G p.eight p.bad hm S co h
    have := p.ae
    omega
  have := p.b.top (S.card-A.card) (by omega) S (by omega)
  have := p.ae
  omega

lemma Side.no_four (p : Side G A) (s : Level G A H 3) {D : Finset V}
    (k : Bright30 G H D) (dc : D.card = 4) : False := by
  have d := twice_diff G k.sub
  have f : across G D H = D.card*6 := ten_uniform k.deg
  have sz := card_sdiff_of_subset k.sub
  have := p.ac
  have := p.ae
  have := s.edges
  have := s.size
  have := k.mass
  have := p.n
  have b : (H \ D)ᶜ.card = A.card := by rw [card_compl];omega
  have cap := p.b.top 0 (by decide) _ (show (H \ D)ᶜ.card = A.card+0 from b)
  have e := degree_count G p.eight (H \ D)ᶜ
  have := degree_count G p.eight (H \ D)
  rw [cut_symm] at e
  omega
end Ring
namespace Moore
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {L S P Q R T : Finset V} {x y z w u v : V}

structure Sparse (L : Finset V) : Prop where
  tri : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, G.Adj x y → G.Adj x z → ¬ G.Adj y z
  square : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, ∀ w ∈ L, z ≠ w →
    G.Adj x z → G.Adj x w → G.Adj y z → G.Adj y w → x = y

structure Pent (L P : Finset V) : Prop where
  sub : P ⊆ L
  five : P.card = 5
  deg : ∀ x ∈ P, inside G P x = 2

lemma Pent.enough {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {L P : Finset V}
    {x : V} (p : Pent G L P) (xp : x ∈ P) :
    ∃ y ∈ P, ∃ z ∈ P, y ≠ z ∧ G.Adj x y ∧ G.Adj x z := by
  obtain ⟨y,hy,z,hz,ne⟩ := two_in (S:=links G P x) (by rw [link_card,p.deg x xp])
  exact ⟨y,(mem_filter.mp hy).1,z,(mem_filter.mp hz).1,Ne.symm ne,
    (mem_filter.mp hy).2,(mem_filter.mp hz).2⟩

lemma Pent.outside (g : Sparse G L) (p : Pent G L P) (xl : x ∈ L) (xo : x ∉ P) :
    inside G P x ≤ 1 := by
  rw [← link_card]
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨yp,xy⟩ := mem_filter.mp hy
  obtain ⟨zp,xz⟩ := mem_filter.mp hz
  by_contra yz
  have miss := g.tri _ xl _ (p.sub yp) _ (p.sub zp) xy xz
  let E := P \ ({y,z} : Finset V)
  have ysub : links G P y ⊆ E := by
    intro t h
    obtain ⟨tp,yt⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨tp,by simp [yt.ne.symm,show t ≠ z by rintro rfl;exact miss yt]⟩
  have zsub : links G P z ⊆ E := by
    intro t h
    obtain ⟨tp,zt⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨tp,by simp [zt.ne.symm,show t ≠ y by rintro rfl;exact miss zt.symm]⟩
  have ec : E.card = 3 := by
    unfold E
    rw [card_sdiff_of_subset (insert_subset yp (singleton_subset_iff.mpr zp)),p.five,card_pair yz]
  have d := card_le_card (union_subset ysub zsub)
  have c := card_union_add_card_inter (links G P y) (links G P z)
  rw [link_card,link_card,p.deg y yp,p.deg z zp] at c
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (links G P y ∩ links G P z).card by omega)
  obtain ⟨tp,yt⟩ := mem_filter.mp (mem_inter.mp ht).1
  have zt := (mem_filter.mp (mem_inter.mp ht).2).2
  exact xo ((g.square _ xl _ (p.sub tp) _ (p.sub yp) _ (p.sub zp) yz xy xz yt.symm zt.symm).symm ▸ tp)

lemma Pent.meet (g : Sparse G L) (p : Pent G L P) (q : Pent G L Q) (ne : P ≠ Q) :
    (P ∩ Q).card ≤ 3 := by
  have np : ¬ P ⊆ Q := fun h => ne (eq_of_subset_of_card_le h (by rw [p.five,q.five]))
  obtain ⟨x,xp,xo⟩ := not_subset.mp np
  have low := Pent.outside G g q (p.sub xp) xo
  have d := inside_split G (show P ∩ Q ⊆ P from inter_subset_left) x
  have := inside_mono G (show P ∩ Q ⊆ Q from inter_subset_right) x
  have xmem : x ∈ P \ (P ∩ Q) := mem_sdiff.mpr ⟨xp,fun t => xo (mem_inter.mp t).2⟩
  have lt := deg30 G xmem
  rw [card_sdiff_of_subset inter_subset_left,p.five] at lt
  rw [p.deg x xp] at d
  omega
end
end Moore
namespace Moore
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {L S P Q R T : Finset V} {x y z w u v : V}

lemma Pent.nonedge (g : Sparse G L) (p : Pent G L P) (xp : x ∈ P) (yp : y ∈ P)
    (zp : z ∈ P) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (mx : ¬ G.Adj x y) (nx : ¬ G.Adj x z) : G.Adj y z := by
  by_contra bad
  let D : Finset V := {x,y,z}
  have sub : D ⊆ P := insert_subset xp (insert_subset yp (singleton_subset_iff.mpr zp))
  have c : (P \ D).card = 2 := by
    rw [card_sdiff_of_subset sub,p.five]
    simp [D,xy,xz,yz]
  have same : links G P x = P \ D := by
    apply eq_of_subset_of_card_le _ (by rw [link_card,p.deg _ xp,c])
    intro t ht
    obtain ⟨tp,a⟩ := mem_filter.mp ht
    exact mem_sdiff.mpr ⟨tp,by simp [D,a.ne.symm,show t ≠ y by rintro rfl;exact mx a,
      show t ≠ z by rintro rfl;exact nx a]⟩
  obtain ⟨u,up,v,vp,uv,yu,yv⟩ := Pent.enough G p yp
  have hits : ∀ t ∈ P, G.Adj y t → G.Adj x t := by
    intro t tp a
    have h : t ∈ links G P x := by
      rw [same]
      exact mem_sdiff.mpr ⟨tp,by simp [D,a.ne.symm,show t ≠ x by rintro rfl;exact mx a.symm,
        show t ≠ z by rintro rfl;exact bad a]⟩
    exact (mem_filter.mp h).2
  exact xy (g.square _ (p.sub xp) _ (p.sub yp) _ (p.sub up) _ (p.sub vp) uv
    (hits _ up yu) (hits _ vp yv) yu yv)

lemma Pent.join (g : Sparse G L) (p : Pent G L P) (q : Pent G L Q)
    (ps : P ⊆ S) (qs : Q ⊆ S) (sc : S.card ≤ 7) (ne : P ≠ Q) :
    P ∪ Q = S ∧ (P ∩ Q).card = 3 := by
  have sub := union_subset ps qs
  have := card_le_card sub
  have := Pent.meet G g p q ne
  have c := card_union_add_card_inter P Q
  rw [p.five,q.five] at c
  exact ⟨eq_of_subset_of_card_le sub (by omega),by omega⟩

lemma Pent.only (g : Sparse G L) (p : Pent G L P) (q : Pent G L Q) (r : Pent G L R)
    (ps : P ⊆ S) (qs : Q ⊆ S) (rs : R ⊆ S) (sc : S.card ≤ 7)
    (pq : P ≠ Q) (pr : P ≠ R) (qr : Q ≠ R) :
    ((P ∩ Q) ∩ R).card = 1 := by
  have c := card_union_add_card_inter (P ∩ Q) R
  have a := Pent.join G g p q ps qs sc pq
  have b := Pent.join G g p r ps rs sc pr
  have d := Pent.join G g q r qs rs sc qr
  have k : (P ∩ Q) ∪ R = S := by rw [inter_union_distrib_right,b.1,d.1,inter_self]
  rw [k,a.2,r.five] at c
  have t := card_union_add_card_inter P Q
  rw [a.1,a.2,p.five,q.five] at t
  omega

lemma Pent.miss (g : Sparse G L) (p : Pent G L P) (q : Pent G L Q) (r : Pent G L R)
    (ps : P ⊆ S) (qs : Q ⊆ S) (rs : R ⊆ S) (sc : S.card ≤ 7)
    (pq : P ≠ Q) (pr : P ≠ R) (qr : Q ≠ R)
    (xp : x ∈ P) (xq : x ∈ Q) (xr : x ∈ R) :
    ∃ t ∈ P ∩ Q, t ∉ R ∧ ¬ G.Adj x t := by
  have xc : x ∈ P ∩ Q := mem_inter.mpr ⟨xp,xq⟩
  have a := Pent.join G g p q ps qs sc pq
  have d := Pent.only G g p q r ps qs rs sc pq pr qr
  let D := (P ∩ Q).erase x
  have dc : D.card = 2 := by unfold D;rw [card_erase_of_mem xc,a.2]
  have no : ∀ t ∈ D, t ∉ R := by
    intro t ht tr
    obtain ⟨ne,h⟩ := mem_erase.mp ht
    exact ne (card_le_one.mp d.le _ (mem_inter.mpr ⟨h,tr⟩) _ (mem_inter.mpr ⟨xc,xr⟩))
  by_contra! bad
  have eq : ∀ T : Finset V, Pent G L T → x ∈ T → D ⊆ T → D = links G T x := by
    intro T h xt sub
    apply eq_of_subset_of_card_le _ (by rw [link_card,h.deg x xt,dc])
    exact fun _ ht => mem_filter.mpr ⟨sub ht,bad _ (mem_erase.mp ht).2 (no _ ht)⟩
  have i := eq P p xp ((erase_subset _ _).trans inter_subset_left)
  have j := eq Q q xq ((erase_subset _ _).trans inter_subset_right)
  obtain ⟨u,ur,_,_,_,xu,_⟩ := Pent.enough G r xr
  apply no u _ ur
  rcases mem_union.mp (a.1.symm ▸ rs ur : u ∈ P ∪ Q) with h|h
  · rw [i];exact mem_filter.mpr ⟨h,xu⟩
  rw [j];exact mem_filter.mpr ⟨h,xu⟩
end
end Moore
namespace Moore
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {L S P Q R T : Finset V} {x y z w u v : V}

lemma Sparse.noThree (g : Sparse G L) (p : Pent G L P) (q : Pent G L Q) (r : Pent G L R)
    (ps : P ⊆ S) (qs : Q ⊆ S) (rs : R ⊆ S) (sc : S.card ≤ 7)
    (pq : P ≠ Q) (pr : P ≠ R) (qr : Q ≠ R) : False := by
  have d := Pent.only G g p q r ps qs rs sc pq pr qr
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((P ∩ Q) ∩ R).card by omega)
  obtain ⟨a,xr⟩ := mem_inter.mp hx
  obtain ⟨xp,xq⟩ := mem_inter.mp a
  obtain ⟨y,yh,yr,xy⟩ := Pent.miss G g p q r ps qs rs sc pq pr qr xp xq xr
  obtain ⟨z,zh,zq,xz⟩ := Pent.miss G g p r q ps rs qs sc pr pq qr.symm xp xr xq
  obtain ⟨w,wh,wp,xw⟩ := Pent.miss G g q r p qs rs ps sc qr pq.symm pr.symm xq xr xp
  obtain ⟨yp,yq⟩ := mem_inter.mp yh
  obtain ⟨zp,zr⟩ := mem_inter.mp zh
  obtain ⟨wq,wr⟩ := mem_inter.mp wh
  have ni : x ≠ y := by rintro rfl;exact yr xr
  have nj : x ≠ z := by rintro rfl;exact zq xq
  have nk : x ≠ w := by rintro rfl;exact wp xp
  have ij : y ≠ z := by rintro rfl;exact yr zr
  have ik : y ≠ w := by rintro rfl;exact yr wr
  have jk : z ≠ w := by rintro rfl;exact zq wq
  exact g.tri _ (p.sub yp) _ (p.sub zp) _ (q.sub wq)
    (Pent.nonedge G g p xp yp zp ni nj ij xy xz)
    (Pent.nonedge G g q xq yq wq ni nk ik xy xw)
    (Pent.nonedge G g r xr zr wr nj nk jk xz xw)
variable {C : Finset (Finset V)}

lemma Sparse.seven (g : Sparse G L) (sc : S.card ≤ 7)
    (all : ∀ P ∈ C, Pent G L P ∧ P ⊆ S) : C.card ≤ 2 := by
  by_contra! high
  obtain ⟨D,sub,dc⟩ := exists_subset_card_eq (show 3 ≤ C.card by omega)
  obtain ⟨P,Q,R,pq,pr,qr,rfl⟩ := card_eq_three.mp dc
  obtain ⟨p,ps⟩ := all P (sub (by simp))
  obtain ⟨q,qs⟩ := all Q (sub (by simp))
  obtain ⟨r,rs⟩ := all R (sub (by simp))
  exact Sparse.noThree G g p q r ps qs rs sc pq pr qr

lemma Sparse.eight (g : Sparse G L) (sc : S.card ≤ 8)
    (all : ∀ P ∈ C, Pent G L P ∧ P ⊆ S) : C.card ≤ 5 := by
  by_cases low : S.card ≤ 7
  · exact (Sparse.seven G g low all).trans (by decide)
  have count : ∀ x ∈ S, ∑ P ∈ C, (if x ∉ P then 1 else 0 : ℕ) ≤ 2 := by
    intro x hx
    rw [sum_boole,Nat.cast_id]
    apply Sparse.seven G g (S:=S.erase x) (by rw [card_erase_of_mem hx];omega)
    intro P hp
    obtain ⟨pc,xo⟩ := mem_filter.mp hp
    obtain ⟨p,ps⟩ := all P pc
    exact ⟨p,fun t ht => mem_erase.mpr ⟨by rintro rfl;exact xo ht,ps ht⟩⟩
  have b := ten_sum count
  rw [sum_comm] at b
  have c : ∀ P ∈ C, ∑ x ∈ S, (if x ∉ P then 1 else 0 : ℕ) = 3 := by
    intro P hp
    obtain ⟨p,ps⟩ := all P hp
    have eq : S.filter (fun x => x ∉ P) = S \ P := by ext;simp
    rw [sum_boole,Nat.cast_id,eq,card_sdiff_of_subset ps,p.five]
    omega
  rw [ten_uniform c] at b
  omega
end

def pents {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) :=
  (L.powersetCard 5).filter fun P => ∀ x ∈ P, inside G P x = 2

lemma pent_mem {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {L P : Finset V} :
    P ∈ pents G L ↔ Pent G L P := by
  rw [pents,mem_filter,mem_powersetCard]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun p => ⟨⟨p.sub,p.five⟩,p.deg⟩⟩
end Moore
namespace Moore
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {L S P Q R T : Finset V} {x y z w u v : V}

def branch (L : Finset V) (x y : V) := insert y ((links G L y).erase x)
def ball (L : Finset V) (x : V) (T : Finset V) := insert x (T.biUnion (branch G L x))
def shore (L : Finset V) (x y : V) := ball G L x ((links G L x).erase y)
def mass (L : Finset V) (x : V) := ∑ y ∈ links G L x, inside G L y

lemma branch_mem : w ∈ branch G L x y ↔ w = y ∨ (w ≠ x ∧ w ∈ L ∧ G.Adj y w) := by
  rw [branch,mem_insert,mem_erase,links,mem_filter]

lemma branchSz (xl : x ∈ L) (xy : G.Adj x y) : (branch G L x y).card = inside G L y := by
  have m : x ∈ links G L y := mem_filter.mpr ⟨xl,xy.symm⟩
  have n : y ∉ (links G L y).erase x := fun h => (mem_filter.mp (mem_erase.mp h).2).2.ne rfl
  rw [branch,card_insert_of_notMem n,card_erase_of_mem m,link_card]
  have := card_pos.mpr (show (links G L y).Nonempty from ⟨x,m⟩)
  rw [link_card] at this
  omega

lemma Sparse.disjoint (g : Sparse G L) (xl : x ∈ L) (t : T ⊆ links G L x) :
    (T : Set V).PairwiseDisjoint (branch G L x) := by
  intro y hy z hz ne
  obtain ⟨yl,xy⟩ := mem_filter.mp (t hy)
  obtain ⟨zl,xz⟩ := mem_filter.mp (t hz)
  apply disjoint_left.mpr
  intro w wy wz
  rcases (branch_mem G).mp wy with rfl|⟨wx,wl,yw⟩ <;>
    rcases (branch_mem G).mp wz with h|⟨_,_,a⟩
  · exact ne h
  · exact g.tri _ xl _ yl _ zl xy xz a.symm
  · exact g.tri _ xl _ yl _ zl xy xz (h ▸ yw)
  exact wx (g.square _ wl _ xl _ yl _ zl ne yw.symm a.symm xy xz)

lemma Sparse.ball (g : Sparse G L) (xl : x ∈ L) (t : T ⊆ links G L x) :
    Moore.ball G L x T ⊆ L ∧ (Moore.ball G L x T).card = (∑ y ∈ T, inside G L y) + 1 := by
  have xo : x ∉ T.biUnion (branch G L x) := by
    intro h
    obtain ⟨y,yt,b⟩ := mem_biUnion.mp h
    exact ((branch_mem G).mp b).elim (mem_filter.mp (t yt)).2.ne (fun e => e.1 rfl)
  unfold Moore.ball
  constructor
  · apply insert_subset xl
    intro z hz
    obtain ⟨y,yt,b⟩ := mem_biUnion.mp hz
    rcases (branch_mem G).mp b with rfl|e
    · exact (mem_filter.mp (t yt)).1
    exact e.2.1
  rw [card_insert_of_notMem xo,card_biUnion (Sparse.disjoint G g xl t)]
  exact congrArg (· + 1) (sum_congr rfl fun y hy => branchSz G xl (mem_filter.mp (t hy)).2)

lemma Sparse.vertex (g : Sparse G L) (xl : x ∈ L) : mass G L x + 1 ≤ L.card := by
  obtain ⟨s,c⟩ := Sparse.ball G g xl (show links G L x ⊆ links G L x from Subset.rfl)
  exact c ▸ card_le_card s

lemma Sparse.shore (g : Sparse G L) (xl : x ∈ L) (yl : y ∈ L) (xy : G.Adj x y) :
    Moore.shore G L x y ⊆ L ∧ (Moore.shore G L x y).card + inside G L y = mass G L x + 1 := by
  have h : y ∈ links G L x := mem_filter.mpr ⟨yl,xy⟩
  obtain ⟨a,b⟩ := Sparse.ball G g xl (erase_subset y (links G L x))
  exact ⟨a,by unfold Moore.shore mass;rw [b,← sum_erase_add _ _ h];omega⟩
end
end Moore
namespace Moore
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {L S P Q R T : Finset V} {x y z w u v : V}

lemma Sparse.path (g : Sparse G L) (xl : x ∈ L) (yl : y ∈ L) (xy : G.Adj x y)
    (h : w ∈ Moore.shore G L x y) :
    w ≠ y ∧ (w ≠ x → ¬G.Adj y w) ∧
    (w ≠ x → ¬G.Adj x w → ∃ u ∈ L, u ≠ y ∧ G.Adj x u ∧ G.Adj u w) := by
  rcases mem_insert.mp h with rfl|k
  · exact ⟨xy.ne,fun n => False.elim (n rfl),fun n => False.elim (n rfl)⟩
  obtain ⟨u,hu,q⟩ := mem_biUnion.mp k
  obtain ⟨uy,ulink⟩ := mem_erase.mp hu
  obtain ⟨ul,xu⟩ := mem_filter.mp ulink
  rcases (branch_mem G).mp q with rfl|⟨wx,wl,uw⟩
  · exact ⟨uy,fun _ => g.tri _ xl _ yl _ ul xy xu,fun _ n => False.elim (n xu)⟩
  exact ⟨by rintro rfl;exact g.tri _ xl _ ul _ yl xu xy uw,
    fun _ a => wx (g.square _ wl _ xl _ ul _ yl uy uw.symm a.symm xu xy),
    fun _ _ => ⟨u,ul,uy,xu,uw⟩⟩

def load (L : Finset V) (x y : V) := (pents G L).filter (fun P => x ∈ P ∧ y ∈ P)
lemma Sparse.point (g : Sparse G L) (xl : x ∈ L) (yl : y ∈ L) (xy : G.Adj x y)
    (h : w ∈ Moore.shore G L x y ∩ Moore.shore G L y x) :
    ∃ P ∈ load G L x y, w ∈ P ∧ ¬G.Adj x w ∧ ¬G.Adj y w ∧
      ∀ z ∈ P, z ≠ x → z ≠ y → ¬G.Adj x z → ¬G.Adj y z → w = z := by
  obtain ⟨a,b⟩ := mem_inter.mp h
  obtain ⟨wy,ny,px⟩ := Sparse.path G g xl yl xy a
  obtain ⟨wx,nx,py⟩ := Sparse.path G g yl xl xy.symm b
  obtain ⟨u,ul,uy,xu,uw⟩ := px wx (nx wy)
  obtain ⟨v,vl,vx,yv,vw⟩ := py wy (ny wx)
  have wl := (Sparse.shore G g xl yl xy).1 a
  have uv : u ≠ v := by rintro rfl;exact g.tri _ xl _ yl _ ul xy xu yv
  have nuv := g.tri _ wl _ ul _ vl uw.symm vw.symm
  have nxv := g.tri _ yl _ xl _ vl xy.symm yv
  have nyu := g.tri _ xl _ yl _ ul xy xu
  let P : Finset V := {x,y,u,v,w}
  have p : Pent G L P := by
    refine ⟨insert_subset xl (insert_subset yl (insert_subset ul (insert_subset vl
      (singleton_subset_iff.mpr wl)))),?_,?_⟩
    · simp [P,xy.ne,xu.ne,vx.symm,wx.symm,uy.symm,yv.ne,wy.symm,uv,uw.ne,vw.ne]
    intro z hz
    simp only [P,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;>
      simp [-sum_boole,inside,P,xy.ne,xu.ne,vx.symm,wx.symm,uy.symm,yv.ne,wy.symm,uv,uw.ne,vw.ne,
        xy,xu,yv,uw,vw,xy.symm,xu.symm,yv.symm,uw.symm,vw.symm,
        nx wy,ny wx,nuv,nxv,nyu,mt SimpleGraph.Adj.symm (nx wy),mt SimpleGraph.Adj.symm (ny wx),
        mt SimpleGraph.Adj.symm nuv,mt SimpleGraph.Adj.symm nxv,mt SimpleGraph.Adj.symm nyu]
  refine ⟨P,mem_filter.mpr ⟨(pent_mem G).mpr p,by simp [P]⟩,by simp [P],nx wy,ny wx,?_⟩
  intro z hz zx zy xm ym
  simp only [P,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact False.elim (zx rfl)
  · exact False.elim (zy rfl)
  · exact False.elim (xm xu)
  · exact False.elim (ym yv)
  rfl

lemma Sparse.edge (g : Sparse G L) (xl : x ∈ L) (yl : y ∈ L) (xy : G.Adj x y) :
    mass G L x + mass G L y + 2 ≤ L.card + inside G L x + inside G L y + (load G L x y).card := by
  obtain ⟨a,c⟩ := Sparse.shore G g xl yl xy
  obtain ⟨b,d⟩ := Sparse.shore G g yl xl xy.symm
  have e : (Moore.shore G L x y ∩ Moore.shore G L y x).card ≤ (load G L x y).card := by
    have key := fun (z : V) (hz : z ∈ Moore.shore G L x y ∩ Moore.shore G L y x) =>
      Sparse.point G g xl yl xy hz
    choose! f hf using key
    apply card_le_card_of_injOn f
    · exact fun z hz => (hf z hz).1
    intro z hz w hw eq
    obtain ⟨_,zw,xz,yz,last⟩ := hf z hz
    obtain ⟨_,ww,xw,yw,_⟩ := hf w hw
    obtain ⟨wx,_,_⟩ := Sparse.path G g yl xl xy.symm (mem_inter.mp hw).2
    obtain ⟨wy,_,_⟩ := Sparse.path G g xl yl xy (mem_inter.mp hw).1
    exact last w (eq.symm ▸ ww) wx wy xw yw
  have k := card_le_card (union_subset a b)
  have t := card_union_add_card_inter (Moore.shore G L x y) (Moore.shore G L y x)
  omega
end
end Moore
namespace Moore
section
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
variable {L S P Q R T : Finset V} {x y z w u v : V}

def esum (L : Finset V) (f : V → V → ℕ) := ∑ x ∈ L, ∑ y ∈ links G L x, f x y

lemma esum_swap (f : V → V → ℕ) : esum G L f = esum G L (fun x y => f y x) := by
  unfold esum links
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [G.adj_comm y x]

lemma esum_mono {f k : V → V → ℕ} (h : ∀ x ∈ L, ∀ y ∈ L, G.Adj x y → f x y ≤ k x y) :
    esum G L f ≤ esum G L k :=
  sum_le_sum fun x xl => sum_le_sum fun y yl =>
    h x xl y (mem_filter.mp yl).1 (mem_filter.mp yl).2

lemma esum_left (f : V → ℕ) :
    esum G L (fun x _ => f x) = ∑ x ∈ L, inside G L x * f x := by
  simp only [esum,sum_const,smul_eq_mul,link_card]

lemma esum_const (c : ℕ) : esum G L (fun _ _ => c) = twice G L * c := by
  rw [esum_left,twice,sum_mul]

lemma esum_add (f k : V → V → ℕ) :
    esum G L (fun x y => f x y + k x y) = esum G L f + esum G L k := by
  simp only [esum,sum_add_distrib]

lemma esum_mul (c : ℕ) (f : V → V → ℕ) :
    esum G L (fun x y => c * f x y) = c * esum G L f := by
  simp only [esum,mul_sum]

lemma esum_mass :
    esum G L (fun x _ => mass G L x) = esum G L (fun x y => inside G L x * inside G L y) := by
  rw [esum_left]
  simp only [esum,mass,mul_sum]
variable [LinearOrder V]

lemma esum_load : esum G L (fun x y => (load G L x y).card) = (pents G L).card * 10 := by
  have k : ∀ x y : V, (load G L x y).card =
      ∑ P ∈ pents G L, (if x ∈ P ∧ y ∈ P then 1 else 0 : ℕ) :=
    fun x y => by rw [sum_boole,Nat.cast_id,load]
  simp only [esum,k]
  have sw : ∀ x, (∑ y ∈ links G L x, ∑ P ∈ pents G L, (if x ∈ P ∧ y ∈ P then 1 else 0 : ℕ)) =
      ∑ P ∈ pents G L, ∑ y ∈ links G L x, (if x ∈ P ∧ y ∈ P then 1 else 0 : ℕ) :=
    fun _ => sum_comm
  simp only [sw]
  rw [sum_comm]
  apply ten_uniform
  intro P hp
  have p := (pent_mem G).mp hp
  have j : ∀ x ∈ L, (∑ y ∈ links G L x, (if x ∈ P ∧ y ∈ P then 1 else 0 : ℕ)) =
      if x ∈ P then 2 else 0 := by
    intro x _
    by_cases xp : x ∈ P
    · have a : (links G L x).filter (fun y => x ∈ P ∧ y ∈ P) = links G P x := by
        ext y
        simp only [links,mem_filter]
        exact ⟨fun h => ⟨h.2.2,h.1.2⟩,fun h => ⟨⟨p.sub h.1,h.2⟩,xp,h.1⟩⟩
      rw [sum_boole,Nat.cast_id,a,link_card,p.deg x xp,if_pos xp]
    simp [xp]
  have eq : L.filter (fun x => x ∈ P) = P := by
    ext x
    exact mem_filter.trans ⟨And.right,fun h => ⟨p.sub h,h⟩⟩
  rw [sum_congr rfl j,← sum_filter,eq,sum_const,smul_eq_mul,p.five]

lemma Sparse.total (g : Sparse G L) :
    2 * esum G L (fun x y => inside G L x * inside G L y) + twice G L * 2 ≤
    twice G L * L.card + 2 * esum G L (fun x _ => inside G L x) + (pents G L).card * 10 := by
  have h := esum_mono G (L:=L) (f:=fun x y => mass G L x + mass G L y + 2)
    (k:=fun x y => L.card + inside G L x + inside G L y + (load G L x y).card)
    (fun _ a _ b c => Sparse.edge G g a b c)
  simp only [esum_add,esum_const,esum_load] at h
  rw [esum_swap G (fun _ y => mass G L y),esum_swap G (fun _ y => inside G L y),esum_mass] at h
  omega
end
end Moore
namespace Moore
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {L S P Q R T : Finset V} {x y z w u v : V}

def localFee (a b i j : ℕ) : Prop :=
  60 * (a + i + j) ≤ 120 * (i*j) + (60*b)/i + (60*b)/j

lemma fee {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (b : ℕ) :
    esum G L (fun x _ => (60*b)/inside G L x) ≤ 60 * (L.card*b) := by
  rw [esum_left,← Nat.mul_assoc,Nat.mul_comm 60 L.card,Nat.mul_assoc]
  exact ten_sum (fun _ _ => Nat.mul_div_le _ _)

lemma Sparse.rate (g : Sparse G L) (d : ∀ x ∈ L, inside G L x ≤ 6) (a b : ℕ)
    (rule : ∀ i j : Fin 7, 1 ≤ i.val → 1 ≤ j.val → localFee a b i.val j.val) :
    twice G L * (a+2) ≤ twice G L * L.card + 2 * (L.card*b) + (pents G L).card * 10 := by
  have h := esum_mono G (L:=L)
    (f:=fun x y => 60 * (a + inside G L x + inside G L y))
    (k:=fun x y => 120 * (inside G L x * inside G L y) +
      (60*b)/inside G L x + (60*b)/inside G L y)
    (fun x xl y yl xy => rule ⟨_,Nat.lt_succ_of_le (d x xl)⟩ ⟨_,Nat.lt_succ_of_le (d y yl)⟩
      (by change 0 < inside G L x;rw [← link_card];exact card_pos.mpr ⟨y,mem_filter.mpr ⟨yl,xy⟩⟩)
      (by change 0 < inside G L y;rw [← link_card];exact card_pos.mpr ⟨x,mem_filter.mpr ⟨xl,xy.symm⟩⟩))
  rw [esum_mul,esum_add,esum_add,esum_const,esum_add,esum_add,esum_mul,
    esum_swap G (fun _ y => inside G L y),esum_swap G (fun _ y => (60*b)/inside G L y)] at h
  rw [Nat.mul_add]
  have := Sparse.total G g
  have := fee G L b
  omega
lemma low_table : ∀ i j : Fin 7, 1 ≤ i.val → 1 ≤ j.val → localFee 32 30 i.val j.val := by
  unfold localFee
  decide +kernel
lemma high_table : ∀ i j : Fin 7, 1 ≤ i.val → 1 ≤ j.val → localFee 80 112 i.val j.val := by
  unfold localFee
  decide +kernel
set_option maxHeartbeats 4000000 in

lemma bounds : ∀ i : Fin 31, ∀ j : Fin 4, ∀ k : Fin 2,
    let n := i.val
    let e := j.val
    let t := 6*n+6*e+2*k.val-42
    let h := if e = 1 then 2*k.val else 5*e
    9+e ≤ n →
    (34-n)*t ≤ 60*n + 10*h →
    (82-n)*t ≤ 224*n + 10*h →
    (e = 0 ∧ n ≤ 14) ∨ (e = 1 ∧ n = 10 ∧ k.val = 0) := by
  decide +kernel

lemma sharpen {m n k b h t : ℕ} (r : m*k ≤ m*n + 2*(n*b) + h*10) (s : t ≤ m) :
    (k-n)*t ≤ 2*b*n + 10*h := by
  have := Nat.mul_le_mul_left (k-n) s
  rw [Nat.sub_mul k n m,Nat.mul_comm k m,Nat.mul_comm n m] at this
  rw [Nat.mul_comm n b,← Nat.mul_assoc,Nat.mul_comm h 10] at r
  omega

lemma Sparse.final (g : Sparse G L) (d : ∀ x ∈ L, inside G L x ≤ 6) {e f : ℕ}
    (es : e ≤ 3) (ns : 9+e ≤ L.card) (nl : L.card ≤ 30)
    (tw : twice G L + 42 = 6*L.card+6*e+2*f)
    (cap : (pents G L).card ≤ 5*e) (one : e = 1 → (pents G L).card ≤ 2)
    (none : e = 1 → f = 0 → (pents G L).card = 0) :
    (e = 0 ∧ L.card ≤ 14) ∨ (e = 1 ∧ L.card = 10 ∧ f = 0) := by
  let k := min f 1
  have kb : k ≤ 1 := min_le_right _ _
  have kl : k ≤ f := min_le_left _ _
  have kc : k = 0 → f = 0 := by unfold k;omega
  have t : 6*L.card+6*e+2*k-42 ≤ twice G L := by omega
  have h : (pents G L).card ≤ if e = 1 then 2*k else 5*e := by
    split
    · rename_i eq
      specialize one eq
      specialize none eq
      omega
    exact cap
  have lo := sharpen (Sparse.rate G g d 32 30 low_table) t
  have hi := sharpen (Sparse.rate G g d 80 112 high_table) t
  have b := bounds ⟨L.card,by omega⟩ ⟨e,by omega⟩ ⟨k,by omega⟩ ns
    (lo.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 10 h) _))
    (hi.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 10 h) _))
  exact b.imp_right fun r => ⟨r.1,r.2.1,kc r.2.2⟩
end
end Moore
namespace Moore
variable {A K L D B E P Q : Finset V} {x y z u v w : V}

structure Fourth (A K L D B E : Finset V) : Prop where
  side : Ring.Side G A
  upper : A.card ≤ 29
  size : K.card = A.card + 4
  tw : twice G K = 6*A.card + 30
  ls : L ⊆ K
  dl : ∀ x ∈ L, inside G K x = 6
  ds : D = K \ L
  bs : B ⊆ D
  db : ∀ x ∈ B, inside G K x = 7
  es : E = D \ B
  de : ∀ x ∈ E, inside G K x = 8

lemma fourth (p : Ring.Side G A) (hi : A.card ≤ 29) (sz : K.card = A.card + 4)
    (t : twice G K = 6*A.card + 30) : ∃ L D B E, Fourth G A K L D B E := by
  let l := K.filter (fun x => inside G K x = 6)
  let d := K \ l
  let b := d.filter (fun x => inside G K x = 7)
  refine ⟨l,d,b,d \ b,p,hi,sz,t,filter_subset _ _,fun _ h => (mem_filter.mp h).2,
    rfl,filter_subset _ _,fun _ h => (mem_filter.mp h).2,rfl,?_⟩
  intro x hx
  obtain ⟨xd,ob⟩ := mem_sdiff.mp hx
  obtain ⟨xk,ol⟩ := mem_sdiff.mp xd
  have six : inside G K x ≠ 6 := fun e => ol (mem_filter.mpr ⟨xk,e⟩)
  have seven : inside G K x ≠ 7 := fun e => ob (mem_filter.mpr ⟨xd,e⟩)
  obtain ⟨s,h⟩ := delete_data G xk
  have := p.b.top 3 (by decide) _ (show (K.erase x).card = A.card+3 by omega)
  have := p.ae
  have := inside_add G p.eight x K
  omega
namespace Fourth
variable {G}

lemma dk (p : Fourth G A K L D B E) : D ⊆ K := by rw [p.ds];exact sdiff_subset
lemma bk (p : Fourth G A K L D B E) : B ⊆ K := p.bs.trans p.dk
lemma ed (p : Fourth G A K L D B E) : E ⊆ D := by rw [p.es];exact sdiff_subset

lemma count (p : Fourth G A K L D B E) : B.card + 2*E.card = 6 ∧ L.card + 2 = A.card + E.card ∧
    twice G L + 42 = 6*L.card + 6*E.card + twice G D := by
  have cl : D.card + L.card = K.card := by rw [p.ds];exact card_sdiff_add_card_eq_card p.ls
  have cb : E.card + B.card = D.card := by rw [p.es];exact card_sdiff_add_card_eq_card p.bs
  have ll : across G L K = L.card * 6 := ten_uniform p.dl
  have bb : across G B K = B.card * 7 := ten_uniform p.db
  have ee : across G E K = E.card * 8 := ten_uniform p.de
  have dd : across G E K + across G B K = across G D K := by
    rw [p.es];exact sum_sdiff p.bs
  have kk : across G D K + across G L K = twice G K := by
    rw [p.ds];exact sum_sdiff p.ls
  have j := twice_diff G p.ls
  rw [← p.ds] at j
  have := p.size
  have := p.tw
  omega
lemma down (p : Fourth G A K L D B E) (xl : x ∈ L) : Level G A (K.erase x) 3 := by
  obtain ⟨s,t⟩ := delete_data G (p.ls xl)
  have := p.size
  have := p.tw
  have := p.dl x xl
  have := p.side.ae
  exact ⟨by omega,by omega⟩

lemma root (p : Fourth G A K L D B E) (xl : x ∈ L) (yl : y ∈ L) (xy : G.Adj x y) : y ∈ roots G (K.erase x) :=
  light_root G (p.ls xl) (p.ls yl) (p.dl y yl) xy

lemma sparse (p : Fourth G A K L D B E) : Sparse G L := by
  constructor
  · intro x xl y yl z zl xy xz
    exact level_indep G p.side.b (p.down xl) (by decide) (p.root xl yl xy) (p.root xl zl xz)
  intro x xl y yl z zl w wl zw xz xw yz yw
  by_contra xy
  have n : ¬G.Adj x y := fun a => level_indep G p.side.b (p.down xl) (by decide)
    (p.root xl yl a) (p.root xl zl xz) yz
  have d := inside_erase G (p.ls xl) y
  rw [p.dl _ yl,if_neg n] at d
  exact zw (leaf_unique G p.side.b (p.down xl) (p.root xl zl xz) (p.root xl wl xw)
    (mem_erase.mpr ⟨Ne.symm xy,p.ls yl⟩) (by omega) yz.symm yw.symm)

lemma bright (p : Fourth G A K L D B E) (xl : x ∈ L) (ub : u ∈ B) (xu : G.Adj x u) :
    inside G (K.erase x) u = 6 := by
  have d := inside_erase G (p.ls xl) u
  rw [p.db _ ub,if_pos xu] at d
  omega

lemma matching (p : Fourth G A K L D B E) (xl : x ∈ L) (yl : y ∈ L) (zl : z ∈ L) (ub : u ∈ B)
    (xu : G.Adj x u) (xy : G.Adj x y) (xz : G.Adj x z) (yu : G.Adj y u) (zu : G.Adj z u) :
    y = z :=
  leaf_unique G p.side.b (p.down xl) (p.root xl yl xy) (p.root xl zl xz)
    (mem_erase.mpr ⟨xu.ne.symm,p.bk ub⟩) (p.bright xl ub xu) yu zu
lemma shared (p : Fourth G A K L D B E) (xl : x ∈ L) (yl : y ∈ L) (ub : u ∈ B) (vb : v ∈ B)
    (xy : G.Adj x y) (xu : G.Adj x u) (xv : G.Adj x v)
    (yu : G.Adj y u) (yv : G.Adj y v) : ¬G.Adj u v := by
  intro uv
  have := p.side.n
  have := p.side.ac
  exact (leaf_edge G p.side.eight p.side.bad (by omega) p.side.b (p.down xl)
    (p.root xl yl xy) (p.root xl yl xy)
    (mem_erase.mpr ⟨xu.ne.symm,p.bk ub⟩) (p.bright xl ub xu) yu
    (mem_erase.mpr ⟨xv.ne.symm,p.bk vb⟩) (p.bright xl vb xv) yv uv).1 rfl

lemma types (p : Fourth G A K L D B E) (xk : x ∈ K) : x ∈ L ∨ x ∈ B ∨ x ∈ E := by
  by_cases xl : x ∈ L
  · exact .inl xl
  by_cases xb : x ∈ B
  · exact .inr (.inl xb)
  right;right
  rw [p.es,p.ds]
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xk,xl⟩,xb⟩
end Fourth
end Moore
namespace Moore
variable {A K L D B E P Q : Finset V} {x y z u v w : V}
namespace Fourth
variable {G}

lemma contact (p : Fourth G A K L D B E) (q : Pent G L P) (ub : u ∈ B) : inside G P u ≤ 3 := by
  let T := links G P u
  have st : T ⊆ P := filter_subset _ _
  have f : ∀ x ∈ T, inside G T x ≤ 1 := by
    intro x hx
    rw [← link_card]
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨yt,xy⟩ := mem_filter.mp hy
    obtain ⟨zt,xz⟩ := mem_filter.mp hz
    exact p.matching (q.sub (st hx)) (q.sub (st yt)) (q.sub (st zt)) ub
      (mem_filter.mp hx).2.symm xy xz (mem_filter.mp yt).2.symm (mem_filter.mp zt).2.symm
  have a : twice G T ≤ T.card * 1 := ten_sum f
  have b : across G T P = T.card * 2 := ten_uniform (fun x h => q.deg x (st h))
  have c : twice G P = P.card * 2 := ten_uniform q.deg
  have := twice_diff G st
  have := q.five
  have : T.card = inside G P u := link_card G _ _
  omega

lemma pent_terminal (p : Fourth G A K L D B E) (q : Pent G L P) :
    ∃ w ∈ E, inside G P w = 5 ∧ (E.card = 1 → inside G D w ≥ 1) := by
  have s := q.sub.trans p.ls
  have t : across G P K = P.card*6 := ten_uniform (fun x h => p.dl _ (q.sub h))
  have := twice_diff G s
  have m : twice G P = P.card*2 := ten_uniform q.deg
  have sz := card_sdiff_of_subset s
  have := p.size
  have := p.tw
  have := p.side.ac
  have := q.five
  have weak : ¬Strong G (K \ P) := by
    intro co
    have := Ring.Side.headBound G p.side (by omega) co
    omega
  have terminal : ∀ S : Finset V, S ⊆ K \ P → 0 < S.card → ∃ w ∈ S, inside G S w ≤ 3 := by
    intro S sub pos
    by_contra! h
    exact weak ⟨S,sub,card_pos.mp pos,fun x hx => h x hx⟩
  obtain ⟨w,wm,dw⟩ := terminal _ Subset.rfl (by omega)
  obtain ⟨wk,wo⟩ := mem_sdiff.mp wm
  have ws := inside_split G s w
  rcases p.types wk with l|b|we
  · have := p.dl _ l
    have := Pent.outside G p.sparse q l wo
    omega
  · have := p.db _ b
    have := p.contact q b
    omega
  have := p.de _ we
  have := inside_card G P w
  refine ⟨w,we,by omega,?_⟩
  intro sole
  have := card_erase_of_mem wm
  obtain ⟨x,xm,dx⟩ := terminal _ (erase_subset w (K \ P)) (by omega)
  obtain ⟨xw,xc⟩ := mem_erase.mp xm
  obtain ⟨xk,xo⟩ := mem_sdiff.mp xc
  have := inside_split G s x
  have de := inside_erase G wm x
  rcases p.types xk with l|b|e
  · have := p.dl _ l
    have := Pent.outside G p.sparse q l xo
    split at de <;> omega
  · have := p.db _ b
    have := p.contact q b
    have wx : G.Adj w x := by by_contra n;rw [if_neg n] at de;omega
    change 0 < inside G D w
    rw [← link_card]
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨p.bs b,wx⟩⟩
  exact False.elim (xw (card_le_one.mp sole.le x e w we))

lemma pent_hits (p : Fourth G A K L D B E) (q : Pent G L P) :
    ∃ w ∈ E, P ⊆ links G L w ∧ (E.card = 1 → inside G D w ≥ 1) := by
  obtain ⟨w,we,deg,h⟩ := p.pent_terminal q
  exact ⟨w,we,fun x hx => mem_filter.mpr ⟨q.sub hx,all_links G (deg.trans q.five.symm) x hx⟩,h⟩

lemma cap (p : Fourth G A K L D B E) : (pents G L).card ≤ 5*E.card := by
  let F := fun w => (pents G L).filter (fun P => P ⊆ links G L w)
  have s : pents G L ⊆ E.biUnion F := by
    intro P hp
    obtain ⟨w,we,l,_⟩ := p.pent_hits ((pent_mem G).mp hp)
    exact mem_biUnion.mpr ⟨w,we,mem_filter.mpr ⟨hp,l⟩⟩
  have b : ∀ w ∈ E, (F w).card ≤ 5 := by
    intro w we
    apply Sparse.eight G p.sparse (S:=links G L w)
    · rw [link_card]
      exact (inside_mono G p.ls w).trans (p.de _ we).le
    intro P hp
    exact ⟨(pent_mem G).mp (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  rw [Nat.mul_comm]
  exact (card_le_card s).trans (card_biUnion_le.trans (ten_sum b))

lemma small (p : Fourth G A K L D B E) (e : E.card = 1) : (pents G L).card ≤ 2 ∧
    (twice G D = 0 → (pents G L).card = 0) := by
  by_cases zero : (pents G L).card = 0
  · exact ⟨by omega,fun _ => zero⟩
  obtain ⟨Q,hq⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
  obtain ⟨w,we,_,pos⟩ := p.pent_hits ((pent_mem G).mp hq)
  specialize pos e
  have hw := inside_split G p.ls w
  rw [← p.ds,p.de w we] at hw
  constructor
  · apply Sparse.seven G p.sparse (S:=links G L w) (by rw [link_card];omega)
    intro P hp
    have q := (pent_mem G).mp hp
    obtain ⟨v,ve,s,_⟩ := p.pent_hits q
    have := card_le_one.mp e.le v ve w we
    exact ⟨q,this ▸ s⟩
  have : inside G D w ≤ twice G D := single_le_sum (f:=inside G D) (fun _ _ => Nat.zero_le _) (p.ed we)
  omega
lemma range (p : Fourth G A K L D B E) : (E.card = 0 ∧ L.card ≤ 14) ∨
    (E.card = 1 ∧ L.card = 10 ∧ twice G D = 0) := by
  obtain ⟨f,ff⟩ := twice_even G D
  obtain ⟨a,b,c⟩ := p.count
  have := p.side.ac
  have := p.upper
  have h := Sparse.final G p.sparse
    (fun x h => (inside_mono G p.ls x).trans (p.dl x h).le) (e:=E.card) (f:=f)
    (by omega) (by omega) (by omega) (by omega) p.cap
    (fun e => (p.small e).1) (fun e z => (p.small e).2 (by omega))
  omega

lemma no_pentagon (p : Fourth G A K L D B E) : (pents G L).card = 0 := by
  rcases p.range with r|r
  · have := p.cap
    omega
  exact (p.small r.1).2 r.2.2

lemma edge (p : Fourth G A K L D B E) (xl : x ∈ L) (yl : y ∈ L) (xy : G.Adj x y) :
    mass G L x + mass G L y + 2 ≤ L.card + inside G L x + inside G L y := by
  have := Sparse.edge G p.sparse xl yl xy
  have sub : load G L x y ⊆ pents G L := filter_subset _ _
  have := card_le_card sub
  have := p.no_pentagon
  omega
end Fourth
end Moore
namespace Moore
variable {A K L D B E P Q : Finset V} {x y z u v w : V}
namespace Fourth
variable {G}
variable {T C U : Finset V} {t : V}

lemma triangle (p : Fourth G A K L D B E) (s : Level G A U 1) (hx : x ∈ U) (hy : y ∈ U)
    (dx : inside G U x = 5) (dy : inside G U y = 5) (xy : G.Adj x y) :
    ∃ z ∈ U, inside G U z = 5 ∧ G.Adj x z ∧ G.Adj y z := by
  have := p.side.ac
  have := p.side.n
  exact low_triangle G p.side.eight p.side.bad (A:=A) (p.side.b.top 0 (by decide))
    (by omega) (by rw [card_compl];omega) s.size s.edges
    (Level.strong_deg G p.side.b s (by decide)) hx hy dx dy xy

lemma outer (p : Fourth G A K L D B E) : Kᶜ.card + 5 = A.card ∧ twice G Kᶜ + 12 = 6*Kᶜ.card ∧
    ∀ z ∈ Kᶜ, 3 ≤ inside G Kᶜ z := by
  have := p.size
  have := p.tw
  have := p.side.ac
  have := p.side.n
  have c := degree_count G p.side.eight K
  have d := degree_count G p.side.eight Kᶜ
  rw [cut_symm] at d
  have sz := card_compl K
  refine ⟨by omega,by omega,?_⟩
  intro z hz
  obtain ⟨u,v⟩ := delete_data G hz
  have := p.side.cap (S:=Kᶜ.erase z) (by omega) (by omega)
  omega

lemma reverse (p : Fourth G A K L D B E) (ck : C ⊆ K) (cc : C.card = 6) (ac : across G C K = 38)
    (deg : ∀ z ∈ C, inside G C z + 3 = inside G K z) :
    Level G A (C ∪ Kᶜ) 1 ∧ ∀ z ∈ C, inside G (C ∪ Kᶜ) z = 5 := by
  have dj : Disjoint C Kᶜ := disjoint_left.mpr fun _ h k => mem_compl.mp k (ck h)
  have d : ∀ z ∈ C, inside G (C ∪ Kᶜ) z = 5 := by
    intro z hz
    rw [add30 G dj]
    have := deg z hz
    have := inside_add G p.side.eight z K
    omega
  obtain ⟨size,edges,_⟩ := p.outer
  have j : across G C (C ∪ Kᶜ) = C.card * 5 := ten_uniform d
  rw [across_union G dj] at j
  change twice G C + _ = _ at j
  have := across_compl G p.side.eight C K
  have := p.side.ae
  exact ⟨⟨by rw [card_union_of_disjoint dj];omega,by rw [twice_union G dj];omega⟩,d⟩

lemma too_many (p : Fourth G A K L D B E) (ck : C ⊆ K) (cc : C.card = 6) (ac : across G C K = 38)
    (deg : ∀ z ∈ C, inside G C z + 3 = inside G K z)
    (tc : t ∈ C) (tl : t ∈ L) (tr : T ⊆ C) (ct : T.card = 3)
    (adj : ∀ x ∈ T, G.Adj t x) (nil : ∀ x ∈ T, ∀ y ∈ T, ¬G.Adj x y) : False := by
  obtain ⟨s,d⟩ := p.reverse ck cc ac deg
  have tot : T = links G C t := by
    apply eq_of_subset_of_card_le
    · exact fun x h => mem_filter.mpr ⟨tr h,adj x h⟩
    rw [link_card]
    have := deg t tc
    have := p.dl t tl
    omega
  have dj : Disjoint C Kᶜ := disjoint_left.mpr fun _ h k => mem_compl.mp k (ck h)
  have ext : ∀ x ∈ T, ∃ w ∈ links G Kᶜ t, G.Adj x w ∧ inside G C w ≤ 2 := by
    intro x hx
    obtain ⟨w,wu,dw,tw,xw⟩ := p.triangle s (mem_union_left _ tc) (mem_union_left _ (tr hx))
      (d t tc) (d x (tr hx)) (adj x hx)
    rcases mem_union.mp wu with wc|wo
    · have wt : w ∈ T := tot.symm ▸ (show w ∈ links G C t from mem_filter.mpr ⟨wc,tw⟩)
      exact False.elim (nil x hx w wt xw)
    rw [add30 G dj] at dw
    have := p.outer.2.2 w wo
    exact ⟨w,mem_filter.mpr ⟨wo,tw⟩,xw,by omega⟩
  choose! f hf using ext
  have le : T.card ≤ (links G Kᶜ t).card := by
    apply card_le_card_of_injOn f
    · exact fun x hx => (hf x hx).1
    intro x hx y hy eq
    obtain ⟨a,b,c⟩ := hf x hx
    have tw := (mem_filter.mp a).2
    have d' := inside_erase G tc (f x)
    rw [if_pos tw] at d'
    have yx : G.Adj y (f x) := eq.symm ▸ (hf y hy).2.1
    exact adjacent_unique G (show inside G (C.erase t) (f x) ≤ 1 by omega)
      (mem_erase.mpr ⟨(adj x hx).ne.symm,tr hx⟩)
      (mem_erase.mpr ⟨(adj y hy).ne.symm,tr hy⟩) b.symm yx.symm
  rw [link_card] at le
  have := inside_add G p.side.eight t K
  have := p.dl t tl
  omega
lemma dense (p : Fourth G A K L D B E) (tl : t ∈ L) (ub : u ∈ B) (vb : v ∈ B)
    (tu : ¬ G.Adj t u) (tv : ¬ G.Adj t v) (uv : G.Adj u v)
    (sub : T ⊆ L) (size : T.card = 3)
    (all : ∀ x ∈ T, G.Adj t x ∧ G.Adj u x ∧ G.Adj v x) : False := by
  let R : Finset V := {t,u,v}
  have tu' : t ≠ u := by rintro rfl;have := p.dl _ tl;have := p.db _ ub;omega
  have tv' : t ≠ v := by rintro rfl;have := p.dl _ tl;have := p.db _ vb;omega
  have nil : ∀ x ∈ T, ∀ y ∈ T, ¬G.Adj x y :=
    fun x hx y hy => p.sparse.tri _ tl _ (sub hx) _ (sub hy) (all _ hx).1 (all _ hy).1
  have dj : Disjoint T R := by
    apply disjoint_left.mpr
    intro x hx xr
    obtain ⟨a,b,c⟩ := all x hx
    simp [R,a.ne.symm,b.ne.symm,c.ne.symm] at xr
  have tr : R ⊆ K := insert_subset (p.ls tl) (insert_subset (p.bk ub) (singleton_subset_iff.mpr (p.bk vb)))
  have conn : ∀ w ∈ R, ∀ x ∈ T, G.Adj w x := by
    intro w wr x hx
    obtain ⟨a,b,c⟩ := all x hx
    simp only [R,mem_insert,mem_singleton] at wr
    rcases wr with rfl|rfl|rfl <;> assumption
  have rs : R.card = 3 := by simp [R,tu',tv',uv.ne]
  have deg : ∀ z ∈ T ∪ R, inside G (T ∪ R) z + 3 = inside G K z := by
    intro z hz
    rw [add30 G dj]
    rcases mem_union.mp hz with h|h
    · have a : inside G T z = 0 := Nat.eq_zero_of_not_pos fun e => by
        obtain ⟨x,hx,ax⟩ := (inside_pos G).mp e
        exact nil z h x hx ax
      have b : inside G R z = R.card := ten_uniform (f:=fun x => if G.Adj z x then 1 else 0)
        (n:=1) (fun x hx => if_pos (conn x hx z h).symm) |>.trans (Nat.mul_one _)
      rw [a,b,rs,p.dl _ (sub h)]
    have j : inside G T z = T.card := ten_uniform (f:=fun x => if G.Adj z x then 1 else 0)
      (n:=1) (fun x hx => if_pos (conn z h x hx)) |>.trans (Nat.mul_one _)
    rw [j,size]
    simp only [R,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;>
      (first | rw [p.dl _ tl] | rw [p.db _ ub] | rw [p.db _ vb]) <;>
      simp [-sum_boole,inside,R,tu',tv',uv.ne,tu,tv,uv,uv.symm,mt SimpleGraph.Adj.symm tu,
        mt SimpleGraph.Adj.symm tv]
  have ac : across G (T ∪ R) K = 38 := by
    rw [across_sum G dj]
    have a : across G T K = T.card * 6 := ten_uniform (fun x h => p.dl _ (sub h))
    rw [a,size]
    simp [across,R,tu',tv',uv.ne,p.dl t tl,p.db u ub,p.db v vb]
  exact p.too_many (union_subset (sub.trans p.ls) tr)
    (by rw [card_union_of_disjoint dj,size,rs]) ac deg
    (mem_union_right _ (by simp [R])) tl subset_union_left size (fun _ h => (all _ h).1) nil
lemma noE (p : Fourth G A K L D B E) (ub : u ∈ B) (ve : v ∈ E) : ¬G.Adj u v := by
  intro uv
  have a : 0 < inside G D u := (inside_pos G).mpr ⟨v,p.ed ve,uv⟩
  have : inside G D u ≤ twice G D := single_le_sum (f:=inside G D) (fun _ _ => Nat.zero_le _) (p.bs ub)
  have := card_pos.mpr (show E.Nonempty from ⟨v,ve⟩)
  have := p.range
  omega

lemma near (p : Fourth G A K L D B E) (tl : t ∈ L) (ub : u ∈ B) :
    inside G (links G L t) u + sees G t u ≤ 2 := by
  by_cases tu : G.Adj t u
  · have le : inside G (links G L t) u ≤ 1 := by
      rw [← link_card]
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨a,b⟩ := mem_filter.mp hx
      obtain ⟨c,d⟩ := mem_filter.mp hy
      obtain ⟨xl,tx⟩ := mem_filter.mp a
      obtain ⟨yl,ty⟩ := mem_filter.mp c
      exact p.matching tl xl yl ub tu tx ty b.symm d.symm
    have := sees_le G t u
    omega
  rw [sees,if_neg tu,add_zero,← link_card]
  by_contra! high
  obtain ⟨T,sub,size⟩ := exists_subset_card_eq (show 3 ≤ _ from high)
  have all : ∀ x ∈ T, x ∈ L ∧ G.Adj t x ∧ G.Adj u x := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp (sub hx)
    exact ⟨(mem_filter.mp a).1,(mem_filter.mp a).2,b⟩
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := card_eq_three.mp size
  obtain ⟨xl,tx,ux⟩ := all x (by simp [eq])
  obtain ⟨yl,ty,uy⟩ := all y (by simp [eq])
  obtain ⟨zl,tz,uz⟩ := all z (by simp [eq])
  have ut : u ≠ t := by rintro rfl;have := p.dl _ tl;have := p.db _ ub;omega
  have du := inside_erase G (p.ls tl) u
  rw [if_neg tu,p.db _ ub] at du
  have := p.side.n
  have := p.side.ac
  obtain ⟨v,vh,dv,xv,yv,zv,uv⟩ := common_heavy G p.side.eight p.side.bad (by omega)
    p.side.b (p.down tl) (p.root tl xl tx) (p.root tl yl ty) (p.root tl zl tz)
    xy xz yz (mem_erase.mpr ⟨ut,p.bk ub⟩) (by omega) ux.symm uy.symm uz.symm
  have d := inside_erase G (p.ls tl) v
  rcases p.types (mem_erase.mp vh).2 with vl|vb|ve
  · have := p.dl _ vl;omega
  · rw [p.db _ vb] at d
    have tv : ¬G.Adj t v := by intro h;rw [if_pos h] at d;omega
    apply p.dense tl ub vb tu tv uv (fun x h => (all x h).1) size
    intro w hw
    refine ⟨(all _ hw).2.1,(all _ hw).2.2,?_⟩
    simp only [eq,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact xv.symm
    · exact yv.symm
    exact zv.symm
  exact p.noE ub ve uv
end Fourth
end Moore
namespace Moore
variable {A K L D B E P Q : Finset V} {x y z u v w : V}

lemma tight {V : Type} [DecidableEq V] {S : Finset V} {f : V → ℕ} {d : ℕ}
    (h : ∀ x ∈ S, f x ≤ d) (eq : S.card*d ≤ ∑ x ∈ S, f x) : ∀ x ∈ S, f x = d := by
  intro x hx
  have b : ∑ y ∈ S.erase x, f y ≤ (S.erase x).card*d :=
    ten_sum fun _ hy => h _ (mem_erase.mp hy).2
  have a := sum_erase_add S f hx
  rw [card_erase_of_mem hx] at b
  have z := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  have c : S.card*d = (S.card-1)*d+d := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel z]
  have := h x hx
  omega

def bill (L B : Finset V) (x : V) :=
  ∑ u ∈ B, (inside G (links G L x) u + sees G x u)
lemma saturated {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {L : Finset V} {x : V} {d : ℕ} (le : ∀ z ∈ L, inside G L z ≤ d)
    (high : d*d ≤ mass G L x) (eq : inside G L x = d) :
    mass G L x = d*d ∧ ∀ y ∈ L, G.Adj x y → inside G L y = d := by
  have m : ∀ y ∈ links G L x, inside G L y ≤ d :=
    fun _ h => le _ (mem_filter.mp h).1
  have c : (links G L x).card = d := (link_card G L x).trans eq
  have j : mass G L x ≤ (links G L x).card*d := ten_sum m
  rw [c] at j
  exact ⟨le_antisymm j high,fun y yl xy =>
    tight m (by rw [c];exact high) y (mem_filter.mpr ⟨yl,xy⟩)⟩
namespace Fourth
variable {G}

lemma balance (p : Fourth G A K L D B E) (xl : x ∈ L) :
    inside G L x + inside G B x + inside G E x = 6 := by
  have a := inside_split G p.ls x
  have b := inside_split G p.bs x
  rw [← p.ds,p.dl x xl] at a
  rw [← p.es] at b
  omega

lemma paying (p : Fourth G A K L D B E) (xl : x ∈ L) :
    bill G L B x ≤ B.card*2 ∧
    bill G L B x + mass G L x + inside G L x + (inside G L x + 1)*E.card ≥
      (inside G L x + 1)*6 := by
  constructor
  · exact ten_sum fun _ hu => p.near xl hu
  have a : bill G L B x = across G (links G L x) B + inside G B x := by
    rw [bill,sum_add_distrib,across_sym]
    rfl
  have s : ∑ y ∈ links G L x, (inside G L y + inside G B y + inside G E y) =
      (links G L x).card * 6 := ten_uniform fun _ h => p.balance (mem_filter.mp h).1
  rw [sum_add_distrib,sum_add_distrib,link_card] at s
  have b : ∑ y ∈ links G L x, inside G E y ≤ (links G L x).card * E.card :=
    ten_sum fun _ _ => inside_card G E _
  rw [link_card] at b
  have := p.balance xl
  have := inside_card G E x
  rw [Nat.add_mul _ 1 E.card,Nat.one_mul]
  unfold mass
  unfold across at a
  omega
lemma atMost (p : Fourth G A K L D B E) (xl : x ∈ L) : inside G L x ≤ 3 ∧
    (inside G L x = 3 → 9 ≤ mass G L x) := by
  have := Sparse.vertex G p.sparse xl
  obtain ⟨a,b⟩ := p.paying xl
  have := p.count
  rcases p.range with r|r
  · rw [r.1] at b;omega
  rw [r.1] at b
  omega

lemma fourteen (p : Fourth G A K L D B E) (xl : x ∈ L) (dx : inside G L x = 3) :
    L.card = 14 ∧ E.card = 0 ∧ twice G D = 0 ∧ ∀ y ∈ L, inside G L y = 3 := by
  have bound : ∀ z ∈ L, inside G L z ≤ 3 := fun _ h => (p.atMost h).1
  have mx := (p.atMost xl).2 dx
  obtain ⟨y,yl,xy⟩ := (inside_pos G).mp (show 0 < inside G L x by omega)
  have dy := (saturated G bound mx dx).2 y yl xy
  have my := (p.atMost yl).2 dy
  have := p.edge xl yl xy
  have := p.range
  have := p.count
  have max : twice G L ≤ L.card * 3 := ten_sum bound
  exact ⟨by omega,by omega,by omega,tight bound (show L.card*3 ≤ twice G L by omega)⟩

lemma marks (p : Fourth G A K L D B E) (e : E.card = 0) (xl : x ∈ L) (d : 2 ≤ inside G L x)
    (le : ∀ z ∈ L, inside G L z ≤ inside G L x) :
    (∀ y ∈ L, G.Adj x y → inside G L y = inside G L x) ∧
    ∀ u ∈ B, inside G (links G L x) u + sees G x u = 2 := by
  obtain ⟨a,b⟩ := p.paying xl
  rw [e] at b
  have := (p.atMost xl).1
  have := p.count
  have z : inside G L x * inside G L x + 6 = 5 * inside G L x := by
    rcases (show inside G L x = 2 ∨ inside G L x = 3 by omega) with h|h <;> rw [h]
  obtain ⟨m,h⟩ := saturated G le (by omega) (rfl : inside G L x = inside G L x)
  exact ⟨h,tight (fun _ h => p.near xl h) (show B.card*2 ≤ bill G L B x by omega)⟩

lemma bspl (p : Fourth G A K L D B E) (ub : u ∈ B) : inside G L u + inside G D u = 7 := by
  have := inside_split G p.ls u
  rw [p.db _ ub,← p.ds] at this
  omega
lemma two (p : Fourth G A K L D B E) (xl : x ∈ L) : inside G L x ≤ 2 := by
  have := (p.atMost xl).1
  by_contra! h
  obtain ⟨_,e,nil,all⟩ := p.fourteen xl (by omega)
  have := p.count
  obtain ⟨u,ub⟩ := card_pos.mp (show B.card > 0 by omega)
  have : inside G D u ≤ twice G D := single_le_sum (f:=inside G D) (fun _ _ => Nat.zero_le _) (p.bs ub)
  have c : (links G L u).card = 7 := by
    rw [link_card]
    have := p.bspl ub
    omega
  have a : ∀ z ∈ links G L u, inside G (links G L u) z = 1 := by
    intro z hz
    obtain ⟨zl,uz⟩ := mem_filter.mp hz
    have eq : links G (links G L u) z = links G (links G L z) u := by
      ext w
      simp only [links,mem_filter]
      exact ⟨fun k => ⟨⟨k.1.1,k.2⟩,k.1.2⟩,fun k => ⟨⟨k.1.1,k.2⟩,k.1.2⟩⟩
    rw [← link_card,eq,link_card]
    have := (p.marks e zl (by rw [all _ zl];decide)
      (fun _ r => (all _ r).le.trans (all _ zl).ge)).2 u ub
    rw [sees,if_pos uz.symm] at this
    omega
  have f : twice G (links G L u) = (links G L u).card * 1 := ten_uniform a
  obtain ⟨k,kf⟩ := twice_even G (links G L u)
  omega

lemma empty (p : Fourth G A K L D B E) : E.card = 0 := by
  have : twice G L ≤ L.card * 2 := ten_sum (fun _ h => p.two h)
  have := p.count
  have := p.range
  omega
end Fourth
end Moore
namespace Moore
variable {A K L D B E P Q : Finset V} {x y z u v w : V}
namespace Fourth
variable {G}

lemma running (p : Fourth G A K L D B E) (xl : x ∈ L) (dx : inside G L x = 2) :
    (∀ y ∈ L, G.Adj x y → inside G L y = 2) ∧
    ∀ u ∈ B, inside G (links G L x) u + sees G x u = 2 := by
  obtain ⟨a,b⟩ := p.marks p.empty xl dx.ge (fun _ h => (p.two h).trans dx.ge)
  exact ⟨fun _ h k => (a _ h k).trans dx,b⟩

lemma marked (p : Fourth G A K L D B E) (ub : u ∈ B) :
    ∃ x ∈ L, inside G L x = 2 ∧ G.Adj x u := by
  have ex : ∃ y ∈ L, inside G L y = 2 := by
    by_contra! h
    have a : twice G L ≤ L.card * 1 :=
      ten_sum (fun y hy => by have := p.two hy;have := h y hy;omega)
    have := p.count
    have := p.side.ac
    omega
  obtain ⟨y,yl,dy⟩ := ex
  have s := (p.running yl dy).2 u ub
  have := sees_le G y u
  obtain ⟨x,hx,ux⟩ := (inside_pos G).mp (show 0 < inside G (links G L y) u by omega)
  obtain ⟨xl,yx⟩ := mem_filter.mp hx
  exact ⟨x,xl,(p.running yl dy).1 _ xl yx,ux.symm⟩
variable {s t : V}

lemma pair (p : Fourth G A K L D B E) (ub : u ∈ B) : ∃ x ∈ L, ∃ s ∈ L, inside G L x = 2 ∧
    inside G L s = 2 ∧ G.Adj s x ∧ G.Adj s u ∧ G.Adj x u := by
  obtain ⟨x,xl,dx,xu⟩ := p.marked ub
  obtain ⟨n,h⟩ := p.running xl dx
  have := h u ub
  have := sees_le G x u
  obtain ⟨s,hs,us⟩ := (inside_pos G).mp (show 0 < inside G (links G L x) u by omega)
  obtain ⟨sl,xs⟩ := mem_filter.mp hs
  exact ⟨x,xl,s,sl,dx,n _ sl xs,xs.symm,us.symm,xu⟩
lemma follow (p : Fourth G A K L D B E) (ub : u ∈ B) (sl : s ∈ L) (xl : x ∈ L) (dx : inside G L x = 2)
    (sx : G.Adj s x) (su : G.Adj s u) (xu : G.Adj x u) :
    ∃ y ∈ L, ∃ t ∈ L, y ≠ s ∧ t ≠ x ∧ G.Adj x y ∧ G.Adj y t ∧ ¬G.Adj y u ∧ G.Adj t u := by
  have sr : s ∈ links G L x := mem_filter.mpr ⟨sl,sx.symm⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((links G L x).erase s).card by
    rw [card_erase_of_mem sr,link_card,dx];decide)
  obtain ⟨ys,yr⟩ := mem_erase.mp hy
  obtain ⟨yl,xy⟩ := mem_filter.mp yr
  have dy := (p.running xl dx).1 _ yl xy
  have yu : ¬G.Adj y u := fun h => ys (p.matching xl yl sl ub xu xy sx.symm h su)
  have xr : x ∈ links G L y := mem_filter.mpr ⟨xl,xy.symm⟩
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < ((links G L y).erase x).card by
    rw [card_erase_of_mem xr,link_card,dy];decide)
  obtain ⟨tx,tr⟩ := mem_erase.mp ht
  obtain ⟨tl,yt⟩ := mem_filter.mp tr
  have j := (p.running yl dy).2 u ub
  rw [sees,if_neg yu,add_zero] at j
  exact ⟨y,yl,t,tl,ys,tx,xy,yt,yu,(all_links G (j.trans ((link_card G L y).trans dy).symm) t tr).symm⟩
lemma apart (p : Fourth G A K L D B E) (sl : s ∈ L) (xl : x ∈ L) (yl : y ∈ L) (tl : t ∈ L)
    (vl : v ∈ L) (ys : y ≠ s)
    (sx : G.Adj s x) (xy : G.Adj x y) (yt : G.Adj y t)
    (sv : G.Adj s v) (vx : v ≠ x) :
    ¬G.Adj v x ∧ ¬G.Adj v y ∧ ¬G.Adj v t := by
  refine ⟨p.sparse.tri _ sl _ vl _ xl sv sx,
    fun vy => vx (p.sparse.square _ vl _ xl _ yl _ sl ys vy sv.symm xy sx.symm),?_⟩
  intro vt
  have vy : y ≠ v := by rintro rfl;exact p.sparse.tri _ xl _ sl _ yl sx.symm xy sv
  have ts : t ≠ s := by rintro rfl;exact p.sparse.tri _ xl _ sl _ yl sx.symm xy yt.symm
  have left : y ∈ Moore.shore G L s v := by
    apply mem_insert_of_mem
    exact mem_biUnion.mpr ⟨x,mem_erase.mpr ⟨vx.symm,mem_filter.mpr ⟨xl,sx⟩⟩,
      (branch_mem G).mpr (.inr ⟨ys,yl,xy⟩)⟩
  have right : y ∈ Moore.shore G L v s := by
    apply mem_insert_of_mem
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨ts,mem_filter.mpr ⟨tl,vt⟩⟩,
      (branch_mem G).mpr (.inr ⟨vy,yl,yt.symm⟩)⟩
  obtain ⟨P,hp,_⟩ := Sparse.point G p.sparse sl vl sv (mem_inter.mpr ⟨left,right⟩)
  have := card_pos.mpr (show (pents G L).Nonempty from ⟨P,(mem_filter.mp hp).1⟩)
  have := p.no_pentagon
  omega
end Fourth
end Moore
namespace Moore
variable {A K L D B E P Q : Finset V} {x y z u v w : V}
namespace Fourth
variable {G}
variable {s t : V}

lemma jump (p : Fourth G A K L D B E) (ub : u ∈ B) (sl : s ∈ L) (xl : x ∈ L) (dx : inside G L x = 2)
    (sx : G.Adj s x) (su : G.Adj s u) (xu : G.Adj x u) :
    ∃ v ∈ B, G.Adj u v ∧ G.Adj s v ∧ ¬G.Adj x v := by
  obtain ⟨y,yl,t,tl,ys,tx,xy,yt,yu,tu⟩ := p.follow ub sl xl dx sx su xu
  have sy := p.sparse.tri _ xl _ sl _ yl sx.symm xy
  have xt := p.sparse.tri _ yl _ xl _ tl xy.symm yt
  have st : ¬G.Adj s t := fun h => ys (p.sparse.square _ yl _ sl _ tl _ xl tx yt xy.symm h sx)
  have ns : s ≠ t := by rintro rfl;exact sy yt.symm
  have uy : u ≠ y := by rintro rfl;exact sy su
  let T : Finset V := {x,y,t}
  have sub : T ⊆ K := insert_subset (p.ls xl)
    (insert_subset (p.ls yl) (singleton_subset_iff.mpr (p.ls tl)))
  have c : T.card = 3 := by simp [T,xy.ne,tx.symm,yt.ne]
  have f : twice G T = 4 := by
    simp [-sum_boole,twice,inside,T,xy.ne,tx.symm,yt.ne,xy,xy.symm,yt,yt.symm,
      xt,mt SimpleGraph.Adj.symm xt]
  have k : across G T K = 18 := by
    simp [across,T,xy.ne,tx.symm,yt.ne,p.dl _ xl,p.dl _ yl,p.dl _ tl]
  have first : Level G A (K \ T) 1 := by
    have := card_sdiff_of_subset sub
    have := p.size
    have := twice_diff G sub
    have := p.tw
    have := p.side.ae
    exact ⟨by omega,by omega⟩
  have ss : s ∈ K \ T := mem_sdiff.mpr ⟨p.ls sl,by simp [T,sx.ne,ys.symm,ns]⟩
  have us : u ∈ K \ T := mem_sdiff.mpr ⟨p.bk ub,by simp [T,xu.ne.symm,uy,tu.ne.symm]⟩
  have ds : inside G (K \ T) s = 5 := by
    have a : inside G T s = 1 := by simp [-sum_boole,inside,T,xy.ne,tx.symm,yt.ne,sx,sy,st]
    have := inside_split G sub s
    have := p.dl _ sl
    omega
  have du : inside G (K \ T) u = 5 := by
    have a : inside G T u = 2 := by
      simp [-sum_boole,inside,T,xy.ne,tx.symm,yt.ne,xu.symm,mt SimpleGraph.Adj.symm yu,tu.symm]
    have := inside_split G sub u
    have := p.db _ ub
    omega
  obtain ⟨v,vs,dv,sv,uv⟩ := p.triangle first ss us ds du su
  obtain ⟨vk,vo⟩ := mem_sdiff.mp vs
  rcases p.types vk with vl|vb|ve
  · have vx : v ≠ x := fun e => vo (by simp [T,e])
    obtain ⟨a,b,d⟩ := p.apart sl xl yl tl vl ys sx xy yt sv vx
    have : inside G T v = 0 := by simp [-sum_boole,inside,T,xy.ne,tx.symm,yt.ne,a,b,d]
    have := inside_split G sub v
    have := p.dl _ vl
    omega
  · exact ⟨v,vb,uv,sv,fun xv => p.shared sl xl ub vb sx su sv xu xv uv⟩
  exact False.elim (p.noE ub ve uv)
lemma two_heavy (p : Fourth G A K L D B E) (ub : u ∈ B) : 2 ≤ inside G D u := by
  obtain ⟨x,xl,s,sl,dx,ds,sx,su,xu⟩ := p.pair ub
  obtain ⟨v,vb,uv,_,xv⟩ := p.jump ub sl xl dx sx su xu
  obtain ⟨w,wb,uw,xw,_⟩ := p.jump ub xl sl ds sx.symm xu su
  rw [← link_card]
  by_contra! high
  have := card_le_one.mp (show (links G D u).card ≤ 1 by omega)
    v (mem_filter.mpr ⟨p.bs vb,uv⟩) w (mem_filter.mpr ⟨p.bs wb,uw⟩)
  exact xv (this.symm ▸ xw)

lemma finish (p : Fourth G A K L D B E) : False := by
  have db : D = B := by
    symm
    apply eq_of_subset_of_card_le p.bs
    have := card_sdiff_add_card_eq_card p.bs
    rw [← p.es,p.empty] at this
    omega
  have lim : D.card*2 ≤ twice G D := by
    have j := sum_le_sum (s:=D) (f:=fun _ => 2) (g:=inside G D)
      (fun _ h => p.two_heavy (db ▸ h))
    rw [sum_const,smul_eq_mul] at j
    exact j
  have := p.count
  have := congrArg Finset.card db
  have := p.side.ac
  have := p.empty
  have : twice G L ≤ L.card * 2 := ten_sum (fun _ h => p.two h)
  omega
end Fourth

lemma no_fourth (p : Ring.Side G A) (hi : A.card ≤ 29) (sz : K.card = A.card+4)
    (t : twice G K = 6*A.card+30) : False := by
  obtain ⟨_,_,_,_,f⟩ := fourth G p hi sz t
  exact f.finish

lemma three_outside (p : Ring.Side G A) (hi : A.card ≤ 29) {H : Finset V}
    (s : Level G A H 3) (xo : x ∈ Hᶜ) : 3 ≤ inside G Hᶜ x := by
  have : (insert x H).card = A.card + 4 := by
    rw [card_insert_of_notMem (mem_compl.mp xo),s.size]
  have co : (insert x H)ᶜ.card + 5 = A.card := by
    have := p.ac;have := p.n;rw [card_compl];omega
  have j := degree_count G p.eight (insert x H)
  have k := degree_count G p.eight (insert x H)ᶜ
  rw [cut_symm] at k
  have := p.ac
  have := p.cap (S:=(insert x H)ᶜ) (by omega) (by omega)
  have := p.ae
  have := s.edges
  have := inside_add G p.eight x H
  have := twice_insert G (mem_compl.mp xo)
  by_contra! h
  exact no_fourth G p hi (K:=insert x H) (by omega) (by omega)
end Moore
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c d t : V}

structure Board (A H F : Finset V) : Prop where
  p : Ring.Side G A
  hi : A.card ≤ 29
  s : Level G A H 3
  out : F = Hᶜ
namespace Board
variable {G}

lemma size (m : Board G A H F) : F.card + 4 = A.card := by
  rw [m.out,card_compl]
  have := m.p.n
  have := m.p.ac
  have := m.s.size
  omega

lemma fe (m : Board G A H F) : twice G F + 14 = 6*F.card := by
  have := m.size
  have := m.s.edges
  have := m.s.size
  have := m.p.ae
  have := degree_count G m.p.eight H
  have h := degree_count G m.p.eight F
  rw [m.out,cut_symm,← m.out] at h
  omega

lemma weak (m : Board G A H F) : Weak G F := by
  rw [m.out]
  exact strong_weak G m.p.eight m.p.bad (level_core G m.p.b m.s (by decide))

lemma min (m : Board G A H F) (xf : x ∈ F) : 3 ≤ inside G F x := by
  rw [m.out] at xf ⊢
  exact Moore.three_outside G m.p m.hi m.s xf

lemma thin (m : Board G A H F) (sub : D ⊆ F) (size : D.card ≤ 4) (deg : ∀ x ∈ D, inside G F x = 3) :
    twice G D ≤ 2 := by
  have f := m.size
  have := m.p.ac
  have := m.fe
  have := card_sdiff_of_subset sub
  have a := weak_cap G (F \ D) (fun h => m.weak (strong_mono G h sdiff_subset)) (by omega)
  have b := twice_diff G sub
  have c : across G D F = D.card*3 := ten_uniform deg
  omega

lemma ds (m : Board G A H F) (sub : C ⊆ H) : Disjoint C F :=
  disjoint_left.mpr fun _ h k => mem_compl.mp (m.out ▸ k) (sub h)

lemma other (m : Board G A H F) (h : inside G H x = 6) : inside G F x = 2 := by
  rw [m.out]
  have := inside_add G m.p.eight x H
  omega
lemma terminal_unique (m : Board G A H F) (xf : x ∈ F) (yf : y ∈ F) (zf : z ∈ F) (wf : w ∈ F)
    (dx : inside G F x = 3) (dy : inside G F y = 3)
    (dz : inside G F z = 3) (dw : inside G F w = 3)
    (xy : G.Adj x y) (zw : G.Adj z w) : z = x ∨ z = y := by
  by_contra! no
  let D : Finset V := {x,y,z,w}
  have sz : D.card ≤ 4 := by
    have := card_insert_le x ({y,z,w} : Finset V)
    have := card_insert_le y ({z,w} : Finset V)
    have := card_insert_le z ({w} : Finset V)
    have := card_singleton w
    unfold D
    omega
  have sub : D ⊆ F := insert_subset xf (insert_subset yf (insert_subset zf (singleton_subset_iff.mpr wf)))
  have b := m.thin sub sz (by
    intro a ha
    simp only [D,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> assumption)
  have xc : x ∈ D := by simp [D]
  have yc : y ∈ D := by simp [D]
  have zc : z ∈ D := by simp [D]
  have : 0 < inside G D x := (inside_pos G).mpr ⟨y,yc,xy⟩
  have : 0 < inside G D y := (inside_pos G).mpr ⟨x,xc,xy.symm⟩
  have : 0 < inside G D z := (inside_pos G).mpr ⟨w,by simp [D],zw⟩
  have := sum_erase_add D (inside G D) xc
  have := sum_erase_add (D.erase x) (inside G D) (mem_erase.mpr ⟨xy.ne.symm,yc⟩)
  have := single_le_sum (f:=inside G D) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨no.2,mem_erase.mpr ⟨no.1,zc⟩⟩ : z ∈ (D.erase x).erase y)
  unfold twice at b
  omega
lemma stamp (m : Board G A H F) (s : Level G A U 1) (hx : x ∈ U) (hy : y ∈ U)
    (dx : inside G U x = 5) (dy : inside G U y = 5) (xy : G.Adj x y) :
    ∃ z ∈ U, inside G U z = 5 ∧ G.Adj x z ∧ G.Adj y z := by
  have := m.p.ac
  have := m.p.n
  exact low_triangle G m.p.eight m.p.bad (A:=A) (m.p.b.top 0 (by decide))
    (by omega) (by rw [card_compl];omega) s.size s.edges
    (Level.strong_deg G m.p.b s (by decide)) hx hy dx dy xy

lemma erase_triangle (m : Board G A H F) (s : Level G A U 1) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (dx : inside G U x = 5) (dy : inside G U y = 5) (dz : inside G U z = 5)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    ∃ w ∈ U \ {x,y,z}, inside G (U \ {x,y,z}) w ≤ 3 := by
  let T : Finset V := {x,y,z}
  have sub : T ⊆ U := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have c : T.card = 3 := by simp [T,xy.ne,xz.ne,yz.ne]
  have j : across G T U = 15 := by simp [across,T,xy.ne,xz.ne,yz.ne,dx,dy,dz]
  have k : twice G T = 6 := by
    simp [-sum_boole,twice,inside,T,xy.ne,xz.ne,yz.ne,xy,xz,yz,xy.symm,xz.symm,yz.symm]
  have := twice_diff G sub
  have := m.p.ae
  have := m.p.ac
  have := s.size
  have := s.edges
  have := card_sdiff_of_subset sub
  have h : Weak G (U \ T) := fun q => by
    have := Ring.Side.headBound G m.p (by omega) q
    omega
  obtain ⟨w,hw,dw⟩ := weak_point G h (card_pos.mp (by omega))
  exact ⟨w,hw,by change inside G (U \ T) w ≤ 3;omega⟩
end Board
end Orbit
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c d t : V}

structure Rims (A H F C R : Finset V) : Prop extends Board G A H F where
  cs : C ⊆ H
  low : ∀ x ∈ C, inside G H x = 6
  rs : R ⊆ C
  rim : ∀ x ∈ R, inside G C x = 3
  all : ∀ x ∈ C, inside G C x = 3 → x ∈ R
  top : ∀ x ∈ C, 3 ≤ inside G C x
  tri : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ∀ z ∈ R, G.Adj x z → ¬G.Adj y z
  two : ∀ x ∈ R, inside G R x = 2
  first : Level G A (C ∪ F) 1
variable {R : Finset V}
namespace Rims
variable {G}

lemma dis (p : Rims G A H F C R) : Disjoint C F := p.toBoard.ds p.cs
lemma slots (p : Rims G A H F C R) (xr : x ∈ R) : inside G F x = 2 := p.toBoard.other (p.low x (p.rs xr))
lemma degree (p : Rims G A H F C R) (xr : x ∈ R) : inside G (C ∪ F) x = 5 := by
  rw [add30 G p.dis,p.slots xr,p.rim x xr]

lemma witness (p : Rims G A H F C R) (xr : x ∈ R) (yr : y ∈ R) (xy : G.Adj x y) :
    ∃ u ∈ F, inside G F u = 3 ∧ G.Adj x u ∧ G.Adj y u ∧ inside G C u = 2 := by
  obtain ⟨u,hu,du,xu,yu⟩ := p.toBoard.stamp p.first (mem_union_left _ (p.rs xr))
    (mem_union_left _ (p.rs yr)) (p.degree xr) (p.degree yr) xy
  rw [add30 G p.dis] at du
  rcases mem_union.mp hu with uc|uf
  · have := p.toBoard.other (p.low u uc)
    exact False.elim (p.tri _ xr _ yr xy _ (p.all u uc (by omega)) xu yu)
  have := p.toBoard.min uf
  have : 2 ≤ inside G C u := by
    rw [← link_card]
    by_contra! high
    exact xy.ne (card_le_one.mp (by omega : (links G C u).card ≤ 1)
      x (mem_filter.mpr ⟨p.rs xr,xu.symm⟩) y (mem_filter.mpr ⟨p.rs yr,yu.symm⟩))
  exact ⟨u,uf,by omega,xu,yu,by omega⟩
lemma next (p : Rims G A H F C R) (xr : x ∈ R) (yr : y ∈ R) (xy : G.Adj x y) :
    ∃ z ∈ R, G.Adj x z ∧ z ≠ y := by
  have yx : y ∈ links G R x := mem_filter.mpr ⟨yr,xy⟩
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((links G R x).erase y).card by
    rw [card_erase_of_mem yx,link_card,p.two x xr];decide)
  obtain ⟨zy,zh⟩ := mem_erase.mp hz
  exact ⟨z,(mem_filter.mp zh).1,(mem_filter.mp zh).2,zy⟩

lemma exact_pair (p : Rims G A H F C R) (xr : x ∈ R) (yr : y ∈ R) (xy : G.Adj x y)
    (xu : G.Adj x u) (yu : G.Adj y u) (du : inside G C u = 2)
    (zc : z ∈ C) (zx : z ≠ x) (zy : z ≠ y) : ¬G.Adj z u := by
  intro zu
  exact zy (card_two_unique (show (links G C u).card ≤ 2 by rw [link_card,du])
    (mem_filter.mpr ⟨p.rs xr,xu.symm⟩) (mem_filter.mpr ⟨zc,zu.symm⟩)
    zx (mem_filter.mpr ⟨p.rs yr,yu.symm⟩) xy.ne.symm)

lemma contact (p : Rims G A H F C R) (xr : x ∈ R) (yr : y ∈ R) (xy : G.Adj x y)
    (uf : u ∈ F) (xu : G.Adj x u) (yu : G.Adj y u) (du : inside G C u = 2)
    (vf : v ∈ F) (vu : v ≠ u) (xv : G.Adj x v) :
    inside G F v = 3 ∧ inside G C v = 2 ∧ ¬ G.Adj y v := by
  obtain ⟨z,zr,xz,zy⟩ := p.next xr yr xy
  obtain ⟨w,wf,dw,xw,zw,cw⟩ := p.witness xr zr xz
  have wu : w ≠ u := by rintro rfl;exact p.exact_pair xr yr xy xu yu du (p.rs zr) xz.ne.symm zy zw
  have eq := card_two_unique (show (links G F x).card ≤ 2 by rw [link_card,p.slots xr])
    (mem_filter.mpr ⟨uf,xu⟩) (mem_filter.mpr ⟨vf,xv⟩) vu (mem_filter.mpr ⟨wf,xw⟩) wu
  subst v
  exact ⟨dw,cw,p.exact_pair xr zr xz xw zw cw (p.rs yr) xy.ne.symm zy.symm⟩
lemma forced (p : Rims G A H F C R) (xr : x ∈ R) (yr : y ∈ R) (xy : G.Adj x y) :
    ∃ u ∈ F, ∃ v ∈ F, inside G F u = 3 ∧ inside G F v = 3 ∧ G.Adj u v ∧
      G.Adj x u ∧ G.Adj y u ∧ inside G C u = 2 ∧ inside G C v = 2 ∧
      (G.Adj x v ∨ G.Adj y v) := by
  obtain ⟨u,uf,du,xu,yu,cu⟩ := p.witness xr yr xy
  have d : inside G (C ∪ F) u = 5 := by rw [add30 G p.dis,du,cu]
  have xs := mem_union_left F (p.rs xr)
  have ys := mem_union_left F (p.rs yr)
  have us := mem_union_right C uf
  obtain ⟨v,hv,dv⟩ := p.toBoard.erase_triangle p.first xs ys us (p.degree xr) (p.degree yr)
    d xy xu yu
  obtain ⟨vs,vo⟩ := mem_sdiff.mp hv
  simp only [mem_insert,mem_singleton,not_or] at vo
  have t := inside_split G (show ({x,y,u} : Finset V) ⊆ C ∪ F from
    insert_subset xs (insert_subset ys (singleton_subset_iff.mpr us))) v
  have m := Level.strong_deg G p.p.b p.first (by decide) v vs
  have ct : inside G {x,y,u} v = sees G x v + (sees G y v + sees G u v) := by
    rw [insert30 G (show x ∉ ({y,u} : Finset V) by simp [xy.ne,xu.ne]),
      insert30 G (show y ∉ ({u} : Finset V) by simp [yu.ne])]
    simp only [inside,sum_singleton,sees,G.adj_comm v u]
  have lx := sees_le G x v
  have ly := sees_le G y v
  have lu := sees_le G u v
  rcases mem_union.mp vs with vc|vf
  · have no := p.exact_pair xr yr xy xu yu cu vc vo.1 vo.2.1
    have := (sees_zero G).mpr (mt SimpleGraph.Adj.symm no)
    have aux := p.toBoard.other (p.low v vc)
    rw [add30 G p.dis] at t m
    have vr := p.all v vc (by omega)
    exact False.elim (p.tri _ xr _ yr xy _ vr ((sees_one G).mp (by omega))
      ((sees_one G).mp (by omega)))
  have h : G.Adj x v ∨ G.Adj y v :=
    (show sees G x v = 1 ∨ sees G y v = 1 by omega).imp (sees_one G).mp (sees_one G).mp
  refine ⟨u,uf,v,vf,du,?_⟩
  rcases h with xv|yv
  · obtain ⟨f,c,n⟩ := p.contact xr yr xy uf xu yu cu vf vo.2.2 xv
    have := (sees_zero G).mpr n
    exact ⟨f,(sees_one G).mp (by omega),xu,yu,cu,c,.inl xv⟩
  obtain ⟨f,c,n⟩ := p.contact yr xr xy.symm uf yu xu cu vf vo.2.2 yv
  have := (sees_zero G).mpr n
  exact ⟨f,(sees_one G).mp (by omega),xu,yu,cu,c,.inr yv⟩
lemma impossible (p : Rims G A H F C R) (ex : R.Nonempty) : False := by
  obtain ⟨x,xr⟩ := ex
  obtain ⟨y,yr,xy⟩ := (inside_pos G).mp (show 0 < inside G R x by rw [p.two x xr];decide)
  obtain ⟨z,zr,yz,zx⟩ := p.next yr xr xy.symm
  obtain ⟨w,wr,zw,wy⟩ := p.next zr yr yz.symm
  have wx : w ≠ x := by rintro rfl;exact p.tri _ yr _ zr yz _ wr xy.symm zw
  obtain ⟨u,uf,v,vf,du,dv,uv,xu,yu,_,_,av⟩ := p.forced xr yr xy
  obtain ⟨a,af,b,bf,da,db,ab,za,wa,ca,_,_⟩ := p.forced zr wr zw
  have xa := p.exact_pair zr wr zw za wa ca (p.rs xr) zx.symm wx.symm
  have ya := p.exact_pair zr wr zw za wa ca (p.rs yr) yz.ne wy.symm
  rcases p.toBoard.terminal_unique uf vf af bf du dv da db uv ab with eq|eq
  · exact xa (eq.symm ▸ xu)
  exact av.elim (fun h => xa (eq.symm ▸ h)) (fun h => ya (eq.symm ▸ h))
end Rims
end Orbit
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c d t : V}
namespace Board
variable {G}

lemma first (m : Board G A H F) (ch : C ⊆ H) (size : C.card = 5)
    (rich : 36 ≤ twice G C + 2*across G C F) :
    Level G A (C ∪ F) 1 := by
  have sz := m.size
  have s : (C ∪ F).card = A.card + 1 := by rw [card_union_of_disjoint (m.ds ch)];omega
  have cap := m.p.b.top 1 (by decide) _ s
  have := m.fe
  have := m.p.ae
  have := twice_union G (m.ds ch)
  exact ⟨s,by omega⟩

lemma no_wheel (m : Board G A H F) (ch : C ⊆ H) (size : C.card = 5)
    (lo : ∀ x ∈ C, inside G H x = 6) (rich : 16 ≤ twice G C) : False := by
  have deg : ∀ x ∈ C, inside G F x = 2 := fun _ h => m.other (lo _ h)
  have ac : across G C F = C.card * 2 := ten_uniform deg
  have s := m.first ch size (by omega)
  have mn : ∀ x ∈ C, 3 ≤ inside G C x := by
    intro x hx
    have a := Level.strong_deg G m.p.b s (by decide) x (mem_union_left F hx)
    rw [add30 G (m.ds ch),deg x hx] at a
    omega
  have e : twice G C = 16 := by
    have := s.edges
    have := m.p.ae
    have := m.size
    have := m.fe
    have := twice_union G (m.ds ch)
    omega
  obtain ⟨t,tc,dt,rim⟩ := almost_regular G mn (show twice G C = C.card*3+1 by omega)
  let R := C.erase t
  have rc : R.card = 4 := by rw [show R = C.erase t from rfl,card_erase_of_mem tc,size]
  have all : ∀ x ∈ C, inside G C x = 3 → x ∈ R := by
    intro x xc d
    exact mem_erase.mpr ⟨by rintro rfl;omega,xc⟩
  have two : ∀ x ∈ R, inside G R x = 2 := by
    intro x hx
    have d := inside_erase G tc t
    rw [if_neg (show ¬G.Adj t t from fun h => h.ne rfl),zero_add] at d
    have a := all_links G (show inside G R t = R.card from d.symm.trans (dt.trans rc.symm)) x hx
    have b := inside_erase G tc x
    rw [if_pos a,rim x hx] at b
    change inside G (C.erase t) x = 2
    omega
  refine Rims.impossible (R:=R) ⟨m,ch,lo,erase_subset _ _,rim,all,mn,?_,two,s⟩
    (card_pos.mp (by omega))
  intro x xr y yr xy z zr xz yz
  let T : Finset V := {x,y,z}
  have sub : T ⊆ R := insert_subset xr (insert_subset yr (singleton_subset_iff.mpr zr))
  have c : T.card = 3 := by simp [T,xy.ne,xz.ne,yz.ne]
  have k : twice G T = 6 := by
    simp [-sum_boole,twice,inside,T,xy.ne,xz.ne,yz.ne,xy,xz,yz,xy.symm,xz.symm,yz.symm]
  have := twice_diff G sub
  have : across G T R = T.card*2 := ten_uniform fun x h => two x (sub h)
  have : twice G R = R.card*2 := ten_uniform two
  have d := twice_cap G (R \ T)
  rw [card_sdiff_of_subset sub,rc,c] at d
  omega
end Board
end Orbit
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {i j : V}

structure Diamond (A H F D : Finset V) (a b i j : V) : Prop extends Board G A H F where
  shape : D = {a,b,i,j}
  sub : D ⊆ H
  low : ∀ z ∈ D, inside G H z = 6
  diff : a ≠ b
  miss : ¬G.Adj a b
  ai : G.Adj a i
  aj : G.Adj a j
  bi : G.Adj b i
  bj : G.Adj b j
  ij : G.Adj i j
namespace Diamond
variable {G}

lemma swap (d : Diamond G A H F D a b i j) : Diamond G A H F D b a i j := by
  refine ⟨d.toBoard,?_,d.sub,d.low,d.diff.symm,mt SimpleGraph.Adj.symm d.miss,d.bi,d.bj,d.ai,d.aj,d.ij⟩
  rw [d.shape,insert_comm a b]

lemma turn (d : Diamond G A H F D a b i j) : Diamond G A H F D a b j i := by
  refine ⟨d.toBoard,?_,d.sub,d.low,d.diff,d.miss,d.aj,d.ai,d.bj,d.bi,d.ij.symm⟩
  rw [d.shape,pair_comm i j]

lemma ad (d : Diamond G A H F D a b i j) : a ∈ D := by simp [d.shape]
lemma id (d : Diamond G A H F D a b i j) : i ∈ D := by simp [d.shape]
lemma bd (d : Diamond G A H F D a b i j) : b ∈ D := d.swap.ad
lemma jd (d : Diamond G A H F D a b i j) : j ∈ D := d.turn.id
lemma dc (d : Diamond G A H F D a b i j) : D.card = 4 := by
  simp [d.shape,d.diff,d.ai.ne,d.aj.ne,d.bi.ne,d.bj.ne,d.ij.ne]
lemma da (d : Diamond G A H F D a b i j) : inside G D a = 2 := by
  simp [-sum_boole,inside,d.shape,d.diff,d.ai.ne,d.aj.ne,d.bi.ne,d.bj.ne,d.ij.ne,d.miss,d.ai,d.aj]
lemma di (d : Diamond G A H F D a b i j) : inside G D i = 3 := by
  simp [-sum_boole,inside,d.shape,d.diff,d.ai.ne,d.aj.ne,d.bi.ne,d.bj.ne,d.ij.ne,
    d.ai.symm,d.bi.symm,d.ij]
lemma mass (d : Diamond G A H F D a b i j) : twice G D = 10 := by
  unfold twice
  conv => lhs;arg 1;rw [d.shape]
  simp [d.diff,d.ai.ne,d.aj.ne,d.bi.ne,d.bj.ne,d.ij.ne,d.da,d.swap.da,d.di,d.turn.di]

lemma df (d : Diamond G A H F D a b i j) : Disjoint D F := d.toBoard.ds d.sub
lemma contacts (d : Diamond G A H F D a b i j) : across G D F = 8 := by
  have : across G D F = D.card*2 := ten_uniform fun z zd => d.toBoard.other (d.low z zd)
  rw [this,d.dc]

lemma expose (d : Diamond G A H F D a b i j) : ∃ x ∈ H \ D, inside G (H \ D) x ≤ 3 := by
  have := d.p.ac
  have := d.p.ae
  have := d.s.size
  have := d.s.edges
  have := d.dc
  have := d.mass
  have := twice_diff G d.sub
  have : across G D H = D.card*6 := ten_uniform d.low
  have := card_sdiff_of_subset d.sub
  have weak : Weak G (H \ D) := fun co => by
    have := Ring.Side.headBound G d.p (by omega) co
    omega
  obtain ⟨x,hx,dx⟩ := weak_point G weak (card_pos.mp (by omega))
  exact ⟨x,hx,by omega⟩

lemma add (d : Diamond G A H F D a b i j) (xo : x ∈ H \ D) (term : inside G (H \ D) x ≤ 3) :
    Level G A (insert x (D ∪ F)) 1 ∧ inside G (D ∪ F) x = 5 := by
  obtain ⟨xh,xd⟩ := mem_sdiff.mp xo
  have xf : x ∉ F := by rw [d.out];exact fun h => mem_compl.mp h xh
  have n : x ∉ D ∪ F := fun h => (mem_union.mp h).elim xd xf
  have sz := d.toBoard.size
  have dc := d.dc
  have s : (insert x (D ∪ F)).card = A.card + 1 := by
    rw [card_insert_of_notMem n,card_union_of_disjoint d.df];omega
  have := d.p.b.top 1 (by decide) _ s
  have := twice_union G d.df
  have := twice_insert G n
  have := d.mass
  have := d.toBoard.fe
  have := d.p.ae
  have := d.contacts
  have := inside_split G d.sub x
  have e := inside_add G d.p.eight x H
  rw [← d.out] at e
  have := add30 G d.df x
  exact ⟨⟨s,by omega⟩,by omega⟩
lemma new (d : Diamond G A H F D a b i j) (xo : x ∈ H \ D) : x ∉ D ∪ F := by
  obtain ⟨xh,xd⟩ := mem_sdiff.mp xo
  rw [d.out]
  exact fun h => (mem_union.mp h).elim xd (fun k => mem_compl.mp k xh)

lemma tip (d : Diamond G A H F D a b i j) (xo : x ∈ H \ D) (s : Level G A (insert x (D ∪ F)) 1) :
    G.Adj x a ∧ inside G (insert x (D ∪ F)) a = 5 := by
  have eq : inside G (insert x (D ∪ F)) a = (if G.Adj x a then 1 else 0) + (2 + 2) := by
    rw [insert30 G (d.new xo),add30 G d.df,d.da,d.toBoard.other (d.low _ d.ad)]
  have := Level.strong_deg G d.p.b s (by decide) a
    (mem_insert_of_mem (mem_union_left _ d.ad))
  split at eq <;> simp_all only [true_and]
  omega

lemma high (d : Diamond G A H F D a b i j) (xo : x ∈ H \ D) (xi : G.Adj x i) :
    inside G (insert x (D ∪ F)) i = 6 := by
  rw [insert30 G (d.new xo),add30 G d.df,d.di,d.toBoard.other (d.low _ d.id),if_pos xi]

lemma witness (d : Diamond G A H F D a b i j) (xo : x ∈ H \ D) (s : Level G A (insert x (D ∪ F)) 1)
    (dx : inside G (D ∪ F) x = 5) :
    ∃ u ∈ F, inside G F u = 3 ∧ G.Adj x u ∧ G.Adj a u ∧ inside G D u = 1 := by
  obtain ⟨xa,da⟩ := d.tip xo s
  have root : inside G (insert x (D ∪ F)) x = 5 := by
    rw [insert30 G (d.new xo),dx];simp
  obtain ⟨u,hu,du,xu,au⟩ := d.toBoard.stamp s (mem_insert_self _ _)
    (mem_insert_of_mem (mem_union_left _ d.ad)) root da xa
  have n := (mem_insert.mp hu).resolve_left xu.ne.symm
  rcases mem_union.mp n with ud|uf
  · simp only [d.shape,mem_insert,mem_singleton] at ud
    rcases ud with rfl|rfl|rfl|rfl
    · exact False.elim (au.ne rfl)
    · exact False.elim (d.miss au)
    · have := d.high xo xu;omega
    have := d.turn.high xo xu;omega
  rw [insert30 G (d.new xo),if_pos xu,add30 G d.df] at du
  have := d.toBoard.min uf
  have : 0 < inside G D u := (inside_pos G).mpr ⟨a,d.ad,au.symm⟩
  exact ⟨u,uf,by omega,xu,au,by omega⟩

lemma root (d : Diamond G A H F D a b i j) (xo : x ∈ H \ D) (s : Level G A (insert x (D ∪ F)) 1)
    (dx : inside G (D ∪ F) x = 5) :
    inside G H x = 5 ∧ inside G D x = 2 ∧ inside G F x = 3 := by
  obtain ⟨u,uf,_,xu,au,du⟩ := d.witness xo s dx
  obtain ⟨v,vf,_,xv,bv,_⟩ := d.swap.witness xo s dx
  have uv : u ≠ v := by
    rintro rfl
    exact d.diff (adjacent_unique G du.le d.ad d.bd au.symm bv.symm)
  have f : 2 ≤ inside G F x := by
    by_contra! h
    exact uv (adjacent_unique G (by omega : inside G F x ≤ 1) uf vf xu xv)
  have e := inside_add G d.p.eight x H
  rw [← d.out] at e
  rw [add30 G d.df] at dx
  have m := Level.strong_deg G d.p.b d.s (by decide) x (mem_sdiff.mp xo).1
  by_cases le : inside G H x = 5
  · exact ⟨le,by omega,by omega⟩
  have six : inside G H x = 6 := by omega
  obtain ⟨xh,xd⟩ := mem_sdiff.mp xo
  apply False.elim
  apply d.toBoard.no_wheel (insert_subset xh d.sub)
  · rw [card_insert_of_notMem xd,d.dc]
  · intro z hz
    exact (mem_insert.mp hz).elim (fun h => h.symm ▸ six) (d.low z)
  rw [twice_insert G xd,d.mass]
  omega
end Diamond
end Orbit
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {i j h f g k : V} {J : Finset V}

structure Frame (A H F D U : Finset V) (a b i j x u v : V) : Prop
    extends Diamond G A H F D a b i j where
  xo : x ∈ H \ D
  cover : U = insert x (D ∪ F)
  first : Level G A U 1
  dx : inside G (D ∪ F) x = 5
  uf : u ∈ F
  vf : v ∈ F
  du : inside G F u = 3
  dv : inside G F v = 3
  xu : G.Adj x u
  xv : G.Adj x v
  au : G.Adj a u
  bv : G.Adj b v
  un : inside G D u = 1
  vn : inside G D v = 1

lemma Diamond.frame {G : SimpleGraph V} [DecidableRel G.Adj] (d : Diamond G A H F D a b i j) :
    ∃ U x u v, Frame G A H F D U a b i j x u v := by
  obtain ⟨x,xo,dx⟩ := d.expose
  obtain ⟨s,h⟩ := d.add xo dx
  obtain ⟨u,uf,du,xu,au,un⟩ := d.witness xo s h
  obtain ⟨v,vf,dv,xv,bv,vn⟩ := d.swap.witness xo s h
  exact ⟨_,x,u,v,d,xo,rfl,s,h,uf,vf,du,dv,xu,xv,au,bv,un,vn⟩
namespace Frame
variable {G}

lemma flip (r : Frame G A H F D U a b i j x u v) : Frame G A H F D U b a i j x v u :=
  ⟨r.toDiamond.swap,r.xo,r.cover,r.first,r.dx,r.vf,r.uf,r.dv,r.du,r.xv,r.xu,r.bv,r.au,r.vn,r.un⟩
lemma rev (r : Frame G A H F D U a b i j x u v) : Frame G A H F D U a b j i x u v :=
  ⟨r.toDiamond.turn,r.xo,r.cover,r.first,r.dx,r.uf,r.vf,r.du,r.dv,r.xu,r.xv,r.au,r.bv,r.un,r.vn⟩

lemma fsub (r : Frame G A H F D U a b i j x u v) : F ⊆ U := by rw [r.cover];exact subset_union_right.trans (subset_insert _ _)
lemma dsub (r : Frame G A H F D U a b i j x u v) : D ⊆ U := by rw [r.cover];exact subset_union_left.trans (subset_insert _ _)
lemma xin (r : Frame G A H F D U a b i j x u v) : x ∈ U := by rw [r.cover];exact mem_insert_self _ _
lemma xa (r : Frame G A H F D U a b i j x u v) : G.Adj x a := (r.toDiamond.tip r.xo (r.cover ▸ r.first)).1
lemma xb (r : Frame G A H F D U a b i j x u v) : G.Adj x b := r.flip.xa
lemma xf (r : Frame G A H F D U a b i j x u v) : inside G F x = 3 := (r.toDiamond.root r.xo (r.cover ▸ r.first) r.dx).2.2
lemma xi (r : Frame G A H F D U a b i j x u v) : ¬G.Adj x i := by
  intro h
  have d := (r.toDiamond.root r.xo (r.cover ▸ r.first) r.dx).2.1
  exact r.bi.ne (card_two_unique (show (links G D x).card ≤ 2 by rw [link_card,d])
    (mem_filter.mpr ⟨r.toDiamond.ad,r.xa⟩) (mem_filter.mpr ⟨r.toDiamond.bd,r.xb⟩)
    r.diff.symm (mem_filter.mpr ⟨r.toDiamond.id,h⟩) r.ai.ne.symm)
lemma bu (r : Frame G A H F D U a b i j x u v) : ¬ G.Adj b u := fun h =>
  r.diff (adjacent_unique G r.un.le r.toDiamond.ad r.toDiamond.bd r.au.symm h.symm)
lemma iu (r : Frame G A H F D U a b i j x u v) : ¬ G.Adj i u := fun h =>
  r.ai.ne (adjacent_unique G r.un.le r.toDiamond.ad r.toDiamond.id r.au.symm h.symm)
lemma uv (r : Frame G A H F D U a b i j x u v) : u ≠ v := fun e => r.bu (e.symm ▸ r.bv)
lemma xl (r : Frame G A H F D U a b i j x u v) : x ∈ roots G U := by
  refine mem_filter.mpr ⟨r.xin,?_⟩
  rw [r.cover,insert30 G (r.toDiamond.new r.xo),r.dx]
  simp
lemma al (r : Frame G A H F D U a b i j x u v) : a ∈ roots G U := by
  refine mem_filter.mpr ⟨r.dsub r.toDiamond.ad,?_⟩
  rw [r.cover];exact (r.toDiamond.tip r.xo (r.cover ▸ r.first)).2
lemma il (r : Frame G A H F D U a b i j x u v) : i ∈ roots G U := by
  refine mem_filter.mpr ⟨r.dsub r.toDiamond.id,?_⟩
  rw [r.cover,insert30 G (r.toDiamond.new r.xo),if_neg r.xi,add30 G r.toDiamond.df,
    r.toDiamond.di,r.toBoard.other (r.low _ r.toDiamond.id)]
lemma ul (r : Frame G A H F D U a b i j x u v) : u ∈ roots G U := by
  refine mem_filter.mpr ⟨r.fsub r.uf,?_⟩
  rw [r.cover,insert30 G (r.toDiamond.new r.xo),if_pos r.xu,add30 G r.toDiamond.df,r.du,r.un]

lemma mark (r : Frame G A H F D U a b i j x u v) (wo : w ∈ Uᶜ) (dw : inside G Uᶜ w = 3) :
    G.Adj w x ∧ 2 ≤ inside G D w ∧ inside G D w + inside G F w = 4 ∧
      w ∈ H \ D ∧ inside G U w = 5 := by
  have h : w ∈ H \ D := by
    have n : w ∉ F := fun t => mem_compl.mp wo (r.fsub t)
    rw [r.out] at n
    exact mem_sdiff.mpr ⟨by simpa using n,fun t => mem_compl.mp wo (r.dsub t)⟩
  have d := inside_add G r.p.eight w U
  have wu : inside G U w = 5 := by omega
  have cover := level_cover G r.p.eight r.p.b r.first wo dw.le
  have q := cover _ r.il _ r.rev.il r.ij
  have a1 := cover _ r.al _ r.il r.ai
  have a2 := cover _ r.al _ r.rev.il r.aj
  have b1 := cover _ r.flip.al _ r.il r.bi
  have b2 := cover _ r.flip.al _ r.rev.il r.bj
  have wx := cover _ r.xl _ r.al r.xa
  have wy := cover _ r.xl _ r.flip.al r.xb
  have z : inside G D w = sees G w a + (sees G w b + (sees G w i + sees G w j)) := by
    simp [-sum_boole,inside,sees,r.shape,r.diff,r.ai.ne,r.aj.ne,r.bi.ne,r.bj.ne,r.ij.ne]
  have t := wu
  rw [r.cover,insert30 G (r.toDiamond.new r.xo),add30 G r.toDiamond.df] at t
  have ax := cover _ r.xl _ r.ul r.xu
  have bx := cover _ r.xl _ r.flip.ul r.xv
  have k : G.Adj w x := by
    by_contra bad
    have l : 2 ≤ inside G F w := by
      by_contra! l
      exact r.uv (adjacent_unique G (by omega : inside G F w ≤ 1) r.uf r.vf
        (ax.resolve_left bad) (bx.resolve_left bad))
    rw [if_neg (mt SimpleGraph.Adj.symm bad)] at t
    have := inside_add G r.p.eight w H
    rw [← r.out] at this
    have d' : 3 ≤ inside G D w := by
      rw [z,(sees_one G).mpr (wx.resolve_left bad),(sees_one G).mpr (wy.resolve_left bad)]
      rcases q with h|h <;> rw [(sees_one G).mpr h] <;> omega
    apply r.toBoard.no_wheel (insert_subset (mem_sdiff.mp h).1 r.sub)
    · rw [card_insert_of_notMem (mem_sdiff.mp h).2,r.toDiamond.dc]
    · intro z hz
      exact (mem_insert.mp hz).elim (fun e => e.symm ▸ (show inside G H w = 6 by omega)) (r.low z)
    rw [twice_insert G (mem_sdiff.mp h).2,r.toDiamond.mass];omega
  rw [if_pos k.symm] at t
  refine ⟨k,?_,by omega,h,wu⟩
  simp only [← sees_one G] at q a1 a2 b1 b2
  omega
end Frame
end Orbit
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {i j h f g k : V} {J : Finset V}
namespace Frame
variable {G}

lemma witness_mate (r : Frame G A H F D U a b i j x u v) (ff : f ∈ F) (fx : G.Adj f x) (fa : G.Adj f a)
    (fb : G.Adj f b) : G.Adj u v ∨ G.Adj u f := by
  obtain ⟨t,ht,dt⟩ := r.toBoard.erase_triangle r.first r.xin (r.dsub r.toDiamond.ad)
    (r.fsub r.uf) (mem_filter.mp r.xl).2 (mem_filter.mp r.al).2 (mem_filter.mp r.ul).2
    r.xa r.xu r.au
  obtain ⟨tin,tout⟩ := mem_sdiff.mp ht
  simp only [mem_insert,mem_singleton,not_or] at tout
  have deg := inside_split G (show ({x,a,u} : Finset V) ⊆ U from
    insert_subset r.xin (insert_subset (r.dsub r.toDiamond.ad) (singleton_subset_iff.mpr (r.fsub r.uf)))) t
  have lo := Level.strong_deg G r.p.b r.first (by decide) t tin
  have tri : inside G {x,a,u} t = sees G x t + (sees G a t + sees G u t) := by
    simp [-sum_boole,inside,sees,r.xa.ne,r.xu.ne,r.au.ne,
      G.adj_comm t x,G.adj_comm t a,G.adj_comm t u]
  have xv := sees_le G x t
  have av := sees_le G a t
  have uv := sees_le G u t
  have tf : t ∈ F := by
    rw [r.cover] at tin
    rcases mem_union.mp ((mem_insert.mp tin).resolve_left tout.1) with td|tf
    · simp only [r.shape,mem_insert,mem_singleton] at td
      rcases td with rfl|rfl|rfl|rfl
      · exact False.elim (tout.2.1 rfl)
      · have := (sees_zero G).mpr r.miss
        have := (sees_zero G).mpr (mt SimpleGraph.Adj.symm r.bu)
        omega
      · have := (sees_zero G).mpr r.xi
        have := (sees_zero G).mpr (mt SimpleGraph.Adj.symm r.iu)
        omega
      have := (sees_zero G).mpr r.rev.xi
      have := (sees_zero G).mpr (mt SimpleGraph.Adj.symm r.rev.iu)
      omega
    exact tf
  have fu : f ≠ u := by rintro rfl;exact r.bu fb.symm
  have fv : f ≠ v := by rintro rfl;exact r.flip.bu fa.symm
  have af := r.toBoard.other (r.low _ r.toDiamond.ad)
  have tf' : G.Adj a t → t = f := fun at' =>
    card_two_unique (show (links G F a).card ≤ 2 by rw [link_card,af])
      (mem_filter.mpr ⟨r.uf,r.au⟩) (mem_filter.mpr ⟨tf,at'⟩) tout.2.2
      (mem_filter.mpr ⟨ff,fa.symm⟩) fu
  have ut : G.Adj u t := by
    by_contra bad
    have := (sees_zero G).mpr bad
    have eq := tf' ((sees_one G).mp (by omega))
    subst t
    have l : insert b (F.erase u) ⊆ U \ {x,a,u} := by
      apply insert_subset
      · exact mem_sdiff.mpr ⟨r.dsub r.toDiamond.bd,
          by simp [r.xb.ne.symm,r.diff.symm,show b ≠ u from
            fun h => disjoint_left.mp r.toDiamond.df r.toDiamond.bd (h.symm ▸ r.uf)]⟩
      intro z hz
      obtain ⟨zu,zf⟩ := mem_erase.mp hz
      have zx : z ≠ x := fun h => r.toDiamond.new r.xo (mem_union_right _ (h ▸ zf))
      have za : z ≠ a := fun h => disjoint_left.mp r.toDiamond.df r.toDiamond.ad (h ▸ zf)
      exact mem_sdiff.mpr ⟨r.fsub zf,by simp [zx,za,zu]⟩
    have lim := (inside_mono G l f).trans dt
    have bno : b ∉ F.erase u := fun h => disjoint_left.mp r.toDiamond.df r.toDiamond.bd (mem_erase.mp h).2
    rw [insert30 G bno,if_pos fb.symm] at lim
    have j := inside_erase G r.uf f
    rw [if_neg bad] at j
    have := r.toBoard.min ff
    omega
  by_cases at' : G.Adj a t
  · exact Or.inr (tf' at' ▸ ut)
  have := (sees_zero G).mpr at'
  have xt := (sees_one G).mp (show sees G x t = 1 by omega)
  have l : links G F x = {u,v,f} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_filter.mpr ⟨r.uf,r.xu⟩)
        (insert_subset (mem_filter.mpr ⟨r.vf,r.xv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ff,fx.symm⟩)))
    rw [link_card,r.xf];simp [r.uv,fu.symm,fv.symm]
  have tt : t ∈ links G F x := mem_filter.mpr ⟨tf,xt⟩
  simp only [l,mem_insert,mem_singleton] at tt
  rcases tt.resolve_left tout.2.2 with e|e
  · exact .inl (e ▸ ut)
  exact .inr (e ▸ ut)
end Frame
end Orbit
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {i j h f g k : V} {J : Finset V}
namespace Frame
variable {G}

lemma shift (r : Frame G A H F D U a b i j x u v) (wh : w ∈ H \ D) (dw : inside G H w = 6)
    (wx : G.Adj w x) (wa : ¬G.Adj w a) (wi : G.Adj w i) (wj : G.Adj w j)
    (wu : G.Adj w u) (wv : G.Adj w v) :
    ∃ W T f, Frame G A H F T W a w i j x f v ∧ f ≠ u := by
  obtain ⟨inH,out⟩ := mem_sdiff.mp wh
  have e : w ≠ a := by rintro rfl;exact out r.toDiamond.ad
  let T : Finset V := {a,w,i,j}
  have d : Diamond G A H F T a w i j := by
    refine ⟨r.toBoard,rfl,insert_subset (r.sub r.toDiamond.ad) (insert_subset inH
      (insert_subset (r.sub r.toDiamond.id) (singleton_subset_iff.mpr (r.sub r.toDiamond.jd)))),
      ?_,e.symm,mt SimpleGraph.Adj.symm wa,r.ai,r.aj,wi,wj,r.ij⟩
    intro z hz
    simp only [T,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact r.low _ r.toDiamond.ad
    · exact dw
    · exact r.low _ r.toDiamond.id
    exact r.low _ r.toDiamond.jd
  have xt : x ∈ H \ T := by
    obtain ⟨xh,xd⟩ := mem_sdiff.mp r.xo
    simp only [r.shape,mem_insert,mem_singleton,not_or] at xd
    exact mem_sdiff.mpr ⟨xh,by simp [T,xd.1,wx.ne.symm,xd.2.2.1,xd.2.2.2]⟩
  have term : inside G (H \ T) x ≤ 3 := by
    have := (r.toDiamond.root r.xo (r.cover ▸ r.first) r.dx).1
    have : inside G T x = 2 := by
      simp [-sum_boole,inside,T,e.symm,r.ai.ne,r.aj.ne,wi.ne,wj.ne,r.ij.ne,r.xa,
        wx.symm,r.xi,r.rev.xi]
    have := inside_split G d.sub x
    omega
  obtain ⟨s,dx⟩ := d.add xt term
  obtain ⟨f,ff,df,xf,af,un⟩ := d.witness xt s dx
  have vn : inside G T v = 1 := by
    simp [-sum_boole,inside,T,e.symm,r.ai.ne,r.aj.ne,wi.ne,wj.ne,r.ij.ne,wv.symm,
      mt SimpleGraph.Adj.symm r.flip.bu,mt SimpleGraph.Adj.symm r.flip.iu,
      mt SimpleGraph.Adj.symm r.flip.rev.iu]
  refine ⟨_,T,f,⟨d,xt,rfl,s,dx,ff,r.vf,df,r.dv,xf,r.xv,af,wv,un,vn⟩,?_⟩
  rintro rfl
  exact e (adjacent_unique G un.le d.bd d.ad wu.symm af.symm)

lemma mate_fix (r : Frame G A H F D U a b i j x u v) (ff : f ∈ F) (fx : G.Adj f x) (fu : f ≠ u) (fv : f ≠ v)
    (gf : g ∈ F) (gx : G.Adj g x) (gu : g ≠ u) (gv : g ≠ v) : f = g := by
  have l : links G F x = {u,v,f} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_filter.mpr ⟨r.uf,r.xu⟩)
        (insert_subset (mem_filter.mpr ⟨r.vf,r.xv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ff,fx.symm⟩)))
    rw [link_card,r.xf];simp [r.uv,fu.symm,fv.symm]
  have gg : g ∈ links G F x := mem_filter.mpr ⟨gf,gx.symm⟩
  simpa [l,gu,gv,eq_comm] using gg
lemma siblings (r : Frame G A H F D U a b i j x u v) (wh : w ∈ H \ D) (dw : inside G H w = 6)
    (wx : G.Adj w x) (wa : ¬G.Adj w a) (wb : ¬G.Adj w b)
    (wi : G.Adj w i) (wj : G.Adj w j) (wu : G.Adj w u) (wv : G.Adj w v) : False := by
  obtain ⟨_,_,f,h,fu⟩ := r.shift wh dw wx wa wi wj wu wv
  obtain ⟨_,_,g,k,gv⟩ := r.flip.shift wh dw wx wb wi wj wv wu
  have fv := h.uv
  have eq := r.mate_fix h.uf h.xu.symm fu fv k.uf k.xu.symm k.uv gv
  subst g
  have le := r.witness_mate h.uf h.xu.symm h.au.symm k.au.symm
  have ri := r.flip.witness_mate h.uf h.xu.symm k.au.symm h.au.symm
  have end' := h.witness_mate r.uf r.xu.symm r.au.symm wu.symm
  have no : ¬G.Adj u v := by
    intro uv
    exact end'.elim
      (fun e => (r.toBoard.terminal_unique r.uf r.vf h.uf r.vf r.du r.dv h.du r.dv uv e).elim fu fv)
      (fun e => (r.toBoard.terminal_unique r.uf r.vf h.uf r.uf r.du r.dv h.du r.du uv e).elim fu fv)
  exact (r.toBoard.terminal_unique r.uf h.uf r.vf h.uf r.du h.du r.dv h.du
    (le.resolve_left no) (ri.resolve_left (mt SimpleGraph.Adj.symm no))).elim r.uv.symm fv.symm
lemma mark3 (r : Frame G A H F D U a b i j x u v) (wo : w ∈ Uᶜ) (dw : inside G Uᶜ w = 3) : 3 ≤ inside G D w := by
  obtain ⟨wx,lo,tot,wh,_⟩ := r.mark wo dw
  by_contra! hi
  have q := level_cover G r.p.eight r.p.b r.first wo dw.le
  have a1 := q _ r.al _ r.il r.ai
  have a2 := q _ r.al _ r.rev.il r.aj
  have b1 := q _ r.flip.al _ r.il r.bi
  have b2 := q _ r.flip.al _ r.rev.il r.bj
  have au := q _ r.al _ r.ul r.au
  have bv := q _ r.flip.al _ r.flip.ul r.bv
  have ij := q _ r.il _ r.rev.il r.ij
  have z : inside G D w = sees G w a + (sees G w b + (sees G w i + sees G w j)) := by
    simp [-sum_boole,inside,sees,r.shape,r.diff,r.ai.ne,r.aj.ne,r.bi.ne,r.bj.ne,r.ij.ne]
  have e := inside_add G r.p.eight w H
  rw [← r.out] at e
  simp only [← sees_one G] at a1 a2 b1 b2 au bv ij
  apply r.siblings wh (by omega) wx
  all_goals first | exact (sees_zero G).mp (by omega) | exact (sees_one G).mp (by omega)
end Frame
end Orbit
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {i j h f g k : V} {J : Finset V}

structure Scene (A H F D U J : Finset V) (a b i j x u v w : V) : Prop
    extends Frame G A H F D U a b i j x u v where
  outW : w ∈ Uᶜ
  markW : inside G Uᶜ w = 3
  stage : J = insert w U
  lev : Level G A J 2
namespace Scene
variable {G}

lemma flip (q : Scene G A H F D U J a b i j x u v w) : Scene G A H F D U J b a i j x v u w :=
  ⟨q.toFrame.flip,q.outW,q.markW,q.stage,q.lev⟩
lemma rev (q : Scene G A H F D U J a b i j x u v w) : Scene G A H F D U J a b j i x u v w :=
  ⟨q.toFrame.rev,q.outW,q.markW,q.stage,q.lev⟩
lemma wo (q : Scene G A H F D U J a b i j x u v w) : w ∉ U := mem_compl.mp q.outW
lemma up (q : Scene G A H F D U J a b i j x u v w) : U ⊆ J := by rw [q.stage];exact subset_insert _ _
lemma wx (q : Scene G A H F D U J a b i j x u v w) : G.Adj w x := (q.toFrame.mark q.outW q.markW).1
lemma wn (q : Scene G A H F D U J a b i j x u v w) : w ∉ F := fun k => q.wo (q.toFrame.fsub k)
lemma wc (q : Scene G A H F D U J a b i j x u v w) : inside G F w ≤ 1 := by
  have := q.toFrame.mark q.outW q.markW
  have := q.toFrame.mark3 q.outW q.markW
  omega

lemma rise (q : Scene G A H F D U J a b i j x u v w) (zl : z ∈ roots G U) (wz : G.Adj w z) : inside G J z = 6 := by
  rw [q.stage,insert30 G q.wo,if_pos wz,(mem_filter.mp zl).2]
lemma stay (q : Scene G A H F D U J a b i j x u v w) (zl : z ∈ roots G U) (wz : ¬G.Adj w z) : z ∈ roots G J := by
  refine mem_filter.mpr ⟨q.up (mem_filter.mp zl).1,?_⟩
  rw [q.stage,insert30 G q.wo,if_neg wz,(mem_filter.mp zl).2]
lemma wr (q : Scene G A H F D U J a b i j x u v w) : w ∈ roots G J := by
  rw [q.stage]
  refine mem_filter.mpr ⟨mem_insert_self _ _,?_⟩
  rw [insert30 G q.wo,(q.toFrame.mark q.outW q.markW).2.2.2.2]
  simp
lemma twin (q : Scene G A H F D U J a b i j x u v w) (wu : ¬G.Adj w u) (yr : y ∈ roots G J) (uy : u ≠ y)
    (yx : G.Adj y x) (ya : ¬G.Adj y a) :
    ∃ f ∈ F, inside G J f = 6 ∧ G.Adj u f ∧ G.Adj y f ∧ G.Adj x f := by
  have := q.p.n
  have := q.p.ac
  obtain ⟨f,fj,df,uf,yf,xf⟩ := common_light G q.p.eight q.p.bad (by omega)
    q.p.b q.lev (q.stay q.toFrame.ul wu) yr uy (q.up q.toFrame.xin)
    (q.rise q.toFrame.xl q.wx) q.xu.symm yx
  refine ⟨f,?_,df,uf,yf,xf⟩
  rw [q.stage,q.cover] at fj
  rcases mem_insert.mp fj with eq|h
  · exact False.elim (wu (eq ▸ uf.symm))
  rcases mem_union.mp ((mem_insert.mp h).resolve_left xf.ne.symm) with fd|ff
  · have t := adjacent_unique G q.un.le fd q.toDiamond.ad uf q.au.symm
    exact False.elim (ya (t ▸ yf))
  exact ff

lemma outside (q : Scene G A H F D U J a b i j x u v w) (wf : ¬ G.Adj w f) (fr : f ∈ F) (lit : inside G J f = 6)
    (xf : G.Adj x f) (af : G.Adj a f) (bf : G.Adj b f) :
    inside G F f = 3 := by
  rw [q.stage,insert30 G q.wo,if_neg wf,q.cover,insert30 G (q.toDiamond.new q.xo),
    if_pos xf,add30 G q.toDiamond.df] at lit
  have : 2 ≤ inside G D f := by
    by_contra! lt
    exact q.diff (adjacent_unique G (show inside G D f ≤ 1 by omega) q.toDiamond.ad q.toDiamond.bd
      af.symm bf.symm)
  have := q.toBoard.min fr
  omega
lemma transfer (q : Scene G A H F D U J a b i j x u v w) (wu : ¬G.Adj w u) (wa : G.Adj w a) :
    ∃ t ∈ F, t ≠ u ∧ 2 ≤ sees G t x + sees G t a + sees G t w ∧
      inside G F t + inside G D t ≤ 3 + sees G u t + sees G a t := by
  have ur := q.stay q.toFrame.ul wu
  have s := down_level G q.lev ur
  obtain ⟨xu,dx⟩ := mem_filter.mp (light_root G (mem_filter.mp ur).1 (q.up q.toFrame.xin)
    (q.rise q.toFrame.xl q.wx) q.xu.symm)
  obtain ⟨au,da⟩ := mem_filter.mp (light_root G (mem_filter.mp ur).1 (q.up (q.toFrame.dsub q.toDiamond.ad))
    (q.rise q.toFrame.al wa) q.au.symm)
  have uw : u ≠ w := fun e => q.wn (e ▸ q.uf)
  obtain ⟨ww,dw⟩ := mem_filter.mp (still_root G q.p.b q.lev (by decide) ur q.wr uw)
  obtain ⟨t,ht,dt⟩ := q.toBoard.erase_triangle s xu au ww dx da dw q.toFrame.xa q.wx.symm wa.symm
  obtain ⟨tu,to'⟩ := mem_sdiff.mp ht
  obtain ⟨ne,tj⟩ := mem_erase.mp tu
  simp only [mem_insert,mem_singleton,not_or] at to'
  have tr := inside_split G (show ({x,a,w} : Finset V) ⊆ J.erase u from
    insert_subset xu (insert_subset au (singleton_subset_iff.mpr ww))) t
  have ts : inside G {x,a,w} t = sees G t x + sees G t a + sees G t w := by
    simp [-sum_boole,inside,sees,q.toFrame.xa.ne,q.wx.ne.symm,wa.ne.symm,Nat.add_assoc]
  have mn := Level.strong_deg G q.p.b s (by decide) _ tu
  have e := inside_erase G (mem_filter.mp ur).1 t
  conv at e => lhs;rw [q.stage,insert30 G q.wo,q.cover,insert30 G (q.toDiamond.new q.xo),add30 G q.toDiamond.df]
  have lim : inside G F t + inside G D t ≤ 3 + sees G u t + sees G a t := by
    simp only [sees,G.adj_comm t x,G.adj_comm t a,G.adj_comm t w] at ts
    unfold sees
    omega
  refine ⟨t,?_,ne,by omega,lim⟩
  rw [q.stage,q.cover] at tj
  have hd := (mem_insert.mp ((mem_insert.mp tj).resolve_left to'.2.2)).resolve_left to'.1
  rcases mem_union.mp hd with td|tf
  · have := q.toBoard.other (q.low t td)
    have no := (sees_zero G).mpr (show ¬G.Adj u t from
      fun ut => to'.2.1 (adjacent_unique G q.un.le td q.toDiamond.ad ut q.au.symm))
    simp only [q.shape,mem_insert,mem_singleton] at td
    rcases td with rfl|rfl|rfl|rfl
    · exact False.elim (to'.2.1 rfl)
    · have := (sees_zero G).mpr q.miss
      have := q.toDiamond.swap.da
      omega
    · have := q.toDiamond.di
      have := sees_le G a t
      omega
    have := q.toDiamond.turn.di
    have := sees_le G a t
    omega
  exact tf
lemma second (q : Scene G A H F D U J a b i j x u v w) (wu : ¬G.Adj w u) (wa : G.Adj w a)
    (cover : ∀ t ∈ F, G.Adj w t → t = v) (bad : G.Adj w v → ¬G.Adj u v)
    (ff : f ∈ F) (xf : G.Adj x f) (fu : f ≠ u) (fv : f ≠ v) : G.Adj a f := by
  obtain ⟨t,tf,tu,h,d⟩ := q.transfer wu wa
  have l := sees_le G t x
  have m := sees_le G t a
  have n := sees_le G t w
  have tw : ¬G.Adj t w := by
    intro tw
    have eq := cover t tf tw.symm
    subst t
    have := (sees_zero G).mpr (bad tw.symm)
    have := (sees_zero G).mpr q.toFrame.flip.bu
    have := q.vn
    have := q.dv
    omega
  have := (sees_zero G).mpr tw
  have tx := (sees_one G).mp (show sees G t x = 1 by omega)
  have ta := (sees_one G).mp (show sees G t a = 1 by omega)
  have tv : t ≠ v := by rintro rfl;exact q.toFrame.flip.bu ta.symm
  exact q.toFrame.mate_fix ff xf.symm fu fv tf tx tu tv ▸ ta.symm
lemma full (q : Scene G A H F D U J a b i j x u v w) (wa : G.Adj w a) (wb : G.Adj w b) (zero : inside G F w = 0) : False := by
  have no : ∀ t ∈ F, ¬G.Adj w t := fun t h e =>
    (Nat.ne_of_gt ((inside_pos G).mpr (show ∃ i ∈ F, G.Adj w i from ⟨t,h,e⟩))) zero
  have wu := no _ q.uf
  have wv := no _ q.vf
  obtain ⟨f,ff,l,uf,vf,xf⟩ := q.twin wu (q.stay q.toFrame.flip.ul wv)
    q.toFrame.uv q.xv.symm (mt SimpleGraph.Adj.symm q.toFrame.flip.bu)
  have af := q.second wu wa (fun _ h e => False.elim (no _ h e)) (fun e => False.elim (wv e))
    ff xf uf.ne.symm vf.ne.symm
  have bf := q.flip.second wv wb (fun _ h e => False.elim (no _ h e)) (fun e => False.elim (wu e))
    ff xf vf.ne.symm uf.ne.symm
  have d := q.outside (no _ ff) ff l xf af bf
  exact (q.toBoard.terminal_unique q.uf ff q.vf ff q.du d q.dv d uf vf).elim q.toFrame.uv.symm vf.ne

lemma missed (q : Scene G A H F D U J a b i j x u v w) (wb : ¬G.Adj w b) (wa : G.Adj w a) : G.Adj u v := by
  by_contra uv
  have wv := (level_cover G q.p.eight q.p.b q.first q.outW q.markW.le _ q.toFrame.flip.al
    _ q.toFrame.flip.ul q.bv).resolve_left wb
  have cover : ∀ t ∈ F, G.Adj w t → t = v :=
    fun _ h e => adjacent_unique G q.wc h q.vf e wv
  have wu : ¬G.Adj w u := fun h => q.toFrame.uv (cover _ q.uf h)
  have ub : u ≠ b := fun e => disjoint_left.mp q.toDiamond.df q.toDiamond.bd (e ▸ q.uf)
  obtain ⟨f,ff,l,uf,bf,xf⟩ := q.twin wu (q.stay q.toFrame.flip.al wb)
    ub q.toFrame.xb.symm (mt SimpleGraph.Adj.symm q.miss)
  have fv : f ≠ v := fun e => uv (e ▸ uf)
  have af := q.second wu wa cover (fun _ => uv) ff xf uf.ne.symm fv
  have d := q.outside (fun e => fv (cover _ ff e)) ff l xf af bf
  have vf := (q.toFrame.flip.witness_mate ff xf.symm bf.symm af.symm).resolve_left
    (mt SimpleGraph.Adj.symm uv)
  exact (q.toBoard.terminal_unique q.uf ff q.vf ff q.du d q.dv d uf vf).elim q.toFrame.uv.symm fv.symm
end Scene
end Orbit
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {i j h f g k : V} {J : Finset V}
namespace Scene
variable {G}

lemma extend (q : Scene G A H F D U J a b i j x u v w) :
    ∃ z ∈ Jᶜ, inside G J z = 5 ∧ Level G A (insert z J) 3 := by
  have := q.p.ac
  have := q.p.n
  obtain ⟨z,zo,d,s,_⟩ := level_grow G q.p.eight q.p.bad (by omega) q.p.b q.lev (by decide)
  have := inside_add G q.p.eight z J
  exact ⟨z,zo,by omega,s⟩

lemma hit (q : Scene G A H F D U J a b i j x u v w) (zo : z ∈ Jᶜ) (dz : inside G J z = 5)
    {r l m n : V} (rr : r ∈ roots G J)
    (ll : l ∈ roots G (J.erase r)) (ml : m ∈ roots G (J.erase r)) (nl : n ∈ roots G (J.erase r))
    (lm : G.Adj l m) (ln : G.Adj l n) (mn : G.Adj m n) :
    2 ≤ sees G z r + sees G z l + sees G z m + sees G z n := by
  have s := down_level G q.lev rr
  let T : Finset V := {l,m,n}
  obtain ⟨lu,dl⟩ := mem_filter.mp ll
  obtain ⟨mu,dm⟩ := mem_filter.mp ml
  obtain ⟨nu,dn⟩ := mem_filter.mp nl
  have sub : T ⊆ J.erase r := insert_subset lu (insert_subset mu (singleton_subset_iff.mpr nu))
  have c : T.card = 3 := by simp [T,lm.ne,ln.ne,mn.ne]
  have a : across G T (J.erase r) = 15 := by simp [across,T,lm.ne,ln.ne,mn.ne,dl,dm,dn]
  have b : twice G T = 6 := by
    simp [-sum_boole,twice,inside,T,lm.ne,ln.ne,mn.ne,lm,ln,mn,lm.symm,ln.symm,mn.symm]
  let S := J.erase r \ T
  have zno : z ∉ S := fun h => mem_compl.mp zo (mem_erase.mp (mem_sdiff.mp h).1).2
  have := s.size
  have := s.edges
  have := q.p.ae
  have := q.p.n
  have := q.p.ac
  have sc : S.card + T.card = (J.erase r).card := card_sdiff_add_card_eq_card sub
  have := card_insert_of_notMem zno
  have h := q.p.b.top 0 (by decide) ((insert z S)ᶜ) (by rw [card_compl];omega)
  have l1 := degree_count G q.p.eight (insert z S)
  have l2 := degree_count G q.p.eight (insert z S)ᶜ
  rw [cut_symm] at l2
  have := card_compl (insert z S)
  have e : twice G S + 2*across G T (J.erase r) = twice G (J.erase r) + twice G T := twice_diff G sub
  have := twice_insert G zno
  have k := inside_erase G (mem_filter.mp rr).1 z
  have j : inside G (J.erase r) z = inside G S z + inside G T z := inside_split G sub z
  have : inside G T z = sees G z l + (sees G z m + sees G z n) := by
    simp [-sum_boole,inside,T,lm.ne,ln.ne,mn.ne,sees]
  change inside G J z = sees G r z + _ at k
  have eq : sees G r z = sees G z r := by simp only [sees,G.adj_comm r z]
  omega
lemma hitW (q : Scene G A H F D U J a b i j x u v w) (zo : z ∈ Jᶜ) (dz : inside G J z = 5) {l m n : V}
    (ll : l ∈ roots G U) (ml : m ∈ roots G U) (nl : n ∈ roots G U)
    (lm : G.Adj l m) (ln : G.Adj l n) (mn : G.Adj m n) :
    2 ≤ sees G z w + sees G z l + sees G z m + sees G z n := by
  have e : J.erase w = U := by rw [q.stage,erase_insert q.wo]
  exact q.hit zo dz q.wr (e.symm ▸ ll) (e.symm ▸ ml) (e.symm ▸ nl) lm ln mn

lemma twoStars (q : Scene G A H F D U J a b i j x u v w) (wb : ¬G.Adj w b) (wa : G.Adj w a)
    (zo : z ∈ Jᶜ) (dz : inside G J z = 5) :
    2 ≤ sees G z w + sees G z a + sees G z i + sees G z j ∧
    2 ≤ sees G z b + sees G z u + sees G z x + sees G z v := by
  have wv := (level_cover G q.p.eight q.p.b q.first q.outW q.markW.le _ q.toFrame.flip.al
    _ q.toFrame.flip.ul q.bv).resolve_left wb
  have wu : ¬G.Adj w u := fun t => q.toFrame.uv (adjacent_unique G q.wc q.uf q.vf t wv)
  have br := q.stay q.toFrame.flip.al wb
  have ur := q.stay q.toFrame.ul wu
  have ub : b ≠ u := fun e => disjoint_left.mp q.toDiamond.df q.toDiamond.bd (e.symm ▸ q.uf)
  have bj := (mem_filter.mp br).1
  exact ⟨q.hitW zo dz q.toFrame.al q.toFrame.il q.toFrame.rev.il q.ai q.aj q.ij,
    q.hit zo dz br (still_root G q.p.b q.lev (by decide) br ur ub)
      (light_root G bj (q.up q.toFrame.xin) (q.rise q.toFrame.xl q.wx) q.toFrame.xb.symm)
      (light_root G bj (q.up (q.toFrame.fsub q.vf)) (q.rise q.toFrame.flip.ul wv) q.bv)
      q.xu.symm (q.missed wb wa) q.xv⟩
end Scene
end Orbit
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {i j h f g k : V} {J : Finset V}

lemma core4 (p : Ring.Side G A) (T : Finset V) (z : V) (zo : z ∉ T)
    (lim : T.card ≤ 11) (sz : 10*(T.card+1) < twice G T + 8 + 56) (b : 4 ≤ inside G T z)
    (d : ∀ t ∈ T, 4 ≤ inside G T t + sees G z t) : False := by
  have c : Core G (insert z T) := by
    refine ⟨⟨z,mem_insert_self _ _⟩,?_⟩
    intro t ht
    rw [insert30 G zo]
    rcases mem_insert.mp ht with rfl|h
    · omega
    rw [Nat.add_comm]
    exact d t h
  have := p.ac
  have := card_insert_of_notMem zo
  have := Ring.Side.headBound G p (S:=insert z T) (by omega) ⟨_,Subset.rfl,c⟩
  have := twice_insert G zo
  omega
end Orbit
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {i j h f g k : V} {J : Finset V}
set_option maxHeartbeats 3000000 in

lemma certTip0 (p : Ring.Side G A)
    (nxa : x ≠ a) (nxb : x ≠ b) (nxi : x ≠ i) (nxj : x ≠ j) (nxu : x ≠ u) (nxv : x ≠ v) (nxw : x ≠ w) (nab : a ≠ b) (nai : a ≠ i) (naj : a ≠ j) (nau : a ≠ u) (nav : a ≠ v) (naw : a ≠ w) (nbi : b ≠ i) (nbj : b ≠ j) (nbu : b ≠ u) (nbv : b ≠ v) (nbw : b ≠ w) (nij : i ≠ j) (niu : i ≠ u) (niv : i ≠ v) (niw : i ≠ w) (nju : j ≠ u) (njv : j ≠ v) (njw : j ≠ w) (nuv : u ≠ v) (nuw : u ≠ w) (nvw : v ≠ w)
    (exa : G.Adj x a) (exb : G.Adj x b) (exu : G.Adj x u) (exv : G.Adj x v) (ewx : G.Adj w x) (eai : G.Adj a i) (eaj : G.Adj a j) (eau : G.Adj a u) (ewa : G.Adj w a) (ebi : G.Adj b i) (ebj : G.Adj b j) (ebv : G.Adj b v) (eij : G.Adj i j) (ewi : G.Adj w i) (ewj : G.Adj w j) (euv : G.Adj u v) (ewv : G.Adj w v)
    (nx : z ≠ x) (na : z ≠ a) (nb : z ≠ b) (ni : z ≠ i) (nj : z ≠ j) (nu : z ≠ u) (nv : z ≠ v) (nw : z ≠ w)
    (mu : sees G z u = 1)
    (bnd : 4 ≤ sees G z x + sees G z a + sees G z b + sees G z i + sees G z j + sees G z u + sees G z v + sees G z w) : False := by
  let T : Finset V := {x,a,b,i,j,u,v,w}
  have c : T.card = 8 := by simp [T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw]
  have dx : 5 ≤ inside G T x := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw,exa,exb,exu,exv,ewx.symm];omega
  have da : 5 ≤ inside G T a := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw,exa.symm,eai,eaj,eau,ewa.symm];omega
  have db : 4 ≤ inside G T b := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw,exb.symm,ebi,ebj,ebv];omega
  have di : 4 ≤ inside G T i := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw,eai.symm,ebi.symm,eij,ewi.symm];omega
  have dj : 4 ≤ inside G T j := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw,eaj.symm,ebj.symm,eij.symm,ewj.symm];omega
  have du : 3 ≤ inside G T u := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw,exu.symm,eau.symm,euv];omega
  have dv : 4 ≤ inside G T v := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw,exv.symm,ebv.symm,euv.symm,ewv.symm];omega
  have dw : 5 ≤ inside G T w := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw,ewx,ewa,ewi,ewj,ewv];omega
  apply core4 G p T z (by simp [T,nx,na,nb,ni,nj,nu,nv,nw]) (by omega)
  · simp [twice,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw] at *
    omega
  · simpa [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw,sees,Nat.add_assoc] using bnd
  intro t ht
  simp only [T,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
set_option maxHeartbeats 3000000 in

lemma certTip1 (p : Ring.Side G A)
    (nxa : x ≠ a) (nxb : x ≠ b) (nxi : x ≠ i) (nxj : x ≠ j) (nxv : x ≠ v) (nxw : x ≠ w) (nab : a ≠ b) (nai : a ≠ i) (naj : a ≠ j) (nav : a ≠ v) (naw : a ≠ w) (nbi : b ≠ i) (nbj : b ≠ j) (nbv : b ≠ v) (nbw : b ≠ w) (nij : i ≠ j) (niv : i ≠ v) (niw : i ≠ w) (njv : j ≠ v) (njw : j ≠ w) (nvw : v ≠ w)
    (exa : G.Adj x a) (exb : G.Adj x b) (exv : G.Adj x v) (ewx : G.Adj w x) (eai : G.Adj a i) (eaj : G.Adj a j) (ewa : G.Adj w a) (ebi : G.Adj b i) (ebj : G.Adj b j) (ebv : G.Adj b v) (eij : G.Adj i j) (ewi : G.Adj w i) (ewj : G.Adj w j) (ewv : G.Adj w v)
    (nx : z ≠ x) (na : z ≠ a) (nb : z ≠ b) (ni : z ≠ i) (nj : z ≠ j) (nv : z ≠ v) (nw : z ≠ w)
    (mv : sees G z v = 1)
    (bnd : 4 ≤ sees G z x + sees G z a + sees G z b + sees G z i + sees G z j + sees G z v + sees G z w) : False := by
  let T : Finset V := {x,a,b,i,j,v,w}
  have c : T.card = 7 := by simp [T,nxa,nxb,nxi,nxj,nxv,nxw,nab,nai,naj,nav,naw,nbi,nbj,nbv,nbw,nij,niv,niw,njv,njw,nvw]
  have dx : 4 ≤ inside G T x := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nab,nai,naj,nav,naw,nbi,nbj,nbv,nbw,nij,niv,niw,njv,njw,nvw,exa,exb,exv,ewx.symm];omega
  have da : 4 ≤ inside G T a := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nab,nai,naj,nav,naw,nbi,nbj,nbv,nbw,nij,niv,niw,njv,njw,nvw,exa.symm,eai,eaj,ewa.symm];omega
  have db : 4 ≤ inside G T b := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nab,nai,naj,nav,naw,nbi,nbj,nbv,nbw,nij,niv,niw,njv,njw,nvw,exb.symm,ebi,ebj,ebv];omega
  have di : 4 ≤ inside G T i := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nab,nai,naj,nav,naw,nbi,nbj,nbv,nbw,nij,niv,niw,njv,njw,nvw,eai.symm,ebi.symm,eij,ewi.symm];omega
  have dj : 4 ≤ inside G T j := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nab,nai,naj,nav,naw,nbi,nbj,nbv,nbw,nij,niv,niw,njv,njw,nvw,eaj.symm,ebj.symm,eij.symm,ewj.symm];omega
  have dv : 3 ≤ inside G T v := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nab,nai,naj,nav,naw,nbi,nbj,nbv,nbw,nij,niv,niw,njv,njw,nvw,exv.symm,ebv.symm,ewv.symm];omega
  have dw : 5 ≤ inside G T w := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nab,nai,naj,nav,naw,nbi,nbj,nbv,nbw,nij,niv,niw,njv,njw,nvw,ewx,ewa,ewi,ewj,ewv];omega
  apply core4 G p T z (by simp [T,nx,na,nb,ni,nj,nv,nw]) (by omega)
  · simp [twice,T,nxa,nxb,nxi,nxj,nxv,nxw,nab,nai,naj,nav,naw,nbi,nbj,nbv,nbw,nij,niv,niw,njv,njw,nvw] at *
    omega
  · simpa [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nab,nai,naj,nav,naw,nbi,nbj,nbv,nbw,nij,niv,niw,njv,njw,nvw,sees,Nat.add_assoc] using bnd
  intro t ht
  simp only [T,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
set_option maxHeartbeats 3000000 in

lemma certTip2 (p : Ring.Side G A)
    (nxa : x ≠ a) (nxb : x ≠ b) (nxi : x ≠ i) (nxj : x ≠ j) (nxw : x ≠ w) (nab : a ≠ b) (nai : a ≠ i) (naj : a ≠ j) (naw : a ≠ w) (nbi : b ≠ i) (nbj : b ≠ j) (nbw : b ≠ w) (nij : i ≠ j) (niw : i ≠ w) (njw : j ≠ w)
    (exa : G.Adj x a) (exb : G.Adj x b) (ewx : G.Adj w x) (eai : G.Adj a i) (eaj : G.Adj a j) (ewa : G.Adj w a) (ebi : G.Adj b i) (ebj : G.Adj b j) (eij : G.Adj i j) (ewi : G.Adj w i) (ewj : G.Adj w j)
    (nx : z ≠ x) (na : z ≠ a) (nb : z ≠ b) (ni : z ≠ i) (nj : z ≠ j) (nw : z ≠ w)
    (mx : sees G z x = 1) (mb : sees G z b = 1)
    (bnd : 4 ≤ sees G z x + sees G z a + sees G z b + sees G z i + sees G z j + sees G z w) : False := by
  let T : Finset V := {x,a,b,i,j,w}
  have c : T.card = 6 := by simp [T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw]
  have dx : 3 ≤ inside G T x := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,exa,exb,ewx.symm];omega
  have da : 4 ≤ inside G T a := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,exa.symm,eai,eaj,ewa.symm];omega
  have db : 3 ≤ inside G T b := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,exb.symm,ebi,ebj];omega
  have di : 4 ≤ inside G T i := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,eai.symm,ebi.symm,eij,ewi.symm]
  have dj : 4 ≤ inside G T j := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,eaj.symm,ebj.symm,eij.symm,ewj.symm]
  have dw : 4 ≤ inside G T w := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,ewx,ewa,ewi,ewj];omega
  apply core4 G p T z (by simp [T,nx,na,nb,ni,nj,nw]) (by omega)
  · simp [twice,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw] at *
    omega
  · simpa [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,sees,Nat.add_assoc] using bnd
  intro t ht
  simp only [T,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
set_option maxHeartbeats 3000000 in

lemma certFull0 (p : Ring.Side G A)
    (nxa : x ≠ a) (nxb : x ≠ b) (nxi : x ≠ i) (nxj : x ≠ j) (nxu : x ≠ u) (nxv : x ≠ v) (nxw : x ≠ w) (nxf : x ≠ f) (nab : a ≠ b) (nai : a ≠ i) (naj : a ≠ j) (nau : a ≠ u) (nav : a ≠ v) (naw : a ≠ w) (naf : a ≠ f) (nbi : b ≠ i) (nbj : b ≠ j) (nbu : b ≠ u) (nbv : b ≠ v) (nbw : b ≠ w) (nbf : b ≠ f) (nij : i ≠ j) (niu : i ≠ u) (niv : i ≠ v) (niw : i ≠ w) (nif : i ≠ f) (nju : j ≠ u) (njv : j ≠ v) (njw : j ≠ w) (njf : j ≠ f) (nuv : u ≠ v) (nuw : u ≠ w) (nuf : u ≠ f) (nvw : v ≠ w) (nvf : v ≠ f) (nwf : w ≠ f)
    (exa : G.Adj x a) (exb : G.Adj x b) (exu : G.Adj x u) (exv : G.Adj x v) (ewx : G.Adj w x) (efx : G.Adj f x) (eai : G.Adj a i) (eaj : G.Adj a j) (eau : G.Adj a u) (ewa : G.Adj w a) (ebi : G.Adj b i) (ebj : G.Adj b j) (ebv : G.Adj b v) (ewb : G.Adj w b) (eij : G.Adj i j) (ewi : G.Adj w i) (efu : G.Adj f u) (efv : G.Adj f v) (ewf : G.Adj w f)
    (nx : z ≠ x) (na : z ≠ a) (nb : z ≠ b) (ni : z ≠ i) (nj : z ≠ j) (nu : z ≠ u) (nv : z ≠ v) (nw : z ≠ w) (nf : z ≠ f)
    (mj : sees G z j = 1) (mu : sees G z u = 1) (mv : sees G z v = 1)
    (bnd : 4 ≤ sees G z x + sees G z a + sees G z b + sees G z i + sees G z j + sees G z u + sees G z v + sees G z w + sees G z f) : False := by
  let T : Finset V := {x,a,b,i,j,u,v,w,f}
  have c : T.card = 9 := by simp [T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxf,nab,nai,naj,nau,nav,naw,naf,nbi,nbj,nbu,nbv,nbw,nbf,nij,niu,niv,niw,nif,nju,njv,njw,njf,nuv,nuw,nuf,nvw,nvf,nwf]
  have dx : 6 ≤ inside G T x := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxf,nab,nai,naj,nau,nav,naw,naf,nbi,nbj,nbu,nbv,nbw,nbf,nij,niu,niv,niw,nif,nju,njv,njw,njf,nuv,nuw,nuf,nvw,nvf,nwf,exa,exb,exu,exv,ewx.symm,efx.symm];omega
  have da : 5 ≤ inside G T a := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxf,nab,nai,naj,nau,nav,naw,naf,nbi,nbj,nbu,nbv,nbw,nbf,nij,niu,niv,niw,nif,nju,njv,njw,njf,nuv,nuw,nuf,nvw,nvf,nwf,exa.symm,eai,eaj,eau,ewa.symm];omega
  have db : 5 ≤ inside G T b := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxf,nab,nai,naj,nau,nav,naw,naf,nbi,nbj,nbu,nbv,nbw,nbf,nij,niu,niv,niw,nif,nju,njv,njw,njf,nuv,nuw,nuf,nvw,nvf,nwf,exb.symm,ebi,ebj,ebv,ewb.symm];omega
  have di : 4 ≤ inside G T i := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxf,nab,nai,naj,nau,nav,naw,naf,nbi,nbj,nbu,nbv,nbw,nbf,nij,niu,niv,niw,nif,nju,njv,njw,njf,nuv,nuw,nuf,nvw,nvf,nwf,eai.symm,ebi.symm,eij,ewi.symm];omega
  have dj : 3 ≤ inside G T j := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxf,nab,nai,naj,nau,nav,naw,naf,nbi,nbj,nbu,nbv,nbw,nbf,nij,niu,niv,niw,nif,nju,njv,njw,njf,nuv,nuw,nuf,nvw,nvf,nwf,eaj.symm,ebj.symm,eij.symm];omega
  have du : 3 ≤ inside G T u := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxf,nab,nai,naj,nau,nav,naw,naf,nbi,nbj,nbu,nbv,nbw,nbf,nij,niu,niv,niw,nif,nju,njv,njw,njf,nuv,nuw,nuf,nvw,nvf,nwf,exu.symm,eau.symm,efu.symm];omega
  have dv : 3 ≤ inside G T v := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxf,nab,nai,naj,nau,nav,naw,naf,nbi,nbj,nbu,nbv,nbw,nbf,nij,niu,niv,niw,nif,nju,njv,njw,njf,nuv,nuw,nuf,nvw,nvf,nwf,exv.symm,ebv.symm,efv.symm];omega
  have dw : 5 ≤ inside G T w := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxf,nab,nai,naj,nau,nav,naw,naf,nbi,nbj,nbu,nbv,nbw,nbf,nij,niu,niv,niw,nif,nju,njv,njw,njf,nuv,nuw,nuf,nvw,nvf,nwf,ewx,ewa,ewb,ewi,ewf];omega
  have df : 4 ≤ inside G T f := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxf,nab,nai,naj,nau,nav,naw,naf,nbi,nbj,nbu,nbv,nbw,nbf,nij,niu,niv,niw,nif,nju,njv,njw,njf,nuv,nuw,nuf,nvw,nvf,nwf,efx,efu,efv,ewf.symm];omega
  apply core4 G p T z (by simp [T,nx,na,nb,ni,nj,nu,nv,nw,nf]) (by omega)
  · simp [twice,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxf,nab,nai,naj,nau,nav,naw,naf,nbi,nbj,nbu,nbv,nbw,nbf,nij,niu,niv,niw,nif,nju,njv,njw,njf,nuv,nuw,nuf,nvw,nvf,nwf] at *
    omega
  · simpa [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxf,nab,nai,naj,nau,nav,naw,naf,nbi,nbj,nbu,nbv,nbw,nbf,nij,niu,niv,niw,nif,nju,njv,njw,njf,nuv,nuw,nuf,nvw,nvf,nwf,sees,Nat.add_assoc] using bnd
  intro t ht
  simp only [T,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
set_option maxHeartbeats 3000000 in

lemma certFull1 (p : Ring.Side G A)
    (nxa : x ≠ a) (nxb : x ≠ b) (nxi : x ≠ i) (nxj : x ≠ j) (nxw : x ≠ w) (nab : a ≠ b) (nai : a ≠ i) (naj : a ≠ j) (naw : a ≠ w) (nbi : b ≠ i) (nbj : b ≠ j) (nbw : b ≠ w) (nij : i ≠ j) (niw : i ≠ w) (njw : j ≠ w)
    (exa : G.Adj x a) (exb : G.Adj x b) (ewx : G.Adj w x) (eai : G.Adj a i) (eaj : G.Adj a j) (ewa : G.Adj w a) (ebi : G.Adj b i) (ebj : G.Adj b j) (ewb : G.Adj w b) (eij : G.Adj i j) (ewi : G.Adj w i)
    (nx : z ≠ x) (na : z ≠ a) (nb : z ≠ b) (ni : z ≠ i) (nj : z ≠ j) (nw : z ≠ w)
    (mx : sees G z x = 1) (mj : sees G z j = 1)
    (bnd : 4 ≤ sees G z x + sees G z a + sees G z b + sees G z i + sees G z j + sees G z w) : False := by
  let T : Finset V := {x,a,b,i,j,w}
  have c : T.card = 6 := by simp [T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw]
  have dx : 3 ≤ inside G T x := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,exa,exb,ewx.symm];omega
  have da : 4 ≤ inside G T a := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,exa.symm,eai,eaj,ewa.symm];omega
  have db : 4 ≤ inside G T b := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,exb.symm,ebi,ebj,ewb.symm];omega
  have di : 4 ≤ inside G T i := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,eai.symm,ebi.symm,eij,ewi.symm]
  have dj : 3 ≤ inside G T j := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,eaj.symm,ebj.symm,eij.symm];omega
  have dw : 4 ≤ inside G T w := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,ewx,ewa,ewb,ewi];omega
  apply core4 G p T z (by simp [T,nx,na,nb,ni,nj,nw]) (by omega)
  · simp [twice,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw] at *
    omega
  · simpa [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,sees,Nat.add_assoc] using bnd
  intro t ht
  simp only [T,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
set_option maxHeartbeats 3000000 in

lemma certFull2 (p : Ring.Side G A)
    (nxa : x ≠ a) (nxb : x ≠ b) (nxu : x ≠ u) (nxv : x ≠ v) (nxw : x ≠ w) (nxf : x ≠ f) (nab : a ≠ b) (nau : a ≠ u) (nav : a ≠ v) (naw : a ≠ w) (naf : a ≠ f) (nbu : b ≠ u) (nbv : b ≠ v) (nbw : b ≠ w) (nbf : b ≠ f) (nuv : u ≠ v) (nuw : u ≠ w) (nuf : u ≠ f) (nvw : v ≠ w) (nvf : v ≠ f) (nwf : w ≠ f)
    (exa : G.Adj x a) (exb : G.Adj x b) (exu : G.Adj x u) (exv : G.Adj x v) (ewx : G.Adj w x) (efx : G.Adj f x) (eau : G.Adj a u) (ewa : G.Adj w a) (ebv : G.Adj b v) (ewb : G.Adj w b) (efu : G.Adj f u) (efv : G.Adj f v) (ewf : G.Adj w f)
    (nx : z ≠ x) (na : z ≠ a) (nb : z ≠ b) (nu : z ≠ u) (nv : z ≠ v) (nw : z ≠ w) (nf : z ≠ f)
    (ma : sees G z a = 1) (mb : sees G z b = 1) (mu : sees G z u = 1) (mv : sees G z v = 1)
    (bnd : 4 ≤ sees G z x + sees G z a + sees G z b + sees G z u + sees G z v + sees G z w + sees G z f) : False := by
  let T : Finset V := {x,a,b,u,v,w,f}
  have c : T.card = 7 := by simp [T,nxa,nxb,nxu,nxv,nxw,nxf,nab,nau,nav,naw,naf,nbu,nbv,nbw,nbf,nuv,nuw,nuf,nvw,nvf,nwf]
  have dx : 6 ≤ inside G T x := by
    simp [-sum_boole,inside,T,nxa,nxb,nxu,nxv,nxw,nxf,nab,nau,nav,naw,naf,nbu,nbv,nbw,nbf,nuv,nuw,nuf,nvw,nvf,nwf,exa,exb,exu,exv,ewx.symm,efx.symm]
  have da : 3 ≤ inside G T a := by
    simp [-sum_boole,inside,T,nxa,nxb,nxu,nxv,nxw,nxf,nab,nau,nav,naw,naf,nbu,nbv,nbw,nbf,nuv,nuw,nuf,nvw,nvf,nwf,exa.symm,eau,ewa.symm];omega
  have db : 3 ≤ inside G T b := by
    simp [-sum_boole,inside,T,nxa,nxb,nxu,nxv,nxw,nxf,nab,nau,nav,naw,naf,nbu,nbv,nbw,nbf,nuv,nuw,nuf,nvw,nvf,nwf,exb.symm,ebv,ewb.symm];omega
  have du : 3 ≤ inside G T u := by
    simp [-sum_boole,inside,T,nxa,nxb,nxu,nxv,nxw,nxf,nab,nau,nav,naw,naf,nbu,nbv,nbw,nbf,nuv,nuw,nuf,nvw,nvf,nwf,exu.symm,eau.symm,efu.symm];omega
  have dv : 3 ≤ inside G T v := by
    simp [-sum_boole,inside,T,nxa,nxb,nxu,nxv,nxw,nxf,nab,nau,nav,naw,naf,nbu,nbv,nbw,nbf,nuv,nuw,nuf,nvw,nvf,nwf,exv.symm,ebv.symm,efv.symm];omega
  have dw : 4 ≤ inside G T w := by
    simp [-sum_boole,inside,T,nxa,nxb,nxu,nxv,nxw,nxf,nab,nau,nav,naw,naf,nbu,nbv,nbw,nbf,nuv,nuw,nuf,nvw,nvf,nwf,ewx,ewa,ewb,ewf];omega
  have df : 4 ≤ inside G T f := by
    simp [-sum_boole,inside,T,nxa,nxb,nxu,nxv,nxw,nxf,nab,nau,nav,naw,naf,nbu,nbv,nbw,nbf,nuv,nuw,nuf,nvw,nvf,nwf,efx,efu,efv,ewf.symm];omega
  apply core4 G p T z (by simp [T,nx,na,nb,nu,nv,nw,nf]) (by omega)
  · simp [twice,T,nxa,nxb,nxu,nxv,nxw,nxf,nab,nau,nav,naw,naf,nbu,nbv,nbw,nbf,nuv,nuw,nuf,nvw,nvf,nwf] at *
    omega
  · simpa [-sum_boole,inside,T,nxa,nxb,nxu,nxv,nxw,nxf,nab,nau,nav,naw,naf,nbu,nbv,nbw,nbf,nuv,nuw,nuf,nvw,nvf,nwf,sees,Nat.add_assoc] using bnd
  intro t ht
  simp only [T,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
set_option maxHeartbeats 3000000 in

lemma certFull3 (p : Ring.Side G A)
    (nxa : x ≠ a) (nxb : x ≠ b) (nxi : x ≠ i) (nxj : x ≠ j) (nxu : x ≠ u) (nxw : x ≠ w) (nxf : x ≠ f) (nab : a ≠ b) (nai : a ≠ i) (naj : a ≠ j) (nau : a ≠ u) (naw : a ≠ w) (naf : a ≠ f) (nbi : b ≠ i) (nbj : b ≠ j) (nbu : b ≠ u) (nbw : b ≠ w) (nbf : b ≠ f) (nij : i ≠ j) (niu : i ≠ u) (niw : i ≠ w) (nif : i ≠ f) (nju : j ≠ u) (njw : j ≠ w) (njf : j ≠ f) (nuw : u ≠ w) (nuf : u ≠ f) (nwf : w ≠ f)
    (exa : G.Adj x a) (exb : G.Adj x b) (exu : G.Adj x u) (ewx : G.Adj w x) (efx : G.Adj f x) (eai : G.Adj a i) (eaj : G.Adj a j) (eau : G.Adj a u) (ewa : G.Adj w a) (ebi : G.Adj b i) (ebj : G.Adj b j) (ewb : G.Adj w b) (eij : G.Adj i j) (ewi : G.Adj w i) (efu : G.Adj f u) (ewf : G.Adj w f)
    (nx : z ≠ x) (na : z ≠ a) (nb : z ≠ b) (ni : z ≠ i) (nj : z ≠ j) (nu : z ≠ u) (nw : z ≠ w) (nf : z ≠ f)
    (mj : sees G z j = 1) (mu : sees G z u = 1) (mf : sees G z f = 1)
    (bnd : 4 ≤ sees G z x + sees G z a + sees G z b + sees G z i + sees G z j + sees G z u + sees G z w + sees G z f) : False := by
  let T : Finset V := {x,a,b,i,j,u,w,f}
  have c : T.card = 8 := by simp [T,nxa,nxb,nxi,nxj,nxu,nxw,nxf,nab,nai,naj,nau,naw,naf,nbi,nbj,nbu,nbw,nbf,nij,niu,niw,nif,nju,njw,njf,nuw,nuf,nwf]
  have dx : 5 ≤ inside G T x := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxw,nxf,nab,nai,naj,nau,naw,naf,nbi,nbj,nbu,nbw,nbf,nij,niu,niw,nif,nju,njw,njf,nuw,nuf,nwf,exa,exb,exu,ewx.symm,efx.symm];omega
  have da : 5 ≤ inside G T a := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxw,nxf,nab,nai,naj,nau,naw,naf,nbi,nbj,nbu,nbw,nbf,nij,niu,niw,nif,nju,njw,njf,nuw,nuf,nwf,exa.symm,eai,eaj,eau,ewa.symm];omega
  have db : 4 ≤ inside G T b := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxw,nxf,nab,nai,naj,nau,naw,naf,nbi,nbj,nbu,nbw,nbf,nij,niu,niw,nif,nju,njw,njf,nuw,nuf,nwf,exb.symm,ebi,ebj,ewb.symm];omega
  have di : 4 ≤ inside G T i := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxw,nxf,nab,nai,naj,nau,naw,naf,nbi,nbj,nbu,nbw,nbf,nij,niu,niw,nif,nju,njw,njf,nuw,nuf,nwf,eai.symm,ebi.symm,eij,ewi.symm];omega
  have dj : 3 ≤ inside G T j := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxw,nxf,nab,nai,naj,nau,naw,naf,nbi,nbj,nbu,nbw,nbf,nij,niu,niw,nif,nju,njw,njf,nuw,nuf,nwf,eaj.symm,ebj.symm,eij.symm];omega
  have du : 3 ≤ inside G T u := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxw,nxf,nab,nai,naj,nau,naw,naf,nbi,nbj,nbu,nbw,nbf,nij,niu,niw,nif,nju,njw,njf,nuw,nuf,nwf,exu.symm,eau.symm,efu.symm];omega
  have dw : 5 ≤ inside G T w := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxw,nxf,nab,nai,naj,nau,naw,naf,nbi,nbj,nbu,nbw,nbf,nij,niu,niw,nif,nju,njw,njf,nuw,nuf,nwf,ewx,ewa,ewb,ewi,ewf];omega
  have df : 3 ≤ inside G T f := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxw,nxf,nab,nai,naj,nau,naw,naf,nbi,nbj,nbu,nbw,nbf,nij,niu,niw,nif,nju,njw,njf,nuw,nuf,nwf,efx,efu,ewf.symm];omega
  apply core4 G p T z (by simp [T,nx,na,nb,ni,nj,nu,nw,nf]) (by omega)
  · simp [twice,T,nxa,nxb,nxi,nxj,nxu,nxw,nxf,nab,nai,naj,nau,naw,naf,nbi,nbj,nbu,nbw,nbf,nij,niu,niw,nif,nju,njw,njf,nuw,nuf,nwf] at *
    omega
  · simpa [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxw,nxf,nab,nai,naj,nau,naw,naf,nbi,nbj,nbu,nbw,nbf,nij,niu,niw,nif,nju,njw,njf,nuw,nuf,nwf,sees,Nat.add_assoc] using bnd
  intro t ht
  simp only [T,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
set_option maxHeartbeats 3000000 in

lemma certFull4 (p : Ring.Side G A)
    (nxa : x ≠ a) (nxb : x ≠ b) (nxi : x ≠ i) (nxj : x ≠ j) (nxv : x ≠ v) (nxw : x ≠ w) (nxf : x ≠ f) (nab : a ≠ b) (nai : a ≠ i) (naj : a ≠ j) (nav : a ≠ v) (naw : a ≠ w) (naf : a ≠ f) (nbi : b ≠ i) (nbj : b ≠ j) (nbv : b ≠ v) (nbw : b ≠ w) (nbf : b ≠ f) (nij : i ≠ j) (niv : i ≠ v) (niw : i ≠ w) (nif : i ≠ f) (njv : j ≠ v) (njw : j ≠ w) (njf : j ≠ f) (nvw : v ≠ w) (nvf : v ≠ f) (nwf : w ≠ f)
    (exa : G.Adj x a) (exb : G.Adj x b) (exv : G.Adj x v) (ewx : G.Adj w x) (efx : G.Adj f x) (eai : G.Adj a i) (eaj : G.Adj a j) (ewa : G.Adj w a) (ebi : G.Adj b i) (ebj : G.Adj b j) (ebv : G.Adj b v) (ewb : G.Adj w b) (eij : G.Adj i j) (ewi : G.Adj w i) (efv : G.Adj f v) (ewf : G.Adj w f)
    (nx : z ≠ x) (na : z ≠ a) (nb : z ≠ b) (ni : z ≠ i) (nj : z ≠ j) (nv : z ≠ v) (nw : z ≠ w) (nf : z ≠ f)
    (mj : sees G z j = 1) (mv : sees G z v = 1) (mf : sees G z f = 1)
    (bnd : 4 ≤ sees G z x + sees G z a + sees G z b + sees G z i + sees G z j + sees G z v + sees G z w + sees G z f) : False := by
  let T : Finset V := {x,a,b,i,j,v,w,f}
  have c : T.card = 8 := by simp [T,nxa,nxb,nxi,nxj,nxv,nxw,nxf,nab,nai,naj,nav,naw,naf,nbi,nbj,nbv,nbw,nbf,nij,niv,niw,nif,njv,njw,njf,nvw,nvf,nwf]
  have dx : 5 ≤ inside G T x := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nxf,nab,nai,naj,nav,naw,naf,nbi,nbj,nbv,nbw,nbf,nij,niv,niw,nif,njv,njw,njf,nvw,nvf,nwf,exa,exb,exv,ewx.symm,efx.symm];omega
  have da : 4 ≤ inside G T a := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nxf,nab,nai,naj,nav,naw,naf,nbi,nbj,nbv,nbw,nbf,nij,niv,niw,nif,njv,njw,njf,nvw,nvf,nwf,exa.symm,eai,eaj,ewa.symm];omega
  have db : 5 ≤ inside G T b := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nxf,nab,nai,naj,nav,naw,naf,nbi,nbj,nbv,nbw,nbf,nij,niv,niw,nif,njv,njw,njf,nvw,nvf,nwf,exb.symm,ebi,ebj,ebv,ewb.symm];omega
  have di : 4 ≤ inside G T i := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nxf,nab,nai,naj,nav,naw,naf,nbi,nbj,nbv,nbw,nbf,nij,niv,niw,nif,njv,njw,njf,nvw,nvf,nwf,eai.symm,ebi.symm,eij,ewi.symm];omega
  have dj : 3 ≤ inside G T j := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nxf,nab,nai,naj,nav,naw,naf,nbi,nbj,nbv,nbw,nbf,nij,niv,niw,nif,njv,njw,njf,nvw,nvf,nwf,eaj.symm,ebj.symm,eij.symm];omega
  have dv : 3 ≤ inside G T v := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nxf,nab,nai,naj,nav,naw,naf,nbi,nbj,nbv,nbw,nbf,nij,niv,niw,nif,njv,njw,njf,nvw,nvf,nwf,exv.symm,ebv.symm,efv.symm];omega
  have dw : 5 ≤ inside G T w := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nxf,nab,nai,naj,nav,naw,naf,nbi,nbj,nbv,nbw,nbf,nij,niv,niw,nif,njv,njw,njf,nvw,nvf,nwf,ewx,ewa,ewb,ewi,ewf];omega
  have df : 3 ≤ inside G T f := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nxf,nab,nai,naj,nav,naw,naf,nbi,nbj,nbv,nbw,nbf,nij,niv,niw,nif,njv,njw,njf,nvw,nvf,nwf,efx,efv,ewf.symm];omega
  apply core4 G p T z (by simp [T,nx,na,nb,ni,nj,nv,nw,nf]) (by omega)
  · simp [twice,T,nxa,nxb,nxi,nxj,nxv,nxw,nxf,nab,nai,naj,nav,naw,naf,nbi,nbj,nbv,nbw,nbf,nij,niv,niw,nif,njv,njw,njf,nvw,nvf,nwf] at *
    omega
  · simpa [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nxf,nab,nai,naj,nav,naw,naf,nbi,nbj,nbv,nbw,nbf,nij,niv,niw,nif,njv,njw,njf,nvw,nvf,nwf,sees,Nat.add_assoc] using bnd
  intro t ht
  simp only [T,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
set_option maxHeartbeats 3000000 in

lemma certJoin0 (p : Ring.Side G A)
    (nxa : x ≠ a) (nxb : x ≠ b) (nxi : x ≠ i) (nxj : x ≠ j) (nxu : x ≠ u) (nxv : x ≠ v) (nxw : x ≠ w) (nab : a ≠ b) (nai : a ≠ i) (naj : a ≠ j) (nau : a ≠ u) (nav : a ≠ v) (naw : a ≠ w) (nbi : b ≠ i) (nbj : b ≠ j) (nbu : b ≠ u) (nbv : b ≠ v) (nbw : b ≠ w) (nij : i ≠ j) (niu : i ≠ u) (niv : i ≠ v) (niw : i ≠ w) (nju : j ≠ u) (njv : j ≠ v) (njw : j ≠ w) (nuv : u ≠ v) (nuw : u ≠ w) (nvw : v ≠ w)
    (exa : G.Adj x a) (exb : G.Adj x b) (exu : G.Adj x u) (exv : G.Adj x v) (ewx : G.Adj w x) (eai : G.Adj a i) (eaj : G.Adj a j) (eau : G.Adj a u) (ewa : G.Adj w a) (ebi : G.Adj b i) (ebj : G.Adj b j) (ebv : G.Adj b v) (ewb : G.Adj w b) (eij : G.Adj i j) (ewi : G.Adj w i) (euv : G.Adj u v) (ewu : G.Adj w u)
    (nx : z ≠ x) (na : z ≠ a) (nb : z ≠ b) (ni : z ≠ i) (nj : z ≠ j) (nu : z ≠ u) (nv : z ≠ v) (nw : z ≠ w)
    (mj : sees G z j = 1) (mv : sees G z v = 1)
    (bnd : 4 ≤ sees G z x + sees G z a + sees G z b + sees G z i + sees G z j + sees G z u + sees G z v + sees G z w) : False := by
  let T : Finset V := {x,a,b,i,j,u,v,w}
  have c : T.card = 8 := by simp [T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw]
  have dx : 5 ≤ inside G T x := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw,exa,exb,exu,exv,ewx.symm];omega
  have da : 5 ≤ inside G T a := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw,exa.symm,eai,eaj,eau,ewa.symm];omega
  have db : 5 ≤ inside G T b := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw,exb.symm,ebi,ebj,ebv,ewb.symm];omega
  have di : 4 ≤ inside G T i := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw,eai.symm,ebi.symm,eij,ewi.symm];omega
  have dj : 3 ≤ inside G T j := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw,eaj.symm,ebj.symm,eij.symm];omega
  have du : 4 ≤ inside G T u := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw,exu.symm,eau.symm,euv,ewu.symm];omega
  have dv : 3 ≤ inside G T v := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw,exv.symm,ebv.symm,euv.symm];omega
  have dw : 5 ≤ inside G T w := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw,ewx,ewa,ewb,ewi,ewu];omega
  apply core4 G p T z (by simp [T,nx,na,nb,ni,nj,nu,nv,nw]) (by omega)
  · simp [twice,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw] at *
    omega
  · simpa [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw,sees,Nat.add_assoc] using bnd
  intro t ht
  simp only [T,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
set_option maxHeartbeats 3000000 in

lemma certJoin1 (p : Ring.Side G A)
    (nxa : x ≠ a) (nxb : x ≠ b) (nxi : x ≠ i) (nxj : x ≠ j) (nxu : x ≠ u) (nxv : x ≠ v) (nxw : x ≠ w) (nxh : x ≠ h) (nab : a ≠ b) (nai : a ≠ i) (naj : a ≠ j) (nau : a ≠ u) (nav : a ≠ v) (naw : a ≠ w) (nah : a ≠ h) (nbi : b ≠ i) (nbj : b ≠ j) (nbu : b ≠ u) (nbv : b ≠ v) (nbw : b ≠ w) (nbh : b ≠ h) (nij : i ≠ j) (niu : i ≠ u) (niv : i ≠ v) (niw : i ≠ w) (nih : i ≠ h) (nju : j ≠ u) (njv : j ≠ v) (njw : j ≠ w) (njh : j ≠ h) (nuv : u ≠ v) (nuw : u ≠ w) (nuh : u ≠ h) (nvw : v ≠ w) (nvh : v ≠ h) (nwh : w ≠ h)
    (exa : G.Adj x a) (exb : G.Adj x b) (exu : G.Adj x u) (exv : G.Adj x v) (ewx : G.Adj w x) (eai : G.Adj a i) (eaj : G.Adj a j) (eau : G.Adj a u) (ewa : G.Adj w a) (ebi : G.Adj b i) (ebj : G.Adj b j) (ebv : G.Adj b v) (ewb : G.Adj w b) (ehb : G.Adj h b) (eij : G.Adj i j) (ewi : G.Adj w i) (ehj : G.Adj h j) (euv : G.Adj u v) (ewu : G.Adj w u) (ehv : G.Adj h v)
    (nx : z ≠ x) (na : z ≠ a) (nb : z ≠ b) (ni : z ≠ i) (nj : z ≠ j) (nu : z ≠ u) (nv : z ≠ v) (nw : z ≠ w) (nh : z ≠ h)
    (mh : sees G z h = 1)
    (bnd : 4 ≤ sees G z x + sees G z a + sees G z b + sees G z i + sees G z j + sees G z u + sees G z v + sees G z w + sees G z h) : False := by
  let T : Finset V := {x,a,b,i,j,u,v,w,h}
  have c : T.card = 9 := by simp [T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxh,nab,nai,naj,nau,nav,naw,nah,nbi,nbj,nbu,nbv,nbw,nbh,nij,niu,niv,niw,nih,nju,njv,njw,njh,nuv,nuw,nuh,nvw,nvh,nwh]
  have dx : 5 ≤ inside G T x := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxh,nab,nai,naj,nau,nav,naw,nah,nbi,nbj,nbu,nbv,nbw,nbh,nij,niu,niv,niw,nih,nju,njv,njw,njh,nuv,nuw,nuh,nvw,nvh,nwh,exa,exb,exu,exv,ewx.symm];omega
  have da : 5 ≤ inside G T a := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxh,nab,nai,naj,nau,nav,naw,nah,nbi,nbj,nbu,nbv,nbw,nbh,nij,niu,niv,niw,nih,nju,njv,njw,njh,nuv,nuw,nuh,nvw,nvh,nwh,exa.symm,eai,eaj,eau,ewa.symm];omega
  have db : 6 ≤ inside G T b := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxh,nab,nai,naj,nau,nav,naw,nah,nbi,nbj,nbu,nbv,nbw,nbh,nij,niu,niv,niw,nih,nju,njv,njw,njh,nuv,nuw,nuh,nvw,nvh,nwh,exb.symm,ebi,ebj,ebv,ewb.symm,ehb.symm];omega
  have di : 4 ≤ inside G T i := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxh,nab,nai,naj,nau,nav,naw,nah,nbi,nbj,nbu,nbv,nbw,nbh,nij,niu,niv,niw,nih,nju,njv,njw,njh,nuv,nuw,nuh,nvw,nvh,nwh,eai.symm,ebi.symm,eij,ewi.symm];omega
  have dj : 4 ≤ inside G T j := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxh,nab,nai,naj,nau,nav,naw,nah,nbi,nbj,nbu,nbv,nbw,nbh,nij,niu,niv,niw,nih,nju,njv,njw,njh,nuv,nuw,nuh,nvw,nvh,nwh,eaj.symm,ebj.symm,eij.symm,ehj.symm];omega
  have du : 4 ≤ inside G T u := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxh,nab,nai,naj,nau,nav,naw,nah,nbi,nbj,nbu,nbv,nbw,nbh,nij,niu,niv,niw,nih,nju,njv,njw,njh,nuv,nuw,nuh,nvw,nvh,nwh,exu.symm,eau.symm,euv,ewu.symm];omega
  have dv : 4 ≤ inside G T v := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxh,nab,nai,naj,nau,nav,naw,nah,nbi,nbj,nbu,nbv,nbw,nbh,nij,niu,niv,niw,nih,nju,njv,njw,njh,nuv,nuw,nuh,nvw,nvh,nwh,exv.symm,ebv.symm,euv.symm,ehv.symm];omega
  have dw : 5 ≤ inside G T w := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxh,nab,nai,naj,nau,nav,naw,nah,nbi,nbj,nbu,nbv,nbw,nbh,nij,niu,niv,niw,nih,nju,njv,njw,njh,nuv,nuw,nuh,nvw,nvh,nwh,ewx,ewa,ewb,ewi,ewu];omega
  have dh : 3 ≤ inside G T h := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxh,nab,nai,naj,nau,nav,naw,nah,nbi,nbj,nbu,nbv,nbw,nbh,nij,niu,niv,niw,nih,nju,njv,njw,njh,nuv,nuw,nuh,nvw,nvh,nwh,ehb,ehj,ehv];omega
  apply core4 G p T z (by simp [T,nx,na,nb,ni,nj,nu,nv,nw,nh]) (by omega)
  · simp [twice,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxh,nab,nai,naj,nau,nav,naw,nah,nbi,nbj,nbu,nbv,nbw,nbh,nij,niu,niv,niw,nih,nju,njv,njw,njh,nuv,nuw,nuh,nvw,nvh,nwh] at *
    omega
  · simpa [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxh,nab,nai,naj,nau,nav,naw,nah,nbi,nbj,nbu,nbv,nbw,nbh,nij,niu,niv,niw,nih,nju,njv,njw,njh,nuv,nuw,nuh,nvw,nvh,nwh,sees,Nat.add_assoc] using bnd
  intro t ht
  simp only [T,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
set_option maxHeartbeats 3000000 in

lemma certJoin2 (p : Ring.Side G A)
    (nxa : x ≠ a) (nxb : x ≠ b) (nxi : x ≠ i) (nxj : x ≠ j) (nxw : x ≠ w) (nab : a ≠ b) (nai : a ≠ i) (naj : a ≠ j) (naw : a ≠ w) (nbi : b ≠ i) (nbj : b ≠ j) (nbw : b ≠ w) (nij : i ≠ j) (niw : i ≠ w) (njw : j ≠ w)
    (exa : G.Adj x a) (exb : G.Adj x b) (ewx : G.Adj w x) (eai : G.Adj a i) (eaj : G.Adj a j) (ewa : G.Adj w a) (ebi : G.Adj b i) (ebj : G.Adj b j) (ewb : G.Adj w b) (eij : G.Adj i j) (ewi : G.Adj w i)
    (nx : z ≠ x) (na : z ≠ a) (nb : z ≠ b) (ni : z ≠ i) (nj : z ≠ j) (nw : z ≠ w)
    (mx : sees G z x = 1) (mj : sees G z j = 1)
    (bnd : 4 ≤ sees G z x + sees G z a + sees G z b + sees G z i + sees G z j + sees G z w) : False := by
  let T : Finset V := {x,a,b,i,j,w}
  have c : T.card = 6 := by simp [T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw]
  have dx : 3 ≤ inside G T x := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,exa,exb,ewx.symm];omega
  have da : 4 ≤ inside G T a := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,exa.symm,eai,eaj,ewa.symm];omega
  have db : 4 ≤ inside G T b := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,exb.symm,ebi,ebj,ewb.symm];omega
  have di : 4 ≤ inside G T i := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,eai.symm,ebi.symm,eij,ewi.symm]
  have dj : 3 ≤ inside G T j := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,eaj.symm,ebj.symm,eij.symm];omega
  have dw : 4 ≤ inside G T w := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,ewx,ewa,ewb,ewi];omega
  apply core4 G p T z (by simp [T,nx,na,nb,ni,nj,nw]) (by omega)
  · simp [twice,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw] at *
    omega
  · simpa [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,sees,Nat.add_assoc] using bnd
  intro t ht
  simp only [T,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
set_option maxHeartbeats 3000000 in

lemma certJoin3 (p : Ring.Side G A)
    (nxa : x ≠ a) (nxb : x ≠ b) (nxu : x ≠ u) (nxv : x ≠ v) (nxw : x ≠ w) (nab : a ≠ b) (nau : a ≠ u) (nav : a ≠ v) (naw : a ≠ w) (nbu : b ≠ u) (nbv : b ≠ v) (nbw : b ≠ w) (nuv : u ≠ v) (nuw : u ≠ w) (nvw : v ≠ w)
    (exa : G.Adj x a) (exb : G.Adj x b) (exu : G.Adj x u) (exv : G.Adj x v) (ewx : G.Adj w x) (eau : G.Adj a u) (ewa : G.Adj w a) (ebv : G.Adj b v) (ewb : G.Adj w b) (euv : G.Adj u v) (ewu : G.Adj w u)
    (nx : z ≠ x) (na : z ≠ a) (nb : z ≠ b) (nu : z ≠ u) (nv : z ≠ v) (nw : z ≠ w)
    (ma : sees G z a = 1) (mb : sees G z b = 1) (mv : sees G z v = 1)
    (bnd : 4 ≤ sees G z x + sees G z a + sees G z b + sees G z u + sees G z v + sees G z w) : False := by
  let T : Finset V := {x,a,b,u,v,w}
  have c : T.card = 6 := by simp [T,nxa,nxb,nxu,nxv,nxw,nab,nau,nav,naw,nbu,nbv,nbw,nuv,nuw,nvw]
  have dx : 5 ≤ inside G T x := by
    simp [-sum_boole,inside,T,nxa,nxb,nxu,nxv,nxw,nab,nau,nav,naw,nbu,nbv,nbw,nuv,nuw,nvw,exa,exb,exu,exv,ewx.symm]
  have da : 3 ≤ inside G T a := by
    simp [-sum_boole,inside,T,nxa,nxb,nxu,nxv,nxw,nab,nau,nav,naw,nbu,nbv,nbw,nuv,nuw,nvw,exa.symm,eau,ewa.symm];omega
  have db : 3 ≤ inside G T b := by
    simp [-sum_boole,inside,T,nxa,nxb,nxu,nxv,nxw,nab,nau,nav,naw,nbu,nbv,nbw,nuv,nuw,nvw,exb.symm,ebv,ewb.symm];omega
  have du : 4 ≤ inside G T u := by
    simp [-sum_boole,inside,T,nxa,nxb,nxu,nxv,nxw,nab,nau,nav,naw,nbu,nbv,nbw,nuv,nuw,nvw,exu.symm,eau.symm,euv,ewu.symm];omega
  have dv : 3 ≤ inside G T v := by
    simp [-sum_boole,inside,T,nxa,nxb,nxu,nxv,nxw,nab,nau,nav,naw,nbu,nbv,nbw,nuv,nuw,nvw,exv.symm,ebv.symm,euv.symm];omega
  have dw : 4 ≤ inside G T w := by
    simp [-sum_boole,inside,T,nxa,nxb,nxu,nxv,nxw,nab,nau,nav,naw,nbu,nbv,nbw,nuv,nuw,nvw,ewx,ewa,ewb,ewu];omega
  apply core4 G p T z (by simp [T,nx,na,nb,nu,nv,nw]) (by omega)
  · simp [twice,T,nxa,nxb,nxu,nxv,nxw,nab,nau,nav,naw,nbu,nbv,nbw,nuv,nuw,nvw] at *
    omega
  · simpa [-sum_boole,inside,T,nxa,nxb,nxu,nxv,nxw,nab,nau,nav,naw,nbu,nbv,nbw,nuv,nuw,nvw,sees,Nat.add_assoc] using bnd
  intro t ht
  simp only [T,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
set_option maxHeartbeats 3000000 in

lemma certJoin4 (p : Ring.Side G A)
    (nxa : x ≠ a) (nxb : x ≠ b) (nxi : x ≠ i) (nxj : x ≠ j) (nxu : x ≠ u) (nxw : x ≠ w) (nab : a ≠ b) (nai : a ≠ i) (naj : a ≠ j) (nau : a ≠ u) (naw : a ≠ w) (nbi : b ≠ i) (nbj : b ≠ j) (nbu : b ≠ u) (nbw : b ≠ w) (nij : i ≠ j) (niu : i ≠ u) (niw : i ≠ w) (nju : j ≠ u) (njw : j ≠ w) (nuw : u ≠ w)
    (exa : G.Adj x a) (exb : G.Adj x b) (exu : G.Adj x u) (ewx : G.Adj w x) (eai : G.Adj a i) (eaj : G.Adj a j) (eau : G.Adj a u) (ewa : G.Adj w a) (ebi : G.Adj b i) (ebj : G.Adj b j) (ewb : G.Adj w b) (eij : G.Adj i j) (ewi : G.Adj w i) (ewu : G.Adj w u)
    (nx : z ≠ x) (na : z ≠ a) (nb : z ≠ b) (ni : z ≠ i) (nj : z ≠ j) (nu : z ≠ u) (nw : z ≠ w)
    (mj : sees G z j = 1) (mu : sees G z u = 1)
    (bnd : 4 ≤ sees G z x + sees G z a + sees G z b + sees G z i + sees G z j + sees G z u + sees G z w) : False := by
  let T : Finset V := {x,a,b,i,j,u,w}
  have c : T.card = 7 := by simp [T,nxa,nxb,nxi,nxj,nxu,nxw,nab,nai,naj,nau,naw,nbi,nbj,nbu,nbw,nij,niu,niw,nju,njw,nuw]
  have dx : 4 ≤ inside G T x := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxw,nab,nai,naj,nau,naw,nbi,nbj,nbu,nbw,nij,niu,niw,nju,njw,nuw,exa,exb,exu,ewx.symm];omega
  have da : 5 ≤ inside G T a := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxw,nab,nai,naj,nau,naw,nbi,nbj,nbu,nbw,nij,niu,niw,nju,njw,nuw,exa.symm,eai,eaj,eau,ewa.symm];omega
  have db : 4 ≤ inside G T b := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxw,nab,nai,naj,nau,naw,nbi,nbj,nbu,nbw,nij,niu,niw,nju,njw,nuw,exb.symm,ebi,ebj,ewb.symm];omega
  have di : 4 ≤ inside G T i := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxw,nab,nai,naj,nau,naw,nbi,nbj,nbu,nbw,nij,niu,niw,nju,njw,nuw,eai.symm,ebi.symm,eij,ewi.symm];omega
  have dj : 3 ≤ inside G T j := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxw,nab,nai,naj,nau,naw,nbi,nbj,nbu,nbw,nij,niu,niw,nju,njw,nuw,eaj.symm,ebj.symm,eij.symm];omega
  have du : 3 ≤ inside G T u := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxw,nab,nai,naj,nau,naw,nbi,nbj,nbu,nbw,nij,niu,niw,nju,njw,nuw,exu.symm,eau.symm,ewu.symm];omega
  have dw : 5 ≤ inside G T w := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxw,nab,nai,naj,nau,naw,nbi,nbj,nbu,nbw,nij,niu,niw,nju,njw,nuw,ewx,ewa,ewb,ewi,ewu];omega
  apply core4 G p T z (by simp [T,nx,na,nb,ni,nj,nu,nw]) (by omega)
  · simp [twice,T,nxa,nxb,nxi,nxj,nxu,nxw,nab,nai,naj,nau,naw,nbi,nbj,nbu,nbw,nij,niu,niw,nju,njw,nuw] at *
    omega
  · simpa [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxu,nxw,nab,nai,naj,nau,naw,nbi,nbj,nbu,nbw,nij,niu,niw,nju,njw,nuw,sees,Nat.add_assoc] using bnd
  intro t ht
  simp only [T,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
set_option maxHeartbeats 3000000 in

lemma certJoin5 (p : Ring.Side G A)
    (nxa : x ≠ a) (nxb : x ≠ b) (nxi : x ≠ i) (nxu : x ≠ u) (nxv : x ≠ v) (nxw : x ≠ w) (nab : a ≠ b) (nai : a ≠ i) (nau : a ≠ u) (nav : a ≠ v) (naw : a ≠ w) (nbi : b ≠ i) (nbu : b ≠ u) (nbv : b ≠ v) (nbw : b ≠ w) (niu : i ≠ u) (niv : i ≠ v) (niw : i ≠ w) (nuv : u ≠ v) (nuw : u ≠ w) (nvw : v ≠ w)
    (exa : G.Adj x a) (exb : G.Adj x b) (exu : G.Adj x u) (exv : G.Adj x v) (ewx : G.Adj w x) (eai : G.Adj a i) (eau : G.Adj a u) (ewa : G.Adj w a) (ebi : G.Adj b i) (ebv : G.Adj b v) (ewb : G.Adj w b) (ewi : G.Adj w i) (euv : G.Adj u v) (ewu : G.Adj w u)
    (nx : z ≠ x) (na : z ≠ a) (nb : z ≠ b) (ni : z ≠ i) (nu : z ≠ u) (nv : z ≠ v) (nw : z ≠ w)
    (mi : sees G z i = 1) (mv : sees G z v = 1)
    (bnd : 4 ≤ sees G z x + sees G z a + sees G z b + sees G z i + sees G z u + sees G z v + sees G z w) : False := by
  let T : Finset V := {x,a,b,i,u,v,w}
  have c : T.card = 7 := by simp [T,nxa,nxb,nxi,nxu,nxv,nxw,nab,nai,nau,nav,naw,nbi,nbu,nbv,nbw,niu,niv,niw,nuv,nuw,nvw]
  have dx : 5 ≤ inside G T x := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxu,nxv,nxw,nab,nai,nau,nav,naw,nbi,nbu,nbv,nbw,niu,niv,niw,nuv,nuw,nvw,exa,exb,exu,exv,ewx.symm];omega
  have da : 4 ≤ inside G T a := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxu,nxv,nxw,nab,nai,nau,nav,naw,nbi,nbu,nbv,nbw,niu,niv,niw,nuv,nuw,nvw,exa.symm,eai,eau,ewa.symm];omega
  have db : 4 ≤ inside G T b := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxu,nxv,nxw,nab,nai,nau,nav,naw,nbi,nbu,nbv,nbw,niu,niv,niw,nuv,nuw,nvw,exb.symm,ebi,ebv,ewb.symm];omega
  have di : 3 ≤ inside G T i := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxu,nxv,nxw,nab,nai,nau,nav,naw,nbi,nbu,nbv,nbw,niu,niv,niw,nuv,nuw,nvw,eai.symm,ebi.symm,ewi.symm];omega
  have du : 4 ≤ inside G T u := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxu,nxv,nxw,nab,nai,nau,nav,naw,nbi,nbu,nbv,nbw,niu,niv,niw,nuv,nuw,nvw,exu.symm,eau.symm,euv,ewu.symm];omega
  have dv : 3 ≤ inside G T v := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxu,nxv,nxw,nab,nai,nau,nav,naw,nbi,nbu,nbv,nbw,niu,niv,niw,nuv,nuw,nvw,exv.symm,ebv.symm,euv.symm];omega
  have dw : 5 ≤ inside G T w := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxu,nxv,nxw,nab,nai,nau,nav,naw,nbi,nbu,nbv,nbw,niu,niv,niw,nuv,nuw,nvw,ewx,ewa,ewb,ewi,ewu];omega
  apply core4 G p T z (by simp [T,nx,na,nb,ni,nu,nv,nw]) (by omega)
  · simp [twice,T,nxa,nxb,nxi,nxu,nxv,nxw,nab,nai,nau,nav,naw,nbi,nbu,nbv,nbw,niu,niv,niw,nuv,nuw,nvw] at *
    omega
  · simpa [-sum_boole,inside,T,nxa,nxb,nxi,nxu,nxv,nxw,nab,nai,nau,nav,naw,nbi,nbu,nbv,nbw,niu,niv,niw,nuv,nuw,nvw,sees,Nat.add_assoc] using bnd
  intro t ht
  simp only [T,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
set_option maxHeartbeats 3000000 in

lemma certCross0 (p : Ring.Side G A)
    (nxa : x ≠ a) (nxb : x ≠ b) (nxi : x ≠ i) (nxj : x ≠ j) (nxv : x ≠ v) (nxw : x ≠ w) (nxh : x ≠ h) (nab : a ≠ b) (nai : a ≠ i) (naj : a ≠ j) (nav : a ≠ v) (naw : a ≠ w) (nah : a ≠ h) (nbi : b ≠ i) (nbj : b ≠ j) (nbv : b ≠ v) (nbw : b ≠ w) (nbh : b ≠ h) (nij : i ≠ j) (niv : i ≠ v) (niw : i ≠ w) (nih : i ≠ h) (njv : j ≠ v) (njw : j ≠ w) (njh : j ≠ h) (nvw : v ≠ w) (nvh : v ≠ h) (nwh : w ≠ h)
    (exa : G.Adj x a) (exb : G.Adj x b) (exv : G.Adj x v) (ewx : G.Adj w x) (exh : G.Adj x h) (eai : G.Adj a i) (eaj : G.Adj a j) (ewa : G.Adj w a) (ebi : G.Adj b i) (ebj : G.Adj b j) (ebv : G.Adj b v) (ewb : G.Adj w b) (ehb : G.Adj h b) (eij : G.Adj i j) (ewi : G.Adj w i) (ehj : G.Adj h j) (ehv : G.Adj h v)
    (nx : z ≠ x) (na : z ≠ a) (nb : z ≠ b) (ni : z ≠ i) (nj : z ≠ j) (nv : z ≠ v) (nw : z ≠ w) (nh : z ≠ h)
    (mv : sees G z v = 1)
    (bnd : 4 ≤ sees G z x + sees G z a + sees G z b + sees G z i + sees G z j + sees G z v + sees G z w + sees G z h) : False := by
  let T : Finset V := {x,a,b,i,j,v,w,h}
  have c : T.card = 8 := by simp [T,nxa,nxb,nxi,nxj,nxv,nxw,nxh,nab,nai,naj,nav,naw,nah,nbi,nbj,nbv,nbw,nbh,nij,niv,niw,nih,njv,njw,njh,nvw,nvh,nwh]
  have dx : 5 ≤ inside G T x := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nxh,nab,nai,naj,nav,naw,nah,nbi,nbj,nbv,nbw,nbh,nij,niv,niw,nih,njv,njw,njh,nvw,nvh,nwh,exa,exb,exv,ewx.symm,exh];omega
  have da : 4 ≤ inside G T a := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nxh,nab,nai,naj,nav,naw,nah,nbi,nbj,nbv,nbw,nbh,nij,niv,niw,nih,njv,njw,njh,nvw,nvh,nwh,exa.symm,eai,eaj,ewa.symm];omega
  have db : 6 ≤ inside G T b := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nxh,nab,nai,naj,nav,naw,nah,nbi,nbj,nbv,nbw,nbh,nij,niv,niw,nih,njv,njw,njh,nvw,nvh,nwh,exb.symm,ebi,ebj,ebv,ewb.symm,ehb.symm];omega
  have di : 4 ≤ inside G T i := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nxh,nab,nai,naj,nav,naw,nah,nbi,nbj,nbv,nbw,nbh,nij,niv,niw,nih,njv,njw,njh,nvw,nvh,nwh,eai.symm,ebi.symm,eij,ewi.symm];omega
  have dj : 4 ≤ inside G T j := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nxh,nab,nai,naj,nav,naw,nah,nbi,nbj,nbv,nbw,nbh,nij,niv,niw,nih,njv,njw,njh,nvw,nvh,nwh,eaj.symm,ebj.symm,eij.symm,ehj.symm];omega
  have dv : 3 ≤ inside G T v := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nxh,nab,nai,naj,nav,naw,nah,nbi,nbj,nbv,nbw,nbh,nij,niv,niw,nih,njv,njw,njh,nvw,nvh,nwh,exv.symm,ebv.symm,ehv.symm];omega
  have dw : 4 ≤ inside G T w := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nxh,nab,nai,naj,nav,naw,nah,nbi,nbj,nbv,nbw,nbh,nij,niv,niw,nih,njv,njw,njh,nvw,nvh,nwh,ewx,ewa,ewb,ewi];omega
  have dh : 4 ≤ inside G T h := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nxh,nab,nai,naj,nav,naw,nah,nbi,nbj,nbv,nbw,nbh,nij,niv,niw,nih,njv,njw,njh,nvw,nvh,nwh,exh.symm,ehb,ehj,ehv];omega
  apply core4 G p T z (by simp [T,nx,na,nb,ni,nj,nv,nw,nh]) (by omega)
  · simp [twice,T,nxa,nxb,nxi,nxj,nxv,nxw,nxh,nab,nai,naj,nav,naw,nah,nbi,nbj,nbv,nbw,nbh,nij,niv,niw,nih,njv,njw,njh,nvw,nvh,nwh] at *
    omega
  · simpa [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxv,nxw,nxh,nab,nai,naj,nav,naw,nah,nbi,nbj,nbv,nbw,nbh,nij,niv,niw,nih,njv,njw,njh,nvw,nvh,nwh,sees,Nat.add_assoc] using bnd
  intro t ht
  simp only [T,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
set_option maxHeartbeats 3000000 in

lemma certCross1 (p : Ring.Side G A)
    (nxa : x ≠ a) (nxb : x ≠ b) (nxi : x ≠ i) (nxj : x ≠ j) (nxw : x ≠ w) (nxh : x ≠ h) (nab : a ≠ b) (nai : a ≠ i) (naj : a ≠ j) (naw : a ≠ w) (nah : a ≠ h) (nbi : b ≠ i) (nbj : b ≠ j) (nbw : b ≠ w) (nbh : b ≠ h) (nij : i ≠ j) (niw : i ≠ w) (nih : i ≠ h) (njw : j ≠ w) (njh : j ≠ h) (nwh : w ≠ h)
    (exa : G.Adj x a) (exb : G.Adj x b) (ewx : G.Adj w x) (exh : G.Adj x h) (eai : G.Adj a i) (eaj : G.Adj a j) (ewa : G.Adj w a) (ebi : G.Adj b i) (ebj : G.Adj b j) (ewb : G.Adj w b) (ehb : G.Adj h b) (eij : G.Adj i j) (ewi : G.Adj w i) (ehj : G.Adj h j)
    (nx : z ≠ x) (na : z ≠ a) (nb : z ≠ b) (ni : z ≠ i) (nj : z ≠ j) (nw : z ≠ w) (nh : z ≠ h)
    (mh : sees G z h = 1)
    (bnd : 4 ≤ sees G z x + sees G z a + sees G z b + sees G z i + sees G z j + sees G z w + sees G z h) : False := by
  let T : Finset V := {x,a,b,i,j,w,h}
  have c : T.card = 7 := by simp [T,nxa,nxb,nxi,nxj,nxw,nxh,nab,nai,naj,naw,nah,nbi,nbj,nbw,nbh,nij,niw,nih,njw,njh,nwh]
  have dx : 4 ≤ inside G T x := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nxh,nab,nai,naj,naw,nah,nbi,nbj,nbw,nbh,nij,niw,nih,njw,njh,nwh,exa,exb,ewx.symm,exh];omega
  have da : 4 ≤ inside G T a := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nxh,nab,nai,naj,naw,nah,nbi,nbj,nbw,nbh,nij,niw,nih,njw,njh,nwh,exa.symm,eai,eaj,ewa.symm];omega
  have db : 5 ≤ inside G T b := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nxh,nab,nai,naj,naw,nah,nbi,nbj,nbw,nbh,nij,niw,nih,njw,njh,nwh,exb.symm,ebi,ebj,ewb.symm,ehb.symm];omega
  have di : 4 ≤ inside G T i := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nxh,nab,nai,naj,naw,nah,nbi,nbj,nbw,nbh,nij,niw,nih,njw,njh,nwh,eai.symm,ebi.symm,eij,ewi.symm];omega
  have dj : 4 ≤ inside G T j := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nxh,nab,nai,naj,naw,nah,nbi,nbj,nbw,nbh,nij,niw,nih,njw,njh,nwh,eaj.symm,ebj.symm,eij.symm,ehj.symm];omega
  have dw : 4 ≤ inside G T w := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nxh,nab,nai,naj,naw,nah,nbi,nbj,nbw,nbh,nij,niw,nih,njw,njh,nwh,ewx,ewa,ewb,ewi];omega
  have dh : 3 ≤ inside G T h := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nxh,nab,nai,naj,naw,nah,nbi,nbj,nbw,nbh,nij,niw,nih,njw,njh,nwh,exh.symm,ehb,ehj];omega
  apply core4 G p T z (by simp [T,nx,na,nb,ni,nj,nw,nh]) (by omega)
  · simp [twice,T,nxa,nxb,nxi,nxj,nxw,nxh,nab,nai,naj,naw,nah,nbi,nbj,nbw,nbh,nij,niw,nih,njw,njh,nwh] at *
    omega
  · simpa [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nxh,nab,nai,naj,naw,nah,nbi,nbj,nbw,nbh,nij,niw,nih,njw,njh,nwh,sees,Nat.add_assoc] using bnd
  intro t ht
  simp only [T,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
set_option maxHeartbeats 3000000 in

lemma certCross2 (p : Ring.Side G A)
    (nxa : x ≠ a) (nxb : x ≠ b) (nxi : x ≠ i) (nxj : x ≠ j) (nxw : x ≠ w) (nab : a ≠ b) (nai : a ≠ i) (naj : a ≠ j) (naw : a ≠ w) (nbi : b ≠ i) (nbj : b ≠ j) (nbw : b ≠ w) (nij : i ≠ j) (niw : i ≠ w) (njw : j ≠ w)
    (exa : G.Adj x a) (exb : G.Adj x b) (ewx : G.Adj w x) (eai : G.Adj a i) (eaj : G.Adj a j) (ewa : G.Adj w a) (ebi : G.Adj b i) (ebj : G.Adj b j) (ewb : G.Adj w b) (eij : G.Adj i j) (ewi : G.Adj w i)
    (nx : z ≠ x) (na : z ≠ a) (nb : z ≠ b) (ni : z ≠ i) (nj : z ≠ j) (nw : z ≠ w)
    (mx : sees G z x = 1) (mj : sees G z j = 1)
    (bnd : 4 ≤ sees G z x + sees G z a + sees G z b + sees G z i + sees G z j + sees G z w) : False := by
  let T : Finset V := {x,a,b,i,j,w}
  have c : T.card = 6 := by simp [T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw]
  have dx : 3 ≤ inside G T x := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,exa,exb,ewx.symm];omega
  have da : 4 ≤ inside G T a := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,exa.symm,eai,eaj,ewa.symm];omega
  have db : 4 ≤ inside G T b := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,exb.symm,ebi,ebj,ewb.symm];omega
  have di : 4 ≤ inside G T i := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,eai.symm,ebi.symm,eij,ewi.symm]
  have dj : 3 ≤ inside G T j := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,eaj.symm,ebj.symm,eij.symm];omega
  have dw : 4 ≤ inside G T w := by
    simp [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,ewx,ewa,ewb,ewi];omega
  apply core4 G p T z (by simp [T,nx,na,nb,ni,nj,nw]) (by omega)
  · simp [twice,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw] at *
    omega
  · simpa [-sum_boole,inside,T,nxa,nxb,nxi,nxj,nxw,nab,nai,naj,naw,nbi,nbj,nbw,nij,niw,njw,sees,Nat.add_assoc] using bnd
  intro t ht
  simp only [T,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
end Orbit
namespace Orbit
set_option synthInstance.maxSize 20000 in
set_option maxHeartbeats 5000000 in

lemma arithmeticTip : ∀ x a b i j u v w : Fin 2,
    (x.val + a.val + b.val + i.val + j.val + u.val + v.val + w.val ≤ 5 ∧
    2 ≤ w.val + a.val + i.val + j.val ∧
    2 ≤ b.val + u.val + x.val + v.val) →
    (u.val = 1 ∧ 4 ≤ x.val + a.val + b.val + i.val + j.val + u.val + v.val + w.val) ∨
    (v.val = 1 ∧ 4 ≤ x.val + a.val + b.val + i.val + j.val + v.val + w.val) ∨
    (x.val = 1 ∧ b.val = 1 ∧ 4 ≤ x.val + a.val + b.val + i.val + j.val + w.val) := by
  decide +kernel
set_option synthInstance.maxSize 20000 in
set_option maxHeartbeats 5000000 in

lemma arithmeticFull : ∀ x a b i j u v w f g h : Fin 2,
    (x.val + a.val + b.val + i.val + j.val + u.val + v.val + w.val + f.val + g.val + h.val ≤ 5 ∧
    2 ≤ j.val + a.val + g.val + u.val ∧
    2 ≤ w.val + a.val + i.val + j.val ∧
    2 ≤ j.val + b.val + h.val + v.val ∧
    2 ≤ w.val + x.val + a.val + u.val ∧
    2 ≤ w.val + b.val + i.val + j.val ∧
    2 ≤ w.val + x.val + b.val + v.val ∧
    2 ≤ u.val + v.val + f.val + x.val) →
    (j.val = 1 ∧ u.val = 1 ∧ v.val = 1 ∧ 4 ≤ x.val + a.val + b.val + i.val + j.val + u.val + v.val + w.val + f.val) ∨
    (x.val = 1 ∧ j.val = 1 ∧ 4 ≤ x.val + a.val + b.val + i.val + j.val + w.val) ∨
    (a.val = 1 ∧ b.val = 1 ∧ u.val = 1 ∧ v.val = 1 ∧ 4 ≤ x.val + a.val + b.val + u.val + v.val + w.val + f.val) ∨
    (j.val = 1 ∧ u.val = 1 ∧ f.val = 1 ∧ 4 ≤ x.val + a.val + b.val + i.val + j.val + u.val + w.val + f.val) ∨
    (j.val = 1 ∧ v.val = 1 ∧ f.val = 1 ∧ 4 ≤ x.val + a.val + b.val + i.val + j.val + v.val + w.val + f.val) ∨
    (j.val = 1 ∧ w.val = 1 ∧ a.val = 0 ∧ b.val = 0 ∧ i.val = 0) := by
  decide +kernel
set_option synthInstance.maxSize 20000 in
set_option maxHeartbeats 5000000 in

lemma arithmeticJoin : ∀ x a b i j u v w h : Fin 2,
    (x.val + a.val + b.val + i.val + j.val + u.val + v.val + w.val + h.val ≤ 5 ∧
    2 ≤ w.val + a.val + i.val + j.val ∧
    2 ≤ w.val + x.val + a.val + u.val ∧
    2 ≤ j.val + b.val + h.val + v.val ∧
    2 ≤ v.val + x.val + u.val + w.val) →
    (j.val = 1 ∧ v.val = 1 ∧ 4 ≤ x.val + a.val + b.val + i.val + j.val + u.val + v.val + w.val) ∨
    (h.val = 1 ∧ 4 ≤ x.val + a.val + b.val + i.val + j.val + u.val + v.val + w.val + h.val) ∨
    (x.val = 1 ∧ j.val = 1 ∧ 4 ≤ x.val + a.val + b.val + i.val + j.val + w.val) ∨
    (a.val = 1 ∧ b.val = 1 ∧ v.val = 1 ∧ 4 ≤ x.val + a.val + b.val + u.val + v.val + w.val) ∨
    (j.val = 1 ∧ u.val = 1 ∧ 4 ≤ x.val + a.val + b.val + i.val + j.val + u.val + w.val) ∨
    (i.val = 1 ∧ v.val = 1 ∧ 4 ≤ x.val + a.val + b.val + i.val + u.val + v.val + w.val) := by
  decide +kernel
set_option synthInstance.maxSize 20000 in
set_option maxHeartbeats 5000000 in

lemma arithmeticCross : ∀ x a b i j u v w h : Fin 2,
    (x.val + a.val + b.val + i.val + j.val + u.val + v.val + w.val + h.val ≤ 5 ∧
    2 ≤ j.val + b.val + h.val + v.val ∧
    2 ≤ w.val + a.val + i.val + j.val ∧
    2 ≤ v.val + x.val + h.val + b.val) →
    (v.val = 1 ∧ 4 ≤ x.val + a.val + b.val + i.val + j.val + v.val + w.val + h.val) ∨
    (h.val = 1 ∧ 4 ≤ x.val + a.val + b.val + i.val + j.val + w.val + h.val) ∨
    (x.val = 1 ∧ j.val = 1 ∧ 4 ≤ x.val + a.val + b.val + i.val + j.val + w.val) := by
  decide +kernel
end Orbit
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {i j h f g k : V} {J : Finset V}
set_option maxHeartbeats 4000000 in

lemma localTip (p : Ring.Side G A)
    (zo : z ∈ Jᶜ) (dz : inside G J z = 5)
    (nxa : x ≠ a) (nxb : x ≠ b) (nxi : x ≠ i) (nxj : x ≠ j) (nxu : x ≠ u) (nxv : x ≠ v) (nxw : x ≠ w) (nab : a ≠ b) (nai : a ≠ i) (naj : a ≠ j) (nau : a ≠ u) (nav : a ≠ v) (naw : a ≠ w) (nbi : b ≠ i) (nbj : b ≠ j) (nbu : b ≠ u) (nbv : b ≠ v) (nbw : b ≠ w) (nij : i ≠ j) (niu : i ≠ u) (niv : i ≠ v) (niw : i ≠ w) (nju : j ≠ u) (njv : j ≠ v) (njw : j ≠ w) (nuv : u ≠ v) (nuw : u ≠ w) (nvw : v ≠ w)
    (exa : G.Adj x a) (exb : G.Adj x b) (exu : G.Adj x u) (exv : G.Adj x v) (ewx : G.Adj w x) (eai : G.Adj a i) (eaj : G.Adj a j) (eau : G.Adj a u) (ewa : G.Adj w a) (ebi : G.Adj b i) (ebj : G.Adj b j) (ebv : G.Adj b v) (eij : G.Adj i j) (ewi : G.Adj w i) (ewj : G.Adj w j) (euv : G.Adj u v) (ewv : G.Adj w v)
    (jx : x ∈ J) (ja : a ∈ J) (jb : b ∈ J) (ji : i ∈ J) (jj : j ∈ J) (ju : u ∈ J) (jv : v ∈ J) (jw : w ∈ J)
    (hwaij : 2 ≤ sees G z w + sees G z a + sees G z i + sees G z j)
    (hbuxv : 2 ≤ sees G z b + sees G z u + sees G z x + sees G z v) : False := by
  have sub : ({x,a,b,i,j,u,v,w} : Finset V) ⊆ J := insert_subset jx (insert_subset ja (insert_subset jb (insert_subset ji (insert_subset jj (insert_subset ju (insert_subset jv (singleton_subset_iff.mpr jw)))))))
  have c := (inside_mono G sub z).trans dz.le
  have lim : sees G z x + sees G z a + sees G z b + sees G z i + sees G z j + sees G z u + sees G z v + sees G z w ≤ 5 := by
    simpa [-sum_boole,inside,sees,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nab,nai,naj,nau,nav,naw,nbi,nbj,nbu,nbv,nbw,nij,niu,niv,niw,nju,njv,njw,nuv,nuw,nvw,Nat.add_assoc] using c
  have k := arithmeticTip ⟨sees G z x,Nat.lt_succ_of_le (sees_le G z x)⟩ ⟨sees G z a,Nat.lt_succ_of_le (sees_le G z a)⟩ ⟨sees G z b,Nat.lt_succ_of_le (sees_le G z b)⟩ ⟨sees G z i,Nat.lt_succ_of_le (sees_le G z i)⟩ ⟨sees G z j,Nat.lt_succ_of_le (sees_le G z j)⟩ ⟨sees G z u,Nat.lt_succ_of_le (sees_le G z u)⟩ ⟨sees G z v,Nat.lt_succ_of_le (sees_le G z v)⟩ ⟨sees G z w,Nat.lt_succ_of_le (sees_le G z w)⟩ ⟨lim,hwaij,hbuxv⟩
  have out : ∀ t ∈ J, z ≠ t := fun t ht h => mem_compl.mp zo (h.symm ▸ ht)
  rcases k with k|k|k
  · obtain ⟨ru,last⟩ := k
    exact certTip0 G p nxa nxb nxi nxj nxu nxv nxw nab nai naj nau nav naw nbi nbj nbu nbv nbw nij niu niv niw nju njv njw nuv nuw nvw exa exb exu exv ewx eai eaj eau ewa ebi ebj ebv eij ewi ewj euv ewv (out x jx) (out a ja) (out b jb) (out i ji) (out j jj) (out u ju) (out v jv) (out w jw) ru last
  · obtain ⟨rv,last⟩ := k
    exact certTip1 G p nxa nxb nxi nxj nxv nxw nab nai naj nav naw nbi nbj nbv nbw nij niv niw njv njw nvw exa exb exv ewx eai eaj ewa ebi ebj ebv eij ewi ewj ewv (out x jx) (out a ja) (out b jb) (out i ji) (out j jj) (out v jv) (out w jw) rv last
  · obtain ⟨rx,rb,last⟩ := k
    exact certTip2 G p nxa nxb nxi nxj nxw nab nai naj naw nbi nbj nbw nij niw njw exa exb ewx eai eaj ewa ebi ebj eij ewi ewj (out x jx) (out a ja) (out b jb) (out i ji) (out j jj) (out w jw) rx rb last
set_option maxHeartbeats 4000000 in

lemma localFull (p : Ring.Side G A)
    (zo : z ∈ Jᶜ) (dz : inside G J z = 5)
    (nxa : x ≠ a) (nxb : x ≠ b) (nxi : x ≠ i) (nxj : x ≠ j) (nxu : x ≠ u) (nxv : x ≠ v) (nxw : x ≠ w) (nxf : x ≠ f) (nxg : x ≠ g) (nxh : x ≠ h) (nab : a ≠ b) (nai : a ≠ i) (naj : a ≠ j) (nau : a ≠ u) (nav : a ≠ v) (naw : a ≠ w) (naf : a ≠ f) (nag : a ≠ g) (nah : a ≠ h) (nbi : b ≠ i) (nbj : b ≠ j) (nbu : b ≠ u) (nbv : b ≠ v) (nbw : b ≠ w) (nbf : b ≠ f) (nbg : b ≠ g) (nbh : b ≠ h) (nij : i ≠ j) (niu : i ≠ u) (niv : i ≠ v) (niw : i ≠ w) (nif : i ≠ f) (nig : i ≠ g) (nih : i ≠ h) (nju : j ≠ u) (njv : j ≠ v) (njw : j ≠ w) (njf : j ≠ f) (njg : j ≠ g) (njh : j ≠ h) (nuv : u ≠ v) (nuw : u ≠ w) (nuf : u ≠ f) (nug : u ≠ g) (nuh : u ≠ h) (nvw : v ≠ w) (nvf : v ≠ f) (nvg : v ≠ g) (nvh : v ≠ h) (nwf : w ≠ f) (nwg : w ≠ g) (nwh : w ≠ h) (nfg : f ≠ g) (nfh : f ≠ h) (ngh : g ≠ h)
    (exa : G.Adj x a) (exb : G.Adj x b) (exu : G.Adj x u) (exv : G.Adj x v) (ewx : G.Adj w x) (efx : G.Adj f x) (eai : G.Adj a i) (eaj : G.Adj a j) (eau : G.Adj a u) (ewa : G.Adj w a) (ebi : G.Adj b i) (ebj : G.Adj b j) (ebv : G.Adj b v) (ewb : G.Adj w b) (eij : G.Adj i j) (ewi : G.Adj w i) (efu : G.Adj f u) (efv : G.Adj f v) (ewf : G.Adj w f)
    (jx : x ∈ J) (ja : a ∈ J) (jb : b ∈ J) (ji : i ∈ J) (jj : j ∈ J) (ju : u ∈ J) (jv : v ∈ J) (jw : w ∈ J) (jf : f ∈ J) (jg : g ∈ J) (jh : h ∈ J)
    (wheel : (sees G z j = 1 → sees G z w = 1 → sees G z a = 0 → sees G z b = 0 → sees G z i = 0 → False))
    (hjagu : 2 ≤ sees G z j + sees G z a + sees G z g + sees G z u)
    (hwaij : 2 ≤ sees G z w + sees G z a + sees G z i + sees G z j)
    (hjbhv : 2 ≤ sees G z j + sees G z b + sees G z h + sees G z v)
    (hwxau : 2 ≤ sees G z w + sees G z x + sees G z a + sees G z u)
    (hwbij : 2 ≤ sees G z w + sees G z b + sees G z i + sees G z j)
    (hwxbv : 2 ≤ sees G z w + sees G z x + sees G z b + sees G z v)
    (huvfx : 2 ≤ sees G z u + sees G z v + sees G z f + sees G z x) : False := by
  have sub : ({x,a,b,i,j,u,v,w,f,g,h} : Finset V) ⊆ J := insert_subset jx (insert_subset ja (insert_subset jb (insert_subset ji (insert_subset jj (insert_subset ju (insert_subset jv (insert_subset jw (insert_subset jf (insert_subset jg (singleton_subset_iff.mpr jh))))))))))
  have c := (inside_mono G sub z).trans dz.le
  have lim : sees G z x + sees G z a + sees G z b + sees G z i + sees G z j + sees G z u + sees G z v + sees G z w + sees G z f + sees G z g + sees G z h ≤ 5 := by
    simpa [-sum_boole,inside,sees,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxf,nxg,nxh,nab,nai,naj,nau,nav,naw,naf,nag,nah,nbi,nbj,nbu,nbv,nbw,nbf,nbg,nbh,nij,niu,niv,niw,nif,nig,nih,nju,njv,njw,njf,njg,njh,nuv,nuw,nuf,nug,nuh,nvw,nvf,nvg,nvh,nwf,nwg,nwh,nfg,nfh,ngh,Nat.add_assoc] using c
  have k := arithmeticFull ⟨sees G z x,Nat.lt_succ_of_le (sees_le G z x)⟩ ⟨sees G z a,Nat.lt_succ_of_le (sees_le G z a)⟩ ⟨sees G z b,Nat.lt_succ_of_le (sees_le G z b)⟩ ⟨sees G z i,Nat.lt_succ_of_le (sees_le G z i)⟩ ⟨sees G z j,Nat.lt_succ_of_le (sees_le G z j)⟩ ⟨sees G z u,Nat.lt_succ_of_le (sees_le G z u)⟩ ⟨sees G z v,Nat.lt_succ_of_le (sees_le G z v)⟩ ⟨sees G z w,Nat.lt_succ_of_le (sees_le G z w)⟩ ⟨sees G z f,Nat.lt_succ_of_le (sees_le G z f)⟩ ⟨sees G z g,Nat.lt_succ_of_le (sees_le G z g)⟩ ⟨sees G z h,Nat.lt_succ_of_le (sees_le G z h)⟩ ⟨lim,hjagu,hwaij,hjbhv,hwxau,hwbij,hwxbv,huvfx⟩
  have out : ∀ t ∈ J, z ≠ t := fun t ht h => mem_compl.mp zo (h.symm ▸ ht)
  rcases k with k|k|k|k|k|k
  · obtain ⟨rj,ru,rv,last⟩ := k
    exact certFull0 G p nxa nxb nxi nxj nxu nxv nxw nxf nab nai naj nau nav naw naf nbi nbj nbu nbv nbw nbf nij niu niv niw nif nju njv njw njf nuv nuw nuf nvw nvf nwf exa exb exu exv ewx efx eai eaj eau ewa ebi ebj ebv ewb eij ewi efu efv ewf (out x jx) (out a ja) (out b jb) (out i ji) (out j jj) (out u ju) (out v jv) (out w jw) (out f jf) rj ru rv last
  · obtain ⟨rx,rj,last⟩ := k
    exact certFull1 G p nxa nxb nxi nxj nxw nab nai naj naw nbi nbj nbw nij niw njw exa exb ewx eai eaj ewa ebi ebj ewb eij ewi (out x jx) (out a ja) (out b jb) (out i ji) (out j jj) (out w jw) rx rj last
  · obtain ⟨ra,rb,ru,rv,last⟩ := k
    exact certFull2 G p nxa nxb nxu nxv nxw nxf nab nau nav naw naf nbu nbv nbw nbf nuv nuw nuf nvw nvf nwf exa exb exu exv ewx efx eau ewa ebv ewb efu efv ewf (out x jx) (out a ja) (out b jb) (out u ju) (out v jv) (out w jw) (out f jf) ra rb ru rv last
  · obtain ⟨rj,ru,rf,last⟩ := k
    exact certFull3 G p nxa nxb nxi nxj nxu nxw nxf nab nai naj nau naw naf nbi nbj nbu nbw nbf nij niu niw nif nju njw njf nuw nuf nwf exa exb exu ewx efx eai eaj eau ewa ebi ebj ewb eij ewi efu ewf (out x jx) (out a ja) (out b jb) (out i ji) (out j jj) (out u ju) (out w jw) (out f jf) rj ru rf last
  · obtain ⟨rj,rv,rf,last⟩ := k
    exact certFull4 G p nxa nxb nxi nxj nxv nxw nxf nab nai naj nav naw naf nbi nbj nbv nbw nbf nij niv niw nif njv njw njf nvw nvf nwf exa exb exv ewx efx eai eaj ewa ebi ebj ebv ewb eij ewi efv ewf (out x jx) (out a ja) (out b jb) (out i ji) (out j jj) (out v jv) (out w jw) (out f jf) rj rv rf last
  obtain ⟨r,s,t,d,e⟩ := k
  exact wheel r s t d e
set_option maxHeartbeats 4000000 in

lemma localJoin (p : Ring.Side G A)
    (zo : z ∈ Jᶜ) (dz : inside G J z = 5)
    (nxa : x ≠ a) (nxb : x ≠ b) (nxi : x ≠ i) (nxj : x ≠ j) (nxu : x ≠ u) (nxv : x ≠ v) (nxw : x ≠ w) (nxh : x ≠ h) (nab : a ≠ b) (nai : a ≠ i) (naj : a ≠ j) (nau : a ≠ u) (nav : a ≠ v) (naw : a ≠ w) (nah : a ≠ h) (nbi : b ≠ i) (nbj : b ≠ j) (nbu : b ≠ u) (nbv : b ≠ v) (nbw : b ≠ w) (nbh : b ≠ h) (nij : i ≠ j) (niu : i ≠ u) (niv : i ≠ v) (niw : i ≠ w) (nih : i ≠ h) (nju : j ≠ u) (njv : j ≠ v) (njw : j ≠ w) (njh : j ≠ h) (nuv : u ≠ v) (nuw : u ≠ w) (nuh : u ≠ h) (nvw : v ≠ w) (nvh : v ≠ h) (nwh : w ≠ h)
    (exa : G.Adj x a) (exb : G.Adj x b) (exu : G.Adj x u) (exv : G.Adj x v) (ewx : G.Adj w x) (eai : G.Adj a i) (eaj : G.Adj a j) (eau : G.Adj a u) (ewa : G.Adj w a) (ebi : G.Adj b i) (ebj : G.Adj b j) (ebv : G.Adj b v) (ewb : G.Adj w b) (ehb : G.Adj h b) (eij : G.Adj i j) (ewi : G.Adj w i) (ehj : G.Adj h j) (euv : G.Adj u v) (ewu : G.Adj w u) (ehv : G.Adj h v)
    (jx : x ∈ J) (ja : a ∈ J) (jb : b ∈ J) (ji : i ∈ J) (jj : j ∈ J) (ju : u ∈ J) (jv : v ∈ J) (jw : w ∈ J) (jh : h ∈ J)
    (hwaij : 2 ≤ sees G z w + sees G z a + sees G z i + sees G z j)
    (hwxau : 2 ≤ sees G z w + sees G z x + sees G z a + sees G z u)
    (hjbhv : 2 ≤ sees G z j + sees G z b + sees G z h + sees G z v)
    (hvxuw : 2 ≤ sees G z v + sees G z x + sees G z u + sees G z w) : False := by
  have sub : ({x,a,b,i,j,u,v,w,h} : Finset V) ⊆ J := insert_subset jx (insert_subset ja (insert_subset jb (insert_subset ji (insert_subset jj (insert_subset ju (insert_subset jv (insert_subset jw (singleton_subset_iff.mpr jh))))))))
  have c := (inside_mono G sub z).trans dz.le
  have lim : sees G z x + sees G z a + sees G z b + sees G z i + sees G z j + sees G z u + sees G z v + sees G z w + sees G z h ≤ 5 := by
    simpa [-sum_boole,inside,sees,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxh,nab,nai,naj,nau,nav,naw,nah,nbi,nbj,nbu,nbv,nbw,nbh,nij,niu,niv,niw,nih,nju,njv,njw,njh,nuv,nuw,nuh,nvw,nvh,nwh,Nat.add_assoc] using c
  have k := arithmeticJoin ⟨sees G z x,Nat.lt_succ_of_le (sees_le G z x)⟩ ⟨sees G z a,Nat.lt_succ_of_le (sees_le G z a)⟩ ⟨sees G z b,Nat.lt_succ_of_le (sees_le G z b)⟩ ⟨sees G z i,Nat.lt_succ_of_le (sees_le G z i)⟩ ⟨sees G z j,Nat.lt_succ_of_le (sees_le G z j)⟩ ⟨sees G z u,Nat.lt_succ_of_le (sees_le G z u)⟩ ⟨sees G z v,Nat.lt_succ_of_le (sees_le G z v)⟩ ⟨sees G z w,Nat.lt_succ_of_le (sees_le G z w)⟩ ⟨sees G z h,Nat.lt_succ_of_le (sees_le G z h)⟩ ⟨lim,hwaij,hwxau,hjbhv,hvxuw⟩
  have out : ∀ t ∈ J, z ≠ t := fun t ht h => mem_compl.mp zo (h.symm ▸ ht)
  rcases k with k|k|k|k|k|k
  · obtain ⟨rj,rv,last⟩ := k
    exact certJoin0 G p nxa nxb nxi nxj nxu nxv nxw nab nai naj nau nav naw nbi nbj nbu nbv nbw nij niu niv niw nju njv njw nuv nuw nvw exa exb exu exv ewx eai eaj eau ewa ebi ebj ebv ewb eij ewi euv ewu (out x jx) (out a ja) (out b jb) (out i ji) (out j jj) (out u ju) (out v jv) (out w jw) rj rv last
  · obtain ⟨rh,last⟩ := k
    exact certJoin1 G p nxa nxb nxi nxj nxu nxv nxw nxh nab nai naj nau nav naw nah nbi nbj nbu nbv nbw nbh nij niu niv niw nih nju njv njw njh nuv nuw nuh nvw nvh nwh exa exb exu exv ewx eai eaj eau ewa ebi ebj ebv ewb ehb eij ewi ehj euv ewu ehv (out x jx) (out a ja) (out b jb) (out i ji) (out j jj) (out u ju) (out v jv) (out w jw) (out h jh) rh last
  · obtain ⟨rx,rj,last⟩ := k
    exact certJoin2 G p nxa nxb nxi nxj nxw nab nai naj naw nbi nbj nbw nij niw njw exa exb ewx eai eaj ewa ebi ebj ewb eij ewi (out x jx) (out a ja) (out b jb) (out i ji) (out j jj) (out w jw) rx rj last
  · obtain ⟨ra,rb,rv,last⟩ := k
    exact certJoin3 G p nxa nxb nxu nxv nxw nab nau nav naw nbu nbv nbw nuv nuw nvw exa exb exu exv ewx eau ewa ebv ewb euv ewu (out x jx) (out a ja) (out b jb) (out u ju) (out v jv) (out w jw) ra rb rv last
  · obtain ⟨rj,ru,last⟩ := k
    exact certJoin4 G p nxa nxb nxi nxj nxu nxw nab nai naj nau naw nbi nbj nbu nbw nij niu niw nju njw nuw exa exb exu ewx eai eaj eau ewa ebi ebj ewb eij ewi ewu (out x jx) (out a ja) (out b jb) (out i ji) (out j jj) (out u ju) (out w jw) rj ru last
  · obtain ⟨ri,rv,last⟩ := k
    exact certJoin5 G p nxa nxb nxi nxu nxv nxw nab nai nau nav naw nbi nbu nbv nbw niu niv niw nuv nuw nvw exa exb exu exv ewx eai eau ewa ebi ebv ewb ewi euv ewu (out x jx) (out a ja) (out b jb) (out i ji) (out u ju) (out v jv) (out w jw) ri rv last
set_option maxHeartbeats 4000000 in

lemma localCross (p : Ring.Side G A)
    (zo : z ∈ Jᶜ) (dz : inside G J z = 5)
    (nxa : x ≠ a) (nxb : x ≠ b) (nxi : x ≠ i) (nxj : x ≠ j) (nxu : x ≠ u) (nxv : x ≠ v) (nxw : x ≠ w) (nxh : x ≠ h) (nab : a ≠ b) (nai : a ≠ i) (naj : a ≠ j) (nau : a ≠ u) (nav : a ≠ v) (naw : a ≠ w) (nah : a ≠ h) (nbi : b ≠ i) (nbj : b ≠ j) (nbu : b ≠ u) (nbv : b ≠ v) (nbw : b ≠ w) (nbh : b ≠ h) (nij : i ≠ j) (niu : i ≠ u) (niv : i ≠ v) (niw : i ≠ w) (nih : i ≠ h) (nju : j ≠ u) (njv : j ≠ v) (njw : j ≠ w) (njh : j ≠ h) (nuv : u ≠ v) (nuw : u ≠ w) (nuh : u ≠ h) (nvw : v ≠ w) (nvh : v ≠ h) (nwh : w ≠ h)
    (exa : G.Adj x a) (exb : G.Adj x b) (_exu : G.Adj x u) (exv : G.Adj x v) (ewx : G.Adj w x) (exh : G.Adj x h) (eai : G.Adj a i) (eaj : G.Adj a j) (_eau : G.Adj a u) (ewa : G.Adj w a) (ebi : G.Adj b i) (ebj : G.Adj b j) (ebv : G.Adj b v) (ewb : G.Adj w b) (ehb : G.Adj h b) (eij : G.Adj i j) (ewi : G.Adj w i) (ehj : G.Adj h j) (_ewu : G.Adj w u) (ehv : G.Adj h v)
    (jx : x ∈ J) (ja : a ∈ J) (jb : b ∈ J) (ji : i ∈ J) (jj : j ∈ J) (ju : u ∈ J) (jv : v ∈ J) (jw : w ∈ J) (jh : h ∈ J)
    (hjbhv : 2 ≤ sees G z j + sees G z b + sees G z h + sees G z v)
    (hwaij : 2 ≤ sees G z w + sees G z a + sees G z i + sees G z j)
    (hvxhb : 2 ≤ sees G z v + sees G z x + sees G z h + sees G z b) : False := by
  have sub : ({x,a,b,i,j,u,v,w,h} : Finset V) ⊆ J := insert_subset jx (insert_subset ja (insert_subset jb (insert_subset ji (insert_subset jj (insert_subset ju (insert_subset jv (insert_subset jw (singleton_subset_iff.mpr jh))))))))
  have c := (inside_mono G sub z).trans dz.le
  have lim : sees G z x + sees G z a + sees G z b + sees G z i + sees G z j + sees G z u + sees G z v + sees G z w + sees G z h ≤ 5 := by
    simpa [-sum_boole,inside,sees,nxa,nxb,nxi,nxj,nxu,nxv,nxw,nxh,nab,nai,naj,nau,nav,naw,nah,nbi,nbj,nbu,nbv,nbw,nbh,nij,niu,niv,niw,nih,nju,njv,njw,njh,nuv,nuw,nuh,nvw,nvh,nwh,Nat.add_assoc] using c
  have k := arithmeticCross ⟨sees G z x,Nat.lt_succ_of_le (sees_le G z x)⟩ ⟨sees G z a,Nat.lt_succ_of_le (sees_le G z a)⟩ ⟨sees G z b,Nat.lt_succ_of_le (sees_le G z b)⟩ ⟨sees G z i,Nat.lt_succ_of_le (sees_le G z i)⟩ ⟨sees G z j,Nat.lt_succ_of_le (sees_le G z j)⟩ ⟨sees G z u,Nat.lt_succ_of_le (sees_le G z u)⟩ ⟨sees G z v,Nat.lt_succ_of_le (sees_le G z v)⟩ ⟨sees G z w,Nat.lt_succ_of_le (sees_le G z w)⟩ ⟨sees G z h,Nat.lt_succ_of_le (sees_le G z h)⟩ ⟨lim,hjbhv,hwaij,hvxhb⟩
  have out : ∀ t ∈ J, z ≠ t := fun t ht h => mem_compl.mp zo (h.symm ▸ ht)
  rcases k with k|k|k
  · obtain ⟨rv,last⟩ := k
    exact certCross0 G p nxa nxb nxi nxj nxv nxw nxh nab nai naj nav naw nah nbi nbj nbv nbw nbh nij niv niw nih njv njw njh nvw nvh nwh exa exb exv ewx exh eai eaj ewa ebi ebj ebv ewb ehb eij ewi ehj ehv (out x jx) (out a ja) (out b jb) (out i ji) (out j jj) (out v jv) (out w jw) (out h jh) rv last
  · obtain ⟨rh,last⟩ := k
    exact certCross1 G p nxa nxb nxi nxj nxw nxh nab nai naj naw nah nbi nbj nbw nbh nij niw nih njw njh nwh exa exb ewx exh eai eaj ewa ebi ebj ewb ehb eij ewi ehj (out x jx) (out a ja) (out b jb) (out i ji) (out j jj) (out w jw) (out h jh) rh last
  · obtain ⟨rx,rj,last⟩ := k
    exact certCross2 G p nxa nxb nxi nxj nxw nab nai naj naw nbi nbj nbw nij niw njw exa exb ewx eai eaj ewa ebi ebj ewb eij ewi (out x jx) (out a ja) (out b jb) (out i ji) (out j jj) (out w jw) rx rj last
end Orbit
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {i j h f g k : V} {J : Finset V}
namespace Scene
variable {G}

lemma runTip (q : Scene G A H F D U J a b i j x u v w) (zo : z ∈ Jᶜ) (dz : inside G J z = 5)
    (wa : G.Adj w a)
    (wi : G.Adj w i)
    (wj : G.Adj w j)
    (uv : G.Adj u v)
    (wv : G.Adj w v)
    (hwaij : 2 ≤ sees G z w + sees G z a + sees G z i + sees G z j)
    (hbuxv : 2 ≤ sees G z b + sees G z u + sees G z x + sees G z v) : False := by
  exact localTip G q.p zo dz
    q.toFrame.xa.ne q.toFrame.xb.ne (fun t => (mem_sdiff.mp q.xo).2 (t.symm ▸ q.toDiamond.id)) (fun t => (mem_sdiff.mp q.xo).2 (t.symm ▸ q.toDiamond.jd)) q.xu.ne q.xv.ne q.wx.ne.symm
    q.diff q.ai.ne q.aj.ne q.au.ne (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.ad (t.symm ▸ q.vf)) wa.ne.symm
    q.bi.ne q.bj.ne (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.bd (t.symm ▸ q.uf)) q.bv.ne (fun t => q.wo (t ▸ (q.toFrame.dsub q.toDiamond.bd)))
    q.ij.ne (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.id (t.symm ▸ q.uf)) (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.id (t.symm ▸ q.vf)) wi.ne.symm
    (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.jd (t.symm ▸ q.uf)) (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.jd (t.symm ▸ q.vf)) wj.ne.symm
    uv.ne (fun t => q.wo (t ▸ (q.toFrame.fsub q.uf)))
    wv.ne.symm
    q.toFrame.xa q.toFrame.xb q.xu q.xv q.wx q.ai q.aj q.au wa q.bi q.bj q.bv q.ij wi wj uv wv
    (q.up (q.toFrame.xin)) (q.up (q.toFrame.dsub q.toDiamond.ad)) (q.up (q.toFrame.dsub q.toDiamond.bd)) (q.up (q.toFrame.dsub q.toDiamond.id)) (q.up (q.toFrame.dsub q.toDiamond.jd)) (q.up (q.toFrame.fsub q.uf)) (q.up (q.toFrame.fsub q.vf)) (mem_filter.mp q.wr).1
    hwaij hbuxv

lemma runFull (q : Scene G A H F D U J a b i j x u v w) (zo : z ∈ Jᶜ) (dz : inside G J z = 5)
    (fF : f ∈ F)
    (gF : g ∈ F)
    (hF : h ∈ F)
    (fx : G.Adj f x)
    (wa : G.Adj w a)
    (wb : G.Adj w b)
    (wi : G.Adj w i)
    (fu : G.Adj f u)
    (fv : G.Adj f v)
    (wf : G.Adj w f)
    (nug : u ≠ g)
    (nuh : u ≠ h)
    (nvg : v ≠ g)
    (nvh : v ≠ h)
    (nfg : f ≠ g)
    (nfh : f ≠ h)
    (ngh : g ≠ h)
    (wheel : (sees G z j = 1 → sees G z w = 1 → sees G z a = 0 → sees G z b = 0 → sees G z i = 0 → False))
    (hjagu : 2 ≤ sees G z j + sees G z a + sees G z g + sees G z u)
    (hwaij : 2 ≤ sees G z w + sees G z a + sees G z i + sees G z j)
    (hjbhv : 2 ≤ sees G z j + sees G z b + sees G z h + sees G z v)
    (hwxau : 2 ≤ sees G z w + sees G z x + sees G z a + sees G z u)
    (hwbij : 2 ≤ sees G z w + sees G z b + sees G z i + sees G z j)
    (hwxbv : 2 ≤ sees G z w + sees G z x + sees G z b + sees G z v)
    (huvfx : 2 ≤ sees G z u + sees G z v + sees G z f + sees G z x) : False := by
  exact localFull G q.p zo dz
    q.toFrame.xa.ne q.toFrame.xb.ne (fun t => (mem_sdiff.mp q.xo).2 (t.symm ▸ q.toDiamond.id)) (fun t => (mem_sdiff.mp q.xo).2 (t.symm ▸ q.toDiamond.jd)) q.xu.ne q.xv.ne q.wx.ne.symm fx.ne.symm (fun t => q.toDiamond.new q.xo (mem_union_right _ (t.symm ▸ gF))) (fun t => q.toDiamond.new q.xo (mem_union_right _ (t.symm ▸ hF)))
    q.diff q.ai.ne q.aj.ne q.au.ne (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.ad (t.symm ▸ q.vf)) wa.ne.symm (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.ad (t.symm ▸ fF)) (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.ad (t.symm ▸ gF)) (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.ad (t.symm ▸ hF))
    q.bi.ne q.bj.ne (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.bd (t.symm ▸ q.uf)) q.bv.ne wb.ne.symm (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.bd (t.symm ▸ fF)) (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.bd (t.symm ▸ gF)) (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.bd (t.symm ▸ hF))
    q.ij.ne (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.id (t.symm ▸ q.uf)) (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.id (t.symm ▸ q.vf)) wi.ne.symm (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.id (t.symm ▸ fF)) (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.id (t.symm ▸ gF)) (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.id (t.symm ▸ hF))
    (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.jd (t.symm ▸ q.uf)) (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.jd (t.symm ▸ q.vf)) (fun t => q.wo (t ▸ (q.toFrame.dsub q.toDiamond.jd))) (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.jd (t.symm ▸ fF)) (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.jd (t.symm ▸ gF)) (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.jd (t.symm ▸ hF))
    q.toFrame.uv (fun t => q.wo (t ▸ (q.toFrame.fsub q.uf))) fu.ne.symm nug nuh
    (fun t => q.wo (t ▸ (q.toFrame.fsub q.vf))) fv.ne.symm nvg nvh
    wf.ne (fun t => q.wn (t.symm ▸ gF)) (fun t => q.wn (t.symm ▸ hF))
    nfg nfh
    ngh
    q.toFrame.xa q.toFrame.xb q.xu q.xv q.wx fx q.ai q.aj q.au wa q.bi q.bj q.bv wb q.ij wi fu fv wf
    (q.up (q.toFrame.xin)) (q.up (q.toFrame.dsub q.toDiamond.ad)) (q.up (q.toFrame.dsub q.toDiamond.bd)) (q.up (q.toFrame.dsub q.toDiamond.id)) (q.up (q.toFrame.dsub q.toDiamond.jd)) (q.up (q.toFrame.fsub q.uf)) (q.up (q.toFrame.fsub q.vf)) (mem_filter.mp q.wr).1 (q.up (q.toFrame.fsub fF)) (q.up (q.toFrame.fsub gF)) (q.up (q.toFrame.fsub hF))
    wheel hjagu hwaij hjbhv hwxau hwbij hwxbv huvfx

lemma runJoin (q : Scene G A H F D U J a b i j x u v w) (zo : z ∈ Jᶜ) (dz : inside G J z = 5)
    (hF : h ∈ F)
    (wa : G.Adj w a)
    (wb : G.Adj w b)
    (hb : G.Adj h b)
    (wi : G.Adj w i)
    (hj : G.Adj h j)
    (uv : G.Adj u v)
    (wu : G.Adj w u)
    (hv : G.Adj h v)
    (nuh : u ≠ h)
    (hwaij : 2 ≤ sees G z w + sees G z a + sees G z i + sees G z j)
    (hwxau : 2 ≤ sees G z w + sees G z x + sees G z a + sees G z u)
    (hjbhv : 2 ≤ sees G z j + sees G z b + sees G z h + sees G z v)
    (hvxuw : 2 ≤ sees G z v + sees G z x + sees G z u + sees G z w) : False := by
  exact localJoin G q.p zo dz
    q.toFrame.xa.ne q.toFrame.xb.ne (fun t => (mem_sdiff.mp q.xo).2 (t.symm ▸ q.toDiamond.id)) (fun t => (mem_sdiff.mp q.xo).2 (t.symm ▸ q.toDiamond.jd)) q.xu.ne q.xv.ne q.wx.ne.symm (fun t => q.toDiamond.new q.xo (mem_union_right _ (t.symm ▸ hF)))
    q.diff q.ai.ne q.aj.ne q.au.ne (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.ad (t.symm ▸ q.vf)) wa.ne.symm (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.ad (t.symm ▸ hF))
    q.bi.ne q.bj.ne (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.bd (t.symm ▸ q.uf)) q.bv.ne wb.ne.symm hb.ne.symm
    q.ij.ne (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.id (t.symm ▸ q.uf)) (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.id (t.symm ▸ q.vf)) wi.ne.symm (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.id (t.symm ▸ hF))
    (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.jd (t.symm ▸ q.uf)) (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.jd (t.symm ▸ q.vf)) (fun t => q.wo (t ▸ (q.toFrame.dsub q.toDiamond.jd))) hj.ne.symm
    uv.ne wu.ne.symm nuh
    (fun t => q.wo (t ▸ (q.toFrame.fsub q.vf))) hv.ne.symm
    (fun t => q.wn (t.symm ▸ hF))
    q.toFrame.xa q.toFrame.xb q.xu q.xv q.wx q.ai q.aj q.au wa q.bi q.bj q.bv wb hb q.ij wi hj uv wu hv
    (q.up (q.toFrame.xin)) (q.up (q.toFrame.dsub q.toDiamond.ad)) (q.up (q.toFrame.dsub q.toDiamond.bd)) (q.up (q.toFrame.dsub q.toDiamond.id)) (q.up (q.toFrame.dsub q.toDiamond.jd)) (q.up (q.toFrame.fsub q.uf)) (q.up (q.toFrame.fsub q.vf)) (mem_filter.mp q.wr).1 (q.up (q.toFrame.fsub hF))
    hwaij hwxau hjbhv hvxuw

lemma runCross (q : Scene G A H F D U J a b i j x u v w) (zo : z ∈ Jᶜ) (dz : inside G J z = 5)
    (hF : h ∈ F)
    (xh : G.Adj x h)
    (wa : G.Adj w a)
    (wb : G.Adj w b)
    (hb : G.Adj h b)
    (wi : G.Adj w i)
    (hj : G.Adj h j)
    (wu : G.Adj w u)
    (hv : G.Adj h v)
    (nuh : u ≠ h)
    (hjbhv : 2 ≤ sees G z j + sees G z b + sees G z h + sees G z v)
    (hwaij : 2 ≤ sees G z w + sees G z a + sees G z i + sees G z j)
    (hvxhb : 2 ≤ sees G z v + sees G z x + sees G z h + sees G z b) : False := by
  exact localCross G q.p zo dz
    q.toFrame.xa.ne q.toFrame.xb.ne (fun t => (mem_sdiff.mp q.xo).2 (t.symm ▸ q.toDiamond.id)) (fun t => (mem_sdiff.mp q.xo).2 (t.symm ▸ q.toDiamond.jd)) q.xu.ne q.xv.ne q.wx.ne.symm xh.ne
    q.diff q.ai.ne q.aj.ne q.au.ne (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.ad (t.symm ▸ q.vf)) wa.ne.symm (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.ad (t.symm ▸ hF))
    q.bi.ne q.bj.ne (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.bd (t.symm ▸ q.uf)) q.bv.ne wb.ne.symm hb.ne.symm
    q.ij.ne (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.id (t.symm ▸ q.uf)) (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.id (t.symm ▸ q.vf)) wi.ne.symm (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.id (t.symm ▸ hF))
    (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.jd (t.symm ▸ q.uf)) (fun t => disjoint_left.mp q.toDiamond.df q.toDiamond.jd (t.symm ▸ q.vf)) (fun t => q.wo (t ▸ (q.toFrame.dsub q.toDiamond.jd))) hj.ne.symm
    q.toFrame.uv wu.ne.symm nuh
    (fun t => q.wo (t ▸ (q.toFrame.fsub q.vf))) hv.ne.symm
    (fun t => q.wn (t.symm ▸ hF))
    q.toFrame.xa q.toFrame.xb q.xu q.xv q.wx xh q.ai q.aj q.au wa q.bi q.bj q.bv wb hb q.ij wi hj wu hv
    (q.up (q.toFrame.xin)) (q.up (q.toFrame.dsub q.toDiamond.ad)) (q.up (q.toFrame.dsub q.toDiamond.bd)) (q.up (q.toFrame.dsub q.toDiamond.id)) (q.up (q.toFrame.dsub q.toDiamond.jd)) (q.up (q.toFrame.fsub q.uf)) (q.up (q.toFrame.fsub q.vf)) (mem_filter.mp q.wr).1 (q.up (q.toFrame.fsub hF))
    hjbhv hwaij hvxhb
end Scene
end Orbit
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {i j h f g k : V} {J : Finset V}
namespace Scene
variable {G}

lemma tip (q : Scene G A H F D U J a b i j x u v w) (wb : ¬G.Adj w b) : False := by
  have c := level_cover G q.p.eight q.p.b q.first q.outW q.markW.le
  have wi := (c _ q.toFrame.flip.al _ q.toFrame.il q.bi).resolve_left wb
  have wj := (c _ q.toFrame.flip.al _ q.toFrame.rev.il q.bj).resolve_left wb
  have wv := (c _ q.toFrame.flip.al _ q.toFrame.flip.ul q.bv).resolve_left wb
  have wa : G.Adj w a := by
    by_contra no
    have wu := (c _ q.toFrame.al _ q.toFrame.ul q.au).resolve_left no
    exact q.toFrame.uv (adjacent_unique G q.wc q.uf q.vf wu wv)
  obtain ⟨z,zo,dz,_⟩ := q.extend
  obtain ⟨a,b⟩ := q.twoStars wb wa zo dz
  exact q.runTip zo dz wa wi wj (q.missed wb wa) wv a b

lemma mark_a (q : Scene G A H F D U J a b i j x u v w) : G.Adj w a := by by_contra no;exact q.flip.tip no

lemma center (q : Scene G A H F D U J a b i j x u v w) (wj : ¬G.Adj w j) : G.Adj w i :=
  (level_cover G q.p.eight q.p.b q.first q.outW q.markW.le
    _ q.toFrame.il _ q.toFrame.rev.il q.ij).resolve_right wj

lemma someCenter (q : Scene G A H F D U J a b i j x u v w) : ¬G.Adj w i ∨ ¬G.Adj w j := by
  by_contra! yes
  have d : inside G D w = 4 := by
    simp [-sum_boole,inside,q.shape,q.diff,q.ai.ne,q.aj.ne,q.bi.ne,q.bj.ne,q.ij.ne,
      q.mark_a,q.flip.mark_a,yes.1,yes.2]
  have := q.toFrame.mark q.outW q.markW
  exact q.full q.mark_a q.flip.mark_a (by omega)
lemma common (q : Scene G A H F D U J a b i j x u v w) (wj : ¬G.Adj w j) (wv : ¬G.Adj w v) :
    ∃ h ∈ F, inside G J h = 6 ∧ G.Adj h b ∧ G.Adj h j ∧ G.Adj h v := by
  have := q.p.ac
  have := q.p.n
  have jv : j ≠ v := fun e => disjoint_left.mp q.toDiamond.df q.toDiamond.jd (e.symm ▸ q.vf)
  obtain ⟨t,tj,dt,jt,vt,bt⟩ := common_light G q.p.eight q.p.bad (by omega) q.p.b q.lev
    (q.stay q.toFrame.rev.il wj) (q.stay q.toFrame.flip.ul wv) jv
    (q.up (q.toFrame.dsub q.toDiamond.bd)) (q.rise q.toFrame.flip.al q.flip.mark_a)
    q.bj.symm q.bv.symm
  refine ⟨t,?_,dt,bt.symm,jt.symm,vt.symm⟩
  rw [q.stage,q.cover] at tj
  rcases mem_insert.mp tj with e|h
  · exact False.elim (wj (e ▸ jt.symm))
  rcases mem_insert.mp h with e|h
  · exact False.elim (q.toFrame.rev.xi (e ▸ jt.symm))
  rcases mem_union.mp h with hd|tf
  · have eq := adjacent_unique G q.vn.le hd q.toDiamond.bd vt q.bv.symm
    exact False.elim (bt.ne.symm eq)
  exact tf

lemma commonHit (q : Scene G A H F D U J a b i j x u v w) (zo : z ∈ Jᶜ) (dz : inside G J z = 5)
    (wj : ¬G.Adj w j) (wv : ¬G.Adj w v)
    (hf : h ∈ F) (dh : inside G J h = 6) (hb : G.Adj h b) (hj : G.Adj h j) (hv : G.Adj h v) :
    2 ≤ sees G z j + sees G z b + sees G z h + sees G z v := by
  have jr := q.stay q.toFrame.rev.il wj
  have jv : j ≠ v := fun e => disjoint_left.mp q.toDiamond.df q.toDiamond.jd (e.symm ▸ q.vf)
  have jj := (mem_filter.mp jr).1
  exact q.hit zo dz jr
    (light_root G jj (q.up (q.toFrame.dsub q.toDiamond.bd))
      (q.rise q.toFrame.flip.al q.flip.mark_a) q.bj.symm)
    (light_root G jj (q.up (q.toFrame.fsub hf)) dh hj.symm)
    (still_root G q.p.b q.lev (by decide) jr (q.stay q.toFrame.flip.ul wv) jv) hb.symm q.bv hv
lemma joinHit (q : Scene G A H F D U J a b i j x u v w) (zo : z ∈ Jᶜ) (dz : inside G J z = 5)
    (wv : ¬G.Adj w v) (wu : G.Adj w u) (uv : G.Adj u v) :
    2 ≤ sees G z v + sees G z x + sees G z u + sees G z w := by
  have vr := q.stay q.toFrame.flip.ul wv
  have vj := (mem_filter.mp vr).1
  have vw : v ≠ w := fun e => q.wn (e ▸ q.vf)
  exact q.hit zo dz vr
    (light_root G vj (q.up q.toFrame.xin) (q.rise q.toFrame.xl q.wx) q.xv.symm)
    (light_root G vj (q.up (q.toFrame.fsub q.uf)) (q.rise q.toFrame.ul wu) uv.symm)
    (still_root G q.p.b q.lev (by decide) vr q.wr vw)
    q.xu q.wx.symm wu.symm

lemma crossHit (q : Scene G A H F D U J a b i j x u v w) (zo : z ∈ Jᶜ) (dz : inside G J z = 5)
    (wv : ¬G.Adj w v) (hf : h ∈ F) (dh : inside G J h = 6)
    (hb : G.Adj h b) (hv : G.Adj h v) (xh : G.Adj x h) :
    2 ≤ sees G z v + sees G z x + sees G z h + sees G z b := by
  have vr := q.stay q.toFrame.flip.ul wv
  have vj := (mem_filter.mp vr).1
  exact q.hit zo dz vr
    (light_root G vj (q.up q.toFrame.xin) (q.rise q.toFrame.xl q.wx) q.xv.symm)
    (light_root G vj (q.up (q.toFrame.fsub hf)) dh hv.symm)
    (light_root G vj (q.up (q.toFrame.dsub q.toDiamond.bd))
      (q.rise q.toFrame.flip.al q.flip.mark_a) q.bv.symm)
    xh q.toFrame.xb hb
lemma markedU (q : Scene G A H F D U J a b i j x u v w) (wj : ¬G.Adj w j) (wu : G.Adj w u) : False := by
  have wv : ¬G.Adj w v := fun e => q.toFrame.uv (adjacent_unique G q.wc q.uf q.vf wu e)
  obtain ⟨h,hf,dh,hb,hj,hv⟩ := q.common wj wv
  obtain ⟨z,zo,dz,_⟩ := q.extend
  have uh : u ≠ h := fun e => q.toFrame.bu (e.symm ▸ hb.symm)
  have p := q.hitW zo dz q.toFrame.al q.toFrame.il q.toFrame.rev.il q.ai q.aj q.ij
  have t := q.commonHit zo dz wj wv hf dh hb hj hv
  by_cases uv : G.Adj u v
  · exact q.runJoin zo dz hf q.mark_a q.flip.mark_a hb (q.center wj) hj uv wu hv uh p
      (q.hitW zo dz q.toFrame.xl q.toFrame.al q.toFrame.ul q.toFrame.xa q.xu q.au)
      t (q.joinHit zo dz wv wu uv)
  obtain ⟨g,gf,gv,two,cap⟩ := q.flip.transfer wv q.flip.mark_a
  have gw : ¬ G.Adj g w := by
    intro gw
    have eq := adjacent_unique G q.wc gf q.uf gw.symm wu
    subst g
    have := (sees_zero G).mpr (mt SimpleGraph.Adj.symm uv)
    have := (sees_zero G).mpr q.toFrame.bu
    have := q.du
    have := q.un
    omega
  have := (sees_zero G).mpr gw
  have := sees_le G g x
  have := sees_le G g b
  have gb := (sees_one G).mp (show sees G g b = 1 by omega)
  have gx := (sees_one G).mp (show sees G g x = 1 by omega)
  have eq := card_two_unique (show (links G F b).card ≤ 2 by
    rw [link_card,q.toBoard.other (q.low _ q.toDiamond.bd)])
    (mem_filter.mpr ⟨q.vf,q.bv⟩) (mem_filter.mpr ⟨gf,gb.symm⟩) gv
    (mem_filter.mpr ⟨hf,hb.symm⟩) hv.ne
  have xh : G.Adj x h := eq ▸ gx.symm
  exact q.runCross zo dz hf xh q.mark_a q.flip.mark_a hb (q.center wj) hj wu hv uh t p
    (q.crossHit zo dz wv hf dh hb hv xh)
end Scene
end Orbit
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {i j h f g k : V} {J : Finset V}
namespace Scene
variable {G}

lemma short (q : Scene G A H F D U J a b i j x u v w) (tf : t ∈ F) (d : inside G J t = 6) (tu : G.Adj t u) (tv : G.Adj t v) :
    sees G t x + sees G t a + sees G t b + sees G t j ≤ 2 := by
  have n : 4 ≤ inside G F t := by
    by_contra! lt
    have := q.toBoard.min tf
    exact (q.toBoard.terminal_unique q.uf tf q.vf tf q.du (by omega) q.dv
      (by omega) tu.symm tv.symm).elim q.toFrame.uv.symm tv.ne.symm
  rw [q.stage,insert30 G q.wo,q.cover,insert30 G (q.toDiamond.new q.xo),add30 G q.toDiamond.df] at d
  have e : inside G D t = sees G t a + (sees G t b + (sees G t i + sees G t j)) := by
    simp [-sum_boole,inside,sees,q.shape,q.diff,q.ai.ne,q.aj.ne,q.bi.ne,q.bj.ne,q.ij.ne]
  have k : sees G t x = (if G.Adj x t then 1 else 0) := by simp only [sees,G.adj_comm t x]
  omega

lemma separation (q : Scene G A H F D U J a b i j x u v w) (ff : f ∈ F) (df : inside G J f = 6) (fx : G.Adj f x)
    (fu : G.Adj f u) (fv : G.Adj f v) (hb : G.Adj h b) (hj : G.Adj h j) : f ≠ h := by
  rintro rfl
  have := q.short ff df fu fv
  rw [(sees_one G).mpr fx,(sees_one G).mpr hb,(sees_one G).mpr hj] at this
  omega

lemma forceW (q : Scene G A H F D U J a b i j x u v w) (wu : ¬G.Adj w u) (wv : ¬G.Adj w v)
    (ff : f ∈ F) (fx : G.Adj f x) (fu : G.Adj f u) (fv : G.Adj f v)
    (gf : g ∈ F) (ga : G.Adj g a) (gu : G.Adj g u) (fg : f ≠ g) :
    G.Adj w f ∨ G.Adj w g := by
  obtain ⟨t,tf,tu,two,_⟩ := q.transfer wu q.mark_a
  have l := sees_le G t x
  have m := sees_le G t a
  have n := sees_le G t w
  have tv : t ≠ v := by
    rintro rfl
    have := (sees_zero G).mpr (mt SimpleGraph.Adj.symm q.toFrame.flip.bu)
    have := (sees_zero G).mpr (mt SimpleGraph.Adj.symm wv)
    omega
  have left : sees G t x = 1 → t = f := fun e =>
    q.toFrame.mate_fix tf ((sees_one G).mp e) tu tv ff fx fu.ne fv.ne
  have right : sees G t a = 1 → t = g := fun e =>
    card_two_unique (show (links G F a).card ≤ 2 by
      rw [link_card,q.toBoard.other (q.low _ q.toDiamond.ad)])
      (mem_filter.mpr ⟨q.uf,q.au⟩) (mem_filter.mpr ⟨tf,((sees_one G).mp e).symm⟩) tu
      (mem_filter.mpr ⟨gf,ga.symm⟩) gu.ne
  have wt : G.Adj w t := by
    by_contra no
    have := (sees_zero G).mpr (mt SimpleGraph.Adj.symm no)
    exact fg ((left (by omega)).symm.trans (right (by omega)))
  rcases (show sees G t x = 1 ∨ sees G t a = 1 by omega) with e|e
  · exact .inl (left e ▸ wt)
  exact .inr (right e ▸ wt)
lemma opposite (q : Scene G A H F D U J a b i j x u v w) (wj : ¬G.Adj w j) (zo : z ∈ Jᶜ) (s : Level G A (insert z J) 3)
    (zj : sees G z j = 1) (zw : sees G z w = 1)
    (za : sees G z a = 0) (zb : sees G z b = 0) (zi : sees G z i = 0) : False := by
  have wd : w ∉ D := fun h => q.wo (q.toFrame.dsub h)
  have sub : insert w D ⊆ insert z J :=
    (insert_subset (mem_filter.mp q.wr).1 (q.toFrame.dsub.trans q.up)).trans (subset_insert _ _)
  have p : Board G A (insert z J) (insert z J)ᶜ := ⟨q.p,q.hi,s,rfl⟩
  apply p.no_wheel sub
  · rw [card_insert_of_notMem wd,q.toDiamond.dc]
  · intro t ht
    rw [insert30 G (mem_compl.mp zo)]
    rcases mem_insert.mp ht with rfl|td
    · rw [if_pos ((sees_one G).mp zw),(mem_filter.mp q.wr).2]
    simp only [q.shape,mem_insert,mem_singleton] at td
    rcases td with rfl|rfl|rfl|rfl
    · rw [if_neg ((sees_zero G).mp za),q.rise q.toFrame.al q.mark_a]
    · rw [if_neg ((sees_zero G).mp zb),q.rise q.toFrame.flip.al q.flip.mark_a]
    · rw [if_neg ((sees_zero G).mp zi),q.rise q.toFrame.il (q.center wj)]
    rw [if_pos ((sees_one G).mp zj),(mem_filter.mp (q.stay q.toFrame.rev.il wj)).2]
  have d : inside G D w = 3 := by
    simp [-sum_boole,inside,q.shape,q.diff,q.ai.ne,q.aj.ne,q.bi.ne,q.bj.ne,q.ij.ne,
      q.mark_a,q.flip.mark_a,q.center wj,wj]
  rw [twice_insert G wd,q.toDiamond.mass,d]
lemma all (q : Scene G A H F D U J a b i j x u v w) (wj : ¬G.Adj w j) : False := by
  have wu : ¬G.Adj w u := q.markedU wj
  have wv : ¬G.Adj w v := q.flip.markedU wj
  obtain ⟨f,ff,df,uf,vf,xf⟩ := q.twin wu (q.stay q.toFrame.flip.ul wv) q.toFrame.uv
    q.xv.symm (mt SimpleGraph.Adj.symm q.toFrame.flip.bu)
  obtain ⟨h,hf,dh,hb,hj,hv⟩ := q.common wj wv
  obtain ⟨g,gf,dg,ga,gj,gu⟩ := q.flip.common wj wu
  have fh := q.separation ff df xf.symm uf.symm vf.symm hb hj
  have fg := q.flip.separation ff df xf.symm vf.symm uf.symm ga gj
  have gh : g ≠ h := by
    rintro rfl
    have := q.short gf dg gu hv
    rw [(sees_one G).mpr ga,(sees_one G).mpr hb,(sees_one G).mpr gj] at this
    omega
  have wf : G.Adj w f := by
    by_contra no
    have wg := (q.forceW wu wv ff xf.symm uf.symm vf.symm gf ga gu fg).resolve_left no
    have wh := (q.flip.forceW wv wu ff xf.symm vf.symm uf.symm hf hb hv fh).resolve_left no
    exact gh (adjacent_unique G q.wc gf hf wg wh)
  obtain ⟨z,zo,dz,s⟩ := q.extend
  have ur := q.stay q.toFrame.ul wu
  have vr := q.stay q.toFrame.flip.ul wv
  have uj := (mem_filter.mp ur).1
  exact q.runFull zo dz ff gf hf xf.symm q.mark_a q.flip.mark_a (q.center wj)
    uf.symm vf.symm wf gu.ne.symm
    (fun e => q.toFrame.bu (e.symm ▸ hb.symm))
    (fun e => q.toFrame.flip.bu (e.symm ▸ ga.symm)) hv.ne.symm fg fh gh
    (q.opposite wj zo s) (q.flip.commonHit zo dz wj wu gf dg ga gj gu)
    (q.hitW zo dz q.toFrame.al q.toFrame.il q.toFrame.rev.il q.ai q.aj q.ij)
    (q.commonHit zo dz wj wv hf dh hb hj hv)
    (q.hitW zo dz q.toFrame.xl q.toFrame.al q.toFrame.ul q.toFrame.xa q.xu q.au)
    (q.hitW zo dz q.toFrame.flip.al q.toFrame.il q.toFrame.rev.il q.bi q.bj q.ij)
    (q.hitW zo dz q.toFrame.xl q.toFrame.flip.al q.toFrame.flip.ul q.toFrame.xb q.xv q.bv)
    (q.hit zo dz ur (still_root G q.p.b q.lev (by decide) ur vr q.toFrame.uv)
      (light_root G uj (q.up (q.toFrame.fsub ff)) df uf)
      (light_root G uj (q.up q.toFrame.xin) (q.rise q.toFrame.xl q.wx) q.xu.symm)
      vf q.xv.symm xf.symm)
end Scene

lemma Diamond.impossible {G : SimpleGraph V} [DecidableRel G.Adj] (d : Diamond G A H F D a b i j) : False := by
  obtain ⟨U,x,u,v,r⟩ := d.frame
  have := d.p.ac
  have := d.p.n
  obtain ⟨w,wo,dw,s,_⟩ := level_grow G d.p.eight d.p.bad (by omega) d.p.b r.first (by decide)
  have q : Scene G A H F D U (insert w U) a b i j x u v w := ⟨r,wo,dw,rfl,s⟩
  exact q.someCenter.elim q.rev.all q.all
end Orbit
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {i j h f g k : V} {J : Finset V}

lemma Board.noTwin {G : SimpleGraph V} [DecidableRel G.Adj] (m : Board G A H F) (ah : a ∈ H) (bh : b ∈ H) (ih : i ∈ H) (jh : j ∈ H)
    (da : inside G H a = 6) (db : inside G H b = 6) (di : inside G H i = 6)
    (dj : inside G H j = 6) (ai : G.Adj a i) (aj : G.Adj a j)
    (bi : G.Adj b i) (bj : G.Adj b j) (ij : G.Adj i j) : a = b := by
  by_contra ne
  let D : Finset V := {a,b,i,j}
  have sub : D ⊆ H := insert_subset ah (insert_subset bh (insert_subset ih (singleton_subset_iff.mpr jh)))
  have low : ∀ x ∈ D, inside G H x = 6 := by
    intro x hx
    simp only [D,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  by_cases ab : G.Adj a b
  · have c : D.card = 4 := by simp [D,ne,ai.ne,aj.ne,bi.ne,bj.ne,ij.ne]
    apply Ring.Side.no_four G m.p m.s (D:=D) _ c
    refine ⟨sub,?_,low⟩
    rw [c]
    simp [-sum_boole,twice,inside,D,ne,ai.ne,aj.ne,bi.ne,bj.ne,ij.ne,ab,ai,aj,bi,bj,ij,
      ab.symm,ai.symm,aj.symm,bi.symm,bj.symm,ij.symm]
  exact Diamond.impossible (show Diamond G A H F D a b i j from
    ⟨m,rfl,sub,low,ne,ab,ai,aj,bi,bj,ij⟩)
end Orbit
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {τ : ℕ} {K S J P Q B : Finset V} {i j : V}

lemma Platform.side {V : Type} [Fintype V] {A : Finset V} {G : SimpleGraph V} [DecidableRel G.Adj] (p : Platform G A 1) :
    Ring.Side G A := by
  have := p.ae
  exact ⟨p.eight,p.bad,p.b,p.n,by omega,p.ac⟩
namespace Platform
variable {G}

lemma noTwin (p : Platform G A τ) (s : Level G A H 3) (ih : i ∈ H) (jh : j ∈ H) (xh : x ∈ H) (yh : y ∈ H)
    (di : inside G H i = 6) (dj : inside G H j = 6) (dx : inside G H x = 6)
    (dy : inside G H y = 6) (ij : G.Adj i j) (ix : G.Adj i x) (iy : G.Adj i y)
    (jx : G.Adj j x) (jy : G.Adj j y) : x = y := by
  have := p.tau
  rcases (show τ = 0 ∨ τ = 1 by omega) with rfl|rfl
  · exact p.zeroTwin s ih jh xh yh di dj dx dy ij ix iy jx jy
  have b : Board G A H Hᶜ := ⟨p.side,p.hi,s,rfl⟩
  exact b.noTwin xh yh ih jh dx dy di dj ix.symm jx.symm iy.symm jy.symm ij

lemma strict (p : Platform G A τ) (low : A.card ≤ K.card+5) (high : K.card < A.card) :
    twice G K + 12 + 2*τ ≤ 6*K.card := by
  have := p.ac
  have := p.n
  have := p.ae
  have cap := small_set_cap G p.eight p.bad K (by omega) (by rw [card_compl];omega)
  have e := degree_count G p.eight Kᶜ
  rw [cut_symm] at e
  have := degree_count G p.eight K
  have c := card_compl K
  by_cases l : Kᶜ.card ≤ A.card+3
  · have := p.b.top (Kᶜ.card-A.card) (by omega) Kᶜ (by omega)
    omega
  have := p.tau
  rcases (show τ=0 ∨ τ=1 by omega) with rfl|rfl
  · omega
  have q := Moore.no_fourth G p.side p.hi (K:=Kᶜ) (by omega)
  obtain ⟨j,e⟩ := twice_even G K
  by_contra! bad
  apply q
  omega
end Platform
end Orbit
end OMA.S_ban_linial_internal_partitions_eight_regular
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
open Finset Orbit
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

  {A H S : Finset V} {f : ℕ → V} {τ j : ℕ} {s : State}
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
open Finset Orbit
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

  {A H S : Finset V} {f : ℕ → V} {τ j : ℕ}
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
open Finset Orbit
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

  {A H S : Finset V} {f : ℕ → V} {τ j : ℕ}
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

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit Finset
open scoped Classical
theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1.H1 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord ac hi lim edges cap
  by_cases c : ∃ f,IsInternal G f
  · exact Or.inl c
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,c,⟨card,cap⟩,ord,edges,ac,hi,lim⟩
  right
  refine ⟨fun _ u v => p.strict u v,?_⟩
  intro B u v i j x y a b d e
  exact p.noTwin ⟨u,v⟩ a.1 b.1 d.1 e.1 a.2 b.2 d.2 e.2
