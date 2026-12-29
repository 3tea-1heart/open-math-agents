import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1_H1_R1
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

lemma swap_bound (h : Eight G) {S : Finset V} (hm : Densest G S)
    {x y : V} (hx : x ∈ S) (hy : y ∈ Sᶜ) :
    8 ≤ inside G S x + inside G Sᶜ y + if G.Adj x y then 1 else 0 := by
  have ha := mem_compl.mp hy
  have he : y ∉ S.erase x := fun e => ha (mem_erase.mp e).2
  have hp := card_pos.mpr (show S.Nonempty from ⟨_,hx⟩)
  have hv : (insert y (S.erase x)).card = S.card := by
    rw [card_insert_of_notMem he, card_erase_of_mem hx]
    omega
  have hi := hm _ hv
  rw [twice_insert G he] at hi
  have er := twice_insert G (notMem_erase x S)
  rw [insert_erase hx] at er
  have a := inside_erase G hx y
  have b := inside_mono G (erase_subset x S) x
  have c := inside_add G h y S
  omega

lemma densest_compl (h : Eight G) {S : Finset V} (hm : Densest G S) : Densest G Sᶜ := by
  intro T ht
  have hs : Tᶜ.card = S.card := by
    have e : Tᶜ.card = Sᶜᶜ.card := by rw [card_compl T, ht, card_compl Sᶜ]
    simpa using e
  have hh := hm _ hs
  have a := degree_count G h S
  have b := degree_count G h T
  have c := degree_count G h Sᶜ
  have d := degree_count G h Tᶜ
  rw [cut_symm] at c d
  omega

lemma dense_exists {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : k ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = k ∧ Densest G S := by
  obtain ⟨X,_,hX⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := k) (by simpa)
  obtain ⟨S,hS,hmax⟩ := exists_max_image (univ.filter (fun A : Finset V => A.card = k))
    (twice G) ⟨X, mem_filter.mpr ⟨mem_univ _, hX⟩⟩
  have he := (mem_filter.mp hS).2
  exact ⟨S, he, fun T ht => hmax _ (mem_filter.mpr ⟨mem_univ _, ht.trans he⟩)⟩

lemma bisection (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = (Fintype.card V + 1) / 2 ∧ Densest G S ∧
      Core G S ∧ Weak G Sᶜ := by
  obtain ⟨A,ha,hm⟩ := dense_exists G ((Fintype.card V + 1) / 2) (by omega)
  have aux : ∀ S : Finset V, Core G S → Weak G Sᶜ :=
    fun S hs hw => hn (disjoint_cores G h ⟨S, Subset.rfl, hs⟩ hw)
  by_cases hc : Core G A
  · exact ⟨A,ha,hm,hc,aux A hc⟩
  have hne : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx,bad⟩ : ∃ x ∈ A, inside G A x < 4 := by
    by_contra! e
    exact hc ⟨hne,e⟩
  have hb : Aᶜ.card = Fintype.card V - A.card := card_compl A
  have cb : Core G Aᶜ := by
    refine ⟨card_pos.mp (by omega), fun y hy => ?_⟩
    have e := swap_bound G h hm hx hy
    split at e <;> omega
  have eq : Aᶜ.card = A.card := by
    by_contra ne
    have h' : (A.erase x).card = Aᶜ.card := by rw [card_erase_of_mem hx]; omega
    have e := densest_compl G h hm _ h'
    have a := degree_count G h (A.erase x)
    have b := degree_count G h Aᶜ
    have d := cut_drop G h hx bad
    rw [cut_symm] at b
    omega
  exact ⟨Aᶜ,eq.trans ha,densest_compl G h hm,cb,aux Aᶜ cb⟩

lemma extend_small (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part) {T : Finset V}
    (ht : 5 ≤ T.card) (hle : T.card ≤ Tᶜ.card) (hgap : Tᶜ.card ≤ T.card + 5) :
    ∃ x ∈ Tᶜ, 3 ≤ inside G T x := by
  by_contra! bad
  have e : cut G Tᶜ ≤ Tᶜ.card • (2:ℕ) := by
    unfold cut
    rw [compl_compl]
    exact sum_le_card_nsmul _ _ _ fun x hx => by have := bad x hx; omega
  rw [cut_symm, smul_eq_mul] at e
  have := small_set_cap G h hn T ht hle
  have := degree_count G h T
  omega

lemma densest_step (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} (hm : Densest G S) (hs : 6 ≤ S.card)
    (hle : S.card ≤ Sᶜ.card) (hgap : Sᶜ.card ≤ S.card + 3) :
    ∀ T : Finset V, T.card + 1 = S.card → twice G T + 6 ≤ twice G S := by
  intro T ht
  have eq := card_compl T
  have eq' := card_compl S
  obtain ⟨x,hx,hd⟩ := extend_small G h hn (T := T) (by omega) (by omega) (by omega)
  have ha := mem_compl.mp hx
  have e := hm (insert x T) (by rw [card_insert_of_notMem ha, ht])
  rw [twice_insert G ha] at e
  omega

lemma layer_bound (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} (hm : Densest G S) (hs : 6 ≤ Sᶜ.card)
    (hle : Sᶜ.card ≤ S.card) (hgap : S.card ≤ Sᶜ.card + 3) :
    ∀ T : Finset V, T.card = S.card + 1 → twice G T ≤ twice G S + 10 := by
  intro T ht
  have h₁ := degree_count G h T
  have h₂ := degree_count G h Tᶜ
  have h₃ := degree_count G h S
  have h₄ := degree_count G h Sᶜ
  rw [cut_symm] at h₂ h₄
  have hd : Tᶜ.card + 1 = Sᶜ.card := by
    rw [card_compl] at hs
    rw [card_compl, card_compl]
    omega
  have a : Sᶜ.card ≤ Sᶜᶜ.card := by simpa using hle
  have b : Sᶜᶜ.card ≤ Sᶜ.card + 3 := by simpa using hgap
  have := densest_step G h hn (densest_compl G h hm) hs a b _ hd
  omega

lemma strong_weak (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} (hs : Core G S) : Weak G Sᶜ :=
  fun e => hn (disjoint_cores G h ⟨S,Subset.rfl,hs⟩ e)

lemma layer_next (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} (hm : Densest G S) (hc : Core G S)
    (hs : 6 ≤ Sᶜ.card) (hle : Sᶜ.card ≤ S.card) (hgap : S.card ≤ Sᶜ.card + 3) :
    ∃ y ∈ Sᶜ, Densest G (insert y S) ∧ Core G (insert y S) ∧
      twice G (insert y S) = twice G S + 10 ∧
      ∀ x ∈ insert y S, 5 ≤ inside G (insert y S) x := by
  obtain ⟨y,hy,h₀⟩ := weak_point G (strong_weak G h hn hc) (card_pos.mp (by omega))
  have he := mem_compl.mp hy
  have h₁ := inside_add G h y S
  have hc' := card_insert_of_notMem he
  have hl := layer_bound G h hn hm hs hle hgap _ hc'
  have hi := twice_insert G he
  have ht : twice G (insert y S) = twice G S + 10 := by omega
  have hd : Densest G (insert y S) := by
    intro T hT
    rw [ht]
    exact layer_bound G h hn hm hs hle hgap _ (hT.trans hc')
  have hm' : ∀ x ∈ insert y S, 5 ≤ inside G (insert y S) x := by
    intro x hx
    have er := twice_insert G (notMem_erase x (insert y S))
    rw [insert_erase hx] at er
    have h' := hm ((insert y S).erase x) (by rw [card_erase_of_mem hx, hc']; omega)
    have he' := inside_mono G (erase_subset x (insert y S)) x
    omega
  exact ⟨y,hy,hd,⟨⟨y,mem_insert_self _ _⟩,fun x hx => (by decide : 4 ≤ 5).trans (hm' x hx)⟩,ht,hm'⟩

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

lemma layers_of_no_internal (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) : ∃ A U J, Layers G A U J := by
  obtain ⟨A,ha,hm,hc,hw⟩ := bisection G h hn n
  have a := card_compl A
  obtain ⟨x,hx,hu,cu,eu,du⟩ := layer_next G h hn hm hc (by omega) (by omega) (by omega)
  have ux := card_insert_of_notMem (mem_compl.mp hx)
  have b := card_compl (insert x A)
  obtain ⟨y,hy,hj,_,ej,dj⟩ := layer_next G h hn hu cu (by omega) (by omega) (by omega)
  have jy := card_insert_of_notMem (mem_compl.mp hy)
  have cj : (insert y (insert x A)).card = A.card + 2 := by omega
  have e : twice G (insert y (insert x A)) = twice G A + 20 := by omega
  refine ⟨A,insert x A,insert y (insert x A),ha,ux,cj,subset_insert _ _,subset_insert _ _,
      hm,hu,hj,hc,hw,eu,e,du,dj,?_,?_⟩
  · intro u h₁ v h₂
    exact low_triangle G h hn hm (by omega) (by omega) ux eu du h₁ h₂
  · intro u h₁ v h₂
    exact independent_roots G hm cj e h₁ h₂

lemma min_five_count {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (h : ∀ x ∈ S, 5 ≤ inside G S x) :
    6*S.card ≤ twice G S + (S.filter fun x => inside G S x = 5).card := by
  have b : ∀ x ∈ S, 6 ≤ inside G S x + if inside G S x = 5 then 1 else 0 := by
    intro x hx
    have := h x hx
    split <;> omega
  have d := sum_le_sum b
  rw [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, smul_eq_mul, mul_comm] at d
  exact d

lemma complete_links {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Finset V} (adj : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) :
    ∀ x ∈ X, inside G Y x = Y.card := by
  intro x hx
  have a : Y.filter (fun y => G.Adj x y) = Y := by ext y; simp; exact fun hy => adj x hx y hy
  rw [inside, sum_boole, Nat.cast_id,a]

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

lemma six_roots {A U J : Finset V} (l : Layers G A U J)
    (size : J.card ≤ 12) (cap : twice G J + 6 ≤ 6*J.card) :
    (roots G J).card = 6 ∧
    ∀ x ∈ J, x ∉ roots G J → inside G J x = 6 := by
  let R := roots G J
  have sub : R ⊆ J := filter_subset _ _
  have deg : ∀ x ∈ R, inside G J x = 5 := fun x hx => (mem_filter.mp hx).2
  have ind : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y :=
    fun x hx y hy => l.independent _ (sub hx) _ (sub hy) (deg _ hx) (deg _ hy)
  have k := independent_count G sub deg ind
  have k' : 6*J.card ≤ twice G J + R.card := min_five_count G l.deg₂
  have eq : R.card = 6 := by omega
  refine ⟨eq,?_⟩
  intro x hx nx
  have lo : ∀ y ∈ J \ R, 6 ≤ inside G J y := by
    intro y hy
    obtain ⟨a,b⟩ := mem_sdiff.mp hy
    have c := l.deg₂ y a
    have d : inside G J y ≠ 5 := fun e => b (mem_filter.mpr ⟨a,e⟩)
    omega
  have xs : x ∈ J \ R := mem_sdiff.mpr ⟨hx,nx⟩
  have low := lo x xs
  have c : ∑ y ∈ R, inside G J y = R.card * 5 := by
    rw [sum_congr rfl deg,sum_const,smul_eq_mul]
  have d := sum_sdiff (f := inside G J) sub
  have e := sum_erase_add (J \ R) (inside G J) xs
  have f : ∑ _y ∈ (J \ R).erase x, 6 ≤ ∑ y ∈ (J \ R).erase x, inside G J y :=
    sum_le_sum fun y hy => lo y (mem_erase.mp hy).2
  rw [sum_const,smul_eq_mul,card_erase_of_mem xs,card_sdiff_of_subset sub] at f
  unfold twice at cap
  have := card_le_card sub
  omega

def links (S : Finset V) (x : V) : Finset V := S.filter (fun y => G.Adj x y)

lemma pair_witness (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A U J : Finset V} (l : Layers G A U J)
    {r z x : V} (hr : r ∈ roots G J) (hz : z ∈ roots G J) (zn : z ≠ r)
    (xj : x ∈ J) (dx : inside G J x = 6) (rx : G.Adj r x) (xz : G.Adj x z) :
    ∃ y ∈ J, inside G J y = 6 ∧ G.Adj r y ∧ G.Adj z y ∧ G.Adj x y := by
  obtain ⟨rj,dr⟩ := mem_filter.mp hr
  obtain ⟨zj,dz⟩ := mem_filter.mp hz
  have ze : z ∈ J.erase r := mem_erase.mpr ⟨zn,zj⟩
  have xe : x ∈ J.erase r := mem_erase.mpr ⟨rx.ne.symm,xj⟩
  have xd := inside_erase G rj x
  have zd := inside_erase G rj z
  rw [if_pos rx] at xd
  rw [if_neg (l.independent r rj z zj dr dz)] at zd
  have dd : ∀ w ∈ J.erase r, 5 ≤ inside G (J.erase r) w := by
    intro w hw
    have wj := (mem_erase.mp hw).2
    have wd := inside_erase G rj w
    split at wd
    · rename_i rw'
      have c : inside G J w ≠ 5 := fun a => l.independent _ rj _ wj dr a rw'
      have := l.deg₂ w wj
      omega
    · have := l.deg₂ w wj
      omega
  have ord := l.order
  have size := l.second
  have cnt := l.edges₂
  have e := twice_insert G (notMem_erase r J)
  rw [insert_erase rj] at e
  have rd := inside_erase G rj r
  simp at rd
  obtain ⟨y,hy,dy,xy,zy⟩ := low_triangle G h hn l.max₀ (by omega)
    (by rw [card_compl];omega) (by rw [card_erase_of_mem rj];omega)
    (by omega) dd xe ze (by omega) (by omega) xz
  have yj := (mem_erase.mp hy).2
  have ey : inside G J y ≠ 5 := fun a => l.independent _ zj _ yj dz a zy
  have yd := inside_erase G rj y
  split at yd
  · exact ⟨_,yj,by omega,by assumption,zy,xy⟩
  · omega

lemma root_link (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A U J : Finset V} (l : Layers G A U J)
    (six : ∀ x ∈ J, x ∉ roots G J → inside G J x = 6)
    {r : V} (hr : r ∈ roots G J)
    {x : V} (hx : x ∈ links G J r) (deg : 2 ≤ inside G (roots G J) x) :
    0 < inside G (links G J r) x := by
  obtain ⟨rj,dr⟩ := mem_filter.mp hr
  obtain ⟨xj,rx⟩ := mem_filter.mp hx
  have xn : x ∉ roots G J := fun a => l.independent _ rj _ xj dr (mem_filter.mp a).2 rx
  have dx := six _ xj xn
  have ed := inside_erase G hr x
  rw [if_pos rx] at ed
  obtain ⟨z,hz,xz⟩ := (inside_pos G).mp (show 0 < inside G ((roots G J).erase r) x by omega)
  obtain ⟨zn,zr⟩ := mem_erase.mp hz
  obtain ⟨y,yj,_,ry,_,xy⟩ := pair_witness G h hn n l hr zr zn xj dx rx xz
  exact (inside_pos G).mpr ⟨y,mem_filter.mpr ⟨yj,ry⟩,xy⟩

lemma small_second (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A U J : Finset V} (l : Layers G A U J)
    (size : J.card ≤ 12) : 6*J.card < twice G J + 6 := by
  by_contra! bad
  obtain ⟨rc,six⟩ := six_roots G l size bad
  let R := roots G J
  have sub : R ⊆ J := filter_subset _ _
  have deg : ∀ x ∈ R, inside G J x = 5 := fun x hx => (mem_filter.mp hx).2
  have ind : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y :=
    fun x hx y hy => l.independent _ (sub hx) _ (sub hy) (deg _ hx) (deg _ hy)
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < R.card by rw [show R.card = 6 from rc]; decide)
  let N := links G J r
  have nc : N.card = 5 := by
    have d := deg _ hr
    rwa [inside,sum_boole,Nat.cast_id] at d
  have ns : N ⊆ J \ R := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1,fun a => ind r hr x a (mem_filter.mp hx).2⟩
  have loc : ∀ x ∈ N, inside G R x + inside G N x ≤ 6 ∧
      (2 ≤ inside G R x → 0 < inside G N x) := by
    intro x hx
    obtain ⟨xj,xr⟩ := mem_sdiff.mp (ns hx)
    have a := six x xj xr
    have b := inside_split G sub x
    have c := inside_mono G ns x
    exact ⟨by omega,root_link G h hn n l six hr hx⟩
  have top : ∀ x ∈ N, inside G R x ≤ 5 := by
    intro x hx
    obtain ⟨a,b⟩ := loc x hx
    by_contra! z
    have := b (by omega)
    omega
  have bot : ∀ y ∈ R, 4 ≤ inside G N y := by
    intro y hy
    have a := deg y hy
    have b := inside_split G sub y
    have c := inside_split G ns y
    have d := inside_card G ((J \ R) \ N) y
    rw [card_sdiff_of_subset ns,card_sdiff_of_subset sub,nc,show R.card = 6 from rc] at d
    have z : inside G R y = 0 := by
      by_contra zz
      obtain ⟨u,hu,yu⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero zz)
      exact ind y hy u hu yu
    omega
  have nr : inside G N r = 5 := by
    rw [inside,sum_boole,Nat.cast_id]
    have eq : N.filter (fun y => G.Adj r y) = N := by
      ext y
      exact ⟨fun a => (mem_filter.mp a).1,fun a => mem_filter.mpr ⟨a,(mem_filter.mp a).2⟩⟩
    rw [eq,nc]
  have quota : 25 ≤ ∑ x ∈ N, inside G R x := by
    have b : ∑ _y ∈ R.erase r, 4 ≤ ∑ y ∈ R.erase r, inside G N y :=
      sum_le_sum fun y hy => bot _ (mem_erase.mp hy).2
    rw [sum_const,smul_eq_mul,card_erase_of_mem hr,show R.card = 6 from rc] at b
    have a := sum_erase_add R (inside G N) hr
    rw [cross_sum]
    omega
  have match1 : ∀ x ∈ N, inside G N x = 1 := by
    intro x hx
    have b : ∑ y ∈ N.erase x, inside G R y ≤ ∑ _y ∈ N.erase x, 5 :=
      sum_le_sum fun y hy => top _ (mem_erase.mp hy).2
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx,nc] at b
    have a := sum_erase_add N (inside G R) hx
    obtain ⟨d,e⟩ := loc x hx
    have := e (by omega)
    omega
  have total : twice G N = 5 := by
    unfold twice
    rw [sum_congr rfl match1,sum_const,smul_eq_mul,nc]
  obtain ⟨k,hk⟩ := twice_even G N
  omega

section Arithmetic
end Arithmetic
lemma small_edges (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) (m : Fintype.card V ≤ 20)
    {A U J : Finset V} (l : Layers G A U J) :
    twice G A + 12 = 6*A.card ∨
    (Fintype.card V + 1 = 2*A.card ∧ twice G A + 10 = 6*A.card) := by
  have ord := l.order
  have size := l.second
  have lo := small_second G h hn n l (by omega)
  have eq := l.edges₂
  have hi := core_cap G h hn A ⟨_,Subset.rfl,l.core⟩ (by rw [card_compl];omega)
  obtain ⟨k,hk⟩ := twice_even G A
  omega

lemma no_seven (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V)
    {K : Finset V} (le : K.card ≤ 7) (c : Core G K) : False := by
  have top := core_cap G h hn K ⟨_,Subset.rfl,c⟩ (by rw [card_compl];omega)
  have b := sum_le_sum c.2
  rw [sum_const,smul_eq_mul] at b
  unfold twice at top
  omega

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

lemma roots_split {A U J : Finset V} (l : Layers G A U J)
    {R B : Finset V} (r : R = roots G J) (b : B = J \ R) :
    (∀ x ∈ R, inside G B x = 5) ∧
    (∀ y ∈ B, 6 ≤ inside G J y) ∧
    (∑ y ∈ B, inside G J y) + R.card * 5 = twice G J := by
  subst B R
  let R := roots G J
  have sub : R ⊆ J := filter_subset _ _
  have deg : ∀ x ∈ R, inside G J x = 5 := fun x hx => (mem_filter.mp hx).2
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have e := inside_split G sub x
    have z : inside G R x = 0 := by
      by_contra bad
      obtain ⟨y,hy,xy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
      exact l.independent _ (sub hx) _ (sub hy) (deg _ hx) (deg _ hy) xy
    rw [z,add_zero] at e
    exact e.symm.trans (deg _ hx)
  · intro y hy
    obtain ⟨yJ,yr⟩ := mem_sdiff.mp hy
    have a := l.deg₂ y yJ
    have b : inside G J y ≠ 5 := fun h' => yr (mem_filter.mpr ⟨yJ,h'⟩)
    omega
  · have e := sum_sdiff (f := inside G J) sub
    rw [sum_congr rfl deg,sum_const,smul_eq_mul] at e
    exact e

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

lemma five_universal {R B : Finset V} (p : PairLayer G R B) (rc : R.card = 5)
    {x : V} (xb : x ∈ B) (light : inside G B x + inside G R x = 6)
    (all : inside G R x = 5) :
    ∀ y ∈ B, G.Adj x y → inside G R y = 5 ∧ inside G B y = 1 := by
  obtain ⟨z,zb,dz,xz,cover⟩ := pair_mate G p xb light (by omega)
  intro y yb xy
  have eq := adjacent_unique G (show inside G B x ≤ 1 by omega) yb zb xy xz
  have c : inside G R z = R.card := inside_universal G fun r hr =>
    cover r hr (all_links G (all.trans rc.symm) _ hr).symm
  rw [eq]
  omega

lemma five_low {R B : Finset V} (p : PairLayer G R B) (rc : R.card = 5) (bc : B.card = 6)
    {x : V} (xb : x ∈ B) (light : inside G B x + inside G R x = 6)
    (miss : inside G R x ≠ 5) : inside G R x ≤ 3 := by
  by_contra! bad
  obtain ⟨y,yb,dy,xy,cover⟩ := pair_mate G p xb light bad
  have all : inside G R y = R.card := by
    apply inside_universal G
    intro r hr
    by_cases a : G.Adj r x
    · exact cover _ hr a
    have e := inside_erase G xb r
    rw [if_neg (fun b => a b.symm)] at e
    have f := p.roots _ hr
    have t : inside G (B.erase x) r = (B.erase x).card := by rw [card_erase_of_mem xb];omega
    exact all_links G t _ (mem_erase.mpr ⟨xy.ne.symm,yb⟩)
  exact miss (five_universal G p rc yb dy (all.trans rc) x xb xy.symm).1

lemma five_exclude {R B : Finset V} (p : PairLayer G R B) (rc : R.card = 5) (bc : B.card = 6)
    {z : V} (zb : z ∈ B) (heavy : inside G B z + inside G R z = 7)
    (rest : ∀ y ∈ B.erase z, inside G B y + inside G R y = 6) : False := by
  let C := (B.erase z).filter (fun w => inside G R w ≠ 5)
  have sz : C.card ≤ 2 := by
    have small : ∀ y ∈ C, inside G R y ≤ 3 := by
      intro y hy
      obtain ⟨h,ne⟩ := mem_filter.mp hy
      exact five_low G p rc bc (mem_erase.mp h).2 (rest y h) ne
    have sub : C ⊆ B := fun _ hy => (mem_erase.mp (mem_filter.mp hy).1).2
    have a := sum_le_sum small
    have b : ∑ w ∈ B \ C, inside G R w ≤ ∑ _w ∈ B \ C, 5 :=
      sum_le_sum fun w _ => (inside_card G R w).trans rc.le
    have d := sum_sdiff (f := inside G R) sub
    rw [cross_sum G B R, sum_congr rfl p.roots,sum_const,smul_eq_mul,rc] at d
    rw [sum_const,smul_eq_mul] at a
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,bc] at b
    have := card_le_card sub
    omega
  have pz : 0 < inside G B z := by
    have := inside_card G R z
    omega
  obtain ⟨x,xb,zx⟩ := (inside_pos G).mp pz
  have xz : x ∈ B.erase z := mem_erase.mpr ⟨zx.ne.symm,xb⟩
  have dx := rest x xz
  have nx : inside G R x ≠ 5 := by
    intro d
    obtain ⟨a,b⟩ := five_universal G p rc xb dx d _ zb zx.symm
    omega
  have xc : x ∈ C := mem_filter.mpr ⟨xz,nx⟩
  have sub : links G (B.erase z) x ⊆ C.erase x := by
    intro y hy
    obtain ⟨yz,xy⟩ := mem_filter.mp hy
    refine mem_erase.mpr ⟨xy.ne.symm,mem_filter.mpr ⟨yz,?_⟩⟩
    intro a
    exact nx (five_universal G p rc (mem_erase.mp yz).2 (rest _ yz) a _ xb xy.symm).1
  have le := card_le_card sub
  rw [link_card,card_erase_of_mem xc] at le
  have d := inside_erase G zb x
  rw [if_pos zx] at d
  have := five_low G p rc bc xb dx nx
  omega

lemma pair_layer (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V)
    {A U J : Finset V} (l : Layers G A U J) :
    PairLayer G (roots G J) (J \ roots G J) := by
  have sub : roots G J ⊆ J := filter_subset _ _
  refine ⟨(roots_split G l rfl rfl).1,?_⟩
  intro x xb dx r hr s hs ne rx sx
  obtain ⟨y,yj,dy,ry,sy,xy⟩ := pair_witness G h hn n l hr hs ne.symm
    (mem_sdiff.mp xb).1 ((inside_split G sub x).trans dx) rx sx.symm
  have out : y ∉ roots G J := by
    intro a
    have d := (mem_filter.mp a).2
    omega
  exact ⟨y,mem_sdiff.mpr ⟨yj,out⟩,(inside_split G sub y).symm.trans dy,xy,ry,sy⟩

lemma eleven_four (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V)
    {A U J : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62) :
    (roots G J).card = 4 ∧ ∀ x ∈ J \ roots G J, inside G J x = 6 := by
  let R := roots G J
  let B := J \ R
  have sub : R ⊆ J := filter_subset _ _
  have bc : B.card = J.card-R.card := card_sdiff_of_subset sub
  have p : PairLayer G R B := pair_layer G h hn n l
  obtain ⟨deg,lb,s⟩ := roots_split G l (R := R) (B := B) rfl rfl
  have rd : ∀ x ∈ R, inside G J x = 5 := fun x hx => (mem_filter.mp hx).2
  have ind : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y :=
    fun x hx y hy => l.independent _ (sub hx) _ (sub hy) (rd _ hx) (rd _ hy)
  have hi := independent_count G sub rd ind
  have lo : 6 * J.card ≤ twice G J + R.card := min_five_count G l.deg₂
  by_cases c : R.card = 4
  · exact ⟨c,regular_lower G (S := B) lb (by omega)⟩
  exfalso
  have sp : ∀ x, inside G B x + inside G R x = inside G J x :=
    fun x => (inside_split G sub x).symm
  by_cases d : R.card = 5
  · obtain ⟨z,zb,dz,rest⟩ := almost_regular G (S := B) lb (by omega)
    exact five_exclude G p d (by omega) zb ((sp z).trans dz) (fun y hy => (sp y).trans (rest y hy))
  have rc : R.card = 6 := by omega
  have ex : ∃ x ∈ B, inside G J x = 6 := by
    by_contra! bad
    have l7 : ∀ x ∈ B, 7 ≤ inside G J x := by
      intro x xb
      have := lb x xb
      have := bad x xb
      omega
    have a := sum_le_sum l7
    rw [sum_const,smul_eq_mul] at a
    omega
  obtain ⟨x,xb,dx⟩ := ex
  have all : inside G R x = 6 := by
    rw [← rc]
    apply inside_universal G
    intro r hr
    exact all_links G ((deg _ hr).trans (by omega : 5 = B.card)) _ xb
  have eq := (sp x).trans dx
  obtain ⟨y,yb,_,xy,_⟩ := pair_mate G p xb eq (by omega)
  have := (inside_pos G).mpr (show ∃ z ∈ B, G.Adj x z from ⟨y,yb,xy⟩)
  omega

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

lemma optimum_move {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V} (hm : Densest G A)
    {T : Finset V} (size : T.card = A.card) (e : twice G T = twice G A) :
    Densest G T := by
  intro U hu
  rw [e]
  exact hm U (hu.trans size)

lemma optimum_degrees {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V} (hm : Densest G A)
    {T : Finset V} (size : T.card = A.card+1) (e : twice G T = twice G A + 10) :
    ∀ x ∈ T, 5 ≤ inside G T x := by
  intro x hx
  obtain ⟨s,t⟩ := delete_data G hx
  have := hm (T.erase x) (by omega)
  omega

lemma any_second (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (_n : 16 ≤ Fintype.card V)
    {A U J T : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62)
    (tc : T.card = 11) (te : twice G T = 62) :
    ∃ X Y, Layers G X Y T := by
  have ord := l.order
  have sz := l.second
  have sz' := l.first
  have e := l.edges₂
  have e' := l.edges₁
  have d := optimum_degrees G (T := T) l.max₁ (by omega) (by omega)
  have tr : 0 < (roots G T).card := by
    have a : 6*T.card ≤ twice G T + (roots G T).card := min_five_count G d
    omega
  obtain ⟨x,hx⟩ := card_pos.mp tr
  obtain ⟨xt,dx⟩ := mem_filter.mp hx
  obtain ⟨a,b⟩ := delete_data G xt
  have d' := optimum_degrees G (T := T.erase x) l.max₀ (by omega) (by omega)
  have ur : 0 < (roots G (T.erase x)).card := by
    have c : 6*(T.erase x).card ≤ twice G (T.erase x) + (roots G (T.erase x)).card :=
      min_five_count G d'
    omega
  obtain ⟨y,hy⟩ := card_pos.mp ur
  obtain ⟨yu,dy⟩ := mem_filter.mp hy
  obtain ⟨c,f⟩ := delete_data G yu
  have core : Core G ((T.erase x).erase y) := by
    refine ⟨card_pos.mp (by omega),?_⟩
    intro z hz
    have d₀ := d' z (mem_erase.mp hz).2
    have d₁ := inside_erase G yu z
    split at d₁ <;> omega
  refine ⟨(T.erase x).erase y,T.erase x,by omega,by omega,by omega,erase_subset y (T.erase x),erase_subset x T,
    optimum_move G l.max₀ (by omega) (by omega),optimum_move G l.max₁ (by omega) (by omega),
    optimum_move G l.max₂ (by omega) (by omega),core,strong_weak G h hn core,by omega,by omega,
    d',d,?_,?_⟩
  · intro z hz w hw dz dw zw
    exact low_triangle G h hn l.max₀ (by omega) (by rw [card_compl];omega)
      (by omega) (by omega) d' hz hw dz dw zw
  · intro z hz w hw dz dw
    exact independent_roots G l.max₀ (by omega) (by omega) hz hw dz dw

lemma twelve_cap (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 17 ≤ Fintype.card V) {A U J : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62) (H : Finset V) (hc : H.card = 12) :
    twice G H ≤ 72 := by
  by_contra! bad
  have ord := l.order
  have j := l.second
  have size := card_compl H
  have a := degree_count G h H
  have b := degree_count G h Hᶜ
  rw [cut_symm] at b
  have upper := small_set_cap G h hn Hᶜ (by omega) (by rw [compl_compl];omega)
  obtain ⟨k,hk⟩ := twice_even G H
  have he : twice G H = 74 := by omega
  have low : ∀ x ∈ H, 6 ≤ inside G H x := by
    intro x hx
    obtain ⟨c,d⟩ := delete_data G hx
    have := l.max₂ (H.erase x) (by omega)
    omega
  let C := H.filter (fun x => inside G H x = 6)
  have many : 10 ≤ C.card := by
    have aux : ∀ x ∈ H, 7 ≤ inside G H x + if inside G H x = 6 then 1 else 0 := by
      intro x hx
      have := low _ hx
      split <;> omega
    have q := sum_le_sum aux
    rw [sum_add_distrib,sum_boole,Nat.cast_id,sum_const,smul_eq_mul] at q
    unfold C
    unfold twice at he
    omega
  have heavy : ∃ y ∈ H, inside G H y ≠ 6 := by
    by_contra! all
    unfold twice at he
    rw [sum_congr rfl all,sum_const,smul_eq_mul,hc] at he
    omega
  obtain ⟨y,hy,ne⟩ := heavy
  have dy := low _ hy
  have adjacent : ∀ x ∈ C, G.Adj x y := by
    intro x hx
    obtain ⟨xh,dx⟩ := mem_filter.mp hx
    have yx : y ≠ x := by intro eq;subst y;exact ne dx
    obtain ⟨c,d⟩ := delete_data G xh
    obtain ⟨X,Y,t⟩ := any_second G h hn (by omega) l jc je
      (T := H.erase x) (by omega) (by omega)
    obtain ⟨_,s⟩ := eleven_four G h hn (by omega) t (by omega) (by omega)
    by_contra miss
    have e := inside_erase G xh y
    rw [if_neg miss] at e
    have q : y ∉ roots G (H.erase x) := by
      intro r
      have := (mem_filter.mp r).2
      omega
    have := s y (mem_sdiff.mpr ⟨mem_erase.mpr ⟨yx,hy⟩,q⟩)
    omega
  have t := inside_universal G adjacent
  have m := inside_mono G (subset_univ C) y
  rw [h y] at m
  omega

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

structure FourBySeven (R B : Finset V) : Prop extends PairLayer G R B where
  rc : R.card = 4
  bc : B.card = 7
  deg : ∀ w ∈ B, inside G B w + inside G R w = 6

def fullPoints (R B : Finset V) := B.filter (fun w => inside G R w = 4)

lemma internal_bound {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {x : V} (hx : x ∈ S) : inside G S x + 1 ≤ S.card := by
  have a := inside_erase G hx x
  simp at a
  have b := inside_card G (S.erase x) x
  rw [card_erase_of_mem hx] at b
  have := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  omega

lemma full_mate {R B : Finset V} (p : FourBySeven G R B)
    {x : V} (xh : x ∈ fullPoints G R B) :
    1 ≤ inside G (fullPoints G R B) x := by
  obtain ⟨xb,d⟩ := mem_filter.mp xh
  obtain ⟨y,yb,_,xy,cover⟩ := pair_mate G p.toPairLayer xb (p.deg _ xb) d.ge
  have e : inside G R y = R.card := inside_universal G fun r hr =>
    cover _ hr (all_links G (d.trans p.rc.symm) _ hr).symm
  exact (inside_pos G).mpr ⟨y,mem_filter.mpr ⟨yb,e.trans p.rc⟩,xy⟩

lemma full_count {R B : Finset V} (p : FourBySeven G R B)
    {Z C : Finset V} (z : Z = fullPoints G R B) (c : C = B \ Z) :
    (Z.card = 0 ∨ Z.card = 2) ∧ across G C Z ≤ Z.card := by
  have sub : Z ⊆ B := by rw [z];exact filter_subset _ _
  have deg : ∀ x ∈ Z, inside G R x = 4 := by
    rw [z]
    exact fun _ a => (mem_filter.mp a).2
  have high : ∀ x ∈ Z, 1 ≤ inside G Z x := by
    rw [z];exact fun _ hx => full_mate G p hx
  have bound : ∀ x ∈ Z, inside G C x ≤ 1 := by
    intro x hx
    have a := inside_split G sub x
    rw [← c] at a
    have b := p.deg _ (sub hx)
    have d := deg _ hx
    have e := high _ hx
    omega
  have bz : across G C Z ≤ Z.card := by
    have a := sum_le_sum bound
    rw [sum_const,smul_eq_mul,mul_one] at a
    rw [across_sym]
    exact a
  refine ⟨?_,bz⟩
  have nz : Z.card ≠ 1 := by
    intro eq
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Z.card by omega)
    have a := high _ hx
    have := internal_bound G hx
    omega
  have cr := p.rc
  have bc := p.bc
  have cc : C.card = B.card - Z.card := by rw [c,card_sdiff_of_subset sub]
  have a := across_diff G sub R
  rw [← c,across_sym G R Z,across_sym G R C] at a
  have b : across G Z R = Z.card * 4 := by
    unfold across
    rw [sum_congr rfl deg,sum_const,smul_eq_mul]
  have d : across G R B = R.card * 5 := by
    unfold across
    rw [sum_congr rfl p.roots,sum_const,smul_eq_mul]
  have e : ∀ x ∈ C, inside G C x + inside G Z x + inside G R x = 6 := by
    intro x hx
    rw [c, ← inside_split G sub]
    rw [c] at hx
    exact p.deg _ (mem_sdiff.mp hx).1
  have sum : twice G C + across G C Z + across G C R = C.card*6 := by
    unfold twice across
    rw [← sum_add_distrib,← sum_add_distrib,sum_congr rfl e,sum_const,smul_eq_mul]
  have q := twice_cap G C
  have := card_le_card sub
  have low : 5 ≤ C.card := by
    by_contra! bad
    have cap : C.card * (C.card - 1) ≤ C.card * 3 :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  omega

structure FiveDiagram (R B Z C : Finset V) : Prop extends FourBySeven G R B where
  full : Z = fullPoints G R B
  split : C = B \ Z
  two : Z.card = 2
  five : C.card = 5
  ext : across G C Z ≤ 2
  rdeg : ∀ r ∈ R, inside G C r = 3
  limit : ∀ x ∈ C, inside G R x ≤ 3
  total : ∀ x ∈ C, inside G C x + inside G Z x + inside G R x = 6

lemma five_diagram {R B Z C : Finset V} (p : FourBySeven G R B)
    (z : Z = fullPoints G R B) (c : C = B \ Z) (two : Z.card = 2) :
    FiveDiagram G R B Z C := by
  have sub : Z ⊆ B := by rw [z];exact filter_subset _ _
  have five : C.card = 5 := by rw [c,card_sdiff_of_subset sub,p.bc,two]
  refine ⟨p,z,c,two,five,by rw [← two];exact (full_count G p z c).2,?_,?_,?_⟩
  · intro r hr
    have a := inside_split G sub r
    have d : inside G Z r = Z.card := by
      apply inside_universal G
      intro x hx
      rw [z] at hx
      exact all_links G ((mem_filter.mp hx).2.trans p.rc.symm) _ hr
    rw [← c,d,two,p.roots _ hr] at a
    omega
  · intro x hx
    rw [c,z] at hx
    obtain ⟨xb,no⟩ := mem_sdiff.mp hx
    have ne : inside G R x ≠ 4 := fun e => no (mem_filter.mpr ⟨xb,e⟩)
    have := inside_card G R x
    rw [p.rc] at this
    omega
  · intro x hx
    rw [c,← inside_split G sub]
    rw [c] at hx
    exact p.deg _ (mem_sdiff.mp hx).1

lemma diagram_free {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B Z C : Finset V} (p : FiveDiagram G R B Z C)
    {D : Finset V} (sub : D ⊆ C) (size : 3 ≤ D.card) :
    ∃ v ∈ D, inside G Z v = 0 := by
  by_contra! bad
  have lo : ∀ v ∈ D, 1 ≤ inside G Z v := by
    intro v hv
    have := bad v hv
    omega
  have a := sum_le_sum lo
  rw [sum_const,smul_eq_mul,mul_one] at a
  have e := sum_sdiff (f := inside G Z) sub
  have f := p.ext
  unfold across at f
  omega

lemma diagram_witness {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B Z C : Finset V} (p : FiveDiagram G R B Z C)
    {x : V} (xc : x ∈ C) (free : inside G Z x = 0)
    {r s : V} (hr : r ∈ R) (hs : s ∈ R) (ne : r ≠ s) (rx : G.Adj r x) (sx : G.Adj s x) :
    ∃ y ∈ C, G.Adj x y ∧ G.Adj r y ∧ G.Adj s y := by
  rw [p.split] at xc ⊢
  have xb := (mem_sdiff.mp xc).1
  obtain ⟨y,yb,_,xy,ry,sy⟩ := p.pairs _ xb (p.deg _ xb) _ hr _ hs ne rx sx
  have yz : y ∉ Z := by
    intro hz
    have t := (inside_pos G).mpr (show ∃ u ∈ Z, G.Adj x u from ⟨_,hz,xy⟩)
    omega
  exact ⟨y,mem_sdiff.mpr ⟨yb,yz⟩,xy,ry,sy⟩

lemma no_duplicate {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B Z C : Finset V} (p : FiveDiagram G R B Z C)
    {x y : V} (xc : x ∈ C) (yc : y ∈ C) (ne : x ≠ y)
    (dx : inside G R x = 3)
    (share : ∀ r ∈ R, G.Adj x r → G.Adj y r) : False := by
  let D := (C.erase x).erase y
  have ye : y ∈ C.erase x := mem_erase.mpr ⟨ne.symm,yc⟩
  have dc : D ⊆ C := fun _ a => (mem_erase.mp (mem_erase.mp a).2).2
  have ds : D.card = 3 := by
    unfold D
    rw [card_erase_of_mem ye,card_erase_of_mem xc,p.five]
  obtain ⟨v,vd,free⟩ := diagram_free G p dc ds.ge
  have vc := dc vd
  have d := p.total v vc
  have dc' := internal_bound G vc
  rw [p.five] at dc'
  let L := links G R x
  have lc : L.card = 3 := (link_card G R x).trans dx
  have sub : L ⊆ R := filter_subset _ _
  have c := lower_inside G sub v
  rw [lc,p.rc] at c
  obtain ⟨r,rl,vr⟩ := (inside_pos G).mp (show 0 < inside G L v by omega)
  obtain ⟨hr,xr⟩ := mem_filter.mp rl
  have yr := share _ hr xr
  obtain ⟨s,ss⟩ := card_pos.mp (show 0 < (R \ L).card by
    rw [card_sdiff_of_subset sub,p.rc,lc];decide)
  obtain ⟨hs,out⟩ := mem_sdiff.mp ss
  have xs : ¬ G.Adj x s := fun e => out (mem_filter.mpr ⟨hs,e⟩)
  have ys : ¬ G.Adj y s := by
    intro ys'
    have l : L ⊆ links G R y := by
      intro t ht
      obtain ⟨a,b⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨a,share _ a b⟩
    have eq : L = links G R y := eq_of_subset_of_card_le l (by
      rw [lc, link_card];exact p.limit y yc)
    exact out (by rw [eq];exact mem_filter.mpr ⟨hs,ys'⟩)
  have a := inside_erase G xc s
  have b := inside_erase G ye s
  rw [if_neg xs,p.rdeg s hs] at a
  rw [if_neg ys] at b
  have sd : inside G D s = D.card := by rw [ds];unfold D;omega
  have rs : r ≠ s := fun e => out (e ▸ rl)
  obtain ⟨w,wc,vw,rw',sw⟩ := diagram_witness G p vc free hr hs rs vr.symm (all_links G sd v vd)
  have wd : w ∈ D := mem_erase.mpr ⟨fun e => ys (e ▸ sw.symm),
    mem_erase.mpr ⟨fun e => xs (e ▸ sw.symm),wc⟩⟩
  have dr : inside G D r ≤ 1 := by
    have j := inside_erase G xc r
    have k := inside_erase G ye r
    rw [p.rdeg r hr,if_pos xr] at j
    rw [if_pos yr] at k
    unfold D
    omega
  exact vw.ne (adjacent_unique G dr vd wd vr.symm rw')

lemma many_shared {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B Z C : Finset V} (p : FiveDiagram G R B Z C)
    {x : V} (xc : x ∈ C) (free : inside G Z x = 0) (dx : inside G R x = 3)
    {r : V} (rl : r ∈ links G R x) : 2 ≤ inside G (links G C x) r := by
  obtain ⟨hr,xr⟩ := mem_filter.mp rl
  by_contra! bad
  have c : (links G R x).card = 3 := (link_card G R x).trans dx
  obtain ⟨s,ss⟩ := card_pos.mp (show 0 < ((links G R x).erase r).card by
    rw [card_erase_of_mem rl,c];decide)
  obtain ⟨sr,sl⟩ := mem_erase.mp ss
  obtain ⟨hs,xs⟩ := mem_filter.mp sl
  obtain ⟨y,yc,xy,ry,_⟩ := diagram_witness G p xc free hr hs sr.symm xr.symm xs.symm
  apply no_duplicate G p xc yc xy.ne dx
  intro t ht xt
  by_cases eq : r = t
  · exact eq ▸ ry.symm
  obtain ⟨z,zc,xz,rz,tz⟩ := diagram_witness G p xc free hr ht eq xr.symm xt.symm
  have le : inside G (links G C x) r ≤ 1 := by omega
  rw [adjacent_unique G le (mem_filter.mpr ⟨yc,xy⟩) (mem_filter.mpr ⟨zc,xz⟩) ry rz]
  exact tz.symm

lemma triple_miss {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B Z C : Finset V} (p : FiveDiagram G R B Z C)
    {x w : V} (xc : x ∈ C) (free : inside G Z x = 0) (dx : inside G R x = 3)
    (wc : w ∈ C) (ne : w ≠ x) (miss : ¬ G.Adj x w) :
    inside G R w ≤ 1 ∧ 2 ≤ inside G Z w := by
  have none : inside G (links G R x) w = 0 := by
    by_contra bad
    obtain ⟨r,rl,wr⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
    obtain ⟨hr,xr⟩ := mem_filter.mp rl
    have a := inside_erase G xc r
    have b := inside_erase G (mem_erase.mpr ⟨ne,wc⟩ : w ∈ C.erase x) r
    rw [if_pos xr,p.rdeg _ hr] at a
    rw [if_pos wr] at b
    have l : links G C x ⊆ (C.erase x).erase w := by
      intro v hv
      obtain ⟨vc,xv⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨fun e => miss (e ▸ xv),mem_erase.mpr ⟨xv.ne.symm,vc⟩⟩
    have t := inside_mono G l r
    have := many_shared G p xc free dx rl
    omega
  have low := lower_inside G (show links G R x ⊆ R from filter_subset _ _) w
  rw [link_card,dx,p.rc,none] at low
  have a := inside_erase G xc w
  rw [if_neg miss] at a
  have d := internal_bound G (mem_erase.mpr ⟨ne,wc⟩ : w ∈ C.erase x)
  rw [card_erase_of_mem xc,p.five] at d
  have := p.total w wc
  omega

lemma missing_other {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V} {x : V} (xc : x ∈ C)
    (gap : inside G C x + 1 < C.card) :
    ∃ w ∈ C, w ≠ x ∧ ¬ G.Adj x w := by
  by_contra! bad
  have a := inside_universal G (S := C.erase x) (x := x) (fun v hv =>
    (bad _ (mem_erase.mp hv).2 (mem_erase.mp hv).1).symm)
  rw [card_erase_of_mem xc] at a
  have b := inside_erase G xc x
  simp at b
  omega

lemma five_contact {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B Z C : Finset V} (p : FiveDiagram G R B Z C)
    {x : V} (xc : x ∈ C) (dx : inside G R x = 3) : 1 ≤ inside G Z x := by
  by_contra! bad
  have free : inside G Z x = 0 := by omega
  obtain ⟨w,wc,ne,miss⟩ := missing_other G xc (by
    have := p.total _ xc
    rw [p.five];omega)
  obtain ⟨low,two⟩ := triple_miss G p xc free dx wc ne miss
  have only : ∀ z ∈ C, 2 ≤ inside G Z z → z = w := by
    intro z zc high
    by_contra no
    have a := sum_erase_add C (inside G Z) wc
    have b := sum_erase_add (C.erase w) (inside G Z) (mem_erase.mpr ⟨no,zc⟩)
    have e := p.ext
    unfold across at e
    omega
  have c : w ∈ C.erase x := mem_erase.mpr ⟨ne,wc⟩
  let D := (C.erase x).erase w
  have dc : D.card = 3 := by
    unfold D;rw [card_erase_of_mem c,card_erase_of_mem xc,p.five]
  have rest : ∀ y ∈ D, inside G R y ≤ 2 := by
    intro y hy
    obtain ⟨yw,ye⟩ := mem_erase.mp hy
    obtain ⟨yx,yc⟩ := mem_erase.mp ye
    have dy : inside G Z y = 0 := by
      have a := sum_erase_add C (inside G Z) wc
      have b := sum_erase_add (C.erase w) (inside G Z) (mem_erase.mpr ⟨yw,yc⟩)
      have e := p.ext
      unfold across at e
      omega
    by_contra! high
    have triple : inside G R y = 3 := by have := p.limit _ yc;omega
    obtain ⟨t,tc,ty,yt⟩ := missing_other G yc (by
      have := p.total _ yc
      rw [p.five];omega)
    have tw := only t tc (triple_miss G p yc dy triple tc ty yt).2
    subst t
    have h1 := inside_erase G xc w
    have h2 := inside_erase G ye w
    rw [if_neg miss] at h1
    rw [if_neg yt] at h2
    have h3 := internal_bound G (mem_erase.mpr ⟨yw.symm,c⟩ : w ∈ (C.erase x).erase y)
    rw [card_erase_of_mem ye,card_erase_of_mem xc,p.five] at h3
    have h4 := inside_card G Z w
    rw [p.two] at h4
    have := p.total _ wc
    omega
  have a := sum_le_sum rest
  rw [sum_const,smul_eq_mul,dc] at a
  have b := sum_erase_add C (inside G R) xc
  have e := sum_erase_add (C.erase x) (inside G R) c
  rw [cross_sum G C R,sum_congr rfl p.rdeg,sum_const,smul_eq_mul,p.rc] at b
  unfold D at a
  omega

lemma diagram_false {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B Z C : Finset V} (p : FiveDiagram G R B Z C) : False := by
  let D := C.filter (fun x => inside G R x = 3)
  let E := C \ D
  have sub : D ⊆ C := filter_subset _ _
  have lo : ∀ x ∈ D, 1 ≤ inside G Z x :=
    fun _ hx => five_contact G p (sub hx) (mem_filter.mp hx).2
  have top : ∀ x ∈ E, inside G R x ≤ 2 := by
    intro x hx
    obtain ⟨xc,ne⟩ := mem_sdiff.mp hx
    have d : inside G R x ≠ 3 := fun a => ne (mem_filter.mpr ⟨xc,a⟩)
    have := p.limit _ xc
    omega
  have cr : across G C R = 12 := by
    rw [across_sym]
    unfold across
    rw [sum_congr rfl p.rdeg,sum_const,smul_eq_mul,p.rc]
  have dr : across G D R = D.card * 3 := by
    have a : ∀ x ∈ D, inside G R x = 3 := fun _ hx => (mem_filter.mp hx).2
    unfold across
    rw [sum_congr rfl a,sum_const,smul_eq_mul]
  have e := p.ext
  have cs := p.five
  have ec : E.card = C.card - D.card := card_sdiff_of_subset sub
  have a : across G D Z + across G E Z = across G C Z := by
    rw [across_sym G D Z,across_sym G E Z,across_sym G C Z]
    exact (across_diff G sub Z).symm
  have b : across G D R + across G E R = across G C R := by
    rw [across_sym G D R,across_sym G E R,across_sym G C R]
    exact (across_diff G sub R).symm
  have c : D.card ≤ across G D Z := by
    have := sum_le_sum lo
    rwa [sum_const,smul_eq_mul,mul_one] at this
  have d : across G E R ≤ E.card * 2 := by
    have := sum_le_sum top
    rwa [sum_const,smul_eq_mul] at this
  have nd : D.card = 2 := by omega
  have ne : E.card = 3 := by omega
  have ez : ∀ y ∈ E, inside G Z y = 0 := by
    intro y hy
    have t := sum_erase_add E (inside G Z) hy
    change _ + _ = across G E Z at t
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
  have all : E ⊆ links G C x := by
    intro y hy
    obtain ⟨yc,out⟩ := mem_sdiff.mp hy
    have xy : x ≠ y := fun eq => out (eq ▸ hx)
    have t := p.total _ yc
    have u := top y hy
    have v := ez y hy
    have w := inside_erase G yc y
    simp at w
    have k := internal_bound G yc
    have s : inside G (C.erase y) y = (C.erase y).card := by rw [card_erase_of_mem yc];omega
    exact mem_filter.mpr ⟨yc,(all_links G s x (mem_erase.mpr ⟨xy,sub hx⟩)).symm⟩
  have f := card_le_card all
  rw [link_card] at f
  have j := lo x hx
  have k := p.total x (sub hx)
  have m := (mem_filter.mp hx).2
  omega

lemma no_full {R B : Finset V} (p : FourBySeven G R B) :
    ∀ x ∈ B, inside G R x ≤ 3 := by
  intro x hx
  have a := inside_card G R x
  rw [p.rc] at a
  by_contra! bad
  have t : x ∈ fullPoints G R B := mem_filter.mpr ⟨hx,by omega⟩
  have c := card_pos.mpr (show (fullPoints G R B).Nonempty from ⟨_,t⟩)
  have e := (full_count G p rfl rfl).1
  exact diagram_false G (five_diagram G p rfl rfl (by omega))

lemma four_seven (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A U J : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62) :
    FourBySeven G (roots G J) (J \ roots G J) := by
  obtain ⟨rc,bd⟩ := eleven_four G h hn n l jc je
  have sub : roots G J ⊆ J := filter_subset _ _
  exact ⟨pair_layer G h hn n l,rc,by rw [card_sdiff_of_subset sub,jc,rc],
    fun _ hw => (inside_split G sub _).symm.trans (bd _ hw)⟩

lemma nonuniversal (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A U J : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62) :
    ∀ z ∈ J \ roots G J, inside G (roots G J) z ≤ 3 :=
  no_full G (four_seven G h hn n l jc je)

lemma seven_bounds {R B : Finset V} (p : FourBySeven G R B) (D : Finset V)
    (sub : D ⊆ B) : across G D R ≤ 3*D.card ∧ 3*D.card ≤ across G D R + 1 ∧
      across G D B + across G D R = 6*D.card := by
  have up : ∀ S ⊆ B, across G S R ≤ 3*S.card := by
    intro S sb
    have a := sum_le_sum (show ∀ x ∈ S, inside G R x ≤ 3 from fun _ hx => no_full G p _ (sb hx))
    rw [sum_const,smul_eq_mul,mul_comm] at a
    exact a
  have total : across G B R = 20 := by
    rw [across_sym]
    unfold across
    rw [sum_congr rfl p.roots,sum_const,smul_eq_mul,p.rc]
  have d := up (B \ D) (fun _ hz => (mem_sdiff.mp hz).1)
  rw [card_sdiff_of_subset sub,p.bc] at d
  have c : across G B R = across G D R + across G (B \ D) R :=
    sum_sdiff (f := inside G R) sub |>.symm.trans (Nat.add_comm _ _)
  have size := card_le_card sub
  rw [p.bc] at size
  refine ⟨up D sub,by omega,?_⟩
  unfold across
  rw [← sum_add_distrib,sum_congr rfl (show ∀ x ∈ D,
      inside G B x + inside G R x = 6 from fun _ hx => p.deg _ (sub hx)),sum_const,smul_eq_mul,mul_comm]

lemma seven_four_cap {R B : Finset V} (p : FourBySeven G R B)
    {D : Finset V} (sub : D ⊆ B) (sz : D.card = 4) : twice G D ≤ 10 := by
  have bc := p.bc
  have total := seven_bounds G p B Subset.rfl
  have rr : across G B R = 20 := by
    rw [across_sym]
    unfold across
    rw [sum_congr rfl p.roots,sum_const,smul_eq_mul,p.rc]
  have c := seven_bounds G p D sub
  have d := twice_diff G sub
  have e := twice_cap G (B \ D)
  rw [card_sdiff_of_subset sub,bc,sz] at e
  have bb : twice G B = 22 := by
    change across G B B = 22
    omega
  obtain ⟨k,hk⟩ := twice_even G D
  omega

lemma common_four {R B : Finset V} (p : FourBySeven G R B)
    {r s : V} (hr : r ∈ R) (hs : s ∈ R) (ne : r ≠ s)
    {D : Finset V} (sub : D ⊆ B) (size : D.card = 4)
    (shared : ∀ w ∈ D, G.Adj r w ∧ G.Adj s w) :
    (∀ w ∈ D, inside G R w = 3) ∧
    ∀ t ∈ R, t ≠ r → t ≠ s → inside G D t = 2 := by
  let L := (R.erase r).erase s
  have sr : s ∈ R.erase r := mem_erase.mpr ⟨ne.symm,hs⟩
  have lc : L.card = 2 := by
    unfold L;rw [card_erase_of_mem sr,card_erase_of_mem hr,p.rc]
  have deg : ∀ w ∈ D, inside G R w = 2 + inside G L w := by
    intro w hw
    obtain ⟨a,b⟩ := shared _ hw
    unfold L
    rw [inside_erase G hr w,inside_erase G sr w,if_pos a,if_pos b]
    omega
  have lo : ∀ t ∈ L, 2 ≤ inside G D t := by
    intro t ht
    have a := lower_inside G sub t
    rw [p.roots _ (mem_erase.mp (mem_erase.mp ht).2).2,p.bc,size] at a
    omega
  have a : ∀ w ∈ D, inside G L w ≤ 1 := by
    intro w hw
    have u := no_full G p w (sub hw)
    have d := deg w hw
    omega
  have t := sum_le_sum a
  rw [sum_const,smul_eq_mul,mul_one,size,cross_sum] at t
  have u := sum_le_sum lo
  rw [sum_const,smul_eq_mul,lc] at u
  have eq : ∀ t ∈ L, inside G D t = 2 := regular_lower G lo (by rw [lc];omega)
  refine ⟨?_,fun t ht tr ts => eq t (mem_erase.mpr ⟨ts,mem_erase.mpr ⟨tr,ht⟩⟩)⟩
  intro w hw
  have b : ∑ z ∈ D.erase w, inside G L z ≤ ∑ _z ∈ D.erase w, 1 :=
    sum_le_sum fun z hz => a z (mem_erase.mp hz).2
  rw [sum_const,smul_eq_mul,card_erase_of_mem hw,size] at b
  have c := sum_erase_add D (inside G L) hw
  rw [cross_sum G D L] at c
  have := deg w hw
  have := a w hw
  omega

lemma common_cross {R B : Finset V} (p : FourBySeven G R B)
    {r s : V} (hr : r ∈ R) (hs : s ∈ R) (ne : r ≠ s)
    {D : Finset V} (sub : D ⊆ B) (size : D.card = 4)
    (shared : ∀ w ∈ D, G.Adj r w ∧ G.Adj s w)
    {x : V} (xc : x ∈ B \ D) (rx : G.Adj r x) :
    2 ≤ inside G D x := by
  obtain ⟨full,each⟩ := common_four G p hr hs ne sub size shared
  let L := (R.erase r).erase s
  have sr : s ∈ R.erase r := mem_erase.mpr ⟨ne.symm,hs⟩
  have lc : L.card = 2 := by
    unfold L;rw [card_erase_of_mem sr,card_erase_of_mem hr,p.rc]
  have rd : inside G D r = 4 := (inside_universal G (fun z hz => (shared z hz).1.symm)).trans size
  have rb := inside_split G sub r
  rw [rd,p.roots _ hr] at rb
  have witness : ∀ t ∈ L, ∃ y ∈ D, G.Adj x y ∧ G.Adj t y := by
    intro t ht
    obtain ⟨ts,h⟩ := mem_erase.mp ht
    obtain ⟨tr,rt⟩ := mem_erase.mp h
    have a := inside_split G sub t
    rw [each _ rt tr ts,p.roots _ rt] at a
    have z : inside G (B \ D) t = (B \ D).card := by
      rw [card_sdiff_of_subset sub,p.bc,size];omega
    have xb := (mem_sdiff.mp xc).1
    obtain ⟨y,yb,_,xy,ry,ty⟩ := p.pairs x xb (p.deg x xb) r hr t rt tr.symm rx
      (all_links G z x xc)
    refine ⟨y,?_,xy,ty⟩
    by_contra bad
    exact xy.ne (adjacent_unique G (show inside G (B \ D) r ≤ 1 by omega) xc
      (mem_sdiff.mpr ⟨yb,bad⟩) rx ry)
  by_contra! bad
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨y,yd,xy,ty⟩ := witness _ ht
  have yl : inside G L y = L.card := by
    apply inside_universal G
    intro z hz
    obtain ⟨w,wd,xw,zw⟩ := witness _ hz
    rw [adjacent_unique G (show inside G D x ≤ 1 by omega) yd wd xy xw]
    exact zw
  have a := inside_erase G hr y
  have b := inside_erase G sr y
  rw [if_pos (shared y yd).1,full y yd] at a
  rw [if_pos (shared y yd).2] at b
  rw [lc] at yl
  unfold L at yl
  omega

lemma common_sparse {R B : Finset V} (p : FourBySeven G R B)
    {r s : V} (hr : r ∈ R) (hs : s ∈ R) (ne : r ≠ s)
    {D : Finset V} (sub : D ⊆ B) (size : D.card = 4)
    (shared : ∀ w ∈ D, G.Adj r w ∧ G.Adj s w) :
    twice G D ≤ 6 := by
  have all : ∀ x ∈ B \ D, 2 ≤ inside G D x := by
    intro x xc
    by_cases rx : G.Adj r x
    · exact common_cross G p hr hs ne sub size shared xc rx
    by_cases sx : G.Adj s x
    · exact common_cross G p hs hr ne.symm sub size (fun _ hw => (shared _ hw).symm) xc sx
    have a := p.deg _ (mem_sdiff.mp xc).1
    have b := inside_split G sub x
    have c := internal_bound G xc
    rw [card_sdiff_of_subset sub,p.bc,size] at c
    have sr : s ∈ R.erase r := mem_erase.mpr ⟨ne.symm,hs⟩
    have d := inside_card G ((R.erase r).erase s) x
    rw [card_erase_of_mem sr,card_erase_of_mem hr,p.rc] at d
    rw [inside_erase G hr x,inside_erase G sr x,if_neg rx,if_neg sx] at a
    omega
  have a := sum_le_sum all
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,p.bc,size,cross_sum] at a
  have e : ∀ x ∈ D, inside G (B \ D) x + inside G D x = 3 := by
    intro x hx
    have d := p.deg x (sub hx)
    rw [inside_split G sub x,(common_four G p hr hs ne sub size shared).1 x hx] at d
    omega
  have f := sum_congr rfl e
  rw [sum_add_distrib,sum_const,smul_eq_mul,size] at f
  unfold twice
  omega

lemma fourth_common {R B : Finset V} (p : FourBySeven G R B)
    {r s : V} (hr : r ∈ R) (hs : s ∈ R) (ne : r ≠ s)
    {T : Finset V} (sub : T ⊆ B) (size : T.card = 3)
    (shared : ∀ w ∈ T, G.Adj r w ∧ G.Adj s w)
    (tri : ∀ w ∈ T, inside G T w = 2)
    {y : V} (yb : y ∈ B) (ry : G.Adj r y) (sy : G.Adj s y)
    (hit : 0 < inside G T y) : y ∈ T := by
  by_contra bad
  have e := common_sparse G p hr hs ne (D := insert y T)
    (by intro v hv;rcases mem_insert.mp hv with rfl|b;exact yb;exact sub b)
    (by rw [card_insert_of_notMem bad,size]) (by
      intro v hv
      rcases mem_insert.mp hv with rfl|b
      · exact ⟨ry,sy⟩
      · exact shared v b)
  rw [twice_insert G bad] at e
  have d : twice G T = 6 := by
    unfold twice
    rw [sum_congr rfl tri,sum_const,smul_eq_mul,size]
  omega

lemma common_triangle_false {R B : Finset V} (p : FourBySeven G R B)
    {r s : V} (hr : r ∈ R) (hs : s ∈ R) (ne : r ≠ s)
    {T : Finset V} (sub : T ⊆ B) (size : T.card = 3)
    (shared : ∀ w ∈ T, G.Adj r w ∧ G.Adj s w)
    (tri : ∀ w ∈ T, inside G T w = 2) : False := by
  let L := (R.erase r).erase s
  have sr : s ∈ R.erase r := mem_erase.mpr ⟨ne.symm,hs⟩
  have lc : L.card = 2 := by
    unfold L;rw [card_erase_of_mem sr,card_erase_of_mem hr,p.rc]
  have bound : ∀ w ∈ T, inside G L w ≤ 1 := by
    intro w hw
    have d := no_full G p w (sub hw)
    rw [inside_erase G hr w,inside_erase G sr w,if_pos (shared w hw).1,if_pos (shared w hw).2] at d
    unfold L
    omega
  have a := sum_le_sum bound
  rw [sum_const,smul_eq_mul,size,cross_sum] at a
  have ex : ∃ t ∈ L, inside G T t ≤ 1 := by
    by_contra! bad
    have two : ∀ t ∈ L, 2 ≤ inside G T t := fun t ht => bad t ht
    have := sum_le_sum two
    rw [sum_const,smul_eq_mul,lc] at this
    omega
  obtain ⟨t,ht,td⟩ := ex
  obtain ⟨ts,et⟩ := mem_erase.mp ht
  obtain ⟨tr,rt⟩ := mem_erase.mp et
  have c := lower_inside G sub t
  rw [p.roots _ rt,p.bc,size] at c
  obtain ⟨w,wt,tw⟩ := (inside_pos G).mp (show 0 < inside G T t by omega)
  obtain ⟨rw',sw⟩ := shared w wt
  have wb := sub wt
  obtain ⟨y,yb,_,wy,ty,ry⟩ := p.pairs w wb (p.deg w wb) t rt r hr tr tw rw'
  obtain ⟨z,zb,_,wz,tz,sz⟩ := p.pairs w wb (p.deg w wb) t rt s hs ts tw sw
  have yo : y ∈ B \ T := mem_sdiff.mpr ⟨yb,fun yt =>
    wy.ne (adjacent_unique G td wt yt tw ty)⟩
  have zo : z ∈ B \ T := mem_sdiff.mpr ⟨zb,fun zt =>
    wz.ne (adjacent_unique G td wt zt tw tz)⟩
  have one : inside G (B \ T) w ≤ 1 := by
    have d := p.deg w wb
    rw [inside_split G sub w,tri w wt,inside_erase G hr w,inside_erase G sr w,
        if_pos rw',if_pos sw] at d
    have e := (inside_pos G).mpr (show ∃ u ∈ L, G.Adj w u from ⟨_,ht,tw.symm⟩)
    unfold L at e
    omega
  have yz := adjacent_unique G one yo zo wy wz
  subst z
  exact (mem_sdiff.mp yo).2 (fourth_common G p hr hs ne sub size shared tri yb ry sz
    ((inside_pos G).mpr ⟨_,wt,wy.symm⟩))

lemma low_four_false (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 17 ≤ Fintype.card V) {A U J : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62)
    {S K : Finset V} (sc : S.card = 10) (se : twice G S = 52)
    (sub : K ⊆ S) (kc : K.card = 4)
    (low : ∀ z ∈ K, inside G S z = 5) (clique : ∀ z ∈ K, inside G K z = 3) : False := by
  have a := l.order
  have b := l.first
  have c := l.second
  have d := l.edges₁
  have e := l.edges₂
  have ds := optimum_degrees G (T := S) l.max₀ (by omega) (by omega)
  have ms := optimum_move G (T := S) l.max₁ (by omega) (by omega)
  have co : Core G S := ⟨card_pos.mp (by omega),fun z hz => le_trans (by decide : 4 ≤ 5) (ds _ hz)⟩
  obtain ⟨x,hx,_,_,ei,_⟩ := layer_next G h hn ms co (by rw [card_compl];omega)
    (by rw [card_compl];omega) (by rw [card_compl];omega)
  let L := insert x S
  have xs := mem_compl.mp hx
  have lc : L.card = 11 := by unfold L;rw [card_insert_of_notMem xs,sc]
  have le : twice G L = 62 := by rw [show L = insert x S from rfl,ei,se]
  obtain ⟨P,Q,l'⟩ := any_second G h hn (by omega) l jc je lc le
  have p := four_seven G h hn (by omega) l' lc le
  have xr : x ∈ roots G L := by
    have dx := inside_erase G (mem_insert_self x S) x
    rw [erase_insert xs] at dx
    simp at dx
    rw [twice_insert G xs] at ei
    exact mem_filter.mpr ⟨mem_insert_self _ _,dx.trans (by omega)⟩
  have member : K ⊆ L := Subset.trans sub (subset_insert x S)
  have common : ∀ z ∈ K, z ∉ roots G L → G.Adj x z := by
    intro z hz nz
    by_contra miss
    apply nz
    have dz := inside_erase G (mem_insert_self x S) z
    rw [if_neg miss,erase_insert xs,low z hz] at dz
    exact mem_filter.mpr ⟨member hz,dz⟩
  by_cases full : K ⊆ L \ roots G L
  · have cap := seven_four_cap G p full kc
    unfold twice at cap
    rw [sum_congr rfl clique,sum_const,smul_eq_mul,kc] at cap
    omega
  have ex : ∃ z ∈ K, z ∈ roots G L := by
    by_contra! bad
    exact full (fun z hz => mem_sdiff.mpr ⟨member hz,bad _ hz⟩)
  obtain ⟨y,hy,yr⟩ := ex
  have xy : x ≠ y := fun eq => xs (eq.symm ▸ sub hy)
  have adj : ∀ z ∈ K.erase y, G.Adj y z := by
    apply all_links G
    have q := inside_erase G hy y
    simp at q
    rw [card_erase_of_mem hy,kc,← q,clique y hy]
  have all : K.erase y ⊆ L \ roots G L := by
    intro z hz
    have zj := member (mem_erase.mp hz).2
    exact mem_sdiff.mpr ⟨zj,fun zr => l'.independent y (member hy) z zj
      (mem_filter.mp yr).2 (mem_filter.mp zr).2 (adj z hz)⟩
  apply common_triangle_false G p xr yr xy all (by rw [card_erase_of_mem hy,kc])
  · intro z hz
    exact ⟨common z (mem_erase.mp hz).2 (mem_sdiff.mp (all hz)).2,adj z hz⟩
  · intro z hz
    have t := inside_erase G hy z
    rw [if_pos (adj z hz),clique z (mem_erase.mp hz).2] at t
    omega

lemma light_four_false (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 17 ≤ Fintype.card V) {A U J : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62)
    {H : Finset V} (hc : H.card = 12) (he : twice G H = 72) :
    ∀ K : Finset V, K ⊆ H → K.card = 4 → (∀ z ∈ K, inside G H z = 6) →
      (∀ z ∈ K, inside G K z = 3) → False := by
  intro K sub kc d k
  have r := twice_diff G sub
  unfold across at r
  have ek : twice G K = 12 := by
    unfold twice
    rw [sum_congr rfl k,sum_const,smul_eq_mul,kc]
  rw [sum_congr rfl d,sum_const,smul_eq_mul,kc,ek,he] at r
  have size : (H \ K).card = 8 := by rw [card_sdiff_of_subset sub,kc,hc]
  have comp := card_compl (H \ K)
  have a := degree_count G h (H \ K)
  have b := degree_count G h (H \ K)ᶜ
  rw [cut_symm] at b
  have ord := l.order
  have j := l.second
  have v := l.edges₂
  have large : Fintype.card V = 18 := by
    by_contra bad
    have t := l.max₀ (H \ K)ᶜ (by omega)
    omega
  have s : K ⊆ (H \ K)ᶜ := fun _ hz => mem_compl.mpr fun t => (mem_sdiff.mp t).2 hz
  apply low_four_false G h hn n l jc je (by omega) (by omega) s kc _ k
  intro z hz
  have t := inside_add G h z (H \ K)
  have u := inside_split G sub z
  rw [d z hz,k z hz] at u
  omega

structure ThirdView (H R B L : Finset V) : Prop where
  rc : 2 ≤ R.card
  bc : B.card = R.card
  lc : L.card + B.card + R.card = 12
  rs : R ⊆ H
  bs : B ⊆ H \ R
  ls : L = (H \ R) \ B
  rd : ∀ r ∈ R, inside G H r = 5
  bd : ∀ b ∈ B, inside G H b = 7
  ld : ∀ a ∈ L, inside G H a = 6
  join : ∀ r ∈ R, ∀ b ∈ B, G.Adj r b
  ind : ∀ r ∈ R, ∀ s ∈ R, ¬ G.Adj r s
  privateChild : ∀ a ∈ L, inside G R a ≤ 1
  siblings : ∀ r ∈ R, ∀ a ∈ L, ∀ b ∈ L, G.Adj r a → G.Adj r b → ¬ G.Adj a b
  mate : 3 ≤ R.card → ∀ b ∈ B, 0 < inside G B b
  support : ∀ a ∈ L, ∀ b ∈ L, G.Adj a b → ∀ r ∈ R, ∀ s ∈ R,
    G.Adj r a → G.Adj s b → ∃ w ∈ B, G.Adj a w ∧ G.Adj b w

lemma third_view (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A U J H : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62) (hc : H.card = 12)
    (he : twice G H = 72) (rc : 2 ≤ (roots G H).card) :
    ∃ B L, ThirdView G H (roots G H) B L := by
  let R := roots G H
  let B := (H \ R).filter (fun x => inside G H x = 7)
  let L := (H \ R) \ B
  change 2 ≤ R.card at rc
  have rs : R ⊆ H := filter_subset _ _
  have bs : B ⊆ H \ R := filter_subset _ _
  have bh : B ⊆ H := fun _ hx => (mem_sdiff.mp (bs hx)).1
  have lh : L ⊆ H := fun _ hx => (mem_sdiff.mp (mem_sdiff.mp hx).1).1
  have rd : ∀ r ∈ R, inside G H r = 5 := fun _ hr => (mem_filter.mp hr).2
  have bd : ∀ b ∈ B, inside G H b = 7 := fun _ hb => (mem_filter.mp hb).2
  have del : ∀ r ∈ R, ∃ X Y, Layers G X Y (H.erase r) ∧
      ∀ x ∈ H.erase r, inside G (H.erase r) x ≤ 6 := by
    intro r hr
    obtain ⟨c,e⟩ := delete_data G (rs hr)
    have d := rd r hr
    obtain ⟨X,Y,ll⟩ := any_second G h hn n l jc je (T := H.erase r) (by omega) (by omega)
    have six := (eleven_four G h hn n ll (by omega) (by omega)).2
    refine ⟨X,Y,ll,?_⟩
    intro x hx
    by_cases t : inside G (H.erase r) x = 5
    · omega
    · exact (six x (mem_sdiff.mpr ⟨hx,fun z => t (mem_filter.mp z).2⟩)).le
  have ind : ∀ r ∈ R, ∀ s ∈ R, ¬ G.Adj r s := by
    intro r hr s hs adj
    obtain ⟨X,Y,ll,_⟩ := del r hr
    have a := ll.deg₂ s (mem_erase.mpr ⟨adj.ne.symm,rs hs⟩)
    have d := inside_erase G (rs hr) s
    rw [if_pos adj,rd s hs] at d
    omega
  have join : ∀ r ∈ R, ∀ b ∈ B, G.Adj r b := by
    intro r hr b hb
    obtain ⟨X,Y,ll,up⟩ := del r hr
    have ne : b ≠ r := fun eq => (mem_sdiff.mp (bs hb)).2 (eq.symm ▸ hr)
    have a := up b (mem_erase.mpr ⟨ne,bh hb⟩)
    have d := inside_erase G (rs hr) b
    rw [bd b hb] at d
    by_contra bad
    rw [if_neg bad] at d
    omega
  have ld : ∀ a ∈ L, inside G H a = 6 := by
    intro a ha
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < R.card by omega)
    obtain ⟨X,Y,ll,up⟩ := del r hr
    obtain ⟨ar,ab⟩ := mem_sdiff.mp ha
    have five : inside G H a ≠ 5 := fun z => (mem_sdiff.mp ar).2 (mem_filter.mpr ⟨lh ha,z⟩)
    have seven : inside G H a ≠ 7 := fun z => ab (mem_filter.mpr ⟨ar,z⟩)
    have ne : a ≠ r := fun eq => (mem_sdiff.mp ar).2 (eq.symm ▸ hr)
    have am : a ∈ H.erase r := mem_erase.mpr ⟨ne,lh ha⟩
    have low := ll.deg₂ a am
    have high := up a am
    have d := inside_erase G (rs hr) a
    split at d <;> omega
  have lc : L.card + B.card + R.card = 12 := by
    have c := card_le_card bs
    have d := card_le_card rs
    unfold L
    rw [card_sdiff_of_subset bs,card_sdiff_of_subset rs]
    rw [card_sdiff_of_subset rs] at c
    omega
  have bc : B.card = R.card := by
    have u := sum_sdiff (f := inside G H) rs
    have v := sum_sdiff (f := inside G H) bs
    change (∑ x ∈ H \ R, inside G H x) + (∑ x ∈ R, inside G H x) = twice G H at u
    rw [sum_congr rfl rd,sum_const,smul_eq_mul] at u
    rw [sum_congr rfl ld,sum_congr rfl bd,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at v
    omega
  have rem : ∀ r ∈ R, ∀ s ∈ R, s ≠ r → s ∈ roots G (H.erase r) := by
    intro r hr s hs ne
    have d := inside_erase G (rs hr) s
    rw [if_neg (ind r hr s hs),rd s hs,zero_add] at d
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,rs hs⟩,d.symm⟩
  have kid : ∀ r ∈ R, ∀ a ∈ L, G.Adj r a → a ∈ roots G (H.erase r) := by
    intro r hr a ha adj
    have d := inside_erase G (rs hr) a
    rw [if_pos adj,ld a ha] at d
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨adj.ne.symm,lh ha⟩,by omega⟩
  have priv : ∀ a ∈ L, inside G R a ≤ 1 := by
    intro a ha
    by_contra! t
    obtain ⟨r,rk,s,sk,ne⟩ := two_in (show 2 ≤ (links G R a).card by rw [link_card];omega)
    obtain ⟨hr,ar⟩ := mem_filter.mp rk
    obtain ⟨hs,as'⟩ := mem_filter.mp sk
    obtain ⟨X,Y,ll,_⟩ := del r hr
    obtain ⟨aj,da⟩ := mem_filter.mp (kid r hr a ha ar.symm)
    obtain ⟨sj,ds⟩ := mem_filter.mp (rem r hr s hs ne)
    exact ll.independent a aj s sj da ds as'
  have sib : ∀ r ∈ R, ∀ a ∈ L, ∀ b ∈ L, G.Adj r a → G.Adj r b → ¬ G.Adj a b := by
    intro r hr a ha b hb ra rb
    obtain ⟨X,Y,ll,_⟩ := del r hr
    obtain ⟨aj,da⟩ := mem_filter.mp (kid r hr a ha ra)
    obtain ⟨bj,db⟩ := mem_filter.mp (kid r hr b hb rb)
    exact ll.independent a aj b bj da db
  refine ⟨B,L,rc,bc,lc,rs,bs,rfl,rd,bd,ld,join,ind,priv,sib,?_,?_⟩
  · intro hi b hb
    change 3 ≤ R.card at hi
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < R.card by omega)
    obtain ⟨s,sm,t,tm,ne⟩ := two_in (show 2 ≤ (R.erase r).card by rw [card_erase_of_mem hr];omega)
    obtain ⟨sr,hs⟩ := mem_erase.mp sm
    obtain ⟨tr,ht⟩ := mem_erase.mp tm
    obtain ⟨X,Y,ll,_⟩ := del r hr
    have d := inside_erase G (rs hr) b
    rw [bd b hb,if_pos (join r hr b hb)] at d
    obtain ⟨y,yj,dy,sy,ty,by'⟩ := pair_witness G h hn n ll (rem r hr s hs sr)
      (rem r hr t ht tr) ne (mem_erase.mpr ⟨(join r hr b hb).ne.symm,bh hb⟩)
      (by omega) (join s hs b hb) (join t ht b hb).symm
    have yh := (mem_erase.mp yj).2
    have yr : y ∈ H \ R := mem_sdiff.mpr ⟨yh,fun z => ind s hs y z sy⟩
    have yb : y ∈ B := by
      by_contra bad
      have yl : y ∈ L := mem_sdiff.mpr ⟨yr,bad⟩
      exact ne (adjacent_unique G (priv y yl) ht hs ty.symm sy.symm)
    exact (inside_pos G).mpr ⟨y,yb,by'⟩
  · intro a ha b hb ab r hr s hs ra sb
    have ne : s ≠ r := by
      intro eq
      subst s
      exact sib r hr a ha b hb ra sb ab
    obtain ⟨X,Y,ll,_⟩ := del r hr
    have rb : ¬ G.Adj r b := fun z => sib r hr a ha b hb ra z ab
    have d := inside_erase G (rs hr) b
    rw [ld b hb,if_neg rb,zero_add] at d
    have na : s ≠ a := fun eq => (mem_sdiff.mp (mem_sdiff.mp ha).1).2 (eq ▸ hs)
    have nr : b ≠ r := fun eq => (mem_sdiff.mp (mem_sdiff.mp hb).1).2 (eq.symm ▸ hr)
    obtain ⟨y,yj,dy,ay,sy,by'⟩ := pair_witness G h hn n ll (kid r hr a ha ra)
      (rem r hr s hs ne) na (mem_erase.mpr ⟨nr,lh hb⟩) d.symm ab sb.symm
    have yh := (mem_erase.mp yj).2
    have yr : y ∈ H \ R := mem_sdiff.mpr ⟨yh,fun z => ind s hs y z sy⟩
    have yb : y ∈ B := by
      by_contra bad
      exact sib s hs b hb y (mem_sdiff.mpr ⟨yr,bad⟩) sb sy by'
    exact ⟨y,yb,ay,by'⟩

lemma third_three (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 17 ≤ Fintype.card V) {H R B L : Finset V} (v : ThirdView G H R B L) :
    3 ≤ R.card → R.card = 3 := by
  intro rc
  have bc := v.bc
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < R.card by omega)
  have max : R.card ≤ 5 := by
    have a := inside_mono G (show B ⊆ H from fun _ hb => (mem_sdiff.mp (v.bs hb)).1) r
    rw [complete_links G v.join r hr,v.rd r hr] at a
    omega
  by_contra bad
  have dis : Disjoint R B := disjoint_left.mpr fun _ u w => (mem_sdiff.mp (v.bs w)).2 u
  have sz : (R ∪ B).card = R.card + R.card := by rw [card_union_of_disjoint dis,bc]
  have inv : ∀ b ∈ B, ∀ a ∈ R, G.Adj b a := fun b hb a ha => (v.join a ha b hb).symm
  have lower : ∀ x ∈ R, R.card ≤ inside G (R ∪ B) x := by
    intro x hx
    have a := inside_mono G (show B ⊆ R ∪ B from fun _ h' => mem_union.mpr (.inr h')) x
    rw [complete_links G v.join x hx,bc] at a
    exact a
  have upper : ∀ x ∈ B, R.card + 1 ≤ inside G (R ∪ B) x := by
    intro x hx
    have a := complete_links G inv x hx
    have b := v.mate rc x hx
    unfold inside at a b ⊢
    rw [sum_union dis]
    omega
  have c : Core G (R ∪ B) := by
    refine ⟨card_pos.mp (by omega),?_⟩
    intro x hx
    rcases mem_union.mp hx with u|w
    · exact le_trans (by omega) (lower x u)
    · exact le_trans (by omega) (upper x w)
  have bound := core_cap G h hn (R ∪ B) ⟨_,Subset.rfl,c⟩ (by rw [card_compl];omega)
  have t := add_le_add (sum_le_sum lower) (sum_le_sum upper)
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul,bc,← sum_union dis] at t
  unfold twice at bound
  rcases (show R.card = 4 ∨ R.card = 5 by omega) with e|e <;> rw [e] at t <;> omega

lemma third_impossible {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {H R B L : Finset V} (v : ThirdView G H R B L) (rc : R.card = 3) :
    False := by
  have bc : B.card = 3 := v.bc.trans rc
  have lc : L.card = 6 := by have := v.lc; omega
  have splitD : ∀ x, inside G H x = inside G L x + inside G B x + inside G R x := by
    intro x
    rw [v.ls,inside_split G v.rs x,inside_split G v.bs x]
  have br : ∀ b ∈ B, inside G L b ≤ 3 := by
    intro b hb
    have a := complete_links G (X := B) (Y := R)
      (fun b hb r hr => (v.join r hr b hb).symm) b hb
    have d := splitD b
    have e := v.bd b hb
    have f := v.mate rc.ge b hb
    omega
  have rl : ∀ r ∈ R, inside G L r = 2 := by
    intro r hr
    have a := complete_links G v.join r hr
    have d := splitD r
    have e := v.rd r hr
    have f : inside G R r = 0 := by
      by_contra! bad
      obtain ⟨x,hx,rx⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
      exact v.ind r hr x hx rx
    omega
  have parent : ∀ a ∈ L, ∃ r ∈ R, G.Adj r a := by
    intro a ha
    have total := cross_sum G L R
    rw [sum_congr rfl rl,sum_const,smul_eq_mul] at total
    have e := sum_erase_add L (inside G R) ha
    have bound : (∑ x ∈ L.erase a, inside G R x) ≤ ∑ _x ∈ L.erase a, 1 :=
      sum_le_sum fun x hx => v.privateChild x (mem_erase.mp hx).2
    rw [sum_const,smul_eq_mul,card_erase_of_mem ha] at bound
    obtain ⟨r,hr,ar⟩ := (inside_pos G).mp (show 0 < inside G R a by omega)
    exact ⟨r,hr,ar.symm⟩
  have light : ∃ a ∈ L, inside G B a ≤ 1 := by
    by_contra! bad
    have low : (∑ _x ∈ L, 2) ≤ ∑ x ∈ L, inside G B x :=
      sum_le_sum fun x hx => bad x hx
    have up := sum_le_sum br
    rw [sum_const,smul_eq_mul,cross_sum] at low
    rw [sum_const,smul_eq_mul] at up
    omega
  obtain ⟨a,ha,ad⟩ := light
  obtain ⟨r,hr,ra⟩ := parent a ha
  have four : 4 ≤ inside G L a := by
    have := splitD a
    have d := v.ld a ha
    have f := v.privateChild a ha
    omega
  have all : ∀ b ∈ links G L a, ∃ w ∈ B, G.Adj a w ∧ G.Adj b w := by
    intro b hb
    obtain ⟨bl,ab⟩ := mem_filter.mp hb
    obtain ⟨s,hs,sb⟩ := parent b bl
    exact v.support a ha b bl ab r hr s hs ra sb
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (links G L a).card by rw [link_card];omega)
  obtain ⟨w,hw,aw,_⟩ := all b hb
  have sub : links G L a ⊆ links G L w := by
    intro x hx
    obtain ⟨y,hy,ay,xy⟩ := all x hx
    have eq := adjacent_unique G ad hy hw ay aw
    subst y
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,xy.symm⟩
  have t := card_le_card sub
  rw [link_card,link_card] at t
  have := br w hw
  omega

lemma twelve_two (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 17 ≤ Fintype.card V) {A U J H : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62) (hc : H.card = 12)
    (he : twice G H = 72) : (roots G H).card ≤ 2 := by
  by_contra! bad
  obtain ⟨B,L,v⟩ := third_view G h hn (by omega) l jc je hc he (by omega)
  exact third_impossible G v (third_three G h hn n v bad)

structure Wing (A D B M : Finset V) : Prop where
  ac : A.card = 3
  dc : D.card = 3
  bc : B.card = 2
  mc : M.card = 2
  splitD : ∀ a ∈ A, inside G M a + inside G D a + inside G B a = 5
  limit : ∀ z ∈ B ∪ D, inside G A z ≤ 2
  support : ∀ a ∈ A, ∀ d ∈ D, G.Adj a d → ∃ w ∈ B, G.Adj a w ∧ G.Adj d w
  witness : ∀ a ∈ A, ∀ b ∈ A, b ≠ a → ∀ m ∈ M, G.Adj a m → G.Adj b m →
    ∃ z ∈ B ∪ D ∪ M, G.Adj m z ∧ G.Adj a z ∧ G.Adj b z

lemma wing_card {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {H R B L : Finset V} (v : ThirdView G H R B L) (bc : B.card = 2)
    {x : V} (hx : x ∈ R) : (links G L x).card = 3 := by
  have dz : inside G R x = 0 := by
    by_contra bad
    obtain ⟨y,hy,xy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
    exact v.ind x hx y hy xy
  have d := v.rd x hx
  rw [inside_split G v.rs x,inside_split G v.bs x,← v.ls,complete_links G v.join x hx] at d
  rw [link_card]
  omega

lemma wing_disj {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {H R B L : Finset V} (v : ThirdView G H R B L)
    {x y : V} (hx : x ∈ R) (hy : y ∈ R) (ne : y ≠ x) :
    Disjoint (links G L x) (links G L y) := by
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨zl,xz⟩ := mem_filter.mp hz
  exact ne (adjacent_unique G (v.privateChild z zl) hy hx (mem_filter.mp hz').2.symm xz.symm)

lemma make_wing (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V)
    (nu : ∀ {X Y T : Finset V}, Layers G X Y T → T.card = 11 → twice G T = 62 →
      ∀ z ∈ T \ roots G T, inside G (roots G T) z ≤ 3)
    {P U J H R B L M : Finset V} (l : Layers G P U J)
    (jc : J.card = 11) (je : twice G J = 62) (hc : H.card = 12) (he : twice G H = 72)
    (v : ThirdView G H R B L) (rc : R.card = 2) {x y : V} (hx : x ∈ R)
    (hy : y ∈ R) (ne : y ≠ x) (me : M = (L \ links G L x) \ links G L y) :
    Wing G (links G L x) (links G L y) B M := by
  let A := links G L x
  let D := links G L y
  let T := H.erase x
  change M = (L \ A) \ D at me
  have bc := v.bc.trans rc
  have ac : A.card = 3 := wing_card G v bc hx
  have dc : D.card = 3 := wing_card G v bc hy
  have dis : Disjoint A D := wing_disj G v hx hy ne
  have al : A ⊆ L := filter_subset _ _
  have dl : D ⊆ L := filter_subset _ _
  have da : D ⊆ L \ A := fun _ hd => mem_sdiff.mpr ⟨dl hd,fun ha => disjoint_left.mp dis ha hd⟩
  have mc : M.card = 2 := by
    have lc := v.lc
    rw [me,card_sdiff_of_subset da,card_sdiff_of_subset al]
    omega
  have ll : L ⊆ H \ R := by rw [v.ls]; exact sdiff_subset
  have rem : H \ R ⊆ T := fun z hz =>
    mem_erase.mpr ⟨fun eq => (mem_sdiff.mp hz).2 (eq.symm ▸ hx),(mem_sdiff.mp hz).1⟩
  have xt := v.rs hx
  have rd := v.rd x hx
  obtain ⟨c,e⟩ := delete_data G xt
  have tc : T.card = 11 := by unfold T; omega
  have te : twice G T = 62 := by unfold T; omega
  obtain ⟨X,Y,ly⟩ := any_second G h hn n l jc je tc te
  obtain ⟨fc,six⟩ := eleven_four G h hn n ly tc te
  have yt : y ∈ roots G T := by
    have d := inside_erase G xt y
    rw [if_neg (v.ind x hx y hy),zero_add,v.rd y hy] at d
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,v.rs hy⟩,d.symm⟩
  have at' : A ⊆ roots G T := by
    intro a ha
    have d := inside_erase G xt a
    rw [if_pos (mem_filter.mp ha).2,v.ld a (al ha)] at d
    exact mem_filter.mpr ⟨rem (ll (al ha)),by unfold T; omega⟩
  have yn : y ∉ A := fun ha => (mem_sdiff.mp (ll (al ha))).2 hy
  have rt : insert y A = roots G T := by
    apply eq_of_subset_of_card_le (insert_subset yt at')
    rw [card_insert_of_notMem yn,ac,fc]
  have bh : ∀ z ∈ B ∪ D, z ∈ H \ R ∧ G.Adj y z := by
    intro z hz
    rcases mem_union.mp hz with hb|hd
    · exact ⟨v.bs hb,v.join y hy z hb⟩
    · exact ⟨ll (dl hd),(mem_filter.mp hd).2⟩
  refine ⟨ac,dc,bc,mc,?_,?_,?_,?_⟩
  · intro a ha
    have ax := (mem_filter.mp ha).2
    have ar := v.privateChild a (al ha)
    have ap := (inside_pos G).mpr (show ∃ r ∈ R, G.Adj a r from ⟨x,hx,ax.symm⟩)
    have aa : inside G A a = 0 := by
      by_contra bad
      obtain ⟨b,hb,ab⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
      exact v.siblings x hx a (al ha) b (al hb) ax (mem_filter.mp hb).2 ab
    have d := v.ld a (al ha)
    rw [inside_split G v.rs a,inside_split G v.bs a,← v.ls,inside_split G al a,
      inside_split G da a,← me,aa] at d
    change inside G M a + inside G D a + inside G B a = 5
    omega
  · intro z hz
    obtain ⟨zr,yz⟩ := bh z hz
    have zn : z ∉ roots G T := by
      intro a
      exact ly.independent y (mem_filter.mp yt).1 z (rem zr) (mem_filter.mp yt).2 (mem_filter.mp a).2 yz
    have up := nu ly tc te z (mem_sdiff.mpr ⟨rem zr,zn⟩)
    rw [← rt,inside,sum_insert yn,if_pos yz.symm] at up
    change inside G A z ≤ 2
    unfold inside
    omega
  · intro a ha d hd ad
    exact v.support a (al ha) d (dl hd) ad x hx y hy (mem_filter.mp ha).2 (mem_filter.mp hd).2
  · intro a ha b hb ba m hm am bm
    have ms : m ∈ L \ A := (mem_sdiff.mp (me ▸ hm : m ∈ (L \ A) \ D)).1
    have mt := rem (ll (mem_sdiff.mp ms).1)
    have md : inside G T m = 6 := by
      apply six m (mem_sdiff.mpr ⟨mt,?_⟩)
      intro t
      rw [← rt] at t
      rcases mem_insert.mp t with eq|ma
      · exact (mem_sdiff.mp (ll (mem_sdiff.mp ms).1)).2 (eq.symm ▸ hy)
      · exact (mem_sdiff.mp ms).2 ma
    obtain ⟨z,zt,dz,az,bz,mz⟩ := pair_witness G h hn n ly (at' ha) (at' hb) ba mt md am bm.symm
    refine ⟨z,?_,mz,az,bz⟩
    have zh := (mem_erase.mp zt).2
    have zr : z ∉ R := by
      intro hr
      have d := inside_erase G xt z
      rw [v.rd z hr] at d
      unfold T at dz
      omega
    have za : z ∉ A := by
      intro t
      have d : inside G T z = 5 := (mem_filter.mp (at' t)).2
      omega
    by_cases zb : z ∈ B
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl zb)))
    by_cases zd : z ∈ D
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr zd)))
    have zl : z ∈ L := by rw [v.ls]; exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨zh,zr⟩,zb⟩
    exact mem_union.mpr (.inr (me.symm ▸ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨zl,za⟩,zd⟩ :
      z ∈ (L \ A) \ D)))

lemma wing_miss {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {A D B M : Finset V} (v : Wing G A D B M) {k : V} (hk : k ∈ B) :
    ∃ a ∈ A, ¬ G.Adj a k := by
  by_contra! bad
  have d := v.limit k (mem_union.mpr (.inl hk))
  rw [inside_universal G bad,v.ac] at d
  omega

lemma wing_only {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {A D B M : Finset V} (v : Wing G A D B M) (u : Wing G D A B M)
    {h k a : V} (hh : h ∈ B) (hk : k ∈ B) (ne : k ≠ h)
    (ha : a ∈ A) (na : ¬ G.Adj a k) :
    G.Adj a h ∧ inside G D a = 2 ∧ (∀ m ∈ M, G.Adj a m) ∧
    (∀ d ∈ D, G.Adj a d ↔ G.Adj d h) := by
  have d := v.splitD a ha
  have p := u.limit a (mem_union.mpr (.inr ha))
  have q := inside_card G M a
  have z := v.mc
  have s : inside G B a ≠ 2 := fun t => na (all_links G (t.trans v.bc.symm) k hk)
  have t := inside_card G B a
  rw [v.bc] at t
  have ah : ∀ w ∈ B, G.Adj a w → w = h := by
    intro w hw aw
    exact card_two_unique v.bc.le hk hh ne.symm hw (fun eq => na (eq ▸ aw)) |>.symm
  obtain ⟨w,hw,aw⟩ := (inside_pos G).mp (show 0 < inside G B a by omega)
  refine ⟨(ah w hw aw) ▸ aw,by omega,all_links G (show inside G M a = M.card by omega),?_⟩
  have sub : links G D a ⊆ links G D h := by
    intro x hx
    obtain ⟨xd,ax⟩ := mem_filter.mp hx
    obtain ⟨b,hb,ab,xb⟩ := v.support a ha x xd ax
    exact mem_filter.mpr ⟨xd,(ah b hb ab) ▸ xb.symm⟩
  have eq : links G D a = links G D h := by
    apply eq_of_subset_of_card_le sub
    rw [link_card,link_card]
    have := u.limit h (mem_union.mpr (.inl hh))
    omega
  intro x hx
  constructor
  · intro ax
    exact (mem_filter.mp (sub (mem_filter.mpr ⟨hx,ax⟩))).2.symm
  · intro xh
    have b : x ∈ links G D h := mem_filter.mpr ⟨hx,xh.symm⟩
    rw [← eq] at b
    exact (mem_filter.mp b).2

lemma wing_edge {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {A D B M : Finset V} (v : Wing G A D B M) (u : Wing G D A B M) :
    ∃ m ∈ M, ∃ n ∈ M, G.Adj m n := by
  by_contra bad
  obtain ⟨h,hh,k,hk,ne⟩ := two_in v.bc.ge
  obtain ⟨a,ha,na⟩ := wing_miss G v hk
  obtain ⟨b,hb,nb⟩ := wing_miss G v hh
  obtain ⟨d,hd,nd⟩ := wing_miss G u hk
  obtain ⟨ah,da,am,ae⟩ := wing_only G v u hh hk ne ha na
  obtain ⟨bk,db,bm,be⟩ := wing_only G v u hk hh ne.symm hb nb
  obtain ⟨dh,_,_,_⟩ := wing_only G u v hh hk ne hd nd
  have ba : b ≠ a := fun eq => na (eq ▸ bk)
  have w : ∀ m ∈ M, ∃ z ∈ D, G.Adj m z ∧ G.Adj a z ∧ G.Adj b z := by
    intro m hm
    obtain ⟨z,hz,mz,az,bz⟩ := v.witness a ha b hb ba m hm (am m hm) (bm m hm)
    refine ⟨z,?_,mz,az,bz⟩
    rcases mem_union.mp hz with t|t
    · rcases mem_union.mp t with zb|zd
      · have eq := card_two_unique v.bc.le hk hh ne.symm zb (fun e => na (e ▸ az))
        exact False.elim (nb (eq.symm ▸ bz))
      · exact zd
    · exact False.elim (bad ⟨m,hm,z,t,mz⟩)
  obtain ⟨m,hm,n,hn,nm⟩ := two_in v.mc.ge
  obtain ⟨x,hx,mx,ax,bx⟩ := w m hm
  obtain ⟨y,hy,ny,ay,by'⟩ := w n hn
  have xd : x ≠ d := fun e => nd (e ▸ (be x hx).mp bx)
  have yd : y ≠ d := fun e => nd (e ▸ (be y hy).mp by')
  have ad := (ae d hd).mpr dh
  have xy : x = y := card_two_unique (show (links G D a).card ≤ 2 by rw [link_card,da])
    (mem_filter.mpr ⟨hd,ad⟩) (mem_filter.mpr ⟨hx,ax⟩) xd (mem_filter.mpr ⟨hy,ay⟩) yd
  subst y
  have t := u.splitD x hx
  have xa : 1 < inside G A x := by
    by_contra! le
    exact ba (adjacent_unique G le hb ha bx.symm ax.symm)
  have xb : 1 < inside G B x := by
    by_contra! le
    exact ne (adjacent_unique G le hk hh ((be x hx).mp bx) ((ae x hx).mp ax))
  exact nm (adjacent_unique G (show inside G M x ≤ 1 by omega) hn hm ny.symm mx.symm)

lemma wing_clique {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {A D B M L : Finset V} (v : Wing G A D B M)
    (u : Wing G D A B M) (al : A ⊆ L) (dl : D ⊆ L) (dis : Disjoint A D)
    (me : M = (L \ A) \ D) :
    ∃ K ⊆ L, K.card = 4 ∧ ∀ z ∈ K, inside G K z = 3 := by
  obtain ⟨h,hh,k,hk,ne⟩ := two_in v.bc.ge
  obtain ⟨a,ha,na⟩ := wing_miss G v hk
  obtain ⟨d,hd,nd⟩ := wing_miss G u hk
  obtain ⟨_,_,am,ae⟩ := wing_only G v u hh hk ne ha na
  obtain ⟨dh,_,dm,_⟩ := wing_only G u v hh hk ne hd nd
  have ad := (ae d hd).mpr dh
  obtain ⟨m,hm,n,hn,mn⟩ := wing_edge G v u
  have ml : M ⊆ L := fun z hz => (mem_sdiff.mp (mem_sdiff.mp
    (me ▸ hz : z ∈ (L \ A) \ D)).1).1
  have dne : d ∉ M := fun t => (mem_sdiff.mp (me ▸ t : d ∈ (L \ A) \ D)).2 hd
  have ane : a ∉ insert d M := by
    intro t
    rcases mem_insert.mp t with e|t
    · exact disjoint_left.mp dis ha (e.symm ▸ hd)
    · exact (mem_sdiff.mp (mem_sdiff.mp (me ▸ t : a ∈ (L \ A) \ D)).1).2 ha
  have inner : ∀ z ∈ M, inside G M z = 1 := by
    intro z hz
    have lower : 0 < inside G M z := by
      apply (inside_pos G).mpr
      by_cases e : z = m
      · exact ⟨n,hn,e.symm ▸ mn⟩
      have eq := card_two_unique v.mc.le hm hn mn.ne.symm hz e
      exact ⟨m,hm,eq ▸ mn.symm⟩
    have t := inside_erase G hz z
    simp at t
    have b := inside_card G (M.erase z) z
    rw [card_erase_of_mem hz,v.mc] at b
    omega
  refine ⟨insert a (insert d M),insert_subset (al ha) (insert_subset (dl hd) ml),?_,?_⟩
  · rw [card_insert_of_notMem ane,card_insert_of_notMem dne,v.mc]
  intro z hz
  have de : inside G (insert a (insert d M)) z = (if G.Adj z a then 1 else 0) +
      ((if G.Adj z d then 1 else 0) + inside G M z) := by
    rw [inside,sum_insert ane,sum_insert dne]
    rfl
  rw [de]
  rcases mem_insert.mp hz with e|t
  · subst z
    have f := inside_universal G (S := M) (x := a) (fun y hy => (am y hy).symm)
    simp [ad,f,v.mc]
  rcases mem_insert.mp t with e|t
  · subst z
    have f := inside_universal G (S := M) (x := d) (fun y hy => (dm y hy).symm)
    simp [ad.symm,f,v.mc]
  rw [if_pos (am z t).symm,if_pos (dm z t).symm,inner z t]

lemma twelve_one (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 17 ≤ Fintype.card V) {A U J H : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62) (hc : H.card = 12) (he : twice G H = 72)
    (nu : ∀ {X Y T : Finset V}, Layers G X Y T → T.card = 11 → twice G T = 62 →
      ∀ z ∈ T \ roots G T, inside G (roots G T) z ≤ 3)
    (nk : ∀ K : Finset V, K ⊆ H → K.card = 4 → (∀ z ∈ K, inside G H z = 6) →
      (∀ z ∈ K, inside G K z = 3) → False) :
    (roots G H).card ≤ 1 := by
  by_contra! bad
  have rc : (roots G H).card = 2 := le_antisymm (twelve_two G h hn n l jc je hc he) bad
  obtain ⟨B,L,v⟩ := third_view G h hn (by omega) l jc je hc he bad
  obtain ⟨x,hx,y,hy,ne⟩ := two_in rc.ge
  let M := (L \ links G L x) \ links G L y
  have me : M = (L \ links G L y) \ links G L x := by
    ext z
    simp only [M,mem_sdiff]
    exact ⟨fun t => ⟨⟨t.1.1,t.2⟩,t.1.2⟩,fun t => ⟨⟨t.1.1,t.2⟩,t.1.2⟩⟩
  have w := make_wing G h hn (by omega) nu l jc je hc he v rc hx hy ne (M := M) rfl
  have u := make_wing G h hn (by omega) nu l jc je hc he v rc hy hx ne.symm me
  obtain ⟨K,kl,kc,kd⟩ := wing_clique G w u (filter_subset _ _) (filter_subset _ _)
    (wing_disj G v hx hy ne) rfl
  have lh : L ⊆ H := by
    rw [v.ls]
    exact fun z hz => (mem_sdiff.mp (mem_sdiff.mp hz).1).1
  exact nk K (Subset.trans kl lh) kc (fun z hz => v.ld z (kl hz)) kd

lemma unique_terminal (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 17 ≤ Fintype.card V) {A U J : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62)
    (one : ∀ H : Finset V, H.card = 12 → twice G H = 72 → (roots G H).card ≤ 1)
    {Z : Finset V} (zc : Z.card = 10) (ze : twice G Z = 52)
    {x y : V} (hx : x ∉ Z) (hy : y ∉ Z) (dx : inside G Z x = 5)
    (dy : inside G Z y = 5) : x = y := by
  by_contra ne
  let H := insert x (insert y Z)
  have xx : x ∉ insert y Z := fun t => (mem_insert.mp t).elim ne hx
  have hc : H.card = 12 := by
    rw [show H = insert x (insert y Z) from rfl,card_insert_of_notMem xx,card_insert_of_notMem hy,zc]
  have up := twelve_cap G h hn n l jc je H hc
  have d : inside G (insert y Z) x = (if G.Adj x y then 1 else 0) + 5 := by
    rw [inside,sum_insert hy,← dx]
    rfl
  have e : twice G H = 52 + 2*5 + 2*inside G (insert y Z) x := by
    unfold H
    rw [twice_insert G xx,twice_insert G hy,ze,dy]
  have na : ¬ G.Adj x y := by
    intro adj
    rw [if_pos adj] at d
    omega
  rw [if_neg na,zero_add] at d
  have he : twice G H = 72 := by omega
  have ax : inside G H x = 5 := by
    unfold H inside
    rw [sum_insert xx]
    simp only [G.loopless.irrefl,↓reduceIte,zero_add]
    exact d
  have ay : inside G H y = 5 := by
    unfold H inside
    rw [sum_insert xx,sum_insert hy,if_neg (show ¬ G.Adj y x from fun t => na t.symm)]
    simp only [G.loopless.irrefl,↓reduceIte,zero_add]
    exact dy
  exact ne (card_le_one.mp (one H hc he)
    x (mem_filter.mpr ⟨mem_insert_self _ _,ax⟩)
    y (mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _),ay⟩))

lemma at_most_one_root (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 17 ≤ Fintype.card V) {A U J : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62)
    (H : Finset V) (hc : H.card = 12) (he : twice G H = 72) : (roots G H).card ≤ 1 := by
  apply twelve_one G h hn n l jc je hc he
  · intro X Y T lt tc te
    exact nonuniversal G h hn (by omega) lt tc te
  · exact light_four_false G h hn n l jc je hc he

def Spot (J : Finset V) (r s x y z : V) : Prop :=
  z ∈ J ∧ z ≠ r ∧ z ≠ s ∧ z ≠ x ∧ z ≠ y ∧
    ((inside G J z = 5 ∧ G.Adj x z ∧ G.Adj y z) ∨
     (inside G J z = 6 ∧ G.Adj r z ∧ G.Adj s z ∧ G.Adj x z))

lemma unique_spot (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 17) {A U J : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62)
    {r s x y : V} (rr : r ∈ roots G J) (sr : s ∈ roots G J) (rs : r ≠ s)
    (xb : x ∈ J \ roots G J) (yb : y ∈ J \ roots G J)
    (rx : G.Adj r x) (sx : G.Adj s x) (ry : G.Adj r y) (sy : G.Adj s y) (xy : G.Adj x y)
    {z v : V} (sz : Spot G J r s x y z) (sv : Spot G J r s x y v) : z = v := by
  have six := (eleven_four G h hn (by omega) l jc je).2
  obtain ⟨rj,dr⟩ := mem_filter.mp rr
  obtain ⟨sj,ds⟩ := mem_filter.mp sr
  have se : s ∈ J.erase r := mem_erase.mpr ⟨rs.symm,sj⟩
  have xe : x ∈ (J.erase r).erase s := mem_erase.mpr
    ⟨sx.ne.symm,mem_erase.mpr ⟨rx.ne.symm,(mem_sdiff.mp xb).1⟩⟩
  have ye : y ∈ ((J.erase r).erase s).erase x := mem_erase.mpr
    ⟨xy.ne.symm,mem_erase.mpr ⟨sy.ne.symm,mem_erase.mpr ⟨ry.ne.symm,(mem_sdiff.mp yb).1⟩⟩⟩
  let D := (((J.erase r).erase s).erase x).erase y
  have data : D.card = 7 ∧ twice G D = 28 := by
    obtain ⟨a,b⟩ := delete_data G rj
    obtain ⟨c,d⟩ := delete_data G se
    obtain ⟨e,f⟩ := delete_data G xe
    obtain ⟨g,i⟩ := delete_data G ye
    have miss := l.independent _ rj _ sj dr ds
    rw [inside_erase G rj s,if_neg miss] at ds
    have j := six _ xb
    have k := six _ yb
    rw [inside_erase G rj x,inside_erase G se x,if_pos rx,if_pos sx] at j
    rw [inside_erase G rj y,inside_erase G se y,inside_erase G xe y,
      if_pos ry,if_pos sy,if_pos xy] at k
    unfold D
    omega
  have c := card_compl D
  have d := degree_count G h D
  have e := degree_count G h Dᶜ
  rw [cut_symm] at e
  have dc : Dᶜ.card = 10 := by omega
  have dd : twice G Dᶜ = 52 := by omega
  have low : ∀ w, Spot G J r s x y w → w ∉ Dᶜ ∧ inside G Dᶜ w = 5 := by
    intro w hw
    obtain ⟨wj,wr,ws,wx,wy,branch⟩ := hw
    have wd : w ∈ D := mem_erase.mpr ⟨wy,mem_erase.mpr ⟨wx,
      mem_erase.mpr ⟨ws,mem_erase.mpr ⟨wr,wj⟩⟩⟩⟩
    have out : w ∉ Dᶜ := fun a => mem_compl.mp a wd
    have b := inside_add G h w D
    have cap := l.max₂ (insert w Dᶜ) (by rw [card_insert_of_notMem out];omega)
    rw [twice_insert G out] at cap
    have lo : inside G D w ≤ 3 := by
      unfold D
      rcases branch with ⟨a,i,j⟩|⟨a,i,j,k⟩
      · rw [inside_erase G rj w,inside_erase G se w,inside_erase G xe w,inside_erase G ye w,
          if_pos i,if_pos j] at a
        omega
      · rw [inside_erase G rj w,inside_erase G se w,inside_erase G xe w,inside_erase G ye w,
          if_pos i,if_pos j,if_pos k] at a
        omega
    exact ⟨out,by omega⟩
  exact unique_terminal G h hn (by omega) l jc je (at_most_one_root G h hn (by omega) l jc je)
    dc dd (low _ sz).1 (low _ sv).1 (low _ sz).2 (low _ sv).2

lemma seven_dense {R B : Finset V} (p : FourBySeven G R B)
    {D : Finset V} (sub : D ⊆ B) (size : 2 ≤ D.card) :
    ∃ x ∈ D, inside G R x = 3 := by
  by_contra! bad
  have a : ∀ x ∈ D, inside G R x ≤ 2 := by
    intro x hx
    have := no_full G p x (sub hx)
    have := bad x hx
    omega
  have b := sum_le_sum a
  rw [sum_const,smul_eq_mul] at b
  have c := (seven_bounds G p D sub).2.1
  unfold across at c
  omega

lemma no_equal_label (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 17) {A U J : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62)
    {R B : Finset V} (root : R = roots G J) (set : B = J \ R)
    {x y : V} (xb : x ∈ B) (yb : y ∈ B) (xy : G.Adj x y)
    (triple : inside G R x = 3)
    (same : ∀ r ∈ R, G.Adj x r → G.Adj y r) : False := by
  have p : FourBySeven G R B := by rw [set,root]; exact four_seven G h hn (by omega) l jc je
  let D := (links G B x).erase y
  have dc : D.card = 2 := by
    have a := p.deg x xb
    unfold D
    rw [card_erase_of_mem (show y ∈ links G B x from mem_filter.mpr ⟨yb,xy⟩),link_card]
    omega
  have sub : D ⊆ B := fun _ hd => (mem_filter.mp (mem_erase.mp hd).2).1
  obtain ⟨w,wd,dw⟩ := seven_dense G p sub dc.ge
  have wb := sub wd
  have xw := (mem_filter.mp (mem_erase.mp wd).2).2
  let L := links G R x
  have lc : L.card = 3 := (link_card G _ _).trans triple
  have insideL := lower_inside G (show L ⊆ R from filter_subset _ _) w
  rw [lc,p.rc] at insideL
  obtain ⟨r,hr,s,hs,sr⟩ := two_in (S := links G L w) (by rw [link_card];omega)
  obtain ⟨rl,wr⟩ := mem_filter.mp hr
  obtain ⟨sl,ws⟩ := mem_filter.mp hs
  obtain ⟨rr,xr⟩ := mem_filter.mp rl
  obtain ⟨rs,xs⟩ := mem_filter.mp sl
  obtain ⟨t,tl,tr,ts,_⟩ := three_other lc rl sl sr.symm
  obtain ⟨rt,xt⟩ := mem_filter.mp tl
  have yt := same t rt xt
  have yr := same r rr xr
  have ys := same s rs xs
  have mw : w ∈ J \ roots G J := by rw [← root,← set];exact wb
  have mt : t ∈ roots G J := by rw [← root];exact rt
  have ne : t ≠ w := fun a => (mem_sdiff.mp mw).2 (a ▸ mt)
  have tv := (mem_filter.mp mt).2
  have wv := (eleven_four G h hn (by omega) l jc je).2 _ mw
  subst B R
  exact ne (unique_spot G h hn n l jc je rr rs sr.symm xb yb xr.symm xs.symm yr.symm ys.symm xy
    ⟨(mem_filter.mp mt).1,tr,ts,xt.ne.symm,yt.ne.symm,.inl ⟨tv,xt,yt⟩⟩
    ⟨(mem_sdiff.mp mw).1,wr.ne,ws.ne,xw.ne.symm,(mem_erase.mp wd).1,
      .inr ⟨wv,wr.symm,ws.symm,xw⟩⟩)

lemma common_defect (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 17) {A U J : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62)
    {R B : Finset V} (root : R = roots G J) (set : B = J \ R)
    {w x : V} (wb : w ∈ B) (xb : x ∈ B) (wx : G.Adj w x)
    (low : inside G R w ≤ 2) :
    2 ≤ inside G R w ∧ ∀ t ∈ R, G.Adj w t → G.Adj x t := by
  have p : FourBySeven G R B := by rw [set,root]; exact four_seven G h hn (by omega) l jc je
  have triple : inside G R x = 3 := by
    have sub : ({w,x} : Finset V) ⊆ B := by
      intro b hb
      simp only [mem_insert,mem_singleton] at hb
      rcases hb with rfl|rfl <;> assumption
    obtain ⟨a,ha,t⟩ := seven_dense G p sub (by simp [wx.ne])
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> omega
  let L := links G R x
  let D := (links G B x).erase w
  have dc : D.card = 2 := by
    have a := p.deg x xb
    unfold D
    rw [card_erase_of_mem (show w ∈ links G B x from mem_filter.mpr ⟨wb,wx.symm⟩),link_card]
    omega
  have lc : L.card = 3 := (link_card G _ _).trans triple
  have missing : ¬ ∀ r ∈ L, ∀ s ∈ L, r ≠ s → ∃ y ∈ D, G.Adj r y ∧ G.Adj s y := by
    intro cover
    obtain ⟨y,yd,all⟩ := two_cover G (by omega) dc.le cover
    obtain ⟨yb,xy⟩ := mem_filter.mp (mem_erase.mp yd).2
    exact no_equal_label G h hn n l jc je root set xb yb xy triple
      (fun _ ht xt => (all _ (mem_filter.mpr ⟨ht,xt⟩)).symm)
  push Not at missing
  obtain ⟨r,rl,s,sl,ne,bad⟩ := missing
  obtain ⟨rr,xr⟩ := mem_filter.mp rl
  obtain ⟨sr,xs⟩ := mem_filter.mp sl
  obtain ⟨y,yb,_,xy,ry,sy⟩ := p.pairs x xb (p.deg x xb) r rr s sr ne xr.symm xs.symm
  have eq : y = w := by
    by_contra z
    exact bad y (mem_erase.mpr ⟨z,mem_filter.mpr ⟨yb,xy⟩⟩) ry sy
  subst y
  have ra : r ∈ links G R w := mem_filter.mpr ⟨rr,ry.symm⟩
  have sa : s ∈ links G R w := mem_filter.mpr ⟨sr,sy.symm⟩
  have h2 := card_pos.mpr (show ((links G R w).erase r).Nonempty from
    ⟨s,mem_erase.mpr ⟨ne.symm,sa⟩⟩)
  rw [card_erase_of_mem ra, link_card] at h2
  refine ⟨by omega,?_⟩
  intro t ht wt
  by_cases tr : t = r
  · exact tr.symm ▸ xr
  have ta : t ∈ links G R w := mem_filter.mpr ⟨ht,wt⟩
  have ts := card_two_unique (show (links G R w).card ≤ 2 by rw [link_card];exact low)
    ra ta tr sa ne.symm
  exact ts.symm ▸ xs

lemma seventeen_no_deficit (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 17) {A U J : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62) : False := by
  let R := roots G J
  let B := J \ R
  have p : FourBySeven G R B := four_seven G h hn (by omega) l jc je
  have exist : ∃ w ∈ B, inside G R w ≤ 2 := by
    by_contra! bad
    have lo : ∀ w ∈ B, 3 ≤ inside G R w := fun _ a => bad _ a
    have d := sum_le_sum lo
    rw [sum_const,smul_eq_mul,p.bc,cross_sum G B R,sum_congr rfl p.roots,
        sum_const,smul_eq_mul,p.rc] at d
    omega
  obtain ⟨w,wb,dw⟩ := exist
  let N := links G B w
  have size : 4 ≤ N.card := by
    have := p.deg w wb
    unfold N;rw [link_card];omega
  obtain ⟨x,xn⟩ := card_pos.mp (show 0 < N.card by omega)
  have cover : ∀ z ∈ N, 2 ≤ inside G R w ∧ ∀ t ∈ R, G.Adj w t → G.Adj z t := by
    intro z hz
    obtain ⟨zb,wz⟩ := mem_filter.mp hz
    exact common_defect G h hn n l jc je rfl rfl wb zb wz dw
  obtain ⟨r,hr,s,hs,sr⟩ := two_in (S := links G R w) (by rw [link_card];exact (cover x xn).1)
  obtain ⟨rr,wr⟩ := mem_filter.mp hr
  obtain ⟨rs,ws⟩ := mem_filter.mp hs
  obtain ⟨xb,wx⟩ := mem_filter.mp xn
  obtain ⟨u,hu,v,hv,vu⟩ := two_in (S := N.erase x) (by rw [card_erase_of_mem xn];omega)
  have spots : ∀ z ∈ N.erase x, Spot G J r s w x z := by
    intro z hz
    obtain ⟨zx,zn⟩ := mem_erase.mp hz
    obtain ⟨zb,wz⟩ := mem_filter.mp zn
    have rz := ((cover _ zn).2 r rr wr).symm
    have sz := ((cover _ zn).2 s rs ws).symm
    have dz := (eleven_four G h hn (by omega) l jc je).2 _ zb
    exact ⟨(mem_sdiff.mp zb).1,rz.ne.symm,sz.ne.symm,wz.ne.symm,zx,
      .inr ⟨dz,rz,sz,wz⟩⟩
  exact vu (unique_spot G h hn n l jc je rr rs sr.symm wb xb wr.symm ws.symm
    ((cover _ xn).2 r rr wr).symm ((cover _ xn).2 s rs ws).symm wx (spots _ hv) (spots _ hu))

theorem seventeen_counts (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 17) {A U J : Finset V} (l : Layers G A U J) :
    twice G A = 44 ∧ twice G U = 54 ∧ twice G J = 64 := by
  have a := l.order
  have b := l.second
  have c := l.edges₁
  have d := l.edges₂
  have e := small_edges G h hn (by omega) (by omega) l
  have z : twice G J ≠ 62 := seventeen_no_deficit G h hn n l (by omega)
  omega

namespace Seventeen
structure Bad : Prop where
  regular : Eight G
  none : ¬ ∃ part : V → Bool, IsInternal G part
  order : Fintype.card V = 17

structure MaxTen (U : Finset V) : Prop where
  card : U.card = 10
  edges : twice G U = 54

def terminals (S : Finset V) := S.filter (fun i => inside G S i = 3)

lemma short_weak (p : Bad G) {S : Finset V} (hc : S.card ≤ 7) : Weak G S := by
  rintro ⟨K,hk,c⟩
  exact no_seven G p.regular p.none (by rw [p.order]; decide) ((card_le_card hk).trans hc) c

lemma eight_cap (p : Bad G) {S : Finset V} (hc : S.card = 8) :
    twice G S ≤ 36 ∧ (twice G S = 36 → Weak G S) := by
  have n := p.order
  have c := card_compl S
  have e := small_set_cap G p.regular p.none S (by omega) (by omega)
  refine ⟨by omega,?_⟩
  intro eq bad
  have := core_cap G p.regular p.none S bad (by omega)
  omega

lemma nine_max (p : Bad G) : ∃ A : Finset V, A.card = 9 ∧ twice G A = 44 ∧ Densest G A := by
  have n := p.order
  obtain ⟨A,U,J,l⟩ := layers_of_no_internal G p.regular p.none (by omega)
  have a := l.order
  exact ⟨A,by omega,(seventeen_counts G p.regular p.none n l).1,l.max₀⟩

lemma ten_min (p : Bad G) {U : Finset V} (u : MaxTen G U) :
    ∀ x ∈ U, 5 ≤ inside G U x := by
  obtain ⟨A,c,e,m⟩ := nine_max G p
  have a := u.card
  have b := u.edges
  exact optimum_degrees G m (by omega) (by omega)

lemma ten_triangle (p : Bad G) {U : Finset V} (u : MaxTen G U) {x y : V}
    (hx : x ∈ U) (hy : y ∈ U) (dx : inside G U x = 5) (dy : inside G U y = 5)
    (xy : G.Adj x y) : ∃ z ∈ U, inside G U z = 5 ∧ G.Adj x z ∧ G.Adj y z := by
  obtain ⟨A,c,e,m⟩ := nine_max G p
  have n := p.order
  have a := u.card
  have b := u.edges
  exact low_triangle G p.regular p.none m (by omega) (by rw [card_compl];omega)
    (by omega) (by omega) (ten_min G p u) hx hy dx dy xy

lemma complement_seven (p : Bad G) {U : Finset V} :
    MaxTen G U ↔ Uᶜ.card = 7 ∧ twice G Uᶜ = 30 := by
  have n := p.order
  have c := card_compl U
  have a := degree_count G p.regular U
  have b := degree_count G p.regular Uᶜ
  rw [cut_symm] at b
  constructor
  · rintro ⟨f,g⟩
    exact ⟨by omega,by omega⟩
  · rintro ⟨f,g⟩
    exact ⟨by omega,by omega⟩

lemma has_terminal (p : Bad G) {E : Finset V} (hc : E.card = 7)
    (he : twice G E = 30) : (terminals G E).Nonempty := by
  obtain ⟨x,hx,dx⟩ := weak_point G (short_weak G p hc.le) (card_pos.mp (by omega))
  obtain ⟨c,d⟩ := delete_data G hx
  have e := weak_cap G (E.erase x) (short_weak G p (by omega)) (by omega)
  exact ⟨x,mem_filter.mpr ⟨hx,by omega⟩⟩

lemma opp_joins (p : Bad G) {U : Finset V} {x : V} (hx : x ∈ terminals G Uᶜ) :
    x ∉ U ∧ inside G U x = 5 := by
  obtain ⟨xo,d⟩ := mem_filter.mp hx
  have e := inside_add G p.regular x U
  exact ⟨mem_compl.mp xo, by omega⟩

lemma opp_independent (p : Bad G) {U : Finset V} (u : MaxTen G U) {x y : V}
    (hx : x ∈ terminals G Uᶜ) (hy : y ∈ terminals G Uᶜ) : ¬ G.Adj x y := by
  obtain ⟨c,e⟩ := (complement_seven G p).mp u
  obtain ⟨xu,dx⟩ := mem_filter.mp hx
  obtain ⟨yu,dy⟩ := mem_filter.mp hy
  intro xy
  have ye : y ∈ Uᶜ.erase x := mem_erase.mpr ⟨xy.ne.symm,yu⟩
  obtain ⟨cx,ex⟩ := delete_data G xu
  obtain ⟨cy,ey⟩ := delete_data G ye
  have d := inside_erase G xu y
  rw [if_pos xy] at d
  have cap := weak_cap G ((Uᶜ.erase x).erase y) (short_weak G p (by omega)) (by omega)
  omega

lemma low_count (p : Bad G) {U : Finset V} (u : MaxTen G U) :
    6 ≤ (roots G U).card ∧ (roots G U).card ≤ 8 := by
  have a := u.card
  have b := u.edges
  have lo : 6*U.card ≤ twice G U + (roots G U).card :=
    min_five_count G (ten_min G p u)
  have hi : ∀ x ∈ U, inside G U x + 3 * (if inside G U x = 5 then 1 else 0) ≤ 8 := by
    intro x _
    have := inside_add G p.regular x U
    split <;> omega
  have s := sum_le_sum hi
  rw [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, sum_const, smul_eq_mul] at s
  change twice G U + 3 * (roots G U).card ≤ U.card * 8 at s
  omega

lemma opp_cover (p : Bad G) {U : Finset V} (u : MaxTen G U)
    {x a b : V} (hx : x ∈ terminals G Uᶜ)
    (ha : a ∈ roots G U) (hb : b ∈ roots G U) (ab : G.Adj a b) :
    G.Adj x a ∨ G.Adj x b := by
  by_contra! bad
  obtain ⟨A,c,e,m⟩ := nine_max G p
  obtain ⟨xo,d⟩ := opp_joins G p hx
  obtain ⟨au,da⟩ := mem_filter.mp ha
  obtain ⟨bu,db⟩ := mem_filter.mp hb
  have sz := u.card
  have ed := u.edges
  have size := card_insert_of_notMem xo
  have edges := twice_insert G xo
  have ai := inside_erase G (mem_insert_self x U) a
  have bi := inside_erase G (mem_insert_self x U) b
  rw [erase_insert xo,if_neg bad.1] at ai
  rw [erase_insert xo,if_neg bad.2] at bi
  exact independent_roots G m (by omega) (by omega) (show a ∈ insert x U from mem_insert_of_mem au) (mem_insert_of_mem bu)
    (by omega) (by omega) ab

lemma opp_swap (p : Bad G) {U : Finset V} (u : MaxTen G U) {x r : V}
    (hx : x ∈ terminals G Uᶜ) (hr : r ∈ roots G U) (miss : ¬ G.Adj x r) :
    MaxTen G ((insert x U).erase r) ∧ r ∈ terminals G ((insert x U).erase r)ᶜ := by
  obtain ⟨xo,d⟩ := opp_joins G p hx
  obtain ⟨ru,dr⟩ := mem_filter.mp hr
  have sz := u.card
  have ed := u.edges
  have size := card_insert_of_notMem xo
  have edges := twice_insert G xo
  have ai := inside_erase G (mem_insert_self x U) r
  rw [erase_insert xo,if_neg miss] at ai
  obtain ⟨c,e⟩ := delete_data G (show r ∈ insert x U from mem_insert_of_mem ru)
  have f := inside_erase G (show r ∈ insert x U from mem_insert_of_mem ru) r
  simp only [G.loopless.irrefl,↓reduceIte] at f
  have b := inside_add G p.regular r ((insert x U).erase r)
  exact ⟨⟨by omega,by omega⟩,mem_filter.mpr ⟨mem_compl.mpr (notMem_erase _ _),by omega⟩⟩

structure LowTriple (U T : Finset V) : Prop where
  sub : T ⊆ U
  card : T.card = 3
  low : ∀ x ∈ T, inside G U x = 5
  deg : ∀ x ∈ T, inside G T x = 2

lemma reverse (p : Bad G) {U T : Finset V} (u : MaxTen G U) (t : LowTriple G U T) :
    MaxTen G (U \ T)ᶜ ∧ LowTriple G (U \ T)ᶜ T ∧ (U \ T)ᶜ \ T = Uᶜ := by
  have a := u.card
  have b := u.edges
  have c := t.card
  have s := card_sdiff_of_subset t.sub
  have d := twice_diff G t.sub
  have e : twice G T = 6 := by
    unfold twice
    rw [sum_congr rfl t.deg,sum_const,smul_eq_mul,c]
  have f : across G T U = 15 := by
    unfold across
    rw [sum_congr rfl t.low,sum_const,smul_eq_mul,c]
  have g : T ⊆ (U \ T)ᶜ := by
    intro x hx
    exact mem_compl.mpr fun h => (mem_sdiff.mp h).2 hx
  refine ⟨(complement_seven G p).mpr ?_,⟨g,c,?_,t.deg⟩,?_⟩
  · rw [compl_compl]
    exact ⟨by omega,by omega⟩
  · intro x hx
    have := inside_add G p.regular x (U \ T)
    have j := inside_split G t.sub x
    rw [t.low x hx,t.deg x hx] at j
    omega
  · ext x
    have i : x ∈ T → x ∈ U := fun h => t.sub h
    simp only [mem_sdiff,mem_compl]
    tauto

def val (f : V → Fin 10) (x : V) : ℕ := 2^(f x).val

def wt (f : V → Fin 10) (S : Finset V) (x : V) : ℕ :=
  ∑ y ∈ S, if G.Adj x y then val f y else 0

def energy (W : V → ℕ) (f : V → Fin 10) (S : Finset V) : ℕ :=
  ∑ x ∈ S, val f x * (2 * W x + wt G f S x)

lemma energy_step {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℕ) (f : V → Fin 10) {S : Finset V} {x : V}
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

lemma energy_two {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℕ) (f : V → Fin 10) {S : Finset V} {x y : V}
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

lemma energy_max_order {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℕ) {S : Finset V} {f : V → Fin 10}
    (opt : ∀ g : V → Fin 10, Set.InjOn g ↑S → energy G W g S ≤ energy G W f S)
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

lemma optimal_label (W : V → ℕ) {U : Finset V} (u : MaxTen G U) :
    ∃ f : V → Fin 10, Set.InjOn f ↑U ∧ ∀ x ∈ U, ∀ y ∈ U, f x < f y →
      W x + wt G f ((U.erase x).erase y) x ≤ W y + wt G f ((U.erase x).erase y) y := by
  let e := Finset.equivFinOfCardEq u.card
  let f : V → Fin 10 := fun x => if h : x ∈ U then e ⟨x,h⟩ else 0
  have i : Set.InjOn f ↑U := by
    intro a ha b hb h
    dsimp [f] at h
    rw [dif_pos (show a ∈ U from ha),dif_pos (show b ∈ U from hb)] at h
    exact congrArg Subtype.val (e.injective h)
  obtain ⟨g,hg,hmax⟩ := exists_max_image
    (univ.filter (fun g : V → Fin 10 => Set.InjOn g ↑U))
    (fun g => energy G W g U) ⟨f,mem_filter.mpr ⟨mem_univ _,i⟩⟩
  have j := (mem_filter.mp hg).2
  exact ⟨g,j,fun _ hx _ hy lt =>
    energy_max_order G W (fun a ha => hmax a (mem_filter.mpr ⟨mem_univ _,ha⟩)) j hx hy lt⟩

def pack (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2^i

def indices (m : ℕ) : Finset ℕ := (range 12).filter (fun i => m.testBit i)

def pick (e : ℕ → V) (m : ℕ) : Finset V := (indices m).image e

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

lemma idx_and (m n : ℕ) : indices (m &&& n) = indices m ∩ indices n := by
  ext i
  simp only [idx,mem_inter,Nat.testBit_and,Bool.and_eq_true]
  tauto

lemma idx_or (m n : ℕ) : indices (m ||| n) = indices m ∪ indices n := by
  ext i
  simp only [idx,mem_union,Nat.testBit_or,Bool.or_eq_true]
  tauto

lemma idx_range {n : ℕ} (le : n ≤ 12) : indices (2^n-1) = range n := by
  ext i
  rw [idx,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,mem_range]
  omega

lemma idx_one {i : ℕ} (le : i < 12) : indices (2^i) = {i} := by
  ext j
  rw [idx,Nat.testBit_two_pow,decide_eq_true_eq,mem_singleton]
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
    {f : V → Fin 10} (inv : ∀ i < 10, (f (e i)).val = i) (i m : ℕ)
    (sub : indices m ⊆ range 10) :
    wt G f (pick e m) (e i) = rowCode G e i &&& m := by
  rw [← pack_row G e i m,idx_row,pack,sum_filter,wt,pick,sum_image]
  · apply sum_congr rfl
    intro j hj
    simp only [val,inv j (mem_range.mp (sub hj))]
  · exact inj.mono (show (indices m : Set ℕ) ⊆ ↑(range 12) from fun _ hi => (mem_filter.mp hi).1)

def avoid (i j : ℕ) : ℕ := (2^10-1) ^^^ (2^i ||| 2^j)

lemma irange : indices 1023 = range 10 := idx_range (by decide : 10 ≤ 12)

lemma avoid_indices {i j : ℕ} (hi : i<10) (hj : j<10) :
    indices (avoid i j) = ((range 10).erase i).erase j := by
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
    {i j : ℕ} (hi : i<10) (hj : j<10) :
    pick e (avoid i j) = ((pick e 1023).erase (e i)).erase (e j) := by
  unfold pick
  rw [irange,avoid_indices hi hj]
  ext x
  simp only [mem_image,mem_erase,mem_range]
  constructor
  · rintro ⟨k,⟨kj,ki,hk⟩,rfl⟩
    have lt : ∀ l, l<10 → l ∈ range 12 := fun l e => mem_range.mpr (by omega)
    exact ⟨fun eq => kj (inj (lt k hk) (lt j hj) eq),
      fun eq => ki (inj (lt k hk) (lt i hi) eq),k,hk,rfl⟩
  · rintro ⟨xj,xi,k,hk,rfl⟩
    exact ⟨k,⟨fun a => xj (congrArg e a),fun a => xi (congrArg e a),hk⟩,rfl⟩

def bonus (U : Finset V) (x : V) : ℕ := if inside G U x = 5 then 1024 else 0

structure Canon (U : Finset V) (e : ℕ → V) : Prop where
  inj : Set.InjOn e ↑(range 12)
  main : pick e 1023 = U
  order : ∀ i j, i<j → j<10 →
    bonus G U (e i) + (rowCode G e i &&& avoid i j) ≤
    bonus G U (e j) + (rowCode G e j &&& avoid i j)

lemma canon_exists {U : Finset V} (u : MaxTen G U) {x y : V}
    (xo : x ∉ U) (yo : y ∉ U) (ne : x ≠ y) :
    ∃ e : ℕ → V, Canon G U e ∧ e 10 = x ∧ e 11 = y := by
  obtain ⟨f,inj,opt⟩ := optimal_label G (bonus G U) u
  have sur : U.image f = univ := eq_univ_of_card _
    (by rw [card_image_of_injOn inj, u.card,Fintype.card_fin])
  have ex : ∀ i : ℕ, ∃ z : V, i<10 → z ∈ U ∧ (f z).val = i := by
    intro i
    by_cases h : i<10
    · obtain ⟨z,hz,eq⟩ := mem_image.mp (show (⟨i,h⟩ : Fin 10) ∈ U.image f by rw [sur];simp)
      exact ⟨z,fun _ => ⟨hz,congrArg Fin.val eq⟩⟩
    exact ⟨x,fun w => (h w).elim⟩
  choose g hg using ex
  let e : ℕ → V := fun i => if i=10 then x else if i=11 then y else g i
  have h : ∀ i < 10, e i ∈ U ∧ (f (e i)).val = i := by
    intro i hi
    simpa [e,show i≠10 by omega,show i≠11 by omega] using hg i hi
  have ex : e 10 = x := rfl
  have ey : e 11 = y := rfl
  have ie : Set.InjOn e ↑(range 12) := by
    intro i hi j hj eq
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    have outside : ∀ k < 12, e k ∈ U → k < 10 := by
      intro k hk hk'
      by_contra! bad
      rcases (show k=10 ∨ k=11 by omega) with rfl|rfl
      · exact xo hk'
      · exact yo hk'
    by_cases ci : i<10
    · have cj := outside j b (eq ▸ (h i ci).1)
      exact (h i ci).2.symm.trans ((congrArg (fun z => (f z).val) eq).trans (h j cj).2)
    have cj : ¬ j<10 := fun l => ci (outside i a (eq.symm ▸ (h j l).1))
    rcases (show i=10 ∨ i=11 by omega) with rfl|rfl <;>
      rcases (show j=10 ∨ j=11 by omega) with rfl|rfl
    · rfl
    · exact (ne eq).elim
    · exact (ne eq.symm).elim
    · rfl
  have p : pick e 1023 = U := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      rw [irange] at hi
      exact (h i (mem_range.mp hi)).1
    rw [pick_card ie,irange,card_range,u.card]
  refine ⟨e,⟨ie,p,?_⟩,ex,ey⟩
  intro i j ij hj
  have hi := ij.trans hj
  have l : f (e i) < f (e j) := by
    change (f (e i)).val < (f (e j)).val
    rw [(h i hi).2,(h j hj).2]
    exact ij
  have z := opt _ (h i hi).1 _ (h j hj).1 l
  have a := pick_avoid ie hi hj
  rw [p] at a
  have sub : indices (avoid i j) ⊆ range 10 := by
    rw [avoid_indices hi hj]
    exact (erase_subset _ _).trans (erase_subset _ _)
  have w := pick_degree_weight G ie (f:=f) (fun k hk => (h k hk).2)
  rw [← a,w i _ sub,w j _ sub] at z
  exact z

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

def hm (k : ℕ) := 2^k-1
def lm (k : ℕ) := (2^10-1) ^^^ hm k

lemma idx_lm {k : ℕ} (le : k ≤ 10) : indices (lm k) = range 10 \ range k := by
  ext i
  rw [lm,hm,idx,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one,
    mem_sdiff,mem_range,mem_range]
  by_cases a : i<k
  · simp [a,a.trans_le le]
  simp [a]
  omega

lemma row_limit {i j : ℕ} (hi : i<10) (hj : j<10) (a : ℕ) : a &&& avoid i j < 1024 := by
  apply Nat.lt_pow_two_of_testBit (n:=10)
  intro t ht
  simp only [Nat.testBit_and,avoid,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow,decide_eq_false (show ¬t<10 by omega),decide_eq_false (show ¬i=t by omega),
    decide_eq_false (show ¬j=t by omega)]
  simp

structure Placed (U : Finset V) (e : ℕ → V) (k : ℕ) : Prop extends Canon G U e where
  few : 2 ≤ k
  many : k ≤ 4
  low : ∀ i < 10, inside G U (e i) = 5 ↔ k ≤ i

lemma placed_exists (p : Bad G) {U : Finset V} {e : ℕ → V}
    (u : MaxTen G U) (c : Canon G U e) : ∃ k, Placed G U e k := by
  have mono : ∀ i j, i < j → j < 10 → inside G U (e i) = 5 → inside G U (e j) = 5 := by
    intro i j ij hj di
    by_contra dj
    have h := c.order i j ij hj
    rw [bonus,bonus,if_pos di,if_neg dj] at h
    have := row_limit (ij.trans hj) hj (rowCode G e j)
    omega
  let T := (range 10).filter (fun i => inside G U (e i) = 5)
  have eq : T.image e = roots G U := by
    have a : (range 10).image e = U := by simpa only [pick,irange] using c.main
    ext x
    rw [roots,mem_filter,← a,mem_image,mem_image,a]
    simp only [T,mem_filter]
    constructor
    · rintro ⟨i,⟨hi,d⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,d⟩
    · rintro ⟨⟨i,hi,rfl⟩,d⟩
      exact ⟨i,⟨hi,d⟩,rfl⟩
  have size : T.card = (roots G U).card := by
    rw [← eq,card_image_of_injOn]
    exact fun i hi j hj h => c.inj
      (mem_range.mpr ((mem_range.mp (mem_filter.mp hi).1).trans (by decide : 10<12)))
      (mem_range.mpr ((mem_range.mp (mem_filter.mp hj).1).trans (by decide : 10<12))) h
  obtain ⟨s,t⟩ := low_count G p u
  refine ⟨10 - T.card,c,by omega,by omega,?_⟩
  intro i hi
  constructor
  · intro d
    have sub : range 10 \ range i ⊆ T := by
      intro j hj
      obtain ⟨a,b⟩ := mem_sdiff.mp hj
      have ij : i ≤ j := by rw [mem_range] at b;omega
      exact mem_filter.mpr ⟨a,ij.eq_or_lt.elim (fun h => h ▸ d) (fun h => mono i j h (mem_range.mp a) d)⟩
    have w := card_le_card sub
    rw [card_sdiff_of_subset (range_mono hi.le),card_range,card_range] at w
    omega
  · intro h
    by_contra bad
    have sub : T ⊆ range 10 \ range (i+1) := by
      intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      refine mem_sdiff.mpr ⟨a,?_⟩
      rw [mem_range]
      intro ji
      rcases lt_or_eq_of_le (show j ≤ i by omega) with l|rfl
      · exact bad (mono j i l hi b)
      exact bad b
    have w := card_le_card sub
    rw [card_sdiff_of_subset (range_mono hi),card_range,card_range] at w
    omega

lemma placed_large {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} {e : ℕ → V} {k i : ℕ}
    (c : Placed G U e k) (hi : i<10) : e i ∈ U := by
  rw [← c.main,pick_inj c.inj (by omega),irange,mem_range]
  exact hi

lemma placed_split {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} {e : ℕ → V} {k : ℕ}
    (c : Placed G U e k) : pick e (lm k) = roots G U ∧ pick e (hm k) = U \ roots G U := by
  have h := c.many
  have a : (range 10).image e = U := by simpa only [pick,irange] using c.main
  constructor
  · ext x
    rw [pick,idx_lm (by omega),mem_image,roots,mem_filter]
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨b,d⟩ := mem_sdiff.mp hi
      rw [mem_range] at b d
      exact ⟨placed_large G c b,(c.low i b).mpr (by omega)⟩
    · rintro ⟨hx,d⟩
      rw [← a] at hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have l := (c.low i (mem_range.mp hi)).mp d
      exact ⟨i,mem_sdiff.mpr ⟨hi,fun w => l.not_gt (mem_range.mp w)⟩,rfl⟩
  · ext x
    rw [pick,hm,idx_range (by omega),mem_image,mem_sdiff,roots,mem_filter]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have l := mem_range.mp hi
      have b : i<10 := by omega
      exact ⟨placed_large G c b,fun w => l.not_ge ((c.low i b).mp w.2)⟩
    · rintro ⟨hx,d⟩
      have b : inside G U x ≠ 5 := fun w => d ⟨hx,w⟩
      rw [← a] at hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact ⟨i,mem_range.mpr (lt_of_not_ge fun w => b ((c.low i (mem_range.mp hi)).mpr w)),rfl⟩

lemma placed_low_size {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} {e : ℕ → V} {k : ℕ}
    (c : Placed G U e k) : (roots G U).card = 10-k := by
  have m := c.many
  rw [← (placed_split G c).1,pick_card c.inj,idx_lm (by omega),
    card_sdiff_of_subset (range_mono (show k≤10 by omega)),card_range,card_range]

lemma degree_window (p : Bad G) {U : Finset V} {e : ℕ → V} {k : ℕ}
    (u : MaxTen G U) (c : Placed G U e k)
    (i : ℕ) (hi : i<10) :
    (if i<k then 6 else 5) ≤ inside G U (e i) ∧
    inside G U (e i) ≤ (if i<k then 10-k else 5) := by
  have hx := placed_large G c hi
  have n := c.many
  have a := u.card
  have b := u.edges
  have w := ten_min G p u
  have d := c.low i hi
  split
  · rename_i l
    have low := w (e i) hx
    have q := placed_low_size G c
    have t : ∀ y ∈ U.erase (e i), 6 ≤ inside G U y +
        if inside G U y = 5 then 1 else 0 := by
      intro y hy
      have := w y (mem_erase.mp hy).2
      split <;> omega
    have z := sum_le_sum t
    rw [sum_add_distrib,sum_boole,Nat.cast_id,sum_const,smul_eq_mul,card_erase_of_mem hx] at z
    have z' := add_sum_erase U (inside G U) hx
    change inside G U (e i) + _ = twice G U at z'
    have cap : ((U.erase (e i)).filter (fun y => inside G U y = 5)).card ≤
        (roots G U).card := card_le_card (filter_subset_filter _ (erase_subset _ _))
    omega
  · omega

lemma split_mass {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} {e : ℕ → V} {k : ℕ}
    (u : MaxTen G U) (c : Placed G U e k) :
    twice G (pick e (lm k)) + 54 = 10*(10-k) + twice G (pick e (hm k)) := by
  rw [(placed_split G c).1,(placed_split G c).2]
  have q := placed_low_size G c
  have d := twice_diff G (show roots G U ⊆ U from filter_subset _ _)
  have w : across G (roots G U) U = (10-k)*5 := by
    unfold across
    rw [sum_congr rfl (show ∀ i ∈ roots G U, inside G U i = 5 from fun _ hi => (mem_filter.mp hi).2),
      sum_const,smul_eq_mul,q]
  have b := u.edges
  omega

lemma low_clique (p : Bad G) {U C : Finset V} (u : MaxTen G U)
    (sub : C ⊆ roots G U) (four : C.card = 4) : twice G C < 12 := by
  have s : C ⊆ U := sub.trans (filter_subset _ _)
  have w : across G C U = 20 := by
    unfold across
    rw [sum_congr rfl (show ∀ i ∈ C, inside G U i = 5 from fun _ hi => (mem_filter.mp (sub hi)).2),
      sum_const,smul_eq_mul,four]
  have a := u.card
  have b := u.edges
  have c := card_sdiff_of_subset s
  have d := twice_diff G s
  have cap := weak_cap G (U \ C) (short_weak G p (by omega)) (by omega)
  omega

lemma no_kite (p : Bad G) {U : Finset V} {e : ℕ → V} {k a b : ℕ} (u : MaxTen G U)
    (c : Placed G U e k) (h : Fits G e a b) {m : ℕ} (sub : m &&& lm k = m)
    (four : pop m = 4) : mass a m < 12 := by
  rw [pop_count,← pick_card c.inj] at four
  have s : pick e m ⊆ roots G U := by
    rw [← (placed_split G c).1]
    unfold pick
    apply image_mono
    have z := idx_and m (lm k)
    rw [sub] at z
    exact z.symm ▸ inter_subset_right
  exact lt_of_le_of_lt (fits_mass G c.inj h m).1 (low_clique G p u s four)

lemma low_link (p : Bad G) {U : Finset V} {e : ℕ → V} {k a b : ℕ} (u : MaxTen G U)
    (c : Placed G U e k) (h : Fits G e a b) {i j : ℕ}
    (il : k ≤ i) (jl : k ≤ j) (hi : i<10) (hj : j<10)
    (ij : (row a i).testBit j = true) : row b i &&& row b j &&& lm k ≠ 0 := by
  have xy := ((bit_row G e i j).mp ((h i (by omega)).1 j ij)).2
  obtain ⟨z,hz,d,iz,jz⟩ := ten_triangle G p u (placed_large G c hi)
    (placed_large G c hj) ((c.low i hi).mpr il) ((c.low j hj).mpr jl) xy
  have zw : z ∈ pick e (lm k) := by
    rw [(placed_split G c).1]
    exact mem_filter.mpr ⟨hz,d⟩
  obtain ⟨t,ht,rfl⟩ := mem_image.mp zw
  obtain ⟨lt,tb⟩ := (idx _ _).mp ht
  have a₁ := (h i (by omega)).2 t ((bit_row G e i t).mpr ⟨lt,iz⟩)
  have a₂ := (h j (by omega)).2 t ((bit_row G e j t).mpr ⟨lt,jz⟩)
  intro eq
  have q := congrArg (fun r : ℕ => r.testBit t) eq
  simp only [Nat.testBit_and,a₁,a₂,tb,Nat.zero_testBit] at q
  contradiction

def conflict (k a b op z : ℕ) : Bool :=
  let i := z / 12
  let j := z % 12
  if op = 144 then
    decide (z<10 ∧ ((if z<k then 10-k else 5) < cnt a 1023 z ∨
      cnt b 1023 z < (if z<k then 6 else 5)))
  else if op = 145 then
    decide (j < i ∧ i<10 ∧ (k≤j ∨ i<k) ∧
      row b i &&& avoid j i < row a j &&& avoid j i)
  else if op = 146 then
    decide (mass a (lm k) + 54 > 10*(10-k) + mass b (hm k) ∨
      mass b (lm k) + 54 < 10*(10-k) + mass a (hm k))
  else if op = 147 then
    decide (k ≤ i ∧ k≤j ∧ i<10 ∧ j<10 ∧ (row a i).testBit j = true ∧
      row b i &&& row b j &&& lm k = 0)
  else
    decide (z &&& lm k = z ∧ pop z = 4 ∧ 12 ≤ mass a z)

lemma conflict_false (p : Bad G) {U : Finset V} {e : ℕ → V} {k a b : ℕ} (u : MaxTen G U)
    (c : Placed G U e k) (h : Fits G e a b) {op z : ℕ}
    (y : conflict k a b op z = true) : False := by
  unfold conflict at y
  dsimp only at y
  split at y
  · obtain ⟨hi,w⟩ := of_decide_eq_true y
    have d := fits_degrees G c.inj h 1023 z (by omega)
    rw [c.main] at d
    have q := degree_window G p u c z hi
    omega
  split at y
  · obtain ⟨lt,hi,side,w⟩ := of_decide_eq_true y
    let i := z/12
    let j := z%12
    have c₁ := c.order j i lt hi
    have e₁ : bonus G U (e i) = bonus G U (e j) := by
      unfold bonus
      rw [if_congr (c.low i hi) rfl rfl,if_congr (c.low j (lt.trans hi)) rfl rfl]
      dsimp [i,j]
      split <;> split <;> omega
    rw [e₁] at c₁
    have g := ((h j (by dsimp [j];omega)).1.and_right (avoid j i)).le
    have f := ((h i (by dsimp [i];omega)).2.and_right (avoid j i)).le
    change row b i &&& avoid j i < row a j &&& avoid j i at w
    exact (not_lt_of_ge (g.trans ((Nat.le_of_add_le_add_left c₁).trans f))) w
  split at y
  · have w := of_decide_eq_true y
    have e₁ := split_mass G u c
    have e₂ := fits_mass G c.inj h (lm k)
    have e₃ := fits_mass G c.inj h (hm k)
    omega
  split at y
  · obtain ⟨s,t,i,j,q,w⟩ := of_decide_eq_true y
    exact low_link G p u c h s t i j q w
  obtain ⟨s,t,w⟩ := of_decide_eq_true y
  exact (no_kite G p u c h s t).not_ge w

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

def scan (tape : ℕ → ℕ) (leaf : ℕ → ℕ → ℕ → Bool) (k : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => false
  | fuel+1,pos,a,b =>
    let code := tape pos
    let op := code % 256
    let z := code / 256
    if op < 144 then
      let m := edgeMask (op / 12) (op % 12)
      scan tape leaf k fuel (pos+1) (a ||| m) b &&
        scan tape leaf k fuel (pos+z) a (strip b m)
    else if op = 149 then leaf a b z
    else conflict k a b op z

lemma scan_sound (p : Bad G) {U : Finset V} {e : ℕ → V} {k : ℕ}
    (u : MaxTen G U) (c : Placed G U e k) {goal : Prop}
    {leaf : ℕ → ℕ → ℕ → Bool}
    (tail : ∀ a b z, Fits G e a b → leaf a b z = true → goal)
    {tape : ℕ → ℕ} {fuel pos a b : ℕ} (fits : Fits G e a b)
    (verified : scan tape leaf k fuel pos a b = true) : goal := by
  induction fuel generalizing pos a b with
  | zero => simp [scan] at verified
  | succ fuel ih =>
    rw [scan] at verified
    dsimp only at verified
    split at verified
    · rename_i ok
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp verified
      rcases fits_branch G fits (show (tape pos % 256)/12 < 12 by omega)
        (show (tape pos % 256)%12 < 12 by omega) with f|f
      · exact ih f l
      exact ih f r
    split at verified
    · exact tail _ _ _ fits verified
    exact (conflict_false G p u c fits verified).elim

def dictionary : ℕ := 0x3a4b00706000ac6200b06300b46d00b86e00bc6f00be0c00c219005a5600a06300a66d00aa6e00b20c00b418017219022824007657007a6000c26300c86d00d06f00d40c00d618006a60007062007463007e6e00826f009018001a60001254001856001a57002061003e63004a6f004e0c008462008863008e6d00926e00966f009a0c009c18000e48001049007c6300826d008a6f008e0c00e81900366000766e007a6f001061001663001c6d00226f00281801022400586000626300686d00706f000e49003657004463004a6d00526f00046d00086e000c6f001419003063003e6f012a2500046400086500304a004457008060008261006a56014a6101e263026c6e02726f02780c027a18027c19027e2402802500584b00665700c86000ca6100605400685501566101966302686e026e6f02740c027618027819027a24003c55008461007c6100966301226e01286f00726000746100de61011263018e6e01946f019a0c019c1800506000526100166200c66e00cc6f009060009261006c6301066e011418005a4b006a54006c5500d056014661014a62014e63018e6f01960c019818019a19019c24019e2500805600845700d26100d66200da63010c6f011819011a24001854001a55001c56009e6100a26200a66300d26f00da0c00dc1800de1900324a004e60006656004e5700b86100bc6200c063011a6f01220c01241800305700866300d66f00de0c000c48006261006a6300ae6f00b818019819000648000849007e62018a6f019824019a25003c5700c66200cc63013e19014024009a6f00a619008c6100906200225700926200986301326f013a0c013c18004a54000e5700466300ac6f00b40c004662000a5700526300a26f01621902a024001c3f002e48005a4a005e4b00825400745600545701506101546200245700de62000458008e54009055006e55007256004c55005056002857001e3f00504b00785500564b00765400aa5700b06100b46200b86300c40c00c61800c81900ca2400cc25006e56007861008063009224001a3f004c54005657005c61006463007419001048001249005656006462006863007618003654004a62005a0c00325700406300aa19019825022c2602fc4c03004d00726200786300860c008818008a19008c24008e2500183f007457007c6200826300900c00921800941900962400063c00083d004057004e63005c0c005e18006019004c57005a6300680c006a18002a57003262003863005463011824017a2502122602a24000524b005654005855009c5700fc6201026301100c011218011419011624011825011a26011c4000a057010862011c0c011e18012019012224012425012626012a4c00103e004657009462009a6300ae2400b02500b226002491002591003855003c56003e5700846300940c009618009819009a24009c25009e2600a658000a3c000c3d002e5700420c004418004619004824004a25004c26005a64007393002e6c00306d00326e004040007391006267000463000864000e65003095002c6d003a33003e40002f95002e95002d95002c95003e55009c60006861010662010c6d01106e01140c011618002e3e00043c00063d009e6000d46200da6d00de6e00e20c00826000b66d00ba6e00c01801a41902bc3302be3f02c040006654007055011e60019662019c6d01a06e01a40c01a61801a81901ac3f01ae4001b04b01bc4d005e6d00626e003e6200446d00486e00366d00401800fa3f00fe40000e4c011857059a58059e5905f066060667003a61002260000e54001055001256001460001661001862001e6e002819005249008c54008e5500905600926000946100966200a418006055006460006661006862006e6e00740c005c54005e55006260006461006662006c6e00741800ea19019033004860004a61004c6200526e005a18002e5600789400e63f02784003224b03284c032e4d002c55003060003261004854006c5600ba6100be6200f66e00fc0c00fe18003a5600726100766200a26e003a6000a46e00ac1802583f00243e006254006455000a3d00705600d86100dc6201286e012e0c01301801321901343301404b01464c03a84d03ac58002b95002a95002995000462002c6e00341800046100066200126e001c1900a633002895002795002695002595002495003848002395002295006e4a008654008855008a56008e6100219500209500083c000e3e005456005a6200f06e00f60c00f81800fa1900fc33010040000426001c3200283e000430000631000225007254007455007656007a61003e5400405500ca6e00d00c00d21800d41900d63300e04b01e24c02904d00cc6e00d20c00d418004e61000832003062002654011a1901f033020e4d006a6e00700c00721800440c002461003a6e010a4d031c5800065800324800344900364a00e66e00ec0c00ee18002c54005660000a48000c49001054001656003c61023a33023c3f023e40004a5600fe6e01040c010618004460004661005062009c6e00a20c005c60005e61000a54003a62009e6e014a19025233025c4b025e4c004848004a4900505500405600946000ac6100b062014c6e01520c015418015619015833015a3f015c40004e6e00540c005618003c0c002060002261000a6100366e003e18007c1900d43300384a004060004261003648003849003a4a00446100486200906e00960c009818009a19009c3300326000743f01124000044800064900506100546200846e008a0c008c18008e1900903300064c009e4d029457001f95001e9500143200163c00183d001a3e001d95001c95001b95005a54005c55008e5600ee61004254007462016a6e01700c017218017419017633017e4b01884c00203e004e4a007454010c61007862018c6e01920c019418019619019a3f01a64c01ac57002e61005e6e006a3300346100fc5700045700085800466e00306e002e6e00be3300405400425500445500966e009c0c009e1800a01900a23300666e01224c00786e00801800821900586e00646e002a6e013c5803ba5900266200866e00126200426e00480c000e62003e6e004618012033013658002e5400305500325600346000386200400c004218002856002a60002c61003e4a004655004856004a60004c61004e6200560c005818005a19005c33010e3f01144b011a4c01224d005861005c62006818003856003e61004262001e54002a61002e62003a1800881901004c01084d010c57011463001a9500263e002a48002c49003456003861003c6200460c004818002248002449002854002c56003462003e0c002c6200381800781900c23300c43f00c640004c48004e4900504a005254007856007e61008262008c0c008e1800901900923300943f009640001c3e005e54000231008456008a61008e6200980c009a18009c19009e3300b24c002a5400546100620c006418006619006a3f006c4000244800404a004454009661009a6200a40c00a61800a81900ac3f00b84c01325700144d003c3f000c4d00705802f659001995004062004c0c004e18000856002a62001a54001c5500045500065600286200020c00c440000826000e3000103100123200183e001a48001c49003e56006262006e0c007018007219007840007a4b014457001648001849004654004855004a55004e5600a80c00aa1800ac1900b24000b44b003254002656006062006c0c006e1800701900784b007a4c00143e002648002849002e5500043d00586200640c006618006819006e4000784c00084d00f45700345500064a005e62006a0c006c18006e1900764b00246200c25802ec59000e32001e3e00285500063200123c00143d00163e005262006018006219007857008c5800044b000c5700044900205500245600340c003618003819001891001991000626000830000a31000c32000e3c00103d00123e00144800025500300c00321800341900425700925800ac63001664006691000273005791000272004a91004b91000271000663000c64001465002a49005a55005e6000606100626c00646d00660c006826006e3300723e00783f007c40007e4a00124800023d001449002a55002e6000306100326c00346d00360c003826003a3200423e00464000143f00624b00784d005993004d9300664d00705701705801765901886601a467003e91003f9100027000189500179500169500159500243c00263d00284800203c00223d002649005054005255005460005661005a6d005e0c00602600623200643300723f00784a00804b000249002054002255002460002661002a6d00443f005c4a00744b01004d010658001c3c001e3d002048002249002454002655002860000824000a25000190000219001a3c001c3d00546d00580c005a26005c3200603300623e00684a003454003860000425000c30000e3100726d00760c007826007e3300803e00944a009c4b01624d00304b00524c00844d008656004e4c005e4d006257024c5800022400103000123100143c00163d001848001a49001c54001e5500026100266d002a0c002c26002e3200544b00364b009a4d019894004a4d001a4c00204d002256006e57010c58011662036c63047a64000c58001495001395001295001195001095000f95000e95006454006655006860006a61006e6d00720c007426007632007833007a3e00864000a84b00ac4c000d95000c95000b95000a95003c54000995000895001c4800079500103c001649000254003655007460007661007a6d007e0c008026008232008433009a40009c4a009e4b00084c00164d00b894001c40002e4a002e4d017c58023c59000657000e58000695000595000495003448003649003854003a55003c6000009000043100123d002c48002e4900305400325500026000366100766d007a0c007c26007e3200803300823e00843f00404b00d44c00649300044d00605600d45700264a00484c00324b00124c00564d00244a00684c00904d01245701f05803a059007193000456000857001058001e4a006a4c001a4d00083301589400624c00304d00424b002a4b005a4c00204a00384b00184c00824d00504c00864d011e5600709100424c00484d02d25803f65904106307cc64000257005893002c4c004c9300409300224c002a56005e57006258007491007265003291003391007493005891000266002c4b00564c00644d006a57004a4c00584d00729302709400324d003656006791009c62010e63000265001e5600205700039500029500183c000248001e49004a40004c4a004e4b000c91000195000a30000095000218000419000624000825000230000c3100023c001a3d001e4800204900225400245500266000286100026c00026d002e0c00302600323200343300363e00383f00284a00484b00904c00163f002a4a001c4a00744c00124000123f003c4b006e4c00985601345700144b000a4c00264d001c4c005c57009c5802be5900284b003056005257002693000c3e001a40003e4b00224a00444b00464c00364c00064d006256002c4a002e4b007c4c006c4c00124d00a65601645700284d00224b00264b00044c002c4d005256001c4b00204c004e4d007257010e58036059001a4a006293001a4b000e40002056005a57000a3e00204000104000124a00184000144000344b005c4c000a4d00244b00164000184a005e4c00104d000c4000244c000e4d00465600f25700464d02b09400659100104c003e4d00685700ce5802605902c262067c63004091000264000e5600105700339300104a00124b000633000c4a000e4b00063f00043e003c4c00039000649100084000304c00425600925700c05800064b00709300044a00084b001056001e57000e3f00144a001e4b00329300083e000a3f00144c000c3f00049000204b00022600043200043300569300103f00639300044000024b00264c004c56000e4a00184b00063e00164a00064000104b00384c004a9300164b003e9300083f000290000232000233000a4000084a00023f000a4b00284c004456009a57011e5801466300079000025600579300069000024a004b93000590002691003f9300009200023e00043f005991000240000a4a000c4b00024c005a9100024d001456001657004c91000258004d9100025903c09400025a0002620008900002630024640244650baa660cc06700026e00099000026f000000

def readCode (chunks : ℕ → ℕ) (pos : ℕ) : ℕ :=
  (dictionary >>> (24*((chunks (pos/256) >>> (11*(pos%256))) % 2048))) % 16777216

def Included (m n : ℕ) : Bool := m &&& n == m

lemma sub_idx {m n : ℕ} (h : Included m n = true) : indices m ⊆ indices n := by
  have a := idx_and m n
  rw [show m &&& n = m from eq_of_beq h] at a
  exact a.symm ▸ inter_subset_right

lemma sub_pick {V : Type} [DecidableEq V] {e : ℕ → V} {m n : ℕ} (h : Included m n = true) :
    pick e m ⊆ pick e n := image_mono e (sub_idx h)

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

lemma pick_or {V : Type} [DecidableEq V] (e : ℕ → V) (m n : ℕ) : pick e (m ||| n) = pick e m ∪ pick e n := by
  rw [pick,idx_or,image_union]
  rfl

lemma pick_single {V : Type} [DecidableEq V] (e : ℕ → V) {i : ℕ} (hi : i<12) : pick e (2^i) = {e i} := by
  rw [pick,idx_one hi,image_singleton]

def GraphCode (e : ℕ → V) (g : ℕ → ℕ) (dom : ℕ) : Prop :=
  ∀ i ∈ indices dom, ∀ j ∈ indices dom, (g i).testBit j = true ↔ G.Adj (e i) (e j)

def deg (g : ℕ → ℕ) (m i : ℕ) : ℕ := pop (g i &&& m)

lemma code_deg {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} {g : ℕ → ℕ} {dom m i : ℕ}
    (inj : Set.InjOn e ↑(range 12)) (h : GraphCode G e g dom)
    (s : indices m ⊆ indices dom) (hi : i ∈ indices dom) :
    deg g m i = inside G (pick e m) (e i) := by
  rw [deg,pop_count,← idx_deg G inj]
  congr 1
  rw [idx_row,idx_and]
  ext j
  rw [mem_inter,mem_filter]
  by_cases hj : j ∈ indices m
  · rw [idx,h i hi j (s hj)]
    have := ((idx _ _).mp hj).1
    tauto
  tauto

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

def crowded (g : ℕ → ℕ) (dom s : ℕ) : Bool :=
  Included s dom &&
  (let n := pop s
   let tight := each s (fun i => decide (4 ≤ deg g s i))
   if n=8 then decide (36 < tally (deg g s) 12 s) ||
       (decide (36 ≤ tally (deg g s) 12 s) && tight)
   else decide (1 ≤ n ∧ n ≤ 7) && tight)

lemma crowded_false (p : Bad G) {e : ℕ → V} {g : ℕ → ℕ} {dom s : ℕ}
    (inj : Set.InjOn e ↑(range 12)) (h : GraphCode G e g dom)
    (z : crowded g dom s = true) : False := by
  obtain ⟨sub,q⟩ := Bool.and_eq_true_iff.mp z
  have d := fun i (hi : i ∈ indices s) => code_deg G inj h (sub_idx sub) (sub_idx sub hi)
  have t : each s (fun i => decide (4 ≤ deg g s i)) = true →
      ∀ x ∈ pick e s, 4 ≤ inside G (pick e s) x := by
    intro a x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [← d i hi]
    exact of_decide_eq_true (each_true.mp a i hi)
  have massEq : tally (deg g s) 12 s = twice G (pick e s) := by
    rw [tally_sum]
    unfold twice pick
    rw [sum_image]
    · exact sum_congr rfl d
    exact fun i hi j hj eq => inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 eq
  have cardEq : pop s = (pick e s).card := by rw [pick_card inj,pop_count]
  dsimp only at q
  rw [cardEq,massEq] at q
  split at q
  · rename_i eight
    obtain ⟨cap,w⟩ := eight_cap G p eight
    rw [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,decide_eq_true_eq] at q
    rcases q with a|⟨a,b⟩
    · omega
    exact w (by omega) ⟨_,Subset.rfl,card_pos.mp (by omega),t b⟩
  obtain ⟨c,b⟩ := Bool.and_eq_true_iff.mp q
  have w := of_decide_eq_true c
  exact no_seven G p.regular p.none (by rw [p.order];decide) w.2 ⟨card_pos.mp w.1,t b⟩

def extend (a x y i : ℕ) : ℕ :=
  if i = 10 then x else if i = 11 then y else
  (row a i &&& 1023) ||| (if x.testBit i then 2^10 else 0) ||| (if y.testBit i then 2^11 else 0)

def Closed (a b : ℕ) : Bool :=
  (List.range 10).all (fun i => (row a i &&& 1023) == (row b i &&& 1023))

lemma closed_code {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} {a b : ℕ} (h : Fits G e a b) (cl : Closed a b = true) :
    GraphCode G e (row a) 1023 := by
  intro i hi j hj
  rw [irange,mem_range] at hi hj
  have w := eq_of_beq (List.all_eq_true.mp cl i (List.mem_range.mpr hi))
  have z : Nat.testBit 1023 j = true :=
    ((idx 1023 j).mp (irange.symm ▸ mem_range.mpr hj)).2
  have l := h i (by omega)
  refine ⟨fun u => ((bit_row G e i j).mp (l.1 j u)).2,fun u => ?_⟩
  have p := l.2 j ((bit_row G e i j).mpr ⟨by omega,u⟩)
  have q := congrArg (fun t : ℕ => t.testBit j) w
  simpa only [Nat.testBit_and,z,p,Bool.and_true] using q

def outside (e : ℕ → V) (i : ℕ) := rowCode G e i &&& 1023

lemma outside_bit {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (e : ℕ → V) (i j : ℕ) :
    (outside G e i).testBit j = true ↔ j<10 ∧ G.Adj (e i) (e j) := by
  have z : Nat.testBit 1023 j = decide (j<10) := Nat.testBit_two_pow_sub_one 10 j
  rw [outside,Nat.testBit_and,Bool.and_eq_true,bit_row,z,decide_eq_true_eq]
  exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨by omega,a.2⟩,a.1⟩⟩

lemma extend_bit {i : ℕ} (hi : i<10) (a x y j : ℕ) :
    (extend a x y i).testBit j = true ↔
     (row a i).testBit j = true ∧ j<10 ∨ x.testBit i = true ∧ 10=j ∨ y.testBit i = true ∧ 11=j := by
  have z : Nat.testBit 1023 j = decide (j<10) := Nat.testBit_two_pow_sub_one 10 j
  rw [extend,if_neg (by omega),if_neg (by omega)]
  split <;> split <;>
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,z,Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_two_pow,Nat.zero_testBit] <;> tauto

lemma extend_one {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} {a : ℕ} (h : GraphCode G e (row a) 1023) :
    GraphCode G e (extend a (outside G e 10) 0) 2047 := by
  intro i hi j hj
  rw [show indices 2047 = range 11 from idx_range (by decide : 11 ≤ 12),mem_range] at hi hj
  rcases lt_or_eq_of_le (show i≤10 by omega) with lt|rfl
  · rw [extend_bit lt,outside_bit,Nat.zero_testBit]
    rcases lt_or_eq_of_le (show j≤10 by omega) with l|rfl
    · have ij := h i (by rw [irange,mem_range]; exact lt) j (by rw [irange,mem_range];exact l)
      rw [ij]
      simp [l,show 10≠j by omega]
    simp [lt,G.adj_comm (e 10)]
  rw [extend,if_pos rfl,outside_bit]
  rcases lt_or_eq_of_le (show j≤10 by omega) with l|rfl
  · simp [l]
  simp

lemma extend_two {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} {a : ℕ} (h : GraphCode G e (row a) 1023)
    (miss : ¬ G.Adj (e 10) (e 11)) :
    GraphCode G e (extend a (outside G e 10) (outside G e 11)) 4095 := by
  intro i hi j hj
  rw [show indices 4095 = range 12 from idx_range (by decide : 12 ≤ 12),mem_range] at hi hj
  have dis := fun j (l : j<12) => (show j<10 ∨ j=10 ∨ j=11 by omega)
  rcases dis i hi with lt|rfl|rfl
  · rw [extend_bit lt,outside_bit,outside_bit]
    rcases dis j hj with l|rfl|rfl
    · have ij := h i (by rw [irange,mem_range];exact lt) j (by rw [irange,mem_range];exact l)
      rw [ij]
      simp [l,show 10≠j by omega,show 11≠j by omega]
    · simp [lt,G.adj_comm (e 10)]
    · simp [lt,G.adj_comm (e 11)]
  · rw [extend,if_pos rfl,outside_bit]
    rcases dis j hj with l|rfl|rfl
    · simp [l]
    · simp
    simp [miss]
  rw [extend,if_neg (by decide),if_pos rfl,outside_bit]
  rcases dis j hj with l|rfl|rfl
  · simp [l]
  · simp [G.adj_comm (e 11),miss]
  simp

def baseMasks : ℕ :=
  0x100010116000101160116166800010116011616680116166816686880000101160116166801161668166868800116166816686880166868806880800000010116011616680116166816686880011616681668688016686880688080000116166816686880166868806880800016686880688080006880800080000000

def hits (i : ℕ) : ℕ :=
  ((2^1024-1) / (2^(2^i)+1)) <<< (2^i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
lemma base_correct : ∀ m : Fin 1024, baseMasks.testBit m = decide (pop m = 5) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
lemma hits_correct : ∀ i : Fin 10, ∀ m : Fin 1024,
    (hits i).testBit m = m.val.testBit i := by
  decide +kernel

lemma term_seed (p : Bad G) {U : Finset V} {e : ℕ → V} {k : ℕ}
    (c : Placed G U e k) {t : ℕ} (h : e t ∈ terminals G Uᶜ) :
    (outside G e t) < 1024 ∧ baseMasks.testBit (outside G e t) = true := by
  have size : outside G e t < 1024 := by
    apply Nat.lt_pow_two_of_testBit (n:=10)
    intro i hi
    exact Bool.eq_false_iff.mpr fun b => hi.not_gt ((outside_bit G e t i).mp b).1
  have card := base_correct ⟨outside G e t,size⟩
  refine ⟨size,card.trans (decide_eq_true ?_)⟩
  change pop (rowCode G e t &&& 1023) = 5
  rw [pop_count,idx_deg G c.inj,c.main]
  exact (opp_joins G p h).2

def keepMask (k a z : ℕ) : ℕ :=
  let i := z/12
  let j := z%12
  if k ≤ i ∧ i < 10 ∧ k ≤ j ∧ j < 10 ∧ (row a i).testBit j = true then
    hits i ||| hits j
  else baseMasks

lemma term_keep (p : Bad G) {U : Finset V} {e : ℕ → V} {k a b : ℕ}
    (u : MaxTen G U) (c : Placed G U e k) (h : Fits G e a b)
    {t : ℕ} (x : e t ∈ terminals G Uᶜ) (z : ℕ) :
    (keepMask k a z).testBit (outside G e t) = true := by
  obtain ⟨size,seed⟩ := term_seed G p c x
  unfold keepMask
  dsimp only
  split
  · rename_i ok
    obtain ⟨il,ih,jl,jh,q⟩ := ok
    have ij := ((bit_row G e _ _).mp ((h _ (ih.trans (by decide : 10<12))).1 _ q)).2
    have w := opp_cover G p u x
      (mem_filter.mpr ⟨placed_large G c ih,(c.low _ ih).mpr il⟩)
      (mem_filter.mpr ⟨placed_large G c jh,(c.low _ jh).mpr jl⟩) ij
    have bit : ∀ i, i<10 → (hits i).testBit (outside G e t) = (outside G e t).testBit i :=
      fun i hi => hits_correct ⟨i,hi⟩ ⟨_,size⟩
    rw [Nat.testBit_or,Bool.or_eq_true,bit _ ih,bit _ jh,outside_bit,outside_bit]
    exact w.imp (fun q => ⟨ih,q⟩) (fun q => ⟨jh,q⟩)
  exact seed

def missingTri (g : ℕ → ℕ) (m i j : ℕ) : Bool :=
  decide (m.testBit i = true ∧ i<12 ∧ m.testBit j = true ∧ j<12 ∧
      (g i).testBit j = true ∧ deg g m i = 5 ∧ deg g m j = 5) &&
  each (g i &&& g j &&& m) (fun k => deg g m k != 5)

lemma missing_false (p : Bad G) {e : ℕ → V} {g : ℕ → ℕ} {dom m i j : ℕ}
    (inj : Set.InjOn e ↑(range 12)) (h : GraphCode G e g dom)
    (s : indices m ⊆ indices dom) (u : MaxTen G (pick e m))
    (z : missingTri g m i j = true) : False := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp z
  obtain ⟨i₁,i₂,j₁,j₂,aij,di,dj⟩ := of_decide_eq_true a
  have hi := (idx m i).mpr ⟨i₂,i₁⟩
  have hj := (idx m j).mpr ⟨j₂,j₁⟩
  rw [code_deg G inj h s (s hi)] at di
  rw [code_deg G inj h s (s hj)] at dj
  obtain ⟨x,hx,dx,ix,jx⟩ := ten_triangle G p u
    (mem_image_of_mem e hi) (mem_image_of_mem e hj) di dj ((h i (s hi) j (s hj)).mp aij)
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  have wk : k ∈ indices (g i &&& g j &&& m) := by
    rw [idx,Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true]
    obtain ⟨k₁,k₂⟩ := (idx m k).mp hk
    exact ⟨k₁,⟨(h i (s hi) k (s hk)).mpr ix,(h j (s hj) k (s hk)).mpr jx⟩,k₂⟩
  have w := each_true.mp b k wk
  simp [code_deg G inj h s (s hk),dx] at w

def fourLow (g : ℕ → ℕ) (m w : ℕ) : Bool :=
  Included w m && (pop w == 4) && each w (fun i => deg g m i == 5) &&
  decide (12 ≤ tally (deg g w) 12 w)

lemma four_false (p : Bad G) {e : ℕ → V} {g : ℕ → ℕ} {dom m w : ℕ}
    (inj : Set.InjOn e ↑(range 12)) (h : GraphCode G e g dom)
    (s : indices m ⊆ indices dom) (u : MaxTen G (pick e m))
    (z : fourLow g m w = true) : False := by
  simp only [fourLow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at z
  obtain ⟨⟨⟨sub,c⟩,l⟩,hi⟩ := z
  have r := sub_idx sub
  have low : pick e w ⊆ roots G (pick e m) := by
    intro x hx
    obtain ⟨i,wi,rfl⟩ := mem_image.mp hx
    apply mem_filter.mpr
    refine ⟨mem_image_of_mem e (r wi),?_⟩
    rw [← code_deg G inj h s (s (r wi))]
    exact eq_of_beq (each_true.mp l i wi)
  rw [pop_count,← pick_card inj] at c
  have q := low_clique G p u low c
  have e₁ : tally (deg g w) 12 w = twice G (pick e w) := by
    rw [tally_sum]
    unfold twice pick
    rw [sum_image]
    · exact sum_congr rfl fun i hi => code_deg G inj h (r.trans s) (s (r hi))
    exact fun i hi j hj eq => inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 eq
  omega

def veto (k a x z : ℕ) : Bool :=
  let g := extend a x 0
  if z < 2048 then crowded g 2047 z else
    let r := z / 4096 - 1
    let w := z % 4096
    let m := strip 2047 (2^r)
    (decide (k ≤ r ∧ r<10) && !x.testBit r) &&
      if w < 144 then missingTri g m (w/12) (w%12)
      else fourLow g m (w-144)

lemma plus_ten {V : Type} [DecidableEq V] (e : ℕ → V) :
    pick e 2047 = insert (e 10) (pick e 1023) := by
  have h := pick_or e (2^10) 1023
  rw [pick_single e (by decide : 10<12),singleton_union] at h
  exact h

lemma veto_false (p : Bad G) {U : Finset V} {e : ℕ → V} {k a z : ℕ}
    (u : MaxTen G U) (c : Placed G U e k) (h : GraphCode G e (row a) 1023)
    (x : e 10 ∈ terminals G Uᶜ) (bad : veto k a (outside G e 10) z = true) : False := by
  have trace := extend_one G h
  unfold veto at bad
  dsimp only at bad
  split at bad
  · exact crowded_false G p c.inj trace bad
  obtain ⟨a₁,a₂⟩ := Bool.and_eq_true_iff.mp bad
  obtain ⟨ok,miss⟩ := Bool.and_eq_true_iff.mp a₁
  obtain ⟨lo,hi⟩ := of_decide_eq_true ok
  let r := z/4096-1
  have me : ¬ G.Adj (e 10) (e r) := by
    intro adj
    have q := (outside_bit G e 10 r).mpr ⟨hi,adj⟩
    exact (Bool.not_eq_true' _).mp miss |>.symm.trans q |> Bool.false_ne_true
  have l : e r ∈ roots G U :=
    mem_filter.mpr ⟨placed_large G c hi,(c.low r hi).mpr lo⟩
  have sub : indices (strip 2047 (2^r)) ⊆ indices 2047 := by
    intro i w
    rw [idx,strip_bit] at w
    exact (idx _ _).mpr ⟨w.1,w.2.1⟩
  have v : MaxTen G (pick e (strip 2047 (2^r))) := by
    rw [pick_subtract e c.inj,plus_ten,c.main,pick_single e (show r<12 by dsimp [r];omega)]
    rw [sdiff_singleton_eq_erase]
    exact (opp_swap G p u x l me).1
  split at a₂
  · exact missing_false G p c.inj trace sub v a₂
  exact four_false G p c.inj trace sub v a₂

def remain (k a : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => baseMasks
  | n+1,recs =>
      let step := recs % 67108864
      let prev := remain k a n (recs >>> 26)
      if step < 144 then prev &&& keepMask k a step
      else
        let x := step % 1024
        if veto k a x (step/1024) then strip prev (2^x)
        else prev

lemma remain_bit (p : Bad G) {U : Finset V} {e : ℕ → V} {k a b : ℕ}
    (u : MaxTen G U) (c : Placed G U e k) (h : Fits G e a b)
    
    {t : ℕ} (t₁ : e t ∈ terminals G Uᶜ)
    (bad : ∀ z, veto k a (outside G e t) z = true → False)
    (n recs : ℕ) : (remain k a n recs).testBit (outside G e t) = true := by
  induction n generalizing recs with
  | zero => exact (term_seed G p c t₁).2
  | succ n ih =>
    rw [remain]
    dsimp only
    split
    · rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨ih _,term_keep G p u c h t₁ _⟩
    split
    · rename_i q
      rw [strip_bit,Nat.testBit_two_pow,decide_eq_true_eq]
      refine ⟨ih _,fun eq => ?_⟩
      rw [eq] at q
      exact bad _ q
    exact ih _

def offered : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,v => (v%1024) :: offered n (v >>> 10)

def unionBits : List ℕ → ℕ
  | [] => 0
  | t::ts => (2^t) ||| unionBits ts

lemma union_bit (ts : List ℕ) (i : ℕ) : (unionBits ts).testBit i = true → i ∈ ts := by
  induction ts with
  | nil => simp [unionBits]
  | cons t ts ih =>
    rw [unionBits,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
    intro h
    exact List.mem_cons.mpr (h.imp Eq.symm ih)

def leafProc (tail : ℕ → ℕ → List ℕ → ℕ → Bool) (k data a b : ℕ) : Bool :=
  if data % 4096 != 0 then Closed a b && crowded (row a) 1023 (data % 4096) else
    let r := data >>> 12
    let n := r%64
    let v := r >>> 6
    let rest := v >>> (26*n)
    let l := rest%32
    let bytes := rest >>> 5
    let ts := offered l bytes
    Closed a b && Included (remain k a n v) (unionBits ts) &&
      tail k a ts (bytes >>> (10*l))

def flipLast (e : ℕ → V) : ℕ → V := e ∘ Equiv.swap 10 11

lemma flip_first {V : Type} (e : ℕ → V) {i : ℕ} (hi : i < 10) : flipLast e i = e i := by
  simpa only [flipLast,Function.comp_apply] using
    congrArg e (Equiv.swap_apply_of_ne_of_ne (show i≠10 by omega) (show i≠11 by omega))

lemma flip_out {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (e : ℕ → V) : outside G (flipLast e) 10 = outside G e 11 := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [outside_bit,outside_bit]
  by_cases h : j<10
  · rw [flip_first e h,show flipLast e 10 = e 11 by simp [flipLast]]
  simp [h]

lemma flip_placed {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} {U : Finset V} {k : ℕ} (c : Placed G U e k) :
    Placed G U (flipLast e) k := by
  have l : ∀ i < 12, Equiv.swap 10 11 i < 12 := by
    intro i hi
    rw [Equiv.swap_apply_def]
    split <;> try decide
    split <;> omega
  refine ⟨⟨?_,?_,?_⟩,c.few,c.many,?_⟩
  · intro i hi j hj h
    exact (Equiv.swap 10 11).injective (c.inj (mem_range.mpr (l i (mem_range.mp hi)))
      (mem_range.mpr (l j (mem_range.mp hj))) h)
  · rw [← c.main,pick,pick,irange]
    exact image_congr fun i hi => flip_first e (mem_range.mp hi)
  · intro i j ij hj
    have hi := ij.trans hj
    have eq : ∀ r < 10, rowCode G (flipLast e) r &&& avoid i j =
        rowCode G e r &&& avoid i j := by
      intro r hr
      apply Nat.eq_of_testBit_eq
      intro t
      apply Bool.eq_iff_iff.mpr
      rw [Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,bit_row,bit_row,
        flip_first e hr]
      have h : t<12 → (avoid i j).testBit t = true → t<10 := by
        intro a b
        have w := (idx _ _).mpr (show t<12 ∧ (avoid i j).testBit t = true from ⟨a,b⟩)
        rw [avoid_indices hi hj,mem_erase,mem_erase,mem_range] at w
        exact w.2.2
      by_cases t₀ : t<10
      · rw [flip_first e t₀]
      tauto
    rw [eq i hi,eq j hj,flip_first e hi,flip_first e hj]
    exact c.order i j ij hj
  intro i hi
  rw [flip_first e hi]
  exact c.low i hi

lemma veto_second (p : Bad G) {U : Finset V} {e : ℕ → V} {k a z : ℕ}
    (u : MaxTen G U) (c : Placed G U e k) (h : GraphCode G e (row a) 1023)
    (x : e 11 ∈ terminals G Uᶜ) (bad : veto k a (outside G e 11) z = true) : False := by
  have g : GraphCode G (flipLast e) (row a) 1023 := by
    intro i hi j hj
    rw [h i hi j hj]
    rw [irange,mem_range] at hi hj
    rw [flip_first e hi,flip_first e hj]
  rw [← flip_out G e] at bad
  exact veto_false G p u (flip_placed G c) g (by simpa [flipLast] using x) bad

lemma leaf_sound (p : Bad G) {U : Finset V} {e : ℕ → V} {k a b : ℕ}
    (u : MaxTen G U) (c : Placed G U e k) (h : Fits G e a b)
    {tail : ℕ → ℕ → List ℕ → ℕ → Bool} {record : ℕ}
    (q : leafProc tail k record a b = true) :
    GraphCode G e (row a) 1023 ∧ ∃ ts rest, tail k a ts rest = true ∧
      (e 10 ∈ terminals G Uᶜ → outside G e 10 ∈ ts) ∧
      (e 11 ∈ terminals G Uᶜ → outside G e 11 ∈ ts) := by
  unfold leafProc at q
  split at q
  · obtain ⟨cl,bad⟩ := Bool.and_eq_true_iff.mp q
    exact (crowded_false G p c.inj (closed_code G h cl) bad).elim
  dsimp only at q
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp q
  obtain ⟨cl,sub⟩ := Bool.and_eq_true_iff.mp l
  have g := closed_code G h cl
  have inc : ∀ {m n}, Included m n = true → Below m n := by
    intro m n sub i w
    have z := congrArg (fun n : ℕ => n.testBit i) (eq_of_beq sub)
    simpa only [Nat.testBit_and,w,Bool.true_and] using z
  have bit := inc sub
  exact ⟨g,_,_,r,(fun x => union_bit _ _
    (bit _ (remain_bit G p u c h x (fun _ => veto_false G p u c g x) _ _))),
    (fun y => union_bit _ _
    (bit _ (remain_bit G p u c h y (fun _ => veto_second G p u c g y) _ _)))⟩

def Gather (m : ℕ) (f : ℕ → Bool) := tally (fun i => if f i then 2^i else 0) 12 m

lemma gather_eq (m : ℕ) (f : ℕ → Bool) :
    Gather m f = pack ((indices m).filter (fun i => f i)) := by
  rw [Gather,tally_sum,pack]
  conv => rhs; rw [sum_filter]
  rfl

lemma gather_idx (m : ℕ) (f : ℕ → Bool) :
    indices (Gather m f) = (indices m).filter (fun i => f i) := by
  rw [gather_eq]
  ext i
  rw [idx,bit_pack,mem_filter,idx]
  tauto

lemma gather_pick {V : Type} [DecidableEq V] {e : ℕ → V} {m : ℕ} {f : ℕ → Bool}
    {P : V → Prop} [DecidablePred P] (h : ∀ i ∈ indices m, f i = true ↔ P (e i)) :
    pick e (Gather m f) = (pick e m).filter P := by
  unfold pick
  rw [gather_idx]
  ext x
  rw [mem_filter,mem_image,mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨u,v⟩ := mem_filter.mp hi
    exact ⟨⟨i,u,rfl⟩,(h i u).mp v⟩
  · rintro ⟨⟨i,u,rfl⟩,v⟩
    exact ⟨i,mem_filter.mpr ⟨u,(h i u).mpr v⟩,rfl⟩

lemma graph_dom {dom m : ℕ} (eq : dom = 4095) : indices m ⊆ indices dom := by
  rw [eq,show indices 4095 = range 12 from idx_range (by decide : 12 ≤ 12)]
  exact filter_subset _ _

def Dset (g : ℕ → ℕ) (m d : ℕ) : ℕ := Gather m (fun i => deg g m i == d)

lemma dset_eq {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} {g : ℕ → ℕ} {dom m : ℕ}
    (inj : Set.InjOn e ↑(range 12)) (h : GraphCode G e g dom)
    (s : indices m ⊆ indices dom) (d : ℕ) :
    pick e (Dset g m d) = (pick e m).filter (fun i => inside G (pick e m) i = d) := by
  apply gather_pick
  intro i hi
  simp only [beq_iff_eq,code_deg G inj h s (s hi)]

def testTriangle (g : ℕ → ℕ) (t : ℕ) : Bool :=
  pop t == 3 && each t (fun i => deg g t i == 2)

def testLow (g : ℕ → ℕ) (m t : ℕ) : Bool :=
  Included t m && testTriangle g t && each t (fun i => deg g m i == 5)

lemma test_low {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} {g : ℕ → ℕ} {dom m t : ℕ}
    (inj : Set.InjOn e ↑(range 12)) (h : GraphCode G e g dom)
    (s : indices m ⊆ indices dom) (z : testLow g m t = true) :
    LowTriple G (pick e m) (pick e t) := by
  simp only [testLow,testTriangle,Bool.and_eq_true,beq_iff_eq,each_true,pop_count] at z
  obtain ⟨⟨a,b,c⟩,d⟩ := z
  have w := (sub_idx a).trans s
  refine ⟨sub_pick a,(pick_card inj _).trans b,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [← code_deg G inj h s (w hi)]
    exact d i hi
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rw [← code_deg G inj h w (w hi)]
  exact c i hi

lemma idx_subset {V : Type} [DecidableEq V] {e : ℕ → V} {m n : ℕ} (inj : Set.InjOn e ↑(range 12))
    (h : pick e m ⊆ pick e n) : indices m ⊆ indices n := by
  intro i hi
  have le := ((idx m i).mp hi).1
  exact (pick_inj inj le).mp (h ((pick_inj inj le).mpr hi))

lemma subset_mask {V : Type} [DecidableEq V] {e : ℕ → V} {m : ℕ} {S : Finset V} (h : S ⊆ pick e m) :
    ∃ t : ℕ, pick e t = S ∧ indices t ⊆ indices m ∧ t < 4096 := by
  let F := fun i => decide (e i ∈ S)
  have a : pick e (Gather m F) = S := by
    rw [gather_pick (P:=fun i => i ∈ S) (by intro i _;simp [F])]
    ext x
    exact mem_filter.trans (and_iff_right_of_imp fun hi => h hi)
  refine ⟨_,a,by rw [gather_idx];exact filter_subset _ _,?_⟩
  rw [gather_eq]
  apply Nat.lt_pow_two_of_testBit (n:=12)
  intro i hi
  exact Bool.eq_false_iff.mpr fun z =>
    hi.not_gt (((idx _ _).mp (mem_filter.mp ((bit_pack _ i).mp z)).1).1)

lemma included_of_small {m n : ℕ} (l : m < 4096) (s : indices m ⊆ indices n) :
    Included m n = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases q : m.testBit i = true
  · have hi : i<12 := by
      by_contra! bad
      have t := Nat.pow_le_pow_right (by decide : 0<2) bad
      have w := Nat.ge_two_pow_of_testBit q
      omega
    rw [q,((idx n i).mp (s ((idx m i).mpr ⟨hi,q⟩))).2]
    rfl
  simp [q]

def okSig (r p q : ℕ) : Bool :=
  let z := 262144*p + q
  z == 268436480 || z == 402654720 || z == 1207964160 || z == 1342178304 || z == 2415920640 ||
    (r == 0 && (z == 268440576 || z == 268455936 || z == 268451840 || z == 34628178944 || z == 402670080 || z == 402662400 || z == 34762393088 || z == 1207960320 || z == 1207971840 || z == 2281702656 || z == 1342185984 || z == 2147484160 || z == 2147488000 || z == 3221226240))

def side (T P Q : Finset V) : ℕ :=
  (∑ i ∈ P, 2^(4 * inside G T i + inside G Q i)) +
  (if T.filter (fun i => inside G P i = 0) = ∅ then 0 else 131072)

def calcSide (g : ℕ → ℕ) (t p q : ℕ) : ℕ :=
  tally (fun i => 2^(4*deg g t i + deg g q i)) 12 p +
  (if each t (fun i => deg g p i != 0) then 0 else 131072)

lemma calc_side {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} {g : ℕ → ℕ} (inj : Set.InjOn e ↑(range 12))
    (h : GraphCode G e g 4095) (t p q : ℕ) :
    calcSide g t p q = side G (pick e t) (pick e p) (pick e q) := by
  have u : ∀ m i, i ∈ indices m → i ∈ indices 4095 := fun _ _ hi => graph_dom rfl hi
  have a : each t (fun i => deg g p i != 0) = true ↔
      (pick e t).filter (fun i => inside G (pick e p) i = 0) = ∅ := by
    rw [each_true,filter_eq_empty_iff]
    constructor
    · intro x y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      rw [← code_deg G inj h (graph_dom rfl) (u _ _ hi)]
      exact bne_iff_ne.mp (x i hi)
    · intro x i hi
      rw [code_deg G inj h (graph_dom rfl) (u _ _ hi)]
      exact bne_iff_ne.mpr (x (mem_image_of_mem e hi))
  unfold side calcSide
  rw [if_congr a rfl rfl,tally_sum]
  apply congrArg (fun z : ℕ => z + _)
  conv => rhs; arg 1; rw [pick]
  rw [sum_image]
  · refine sum_congr rfl fun i hi => ?_
    rw [code_deg G inj h (graph_dom rfl) (u _ _ hi),
      code_deg G inj h (graph_dom rfl) (u _ _ hi)]
  exact fun i hi j hj eq => inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 eq

def Two (E Q : Finset V) : Prop := Q ⊆ terminals G E ∧ Q.card = 2

def Compatible (U Q : Finset V) (r : ℕ) : Prop :=
  ∀ T, LowTriple G U T → ∀ P, Two G (U \ T) P →
    okSig r (side G T P Q) (side G T Q P) = true

def Protected (U Q : Finset V) : Prop :=
  (roots G U).card = 6 ∧ ∀ T, LowTriple G U T →
    ∀ y ∈ terminals G (U \ T), inside G Q y = 2 → 2 ≤ (terminals G (U \ T)).card

def Opposite (U Q : Finset V) (r : ℕ) : Prop :=
  ∃ T, LowTriple G U T ∧ ∃ P, Two G (U \ T) P ∧
    okSig r (side G T Q P) (side G T P Q) = false

def Jump (U Q : Finset V) : Prop :=
  ∃ x ∈ Q, ∃ r ∈ roots G U, ¬ G.Adj x r ∧
  let W := (insert x U).erase r
  (roots G W).card ≠ 6 ∧ ∃ T, LowTriple G W T ∧
    ∃ P, Two G (W \ T) P ∧ inside G P r = 2

def Result (U Q : Finset V) : Prop :=
  Compatible G U Q 0 ∧
  (Opposite G U Q 0 ∨ (Compatible G U Q 1 ∧
    (Opposite G U Q 1 ∨ (Protected G U Q ∧ Jump G U Q))))

def Anchor (U : Finset V) : Prop :=
  ∃ T, LowTriple G U T ∧ ∃ P, Two G (U \ T) P

lemma exchange (p : Bad G) {U T : Finset V} (u : MaxTen G U) (t : LowTriple G U T)
    (P : Finset V) (a : Two G (U \ T) P) :
    ∃ W, MaxTen G W ∧ Two G Wᶜ P ∧ LowTriple G W T ∧ W \ T = Uᶜ := by
  obtain ⟨v,b,c⟩ := reverse G p u t
  exact ⟨_,v,by rwa [compl_compl],b,c⟩

lemma no_opposite (p : Bad G) {r : ℕ}
    (all : ∀ U Q, MaxTen G U → Two G Uᶜ Q → Compatible G U Q r)
    (U Q : Finset V) (u : MaxTen G U) (q : Two G Uᶜ Q) :
    ¬ Opposite G U Q r := by
  rintro ⟨T,t,P,a,w⟩
  obtain ⟨W,v,b,c,d⟩ := exchange G p u t P a
  exact Bool.false_ne_true (w.symm.trans (all W P v b T c Q (by rwa [d])))

lemma no_jump (p : Bad G)
    (all : ∀ U Q, MaxTen G U → Two G Uᶜ Q → Protected G U Q)
    (U Q : Finset V) (u : MaxTen G U) (q : Two G Uᶜ Q) :
    ¬ Jump G U Q := by
  rintro ⟨x,hx,r,hr,miss,bad,T,t,P,w,d⟩
  obtain ⟨v,a⟩ := opp_swap G p u (q.1 hx) hr miss
  obtain ⟨W,z,b,c,e⟩ := exchange G p v t P w
  have f := (all W P z b).2 T c
  rw [e] at f
  obtain ⟨S,s,k⟩ := exists_subset_card_eq (f r a d)
  exact bad (all _ S v ⟨s,k⟩).1

lemma result_false (p : Bad G)
    (init : ∀ U, MaxTen G U → Anchor G U)
    (sol : ∀ U Q, MaxTen G U → Two G Uᶜ Q → Result G U Q) : False := by
  have n := p.order
  obtain ⟨A,U,J,l⟩ := layers_of_no_internal G p.regular p.none (by omega)
  have a := l.order
  have b := l.first
  have u : MaxTen G U := ⟨by omega,(seventeen_counts G p.regular p.none n l).2.1⟩
  obtain ⟨T,t,P,w⟩ := init U u
  obtain ⟨W,v,h,_⟩ := exchange G p u t P w
  have first := no_opposite G p (r:=0) (fun X Q m z => (sol X Q m z).1)
  have second := fun X Q m z => (sol X Q m z).2.resolve_left (first X Q m z)
  have last := no_opposite G p (r:=1) (fun X Q m z => (second X Q m z).1)
  have done := fun X Q m z => (second X Q m z).2.resolve_left (last X Q m z)
  exact no_jump G p (fun X Q m z => (done X Q m z).1) W P v h (done W P v h).2

def samples (n : ℕ) := (List.range 1024).filter (fun i => pop i == n)

lemma sample_mem {V : Type} [DecidableEq V] {e : ℕ → V} {S : Finset V} {n : ℕ}
    (inj : Set.InjOn e ↑(range 12)) (h : S ⊆ pick e 1023)
    (c : S.card = n) : ∃ t ∈ samples n, pick e t = S := by
  obtain ⟨t,ht,s,b⟩ := subset_mask h
  have l : t < 1024 := by
    apply Nat.lt_pow_two_of_testBit (n:=10)
    intro i hi
    apply Bool.eq_false_iff.mpr
    intro q
    have m : i<12 := by
      by_contra! bad
      have := Nat.ge_two_pow_of_testBit q
      have := Nat.pow_le_pow_right (by decide : 0<2) bad
      omega
    have w := s ((idx _ _).mpr ⟨m,q⟩)
    rw [irange,mem_range] at w
    omega
  refine ⟨t,List.mem_filter.mpr ⟨List.mem_range.mpr l,?_⟩,ht⟩
  rw [beq_iff_eq,pop_count,← pick_card inj,ht,c]

lemma sample_inc {V : Type} [DecidableEq V] {e : ℕ → V} {m t n : ℕ} (inj : Set.InjOn e ↑(range 12))
    (ht : t ∈ samples n) (sub : pick e t ⊆ pick e m) : Included t m = true :=
  included_of_small (lt_trans (List.mem_range.mp (List.mem_filter.mp ht).1)
    (by decide : 1024<4096)) (idx_subset inj sub)

lemma low_sample {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} {e : ℕ → V} {k : ℕ} {g : ℕ → ℕ}
    (c : Placed G U e k) (h : GraphCode G e g 4095)
    {T : Finset V} (t : LowTriple G U T) :
    ∃ s ∈ samples 3, Included s (lm k) = true ∧ testTriangle g s = true ∧ pick e s = T := by
  obtain ⟨s,w,eq⟩ := sample_mem c.inj (show T ⊆ pick e 1023 by rw [c.main];exact t.sub) t.card
  have L : pick e s ⊆ pick e (lm k) := by
    rw [eq,(placed_split G c).1]
    exact fun i hi => mem_filter.mpr ⟨t.sub hi,t.low i hi⟩
  refine ⟨s,w,sample_inc c.inj w L,?_,eq⟩
  unfold testTriangle
  rw [Bool.and_eq_true,each_true,beq_iff_eq,pop_count,← pick_card c.inj,eq]
  refine ⟨t.card,?_⟩
  intro i hi
  have q := graph_dom (m:=s) rfl
  rw [beq_iff_eq,code_deg G c.inj h q (q hi)]
  exact eq.symm ▸ t.deg (e i) (eq ▸ mem_image_of_mem e hi)

lemma two_check {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} {g : ℕ → ℕ} {dom p m : ℕ}
    (inj : Set.InjOn e ↑(range 12)) (h : GraphCode G e g dom)
    (sub : indices m ⊆ indices dom) (w : Included p (Dset g m 3) = true)
    (b : pop p = 2) : Two G (pick e m) (pick e p) := by
  have s := sub_pick (e:=e) w
  rw [dset_eq G inj h sub] at s
  exact ⟨s,by rw [pick_card inj,← pop_count,b]⟩

def okAt (g : ℕ → ℕ) (t p r : ℕ) : Bool :=
  okSig r (calcSide g t p 3072) (calcSide g t 3072 p)

def checks (g : ℕ → ℕ) (k r : ℕ) : Bool :=
  (samples 3).all fun t =>
    !(Included t (lm k) && testTriangle g t) ||
    let p := Dset g (strip 1023 t) 3
    let c := pop p
    ((r < 2 || c != 1) || each p (fun i => deg g 3072 i != 2)) &&
    (if c=2 then okAt g t p r else if c<2 then true else
      (samples 2).all (fun v => !Included v p || okAt g t v r))

lemma checks_compatible {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} {e : ℕ → V} {k : ℕ} {g : ℕ → ℕ}
    (c : Placed G U e k) (h : GraphCode G e g 4095)
    {r : ℕ} (z : checks g k r = true) :
    Compatible G U (pick e 3072) r := by
  intro T t P a
  obtain ⟨u,hu,l,d,eq⟩ := low_sample G c h t
  have w := List.all_eq_true.mp z u hu
  simp only [l,d,Bool.true_and,Bool.not_true,Bool.false_or] at w
  have q := (Bool.and_eq_true_iff.mp w).2
  let v := Dset g (strip 1023 u) 3
  have B : pick e v = terminals G (U \ T) := by
    unfold v
    rw [dset_eq G c.inj h (graph_dom rfl),pick_subtract e c.inj,c.main,eq]
    rfl
  have s : P ⊆ pick e v := by rw [B]; exact a.1
  have b := card_le_card s
  rw [a.2,pick_card c.inj,← pop_count] at b
  have ok : ∃ m, pick e m = P ∧ okAt g u m r = true := by
    by_cases size : pop v = 2
    · have perm : pick e v = P := by
        symm
        exact eq_of_subset_of_card_le s (by rw [a.2,pick_card c.inj,← pop_count,size])
      exact ⟨v,perm,by simpa only [show pop (Dset g (strip 1023 u) 3) = 2 from size,if_true] using q⟩
    obtain ⟨y,hy,perm⟩ := sample_mem c.inj
      (show P ⊆ pick e 1023 by rw [c.main];exact fun _ hw => (mem_sdiff.mp (mem_filter.mp (a.1 hw)).1).1) a.2
    have good := sample_inc c.inj hy (show pick e y ⊆ pick e v by rw [perm]; exact s)
    rw [if_neg size,if_neg b.not_gt] at q
    have test := List.all_eq_true.mp q y hy
    unfold v at good
    exact ⟨y,perm,by simpa only [good,Bool.not_true,Bool.false_or] using test⟩
  obtain ⟨m,em,hm⟩ := ok
  unfold okAt at hm
  rw [calc_side G c.inj h,calc_side G c.inj h,eq,em] at hm
  exact hm

lemma checks_protected {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} {e : ℕ → V} {k : ℕ} {g : ℕ → ℕ}
    (c : Placed G U e k) (h : GraphCode G e g 4095)
    (four : k=4) (z : checks g k 2 = true) :
    Protected G U (pick e 3072) := by
  refine ⟨by rw [placed_low_size G c,four],?_⟩
  intro T t y hy dy
  obtain ⟨u,hu,l,d,eq⟩ := low_sample G c h t
  have w := List.all_eq_true.mp z u hu
  simp only [l,d,Bool.true_and,Bool.not_true,Bool.false_or] at w
  have q := (Bool.and_eq_true_iff.mp w).1
  let v := Dset g (strip 1023 u) 3
  have B : pick e v = terminals G (U \ T) := by
    unfold v
    rw [dset_eq G c.inj h (graph_dom rfl),pick_subtract e c.inj,c.main,eq]
    rfl
  rw [← B] at hy ⊢
  have pos := card_pos.mpr (show (pick e v).Nonempty from ⟨y,hy⟩)
  by_contra! bad
  have one : pop v = 1 := by rw [pop_count,← pick_card c.inj];omega
  unfold v at one
  simp [one] at q
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have f := each_true.mp q i hi
  rw [code_deg G c.inj h (graph_dom rfl) (graph_dom rfl hi),dy] at f
  exact Bool.false_ne_true f

lemma ok_mono (p q : ℕ) (r : ℕ) : okSig (r+1) p q = true → okSig 0 p q = true := by
  simp only [okSig,beq_iff_eq,Bool.and_eq_true,Bool.or_eq_true]
  omega

lemma compatible_mono {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {U Q : Finset V} {r : ℕ} (h : Compatible G U Q (r+1)) :
    Compatible G U Q 0 :=
  fun _ t _ p => ok_mono _ _ _ (h _ t _ p)

lemma compatible_two {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {U Q : Finset V} (h : Compatible G U Q 2) :
    Compatible G U Q 1 := by
  intro T t P p
  have w := h _ t _ p
  exact w

def moveTest (g : ℕ → ℕ) (m t p : ℕ) : Bool :=
  testLow g m t && Included p (Dset g (strip m t) 3) && (pop p == 2)

lemma move_ok {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} {g : ℕ → ℕ} {dom m t p : ℕ}
    (inj : Set.InjOn e ↑(range 12)) (h : GraphCode G e g dom) (s : indices m ⊆ indices dom)
    (w : moveTest g m t p = true) :
    LowTriple G (pick e m) (pick e t) ∧ Two G (pick e m \ pick e t) (pick e p) := by
  obtain ⟨d,b⟩ := Bool.and_eq_true_iff.mp w
  obtain ⟨a,l⟩ := Bool.and_eq_true_iff.mp d
  have y : indices (strip m t) ⊆ indices dom := by
    intro i hi
    rw [idx,strip_bit] at hi
    exact s ((idx _ _).mpr ⟨hi.1,hi.2.1⟩)
  rw [← pick_subtract e inj]
  exact ⟨test_low G inj h s a,two_check G inj h y l (eq_of_beq b)⟩

def jumpTest (g : ℕ → ℕ) (k t p r i : ℕ) : Bool :=
  let m := strip (1023 ||| 2^i) (2^r)
  decide (10 ≤ i ∧ i<12 ∧ k ≤ r ∧ r<10) && !(g i).testBit r &&
    (pop (Dset g m 5) != 6) && moveTest g m t p && (deg g p r == 2)

lemma jump_ok (_p : Bad G) {U : Finset V} {e : ℕ → V} {k : ℕ} {g : ℕ → ℕ}
    (c : Placed G U e k) (h : GraphCode G e g 4095)
    {t v r i : ℕ} (z : jumpTest g k t v r i = true) :
    Jump G U (pick e 3072) := by
  unfold jumpTest at z
  dsimp only at z
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',bne_iff_ne,beq_iff_eq] at z
  obtain ⟨⟨⟨⟨⟨il,ih,rl,rh⟩,miss⟩,nr⟩,mt⟩,d⟩ := z
  have a : e i ∈ pick e 3072 := by
    rw [pick_inj c.inj ih]
    rcases (show i=10 ∨ i=11 by omega) with rfl|rfl <;> decide
  have b : e r ∈ roots G U := mem_filter.mpr ⟨placed_large G c rh,(c.low r rh).mpr rl⟩
  have ir : indices 4095 = range 12 := idx_range (by decide : 12 ≤ 12)
  have ri : r ∈ indices 4095 := by rw [ir,mem_range];omega
  have ii : i ∈ indices 4095 := by rw [ir,mem_range];omega
  have ij : ¬ G.Adj (e i) (e r) := fun f => Bool.false_ne_true (miss.symm.trans ((h i ii r ri).mpr f))
  refine ⟨e i,a,e r,b,ij,?_⟩
  let m := strip (1023 ||| 2^i) (2^r)
  have em : pick e m = (insert (e i) U).erase (e r) := by
    unfold m
    rw [pick_subtract e c.inj,pick_or,c.main,pick_single e ih,pick_single e (show r<12 by omega),
      union_comm,singleton_union,sdiff_singleton_eq_erase]
  have eq : pop (Dset g m 5) = (roots G ((insert (e i) U).erase (e r))).card := by
    rw [pop_count,← pick_card c.inj,dset_eq G c.inj h (graph_dom rfl),em]
    rfl
  obtain ⟨lo,T⟩ := move_ok G c.inj h (graph_dom rfl) mt
  rw [em] at lo T
  rw [code_deg G c.inj h (graph_dom rfl) ri] at d
  exact ⟨fun w => nr (eq.trans w),pick e t,lo,pick e v,T,d⟩

def pairTest (g : ℕ → ℕ) (k z : ℕ) : Bool :=
  if z < 4096 then crowded g 4095 z else
    let r := z / 1073741824
    let t := z % 4096
    let p := (z / 4096) % 4096
    checks g k r &&
      if r<2 then moveTest g 1023 t p &&
        !okSig r (calcSide g t 3072 p) (calcSide g t p 3072)
      else decide (r = 2 ∧ k = 4) &&
        jumpTest g k t p ((z / 16777216) % 16) (10 + ((z / 268435456) % 2))

lemma pair_ok (p : Bad G) {U : Finset V} {e : ℕ → V} {k : ℕ} {g : ℕ → ℕ}
    (c : Placed G U e k) (h : GraphCode G e g 4095)
    {z : ℕ} (w : pairTest g k z = true) :
    Result G U (pick e 3072) := by
  unfold pairTest at w
  split at w
  · exact (crowded_false G p c.inj h w).elim
  dsimp only at w
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp w
  have good := checks_compatible G c h a
  split at b
  · rename_i lt
    obtain ⟨test,q⟩ := Bool.and_eq_true_iff.mp b
    obtain ⟨t,l⟩ := move_ok G c.inj h (graph_dom rfl) test
    rw [c.main] at t l
    rw [Bool.not_eq_true',calc_side G c.inj h,calc_side G c.inj h] at q
    have opp : Opposite G U (pick e 3072) (z / 1073741824) := ⟨_,t,_,l,q⟩
    rcases (show z / 1073741824 = 0 ∨ z / 1073741824 = 1 by omega) with eq|eq
    · rw [eq] at good opp
      exact ⟨good,Or.inl opp⟩
    rw [eq] at good opp
    exact ⟨compatible_mono G (r:=0) good,Or.inr ⟨good,Or.inl opp⟩⟩
  obtain ⟨hi,j⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨eq,eq'⟩ := of_decide_eq_true hi
  rw [eq] at a good
  exact ⟨compatible_mono G (r:=1) good,Or.inr ⟨compatible_two G good,Or.inr
    ⟨checks_protected G c h eq' a,jump_ok G p c h j⟩⟩⟩

def checkRows (p : ℕ → ℕ → Bool) (step : ℕ) : List ℕ → ℕ → Bool
  | [],_ => true
  | x::xs,w => p x w && checkRows p step xs (w >>> step)

lemma checked_mem {p : ℕ → ℕ → Bool} {step w x : ℕ} {ts : List ℕ}
    (h : checkRows p step ts w = true) (hx : x ∈ ts) :
    ∃ n, p x n = true := by
  induction ts generalizing w with
  | nil => simp at hx
  | cons t ts ih =>
    obtain ⟨q,z⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨w,q⟩
    exact ih z hx

def verdict (k a : ℕ) (ts : List ℕ) (w : ℕ) : Bool :=
  if ts.isEmpty then true else
    moveTest (row a) 1023 (w % 1024) ((w >>> 10) % 1024) &&
    checkRows (fun x => checkRows (fun y z =>
      pairTest (extend a x y) k (z % 4294967296)) 32 ts) (32*ts.length) ts (w >>> 20)

def Objective (U : Finset V) (e : ℕ → V) : Prop :=
  e 10 ∈ terminals G Uᶜ → Anchor G U ∧
  (e 11 ∈ terminals G Uᶜ → Result G U (pick e 3072))

lemma verdict_ok (p : Bad G) {U : Finset V} {e : ℕ → V} {k a b w : ℕ}
    (u : MaxTen G U) (c : Placed G U e k) (h : Fits G e a b)
    (z : leafProc verdict k w a b = true) : Objective G U e := by
  obtain ⟨g,ts,r,v,x,y⟩ := leaf_sound G p u c h z
  intro xt
  have mx := x xt
  unfold verdict at v
  split at v
  · rename_i empty
    cases ts with
    | nil => simp at mx
    | cons _ _ => contradiction
  obtain ⟨first,loop⟩ := Bool.and_eq_true_iff.mp v
  obtain ⟨tr,two⟩ := move_ok G c.inj g Subset.rfl first
  rw [c.main] at tr two
  refine ⟨⟨_,tr,_,two⟩,?_⟩
  intro yt
  have xy : e 10 ≠ e 11 := fun eq =>
    (by decide : (10:ℕ)≠11) (c.inj (mem_range.mpr (by decide)) (mem_range.mpr (by decide)) eq)
  obtain ⟨n,l⟩ := checked_mem loop mx
  obtain ⟨w,hp⟩ := checked_mem l (y yt)
  exact pair_ok G p c (extend_two G g (opp_independent G p u xt yt)) hp

def Completed (k : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {e : ℕ → V}, Bad G → MaxTen G U → Placed G U e k → Objective G U e

lemma all_ten (p : Bad G) (h₂ : Completed 2) (h₃ : Completed 3) (h₄ : Completed 4)
    {U : Finset V} {e : ℕ → V} (u : MaxTen G U) (c : Canon G U e) :
    Objective G U e := by
  obtain ⟨k,w⟩ := placed_exists G p u c
  have a := w.few
  have b := w.many
  rcases (show k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl
  · exact h₂ G p u w
  · exact h₃ G p u w
  exact h₄ G p u w

lemma finish (p : Bad G) (h₂ : Completed 2) (h₃ : Completed 3) (h₄ : Completed 4) : False := by
  apply result_false G p
  · intro U u
    obtain ⟨a,b⟩ := (complement_seven G p).mp u
    obtain ⟨x,hx⟩ := has_terminal G p a b
    have xo := (opp_joins G p hx).1
    have hxc := (mem_filter.mp hx).1
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (Uᶜ.erase x).card by rw [card_erase_of_mem hxc,a];decide)
    obtain ⟨ne,yo⟩ := mem_erase.mp hy
    obtain ⟨e,c,ex,_⟩ := canon_exists G u xo (mem_compl.mp yo) ne.symm
    exact (all_ten G p h₂ h₃ h₄ u c (ex.symm ▸ hx)).1
  intro U Q u q
  obtain ⟨x,hx,y,hy,ne⟩ := two_in q.2.ge
  have ex := q.1 hx
  have ey := q.1 hy
  obtain ⟨e,c,ix,iy⟩ := canon_exists G u (opp_joins G p ex).1 (opp_joins G p ey).1 ne.symm
  have eq : pick e 3072 = Q := by
    apply eq_of_subset_of_card_le
    · have w := pick_or e (2^10) (2^11)
      rw [pick_single e (by decide : 10<12),pick_single e (by decide : 11<12),ix,iy] at w
      rw [show (3072:ℕ) = 2^10 ||| 2^11 by decide]
      rw [w]
      exact union_subset (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
    rw [pick_card c.inj,q.2,← pop_count]
    decide
  rw [← eq]
  exact (all_ten G p h₂ h₃ h₄ u c (ix.symm ▸ ex)).2 (iy.symm ▸ ey)

def Branch (k a b : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {e : ℕ → V}, Bad G → MaxTen G U → Placed G U e k →
       Fits G e a b → Objective G U e

lemma joinBranch (k a b i j : ℕ) (hi : i<12) (hj : j<12)
    (l : Branch k (a ||| edgeMask i j) b) (r : Branch k a (strip b (edgeMask i j))) :
    Branch k a b := by
  intro V _ _ G _ U e p u c f
  rcases fits_branch G f hi hj with q|q
  · exact l G p u c q
  exact r G p u c q

lemma checkedBranch (k a b : ℕ) (tape records : ℕ → ℕ)
    (q : scan (readCode tape) (fun a b z => leafProc verdict k (records z) a b)
      k 46 0 a b = true) : Branch k a b := by
  intro V _ _ G _ U e p u c f
  exact scan_sound G p u c (fun _ _ _ t h => verdict_ok G p u c t h) f q

lemma startBranch {k : ℕ} (w : Branch k 0 fullBoard) : Completed k := by
  intro V _ _ G _ U e p u c
  exact w G p u c (fits_start G e)

def t2_5 (j : ℕ) : ℕ :=
(if j < 6 then
(if j < 3 then
(if j < 1 then
0x600701781c0360c80701807811c2083106207023045062070180440860701801c05e0e8210410320b02004106a0701801c05e0700d832082064160400780501f83e02804c1e82206a084188330360c40701b0340380c01f06606c1881c0600701781c0360c8070180780ec188330360c41881c0600701783a0640c40701b01c0b01c01f06606c1881c0600701781c0360c81881c0600701781c0360381602e0720c41981b0620700d81a0620700d81c0580e00a02106e0d80a0130440d41081f06606c1881c0600701780e0360c80701803e0700d81c0580380c02d06807c1981b0620701801c05e0700d8320620701801c05e0380d80e0580b80f81c0360701601c0300b40f81c0360701601c0300701082b0540500982905009c0700d01802c0480a04c0940f0240460880f02104007c0f01b03a0700d81a0320600b8160280540a0130240440800f01c0340600b0120280480800e0180280400400c01001 else
(if j < 2 then
0x5e17c3000e0301883083106606c18823062070180440740c81880e0360381603803e0cc0d81d0460701785f0c01742e02f0ba1701785f01c0b01704f0620cc0d8310400701785f0c00c41005c05e17c18819036068170140420d02f0140260880f02104007c0f01b03a0700d81a01c0600b81603e0780d81d0620702301e0600701784c0961742e02f01c06c0702c0b60781081f06606c0e81c0360681005c05e0700d81c05816c0f81e0360701601c0300b41d85a02804c2c8580ae0380680c01607805025086090110350421540c8180280842b01402a0500982206a0842a8190301540c8180a814c0a01502804c290510440d41083106606c1880e0360680701803e0cc0d83109a0c01881c0601102401c0600701783a0a00380c04f09c1041883109a0c01881c0601102604b082064160400280840a03f0940500982206a0840f8330360c41881c08c1141881c0601100701b0920380c01f06606c2401c else
0x62070230450c60780d81d0900781801c05e0e8190720300781083109a0c01881c0601101981b0620701801c05e0700d8320e40602401e0600701781e036070160720301882385d0d40bc0f01b03a0700d81a0e40600a0210280fc3887403c0901101f06606c2401c0600701781c0360c83981807807c1981b0620701801c05e0700d8320e60600f81c0360701601c0300b41a06a02a0c4268300620701804406606c1881c0600701781c0360c8390180900701801c05e0700d81c0581c80c0620620701801c05e0700d81c0581c80c01c0421841886a0601a81781c036070160720300701081c07e1c4380250481bc3706d01802c3606b0d41a41281e04808c1101e0420802a8190301502b01402a050098680ce0880f02104007c0f01b03a1200f0300cc0701804409812c070180ca1902e8310ba0c41881c08c1143184c0961740c82c0800501081407e1280a01303c090110350420800f8330360741181c)) else
(if j < 4 then
0x600701781c0360c83e87c0aa0c426830062070180440900701801c05e0e81881c0600701781c0360c83e8550900701801c05e0700d81c0580b83107e03e0cc0d83109a0c01881c0601102401c0600701783a0a00c426830062070180440660701801c05e0e81881c0600701781c0360c83e81f06606c2401c0600701781c0360c81881c08c0701801c05e0700d81c0581e43e01f06606c1881c0600701781c0360c81881c0600701781c0360701602e03e0700d81c0580700c02d09c1ec2a872030154390180a8154390180280842b01402a1e81101e0421542401c0600701781c0360701602e0aa0700c05406e07c0f01b0900701801c05e0700d8320620702301e0600701781e0360701607903c0840f81c0360701601c0300701082b0f01543901803c0842a872030070108560280543b8760ea0880f02103e0cc0d81d0900701801c05e0e81907303007c0f01b03a0700d81a0e60600b83b0d40542e831 else
(if j < 5 then
0x620702306a06018c2401c0600701783a0a020c4685503e1204601c08c1143502f0980741886a0601102401c0600701783a0921f40a0211160500a8140260880f0210aa07c2401c0601a81783a03a0701781c0361804505503e0780d81c0580e01683b0280540a0131122203500f0440781085506213418031062070230450c61202e81c08c1143301c0601104381d062070180440900701801c05e0e8248860aa1200f0300cc0701804403c06c0e81c05e0700d86010a2104081f03c06c0e84803c0c03301c0601102604b0ba0c41881c08c1143181e0360741881c0601101881c08c0781801c05e1302808303c0840f8330360742401c0600701783a0640c426830062070180440660701801c05e0e80e81c05e0700d86010407c0f01b03a0700d81a0620702301e0600701781e0360701607909e204400550e40600a0210280fc0a0150fe078120220aa120268300cc070180440900701801c05e0e82401c else
0x2a104188330360c43901b0341c80c03109a0c01881c0601102401c0600701783a0620701801c05e1c80d8320e40603e0980820501f8961321040f8480ba070230450d40bc2601d0900701801c05e0e81907303007c2401c0601a81783a03a0700d81a0e60601e0980d40542083106207023045062070180440900701801c05e0e81881c060070178720360c8390180900701801c05e0700d81c0581c80c06212e1040a03f12c2544a02206a084188330360c41881c0600701783a0641cc0c01f06606c1881c0600701781c0360c83981807824c350150620cc0d8310e406c0d0720300d42401c0600701783a06a1c80d81a0e40601e03106606c18872036068390180620701801c05e0700d81c0581c80c0620680c41981b0621c80d81a0e40601886a0601a81781c036070160720301881881c036070160720300881082b1242441282412023c4700c0160940f0240441540f8480ba070230450d40bc2601d))) else
(if j < 9 then
(if j < 7 then
0x600701783a0640c41881c0600701783a0620700d81a0f207c1981b0620701801c05e0700d8320620701801c05e0700d81c0580b81c89f13c154390180aa1c80c0540aa1c80c0140421580a0150f40881a8210aa0c426830062070180440900701801c05e0e81881c0600701781c0360c83e8550900701801c05e0700d81c0580b83107e03e120268300cc070180440980c426830062070180440900701801c05e0e82803109a0c01881c0601101881c08c0701801c05e1301881c0600701781c0360c84181f0900701801c05e0e82401c0600701781c0360c81a81c0600701781c0360701602e11a07c2401c0600701783a0620701801c05e0700d8320620701801c05e0700d81c0580b80f81c0360701601c0300b44c09d0aa1c80c0550e40602a0550e40602a8720301502981402a2704d89a0820c41981b0620c4268300620701804409812c3981803e0cc0d81d0900701801c05e0e8190730300f02706a else
(if j < 8 then
0x62070180440660701801c05e0e80e81c05e0700d8600fa298528a40820501f81402a288208550861202e81c08c1143301c060110438430900701801c05e0e8190820aa10c2401c0600701783a0860700d81a0f20f03f04103e120268300620702301c06018c4381d0900701801c05e0e8190430620702301c0600701784c0860700d81a11407c2401c0600701783a03a0700d81a0860700d81c0580e0420811461040a03f028054510a10440d4108550620c41881c08c1141881c060110438310620701801c05e0e8190820aa0c426830062070180440900701801c05e0e81881c0600701781c0360c83e87c13e0c41981b0620c4268300620701804409812c18831062070230450620701804410e0c41881c0600701783a0642080f8330360c41881c08c1141881c0601102401c0600701783a0840c41881c08c1141881c0601101981c0600701783a0620701801c05e0700d832106280188330360c41881c else
0x401c81607203008c1881c0601103901b0e40b0390180c4190188720361c8160720301742e02f0e406c3902c0e40600b8310e406c3902c0e4060110210562c4380250482c0578ae01802c0f00a04a10c1202206a0842a8310620c45504608a1a81784c0620c41881c08c1141881c060110438490fa0501088b0280540a0130440d41085503e1202181c08c1143502f0980741886a0601102401c0600701783a0921f42a81f0900701806a05e0e80e81c05e0700d8601141945681402a050098ac1561a8078410aa0c41883115411822831062070230450c62a418831062070230450620701804410e1245405506213418031062070230450c61202e81c08c1143301c0601104381d062070180440900701801c05e0e82488614c29c2083106606c1883109a0c01881c0601102604b0620c41881c08c1141881c060110438310620701801c05e0e81908203e0cc0d81d0900701801c05e0e81903106207023045)) else
(if j < 11 then
(if j < 10 then
0x420802a84803c0c03301c0601100f01b0900701801c05e0700d83217413c1a01f03c06c1884d0600c41881c08c1143184803c0c03301c060110260b90ba0c41881c08c1143181e0360c426830062070180440620702301e0600701784c0842a00f02103e0801881c08c070180630980801881c0601101001c05e17c25820062070180440400701785f0400701781c0361804281f03c06c2401c0600701781c0360c81881c08c0781801c05e0780d81c0581e43e0b816e1543901803c0842a872030154390180a814c0a0150f42d85a82203c0841001f03c06c0e84803c0c03301c0601102604b0e6060328640d40542e8720581c80c01e0420803902c0e40602e831062070230450c61c80d8720581c80c03c1681743902c0e40600a0210280fc598b203c090110350420800f8330360c4268300621a8180440900701801c05e0e82807303013c1a06a02a0c43901b0e40b03901806a1c80d8720581c80c02d else
0xba0c42e831062070230450c61302587903c084188330360c410031062070230450c6130258310ba0c41881c08c1143184c0620801881c0601101d03217407c0f01b03a1200f0300620702301c06018c438490ba0c41881c08c1143181e0360741881c0601101881c08c0781801c05e130280831823005f8550e40600a0210280fc0a0150fe0781202206a084100550460c426830062070180440900701801c05e0e8280851082d01183106213418031062070230450c621c248230620c41881c08c1141881c0601104384911408c1883115411822831062070230450c61202e81c08c1143301c060110438be0460c41881c08c1141881c0601101a81c0600701783a0842e85e8230620801881c0601101d0320460c41001c05e17c3005b0460c41881c08c1141881c0601102401c0600701783a08408c1881c0600701781c0360c8170bc13e2ec2a872030154390180a8154390180280842b01402a1e81101e) else
(if j < 12 then
0x900701801c05e0700d8321d8060420971de3b87686a02a0880f0210aa0380c05501c0602a05303e0780d81d0900781801c05e0e8190ec0300781081f06606c2401c0600701781c0360c87601803e0780d81c0580700c02d0680f8758ea0b03a4078e901a3a4058e81ce0403480e1cc0940f0240460880f0210401540f81e0360741881c08c1a8180630900781801c05e0e8280ba09e0d00a01502804c728e40d403c1101e0420802a85d0620c40e009012094128221b63800f81f0901742e83106238c6b8d61aa3506c85d0ba0c4188e21ae3586a8d409034c690e11a0088700df19a330658ca004324010c818e318628c403c06c0e831062070230450c61200f0300620702301c06018c438b91bc3746e05d062174188310380240482504a0881101f1b63442405d0ba0c4188da1ae3586a8d41b21742e8310623606b8d61aa350240d31a407c688d019e338668cc196328010c9004320638c618a310618c2 else
0x3d87a8690323980a0f4012078050411da1a80a8220aa0380c0540aa0380c05501c0602a0530620cc0d83106213418031062070230450c621c248ec03007c2405d1541182286a05e1300e84803a070230450cc0701804410e124760180f80c41981b0620c4268300620701804409812c7601803e1201001c08c1143502f0980c41881c08c1141886a0601102401c0600701783a0843b00c0bc1e63c8788e90483c07480f1d20347480b04a078120ed0d40541105501c0602a05501c0602a80e0301502981f06606c0e84809a0c03301c0601102604b1d80600f8480ba070230450d40bc2601d0900701801c05e0e8190ec03013c0f8330360c4268300621a8180440900701801c05e0e8280ec03007c2401c0601a81783a))))

def r2_5 (j : ℕ) : ℕ :=
(if j < 2 then
(if j < 1 then
0x3003ce1000b345045b3000007400001cc00007200001c4000070000019c000066000016400004c00000fc00003e00000cc00003200000991000 else
0x3036ce100db345045b3000007400001cc00007200001c4000070000019c000066000016400004c00000fc00003e00000cc00003200000991000) else
(if j < 3 then
0x5051cb0c00ed84002b5000007400001cc00007200001c4000070000019c000066000016400004b000012800004000000cc00003200000991000 else
0x5051cb0c0d6d84035b5000007400001cc00007200001c4000070000019c000066000016400004b000012800004000000cc00003200000991000))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block2_5 : Branch 2 0x1f0200200200200200000000000000 0x7ffbffdffefff7ffbffdffefff7ffbffdffe :=
  checkedBranch _ _ _ t2_5 r2_5 (by decide +kernel)

def t2_3281 (_j : ℕ) : ℕ :=
0xf7

def r2_3281 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block2_3281 : Branch 2 0x1e8200200200200000200000000000 0x7ffbffdefefff7ffbffdfdefff7ffbffdffe :=
  checkedBranch _ _ _ t2_3281 r2_3281 (by decide +kernel)

def t2_3283 (_j : ℕ) : ℕ :=
0xf8

def r2_3283 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block2_3283 : Branch 2 0x1e4200200200200000000200000000 0x7ffbffde7efff7ffbffdfdefdf7ffbffdffe :=
  checkedBranch _ _ _ t2_3283 r2_3283 (by decide +kernel)

def t2_3286 (j : ℕ) : ℕ :=
(if j < 5 then
(if j < 2 then
(if j < 1 then
0x380bc1d0320620c4850302140bc1d03103806c0d07903e0cc0d8310380c00e02f03806c190312140c08502f03806c0e02c05c0e4188330363dc1603103806c0e02c07007c0e01b1ee0b00e01805a2d08483106606c7b82c0620c40e0300380bc1d03103e06c0d07906a1200e0300380bc1d0f70580d40e01b0380b01c0651ee0fc188330360c40e01b0340c40e01b0380b01c0310380c00e02f03806c0e02c0380603103103806c7b82c038060110210561e0840250481608390601802c0480a20a410128f80483dc8190203c090110350423dc1f90003e0cc0d81d0460d40e0300880e8190ff0ba0cc0e0300880e80702c05c0e4188330363dc160310400c40e0300880e8188190360683c8140422d0808140260887c0211ee0fc8001e04207c1981b1ee0b07f8200380bc2f81d0380bc0701b0c01e40f8f80363dc160ff03c06c0e02c070188270fe02804c7e8fc1f60380680c0163e8050fa0103e8348f9 else
0x380bc0e01b0c020c0f8480380c00e02f0740740e01b03410c0e0300380bc0e01b0380b01703914a07c2e8310381180e0300c61300e8410380bc2f8600ba4281785d2140bc2f81d2140bc0e01b0c02280f85d0380bc2f81d03806c0d05d2140bc0e01b0380b02d88403e0c40e0460380c00e02f0980740e01b0340c4850302140bc0e01b0380b01701f03806c0e02c0380601684721a17418831038118228630ba0c40e0460380c03184c03a1040e02f0be1802e8310380c02205d0380bc2f81d0380bc0f81b0c02141a85d0380bc2f81d03806c0d03503806c0e02c07019418831038118228310380c0220480380c00e02f0740c40e0300380bc0e01b0640c40e0300380bc0e01b0380b0170480380c00e02f03806c0e02c0380603109f0ba0c40e0300881740e02f0be0740e01b0341748502f03806c0e02c0b61740e02f03806c0e02c0380600b81407e3f88610b0440d4108f707e0c41981b0620c40e030) else
(if j < 3 then
0x380c02203a0640c42e90a05e17c188412140bc2f8600f207c1981b03a1040e02f0be1802e90a05e1748502f0be0748502f03806c3008a0f80c41981b0620c40e0300380bc1d0320620c4850302140bc1d03103806c0d07903e0cc0d81d03806c0d0312140c08502f03806c0e02c05c210899120620cc0d8310820c40e0300880e8190310ba0c40e0300880e81881f0360683c8350ba0c40e0460380c03184c03a1040e02f0be1801a85d0380bc2f83503e06c0d02e11a0c41981b0620c40e0300380bc1d0320620c40e0300380bc1d03103e06c0d079062134180310380c0220480380c00e02f0740c40e0300380bc0e01b0640c40e0300380bc0e01b0380b0171112200c41981b0621040e02f0be1801885d2140bc2f83103e06c0d02e0280840a03f21e4381103504207c2405d038118228310381180e0300c62a40e8480380c00e02f0740c818831038118228310380c0220310381180e0300380bc2601d else
(if j < 4 then
0x2340c41981b1ee0b01885d0620c40e04608a18c2603103e06c0d08a0280840a03f0280548c82206a0847b83f03e174188aa08c1740e04608a4604381d0820c40e0460380c03184c0963fc2e8ff0380c02203a0861040e02f0be1804501f0ba0d40e0300880e80e8410380bc2f8601fe1740e02f0be10c0e01b0340b83e01f0901341811705e0e87b82c1fe3fc0e0300380bc1d04303806c0d07903e1200e0300380bc1d0f70583fc0e01b0380b01c06512e4582185d0901740e04608a18c260f70583fc2e8ff0380c02203a08607c0d81a0f20d42e8480380c02203a1ee0b07f85d0380bc2f83503e06c0d02e09e0501f81402a4545b0f72060881a8210620cc0d831062134180310380c02204c0960c418831038118228310380c0220870620c40e0300380bc1d03210407c1981b03a1200e0300380bc1d032062134180310380c0220330380c00e02f0740740e02f03806c30082222450188330360c420831 else
0x6a1200e0300380bc1d03206a1c80d8720580e03e0200620c40e0300380bc1d0320401c8160400460c40e03008808c0e02f0be0c40e0300380bc0e01b06408c0e02f0e406c3902c0b62345683106606c188310380c00e02f0740c8188720361c8160380ba0c40e0300881740e02f0be0c40e0300380bc0e01b0641748502f0e406c3902c0b6234188330360c40e01b0340c43901b0e40b01c0220420dc2f12304a090911212400300581e014094218241ee40c8f81402647c0a01323c47c0a01323e0500991e23a470110350423dc1f83106606c188410620c40e04608a18c2604b06217418831038118228630980c4208310380c02203a0642e80f833036074208350380c02203a0643fc2e8330380c02203a03a0c40e0300881040e02f0be12c5d11b0620cc0d8f70580c4188310381182291705e130188310380c00e02f0740c85d01f06606c7b82c1fe0cc0e0300380bc1d01d0380bc0e01b0c0228278f3))) else
(if j < 8 then
(if j < 6 then
0x381182286309812c2e8720581000f0210400c41884d0600c40e030088130258200e40b02005d0620c40e04608a18c0f01b062134180310380c02204803c0c00e02f0741402e8310380c0220720361c81602e14c4a02e8310ba0c40e0300880e81905d0e40b0200140420501f92724c0781202206a0841001f06606c1884d0600c40e0300881200e0300380bc1d0500460c40e03008808c0e02f0be0c40e0300380bc0e01b0642e8928970620cc0d831062134180310380c02204c0960c42e90a05e17c188312140c08502f0740c84501f06606c18831038118228310380c0220350380c00e02f0741082e90a05e1748502f0be0c4850302140bc0e01b0642149283106606c188200380bc2f8600620808502f0be0c40e01b0340b80f8330360c40e0300380bc0e01b06408c8502f03806c0e02c0b613c569240620cc0d831062134180310380c02204c0960c43901b0e40b01c0350ba0c40e0460380c03184c else
(if j < 7 then
0x620800e02f0be1802d8230620c40e04608a0c40e0300881200e0300380bc1d0420463fc0e02f03806c3005b11a3cc5b92e0280549692e03e0780d83109a0c01883103811822863090078180660380c02204c1723fc0f01b1fe0c40e0300883fc0f0300380bc1d04910a0781081f0400c40e0460380c03184c0400c40e0300880800e02f0be12c7f8200380bc2f8ff0380bc0e01b0c01e40f81e0361200e0300380bc0e01b0643fc0f01b0380b01c0842504489701402a4b49612b0440781082003e0780d81d090078180660380c02204c096174188310381182286303c06c0e8310380c0220310381180f0300380bc260501064a85685d062174188310381182286309812c2e8310ba4281785f0c016c0f0210620cc0d8310400c40e0300880e8190310ba4281785f0620808502f0be1803c81f03c06c0e8310381180f0300380bc2604b0ba4281781e0360748502f03806c3007911a4a09485d06217418831 else
0x1c21202e85d0620c4a30d71ac3546a0d90ba174188311c635c6b0d51a8120698d203e3446814528850ca114104a0941102203e1202e85d0620c4710d71ac3546a0d90ba174188311b435c6b0d51a8120698d21c21202e85d0620c46c0d71ac3546a0d92801206993f03e3449f13d2784ec9d0092724e0010c926e4d89a9342664c89885d062174188310381182286309812c3c81e0420c41981b062080188310381182286309812c1885d0620c40e04608a18c260310400c40e0300880e8190ba03e0780d81d090078180310381180e0300c621c248ff03c06c0e8310380c0220ff03c0c00e02f074124429112604bc9701402a4b40f02425c08c1883109a0c0188310381182286310e124118310620c40e04608a0c40e03008821c2488a0460c4188aa08c11418831038118228630901740e04608a1980e03008821c5f0231fe0c40e0300883fc0e0300380bc1d0491144a8118310400c40e0300880e819023)) else
(if j < 9 then
0x3a0c40e0300884000f0300380bc1d0490fa1f07985a2041c80c01e042408390182041c80c0540a6400390180280840a03f2a45440f0240440d4108f707e4000f83303640818831038118228632040d40e0300880e82805d0620c40e04608a18c2e8330380c02203a0620c40e04608a540178350380c00e02f074140a794e0620cc0d8f70580c4100310380c02203a0620800e02f0be1804501f06606c7b82c0460c40e03008808c0e02f0be0c40e0300380bc0e01b0642e83e0f31000c43901b0e40b03901806a1c80d8720581c80c02d1ee0fc8007203017418831038118228630e406c3902c0e40601e0310e406c3902c0e4060110210562c4a6825048160a614b01802c7c00a1ee0201281e04808c8f814026478a511f02804c0f02423e0500991f02804c8f11d2924b82e8310ba0c41881c00436c6480904a0941102203e1202e85d0620c4a40d71ac3546a0d90ba1741883128e35c6b0d51a8120698d2 else
(if j < 10 then
0x4324b91712e05bcb716d062080188310381182286309812cb601f1f006c7b82c1fe0780d81d0620c40e04608a18c2401e0600c47b8460380c0318871721f45e16b2d4120390180280840a03f0280543f8f80483dc8182203c084101020ba0c41881c00436c648090120941101f03e1202e85d0620c4b48d71ac3546a0d90ba174188312d035c6b0d51a8120698d21c2340b101f03e1202e85d0620c4b38d71ac3546a0d90ba174188312cc35c6b0d51a8120698d21c2340110e01be5941101f03e1202e85d0620c4b20d71ac3546a0d90ba174188312c635c6b0d51a8120698d21c2340b101f03e1202e85d0620c4b08d71ac3546a0d92801206993f2c04f8110e02be094af15d2b856c010c92b4564ac1572ac0780d81d0620c40e04608a18c2401e0600c40e0460380c031887172554aa1532000781090206217418831038118228630980c4100310380c02203a0642e88105d0620c40e04608a18c0f01b else
0x251f00907b9032040781211f02804c8f8140264788e97e0443e0108f707e4000f0210620cc0d8f70580c42e831062070010db1920240482504a0880f8480ba174188312fa35c6b0d51a83642e85d0620c4be0d71ac3546a0481a6348708480ba174188312f635c6b0d51a83642e85d0620c4bd0d71ac3546a0481a63480f8d11a05140f8480ba174188312f235c6b0d51a83642e85d0620c4bc0d71ac3546a0481a6348708480ba174188312ee35c6b0d51a8364a00481a64fc0f8d127c0887013c2ec5d4ba173))))

def r2_3286 (j : ℕ) : ℕ :=
(if j < 10 then
(if j < 5 then
(if j < 2 then
(if j < 1 then
0xc01f384007cd000007400001cc00007200001c40000670000198000064000016400004c00000fc00003e00000cc00003200000990000 else
0xc01b384006cd000007400001cc00007200001c40000670000198000064000016400004c00000fc00003e00000cc00003200000990000) else
(if j < 3 then
0xc0db384036cd000007400001cc00007200001c40000670000198000064000016400004c00000fc00003e00000cc00003200000990000 else
(if j < 4 then
0x3c3 else
0x3c3))) else
(if j < 7 then
(if j < 6 then
0x3c3 else
0x3c3) else
(if j < 8 then
0xc022d84008b5000007400001cc00007200001c40000670000198000059000016000004b000012800004000000cc00003200000990000 else
(if j < 9 then
0xc016d84005b5000007400001cc00007200001c40000670000198000059000016000004b000012800004000000cc00003200000990000 else
0xc0d6d84035b5000007400001cc00007200001c40000670000198000059000016000004b000012800004000000cc00003200000990000)))) else
(if j < 15 then
(if j < 12 then
(if j < 11 then
0x3a3 else
0x3a3) else
(if j < 13 then
0x3a3 else
(if j < 14 then
0x3a3 else
0xc01f384008b5000007400001cc00007200001c40000670000198000059000013000004b000010000003e00000cc00003200000990000))) else
(if j < 18 then
(if j < 16 then
0xc00f384008b5000007400001cc00007200001c40000670000198000059000013000004b000010000003e00000cc00003200000990000 else
(if j < 17 then
0xc10f384050b5000007400001cc00007200001c40000670000198000059000013000004b000010000003e00000cc00003200000990000 else
0xc01f384002b5000007400001cc00007200001c40000670000198000059000013000004b000010000003e00000cc00003200000990000)) else
(if j < 19 then
0xc10f384050b5000007400001cc00007200001c40000670000198000059000013000004b000010000003e00000cc00003200000990000 else
(if j < 20 then
0xc10f384050b5000007400001cc00007200001c40000670000198000059000013000004b000010000003e00000cc00003200000990000 else
0xc03f38400eb5000007400001cc00007200001c40000670000198000059000013000004b000010000003e00000cc00003200000990000)))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block2_3286 : Branch 2 0x1e02c0300300200000000000000000 0x7ffbffde3efff7ffbffdfdefdf7dfbffdffe :=
  checkedBranch _ _ _ t2_3286 r2_3286 (by decide +kernel)

def t2_5991 (j : ℕ) : ℕ :=
(if j < 2 then
(if j < 1 then
0x623686b8d61aa0c4188d81ae3582e9991a8660cb99632a650c99923220249c8093200086498f31c634c6031062070230450c60380d8c201c0600f81e0361201a81c08c1141881c08c070180630900781801c05e0e85c80e0301f0c59000ba4281780e0360381605b03c0840f8330364001881c0601108001c05e17c258202140bc1010a05e17c1890a0604281780e0360c84281f03c06c8001c0600701781c0360c81881c08c4281810a05e0780d81c0581e43e18a2126240f02423e0880f8480ba070230453100bc2600e0580380c03c1ee0fc800312140c08502f01c06c0702c05c07c8001c0600701783a03a0700d81a06a4281810a05e0700d80e0580b81c81f06606c7b82c0404281781c0360701605b03e0700d8f70580700c02d0680d8c391f0443e0108f707e4001881c08c4281810a05e0380d80e0581e40f02103e0700d8f70580700c01c0420acc318530860cc10e901a3a4059813005fc070e6 else
0x8c1143184c01c0b00701807808020831062070230450c60380d84b01c0600f841086070180440741042181c0601102081c05e17c2580e03013c4c1000ba4281780e0360381605b03e1748001c0601101d01d0820701785f0c01748502f0ba4281785f01c0b01707c03e0cc0d900062070180442000701785f0960808502f0404281785f0824281780e0361804501f0820701785f0820701781c0361802090a05e0700d81c05816c279a134067ccf11f04407c2404d0606201783a01c0b0070180c43dc1f9000620380d80e0580e00f9000ba070230453100bc2601d2000701801c05e0e8190312140c08502f0620702310a0604281784c01c0b0428a60620cc0d8f70580c41010a05e17c1880e0360681701f2000701801c05e0e87b82c0624281810a05e0700d81c0580b82787e33a670748243366687480d1d202c128f80483dc8191f044078108200620c40e0021b6324128250440880f81f0901202e831) else
(if j < 3 then
0x400c40701b0340380c01f0820c40e0021b63240482504a0880f81f0901202e83106258c6b8d61aa0c4189611ae3582e9991a8660cb99632a6500f81f0901202e8310625206b8d61aa0c4189471ae3582e9991a8660cb99632a0887019335c574d682504a0880f81f0901202e8310625186b8d61aa0c4188e31ae3582e9991a8660cb99632a6500f81f0901202e8310623886b8d61aa5002e9993586acd516027c0887015f2764e804939270008649a935069c2681c08c114d31a50820c41881c08c114318410620702301c06018c2604201c060d21a32000c40701b01c0b01c01f0ba4002e81c08c1143184c03a1048001c0601101d0320ba4281785d2140bc2f80e0580b85e03106606c18900062070180440740c8188202140bc2f83101c06c0d02e03e1041881c08c070180630981041881c0601102081c05e17c258412140bc2090a05e17c2090a05e0700d8601142988808034447c1101f0ba10c2e81c else
(if j < 4 then
0x8c114318873a00380c1cf39c4002e80e0581000f0210620cc0d8312000c41881c08c1143184c0960c42e90a05e17c1880e0360681701f03c06c188310380086d8c90120241282503e07c2405d0ba0c41897a1ae3586a8d41b21742e8310625e46b8d61aa350240d31a4384680221c0088e69cc396728e4802192720638c618a0c41881c08c1143190003c0c01881c08c0701806310e71c2e90a05e0780d8312140c08502f0620702310a0604281784c0a0208e31c513c710748241d240ce18e901a3a40581e014094218241ee40c8f82203e174188aa08c1740e0021b63240482504a0881101f03e1202e85d0625e06b97706235c6b1bb3746ac2e85d0625a46b96806235c6b1bb374120699aa384704e01bf37c6f4de02504a0881101f03e1202e85d06259c6b96606235c6b1bb3746ac2e85d0625906b9b93703546a0481a6348db9b619e338668cc0124e4650021926d4da1b33646c4d800e0580380c1af else
0x91f00287b80825c47c1101e0420801880e0360680701803e0780d83109a0c0188310380086d8c90120241282504407c0f8480ba0c4189e31ae3586a8310627886b8d60ba6646a1980ba0c4189e11ae3586a8310627806b8d60ba6646a0481a665cef9de3ba07c0f8480ba0c41897d1ae3586a8310625f06b8d60ba6646a1980ba0c41897b1ae3586a9400ba664d60481a66a8ee1db044380ed1d93b075ceb002192754ea1d33a47442401e0601982681c)))

def r2_5991 (j : ℕ) : ℕ :=
(if j < 12 then
(if j < 6 then
(if j < 3 then
(if j < 1 then
0x3005d60c01b38406979000007400001cc00007200001c400006700001900000630000188000058000013400004b00000fc00003200000991000 else
(if j < 2 then
0x3029d60c0ab38406979000007400001cc00007200001c400006700001900000630000188000058000013400004b00000fc00003200000991000 else
0x1801f5430057a000007400001cc00007200001c40000670000190000063000016000004d000012c00004a00000f800003300000990000)) else
(if j < 4 then
0x1801f5430047a000007400001cc00007200001c40000670000190000063000016000004d000012c00004a00000f800003300000990000 else
(if j < 5 then
0x181775430287a000007400001cc00007200001c40000670000190000063000016000004d000012c00004a00000f800003300000990000 else
0x1800b5430047a000007400001cc00007200001c40000670000190000063000016000004d000012c00004a00000f800003300000990000))) else
(if j < 9 then
(if j < 7 then
0x181775430287a000007400001cc00007200001c40000670000190000063000016000004d000012c00004a00000f800003300000990000 else
(if j < 8 then
0x181775430287a000007400001cc00007200001c40000670000190000063000016000004d000012c00004a00000f800003300000990000 else
0x1803b5430107a000007400001cc00007200001c40000670000190000063000016000004d000012c00004a00000f800003300000990000)) else
(if j < 10 then
0x1001f544007cd000007400001cc00007200001c40000670000190000063000016000004d000012800003e00000cc00003200000990000 else
(if j < 11 then
0x19b else
0x19b)))) else
(if j < 18 then
(if j < 15 then
(if j < 13 then
0x19b else
(if j < 14 then
0x19b else
0x1007754401ecd000007400001cc00007200001c40000670000190000063000016000004d000012800003e00000cc00003200000990000)) else
(if j < 16 then
0x10047544012cd000007400001cc00007200001c40000670000190000063000016000004d000012800003e00000cc00003200000990000 else
(if j < 17 then
0x3007d60c022d8400279000007400001cc00007200001c40000670000190000058000013400004c000012c00004a00000fc00003200000991000 else
0x3037d60c0e2d8505179000007400001cc00007200001c40000670000190000058000013400004c000012c00004a00000fc00003200000991000))) else
(if j < 21 then
(if j < 19 then
0x6f else
(if j < 20 then
0xc017583005b6000007400001cc00007200001c40000670000190000058000013400004b000012800003f00000cc00003200000990000 else
0x6f)) else
(if j < 23 then
(if j < 22 then
0x6f else
0xc0df583038b6000007400001cc00007200001c40000670000190000058000013400004b000012800003f00000cc00003200000990000) else
(if j < 24 then
0x6f else
0xc047583011b6000007400001cc00007200001c40000670000190000058000013400004b000012800003f00000cc00003200000990000)))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block2_5991 : Branch 2 0x1e0280300200200000000000000000 0x7ffbffde3ebff7febffdfdefdf7dfbffdffe :=
  checkedBranch _ _ _ t2_5991 r2_5991 (by decide +kernel)

def t2_7144 (_j : ℕ) : ℕ :=
0xf60323980a0f4

def r2_7144 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block2_7144 : Branch 2 0x1e0200200200200000000000000000 0x7ffbffde3e7fe7ffbffdfdefdf7dfbffdffe :=
  checkedBranch _ _ _ t2_7144 r2_7144 (by decide +kernel)

def t2_7149 (j : ℕ) : ℕ :=
(if j < 1 then
0xd4054f681e042408100310620c40e002004024048251b6578110480901742e8310623686b8d61aa3506c8d203e3440f9fd3fc1202405d0ba0c4188d81ae3586a8d41b23480f8d103e7f4110e03f8094af1fb3f47e4fc1f73ec7d4fa031062070230450c67cce39f22047b40f01b06213418031062070230450c61200f0300620702301c06018c439f1106234f81000ba0c42e831062070230450c6130258790280840a03f24e7bc0f0240440d4109e507e1a80a9ed3dc3dc160350ba0c4550460ba0702304523021c1a8480ba070230452a00bc2604b0fa2347b83f2000c42e86a05e17c18831062070230452a00bc2604b10a7b8f6902200070180440740c82e86a05e1743502f0be0c41881c08c114a802f0620702301c0600701784c08420c531ed1ee0b0188200d40bc2f8310620701801c05e0e81908a0440845a1293d8094121eb3d47a40600b1f40287d0081f41a47d0e63d079cf30033ca004351e4 else
0xf60283d0049e60147940406a0d23b47480b1f00287b8081da3a40581e0143b47480b0120290720d418094f30243ca40c3500f3dc3e0120f72060880f0210404080f81e0360741886a0601102401e0600c40e002004024048251b65781101f0901202e83106258c6b8d61aa0c4189611ae3582e9991a8660cb9960901202e8310625206b8d61aa0c4189471ae3582e9991a8660cb81f1a26549e81f0901202e8310625186b8d61aa0c4188e31ae3582e9991a8660cb9960901202e8310623886b8d61aa5002e9993586acd501f1a24f8110e0416094af20a41282103a0640a8101a81c08c11501a02402800ff9ce)

def r2_7149 (j : ℕ) : ℕ :=
(if j < 4 then
(if j < 2 then
(if j < 1 then
0x3003ce10022e4400979000007400001cc000072000019c0000660000164000058000013400004b000010000003f00000f800003200000991000 else
0x7043ce10142e4405179000007400001cc000072000019c0000660000164000058000013400004b000010000003f00000f800003200000991000) else
(if j < 3 then
0x3f else
0x3f)) else
(if j < 6 then
(if j < 5 then
0xc142e830517a000007400001cc000072000019c0000660000164000058000012c00004a000010000003f00000f800003300000990000 else
0xc012e830047a000007400001cc000072000019c0000660000164000058000012c00004a000010000003f00000f800003300000990000) else
(if j < 7 then
0x3f else
(if j < 8 then
0x3f else
0xc042e830107a000007400001cc000072000019c0000660000164000058000012c00004a000010000003f00000f800003300000990000))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block2_7149 : Branch 2 0x1c0200200200000000000000000000 0x7ffbffddfefff7ffbfddffefff7ffbffdffe :=
  checkedBranch _ _ _ t2_7149 r2_7149 (by decide +kernel)

def t2_7578 (_j : ℕ) : ℕ :=
0x242200d080010207900720f

def r2_7578 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block2_7578 : Branch 2 0x180200200000000000000000000000 0x7ffbffdbfefff7fdbffdffefff7ffbffdffe :=
  checkedBranch _ _ _ t2_7578 r2_7578 (by decide +kernel)

def t2_7587 (_j : ℕ) : ℕ :=
0x24260047a9e403283c0a212

def r2_7587 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block2_7587 : Branch 2 0x100200000000000000000000000000 0x7ffbffd7feffd7ffbffdffefff7ffbffdffe :=
  checkedBranch _ _ _ t2_7587 r2_7587 (by decide +kernel)

def t2_7596 (_j : ℕ) : ℕ :=
0x20b87903920f42a84874a14

def r2_7596 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block2_7596 : Branch 2 0x0 0x7ffbffcffcfff7ffbffdffefff7ffbffdffe :=
  checkedBranch _ _ _ t2_7596 r2_7596 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem complete2 : Completed 2 := startBranch
 (joinBranch 2 0x0 0x7ffbffdffefff7ffbffdffefff7ffbffdffe 9 8 (by decide) (by decide)
 (joinBranch 2 0x100200000000000000000000000000 0x7ffbffdffefff7ffbffdffefff7ffbffdffe 9 7 (by decide) (by decide)
 (joinBranch 2 0x180200200000000000000000000000 0x7ffbffdffefff7ffbffdffefff7ffbffdffe 9 6 (by decide) (by decide)
 (joinBranch 2 0x1c0200200200000000000000000000 0x7ffbffdffefff7ffbffdffefff7ffbffdffe 9 5 (by decide) (by decide)
 (joinBranch 2 0x1e0200200200200000000000000000 0x7ffbffdffefff7ffbffdffefff7ffbffdffe 9 4 (by decide) (by decide)
 block2_5
 (joinBranch 2 0x1e0200200200200000000000000000 0x7ffbffdefefff7ffbffdfdefff7ffbffdffe 9 3 (by decide) (by decide)
 block2_3281
 (joinBranch 2 0x1e0200200200200000000000000000 0x7ffbffde7efff7ffbffdfdefdf7ffbffdffe 9 2 (by decide) (by decide)
 block2_3283
 (joinBranch 2 0x1e0200200200200000000000000000 0x7ffbffde3efff7ffbffdfdefdf7dfbffdffe 8 7 (by decide) (by decide)
 (joinBranch 2 0x1e0280300200200000000000000000 0x7ffbffde3efff7ffbffdfdefdf7dfbffdffe 8 6 (by decide) (by decide)
 block2_3286
 block2_5991)
 block2_7144))))
 block2_7149)
 block2_7578)
 block2_7587)
 block2_7596)
def t3_6 (_j : ℕ) : ℕ :=
0x2

def r3_6 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_6 : Branch 3 0x1f8200200200200200200000000000 0x7ffbffdffefff7ffbffdffefff7ffbffdffe :=
  checkedBranch _ _ _ t3_6 r3_6 (by decide +kernel)

def t3_10 (j : ℕ) : ℕ :=
(if j < 1 then
0x1c4664d622544888cdc94009034c9fa3846e8d91a9943262f01295e04a874c2009272024c8234004324010c800400cea2334647440702c01c0601003f0ba0701781c0580700c01c07e2cc0a0134628c00700d01802c2a8190300501f81402a050098550320602a8190308bc0a01502804d1704101c0b0070180380700e02544c874128db2bc089131cd04407c0f81f0901202405d0ba1746d199358895122234448851021f43c500110e045a2341295e4588ac049390126400480a004324010c800400d152294500701781c0580380c1300820701601c0300501f95202804c0e01c0380951395e44c8741102204407c0f81f0901202405d0ba1746c199358895122234448851021f43c57c3e0252bc0950e8e50124e404990012028010c90043200100343886d0d01c05e0381600e0300701f81c02a05009a194300380680c01685c2e8190580640c01407e0500a81402608c8181001e0380680c01602404216 else
0x550320600a03f0280540a01304640c2e80e0580380c02007e1740e82c0ba064160400280fc598140261740e01c0380251393944c640128db2bc0881102203e07c0f8480901742e85d28c664d622544888c2405d0ba174719993588951214009034c9fa3b36e6d91d1c037e4941295e4720881102203e07c0f8480901742e85d)

def r3_10 (j : ℕ) : ℕ :=
(if j < 2 then
(if j < 1 then
0x1f3060641cc0500dfe04044f414117c84037f110013c24010f050143b05051ea100dfa44004e890043a14044e510017924011e4541178c5005e294047894004e190043854037e0d8007587001ce01e731c6006c69804b195001ba10005f000001d000007300001c800007100001c00000670000198000065000018c000058000015e6000 else
0x4006f81001bd05013f21001bc44004f090043c15001ea18007985006e3140178a5011e250007706001d61001b544005d490047517003ce180071c6006c69804f195001ba10005f000001d000007300001c800007100001c00000670000198000065000018c000058000012e1000) else
(if j < 3 then
0x7e8000007da000007ce000007e2000007da000007d8000007ce000007d2000007ce000007ce000007cc000006ce000007e2000007d2000006ce000007ca211487a1d8731ca114117c85051ea10013924010e4541178c5003e29403f896001d61c00738079cc71801b1a6012c650172f007e4ba01f91f000001d000007300001c800007100001c00000670000198000065000016000005700000cda000 else
(if j < 4 then
0x7cc2114873014004f41400fc84004ec1400fa84004e510013924011e45400f8c5003e294117896001d61c007386013c71801b1a6012c650006f05003ba10005f000001d000007300001c800007100001c00000670000198000065000016000005700000cdd000 else
0x7cc0000074d000007cc0000074d0000074d000007cc000007cc000007cc000007cc211487318d63234004f41400fc84004ec1400fa84004e51001392401de45400f8c5003e294117896002d61c00b386006c71000af05003ba10009f000001d000007300001c800007100001c00000670000198000065000016000005700000cdb000)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_10 : Branch 3 0x1f02e0300300300200000000000000 0x7ffbffdf7efff7ffbffdffefdf7ffbffdffe :=
  checkedBranch _ _ _ t3_10 r3_10 (by decide +kernel)

def t3_360 (_j : ℕ) : ℕ :=
0x6a

def r3_360 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_360 : Branch 3 0x1f02d0300300200300000000000000 0x7ffbffdf7edff7ffbfedffefdf7ffbffdffe :=
  checkedBranch _ _ _ t3_360 r3_360 (by decide +kernel)

def t3_362 (j : ℕ) : ℕ :=
(if j < 2 then
(if j < 1 then
0x901742e85d28c664d622544888d1122144087d0f15f372500110e045a9101295e04a874c2009272024c8243004324010c800400d212414800701781c0580700c01c07e9202a8720300701f81402a91d230410380700e00944e4e51319004a36caf02204407c0f81f0901202405d0ba17471999358895122234448851021f43c57c1101f03e07c240480901742e85d1c4664d622544888d1122144087d0f1400443811688d04a5792282204407c0f81f0901202405d0ba1746d199358895122234448851021f43c57cdc94004438116a4404a57812a1d3080249c80932090c010c9004320010034849052006a05e0701601c0308fc350150820701f81c02a2880e01c0380251393944c6401102204407c0f81f0901202405d0ba1746c199358895122234448851021f43c57c3e0252bc0950e8250480249c8093208f8010c90043200100343886d0d06a05e0701601c0300701f86a02a07009a1947a8f00600b else
0x447343e25a48a0946d95e04407c0f81f0901202405d0ba174b3199358895122234448851021f43c500110e045a500110e0044735220252bc72d2c809272024c8258004324010c800400d2ba564aa0701781c0580700c2544a61040a03f028054510550380700e00944e4e51319004a36caf0220440880f81f0901202405d0ba174b2199358895122234448851001f0901202405d0ba174b199935889512223444884a001f1a2939292514a02f41295e49e0881102203e07c240480901742e85d2c2664d622544888d112214406e4a001f1a29381d1943262f01295e04a874c2009272024c824d004324010c800400d2624b4940701781c0589242a81c0308bc0e01c0380251393944c640128db2bc0881101f03e07c240480901742e85d290664d622544888d1122144087d0f15f04407c0f81f0901202405d0ba174a3999358895122234448851021f43c500110e045a2341295e48a0881101f03e07c24048) else
(if j < 3 then
0x400d35a6a4d21a81781c0589a13381402a05009a660d403c208550380700e00944e4e51319004a0941102206207c6d8d10901202405d0ba174bd9993588951222344407c68a204a4995320221b63800f81f0901202405d0ba174bd199358895122234448851001f0901202405d0ba174bc99935889512223444884a001f1a2939290221c0940502634c40946d95e0440880f81f0901202405d0ba174bc199358895122234448851001f0901202405d0ba174bb99935889512223444884a001f1a2939292514a00880f81f0901202405d0ba174b499935889512223444885101b928007c68a4e074650a00221c08b48d8252bc98530009272024c80e8004324010c800400d2fa5e4ba0701781c0589712d8410380700e00944e4e51319004a094110db1c007c0f81f0901202405d0ba174b4199358895122234448851021f044380af81f03e07c240480901742e85d2ce664d622544888d1122144087c110e0 else
(if j < 4 then
0x358895122234448851021f43c57c3e0252bc9e872809272024c8280004324010c800400d3fa7e0380251393944c640128250440881101f03e07c240480901742e85d3c6664d622544888d1122144087d0f15f0f89ed3d0251b6578a00252bc9e53e809272024c827c004324010c800400cfb00944e4e51319004a0941102204407c0f81f0901202405d0ba174f1199358895122234448851021f43c57c3e27b4f46e4a00252bc9e53c009272024c8277004324010c800400c0e2764529003502f03a0701781a4ea1540e01c0380251393944c640128250440880f81f03e120240480621746d9993c2174cc9ac4e83646923b2c04f9292654c8050109923220946d95e0440880f81f03e120240480ba174f0199358174be999280174cc9ac4e89cd3927132c6553826f4dc0880f81f03e120240480ba174be1993580c42322444688910a2043e878a00221c08b4468252bc50936809272024c826c004324010c8 else
0x1040a03f0280540a0130aa0700e00944e4e51319004a0941102204407c0f81f0901202405d0ba1746d999358895122234448851021f43c57c3e27b4f46e41102204407c0f81f0901202405d0ba17540999)))

def r3_362 (j : ℕ) : ℕ :=
(if j < 13 then
(if j < 6 then
(if j < 3 then
(if j < 1 then
0x1f9090521e40500dfe04043f4100dfc44004f090043c14050ec14147a84037e910013a24010e858147984043e510017924011e4541478c5005e294047894004e190043854037e0dc007385001ba18006d807ccb314016ca5011b250005f000001d000007300001c800007100001c000006700001980000630000164000058000015e6000 else
(if j < 2 then
0x7f0000007da000007e6000007d2000007da000007e8000007e6000007ca000007e6000007e6000007e4000006e6000007d2000007ca000006e6000007e2241487c1e8791e2110013c24010f054147a86051e6141478c5005e29404789405cdc01ed3385001ba18006d807ccb314016ca5011b241ed1f000001d000007300001c800007100001c000006700001980000630000164000058000012da000 else
0x7e4000007a6000007e4000007a6000007a6000007e4000007e4000007e4000007e4241487916659234006f81001bd04006f110013c24010f054007a86001e61401b8c5005e294147894001dc1c00f385001ba18006d85005b290005f000001d000007300001c800007100001c000006700001980000630000164000058000012db000)) else
(if j < 4 then
0x7e42414879014006f81001bd04004f11001bc2401cf05400ba86002e6140178c5006e294077894002dc1c00f385002ba1800ad85005b314082ca501db250009f000001d000007300001c800007100001c000006700001980000630000164000058000012dd000 else
(if j < 5 then
0x7f0121a07c014043f414117c84043f110013c24010f050143b06051e61010f944005e49004791505dda01eb33807acba18006d85045b314016ca5011b250005f000001d000007300001c800007100001c0000067000019800006300001640000570000131d000 else
0x7e8121a07a014013f81401bc85006f110013c24010f050007b06001e61001b944005e490143915001da1c013385001ba18006d85006b314016ca5011b250005f000001d000007300001c800007100001c0000067000019800006300001640000570000131d000))) else
(if j < 9 then
(if j < 7 then
0x10083e04020f41401bc84004f110083c2401cf05000bb06002e610017944006e490077915002da1c013385002ba1800ad85005b31401aca501db250009f000001d000007300001c800007100001c0000067000019800006300001640000570000131e000 else
(if j < 8 then
0x7f0221507c014043f410143b05051ea10143a44004e890043a16051e61010f944005e4900479107ccda1c007385051cb140172a5011ca541a6e807ccb610005f000001d000007300001c800007100001c0000067000019800006300001640000570000101d000 else
0x1004fe04001f41004fb05005ea1004fa44004e890043a16004e610017944005e49004b915001da1c007385005cb140172a5012ca54006e86004b610005f000001d000007300001c800007100001c0000067000019800006300001640000570000101e000)) else
(if j < 11 then
(if j < 10 then
0x7d82215076014020f81000bd05005ea10013a45005e890073a16004e610017944005e49010f915002da1c00b385005cb140172a501eca5400ae86004b610009f000001d000007300001c800007100001c0000067000019800006300001640000570000101d000 else
0x7f0031a07c014006f41401bc85045f110017c24010f058007984001dc14007684013d910173624010d85c00f385001ba18006d85006b314016ca5011b250005f000001d000007300001c800007100001c00000670000198000063000016400004c000012dd000) else
(if j < 12 then
0x7e8031a07a014036f814117c84036f110013c24010f05814798405cdc14177684036d910013624010d841d73385001ba01d72d85045b314016ca5011b250005f000001d000007300001c800007100001c00000670000198000063000016400004c000012dd000 else
0x10083e04020f414117c84004f110083c2401cf05800b984002dc1400b684004d91001f62401cd860017385002ba1800ad85005b314082ca501db250009f000001d000007300001c800007100001c00000670000198000063000016400004c000012de000)))) else
(if j < 19 then
(if j < 16 then
(if j < 14 then
0x1e9a88541b405001be04006f41401ba86006e610007704006d910013624010d85c00f385006cb140172a5051ca541a6e86013b610005f000001d000007300001c800007100001c00000670000198000063000016400004b0000101a000 else
(if j < 15 then
0x5005f810017d05005ea18013984013dc14007684013d910013624010d85c04f385005cb140172a5012ca54006e86004b601ed1f000001d000007300001c800007100001c00000670000198000063000016400004b0000101b000 else
0x4006f81000bd05002ea18013984002dc1400b684004d91001b62401cd85c00f385005cb1400b2a501fca5400ae86004b610009f000001d000007300001c800007100001c00000670000198000063000016400004b0000101b000)) else
(if j < 17 then
0x1e9c88541b405004be04001f414007a86004e61004b704012d910013624010d85c03f385012cb141472a5012ca54006e86004b610005f000001d000007300001c800007100001c00000670000198000063000016400004b0000101a000 else
(if j < 18 then
0x5005f81000bd05002ea18013984002dc1400b684004d91001f62401cd860017385051cb1400b2a501eca5400ae86004b610009f000001d000007300001c800007100001c00000670000198000063000016400004b0000101b000 else
0x4006f81000bd05002ea18073984002dc1400b684004d91001b62401cd85c00f385006cb1400b2a501dca5400ae8601cb610009f000001d000007300001c800007100001c00000670000198000063000016400004b0000101b000))) else
(if j < 22 then
(if j < 20 then
0x1cf else
(if j < 21 then
0x1cf else
0x1cf)) else
(if j < 24 then
(if j < 23 then
0x1cf else
0x1cf) else
(if j < 25 then
0x1cf else
0x1cf)))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_362 : Branch 3 0x1f02c8300300200200100000000000 0x7ffbffdf7ecff7ffbfedfeefdf7ffbffdffe :=
  checkedBranch _ _ _ t3_362 r3_362 (by decide +kernel)

def t3_1445 (j : ℕ) : ℕ :=
(if j < 2 then
(if j < 1 then
0x3e120240480ba1742e9463326b112a244468891094003e34527252044380c9a9051e8990e82204407c0f8480901202e85d0ba38ccc9ac44a89111a224428800f8480901202e85d0ba388cc9ac44a89111a224425000f8d149c94928a5004407c0f8480901202e85d0ba368cc9ac44a89111a22442880dc94003e3452703a328500110e045a46c1295e04a8741e809272a394680219200864002006a3145a8a0380bd448230380b0200230380b00e0180aca202a8720301543901845e0500a87f50e1740e82c0e60601003f0d40542e8720581c80c0200e40b0390180ac1743902c0e40600a03f2a4a182e86a05e0700e01c012898c80091b64e41102204407d131fd03e120240480ba1742e8d83326b112a244468891094003e3452725232864c5e0252bc0950e8250480249c9c94f80086480219000801a2a4528a00e02f50a1cc0c02007e1a80a85d0380bc3902c0e40600e03f038055420ab506a080600b else
0xba59ccc9ac44a891119b92801206993f4708dd1b235044380111cd178a881101f03e07c242265421202e85d0ba598cc9ac44a890a00481a64fd1da3746c8d4ca22639a500110e0044735220252bc33150009272a7d4f00219200864002006a754e29b5340741605d0380bc0e02c0705ad4c8550e40600a03f028055238550460700e01c012898c80091b64e4128220440880f8480901202e85d0ba590cc9ac44a89111a22442898fe8480901202e85d0ba58ccc9ac44a89111a2203e3440f9fd43ea44ed0c15308990e8220440880f8480901202e85d0ba584cc9ac44a89111a224425000f8d149c5000f8d103e7f41d26f4dc46c1295e04a87515809272a5d2680219200864002006a594aa940380bd49a920400fc1181c03807004a263200246d93904a089131cd04407c0f8480901202e85d0ba520cc9ac44a89111a22442880dc8480901202e85d0ba51ccc9ac44a89111a2203e3451021f52207d131fd) else
(if j < 3 then
0x280540a01304640c3500f0aa1742e81c03807004a263200246d93904a8990e8250440881101f0901202e85d0ba780cc9ac44a891119b90ba1742e97d3326b1128481a688d110e10901202e85d0ba5f0cc9ac44a891118480ba1742e97b3326b112a242801206993f47607c689b60901202e85d0ba5e8cc9ac44a891119b92801206993f47007c6881f3fa8d5582af55cab41102204407c242265421202e85d0ba5e4cc9ac44a890a00481a64fd1da3744c7f4a001f1a207cfe83a2c437c888252bc33156009272aad5500219200864002006aa5542a754ca955202007e1740e82c0ba1740e02f0340e02e81c03807004a263200246d93904a8990e82504407c0f81f0901202e85d0ba5e0cc9ac44a891119b90ba1742e9773326b1128481a688d110e11a0a8c6781f03e07c240480ba1742e9693326b112a244461202e85d0ba5a0cc9ac44a890a00481a64fd1d9b736c8e8110e037e07c0f81f0901202e85d else
0x550ba1740e01c012898c80091b64e41282504a0881102203e898fe81f0901202e85d0bab14cc9ac44a891119b90d4a8422960090899508480ba1742ea813326b112a242801206993f47607c68a36588b0d6114e2764e960809272b015f80219200864002006af95e81c012898c80091b64e41282504a0881102203e898fe81f0901202e85d0ba78ccc9ac44a891118480ba1742e9e23326b112a240d4a85110e128007c68a4e474af15d92a5747ed5c8092727e55c00219200864002006adc04a263200246d93904a094128220440880fa263fa07c240480ba1742e9e13326b112a244466e4352a108a580a001f1a29391aa6f4dc46ce61cb4560249c8ca56c008648021900080181c4ecad55a2b3564ac40a03f))

def r3_1445 (j : ℕ) : ℕ :=
(if j < 13 then
(if j < 6 then
(if j < 3 then
(if j < 1 then
0x4005f814007c84005ec14147a84005e910013a24010e85800f985005e3140178a5012e25c007384001bc14006e84005b910012e24010b85800ed85001b314016ca5014b250005f000001d000007300001c800007100001c00000670000198000059000016000005700000fe1000 else
(if j < 2 then
0x5006f81401bc84006ec1801b985001da1c013384014bc14006e84014b910012e24010b858052d85006b314016ca5011b241f51f000001d000007300001c800007100001c00000670000198000059000015c00004c00000fdb000 else
0x1d5a8454174050017e05005f210017b06003e614177687014ce10006f04005b910012e24010b85800ed85005b314016ca5045b250005f000001d000007300001c800007100001c00000670000198000059000015c00004c00000fda000)) else
(if j < 4 then
0x4005f81400bc84002ec1800f985002da1c013384002bc1400ae84004b910016e2401cb85800ed85005b31400aca5020b250009f000001d000007300001c800007100001c00000670000198000059000015c00004c00000fdb000 else
(if j < 5 then
0x5012f814007c84001ec18147985001da1c043384001bc14006e84014b910012e24010b86404ad85001b314016ca5045b250005f000001d000007300001c800007100001c00000670000198000059000015c00004c00000fdb000 else
0x4007f814007c84001ec1803f985001da1c013384001bc14006e84007b910012e24010b85803ed85001b31401aca5011b250005f000001d000007300001c800007100001c00000670000198000059000015c00004c00000fdb000))) else
(if j < 9 then
(if j < 7 then
0x1d568454174050047e0500ef21003bb0600fe61403b68701cce10046f04010b910072e24011b85803ed85011b314116ca5011b250039f000001d000007300001c800007100001c00000670000198000059000015c00004c00000fda000 else
(if j < 8 then
0x7f0031507c014005ec14017a85051e91001ba24010e85800f985001da1c007385005cb140172a5012ca50006f05001ba10052e4405cb890042e16003b610005f000001d000007300001c800007100001c00000670000198000059000015c00004000000fdd000 else
0x1001fe04007ec14147a84007e910013a24010e858147985001da1c007385007cb1401b2a5012ca50006f05001ba1001ee44004b890042e19012b610005f000001d000007300001c800007100001c00000670000198000059000015c00004000000fde000)) else
(if j < 11 then
(if j < 10 then
0x7d80315076014035f814147a84010e910073a24035e85814798500eda01ae7385012cb1407b2a5051ca50172f05069ba10042e4401cb8900d6e106b9b610039f000001d000007300001c800007100001c00000670000198000059000015c00004000000fdd000 else
0x6013f414017c86001e61000770505dda20047384001bc2404ee86001b610052d44005b490046d15005b314016ca5045b250005f000001d000007300001c800007100001c00000670000198000059000013000004b00000cdb000) else
(if j < 12 then
0x6007f414117c86001e61001f705007da20017384014bc14052e86001b610052d44004b490042d15014b31400eca500fb241f91f000001d000007300001c800007100001c00000670000198000059000013000004b00000cdb000 else
0x4004f41400fc86001e610007705003da1c03f384001bc1400ee86001b610012d44004b490046d15003b31400eca5045b250005f000001d000007300001c800007100001c00000670000198000059000013000004b00000cdb000)))) else
(if j < 20 then
(if j < 16 then
(if j < 14 then
0x1cb6844a16c050013d05003f218147984004dc1400f688020ce1000af05003ba10012d44004b490076d15003b31400eca5045b250009f000001d000007300001c800007100001c00000670000198000059000013000004b00000cda000 else
(if j < 15 then
0x4006f41403fc86001e61000770500fda1c00f384001bc1403ee86001b61001ad44005b490042d1500fb314116ca500fb250005f000001d000007300001c800007100001c00000670000198000059000013000004b00000cdb000 else
0x1cb6844a16c050043d0500ff21803b98400edc1403f68801dce10042f0500fba10042d4401db490042d1500fb314116ca500fb250039f000001d000007300001c800007100001c00000670000198000059000013000004b00000cda000)) else
(if j < 18 then
(if j < 17 then
0x7014ec1401ba86006e610007708014da1c007384013cd1001b324012cc5401b2c5006ca94147294001bc141a6e89012b610005f000001d000007300001c800007100001c00000670000198000059000010000003f00000cdb000 else
0x7014ec14147a86051e61001f705007da1c007384007cd10013324010cc5401f2c5003ca9403f294014bc14052e89012b601f91f000001d000007300001c800007100001c00000670000198000059000010000003f00000cdb000) else
(if j < 19 then
0x4004ec1400fa8600fe610007705003da1c007384004cd10013324011cc5400f2c5003ca94147294001bc1400ee8600fb610005f000001d000007300001c800007100001c00000670000198000059000010000003f00000cdb000 else
0x1c76444619c050013b05003ea18147984004dc1400f684004cd1001332401ecc5400f2c5003ca94147294002bc1400ee8901eb610009f000001d000007300001c800007100001c00000670000198000059000010000003f00000cda000))) else
(if j < 23 then
(if j < 21 then
0x4005ec1403fa86003e61000770500fda1c007384010cd1001b324010cc5403f2c5051ca9403f294001bc1403ee86003b610005f000001d000007300001c800007100001c00000670000198000059000010000003f00000cdb000 else
(if j < 22 then
0x1c76444619c050043b0500fea1814798400edc1403f684010cd1007b324010cc5403f2c5051ca9403f294010bc1403ee8901fb610039f000001d000007300001c800007100001c00000670000198000059000010000003f00000cda000 else
0x1001bb05006ea1801b984007dc1401f686007d61c01f384006cd1001b324010cc5401b2c5006ca9403f296006c71801b1a6051c650042f0500fba181a6d840107c000007400001cc00007200001c4000070000019c000066000010000003f00000cde000)) else
(if j < 25 then
(if j < 24 then
0x71e8000071e0000071e0000079a4021c6719a09c053b05006ea1801b988014dc1401f686007d61001b324012cc5401b2c5006ca94147296006c71801b1a6051c650006f05069ba181a6d840017c000007400001cc00007200001c4000070000019c000066000010000003f00000cdc000 else
0x1001bb05006ea1801b984007dc1401f686007d61c01f384006cd1001b32401dcc5401b2c5006ca94147296006c71801b1a601bc650076f05069ba1806ed8401d7c000007400001cc00007200001c4000070000019c000066000010000003f00000cde000) else
(if j < 26 then
0x1c7 else
0x1c7)))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_1445 : Branch 3 0x1f02c0300300200200000000000000 0x7ffbffdf7ec7f7ffbfedfeefcf7ffbffdffe :=
  checkedBranch _ _ _ t3_1445 r3_1445 (by decide +kernel)

def t3_2414 (j : ℕ) : ℕ :=
(if j < 1 then
0x4407c0f81f0901202405d0ba174a3999358895122234448851021f43c57cdc81f03e07c240480901742e85d28c664d622544888d1122144087c110e02be1f09d82244c7341101f03e07c240480901742e85d1c6664d622544888d1122144087d0f1400443811688d04a579160940124e56a2d3004324010c800400d02ad20380251319001236c9c82544c8741282204407c0f81f0901202405d0ba17471199358895122234448851021f43c57c1101f03e07c240480901742e85d1b4664d622544888d1122144087d0f1400443811688d4b45001295e4f2b44049395a0b3c010c9004320010034fe0251319001236c9c82544c8741282204407c0f81f0901202405d0ba1746c199358895122234448851021f43c57cdc94004438116a4459c5001295e4f28ac0493959ab30010c9004320010030389d965aca0d40bc0e82c1d80601006a05e0701601c03014d64ac858e3a4078e901a3a405ac60201a4070e6 else
(if j < 2 then
0x39a305762eb5d4ba49c2e8004324010c800400d73ae60380240480904a0941282244e381131cd03e07c240480901742e85d2ce664d622544888d1122144007c6d8d128007c68a4e0980887002239a46cdf1bd5cab9171acc004324010c800400cfb0090120241282504a089138e044c7340f81f0901202405d0ba174b319935889512223444885101b928007c68a4e0740887002239a2f0668cc4b26f166ab6004324010c800400c0e2764529000e01c0380240480904a0941282244e381131cd03e07c240480621746d9992c8174cc9ac4e83646906a0605809f01f1b6344240480ba174b1999358174b0999280174cc9ac4e89cd390480ba174a41993580c4232242801206993f47607c689db5880887002239ab8947ae15c0b7d6f2dd004324010c800400d6e2db5b4b656c0ec030b5d6b2d51d240c7480f1d20347480b0823b4350150aa0380c05501c0611781c0380251319001236c9c82544c87412822 else
0xed0d40542a80e0301540701845e1740e82c1d80602e86a05e0700e0090120241282504a089138e044c7340f81f0901202405d0ba1746d99935889512223444885101b90901202405d0ba174b41993588951222344407c68a2043e08870022))

def r3_2414 (j : ℕ) : ℕ :=
(if j < 6 then
(if j < 3 then
(if j < 1 then
0x77 else
(if j < 2 then
0x77 else
0x10013e04005f414077c84004f110013c2401cf05001bb05006da1801b585007d31401f4a501dd25c013385006ba1801ad85069b314076ca501db25c012b840077c000007400001cc00007200001c4000070000019c000063000015c00004d0000131e000)) else
(if j < 4 then
0x7c7000007c6000007c6000007e2404c4791e209401be06006f410013c24010f050007b05001da18007585013d3141774a5011d25c013385001ba18006d85014b3141a6ca5011b25c012b840017c000007400001cc00007200001c4000070000019c000063000015c00004d0000131c000 else
(if j < 5 then
0x77 else
0x10043e04011f414077c84010f110073c24010f05004bb05012da1804b58505dd3140774a501dd25c043385012ba1804ad85014b314076ca5014b25c042b840147c000007400001cc00007200001c4000070000019c000063000015c00004d0000131e000))) else
(if j < 9 then
(if j < 7 then
0x7f else
(if j < 8 then
0x7f else
0x7f)) else
(if j < 11 then
(if j < 10 then
0x7f else
0x7f) else
(if j < 12 then
0x7f else
0x7f))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_2414 : Branch 3 0x1f0280300200200200000000000000 0x7ffbffdf7ebff7febffdffefdf7ffbffdffe :=
  checkedBranch _ _ _ t3_2414 r3_2414 (by decide +kernel)

def t3_2995 (_j : ℕ) : ℕ :=
0x3d87a8690323980a0f4

def r3_2995 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_2995 : Branch 3 0x1f0200200200200200000000000000 0x7ffbffdf7e7fe7ffbffdffefdf7ffbffdffe :=
  checkedBranch _ _ _ t3_2995 r3_2995 (by decide +kernel)

def t3_3003 (_j : ℕ) : ℕ :=
0xf7

def r3_3003 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_3003 : Branch 3 0x1e8200200200200000200000000000 0x7ffbffdefefff7ffbffdfdefff7ffbffdffe :=
  checkedBranch _ _ _ t3_3003 r3_3003 (by decide +kernel)

def t3_3007 (j : ℕ) : ℕ :=
(if j < 1 then
0x2be1f01295e4f40881102203e07c0f8480901202e85d0ba38ccc9ac44a89111a224428810fa1e2be1f01295e04a87472809272b50dc8220440880f81f03e120240480ba1742e8e23326b112a2444688910a2043e878af87c04a5793d1b904a8748f009272024c82f6004324010c85eaaa55401c00489c64a261900246d93904a0881102203e07c0f8480901202e85d0ba368cc9ac44a89111a224428810fa1e2be1f13d94004a5793c94004a57812a1d4f00249c8ca04a36caf14004a5793c94004a57812a1d4f00249c809320bd0010c900432179af200489c64a261900246d93904a0881102203e07c0f8480901202e85d0ba360cc9ac44a89111a224428810fa1e2be1f13d94004a5793c94004a57812a1d4f00249c8ca3725001295e4f26e412a1d23c0249c809320bc4010c90043217801c4ecbbd53aee01c0b0070181ee0fc800200380bc7b82c038060298b302804c5aaed01c0340600b1f40207d069 else
0x480320600a03f0280540a0131ee40c8105d03807001227192898640091b64e4128220440880f81f03e120240480ba1742e9473326b112a2444688910a2043e878af87c4f60881102203e07c0f8480901202e85d0ba518cc9ac44a89111a224428810fa1e)

def r3_3007 (j : ℕ) : ℕ :=
(if j < 3 then
(if j < 1 then
0x366 else
(if j < 2 then
0x366 else
0x7e9000007ce000007da000007ce000007ca000007e2000007ce000007e5000007ce000007d6000007e2000007c6000007da000007ce000007d9000007ce000007ca000007d2000007ce000007d6000007ce000007d5000007d2000007c6000007ca000007e2000007ca000007d2000007ca000006ce000007e2000007c6000007d2000007c6000006ce000007c6181907a1e4761d4729c6181e73984004e490047915003e294047896001d61c007386013c71801b1a6012c650172f0505cba10175f0505d7a000007400001cc00007200001c40000670000198000065000016000005700000cd8000)) else
(if j < 4 then
0x367 else
(if j < 5 then
0x367 else
0x367)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_3007 : Branch 3 0x1e02e0300300300000000000000000 0x7ffbffde7efff7ffbffdfdefdf7ffbffdffe :=
  checkedBranch _ _ _ t3_3007 r3_3007 (by decide +kernel)

def t3_3338 (j : ℕ) : ℕ :=
(if j < 2 then
(if j < 1 then
0x28c664d622544888cdc94009034c9fa3846e8d91a9943262f01295e04a874c2009272024c800901400864802190becea2334647440e82c0ba0701781c0580e00e01c038009138c944c320128db2bc0881101f03e07c240480901742e85d1c6664d622544888d1122144087d0f15f04407c0f81f0901202405d0ba17471199358895122234448851021f43c500110e045a2341295e48a0881101f03e07c240480901742e85d1b4664d622544888d1122144087d0f15f372500110e045a9101295e04a874c2009272024c800901400864802190be9212414800701781c0580700c23f0ba0701781c0580700c01c07e2cc2e81c05e0701601c0300701f81c02aa100e01c038009138c944c3201102204407c0f81f0901202405d0ba1746c199358895122234448851021f43c57c3e0252bc0950e8250480249c80932002405002192008642f943886d0d01c05e3dc1601c0303dc1f81c02a07009a195f0bdc0600b else
0x2ce664d622544888d1122144087d0f14004438116940044380111cd488094af1cb4b20249c80932002405002192008643004ae9592a81c05e3dc1601c0309517f85d0380700e00244e325130c804a0941102206207c6d8d10901202405d0ba174b31993588951222344407c68a204a499532014042648c88251b65781102203e07c240480901742e85d2c8664d622544888d1122144007c240480901742e85d2c6664d622544888d1122128007c68a4e4a49452802203e07c240480901742e85d2c2664d622544888d112214406e4a001f1a29381d1942800887022d236094af2614c00249c80932002405002192008642fe2b2bf57e1561ee0b07f81c0581000a03f028054918f72061740e01c038009138c944c320128db2bc0881102203e07c0f8480901742e85d290664d622544888c2405d0ba174a39993588951214009034c9fa3b36e6d91d1c037e4941295e4720881102203e07c0f8480901742e85d) else
(if j < 3 then
0x452901848f70583fc0e81c05e0681c0f707e1740e01c038009138c944c320128250440880f81f03e0c4240db1a61742e85d2f8664d622509034d11a3b2c04f9292654c80886d8e003e07c0f8480901742e85d2f6664d622544888c2405d0ba174bd1993588951214009034c9fa3b36e6d91d0221c06fc9530860e0946d95e0440880f81f03e1202405d0ba174bc999358895122230901742e85d2f0664d6225448500240d327e8ecdb9b6474700df82203e07c0f8480901742e85d2ee664d622544888cdc94009034c9fa3846e8d91a9942800887022d236094af3065c00249c8093200240500219200864305608c0d8130103a0b07f81c0581000e01c038009138c944c3201282504436c7001f03e07c240480901742e85d2d2664d622544888d1122144087c110e02be07c0f81f0901202405d0ba174b4199358895122234448851021f044380111cd0f8969228251b65781101f03e07c240480901742e85d else
0x11f02804c7b90323e0500991f02804d8730d0ba0700e00244e325130c804a0941102204407c0f81f0901202405d0ba1746d999358895122234448851021f43c57c3e27b4f46e41102204407c0f81f0901202405d0ba174f0999358895122234448851021f43c57c3e0252bc9e872809272024c800901400864802190c313fa7e038009138c944c320128250440881101f03e07c240480901742e85d3c0664d622544888d1122144087d0f15f0f89ed3d0251b6578a00252bc9e53e809272024c800901400864802190c2cfb00244e325130c804a0941102204407c0f81f0901202405d0ba174be999358895122234448851021f43c57c3e27b4f46e4a00252bc9e53c009272024c800901400864802190c280e276))

def r3_3338 (j : ℕ) : ℕ :=
(if j < 11 then
(if j < 5 then
(if j < 2 then
(if j < 1 then
0x1fc108311f005010fd05043f21010fc44004f090043c14050ec14143a84050e910013a24010e858147984043e510017924011e45410f8c5005e294047894004e190043854043e0dc007386001b610005f050017a01f91e440047890041e100001d000007300001c8000071000019c00006600001900000630000164000058000015e6000 else
0x7e8111a07a014038f81410fc84038f110013c24010f054143a86051e61410f8c5005e29404789405cdc01ed3386001b601ed1f050017a100e1e440047890041e100001d000007300001c8000071000019c00006600001900000630000164000058000012dd000) else
(if j < 3 then
0x7e4111a079014006f81001bd04006f110013c24010f054007a86001e61401b8c5005e294143894001dc1c00f386001b610005f050017a10019e440047890041e100001d000007300001c8000071000019c00006600001900000630000164000058000012dd000 else
(if j < 4 then
0x1001be04006f41410fc84004f11001bc2401cf05400ba86002e6140178c5006e294077894002dc1c00f386002b610009f050027a10011e440067890071e100001d000007300001c8000071000019c00006600001900000630000164000058000012de000 else
0x7e8410c87a015043f210143b05050ea18147984050e510013924010e45410f8c5003e29403f8907e4dc1c007384050cd10013324010cc58006d840697c01f91e800001d000007300001c8000071000019c0000660000190000063000016400005800000cdd000))) else
(if j < 8 then
(if j < 6 then
0x10013d05003f210013b05003ea1804f984004e510013924011e45400f8c5003e29410f894001dc1c007384004cd10013324012cc58006d840017c1400de800001d000007300001c8000071000019c0000660000190000063000016400005800000cde000 else
(if j < 7 then
0x7cc410c873014004f41400fc84004ec1400fa84004e51001392401de45400f8c5003e29410f894002dc1c00b384004cd1001332401ecc5800ad840027c1400de800001d000007300001c8000071000019c0000660000190000063000016400005800000cdd000 else
0x2e7)) else
(if j < 9 then
0x2e7 else
(if j < 10 then
0x2e7 else
0x2e7)))) else
(if j < 17 then
(if j < 14 then
(if j < 12 then
0x7f0000007d2000007f0000007d2000007b2000007f0000007f0000007f0000007f0420a47c0f23c434006f41401bc86013f110017c24010f058007984001dc14007684013d910173624010d85c00f386001b610005f050017a10041e100001d000007300001c8000071000019c0000660000190000063000016400004c000012db000 else
(if j < 13 then
0x7f0000007ea000007e600000772000007ea000007e8000007ae000007aa000007e6000007ae000007e4000007a600000772000007aa000007a6000007e2420a47c1e8791e2110013c24010f05814798405cdc1417368405cd910013624010d841d7338075cb610005f050017a01f91e440047890041e100001d000007300001c8000071000019c0000660000190000063000016400004c000012da000 else
0x7f0420a47c016007f41801fc84004f11801fc2401cf05800b984002dc1400b684004d91001f62401cd860017386002b610009f050027a10011e440217890071e100001d000007300001c8000071000019c0000660000190000063000016400004c000012dd000)) else
(if j < 15 then
0x1f4d042a1d805804fd05006f218007986006e510017924010e45004f705006da1c013384013cd10173324010cc58006d840697c14019e800001d000007300001c8000071000019c0000660000190000063000016400004c00000cda000 else
(if j < 16 then
0x1f4d042a1d8050013d05003f21804f986013e510017924011e450007705003da1c007384013cd10173324012cc58006d840017c1400de800001d000007300001c8000071000019c0000660000190000063000016400004c00000cda000 else
0x4004f41400fc84002ec1800b984005e51801b92401de45000b705003da1c01338405ccd1000b32401fcc5800ad840027c1400de800001d000007300001c8000071000019c0000660000190000063000016400004c00000cdb000))) else
(if j < 20 then
(if j < 18 then
0x4004f41400fc84001ec1804b984004e510013924011e450013705003da1c04f384004cd10013324012cc41d72d840017c1400de800001d000007300001c8000071000019c0000660000190000063000016400004c00000cdb000 else
(if j < 19 then
0x4004f41400fc84002ec1800b984004e51001392401de45000b705003da1c087384004cd1000b32401ecc5800ad840027c1400de800001d000007300001c8000071000019c0000660000190000063000016400004c00000cdb000 else
0x401cf41406fc84002ec1800b984005e51001b92401ce45000b70501bda1c01f384006cd1000b32401ccc5800ad840027c1406de800001d000007300001c8000071000019c0000660000190000063000016400004c00000cdb000)) else
(if j < 21 then
0x2e7 else
(if j < 22 then
0x2e7 else
0x2e7)))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_3338 : Branch 3 0x1e02d8300300200100100000000000 0x7ffbffde7edff7ffbfedfdefdf7ffbffdffe :=
  checkedBranch _ _ _ t3_3338 r3_3338 (by decide +kernel)

def t3_4308 (_j : ℕ) : ℕ :=
0xc

def r3_4308 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_4308 : Branch 3 0x1e02d0340380200100000000000000 0x7ffbffde7ed7f7ffbfedfdefcf7ffbffdffe :=
  checkedBranch _ _ _ t3_4308 r3_4308 (by decide +kernel)

def t3_4311 (j : ℕ) : ℕ :=
(if j < 1 then
0x280fca91510ba0700e01c00489c64a261900246d9390440881101f03e07c240480ba1742e9473326b112a244461202e85d0ba518cc9ac44a890a00481a64fd1d9b736c8e8e01bf24a094af02543a09412009272c4c1102204407c0f81f0901202e85d0ba38ccc9ac44a891119b92801206993f4708dd1b23532864c5e0252bc0950e8250480249c8093209dc010c90043218924c4969298881c03807001227192898640091b64e41102204407c0f8480901202e85d0ba388cc9ac44a89111a224428800f8480901202e85d0ba368cc9ac44a89111a224425000f8d149c94928a5017a094af02543a09412009272c401102204407c0f8480901202e85d0ba360cc9ac44a89111a22442880dc94003e3452703a32864c5e0252bc0950e8250480249c8093209dc010c90043217d2424829000e02f3a01740e02f0380b01c02007e1740e02f0380b00e0180380fc5985d0380bc0e02c0380600e03f0380554230f else
0x5d03a0b02e85d0380bc0d0380400fc2e81d0581740e02c0801740e02f0380b00e0180a61c42e81d0581743902c0800800e02c0380602b05d0380b00e018)

def r3_4311 (j : ℕ) : ℕ :=
(if j < 3 then
(if j < 1 then
0x7d82115076014037f81410fc85050ea100dfa44004e890043a16051e61410f8c5005e294047897001ce10172f007d4b601f51f050017a100dde440047890041e100001d000007300001c8000071000019c0000660000190000059000016000005700000fdd000 else
(if j < 2 then
0x7d42115075014005f814007c84005ec10017a44004e890043a16003e6140178c5005e29410f897001ce10006f06003b610005f050017a10015e440047890041e100001d000007300001c8000071000019c0000660000190000059000016000005700000fdd000 else
0x10017e05002f210017b05050ea10013a44005e890073a16003e6140178c5005e29407b897002ce1000af06003b610009f050027a10011e440057890071e100001d000007300001c8000071000019c0000660000190000059000016000005700000fde000)) else
(if j < 4 then
0x7d8410c876014043f41410fc85050ea18147984043e510013924010e45410f8c5003e29403f897001ce01f92f06001b61010ed44004b490042d1405d7c01f91e800001d000007300001c8000071000019c0000660000190000059000016000005700000cdd000 else
(if j < 5 then
0x10013d05003f210013b05003ea18147984004e510013924011e45400f8c5003e29410f897001ce10006f06001b610012d44004b490046d140017c1400de800001d000007300001c8000071000019c0000660000190000059000016000005700000cde000 else
0x7cc410c873014004f41400fc84004ec1400fa84004e51001392401de45400f8c5003e29410f897002ce1000af06002b610012d44004b490076d140027c1400de800001d000007300001c8000071000019c0000660000190000059000016000005700000cdd000)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_4311 : Branch 3 0x1e02d0330300280180000000000000 0x7ffbffde7ed7f3ff3fedfdefcf7ffbffdffe :=
  checkedBranch _ _ _ t3_4311 r3_4311 (by decide +kernel)

def t3_4612 (j : ℕ) : ℕ :=
(if j < 2 then
(if j < 1 then
0x44007c240480901742e85d2c2664d622544888d1122128007c68a4e4a4944a00221c08b4500252bc9881102203e07c240480901742e85d290664d622544888d1122144007c240480901742e85d28e664d622544888d1122128007c68a4e4a49452802203e07c240480901742e85d28c664d622544888d112214406e4a001f1a29381d1942800887022d236094af02543a0f4049396380946d95e0440880f81f0901202405d0ba17471999358895122234448851001f0901202405d0ba1747119935889512223444884a001f1a2939292514a00880f81f0901202405d0ba1746d19935889512223444885101b928007c68a4e074650a00221c08b48d8252bc9841102203e07c240480901742e85d1b0664d622544888d112214406e4a001f1a29381d1943266e4a00221c08b5220252bc0950ea590124e40499063600864802190c698cb1862e07017b161fe070160400460701601c0301598a92e02805496b14 else
0x372500240d327e8e11ba3646a0887002239a2f19430604a36caf02203e07c0f8480901742e85d2f2664d622544888cdc94009034c9fa3846e8d91a9942800887022d2800887002239a9101295e37a3f404939012641938021920086432664ac9191b2203a0b07f81c05810190b2025c0500a92d25c08c0e01c038009138c944c320048db2720941102206207c240480901742e85d2f0664d622544888d112210901202405d0ba174bb9993588951222344407c68a2063eaf15d82203e07c240480901742e85d2d2664d622544888d112214406e4240480901742e85d2d0664d622544888d1101f1a28810fa9103e07c240480901742e85d2ce664d622544888d1122144007c240480901742e85d2cc664d622544888d1122128007c68a4e4a40887025063cc741102206207c240480901742e85d2c8664d622544888d1122128007c68a4e4a49953202203e07c240480901742e85d2c6664d622544888d11221) else
(if j < 3 then
0x901742e85d65e664d6225448500240d327e8ecb013e4a40887026403e07c0f8480901742e85d65c664d622544888c2405d0ba175969993588951214009034c9fa3b36e6d91d0221c0088e6925658cac1282203e07c0f8480901742e85d58a664d622544888cdc85d0ba17540999358894240d3446888708d054633c0f81f03e1202405d0ba174f1999358895122230901742e85d3c4664d6225448500240d327e8ecdb9b6474088701bf03e07c0f8480901742e85d3c2664d622544888cdc94009034c9fa3846e8d91a8221c0088e68bc5440880f81f03e1202405d0ba174f0199358895122230901742e85d2fa664d6225448500240d327e8ecdb9b6474700a00221c08b4a00221c0088e6a4404a57927b2a0124e59482504a0886d8e003e07c0f8480901742e85d2f8664d622544888c2405d0ba174bd9993588951214009034c9fa3b36e6d91d0221c06fc0f81f03e1202405d0ba174bd19935889512223 else
0x12e0ba0741605d0ba0701781a0701740e01c038009138c944c320048db2720941282203e07c0f8310901742e85d66a664d62254481742e85d668664d622509034d11b33664cc59816203e07c0f831))

def r3_4612 (j : ℕ) : ℕ :=
(if j < 16 then
(if j < 8 then
(if j < 4 then
(if j < 2 then
(if j < 1 then
0x7f0000007d6000007d6000007d2000007d6000007c6000007d6000007e2000007d6000007d6000007ca000007d2000007d2000007e2000007d2000007d2211507c1e4760f211814798505cda01eb338405cbc01f52d807d47c01eb1e840047890041e100001d000007300001c8000071000019c0000660000190000059000015c00004c00000fd4000 else
0x7e8000007e8000007e8000007f0404545b0f809401be05006f21001bb06006e614007687004ce10172f050017a14019e440047890041e100001d000007300001c8000071000019c0000660000190000059000015c00004c00000fd6000) else
(if j < 3 then
0x10017e05005f210017b06003e61404f687013ce10006f06003b610005f007ac7a10015e440047890041e100001d000007300001c8000071000019c0000660000190000059000015c00004c00000fd8000 else
0x10017e05002f21000bb06003e61400b687004ce1000af06003b610009f050027a10011e440057890071e100001d000007300001c8000071000019c0000660000190000059000015c00004c00000fd8000)) else
(if j < 6 then
(if j < 5 then
0x1401be05006f21001bb06006e614007687004ce10052f06014b601f51f050017a14019e440047890041e100001d000007300001c8000071000019c0000660000190000059000015c00004c00000fd8000 else
0x7d4000007d4000007d4000007f0404a8670f4090017e05005f210017b06003e614173684001bc1800ed840017c10015e440047890041e100001d000007300001c8000071000019c0000660000190000059000015c00004c00000fd6000) else
(if j < 7 then
0x10017e05002f21000bb06003e61400b687004ce1000af06003b610009f050027a10011e440057890071e100001d000007300001c8000071000019c0000660000190000059000015c00004c00000fd8000 else
0x10017e05001f210007b06003e614007687004ce10006f06003b610005f050017a10015e440047890041e100001d000007300001c8000071000019c0000660000190000059000015c00004c00000fd8000))) else
(if j < 12 then
(if j < 10 then
(if j < 9 then
0x6d5211503d014005f814017c84005ec1800f98505cda1c087384002bc1800ed840027c10011e440057890071e100001d000007300001c8000071000019c0000660000190000059000015c00004c00000fd7000 else
0x6e9211503e015006f81401bc84006ec1801b985002da1c01338405cbc18086d850027a10011e450067890071e100001d000007300001c8000071000019c0000660000190000059000015c00004c00000fd7000) else
(if j < 11 then
0x7f0000007ba00000776000007ba000007d4201008540000077620100854000007e8402547c19c5b035001f210007b06051e614007684001bc10005f050017a01f91e440047890041e100001d000007300001c8000071000019c0000660000190000059000015c00004c00000fd5000 else
0x7e8402545b01501ef81400bc84002ec18147985002da1c073384002bc10009f050027a10011e440217890071e100001d000007300001c8000071000019c0000660000190000059000015c00004c00000fd7000)) else
(if j < 14 then
(if j < 13 then
0x1001fe05001f210007b0600fe614007687004ce10006f0600fb610005f050017a1001de440047890041e100001d000007300001c8000071000019c0000660000190000059000015c00004c00000fd8000 else
0x10047e0500ef21003bb0600fe61403b68701cce1003af0600fb610039f0500e7a10041e4401c7890045e100001d000007300001c8000071000019c0000660000190000059000015c00004c00000fd8000) else
(if j < 15 then
0x1001fe05002f21000bb0601be61400b687004ce1000af0601bb610009f050027a10011e440077890071e100001d000007300001c8000071000019c0000660000190000059000015c00004c00000fd8000 else
0x7d4404a86701401df81403bc8400eec1806f98500eda1003af0601bb610039f0500e7a10041e4401c7894085e100001d000007300001c8000071000019c0000660000190000059000015c00004c00000fd7000)))) else
(if j < 24 then
(if j < 20 then
(if j < 18 then
(if j < 17 then
0x7e8000007f0000007f0000007f02022c5e0f409804fd06013f218007984013dc1404f688011ce18006d86013b510016d24010b450145f000001d000007300001c8000071000019c0000660000190000059000013000004b00000cd6000 else
0x7e8000007ae000007ae000007aa000007ae000007a6000007ae000007e2000007ae000007ae000007b2000007aa000007aa000007e2000007aa000007aa410a87a1e46e16a11814798505cda01d733807e4bc01d72d84004b490042d140517c01f91e800001d000007300001c8000071000019c0000660000190000059000013000004b00000cd4000) else
(if j < 19 then
0x10013d05003f21804b984004dc1400f68700fce10006f0075cb610012d44004b490046d140017c1400de800001d000007300001c8000071000019c0000660000190000059000013000004b00000cd8000 else
0x10013d05003f21800b984002dc1400f688005ce1000af06002b610012d44004b490076d140027c1400de800001d000007300001c8000071000019c0000660000190000059000013000004b00000cd8000)) else
(if j < 22 then
(if j < 21 then
0x7f02022c3d016013f414017c86001e61000770505cda20047384001bc18006d84014b510016d24011b450005f000001d000007300001c8000071000019c0000660000190000059000013000004b00000cd7000 else
0x7e8000007d9000006ed000007d9000007ac2008082c000006ed2008082c000007f02022c7a19c3d035005f21800b984002dc14173684002bc1800ad84005b501f4ad2401db450009f000001d000007300001c8000071000019c0000660000190000059000013000004b00000cd5000) else
(if j < 23 then
0x772410a85e016007f414053c86001e61001f705007da20017386001b61801ed44004b490046d140517c14051e800001d000007300001c8000071000019c0000660000190000059000013000004b00000cd7000 else
0x10013d05003f218007984001dc1400f68700fce10006f06001b610012d44004b490046d140017c1400de800001d000007300001c8000071000019c0000660000190000059000013000004b00000cd8000))) else
(if j < 28 then
(if j < 26 then
(if j < 25 then
0x7ac000007ac000007ac000007e8410a86716c090013d05003f218147984004dc1400f684002bc10012d44004b490076d140027c1400de800001d000007300001c8000071000019c0000660000190000059000013000004b00000cd6000 else
0x1001bd0500ff218007984001dc1403f687003ce10006f06001b61001ad44005b490046d140017c1403de800001d000007300001c8000071000019c0000660000190000059000013000004b00000cd8000) else
(if j < 27 then
0x7ac410a867014010f41403fc8600ee61003b70500fda1003af0600eb610046d4401db498052d1400e7c1403de800001d000007300001c8000071000019c0000660000190000059000013000004b00000cd7000 else
0x72e410a85b014004f41400fc86051e610013705003da20053384001bc10012d44004b490046d140017c1400de800001d000007300001c8000071000019c0000660000190000059000013000004b00000cd7000)) else
(if j < 30 then
(if j < 29 then
0x10013d05003f21800b984002dc1400f68701bce1000af06002b610012d44004b490076d140027c1400de800001d000007300001c8000071000019c0000660000190000059000013000004b00000cd8000 else
0x1801fd06007f21800b984007dc1401f688005ce01f8af06002b610012d46007b490072d140217c14085e800001d000007300001c8000071000019c0000660000190000059000013000004b00000cd8000) else
(if j < 31 then
0x1001bd0501bf21800b984002dc1406f687003ce1000af06002b610016d44006b490072d140027c1406de800001d000007300001c8000071000019c0000660000190000059000013000004b00000cd8000 else
0x10073d0501bf21803b98400edc1406f688011ce1003af0600eb610046d4401cb490052d1400e7c1406de800001d000007300001c8000071000019c0000660000190000059000013000004b00000cd8000)))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_4612 : Branch 3 0x1e02d0320300280100000000000000 0x7ffbffde7ed7f2ff3fedfd6fcf7ffbffdffe :=
  checkedBranch _ _ _ t3_4612 r3_4612 (by decide +kernel)

def t3_5437 (_j : ℕ) : ℕ :=
0x11f02804c1190323e0500991f02804d8730d

def r3_5437 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_5437 : Branch 3 0x1e02d0300300200100000000000000 0x7ffbffde7ed7f1ff3fe5fdefcf7ffbffdffe :=
  checkedBranch _ _ _ t3_5437 r3_5437 (by decide +kernel)

def t3_5451 (_j : ℕ) : ℕ :=
0xf7

def r3_5451 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_5451 : Branch 3 0x1e02c8300300200000100000000000 0x7ffbffde7ecff7ffbfedfcefdf7ffbffdffe :=
  checkedBranch _ _ _ t3_5451 r3_5451 (by decide +kernel)

def t3_5453 (_j : ℕ) : ℕ :=
0xc

def r3_5453 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_5453 : Branch 3 0x1e02c0340380200000000000000000 0x7ffbffde7ec7f7ffbfedfcefcf7ffbffdffe :=
  checkedBranch _ _ _ t3_5453 r3_5453 (by decide +kernel)

def t3_5456 (j : ℕ) : ℕ :=
(if j < 2 then
(if j < 1 then
0x901202405d0ba174a39993588951222344407c6881f3fa87d28a5017a094af02543a094123446200246d9390440881101f0901202405d0ba174a319935889512223444884a001f1a2938a001f1a207cfe83a4de9b88d8252bc0950e8250480249c8ca56c00864802190c012ba564aa07017b436843dc1f900040070178f70580700c0531661740e01c038009138c944c3200480904408818872036d05a00221b63800f81f0901202405d0ba1747199935889512223444885100720360887015f11a094af02543a094121bc59a0246d9390440880f81f0901202405d0ba17471199358895122234448851001f0901202405d0ba1746d19935889512223444884a001f1a2939292514a00880f81f0901202405d0ba1746c19935889512223444885101b928007c68a4e074650a00221c08b48d8252bc0950e8250480249cb3f67c00864802190cf59e33b674ce43902c0e40607b83f2001c80c01c07ece19bb36 else
0x6b2009138c944c320048090440881101f03e07c240480901742e85d2d2664d622544888d1122144087d0f15f0f8094af02543a094123586ae0246d939280094af02543a09412009272d5978802192008643550389d9aa3536a43dc1605d0380700e00244e325130c80120241102204407c0f83109036c6985d0ba174b4199358894240d34468ecb013e03e36c688480901742e85d2ce664d622544888c2405d0ba174b31993588951214009034c9fa3b03e344db31f28a511a88252bc0950e825048d41a78091b64e41102204407c0f8480901742e85d2c8664d622544888c2405d0ba174b19993588951214009034c9fa3b36e6d80f8480901742e85d2c2664d622544888cdc94009034c9fa3846e5000f8d149c9c1a734d698094af02543a09412009272d2da500219200864349690d1da33450380700e00244e325130c80120241102204407c6d8d10901202405d0ba174a41993588951222344407c68a20) else
(if j < 3 then
0x2f4664d6225448500240d327e8ecdb94003e3452714003e3440f9fd074945280bd04a579278220440880f8480901742e85d2f2664d622544888cdc94009034c9fa3846e5000f8d149c5000f8d103e7f41d0cf19c2981295e04a87572809272d95b2002192008643636c4d85b035f6bcd741003f2004082e81c05e070160380a62cc810720304083901845e400390180280fd9c0770ba0700e00244e325130c80120241102204407c0f81f0901202405d0ba1746d999358895122234448851021f43c57c3e0252bc0950e825048d61ab8091b64e41102204407c0f81f0901202405d0ba174bc199358895122234448851021f43c57c3e0252bc0950e8250480249cb575ec00864802190d71adb5a038009138c944c320048090440881101f03e07c240480901742e85d2ee664d622544888d1122144087d0f15f0f8094af02543a094123586ae0246d939280094af02543a09412009272d597880219200864355 else
(if j < 4 then
0x12024128db2bc0881102203e0c42405d0ba1759a9993588951205d0ba1759a199358894240d3446ccd990310901742e85d65e664d6225448500240d327e8ec0f8d127c1202405d0ba17597199358895122230901742e85d65a664d6225448500240d327e8ec0f8d103e7f51d36a6d23741295e6d00881102203e36c688480901742e85d58a664d622544888c2405d0ba175409993588951214009034c9fa3b03e344db0480901742e85d3c6664d622544888cdc94009034c9fa3803e3440f9fd46ad39a6b4c04a57812a1d6ced99470091b64e4128220440880f8480901742e85d3c4664d622544888cdc85d0ba174f0999358894240d3446888708480901742e85d3c0664d622544888c2405d0ba174be9993588951214009034c9fa3b03e344db0480901742e85d2f8664d622544888cdc94009034c9fa3803e3440f9fd46aac157aae55a0881102203e1202405d0ba174bd999358895122230901742e85d else
0x4082e85d0380700e00244e325130c8)))

def r3_5456 (j : ℕ) : ℕ :=
(if j < 16 then
(if j < 8 then
(if j < 4 then
(if j < 2 then
(if j < 1 then
0x367 else
0x367) else
(if j < 3 then
0x367 else
0x367)) else
(if j < 6 then
(if j < 5 then
0x7f0000007e2000007f0000007e200000772000007f0000007f0000007f0000007f0420547c0f23c434005ec14017a87014e91001ba24010e85800f987001ce10006f05001ba10052e4405cb890042e16003b610005f050017a10041e100001d000007300001c8000071000019c0000660000164000058000015c00004000000fdb000 else
0x7f0000007da000007d6000007b2000007da000007d80000075e0000075a000007d60000075e000007d400000756000007b20000075a00000756000007d2420547c1d8751d2110013a24010e8581479806bcce10172f0505cba10172e44004b890042e106bcb610005f050017a01f91e440047890041e100001d000007300001c8000071000019c0000660000164000058000015c00004000000fda000) else
(if j < 7 then
0x7f0420547c017008ec1c023a84004e91c023a2401ce858147987002ce1000af05002ba10012e44008b890072e19006b610009f050027a10011e440217890071e100001d000007300001c8000071000019c0000660000164000058000015c00004000000fdd000 else
0x1f8d04161e805c053b05005ea18013986006e51001b924010e45c007384014bc14016e86004b610052d4405cb490042d1405d7c14015e800001d000007300001c8000071000019c0000660000164000058000015c00004000000cda000))) else
(if j < 12 then
(if j < 10 then
(if j < 9 then
0x1f8d04161e8050013b05003ea18013986051e51001b924011e45c007384001bc1400ee86001b610052d4405cb490046d140017c1400de800001d000007300001c8000071000019c0000660000164000058000015c00004000000cda000 else
0x4002f410013b05003ea18013984006e51801b92401ee45c00b384002bc1400ee86004b610172d44002b490082d140027c1400de800001d000007300001c8000071000019c0000660000164000058000015c00004000000cdb000) else
(if j < 11 then
0x4001f410013b05003ea1804b984004e510013924011e441af3384004bc1400ee86014b610012d44004b490046d140017c1400de800001d000007300001c8000071000019c0000660000164000058000015c00004000000cdb000 else
0x4002f410013b05003ea1c00b984004e51001392401de45c00b384002bc1400ee86021b610012d44002b490076d140027c1400de800001d000007300001c8000071000019c0000660000164000058000015c00004000000cdb000)) else
(if j < 14 then
(if j < 13 then
0x4002f410073b0501bea1801b984005e51001792401ce45c00b384002bc1406ee86008b610016d44002b490072d140027c1406de800001d000007300001c8000071000019c0000660000164000058000015c00004000000cdb000 else
0x367) else
(if j < 15 then
0x367 else
0x367)))) else
(if j < 24 then
(if j < 20 then
(if j < 18 then
(if j < 17 then
0x7d8000007f0000007f0000007f01021c6e0f409c053b07014ea1801b987001ce1c053344006cc90043314014bc14052e89012b610115f000001d000007300001c8000071000019c0000660000164000058000010000003f00000cd6000 else
0x7f01021c3d017014ec1401ba86006e610007707001ce1004f344006cc9004b314001bc14172e89012b610005f000001d000007300001c8000071000019c0000660000164000058000010000003f00000cd7000) else
(if j < 19 then
0x7d8000007e9000006dd000007e90000075c2004081c000006dd2004081c000007f01021c7616c3d035006ea1801b984002dc1c00b384006cd01ecb32401ecc5000af0505cba10009f000001d000007300001c8000071000019c0000660000164000058000010000003f00000cd5000 else
0x7b2410586e017014ec1401fa86051e61c007387007cd1001b324010cc50052f05007ba2404ad840457c1401de800001d000007300001c8000071000019c0000660000164000058000010000003f00000cd7000)) else
(if j < 22 then
(if j < 21 then
0x10013b05003ea1803f984001dc1c007384011cd1001b324011cc50006f05003ba1803ed840017c1400de800001d000007300001c8000071000019c0000660000164000058000010000003f00000cd8000 else
0x75c410585b014004ec1400fa86051e61000b707002ce1001b347007cc9007b314002bc1400ee840027c1400de800001d000007300001c8000071000019c0000660000164000058000010000003f00000cd7000) else
(if j < 23 then
0x10017b0500fea1800f984001dc1c007384010cd1001b324010cc50006f0500fba1800ed840017c1403de800001d000007300001c8000071000019c0000660000164000058000010000003f00000cd8000 else
0x7d80000075c0000075c0000075c410586716c090043b0500fea1814798400edc1004334401ecc90043314010bc1403ee8400e7c1403de800001d000007300001c8000071000019c0000660000164000058000010000003f00000cd6000))) else
(if j < 28 then
(if j < 26 then
(if j < 25 then
0x7d80000075e0000075a0000075e0000075e00000756000007d20000075e0000075a000007d20000075a0000075a0000075e0000075e0000075a0000077241058761d4669781181479807e4dc01af3384004cc9004331505cba01af2d840457c01f91e800001d000007300001c8000071000019c0000660000164000058000010000003f00000cd4000 else
0x10013b05003ea1803f984001dc01af3384004cd10013324011cc50012f05003ba1803ed840017c1400de800001d000007300001c8000071000019c0000660000164000058000010000003f00000cd8000) else
(if j < 27 then
0x10013b05003ea18147984002dc1c00b384004cd1001332401ecc5000af05003ba2401ad840027c1400de800001d000007300001c8000071000019c0000660000164000058000010000003f00000cd8000 else
0x71e4105867014004ec1400fa86051e610007704004cd10013324012cc50012f05003ba2404ed840017c1400de800001d000007300001c8000071000019c0000660000164000058000010000003f00000cd7000)) else
(if j < 30 then
(if j < 29 then
0x10013b05003ea1806f984002dc1c00b384004cd1001332401dcc5000af05003ba1806ed840027c1400de800001d000007300001c8000071000019c0000660000164000058000010000003f00000cd8000 else
0x1c023b07008ea181479807e2dc1c00b384004cd1c02332401ccc50022f05008ba2401ad840217c14085e800001d000007300001c8000071000019c0000660000164000058000010000003f00000cd8000) else
(if j < 31 then
0x10017b0501bea1800f984002dc1c00b384005cd1001732401ccc5000af0501bba1800ed840027c1406de800001d000007300001c8000071000019c0000660000164000058000010000003f00000cd8000 else
0x10073b0501bea1814798400edc1c03b384012cd10073324013cc5003af0501bba2404ad8400e7c1406de800001d000007300001c8000071000019c0000660000164000058000010000003f00000cd8000)))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_5456 : Branch 3 0x1e02c0330300280080000000000000 0x7ffbffde7ec7f3ff3fedfcefcf7ffbffdffe :=
  checkedBranch _ _ _ t3_5456 r3_5456 (by decide +kernel)

def t3_6491 (j : ℕ) : ℕ :=
(if j < 2 then
(if j < 1 then
0x44a89111a224428810fa1e2800887022d2800887002239a910e61cb04a0880f81f03e120240480ba1742e9463326b112a2444688910a2043e878a00221c08b4a00221c0088e6a443985001295e4f2964049395bcdd8010c9004321bab7400489c64a261900240482504a0886d8e003e07c0f8480901202e85d0ba38ccc9ac44a89111a224428810f8221c057c0f81f03e120240480ba1742e8e23326b112a2444688910a2043e0887002239a1f12d24504a36caf02203e07c0f8480901202e85d0ba368cc9ac44a89111a224428810fa1e2800887022d2800887002239a9101295e396965b9b7201236c9c82504a0880f81f03e120240480ba1742e8d83326b112a2444688910a2043e878a00221c08b4a00221c0088e6a4439872c129b92800887022d372088e68546e25001295e4f214804939270dc0010c9004321b781c4eca2db736d1ee0b07f81d0380bc0d0386d8dac240720300501f81402a91c7b903 else
0x43e0887002239a1f01295e5c2df0ba17301236c9c82504a0880f81f03e120240480ba1742e9683326b112a2444688910a2043e8780f81f03e120240480ba1742e9673326b112a2444688910a2043e0887015f03e07c0f8480901202e85d0ba598cc9ac44a89111a224428810f8221c0088e687c51eb84129b903e07c0f8480901202e85d0ba590cc9ac44a89111a224428810f8221c057cdc82239a150c902203e07c0f8480901202e85d0ba58ccc9ac44a89111a224428810fa1e2800887022d2800887002239a9101295e396d9c0493953ea78010c9004321bdb7a6f207001227192898640090120941283103e07c0f8480901202e85d0ba584cc9ac44a89111a224428810f8221c0088e687c4f69e8128db2bc0880f81f03e120240480ba1742e9483326b112a2444688910a2043e878a00221c08b4a00221c0088e6a4404a578e5a596f0ddc048db2720941282203e07c0f8480901202e85d0ba51ccc9ac) else
(if j < 3 then
0xba5f0cc9ac44a89111a2203e345100480901202e85d0ba5eccc9ac44a89111a2203e3440f9fd43e945280bd70c93c128db2bc0881102203e120240480ba1742e97a3326b112a244468891094003e3452714003e3440f9fd0749bd3711b04a578e5a5970ab50048db272094128220440880f8480901202e85d0ba5e4cc9ac44a89111a224425000f8d149c5000f8d103e7f41d26f4dc46ce61cb04a088110223725000f8d149c6e40f9fd0bee11c183c7045001295e4f2e0404939700a00010c9004321b781c4eca2db737f6fcdf47b83f2001740e01c00489c64a261900240482504a0c40f81f03e120240480ba1742e8db3326b112a2444688910a2043e0887002239a1f13da7a04a36caf02203e07c0f8480901202e85d0ba5e0cc9ac44a89111a224428810fa1e03e07c0f8480901202e85d0ba5dccc9ac44a89111a224428810f8221c057c0f81f03e120240480ba1742e9693326b112a2444688910a20 else
(if j < 4 then
0x44088dc8480901202e85d0baa04cc9ac44a89111a2203e345101b903e7f42fa654c8234c90220440880f8480901202e85d0ba78ccc9ac44a89111a224425000f8d149c5000f8d103e7f41d26f4dc46c1295e396d9c04939556aa8010c9004321c4b8870e070012271928986400901209412822044088188480901202e85d0ba788cc9ac44a89111a2203e3440f9fd43e878af87c4f69e8128db2bc0881102203e120240480ba1742e9e13326b112a244468891094003e3452714003e3440f9fd0749bd3711b04a578e5a596f0ddc048db272094128220440880f8480901202e85d0ba780cc9ac44a89111a224425000f8d149c5000f8d103e7f41d26f4dc46ce61cb04a0881102203e120240480ba1742e97d3326b112a244468891094003e3452714003e3440f9fd0749bd3711b3985001295e4f2964049395bcdd8010c9004321bab7400489c64a261900240482504a0881102203e36c688480901202e85d else
0x480ba1740e01c00489c64a261900240482504a08811022062120240480ba1742e8db3326b112a244468880f8d103e7f50fa1e2be1f13da7a04a36caf0220440880f8480901202e85d0bacd4cc9ac44a89111a22442120240480ba1742eb343326b112a244468880f8d1440120240480ba1742eb2f3326b112a244468880f8d103e7f50fb8c716e281295e2849b5b9b7201236c9c82504a0881102203e120240480ba1742eb2e3326b112a24446889108480901202e85d0bacb4cc9ac44a89111a2203e345100480901202e85d0bab14cc9ac44a89111a2203e3440f9fd43ee31c5b8a28650812822)))

def r3_6491 (j : ℕ) : ℕ :=
(if j < 16 then
(if j < 8 then
(if j < 4 then
(if j < 2 then
(if j < 1 then
0x3a6 else
0x4005f414017c86006e61004370500fda1c023384010bc1403ee86008b610016d44005b490042d15005b314016ca500fb250041f0500f7a000007400001cc00007200001c40000670000198000059000013000004b00000cdb000) else
(if j < 3 then
0x3a7 else
0x3a7)) else
(if j < 6 then
(if j < 5 then
0x6007f41801fc86001e61001f705007da1c01f384014bc14052e86001b610052d44005b490042d15014b314016ca500fb250145f050517a000007400001cc00007200001c40000670000198000059000013000004b00000cdb000 else
0x3a6) else
(if j < 7 then
0x4005f414017c86006e61007370501bda1c02338401cbc1406ee86008b610016d44005b490072d15005b314016ca501bb250071f0501b7a000007400001cc00007200001c40000670000198000059000013000004b00000cdb000 else
0x4004f41400fc86007e610013705003da1c087384004bc1400ee86021b610012d44004b490076d15003b31400eca501db250011f050037a000007400001cc00007200001c40000670000198000059000013000004b00000cdb000))) else
(if j < 12 then
(if j < 10 then
(if j < 9 then
0x6013f41804fc86001e61004f705013da20047384014bc14052e86001b610052d44005b490042d15014b314016ca500fb250145f050517a000007400001cc00007200001c40000670000198000059000013000004b00000cdb000 else
0x1d6a00001fc800001fc800001d5a30701785d026007f41801fc86001e61001f705007da1c053386001b61801ed44004b490046d16007b31400eca5011b250145f050517a000007400001cc00007200001c40000670000198000059000013000004b00000cd9000) else
(if j < 11 then
0x3a7 else
0x3a7)) else
(if j < 14 then
(if j < 13 then
0x3a7 else
0x3a7) else
(if j < 15 then
0x3a7 else
0x3a7)))) else
(if j < 24 then
(if j < 20 then
(if j < 18 then
(if j < 17 then
0x4006ec1401ba86006e61004370500fda1c01f384006cd1001b324010cc5401b2c5006ca9403f294010bc1403ee86007b610041f0500f7a000007400001cc00007200001c40000670000198000059000010000003f00000cdb000 else
0x3c6) else
(if j < 19 then
0x3c7 else
0x3c7)) else
(if j < 22 then
(if j < 21 then
0x1eac00001fc800001fc800001e9c30701b86d027014ec1c053a86006e61c007387007cd1001b324010cc5c01f2c5006ca9403f294014bc14052e86007b610115f050457a000007400001cc00007200001c40000670000198000059000010000003f00000cd9000 else
0x4006ec1401ba86006e61007370501bda1c01f384006cd1001b32401ccc5401b2c5006ca9406f29401cbc1406ee86007b610071f0501b7a000007400001cc00007200001c40000670000198000059000010000003f00000cdb000) else
(if j < 23 then
0x3c6 else
0x4004ec1400fa87008e610013705003da1c087384004cd1001332401ecc5400f2c5003ca9407b294004bc1400ee86021b610011f050037a000007400001cc00007200001c40000670000198000059000010000003f00000cdb000))) else
(if j < 28 then
(if j < 26 then
(if j < 25 then
0x7014ec1c053a86006e61004f705013da1c007384013cd1001b324010cc5404f2c5006ca9403f294014bc14052e89012b610115f050457a000007400001cc00007200001c40000670000198000059000010000003f00000cdb000 else
0x7014ec1c053a86012e61001f705007da1c007384007cd10013324012cc5401f2c5003ca9404b294014bc14052e86014b610115f050457a000007400001cc00007200001c40000670000198000059000010000003f00000cdb000) else
(if j < 27 then
0x3c7 else
0x3c7)) else
(if j < 30 then
(if j < 29 then
0x3c7 else
0x3c7) else
(if j < 31 then
0x3c7 else
0x3c7)))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_6491 : Branch 3 0x1e02c0320300280000000000000000 0x7ffbffde7ec7f2ff3fedfc6fcf7ffbffdffe :=
  checkedBranch _ _ _ t3_6491 r3_6491 (by decide +kernel)

def t3_7684 (_j : ℕ) : ℕ :=
0x47c0a0131ee40c8111f02804d8738d

def r3_7684 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_7684 : Branch 3 0x1e02c0300300200000000000000000 0x7ffbffde7ec7f1ff3fe5fcefcf7ffbffdffe :=
  checkedBranch _ _ _ t3_7684 r3_7684 (by decide +kernel)

def t3_7696 (_j : ℕ) : ℕ :=
0xe

def r3_7696 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_7696 : Branch 3 0x1e02a0300200300000000000000000 0x7ffbffde7ebff7febffdfdefdf7ffbffdffe :=
  checkedBranch _ _ _ t3_7696 r3_7696 (by decide +kernel)

def t3_7699 (j : ℕ) : ℕ :=
(if j < 3 then
(if j < 1 then
0x3e120240480ba1742e9463326b112a2444688910a2043e878af87c4f60881102203e07c0f8480901202e85d0ba38ccc9ac44a89111a224428810fa1e2be1f01295e4f43a412009272e00dc8220440880f81f03e120240480ba1742e8e23326b112a2444688910a2043e878af87c04a5793d1b904a8748f009272024c82f6004324010c872ae51c981c00489c64a261900246d93904a0881102203e07c0f8480901202e85d0ba368cc9ac44a89111a224428810fa1e2be1f13d94004a5793c8e90480249cb9104a36caf14004a5793c94004a57812a1d4f00249c809320bd0010c90043217839200489c64a261900246d93904a0881102203e07c0f8480901202e85d0ba360cc9ac44a89111a224428810fa1e2be1f13d94004a5793c8e90480249cb913725001295e4f26e412a1d23c0249c809320bc4010c9004321c801c4ecb996518805e0381600e0303dc1f9000380600e03f670e3d63b8e1d20347480b else
(if j < 2 then
0x36c8e8e01bf24ae64a00252bc9e55c809272e70128250440881101f03e07c240480ba1742e9643326b112a244461206d8d32801206993f736658caa704de9b88d9cc3960946d95e280094af2794fa0249c809320e68010c90043217aaa900489c64a261900246d93904a0941102204407c0f81f0901202e85d0ba58ccc9ac44a891118480ba1742e9613326b112a242801206993f4766dcdb23a3806fc92b994720941102204407c0f81f0901202e85d0ba520cc9ac44a891119b92801206993f4708dd1b23532864c5e2ce280094af2794560249cb3f04a0941102204407c0f81f0901202e85d0ba51ccc9ac44a891119b92801206993f4708dd1b23532864c5e2ce4586e4a00252bc9e53c009272024c82b6004324010c867a0713b33b730e5c0702c01c060100410380bc0d00e03014c8005d2140bc0702c0700800e02f0380b00e0180a61c5cb11f03807001227192898640091b64e4128220440880f81f else
0xba5f0cc9ac44a12069a23666cc998b302c437c888cd1980941102204407c0f81f0901202e85d0ba5eccc9ac44a891119b90ba1742e97a3326b1128481a688d110e11a0a8c678ce14c6f81102204407c0f81f0901202e85d0ba5e4cc9ac44a891118480ba1742e9783326b112a242801206993f4766dcdb23a3806fc928252bc8e53000927256c128250440881101f03e07c240480ba1742e8db3326b112a244466e42e85d0ba5dccc9ac44a12069a23444384682a319e338531be37a6e41102204407c0f81f0901202e85d0ba5a4cc9ac44a891119b92801206993f4708dd1b23532864c5e0252bc8b0c2009272024c82dd004324010c873ee79ce81c00489c64a261900246d93904a0941102204407c0f81f0621202e85d0ba5a0cc9ac44a890a00481a64fd1d96027c94932a6411a648c88250440881101f03e07c240480ba1742e9673326b112a244461202e85d0ba598cc9ac44a890a00481a64fd1d9b7)) else
(if j < 4 then
0x489c64a261900246d93904a0941282203e07c0f8480900c47b846760ebc2405d0bacd0cc9ac3723ddd73b31b21742eb2f3326b02eb2e3325002e9993589d0240d34e4ec8ef9de762b0c0f81f03e120240311ee119d83af0901742eb2d3326b02eac53323ddd7225356500240d327e9c4db9b6474088701bf03e07c0f8480901742ea813326b07b84644888c2405d0ba78ccc9ac0621191214009034c9fa3b36e6d91d0221c0088e692575aeb1d5809272ea81282504a0886d8e003e07c0f8480901742e9e23326b07b84644888c2405d0ba784cc9ac0621191214009034c9fa3b36e6d91d0221c06fc0f81f03e1202405d0ba780cc9ac062119122230620c110a2043e0887002239a1f1d4ba80b20249c809320d28010c9004321d3ba674ae91d18f70580800e02f0380b01c3a2742e807b90323e1740e01c00489c64a261900246d93904a0941102204407c0f81f0621202e85d0ba5f4cc9ac44a8902e85d else
(if j < 5 then
0x489c64a261900246d93904a0941282204407c0f8310ba1742ebcc3326b1128481a612150a224428800701b43c57c1101f03e1202e85d0baf2ccc9ac44a8902e85d0baf28cc9ac44a12069a230ba1742ebc93326b1128481a612150a223b876c0f9b90ba1742ebc83326b1128481a688cdc848542114b000e3fa949e381f03e1202e85d0baf18cc9ac44a890a00481a64fca00481a612150a3832c6540f8480ba1742ebc53326b112a242801206993f280120698485428e0cb14003e34527330044381c5bc4786f09e0809272f001282504a0881101f03e1206d8d30ba1742ebbf3326b1128481a688c2e85d0baef8cc9ac44a12069848542888db9b601c06ce01bf04436c7001f03e1202e85d0bacd4cc9ac44a890a00481a64fca00481a612150a3832c6540f9b92801206993f0620c1de94003e345273bc044381280a03b2761dd809272024c83ba004324010c8772ee1dbbb676a038163b40400700e01c else
0x47c2e81c00489c64a261900246d93904a094128220440880f81f03e120240480ba1742ebd73326b112a2444688910a2043e878af87c4f69e872809272d5c1282504a0881102203e07c0f8480901202e85d0baf58cc9ac44a89111a224428810fa1e2be1f13da7a1ca0249c8093208f8010c9004321ae35b00489c64a261906e41282504a0881102203e07c0f8480901202e85d0baf54cc9ac44a89111a224428810fa1e2be1f13da7a1ca0249cb57372024c83d4004324010c87a60713b3d200489c64a261900246d9392800249cbd12800249c809320f40010c9004321e781c4ec0706bbce79a0381600e0303dc1f9000ba0700e01c)))

def r3_7699 (j : ℕ) : ℕ :=
(if j < 22 then
(if j < 11 then
(if j < 5 then
(if j < 2 then
(if j < 1 then
0x19f else
0x19b) else
(if j < 3 then
0x19f else
(if j < 4 then
0x7cd000007cd000007c9000007cd000007cd000007c9000007cd000007cd000007c5000007cd000007cd000007c5000007c9000007c5000007e1000007c9000007c500000771000007cd000007cd000007c9000007cd000007cd000007c9000007cd000007cd000007c5000007cd000007cd000007c5000007c9000007c500000771000007c9000007c5000007d1420c47a1e4785d8751d1181f8be04004f110073c14004e910073a1605dd61c177386069b61c1a6b840027c14009e840047910085e2401c78400007400001cc00007200001c40000670000190000063000016000005700001358000 else
0x19b))) else
(if j < 8 then
(if j < 6 then
0x19f else
(if j < 7 then
0x19f else
0x19f)) else
(if j < 9 then
0x4004f41400fc84004ec1400fa84002dc1801f584005d51801f52401dd45c01f384006cd1c01f32401ecc581a6d87069ae10009f050037a000007400001cc00007200001c40000670000190000063000016000004d00000cdb000 else
(if j < 10 then
0x4004f41400fc84004ec1400fa84020dc1801b584005d51001752401dd45c017384006cd1001b32401ecc5801ad87005ae10011f050037a000007400001cc00007200001c40000670000190000063000016000004d00000cdb000 else
0x19f)))) else
(if j < 16 then
(if j < 13 then
(if j < 12 then
0x4004f41400fc84004ec1400fa8401fdc1801b584005d51001752401dd45c017384006cd1001b32401ecc5801ad87005ae10011f050037a000007400001cc00007200001c40000670000190000063000016000004d00000cdb000 else
0x19b) else
(if j < 14 then
0x19f else
(if j < 15 then
0x19f else
0x19f))) else
(if j < 19 then
(if j < 17 then
0x1ab600001f3400001f3400001a7704321ac67024004f41400fc84004ec1400fa84002dc10013544004d490077514004cd1001332401ecc581a6d87069ae10009f050037a000007400001cc00007200001c40000670000190000063000016000004d00000cd9000 else
(if j < 18 then
0x19f else
0x4011f414047c84012ec1404ba8401fdc1804b584011d510077524011d45c047384012cd1007b324012cc5804ad87011ae10085f0a01f7a000007400001cc00007200001c40000670000190000063000016000004d00000cdb000)) else
(if j < 20 then
0x401cf41406fc8401cec1406fa84002dc1801f584005d51001f52401cd45c01f384006cd1001f32401ccc581a6d87069ae10009f0501b7a000007400001cc00007200001c40000670000190000063000016000004d00000cdb000 else
(if j < 21 then
0x19b else
0x7f))))) else
(if j < 33 then
(if j < 27 then
(if j < 24 then
(if j < 23 then
0x7f else
0x19f) else
(if j < 25 then
0x7f else
(if j < 26 then
0x7f else
0x7f))) else
(if j < 30 then
(if j < 28 then
0x7f else
(if j < 29 then
0x7f else
0x7f)) else
(if j < 31 then
0x7f else
(if j < 32 then
0x7f else
0x7f)))) else
(if j < 38 then
(if j < 35 then
(if j < 34 then
0x2e7 else
0x7f) else
(if j < 36 then
0x7f else
(if j < 37 then
0x7f else
0x7f))) else
(if j < 41 then
(if j < 39 then
0x7f else
(if j < 40 then
0x7f else
0x7f)) else
(if j < 42 then
0x7f else
(if j < 43 then
0x7f else
0x7f))))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_7699 : Branch 3 0x1e0298300200200100100000000000 0x7ffbffde7e9ff7febfedfdefdf7ffbffdffe :=
  checkedBranch _ _ _ t3_7699 r3_7699 (by decide +kernel)

def t3_9158 (j : ℕ) : ℕ :=
(if j < 2 then
(if j < 1 then
0x24aea5d40e9048de1bb8091b64e41282504407c0f81f0901742e85d2c2664d62254481742e85d290664d622509034d1185d0ba174a3999358894240d3090a85111dc3b6f9d2881f03e07c2405d0ba174a31993588951214009034c9f94009034c242a1470658caa700443813701f03e07c2405d0ba174719993588951214009034c9f94009034c242a1470658caa70044380111cd236f99f282504407c0f81f3721742e85d1c4664d622509034d119b9090a842296027c9493281f03e07c2405d0ba1746d1993588951214009034c9f94009034c242a1470658caa700443813701f03e07cdc94009034c9f831060ef5f20a9044380111cd10898c1101f03e07c2405d0ba1746c1993588951214009034c9f94009034c242a1470658caa704de500110e045a500110e0044735220252bc8e5f1809272f89f0802192008643e07bef79eebdc2000701781a0ba4281781c0580e1edbda7b23a481bd81d20347480b else
0x44e325130c8012024128250440881880e036d05a00221b63800f81f0901202405d0ba174bc199358895122234448851001f0901202405d0ba174bb99935889512223444884a001f1a2939290221c0940501ae2ba3a4123eb7000246d93904a0941102203e07c240480901742e85d2d2664d622544888d112214400380da1e2be0880f81f0901202405d0ba174b419935889512223444885101b901c7f42fa652800887022d1786b8ae8250440880f81f0901202405d0ba174b3999358895122234448851000e036878af9b92800887022d488b38a00252bc9e515809272dc936002192008643ea0389d9f4b600cc0bdf400e030db08005d01c0b02005d0380700e00244e325130c80120241282504436c7001f03e07c1885d0ba174b3199358894240d3090a851122144087c110e02be07c0f81f09036c6985d0ba174b2199358894240d34461742e85d2c6664d622509034c242a14446dcdb23a044380111cd) else
(if j < 3 then
0x3c4664d622544888d112214406e4a001f1a29381d0221c064c5e1ae0440880f81f0901202405d0ba174f0999358895122234448851000e036878af82203e07c240480901742e85d3c0664d622544888d112214406e4071fd0be994a00221c08b45e0252bc575fa809272fd1f9802192008643f27e2fc00e00244e325130c8012024128250620886d8e006207c240480901742e85d2fa664d622544888d1122128007c68a4e4a408870264178b39160e9048728e48091b64e4128250440881880e036d05a002203e07c240480901742e85d2f8664d622544888d1122144007c240480901742e85d2f6664d622544888d1122101c7f50fa912800887022d17a969228250440880f81f0901202405d0ba174bd199358895122234448851000e036878af82203e07c240480901742e85d2f2664d622544888d112214406e4071fd0be994a00221c08b45e1ae280094af2797de0249cbee7da00864802190fb12f802 else
0x12e23e1740702c01c0601001c038009138c944c3200480904a094188221b63801881f0901202405d0ba1759799935889512223444884240480901742e85d65c664d622544888d1101f1a28818f8221c0aec60a987f23a4123f87ee0246d93904a094110220620380db416800880f81f0901202405d0ba1759699935889512223444885101b901c7f42fa6503e07c240480901742e85d58a664d622544888d1122144007c240480901742e85d502664d622544888d1122128007c68a4e4a408870250520fd9308250440880f81f0901202405d0ba174f1999358895122234448851000e036878af9b903e07c240480901742e85d))

def r3_9158 (j : ℕ) : ℕ :=
(if j < 15 then
(if j < 7 then
(if j < 3 then
(if j < 1 then
0x19f else
(if j < 2 then
0x19f else
0x19f)) else
(if j < 5 then
(if j < 4 then
0x19f else
0x19f) else
(if j < 6 then
0x19f else
0x19f))) else
(if j < 11 then
(if j < 9 then
(if j < 8 then
0x19f else
0x19f) else
(if j < 10 then
0x3a7 else
0x19f)) else
(if j < 13 then
(if j < 12 then
0x678806343e014004f814017c85006ea1001f706007d61c01f384014bc18052d87014ae1401de840047910011e2401078400007400001cc00007200001c40000670000190000058000013400004b00000fd7000 else
0x10013e05005f21401ba84007dc1801f587007ce10046f0600fb61c1a6b840117c1401de840047910011e2401078400007400001cc00007200001c40000670000190000058000013400004b00000fd8000) else
(if j < 14 then
0x1401fe05002f21400ba84002dc1801f587007ce1000af06069b61c1a6b840027c14009e840047910085e2401c78400007400001cc00007200001c40000670000190000058000013400004b00000fd8000 else
0x6d4806c83d014004f814017c85012ea10017706003d61c03f384005bc1800ed8700fae10015f040047910011e2401078400007400001cc00007200001c40000670000190000058000013400004b00000fd7000)))) else
(if j < 22 then
(if j < 18 then
(if j < 16 then
0x10017e05002f21400ba84002dc1800f58701bce1000af06003b61c06eb840027c14009e840047910015e2401c78400007400001cc00007200001c40000670000190000058000013400004b00000fd8000 else
(if j < 17 then
0x678c02343e015007f81401fc85001ea1001f706007d61c01f384014bc18052d87069ae14005e850077910011e2401078400007400001cc00007200001c40000670000190000058000013400004b00000fd7000 else
0x10013e05005f21401ba84007dc1801f587007ce10082f06069b61c1a6b840217c1401de840047910011e2401c78400007400001cc00007200001c40000670000190000058000013400004b00000fd8000)) else
(if j < 20 then
(if j < 19 then
0x7b2000007b2000007f0000007b2000007b2000006ba000007b6000007b2000007f0000007b6000007f0000007f0000007b2000007b2000007f0000007b2402347c1b83d0f2114017c85006ea1801f587007ce10006f06069b61c1a6b840017c10011e2401078400007400001cc00007200001c40000670000190000058000013400004b00000fd4000 else
0x10013e05005f21401ba84007dc1801f587007ce1007af06069b61c06eb8a0207c1401de840047910011e2401c78400007400001cc00007200001c40000670000190000058000013400004b00000fd8000) else
(if j < 21 then
0x10013e05005f21407ba84005dc1800f58705dce10016f06003b61c1a6b840057c14085e840047910011e2401c78400007400001cc00007200001c40000670000190000058000013400004b00000fd8000 else
0x7e2000007e2000007f000000772000007e2000006e6000007ea000007e2000007f0000007ea000007f0000007f000000772000007e2000007f000000772402347c1e43e0f2114007a84013dc1804f58705dce10052f06014b61c1a6b850017a10011e2401078400007400001cc00007200001c40000670000190000058000013400004b00000fd4000))) else
(if j < 26 then
(if j < 24 then
(if j < 23 then
0x1f8be05002f21400ba84002dc1817758705dce1000af06069b61c1a6b840027c14009e840047910085e2401c78400007400001cc00007200001c40000670000190000058000013400004b00000fd8000 else
0x6b9404343e015007f81401fc85001ea1001f706007d61c177384014bc18052d87014ae14005e850077910011e2401078400007400001cc00007200001c40000670000190000058000013400004b00000fd7000) else
(if j < 25 then
0x10043e05011f21404ba8401fdc1817758705dce10052f06014b61c052b840217c14051e840107910071e2401078400007400001cc00007200001c40000670000190000058000013400004b00000fd8000 else
0x6e5404c83d014005f814017c85012ea10017706003d61c03f384001bc1800ed8700fae10005f040057910011e2401078400007400001cc00007200001c40000670000190000058000013400004b00000fd7000)) else
(if j < 28 then
(if j < 27 then
0x10017e05002f21400ba84002dc1800f58701bce1000af06003b61c06eb840027c14009e840047910015e2401c78400007400001cc00007200001c40000670000190000058000013400004b00000fd8000 else
0x10043e05011f21407ba84011dc1803f58701bce10046f0600fb61c06eb840117c28079e840107910071e2401078400007400001cc00007200001c40000670000190000058000013400004b00000fd8000) else
(if j < 29 then
0x1f8be05002f21400ba84002dc1817758705dce1000af06069b61c1a6b840027c14009e840047910bd1e2401c78400007400001cc00007200001c40000670000190000058000013400004b00000fd8000 else
0x10043e0501df21404ba84012dc1817758700fce1004af06069b61c03eb840127c14085e840107910071e2401078400007400001cc00007200001c40000670000190000058000013400004b00000fd8000)))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_9158 : Branch 3 0x1e0290300200200100000000000000 0x7ffbffde7e97f7febfedfdefcf7ffbffdffe :=
  checkedBranch _ _ _ t3_9158 r3_9158 (by decide +kernel)

def t3_10103 (j : ℕ) : ℕ :=
(if j < 2 then
(if j < 1 then
0x817028010c90043220481c4ed02203c0603807001227192898640090120241282504a0886d8e003e120240480ba1742e9463326b112a24446889108480901202e85d0ba38ccc9ac44a89111a2203e3451000e036088702bb372120240480ba1742e8e23326b112a244468880f8d14406e40f9fd0be0887002239a235943060ed01602403004324010c88046d20081c00489c64a261900240480904a094128221b63800f8480901202e85d0ba368cc9ac44a89111a224425000f8d149c0380d8221c09900f8db1a25000f8d149c5000f8d103e7f41d0221c0088e68845d8bad752e9270ba0010c90043217839200489c64a261900240480904a094128221b63800f8480901202e85d0ba360cc9ac44a89111a224425000f8d149c0380d8221c0990dc94003e345271b903e7f42f8221c0088e683c530fe6003f87eeae0010c9004321c801c4ecb99653ff05eff9febfc7f6fe8749031d203c7480d1d202c7b808 else
0x3326b112a244466e4a00481a64fd1c01f1a28d91a8221c0088e6b8a83706a0cc1882f058010c9004321bab7482a07001227192898640090120241282504a0886d8e003e07c188480ba1742e9683326b112a242801206993f4765809f01f0901202e85d0ba59ccc9ac44a891118480ba1742e9663326b112a242801206993f4766dca001f1a29398f8221c05100f81f0901202e85d0ba590cc9ac44a891118481b634ca00481a64fdcd99632a07c6d8d128007c68a4e0980887002239a4955141414304e09411004324010c882103c01227192898640090120241282504a0886d8e003e07c240480ba1742e9633326b112a244461202e85d0ba584cc9ac44a890a00481a64fd1d9b736c07c240480ba1742e9483326b112a244466e4a00481a64fd1c23728007c68a4e4e00887034d03e07c240480ba1742e9473326b112a244466e4a00481a64fd1c23746c6e4a001f1a29381d0221c0088e691181d0349640c) else
(if j < 3 then
0xba784cc9ac44a89111a224428810f8221c0088e687c4b4914751ad84cafc010c900432179af200489c64a261900240480904a094129b903e07c0f8480901202e85d0ba780cc9ac44a89111a224428810f8221c057cdc82239a150c9191113095c8af6004324010c87a60713b3d200489c64a261900240480904a094128221b6380a00221c08b4a00221c0088e6a4484908e1142184107c010c90043220f01c4ec0706bc1d79a3dc1605d03807001227192898640090120241282504a0886d8e003e07c188480ba1742e97d3326b112a240ba1742e97c3326b1128481a688d99b3266207c240480ba1742e97b3326b112a244466e42e85d0ba5e8cc9ac44a12069a23444384240480ba1742e9793326b112a244461202e85d0ba5e0cc9ac44a890a00481a64fd1d81f1a26d8618221c10700f81f0901202e85d0ba36ccc9ac44a891119b90ba1742e9773326b1128481a688d110e11a06e4240480ba1742e969 else
0x11f0900380c0f707e4002e80e0581002e81c00489c64a261900240480904a094128221b63800f81f03e120240480ba1742e9e23326b112a2444688910a2043e0887015f03e07c0f8480901202e85d))

def r3_10103 (j : ℕ) : ℕ :=
(if j < 12 then
(if j < 6 then
(if j < 3 then
(if j < 1 then
0x7f else
(if j < 2 then
0x7b else
0x7f)) else
(if j < 4 then
0x73d0000073d000007390000073d0000073d000007390000073d0000073d000007350000073d0000073d000007350000073900000735000007b10000073900000735000007d10000073d0000073d000007390000073d0000073d000007390000073d0000073d000007350000073d0000073d000007350000073900000735000007d1000007390000073500000771420346e1b46c5785d171181f8be04004d91007361605dd61c177384004b910072e16069b61c1a6b840027c14009e840047910085e2401c78400007400001cc00007200001c4000067000013400004c000012c00004000000fd8000 else
(if j < 5 then
0x7b else
0x7f))) else
(if j < 9 then
(if j < 7 then
0x7f else
(if j < 8 then
0x7f else
0x4002f410013705003da18013584007d51801f52401fd45c177384004bc1400ee86004b610022d46008b490082d17069ae10009f050037a000007400001cc00007200001c4000067000013400004c000012c00004000000cdb000)) else
(if j < 10 then
0x401ef410013705003da18013584007d51001f52401ed45c06f384004bc1400ee86004b610022d44008b49007ad1701bae10011f050037a000007400001cc00007200001c4000067000013400004c000012c00004000000cdb000 else
(if j < 11 then
0x7f else
0x401df410013705003da18013584007d51001f52401dd45c177384004bc1400ee86004b610022d44008b490076d17069ae10011f050037a000007400001cc00007200001c4000067000013400004c000012c00004000000cdb000)))) else
(if j < 18 then
(if j < 15 then
(if j < 13 then
0x7b else
(if j < 14 then
0x7f else
0x7f)) else
(if j < 16 then
0x7f else
(if j < 17 then
0x1ab600001cf400001cf4000019b7040e1ac5b024002f410013705003da10013544004d49007751705dce10012f05003ba10012d44004b490076d17069ae10009f050037a000007400001cc00007200001c4000067000013400004c000012c00004000000cd9000 else
0x7f))) else
(if j < 21 then
(if j < 19 then
0x401df41004f705013da20053584013d510077524013d45c04f384014bc14052e89013b610052d4401db490052d17014ae10085f0a01d7a000007400001cc00007200001c4000067000013400004c000012c00004000000cdb000 else
(if j < 20 then
0x4002f41007370501bda1801f584005d51001752401cd45c17738401cbc1406ee86008b610016d44005b490072d17069ae10009f0501b7a000007400001cc00007200001c4000067000013400004c000012c00004000000cdb000 else
0x7b)) else
(if j < 22 then
0x7f else
(if j < 23 then
0x7f else
0x19f)))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_10103 : Branch 3 0x1e0280300200200000000000000000 0x7ffbffde7e8ff7febfedfcefdf7ffbffdffe :=
  checkedBranch _ _ _ t3_10103 r3_10103 (by decide +kernel)

def t3_10928 (_j : ℕ) : ℕ :=
0xf60323980a0f4

def r3_10928 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_10928 : Branch 3 0x1e0200200200200000000000000000 0x7ffbffde7e7fe7ffbffdfdefdf7ffbffdffe :=
  checkedBranch _ _ _ t3_10928 r3_10928 (by decide +kernel)

def t3_10933 (j : ℕ) : ℕ :=
(if j < 3 then
(if j < 1 then
0x901202e85d0ba518cc9ac44a89111a2203e3451021f522768608252bc0950e825048fe01102204407d131fd03e120240480ba1742e8e33326b112a244468891094003e3452725232864c5e0252bc0950e8250480249c9c949a00864c358688156901c004898640021b632404a263200241102204407c0f8480901202e85d0ba388cc9ac44a89111a224428800f8480901202e85d0ba368cc9ac44a89111a224425000f8d149c94928a5017a094af02543a09412344280094af02543a09412009272d5a198021930ca18a7f004898640021b632404a263200241102204407c0f8480901202e85d0ba360cc9ac44a89111a22442880dc94003e3452703a32864c5e0252bc0950e825048728a00252bc0950e8250480249cb5673400864c307200713b42f67454017c2e85a7941f86a02a7b47b83f2001743502f0380b01c1ed1ee0b00e0180ad0b04e42b8550a40600b1f40207d0691f439a144273ca004351e4 else
(if j < 2 then
0x4a57a20822372120240480ba1742e9673326b112a244468880f8d14406e40f9fd0be9940f8480901202e85d0ba598cc9ac44a89111a224425000f8d149c5000f8d103e7f41d0221c09b8dc94003e345271b903e7f42f8221c0088e683c04a57812a1d0ed1001282203e120240480ba1742e9643326b112a2444688910a263fa120240480ba1742e9633326b112a244468880f8d103e7f50fa9144c7340f8480901202e85d0ba584cc9ac44a89111a224425000f8d149c5000f8d103e7f41d0221c0088e691b4c68990e82203e120240480ba1742e9483326b112a244468891094003e3452714003e3440f9fd0749bca00221c08b4a00221c0088e6a4404a57812a1d1fa0249c95b87e00864c3e87b0f21dc3a0380be1cc3886e4002e85d0380bc0d0380280fc59c3603e3dc1605d0d40bc0e01c004898640021b632404a263200241102204407c0f8480901202e85d0ba51ccc9ac44a89111a22442880dc848 else
0x3988990e94004a57812a1d4f00249cae36c800864c498900713b44788d116224430400fc350153da4081001c038070012261900086d8c9012898c800904a088dc8480901202e85d0ba780cc9ac44a89111a2203e345101b903e7f42fa6503e120240480ba1742e97d3326b112a24446889108480901202e85d0ba5f0cc9ac44a89111a2203e345100480901202e85d0ba5eccc9ac44a89111a2203e3440f9fd43e0887038b372120240480ba1742e97a3326b112a244468880f8d14406e40f9fd0be0887002239a2362102203e120240480ba1742e9793326b112a24446889108480901202e85d0ba5e0cc9ac44a89111a2203e345100480901202e85d0ba5dccc9ac44a89111a2203e3440f9fd43ee300f8480901202e85d0ba5a4cc9ac44a89111a224425000f8d149c5000f8d103e7f41d0221c09b80f8480901202e85d0ba5a0cc9ac44a89111a224425000f8d149c5000f8d103e7f41d0221c0088e691b)) else
(if j < 5 then
(if j < 4 then
0xbacd0cc9ac44a891119b90d4a842296028007c68a4e46a775058a004a57812a1d5d513c128220440880fa263fa07c240480ba1742eb2f3326b112a244461202e85d0bacb8cc9ac44a890352a1444384a001f1a29391d2bc5764a95d22643a5001295e04a8753c009272c42270021931362644b004898640021b632404a26320024128220440880f81f0901202e85d0bacb4cc9ac44a8911186a060885101b90901202e85d0bab14cc9ac44a891119b92801206993f47007c68a3646a775058a05d80881102203e07c240480ba1742ea813326b112a244461a81822144007c240480ba1742e9e33326b112a244466e4352a108a580a001f1a29391a9dd4162801295e5d60881102203e07c240480ba1742e9e23326b112a244461a8182214406e4a001f1a29381d1943262f01295e04a874c244a04a0881102203e898fe81f0901202e85d0ba784cc9ac44a891119b90d4a842296028007c68a4e46a9bd3711b else
0x5d5164128220440880fa263fa07c240480ba1742ebcc3326b112a244466e4352a108a580242265421202e85d0baf2ccc9ac44a890a00481a64fd1d81f1a28d9622c35845389da2643a0881102203e07c240480ba1742ebca3326b112a244461a81822144007c240480ba1742ebc93326b112a244466e4352a108a580a001f1a29391a9dd4162801295e04a875750092731622b80219315a2ac548a6070012261900086d8c9012898c800904a0881102203e07c1886a0611462801f0901202e85d0baf20cc9ac44a891119b90d4a84229600901202e85d0baf18cc9ac44a891118480ba1742ebc53326b112a242801206993f47607c689b68a4d39a6b4c2ca0881102203e07c1886a0611462801f0901202e85d0baefccc9ac44a891118480ba1742ebbe3326b112a240d4a85110e128007c68a4e474945280bd04a579278220440880f81f0901202e85d0bacd4cc9ac44a8911186a0608851001f0901202e85d) else
(if j < 6 then
0x1ee020768e90163b47480b8cb192318480ba174012261900086d8c9012898c800904a094128220440880f81f03e120240480ba1742ec623326b112a2444688910a2043e878af87c4f69e872b582800249cbd15ec00864c616160713b01c1ae070dc46050b17c0a03f0280540a0133ca40c3500f3dc3dc819020ba1740e01c004898640021b632404a26320024128220440880f81f0621a8184518a06e4240480ba1742ec5e3326b112a244466e42e85d0bb174cc9ac44a12069a2344407c688d0546a44ed0c15300881102203e07c1886a0611462801f0901202e85d0bb170cc9ac44a891119b90d4a84229600901202e85d0bb16ccc9ac44a891118480ba1742ebd73326b112a242801206993f47607c689b68a4d39a6b4c04a57a2d0220440880f81f0901202e85d0baf58cc9ac44a8911186a060885101b90901202e85d0baf54cc9ac44a891119b92801206993f47007c68a3646a775058a004a57812a1d else
0xf60283d0768e90167940406a0d23b47480b)))

def r3_10933 (j : ℕ) : ℕ :=
(if j < 24 then
(if j < 12 then
(if j < 6 then
(if j < 3 then
(if j < 1 then
0x3f else
(if j < 2 then
0x3f else
0x10073e04005ec14017a84006e91001ba2401ce85800f987008ce10016f05005ba10022e44008b890072e16003b610015f050057a10175e4401c7890071e1600376000007400001cc000072000019c0000660000164000058000015c00004000000fde000)) else
(if j < 4 then
0x7e3000007d2000007d2000007d2105a07c1d2090017b05005ea1001ba24010e85800f987001ce10006f05001ba10052e4405cb890042e16003b610005f050017a10055e4405d7890041e1600376000007400001cc000072000019c0000660000164000058000015c00004000000fdc000 else
(if j < 5 then
0x3f else
0x10073e04011ec14047a84012e910073a24012e85803f987015ce10046f05011ba10172e4401cb890072e1600fb610045f050117a10055e4401c7890055e1600f76000007400001cc000072000019c0000660000164000058000015c00004000000fde000))) else
(if j < 9 then
(if j < 7 then
0x34f else
(if j < 8 then
0x397 else
0x34f)) else
(if j < 10 then
0x34f else
(if j < 11 then
0x34f else
0x34f)))) else
(if j < 18 then
(if j < 15 then
(if j < 13 then
0x34f else
(if j < 14 then
0x34f else
0x34f)) else
(if j < 16 then
0x34f else
(if j < 17 then
0x34f else
0x34f))) else
(if j < 21 then
(if j < 19 then
0x34f else
(if j < 20 then
0x34f else
0x34f)) else
(if j < 22 then
0x34f else
(if j < 23 then
0x1001bb05006ea1801b984010dc1c01f384006cd1001b324010cc50042f0500fba18172d840107c1403de8605d76000007400001cc000072000019c0000660000164000058000010000003f00000cd8000 else
0x6b88061c6e014006ec1401ba86006e61c023384006cd1001b324012cc50022f05008ba18022d840157c14055e8601576000007400001cc000072000019c0000660000164000058000010000003f00000cd7000))))) else
(if j < 36 then
(if j < 30 then
(if j < 27 then
(if j < 25 then
0x1001bb05006ea1801b988015dc1c023384006cd1001b324012cc50022f05008ba18022d840107c1403de8605d76000007400001cc000072000019c0000660000164000058000010000003f00000cd8000 else
(if j < 26 then
0x759000007d80000075900000759000007d8000007d8000007d80000075d00000759000007d80000075900000759000007590000075d00000759000007391021c7619c6657811401ba86006e61000b704006cd1007b315008ba18022d840027c14175e8605d76000007400001cc000072000019c0000660000164000058000010000003f00000cd4000 else
0x10013b05003ea1804b988008dc1c057384006cd1001b324012cc50012f05003ba18172d840047c1400de8601576000007400001cc000072000019c0000660000164000058000010000003f00000cd8000)) else
(if j < 28 then
0x6d8800007d8000006d8800006d8800007d8000007d8000007d8000006dc800006d8800007d8000006d8800006d8800006d8800006dc800006d8800006b89041c7619c662f811404ba86012e61003b704012cd1007b32400ebc14172e8605cb614055e8601576000007400001cc000072000019c0000660000164000058000010000003f00000cd4000 else
(if j < 29 then
0x1ed3b05006ea1801b984001dc1c007384141cd1001b324012cc50006f0505cba18172d840017c14175e8605d76000007400001cc000072000019c0000660000164000058000010000003f00000cd8000 else
0x1001bb05006ea1801b98401ddc1c01f384006cd1001b32401dcc50076f0505cba1806ed8401d7c14175e8601b76000007400001cc000072000019c0000660000164000058000010000003f00000cd8000))) else
(if j < 33 then
(if j < 31 then
0x6b89021c6e017008ec1c023a86006e61c007387008cd1001b324010cc50022f05008ba18022d840157c14055e8605d76000007400001cc000072000019c0000660000164000058000010000003f00000cd7000 else
(if j < 32 then
0x1001bb05006ea1801b98401fdc1c023384006cd1001b32401ecc50022f05008ba18022d840217c14175e8605d76000007400001cc000072000019c0000660000164000058000010000003f00000cd8000 else
0x1c023b05006ea1801b984001dc1c007384013cd1001b324012cc50006f05008ba18022d840017c14175e8605d76000007400001cc000072000019c0000660000164000058000010000003f00000cd8000)) else
(if j < 34 then
0x1001bb05006ea1801b98401ddc1c023384006cd1001b32401dcc50022f05008ba18022d8401d7c14175e8601b76000007400001cc000072000019c0000660000164000058000010000003f00000cd8000 else
(if j < 35 then
0x10013b05003ea1803f984001dc1c007384011cd1001b324011cc50006f05003ba1803ed840017c1400de8600f76000007400001cc000072000019c0000660000164000058000010000003f00000cd8000 else
0x10013b05003ea1806f98401ddc20013384006cd1001b32401dcc50012f05003ba1806ed840047c1400de8601b76000007400001cc000072000019c0000660000164000058000010000003f00000cd8000)))) else
(if j < 42 then
(if j < 39 then
(if j < 37 then
0x796109a067014010ec1403fa8601be61003b704010cd10077324010cc5003af0500fba1806ed840107c1403de8601b76000007400001cc000072000019c0000660000164000058000010000003f00000cd7000 else
(if j < 38 then
0x7d2000007d2000007d8000006da000007d2000006d6000007f2000007d2000007d8000007f2000007d8000007d8000006da000007d2000007d8000006da1021c761d46e19a11801b987001ce1001b324010cc50052f05014ba18172d840157c14055e8605d76000007400001cc000072000019c0000660000164000058000010000003f00000cd4000 else
0x1ecbb05006ea1801b984002dc1c00b384006cd1007f32401ecc5000af0505cba18172d840027c14175e8605d76000007400001cc000072000019c0000660000164000058000010000003f00000cd8000)) else
(if j < 40 then
0x10013b05003ea1803f984001dc1c007384011cd1001b324011cc50006f05003ba1803ed840017c1400de8600f76000007400001cc000072000019c0000660000164000058000010000003f00000cd8000 else
(if j < 41 then
0x78d00da067014010ec1403fa8601be610043704010cd10077324010cc50042f0500fba1806ed840107c1403de8601b76000007400001cc000072000019c0000660000164000058000010000003f00000cd7000 else
0x7391041c6e017008ec1c023a86012e61c007387008cd10013324012cc50022f05008ba18172d840157c14055e8601576000007400001cc000072000019c0000660000164000058000010000003f00000cd7000))) else
(if j < 45 then
(if j < 43 then
0x1004bb05012ea1804b98401fdc1c057384012cd1007b324012cc50082f0505cba18172d840157c14055e8601576000007400001cc000072000019c0000660000164000058000010000003f00000cd8000 else
(if j < 44 then
0x10013b05003ea1803f984001dc1c007384004cd10013324012cc50006f05003ba1803ed840017c1400de8600f76000007400001cc000072000019c0000660000164000058000010000003f00000cd8000 else
0x796109a067014004ec1400fa8601be61000b704004cd1001332401dcc50012f05003ba1806ed840027c1400de8601b76000007400001cc000072000019c0000660000164000058000010000003f00000cd7000)) else
(if j < 47 then
(if j < 46 then
0x10043b0500fea1806f98401ddc20043384012cd10077324012cc50042f0500fba1806ed840107c1403de8601b76000007400001cc000072000019c0000660000164000058000010000003f00000cd8000 else
0x1c023b05012ea1804b984001dc1c007384007cd1001b324012cc50006f0505cba18172d840017c14055e8601576000007400001cc000072000019c0000660000164000058000010000003f00000cd8000) else
(if j < 48 then
0x1004bb05012ea1804b98401ddc1c057384012cd10077324012cc50076f0505cba1806ed840157c14055e8601576000007400001cc000072000019c0000660000164000058000010000003f00000cd8000 else
0x78e0061c67014006ec1401ba86006e61001f705007da1801f584006cd1001b324012cc5401b2c5006ca9404b296006c71801b1a6012c650022f05008ba18022d840157c14055e8601576000007400001cc000072000019c000066000010000003f00000cdd000))))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_10933 : Branch 3 0x1c0200200200000000000000000000 0x7ffbffddfefff7ffbfddffefff7ffbffdffe :=
  checkedBranch _ _ _ t3_10933 r3_10933 (by decide +kernel)

def t3_12482 (_j : ℕ) : ℕ :=
0x46c0441a80a8221ee0fc0e05d01c0b02001f1ee0b02e86a05e008010020120240482504a0941122639a0886d8e003e898fe81f0901202405d0ba1746c19935889512223444884a001f1a2939290221c064c8d8cd198964de2cd56d1ae354690389d80e0d70386e1ff82f50b1a0528ef12319c81c6701f19c06c670163e8040fa0d23e8730fa1e9199080010207900720f

def r3_12482 (_j : ℕ) : ℕ :=
0x6f2007c07c014005dc14017684007d91001f624013d85800f58700fce10016f05005ba10022e44008b890052e16003b61c03eb840057c14015e840097910025e24015785800dd8700f6e000007400001cc000067000013400004c000012c00004000000fdd000

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_12482 : Branch 3 0x180200200000000000000000000000 0x7ffbffdbfefff7fdbffdffefff7ffbffdffe :=
  checkedBranch _ _ _ t3_12482 r3_12482 (by decide +kernel)

def t3_12587 (_j : ℕ) : ℕ :=
0x24260047a9e403283c0a212

def r3_12587 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_12587 : Branch 3 0x100200000000000000000000000000 0x7ffbffd7feffd7ffbffdffefff7ffbffdffe :=
  checkedBranch _ _ _ t3_12587 r3_12587 (by decide +kernel)

def t3_12596 (_j : ℕ) : ℕ :=
0x20b87903920f42a84874a14

def r3_12596 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block3_12596 : Branch 3 0x0 0x7ffbffcffcfff7ffbffdffefff7ffbffdffe :=
  checkedBranch _ _ _ t3_12596 r3_12596 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem complete3 : Completed 3 := startBranch
 (joinBranch 3 0x0 0x7ffbffdffefff7ffbffdffefff7ffbffdffe 9 8 (by decide) (by decide)
 (joinBranch 3 0x100200000000000000000000000000 0x7ffbffdffefff7ffbffdffefff7ffbffdffe 9 7 (by decide) (by decide)
 (joinBranch 3 0x180200200000000000000000000000 0x7ffbffdffefff7ffbffdffefff7ffbffdffe 9 6 (by decide) (by decide)
 (joinBranch 3 0x1c0200200200000000000000000000 0x7ffbffdffefff7ffbffdffefff7ffbffdffe 9 5 (by decide) (by decide)
 (joinBranch 3 0x1e0200200200200000000000000000 0x7ffbffdffefff7ffbffdffefff7ffbffdffe 9 4 (by decide) (by decide)
 (joinBranch 3 0x1f0200200200200200000000000000 0x7ffbffdffefff7ffbffdffefff7ffbffdffe 9 3 (by decide) (by decide)
 block3_6
 (joinBranch 3 0x1f0200200200200200000000000000 0x7ffbffdf7efff7ffbffdffefdf7ffbffdffe 8 7 (by decide) (by decide)
 (joinBranch 3 0x1f0280300200200200000000000000 0x7ffbffdf7efff7ffbffdffefdf7ffbffdffe 8 6 (by decide) (by decide)
 (joinBranch 3 0x1f02c0300300200200000000000000 0x7ffbffdf7efff7ffbffdffefdf7ffbffdffe 8 5 (by decide) (by decide)
 block3_10
 (joinBranch 3 0x1f02c0300300200200000000000000 0x7ffbffdf7edff7ffbfedffefdf7ffbffdffe 8 4 (by decide) (by decide)
 block3_360
 (joinBranch 3 0x1f02c0300300200200000000000000 0x7ffbffdf7ecff7ffbfedfeefdf7ffbffdffe 8 3 (by decide) (by decide)
 block3_362
 block3_1445)))
 block3_2414)
 block3_2995))
 (joinBranch 3 0x1e0200200200200000000000000000 0x7ffbffdefefff7ffbffdfdefff7ffbffdffe 9 3 (by decide) (by decide)
 block3_3003
 (joinBranch 3 0x1e0200200200200000000000000000 0x7ffbffde7efff7ffbffdfdefdf7ffbffdffe 8 7 (by decide) (by decide)
 (joinBranch 3 0x1e0280300200200000000000000000 0x7ffbffde7efff7ffbffdfdefdf7ffbffdffe 8 6 (by decide) (by decide)
 (joinBranch 3 0x1e02c0300300200000000000000000 0x7ffbffde7efff7ffbffdfdefdf7ffbffdffe 8 5 (by decide) (by decide)
 block3_3007
 (joinBranch 3 0x1e02c0300300200000000000000000 0x7ffbffde7edff7ffbfedfdefdf7ffbffdffe 8 4 (by decide) (by decide)
 (joinBranch 3 0x1e02d0300300200100000000000000 0x7ffbffde7edff7ffbfedfdefdf7ffbffdffe 8 3 (by decide) (by decide)
 block3_3338
 (joinBranch 3 0x1e02d0300300200100000000000000 0x7ffbffde7ed7f7ffbfedfdefcf7ffbffdffe 7 6 (by decide) (by decide)
 block3_4308
 (joinBranch 3 0x1e02d0300300200100000000000000 0x7ffbffde7ed7f3ff3fedfdefcf7ffbffdffe 7 5 (by decide) (by decide)
 (joinBranch 3 0x1e02d0320300280100000000000000 0x7ffbffde7ed7f3ff3fedfdefcf7ffbffdffe 7 4 (by decide) (by decide)
 block3_4311
 block3_4612)
 block3_5437)))
 (joinBranch 3 0x1e02c0300300200000000000000000 0x7ffbffde7ecff7ffbfedfcefdf7ffbffdffe 8 3 (by decide) (by decide)
 block3_5451
 (joinBranch 3 0x1e02c0300300200000000000000000 0x7ffbffde7ec7f7ffbfedfcefcf7ffbffdffe 7 6 (by decide) (by decide)
 block3_5453
 (joinBranch 3 0x1e02c0300300200000000000000000 0x7ffbffde7ec7f3ff3fedfcefcf7ffbffdffe 7 5 (by decide) (by decide)
 (joinBranch 3 0x1e02c0320300280000000000000000 0x7ffbffde7ec7f3ff3fedfcefcf7ffbffdffe 7 4 (by decide) (by decide)
 block3_5456
 block3_6491)
 block3_7684)))))
 (joinBranch 3 0x1e0280300200200000000000000000 0x7ffbffde7ebff7febffdfdefdf7ffbffdffe 8 5 (by decide) (by decide)
 block3_7696
 (joinBranch 3 0x1e0280300200200000000000000000 0x7ffbffde7e9ff7febfedfdefdf7ffbffdffe 8 4 (by decide) (by decide)
 (joinBranch 3 0x1e0290300200200100000000000000 0x7ffbffde7e9ff7febfedfdefdf7ffbffdffe 8 3 (by decide) (by decide)
 block3_7699
 block3_9158)
 block3_10103)))
 block3_10928)))
 block3_10933)
 block3_12482)
 block3_12587)
 block3_12596)
def t4_8 (j : ℕ) : ℕ :=
(if j < 1 then
0x3807004c83273208c801e0140951321d04a36caf0220440882e80e058d05a002d044898e682203e07c0f85d090120a30d327e0c4181188ed1d5de01f03e120240481c634c9fa380ba0be3b475372038fe85f172af0a00221c08b4608f304a57a40c8004a89caf22643a0881102203e07c0f85d090120710d327e0c4181188ed1d5de00e0587f8fe0390440880f81f03e120240481b434c9fa380ba0be3b475778174161fe3f86e4a00221c08b52209304a57812a1d5a31fc049390126400480a8fc00864802190008018020031f63e47b8f51e63c00e0300700a8140271dc0700d01802c0e01c0380700e01c04a0781202544c874128db2bc0880f021044898e682203e0780d81f03e120240481b034c9fa380ba0be3b475372038fe85f172994a00221c08b45e04704a578de8fd8e80249c8093200240500901000864802190008018020031ce394718e11be370190300500a8140260400780e01a07005c6d else
0x1540c8180280540a0130380700e01c)

def r4_8 (j : ℕ) : ℕ :=
(if j < 2 then
(if j < 1 then
0x1fc000001fa800001f9800001f9800001f6400001f5400001f5400001fa800001f6400001ee200001ed200001ed200001fa800001ee200001f6400001ee200001fc000001fc000001fa800001fa000001f9800001f9800001f6400001fd000001f6400001f2c00001f2c00001ee200001fd000001ee200001eaa00001eaa00001f6400001ee200001fa000001fa000001f9800001f9800001f9000001b9800001fd000001ed000001f5400001f9800001f5400001fd000001ed000001ed200001f9800001ed200001f5400001ed200001fd000001fd000001f9800001f9800001b9800001f8800001fa800001f9800001f2c00001ea800001f2c00001fa800001f9800001eaa00001ea800001eaa00001f2c00001eaa00001fa800001fa800001f6400001f6400001fd000001fa800001f6000001f5400001f5400001f2c00001f2c00001ee200001fd000001ee200001fa800001ee200001e6600001e6600001f6000001f6000001f5400001fd000001ed000001f9800001f5400001f5000001b5400001f9800001f5400001fd000001ed000001ed200001f9800001ed200001f5400001ed200001fd000001fd000001f5400001f6400001f5400001f2c00001f5400001b5400001f4400001f2c00001e6400001f6400001f5400001e6600001f2c00001e6600001e6400001e6600001f6400001f6400001fa800001f2c00001f9800001ea800001f2c00001f9800001f2c00001f2800001b2c00001fa800001f9800001eaa00001ea800001eaa00001f2c00001eaa00001fa800001fa800001f6400001f2c00001f5400001f2c00001f2c00001f5400001e6400001b2c00001f2400001f6400001f5400001e6600001f2c00001e6600001e6400001e6600001f6400001f6400001ee200001ee200001fd000001fa800001ee200001fd000001f6400001fa800001f6400001ee000001ed200001ed200001eaa00001eaa00001e6600001e6600001ee000001ee000001ed200001fd000001ed000001f9800001fd000001ed000001f5400001f9800001f5400001ed200001ed000001ad200001f9800001ed200001f5400001ed200001fd000001fd000001ed200001ee200001ed200001eaa00001ee200001ed200001e6600001eaa00001e6600001ed200001ad200001ec200001eaa00001e6200001e6600001e6200001ee200001ee200001fa800001eaa00001f9800001ea800001fa800001f9800001f2c00001ea800001f2c00001eaa00001f9800001eaa00001ea800001aaa00001f2c00001eaa00001fa800001fa800001ee200001eaa00001ed200001eaa00001ee200001ed200001e6600001eaa00001e6600001eaa00001ed200001e6200001aaa00001ea200001e6600001e6200001ee200001ee200001f6400001f6400001f5400001f2c00001e6600001f5400001e6400001f2c00001e6400001e6600001f5400001e6600001f2c00001e6600001e6400001a6600001f6400001f6400001ee200001ee200001ed200001eaa00001e6600001ed200001e6600001eaa00001e6600001e6600001ed200001e6200001eaa00001e6200001a6600001e6200001ee200001ee200001fc000001fa000001fd000001fa800001f6000001fd000001f6400001fa800001f6400001ee000001fd000001ee200001fa800001ee200001f6400001ee200001ee000001ee000001fc000001fa000001fd000001fa800001f6000001fd000001f6400001fa800001f6400001ee000001fd000001ee200001fa800001ee200001f6400001ee200001ee000001ee030621f07a1e4789d8751d1729c96e1b46c3aa6a399663783e125002f09403bc15001e91403ba16001e61803f915006e3140178a500ee254017865011e15407b835001d91400b626001d61800f525013d31400b4a5011d254017465011d15407f437002ce1c00f345001cb1407f2a501eca5401b265013c95407b236001c71801b1a6013c6580af16602ac5580ab135005c3940470d501ec2d80ab0700001d000007300001c800007100001c0000067000019800006500001931000 else
0x1fa000001f9000001fa000001f9000001f3000001fb000001fa000001fb000001f6060641e8730f80d407fe0501ff214117c4501ff09407fc1702cec1407fa85051e91400ba2500ee85c0b3946002e49803b915045e31401b8a5012e254017865011e15407783801bdc1807f586001d51800b52600ed45c0073807b4cd1c00f32700fcc41e731c6002c69803b196006c59804b15601fc4e40aaf0501fba14006e45002b89403ae100001d000007300001c800007100001c0000067000019800006500001630000) else
(if j < 3 then
0x1fa000001f7000001f3800001f3400001f3200001fa000001f7000001f6000001f3800001f3400001f3200001f6000001f3800001f3800001b3800001b3c00001b3a00001fc800001f3400001f3400001b3c00001b3400001b360018064000001f3200001f3200001b3a00001b3600001b320018064000001fa000001f6000001fc8001806400018064000001f6060641e8761ca725c8be06502bf814117c8502bf11400fc2500ff054147a8502be91400fa2500fe85835f985045e3140178a5011e25400f86500fe1540af83801bdc1807f586001d51800b52600ed45c07f387001cd1c00b32700ecc41e631c601fc69807f196006c59804b15601ec4e40aef05001ba01f92e45003b89403ee100001d000007300001c800007100001c000006700001980000650000162d000 else
(if j < 4 then
0x1fc000001fa800001f6400001ed200001f6400001fc000001fa800001f2800001d2c00001fa800001d2c00001fa800001f6400001d2c00001f2400001f6400001d2c00001f6400001ed200001fa800001f6400001ed200001f6400001f6000001f6400001d2c00001d2c00001f6400001d2c00001f6400001fc000001fa800001f6400001f6000001f6400001f6060641f0729c96e18b3e06602cf414117c85013f11400bc25011f05c0b3b05051ea14007a4501fe89407ba16001e61803f915006e3140178a5011e254017865011e15407b836001d61804f546003d49803f517002ce1c00f34701fcc9c06f316001c71801b1a6013c65803f15701bc4e40a6f00768ba14006e45002b8a40a6e100001d000007300001c800007100001c000006700001980000650000162d000 else
0x1fa000001eb000001fa000001eb000001f3000001fb000001fa000001fb000001f6060641e8730f80d404fe05013f21404fc45003f09403fc1702cec14007a85013e914147a2500fe85800794702ce49803b915006e3140178a5011e25401786500fe1540ab83800edc20043586001d51800b528010d45c00b387003cd1c07f32701bcc580071c601fc69807b196006c59804f15601ec4e40aaf05001ba1404ee45003b89403ee100001d000007300001c800007100001c0000067000019800006500001630000)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_8 : Branch 4 0x1f02e0300300300200000000000000 0x7ffbffdffefff7ffbffdffefff7ffbffdffe :=
  checkedBranch _ _ _ t4_8 r4_8 (by decide +kernel)

def t4_276 (_j : ℕ) : ℕ :=
0x6a

def r4_276 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_276 : Branch 4 0x1f02d0300300200300000000000000 0x7ffbffdffedff7ffbfedffefff7ffbffdffe :=
  checkedBranch _ _ _ t4_276 r4_276 (by decide +kernel)

def t4_278 (_j : ℕ) : ℕ :=
0xc

def r4_278 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_278 : Branch 4 0x1f02c0340380200200000000000000 0x7ffbffdffecff7ffbfedfeefff7ffbffdffe :=
  checkedBranch _ _ _ t4_278 r4_278 (by decide +kernel)

def t4_281 (_j : ℕ) : ℕ :=
0x1c0380700e01c0380264119003c02804a27272898c80251b65781101e0420881101f03e07c2e86a05f1462804c06207c2404809038c6993f47017417c7628007c68a4e9142e4b10df04407c0f01b03e07c240480903886993f47017417c768ea6e4a001f1a29381d1f1328500110e045a46c538252bcc180f0240440881101f03e07c2e86a05f1462804c03e07c240480903686993f47017417c768ea6e4a001f1a29381d1f119e3385302204407c0f81f090120240d81a64fd1c05d05f1da3abbc0ba0b0ff1fc372500110e045a910498252bc0950e8250492240493901264244487004324010c800400c010014be9792ec8690b2100e0180d40540e013

def r4_281 (j : ℕ) : ℕ :=
(if j < 2 then
(if j < 1 then
0x1fc000001fb000001f9800001f9400001f9200001fc000001fb000001fa000001f9800001f9400001f9200001fa000001f9800001f9800001b9800001b9c00001b9a00001f6800001f9400001f9400001b9c00001b9400001b960024052000001f9200001f9200001b9a00001b9600001b920024052000001fc000001fa000001f68002405200024052000001f6090521f07a1e2785e0be0650b7f21c0b3b05051ea14147a45002e89403ba16051e618147946002e49803b915051e31401b8a5012e254017865011e15407783802cdc1c0073807b4cd1c00f32700fcc6406ef05020ba14006e45002b89403ae16020b618006d46002b49803ad107c8b314082ca5020b254016c65011b154076c300001d000007300001c800007100001c000006700001980000590000162d000 else
0x1fc000001f5000001fc000001f5000001f9000001fd000001fc000001fd000001f6090521f0790f80d80afd0602bf11400bc2500ef05c083b05051ea14147a45051e894147a16051e6180af946003e49803f915051e3140178a5011e254017865011e15407b838029dc1c083387001cd1c00b32700ecc6406ef05020ba14006e45002b89403ae16001b601f52d46003b49803ed107ccb31400aca500eb254016c65011b154082c300001d000007300001c800007100001c0000067000019800005900001630000) else
(if j < 3 then
0x1f9000001e9800001fd000001fd000001e9800001fd000001e9800001f8800001fa800001fa800001e9800001fa800001fd000001fa800001f6000001d6600001fa800001f6000001fd000001fa800001d6600001d6600001fa800001fa000001e9800001e9800001fa800001fa800001e9800001fa800001fd000001fa800001f6000001fa000001fa800001f6090521e4789d85e1663e065013f81804fd05002f09403bc15013ea14007a45051e89403ba16001e61804f946051e49803f915006e3140178a500ee254017865051e15407b838010dc1c00b387003cd01acb328010cc5404ee85001b91400ae2500eb858006d86013b51800ed2600fb45400aca500eb254016c6600fb154082c300001d000007300001c800007100001c000006700001980000590000162d000 else
0x1fa000001da400001fa000001da400001f8400001fa400001fa000001fa400001f6090521e8784f80d404fe05013f214007c4500ef05c0b3b05013ea1404fa45002e89403ba16002e618147946051e49806f915005e31401b8a500ee254017865012e154077838010dc1c007387013cd1c00f32700fcc6406ef05013ba14006e45002b89403ae16002b61800ed4902ab4a40aad15001b314082ca500eb254016c65013b154076c300001d000007300001c800007100001c0000067000019800005900001630000))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_281 : Branch 4 0x1f02c0330300280280000000000000 0x7ffbffdffecff3ff3fedfeefff7ffbffdffe :=
  checkedBranch _ _ _ t4_281 r4_281 (by decide +kernel)

def t4_466 (j : ℕ) : ℕ :=
(if j < 1 then
0x3e174188482c634cdcaa14704623b4757780c40f848090120b08d327e8e02e82f8ec5000f8d149d2285c8221c0aec0f81e03607c0f848090120a40d327e8e02e82f8ed1d4dc94003e3452703a3e20887002239a2f052aa2828078120251b65781102203e07c0f85d062120a38d3372a851c1188ed1d5de03103e1202404828c34c9fa380ba0be3b14003e3452748a172af15d82203e07c0f85d090120718d327e0c4181188ed1d5de01f03e120240481c434c9fa380ba0be3b4753725000f8d149c0e8f8a912800887022d17a0880f81f03e120240481b434c9fa380ba0be3b475778174161fe2800887022d2800887002239a910270252bd1041102203e0780d81f03e120240481b034c9fa380ba0be3b4753725000f8d149c0e8f8994326078109b92800887022d372088e6854056094af02543aae649809272024c84921ce00864802190008018020032464848f91d2364601c03122c2a8720300500a8a2 else
(if j < 2 then
0x3e120240482f234c9fa380ba0be3b14003e3452714003e3440f9fd0742f8110e04a02825049f93c078120251b65781102204407c0f85d062120bc0d3372a851c1188ed1d40f85d090120bb8d327e0c4181188ec5000f8d149d2280f848090120b48d327e8e02e82f8ec5000f8d149c5000f8d103e7f41d0be28a511a88220440c40f848090120b40d327e8e02e82f8ec5000f8d149d2282e82c43c57c1101f03e120240482ce34c9fa380ba0be3b4753725000f8d149c0e82e82c4ca500110e045a2f0408252bd1041101e0420881101f03e120240482cc34c9fa380ba0be3b4753725000f8d149c0e82e82c4ca990dc94004438116a4408e094af02543ab964e809272024c849c936008648021900080180200326a4cc9892f25a4ac940380700e01c03807004c823200780500944e4e51319004a094110220ba0c40f8db1a2174188482c834cdcaa14704600f8d18eb2285ca1e2be078108221b63800f81f else
0x550380700e01c03807004c823200780500944e4e51319004a0941101e0420881103103e36c6885d062120be0d3372a851c11803e3463ac8a062120240482f634c9fa380ba0bc0f8d103e7f5de042578aec110db1c007c0f85d062120bd0d3372a851c1188ed1d40f01b))

def r4_466 (j : ℕ) : ℕ :=
(if j < 10 then
(if j < 5 then
(if j < 2 then
(if j < 1 then
0x1fc000001f5800001fc000001f5800001f5800001fa000001fc000001fa000001de048681f0760f80d80afd05045f214117c45002f09403bc16051e6180af946003e49803f918029dc1407f68505dd91400b62500ed860083388029cd1c013327010cc419cef05020ba240aee45002b89403ae16001b601f52d46003b49803ed15045b31400aca500eb254016c65011b154082c300001d000007300001c800007100001c000006700001980000590000132a000 else
0x1de048680f805401be06013f41401bc85006f11401bc25045f05c00fb06006e618007946002e49803b91800fdc1401b685001d91400b62500ed85c013387003cd1c00f32800fcc6406ef05006ba14006e45002b89403ae16013b618006d46002b49803ad15006b31401aca5020b254016c65011b154076c300001d000007300001c800007100001c000006700001980000590000132c000) else
(if j < 3 then
0x1fc000001fa800001f5000001fa800001fc000001fa800001fa000001fd000001ea800001fa000001f5000001fd000001f9000001f9800001fc000001fa800001ea800001f9800001f8800001fa000001fc000001fa000001fc000001fa000001de048681f07a1745a8f8154117c85006f114017c2500ef05c083b06001e61801b946003e49814791802cdc1404f685001d91417762500ed85c083387004cd1c08332701ccc6406ef05001b92406ee2500eb858006d86003b4a406ed15006b314016ca500eb254016c65011b154116c300001d000007300001c800007100001c0000067000019800005900001328000 else
(if j < 4 then
0x1de048680f805401be06013f41401bc85006f11400fc2500ff05c00bb06013e618007946051e49803b91800fdc14007685006d91400f62505dd85c00b387004cd1c00b327020cc6406ef05001ba1401ae45003b89403ee16013b618006d46002b49803ad15006b314016ca5011b25400ec6500fb1540b2c300001d000007300001c800007100001c000006700001980000590000132c000 else
0x1fc000001f5800001fa400001de200001fc000001f5800001f5800001fa000001fa000001fa000001fa400001fa000001da400001ca600001fa000001de200001fa000001ca600001cae00001fa000001fc000001fa000001fa000001fa000001de048681f0761695a2f81580afd05045f214017c45006f09403bc16002e61800f946006e49806f91800fdc1404f685013d91400b62500ed85c04f387013cd1c013327010cc6406ef05020ba240aee45002b89403ae16002b61800ed45005b31401aca500eb254016c65012b154076c300001d000007300001c800007100001c0000067000019800005900001328000))) else
(if j < 7 then
(if j < 6 then
0x1de048680f805401be06013f41401bc85003f11401bc2501bf05c007b06013e61804f946002e49803b91800fdc1400b685003d91401b62501bd85c007387001cd1c013327013cc6406ef05002ba1400ee45006b8a40aee16013b618006d46002b49803ad15005b31401aca501db25400ec6502cb154076c300001d000007300001c800007100001c000006700001980000590000132c000 else
0x1fa000001eb800001fa000001eb800001eb800001fc000001fa000001fc000001de048681e86e0f80d407be0501ef214117c45002f09403bc1701cec1814798602ae51800f92600fe45407b68505dd91400b62500ed85c07338702ccd1c07332701ccc41acef007e8ba14006e45002b89403ae1901eb6180b2d46003b49803ed15045b31400aca500eb254016c65011b154116c300001d000007300001c800007100001c000006700001980000590000132a000) else
(if j < 8 then
0x1de048680f805404be06007f41404bc85001f114117c2500ef05c03fb06002e61800f946007e49806f918001dc1404b685012d91400b62500ed85c04338700fcd1c0b332700fcc6406ef05012ba14006e45002b89403ae16002b61800ed46007b4a40aad15001b314082ca500eb254016c65012b154076c300001d000007300001c800007100001c000006700001980000590000132c000 else
(if j < 9 then
0x1fa000001eb800001fc400001de200001fa000001eb800001eb800001fc000001fc000001fc000001fc400001fc000001dc400001d4600001fc000001de200001fc000001d4600001d4e00001fc000001fa000001fc000001fc000001fc000001de048681e86e1715c2f81540abe05045f21400fc4502af09406fc1700fec1804b986012e51800b92600ee45400b685003d91401f62501bd85c04f38700fcd1c0a332700fcc6406ef05002ba1400ee46020b6240aad46002b49803ad15005b314082ca501db25400ec65045b154076c300001d000007300001c800007100001c0000067000019800005900001328000 else
0x1de048680f805401be06013f41400bc85003f11401bc25045f05c007b0600ee61803f94601be49804b918001dc1400b685003d91401b62501bd85c013387004cd1c013327013cc6406ef05002ba1400ee45006b881b8ee1600eb61803ed406d3b49804ed15006b31400aca501db25400ec65029b154116c300001d000007300001c800007100001c000006700001980000590000132c000)))) else
(if j < 15 then
(if j < 12 then
(if j < 11 then
0x1fc000001f9800001fc000001f9800001f9800001f6000001fc000001f6000001ee088541f07a0f80dc0b3b05051ea14147a45002e89403ba16051e618147946004e498043910673dc1407f68802cd91400b62500ed85c0073807b4cd1c00f32700fcc541472c5002ca9403b295005c99404725501fc8e40aaf05020ba141a6e45002b89403ae1901fb6240aad46004b498042d100001d000007300001c800007100001c000006700001980000590000102a000 else
0x1fc000001f6400001f9000001f6400001fc000001f6400001f6000001fd000001d6400001f6000001f9000001fd000001f5000001f5400001fc000001f6400001d6400001f5400001f4400001f6000001fc000001f6000001fc000001f6000001ee088541f0761b4664f815804fd05051ea1401ba45005e89403ba16006e61801b946004e49804391800fdc2003f645002d89403b617002ce1c00f34800fcc5401b2c5005ca9403b295005c99414725501ec8e40aef05020ba141a6e45002b89403ae16013b61804ed46004b498042d100001d000007300001c800007100001c0000067000019800005900001028000) else
(if j < 13 then
0x1fc000001f9400001f6800001ee200001fc000001f9400001f9400001f6000001f6000001f6000001f6800001f6000001e6800001c6a00001f6000001ee200001f6000001c6a00001c6e00001f6000001fc000001f6000001f6000001f6000001ee088541f07a19a662f815c0b3b05051ea14017a45006e89403ba16006e618013946006e49807391800fdc1404f685001d9200b362500ed85c007387003cc940172c5006ca9403b295005c99404b25501dc8e406ef05020ba14006e45020b89403ae16020b618012d46020b498072d100001d000007300001c800007100001c0000067000019800005900001028000 else
(if j < 14 then
0x1ee088540f8054017e06003f41c083b05005ea14017a45005e894147a16004e61800f946003e4980af91800fdc14017685001d91400b62500ed85c04f387001cd1c00b32700ecc540172c5005ca9404f295005c99404b25501ec8e406ef05005ba14006e45002b89403ae16004b61800ed46003b4a406ed100001d000007300001c800007100001c000006700001980000590000102c000 else
0x1ee088540f8054017e06002f41c083b05005ea14017a45003e89403fa16004e618013946004e49807b91800fdc14007685005d91400f62802cd85c04f387001cd1c00b32700ecc540172c5005ca9404b295003c99404b25502bc8e406ef05001ba14016e45003b89403ee16002b618012d46002b498082d100001d000007300001c800007100001c000006700001980000590000102c000))) else
(if j < 17 then
(if j < 16 then
0x1ee088540f8054017e06001f41c083b05005ea1400fa45005e89406fa16004e618013946004e49804b91800fdc1400b685003d91401762501bd85c04f387001cd1c00b32700ecc540172c5005ca9407b295003c9940af25501bc8e406ef05002ba1400ee45005b8941a6e16001b618006d46004b49804ed100001d000007300001c800007100001c000006700001980000590000102c000 else
0x1f6000001fd000001ee800001d6600001f6000001fd000001ed000001e9800001fc000001fc000001ee800001e9800001e9c00001fc000001fc000001d6600001fc000001fc000001d6600001fc000001f6000001fc000001fc000001fc000001ee088541d86d1b25e0f8154017e06003f414017a85001e91400ba25051e858013986003e51800f92602ae460007705002d89403b61700ece1c03f348005cc9c04f315012cb1400b2a5013ca54147265012c95407b235005ba14006e45002b89403ae16004b61800ed46003b4980b2d100001d000007300001c800007100001c0000067000019800005900001028000) else
(if j < 18 then
0x1f6000001d6600001f6000001d6600001d6600001fc000001f6000001fc000001ee088541d85e0f80d4017e06004f41400ba85003e914017a25051e858013986004e518013926012e441d73705002da1400f6407e2d89406f61700ece1c03f348005cc9c04f315051cb1400b2a501eca5400f26502ac954147235002ba1400ee45005b8941a6e16004b618012d46004b49804ed100001d000007300001c800007100001c000006700001980000590000102a000 else
(if j < 19 then
0x1ee088540f8054077e0601bf41c0b3b0501dea14147a45002e89403ba1601ce6180ab94601be49806f918001dc1407768076cd91400b62500ed841cf338702ccd1c00f32700fcc541472c5002ca9403b295006c99404b25501dc8e406ef0501dba14006e45002b89403ae1601cb6180b2d4601cb498072d100001d000007300001c800007100001c000006700001980000590000102c000 else
0x1ee088540f8054077e0600ef41c0b3b05002ea14147a4501de89406fa1600ee61804b94601ce49803b918001dc1400b685003d91401f62501bd86004738702ccd1c00f32700fcc5401b2c5002ca94077295007c9940ab25501bc8e406ef05002ba1400ee4501db894076e1600eb61804ed4601cb49803ad100001d000007300001c800007100001c000006700001980000590000102c000)))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_466 : Branch 4 0x1f02c0320300280200000000000000 0x7ffbffdffecff2ff3fedfe6fff7ffbffdffe :=
  checkedBranch _ _ _ t4_466 r4_466 (by decide +kernel)

def t4_1055 (j : ℕ) : ℕ :=
(if j < 1 then
0x9038c6993f4701741781f1a31d5de0424de9b88d831028085179be37a6e41101e0420881101f03e07c240480903886993f47017417c768eaef02e82c3fc7f0dc94004438116a44126094af1cb4572b0049390126419f4ab004324010c800400c010019552a40e0099046400f00a01289c9ca263200940f02404a0941102204407c0f81f0ba1a817c518a01301881f1b6344a001f1a29382604b43c57c3e03102808517ace4580946d95e280094af2794fb2a00493901264253ca6004324010c800400c0100157c0264119003c02804a27272898c802503c090128250440881101f03e07c2e86a05f1462804c03e07c240480903686993f47017417c768ea6e4a001f1a29381d1f119e3385302204407c0f81f090120240d81a64fd1c05d05f1da3abbc0ba0b0ff1fc0280841d9658b46e4a00252bc9e53c4890124e4049905bb294010c9004320010030040040e27652a976524a39452840a01502804c3500f else
(if j < 2 then
0xba0c4350300892ce591b90ba120241481a64fc1883023007c68c757792ed37a6e2360881101f03e07c2e86a05f1462804c0626e42404809051c6993f4701741781f1a31d5de0424de9b80a02108ec21839b90440781082204407c0f81f0ba1a817c518a01300f81f090120241461a64fd1c05d05f1da3a9b928007c68a4e0747c4678ce372500110e045a910568252bc93c564ba0124e4049909732e0010c9004320010030040065bcb696b2d00e01c0380264119003c02804a27272898c802503c090128250440881105d03e07c2e8310d40c0224b396407c6d8d128007c68a4e0982e50f15f0f80881101f03e07c2e86a05f1462804c06207c6d8d128007c68a4e09812d0f15f028084459ae2ba0946d95e280094af2794fb2c404939012641a54b0004324010c800400c0100195f2ba5681c0380264119003c02804a27272898c802503c090128250440881101f03e07c2e86a05f1462804c0626e424048 else
0x550380700e01c0380264119003c02804a27272898c802503c090128250440881105d06207c6d8d10ba0c4241641a66e550a3823007c68c759142e50f15f0f80c40a02145eb39160251b65781101e0420881101f03e07c2e86a05f1462804c06207c2404809058c6993f47017417c7628007c68a4e9142e4b10df04407c0f01b03e07c240480905846993f47017417c768ea6e4a001f1a29381d1f1328500110e045a46c538252bcc19700f00124e404990985304010c900432001003004006604bf97d2f65e01c0380700e0099046400f00a01289c9ca263200940f02404a094110220441740f81f))

def r4_1055 (j : ℕ) : ℕ :=
(if j < 5 then
(if j < 2 then
(if j < 1 then
0x1cf else
0x3f) else
(if j < 3 then
0x1cf else
(if j < 4 then
0x3f else
0x1cf))) else
(if j < 7 then
(if j < 6 then
0x1cf else
0x3f) else
(if j < 8 then
0x1cf else
(if j < 9 then
0x1cf else
0x3f))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_1055 : Branch 4 0x1f02c0300300200200000000000000 0x7ffbffdffecff1ff3fe5feefff7ffbffdffe :=
  checkedBranch _ _ _ t4_1055 r4_1055 (by decide +kernel)

def t4_1736 (j : ℕ) : ℕ :=
(if j < 2 then
(if j < 1 then
0xba0be3b475778174160221c07f0dc82239a1504593b045208e681e0420880f81f03e120240481c434c9fa380ba0be3b475778174161fe44c734a00221c0088e6a44126094af0cc9a02200493941133e670021920086400200600800c0f99a0700481e0140251319001236c9c82503c09012a2643a0941102203e0780d83103e1200f0300ba0be5994003e345270a90a07f8fe01e0420880f81f03e120240481b434c9fa380ba0be3b475778174161fe2800887022d2800887002239a910274cc280094af2799012c4049396ef32e580021920086400200600800cca0120780500944c640048db2720940f02404a8990e8250440880f81e03607c0f8480901206c0d327e8e02e82f8ed1d4dc94003e3452703a3e2650c981e0426e4a00221c08b4dc82239a15015aba280094af27980132404939580afe64002192008640020060080081c4ec9fa63c8e98d3147601898930c7480f1d20347480b0201a4070e6 else
0x8a31402601f03e1202404829034c9fa380ba0be3b4753725000f8d149c0e8f88221c0338dc82239a1504ba63045208e681e0420880f81f03e1743502f8a31402601f44c7f4dc94003e3452703a096879131cd2800887002239a910270252bc6f66e0900124e66dcb99b40086480219000801802002aa5542a79b20700e01c0120780500944c640048db2720940f02404a8990e8250440882e81f03e1741886a06011259cb203e1742404828e34c9f8310604623b14003e3452748a9b05886f81e0420880f81f03e1743502f8a31402601f03e1202404828c34c9fa380ba0be3b4753725000f8d149c0e8f88cf2800887022d2800887002239a91089cd7280094af279129358049399aa9626a0021920086400200600800b9472734c0e01c0120780500944c640048db2720940f02404a8990e8250440880f81e0360c4dc84803c0c02e82f03e3465908709334a6881e0426e40f81f03e120240481c634c9fa38) else
(if j < 3 then
0x140251319001236c9c82503c09012a2643a094110220ba0c40f85d0626e4352a108a18dde85d062120b40d3372a851c11803e3463aa359769bd3701e0420880f81f03e1743502f8a314026031372120240482ce34c9fa380ba0bc0f8d18eaef02126f03e07c0f85d0d40be28c500980c40f848090120b30d327e8e02e82f8ec5000f8d149d2285c8221c037c0f81e03607c0f848090120b20d327e8e02e82f8ed1d4dc94003e3452703a3e20887002239a2f273ce6045208e681e0420880f81f03e1743502f8a31402603103e120240482c634c9fa380ba0be3b14003e3452748a172589131cd2800887002239a9104b8252bc93c4dce50124e6724e39c40086480219000801802003386704df9bd3740e01c0380700481e0140251319001236c9c82503c09012a2643a094110220ba07c0f85d0621a8180449672c8dc85d090120b08d327e0c41811803e3463abbc9769bd3701e0426e40f81f03e1743502f else
0xed0d40542a80e0300700e01c0380700481e))

def r4_1736 (j : ℕ) : ℕ :=
(if j < 6 then
(if j < 3 then
(if j < 1 then
0x7f else
(if j < 2 then
0x7f else
0x7f)) else
(if j < 4 then
0x7f else
(if j < 5 then
0x7f else
0x7f))) else
(if j < 9 then
(if j < 7 then
0x7f else
(if j < 8 then
0x7f else
0x7f)) else
(if j < 11 then
(if j < 10 then
0x18f else
0x18f) else
(if j < 12 then
0x18f else
0x18f))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_1736 : Branch 4 0x1f0280300200200200000000000000 0x7ffbffdffebff7febffdffefff7ffbffdffe :=
  checkedBranch _ _ _ t4_1736 r4_1736 (by decide +kernel)

def t4_2517 (_j : ℕ) : ℕ :=
0x3d87a8690323980a0f4

def r4_2517 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2517 : Branch 4 0x1f0200200200200200000000000000 0x7ffbffdffe7fe7ffbffdffefff7ffbffdffe :=
  checkedBranch _ _ _ t4_2517 r4_2517 (by decide +kernel)

def t4_2527 (_j : ℕ) : ℕ :=
0x1200c8180280540a01320403c0700d01802c7d069

def r4_2527 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2527 : Branch 4 0x1e02e0300300300000000000000000 0x7ffbffdefefff7ffbffdfdefff7ffbffdffe :=
  checkedBranch _ _ _ t4_2527 r4_2527 (by decide +kernel)

def t4_2544 (_j : ℕ) : ℕ :=
0xc

def r4_2544 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2544 : Branch 4 0x1e02d0340380200100000000000000 0x7ffbffdefedff7ffbfedfdefff7ffbffdffe :=
  checkedBranch _ _ _ t4_2544 r4_2544 (by decide +kernel)

def t4_2548 (_j : ℕ) : ℕ :=
0x1c

def r4_2548 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2548 : Branch 4 0x1e02d03303202c0180000000000000 0x7ffbffdefedff3ff3fedfdefff7ffbffdffe :=
  checkedBranch _ _ _ t4_2548 r4_2548 (by decide +kernel)

def t4_2550 (_j : ℕ) : ℕ :=
0x1c

def r4_2550 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2550 : Branch 4 0x1e02d03303102801c0000000000000 0x7ffbffdefedff3ff1fe9fdefff7ffbffdffe :=
  checkedBranch _ _ _ t4_2550 r4_2550 (by decide +kernel)

def t4_2552 (_j : ℕ) : ℕ :=
0x1c

def r4_2552 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2552 : Branch 4 0x1e02d03303002901a0000000000000 0x7ffbffdefedff3ff0fe9fdafff7ffbffdffe :=
  checkedBranch _ _ _ t4_2552 r4_2552 (by decide +kernel)

def t4_2561 (_j : ℕ) : ℕ :=
0x2

def r4_2561 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2561 : Branch 4 0x1ec2d033030028018020720b00d00e 0x7ffbffdefedff3ff0fe8fd8fff7ffbffdffe :=
  checkedBranch _ _ _ t4_2561 r4_2561 (by decide +kernel)

def t4_2563 (_j : ℕ) : ℕ :=
0x2

def r4_2563 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2563 : Branch 4 0x1ea2d033030028018020700b20d00e 0x7ffbffdebedff3ff0fe8fd8fff7dfbffdffe :=
  checkedBranch _ _ _ t4_2563 r4_2563 (by decide +kernel)

def t4_2565 (_j : ℕ) : ℕ :=
0x2

def r4_2565 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2565 : Branch 4 0x1e92d033030028018020700b00d20e 0x7ffbffde9edff3ff0fe8fd8fff7dfbdfdffe :=
  checkedBranch _ _ _ t4_2565 r4_2565 (by decide +kernel)

def t4_2567 (_j : ℕ) : ℕ :=
0x2544e5791321d0440881101f03e07c2e84809038c6993f0620c08c4768eaef00f81f090120240e21a64fd1c05d05f1da3a9b928007c68a4e0747c5489da1820881101f03e07c240480903686993f47017417c768eaef02e82c3fc7f0dc94004438116a44126094af02543adf01102204407c0f81f090120240d81a64fd1c05d05f1da3abbc0ba0b0ff1fc0721741f8252bc0950e825048390049390126400480a

def r4_2567 (j : ℕ) : ℕ :=
(if j < 2 then
(if j < 1 then
0x1fc000001fb000001f7000001fc000001f5000001fc000001f9000001fc000001f5000001fb000001fa000001f7000001fa000001f3000001fa000001f3000001fa000001f9000001f7000001f7000001f6000001f6000001f3000001f6000001f3000001f6000001f5000001fc000001fa000001f6000001f6000001f6000001f6000001fa000001f6000001fc000001f5000001f3000001f3000001f6000001f3000001f6000001f3000001f6000001f5000001fc000001fa000001f6000001f6000001f6000001fa000001fa000001f6000001fc000001f9000001f3000001f3000001fa000001f3000001fa000001f3000001fa000001f9000001fc000001fa000001f6000001f6000001f6000001f6000001fa000001fc000001fc000001f5000001f9000001f5000001fc000001f5000001fc000001f9000001fc000001f500c701f07a1d86e19c5e16c3e0f425410fc85043f11410fc25043f054143a85050e914143a25050e858147986051e518147926051e45410f8c5043e29410f895005e19404785501de0dc007347002cc9c03b316001b51800ad2600eb454005e450027894039e100001d000007300001c8000071000019c000066000019000005900001624000 else
0x1e9400001e9600110680001106800011068000001e9600001e92001106800011068000110680001106800011068000001f6000001f6000001f60001106800011068000001f6000001fa000001f60001106800011068000001f6000001f6000001fc044681e1783d85e0f815407fe0601ff4142dfc85043f11407fa85050e91400ba2500ee85807f986051e51800b92600ee45410f8c5006e29404b895005e194047855050e0e0073707001ce01ed3347003cc9c03f31601fb618006d46002b49803ad1501f7a14005e450027894039e100001d000007300001c8000071000019c000066000019000005900001628000) else
(if j < 3 then
0x1f6018701d805407fe0602df41407fc85043f11400bc2500ef05407fa85050e91407fa2501fe85814798602de51800f92600fe45410f8c5005e294047895005e19404785501ee0e007370701fce1c007347002cc9c03b31902dbc18006d807d4b51800ed2600fb4680a5f0501f7a14005e450027894039e100001d000007300001c8000071000019c00006600001900000590000162c000 else
0x1f6018701d80540b3e0601ff41410fc8502cf11400fc2500ff054143a8502ce91400fa2500fe85807f986051e51807f92601fe45410f8c5005e294047895003e19403f85502ce0e007770701fce1c007347002cc9c03b319028bc1807ed86001b51800ad2600eb4680b1f050017a01f91e45003789403de100001d000007300001c8000071000019c00006600001900000590000162c000))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2567 : Branch 4 0x1e82d833030028018030700b00d00e 0x7ffbffde8edff3ff0fe8fd8fff7dfbdfddfe :=
  checkedBranch _ _ _ t4_2567 r4_2567 (by decide +kernel)

def t4_2684 (j : ℕ) : ℕ :=
(if j < 1 then
0x90120b30d327e0c4181188ec5000f8d149d22a751c037e4941102203e07c0f85d062120b20d3372a851c1188ed1d5de03103e120240482c634c9fa380ba0be3b14003e3452748a172af15d82203e07c0f85d090120b08d327e0c4181188ed1d5de01f03e1202404829034c9fa380ba0be3b4753725000f8d149c0e8f8a912800887022d17b3a41295e9d0088110220ba07c0f85d090120a38d327e0c4181188ed1d41881b0847f8fe0390440880f81f03e1742404828c34c9f8310604623b47577807c0f848090120718d327e8e02e82f8ed1d4dc94003e3452703a3e2a44ed1b92800887022d48827c1295e04a875be0220440880f81f03e174240481c434c9f8310604623b47577807c0f8480901206d0d327e8e02e82f8ed1d4dc94003e3452703a3e2a44ed0c10440880f81f03e120240481b034c9fa380ba0be3b475778174161fe3f86e4a00221c08b52209304a57812a1d04a09256009272024c8181 else
0x251393944c640128db2bc088110220ba07c0f85d062120b38d3372a851c1188ed1d40f85d)

def r4_2684 (j : ℕ) : ℕ :=
(if j < 6 then
(if j < 3 then
(if j < 1 then
0x1fa018701e8054083e05020f21410fc45020f094083c1702dec14083a85050e91400ba2500ee858147986051e51800b92600ee45410f8c5006e29404b895005e19404785501de0e00b7707001ce01ed3347003cc9c03f31901cbc18082d86001b51800ad2600eb4680a9f050207a14005e450027894039e100001d000007300001c8000071000019c00006600001900000590000162c000 else
(if j < 2 then
0x1fa0002105400021054000001fa000001fa00021054000001d5400001d5600210540002105400021054000001d5600001d52002105400021054000001fa0002105400021054000001f6000001f6000001fa0002105400021054000001f6000001fc084541e8745d0ee0f8154083e05020f21410fc45002f09403bc17020ec1435fa85050e918147986051e51800f92600fe45410f8c5005e294047895005e194047855043e0dc083387001cd1c00b32700ecc64072f06001b601f52d46003b49803ed150207a14005e450027894039e100001d000007300001c8000071000019c000066000019000005900001628000 else
0x1fa018701e80540afe05043f2140afc45003f09403fc17020ec14143a8502be91400fa2500fe858147986051e518147926051e45410f8c5005e294047895003e19403f85502be0e00a3707020ce1c007347002cc9c03b31901ebc18082d86001b51800ad2600eb4680adf050017a01f91e45003789403de100001d000007300001c8000071000019c00006600001900000590000162c000)) else
(if j < 4 then
0x1fc0004083200040832000001fc000001fc00040832000001b2c00001b2e00408320004083200040832000001b2e00001b2a004083200040832000001fc0004083200040832000001f6000001f6000001fc0004083200040832000001f6000001fa102321f0725c8ee1781580b7d05043f21410fc45002f09403bc1702dec14143a85050e91400ba2500ee8581479860dbe51410f8c5002e29403b895005e194047855043e0dc00738702dcd1c00f32700fcc58006d8602db51800ed2600fb4680a5f007e87a14005e450027894039e100001d000007300001c8000071000019c000066000019000005900001628000 else
(if j < 5 then
0x1fc018701f005807fd05043f21410fc45003f09403fc1702dec14143a85050e914143a25050e85807f986051e51800b92600ee45410f8c5005e294047895005e19404785502ae0e0077707001ce1c0b7347003cc9c03f31901fbc01f62d86001b51800ad2600eb4680a9f050017a140b5e45003789403de100001d000007300001c8000071000019c00006600001900000590000162c000 else
0x1fc018701f00580b7d05043f21410fc45043f09410fc17020ec14143a85050e91400fa2500fe85814798602de51800f92600fe45410f8c5005e294047895006e19404b855029e0e00837007b8ce1c007347002cc9c03b31901ebc18006d8602db51800ed2600fb4680a5f050017a140b5e45003789403de100001d000007300001c8000071000019c00006600001900000590000162c000))) else
(if j < 9 then
(if j < 7 then
0x5013f81804fd05020f2180b7c45002f09403bc17020ec1404fa85001e91c0b7a2500ee858007986013e51c08392600fe45401b8c5005e29403b895005e194143855043e0e0043707002ce1c00f347020cc9c06f31901cbc18006d86013b51800ed2600fb4680a5f050137a14005e450027894039e100001d000007300001c8000071000019c00006600001900000590000162d000 else
(if j < 8 then
0x1f9000001e9800001e9800001f8818701e478825013f81804fd05003f09403fc17020ec14007a85013e914143a2500fe85804f986001e51814792600ee45401b8c5005e294143895005e19403f85502ae0e0043707002ce1c00f347020cc9c06f31901ebc1804ed86001b51800ad2600eb4680a9f050017a1404de45003789403de100001d000007300001c8000071000019c00006600001900000590000162b000 else
0x1f2800001b2c00001b2c00001f2418701ca72425013f8180b7d05013f214007c45020f09403bc1702dec1404fa85013e91400ba2500ee85800b98601be4540178c5006e29403b895005e19404b85501de0e0043707001ce1c04f347003cc9c03f31901cbc1800ad86003b518082d2601bb4680a5f050137a14005e450027894039e100001d000007300001c8000071000019c00006600001900000590000162b000)) else
(if j < 10 then
0x5020f81804fd05020f21400fc45020f09406fc1702dec1400ba85050e914083a2501be85804f986013e51800b92600ee4540178c5006e294077895005e1940ab85501be0e0047707001ce1c04f347003cc9c03f31901cbc1804ed86001b51800ad2600eb4680a9f050027a1400de45020789406de100001d000007300001c8000071000019c00006600001900000590000162d000 else
(if j < 11 then
0x5013f8180b7d05001f21404fc45043f09403fc17020ec1404fa85013e91400fa2500fe858147986003e5180b792601be4540178c5005e29404b895006e19403f855029e0e0043707013ce1c007347002cc9c03b31901ebc1800ad86003b518082d2601bb4680a5f050017a1404de45003789403de100001d000007300001c8000071000019c00006600001900000590000162d000 else
0x1f5000001d5400001d5400001f4418701d474425020f81804fd05002f21410fc45020f09406fc17020ec1400fa4501be85804f986013e51800f92600fe4540178c5005e29410f895006e1940a785501be0e0047707013ce1c007347002cc9c03b31901cbc18006d86013b51800ed2600fb4680a5f050027a1400de45020789406de100001d000007300001c8000071000019c00006600001900000590000162b000))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2684 : Branch 4 0x1e82d033030028018020700b00d00e 0x7ffbffde8ed7f3ff0fe8fd8fef7dfbdfddfe :=
  checkedBranch _ _ _ t4_2684 r4_2684 (by decide +kernel)

def t4_2967 (_j : ℕ) : ℕ :=
0xa418c99043200f003

def r4_2967 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2967 : Branch 4 0x1e02d033030028018000700b00d00e 0x7ffbffde7edff3ff0fe8fd8fdf7ffbffdffe :=
  checkedBranch _ _ _ t4_2967 r4_2967 (by decide +kernel)

def t4_2974 (_j : ℕ) : ℕ :=
0x1c

def r4_2974 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2974 : Branch 4 0x1e02d033030028018000700b00c00c 0x7ffbffdefedff3ff0fe8fd8fff7ffbffcffc :=
  checkedBranch _ _ _ t4_2974 r4_2974 (by decide +kernel)

def t4_2975 (_j : ℕ) : ℕ :=
0x1c

def r4_2975 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2975 : Branch 4 0x1e02d033030028018000700a00c008 0x7ffbffdefedff3ff0fe8fd8fff7ffaffdffa :=
  checkedBranch _ _ _ t4_2975 r4_2975 (by decide +kernel)

def t4_2976 (_j : ℕ) : ℕ :=
0x1c

def r4_2976 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2976 : Branch 4 0x1e02d0330300280180007008008008 0x7ffbffdefedff3ff0fe8fd8fff7ff9ff9ffe :=
  checkedBranch _ _ _ t4_2976 r4_2976 (by decide +kernel)

def t4_2977 (_j : ℕ) : ℕ :=
0x1c

def r4_2977 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2977 : Branch 4 0x1e02d0330300280180006008008000 0x7ffbffdefedff3ff0fe8fd8fff6ffbffdff6 :=
  checkedBranch _ _ _ t4_2977 r4_2977 (by decide +kernel)

def t4_2978 (_j : ℕ) : ℕ :=
0x1c

def r4_2978 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2978 : Branch 4 0x1e02d0330300280180004008000000 0x7ffbffdefedff3ff0fe8fd8fff5ffbff5ffe :=
  checkedBranch _ _ _ t4_2978 r4_2978 (by decide +kernel)

def t4_2979 (_j : ℕ) : ℕ :=
0x1c

def r4_2979 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2979 : Branch 4 0x1e02d0330300280180000000000000 0x7ffbffdefedff3ff0fe8fd8fff3ff3ffdffe :=
  checkedBranch _ _ _ t4_2979 r4_2979 (by decide +kernel)

def t4_2981 (_j : ℕ) : ℕ :=
0x4b80a015

def r4_2981 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2981 : Branch 4 0x1e02d03203202c0100000000000000 0x7ffbffdefedff2ff3fedfd6fff7ffbffdffe :=
  checkedBranch _ _ _ t4_2981 r4_2981 (by decide +kernel)

def t4_2986 (_j : ℕ) : ℕ :=
0x1c

def r4_2986 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2986 : Branch 4 0x1e02d0320310290160000000000000 0x7ffbffdefedff2ff1fe9fd6fff7ffbffdffe :=
  checkedBranch _ _ _ t4_2986 r4_2986 (by decide +kernel)

def t4_2995 (_j : ℕ) : ℕ :=
0x2

def r4_2995 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2995 : Branch 4 0x1ec2d032031028014020720b00d00e 0x7ffbffdefedff2ff1fe8fd4fff7ffbffdffe :=
  checkedBranch _ _ _ t4_2995 r4_2995 (by decide +kernel)

def t4_2997 (_j : ℕ) : ℕ :=
0x2

def r4_2997 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2997 : Branch 4 0x1ea2d032031028014020700b20d00e 0x7ffbffdebedff2ff1fe8fd4fff7dfbffdffe :=
  checkedBranch _ _ _ t4_2997 r4_2997 (by decide +kernel)

def t4_2999 (_j : ℕ) : ℕ :=
0x2

def r4_2999 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_2999 : Branch 4 0x1e92d032031028014020700b00d20e 0x7ffbffde9edff2ff1fe8fd4fff7dfbdfdffe :=
  checkedBranch _ _ _ t4_2999 r4_2999 (by decide +kernel)

def t4_3001 (_j : ℕ) : ℕ :=
0x2544c874128db2bc089131cd04407c0f81f0ba120240e31a64fc188302311da3abbc03e07c240480903886993f47017417c768ea6e4a001f1a29381d1f1522500110e045a2f41101f03e07c240480903686993f47017417c768eaef02e82c3fc898e6940044380111cd48824c1295e9db3b012a272bc8990e82204407c0f81f090120240d81a64fd1c05d05f1da3abbc0ba0b0ff1fc372500110e045a9102e83f04a57812a1d3093ac049390126400480a

def r4_3001 (j : ℕ) : ℕ :=
(if j < 2 then
(if j < 1 then
0x1fc000001f5800001f5800001fc000001fc000001f5000001f5800001f1800001f58000907000009070000001f9000001f5800001f5800001f5800001fa000001fa000001f5000001fc00009070000001fa000001fa000001fa000001fc000001fc00009070000001fa000001fa000001fc000001fc000001f5000001f9000001f5000001fc000001fc000001f5048681f0789d85e0f83d06601ff4142dfc85006f09404bc1601fe618147946002e49803b91801bdc1407f68505cd91400b62500ed8600773807accd1c013327010cc5807ed86001b51800ad2600eb441eb1e450027894039e100001d000007300001c8000071000019c000066000019000005900001321000 else
0x1fa000001eb200001eb200001fa000001eb000001fa000001eb200001e9200001eb20011068000001f900011068000001eb200001eb200001eb200001fc000001eb000001fc000001fa00011068000001fc000001fa000001fa000001fa000001eb000001f9000001eb000001fa000001eb000001fa000001fa00011068000001fc000001fa000001fa000001fc00c681e8783b85e16c3e065006f81401bc85006f11401bc27003ec1801b986001e51800b926051e45401b685001d91400b62505cd85c013387003cd1c00f320759cc58006d46002b481d66d150067a14005e450027894039e100001d000007300001c8000071000019c000066000019000005900001321000) else
(if j < 3 then
0x1fc000001f5400001f5400001f5448681f076026013f41804fc85006f114017c2500ef058007986006e51800f92600fe46003b70505cda1400764501fd89407b61701fce1c01334701fcc9c07331902dbc18006d86013b51800ed2600fb4680a5f007a87a14005e4a0297894039e100001d000007300001c8000071000019c000066000019000005900001325000 else
0x1fa000001eb200001eb200001eb248681e86e025006f81401bc85006f11400fc2500ff05c00bb06051e61800794601fe49807b915001da1401b645003d89403f617002ce1c013347002cc9c07f319028bc01d62d86001b51800ad29028b4680b1f050017a14019e45003789403de100001d000007300001c8000071000019c000066000019000005900001325000))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3001 : Branch 4 0x1e82d832031028014030700b00d00e 0x7ffbffde8edff2ff1fe8fd4fff7dfbdfddfe :=
  checkedBranch _ _ _ t4_3001 r4_3001 (by decide +kernel)

def t4_3132 (_j : ℕ) : ℕ :=
0x9

def r4_3132 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3132 : Branch 4 0x1e82d632031028014020710b10d00e 0x7ffbffde8ed7f2ff1fe8fd4fef7dfbdfddfe :=
  checkedBranch _ _ _ t4_3132 r4_3132 (by decide +kernel)

def t4_3134 (_j : ℕ) : ℕ :=
0x9

def r4_3134 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3134 : Branch 4 0x1e82d532031028014020710b00d10e 0x7ffbffde8ed5f2ff1fe8fd4fef7dfbcfddfe :=
  checkedBranch _ _ _ t4_3134 r4_3134 (by decide +kernel)

def t4_3136 (_j : ℕ) : ℕ :=
0x946d95e0440880f81f03e1741884829034cdcaa14704623b4757780c40f848090120a38d327e8e02e82f8ec5000f8d149d2285cabc5760880f81f03e1742404828c34c9f8310604623b47577807c0f848090120718d327e8e02e82f8ed1d4dc94003e3452703a3e2a44a00221c08b45e82203e07c0f848090120710d327e8e02e82f8ed1d5de05d0587f8a00221c08b4a00221c0088e6a4409c094af4410440880f81f03e174240481b434c9f8310604623b47577807c0f8480901206c0d327e8e02e82f8ed1d4dc94003e3452703a3e2a44ed1b92800887022d4886e4a00221c08b4dc82239a150158252bc0950ec80

def r4_3136 (j : ℕ) : ℕ :=
(if j < 3 then
(if j < 1 then
0x1fa000001ba800001fa000001fa000001ba800001f8800001f5800001ba800001fa000001f5800001f5800001fa000001fa000001ba800001fa000001fc084541e8789d83e045020f814083c85002f09403bc16051e618147946003e49803f91801bdc019af68505cd91400b62500ed8600833807accd1c013327010cc64072f06001b601f52d46003b49803ed150207a01eb1e450027894039e100001d000007300001c8000071000019c000066000019000005900001323000 else
(if j < 2 then
0x1fc000001f4800001f5800001f4800001f8800001f4800001f5800001f4800001f5848681f0789d80d807fd0601ff21400fc2500ff05807f986051e51800b92600ee46006f70505cda140af645003d89403f61801dce200b7347004cc9c04331901fbc01f62d86001b51800ad2600eb4680adf007ac7a140b5e45003789403de100001d000007300001c8000071000019c000066000019000005900001324000 else
0x5006f81804fd05006f21401bc45006f094083c17003ec1801b986001e51800b92600ee46003f705006da14007645002d89403b617004ce1c00f347003cca003f31901cbc1804ed86001b51800ad2600eb4680a9f050067a14005e450027894039e100001d000007300001c8000071000019c000066000019000005900001327000)) else
(if j < 5 then
(if j < 4 then
0x1fc000001fa800001f5400001fc000001f5400001ee200001fc000001fa800001dd200001fc000001f5000001fc000001fa800001fa000001fa000001eaa00001f6400001eaa00001fa000001ea800001fa000001fa000001fd000001bac00001f5400001fa000001f5400001fe000001b6400001ee200001fa000001fa000001fa000001fa000001f5000001f5400001fc000001eaa00001fe000001eaa00001f6400001ce200001fc000001ea800001eaa00001fc000001fc000001fc000001f5400001f6400001b6400001f6400001e6400001a6e00001f64002105400021054000001b6400001f5400001f4400001ee200001eaa00001ee200001ce200001a6e00001e6200001ce200001eaa00001ea200001ee2004082a0004082a000001fc000001fa000001fa000001fc000001f6400001ce200001fa000001fa000001fa000001fa000001fc000001fc000001fa800001ea800001fa000001ea80021054000001eaa00001fa000001ea800001fa000001fa000001f9800001bac00001dd200001fa000001fa000001eaa0021054000001ea200001fa000001fa000001fa000001fa000001dd2004082a000001fc000001fa000001fa000001fc000001b6400001ee200001fa000001fa000001fa000001fc000001fc000001fc000001f5000001fd000001f5000001fc000001f54004082a000001fc000001f9800001dd200001fc000001ed000001fc000001fc000001bac00001f5400001fc000001f44004082a000001fc000001bac004082a000001fc000001fc000001fc1022a1f07a1d86e199663785a968be0f43c4c6013f21401bc45005f09403bc16001e61801b946003e498147915013da1400764505cd89403b618011ce1c013346001b61800ed250017914039e100001d000007300001c8000071000019c00006600001900000590000131b000 else
0x5006f81804fd05006f21401bc45003f09403fc17002ec1804f986001e51814792600ee46003f705001da1401b645003d894173617002ce1c013347002cc9c08331901ebc1804ed86001b51800ad2600eb4680adf050017a14019e45003789403de100001d000007300001c8000071000019c000066000019000005900001327000) else
(if j < 6 then
0x1fa000001fa000001fa000001fa000001f5800001fa000001fa000001fa000001fc084541e8760f80d4083e05020f214017c45006f09403bc16002e61800f946006e49806f91800fdc1404f685013d91400b62500ed85c04f387013cd1c013327010cc64072f06002b61800ed46020b49806ed150207a01eb1e450027894039e100001d000007300001c8000071000019c000066000019000005900001324000 else
0x5006f81804fd05006f21400fc45006f09406fc17001ec1804f986013e51800b92600ee46003f705002da1400f645006d89406f617001ce1c007347004cc9c04f31901cbc1804ed86001b51800ad2600eb4680adf050027a1400de45006789406de100001d000007300001c8000071000019c000066000019000005900001327000)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3136 : Branch 4 0x1e82d432831028014028710b00d00e 0x7ffbffde8ed4f2ff1fe8fd4fef7dfbcfdcfe :=
  checkedBranch _ _ _ t4_3136 r4_3136 (by decide +kernel)

def t4_3311 (j : ℕ) : ℕ :=
(if j < 1 then
0x441741881f1b63442e83109059c699b95428e08c01f1a31d6450b943c57c110db1c01740f81f0ba0c4241661a66e550a382311da3a81f0ba120241641a64fc188302311d8a001f1a293a454ea044380df92a04436c7001f03e07c2e83109058c699b95428e08c4768eaef01881f090120241611a64fd1c05d05f1d8a001f1a293a450b90443815d81f03e07c2e8480905206993f0620c08c4768eaef00f81f090120241471a64fd1c05d05f1da3a9b928007c68a4e0747c4110e004473460ce99e33c0128db2bc0881105d03e07c2e831090518699b95428e08c4768ea07c2e84809038c6993f0620c08c47628007c68a4e9153a8e01bf0441740f81f0ba120240e21a64fc188302311da3a831036108ff1400443811687c04407c0f81f0ba120240da1a64fc188302311da3abbc03e07c240480903606993f47017417c768ea6e4a001f1a29381d1f1522500110e045a500110e0044735221a104a57a77cee else
0x9412822)

def r4_3311 (j : ℕ) : ℕ :=
(if j < 6 then
(if j < 3 then
(if j < 1 then
0x5006f81804fd05006f21401bc45002f09403bc17003ec18007986013e51c01392600fe46003b705006da14007645002d8a0047617004ce1c00f347003cc9c0b731901cbc18006d86013b51800ed2600fb4680a5f050067a14005e450027894039e100001d000007300001c8000071000019c000066000019000005900001327000 else
(if j < 2 then
0x1fc000001fc800001fb0000c070000001f4800001fc000001fc800001fa000001eb000001fa000001fc80012068000001fb000001eb000001fa000001cb200001f990a404308000c070000001fa000001cb200001cb310120c8110120c8000001f4800001fc800001f990820249000001fc000001b4c00001fc000120681120c0b01120c0b0000001b4c00001b4c48681f07a16c5a2f23c465006f21804fc45005f09403fc1702dec1801b986001e51800b926051e460083705001da1404f64505cd89403f617004ce1c0b734702dcc9c0a331901fbc18006d46002b4a80a9f050017a1403de100001d000007300001c8000071000019c000066000019000005900001321000 else
0x5006f81804fd05006f21401bc45006f09804fc17002ec18007986006e51800f92600fe46003b705001da1401b645003d89403f617002ce1c013347002cca003b31901ebc18006d86013b51800ed2600fb4680a5f050017a14019e45003789403de100001d000007300001c8000071000019c000066000019000005900001327000)) else
(if j < 4 then
0x1fc000001f5800001f5800001f5848681f07602601ff414017c8602df11401bc2500ff05800b986003e51801b92601be46003b705013da1404f645003d89403f617013ce1c04f347004cc9c04331901fbc1800ad86003b5180b6d2601bb4680a5f007ac7a140b5e45003789403de100001d000007300001c8000071000019c000066000019000005900001325000 else
(if j < 5 then
0x5006f81804fd05002f21401bc45006f09406fc17001ec1804f986013e51800f92600fe46003b705002da1400f645006d89406f617001ce1c007347004cc9c04f31901cbc18006d86013b51800ed2600fb4680a5f050027a1400de45006789406de100001d000007300001c8000071000019c000066000019000005900001327000 else
0x1fc000001dd000001fc000001fc000001dd000001f9000001eb800001dd000001fc000001eb800001eb800001fc000001fc000001dd000001fc000001fa1022a1f0791b85e04602df4180b7c45002f09403bc1701bec18147980597e51800f92600fe45417368505cd91400b62500ed841d7338702dcd1c06f32701bcc41d72d8602db51800ed2600fb4680a5f007e87a14005e450027894039e100001d000007300001c8000071000019c000066000019000005900001323000))) else
(if j < 9 then
(if j < 7 then
0x1fa000001eb000001eb800001eb000001f9000001eb000001eb800001eb000001eb848681e8791b80d40abe0502af11400fc2500ff05c06fb0601ee618147946002e49803b91505cda140ab645003d89403f617020ce1c0a334701bcc9c06f31901ebc18082d8075cb51800ad2600eb4680a9f050017a01f91e45003789403de100001d000007300001c8000071000019c000066000019000005900001324000 else
(if j < 8 then
0x5012f81801fd05012f214007c45020f09403bc1700fec1800b986003e51801f92601be460007705012da1404b645002d89403b617010ce1c03f34702dcc9c03f31901cbc1800ad86003b51801ed2601bb4680a5f050127a14005e450027894039e100001d000007300001c8000071000019c000066000019000005900001327000 else
0x1fa000001eb800001eb800001eb848681e86e025020f814083c85003f114083c2501bf05c03fb06012e61804b946002e49803b915002da1400f645007d89406f617013ce1c03f347028cc9c03f31901cbc18082d8075cb51800ad2600eb4680a9f050027a1400de45020789406de100001d000007300001c8000071000019c000066000019000005900001325000)) else
(if j < 10 then
0x5012f81801fd05001f21404bc46007f09403fc1700eec1800b986003e51801f92601be460007705012da1404b645003d89403f61700ece1c043347020cc9c03b31901ebc1800ad86003b51801ed2601bb4680a5f050017a14049e45003789403de100001d000007300001c8000071000019c000066000019000005900001327000 else
(if j < 11 then
0x1fc000001fc000001fc000001fc000001eb800001fc000001fc000001fc000001fa1022a1f06e1780d80b7d05002f2180b7c46007f09406fc1700eec1804b986012e51800f92600fe45400b685003d91401f62501bd85c03b387013cd2001732700ecc41d72d8602db51800ed2600fb4680a5f050027a1400de4502d789406de100001d000007300001c8000071000019c000066000019000005900001324000 else
0x5006f81804fd05002f21400fc45006f094083c17001ec1803b98600fe51806f926012e460007705002da1400f645006d89406f617004ce1c013347004cc9c04f31901cbc1803ad8600fb51806ed26013b4680a5f050027a1400de45006789406de100001d000007300001c8000071000019c000066000019000005900001327000))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3311 : Branch 4 0x1e82d432031028014020710b00d00e 0x7ffbffde8ed4f27f1fe8fd4fe77dfbcfdcfe :=
  checkedBranch _ _ _ t4_3311 r4_3311 (by decide +kernel)

def t4_3570 (_j : ℕ) : ℕ :=
0x944e4e513190

def r4_3570 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3570 : Branch 4 0x1e82d032031028014020700b00d00e 0x7ffbffde8ed3f2ff1fe8fd4fef7cfbdfddfe :=
  checkedBranch _ _ _ t4_3570 r4_3570 (by decide +kernel)

def t4_3575 (_j : ℕ) : ℕ :=
0xa418c99043200f003

def r4_3575 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3575 : Branch 4 0x1e02d032031028014000700b00d00e 0x7ffbffde7edff2ff1fe8fd4fdf7ffbffdffe :=
  checkedBranch _ _ _ t4_3575 r4_3575 (by decide +kernel)

def t4_3582 (_j : ℕ) : ℕ :=
0x1c

def r4_3582 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3582 : Branch 4 0x1e02d032031028014000700b00c00c 0x7ffbffdefedff2ff1fe8fd4fff7ffbffcffc :=
  checkedBranch _ _ _ t4_3582 r4_3582 (by decide +kernel)

def t4_3583 (_j : ℕ) : ℕ :=
0x1c

def r4_3583 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3583 : Branch 4 0x1e02d032031028014000700a00c008 0x7ffbffdefedff2ff1fe8fd4fff7ffaffdffa :=
  checkedBranch _ _ _ t4_3583 r4_3583 (by decide +kernel)

def t4_3584 (_j : ℕ) : ℕ :=
0x1c

def r4_3584 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3584 : Branch 4 0x1e02d0320310280140007008008008 0x7ffbffdefedff2ff1fe8fd4fff7ff9ff9ffe :=
  checkedBranch _ _ _ t4_3584 r4_3584 (by decide +kernel)

def t4_3585 (_j : ℕ) : ℕ :=
0x1c

def r4_3585 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3585 : Branch 4 0x1e02d0320310280140006008008000 0x7ffbffdefedff2ff1fe8fd4fff6ffbffdff6 :=
  checkedBranch _ _ _ t4_3585 r4_3585 (by decide +kernel)

def t4_3586 (_j : ℕ) : ℕ :=
0x1c

def r4_3586 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3586 : Branch 4 0x1e02d0320310280140004008000000 0x7ffbffdefedff2ff1fe8fd4fff5ffbff5ffe :=
  checkedBranch _ _ _ t4_3586 r4_3586 (by decide +kernel)

def t4_3587 (_j : ℕ) : ℕ :=
0x1c

def r4_3587 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3587 : Branch 4 0x1e02d0320310280140000000000000 0x7ffbffdefedff2ff1fe8fd4fff3ff3ffdffe :=
  checkedBranch _ _ _ t4_3587 r4_3587 (by decide +kernel)

def t4_3588 (_j : ℕ) : ℕ :=
0x12e

def r4_3588 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3588 : Branch 4 0x1e02d0320300280100000000000000 0x7ffbffdefedff2ff0fe9fd2fff7ffbffdffe :=
  checkedBranch _ _ _ t4_3588 r4_3588 (by decide +kernel)

def t4_3589 (_j : ℕ) : ℕ :=
0x47c0a01323e05009cf2

def r4_3589 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3589 : Branch 4 0x1e02d0300300200100000000000000 0x7ffbffdefedff1ff3fe5fdefff7ffbffdffe :=
  checkedBranch _ _ _ t4_3589 r4_3589 (by decide +kernel)

def t4_3597 (_j : ℕ) : ℕ :=
0xc

def r4_3597 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3597 : Branch 4 0x1e02c0340380200000000000000000 0x7ffbffdefecff7ffbfedfcefff7ffbffdffe :=
  checkedBranch _ _ _ t4_3597 r4_3597 (by decide +kernel)

def t4_3601 (_j : ℕ) : ℕ :=
0x1020e40600e015

def r4_3601 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3601 : Branch 4 0x1e02c03303202c0080000000000000 0x7ffbffdefecff3ff3fedfcefff7ffbffdffe :=
  checkedBranch _ _ _ t4_3601 r4_3601 (by decide +kernel)

def t4_3607 (_j : ℕ) : ℕ :=
0x100

def r4_3607 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3607 : Branch 4 0x1e02c03303102800c0000000000000 0x7ffbffdefecff3ff1fe9fcefff7ffbffdffe :=
  checkedBranch _ _ _ t4_3607 r4_3607 (by decide +kernel)

def t4_3617 (_j : ℕ) : ℕ :=
0x2

def r4_3617 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3617 : Branch 4 0x1ec2c03303002900a020720b00d00e 0x7ffbffdefecff3ff0fe9fcafff7ffbffdffe :=
  checkedBranch _ _ _ t4_3617 r4_3617 (by decide +kernel)

def t4_3619 (_j : ℕ) : ℕ :=
0x2

def r4_3619 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3619 : Branch 4 0x1ea2c03303002900a020700b20d00e 0x7ffbffdebecff3ff0fe9fcafff7dfbffdffe :=
  checkedBranch _ _ _ t4_3619 r4_3619 (by decide +kernel)

def t4_3621 (_j : ℕ) : ℕ :=
0x2

def r4_3621 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3621 : Branch 4 0x1e92c03303002900a020700b00d20e 0x7ffbffde9ecff3ff0fe9fcafff7dfbdfdffe :=
  checkedBranch _ _ _ t4_3621 r4_3621 (by decide +kernel)

def t4_3623 (_j : ℕ) : ℕ :=
0x251393944c640128db2bc0881102203e07c2e831090584699b95428e08c4768ea07c2e8480905206993f0620c08c47628007c68a4e91407c2404809051c6993f47017417c7628007c68a4e28007c6881f3fa0e85f145288d441102206207c240480905186993f47017417c7628007c68a4e9141741621e2be0880f81f090120240e31a64fd1c05d05f1da3a9b928007c68a4e074174162652800887022d1782041295e8820881102203e07c2e8480903886993f0620c08c4768ea0c40d9b928007c68a4e06206c191943262f01102203e07c240480903686993f47017417c768ea6e4a001f1a29381d05d058995321b92800887022d48811c1295e04a8742c8220440880f81f090120240d81a64fd1c05d05f1da3a9b928007c68a4e074174162654c82342e83f04a57812a1d04a0927a009272024c84f3

def r4_3623 (j : ℕ) : ℕ :=
(if j < 4 then
(if j < 2 then
(if j < 1 then
0x1fc000001f9800001f5800001fc000001fc000001f5000001f9800001f9800001f9800001f6000001f6000001f9000001f5800001f9800001f18000507000005070000001f5000001fc000001f600005070000001f6000001f6000001fc000001fc000001f600005070000001f6000001fc000001fc000001f5000001f9000001f5000001fc000001fc000001f5088541f07a1d26e0f83d067020ec1435fa85005e894047a16051e618147946004e498043917020ce1c007347002cc9c03b31901bbc14082e8505cb91400ae2500eb86407ad807ccb518012d26010b441f31e450027894039e100001d000007300001c8000071000019c000066000016400005800001021000 else
0x1f9800001f6000001f9800001f6000001f6000001f6000001b6800001f6000001f9800001b6800001f4800001b6800001f6000001f6000001b6800001fc088541e8761d23e04501ff81407fa85002e89403ba16051e618147946004e49804391801cdc1c0073807b4cd1c00f32700fcc6406ef0066bba14172e45002b89403ae1901fb601f32d46004b498042d1501f7a01f31e450027894039e100001d000007300001c8000071000019c000066000016400005800001023000) else
(if j < 3 then
0x1fc000001f9800001f8800001f9800001f9800001f8800001f8800001f8800001f4888541f07a1d20dc083b07020ea1400fa2500fe858147986051e518013926010e4600837007b8ce1c007347002cc9c03b31901bbc14172e8502cb91400ee2500fb86407ad8902db518012d26010b4680b1f007cc7a140b5e45003789403de100001d000007300001c8000071000019c000066000016400005800001024000 else
0x1fc000001f9800001f6400001fc000001f6400001ed200001fc000001f9800001de200001fc000001f9000001fc000001f9800001f9800001f6000001f6000001f6000001f6000001fe000001ba800001de200001f6000001f9000001f9800001f6400001f6000001f6000001f6000001d6400001f6000001d6600001fa800001d6600001f6000001fd000001b6c00001fc000001f6000001f6000001f6000001f6000001f6000001fc000001fa800001ce200001f6000001fc000001fc000001f6400001f6000001d6400001f6000001d6400001f6000001d640011068000001d6600001f6000001f5400001b6c00001ed200001f6000001f6000001f6000001f6000001f6000001d660011068000001d6200001f6000001ed20040416000001fc000001fe000001d6600001fc000001d6400001d6600001d6600001fa800001ce200001fc000001fc000001fc000001f9800001ba800001fa800001fa8001106800011068000001fa800001da8000019ae00001ba800001f9800001f8800001de200001de200001d6600001ce200001d6600001d6200001ce2000019ae00001d6200001de2004041600040416000001fc000001f6000001f6000001f6000001f6000001f6000001fc000001ba800001de200001fc000001fc000001fc000001f9000001f9000001fd000001fc000001f5400001ed200001fc000001f980040416000001fc000001dd000001fc000001fc000001f9800001b6c00001fc000001b6c0040416000001fc000001f880040416000001fc000001fc000001fc101161f07a1d86e199663785a968be0f43c8c7020ea1401ba45005e89403ba16006e61801b946004e498147917002ce1c00f345020ba14172e45002b89403ae1901eb618012d250027894039e100001d000007300001c8000071000019c00006600001640000580000101b000)) else
(if j < 6 then
(if j < 5 then
0x1f9400001f6000001f6000001f6000001f6000001f6000001f6000001f6000001fc088541e8760f80d404fe05013ea14017a45006e89403ba16006e618013946006e498073918010dc1c007387013cd1c00f32700fcc6406ef05013ba14006e45020b89403ae16020b618012d46020b498072d150137a14005e407ca7894039e100001d000007300001c8000071000019c000066000016400005800001024000 else
0x5005f81800fd07020ec14017a85005e914017a25013e858013986003e51800f92602de460043707013ce1c007347002cc9c03b31901bbc14016e85001b91400ae2500eb858012d86003b51800ed2901bb4680a5f050057a14005e450027894039e100001d000007300001c8000071000019c000066000016400005800001027000) else
(if j < 7 then
0x5005f81800bd07020ec14017a85005e91400fa2500fe858013986004e51801392601ee460043707013ce1c007347002cc9c03b31901bbc14006e85005b91400ee2500fb85800ad86004b51800ad26020b4680b1f050017a14015e45003789403de100001d000007300001c8000071000019c000066000016400005800001027000 else
0x5005f818007d07020ec14017a85003e914017a2501be858013986004e518013926012e460047707013ce1c007347002cc9c03b31901bbc1400ae85003b914016e2505cb858006d86001b518012d26013b4680b1f050027a1400de45005789406de100001d000007300001c8000071000019c000066000016400005800001027000)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3623 : Branch 4 0x1e82c83303002900a030700b00d00e 0x7ffbffde8ecff3ff0fe9fcafff7dfbdfddfe :=
  checkedBranch _ _ _ t4_3623 r4_3623 (by decide +kernel)

def t4_3850 (j : ℕ) : ℕ :=
(if j < 1 then
0x3e7f42f8b99f807d131fd03e174240482c834c9f8310604623b14003e3452748a03e120240482c634c9fa380ba0be3b2263fa5000f8d103e7f41d1f104438105cfb9f53e51321d0440881105d03e174240482c234c9f8310604623b14003e345270310362e50f15f0f80881101f03e1741884829034cdcaa14704623b47503e1742404828e34c9f8310604623b14003e3452748a03e1202404828c34c9fa380ba0be3b14003e3452714003e3440f9fd0742f8a294404407c0f85d090120718d327e0c4181188ed1d41881b3725000f8d149c0c40d832328500110e045a46e738252bc0950ecf80440881101f44c7f40f85d090120710d327e0c4181188ec5000f8d149d2280f8480901206d0d327e8e02e82f8ec898fe94003e3440f9fd0747c4eea0b140089131cd04407c0f8480901206c0d327e8e02e82f8ed1d4dc94003e3452703a0ba0b132940044381168bc08e094af02543a094124f70124e67b4f5 else
0x251319001236c9c8250440881105d03e174189b92ee1206993f4704623b2263fa174240482d234c9f8310604600f8d103e7f5de4fd19e3385302244c7341101f03e174189b92d01206993f4704623b475372174240482ce34c9f8310604600f8d18eaef0dc848090120b30d327e8e02e82f03e3463a9b9)

def r4_3850 (j : ℕ) : ℕ :=
(if j < 7 then
(if j < 3 then
(if j < 1 then
0x1fc000001f9800001f9800001f9888541f07a027020ec1c083a85006e914017a2500ee85801b986006e518013926010e4600b7707002ce1c00f347020cc9c06f31900ebc14172e85014b91400ae25011b858052d86014b518012d26010b4680a9f007c87a280a9e450027894039e100001d000007300001c8000071000019c000066000016400005800001025000 else
(if j < 2 then
0x1f6000001d7200001f6000001d7000001d7200001f6000001d7200001d520021054000001f5000001d720021054000001f600021054000001f6000001f6000001fc000001f6000001d7000001f5000001f6000001d7000001d7000001f6000001d7200001d7200001fc000001d7000001d7200001fc000001f600021054000001f6000001f6000001fc000001fc00c541d8743b8671783e065005f81800fd05005ea14017a45005e898013986003e51800f926051e45c007347002cc81ae7315005ba14006e45002b894172e16004b61800ed46003b481ae6d150057a14005e450027894039e100001d000007300001c8000071000019c000066000016400005800001021000 else
0x1f6000001d7200001d7200001d7288541d85e025005f81800bd05005ea14017a45003e89403fa16004e618013946004e49807b918028dc01ae3387001cd1c00b328028cc54006e85005b91400ee2500fb85800ad86004b51800ad26020b4680adf050017a14015e45003789403de100001d000007300001c8000071000019c000066000016400005800001025000)) else
(if j < 5 then
(if j < 4 then
0x1fc000001f9800001f9800001f9888541f07a027020ec1401ba8702de914017a2500fe85801b986006e518013926010e460083707002ce1c00f34702dcc9c06f31900ebc14052e85014b91400ee2500fb858052d86014b518012d26010b4680a9f007cc7a140b5e45003789403de100001d000007300001c8000071000019c000066000016400005800001025000 else
0x5005f81800fd07014ec14017a85005e91400ba2500ee858013986004e51801392700fe460073707001ce1c053347003cc9c03f31900ebc14016e85001b91400ae29012b858012d86003b51800ed2602db4680a5f050057a14005e450027894039e100001d000007300001c8000071000019c000066000016400005800001027000) else
(if j < 6 then
0x5005f81800bd07014ec14017a85005e914017a27014e85800b986004e51800b92601fe460077707001ce1c053347003cc9c03f31900ebc14006e85005b91400ee2500fb85800ad86004b51800ad2900eb4680a9f050017a14015e45003789403de100001d000007300001c8000071000019c000066000016400005800001027000 else
0x5005f818007d07014ec1400ba85005e914017a2501be858013986004e518013926012e460073707001ce1c053347003cc9c03f31900ebc1400ae85003b914016e2501bb858006d86001b518012d26014b4680a9f050027a1400de45005789406de100001d000007300001c8000071000019c000066000016400005800001027000))) else
(if j < 11 then
(if j < 9 then
(if j < 8 then
0x1fc000001fc800001f70000c070000001f8800001fc000001fc800001f6000001d7000001f6000001fc80022054000001f7000001d7000001f6000001c7200001f590c404308000c070000001f6000001c7200001c730e220c410e220c4000001f8800001fc800001f590810245000001fc000001b8c00001fc000220541120c0b01120c0b0000001b8c00001b8c88541f07619c662f23c46602df414017a87014e91401ba2500fe858013986006e51801b926028e460083707001cd1c00b32901fbc14006e85014b914172e2500fb858012d8602db5180b6d26028b4680a5f050017a1403de100001d000007300001c8000071000019c000066000016400005800001021000 else
0x1fc000001ed000001fc000001fc000001ed000001f5000001ed000001d7200001fc000001ed000001f6000001fc000001fc000001d7200001fc000001d7300961f0751b85e046003f41c0b7b05001e91400ba2702de858147986003e51800f920597e441ae738700fcd1c06f32702dcc54172e85001b91400ae2505cb841ae6d86003b51800ed2602db4680a5f007e87a14005e450027894039e100001d000007300001c8000071000019c000066000016400005800001023000) else
(if j < 10 then
0x1fc000001fc000001fc000001fc000001f6000001fc000001fc000001fc000001d7300961f06e1780d800bd0702dec14007a87014e91400fa2702de85800b986051e51800b92601ee441ae738700fcd1c06f32702dcc54006e85014b91400ee2500fb85800ad89012b51800ad26020b4680a9f050017a140b5e45003789403de100001d000007300001c8000071000019c000066000016400005800001024000 else
0x5007f81803fd07020ec1401fa85001e91401fa2500ee85804398600fe51c08392600fe460013707002ce1c00f347007cc9c06f31900ebc1401ee85001b91400ae25011b858042d8600fb5180b6d2600fb4680a5f050077a14005e450027894039e100001d000007300001c8000071000019c000066000016400005800001027000)) else
(if j < 13 then
(if j < 12 then
0x5007f81803bd07020ec14007a85007e91401fa2500fe85803b986010e51807b92600ee460013707002ce1c00f347007cc9c06f31900ebc14006e85007b91400ee2500fb858042d86010b518082d26010b4680a9f050017a1401de45003789403de100001d000007300001c8000071000019c000066000016400005800001027000 else
0x5011f818007d07020ec1403ba8500fe91c083a25011e858007986001e51801b926010e460017707002ce1c00f347007cc9c06f31900ebc14046e8500fb91406ee25011b858006d86001b51801ed26010b4680a9f0500e7a1403de4501b7894045e100001d000007300001c8000071000019c000066000016400005800001027000) else
(if j < 14 then
0x1f6000001d7200001d7200001d7288541d85e025007f81806fd05007ea1401fa45003e89403fa1601ee6180a394601be49806f918004dc1c01f387001cd1c00b3206b9cc54006e85007b91400ee2500fb858082d86028b51806ed2601bb4680a5f050017a1401de45003789403de100001d000007300001c8000071000019c000066000016400005800001025000 else
0x1f6000001d7000001d7200001d7000001f5000001d7000001d7200001d7000001d7288541d8751780d40a7e06003f41403fa4501be8940a7a16006e61800f946003e4980a3918005dc1c01f387001cd1c00b3206b9cc54172e8500fb91406ee25029b85801ed86003b51800ed26028b4680a5f0500e7a1403de4501b7881f85e100001d000007300001c8000071000019c000066000016400005800001024000))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_3850 : Branch 4 0x1e82c03303002900a020700b00d00e 0x7ffbffde8ec7f3ff0fe9fcafef7dfbdfddfe :=
  checkedBranch _ _ _ t4_3850 r4_3850 (by decide +kernel)

def t4_4193 (_j : ℕ) : ℕ :=
0xa418c99043200f003

def r4_4193 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_4193 : Branch 4 0x1e02c03303002900a000700b00d00e 0x7ffbffde7ecff3ff0fe9fcafdf7ffbffdffe :=
  checkedBranch _ _ _ t4_4193 r4_4193 (by decide +kernel)

def t4_4200 (_j : ℕ) : ℕ :=
0x1c

def r4_4200 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_4200 : Branch 4 0x1e02c03303002900a000700b00c00c 0x7ffbffdefecff3ff0fe9fcafff7ffbffcffc :=
  checkedBranch _ _ _ t4_4200 r4_4200 (by decide +kernel)

def t4_4201 (_j : ℕ) : ℕ :=
0x1c

def r4_4201 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_4201 : Branch 4 0x1e02c03303002900a000700a00c008 0x7ffbffdefecff3ff0fe9fcafff7ffaffdffa :=
  checkedBranch _ _ _ t4_4201 r4_4201 (by decide +kernel)

def t4_4202 (_j : ℕ) : ℕ :=
0x1c

def r4_4202 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_4202 : Branch 4 0x1e02c03303002900a0007008008008 0x7ffbffdefecff3ff0fe9fcafff7ff9ff9ffe :=
  checkedBranch _ _ _ t4_4202 r4_4202 (by decide +kernel)

def t4_4203 (_j : ℕ) : ℕ :=
0x1c

def r4_4203 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_4203 : Branch 4 0x1e02c03303002900a0006008008000 0x7ffbffdefecff3ff0fe9fcafff6ffbffdff6 :=
  checkedBranch _ _ _ t4_4203 r4_4203 (by decide +kernel)

def t4_4204 (_j : ℕ) : ℕ :=
0x1c

def r4_4204 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_4204 : Branch 4 0x1e02c03303002900a0004008000000 0x7ffbffdefecff3ff0fe9fcafff5ffbff5ffe :=
  checkedBranch _ _ _ t4_4204 r4_4204 (by decide +kernel)

def t4_4205 (_j : ℕ) : ℕ :=
0x1c

def r4_4205 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_4205 : Branch 4 0x1e02c03303002900a0000000000000 0x7ffbffdefecff3ff0fe9fcafff3ff3ffdffe :=
  checkedBranch _ _ _ t4_4205 r4_4205 (by decide +kernel)

def t4_4206 (_j : ℕ) : ℕ :=
0x102

def r4_4206 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_4206 : Branch 4 0x1e02c0330300280080000000000000 0x7ffbffdefecff3ff0fe8fc8fff7ffbffdffe :=
  checkedBranch _ _ _ t4_4206 r4_4206 (by decide +kernel)

def t4_4207 (_j : ℕ) : ℕ :=
0x1207f818200054240720300500a8a2

def r4_4207 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_4207 : Branch 4 0x1e02c0320300280000000000000000 0x7ffbffdefecff2ff3fedfc6fff7ffbffdffe :=
  checkedBranch _ _ _ t4_4207 r4_4207 (by decide +kernel)

def t4_4218 (_j : ℕ) : ℕ :=
0x11f02804c8100f

def r4_4218 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_4218 : Branch 4 0x1e02c0300300200000000000000000 0x7ffbffdefecff1ff3fe5fcefff7ffbffdffe :=
  checkedBranch _ _ _ t4_4218 r4_4218 (by decide +kernel)

def t4_4224 (_j : ℕ) : ℕ :=
0xe

def r4_4224 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_4224 : Branch 4 0x1e02a0300200300000000000000000 0x7ffbffdefebff7febffdfdefff7ffbffdffe :=
  checkedBranch _ _ _ t4_4224 r4_4224 (by decide +kernel)

def t4_4227 (_j : ℕ) : ℕ :=
0xe9

def r4_4227 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_4227 : Branch 4 0x1e0290340280200100000000000000 0x7ffbffdefe9ff7febfedfdefff7ffbffdffe :=
  checkedBranch _ _ _ t4_4227 r4_4227 (by decide +kernel)

def t4_4229 (_j : ℕ) : ℕ :=
0xe9

def r4_4229 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_4229 : Branch 4 0x1e0290320200280100000000000000 0x7ffbffdefe9ff3fe3fedfdefff7ffbffdffe :=
  checkedBranch _ _ _ t4_4229 r4_4229 (by decide +kernel)

def t4_4233 (_j : ℕ) : ℕ :=
0x4000e018

def r4_4233 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_4233 : Branch 4 0x1e02903102302401c0000000000000 0x7ffbffdefe9ff1fe3fe5fdefff7ffbffdffe :=
  checkedBranch _ _ _ t4_4233 r4_4233 (by decide +kernel)

def t4_4237 (_j : ℕ) : ℕ :=
0xe

def r4_4237 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_4237 : Branch 4 0x1e02903102202501a0000000000000 0x7ffbffdefe9ff1fe2fe5fdafff7ffbffdffe :=
  checkedBranch _ _ _ t4_4237 r4_4237 (by decide +kernel)

def t4_4240 (j : ℕ) : ℕ :=
(if j < 2 then
(if j < 1 then
0x124e56a2d301289c9ca26320094128220440880f81f03e174188481b634cdcaa14704623b475778038161fe3f80e4188221b6380a00221c08b41682b19a330128db2bc5001295e4f29f4128db2bc5001295e4f25001295e04a8753c5070124e404990501418010c900432001003a0b410014831932086401e0060251319001236c9c82544c874128220440882e80e058d05a002d0440880f81f03e174240481c634c9f8310604623b47577807c0f848090120710d327e8e02e82f8ed1d40701b084700df9b92800887022d48844cd714004a5793cbef1d240c0493969f40c04a27272898c802504a0881102203e07c0f85d0901206d0d327e0c4181188ed1d5de00e0587f8fe0390440880f81f03e120240481b034c9fa380ba0be3b475778174161fe3f86e4a00221c08b52209335c574dc94004a5793ca783725001295e4f26e412a1d23d4080493901264201d01004324010c800400e8001c4ecfa67fcfe else
0x320094128220440880f81f03e174189b92ce1206993f4704623b475778038161fe3f80e4189b903e07c0f848090120b30d327e8e02e82f8ed1d5de05d058088701fc0720ec9d93a3720881102203e07c0f85d090120b20d327e0c4181188ed1d5de00e0587f8fe0390440880f81f03e120240482c634c9fa380ba0be3b475778174161fe3f86e4a00221c08b52209304a578aead13720881102203e07c0f848090120b08d327e8e02e82f8ed1d5de05d0587f8fe0390ba0fc1295e4f46e412a1d23d4380493901264286d0c004324010c800400e85d0aa12070014831932086401e0060251319001236c9c82544c874128220440882e80e058d05a002d0440880f81f03e1741884829034cdcaa14704623b4757780c40701b034878af82203e07c0f85d090120a38d327e0c4181188ed1d5de01f03e1202404828c34c9fa380ba0be3b475372038fe85f172af0a00221c08b460930a105001295e4f33b074903) else
(if j < 3 then
0x4f23a8749030124e5682cf01289c9ca26320094128220440882e80e058d05a002d0440880f81f03e174188481b634cdcaa14704623b4757780c40701b034878af8221b6380a00221c08b416847530fe4128db2bc5001295e4f29f4128db2bc5001295e4f25001295e04a8753c5070124e4049906952c0010c900432001003a24dd20ad11038070014831932086401e0060251319001236c9c82544c874128220440882e80e058d05a002d0440880f81f03e174189b92f21206993f4704623b4757780c40701b034878af9b903e07c0f85d090120bc0d327e0c4181188ed1d5de01f03e120240482ee34c9fa380ba0be3b4753725000f8d149c0e8f88221c076860930a10088110220ba038163416800b41122639a0880f81f03e174240482d234c9f8310604623b47577807c0f848090120b40d327e8e02e82f8ed1d4dc80e3fa17c5cabc2800887022d1823cc1295e902a80749030124e68850f01289c9ca26 else
0x700e01c00520c64c821900780180944c640048db2720951321d04a174110220ba07c0f85d062120bd8d3372a851c1188ed1d40701b0847f8fe0220ba07c0f85d090120bd0d327e0c4181188ed1d41881b0847f8a00221c08b43e09f2765001295e))

def r4_4240 (j : ℕ) : ℕ :=
(if j < 9 then
(if j < 4 then
(if j < 2 then
(if j < 1 then
0x6f else
0x19f) else
(if j < 3 then
0x7f0001020c8001020c8000007b500000774800007f0000007f0000007b100000770801020c8000007ca800007ca800007b900000778801020c8000007f4000007e9000007e8801020c8000007ca800007ca800007b900000778801020c8000007f4000007d9000007d8800007b5000007b9000007b9000006b900000778800006b9000007b5000007b1000007f080000774800007788000077880000778800006788000067880000774800007f100000770800007f0001020c8001020c8000006b90000067880000678800007f0000007f0000007f0000007f0000007f4000007f4000007b500000774800007f0000007d4000007f0000007f0000007b1000007e9000007d9000007b1000007f1000007f0000007f0000007f0000007f000000770800007e8800007d8800007f080000770800007f0000007f0000007f0000007f0408c87c1e8761b85e0f83d0f13c295005f214017c45005f094047c15006ea1401ba45006e89404ba16006d61801f546007d498177517005ce1c01f347007cc9c177316006b618052d46069b498052d17005ae1c052b47069ac9c052b1500779000007400001cc00007200001c4000067000019000005800001361000 else
0x6f)) else
(if j < 6 then
(if j < 5 then
0x7e880000778800007ea000006ea80000778800006788000067880000770800007ea0000067880000678800007f0000006ea80000770800007f0000007f0408c87a1783e0f0914007e05007f21401fc45005f094047c1701bec14007a85001e91401ba2501ee860013706001d61801f546007d49803f517005ce1c01f347007cc9c06f316001b618052d46069b49803ed17005ae1c1a6b4701bac9c06eb150017a14005e4500778800007400001cc00007200001c4000067000019000005800001366000 else
0x6f) else
(if j < 7 then
0x19f else
(if j < 8 then
0x19f else
0x19f)))) else
(if j < 14 then
(if j < 11 then
(if j < 10 then
0x19f else
0x6f) else
(if j < 12 then
0x19f else
(if j < 13 then
0x7cb000007ca000007cb000007c9000007ea000007ea000007ea000006ea800007ca000007e2000007ca000007cb000007b600000776000007ea000006ea800007cb000007ca000007cb000007c9000007d9000007d9000007d9000006d9800007c9000007cb000007c9000007d1000007b500000775000007d9000006d9800007ea000007b6000007d9000007b5000007d9000007d9000007d9000030c8000007ea00000776000007d900000775000007d9000007d9000007d9000030c8000007ea000007ea000007d9000007d9000007d9000007d9000007f0000007f0000006ea800006ea800006d9800006d9800030c8000030c8000007f0000006d180cc87a1e2761d16e1783e0f0a14007e05002f21400bc25011f054007a85001e91407ba16001d61804f54605dd49803f517002ce1c17734701fcc9c06f316001b618052d46069b49803ed17002ae1c1a6b47020ac9c06eb150017a14005e4500278800007400001cc00007200001c4000067000019000005800001362000 else
0x19f))) else
(if j < 16 then
(if j < 15 then
0x7ca800007b9000007ea000006eb000007b9000006b9000006b9000007b1000007ea000006b9000006b9000007f0000006eb000007b1000007f0000007f0408c87a1b83e0f1114007e05014f21401fc45005f094047c1701bec14007a85001e91407ba25012e858007586007d51800f52605dd45c04738705dcd1c06f32701bcc64042f06001b618052d46003b498052d17011ae1c052b4701bac9c052b150017a14005e4501478400007400001cc00007200001c4000067000019000005800001366000 else
0x6f) else
(if j < 17 then
0x19f else
(if j < 18 then
0x6f else
0x7ca800007ca800007bc001020c8000007ec000007ca800007ca800007bc001020c8000007dc000007bc000007bc000007b5000007bc000007b5001020c8001020c8000007bc00000678800007f0000007ec000007dc000007b5000007f0000007d4408c87a1d86e0f83d05501bf814017c85005f114017c2501bf05401ba85006e91401ba2501be85801f586007d51801b52605dd45c01f387007cd1c01732705dcc6403af06014b618052d46006b498052d17014ae1c052b47005ac9c052b15007791406de2501b78400007400001cc00007200001c4000067000019000005800001365000)))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_4240 : Branch 4 0x1e0290310220240180006008008000 0x7ffbffdefe9ff1fe2fe4fd8fff7ffbffdffe :=
  checkedBranch _ _ _ t4_4240 r4_4240 (by decide +kernel)

def t4_5079 (j : ℕ) : ℕ :=
(if j < 1 then
0x1e6bb02e82244c7341105d03e07c2e8480905846993f0620c08c4768ea0c40d8423fc500110e045a1f0498252bc8b2760e92060249cad45a60251393944c640128250440881105d01c0b1a0b4005a0881101f03e07c2e831372520240d327e8e08c4768eaef01880e0360690f15f37207c0f81f0ba120241471a64fc188302311da3abbc03e07c240480905186993f47017417c768ea6e4a001f1a29381d1f1044380ed0c1261422769b90440881105d01c0b1a0b4005a0881101f03e07c2e84809038c6993f0620c08c4768eaef00f81f090120240e21a64fd1c05d05f1da3a80e036108e01bf372500110e045a910898252bc575689b90440881101f03e07c2e8480903686993f0620c08c4768eaef00702c3fc7f01c82204407c0f81f090120240d81a64fd1c05d05f1da3abbc0ba0b0ff1fc372500110e045a910498252bc574dc82543a47a8b809272024c8516a2a0086480219000801d0ba154268a513 else
0x1c0380700e002906326410c803c00c04a263200246d93904a8990e8250ba0881105d03e07c2e831372590240d327e8e08c4768ea0380d8423fc7f0dc85d03e07c2e84809058c6993f0620c08c4768ea0c40d842044380fe039)

def r4_5079 (j : ℕ) : ℕ :=
(if j < 5 then
(if j < 2 then
(if j < 1 then
0x19f else
0x19f) else
(if j < 3 then
0x7b4000007f4000007b4000007f4000007b4000007b4000007e6000007d6000007b4000007f4000007cb000007e4000007cb000007ce001020c8000007ca000007ca000007e4000007b4000007e4000007e4000007ce000007b4000007b4000007ce000007ce000007b4000007f4000007cb000007ce000007cb000007d4001020c8000007ca000007ca000007d4000007b4000007ce000007b4000007d4000007d4000007b4000007ce000007ce000007b4000007b4001020c8000007b4001020c8000007b4000007b4201020c8201020c8000007b4000007e6000007ca000007ce000007ca000007ce201020c8000007ca000007ca000007e6000007d6000007ca000007ce000007ca000007ce201020c8000007ca000007ca000007d6000007b4000007e4000007b4000007d4000007b4000007b4000007e6000007d6000007b4408c87c1e8791d8751b85a95a3d095013f11400bc25011f05404fa45002e89404ba16013d61804f54605dd49804b517013ce1c04f34705dcc9c04731901bbc181a6d8901bb49804ad17069ae2406eb27011ac680b1f050017914009e2a02c78400007400001cc00007200001c4000067000019000005800001361000 else
(if j < 4 then
0x19f else
0x6f))) else
(if j < 7 then
(if j < 6 then
0x19f else
0x19f) else
(if j < 8 then
0x7e2000007c3000007cb000007c3000007b6000007764282100c800007c3000007cb000007c9000007cb000007f1000007f1000007f1000007cb000007c9000007cb000007c9000007d9000007d9000007d9000007c3000007cb000007c9000007d1000007d9000007d9000007d9000007b6000007f1000007d9000007d90000073c8000073c800007d900000776000007f1000007d9000007d90000073c8000073c800007d94a82100c800007f1000007d9000007d9000007d9000007d9000007f0404c8789e1761d16e1783e075001f818007d06006f214047c15001ea14007a4502ae858007586001d518177526013d45c00b38705dcd1c07f32701bcc58006d86001b5181a6d26014b45c00ab87069ad1c082b2701bac54005e85001791400de2502d78400007400001cc00007200001c4000067000019000005800001363000 else
(if j < 9 then
0x6f else
0x7cb000007cb0000077c001020c8000007ec000007cb000007cb0000077c001020c8000007dc0000077c0000077c000007748000077c00000774801020c8001020c80000077c000006b9000007f0000007ec000007dc00000774800007f0000007d4408c87a1d85e0f83d05501bf814047c85011f11406fc25011f05404ba85012e91406fa25012e86000b706007d61801f546007d49804b517007ce1c01f347007cc9c047316014b618052d46069b49804ad17014ae1c052b47069ac9c046b15014791406de2501b78400007400001cc00007200001c4000067000019000005800001365000))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_5079 : Branch 4 0x1e0290310220240180004008000000 0x7ffbffdefe9ff1fe2fe4fd8fff5ffbff5ffe :=
  checkedBranch _ _ _ t4_5079 r4_5079 (by decide +kernel)

def t4_5400 (j : ℕ) : ℕ :=
(if j < 1 then
0x6800b4188221b63800f81f03e174188482c634cdcaa14704623b4757780c40f848090120b08d327e8e02e82f8ec5000f8d149d2285c8221c0aec6091335c574128db2bc088110220ba038163416800b41102203e07c0f85d062120a40d3372a851c1188ed1d5de03101c06c0d21e2be0880f81f03e1742404828e34c9f8310604623b47577807c0f848090120a30d327e8e02e82f8ed1d4dc80e3fa17c5cabc2800887022d1824c01295e9db3b0128db2bc0881102203e07c0f85d062120718d3372a851c1188ed1d5de00e0587f8fe0390620880f81f03e120240481c434c9fa380ba0be3b475778174161fe2800887022d0f822c1295e48a0881102203e07c0f85d0901206d0d327e0c4181188ed1d5de00e0587f8fe0390440880f81f03e120240481b034c9fa380ba0be3b475778174161fe3f86e4a00221c08b52209304a57812a1d5a27ac049390126424e49b004324010c800400e8d319630c5e8cd18 else
0x700e01c038070014831932086401e0060251319001236c9c82544c8741285d0440882e83101c06c0d51da380882e81f03e174189b92d21206993f4704623b475372038fe85f1728782e81f03e174188482d034cdcaa14704623b47503e174240482ce34c9f8310604623b14003e3452748a9d4088701bf6a24514785d044898e68220ba07c0f85d062120b30d3372a851c1188ed1d40f85d090120b20d327e0c4181188ec038febbc9fa33ca00221c08b4928ad04a579fccee1d240c0493975546c04a27272898c802504a088110220ba03816341)

def r4_5400 (j : ℕ) : ℕ :=
(if j < 7 then
(if j < 3 then
(if j < 1 then
0x19f else
(if j < 2 then
0x19f else
0x19f)) else
(if j < 5 then
(if j < 4 then
0x19f else
0x7b4000007ea000007b4000007e200000775000007f2000007b4000007ea000007cb000007ea0000076a0000076b000007ca000007e4000007b4000007ea000007b4000007aa000007ea201020c8000007b4000007e20000076a000007aa0000076a0000076a000007ca000007e6000007750000076b000007ea0000076a0000066b800007cb00000775000007f2000007ca201020c8000007ca000007cb000007ca001020c8000007b4000007e4000007b4000007e600000775001020c8000007b4408c87c1e86e16a5a55a3d076006f21404fc45002f094047c17002ec1c017a85001e901eaba2501ee858007586013d51817752600fd45c00b38705dcd1c00b32701fcc640b6f06001b61803ed17002ae1c00ab27020ac680b1f050017914009e2a02c78400007400001cc00007200001c4000067000019000005800001363000) else
(if j < 6 then
0x19f else
0x19f))) else
(if j < 10 then
(if j < 8 then
0x6f else
(if j < 9 then
0x19f else
0x7cb000007e2000007c9000007cb000007cb000007c9000007f2000007f2000007e2000007e2000007c3000007cb00000772000007c3000007b200000772000007c9000007c3000007cb000007c9000007c3000007cb000007f2000007f2000007cb000007cb000007c9000007cb000007d2000007c9000007f2000007f2000007cb00000772000007c3000007d2000007d2000007c3000007b200000772000007c9000007c3000007cb000007c9000007c3000007cb000007f2000007f2000007f2000007b2000007f2000007f2000007b2000007f20000073c8000073c800007f200000772000007f2000007f200000772000007f20000073c8000073cc04c87a1e2785d8749d16e178201f93e05001f21403fc15001ea1403fa1601fd61817754601fd49807b51701fce1c17734701fcc9c077316020b6181a6d46020b49807ad17020ae1c1a6b47020ac9c076b107e47c14005e8502d791400de2500f78400007400001cc00007200001c4000067000019000005800001362000)) else
(if j < 12 then
(if j < 11 then
0x7cb000007ca000007ca000007cb000007ea000007ea000007ea000007ca000007e2000007cb000007c3000007ea000007ea000007ea000007ca000007cb000007cb000007c3000007f2000007f2000007f2000007cb000007c3000007c3000007d1000007b5000007754301200c800007ea000007ea000007f2000007b50000073c8000073c800007ea000007ea000007ea000007f2000007750000073c8000073c800007ea000007ea000007ea000007f24b01200c800007ea000007ea000007f0408c87a1e2749d16e1783e075002f81400bc85002f0940a7c17002ec1c017a8501ee858007586013d51817752600fd45c00b38705dcd1c00b32701fcc58006d86014b5181a6d2600fb45c00ab87069ad1c00ab27020ac54009e850037914009e2502d78400007400001cc00007200001c4000067000019000005800001363000 else
0x6f) else
(if j < 13 then
0x7ca800007ea000007ea000007ec000007ea000007b5000007ea000007b5000007ea000007ea000007f0000007f0000007ec000007b5000007f0000007d4408c87a1b83e0f411400fe05005f21401fc407c6f0940a7c1700eec1407ba85003e91400fa2501ee858007586007d51800f52605dd45c03b38705dcd1c07f32700ecc6403af06001b618052d46003b498052d17011ae1c052b47020ac9c1a6b15003791400de2502d78400007400001cc00007200001c4000067000019000005800001366000 else
0x7cb000007ea000007ea000007ec000007ea00000774800007ea00000774800007ea000007ea000007f0000007f0000007ec00000774800007f0000007d4408c87a1783e0f411403fe05011f214053c45029f081f17c17002ec1407ba8500fe91407ba2500fe86000b706001d61801f546007d49803f517005ce1c01f34705dcc9c07f316001b618052d46069b49803ed17002ae1c1a6b47002ac9c082b1500f79140b5e2500f78400007400001cc00007200001c4000067000019000005800001366000))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_5400 : Branch 4 0x1e0290310220240180000000000000 0x7ffbffdefe9ff1fe2fe4fd8fff3ff3ffdffe :=
  checkedBranch _ _ _ t4_5400 r4_5400 (by decide +kernel)

def t4_5811 (_j : ℕ) : ℕ :=
0x11f

def r4_5811 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_5811 : Branch 4 0x1e0290310200200180000000000000 0x7ffbffdefe9ff1fe1fe1fdefff7ffbffdffe :=
  checkedBranch _ _ _ t4_5811 r4_5811 (by decide +kernel)

def t4_5812 (_j : ℕ) : ℕ :=
0x12e

def r4_5812 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_5812 : Branch 4 0x1e0290300200200100000000000000 0x7ffbffdefe9ff0fe3fe5fd6fff7ffbffdffe :=
  checkedBranch _ _ _ t4_5812 r4_5812 (by decide +kernel)

def t4_5814 (_j : ℕ) : ℕ :=
0xe9

def r4_5814 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_5814 : Branch 4 0x1e0280340280200000000000000000 0x7ffbffdefe8ff7febfedfcefff7ffbffdffe :=
  checkedBranch _ _ _ t4_5814 r4_5814 (by decide +kernel)

def t4_5816 (_j : ℕ) : ℕ :=
0xe9

def r4_5816 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_5816 : Branch 4 0x1e0280320200280000000000000000 0x7ffbffdefe8ff3fe3fedfcefff7ffbffdffe :=
  checkedBranch _ _ _ t4_5816 r4_5816 (by decide +kernel)

def t4_5818 (_j : ℕ) : ℕ :=
0xe9

def r4_5818 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_5818 : Branch 4 0x1e0280310200200080000000000000 0x7ffbffdefe8ff1fe3fe5fcefff7ffbffdffe :=
  checkedBranch _ _ _ t4_5818 r4_5818 (by decide +kernel)

def t4_5825 (j : ℕ) : ℕ :=
(if j < 1 then
0x2800887002239a910272634c4df012a2643a094110220620380d85d0594768e02203e07c2404809038c6993f47017417c768ea6e4071fd0be1741621e2800887022d11a1741fb99280094af27957349c04939556aaa930021920086400200749692002906326410c803c00c0480901209412825044898e68221b63802e80e0580887034002e089138e044c7340f81f0ba120240e21a64fc188302311da3a8310366e4a001f1a29381881b0640887002239a2f04c13b274b047490335b0995f80944c640048db27209412825044898e682203e07c2e8480903686993f0620c08c4768ea0c40d80e0587f8a00221c08b43e02203e898fe9b928007c68a4e0741741652344c734a00221c0088e6a44068969228ea04a8990e8250440880f81f090120240d81a64fd1c05d05f1da3a80e036174161fe3f86e4a00221c08b52205d07eb38a00252bc9e515ceb0124e69140aa420086480219000801d200389da8fd1e else
(if j < 2 then
0x74174160221c0088e688d342f99f2d2f04a8990e8250440881880e0361741651da386e40f81f090120241631a64fd1c05d05f1da3a9b928007c68a4e074174160221c09904685d07ee641122639a0880f81f090120241611a64fd1c05d05f1da3a9b901c7f42f85d058878a00221c08b44685d07e094af1cb6f94b804939a5b4b295802192008640020074aa94d2803800a418c99043200f0030120240482504a0941122639a0886d8e00ba038160221c0d000b82244e381131cd03e07c2e83109036c699b95428e08c4768ea07c6d8d128007c68a4e09807c6d8d128007c68a4e28007c6881f3fa0e8280221c0088e68c113e5962d3671d240dbc3776940251319001236c9c82504a0941122639a0880f81f0ba0c4241481a66e550a382311da3a81f0ba120241471a64fc188302311d8071fd778038160cf2800887022d24a0881881f090120241461a64fd1c05d05f1d8a001f1a293a4505d058879131cd else
0x1c03800a418c99043200f0030120240482504a0941122639a0886d8e00ba038160221c0d000b82244e381131cd03e07c2e8313725e0240d327e8e08c4768ea6e42e8480905dc6993f0620c08c01f1a31d5de1b9090120241691a64fd1c05d05e07c68c7537207cfe85f1720887002239b4c4882634c4df074903a60cfd1a00944c640048db27209412825044898e682203e07c2e8313725a0240d327e8e08c4768ea6e4071fd0be0381621e03e898fe81f0ba120241671a64fc188302311d8a001f1a293a4500e0580887026429c088189b9090120241661a64fd1c05d05e07c68c75778174161fe44c7340f81f090120241641a64fd1c05d05f1da3a9b928007c68a4e))

def r4_5825 (j : ℕ) : ℕ :=
(if j < 8 then
(if j < 4 then
(if j < 2 then
(if j < 1 then
0x77880000778800007b9000007e500000778800007e480000778800018380000077880000778800007b9000007d500000778800007d48000077880001838000007b9000007b900000739800007390000073980000738800007b9000006bb000007e5000007d500000739000007b10000073900000739800007b9000006bb000007788000077880000739800007390000073980000738800007788000067a800007e4800007d480000738800007398000073880000770800007788000067a8000077880000778800007b9000007b90000077880000778800007f0000007f00000183800001838000006bb000006bb0000067a8000067a800007f000000672806387a1d86e1b15e170be0f221400be0500eda1401f64500ed85801f586007d51801f52605dd45c01f387007cd1c01f32705dcc5400ae85014b91400ae26014b618052d46069b498052d17014ae1c052b47069ac9c052b150027a14009e2500e78400007400001cc00007200001c4000067000013400004c00001022000 else
0x7f) else
(if j < 3 then
0x7f else
0x6ea00000778800006ea000007e20000077880000739800007788000067a800006ea00000778800006ea000007f0000007e20000067a800007f0000007f0402387a1783e0f211403be0701cec2000f705007da1401f645007d89403b616007d61801f546007d498043517007ce1c01f347007cc9c07331501eba14052e4501eb894046e16014b618052d46069b498042d1701cae1c1a6b4701cac9c072b1500e7a14079e2500e78400007400001cc00007200001c4000067000013400004c00001026000)) else
(if j < 6 then
(if j < 5 then
0x7f else
0x7f) else
(if j < 7 then
0x7f else
0x7f0000007e6000007d50010083800100838000007f0000007f0000007e2000007d1000007e6000006ea000007d9000007ea000007ea000006ea000007e6000007e2000007f1000007d5000007d9000006d9000007d9000007d9000006d9000007d5000007f2000007d100100838000007ea000007d9000007398000073980100838000007f4000007ba000007b900100838000007ea000007d9000007398000073980100838000007f40000077a00000779000007f0000006ea000006d90010083800100838000006d9000007f0000007f0000007f0000007f0000007e6000007d5000007f4000007f4000007f000000774000007f0000007f0000007e2000007e2000007f2000007ba0000077a000007f0000007f0000007f0000007f0000007d1000007f1000007d1000007b900000779000007f0000007f0000007f0000007f0402387c1e8761b85e0f83d0f23c495013da1404f64501fd894047616013d61804f54605dd49804351701fce1c17734701fcc9c073315014ba14052e45020b894046e16014b618052d46069b498042d17020ae1c1a6b47020ac9c072b1501178400007400001cc00007200001c4000067000013400004c00001021000))) else
(if j < 12 then
(if j < 10 then
(if j < 9 then
0x6ea000007b9000006ea000007e2000007b900000739800007b9000006bb000006ea000007b9000006ea000007f0000007e2000006bb000007f0000007f0404387a1b83e0f211400be0701cec1407b685007d91401762501ed85801f586007d51801352605dd45c07338705dcd1c07332701ccc6403ef05002ba14052e45002b894052e16014b618052d46004b498052d17014ae1c052b4701cac9c052b150027a14009e2501e78400007400001cc00007200001c4000067000013400004c00001026000 else
0x18f) else
(if j < 11 then
0x18f else
0x18f)) else
(if j < 14 then
(if j < 13 then
0x18f else
0x7f) else
(if j < 15 then
0x7f else
0x7f))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_5825 : Branch 4 0x1e0280300230250060007008008008 0x7ffbffdefe8ff0fe3fe5fc6fff7ffbffdffe :=
  checkedBranch _ _ _ t4_5825 r4_5825 (by decide +kernel)

def t4_6526 (_j : ℕ) : ℕ :=
0x700e01c00520c64c82190078018090120241282504a174112271c0898e685d03e36c6894003e3452703103612c110e004473432834a774ea9c8e9206d61aba3e012898c80091b64e41282504a089131cd0441740702c682500110e045a05c1101f44c7f40f85d090120a30d327e0c4181188ec5000f8d149d2280f848090120718d327e8e02e82f8ec038fe80e03610948a2639a500110e00447352209f2cb169b382544c8741282204407c0f85d062120710d3372a851c1188ed1d40701b01c0b0ff1fc04407c0f85d0901206d0d327e0c4181188ed1d41881b01c0b0ff1400443811687c04407c0f8480901206c0d327e8e02e82f8ed1d4dc94003e3452703a0ba0b13294004438116940044380111cd488260ec94004a5793ccd01100249cd38a6f4d8010c900432001003a6b4d299d32

def r4_6526 (j : ℕ) : ℕ :=
(if j < 2 then
(if j < 1 then
0x7e4000007e4000007f080000778800007788000077080000774000007e4000007e420100838000007788000077880000768800007e4000007f0a0100838000007388000073880000739800007388010083800000778800007788000073880000739800007398000073880000774000007788000077880000739800007398000065b80000758800007d50000077080000768800007388000073880000758800007388000077480000774000007e40010083800000774000007d50000077480000774402387c1e86637856558bd07702dec2000b708020da1401f64076ad89403b616007d61801f546007d498043517007ce1c01f347007cca407ee85014b91400ae25011b858052d86014b5181a6d26010b45c1a6b8900fad280a9f0a02a7914009e2500e78400007400001cc00007200001c4000067000013400004c00001023000 else
0x7788000077880000778800007e60000077880000739800007788000077c0000077880000778800007f0000007f0000007e60000077c000007f000000774402387a1783e0f411403fe07002ec2000b705007da1401f645007d89403f616007d61801f546007d49804351705dce1c01f34705dcc9c07f315014ba01b96e4502cb894046e16014b618052d46069b498042d17002ae1c1a6b47002ac9c082b1500f79140b5e2500f78400007400001cc00007200001c4000067000013400004c00001026000) else
(if j < 3 then
0x77880000778800007e5000007f08000077880000778800007788000077880000778800007d5000007f0800007788000077880000778800007e5000007d5000007b1000007318000073980000731c388080e000007f0800007f080000731800007398000073880000739800007f080000778800007788000073980000738800007398000073880000778800007788000077880000731800007398000073880000770800007788000077880000778cb88080e000007f08000077880000778800007f0402387a1d86c5b0de170be075002f82000b708020da1401f646007d61801f546007d49804b517007ce1c01f347007cc9c047315002ba140b2e45002b898052d86014b5181a6d26012b45c052b87014ad1c1a6b27011ac54009e8502d7914009e2501b78400007400001cc00007200001c4000067000013400004c00001023000 else
(if j < 4 then
0x7f else
0x7f)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_6526 : Branch 4 0x1e0280300230250060006008008000 0x7ffbffdefe8ff0fe3fe5fc6fff6ffbffdff6 :=
  checkedBranch _ _ _ t4_6526 r4_6526 (by decide +kernel)

def t4_6749 (j : ℕ) : ℕ :=
(if j < 1 then
0x9051c6993f0620c08c01f1a31d41881b0840887002239a0e449ace458610749031963293e00944c640048db27209412825044898e68220ba038163410ba038160221c0d003102203e898fe9b90ba121132a10620c03181f1a2f90549b901c7f40701b0c0995131cd03e07c2e8480905186993f0620c08c4768ea0c40d9b928007c68a4e06206c190221c0088e68bc31498d3137c04a8990e8250440880f81f0ba0c4dc8e309034c9fa382311da3a80e036038161fe3f86e40f81f0ba120240e21a64fc188302311da3a831036038160221c07f01c9b903e07c240480903686993f47017417c768ea6e4a001f1a29381d05d05808870264372088e685409d4201122639a0880f81f0ba120240d81a64fc188302311da3a831036038161fe2800887022d0f80880fa263fa6e4a001f1a29381d05d05948d131cd2800887002239a9101a0252bc916a1d420124e6a0d40a7e0086480219000801d3e8a914e9ed3c else
0x700e01c03800a418c99043200f0030120240482504a0942e82244e381131cd0ba6e42e848)

def r4_6749 (j : ℕ) : ℕ :=
(if j < 3 then
(if j < 1 then
0x7e6000007ec000007ec000007ec000007e6000007ec000007398000073980100838000007bc000007ec0000073980000739801008380000077c000007ec0010083800100838000006d9000007f0000007e6000007bc0000077c000007f000000774402387a1b85e0f83d055003f81c00bb05013da1400f645003d894047616013d61804f54605dd498043517002ce1c177347002cc9c07f315014ba1400ee45003b894046e16014b618052d46069b498042d17002ae1c1a6b47002ac9c082b15003791400de2501178400007400001cc00007200001c4000067000013400004c00001025000 else
(if j < 2 then
0x7e4000007e4000007b9000007b1000007d4800007f100000774000007e4000007e4000007b9000007a9000007b920101038000007e4000007b9000007b900000739800007390000073980000739000007b4000007b1000007a900000739000007390000079900000739000007b5000007d4800007b900000739800007990000069b80000739800007d4800007f120101038000007390000073900000739800007390010103800000774000007e4000007b4000007b5000007d48010103800000774404387c1e86e199663593d07702dec20083685007d91401762500ed85801f586007d51801352605dd45c177388003cd2403af0901fba14052e45002b881ba6e16014b618052d46004b498052d17014ae1c052b47014ac680a9f0a02a7914009e2500e78400007400001cc00007200001c4000067000013400004c00001023000 else
0x7b9000007b9000007b9000007e6000007b900000739800007b9000007bc000007b9000007b9000007f0000007f0000007e6000007bc000007f000000774404387a1b83e0f411400fe0700eec1401f680766d91401762502bd85801f586007d51801352605dd45c03b38705dcd1c07f32700ecc6403af05014ba1400ee45003b894052e16014b618052d46004b498052d17069ae1c052b47020ac9c1a6b15003791400de2502d78400007400001cc00007200001c4000067000013400004c00001026000)) else
(if j < 4 then
0x7b9000007b9000007b9000007b9000007f1000007e4800007b9000007b9000007b9000007b9000007b9000007f1000007d4800007b9000007b9000007b900000739800007390000073900000739800007b9000007b9000007b900000739000007b10000073980000731800007b9000007f1000007f100000739000007398000073980000731800007f1000007e4800007d480000739800007318000073180000770c404100e000007b9000007b9000007b9000007b9000007f14c04100e000007f0404387a1d86e1b15c570be07500ef81403b68502bd91403b616007d61801f546006d498177517007ce1c01f347005cc9c17731900ebc2407ee85014b918052d86014b51801ad26014b45c052b87014ad1c016b27014ac54039e8502d791406de2500e78400007400001cc00007200001c4000067000013400004c00001023000 else
(if j < 5 then
0x7f else
0x7f)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_6749 : Branch 4 0x1e0280300230250060004008000000 0x7ffbffdefe8ff0fe3fe5fc6fff5ffbff5ffe :=
  checkedBranch _ _ _ t4_6749 r4_6749 (by decide +kernel)

def t4_7032 (j : ℕ) : ℕ :=
(if j < 1 then
0x2c834c9fa380ba0be3b14003e3452714003e3440f9fd0742f8110e0044735a8d50a9f53a6e02544c874128220440c40701b01c0b28ed1c04407c0f85d0626e4b18481a64fd1c1188ed1d4dc80e3fa17c0702c43c07c0f85d062120b08d3372a851c1188ed1d40f85d090120a40d327e0c4181188ec5000f8d149d2280702c044380dfb510440c4dc848090120a38d327e8e02e82f03e3463abbc0ba0b0ff03103e1202404828c34c9fa380ba0be3b14003e3452748a0ba0b0110e02be07c0f848090120718d327e8e02e82f8ed1d4dc94003e3452703a0ba0b0110e0044734468a5786089131cd04407c0f85d062120710d3372a851c1188ed1d40f85d0901206d0d327e0c4181188ec038febbc01c0b067940044381169250440c40f8480901206c0d327e8e02e82f8ec5000f8d149d2282e82c43c898e6940044380111cd4881381295e4c553495809273532a5d4a004324010c800400ea4d48a8f51aa2d44 else
0x700e01c038070014831932086401e0060240480904a0941285d04489c7022639a1740f8db1a2174188482f034cdcaa14704600f8d18ea174240482ee34c9f8310604600f8d103e7f5de4ea044380111cd24a44dc324f1583a481ae9270ba004a263200246d93904a0941282244c7341105d01c0b1a085d01c0b0110e06801881103103e174189b92d21206993f4704623b05d062120b40d3372a851c11803e3463aa700620380d81a19e898e681f03e174188482ce34cdcaa14704623b47503e174240482cc34c9f8310604623b14003e3452748a03e12024048)

def r4_7032 (j : ℕ) : ℕ :=
(if j < 8 then
(if j < 4 then
(if j < 2 then
(if j < 1 then
0x7e4000007e4000007f4000007b4000007b4800007f4000007740000077480000774000007e4000007e400100838000007e42010083800100838000007e420100838000007e4000007f4001008380000073a800007b4000007388000073a8000073c80000738800007b4000007b4000007e4000007b4000007b40000073c8000073c800007e40000073c800007b4000007b4a0100838000007388000073c80000738800007388000073c80000738800007b4800007f4001008380000073a8000073c800007388000073a80000774000007388000077400000774000007e40000073c800007e40000073c80000774000007740000073c8000077400000774a0100838000007388000073c80000738800007388000073c800007388000077480000774000007e4000007b4000007b4000007b480000774000007740000077480000774402387c1e86e1b4663785d158bd097003ec1400764501fd89407761601fd61817754601fd49807351705dce1c00f347003cc94006e45020b894076e16020b6181a6d46020b498072d17069ae1c00eb47003aca80a9f0500179280a9e2500e78400007400001cc00007200001c4000067000013400004c00001021000 else
0x7cd000007cd000007f2000007e2000007f2000007f2000007e2000007f2000007cd000007cd000007f2000007d2000007f2000007f2000007d2000007f2000007f2000007f20000073a800007b2000007388000073a8000073a80000738800007e2000007d2000007b2000007b2000007328000073a800007d200000732800007f2000007f200000738800007328000073a80000738800007328000073a800007f2000007f20000073a8000073a800007388000073a8000077200000738800007e2000007d20000073a800007d200000732800007720000077200000732800007f2000007f200000738800007328000073a80000738800007328000073ac02387a1d86e1b26c3785c970a01f93e05001da1400f62601fd61817754601fd49807b51701fce1c17734701fcc9c077315001ba1400ee26020b6181a6d46020b49807ad17020ae1c1a6b47020ac9c076b107e47c14005e8502d791400de2500f78400007400001cc00007200001c4000067000013400004c00001022000) else
(if j < 3 then
0x7d5000007dc000007dc000007dc000007d5000007dc0000073a8000073a80100838000007bc000007dc0000073a8000073a801008380000077c000007dc0010083800100838000006ea000007f0000007d5000007bc0000077c000007f00000077440238761b85e0f83d055003f818007d0501fda1400f645003d89407b616001d61800754605dd49804f51701fce1c17734701fcc9c073315020ba1400ee45003b89407ae16001b618006d46069b498052d17020ae1c1a6b47020ac9c072b15003791400de2501e78400007400001cc00007200001c4000067000013400004c00001025000 else
0x18f)) else
(if j < 6 then
(if j < 5 then
0x18f else
0x18f) else
(if j < 7 then
0x18f else
0x18f))) else
(if j < 12 then
(if j < 10 then
(if j < 9 then
0x18f else
0x7f) else
(if j < 11 then
0x7f else
0x7f)) else
(if j < 14 then
(if j < 13 then
0x7f else
0x7f) else
(if j < 15 then
0x7f else
0x7f))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_7032 : Branch 4 0x1e0280300230250060000000000000 0x7ffbffdefe8ff0fe3fe5fc6fff3ff3ffdffe :=
  checkedBranch _ _ _ t4_7032 r4_7032 (by decide +kernel)

def t4_7447 (_j : ℕ) : ℕ :=
0x100

def r4_7447 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_7447 : Branch 4 0x1e0280300230240040000000000000 0x7ffbffdefe8ff0fe3fe4fc4fff7ffbffdffe :=
  checkedBranch _ _ _ t4_7447 r4_7447 (by decide +kernel)

def t4_7448 (_j : ℕ) : ℕ :=
0x12007018

def r4_7448 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_7448 : Branch 4 0x1e0280300220240000000000000000 0x7ffbffdefe8ff0fe2fe5fc2fff7ffbffdffe :=
  checkedBranch _ _ _ t4_7448 r4_7448 (by decide +kernel)

def t4_7451 (_j : ℕ) : ℕ :=
0x11f

def r4_7451 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_7451 : Branch 4 0x1e0280300200200000000000000000 0x7ffbffdefe8ff0fe1fe1fc6fff7ffbffdffe :=
  checkedBranch _ _ _ t4_7451 r4_7451 (by decide +kernel)

def t4_7452 (_j : ℕ) : ℕ :=
0xf60323980a0f4

def r4_7452 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_7452 : Branch 4 0x1e0200200200200000000000000000 0x7ffbffdefe7fe7ffbffdfdefff7ffbffdffe :=
  checkedBranch _ _ _ t4_7452 r4_7452 (by decide +kernel)

def t4_7458 (_j : ℕ) : ℕ :=
0x6a

def r4_7458 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_7458 : Branch 4 0x1d0200200200000200000000000000 0x7ffbffddfefff7ffbfddffefff7ffbffdffe :=
  checkedBranch _ _ _ t4_7458 r4_7458 (by decide +kernel)

def t4_7462 (_j : ℕ) : ℕ :=
0xfa

def r4_7462 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_7462 : Branch 4 0x1c02e0300300100000000000000000 0x7ffbffdcfefff7ffbfddfdefff7ffbffdffe :=
  checkedBranch _ _ _ t4_7462 r4_7462 (by decide +kernel)

def t4_7464 (_j : ℕ) : ℕ :=
0xfa

def r4_7464 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_7464 : Branch 4 0x1c02d0300300000100000000000000 0x7ffbffdcfedff7ffbfcdfdefff7ffbffdffe :=
  checkedBranch _ _ _ t4_7464 r4_7464 (by decide +kernel)

def t4_7466 (_j : ℕ) : ℕ :=
0xc

def r4_7466 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_7466 : Branch 4 0x1c02c0340380000000000000000000 0x7ffbffdcfecff7ffbfcdfcefff7ffbffdffe :=
  checkedBranch _ _ _ t4_7466 r4_7466 (by decide +kernel)

def t4_7470 (_j : ℕ) : ℕ :=
0x1ed2000700c096

def r4_7470 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_7470 : Branch 4 0x1c02c03303200c0080000000000000 0x7ffbffdcfecff3ff3fcdfcefff7ffbffdffe :=
  checkedBranch _ _ _ t4_7470 r4_7470 (by decide +kernel)

def t4_7476 (_j : ℕ) : ℕ :=
0x6a

def r4_7476 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_7476 : Branch 4 0x1c02c03303100800c0000000000000 0x7ffbffdcfecff3ff1fc9fcefff7ffbffdffe :=
  checkedBranch _ _ _ t4_7476 r4_7476 (by decide +kernel)

def t4_7482 (j : ℕ) : ℕ :=
(if j < 1 then
0x3e07c0f85d0d40be28c500980c40f848090120a38d327e8e02e82f8ec5000f8d149d2285c9621be0880f81e03607c0f848090120a30d327e8e02e82f8ed1d4dc94003e3452703a3e2650a00221c08b48d8a704a5798301e0480881102203e07c0f85d0d40be28c5009807c0f848090120718d327e8e02e82f8ed1d4dc94003e3452703a3e233c670a60440880f81f03e120240481c434c9fa380ba0be3b475778174161fe3f86e4a00221c08b52209304a57812a1d04a09244d55aa8078050091b64e4128220440880f81f03e1743502f8a31402601f03e120240481b434c9fa380ba0be3b4753725000f8d149c0e8f88cf19c2981102203e07c0f8480901206c0d327e8e02e82f8ed1d5de05d0587f8fe1b92800887022d48824d8414004a5793c94004a57812a1d4f05001295e04a8741282423a0249c9d63725001295e4f2078121b904a874128242940249c809320bd2a980219200864552a7c0713b551 else
0x70014821900780180244e325130c8012024128db2bc0880f0210620880f81e0360c40f84803c0c02e82f9665000f8d149c2a4281fe2800887022d0f822c1295e458078120220440880f81f03e1743502f8a31402603103e36c6894003e3452704c096878af87c0620886d8e02800887022d05a0ac1295e04a8741282495156aac81e0140246d93904a0881102203e07c0f85d0d40be28c500980c40f848090120b08d327e8e02e82f8ec5000f8d149d2285c9621be4441882203e07c0f848090120a40d327e8e02e82f8ed1d5de05d0587f8a00221c08b43e08b2ca5001295e4f25001295e04a8753c14004a57812a1d04a0908e809273564128db2bc5001295e4f20781214004a57812a1d04a0908e809272024c8558aa60086480219155eab39e0052086401e006009138c944c3200480904a36caf02203c08411022)

def r4_7482 (j : ℕ) : ℕ :=
(if j < 4 then
(if j < 2 then
(if j < 1 then
0x7e4800007e4800441a0000007d880000778800007e4800007e4800441a0000007d880000778800441a0000441a0000006b9000007d800000778800007d8800007d8800007d8000007c88000075a8000077880000778800007788000075a8000075a911a07c1e86e198de057003ec1401ba85006e91401ba25012e85801b986006e51801b926012e45c01f387003cd1c00f325014ba14046e4505cb894052e16014b618042d4605cb498052d1a01b7c14085e850117914085e250217858085d860107518085d2602174400007400001cc000072000019c000066000016400005800001025000 else
0x3f) else
(if j < 3 then
0x34f else
0x3f)) else
(if j < 6 then
(if j < 5 then
0x3f else
0x34f) else
(if j < 7 then
0x7e4800007e4800441a0000007d8800006f8800007e4800007e4800441a0000007d8800006f8800441a0000441a00000073a000007d8000006f8800007d8800007d8800007d8000007c8800006d9800006f8800006f8800006f8800006d9800006d9911a07c1e86e198be057003ec1401ba85006e91401ba2501ee85801b986006e51801b92601ee45c01f387003cd1c00f32900fbc14052e85014b914076e25014b858052d86014b518072d26014b454085e8505d7914075e250217858085d8605d7518071d2602174400007400001cc000072000019c000066000016400005800001025000 else
0x3f)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_7482 : Branch 4 0x1c02c03303000900a000700a00c008 0x7ffbffdcfecff3ff0fc9fcafff7ffbffdffe :=
  checkedBranch _ _ _ t4_7482 r4_7482 (by decide +kernel)

def t4_7969 (j : ℕ) : ℕ :=
(if j < 1 then
0x5e07c68c7577810937a6e2360c4dc81f03e07c240480905206993f47017417c768eaef02e82c044380fe03907650c1102204407c0f81f0ba1a817c518a01301881f090120241471a64fd1c05d05f1d8a001f1a293a450b92c437c8883104407c0f81f090120241461a64fd1c05d05f1da3abbc0ba0b0ff1400443811687c116094af45a0440881101f03e07c2e86a05f1462804c03e07c2404809038c6993f47017417c768ea6e4a001f1a29381d1f119e3385302204407c0f81f090120240e21a64fd1c05d05f1da3abbc0ba0b0ff1fc372500110e045a910498252bc0950e8290440881101f03e07c240480903686993f47017417c768eaef02e82c3fc7f01c85d07e094af02543a094120e40124e6b01b90440781082204407c0f81f090120240d81a64fd1c05d05f1da3abbc0ba0b0ff1fc372500110e045a910498252bc72c0f0243720950e82504852804939012641cd55f004324010c8abd576ae55b else
0x1c03800a410c803c00c01227192898640090120946d95e0440781083104407c0f01b0626e42401e0601741781f1a32c8438499a407c0f01b06207c2401e06017417cb328007c68a4e152140110e03f84a8568252bc93c0f0240440881101f03e07c2e86a05f1462804c0626e4240480905906993f4701741781f1a31d5de0424de9b88d83137207c0f81f090120241631a64fd1c05d05f1da3abbc0ba0b0110e03f80e41d8252bc0950e8250491feb156103c028048db2720941102204407c0f81f0ba1a817c518a0130189b9090120241611a64fd1c05d)

def r4_7969 (j : ℕ) : ℕ :=
(if j < 5 then
(if j < 2 then
(if j < 1 then
0x7e5000007e5000007e4000007d2000007e4000007e600000779000006f9000007e5000007e5000007e4000007e6000007e4000007ca00000779000006f9000007e4000007e4000007d5000007c6000007e5000007c6000007da000007da000007d2000007e6000007c6000007d2000007c6000006da0000075a000006da000007e4000007e4000007e5000007c6000007cd000007c6000007da000007da000007e6000007ca000007c6000006da000007c6000007ca0000075a000006da0000077900000779000007da0000075a000007da0000075a0000067980000679800006f9000006f9000007da000006da000007da000006da0000067980000679911a07c1e8751d2731ca5e0f8201ed3b05006e89404ba16006e49804b9107b4dc1c007387013cd1c00f32700fcc54082e8505cb914082e2501db858082d8605cb518082d2601cb454085e8505d7914085e2501d7858085d8605d7518085d2601c74400007400001cc000072000019c000066000016400005800001022000 else
0x34f) else
(if j < 3 then
0x7e5000007e5000007da000007d2000007e6000007d2000441a0000007e4000007e4000007e5000007e5000007da000007e6000007ca000007ca000441a0000007e4000007e4000007da000007da0000075a0000075a0000075a0000075a0000075a000007d6000007ce000007d2000007e60000075a000007d20000075a0000075a0000075a000007d6000007e6000007e6000007ca0000075a0000075a000007ca0000075a0000075a000007e6000007ce000007d2000007ca0000075a0000075a0000075a0000075a0000075a000007d6000007ce000441a0000441a00000075a0000075a0000075a0000075a0000075a200441a0200441a0000007e4000007e4000007d6000007d6000007e6000007d6200441a0000007e4000007e4000007e4000007e4000007ce000007e6000007ce000007ce200441a0000007e4000007e4111a07c1e8761d27299a5e0f43b097014ea1401ba25011e85c053986006e498043918021dc1c007387003cca0087315014ba14052e4505cb894046e16014b618052d4605cb498042d1a01b7c14175e4a01b7894045e1605d752806dd2601074400007400001cc000072000019c000066000016400005800001021000 else
(if j < 4 then
0x34f else
0x7e5000007e5000007d9000007d1000007e5000007d1000007e4000007e4000441a0000007e5000007e5000007d9000007e5000007c9000007c9000007e4000007e4000441a0000007d9000007d9000006d9000006d9000006d9000006d9000007d5000007cd000006d9000007d1000007e5000006d9000007d1000006d9000006d9000007d5000007e5000006d9000007e5000007c9000006d9000006d9000007c9000006d9000007e5000007cd000006d9000007d1000007c9000006d9000006d9000006d9000006d9000007d5000007cd000006d9000007e4000007e4000007d5000007d5000007e5000007d5000007e4000007e4200441a0000007e4000007e4000007cd000007e5000007cd000007cd000007e4000007e4200441a0000441a0000441a0000006d9000006d9000006d9000006d9200441a0200441a0000006d9111a07c1e8761d1725995d16c3e097021ea1401ba4501de85c087986006e518073918014dc1c00b387003cd2005331900fbc2403ee4505cb894076e1900fb518172d2601cb454085e8505d7914085e2501d7858085d8605d7518085d2601c74400007400001cc000072000019c000066000016400005800001021000))) else
(if j < 7 then
(if j < 6 then
0x34f else
0x7e5000007e5000441a0000441a0000007da000007d9000007d88000077a000006f9000007e5000007e5000441a0000441a0000007da000007d9000007d88000077a000006f9000441a0000441a0000007d8000007d80000075a000006d9000007d80000075a800006d9800441a0000441a0000007d8000006b9000007d8000007d8000007d80000073a000006b9000007da000007da0000075a000007d8000007d8000007d8000007d80000075a000007da000007d9000007d9000006d9000007d8000007d8000007d8000007d8000007d9000006d9000007d8800007d8800007d8000007d8000007d8000007d8000007c88000075a800006d98000077a0000077a0000075a8000073a0000075a000007d90000075a8000073a000006f9000006f9000006f9000006d9800006b9000007da000006d9000006d9800006f9000006b9111a07c1e8761b866999663783e095012ea1404ba4501ee894047a16012e61804b94601ee498043917014ce14052e85014b914172e25011b858052d86014b518172d26010b454085e8505d7914085e250117858085d8605d7518085d2601074400007400001cc000072000019c000066000016400005800001021000) else
(if j < 8 then
0x3f else
(if j < 9 then
0x34f else
0x3f))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_7969 : Branch 4 0x1c02c03303000900a0007008008008 0x7ffbffdcfecff3ff0fc9fcafff7ff9ff9ffe :=
  checkedBranch _ _ _ t4_7969 r4_7969 (by decide +kernel)

def t4_8382 (j : ℕ) : ℕ :=
(if j < 1 then
0x3e174240481c634c9f8310604623b14003e3452748a9b0588a00221c08b45311004a57ab401e048088110220ba07c0f85d0621a8180449672c80f8db1a25000f8d149c1305ca1e2be1f01102203e07c0f85d0d40be28c500980c40f8db1a25000f8d149c13025a1e2be0886d8e02800887022d05a11c1295e04a8741282496312ab381e0140246d93904a088110220ba07c0f85d0621a8180449672c80f85d090120710d327e0c4181188ec5000f8d149d22a6c1621be4441102203e07c0f85d0d40be28c500980c40f8480901206d0d327e8e02e82f8ec5000f8d149d2285c9621be0880f81f03e1743502f8a31402601f03e120240481b034c9fa380ba0be3b4753725000f8d149c0e8f88cf2800887022d24a2962114004a5793c94004a57812a1d4f05001295e04a8741282423a0249cd6604a36caf14004a5793c81e0485001295e04a8741282423a0249c809321562b280219200864564ac6f7def3dd else
0x700e01c0052086401e006009138c944c3200480904a36caf05d0440882e83103e1741884828c34cdcaa14704623b1b93faef0211fe3f80882e81f03e1741886a06011259cb2)

def r4_8382 (j : ℕ) : ℕ :=
(if j < 2 then
(if j < 1 then
0x7f0800007f4000007d8800006f8800007f4000007d8000007d8000006f8800007d8800007d8000007c8800006d9800006f8800006f8800006d9800006d9911a07c1b8662f811803fd07002ec1c087a85006e901eaba2500ee85801b986006e51801b92600fe45c00b387007cd1c00b32900fbc14052e85014b91400ae2500eb858052d8605cb5180b2d26010b454085e8505d7914009e2500e7858175d8600f75180b5d2600f74400007400001cc000072000019c000066000016400005800001026000 else
0x7f0800007f4000007d880000778800007f4000007d8000007d800000778800007d8800007d8000007c88000075a80000778800007788000075a8000075a911a07c1b86637811806fd07001ec1c053a807ace91401ba2500ee85801b986006e51801b92601be45c007387001cd1c01f325014ba14006e4505cb89403ae1605cb6180b2d4601bb49806ed1a01b7c14085e850017914085e2500e7858085d8602d7518175d2601c74400007400001cc000072000019c000066000016400005800001026000) else
(if j < 3 then
0x3f else
(if j < 4 then
0x3f else
0x34f)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_8382 : Branch 4 0x1c02c03303000900a0006008008000 0x7ffbffdcfecff3ff0fc9fcafff6ffbffdff6 :=
  checkedBranch _ _ _ t4_8382 r4_8382 (by decide +kernel)

def t4_8689 (j : ℕ) : ℕ :=
(if j < 1 then
0x9142e4b10df04407c0f81f0ba1a817c518a01300f81f090120241471a64fd1c05d05f1da3a9b928007c68a4e0747c4679400443811692514a094af5710440881105d03e07c2e8480905186993f0620c08c4768ea0c40d8423fc7f01c82204407c0f81f0ba1a817c518a01300f81f090120240e31a64fd1c05d05f1da3a9b928007c68a4e0747c4678ce372500110e045a910568252bc0950e8290440881101f03e07c2e86a05f1462804c03e07c240480903886993f47017417c768ea6e4a001f1a29381d1f119e3385302204407c0f81f090120240da1a64fd1c05d05f1da3abbc0ba0b0ff1fc372500110e045a910498252bc0950e82504922404939ae06e41101e0420881101f03e07c2e86a05f1462804c03e07c240480903606993f47017417c768ea6e4a001f1a29381d1f119e338dc94004438116a4415a094af24f03c090dc82543a0941214a0124e40499057f5bc010c9004322b756dad95aeb5569 else
(if j < 2 then
0x892ce591b90ba120241691a64fc1883023007c68c757792ed37a6e2360881101f03e07c2e86a05f1462804c0626e4240480905a06993f4701741781f1a31d5de0424de9b8dc81f03e07c2e86a05f1462804c03e07c2404809059c6993f47017417c768ea6e4a001f1a29381d1f1044380670a6260094af02543a09412575ae95cc0f00a01236c9c8250440881105d03e07c2e8310d40c0224b39646e42e8480905986993f0620c08c01f1a31d5de4bb4de9b88d82204407c0f81f0ba1a817c518a0130189b9090120241641a64fd1c05d05e07c68c7577810937a6e37207c0f81f0ba1a817c518a01300f81f090120241631a64fd1c05d05f1da3a9b928007c68a4e0747c4110e019c298985720440881105d03e07c2e8310d40c0224b396407c2e8480905846993f0620c08c47628007c68a4e915360b10df2220881101f03e07c2e86a05f1462804c06207c240480905206993f47017417c7628007c68a4e else
0x700e01c03800a410c803c00c01227192898640090120946d95e0ba0881105d06207c2e8313721a9508450c6ef42e8310905e4699b95428e08c01f1a31d51acbb4de9b81105d03e07c2e8310d40c0224b39646e42e8480905e06993f0620c08c01f1a31d5de4bb4de1740f81f0ba0c4350300892ce5901f0ba120241771a64fc188302311d8a001f1a293a454d80443806fb4caec094af32b03c090110220441740f81f0ba0c435030))

def r4_8689 (j : ℕ) : ℕ :=
(if j < 8 then
(if j < 4 then
(if j < 2 then
(if j < 1 then
0x7f1000007d4000007e4000007e6000007f400000779000006f9000007d4000007d4000007ce000007c6000007f4000007f4000007f4000007e4000007ce000007ce000007c6000007dc000007dc000007dc000007e6000007c6000007c6000007ca4280c0218000075b000006db000007f4000007f4000007dc4a80c021800007d800000779000006f900000779000007f4000007dc0000075b000007790000067980000679800006f9000007f4000007dc000006db000006f90000067980000679911a07c1d4731ca6e1783e076003f41c007b07003e91400ba2500ee858013926012e45c007387001cd1c00f327013cc54082e8505cb91400ae2500eb858172d86003b51800ed2602cb454085e8505d7914009e2500e7858175d86003751800dd2602d74400007400001cc000072000019c000066000016400005800001023000 else
0x34f) else
(if j < 3 then
0x34f else
0x34f)) else
(if j < 6 then
(if j < 5 then
0x34f else
0x7f1000007d9000007d1000006f400000776000007e4000007f4000007d9000006d9000006d9000007d40000075b000007dc000006d9000007d1000006d9000006d9000007d50000075b000441a0000006d9000006f4000007d4000007d50000077400000774000007e4000006f4000007760000075b0000075b0000077400000736800007e6000007f4000007e4000007dc000441a0000007e4000007e6000007e4200441a0000007f4000006d9000006d9000006f4000007f4200441a0000006d9111a07c1d8665745c96c3e076003f41c087a85006e914017a2500ee85801b980796e51801392602ae460053707002ce1c00f348014cc6404ef05002b89403ae16003b51800ed2602cb454085e8505d7914009e2500e7858175d86003751800dd2602d74400007400001cc000072000019c000066000016400005800001023000) else
(if j < 7 then
0x34f else
0x34f))) else
(if j < 12 then
(if j < 10 then
(if j < 9 then
0x7f1000007f4000007b5000006f9000007f4000006b9000007d8000006b9000007b5000007d8000007d8000006d9000006f9000006b9000006d9000006b9111a07c1b8664f811800fd0700eec1c053a85012e91400ba25011e85804b986003e51800f926010e45c03b387014cd1c03b319012bc14052e85014b91400ae2500eb858052d86003b51800ed26010b454085e8505d7914009e2500e7858175d86003751800dd2601074400007400001cc000072000019c000066000016400005800001026000 else
0x34f) else
(if j < 11 then
0x3f else
0x34f)) else
(if j < 14 then
(if j < 13 then
0x34f else
0x3f) else
(if j < 15 then
0x34f else
(if j < 16 then
0x3f else
0x34f)))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_8689 : Branch 4 0x1c02c03303000900a0004008000000 0x7ffbffdcfecff3ff0fc9fcafff5ffbff5ffe :=
  checkedBranch _ _ _ t4_8689 r4_8689 (by decide +kernel)

def t4_9324 (j : ℕ) : ℕ :=
(if j < 1 then
0x29034c9fa380ba0be3b4753725000f8d149c0e8f88cf2800887022d24a2941295e04a876c00220440880f81f03e1743502f8a31402603103e1202404828e34c9fa380ba0be3b14003e3452748a1725886f9110620880f81f03e1202404828c34c9fa380ba0be3b475778174161fe2800887022d0f822c1295e04a874128244320249cd7f04a36caf02203c0841102203e07c0f85d0d40be28c500980c40f848090120718d327e8e02e82f8ec5000f8d149d2285c9621be0880f81e03607c0f848090120710d327e8e02e82f8ed1d4dc94003e3452703a3e2650a00221c08b48d8a704a5798301e0480881102203e07c0f85d0d40be28c5009807c0f8480901206d0d327e8e02e82f8ed1d4dc94003e3452703a3e233c670a60440880f81f03e120240481b034c9fa380ba0be3b475778174161fe3f86e4a00221c08b52209304a57812a1d04a09244809272024c8488afc008648021915f6be57baf55e6bc577 else
(if j < 2 then
0x49d2285c8221c037c5307e04a57812a1d04a092c1d82b02078050091b64e4128220440882e83103e174189b90d4a842286377a174188482d234cdcaa14704600f8d18ea8d65da6f4dc46c1882203e07c0f85d0d40be28c500980c4dc848090120b40d327e8e02e82f03e3463abbc0849bc0f81f03e1743502f8a31402603103e120240482ce34c9fa380ba0be3b14003e3452748a172088700df6982e2070220440882e83103e174188482cc34cdcaa14704623b1b93faef0211fe3f80e41882203e07c0f85d0d40be28c500980c40f848090120b20d327e8e02e82f8ec5000f8d149d2285c9622800887022d14c1f81295e8b4088110220ba07c0f85d0621a8180449672c80f85d090120b18d327e0c4181188ec5000f8d149d22a6c1621be4441102203e07c0f85d0d40be28c500980c40f848090120b08d327e8e02e82f8ec5000f8d149d2285c9621be0880f81f03e1743502f8a31402601f03e12024048 else
0x1c0380700e01c0052086401e006009138c944c3200480904a36caf05d0620882e83103e174189b90d4a842286377a174188482f434cdcaa14704600f8d18ea8d65da6f0ba0c40f85d062120bc8d3372a851c1188ec6e4febbc084088701fcb084a01295e2ba078120220440882e83103e36c6885d062120bc0d3372a851c11803e3463ac8a172878af87c0620886d8e003e07c0f85d0d40be28c500980c40f848090120bb8d327e8e02e82f8ec5000f8d1))

def r4_9324 (j : ℕ) : ℕ :=
(if j < 9 then
(if j < 4 then
(if j < 2 then
(if j < 1 then
0x34f else
0x34f) else
(if j < 3 then
0x7e6000007e6000007d4000007e2000007f4000007b4800007f4000007f4000007e6000007e6000007e4000007ca000007ea000007aa800007ea000007ea000007d4000007e4000007d4000007e6000007f4000007b48000075d000006dd000007e2000007ca000007e6000007ca000007ea000007aa8000075b000006db000007f4000007ea000007f4000007ea000007d8000007d8000007ea000007ea000007b4800007aa800007b4800007aa800007d80000078a800061a0000061a0000007f4000007ea0000075d0000075b000007ea000061a0000007ea000007ea000007f4000007ea000006dd000006db000007ea000061a0000007ea000007ea019a07c1e8751ca6e198de0f821c00bb05006e914017a2500ee85801b986004e49803f917002ce1c00f347002cc94082e8505cb91400ae2500eb858172d8602cb51800ed2600fb454085e8505d7914009e2500e7858175d8602d751800dd2600f74400007400001cc000072000019c000066000016400005800001022000 else
0x34f)) else
(if j < 6 then
(if j < 5 then
0x34f else
0x34f) else
(if j < 7 then
0x34f else
(if j < 8 then
0x7e5000007da000007d2000007f4000006f4000006f5000007e4000007da0000075a0000075a0000075a000007d4000006db000007dc000007d20000075a0000075a0000075a000007d6000006db000441a0000007f40000075a0000075a0000075a00000774000007f4200441a0000006f4000007d4000007d600000774000006f4000006f4000007e4000006f5000006db000006db000007f4000006f4000006b5800007e5000007e4000007dc000441a0200441a0000007e4000007e5000007e4111a07c1d8669783d0f13b076003f41c053a85005e91401ba2500ee85801b986004e501e5b92602ae460087707001ce1c00f328021cc54052e85001b914172e2500eb858172d86003b51800ed2602cb46807df050017914039e16003751800dd2602d74400007400001cc000072000019c000066000016400005800001023000 else
0x34f)))) else
(if j < 13 then
(if j < 11 then
(if j < 10 then
0x34f else
0x34f) else
(if j < 12 then
0x7e5000007f4000007b60000077a000007f40000073a000007d80000073a000007b6000007d8000007d80000075a0000077a0000073a0000075a0000073a111a07c1b86697811800fd0700eec1c053a85001e91407ba2501de85807b986003e51800f92601ce45c03b387021cc9c03b315014ba14006e4505cb89403ae1605cb61800ed46003b498072d1a01e7c14085e850017914085e2500e7858085d86003751800dd2601c74400007400001cc000072000019c000066000016400005800001026000 else
0x34f)) else
(if j < 15 then
(if j < 14 then
0x3f else
0x34f) else
(if j < 16 then
0x3f else
(if j < 17 then
0x34f else
0x3f)))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_9324 : Branch 4 0x1c02c03303000900a0000000000000 0x7ffbffdcfecff3ff0fc9fcafff3ff3ffdffe :=
  checkedBranch _ _ _ t4_9324 r4_9324 (by decide +kernel)

def t4_9965 (_j : ℕ) : ℕ :=
0x102

def r4_9965 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_9965 : Branch 4 0x1c02c0330300080080000000000000 0x7ffbffdcfecff3ff0fc8fc8fff7ffbffdffe :=
  checkedBranch _ _ _ t4_9965 r4_9965 (by decide +kernel)

def t4_9966 (_j : ℕ) : ℕ :=
0x1ee

def r4_9966 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_9966 : Branch 4 0x1c02c0320300080000000000000000 0x7ffbffdcfecff2ff3fcdfc6fff7ffbffdffe :=
  checkedBranch _ _ _ t4_9966 r4_9966 (by decide +kernel)

def t4_9967 (_j : ℕ) : ℕ :=
0x481fe0600a01502804c3500f

def r4_9967 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_9967 : Branch 4 0x1c02c0300300000000000000000000 0x7ffbffdcfecff1ff3fc5fcefff7ffbffdffe :=
  checkedBranch _ _ _ t4_9967 r4_9967 (by decide +kernel)

def t4_9976 (_j : ℕ) : ℕ :=
0xed1d202c350691da3a4058ed1d202ec3585

def r4_9976 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_9976 : Branch 4 0x1c0280300200000000000000000000 0x7ffbffdcfebff7febfddfdefff7ffbffdffe :=
  checkedBranch _ _ _ t4_9976 r4_9976 (by decide +kernel)

def t4_9989 (_j : ℕ) : ℕ :=
0x3d80a0f4

def r4_9989 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_9989 : Branch 4 0x1c0200200200000000000000000000 0x7ffbffdcfe7fe7ffbfddfdefff7ffbffdffe :=
  checkedBranch _ _ _ t4_9989 r4_9989 (by decide +kernel)

def t4_9993 (_j : ℕ) : ℕ :=
0xe

def r4_9993 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_9993 : Branch 4 0x1a0200200000200000000000000000 0x7ffbffdbfefff7fdbffdffefff7ffbffdffe :=
  checkedBranch _ _ _ t4_9993 r4_9993 (by decide +kernel)

def t4_9995 (_j : ℕ) : ℕ :=
0x10

def r4_9995 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_9995 : Branch 4 0x190200200000000200000000000000 0x7ffbffd9fefff7fdbfddffefff7ffbffdffe :=
  checkedBranch _ _ _ t4_9995 r4_9995 (by decide +kernel)

def t4_9998 (_j : ℕ) : ℕ :=
0xfa

def r4_9998 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_9998 : Branch 4 0x1802c0300100000000000000000000 0x7ffbffd8fefff7fdbfddfdefff7ffbffdffe :=
  checkedBranch _ _ _ t4_9998 r4_9998 (by decide +kernel)

def t4_10000 (_j : ℕ) : ℕ :=
0xfa

def r4_10000 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_10000 : Branch 4 0x1802a0300000100000000000000000 0x7ffbffd8febff7fcbfddfdefff7ffbffdffe :=
  checkedBranch _ _ _ t4_10000 r4_10000 (by decide +kernel)

def t4_10002 (_j : ℕ) : ℕ :=
0xfa

def r4_10002 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_10002 : Branch 4 0x180290300000000100000000000000 0x7ffbffd8fe9ff7fcbfcdfdefff7ffbffdffe :=
  checkedBranch _ _ _ t4_10002 r4_10002 (by decide +kernel)

def t4_10004 (_j : ℕ) : ℕ :=
0x467

def r4_10004 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_10004 : Branch 4 0x180280340080000000000000000000 0x7ffbffd8fe8ff7fcbfcdfcefff7ffbffdffe :=
  checkedBranch _ _ _ t4_10004 r4_10004 (by decide +kernel)

def t4_10006 (_j : ℕ) : ℕ :=
0x467

def r4_10006 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_10006 : Branch 4 0x180280320000080000000000000000 0x7ffbffd8fe8ff3fc3fcdfcefff7ffbffdffe :=
  checkedBranch _ _ _ t4_10006 r4_10006 (by decide +kernel)

def t4_10008 (_j : ℕ) : ℕ :=
0x467

def r4_10008 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_10008 : Branch 4 0x180280310000000080000000000000 0x7ffbffd8fe8ff1fc3fc5fcefff7ffbffdffe :=
  checkedBranch _ _ _ t4_10008 r4_10008 (by decide +kernel)

def t4_10013 (j : ℕ) : ℕ :=
(if j < 2 then
(if j < 1 then
0x3e07c2404809038c6993f47017417c768eaef02e82c3fc500110e045a1f045b8649e0941101e0420881101f03e07c240480903886993f47017417c768eaef02e82c3fc7f0dc94004438116a4412673074a1d4573decb1400124e5e8a43b2a00864d9481364e0780203c00c012261900086d8c90120780500944c6400482503c090128250440881101f03e07c2e81005f1462804c01c0b291d920ca0881101f03e07c240480903686993f47017417c768eaef02e82c3fc7f0dc94004438116a44126bb1759b91d28748f5917d6500049397a2a02c800219363dae58e0389d96d80203c00c012261900086d8c928000864d8db1962c0e27603835ec500203c00c012261900086d8c90120780500944c6400482503c090128250440881101f03e07c240480903606993f47017417c768eaef02e82c3fc7f01c85d07e9ed3d1b91d28748f50e196500049397a2adac48021930c1c85880389d80e0d70386e238587 else
0x90120241481a64fd1c05d05f1da3abbc0ba0b0110e03f80e41da987f26e474a1d23d326cf82503c09012a2643a0941101e0420881101f03e07c2404809051c6993f47017417c768eaef02e82c3fc7f0dc94004438116a44126730a00252bc9e52cca80124e4fcc11aa6008649a9b3d674ac80203c00c012261906e40481e014025131903720940f02404a8990e9b9280094af2794f140804939b38bd2cd80219366a0f5990389dacc00203c00c012261900086d8c90120780500944c6400482503c090128250440881101f03e07c2e81005f1462804c01c0b291d920ca0881101f03e07c240480905186993f47017417c768eaef02e82c3fc7f0dc94004438116a44126bb1759b91d28748f5917d6500049397a2a02c800219363dae58e0389d80e0d75b565c0e00203c00c012261900086d8c90120780500944c6400482503c090128250440881101f03e07c2e81005f1462804c01c0b291d920ca0c41101f) else
(if j < 3 then
0x4a094110220441740702c682d001682204407c0f81f0ba1a817c518a01301880e03606ad35a504407c0f81f0ba1a817c518a01300f81f090120241641a64fd1c05d05f1da3a9b901c7f42f8b92c4500110e045a29840ba97500941101e0420881101f03e07c2e86a05f1462804c03e07c2404809058c6993f47017417c768ea0380d8424de9b8dc94004438116a440fcae874a1d57260eb11400124e5e8b1bb4800864da35eb68ad080203c00c012261900086d8c90120780500944c6400482503c090128250440881105d01c0b1a0b4005a0881101f03e07c2e86a05f1462804c03e07c240480905846993f47017417c768ea0380d8424de9b8dc94004438116a440fcbb1759b91d28748f5917d6500049397a2a02c800219363dae58e0389d96dda00380080f003004898640021b63240481e014025131900120940f02404a0941102204407c0f81f0ba04017c518a01300702ca476483283137207c0f81f else
0x1c0380080f003004898640021b63240481e014025131900120940f02404a094110220441740702c682d001682204407c0f81f0ba1a817c518a01301880e03606ad35a537207c0f81f0ba1a817c518a01300f81f090120241671a64fd1c05d05f1da3a9b928007c68a4e0747c4110e019c29840ba97506e474a1d23d2256f82503c09012a2643a0941101e0420881101f03e07c2e86a05f1462804c03e07c240480905986993f47017417c768ea0380d8424de9b8dc94004438116a440fcae8a00252bc9e6004c90124e5605adb5800864dabb556a6d45a70380080f003004898640021b63240481e014025131900120940f024))

def r4_10013 (j : ℕ) : ℕ :=
(if j < 6 then
(if j < 3 then
(if j < 1 then
0x6f08000183800001838000007b200000771000006f080001838000006e880001838000007aa00000769000006e88000183800001838000006d88000079a00000759000006d8800007b2000007aa0000079a0000079a0000073b000006ba8000077100000769000007590000073b0000075900000679800006f0800006e8800006d8800006ba80000679800006d8806387c1e8761b85e0f819401f685007d91401f625013d85801f586007d51801f526013d45c01f387007cd1c01f327013cc54022e85008b914022e25020b858022d86008b518022d26020b45c022b87008ad1c022b27020ac54055e850157914085e250157858055d860157518085d26015745c055b870156d1c085b270156c400007400001cc000067000013400004c0000102a000 else
(if j < 2 then
0x6f0800007e5000007d2800006f0800007d2800007d2800007e5000006e8800007ca800006e8800007ca800007ca800007d2800007ca8000069a800006ba8000069a8000069a800006f0800006e8800006ba800006d8800006d8800006d8800007d2800007ca8000069a800006d88000069a8000069a800007d2800007ca8000069a800006d88000069a8000069a806387c1e8662f8368d899c03fb08008dc1401f685007d91401f625013d85801f586007d51801f526013d45c01f387007cd1c01f329002bc2401ee85008b92401ee2501db86401ed86008b52401ed2601cb45c022b87008ad1c022b2700fac54055e850157914085e250157858055d860157518085d26015745c055b8702d6c800007400001cc000067000013400004c0000102a000 else
0x14077e0601cf41c03fb08008dc1401f685007d91401f62501dd85801f586007d51801f52601cd45c01f387007cd1c01f32700fcc6401ef05008ba14022e45008b894076e16008b618022d46008b498072d17008ae1c022b47008ac9c03eb1a00f7c14055e850157914075e250157858055d860157518071d26015745c055b870c36d1c0b5b2a21c6c400007400001cc000067000013400004c00001030000)) else
(if j < 4 then
0x6f0800007e6000007d1800006f0800007d1800007d1800007e6000006e8800007c9800006e8800007c9800007c9800007d1800007c980000659800006798000065980000659800006f0800006e880000679800006d8800006d8800006d8800007d1800007c980000659800006d88000065980000659800007d1800007c980000659800006d8800006598000065980a387c1e8562f8364d899c06fb08001dc20023688008d91401f625011d860023588008d51801f526010d45c01f387007cd1c01f32701bcc6401ef05008ba14022e45008b894046e16008b618022d46008b498042d17008ae1c022b47008ac94055e850157914085e250117858055d860157518085d26010745c085b8702d6d000007400001cc000067000013400004c0000102a000 else
(if j < 5 then
0x6f0800007e4800007d300000771000007d3000007d3000007e4800006e8800007cb00000769000007cb000007cb000007d3000007cb0000071b0000073b0000071b0000071b00000771000007690000073b000007590000075900000759000007d3000007cb0000071b000007590000071b0000071b000007d3000007cb0000071b000007590000071b0000071b006387c1e8665785695919c00fb08015dc1401f685007d91401f625013d85801f586007d51801f526013d45c01f387013cd1c04f315008ba14022e45008b894082e16008b618022d46008b498082d17008ae1c0b2b1a00e7c2804de850157914075e2a013786804dd860157518071d2a013745c055b870036d1c00db270156c400007400001cc000067000013400004c0000102a000 else
0x14077e0601cf41c00fb08003dc1401f685007d91401f62501dd85801f586007d51801f52601cd45c01f3870c3cd20e7332702bcc64056f05014ba14052e4501db894052e16014b618052d4601cb498052d17014ae1c00eb47003ac9c052b1a0147c14055e850157914075e250157858055d860157518071d26015745c055b870036d1c00db270156c400007400001cc000067000013400004c00001030000))) else
(if j < 9 then
(if j < 7 then
0x771000007e600000771000007d1800007d1800007d1800007e60000076900000769000007c9800007c9800007c9800007710000076900000759000007590000075900000679800007d1800007c980000759000006598000065980000659800007d1800007c980000759000006598000065980000659800007d1800007c98000067980000659800006598000065980c387c1e85e159562d919c06fb08001dc20023688015d914017625013d860023588015d518013526013d45c04f387013cd1c06f327013cc54022e85008b914016e25020b858022d86008b518012d26020b45c082b8702cad2804df050157a14055e450057894055e160157618055d460047498055d170156e1c055b470156c400007400001cc000067000013400004c0000102a000 else
(if j < 8 then
0x1400be0602af41c0a7b08008dc1400b685007d91400b62500ed85801f586007d51801f526013d45c01f387007cd1c01f327013cc6400af0500eba14022e49007b89403ae16008b618022d46008b4980aad17008ae1c022b47008ac9c0a6b1a00e7c14009e850157914009e2a0137858055d8601575180a9d26015745c055b870156d1c0a5b270156c400007400001cc000067000013400004c00001030000 else
0x1403be0602af41c0a7b08008dc1401f685007d91401f62500ed85801f586007d51801f52602ad45c01f387007cd1c01f327029cc6401ef05008ba14022e45008b89403ae16008b618022d46008b4980aad17008ae1c022b47008ac9c0a6b1a00e7c143cde850157914085e2a21c7858055d8601575180a9d26015745c055b870156d1c0a5b270156c400007400001cc000067000013400004c00001030000)) else
(if j < 10 then
0x1403be0602af41c06fb08001dc1403b688008d91401f62500ed86002358602ad51801f526010d45c01f387007cd1c01f32701bcc6401ef05008ba14022e45008b89403ae16008b618022d46008b498042d17008ae1c022b47008ac9c072b1a00e7c14079e850157914079e250117858055d8601575180a9d26010745c071b870296d1c071b2701c6c400007400001cc000067000013400004c00001030000 else
(if j < 11 then
0x1400be0602af41c0a7b08002dc143cf685007d920e7362501fd85801f586007d51801f52602ad45c01f387007cd1c01f327029cc64056f05002ba14052e45002b894052e16014b618052d4602ab498052d17014ae1c052b47029ac9c052b1a0147c14009e850157914009e250157858055d8601575180a9d26015745c055b870156d1c0a5b270156c400007400001cc000067000013400004c00001030000 else
0x1400be0602af41c06fb08001dc1400b688008d91400b625013d86002358602ad518013526013d45c04f387013cd1c06f327013cc6400af0501eba14022e45005b89407ae16008b618022d46004b4980aad1701cae1c0a6b4701cac9c072b1a0137c14009e850157914009e250157858055d860157518011d26015745c055b870156d1c071b270156c400007400001cc000067000013400004c00001030000))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_10013 : Branch 4 0x180280300030050060004008000000 0x7ffbffd8fe8ff0fc3fc5fc6fff7ffbffdffe :=
  checkedBranch _ _ _ t4_10013 r4_10013 (by decide +kernel)

def t4_10960 (j : ℕ) : ℕ :=
(if j < 1 then
0x57f6c0010c98650c6d7dae0040780180244c320010db1920240f00a012898c800904a0781202504a0881102203e07c0f85d0200be28c5009803816523b24194189b903e07c0f848090120718d327e8e02e82f8ed1d5de05d058088701fc0720ed4c3f93723a50e91e99367c1281e0480951321d04a0880f0210440880f81f03e120240481c434c9fa380ba0be3b475778174161fe3f86e4a00221c08b5220933985001295e4f2966540092727e608d53004324d4d9eb3a0713b2fd0040780180244c320010db1920240f00a012898c800904a0781202504a0881102203e07c0f85d0200be28c5009803816523b241941882203e07c0f8480901206d0d327e8e02e82f8ed1d5de05d0587f8a00221c08b43e08b70c93c1282203c0841102203e07c0f8480901206c0d327e8e02e82f8ed1d5de05d0587f8fe1b92800887022d48824ce60e943a8ae7bd962800249cbd1487654010c9b29026c981c4ec0706bab4 else
0x700101e0060c4010db1920240f00a0620241281e0480c41282203c084189b903e0780d85d0580887051c02e059c10e943a04808db504a0781203104a0880f0210620880f81e0361741651d2800887022d0c4186da14004a5793cdb3b640249cdb1)

def r4_10960 (j : ℕ) : ℕ :=
(if j < 2 then
(if j < 1 then
0x6f0800007e480001838000007d300001838000007d3000006f0800007e4800007e4800006e880001838000007cb00001838000007cb000007e4800006e880001838000018380000079a0000079a0000073b0000073b000006bc800006bc800007d3000007cb0000079a0000071b0000073b0000071b000018380000183800001838000018380000073b0000073b0000075a0000075a0000067c8000067c800007d3000007cb0000073b0000071b0000075a0000071b0000183800001838000006f0800007e4800006bc800018380000067c8000183800000674800006e4800007e4800006e8800006bc800018380000067c80001838000006e48000066c806387c1e86e1995e1593d0ec21c00fb05007da1401f645007d89407f616007d61801f546007d49807f517007ce1c03f34700fcc54022e85008b914022e25020b858022d86008b518022d26020b45c022b8700fad1c03eb1a00e7c14055e4501d78a803de160157518071d2a00f745c055b870036d1c00db2a00e6c400007400001cc000067000013400004c00001028000 else
0x6f0800007e4800007b2000007d3000007d3000007d3000007e4800006e8800007aa000007cb000007cb000007cb000007b2000007aa0000079a0000079a0000079a0000073b000007d3000007cb0000079a0000071b0000071b0000071b000007d3000007cb0000079a0000071b0000071b0000071b000007d3000007cb0000073b0000071b0000071b0000071b00a387c1e86e19a6655a19c00fb05007da1401f645007d89404f616007d61801f546007d49804f517007ce1c0af319021bc14022e85008b914022e25020b858022d86008b518022d26020b45c022b87020ac9c082b1a00e7c2804de850117914085e2a020786804dd860107518085d2a020745c085b870036d1c00db270216c400007400001cc000067000013400004c0000102a000) else
(if j < 3 then
0x7b1000007e5000007b1000007e500001838000007d280001838000007d2800007e5000007a9000007e5000007a900001838000007ca80001838000007ca800007b1000007e5000006b5000007a50000073d00001838000006bd00001838000007e5000007a9000007a5000006ad0000073d00001838000006bd0000183800001838000018380000073d0000073d0000075a0000075a0000067a8000067a800007d2800007ca80001838000018380000075a0000065a8000067a8000065a8000183800001838000006bd000006bd0000067a8000067a800006da000006da000007d2800007ca80001838000018380000067a8000065a800006da0000065a806387c1e86d1ac5e158be0d8a1c00fb08002dc1401f648003d894077616007d52000f52601cd45c01f38700fcd2000b32700fcc54052e85014b914082e25014b858052d86014b518082d26014b45c052b87003ad1c00eb250157a14055e450217894055e160157618055d460217498055d170156e1c00db470036c800007400001cc000067000013400004c00001028000 else
0x771000007e5000007b2000007d2800007d2800007d2800007e500000769000007aa000007ca800007ca800007ca800007b2000007aa0000079a0000079a0000079a000006ba800007d2800007ca8000079a0000069a8000069a8000069a800007d2800007ca8000079a0000069a8000069a8000069a800007d2800007ca800006ba8000069a8000069a8000069a80c387c1e86e19a662da19c03fb05007da14017645007d89404f616007d618013546007d49804f517013ce1c0af329002bc2401ee85005b924086e25020b86401ed86004b524086d26020b45c082b8700fad1c082b2700fac68081f050157a14015e450217894055e160157618011d460217498055d170156e1c085b270216c400007400001cc000067000013400004c0000102a000))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_10960 : Branch 4 0x180280300030050060003000008008 0x7ffbffd8fe8ff0fc3fc5fc6fff3ff3ffdffe :=
  checkedBranch _ _ _ t4_10960 r4_10960 (by decide +kernel)

def t4_11287 (j : ℕ) : ℕ :=
(if j < 1 then
0x441740702c682d001683104407c0f81f0ba1a817c518a01301881f090120240e31a64fd1c05d05f1d8071fd7781093794004438116911130e19278250440781082204407c0f81f0ba1a817c518a01301880e03606ad35a504407c0f01b03e07c240480903886993f47017417c768ea6e4071fd0be2e532940044381168bc13e96874a1d1d55d6dd9400124e5e8dbab720086495ab716de6000203c00c012261900086d8c90120780500944c6400482503c090128250440881105d01c0b1a0b4005a0881101f03e07c2e86a05f1462804c0620380d81ab4d6941101f03e07c2e86a05f1462804c03e07c240480903686993f47017417c768ea6e4071fd0be2e4b1140044381168a6102ea5d40250440781082204407c0f81f0ba1a817c518a01300f81f090120240d81a64fd1c05d05f1da3a80e03610937a6e372500110e045a9103f2ba1d28755c983ac4500049397a2c6ed200219368d7ada20389dadb53d else
0x700e00203c00c012261900086d8c90120780500944c6400482503c090128250440881105d01c0b1a0b4005a0c41101f03e07c2e86a05f1462804c0626e4071fd0be1826901f03e07c2e86a05f1462804c06207c240480905206993f47017417c7628007c68a4e9142e4110e01bf610941658b40941101e0420881101f03e07c2e86a05f1462804c0620380d81ab4d694dc81f03c06c0f81f090120241471a64fd1c05d05f1da3a9b928007c68a4e0747c4110e03262f04fa5a1d2874755c2b820940f02404a8990e8250440781082204407c0f81f0ba1a817c518a01301880e03606ad35a504407c0f01b03e07c240480905186993f47017417c768ea6e4071fd0be2e532940044381168bc13e968a00252bc9e568d170124e5a7bf3b8000864dbf73f6fadedbc0380080f003004898640021b63240481e014025131900120940f02404a09411022)

def r4_11287 (j : ℕ) : ℕ :=
(if j < 3 then
(if j < 1 then
0x6e8800007ca80001838000007e500001838000007e5000006e8800007ca800007ca800006d880001838000007d500001838000007d5000007ca800006d88000183800001838000007b4000007b40000073d0000073d000006ba800006ba800007e5000007d5000007b4000007350000073d00000735000018380000183800001838000018380000073d0000073d00000774000007740000067a8000067a800007e5000007d50000073d0000073500000774000007350000183800001838000006e8800007ca800006ba800018380000067a800018380000066a800006ca800007ca800006d8800006ba800018380000067a80001838000006ca8000065a806387a1d86e1b15e1713a8da21400be0500eda1401f64500ed85801f586007d51801f52602bd45c01f387007cd1c01f32702bcc5403ae85008b91403ae16008b618022d46008b4980b2d17008ae1c022b47008ac9c0b2b1a00e7c14009e850157914009e2a00f7858055d8602a74a8039d170156e1c0a5b2a00e6c400007400001cc000067000013400004c00001028000 else
(if j < 2 then
0x1403be0600ff41c0a7b08008dc1401f685007d91401f62500ed85801f586007d51801f526010d45c01f387007cd1c01f32701ccc6400af0500eba14022e49007b89403ae16008b618022d46008b49803ed19007ae1c022b47029ac9c072b1a00e7c14045e850117914085e250117858041d8601075180a9d26010745c085b870296d1c085b2701c6c400007400001cc000067000013400004c00001030000 else
0x1403be0600ff41c073b08008dc1401f685007d91401f62500ed85801f586007d51801f52600fd45c01f387007cd1c01f32701ccc6401ef05008ba14022e45008b89403ae16008b618022d46008b49803ed17008ae1c022b47008ac9c072b1a00e7c14079e850157914079e250117858055d8602a75180a9d26010745c071b870296d1c071b2701c6c400007400001cc000067000013400004c00001030000)) else
(if j < 5 then
(if j < 4 then
0x14007e0602af41c0a7b08001dc1403b688008d91401f62500ed85801f586007d51801f52602ad45c01f387007cd1c01f327029cc6401ef05001ba14006e45008b89403ae16008b618022d46008b498082d17008ae1c022b47008ac9c082b1a00e7c14005e850017914085e2a0207858085d8602a7518085d26021745c085b870296d1c085b270216c400007400001cc000067000013400004c00001030000 else
0x6f4000007b4000007b4000007d500000774000006f4000007b400000795000006b5000007950000073d000006bd000007b4000006b5000006b5000007950000073d000006bd000007d500000795000007950000069d0000073d000006bd000007740000073d0000073d0000073d0000076a0000067a800006f4000006bd000006bd000006bd0000067a800006ea019c07c1b46c59c5e0f819803fd07029ec2000b705007d914047616007d61801f546007d49803f517007cd1c0a732701ccc54052e85014b914082e25011b858052d8602ab5180aad26010b45c082b87029ad1c082b2701cac54055e850157914085e250117858055d8602a75180a9d26010745c085b870296d1c085b2701c6c400007400001cc000067000013400004c0000102a000) else
(if j < 6 then
0x6ea000007aa0000076a000006ea000006ea000007ca800007aa000007aa0000073d000006ba800006ba800006ba8000076a0000073d0000076a0000067a8000067a8000067a800006ea000006ba8000067a800006ca8000066a800006ca800006ea000006ba8000067a8000066a8000066a800006ca800007ca800006ba8000067a800006ca800006ca8000065a819c07a1b85e0ea3a2da19400be0701cec1407b685007d91401762501ed85801f586007d51801352602bd45c07338702bcd1c07332701ccc5407ae85008b914016e2501eb858022d86008b518012d2602cb45c072b8702cad1c072b2701cac6803df050027a14055e450027894055e160157618011d270156e1c071b2701c6c400007400001cc000067000013400004c0000102a000 else
0x14007e0602af41c03fb08001dc1404b685005d91401f625012d85801f586004d51801f52602ad45c043387010cd1c0a7327010cc6400af05001ba14006e49007b89404ae19007b618012d4602ab498082d17010ae1c03eb47020ac9c03eb1a0207c14005e850017914085e250127858085d860047518085d26021745c041b870106d1c085b270106c400007400001cc000067000013400004c00001030000)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_11287 : Branch 4 0x180280300030050060002000008000 0x7ffbffd8fe8ff0fc3fc5fc6fff2ff3ffdff6 :=
  checkedBranch _ _ _ t4_11287 r4_11287 (by decide +kernel)

def t4_11782 (j : ℕ) : ℕ :=
(if j < 1 then
0x27e8e02e82f8ed1d4dc94003e3452703a3e20887019317827d2d0e943a3aae15c104a0781202544c8741282203c0841102203e07c0f85d0d40be28c500980c40701b03569ad282203e0780d81f03e120240481c434c9fa380ba0be3b475372038fe85f172994a00221c08b45e09f4b45001295e4f2b468b809272d3df9dc0004326dfb9fb7d6f40101e006009130c800436c6480903c02804a263200241281e048094128220440882e80e058d05a002d0440880f81f03e1743502f8a31402603101c06c0d5a6b4a6e40f81f03e1743502f8a31402601f03e120240481b434c9fa380ba0be3b4753725000f8d149c0e8f88221c033853081752ea0dc8e943a47a44adf04a0781202544c8741282203c0841102203e07c0f85d0d40be28c5009807c0f8480901206c0d327e8e02e82f8ed1d40701b0849bd371b92800887022d4881f95d14004a5793cc009920249cac0b5b6b0010c9b576aad481c4ed69ee25c3 else
(if j < 2 then
0x8a314026031372120240482c234c9fa380ba0bc0f8d18eaef0210221c09b88d847530fe4dc8e943a47a64d9f04a0781202544c8741282203c0841102203e07c0f85d0d40be28c500980c40701b03569ad29b903e0780d81f03e1202404829034c9fa380ba0be3b4753725000f8d149c0e8f88221c064c5e09f4b40880f021044898e682203e0780d81f03e1202404828e34c9fa380ba0be3b475372038fe85f172994a00221c08b45e04704a578dedca1f80249cc0b1d1724010c9b9171e905c6b8a0700101e006009130c800436c6480903c02804a263200241281e048094128220440882e80e058d05a002d0620880f81f03e1743502f8a314026031372038fe85f0c13480f81f03e1743502f8a31402603103e1202404828c34c9fa380ba0be3b14003e3452748a172088700dfb084a0b2c5a04a0880f0210440880f81f03e1743502f8a31402603101c06c0d5a6b4a6e40f81e03607c0f848090120718d3 else
0x700e01c0ba009130c800436c6485d012898c80090ba0941285d0440882e83101c06c0d51da380882e81f03e1741886a06011259cb2372038fe85f0a13482e81f03e1741886a06011259cb203e174240482cc34c9f8310604623b14003e3452748a9b0088700dfb0974cb2c5a04a174110220ba07c0f85d062040180449672c80701b09369ad29b90ba07c0f85d090120b20d327e0c4181188ed1d41881b084088701fc0722b54c0e943b000c1dd20ba0951321d04a174110220ba07c0f85d062040180449672c80701b09369ad28220ba07c0f85d090120b18d327e0c4181188ed1d41881b0847f8a00221c08b43e11370c5001295e4f2baac880927309ae8dd0004326e7dceb9b73223dcb0380700101e006009130c800436c6480903c02804a263200241281e048094128220440882e80e058d05a002d0626e40f81f03e1743502f))

def r4_11782 (j : ℕ) : ℕ :=
(if j < 5 then
(if j < 2 then
(if j < 1 then
0x7a9000007cb000007a9000007cb00001838000007e480001838000007e4800007cb00000799000007cb0000079900001838000007d480001838000007d4800007a9000007cb000006ab0000078b0000073b00001838000006bb00001838000007cb000007990000078b0000069b0000073b00001838000006bb0000183800001838000018380000073b0000073b00000774000007740000067c8000067c800007e4800007d4800018380000183800000774000006748000067c800006748000183800001838000006bb000006bb0000067c8000067c800006f4000006f4000007e4800007d480001838000018380000067c80000674800006f400000674806387a1d86a99a5e170be0f0a1400be08002dc1403b685007d92000f62500ed85801f588002d4980ab517007ce2000b327029cc5400ae85014b91400ae26014b618052d4602cb498052d17014ae1c052b4702cac9c052b150027a14055e450027898055d8601575180b5d26015745c055b870156d1c0b5b270156c400007400001cc000067000013400004c00001028000 else
0x1400be06003f41c0a7b08015dc1400b685005d91400b625013d858013586004d518013526013d45c04f387013cd1c073327013cc6400af05005ba14016e45005b894082e16004b618012d46004b4980aad17020ae1c0a6b4701cac9c082b1a00e7c14009e850057914009e2a0137858011d86003751800dd26015746804db870156d1c071b270296c400007400001cc000067000013400004c00001030000) else
(if j < 3 then
0x6ea000007aa000007aa000007cb0000076a000006ea000007aa0000078b000006ab0000078b0000073b000006bb000007aa000006ab000006ab0000078b0000073b000006bb000007cb0000078b0000078b0000069b0000073b000006bb0000076a0000073b0000073b0000073b0000076a0000067c800006ea000006bb000006bb000006bb0000067c800006ea019c07a1aa6a59a5e0f819403be0701cec2000f705007da1401f645007d89403b616007d618043517007ce1c07332701ccc5407ae85014b91407ae25011b858052d86014b5180b2d26010b45c072b8702cad1c072b2701cac54079e850157914079e250117858055d8601575180b5d26010745c071b8702d6d1c071b2701c6c400007400001cc000067000013400004c0000102a000 else
(if j < 4 then
0x6f4000007b400000774000006f4000006f4000007d4800007b4000007aa0000073b000006bc800006bc800006bc800007740000073b0000076a0000067c8000067c8000067c800006f4000006bc8000067c800006d480000674800006d4800006f4000006bc8000067c8000067480000674800006d4800007d4800006bc8000067c800006d4800006d48000065c819c07c1b85e0f43c2dc19800fd07029ec1401f685007d91401762501fd85801f58602ad51801352602ad45c07f387029cd1c07332701fcc54022e85008b914016e25020b858022d8602ab518012d2602ab45c082b87029ad1c072b27020ac68039f050157914015e26015761800dd460037498055d170156d1c071b270296c400007400001cc000067000013400004c0000102a000 else
0x14007e06003f41c0a7b08001dc14017685005d914017625013d858013586004d51801352602ad45c04f387010cd1c0a7327013cc64086f05001ba14006e45005b894082e16004b618012d46004b498082d17020ae1c042b47020ac9c082b1a00e7c14005e850017914015e2a0137858011d86003751800dd26021746804db870106d1c085b270296c400007400001cc000067000013400004c00001030000))) else
(if j < 8 then
(if j < 6 then
0x6f4000007e6000007d5000007b400000774000006f4000007e6000006ea000007cb000007aa0000076a000006ea000007d5000007cb000006d90000079900000759000006d9000007b4000007aa0000079900000799000031c0000031c0000007740000076a00000759000031c000000759000031c0000006f4000006ea000006d9000031c0000031c0000006d900dc07c1e8761b85e0f819404f685013d91407f625011d85804f586013d5180af526010d45c07f38702bcd1c07f32701ccc54052e85014b914082e25011b858052d86014b5180b2d26010b45c082b8702cad1c082b2701cac54055e850157914085e250117858055d8601575180b5d26010745c085b8702d6d1c085b2701c6c400007400001cc000067000013400004c0000102a000 else
(if j < 7 then
0x1400be06003f41c073b08002dc1407b685007d91401762501ed85801f58602ad51801352602ad45c073387029cd1c07332701ccc64056f05002ba14052e45002b894052e16014b61800ed46003b498052d17014ae1c052b4701cac9c052b1a0147c14009e850157914009e250157858055d86003751800dd26015745c055b870156d1c071b270156c400007400001cc000067000013400004c00001030000 else
0x14007e0602af41c0a7b08001dc1400b688015d91400b625013d85804f586013d5180ab526013d45c04f387013cd1c0a7327013cc6400af05001ba14006e49021b894082e16020b6180aad46020b498082d17020ae1c0a6b47020ac9c082b1a0137c14005e850017914009e250157858055d860157518085d26015745c055b870156d1c085b270156c400007400001cc000067000013400004c00001030000)) else
(if j < 9 then
0x6f4000007e600000774000006f4000007e6000006ec0000076c000006ec000007740000076c0000075c0000067c800006f4000006ec0000067c800006dc012387c1e85e0f811c00bb08002dc1401f685007d91401f625011d85801f586007d51801f526010d441ceb387007cd1c0af32701fcc54052e85014b9140b2e25011b858052d86014b5180b2d26010b45c00ab8702cad1c00ab27020ac54055e8501579140b5e250117858055d8601575180b5d26010745c009b8702d6d1c009b270216c400007400001cc000067000013400004c0000102c000 else
(if j < 10 then
0x6f4000007e6000007b400000774000007e6000006ec000007ac0000076c000007b4000007ac0000079c0000073d000007740000076c0000073d0000075c014387c1e86e17811c03bb05007da1401f645005d8940af616007d61801f546004d4980af51700ece1c0af34701fcc9c03b315008ba14022e45005b8940b2e16008b618022d46004b4980b2d1700eae1c0b2b47020ac9c03ab1a00e7c14055e850157914015e250157858055d860157518011d2601574416e5b870156d1c085b2702d6c400007400001cc000067000013400004c0000102c000 else
0x77))))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_11782 : Branch 4 0x180280300030050060000000000000 0x7ffbffd8fe8ff0fc3fc5fc6fff1ff3ff5ffe :=
  checkedBranch _ _ _ t4_11782 r4_11782 (by decide +kernel)

def t4_12529 (_j : ℕ) : ℕ :=
0x100

def r4_12529 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_12529 : Branch 4 0x180280300030040040000000000000 0x7ffbffd8fe8ff0fc3fc4fc4fff7ffbffdffe :=
  checkedBranch _ _ _ t4_12529 r4_12529 (by decide +kernel)

def t4_12530 (_j : ℕ) : ℕ :=
0x1ed

def r4_12530 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_12530 : Branch 4 0x180280300020040000000000000000 0x7ffbffd8fe8ff0fc2fc5fc2fff7ffbffdffe :=
  checkedBranch _ _ _ t4_12530 r4_12530 (by decide +kernel)

def t4_12531 (_j : ℕ) : ℕ :=
0x8835015

def r4_12531 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_12531 : Branch 4 0x180280300000000000000000000000 0x7ffbffd8fe8ff0fc1fc1fc6fff7ffbffdffe :=
  checkedBranch _ _ _ t4_12531 r4_12531 (by decide +kernel)

def t4_12534 (_j : ℕ) : ℕ :=
0x46c

def r4_12534 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_12534 : Branch 4 0x180200200000000000000000000000 0x7ffbffd8fe7fe7fdbfddfdefff7ffbffdffe :=
  checkedBranch _ _ _ t4_12534 r4_12534 (by decide +kernel)

def t4_12535 (_j : ℕ) : ℕ :=
0x3d87a9e403283c0a212

def r4_12535 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_12535 : Branch 4 0x100200000000000000000000000000 0x7ffbffd7feffd7ffbffdffefff7ffbffdffe :=
  checkedBranch _ _ _ t4_12535 r4_12535 (by decide +kernel)

def t4_12542 (_j : ℕ) : ℕ :=
0x20b87903920f42a84874a14

def r4_12542 (_j : ℕ) : ℕ :=
0x0

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem block4_12542 : Branch 4 0x0 0x7ffbffcffcfff7ffbffdffefff7ffbffdffe :=
  checkedBranch _ _ _ t4_12542 r4_12542 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem complete4 : Completed 4 := startBranch
 (joinBranch 4 0x0 0x7ffbffdffefff7ffbffdffefff7ffbffdffe 9 8 (by decide) (by decide)
 (joinBranch 4 0x100200000000000000000000000000 0x7ffbffdffefff7ffbffdffefff7ffbffdffe 9 7 (by decide) (by decide)
 (joinBranch 4 0x180200200000000000000000000000 0x7ffbffdffefff7ffbffdffefff7ffbffdffe 9 6 (by decide) (by decide)
 (joinBranch 4 0x1c0200200200000000000000000000 0x7ffbffdffefff7ffbffdffefff7ffbffdffe 9 5 (by decide) (by decide)
 (joinBranch 4 0x1e0200200200200000000000000000 0x7ffbffdffefff7ffbffdffefff7ffbffdffe 9 4 (by decide) (by decide)
 (joinBranch 4 0x1f0200200200200200000000000000 0x7ffbffdffefff7ffbffdffefff7ffbffdffe 8 7 (by decide) (by decide)
 (joinBranch 4 0x1f0280300200200200000000000000 0x7ffbffdffefff7ffbffdffefff7ffbffdffe 8 6 (by decide) (by decide)
 (joinBranch 4 0x1f02c0300300200200000000000000 0x7ffbffdffefff7ffbffdffefff7ffbffdffe 8 5 (by decide) (by decide)
 block4_8
 (joinBranch 4 0x1f02c0300300200200000000000000 0x7ffbffdffedff7ffbfedffefff7ffbffdffe 8 4 (by decide) (by decide)
 block4_276
 (joinBranch 4 0x1f02c0300300200200000000000000 0x7ffbffdffecff7ffbfedfeefff7ffbffdffe 7 6 (by decide) (by decide)
 block4_278
 (joinBranch 4 0x1f02c0300300200200000000000000 0x7ffbffdffecff3ff3fedfeefff7ffbffdffe 7 5 (by decide) (by decide)
 (joinBranch 4 0x1f02c0320300280200000000000000 0x7ffbffdffecff3ff3fedfeefff7ffbffdffe 7 4 (by decide) (by decide)
 block4_281
 block4_466)
 block4_1055))))
 block4_1736)
 block4_2517)
 (joinBranch 4 0x1e0200200200200000000000000000 0x7ffbffdefefff7ffbffdfdefff7ffbffdffe 8 7 (by decide) (by decide)
 (joinBranch 4 0x1e0280300200200000000000000000 0x7ffbffdefefff7ffbffdfdefff7ffbffdffe 8 6 (by decide) (by decide)
 (joinBranch 4 0x1e02c0300300200000000000000000 0x7ffbffdefefff7ffbffdfdefff7ffbffdffe 8 5 (by decide) (by decide)
 block4_2527
 (joinBranch 4 0x1e02c0300300200000000000000000 0x7ffbffdefedff7ffbfedfdefff7ffbffdffe 8 4 (by decide) (by decide)
 (joinBranch 4 0x1e02d0300300200100000000000000 0x7ffbffdefedff7ffbfedfdefff7ffbffdffe 7 6 (by decide) (by decide)
 block4_2544
 (joinBranch 4 0x1e02d0300300200100000000000000 0x7ffbffdefedff3ff3fedfdefff7ffbffdffe 7 5 (by decide) (by decide)
 (joinBranch 4 0x1e02d0320300280100000000000000 0x7ffbffdefedff3ff3fedfdefff7ffbffdffe 7 4 (by decide) (by decide)
 (joinBranch 4 0x1e02d0330300280180000000000000 0x7ffbffdefedff3ff3fedfdefff7ffbffdffe 6 5 (by decide) (by decide)
 block4_2548
 (joinBranch 4 0x1e02d0330300280180000000000000 0x7ffbffdefedff3ff1fe9fdefff7ffbffdffe 6 4 (by decide) (by decide)
 block4_2550
 (joinBranch 4 0x1e02d0330300280180000000000000 0x7ffbffdefedff3ff0fe9fdafff7ffbffdffe 5 4 (by decide) (by decide)
 block4_2552
 (joinBranch 4 0x1e02d0330300280180000000000000 0x7ffbffdefedff3ff0fe8fd8fff7ffbffdffe 3 2 (by decide) (by decide)
 (joinBranch 4 0x1e02d0330300280180004008000000 0x7ffbffdefedff3ff0fe8fd8fff7ffbffdffe 3 1 (by decide) (by decide)
 (joinBranch 4 0x1e02d0330300280180006008008000 0x7ffbffdefedff3ff0fe8fd8fff7ffbffdffe 3 0 (by decide) (by decide)
 (joinBranch 4 0x1e02d0330300280180007008008008 0x7ffbffdefedff3ff0fe8fd8fff7ffbffdffe 2 1 (by decide) (by decide)
 (joinBranch 4 0x1e02d033030028018000700a00c008 0x7ffbffdefedff3ff0fe8fd8fff7ffbffdffe 2 0 (by decide) (by decide)
 (joinBranch 4 0x1e02d033030028018000700b00c00c 0x7ffbffdefedff3ff0fe8fd8fff7ffbffdffe 1 0 (by decide) (by decide)
 (joinBranch 4 0x1e02d033030028018000700b00d00e 0x7ffbffdefedff3ff0fe8fd8fff7ffbffdffe 9 3 (by decide) (by decide)
 (joinBranch 4 0x1e82d033030028018020700b00d00e 0x7ffbffdefedff3ff0fe8fd8fff7ffbffdffe 9 2 (by decide) (by decide)
 block4_2561
 (joinBranch 4 0x1e82d033030028018020700b00d00e 0x7ffbffdebedff3ff0fe8fd8fff7dfbffdffe 9 1 (by decide) (by decide)
 block4_2563
 (joinBranch 4 0x1e82d033030028018020700b00d00e 0x7ffbffde9edff3ff0fe8fd8fff7dfbdfdffe 9 0 (by decide) (by decide)
 block4_2565
 (joinBranch 4 0x1e82d033030028018020700b00d00e 0x7ffbffde8edff3ff0fe8fd8fff7dfbdfddfe 8 3 (by decide) (by decide)
 block4_2567
 block4_2684))))
 block4_2967)
 block4_2974)
 block4_2975)
 block4_2976)
 block4_2977)
 block4_2978)
 block4_2979))))
 (joinBranch 4 0x1e02d0320300280100000000000000 0x7ffbffdefedff2ff3fedfd6fff7ffbffdffe 6 5 (by decide) (by decide)
 block4_2981
 (joinBranch 4 0x1e02d0320300280100000000000000 0x7ffbffdefedff2ff1fe9fd6fff7ffbffdffe 6 4 (by decide) (by decide)
 (joinBranch 4 0x1e02d0320310280140000000000000 0x7ffbffdefedff2ff1fe9fd6fff7ffbffdffe 5 4 (by decide) (by decide)
 block4_2986
 (joinBranch 4 0x1e02d0320310280140000000000000 0x7ffbffdefedff2ff1fe8fd4fff7ffbffdffe 3 2 (by decide) (by decide)
 (joinBranch 4 0x1e02d0320310280140004008000000 0x7ffbffdefedff2ff1fe8fd4fff7ffbffdffe 3 1 (by decide) (by decide)
 (joinBranch 4 0x1e02d0320310280140006008008000 0x7ffbffdefedff2ff1fe8fd4fff7ffbffdffe 3 0 (by decide) (by decide)
 (joinBranch 4 0x1e02d0320310280140007008008008 0x7ffbffdefedff2ff1fe8fd4fff7ffbffdffe 2 1 (by decide) (by decide)
 (joinBranch 4 0x1e02d032031028014000700a00c008 0x7ffbffdefedff2ff1fe8fd4fff7ffbffdffe 2 0 (by decide) (by decide)
 (joinBranch 4 0x1e02d032031028014000700b00c00c 0x7ffbffdefedff2ff1fe8fd4fff7ffbffdffe 1 0 (by decide) (by decide)
 (joinBranch 4 0x1e02d032031028014000700b00d00e 0x7ffbffdefedff2ff1fe8fd4fff7ffbffdffe 9 3 (by decide) (by decide)
 (joinBranch 4 0x1e82d032031028014020700b00d00e 0x7ffbffdefedff2ff1fe8fd4fff7ffbffdffe 9 2 (by decide) (by decide)
 block4_2995
 (joinBranch 4 0x1e82d032031028014020700b00d00e 0x7ffbffdebedff2ff1fe8fd4fff7dfbffdffe 9 1 (by decide) (by decide)
 block4_2997
 (joinBranch 4 0x1e82d032031028014020700b00d00e 0x7ffbffde9edff2ff1fe8fd4fff7dfbdfdffe 9 0 (by decide) (by decide)
 block4_2999
 (joinBranch 4 0x1e82d032031028014020700b00d00e 0x7ffbffde8edff2ff1fe8fd4fff7dfbdfddfe 8 3 (by decide) (by decide)
 block4_3001
 (joinBranch 4 0x1e82d032031028014020700b00d00e 0x7ffbffde8ed7f2ff1fe8fd4fef7dfbdfddfe 8 2 (by decide) (by decide)
 (joinBranch 4 0x1e82d432031028014020710b00d00e 0x7ffbffde8ed7f2ff1fe8fd4fef7dfbdfddfe 8 1 (by decide) (by decide)
 block4_3132
 (joinBranch 4 0x1e82d432031028014020710b00d00e 0x7ffbffde8ed5f2ff1fe8fd4fef7dfbcfddfe 8 0 (by decide) (by decide)
 block4_3134
 (joinBranch 4 0x1e82d432031028014020710b00d00e 0x7ffbffde8ed4f2ff1fe8fd4fef7dfbcfdcfe 7 3 (by decide) (by decide)
 block4_3136
 block4_3311)))
 block4_3570)))))
 block4_3575)
 block4_3582)
 block4_3583)
 block4_3584)
 block4_3585)
 block4_3586)
 block4_3587))
 block4_3588)))
 block4_3589))
 (joinBranch 4 0x1e02c0300300200000000000000000 0x7ffbffdefecff7ffbfedfcefff7ffbffdffe 7 6 (by decide) (by decide)
 block4_3597
 (joinBranch 4 0x1e02c0300300200000000000000000 0x7ffbffdefecff3ff3fedfcefff7ffbffdffe 7 5 (by decide) (by decide)
 (joinBranch 4 0x1e02c0320300280000000000000000 0x7ffbffdefecff3ff3fedfcefff7ffbffdffe 7 4 (by decide) (by decide)
 (joinBranch 4 0x1e02c0330300280080000000000000 0x7ffbffdefecff3ff3fedfcefff7ffbffdffe 6 5 (by decide) (by decide)
 block4_3601
 (joinBranch 4 0x1e02c0330300280080000000000000 0x7ffbffdefecff3ff1fe9fcefff7ffbffdffe 6 4 (by decide) (by decide)
 block4_3607
 (joinBranch 4 0x1e02c0330300280080000000000000 0x7ffbffdefecff3ff0fe9fcafff7ffbffdffe 5 4 (by decide) (by decide)
 (joinBranch 4 0x1e02c03303002900a0000000000000 0x7ffbffdefecff3ff0fe9fcafff7ffbffdffe 3 2 (by decide) (by decide)
 (joinBranch 4 0x1e02c03303002900a0004008000000 0x7ffbffdefecff3ff0fe9fcafff7ffbffdffe 3 1 (by decide) (by decide)
 (joinBranch 4 0x1e02c03303002900a0006008008000 0x7ffbffdefecff3ff0fe9fcafff7ffbffdffe 3 0 (by decide) (by decide)
 (joinBranch 4 0x1e02c03303002900a0007008008008 0x7ffbffdefecff3ff0fe9fcafff7ffbffdffe 2 1 (by decide) (by decide)
 (joinBranch 4 0x1e02c03303002900a000700a00c008 0x7ffbffdefecff3ff0fe9fcafff7ffbffdffe 2 0 (by decide) (by decide)
 (joinBranch 4 0x1e02c03303002900a000700b00c00c 0x7ffbffdefecff3ff0fe9fcafff7ffbffdffe 1 0 (by decide) (by decide)
 (joinBranch 4 0x1e02c03303002900a000700b00d00e 0x7ffbffdefecff3ff0fe9fcafff7ffbffdffe 9 3 (by decide) (by decide)
 (joinBranch 4 0x1e82c03303002900a020700b00d00e 0x7ffbffdefecff3ff0fe9fcafff7ffbffdffe 9 2 (by decide) (by decide)
 block4_3617
 (joinBranch 4 0x1e82c03303002900a020700b00d00e 0x7ffbffdebecff3ff0fe9fcafff7dfbffdffe 9 1 (by decide) (by decide)
 block4_3619
 (joinBranch 4 0x1e82c03303002900a020700b00d00e 0x7ffbffde9ecff3ff0fe9fcafff7dfbdfdffe 9 0 (by decide) (by decide)
 block4_3621
 (joinBranch 4 0x1e82c03303002900a020700b00d00e 0x7ffbffde8ecff3ff0fe9fcafff7dfbdfddfe 8 3 (by decide) (by decide)
 block4_3623
 block4_3850))))
 block4_4193)
 block4_4200)
 block4_4201)
 block4_4202)
 block4_4203)
 block4_4204)
 block4_4205)
 block4_4206)))
 block4_4207)
 block4_4218))))
 (joinBranch 4 0x1e0280300200200000000000000000 0x7ffbffdefebff7febffdfdefff7ffbffdffe 8 5 (by decide) (by decide)
 block4_4224
 (joinBranch 4 0x1e0280300200200000000000000000 0x7ffbffdefe9ff7febfedfdefff7ffbffdffe 8 4 (by decide) (by decide)
 (joinBranch 4 0x1e0290300200200100000000000000 0x7ffbffdefe9ff7febfedfdefff7ffbffdffe 7 6 (by decide) (by decide)
 block4_4227
 (joinBranch 4 0x1e0290300200200100000000000000 0x7ffbffdefe9ff3fe3fedfdefff7ffbffdffe 7 5 (by decide) (by decide)
 block4_4229
 (joinBranch 4 0x1e0290300200200100000000000000 0x7ffbffdefe9ff1fe3fe5fdefff7ffbffdffe 7 4 (by decide) (by decide)
 (joinBranch 4 0x1e0290310200200180000000000000 0x7ffbffdefe9ff1fe3fe5fdefff7ffbffdffe 6 5 (by decide) (by decide)
 (joinBranch 4 0x1e0290310220240180000000000000 0x7ffbffdefe9ff1fe3fe5fdefff7ffbffdffe 6 4 (by decide) (by decide)
 block4_4233
 (joinBranch 4 0x1e0290310220240180000000000000 0x7ffbffdefe9ff1fe2fe5fdafff7ffbffdffe 5 4 (by decide) (by decide)
 block4_4237
 (joinBranch 4 0x1e0290310220240180000000000000 0x7ffbffdefe9ff1fe2fe4fd8fff7ffbffdffe 3 2 (by decide) (by decide)
 (joinBranch 4 0x1e0290310220240180004008000000 0x7ffbffdefe9ff1fe2fe4fd8fff7ffbffdffe 3 1 (by decide) (by decide)
 block4_4240
 block4_5079)
 block4_5400)))
 block4_5811)
 block4_5812)))
 (joinBranch 4 0x1e0280300200200000000000000000 0x7ffbffdefe8ff7febfedfcefff7ffbffdffe 7 6 (by decide) (by decide)
 block4_5814
 (joinBranch 4 0x1e0280300200200000000000000000 0x7ffbffdefe8ff3fe3fedfcefff7ffbffdffe 7 5 (by decide) (by decide)
 block4_5816
 (joinBranch 4 0x1e0280300200200000000000000000 0x7ffbffdefe8ff1fe3fe5fcefff7ffbffdffe 7 4 (by decide) (by decide)
 block4_5818
 (joinBranch 4 0x1e0280300200200000000000000000 0x7ffbffdefe8ff0fe3fe5fc6fff7ffbffdffe 6 5 (by decide) (by decide)
 (joinBranch 4 0x1e0280300220240000000000000000 0x7ffbffdefe8ff0fe3fe5fc6fff7ffbffdffe 6 4 (by decide) (by decide)
 (joinBranch 4 0x1e0280300230240040000000000000 0x7ffbffdefe8ff0fe3fe5fc6fff7ffbffdffe 5 4 (by decide) (by decide)
 (joinBranch 4 0x1e0280300230250060000000000000 0x7ffbffdefe8ff0fe3fe5fc6fff7ffbffdffe 3 2 (by decide) (by decide)
 (joinBranch 4 0x1e0280300230250060004008000000 0x7ffbffdefe8ff0fe3fe5fc6fff7ffbffdffe 3 1 (by decide) (by decide)
 (joinBranch 4 0x1e0280300230250060006008008000 0x7ffbffdefe8ff0fe3fe5fc6fff7ffbffdffe 3 0 (by decide) (by decide)
 block4_5825
 block4_6526)
 block4_6749)
 block4_7032)
 block4_7447)
 block4_7448)
 block4_7451)))))))
 block4_7452))
 (joinBranch 4 0x1c0200200200000000000000000000 0x7ffbffddfefff7ffbfddffefff7ffbffdffe 9 4 (by decide) (by decide)
 block4_7458
 (joinBranch 4 0x1c0200200200000000000000000000 0x7ffbffdcfefff7ffbfddfdefff7ffbffdffe 8 7 (by decide) (by decide)
 (joinBranch 4 0x1c0280300200000000000000000000 0x7ffbffdcfefff7ffbfddfdefff7ffbffdffe 8 6 (by decide) (by decide)
 (joinBranch 4 0x1c02c0300300000000000000000000 0x7ffbffdcfefff7ffbfddfdefff7ffbffdffe 8 5 (by decide) (by decide)
 block4_7462
 (joinBranch 4 0x1c02c0300300000000000000000000 0x7ffbffdcfedff7ffbfcdfdefff7ffbffdffe 8 4 (by decide) (by decide)
 block4_7464
 (joinBranch 4 0x1c02c0300300000000000000000000 0x7ffbffdcfecff7ffbfcdfcefff7ffbffdffe 7 6 (by decide) (by decide)
 block4_7466
 (joinBranch 4 0x1c02c0300300000000000000000000 0x7ffbffdcfecff3ff3fcdfcefff7ffbffdffe 7 5 (by decide) (by decide)
 (joinBranch 4 0x1c02c0320300080000000000000000 0x7ffbffdcfecff3ff3fcdfcefff7ffbffdffe 7 4 (by decide) (by decide)
 (joinBranch 4 0x1c02c0330300080080000000000000 0x7ffbffdcfecff3ff3fcdfcefff7ffbffdffe 6 5 (by decide) (by decide)
 block4_7470
 (joinBranch 4 0x1c02c0330300080080000000000000 0x7ffbffdcfecff3ff1fc9fcefff7ffbffdffe 6 4 (by decide) (by decide)
 block4_7476
 (joinBranch 4 0x1c02c0330300080080000000000000 0x7ffbffdcfecff3ff0fc9fcafff7ffbffdffe 5 4 (by decide) (by decide)
 (joinBranch 4 0x1c02c03303000900a0000000000000 0x7ffbffdcfecff3ff0fc9fcafff7ffbffdffe 3 2 (by decide) (by decide)
 (joinBranch 4 0x1c02c03303000900a0004008000000 0x7ffbffdcfecff3ff0fc9fcafff7ffbffdffe 3 1 (by decide) (by decide)
 (joinBranch 4 0x1c02c03303000900a0006008008000 0x7ffbffdcfecff3ff0fc9fcafff7ffbffdffe 3 0 (by decide) (by decide)
 (joinBranch 4 0x1c02c03303000900a0007008008008 0x7ffbffdcfecff3ff0fc9fcafff7ffbffdffe 2 1 (by decide) (by decide)
 block4_7482
 block4_7969)
 block4_8382)
 block4_8689)
 block4_9324)
 block4_9965)))
 block4_9966)
 block4_9967))))
 block4_9976)
 block4_9989)))
 (joinBranch 4 0x180200200000000000000000000000 0x7ffbffdbfefff7fdbffdffefff7ffbffdffe 9 5 (by decide) (by decide)
 block4_9993
 (joinBranch 4 0x180200200000000000000000000000 0x7ffbffd9fefff7fdbfddffefff7ffbffdffe 9 4 (by decide) (by decide)
 block4_9995
 (joinBranch 4 0x180200200000000000000000000000 0x7ffbffd8fefff7fdbfddfdefff7ffbffdffe 8 7 (by decide) (by decide)
 (joinBranch 4 0x180280300000000000000000000000 0x7ffbffd8fefff7fdbfddfdefff7ffbffdffe 8 6 (by decide) (by decide)
 block4_9998
 (joinBranch 4 0x180280300000000000000000000000 0x7ffbffd8febff7fcbfddfdefff7ffbffdffe 8 5 (by decide) (by decide)
 block4_10000
 (joinBranch 4 0x180280300000000000000000000000 0x7ffbffd8fe9ff7fcbfcdfdefff7ffbffdffe 8 4 (by decide) (by decide)
 block4_10002
 (joinBranch 4 0x180280300000000000000000000000 0x7ffbffd8fe8ff7fcbfcdfcefff7ffbffdffe 7 6 (by decide) (by decide)
 block4_10004
 (joinBranch 4 0x180280300000000000000000000000 0x7ffbffd8fe8ff3fc3fcdfcefff7ffbffdffe 7 5 (by decide) (by decide)
 block4_10006
 (joinBranch 4 0x180280300000000000000000000000 0x7ffbffd8fe8ff1fc3fc5fcefff7ffbffdffe 7 4 (by decide) (by decide)
 block4_10008
 (joinBranch 4 0x180280300000000000000000000000 0x7ffbffd8fe8ff0fc3fc5fc6fff7ffbffdffe 6 5 (by decide) (by decide)
 (joinBranch 4 0x180280300020040000000000000000 0x7ffbffd8fe8ff0fc3fc5fc6fff7ffbffdffe 6 4 (by decide) (by decide)
 (joinBranch 4 0x180280300030040040000000000000 0x7ffbffd8fe8ff0fc3fc5fc6fff7ffbffdffe 5 4 (by decide) (by decide)
 (joinBranch 4 0x180280300030050060000000000000 0x7ffbffd8fe8ff0fc3fc5fc6fff7ffbffdffe 3 2 (by decide) (by decide)
 block4_10013
 (joinBranch 4 0x180280300030050060000000000000 0x7ffbffd8fe8ff0fc3fc5fc6fff3ff3ffdffe 3 1 (by decide) (by decide)
 (joinBranch 4 0x180280300030050060002000008000 0x7ffbffd8fe8ff0fc3fc5fc6fff3ff3ffdffe 3 0 (by decide) (by decide)
 block4_10960
 block4_11287)
 block4_11782))
 block4_12529)
 block4_12530)
 block4_12531)))))))
 block4_12534))))
 block4_12535)
 block4_12542)

end Seventeen
lemma internal_seventeen (h : Eight G) (n : Fintype.card V = 17) :
    ∃ part : V → Bool, IsInternal G part := by
  by_contra bad
  exact Seventeen.finish G ⟨h,bad,n⟩ Seventeen.complete2 Seventeen.complete3 Seventeen.complete4

theorem degree_eight_order_seventeen (W : Type) [Finite W] (K : SimpleGraph W)
    (n : Nat.card W = 17)
    (h : ∀ x, Nat.card {y : W // K.Adj x y} = 8) :
    ∃ part : W → Bool, IsInternal K part := by
  let _ := Fintype.ofFinite W
  exact internal_seventeen K (eight_of_card K h)
    (by simpa only [Nat.card_eq_fintype_card] using n)


end
end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular
theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H1_R1.H2 := by
  exact degree_eight_order_seventeen
