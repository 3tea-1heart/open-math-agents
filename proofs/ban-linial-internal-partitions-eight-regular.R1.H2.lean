import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1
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

lemma exists_pivot (h : Eight G) (hn : 16 ≤ Fintype.card V) :
    ∃ S x, Pivot G S x := by
  by_cases ex : ∃ T, Neutral G T
  · obtain ⟨T,ht⟩ := ex
    obtain ⟨S,x,p,_⟩ := neutral_pivot G h hn ht
    exact ⟨S,x,p⟩
  obtain ⟨S,hs,m⟩ := exists_min_image (univ.filter (Strong G)) Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,full_strong G h hn⟩⟩
  have s := (mem_filter.mp hs).2
  obtain ⟨U,hu,⟨x,hx⟩,_⟩ := s
  have hx' := hu hx
  have w : Weak G (S.erase x) := by
    intro bad
    have e := m (S.erase x) (mem_filter.mpr ⟨mem_univ _,bad⟩)
    rw [card_erase_of_mem hx'] at e
    have := card_pos.mpr (show S.Nonempty from ⟨x,hx'⟩)
    omega
  refine ⟨S,x,hx',(mem_filter.mp hs).2,?_⟩
  by_contra bad
  exact ex ⟨_,w,bad⟩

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

lemma first_pivot (h : Eight G) (hn : 16 ≤ Fintype.card V) :
    ∃ S x, FirstPivot G S x := by
  obtain ⟨S,x,p⟩ := exists_pivot G h hn
  obtain ⟨X,hX,m⟩ := exists_min_image (univ.filter (fun T => ∃ y, Pivot G T y)) (cut G)
    ⟨S, mem_filter.mpr ⟨mem_univ _, x,p⟩⟩
  obtain ⟨y,py⟩ := (mem_filter.mp hX).2
  have pX : MinPivot G X y :=
    ⟨py, fun T z pz => m T (mem_filter.mpr ⟨mem_univ _,z,pz⟩)⟩
  obtain ⟨U,hU,l⟩ := exists_min_image (univ.filter (fun T => ∃ z, MinPivot G T z)) Finset.card
    ⟨X, mem_filter.mpr ⟨mem_univ _,y,pX⟩⟩
  obtain ⟨z,pz⟩ := (mem_filter.mp hU).2
  exact ⟨U,z,pz, fun T u pu => l T (mem_filter.mpr ⟨mem_univ _,u,pu⟩)⟩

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

lemma pivot_height (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S A : Finset V} {x : V} (p : FirstPivot G S x) (hm : Densest G A)
    (ha : Aᶜ.card ≤ A.card) :
    cut G A + 2*(A.card - S.card) ≤ cut G S := by
  have i := first_size G h hn p
  have n := card_le_univ A
  rw [card_compl] at ha
  have a := degree_count G h S
  have b := degree_count G h A
  have := extend_core_bound G h hn hm S p.1.1.2.1 (by omega)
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
def componentCap (j r : ℕ) : ℕ :=
  if r = 1 then 0 else if r = 2 then j / 2 else if r = 3 then 2*j / 3
  else if r = 4 then (3*j+3)/4 else j + (3*(r-1))/2

def markedCap (m r f : ℕ) : ℕ :=
  let z := 24 + componentCap (m-5) r
  if r = 1 then min z 22 else if r = 2 ∧ f = 1 then min z ((35+m)/2) else z

lemma component_linear (j r : ℕ) : 2 * componentCap j r ≤ 2*j+3*(r-1) := by
  unfold componentCap
  split_ifs <;> omega

lemma marked_linear (m r f : ℕ) :
    2 * markedCap m r f ≤ 48 + 2*(m-5)+3*(r-1) := by
  have := component_linear (m-5) r
  unfold markedCap
  dsimp only
  split_ifs <;> omega

structure PrefixTest (b h g d p q j k u v : ℕ) : Prop where
  parity : d ≤ 1
  length : g ≤ h
  left : p = (b-2-g)/2
  right : q+1 = p+g
  leftCount : j ≤ p
  rightCount : k+v ≤ q
  loss : u ≤ 2*g+d
  intersect : v ≤ u
  charge : j+k ≤ 8+h
  fst : 2*p+3 ≤ 5*j + markedCap (p+3-j) (1+h-g) 1
  snd : 2*q+3 ≤ v+5*k + markedCap (q-v+3-k) (1+h+g+d-u) (1+2*g+d-u)

lemma prefix_linear {b h g d p q j k u v : ℕ} (t : PrefixTest b h g d p q j k u v) :
    2*b ≤ 148+14*h+3*d ∧ b+2-d ≤ 77+7*h := by
  obtain ⟨a,c,e,f,i,l,s,z,w,x,y⟩ := t
  have t₁ := marked_linear (p+3-j) (1+h-g) 1
  have t₂ := marked_linear (q-v+3-k) (1+h+g+d-u) (1+2*g+d-u)
  have pcap : 2*p ≤ 8*j+38+3*(h-g) := by omega
  have qcap : 2*q ≤ 8*k+38+3*(h+g+d) := by omega
  omega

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

lemma lower_inside {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (sub : T ⊆ S) (x : V) :
    inside G S x + T.card ≤ inside G T x + S.card := by
  have a := inside_split G sub x
  have b := inside_card G (S \ T) x
  rw [card_sdiff_of_subset sub] at b
  have := card_le_card sub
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

lemma fan_core (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {U T : Finset V} (f : Fan G U T) {x : V} (hx : x ∈ T) : Core G (U.erase x) := by
  have b : 0 < (T.erase x).card := by rw [card_erase_of_mem hx,f.size];decide
  obtain ⟨y,hy⟩ := card_pos.mp b
  exact min_core G h hn (f.piv _ hx _ (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm)

lemma fan_small_point (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {U T : Finset V} (f : Fan G U T) {w : V} (hw : w ∈ U) (dw : inside G U w < 5) :
    w ∉ T ∧ inside G U w = 4 ∧ ∀ x ∈ T, ¬ G.Adj x w := by
  have out : w ∉ T := fun wt => dw.ne (f.low _ wt)
  have e : ∀ x ∈ T, inside G U w = 4 ∧ ¬ G.Adj x w := by
    intro x hx
    have wx : w ≠ x := fun eq => out (eq.symm ▸ hx)
    have a := (fan_core G h hn f hx).2 _ (mem_erase.mpr ⟨wx,hw⟩)
    have b := inside_erase G (f.sub hx) w
    split at b
    · omega
    · exact ⟨by omega,by assumption⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by rw [f.size]; decide)
  exact ⟨out,(e _ hx).1,fun y hy => (e _ hy).2⟩

lemma fan_shrink (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V)
    {U T : Finset V} (f : Fan G U T) {w : V} (hw : w ∈ U) (dw : inside G U w < 5) :
    Fan G (U.erase w) T := by
  obtain ⟨out,d,avoid⟩ := fan_small_point G h hn f hw dw
  have ne : ∀ x ∈ T, x ≠ w := fun _ hx eq => out (eq ▸ hx)
  refine ⟨fun x hx => mem_erase.mpr ⟨ne _ hx,f.sub hx⟩,f.size,f.adj,?_,?_⟩
  · intro x hx
    have e := inside_erase G hw x
    rw [if_neg (fun wx => avoid _ hx wx.symm), f.low x hx] at e
    omega
  intro x hx y hy xy
  have q := f.piv _ hx _ hy xy
  let S := U.erase x
  have ws : w ∈ S := mem_erase.mpr ⟨(ne _ hx).symm,hw⟩
  have es : inside G S w = 4 := by
    have a := inside_erase G (f.sub hx) w
    rw [if_neg (avoid _ hx),d] at a
    unfold S
    omega
  have same : cut G (S.erase w) = cut G S := by
    have a := erase_degree G h ws
    omega
  have strong : Strong G (S.erase w) := by
    by_contra bad
    rcases pivot_transition G h n q q.1.2.1 ws bad with le|pw
    · change cut G S + 2 ≤ cut G (S.erase w) at le
      omega
    have pw' : MinPivot G S w := ⟨pw,q.2⟩
    have c := min_core G h hn (min_reverse G h hn pw')
    have xout : x ∈ (S.erase w)ᶜ := by simp [S]
    have dx := c.2 _ xout
    have a := inside_add G h x (S.erase w)
    have b := inside_erase G (f.sub hx) x
    simp at b
    have e := inside_erase G ws x
    rw [if_neg (fun wx => avoid _ hx wx.symm)] at e
    have low := f.low _ hx
    change inside G U x = inside G S x at b
    omega
  have rev : (U.erase w).erase x = S.erase w := by
    ext; simp [S];tauto
  rw [rev]
  have yx : y ∈ S.erase w := mem_erase.mpr ⟨ne _ hy,q.1.1⟩
  refine ⟨⟨yx,strong,strong_mono G q.1.2.2 ?_⟩,by rw [same];exact q.2⟩
  intro z hz
  apply mem_compl.mpr
  intro a
  obtain ⟨zy,zw⟩ := mem_erase.mp a
  exact mem_compl.mp hz (mem_erase.mpr ⟨zy,(mem_erase.mp zw).2⟩)

inductive Trimming (T : Finset V) : Finset V → Finset V → Prop where
  | done (U : Finset V) : Trimming T U U
  | step {U W : Finset V} {x : V} (hx : x ∈ U) (out : x ∉ T)
      (d : inside G U x = 4) (avoid : ∀ t ∈ T, ¬ G.Adj t x)
      (tail : Trimming T (U.erase x) W) : Trimming T U W

lemma trim_fan (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V)
    {U T : Finset V} (f : Fan G U T) :
    ∃ W, Fan G W T ∧ (∀ x ∈ W, 5 ≤ inside G W x) ∧ Trimming G T U W := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases good : ∀ x ∈ U, 5 ≤ inside G U x
    · exact ⟨U,f,good,.done _⟩
    push Not at good
    obtain ⟨x,hx,d⟩ := good
    obtain ⟨out,dx,avoid⟩ := fan_small_point G h hn f hx d
    obtain ⟨W,fw,mn,path⟩ := ih (U.erase x) (erase_ssubset hx) (fan_shrink G h hn n f hx d)
    exact ⟨W,fw,mn,.step hx out dx avoid path⟩

lemma trim_cut (h : Eight G)
    {U T W : Finset V} (p : Trimming G T U W) : W ⊆ U ∧ cut G W = cut G U := by
  induction p with
  | done U => exact ⟨Subset.rfl,rfl⟩
  | step hx out d avoid tail ih =>
    have := erase_degree G h hx
    exact ⟨Subset.trans ih.1 (erase_subset _ _), ih.2.trans (by omega)⟩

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

theorem opposing_fans (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {S : Finset V} {x : V} (p : FirstPivot G S x) :
    ∃ U T W, Fan G U T ∧ Fan G W T ∧ Trimming G T (Uᶜ ∪ T) W ∧
      (∀ z ∈ U, 5 ≤ inside G U z) ∧ (∀ z ∈ W, 5 ≤ inside G W z) ∧
      U.card = S.card+1 ∧ S.card+1 ≤ W.card ∧
      cut G U + 2 = cut G S ∧ cut G W + 2 = cut G S ∧
      U ∩ W = T ∧ Weak G Uᶜ ∧ Weak G Wᶜ ∧ Weak G (U \ T) ∧
      ((Uᶜ ∪ T) \ W).card + 2*S.card ≤ Fintype.card V + 1 := by
  obtain ⟨U,T,f,uc,cu,du⟩ := initial_fan G h hn n p
  have rev := fan_reverse G h hn f
  obtain ⟨W,g,pathMin,path⟩ := trim_fan G h hn n rev
  obtain ⟨wc,cw⟩ := fan_height G h p g
  obtain ⟨sub,_⟩ := trim_cut G h path
  have e : U ∩ W = T := by
    ext z
    constructor
    · intro hz
      obtain ⟨uz,wz⟩ := mem_inter.mp hz
      exact (mem_union.mp (sub wz)).resolve_left (fun a => mem_compl.mp a uz)
    · exact fun a => mem_inter.mpr ⟨f.sub a,g.sub a⟩
  have aux : ∀ X, Fan G X T → Weak G Xᶜ := by
    intro X q bad
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < T.card by rw [f.size]; decide)
    exact hn (disjoint_cores G h ⟨_,erase_subset z X,fan_core G h hn q hz⟩ bad)
  refine ⟨U,T,W,f,g,path,du,pathMin,uc,wc,cu,cw,e,aux _ f,aux _ g,?_,?_⟩
  · have eq : U \ T = (Uᶜ ∪ T)ᶜ := by ext; simp
    rw [eq]
    exact aux _ rev
  · have dis : Disjoint Uᶜ T := disjoint_left.mpr fun _ a b => mem_compl.mp a (f.sub b)
    rw [card_sdiff_of_subset sub, card_union_of_disjoint dis, card_compl, f.size]
    have := card_le_univ U
    have count := card_le_card sub
    rw [card_union_of_disjoint dis,card_compl,f.size] at count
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

lemma trim_charge (h : Eight G) {T U W Q : Finset V} (path : Trimming G T U W)
    (sub : Q ⊆ U) (ends : ∀ x ∈ Q, inside G ((U \ Q) \ T) x ≤ 3) :
    across G (Q ∩ W) W + 5*Q.card ≤ across G Q U + 5*(Q ∩ W).card := by
  induction path generalizing Q with
  | done U =>
    have e : Q ∩ U = Q := by ext x; simp; exact fun a => sub a
    rw [e]
  | @step U W w hw out d avoid tail ih =>
    by_cases wq : w ∈ Q
    · have l : Q.erase w ⊆ U.erase w := by
        intro y hy
        exact mem_erase.mpr ⟨(mem_erase.mp hy).1,sub (mem_erase.mp hy).2⟩
      have e : U.erase w \ Q.erase w = U \ Q := by
        ext y
        simp
        grind
      have t := ih l (by
        rw [e]
        exact fun x hx => ends _ (mem_erase.mp hx).2)
      have subw : W ⊆ U.erase w := (trim_cut G h tail).1
      have same : Q.erase w ∩ W = Q ∩ W := by
        ext y
        have a : y ∈ W → y ≠ w := fun h => (mem_erase.mp (subw h)).1
        simp;tauto
      rw [same,card_erase_of_mem wq] at t
      have a := inside_split G sub w
      have b : inside G (U \ Q) w ≤ 3 := by
        have z := ends w wq
        have eq : ((U \ Q) \ T).filter (fun y => G.Adj w y) =
            (U \ Q).filter (fun y => G.Adj w y) := by
          ext y
          simp only [mem_filter,mem_sdiff]
          exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,fun b => avoid y b a.2.symm⟩,a.2⟩⟩
        rw [inside,sum_boole,Nat.cast_id,eq] at z
        rwa [inside,sum_boole,Nat.cast_id]
      have c := inside_erase G wq w
      simp at c
      have v := sum_erase_add Q (inside G U) wq
      change across G (Q.erase w) U + inside G U w = across G Q U at v
      have k := sum_erase_add U (inside G (Q.erase w)) hw
      change across G (U.erase w) (Q.erase w) + inside G (Q.erase w) w =
        across G U (Q.erase w) at k
      rw [across_sym G (U.erase w), across_sym G U] at k
      omega
    · have l : Q ⊆ U.erase w := fun y hy =>
        mem_erase.mpr ⟨fun e => wq (e ▸ hy),sub hy⟩
      have t := ih l (by
        intro x hx
        apply le_trans _ (ends x hx)
        apply inside_mono
        intro z hz
        obtain ⟨c,d⟩ := mem_sdiff.mp hz
        obtain ⟨a,b⟩ := mem_sdiff.mp c
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_erase.mp a).2,b⟩,d⟩)
      have a : across G Q (U.erase w) ≤ across G Q U :=
        sum_le_sum fun y _ => inside_mono G (erase_subset _ _) y
      omega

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

lemma dual_charge (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A U T P Q W : Finset V} (hm : Densest G A) (f : Fan G U T)
    (path : Trimming G T (Uᶜ ∪ T) W)
    (du : ∀ z ∈ U, 5 ≤ inside G U z) (dw : ∀ z ∈ W, 5 ≤ inside G W z)
    (p : Peel G (U \ T) P) (q : Peel G Uᶜ Q)
    (gap g : ℕ) (cu : cut G U + 2 = cut G A + 2*gap)
    (size : U.card + g = A.card+1)
    (balance : Q.card + 1 = P.card + g)
    (lower : 2 ≤ P.card + Q.card)
    (upper : 2*(P.card + Q.card + 3) ≤ Fintype.card V) :
    highCount G P U + highCount G (Q ∩ W) W ≤ 8+gap := by
  have e := prefix_exchange G h hn hm f p q gap g cu size balance lower upper
  have j := high_charge G (show P ⊆ U from fun _ a => (mem_sdiff.mp (p.sub a)).1) du
  have k := high_charge G (show Q ∩ W ⊆ W from fun _ a => (mem_inter.mp a).2) dw
  have r := (fan_contacts G f p.sub).2
  have a : Q ⊆ Uᶜ ∪ T := fun _ z => mem_union.mpr (.inl (q.sub z))
  have b : ((Uᶜ ∪ T) \ Q) \ T = Uᶜ \ Q := by
    ext x
    have t : x ∈ T → x ∈ U := fun z => f.sub z
    simp
    tauto
  have l := trim_charge G h path a (by rw [b];exact q.ends)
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
def Active (Z : Finset V) (x y : V) : Prop :=
  G.Adj x y ∧ Strong G (Z \ {x,y})ᶜ

lemma active_pair_set {V : Type} [DecidableEq V] (Z : Finset V) (x y : V) :
    Z \ {x,y} = (Z.erase x).erase y := by
  ext z
  simp only [mem_sdiff,mem_insert,mem_singleton,mem_erase]
  tauto

lemma active_symm {Z : Finset V} {x y : V} (a : Active G Z x y) : Active G Z y x := by
  refine ⟨a.1.symm,?_⟩
  rw [show ({y,x} : Finset V) = {x,y} by ext; simp [or_comm]]
  exact a.2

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

lemma active_hit (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X Z M : Finset V} {v r : V} (p : FirstPivot G X v)
    (cz : cut G Z + 2 = cut G X) (deg : ∀ z ∈ Z, 5 ≤ inside G Z z)
    (rz : r ∉ Z) (mz : M ⊆ Z) (dr : inside G M r = 5)
    {x y : V} (hx : x ∈ roots G Z) (hy : y ∈ roots G Z) (a : Active G Z x y) :
    x ∈ M ∨ y ∈ M := by
  by_contra! bad
  obtain ⟨st,eq,_⟩ := active_source G h cz deg hx hy a.1
  have pv : MinPivot G (Z.erase x) y := by
    refine ⟨⟨mem_erase.mpr ⟨a.1.ne.symm,(mem_filter.mp hy).1⟩,st,?_⟩,?_⟩
    · rw [← active_pair_set]; exact a.2
    · rw [eq]; exact p.1.2
  have co := min_core G h hn (min_reverse G h hn pv)
  have rr : r ∈ ((Z.erase x).erase y)ᶜ :=
    mem_compl.mpr fun t => rz (mem_erase.mp (mem_erase.mp t).2).2
  have mm : M ⊆ (Z.erase x).erase y := by
    intro z hz
    exact mem_erase.mpr ⟨fun e => bad.2 (e ▸ hz),mem_erase.mpr ⟨fun e => bad.1 (e ▸ hz),mz hz⟩⟩
  have f := co.2 r rr
  have g := inside_mono G mm r
  have i := inside_add G h r ((Z.erase x).erase y)
  omega

lemma active_switch (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X Z : Finset V} {v : V} (p : FirstPivot G X v)
    (cz : cut G Z + 2 = cut G X) (deg : ∀ z ∈ Z, 5 ≤ inside G Z z)
    {x y z : V} (hx : x ∈ roots G Z) (hy : y ∈ roots G Z) (hz : z ∈ roots G Z)
    (a : Active G Z x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    Active G Z x z := by
  obtain ⟨st,_,cut⟩ := active_source G h cz deg hx hz xz
  have zx : z ∈ Z.erase x := mem_erase.mpr ⟨xz.ne.symm,(mem_filter.mp hz).1⟩
  have wk : Weak G ((Z.erase x).erase z) := by
    intro s
    have dy := inside_erase G (mem_filter.mp hx).1 y
    have d := inside_erase G zx y
    rw [if_pos a.1] at dy
    rw [if_pos yz.symm] at d
    have y5 : inside G Z y = 5 := (mem_filter.mp hy).2
    have t := strong_erase G s (x := y) (by omega)
    have ss : ((Z.erase x).erase z).erase y ⊆ Z \ {x,y} := by
      rw [active_pair_set]
      intro w hw
      obtain ⟨wy,wz⟩ := mem_erase.mp hw
      exact mem_erase.mpr ⟨wy,(mem_erase.mp wz).2⟩
    exact hn (disjoint_cores G h (strong_mono G t ss) a.2)
  rcases pivot_transition G h n p.1 st zx wk with b|b
  · omega
  · refine ⟨xz,?_⟩
    rw [active_pair_set]
    exact b.2.2

lemma active_triangle (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X Z : Finset V} {v : V} (p : FirstPivot G X v)
    (cz : cut G Z + 2 = cut G X) (deg : ∀ z ∈ Z, 5 ≤ inside G Z z)
    {x y : V} (hx : x ∈ roots G Z) (hy : y ∈ roots G Z) (a : Active G Z x y) :
    ∃ z ∈ roots G Z, Active G Z x z ∧ Active G Z y z := by
  obtain ⟨xz,dx⟩ := mem_filter.mp hx
  obtain ⟨yz,dy⟩ := mem_filter.mp hy
  have yx : y ∈ Z.erase x := mem_erase.mpr ⟨a.1.ne.symm,yz⟩
  have wk : Weak G ((Z.erase x).erase y) := by
    rw [← active_pair_set]
    exact fun s => hn (disjoint_cores G h s a.2)
  have ne : ((Z.erase x).erase y).Nonempty := by
    have := internal_bound G xz
    apply card_pos.mp
    rw [card_erase_of_mem yx,card_erase_of_mem xz]
    omega
  obtain ⟨z,hz,dz⟩ := weak_point G wk ne
  have zz := (mem_erase.mp (mem_erase.mp hz).2).2
  have lo := deg z zz
  have e := inside_erase G xz z
  have f := inside_erase G yx z
  have xadj : G.Adj x z := by
    by_contra bad
    rw [if_neg bad] at e
    split at f <;> omega
  have yadj : G.Adj y z := by
    by_contra bad
    rw [if_neg bad] at f
    split at e <;> omega
  rw [if_pos xadj] at e
  rw [if_pos yadj] at f
  have zr : z ∈ roots G Z := mem_filter.mpr ⟨zz,by omega⟩
  exact ⟨z,zr,active_switch G h n hn p cz deg hx hy zr a xadj yadj,
    active_switch G h n hn p cz deg hy hx zr (active_symm G a) yadj xadj⟩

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

lemma active_info (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A Z M : Finset V} {v r : V} {gap : ℕ} (p : FirstPivot G X v)
    (hm : Densest G A) (height : cut G X = cut G A + 2 * gap)
    (cz : cut G Z + 2 = cut G X) (deg : ∀ z ∈ Z, 5 ≤ inside G Z z)
    (rz : r ∉ Z) (mz : M ⊆ Z) (_mc : M.card = 5) (dr : inside G M r = 5) :
    ∀ x ∈ roots G Z, ∀ y ∈ roots G Z, G.Adj x y →
      (Z.card + gap - A.card = 1 → Active G Z x y) ∧
      (Z.card + gap - A.card = 2 → Z.card = X.card+1 → ¬ Active G Z x y →
        inside G (roots G Z) x ≤ 1) ∧
      (Active G Z x y → (x ∈ M ∨ y ∈ M) ∧ ∃ z ∈ roots G Z ∩ M, Active G Z x z) := by
  intro x hx y hy xy
  have t := inactive_structure G h n hn p hm height cz deg hx hy xy
  refine ⟨?_,fun ell f bad => (t bad).2 ell f,?_⟩
  · intro ell
    by_contra bad
    have := (t bad).1
    omega
  intro a
  refine ⟨active_hit G h hn p cz deg rz mz dr hx hy a,?_⟩
  by_cases ym : y ∈ M
  · exact ⟨y,mem_inter.mpr ⟨hy,ym⟩,a⟩
  obtain ⟨z,hz,ax,ay⟩ := active_triangle G h n hn p cz deg hx hy a
  have zm := (active_hit G h hn p cz deg rz mz dr hy hz ay).resolve_left ym
  exact ⟨z,mem_inter.mpr ⟨hz,zm⟩,ax⟩

inductive WalkSet {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V → Prop
  | empty : WalkSet G ∅
  | step {P : Finset V} {x : V} (prev : WalkSet G P) (fresh : x ∉ P)
      (ok : 2*(insert x P).card ≤ twice G (insert x P)+2) : WalkSet G (insert x P)

lemma walk_append {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {P Q : Finset V} (p : WalkSet G P) (closed : 2*P.card ≤ twice G P)
    (q : WalkSet G Q) (dis : Disjoint P Q) : WalkSet G (P ∪ Q) := by
  induction q with
  | empty => rw [union_empty]; exact p
  | @step Q x prev fresh ok ih =>
    have ds : Disjoint P Q := dis.mono_right (fun _ h => mem_insert_of_mem h)
    have xp : x ∉ P := fun hx => disjoint_left.mp dis hx (mem_insert_self _ _)
    have eq : P ∪ insert x Q = insert x (P ∪ Q) := by ext; simp
    rw [eq]
    apply WalkSet.step (ih ds) (fun t => (mem_union.mp t).elim xp fresh)
    rw [← eq,card_union_of_disjoint dis,twice_union G dis]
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

lemma walk_forest {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {r : ℕ}
    (forest : ∀ P ⊆ S, WalkSet G P → P.Nonempty →
      P.card ≤ r ∧ twice G P < 2*P.card) :
    twice G S ≤ 2*S.card ∧
    (r = 1 → twice G S = 0) ∧ (r = 2 → twice G S ≤ S.card) ∧
    (r = 3 → 3*twice G S ≤ 4*S.card) ∧ (r = 4 → 2*twice G S ≤ 3*S.card) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with eq|ne
    · simp [eq,twice]
    obtain ⟨x,hx⟩ := ne
    have single : WalkSet G ({x} : Finset V) := by
      apply WalkSet.step WalkSet.empty (notMem_empty x)
      rw [card_insert_of_notMem (notMem_empty x), card_empty]
      omega
    obtain ⟨P,hp,mx⟩ := exists_max_image (S.powerset.filter (WalkSet G)) Finset.card
      ⟨{x},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),single⟩⟩
    obtain ⟨sp,p⟩ := mem_filter.mp hp
    have ps := mem_powerset.mp sp
    have pos : 0 < P.card := by
      have l := mx {x} (mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),single⟩)
      rw [card_singleton] at l
      exact l
    obtain ⟨pc,pe⟩ := forest P ps p (card_pos.mp pos)
    have no : ∀ y ∈ S \ P, inside G P y = 0 := by
      intro y hy
      obtain ⟨ys,yp⟩ := mem_sdiff.mp hy
      by_contra bad
      have lo : 2*P.card ≤ twice G P + 2 := by
        cases p with
        | empty => simp
        | step _ _ ok => exact ok
      have ext : WalkSet G (insert y P) := by
        apply WalkSet.step p yp
        rw [card_insert_of_notMem yp,twice_insert G yp]
        omega
      have extra := mx _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ys ps),ext⟩)
      rw [card_insert_of_notMem yp] at extra
      omega
    have c := card_sdiff_of_subset ps
    have a := card_le_card ps
    have sub : S \ P ⊆ S := sdiff_subset
    have ss : S \ P ⊂ S := by
      refine ⟨sub,?_⟩
      intro back
      have := card_le_card back
      omega
    obtain ⟨e,e1,e2,e3,e4⟩ := ih (S \ P) ss (fun Q qs => forest Q (Subset.trans qs sub))
    have eq := walk_split G ps no
    obtain ⟨k,hk⟩ := twice_even G P
    exact ⟨by omega,by intro t;have := e1 t;omega,by intro t;have := e2 t;omega,
      by intro t;have := e3 t;omega,by intro t;have := e4 t;omega⟩

lemma walk_cap {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {r : ℕ} (deg : ∀ x ∈ S, inside G S x ≤ 5)
    (bound : ∀ P ⊆ S, WalkSet G P →
      P.card ≤ r ∧ (P.Nonempty → 2*P.card ≤ twice G P → P.card ≤ r-1)) :
    twice G S ≤ 2 * componentCap S.card r := by
  let good : Finset V → Prop := fun P => WalkSet G P ∧ 2*P.card ≤ twice G P
  obtain ⟨P,hp,mx⟩ := exists_max_image (S.powerset.filter good) Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),WalkSet.empty,by simp⟩⟩
  obtain ⟨sp,p,closed⟩ := mem_filter.mp hp
  have ps := mem_powerset.mp sp
  have pc : P.card ≤ r-1 := by
    rcases P.eq_empty_or_nonempty with eq|ne
    · simp [eq]
    exact (bound P ps p).2 ne closed
  have no : ∀ x ∈ S \ P, inside G P x = 0 := by
    intro x hx
    obtain ⟨xs,xp⟩ := mem_sdiff.mp hx
    by_contra bad
    have ok : 2*(insert x P).card ≤ twice G (insert x P) := by
      rw [card_insert_of_notMem xp,twice_insert G xp]
      omega
    have ext : good (insert x P) := ⟨WalkSet.step p xp (by omega),ok⟩
    have extra := mx _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset xs ps),ext⟩)
    rw [card_insert_of_notMem xp] at extra
    omega
  have forest : ∀ Q ⊆ S \ P, WalkSet G Q → Q.Nonempty →
      Q.card ≤ r ∧ twice G Q < 2*Q.card := by
    intro Q qs q ne
    have sub : Q ⊆ S := Subset.trans qs sdiff_subset
    refine ⟨(bound Q sub q).1,?_⟩
    by_contra! bad
    have dis : Disjoint P Q := disjoint_left.mpr fun _ u v => (mem_sdiff.mp (qs v)).2 u
    have ext : good (P ∪ Q) := by
      refine ⟨walk_append G p closed q dis,?_⟩
      rw [card_union_of_disjoint dis,twice_union G dis]
      omega
    have extra := mx _ (mem_filter.mpr ⟨mem_powerset.mpr (union_subset ps sub),ext⟩)
    rw [card_union_of_disjoint dis] at extra
    have := card_pos.mpr ne
    omega
  obtain ⟨e,e1,e2,e3,e4⟩ := walk_forest G forest
  have eq := walk_split G ps no
  have size := card_sdiff_of_subset ps
  have small : P.card ≤ 3 → twice G P ≤ 2*P.card := by
    intro t
    have b := twice_cap G P
    rcases (show P.card = 0 ∨ P.card = 1 ∨ P.card = 2 ∨ P.card = 3 by omega)
      with h|h|h|h <;> rw [h] at b <;> omega
  have tiny : P.card ≤ 2 → P.card = 0 := by
    intro t
    have b := twice_cap G P
    rcases (show P.card = 0 ∨ P.card = 1 ∨ P.card = 2 by omega)
      with h|h|h <;> rw [h] at b <;> omega
  have big : twice G P ≤ P.card * 5 := by
    have t : (∑ x ∈ P, inside G P x) ≤ ∑ _x ∈ P, 5 :=
      sum_le_sum fun x hx => (inside_mono G ps x).trans (deg x (ps hx))
    rw [sum_const,smul_eq_mul] at t
    exact t
  have le := card_le_card ps
  obtain ⟨k,hk⟩ := twice_even G S
  unfold componentCap
  split_ifs with h1 h2 h3 h4
  · have := e1 h1;omega
  · have := e2 h2;have := tiny (by omega);omega
  · have := e3 h3;have := tiny (by omega);omega
  · have := e4 h4;have := small (by omega);omega
  · omega
lemma pinned_step (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X : Finset V} {v : V} (p : MinPivot G X v)
    {S : Finset V} {x r : V} (hx : x ∈ S) (hs : Strong G S)
    (ht : cut G (S.erase x) ≤ cut G X)
    (hr : r ∉ S.erase x) (d : 5 ≤ inside G (S.erase x) r) :
    Strong G (S.erase x) := by
  by_contra weak
  rcases pivot_transition G h n p hs hx weak with bad|px
  · omega
  have eq := (pivot_tight G h hn px).2
  have m : MinPivot G S x := ⟨px,fun T y py => le_trans (by omega) (p.2 T y py)⟩
  have a := min_core G h hn (min_reverse G h hn m)
  have b := a.2 _ (mem_compl.mpr hr)
  have := inside_add G h r (S.erase x)
  omega

lemma low_drop (h : Eight G) {P Z : Finset V} (sub : P ⊆ Z)
    (low : ∀ x ∈ P, inside G Z x = 5) :
    cut G (Z \ P) + twice G P = cut G Z + 2 * P.card := by
  have e := twice_diff G sub
  unfold across at e
  rw [sum_congr rfl low,sum_const,smul_eq_mul] at e
  have a := degree_count G h Z
  have b := degree_count G h (Z \ P)
  rw [card_sdiff_of_subset sub] at b
  have := card_le_card sub
  omega

lemma walk_strong (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X : Finset V} {v : V} (p : MinPivot G X v)
    {Z : Finset V} (hs : Strong G Z) (cz : cut G Z + 2 = cut G X)
    {r : V} (hr : r ∉ Z)
    {P : Finset V} (sub : P ⊆ Z)
    (low : ∀ x ∈ P, inside G Z x = 5)
    (mark : 5 ≤ inside G (Z \ P) r) (w : WalkSet G P) :
    Strong G (Z \ P) ∧ cut G (Z \ P) ≤ cut G X := by
  induction w with
  | empty => simp only [sdiff_empty]; exact ⟨hs,by omega⟩
  | @step P x prev fresh ok ih =>
    have e := low_drop G h sub low
    have t : cut G (Z \ insert x P) ≤ cut G X := by omega
    have ix := subset_insert x P
    have sm : Z \ insert x P ⊆ Z \ P :=
      fun _ hz => mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun a => (mem_sdiff.mp hz).2 (ix a)⟩
    have s := (ih (Subset.trans ix sub) (fun _ ha => low _ (ix ha))
      (le_trans mark (inside_mono G sm _))).1
    have eq : Z \ insert x P = (Z \ P).erase x := by ext; simp;tauto
    have xm := mem_sdiff.mpr ⟨sub (mem_insert_self x P),fresh⟩
    refine ⟨?_,t⟩
    rw [eq] at mark t ⊢
    exact pinned_step G h n hn p xm s t (fun a => hr (mem_sdiff.mp (mem_erase.mp a).2).1) mark

lemma walk_bound (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X : Finset V} {v : V} (p : MinPivot G X v)
    {A : Finset V} (hm : Densest G A)
    {gap : ℕ} (height : cut G X = cut G A + 2*gap)
    {Z : Finset V} (hs : Strong G Z) (cz : cut G Z + 2 = cut G X)
    {r : V} (hr : r ∉ Z)
    {S : Finset V} (sub : S ⊆ Z) (low : ∀ x ∈ S, inside G Z x = 5)
    (mark : 5 ≤ inside G (Z \ S) r) :
    ∀ P ⊆ S, WalkSet G P → P.card ≤ Z.card + gap - A.card ∧
    (P.Nonempty → 2*P.card ≤ twice G P → P.card ≤ Z.card + gap - A.card - 1) := by
  intro P ps w
  have pz := Subset.trans ps sub
  have lp : ∀ x ∈ P, inside G Z x = 5 := fun _ a => low _ (ps a)
  have sm : Z \ S ⊆ Z \ P :=
    fun _ hz => mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun a => (mem_sdiff.mp hz).2 (ps a)⟩
  obtain ⟨s,c⟩ := walk_strong G h n hn p hs cz hr pz lp (mark.trans (inside_mono G sm _)) w
  have e := low_drop G h pz lp
  have sz := card_sdiff_of_subset pz
  have pc := card_le_card pz
  by_cases le : (Z \ P).card ≤ A.card
  · have a := degree_count G h A
    have d := degree_count G h (Z \ P)
    have := extend_core_bound G h hn hm _ s le
    exact ⟨by omega,fun _ _ => by omega⟩
  · exact ⟨by omega,fun _ _ => by omega⟩

lemma trim_neighbors (h : Eight G) {T B W : Finset V} (p : Trimming G T B W) :
    ∀ x ∈ B \ W, 4 ≤ inside G (B \ T) x ∧ 4 ≤ inside G Wᶜ x := by
  induction p with
  | done B => simp
  | @step B W y hy _ dy avoid tail ih =>
    intro x hx
    obtain ⟨xb,xw⟩ := mem_sdiff.mp hx
    by_cases eq : x = y
    · subst x
      have r : inside G (B \ T) y = inside G B y := by
        rw [inside,inside,sum_boole,sum_boole]
        congr 2
        ext z
        simp only [mem_filter,mem_sdiff]
        exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,fun t => avoid _ t a.2.symm⟩,a.2⟩⟩
      have sub := Subset.trans (trim_cut G h tail).1 (erase_subset _ _)
      have lo := inside_mono G sub y
      have a := inside_add G h y W
      omega
    · obtain ⟨a,b⟩ := ih x (mem_sdiff.mpr ⟨mem_erase.mpr ⟨eq,xb⟩,xw⟩)
      exact ⟨le_trans a (inside_mono G (fun _ hz =>
        mem_sdiff.mpr ⟨(mem_erase.mp (mem_sdiff.mp hz).1).2,(mem_sdiff.mp hz).2⟩) _),b⟩

lemma opposing_contacts (h : Eight G)
    {T U W : Finset V} (f : Fan G U T) (g : Fan G W T)
    (p : Trimming G T (Uᶜ ∪ T) W) (eq : U ∩ W = T)
    (du : ∀ z ∈ U, 5 ≤ inside G U z) (dw : ∀ z ∈ W, 5 ≤ inside G W z) :
    (∀ x ∈ Uᶜ, inside G Uᶜ x ≤ 3 → 2 ≤ inside G T x) ∧
    (∀ x ∈ Wᶜ, inside G Wᶜ x ≤ 3 → 2 ≤ inside G T x) := by
  have d := trim_neighbors G h p
  constructor
  · intro x hx dx
    have xw : x ∈ W := by
      by_contra a
      have b := (d x (mem_sdiff.mpr ⟨mem_union.mpr (.inl hx),a⟩)).1
      have sub : (Uᶜ ∪ T) \ T ⊆ Uᶜ := fun _ hz =>
        (mem_union.mp (mem_sdiff.mp hz).1).resolve_right (mem_sdiff.mp hz).2
      have := inside_mono G sub x
      omega
    have sub : W \ T ⊆ Uᶜ := by
      intro y hy
      rw [← eq] at hy
      simp at hy
      exact mem_compl.mpr hy.2
    have a := inside_mono G sub x
    have b := inside_split G g.sub x
    have := dw x xw
    omega
  · intro x hx dx
    have xu : x ∈ U := by
      by_contra a
      have b := (d x (mem_sdiff.mpr ⟨mem_union.mpr (.inl (mem_compl.mpr a)),mem_compl.mp hx⟩)).2
      omega
    have sub : U \ T ⊆ Wᶜ := by
      intro y hy
      rw [← eq] at hy
      obtain ⟨yu,ny⟩ := mem_sdiff.mp hy
      exact mem_compl.mpr (fun a => ny (mem_inter.mpr ⟨yu,a⟩))
    have a := inside_mono G sub x
    have b := inside_split G f.sub x
    have := du x xu
    omega

lemma pins (h : Eight G) {T Z : Finset V} (f : Fan G Z T)
    (w : Weak G Zᶜ) (meet : ∀ x ∈ Zᶜ, inside G Zᶜ x ≤ 3 → 2 ≤ inside G T x) :
    ∃ r ∉ Z, ∃ M ⊆ Z, M.card = 5 ∧ inside G M r = 5 ∧
      ∃ x ∈ M, ∃ y ∈ M, G.Adj x y := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by rw [f.size];decide)
  have ne : Zᶜ.Nonempty := by
    have := inside_add G h a Z
    have := f.low a ha
    have := inside_card G Zᶜ a
    exact card_pos.mp (by omega)
  obtain ⟨r,hr,dr⟩ := weak_point G w ne
  have tr : 2 ≤ (links G T r).card := by rw [link_card]; exact meet _ hr (by omega)
  obtain ⟨x,hx,y,hy,yx⟩ := two_in tr
  have sz : 5 ≤ (links G Z r).card := by
    rw [link_card]
    have := inside_add G h r Z
    omega
  have sub : ({x,y} : Finset V) ⊆ links G Z r := by
    have l : links G T r ⊆ links G Z r := filter_subset_filter _ f.sub
    intro z hz
    simp at hz
    rcases hz with rfl|rfl
    · exact l hx
    · exact l hy
  obtain ⟨M,pm,mz,mc⟩ := exists_subsuperset_card_eq sub (by simp [yx.symm]) sz
  refine ⟨r,mem_compl.mp hr,M,Subset.trans mz (filter_subset _ _),mc,?_,x,
    pm (by simp),y,pm (by simp),f.adj _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 yx.symm⟩
  exact (inside_universal G (fun _ hw => (mem_filter.mp (mz hw)).2.symm)).trans mc

lemma marked_simple (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X : Finset V} {v : V} (p : MinPivot G X v)
    {A : Finset V} (hm : Densest G A)
    {gap : ℕ} (height : cut G X = cut G A + 2*gap)
    {Z : Finset V} (hs : Strong G Z) (cz : cut G Z + 2 = cut G X)
    {r : V} (hr : r ∉ Z) {M : Finset V} (mz : M ⊆ Z) (mc : M.card = 5)
    (dr : inside G M r = 5) (ed : ∃ x ∈ M, ∃ y ∈ M, G.Adj x y)
    {S : Finset V} (sub : S ⊆ roots G Z) :
    twice G S ≤ 2 * (24 + componentCap (S.card-5) (Z.card + gap - A.card)) := by
  let I := S ∩ M
  let D := S \ I
  have iz : I ⊆ M := inter_subset_right
  have is' : I ⊆ S := inter_subset_left
  have sz : S ⊆ Z := Subset.trans sub (filter_subset _ _)
  have ds : D ⊆ S := sdiff_subset
  have dz := Subset.trans ds sz
  have low : ∀ x ∈ D, inside G Z x = 5 := fun _ hx => (mem_filter.mp (sub (ds hx))).2
  have mark : 5 ≤ inside G (Z \ D) r := by
    rw [← dr]
    apply inside_mono
    exact fun x hx => mem_sdiff.mpr ⟨mz hx,fun hd =>
      (mem_sdiff.mp hd).2 (mem_inter.mpr ⟨ds hd,hx⟩)⟩
  have deg : ∀ x ∈ D, inside G D x ≤ 5 :=
    fun x hx => (inside_mono G dz x).trans (low _ hx).le
  have bound := walk_cap G deg (walk_bound G h n hn p hm height hs cz hr dz low mark)
  have mi : I.card ≤ 5 := (card_le_card iz).trans mc.le
  have edge : I.card = 5 → 2 ≤ twice G I := by
    intro ic
    have im : I = M := eq_of_subset_of_card_le iz (by omega)
    rw [im]
    obtain ⟨x,hx,y,hy,xy⟩ := ed
    have pos := (inside_pos G).mpr (show ∃ y ∈ M, G.Adj x y from ⟨y,hy,xy⟩)
    have s := sum_erase_add M (inside G M) hx
    obtain ⟨k,hk⟩ := twice_even G M
    unfold twice at hk ⊢
    omega
  have sum : across G I S ≤ 5*I.card := by
    rw [mul_comm,← smul_eq_mul]
    apply sum_le_card_nsmul
    exact fun x hx => (inside_mono G sz x).trans (mem_filter.mp (sub (is' hx))).2.le
  have k := twice_diff G is'
  change twice G D + _ = _ at k
  have dc : D.card = S.card-I.card := card_sdiff_of_subset is'
  have := card_le_card is'
  unfold componentCap at bound ⊢
  split_ifs at * <;> omega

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

lemma active_count {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {R M : Finset V} (mc : M.card = 5)
    (deg : ∀ x ∈ R, inside G R x ≤ 5)
    (cover : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → x ∈ M ∨ y ∈ M)
    (touch : ∀ x ∈ R, ∃ y ∈ R ∩ M, G.Adj x y) :
    twice G R ≤ 44 := by
  let I := R ∩ M
  have ir : I ⊆ R := inter_subset_left
  have i : I.card ≤ 5 := (card_le_card (show I ⊆ M from inter_subset_right)).trans mc.le
  have a : I.card ≤ twice G I := by
    calc
      _ = ∑ _x ∈ I, (1 : ℕ) := by simp
      _ ≤ twice G I := sum_le_sum (fun _ hx => (inside_pos G).mpr (touch _ (ir hx)))
  have b : across G I R ≤ 5 * I.card := by
    rw [mul_comm,← smul_eq_mul]
    apply sum_le_card_nsmul
    exact fun _ hx => deg _ (ir hx)
  have c : twice G (R \ I) = 0 := by
    apply zero_away
    intro x hx y hy e
    obtain ⟨xr,xn⟩ := mem_sdiff.mp hx
    obtain ⟨yr,yn⟩ := mem_sdiff.mp hy
    rcases cover _ xr _ yr e with xm|ym
    · exact xn (mem_inter.mpr ⟨xr,xm⟩)
    · exact yn (mem_inter.mpr ⟨yr,ym⟩)
  have := twice_diff G ir
  obtain ⟨k,hk⟩ := twice_even G R
  omega

lemma active_estimate {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Z M S : Finset V} (mc : M.card = 5) (sub : S ⊆ roots G Z)
    (act : V → V → Prop) (sym : ∀ x y, act x y → act y x)
    (adj : ∀ x y, act x y → G.Adj x y)
    (b : ℕ)
    (info : ∀ x ∈ roots G Z, ∀ y ∈ roots G Z, G.Adj x y →
      (¬ act x y → inside G (roots G Z) x ≤ b) ∧
      (act x y → (x ∈ M ∨ y ∈ M) ∧ ∃ z ∈ roots G Z ∩ M, act x z))
    (hb : b ≤ 1) :
    (b = 0 → twice G S ≤ 44) ∧ twice G S ≤ 35 + S.card := by
  let L := roots G Z
  let R := L.filter (fun x => ∃ y ∈ L, act x y)
  let T := S ∩ R
  have rl : R ⊆ L := filter_subset _ _
  have lz : L ⊆ Z := filter_subset _ _
  have ts : T ⊆ S := inter_subset_left
  have tr : T ⊆ R := inter_subset_right
  have deg : ∀ x ∈ R, inside G R x ≤ 5 := fun x hx =>
    (inside_mono G (Subset.trans rl lz) x).trans (mem_filter.mp (rl hx)).2.le
  have every : ∀ x ∈ R, ∀ y ∈ L, G.Adj x y → act x y := by
    intro x xr y yl xy
    by_contra bad
    have lo := ((info x (rl xr) y yl xy).1 bad).trans hb
    obtain ⟨z,zl,xz⟩ := (mem_filter.mp xr).2
    have yz := adjacent_unique G lo yl zl xy (adj _ _ xz)
    exact bad (yz.symm ▸ xz)
  have bound : twice G R ≤ 44 := by
    apply active_count G mc deg
    · intro x xr y yr xy
      exact ((info _ (rl xr) _ (rl yr) xy).2 (every _ xr _ (rl yr) xy)).1
    · intro x xr
      obtain ⟨y,yl,xy⟩ := (mem_filter.mp xr).2
      obtain ⟨z,zm,xz⟩ := ((info _ (rl xr) _ yl (adj _ _ xy)).2 xy).2
      have zr : z ∈ R := mem_filter.mpr ⟨(mem_inter.mp zm).1,x,rl xr,sym _ _ xz⟩
      exact ⟨z,mem_inter.mpr ⟨zr,(mem_inter.mp zm).2⟩,adj _ _ xz⟩
  have tt : twice G T ≤ 5*T.card := by
    rw [mul_comm,← smul_eq_mul]
    apply sum_le_card_nsmul
    exact fun x hx => (inside_mono G tr x).trans (deg _ (tr hx))
  have main : across G T S = twice G T := by
    apply sum_congr rfl
    intro x hx
    have a : inside G (S \ T) x = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hi
      obtain ⟨y,hy,xy⟩ := (inside_pos G).mp hi
      obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
      exact yn (mem_inter.mpr ⟨ys,mem_filter.mpr ⟨sub ys,x,sub (ts hx),
        sym _ _ (every _ (tr hx) _ (sub ys) xy)⟩⟩)
    exact (inside_split G ts x).trans (by rw [a,zero_add])
  have rest : twice G (S \ T) ≤ b * (S \ T).card := by
    rw [mul_comm,← smul_eq_mul]
    apply sum_le_card_nsmul
    intro x hx
    obtain ⟨xs,xn⟩ := mem_sdiff.mp hx
    by_contra! lt
    obtain ⟨y,hy,xy⟩ := (inside_pos G).mp (Nat.zero_le b |>.trans_lt lt)
    have yl := sub (mem_sdiff.mp hy).1
    have bad : ¬ act x y := fun e => xn (mem_inter.mpr ⟨xs,mem_filter.mpr ⟨sub xs,y,yl,e⟩⟩)
    exact lt.not_ge ((inside_mono G (Subset.trans sdiff_subset sub) _).trans
      ((info _ (sub xs) _ yl xy).1 bad))
  have eq := twice_diff G ts
  have l := (twice_mono G tr).trans bound
  rw [card_sdiff_of_subset ts] at rest
  have := card_le_card ts
  rcases Nat.eq_zero_or_pos b with bz|bz
  · rw [bz,zero_mul] at rest
    exact ⟨fun _ => by omega,by omega⟩
  · rw [show b = 1 by omega,one_mul] at rest
    exact ⟨by omega,by omega⟩

lemma marked_estimate (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X : Finset V} {v : V} (p : FirstPivot G X v)
    {A : Finset V} (hm : Densest G A)
    {gap : ℕ} (height : cut G X = cut G A + 2*gap)
    {Z T : Finset V} (f : Fan G Z T) (deg : ∀ x ∈ Z, 5 ≤ inside G Z x)
    (w : Weak G Zᶜ) (meet : ∀ x ∈ Zᶜ, inside G Zᶜ x ≤ 3 → 2 ≤ inside G T x)
    {S : Finset V} (sub : S ⊆ roots G Z) :
    twice G S ≤ 2 * markedCap S.card (Z.card+gap-A.card) (Z.card-X.card) := by
  obtain ⟨r,rz,M,mz,mc,dr,ed⟩ := pins G h f w meet
  obtain ⟨_,cz⟩ := fan_height G h p f
  have s : Strong G Z := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by rw [f.size];decide)
    exact ⟨Z.erase x,erase_subset _ _,fan_core G h hn f hx⟩
  have basic := marked_simple G h n hn p.1 hm height s cz rz mz mc dr ed sub
  have info := active_info G h n hn p hm height cz deg rz mz mc dr
  have est := active_estimate G mc sub (Active G Z) (fun _ _ a => active_symm G a)
    (fun _ _ a => a.1)
  unfold markedCap
  dsimp only
  split
  · rename_i one
    have e := (est 0 (by
      intro x hx y hy xy
      have a := info _ hx _ hy xy
      exact ⟨fun out => (out (a.1 one)).elim,a.2.2⟩) (by decide)).1 rfl
    omega
  · split
    · rename_i two
      have e := (est 1 (by
        intro x hx y hy xy
        have a := info _ hx _ hy xy
        exact ⟨a.2.1 two.1 (by omega),a.2.2⟩) le_rfl).2
      obtain ⟨k,hk⟩ := twice_even G S
      omega
    · exact basic
lemma trim_density (h : Eight G) {T U W Q : Finset V} (path : Trimming G T U W)
    (sub : Q ⊆ U) :
    twice G Q + 2*across G Q T + 8*Q.card + 2*across G (Q ∩ W) W ≤
      twice G (Q ∩ W) + 2*across G (Q ∩ W) T + 8*(Q ∩ W).card + 2*across G Q U := by
  induction path generalizing Q with
  | done U =>
    have e : Q ∩ U = Q := by ext x; simp; exact fun a => sub a
    rw [e]
  | @step U W w hw out d avoid tail ih =>
    by_cases wq : w ∈ Q
    · have l : Q.erase w ⊆ U.erase w := by
        intro y hy
        exact mem_erase.mpr ⟨(mem_erase.mp hy).1,sub (mem_erase.mp hy).2⟩
      have t := ih l
      have subw : W ⊆ U.erase w := (trim_cut G h tail).1
      have same : Q.erase w ∩ W = Q ∩ W := by
        ext y
        have a : y ∈ W → y ≠ w := fun h => (mem_erase.mp (subw h)).1
        simp;tauto
      rw [same,card_erase_of_mem wq] at t
      have a := twice_insert G (notMem_erase w Q)
      rw [insert_erase wq] at a
      have b := sum_erase_add Q (inside G T) wq
      have empty : inside G T w = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro e
        obtain ⟨x,hx,xw⟩ := (inside_pos G).mp e
        exact avoid _ hx xw.symm
      change across G (Q.erase w) T + _ = across G Q T at b
      have v := sum_erase_add Q (inside G U) wq
      change across G (Q.erase w) U + inside G U w = across G Q U at v
      have k := sum_erase_add U (inside G (Q.erase w)) hw
      change across G (U.erase w) (Q.erase w) + inside G (Q.erase w) w =
        across G U (Q.erase w) at k
      rw [across_sym G (U.erase w), across_sym G U] at k
      have := card_pos.mpr (show Q.Nonempty from ⟨w,wq⟩)
      omega
    · have l : Q ⊆ U.erase w := fun y hy =>
        mem_erase.mpr ⟨fun e => wq (e ▸ hy),sub hy⟩
      have t := ih l
      have a : across G Q (U.erase w) ≤ across G Q U :=
        sum_le_sum fun y _ => inside_mono G (erase_subset _ _) y
      omega

lemma peel_density (h : Eight G) {T U W Q : Finset V} (path : Trimming G T U W)
    (f : Fan G W T) (sub : T ⊆ U) (p : Peel G (U \ T) Q) :
    2 * across G (Q ∩ W) W + 2 * Q.card + 6 ≤
    twice G ((Q ∩ W) ∪ T) + 8 * (Q ∩ W).card := by
  have e := twice_diff G p.sub
  have t := trim_density G h path (show Q ⊆ U from fun _ a => (mem_sdiff.mp (p.sub a)).1)
  have d : Disjoint (Q ∩ W) T :=
    disjoint_left.mpr fun _ a => (mem_sdiff.mp (p.sub (mem_inter.mp a).1)).2
  have a := across_diff G sub Q
  have b := p.cap
  have c := (fan_contacts G f (empty_subset _)).1
  rw [twice_union G d]
  omega

lemma high_delete
    {D T W : Finset V} (f : Fan G W T) (dw : ∀ x ∈ W, 5 ≤ inside G W x)
    (sub : D ⊆ W \ T) :
    ∃ S ⊆ roots G W, S.card + highCount G D W = D.card+3 ∧
      twice G (D ∪ T) + 10*D.card ≤
        twice G S + 2*across G D W + 10*highCount G D W := by
  let H := D.filter (fun x => 6 ≤ inside G W x)
  have hd : H ⊆ D := filter_subset _ _
  have dt : Disjoint D T := disjoint_left.mpr fun _ a => (mem_sdiff.mp (sub a)).2
  have du : D ∪ T ⊆ W := union_subset (Subset.trans sub sdiff_subset) f.sub
  have hu : H ⊆ D ∪ T := Subset.trans hd subset_union_left
  have low : ∀ x ∈ D \ H, inside G W x = 5 := by
    intro x hx
    obtain ⟨xd,xn⟩ := mem_sdiff.mp hx
    have a := dw _ (mem_sdiff.mp (sub xd)).1
    have b : ¬ 6 ≤ inside G W x := fun h => xn (mem_filter.mpr ⟨xd,h⟩)
    omega
  refine ⟨(D ∪ T) \ H,?_,?_,?_⟩
  · intro x hx
    obtain ⟨u,nh⟩ := mem_sdiff.mp hx
    refine mem_filter.mpr ⟨du u,?_⟩
    exact (mem_union.mp u).elim (fun xd => low _ (mem_sdiff.mpr ⟨xd,nh⟩)) (f.low x)
  · change _ + H.card = _
    rw [card_sdiff_of_subset hu, Nat.sub_add_cancel (card_le_card hu),card_union_of_disjoint dt,f.size]
  · have e := twice_diff G hu
    have le : across G H (D ∪ T) ≤ across G H W := sum_le_sum fun x _ => inside_mono G du x
    have eq := across_diff G hd W
    rw [across_sym G W D,across_sym G W H,across_sym G W (D \ H)] at eq
    have k : across G (D \ H) W = (D.card-H.card)*5 := by
      unfold across
      rw [sum_congr rfl low,sum_const,smul_eq_mul,card_sdiff_of_subset hd]
    have := card_le_card hd
    unfold highCount
    change _ ≤ _ + 10 * H.card
    omega

lemma one_prefix (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X : Finset V} {x : V} (p : FirstPivot G X x)
    {A : Finset V} (hm : Densest G A)
    {gap : ℕ} (height : cut G X = cut G A + 2*gap)
    {B Z T Q : Finset V} (f : Fan G Z T) (deg : ∀ x ∈ Z, 5 ≤ inside G Z x)
    (w : Weak G Zᶜ) (meet : ∀ x ∈ Zᶜ, inside G Zᶜ x ≤ 3 → 2 ≤ inside G T x)
    (path : Trimming G T B Z) (ts : T ⊆ B) (q : Peel G (B \ T) Q) :
    highCount G (Q ∩ Z) Z ≤ (Q ∩ Z).card ∧
    Q.card+(Q ∩ Z).card+3 ≤ 5*highCount G (Q ∩ Z) Z +
      markedCap ((Q ∩ Z).card+3-highCount G (Q ∩ Z) Z)
        (Z.card + gap - A.card) (Z.card-X.card) := by
  have a := peel_density G h path f ts q
  have sub : Q ∩ Z ⊆ Z \ T := fun _ hy =>
    mem_sdiff.mpr ⟨(mem_inter.mp hy).2,(mem_sdiff.mp (q.sub (mem_inter.mp hy).1)).2⟩
  obtain ⟨S,s,e,l⟩ := high_delete G f deg sub
  have cap := marked_estimate G h n hn p hm height f deg w meet s
  have le : highCount G (Q ∩ Z) Z ≤ (Q ∩ Z).card := card_filter_le _ _
  rw [show S.card = (Q ∩ Z).card+3-highCount G (Q ∩ Z) Z by omega] at cap
  exact ⟨le,by omega⟩

lemma pivot_floor (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X : Finset V} {x : V} (p : FirstPivot G X x) :
    Fintype.card V + 6 ≤ 3*X.card := by
  have s := first_size G h hn p
  have a := core_cap G h hn X p.1.1.2.1 (by rw [card_compl];omega)
  have b := sum_le_sum (min_core G h hn p.1).2
  rw [sum_const,smul_eq_mul] at b
  change X.card * 4 ≤ twice G X at b
  omega

lemma gap_exists (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A : Finset V} {x : V} (p : FirstPivot G X x)
    (hm : Densest G A) (ord : A.card = (Fintype.card V + 1)/2) :
    ∃ gap : ℕ, cut G X = cut G A + 2*gap ∧ A.card-X.card ≤ gap := by
  have a := pivot_height G h hn p hm (by rw [card_compl];omega)
  obtain ⟨i,hi⟩ := twice_even G X
  obtain ⟨j,hj⟩ := twice_even G A
  have e := degree_count G h X
  have f := degree_count G h A
  exact ⟨(cut G X-cut G A)/2,by omega,by omega⟩

set_option maxHeartbeats 1600000 in
theorem test_of_pivot (h : Eight G) (n : 21 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X : Finset V} {x : V} (first : FirstPivot G X x)
    {A : Finset V} (hm : Densest G A) (ord : A.card = (Fintype.card V + 1)/2)
    {gap : ℕ} (height : cut G X = cut G A + 2*gap) :
    ∃ p q j k u v, PrefixTest (Fintype.card V / 2) gap (A.card-X.card)
      (Fintype.card V / 2 + 1 - A.card) p q j k u v := by
  let b := Fintype.card V / 2
  let d := b+1-A.card
  let g := A.card-X.card
  let p := (b-2-g)/2
  let q := p+g-1
  have n' : 16 ≤ Fintype.card V := by omega
  have a := first_size G h hn first
  have e := pivot_floor G h n' hn first
  have gl : g ≤ gap := by
    have := pivot_height G h hn first hm (by rw [card_compl];omega)
    omega
  obtain ⟨U,T,W,f,l,path,du,dw,uc,wc,cu,_,eq,wu,ww,we,_⟩ := opposing_fans G h hn n' first
  have yc := card_compl U
  have tc := f.size
  have ec := card_sdiff_of_subset f.sub
  obtain ⟨P,ps,hp⟩ := peel_exists G we p (by omega)
  obtain ⟨Q,qs,hq⟩ := peel_exists G wu q (by omega)
  have cc : cut G U + 2 = cut G A + 2*gap := by omega
  have charge := dual_charge G h hn hm f path du dw hp hq gap g cc (by omega)
    (by omega) (by omega) (by omega)
  obtain ⟨mu,mw⟩ := opposing_contacts G h f l path eq du dw
  have left := one_prefix G h n' hn first hm height f du wu mu (.done U) f.sub hp
  have pu : P ∩ U = P := inter_eq_left.mpr (Subset.trans hp.sub sdiff_subset)
  rw [pu] at left
  let B := Uᶜ ∪ T
  have tb : T ⊆ B := subset_union_right
  have bt : B \ T = Uᶜ := by
    ext y
    have a : y ∈ T → y ∈ U := fun z => f.sub z
    simp [B]
    tauto
  have qb : Peel G (B \ T) Q := by rw [bt];exact hq
  have right := one_prefix G h n' hn first hm height l dw ww mw path tb qb
  have wb : W ⊆ B := (trim_cut G h path).1
  have bc := card_sdiff_of_subset tb
  rw [bt] at bc
  have bw := card_sdiff_of_subset wb
  have wbsize := card_le_card wb
  have vk : (Q \ W).card + (Q ∩ W).card = Q.card := card_sdiff_add_card_inter _ _
  have vu : (Q \ W).card ≤ (B \ W).card :=
    card_le_card (fun _ y => mem_sdiff.mpr ⟨(mem_sdiff.mp (qb.sub (mem_sdiff.mp y).1)).1,
      (mem_sdiff.mp y).2⟩)
  let j := highCount G P U
  let k := highCount G (Q ∩ W) W
  let u := (B \ W).card
  let v := (Q \ W).card
  change ∃ a₁ a₂ a₃ a₄ a₅ a₆, PrefixTest b gap g d a₁ a₂ a₃ a₄ a₅ a₆
  refine ⟨p,q,j,k,u,v,by omega,gl,rfl,by omega,by omega,by omega,by omega,vu,charge,?_,?_⟩
  · have ml := left.2
    unfold j
    rw [ps,show U.card+gap-A.card = 1+gap-g by omega,show U.card-X.card = 1 by omega] at ml
    omega
  · have mr := right.2
    unfold k
    rw [qs,show (Q ∩ W).card = q-v by omega,
      show W.card+gap-A.card = 1+gap+g+d-u by omega,
      show W.card-X.card = 1+2*g+d-u by omega] at mr
    omega

lemma size_linear (h : Eight G) (n : 21 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X : Finset V} {x : V} (first : FirstPivot G X x)
    {A : Finset V} (hm : Densest G A) (ord : A.card = (Fintype.card V + 1)/2)
    {gap : ℕ} (height : cut G X = cut G A + 2*gap) :
    A.card + 1 ≤ 77 + 7 * gap := by
  obtain ⟨_,_,_,_,_,_,test⟩ := test_of_pivot G h n hn first hm ord height
  have := (prefix_linear test).2
  omega

end
inductive Grow {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) : Finset V → Prop
  | empty : Grow G J ∅
  | step {P : Finset V} {x : V} (prev : Grow G J P) (xj : x ∈ J)
      (fresh : x ∉ P) (light : inside G J x ≤ 6)
      (ok : inside G J x ≤ 5 + inside G P x) : Grow G J (insert x P)

section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def ThinBall (J : Finset V) (b : ℕ) : Prop :=
  ∀ P, Grow G J P → P.card < b → ∀ x ∈ J \ P, 5 + inside G P x ≤ inside G J x

lemma grow_sub {J P : Finset V} (g : Grow G J P) : P ⊆ J := by
  induction g with
  | empty => exact empty_subset _
  | step _ hx _ _ _ ih => exact insert_subset hx ih

lemma grow_union {J P Q : Finset V} (g : Grow G J P) (f : Grow G J Q) :
    Grow G J (P ∪ Q) := by
  induction g with
  | empty => rw [empty_union];exact f
  | @step P x _ hx _ light ok ih =>
    rw [insert_union]
    by_cases h : x ∈ P ∪ Q
    · rw [insert_eq_of_mem h]; exact ih
    have := inside_mono G (show P ⊆ P ∪ Q from fun _ t => mem_union.mpr (.inl t)) x
    exact Grow.step ih hx h light (by omega)

section
variable [Fintype V]
lemma grow_cut (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {v : V} {gap t : ℕ}
    (p : MinPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2*gap)
    (jc : J.card = A.card+t) (je : twice G J = twice G A+10*t) (st : Strong G J)
    (small : ∀ S ⊆ J, A.card < S.card → S.card < J.card →
      twice G S + 10*A.card ≤ twice G A + 10*S.card)
    {P : Finset V} (g : Grow G J P) (size : P.card ≤ t+gap) :
    cut G (J \ P) + 2*t = cut G A + 2*P.card ∧ Strong G (J \ P) := by
  induction g with
  | empty =>
    have a := degree_count G h J
    have b := degree_count G h A
    rw [sdiff_empty,card_empty]
    exact ⟨by omega,st⟩
  | @step P x prev hx fresh _ ok ih =>
    rw [card_insert_of_notMem fresh] at size
    obtain ⟨cutP,s⟩ := ih (by omega)
    have ps := grow_sub G prev
    have u : x ∈ J \ P := mem_sdiff.mpr ⟨hx,fresh⟩
    have d := inside_split G ps x
    have eq : J \ insert x P = (J \ P).erase x := by
      ext y
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto
    rw [eq,card_insert_of_notMem fresh]
    let S := (J \ P).erase x
    obtain ⟨sc,se⟩ := delete_data G u
    change S.card + 1 = (J \ P).card at sc
    change twice G S + 2*inside G (J \ P) x = twice G (J \ P) at se
    have a := degree_count G h S
    have b := degree_count G h (J \ P)
    have up : cut G S + 2*t ≤ cut G A + 2*(P.card+1) := by omega
    have s' : Strong G S := by
      by_contra bad
      rcases pivot_transition G h n p s u bad with q|q
      · change cut G X + 2 ≤ cut G S at q
        omega
      have := p.2 _ _ q
      omega
    have sz := card_sdiff_of_subset ps
    have le := card_le_card ps
    have low : twice G S + 10*A.card ≤ twice G A + 10*S.card := by
      by_cases big : A.card < S.card
      · exact small S (Subset.trans (erase_subset _ _) sdiff_subset) big (by omega)
      have := extend_core_bound G h hn hm S s' (by omega)
      omega
    have e := degree_count G h A
    change cut G S + 2*t = cut G A + 2*(P.card+1) ∧ Strong G S
    exact ⟨by omega,s'⟩

lemma thin_ball (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {v : V} {gap t : ℕ}
    (p : MinPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2*gap)
    (jc : J.card = A.card+t) (je : twice G J = twice G A+10*t) (st : Strong G J)
    (small : ∀ S ⊆ J, A.card < S.card → S.card < J.card →
      twice G S + 10*A.card ≤ twice G A + 10*S.card) :
    ThinBall G J (t+gap) := by
  intro P g size x hx
  obtain ⟨cutP,s⟩ := grow_cut G h n hn p hm height jc je st small g size.le
  have ps := grow_sub G g
  have d := inside_split G ps x
  by_contra! bad
  let S := (J \ P).erase x
  obtain ⟨sc,se⟩ := delete_data G hx
  change S.card + 1 = (J \ P).card at sc
  change twice G S + 2*inside G (J \ P) x = twice G (J \ P) at se
  have a := degree_count G h S
  have b := degree_count G h (J \ P)
  have sz := card_sdiff_of_subset ps
  have le := card_le_card ps
  have low : twice G S + 10*A.card ≤ twice G A + 10*S.card := by
    by_cases big : A.card < S.card
    · exact small S (Subset.trans (erase_subset _ _) sdiff_subset) big (by omega)
    have s' : Strong G S := by
      by_contra ns
      rcases pivot_transition G h n p s hx ns with q|q
      · change cut G X + 2 ≤ cut G S at q
        omega
      have := p.2 _ _ q
      omega
    have := extend_core_bound G h hn hm S s' (by omega)
    omega
  have e := degree_count G h A
  omega

end
def lights (J : Finset V) := J.filter (fun x => inside G J x ≤ 6)

def shellBall (J : Finset V) : ℕ → Finset V
  | 0 => roots G J
  | i+1 => (lights G J).filter (fun x => x ∈ shellBall J i ∨ 0 < inside G (shellBall J i) x)

lemma ball_light (J : Finset V) (i : ℕ) : shellBall G J i ⊆ lights G J := by
  cases i with
  | zero =>
    intro x hx
    obtain ⟨xj,d⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xj,le_trans d.le (by decide)⟩
  | succ i => exact filter_subset _ _

lemma ball_next (J : Finset V) (i : ℕ) : shellBall G J i ⊆ shellBall G J (i+1) := by
  intro x hx
  exact mem_filter.mpr ⟨ball_light G J i hx,.inl hx⟩

lemma ball_roots (J : Finset V) (i : ℕ) : roots G J ⊆ shellBall G J i := by
  induction i with
  | zero => exact Subset.rfl
  | succ i ih => exact Subset.trans ih (ball_next G J i)

lemma ball_reach {J : Finset V} {i : ℕ} {x : V} (hx : x ∈ shellBall G J i) :
    ∃ P ⊆ shellBall G J i, Grow G J P ∧ x ∈ P ∧ P.card ≤ i+1 := by
  induction i generalizing x with
  | zero =>
    have h5 : inside G J x = 5 := (mem_filter.mp hx).2
    refine ⟨{x},singleton_subset_iff.mpr hx,?_,mem_singleton_self _,by simp⟩
    exact Grow.step Grow.empty (mem_filter.mp hx).1 (notMem_empty x) (by omega) (by omega)
  | succ i ih =>
    obtain ⟨xl,t⟩ := mem_filter.mp hx
    by_cases xi : x ∈ shellBall G J i
    · obtain ⟨P,pi,g,xp,pc⟩ := ih xi
      exact ⟨P,Subset.trans pi (ball_next G J i),g,xp,by omega⟩
    obtain ⟨y,hy,xy⟩ := (inside_pos G).mp (t.resolve_left xi)
    obtain ⟨P,pi,g,yp,pc⟩ := ih hy
    have xp : x ∉ P := fun a => xi (pi a)
    obtain ⟨xj,dx⟩ := mem_filter.mp xl
    have pos := (inside_pos G).mpr (show ∃ z ∈ P, G.Adj x z from ⟨y,yp,xy⟩)
    exact ⟨insert x P,insert_subset hx (Subset.trans pi (ball_next G J i)),
      Grow.step g xj xp dx (by omega),mem_insert_self _ _,by rw [card_insert_of_notMem xp];omega⟩

lemma ball_parent {J : Finset V} {i b : ℕ} (thin : ThinBall G J b) (large : 2*i+3 ≤ b)
    {x : V} (xl : x ∈ lights G J) (out : x ∉ shellBall G J i) :
    inside G (shellBall G J i) x ≤ 1 := by
  by_contra! bad
  obtain ⟨y,hy,z,hz,ne⟩ := two_in (show 2 ≤ (links G (shellBall G J i) x).card by
    rw [link_card];omega)
  obtain ⟨yi,xy⟩ := mem_filter.mp hy
  obtain ⟨zi,xz⟩ := mem_filter.mp hz
  obtain ⟨P,pi,p,yp,pc⟩ := ball_reach G yi
  obtain ⟨Q,qi,q,zq,qc⟩ := ball_reach G zi
  have size := card_union_le P Q
  obtain ⟨xj,dx⟩ := mem_filter.mp xl
  have sub := union_subset pi qi
  have d := thin _ (grow_union G p q) (by omega) x
    (mem_sdiff.mpr ⟨xj,fun h => out (sub h)⟩)
  exact ne (adjacent_unique G (show inside G (P ∪ Q) x ≤ 1 by omega)
    (mem_union.mpr (.inr zq)) (mem_union.mpr (.inl yp)) xz xy)

lemma ball_independent {J : Finset V} {i b : ℕ} (thin : ThinBall G J b)
    (large : 2*i+4 ≤ b)
    {x y : V} (hx : x ∈ shellBall G J (i+1) \ shellBall G J i)
    (hy : y ∈ shellBall G J (i+1) \ shellBall G J i) : ¬ G.Adj x y := by
  intro xy
  obtain ⟨xm,xo⟩ := mem_sdiff.mp hx
  obtain ⟨ym,yo⟩ := mem_sdiff.mp hy
  obtain ⟨xl,xp⟩ := mem_filter.mp xm
  obtain ⟨yl,yp⟩ := mem_filter.mp ym
  obtain ⟨xj,dx⟩ := mem_filter.mp xl
  obtain ⟨yj,dy⟩ := mem_filter.mp yl
  obtain ⟨u,ui,xu⟩ := (inside_pos G).mp (xp.resolve_left xo)
  obtain ⟨v,vi,yv⟩ := (inside_pos G).mp (yp.resolve_left yo)
  obtain ⟨P,pi,p,up,pc⟩ := ball_reach G ui
  obtain ⟨Q,qi,q,vq,qc⟩ := ball_reach G vi
  have size := card_union_le P Q
  have sub := union_subset pi qi
  have fresh : y ∉ P ∪ Q := fun a => yo (sub a)
  have pos := (inside_pos G).mpr (show ∃ z ∈ P ∪ Q, G.Adj y z from
    ⟨v,mem_union.mpr (.inr vq),yv⟩)
  have g := Grow.step (grow_union G p q) yj fresh dy (by omega)
  have d := thin _ g (by rw [card_insert_of_notMem fresh];omega) x
    (mem_sdiff.mpr ⟨xj,fun h => (mem_insert.mp h).elim xy.ne (fun t => xo (sub t))⟩)
  have eq := adjacent_unique G (show inside G (insert y (P ∪ Q)) x ≤ 1 by omega)
    (mem_insert_self _ _) (mem_insert_of_mem (mem_union.mpr (.inl up))) xy xu
  exact yo (eq.symm ▸ ui)

lemma grow_roots {J P : Finset V} (sub : P ⊆ roots G J) : Grow G J P := by
  induction P using Finset.induction_on with
  | empty => exact Grow.empty
  | @insert x P fresh ih =>
    have xp := sub (mem_insert_self _ _)
    have d : inside G J x = 5 := (mem_filter.mp xp).2
    exact Grow.step (ih (fun _ h => sub (mem_insert_of_mem h))) (mem_filter.mp xp).1
      fresh (by omega) (by omega)

lemma ball_star {J : Finset V} {b : ℕ} (thin : ThinBall G J b)
    {x : V} (hx : x ∈ J \ roots G J) (large : inside G J x - 4 < b) :
    inside G (roots G J) x + 5 ≤ inside G J x := by
  obtain ⟨xj,xr⟩ := mem_sdiff.mp hx
  by_contra! bad
  have q : inside G J x - 4 ≤ (links G (roots G J) x).card := by rw [link_card];omega
  obtain ⟨P,sub,c⟩ := exists_subset_card_eq q
  have pr : P ⊆ roots G J := Subset.trans sub (filter_subset _ _)
  have d := thin P (grow_roots G pr) (by omega) x (mem_sdiff.mpr ⟨xj,fun h => xr (pr h)⟩)
  have e := inside_universal G (S := P) (x := x) (fun _ hy => (mem_filter.mp (sub hy)).2.symm)
  omega

lemma ball_tree {J : Finset V} {b i : ℕ} (thin : ThinBall G J b)
    (large : 2*i+2 ≤ b) :
    twice G (shellBall G J i) + 2*(roots G J).card = 2*(shellBall G J i).card := by
  induction i with
  | zero =>
    have z : ∀ x ∈ roots G J, inside G (roots G J) x = 0 := by
      intro x hx
      by_contra bad
      obtain ⟨y,hy,xy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
      obtain ⟨xj,dx⟩ := mem_filter.mp hx
      have sub : ({y} : Finset V) ⊆ roots G J := singleton_subset_iff.mpr hy
      have t := thin _ (grow_roots G sub) (by rw [card_singleton];omega) x
        (mem_sdiff.mpr ⟨xj,fun a => xy.ne (mem_singleton.mp a)⟩)
      have := (inside_pos G).mpr (show ∃ w ∈ ({y} : Finset V), G.Adj x w from
        ⟨y,mem_singleton_self _,xy⟩)
      omega
    rw [shellBall,twice,sum_congr rfl z,sum_const_zero,zero_add]
  | succ i ih =>
    let P := shellBall G J i
    let Q := shellBall G J (i+1)
    have sub : P ⊆ Q := ball_next G J i
    have z : ∀ x ∈ Q \ P, inside G (Q \ P) x = 0 := by
      intro x hx
      by_contra bad
      obtain ⟨y,hy,xy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
      exact ball_independent G thin (i := i) (by omega) hx hy xy
    have d : ∀ x ∈ Q \ P, inside G P x = 1 := by
      intro x hx
      obtain ⟨xq,xp⟩ := mem_sdiff.mp hx
      obtain ⟨xl,or⟩ := mem_filter.mp xq
      have lo : 0 < inside G P x := or.resolve_left xp
      have up : inside G P x ≤ 1 := ball_parent G thin (i := i) (by omega) xl xp
      omega
    have a := twice_diff G sub
    rw [across_diff G sub,across_sym G P (Q \ P)] at a
    change twice G (Q \ P) + 2 * (twice G P + across G (Q \ P) P) = twice G Q + twice G P at a
    have t : twice G (Q \ P) = 0 := by rw [twice,sum_congr rfl z,sum_const_zero]
    have f : across G (Q \ P) P = Q.card - P.card := by
      rw [across,sum_congr rfl d,sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset sub]
    have e : twice G P + 2*(roots G J).card = 2*P.card := ih (by omega)
    have le := card_le_card sub
    change twice G Q + 2*(roots G J).card = 2*Q.card
    omega

lemma light_sum {J P : Finset V} (deg : ∀ x ∈ J, 5 ≤ inside G J x)
    (rp : roots G J ⊆ P) (pl : P ⊆ lights G J) :
    across G P J + (roots G J).card = 6*P.card := by
  have lo : ∀ x ∈ roots G J, inside G J x = 5 := fun _ hx => (mem_filter.mp hx).2
  have hi : ∀ x ∈ P \ roots G J, inside G J x = 6 := by
    intro x hx
    obtain ⟨xp,xr⟩ := mem_sdiff.mp hx
    obtain ⟨xj,up⟩ := mem_filter.mp (pl xp)
    have ne : inside G J x ≠ 5 := fun h => xr (mem_filter.mpr ⟨xj,h⟩)
    have := deg x xj
    omega
  have t := sum_sdiff (f := inside G J) rp
  rw [sum_congr rfl hi,sum_congr rfl lo,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    card_sdiff_of_subset rp] at t
  have := card_le_card rp
  unfold across
  omega

lemma ball_across {J : Finset V} {b i : ℕ} (thin : ThinBall G J b)
    (large : 2*i+2 ≤ b) (deg : ∀ x ∈ J, 5 ≤ inside G J x) :
    across G (shellBall G J (i+1) \ shellBall G J i) (shellBall G J i) +
      across G (shellBall G J i) (J \ lights G J) =
      4*(shellBall G J i).card + (roots G J).card := by
  let P := shellBall G J i
  let Q := shellBall G J (i+1)
  have sub : P ⊆ Q := ball_next G J i
  have ql : Q ⊆ lights G J := ball_light G J (i+1)
  have lj : lights G J ⊆ J := filter_subset _ _
  have z : ∀ x ∈ lights G J \ Q, inside G P x = 0 := by
    intro x hx
    by_contra bad
    obtain ⟨xl,xq⟩ := mem_sdiff.mp hx
    exact xq (mem_filter.mpr ⟨xl,.inr (Nat.pos_of_ne_zero bad)⟩)
  have e : across G P (lights G J \ Q) = 0 := by
    rw [across_sym,across,sum_congr rfl z,sum_const_zero]
  have t : twice G P + 2*(roots G J).card = 2*P.card := ball_tree G thin large
  have d := light_sum G deg (ball_roots G J i) (ball_light G J i)
  change across G P J + (roots G J).card = 6*P.card at d
  rw [across_diff G lj,across_diff G ql,across_diff G sub,e,across_sym G P (Q \ P)] at d
  change across G (Q \ P) P + across G P (J \ lights G J) = 4*P.card + (roots G J).card
  change across G P P + 2*(roots G J).card = 2*P.card at t
  omega

lemma ball_expansion {J : Finset V} {b i : ℕ} (thin : ThinBall G J b)
    (large : 2*i+3 ≤ b) (deg : ∀ x ∈ J, 5 ≤ inside G J x) :
    (shellBall G J (i+1)).card + across G (shellBall G J i) (J \ lights G J) =
      5*(shellBall G J i).card + (roots G J).card := by
  have d : ∀ x ∈ shellBall G J (i+1) \ shellBall G J i,
      inside G (shellBall G J i) x = 1 := by
    intro x hx
    obtain ⟨xq,xp⟩ := mem_sdiff.mp hx
    obtain ⟨xl,or⟩ := mem_filter.mp xq
    have lo : 0 < inside G (shellBall G J i) x := or.resolve_left xp
    have up := ball_parent G thin large xl xp
    omega
  have a := ball_across G thin (i := i) (by omega) deg
  have s := ball_next G J i
  have le := card_le_card s
  rw [across,sum_congr rfl d,sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset s] at a
  omega

def heavyCost (J : Finset V) : ℕ :=
  ∑ x ∈ J \ lights G J, (inside G J x - 6)

lemma heavy_budget {J : Finset V} (deg : ∀ x ∈ J, 5 ≤ inside G J x) :
    heavyCost G J + 6*J.card = twice G J + (roots G J).card := by
  have lj : lights G J ⊆ J := filter_subset _ _
  have rl : roots G J ⊆ lights G J := ball_light G J 0
  have a := light_sum G deg rl Subset.rfl
  have d : ∀ x ∈ J \ lights G J, (inside G J x - 6) + 6 = inside G J x := by
    intro x hx
    obtain ⟨xj,xl⟩ := mem_sdiff.mp hx
    have t : ¬ inside G J x ≤ 6 := fun le => xl (mem_filter.mpr ⟨xj,le⟩)
    omega
  have e := sum_congr (s₁ := J \ lights G J) rfl d
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_sdiff_of_subset lj] at e
  have s := sum_sdiff (f := inside G J) lj
  rw [← e] at s
  have := card_le_card lj
  unfold across at a
  unfold heavyCost twice
  omega

lemma heavy_incidence {J P : Finset V} (pj : P ⊆ J) :
    across G P (J \ lights G J) ≤ 7*heavyCost G J := by
  have f : ∀ x ∈ J \ lights G J, inside G P x ≤ 7*(inside G J x-6) := by
    intro x hx
    obtain ⟨xj,xl⟩ := mem_sdiff.mp hx
    have t : ¬ inside G J x ≤ 6 := fun le => xl (mem_filter.mpr ⟨xj,le⟩)
    have := inside_mono G pj x
    omega
  rw [across_sym,across,heavyCost,mul_sum]
  exact sum_le_sum f

section
variable [Fintype V]
lemma heavy_first (h : Eight G) {J : Finset V} {b : ℕ} (thin : ThinBall G J b)
    (large : 5 ≤ b) :
    across G (roots G J) (J \ lights G J) ≤ 2*heavyCost G J := by
  have f : ∀ x ∈ J \ lights G J, inside G (roots G J) x ≤ 2*(inside G J x-6) := by
    intro x hx
    obtain ⟨xj,xl⟩ := mem_sdiff.mp hx
    have t : ¬ inside G J x ≤ 6 := fun le => xl (mem_filter.mpr ⟨xj,le⟩)
    have xr : x ∉ roots G J := fun h' => xl (ball_light G J 0 h')
    have up := inside_add G h x J
    have := ball_star G thin (mem_sdiff.mpr ⟨xj,xr⟩) (by omega)
    omega
  rw [across_sym,across,heavyCost,mul_sum]
  exact sum_le_sum f

lemma ball_growth (h : Eight G) {J : Finset V} {b : ℕ} (thin : ThinBall G J b)
    (deg : ∀ x ∈ J, 5 ≤ inside G J x) (cost : heavyCost G J + 6 ≤ (roots G J).card)
    {i : ℕ} (lo : 2 ≤ i) (hi : 2*i+1 ≤ b) :
    14*(roots G J).card + 74 + 14*i ≤ (shellBall G J i).card := by
  have step : ∀ j, 2*j+3 ≤ b →
      5*(shellBall G J j).card + 42 ≤ (shellBall G J (j+1)).card + 6*(roots G J).card := by
    intro j hj
    have p := ball_expansion G thin hj deg
    have sub : shellBall G J j ⊆ J := Subset.trans (ball_light G J j) (filter_subset _ _)
    have t := heavy_incidence G sub
    omega
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases start : i = 1
    · subst i
      have a := ball_expansion G thin (i := 0) (by omega) deg
      change (shellBall G J 1).card + across G (roots G J) (J \ lights G J) =
        5*(roots G J).card + (roots G J).card at a
      have d := heavy_first G h thin (by omega)
      have e := step 1 (by omega)
      omega
    have prev := ih (by omega) (by omega)
    have t := step i (by omega)
    omega

lemma gap_growth (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U J : Finset V} {v : V} {gap : ℕ}
    (p : FirstPivot G X v) (height : cut G X = cut G A + 2*gap)
    (l : Layers G A U J) (large : 4 ≤ gap) : 77+7*gap < A.card+1 := by
  have ac := l.order
  have uc := l.first
  have ue := l.edges₁
  have pos : U.Nonempty := card_pos.mp (by omega)
  have st : Strong G U := ⟨U,Subset.rfl,pos,fun z hz => le_trans (by decide) (l.deg₁ z hz)⟩
  have thin := thin_ball G h n hn p.1 l.max₀ height uc ue st
    (fun S _ a b => by omega)
  have cap := core_cap G h hn A ⟨A,Subset.rfl,l.core⟩ (by rw [card_compl];omega)
  have bud := heavy_budget G l.deg₁
  have cost : heavyCost G U + 6 ≤ (roots G U).card := by omega
  have lower := ball_growth G h thin l.deg₁ cost (i := gap/2) (by omega) (by omega)
  have sub : shellBall G U (gap/2) ⊆ U :=
    Subset.trans (ball_light G U _) (filter_subset _ _)
  have := card_le_card sub
  omega

end
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
structure FourLimit (J X A : Finset V) (gap : ℕ) : Prop where
  size : J.card+gap=A.card+4
  height : cut G X = cut G A + 2*gap
  max : Densest G A
  thin : ThinBall G J 4
  level : ∀ P, Grow G J P → P.card = 4 →
    cut G (J \ P) = cut G X ∧ Strong G (J \ P)

lemma collision_low (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {gap : ℕ} (d : FourLimit G J X A gap)
    {S : Finset V} (size : S.card = 5) (sub : S ⊆ J)
    (grow : ∀ x ∈ S, Grow G J (S.erase x))
    {x : V} (xs : x ∈ S) (xl : inside G J x ≤ 6)
    (two : 2 ≤ inside G (S.erase x) x) : Weak G (J \ S) ∧ cut G (J \ S) ≤ cut G X := by
  have e := d.level _ (grow _ xs) (by rw [card_erase_of_mem xs,size])
  have a := inside_split G (Subset.trans (erase_subset x S) sub) x
  have hx : x ∈ J \ (S.erase x) := mem_sdiff.mpr ⟨sub xs,notMem_erase _ _⟩
  have b := erase_degree G h hx
  have eq : (J \ S.erase x).erase x = J \ S := by
    ext z; simp;grind
  rw [eq] at b
  have c : cut G (J \ S) ≤ cut G X := by omega
  have sz := card_sdiff_of_subset sub
  have jc := d.size
  have dc := d.height
  have ca := degree_count G h A
  have cb := degree_count G h (J \ S)
  have := card_le_card sub
  exact ⟨bad_weak G h hn d.max (by omega) (by omega),c⟩

lemma collision_full (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {gap : ℕ} {v : V} (p : MinPivot G X v)
    (d : FourLimit G J X A gap) (jc : 6 ≤ J.card)
    {S : Finset V} (size : S.card = 5) (sub : S ⊆ J)
    (grow : ∀ x ∈ S, Grow G J (S.erase x))
    {x : V} (xs : x ∈ S) (xl : inside G J x ≤ 6)
    (two : 2 ≤ inside G (S.erase x) x) :
    ∃ w ∈ J, inside G J w = 8 ∧ ∀ z ∈ S, G.Adj w z := by
  obtain ⟨weak,low⟩ := collision_low G h hn d size sub grow xs xl two
  obtain ⟨w,hw,dw⟩ := weak_point G weak (card_pos.mp (by rw [card_sdiff_of_subset sub];omega))
  have seeing : ∀ z ∈ S, G.Adj w z ∧ inside G (J \ S) w = 3 := by
    intro z hz
    obtain ⟨c,s⟩ := d.level _ (grow _ hz) (by rw [card_erase_of_mem hz,size])
    have a : z ∈ J \ (S.erase z) := mem_sdiff.mpr ⟨sub hz,notMem_erase _ _⟩
    have eq : (J \ S.erase z).erase z = J \ S := by ext t;simp;grind
    have b : Weak G ((J \ S.erase z).erase z) := eq.symm ▸ weak
    rcases pivot_transition G h n p s a b with bad|q
    · rw [eq] at bad;omega
    have m : MinPivot G (J \ S.erase z) z := ⟨q,fun _ _ u => c.le.trans (p.2 _ _ u)⟩
    have hi := (min_core G h hn m).2 w ((mem_erase.mp (eq.symm ▸ hw)).2)
    have r := inside_erase G a w
    rw [eq] at r
    split at r
    · rename_i zw; exact ⟨zw.symm,by omega⟩
    · omega
  have all : ∀ z ∈ S, G.Adj w z := fun _ hz => (seeing _ hz).1
  refine ⟨w,(mem_sdiff.mp hw).1,?_,all⟩
  rw [inside_split G sub,(seeing _ xs).2,inside_universal G (fun _ a => (all _ a).symm),size]

lemma grow_add {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {J P : Finset V} {x y : V} (xl : x ∈ lights G J) (xy : G.Adj x y)
    (yp : y ∈ P) (pr : Grow G J P) : Grow G J (insert x P) := by
  by_cases xp : x ∈ P
  · rw [insert_eq_of_mem xp];exact pr
  obtain ⟨xj,dx⟩ := mem_filter.mp xl
  have b := (inside_pos G).mpr (show ∃ z ∈ P, G.Adj x z from ⟨_,yp,xy⟩)
  exact .step pr xj xp dx (by omega)

lemma grow_seed {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {J P : Finset V} {x : V} (xr : x ∈ roots G J) (pr : Grow G J P) :
    Grow G J (insert x P) := by
  by_cases xp : x ∈ P
  · rw [insert_eq_of_mem xp];exact pr
  obtain ⟨xj,dx⟩ := mem_filter.mp xr
  exact .step pr xj xp (by omega) (by omega)

lemma second_contact {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {J : Finset V} {x y : V} (hx : x ∈ shellBall G J 2 \ shellBall G J 1)
    (hy : y ∈ shellBall G J 1) (xy : G.Adj x y) :
    y ∈ lights G J ∧ y ∉ roots G J ∧ ∃ r ∈ roots G J, G.Adj y r := by
  have a := ball_light G J 2 (mem_sdiff.mp hx).1
  have b : y ∉ roots G J := fun yr => (mem_sdiff.mp hx).2
    (mem_filter.mpr ⟨a,.inr ((inside_pos G).mpr ⟨y,yr,xy⟩)⟩)
  have c : y ∈ lights G J ∧ (y ∈ roots G J ∨ 0 < inside G (roots G J) y) := mem_filter.mp hy
  exact ⟨c.1,b,(inside_pos G).mp (c.2.resolve_left b)⟩

set_option maxHeartbeats 1500000 in
lemma five_path {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {J : Finset V} (thin : ThinBall G J 4)
    {r s x y z : V} (rr : r ∈ roots G J) (sr : s ∈ roots G J)
    (xl : x ∈ lights G J) (yl : y ∈ lights G J) (zl : z ∈ lights G J)
    (nx : x ∉ roots G J) (ny : y ∉ roots G J) (nz : z ∉ roots G J)
    (yr : G.Adj y r) (zs : G.Adj z s) (xy : G.Adj x y) (xz : G.Adj x z) (zy : z ≠ y) :
    let S : Finset V := {r,y,x,z,s}
    r ≠ s ∧ S.card = 5 ∧ (∀ a ∈ S, Grow G J (S.erase a)) := by
  have xy' := xy.ne
  have xz' := xz.ne
  have yr' := yr.ne
  have zs' := zs.ne
  have rx : r ≠ x := by grind
  have rz : r ≠ z := by grind
  have ys : y ≠ s := by grind
  have xs : x ≠ s := by grind
  have rs : r ≠ s := by
    intro eq
    subst s
    have g : Grow G J {z,y,r} := grow_add G zl zs (by simp)
      (grow_add G yl yr (by simp) (grow_seed G rr .empty))
    have xj := (mem_filter.mp xl).1
    have d := thin _ g (by simp [zy,zs',yr']) x (mem_sdiff.mpr ⟨xj,by simp [xy',xz',rx.symm]⟩)
    have lo : 2 ≤ inside G {z,y,r} x := by
      simp [-sum_boole,inside,zy,zs',yr',xy,xz];omega
    have := (mem_filter.mp xl).2
    omega
  dsimp only
  refine ⟨rs,by simp [yr'.symm,rx,rz,rs,xy'.symm,zy.symm,ys,xz',xs,zs'],?_⟩
  intro a ha
  simp at ha
  rcases ha with e|e|e|e|e <;> subst a
  · rw [show ({r,y,x,z,s} : Finset V).erase r = {y,x,z,s} by ext; simp;grind]
    exact (grow_add G yl xy.symm (by simp) (grow_add G xl xz (by simp) (grow_add G zl zs (by simp) (grow_seed G sr .empty))))
  · rw [show ({r,y,x,z,s} : Finset V).erase y = {r,x,z,s} by ext; simp;grind]
    exact (grow_seed G rr (grow_add G xl xz (by simp) (grow_add G zl zs (by simp) (grow_seed G sr .empty))))
  · rw [show ({r,y,x,z,s} : Finset V).erase x = {y,r,z,s} by ext; simp;grind]
    exact (grow_add G yl yr (by simp) (grow_seed G rr (grow_add G zl zs (by simp) (grow_seed G sr .empty))))
  · rw [show ({r,y,x,z,s} : Finset V).erase z = {s,x,y,r} by ext; simp;grind]
    exact (grow_seed G sr (grow_add G xl xy (by simp) (grow_add G yl yr (by simp) (grow_seed G rr .empty))))
  · rw [show ({r,y,x,z,s} : Finset V).erase s = {z,x,y,r} by ext; simp;grind]
    exact (grow_add G zl xz.symm (by simp) (grow_add G xl xy (by simp) (grow_add G yl yr (by simp) (grow_seed G rr .empty))))

lemma witness_collision (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {gap : ℕ} {v : V} (p : MinPivot G X v)
    (d : FourLimit G J X A gap) (jc : 6 ≤ J.card) :
    ∀ x ∈ shellBall G J 2 \ shellBall G J 1, 2 ≤ inside G (shellBall G J 1) x →
      ∀ y ∈ shellBall G J 1, G.Adj x y → ∃ w ∈ J, inside G J w = 8 ∧
        2 ≤ inside G (roots G J) w ∧ G.Adj w x ∧ G.Adj w y := by
  intro x hx two y hy xy
  have a := (mem_sdiff.mp hx).1
  have xl := ball_light G J 2 a
  have nx : x ∉ roots G J := fun h => (mem_sdiff.mp hx).2 (ball_roots G J 1 h)
  have c := inside_erase G hy x
  obtain ⟨z,hz,xz⟩ := (inside_pos G).mp
    (show 0 < inside G ((shellBall G J 1).erase y) x by split at c <;> omega)
  obtain ⟨zy,zi⟩ := mem_erase.mp hz
  obtain ⟨yl,ny,r,rr,yr⟩ := second_contact G hx hy xy
  obtain ⟨zl,nz,s,sr,zs⟩ := second_contact G hx zi xz
  obtain ⟨rs,sc,g⟩ := five_path G d.thin rr sr xl yl zl nx ny nz yr zs xy xz zy
  let S : Finset V := {r,y,x,z,s}
  have xs : x ∈ S := by simp [S]
  have ys : y ∈ S := by simp [S]
  have zt : z ∈ S := by simp [S]
  have sub : S ⊆ J := by
    have a := grow_sub G (g x xs)
    have b := (mem_filter.mp xl).1
    intro w hw
    by_cases e : w = x
    · exact e.symm ▸ b
    · exact a (mem_erase.mpr ⟨e,hw⟩)
  have lo : 2 ≤ inside G (S.erase x) x := by
    by_contra! bad
    exact zy (adjacent_unique G (by omega)
      (mem_erase.mpr ⟨xz.ne.symm,zt⟩) (mem_erase.mpr ⟨xy.ne.symm,ys⟩) xz xy)
  obtain ⟨w,wj,dw,all⟩ := collision_full G h n hn p d jc sc sub g xs (mem_filter.mp xl).2 lo
  refine ⟨w,wj,dw,?_,all _ xs,all _ ys⟩
  by_contra! bad
  exact rs (adjacent_unique G (by omega) rr sr (all _ (by simp)) (all _ (by simp)))

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def weightThree (J : Finset V) : Finset V :=
  (J \ lights G J).filter (fun w => inside G J w = 8)

def CollisionWitness (J : Finset V) : Prop :=
  ∀ x ∈ shellBall G J 2 \ shellBall G J 1, 2 ≤ inside G (shellBall G J 1) x →
    ∀ y ∈ shellBall G J 1, G.Adj x y →
      ∃ w ∈ J, inside G J w = 8 ∧ 2 ≤ inside G (roots G J) w ∧ G.Adj w x ∧ G.Adj w y

lemma nine_contacts {u v : ℕ} (h : u + v ≤ 6) : u*v ≤ 9 := by
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 by omega)
    with e|e|e|e|e|e|e <;> rw [e] <;> omega

lemma collision_count {J : Finset V} (wit : CollisionWitness G J) :
    across G (shellBall G J 2 \ shellBall G J 1) (shellBall G J 1) ≤
      (shellBall G J 2 \ shellBall G J 1).card + 9*(weightThree G J).card := by
  let B := shellBall G J 1
  let C := B \ roots G J
  let D := shellBall G J 2 \ B
  let W := (weightThree G J).filter (fun w => 2 ≤ inside G (roots G J) w)
  have wsub : W ⊆ weightThree G J := filter_subset _ _
  have point : ∀ x ∈ D, inside G B x ≤ 1 +
      ∑ w ∈ W, (if G.Adj w x then 1 else 0) * inside G C w := by
    intro x hx
    by_cases small : inside G B x ≤ 1
    · omega
    have sub : links G B x ⊆ (W.filter (fun w => G.Adj w x)).biUnion (links G C) := by
      intro y hy
      obtain ⟨yb,xy⟩ := mem_filter.mp hy
      have yr : y ∉ roots G J := by
        intro t
        obtain ⟨x2,xb⟩ := mem_sdiff.mp hx
        have p := (inside_pos G).mpr (show ∃ z ∈ roots G J, G.Adj x z from ⟨y,t,xy⟩)
        exact xb (mem_filter.mpr ⟨ball_light G J 2 x2,.inr p⟩)
      obtain ⟨w,wj,dw,rw,wx,wy⟩ := wit x hx (Nat.lt_of_not_ge small) y yb xy
      have nw : w ∉ lights G J := by
        intro t
        have d : inside G J w ≤ 6 := (mem_filter.mp t).2
        omega
      have ww : w ∈ W := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨wj,nw⟩,dw⟩,rw⟩
      exact mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨ww,wx⟩,mem_filter.mpr ⟨mem_sdiff.mpr ⟨yb,yr⟩,wy⟩⟩
    have d := (card_le_card sub).trans card_biUnion_le
    simp only [link_card,sum_filter] at d
    simp only [ite_mul,one_mul,zero_mul]
    exact d.trans (Nat.le_add_left _ _)
  have capacity : ∀ w ∈ W, inside G D w * inside G C w ≤ 9 := by
    intro w hw
    obtain ⟨wt,rw⟩ := mem_filter.mp hw
    have d : inside G J w = 8 := (mem_filter.mp wt).2
    have sb : B ⊆ shellBall G J 2 := ball_next G J 1
    have rs : roots G J ⊆ B := ball_roots G J 1
    have t : inside G (shellBall G J 2) w = inside G D w + inside G B w := inside_split G sb w
    have f : inside G B w = inside G C w + inside G (roots G J) w := inside_split G rs w
    have sub : shellBall G J 2 ⊆ J := Subset.trans (ball_light G J 2) (filter_subset _ _)
    have l := inside_mono G sub w
    exact nine_contacts (by omega)
  have cost := sum_le_sum point
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_comm (s := D) (t := W)] at cost
  have total := sum_le_sum capacity
  rw [sum_const,smul_eq_mul] at total
  simp only [← sum_mul] at cost
  unfold inside at total
  have := card_le_card wsub
  change (∑ x ∈ D, inside G B x) ≤ D.card + 9*(weightThree G J).card
  unfold inside at cost ⊢
  omega

section
variable [Fintype V]
lemma weight_sum (h : Eight G) (J : Finset V) :
    heavyCost G J = (J \ lights G J).card + (weightThree G J).card ∧
    across G (J \ lights G J) J = 7*(J \ lights G J).card + (weightThree G J).card := by
  have deg : ∀ x ∈ J \ lights G J, inside G J x = 7 ∨ inside G J x = 8 := by
    intro x hx
    obtain ⟨xj,xl⟩ := mem_sdiff.mp hx
    have ne : ¬ inside G J x ≤ 6 := fun t => xl (mem_filter.mpr ⟨xj,t⟩)
    have := inside_add G h x J
    omega
  have a : ∀ x ∈ J \ lights G J, inside G J x - 6 = 1 + (if inside G J x = 8 then 1 else 0) := by
    intro x hx
    have := deg x hx
    split <;> omega
  have b : ∀ x ∈ J \ lights G J, inside G J x = 7 + (if inside G J x = 8 then 1 else 0) := by
    intro x hx
    have := deg x hx
    split <;> omega
  constructor
  · rw [heavyCost,sum_congr rfl a,sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_boole,Nat.cast_id]
    rfl
  · rw [across,sum_congr rfl b,sum_add_distrib,sum_const,smul_eq_mul,mul_comm,sum_boole,Nat.cast_id]
    rfl

lemma collision_first (h : Eight G) {J : Finset V} (thin : ThinBall G J 4)
    {k : ℕ} (limit : (roots G J).card ≤ 2+k ∨ 8 ≤ 2+k) :
    across G (roots G J) (J \ lights G J) ≤ 2*(J \ lights G J).card + k*(weightThree G J).card := by
  have d : ∀ x ∈ J \ lights G J, inside G (roots G J) x ≤
      2 + k * (if inside G J x = 8 then 1 else 0) := by
    intro x hx
    obtain ⟨xj,xl⟩ := mem_sdiff.mp hx
    have xr : x ∉ roots G J := fun a => xl (ball_light G J 0 a)
    have up := inside_add G h x J
    split
    · rw [mul_one]
      have a := inside_card G (roots G J) x
      have b := inside_mono G (show roots G J ⊆ J from filter_subset _ _) x
      omega
    · rw [mul_zero]
      have := ball_star G thin (mem_sdiff.mpr ⟨xj,xr⟩) (by omega)
      omega
  have s := sum_le_sum d
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm,← mul_sum,sum_boole,Nat.cast_id] at s
  rw [across_sym]
  exact s

lemma collision_bound (h : Eight G) {J : Finset V} (thin : ThinBall G J 4)
    (deg : ∀ x ∈ J, 5 ≤ inside G J x) (wit : CollisionWitness G J)
    {k : ℕ} (limit : (roots G J).card ≤ 2+k ∨ 8 ≤ 2+k) :
    31*(roots G J).card ≤ J.card + 16*(J \ lights G J).card +
      10*(weightThree G J).card + 5*(k*(weightThree G J).card) := by
  have first := ball_expansion G thin (i := 0) (by decide) deg
  change (shellBall G J 1).card + across G (roots G J) (J \ lights G J) =
    5*(roots G J).card + (roots G J).card at first
  have firstUp := collision_first G h thin limit
  have a := ball_across G thin (i := 1) (by decide) deg
  change across G (shellBall G J 2 \ shellBall G J 1) (shellBall G J 1) +
    across G (shellBall G J 1) (J \ lights G J) =
    4*(shellBall G J 1).card + (roots G J).card at a
  have c := collision_count G wit
  have sb : shellBall G J 1 ⊆ shellBall G J 2 := ball_next G J 1
  rw [card_sdiff_of_subset sb] at c
  have q := card_le_card sb
  have lj : lights G J ⊆ J := filter_subset _ _
  have bj : shellBall G J 1 ⊆ J := Subset.trans (ball_light G J 1) lj
  have m := across_diff G bj (J \ lights G J)
  rw [across_sym G (J \ lights G J) (shellBall G J 1),(weight_sum G h J).2] at m
  have size := card_sdiff_of_subset lj
  have le := card_le_card (ball_light G J 2)
  have le' := card_le_card lj
  omega

lemma gap_three_count (h : Eight G) {J : Finset V} (thin : ThinBall G J 4)
    (deg : ∀ x ∈ J, 5 ≤ inside G J x) (wit : CollisionWitness G J)
    (budget : heavyCost G J + 6 ≤ (roots G J).card) (size : J.card ≤ 98) : False := by
  have z := card_le_card (show weightThree G J ⊆ J \ lights G J from filter_subset _ _)
  have c := (weight_sum G h J).1
  have b := collision_bound G h thin deg wit (k := 6) (.inr (by decide))
  omega

lemma gap_two_count (h : Eight G) {J : Finset V} (thin : ThinBall G J 4)
    (deg : ∀ x ∈ J, 5 ≤ inside G J x) (wit : CollisionWitness G J)
    (budget : heavyCost G J + 2 ≤ (roots G J).card) (size : J.card ≤ 72) :
    (roots G J).card = 2 ∧ ∀ x ∈ J \ roots G J, inside G J x = 6 := by
  have z := card_le_card (show weightThree G J ⊆ J \ lights G J from filter_subset _ _)
  have c := (weight_sum G h J).1
  have b := collision_bound G h thin deg wit (k := 6) (.inr (by decide))
  have e := collision_bound G h thin deg wit (k := 3) (.inl (by omega))
  have rc : (roots G J).card = 2 := by omega
  have l := card_eq_zero.mp (show (J \ lights G J).card = 0 by omega)
  refine ⟨rc,?_⟩
  intro x hx
  obtain ⟨xj,xr⟩ := mem_sdiff.mp hx
  have xl : x ∈ lights G J := by
    by_contra bad
    have a : x ∈ J \ lights G J := mem_sdiff.mpr ⟨xj,bad⟩
    rw [l] at a
    exact notMem_empty _ a
  have lo := deg x xj
  have hi : inside G J x ≤ 6 := (mem_filter.mp xl).2
  have ne : inside G J x ≠ 5 := fun t => xr (mem_filter.mpr ⟨xj,t⟩)
  omega

end
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma four_limit (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {v : V} {gap t : ℕ}
    (p : MinPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2*gap)
    (jc : J.card = A.card+t) (je : twice G J = twice G A+10*t) (st : Strong G J)
    (small : ∀ S ⊆ J, A.card < S.card → S.card < J.card →
      twice G S + 10*A.card ≤ twice G A + 10*S.card)
    (lim : t+gap = 4) : FourLimit G J X A gap := by
  have thin := thin_ball G h n hn p hm height jc je st small
  rw [lim] at thin
  refine ⟨by omega,height,hm,thin,?_⟩
  intro P g pc
  obtain ⟨a,b⟩ := grow_cut G h n hn p hm height jc je st small g (by omega)
  exact ⟨by omega,b⟩

theorem gap_at_most_two (h : Eight G) (n : 21 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U J : Finset V} {v : V} {gap : ℕ}
    (p : FirstPivot G X v) (height : cut G X = cut G A + 2*gap)
    (l : Layers G A U J) : gap ≤ 2 := by
  have n' : 16 ≤ Fintype.card V := by omega
  have size := size_linear G h n hn p l.max₀ l.order height
  by_contra! bad
  by_cases large : 4 ≤ gap
  · exact size.not_gt (gap_growth G h n' hn p height l large)
  have ac := l.order
  have uc := l.first
  have ue := l.edges₁
  have st : Strong G U := strong_mono G ⟨A,Subset.rfl,l.core⟩ l.step₁
  have d := four_limit G h n' hn p.1 l.max₀ height uc ue st
    (fun _ _ _ _ => by omega) (by omega)
  have cap := core_cap G h hn A ⟨A,Subset.rfl,l.core⟩ (by rw [card_compl];omega)
  have bud := heavy_budget G l.deg₁
  exact gap_three_count G h d.thin l.deg₁
    (witness_collision G h n' hn p.1 d (by omega)) (by omega) (by omega)

lemma marked_four (m r f : ℕ) (lo : 1 ≤ r) (hi : r ≤ 4) (size : 5 ≤ m) :
    4*markedCap m r f ≤ 3*m+84 := by
  unfold markedCap componentCap
  dsimp only
  split_ifs <;> omega

lemma gap_two_size {b g d p q j k u v : ℕ}
    (z : PrefixTest b 2 g d p q j k u v) : b + 1 - d + 2 ≤ 72 := by
  obtain ⟨a,c,e,f,i,l,s,m,w,x,y⟩ := z
  by_contra! bad
  have pm : 5 ≤ p+3-j := by omega
  have qm : 5 ≤ q-v+3-k := by omega
  have t := marked_linear (q-v+3-k) (1+2+g+d-u) (1+2*g+d-u)
  have qbound : 2*q ≤ 8*k+38+3*(2+g+d) := by omega
  have cases : g = 0 ∨ g = 1 ∨ g = 2 := by omega
  rcases cases with eq|eq|eq
  · have r := marked_four (p+3-j) (1+2-g) 1 (by omega) (by omega) pm
    have r' := marked_four (q-v+3-k) (1+2+g+d-u) (1+2*g+d-u) (by omega) (by omega) qm
    omega
  · rw [eq] at x
    unfold markedCap at x
    dsimp only at x
    split_ifs at x <;> omega
  · rw [eq] at x
    unfold markedCap at x
    dsimp only at x
    split_ifs at x <;> omega

lemma gap_two_data (h : Eight G) (n : 21 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U J : Finset V} {v : V}
    (p : FirstPivot G X v) (height : cut G X = cut G A + 2*2)
    (l : Layers G A U J) :
    J.card ≤ 72 ∧ (roots G J).card = 2 ∧ ∀ x ∈ J \ roots G J, inside G J x = 6 := by
  obtain ⟨_,_,_,_,_,_,test⟩ := test_of_pivot G h n hn p l.max₀ l.order height
  have b := gap_two_size test
  have n' : 16 ≤ Fintype.card V := by omega
  have ac := l.order
  have uc := l.first
  have jc := l.second
  have je := l.edges₂
  have jsize : J.card ≤ 72 := by omega
  have st : Strong G J := strong_mono G ⟨A,Subset.rfl,l.core⟩ (Subset.trans l.step₁ l.step₂)
  have d := four_limit G h n' hn p.1 l.max₀ height jc je st (by
    intro S _ lo hi
    have := l.max₁ S (by omega)
    have := l.edges₁
    omega) (by decide)
  have cap := core_cap G h hn A ⟨A,Subset.rfl,l.core⟩ (by rw [card_compl];omega)
  have bud := heavy_budget G l.deg₂
  exact ⟨jsize,gap_two_count G h d.thin l.deg₂
    (witness_collision G h n' hn p.1 d (by omega)) (by omega) jsize⟩

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def deletionCost (R S : Finset V) (x : V) :=
  inside G S x + (if x ∈ R then 1 else 0)

def rootScore (R S : Finset V) :=
  twice G S + 2 * (S ∩ R).card

lemma root_inter_sum (R S : Finset V) : (∑ x ∈ S, if x ∈ R then 1 else 0 : ℕ) =
    (S ∩ R).card := by
  rw [sum_boole,Nat.cast_id]
  congr 1

lemma cost_total (R S : Finset V) :
    (∑ x ∈ S, deletionCost G R S x) + (S ∩ R).card = rootScore G R S := by
  unfold deletionCost rootScore twice
  rw [sum_add_distrib,root_inter_sum]
  omega

lemma score_erase (R : Finset V) {S : Finset V} {x : V} (hx : x ∈ S) :
    rootScore G R S = rootScore G R (S.erase x) + 2 * deletionCost G R S x := by
  have a := sum_erase_add S (fun z => if z ∈ R then 1 else 0 : V → ℕ) hx
  rw [root_inter_sum,root_inter_sum] at a
  have b := (delete_data G hx).2
  unfold rootScore deletionCost
  omega

lemma score_ok (R S : Finset V) :
    twice G S ≤ 2*(S \ R).card ↔ rootScore G R S ≤ 2*S.card := by
  have := card_sdiff_add_card_inter S R
  unfold rootScore
  omega

lemma six_reduction {F B R : Finset V} {δ : ℕ} (bf : B ⊆ F) (bc : B.card = 6)
    (de : rootScore G R F = 2*(F.card+δ)) (bad : 3 ≤ δ)
    (max : ∀ x ∈ B, deletionCost G R F x ≤ inside G B x + 1)
    (total : (∑ x ∈ B, deletionCost G R F x) ≤ 2*δ+11)
    (drop : ∀ x ∈ B, ∀ y ∈ B.erase x, twice G ((F.erase x).erase y) ≤
      2*(((F.erase x).erase y) \ R).card) : False := by
  have lower : ∀ x ∈ B, δ ≤ deletionCost G R F x := by
    intro x hx
    have dx := score_erase G R (bf hx)
    have c := (delete_data G (bf hx)).1
    have pair : ∀ y ∈ B.erase x, δ + 2 + (if G.Adj x y then 1 else 0) ≤
        deletionCost G R F x + deletionCost G R F y := by
      intro y hy
      obtain ⟨ne,yb⟩ := mem_erase.mp hy
      have yf : y ∈ F.erase x := mem_erase.mpr ⟨ne,bf yb⟩
      have d := (delete_data G yf).1
      have dy := score_erase G R yf
      have up := (score_ok G R _).mp (drop x hx y hy)
      have e := inside_erase G (bf hx) y
      unfold deletionCost at dx dy ⊢
      omega
    have a := sum_le_sum pair
    rw [sum_add_distrib,sum_const,sum_add_distrib,sum_const,smul_eq_mul,smul_eq_mul,
      card_erase_of_mem hx,bc] at a
    change (6-1)* (δ+2) + inside G (B.erase x) x ≤
      (6-1)*deletionCost G R F x + ∑ y ∈ B.erase x, deletionCost G R F y at a
    have d := inside_erase G hx x
    simp at d
    have m := max x hx
    have e := sum_erase_add B (deletionCost G R F) hx
    omega
  have t := sum_le_sum lower
  rw [sum_const,smul_eq_mul,bc] at t
  omega

section
variable [Fintype V]
lemma bad_insert (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A U J : Finset V} (l : Layers G A U J)
    (rest : ∀ x ∈ J \ roots G J, inside G J x = 6) {S : Finset V}
    (sub : S ⊆ J) (lo : 2 ≤ S.card) (hi : S.card ≤ 6)
    (bad : ¬ twice G S ≤ 2*(S \ roots G J).card) :
    ∃ F ⊆ J, S ⊆ F ∧ F.card = S.card + 1 ∧
      ∃ δ : ℕ, 3 ≤ δ ∧ rootScore G (roots G J) F = 2*(F.card+δ) := by
  let R := roots G J
  have d : ∀ z ∈ S, inside G J z + (if z ∈ R then 1 else 0) = 6 := by
    intro z hz
    split
    · rename_i zr
      have e : inside G J z = 5 := (mem_filter.mp zr).2
      omega
    · rename_i zr
      rw [rest z (mem_sdiff.mpr ⟨sub hz,zr⟩)]
  have sum : across G S J + (S ∩ R).card = S.card*6 := by
    have t := sum_congr (s₁ := S) rfl d
    rw [sum_add_distrib,root_inter_sum,sum_const,smul_eq_mul] at t
    exact t
  have a := l.order
  have c := l.second
  have e := l.edges₂
  have z := card_sdiff_of_subset sub
  have diff := twice_diff G sub
  have b : 2*S.card < rootScore G R S := Nat.lt_of_not_ge (fun t => bad ((score_ok G R S).mpr t))
  have weak : Weak G (J \ S) := by
    apply bad_weak G h hn l.max₀ (by omega)
    unfold rootScore at b
    omega
  obtain ⟨x,hx,dx⟩ := weak_point G weak (card_pos.mp (by omega))
  obtain ⟨xj,xs⟩ := mem_sdiff.mp hx
  let F := insert x S
  have xf : x ∈ F := mem_insert_self _ _
  have fs : F.erase x = S := erase_insert xs
  have fc : F.card = S.card+1 := card_insert_of_notMem xs
  refine ⟨F,insert_subset xj sub,subset_insert _ _,fc,?_⟩
  have gain : 3 ≤ deletionCost G R F x := by
    have i := inside_split G sub x
    have j := inside_erase G xf x
    rw [fs] at j
    simp at j
    unfold deletionCost
    split
    · have k := l.deg₂ x xj
      omega
    · rename_i xr
      have k := rest x (mem_sdiff.mpr ⟨xj,xr⟩)
      omega
  have score := score_erase G R xf
  rw [fs] at score
  obtain ⟨k,hk⟩ := twice_even G F
  change ∃ δ : ℕ, 3 ≤ δ ∧ rootScore G R F = 2*(F.card+δ)
  refine ⟨k + (F ∩ R).card - F.card,?_⟩
  unfold rootScore at b score ⊢
  omega

lemma five_root_bound (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A U J : Finset V} (l : Layers G A U J)
    (rest : ∀ x ∈ J \ roots G J, inside G J x = 6)
    (four : ∀ S ⊆ J, S.card ≤ 4 → twice G S ≤ 2*(S \ roots G J).card) :
    ∀ S ⊆ J, S.card ≤ 5 → (S ∩ roots G J).Nonempty →
      twice G S ≤ 2*(S \ roots G J).card := by
  intro S sub size non
  by_cases sm : S.card ≤ 4
  · exact four S sub sm
  by_contra bad
  obtain ⟨F,fj,sf,fc,δ,dd,score⟩ := bad_insert G h n hn l rest sub (by omega) (by omega) bad
  apply six_reduction G (B := F) Subset.rfl (by omega) score dd
  · intro x _
    unfold deletionCost
    split <;> omega
  · obtain ⟨r,hr⟩ := non
    obtain ⟨rs,rr⟩ := mem_inter.mp hr
    have pos : 0 < (F ∩ roots G J).card := card_pos.mpr ⟨r,mem_inter.mpr ⟨sf rs,rr⟩⟩
    have := cost_total G (roots G J) F
    omega
  · intro x hx y hy
    apply four _ (Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) fj))
    rw [card_erase_of_mem hy,card_erase_of_mem hx]
    omega

lemma six_root_bound (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A U J : Finset V} (l : Layers G A U J)
    (rest : ∀ x ∈ J \ roots G J, inside G J x = 6)
    (four : ∀ S ⊆ J, S.card ≤ 4 → twice G S ≤ 2*(S \ roots G J).card) :
    ∀ S ⊆ J, S.card ≤ 6 → (∃ r ∈ S ∩ roots G J, 0 < inside G S r) →
      twice G S ≤ 2*(S \ roots G J).card := by
  intro S sub size non
  obtain ⟨r,hr,rpos⟩ := non
  have five := five_root_bound G h n hn l rest four
  by_cases sm : S.card ≤ 5
  · exact five S sub sm ⟨r,hr⟩
  by_contra bad
  obtain ⟨F,fj,sf,fc,δ,dd,score⟩ := bad_insert G h n hn l rest sub (by omega) size bad
  obtain ⟨rs,rr⟩ := mem_inter.mp hr
  have rf := sf rs
  have bc : (F.erase r).card = 6 := by rw [card_erase_of_mem rf]; omega
  apply six_reduction G (erase_subset r F) bc score dd
  · intro x hx
    have e := inside_erase G rf x
    unfold deletionCost
    by_cases xr : x ∈ roots G J
    · have no := l.independent r (fj rf) x (fj (mem_erase.mp hx).2)
        (mem_filter.mp rr).2 (mem_filter.mp xr).2
      rw [if_neg no] at e
      rw [if_pos xr]
      omega
    · rw [if_neg xr]
      split at e <;> omega
  · have a := cost_total G (roots G J) F
    have b := sum_erase_add F (deletionCost G (roots G J) F) rf
    have r1 : 0 < (F ∩ roots G J).card := card_pos.mpr ⟨r,mem_inter.mpr ⟨rf,rr⟩⟩
    have r2 : 2 ≤ deletionCost G (roots G J) F r := by
      have := inside_mono G sf r
      rw [deletionCost,if_pos rr]
      omega
    omega
  · intro x hx y hy
    have nr := (mem_erase.mp hx).1
    have yf := (mem_erase.mp (mem_erase.mp hy).2).2
    have yr := (mem_erase.mp (mem_erase.mp hy).2).1
    have yx := (mem_erase.mp hy).1
    have mem : r ∈ (F.erase x).erase y :=
      mem_erase.mpr ⟨yr.symm,mem_erase.mpr ⟨nr.symm,rf⟩⟩
    apply five _ (Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) fj)) _
      ⟨r,mem_inter.mpr ⟨mem,rr⟩⟩
    rw [card_erase_of_mem (mem_erase.mpr ⟨yx,yf⟩ : y ∈ F.erase x),
      card_erase_of_mem (mem_erase.mp hx).2]
    omega

lemma grow_score {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {J P : Finset V} (deg : ∀ x ∈ J, 5 ≤ inside G J x)
    (g : Grow G J P) :
    2*P.card ≤ rootScore G (roots G J) P ∧
    (P ⊆ roots G J ∨ ∃ r ∈ P ∩ roots G J, 0 < inside G P r) := by
  induction g with
  | empty => exact ⟨by simp,.inl (empty_subset _)⟩
  | @step P x prev xj fresh _ ok ih =>
    have d := deg x xj
    have pos : x ∉ roots G J → 0 < inside G P x := by
      intro xr
      have ne : inside G J x ≠ 5 := fun t => xr (mem_filter.mpr ⟨xj,t⟩)
      omega
    have dx := inside_erase G (mem_insert_self x P) x
    rw [erase_insert fresh] at dx
    simp at dx
    constructor
    · have a := score_erase G (roots G J) (mem_insert_self x P)
      rw [erase_insert fresh] at a
      rw [card_insert_of_notMem fresh]
      have b := ih.1
      unfold deletionCost at a
      split at a
      · omega
      · rename_i xr
        have := pos xr
        omega
    · rcases ih.2 with pr|⟨r,hr,rd⟩
      · by_cases xr : x ∈ roots G J
        · exact .inl (insert_subset xr pr)
        obtain ⟨r,rp,xr'⟩ := (inside_pos G).mp (pos xr)
        exact .inr ⟨r,mem_inter.mpr ⟨mem_insert_of_mem rp,pr rp⟩,
          (inside_pos G).mpr ⟨x,mem_insert_self _ _,xr'.symm⟩⟩
      · obtain ⟨rp,rr⟩ := mem_inter.mp hr
        exact .inr ⟨r,mem_inter.mpr ⟨mem_insert_of_mem rp,rr⟩,
          lt_of_lt_of_le rd (inside_mono G (subset_insert x P) r)⟩

lemma six_thin_ball (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A U J : Finset V} (l : Layers G A U J)
    (rest : ∀ x ∈ J \ roots G J, inside G J x = 6)
    (four : ∀ S ⊆ J, S.card ≤ 4 → twice G S ≤ 2*(S \ roots G J).card) :
    ThinBall G J 6 := by
  intro P g size x hx
  obtain ⟨xj,fresh⟩ := mem_sdiff.mp hx
  obtain ⟨low,pr⟩ := grow_score G l.deg₂ g
  by_contra! bad
  have pos : 0 < inside G P x := by have := l.deg₂ x xj;omega
  have witness : ∃ r ∈ insert x P ∩ roots G J, 0 < inside G (insert x P) r := by
    rcases pr with sub|⟨r,hr,rd⟩
    · obtain ⟨r,rp,xr⟩ := (inside_pos G).mp pos
      exact ⟨r,mem_inter.mpr ⟨mem_insert_of_mem rp,sub rp⟩,
        (inside_pos G).mpr ⟨x,mem_insert_self _ _,xr.symm⟩⟩
    · obtain ⟨rp,rr⟩ := mem_inter.mp hr
      exact ⟨r,mem_inter.mpr ⟨mem_insert_of_mem rp,rr⟩,
        lt_of_lt_of_le rd (inside_mono G (subset_insert x P) r)⟩
  have c := card_insert_of_notMem fresh
  have high := (score_ok G _ _).mp (six_root_bound G h n hn l rest four (insert x P)
    (insert_subset xj (grow_sub G g)) (by omega) witness)
  have a := score_erase G (roots G J) (mem_insert_self x P)
  rw [erase_insert fresh] at a
  have dx := inside_erase G (mem_insert_self x P) x
  rw [erase_insert fresh] at dx
  simp at dx
  unfold deletionCost at a
  split at a
  · omega
  · rename_i xr
    have := rest x (mem_sdiff.mpr ⟨xj,xr⟩)
    omega

end
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma six_ball_false (h : Eight G) {J : Finset V} (deg : ∀ x ∈ J, 5 ≤ inside G J x)
    (thin : ThinBall G J 6) (size : J.card ≤ 72) (rc : (roots G J).card = 2)
    (rest : ∀ x ∈ J \ roots G J, inside G J x = 6) : False := by
  have eq : lights G J = J := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    apply card_le_card
    intro x hx
    apply mem_filter.mpr
    refine ⟨hx,?_⟩
    by_cases xr : x ∈ roots G J
    · have d : inside G J x = 5 := (mem_filter.mp xr).2
      omega
    exact (rest x (mem_sdiff.mpr ⟨hx,xr⟩)).le
  have e : ∀ S : Finset V, across G S (J \ lights G J) = 0 := by
    intro S
    rw [eq,sdiff_self,across_sym,across]
    exact sum_empty
  have a := ball_expansion G thin (i := 0) (by decide) deg
  have b := ball_expansion G thin (i := 1) (by decide) deg
  have c := ball_across G thin (i := 2) (by decide) deg
  rw [e,show shellBall G J 0 = roots G J from rfl] at a
  rw [e] at b c
  change (shellBall G J 1).card + 0 = 5*(roots G J).card + (roots G J).card at a
  change (shellBall G J 2).card + 0 = 5*(shellBall G J 1).card + (roots G J).card at b
  let D := shellBall G J 3 \ shellBall G J 2
  change across G D (shellBall G J 2) + 0 = 4*(shellBall G J 2).card + (roots G J).card at c
  have t : across G D (shellBall G J 2) ≤ D.card * 8 := by
    have u : ∀ x ∈ D, inside G (shellBall G J 2) x ≤ 8 := by
      intro x _
      have := inside_add G h x (shellBall G J 2)
      omega
    have l := sum_le_sum u
    rw [sum_const,smul_eq_mul] at l
    exact l
  have sub : shellBall G J 2 ⊆ shellBall G J 3 := ball_next G J 2
  have sz : D.card = (shellBall G J 3).card - (shellBall G J 2).card := card_sdiff_of_subset sub
  have lim := card_le_card (ball_light G J 3)
  rw [eq] at lim
  omega

end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma restore_point (h : Eight G) {S J X : Finset V}
    (height : cut G J + 8 = cut G X)
    (deg : ∀ x ∈ J, inside G J x ≤ 6)
    (sj : S ⊆ J) (size : S.card ≤ 4) (ne : S.Nonempty)
    (low : cut G (J \ S) + 2 ≤ cut G X) :
    ∃ x ∈ S, cut G (J \ S) + 10 ≤ cut G X + 2 * inside G (J \ S) x := by
  by_contra! bad
  obtain ⟨k₁,h₁⟩ := twice_even G X
  obtain ⟨k₂,h₂⟩ := twice_even G (J \ S)
  have e₁ := degree_count G h X
  have e₂ := degree_count G h (J \ S)
  have ub := sum_le_sum (show ∀ x ∈ S, cut G X + 2*inside G (J \ S) x ≤
      cut G (J \ S) + 8 from fun x hx => by have := bad x hx; omega)
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,← mul_sum] at ub
  change S.card * cut G X + 2*across G S (J \ S) ≤ S.card*(cut G (J \ S)+8) at ub
  have m := sum_le_sum (show ∀ x ∈ S, inside G J x ≤ 6 from fun x a => deg x (sj a))
  rw [sum_const,smul_eq_mul] at m
  change across G S J ≤ S.card*6 at m
  have a := across_diff G sj S
  change across G S J = twice G S + _ at a
  have d := twice_diff G sj
  have b := degree_count G h J
  have c := degree_count G h (J \ S)
  rw [card_sdiff_of_subset sj] at c
  have k := card_le_card sj
  have pos := card_pos.mpr ne
  have edge := twice_cap G S
  have cases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
  rcases cases with eq|eq|eq|eq <;> rw [eq] at ub edge <;> omega

lemma restore_strong (h : Eight G) (n : 16 ≤ Fintype.card V)
    {X J : Finset V} {v : V} (p : MinPivot G X v)
    (height : cut G J + 8 = cut G X) (st : Strong G J)
    (deg : ∀ x ∈ J, inside G J x ≤ 6)
    {S : Finset V} (sj : S ⊆ J) (size : S.card ≤ 4)
    (low : cut G (J \ S) + 2 ≤ cut G X) :
    Strong G (J \ S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with e|ne
    · rw [e,sdiff_empty];exact st
    obtain ⟨x,hx,good⟩ := restore_point G h height deg sj size ne low
    have a : x ∈ J \ S.erase x := mem_sdiff.mpr ⟨sj hx,notMem_erase _ _⟩
    have eq : (J \ S.erase x).erase x = J \ S := by ext z;simp;grind
    have b := erase_degree G h a
    have c := inside_erase G a x
    rw [eq] at b c
    simp at c
    have lt : cut G (J \ S.erase x) + 2 ≤ cut G X := by omega
    have s := ih _ (erase_ssubset hx) (Subset.trans (erase_subset _ _) sj)
      (by rw [card_erase_of_mem hx];omega) lt
    by_contra bad
    rw [← eq] at bad
    rcases pivot_transition G h n p s a bad with t|t
    · rw [eq] at t;omega
    · have := p.2 _ _ t;omega

lemma weight_sum_low {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {J S : Finset V} (rest : ∀ x ∈ J \ roots G J, inside G J x = 6) (sj : S ⊆ J) :
    across G S J = 5*S.card + (S \ roots G J).card := by
  have aux : ∀ x ∈ S, inside G J x = 5 + if x ∉ roots G J then 1 else 0 := by
    intro x hx
    split
    · rename_i a; exact rest x (mem_sdiff.mpr ⟨sj hx,a⟩)
    · rename_i a; exact (mem_filter.mp (not_not.mp a)).2
  unfold across
  rw [sum_congr rfl aux,sum_add_distrib,sum_const,smul_eq_mul,mul_comm,sum_boole,Nat.cast_id]
  congr 2
  ext x
  simp

lemma four_safe (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U J : Finset V} {v : V}
    (p : MinPivot G X v) (height : cut G X = cut G A + 2*2)
    (l : Layers G A U J)
    (rest : ∀ x ∈ J \ roots G J, inside G J x = 6) :
    ∀ S ⊆ J, S.card ≤ 4 → twice G S ≤ 2*(S \ roots G J).card := by
  intro S sj size
  by_contra! bad
  have a := weight_sum_low G rest sj
  have b := degree_count G h J
  have c := degree_count G h A
  have d := degree_count G h (J \ S)
  rw [card_sdiff_of_subset sj] at d
  have e := twice_diff G sj
  have i := l.edges₂
  have j := l.second
  have u := card_le_card sj
  have deg : ∀ x ∈ J, inside G J x ≤ 6 := by
    intro x hx
    by_cases xr : x ∈ roots G J
    · have : inside G J x = 5 := (mem_filter.mp xr).2
      omega
    · exact (rest x (mem_sdiff.mpr ⟨hx,xr⟩)).le
  obtain ⟨k,hk⟩ := twice_even G S
  have st : Strong G J := strong_mono G ⟨A,Subset.rfl,l.core⟩ (Subset.trans l.step₁ l.step₂)
  have s := restore_strong G h n p (by omega) st deg sj size (by omega)
  have ub : twice G (J \ S) + 10*A.card ≤ twice G A + 10*(J \ S).card := by
    by_cases small : (J \ S).card ≤ A.card
    · have := extend_core_bound G h hn l.max₀ _ s small
      omega
    have ne : S.Nonempty := by
      by_contra emp
      rw [not_nonempty_iff_eq_empty.mp emp] at bad
      simp [twice] at bad
    have := card_pos.mpr ne
    rw [card_sdiff_of_subset sj] at small
    have := l.max₁ (J \ S) (by rw [card_sdiff_of_subset sj,l.first];omega)
    have := l.edges₁
    rw [card_sdiff_of_subset sj]
    omega
  rw [card_sdiff_of_subset sj] at ub
  omega

theorem gap_at_most_one (h : Eight G) (n : 21 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U J : Finset V} {v : V} {gap : ℕ}
    (p : FirstPivot G X v) (height : cut G X = cut G A + 2*gap)
    (l : Layers G A U J) : gap ≤ 1 := by
  have upper := gap_at_most_two G h n hn p height l
  by_contra! bad
  have eq : gap = 2 := by omega
  rw [eq] at height
  obtain ⟨size,rc,rest⟩ := gap_two_data G h n hn p height l
  have n' : 16 ≤ Fintype.card V := by omega
  have four := four_safe G h n' hn p.1 height l rest
  have thin := six_thin_ball G h n' hn l rest four
  exact six_ball_false G h l.deg₂ thin size rc rest

lemma grow_three_source (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A U J X : Finset V} {v : V} (l : Layers G A U J) (p : FirstPivot G X v)
    (height : cut G X = cut G A + 2) (gx : X.card = A.card)
    {P : Finset V} (g : Grow G J P) (size : P.card = 3) :
    Strong G (J \ P) ∧ cut G (J \ P) = cut G X ∧
      ∀ x ∈ J \ P, Weak G ((J \ P).erase x)ᶜ := by
  have a := l.first
  have b := l.second
  have small : ∀ S ⊆ J, A.card < S.card → S.card < J.card →
      twice G S + 10*A.card ≤ twice G A + 10*S.card := by
    intro S _ lo hi
    have := l.max₁ S (by omega)
    have := l.edges₁
    omega
  have st : Strong G J := strong_mono G ⟨A,Subset.rfl,l.core⟩ (Subset.trans l.step₁ l.step₂)
  obtain ⟨c,s⟩ := grow_cut G h n hn (t := 2) (gap := 1) p.1 l.max₀ height b l.edges₂ st
    small g (by omega)
  have eq : cut G (J \ P) = cut G X := by omega
  refine ⟨s,eq,?_⟩
  intro x hx other
  have mv : MinPivot G (J \ P) x := by
    refine ⟨⟨hx,s,other⟩,?_⟩
    rw [eq]
    exact p.1.2
  have le := p.2 _ _ mv
  rw [card_sdiff_of_subset (grow_sub G g)] at le
  have := l.order
  omega

lemma thin_one (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A U J X : Finset V} {v : V} (l : Layers G A U J) (p : FirstPivot G X v)
    (height : cut G X = cut G A + 2) (gx : X.card = A.card) :
    ThinBall G J 4 := by
  have a := l.first
  have b := l.second
  have small : ∀ S ⊆ J, A.card < S.card → S.card < J.card →
      twice G S + 10*A.card ≤ twice G A + 10*S.card := by
    intro S _ lo hi
    have := l.max₁ S (by omega)
    have := l.edges₁
    omega
  have st : Strong G J := strong_mono G ⟨A,Subset.rfl,l.core⟩ (Subset.trans l.step₁ l.step₂)
  have t := thin_ball G h n hn (t := 2) (gap := 1) p.1 l.max₀ height b l.edges₂ st small
  intro P g size x hx
  by_cases early : P.card < 3
  · exact t P g early x hx
  obtain ⟨s,cutP,w⟩ := grow_three_source G h n hn l p height gx g (by omega)
  have u := w x hx
  by_contra! bad
  have d := inside_split G (grow_sub G g) x
  obtain ⟨c,e⟩ := delete_data G hx
  have i := degree_count G h (J \ P)
  have j := degree_count G h ((J \ P).erase x)
  have k := degree_count G h A
  have sc := card_sdiff_of_subset (grow_sub G g)
  have wk : Weak G ((J \ P).erase x) := bad_weak G h hn l.max₀ (by omega) (by omega)
  rcases pivot_transition G h n p.1 s hx wk with high|pivot
  · omega
  exact u pivot.2.2

lemma grow_four_weak (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A U J X : Finset V} {v : V} (l : Layers G A U J) (p : FirstPivot G X v)
    (height : cut G X = cut G A + 2) (gx : X.card = A.card)
    {P : Finset V} (g : Grow G J P) (size : P.card = 4) : Weak G (J \ P)ᶜ := by
  cases g with
  | empty => simp at size
  | @step Q x prev xj fresh _ _ =>
    rw [card_insert_of_notMem fresh] at size
    have eq : J \ insert x Q = (J \ Q).erase x := by
      ext z
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto
    rw [eq]
    exact (grow_three_source G h n hn l p height gx prev (by omega)).2.2 x
      (mem_sdiff.mpr ⟨xj,fresh⟩)

lemma neutral_floor (h : Eight G) (hn : 16 ≤ Fintype.card V)
    (no : ¬ ∃ part : V → Bool, IsInternal G part)
    {X Y : Finset V} {v : V} (p : FirstPivot G X v)
    (ht : Neutral G Y) (hi : cut G Y ≤ cut G X + 2) :
    X.card ≤ Y.card + 1 := by
  have label : ∀ S, cut G S < cut G Y → Strong G S ∨ Strong G Sᶜ := by
    intro S d
    by_contra! bad
    obtain ⟨T,y,pt,le⟩ := neutral_pivot G h hn (show Neutral G S from bad)
    have := p.1.2 T y pt
    omega
  have non : Y.Nonempty := by
    simpa using weak_nonempty_compl G h hn ht.2
  obtain ⟨x,xx,dx⟩ := weak_point G ht.1 non
  obtain ⟨y,yy,dy⟩ := weak_point G ht.2 (weak_nonempty_compl G h hn ht.1)
  have ny := mem_compl.mp yy
  have d₁ := cut_drop G h xx (by omega)
  have d₂ := cut_drop G h yy (by omega)
  rw [cut_symm] at d₂
  have r := (label _ (show cut G (Y.erase x) < cut G Y by omega)).resolve_left
    (fun hs => ht.1 (strong_mono G hs (erase_subset _ _)))
  have q := (label _ (show cut G (Yᶜ.erase y) < cut G Y by omega)).resolve_left
    (fun hs => ht.2 (strong_mono G hs (erase_subset _ _)))
  have e : (Yᶜ.erase y)ᶜ = insert y Y := by ext z; simp
  rw [e] at q
  have d₃ : cut G (insert y Y) + 2 ≤ cut G Y := by rw [← e,cut_symm]; exact d₂
  have ex : x ∈ insert y Y := mem_insert_of_mem xx
  have d₄ : cut G ((insert y Y).erase x) ≤ cut G (insert y Y) := by
    have de := inside_erase G (mem_insert_self y Y) x
    rw [erase_insert ny] at de
    have bound : (if G.Adj y x then 1 else 0) ≤ (1:ℕ) := by split <;> decide
    have di := inside_mono G (erase_subset x (insert y Y)) x
    have t := twice_insert G (notMem_erase x (insert y Y))
    rw [insert_erase ex] at t
    have a := degree_count G h (insert y Y)
    have b := degree_count G h ((insert y Y).erase x)
    rw [card_erase_of_mem ex, card_insert_of_notMem ny] at b
    rw [card_insert_of_notMem ny] at a
    omega
  rcases label _ (show cut G ((insert y Y).erase x) < cut G Y by omega) with l | l
  · have ey : y ∈ (Y.erase x)ᶜ := mem_compl.mpr fun hy => ny (mem_erase.mp hy).2
    have same : ((Y.erase x)ᶜ.erase y)ᶜ = (insert y Y).erase x := by
      have ne : y ≠ x := fun a => ny (a.symm ▸ xx)
      ext z
      simp
      grind
    have pe : Pivot G (Y.erase x)ᶜ y := ⟨ey,r,by rw [same];exact l⟩
    have pm : MinPivot G (Y.erase x)ᶜ y := by
      refine ⟨pe,fun T w pw => ?_⟩
      rw [cut_symm]
      have := p.1.2 T w pw
      omega
    have z := p.2 _ _ (min_reverse G h no pm)
    rw [same,card_erase_of_mem ex,card_insert_of_notMem ny] at z
    omega
  · have pm : MinPivot G (insert y Y) x := by
      refine ⟨⟨ex,q,l⟩,fun T w pw => ?_⟩
      have := p.1.2 T w pw
      omega
    have z := p.2 _ _ pm
    rwa [card_insert_of_notMem ny] at z

lemma high_core (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A Y : Finset V} {v : V} (p : FirstPivot G X v)
    (hm : Densest G A) (height : cut G X = cut G A+2)
    (gx : X.card = A.card) (yc : Y.card + 2 = A.card)
    (w : Weak G Yᶜ) (cy : cut G Y ≤ cut G X + 2) : Core G Y := by
  have s : Strong G Y := by
    by_contra bad
    have := neutral_floor G h n hn p (show Neutral G Y from ⟨bad,w⟩) cy
    omega
  have ne : Y.Nonempty := by
    obtain ⟨T,ty,core⟩ := s
    exact core.1.mono ty
  refine ⟨ne,?_⟩
  intro x hx
  by_contra! bad
  have a := cut_drop G h hx (by omega)
  have b := strong_erase G s bad
  have c := degree_count G h (Y.erase x)
  have d := degree_count G h A
  have e := card_erase_of_mem hx
  have := extend_core_bound G h hn hm _ b (by omega)
  omega

lemma grow_cut_upper (h : Eight G) {J P : Finset V} (g : Grow G J P) :
    cut G (J \ P) ≤ cut G J + 2 * P.card := by
  induction g with
  | empty => simp
  | @step P x prev xj fresh _ ok ih =>
    have a := inside_split G (grow_sub G prev) x
    have xs : x ∈ J \ P := mem_sdiff.mpr ⟨xj,fresh⟩
    have b := erase_degree G h xs
    have eq : J \ insert x P = (J \ P).erase x := by ext;simp;tauto
    rw [eq,card_insert_of_notMem fresh]
    omega

lemma uneven_size {b d p q j k u v : ℕ}
    (z : PrefixTest b 1 0 d p q j k u v) : b + 1 - d + 2 ≤ 55 := by
  obtain ⟨a,c,e,f,i,l,s,m,w,x,y⟩ := z
  by_contra! bad
  have k1 : 3*p ≤ 9*j+32 := by
    unfold markedCap at x
    dsimp only at x
    split_ifs at x <;> omega
  have k2 : 3*q ≤ 9*k+32+2*v ∨
      (d = 1 ∧ u = 0 ∧ 4*q ≤ 13*k+59) := by
    unfold markedCap componentCap at y
    dsimp only at y
    split_ifs at y <;> omega
  omega

lemma collision_full_one (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A U J : Finset V} (l : Layers G A U J) (jc : 6 ≤ J.card)
    (full : ∀ P, Grow G J P → P.card = 4 → Core G (J \ P))
    {S : Finset V} (size : S.card = 5) (sub : S ⊆ J)
    (grow : ∀ x ∈ S, Grow G J (S.erase x))
    {x : V} (xs : x ∈ S) (xl : inside G J x ≤ 6)
    (two : 2 ≤ inside G (S.erase x) x) :
    ∃ w ∈ J, inside G J w = 8 ∧ ∀ z ∈ S, G.Adj w z := by
  have weak : Weak G (J \ S) := by
    have a := inside_split G (Subset.trans (erase_subset x S) sub) x
    have hx : x ∈ J \ (S.erase x) := mem_sdiff.mpr ⟨sub xs,notMem_erase _ _⟩
    have b := erase_degree G h hx
    have eq : (J \ S.erase x).erase x = J \ S := by
      ext z; simp;grind
    rw [eq] at b
    have c := grow_cut_upper G h (grow _ xs)
    rw [card_erase_of_mem xs,size] at c
    have sz := card_sdiff_of_subset sub
    have cc := degree_count G h (J \ S)
    have ca := degree_count G h A
    have cj := degree_count G h J
    have es := l.edges₂
    have ss := l.second
    exact bad_weak G h hn l.max₀ (by omega) (by omega)
  obtain ⟨w,hw,dw⟩ := weak_point G weak (card_pos.mp (by rw [card_sdiff_of_subset sub];omega))
  have seeing : ∀ z ∈ S, G.Adj w z ∧ inside G (J \ S) w = 3 := by
    intro z hz
    have a : z ∈ J \ (S.erase z) := mem_sdiff.mpr ⟨sub hz,notMem_erase _ _⟩
    have eq : (J \ S.erase z).erase z = J \ S := by ext t;simp;grind
    have core := full _ (grow _ hz) (by rw [card_erase_of_mem hz,size])
    have hi := core.2 w ((mem_erase.mp (eq.symm ▸ hw)).2)
    have r := inside_erase G a w
    rw [eq] at r
    split at r
    · rename_i zw; exact ⟨zw.symm,by omega⟩
    · omega
  have all : ∀ z ∈ S, G.Adj w z := fun _ hz => (seeing _ hz).1
  refine ⟨w,(mem_sdiff.mp hw).1,?_,all⟩
  rw [inside_split G sub,(seeing _ xs).2,inside_universal G (fun _ a => (all _ a).symm),size]

lemma witness_one (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A U J : Finset V} (l : Layers G A U J) (jc : 6 ≤ J.card)
    (thin : ThinBall G J 4)
    (full : ∀ P, Grow G J P → P.card = 4 → Core G (J \ P)) : CollisionWitness G J := by
  intro x hx two y hy xy
  have a := (mem_sdiff.mp hx).1
  have xl := ball_light G J 2 a
  have nx : x ∉ roots G J := fun h => (mem_sdiff.mp hx).2 (ball_roots G J 1 h)
  have c := inside_erase G hy x
  obtain ⟨z,hz,xz⟩ := (inside_pos G).mp
    (show 0 < inside G ((shellBall G J 1).erase y) x by split at c <;> omega)
  obtain ⟨zy,zi⟩ := mem_erase.mp hz
  obtain ⟨yl,ny,r,rr,yr⟩ := second_contact G hx hy xy
  obtain ⟨zl,nz,s,sr,zs⟩ := second_contact G hx zi xz
  obtain ⟨rs,sc,g⟩ := five_path G thin rr sr xl yl zl nx ny nz yr zs xy xz zy
  let S : Finset V := {r,y,x,z,s}
  have xs : x ∈ S := by simp [S]
  have ys : y ∈ S := by simp [S]
  have zt : z ∈ S := by simp [S]
  have sub : S ⊆ J := by
    have a := grow_sub G (g x xs)
    have b := (mem_filter.mp xl).1
    intro w hw
    by_cases e : w = x
    · exact e.symm ▸ b
    · exact a (mem_erase.mpr ⟨e,hw⟩)
  have lo : 2 ≤ inside G (S.erase x) x := by
    by_contra! bad
    exact zy (adjacent_unique G (by omega)
      (mem_erase.mpr ⟨xz.ne.symm,zt⟩) (mem_erase.mpr ⟨xy.ne.symm,ys⟩) xz xy)
  obtain ⟨w,wj,dw,all⟩ := collision_full_one G h hn l jc full sc sub g xs (mem_filter.mp xl).2 lo
  refine ⟨w,wj,dw,?_,all _ xs,all _ ys⟩
  by_contra! bad
  exact rs (adjacent_unique G (by omega) rr sr (all _ (by simp)) (all _ (by simp)))

theorem gap_balance (h : Eight G) (n : 21 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U J : Finset V} {v : V} {gap : ℕ}
    (p : FirstPivot G X v) (height : cut G X = cut G A + 2*gap)
    (l : Layers G A U J) : X.card + gap = A.card ∧ gap ≤ 1 := by
  have limit := gap_at_most_one G h n hn p height l
  have n' : 16 ≤ Fintype.card V := by omega
  have ord := l.order
  have mx := first_size G h hn p
  have lo := pivot_height G h hn p l.max₀ (by rw [card_compl];omega)
  refine ⟨?_,limit⟩
  by_contra ne
  have gx : X.card = A.card := by omega
  have gg : gap = 1 := by omega
  subst gap
  rw [mul_one] at height
  have thin := thin_one G h n' hn l p height gx
  have j := l.second
  have je := l.edges₂
  have full : ∀ P, Grow G J P → P.card = 4 → Core G (J \ P) := by
    intro P g pc
    have e := card_sdiff_of_subset (grow_sub G g)
    have a := degree_count G h J
    have b := degree_count G h A
    have c := grow_cut_upper G h g
    exact high_core G h n' hn p l.max₀ height gx (by omega)
      (grow_four_weak G h n' hn l p height gx g pc) (by omega)
  have wit := witness_one G h hn l (by omega) thin full
  have cap := core_cap G h hn A ⟨A,Subset.rfl,l.core⟩ (by rw [card_compl];omega)
  have bud := heavy_budget G l.deg₂
  obtain ⟨_,_,_,_,_,_,test⟩ := test_of_pivot G h n hn p l.max₀ l.order
    (show cut G X = cut G A + 2*1 by omega)
  rw [gx,Nat.sub_self] at test
  have b := uneven_size test
  obtain ⟨rc,_⟩ := gap_two_count G h thin l.deg₂ wit (by omega) (by omega)
  have c := collision_bound G h thin l.deg₂ wit (k:=0) (.inl (by omega))
  have z := (weight_sum G h J).1
  omega

lemma strong_optimal (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A Y : Finset V} {v : V} (p : MinPivot G X v)
    (hm : Densest G A) (height : cut G X = cut G A + 2)
    (sy : Strong G Y) (sz : Y.card ≤ A.card) (cy : cut G Y = cut G A) :
    Y.card = A.card ∧ ∀ x ∈ Y, 5 ≤ inside G Y x := by
  have a := degree_count G h Y
  have b := degree_count G h A
  have c := extend_core_bound G h hn hm _ sy sz
  refine ⟨by omega,?_⟩
  intro x hx
  by_contra! bad
  have e := erase_degree G h hx
  have s : Strong G (Y.erase x) := by
    by_contra w
    rcases pivot_transition G h n p sy hx w with t|t
    · omega
    · have := p.2 _ _ t;omega
  have f := degree_count G h (Y.erase x)
  have i := card_erase_of_mem hx
  have j := card_pos.mpr (show Y.Nonempty from ⟨x,hx⟩)
  have := extend_core_bound G h hn hm _ s (by omega)
  omega

lemma optimal_marked (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A Z : Finset V} {v : V} (p : FirstPivot G X v)
    (hm : Densest G A) (height : cut G X = cut G A + 2)
    (ord : A.card = (Fintype.card V + 1)/2)
    (cz : cut G Z = cut G A) (zc : Z.card = A.card)
    (deg : ∀ x ∈ Z, 5 ≤ inside G Z x) :
    twice G (roots G Z) ≤ 44 := by
  have core : Core G Z := ⟨card_pos.mp (by omega),fun x hx => le_trans (by decide) (deg x hx)⟩
  have w := strong_weak G h hn core
  obtain ⟨r,hr,dr⟩ := weak_point G w (card_pos.mp (by rw [card_compl];omega))
  have sz : 5 ≤ (links G Z r).card := by
    rw [link_card]
    have := inside_add G h r Z
    omega
  obtain ⟨M,ms,mc⟩ := exists_subset_card_eq sz
  have mz : M ⊆ Z := Subset.trans ms (filter_subset _ _)
  have mark : inside G M r = 5 :=
    (inside_universal G (fun _ hw => (mem_filter.mp (ms hw)).2.symm)).trans mc
  have info := active_info G h n hn p hm (gap:=1) (by omega) (by omega) deg
    (mem_compl.mp hr) mz mc mark
  refine (active_estimate G mc (S:= roots G Z) Subset.rfl (Active G Z)
    (fun _ _ a => active_symm G a) (fun _ _ a => a.1) 0 ?_ (by decide)).1 rfl
  intro x hx y hy xy
  have a := info _ hx _ hy xy
  exact ⟨fun out => (out (a.1 (by omega))).elim,a.2.2⟩

lemma saturation_cap {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Z S : Finset V} {k : ℕ} (deg : ∀ x ∈ Z, 5 ≤ inside G Z x)
    (cap : twice G (roots G Z) ≤ 44) (sub : S ⊆ Z)
    (cost : across G S Z ≤ 5*S.card+k) :
    twice G S ≤ 44 + 12*k := by
  let H := S.filter (fun x => 6 ≤ inside G Z x)
  have hs : H ⊆ S := filter_subset _ _
  have s : S \ H ⊆ roots G Z := by
    intro x hx
    obtain ⟨xs,xn⟩ := mem_sdiff.mp hx
    have a := deg x (sub xs)
    have b : ¬ 6 ≤ inside G Z x := fun u => xn (mem_filter.mpr ⟨xs,u⟩)
    exact mem_filter.mpr ⟨sub xs,by omega⟩
  have c := (twice_mono G s).trans cap
  have l := high_charge G sub deg
  change 5*S.card + H.card ≤ across G S Z at l
  have b : across G (S \ H) Z = (S.card-H.card)*5 := by
    unfold across
    rw [sum_congr rfl (show ∀ x ∈ S \ H, inside G Z x = 5 from
      fun _ hx => (mem_filter.mp (s hx)).2),sum_const,smul_eq_mul,card_sdiff_of_subset hs]
  have e := twice_diff G hs
  have a := across_diff G hs Z
  rw [across_sym G Z S,across_sym G Z H,across_sym G Z (S \ H)] at a
  have r : across G H S ≤ across G H Z := sum_le_sum fun _ _ => inside_mono G sub _
  have := card_le_card hs
  omega

lemma equality_data (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A U T P Q : Finset V} (hm : Densest G A) (f : Fan G U T)
    (p : Peel G (U \ T) P) (q : Peel G Uᶜ Q)
    (cu : cut G U = cut G A) (size : U.card = A.card)
    (balance : Q.card = P.card) (lower : 20 ≤ P.card)
    (upper : 2*(P.card + Q.card + 3) ≤ Fintype.card V)
    {j k : ℕ} (pj : 5*P.card+j ≤ across G P U)
    (qk : 5*Q.card+k ≤ across G Q (Uᶜ ∪ T)) (total : j+k = 9) :
    let Z := (U \ P) ∪ Q
    Z.card = A.card ∧ cut G Z = cut G A ∧
    across G P U = 5*P.card+j ∧ across G Q (Uᶜ ∪ T) = 5*Q.card+k ∧
    across G P T = 9 ∧ twice G ((P ∪ T) ∪ Q) = 6*(P.card+Q.card+3)-12 ∧
    twice G (U \ T) = twice G ((U \ T) \ P) + 6 * P.card ∧
    twice G Uᶜ = twice G (Uᶜ \ Q) + 6 * Q.card := by
  obtain ⟨et,pt⟩ := fan_contacts G f p.sub
  have pu : P ⊆ U := fun _ a => (mem_sdiff.mp (p.sub a)).1
  have d : Disjoint P T := disjoint_left.mpr fun _ a => (mem_sdiff.mp (p.sub a)).2
  have d₁ : Disjoint (U \ P) Q :=
    disjoint_left.mpr fun _ a t => mem_compl.mp (q.sub t) (mem_sdiff.mp a).1
  have d₂ : Disjoint (P ∪ T) Q :=
    disjoint_left.mpr fun _ a t => mem_compl.mp (q.sub t) ((mem_union.mp a).elim
      (fun v => pu v) (fun v => f.sub v))
  have sc : ((U \ P) ∪ Q).card = A.card := by
    rw [card_union_of_disjoint d₁,card_sdiff_of_subset pu]
    have := card_le_card pu
    omega
  have a := hm _ sc
  have z : ((P ∪ T) ∪ Q).card = P.card + Q.card + 3 := by
    rw [card_union_of_disjoint d₂,card_union_of_disjoint d,f.size];omega
  have b := small_set_cap G h hn ((P ∪ T) ∪ Q) (by omega) (by rw [card_compl];omega)
  have e := swap_identity G h f.sub p.sub q.sub
  have c := degree_count G h U
  have d' := degree_count G h A
  have cz := degree_count G h ((U \ P) ∪ Q)
  have ep := p.cap
  have eq := q.cap
  dsimp only
  exact ⟨sc,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 1500000 in
lemma equality_cross (h : Eight G)
    {U T P Q : Finset V} (f : Fan G U T)
    (p : Peel G (U \ T) P) (q : Peel G Uᶜ Q)
    (balance : Q.card = P.card) (lower : 20 ≤ P.card)
    {j k : ℕ} (total : j+k = 9)
    (pj : across G P U = 5*P.card+j) (qk : across G Q (Uᶜ ∪ T) = 5*Q.card+k)
    (pt : across G P T = 9)
    (all : twice G ((P ∪ T) ∪ Q) = 6*(P.card+Q.card+3)-12)
    (ep : twice G (U \ T) = twice G ((U \ T) \ P) + 6 * P.card)
    (eq : twice G Uᶜ = twice G (Uᶜ \ Q) + 6 * Q.card) :
    let Z := (U \ P) ∪ Q
    P ⊆ Zᶜ ∧ across G P Zᶜ + k = 5*P.card ∧
    Q ∪ T ⊆ Z ∧ twice G (Q ∪ T) = 4*Q.card+6+2*k ∧
    across G (Q ∪ T) Z ≤ 5*(Q ∪ T).card + k := by
  have et := (fan_contacts G f p.sub).1
  have pu : P ⊆ U := fun _ a => (mem_sdiff.mp (p.sub a)).1
  have d : Disjoint P T := disjoint_left.mpr fun _ a => (mem_sdiff.mp (p.sub a)).2
  have d₁ : Disjoint (U \ P) Q :=
    disjoint_left.mpr fun _ a t => mem_compl.mp (q.sub t) (mem_sdiff.mp a).1
  have d₂ : Disjoint (P ∪ T) Q :=
    disjoint_left.mpr fun _ a t => mem_compl.mp (q.sub t) ((mem_union.mp a).elim
      (fun v => pu v) (fun v => f.sub v))
  have d₃ : Disjoint Uᶜ T := disjoint_left.mpr fun _ a t => mem_compl.mp a (f.sub t)
  have qt : Disjoint Q T := d₃.mono_left q.sub
  rw [twice_union G d₂,twice_union G d,across_sum G d,across_sym G T Q] at all
  rw [across_union G d₃] at qk
  have pe := twice_diff G p.sub
  have qe := twice_diff G q.sub
  have u := across_diff G f.sub P
  have pc := across_diff G pu P
  have qc := across_diff G pu Q
  have tc := across_diff G pu T
  rw [across_sym G Q P] at qc
  rw [across_sym G T P] at tc
  change across G P U = twice G P + _ at pc
  have tu : across G T U = 15 := by
    unfold across
    rw [sum_congr rfl f.low,sum_const,smul_eq_mul,f.size]
  have tq := across_compl G h T U
  rw [f.size] at tq
  have qle : across G T Q ≤ across G T Uᶜ := sum_le_sum fun _ _ => inside_mono G q.sub _
  rw [across_sym G T Q] at qle
  have qu := across_compl G h Q U
  have pz := across_compl G h P ((U \ P) ∪ Q)
  rw [across_union G d₁] at pz
  dsimp only
  refine ⟨?_,by omega,?_,?_,?_⟩
  · intro w hw
    exact mem_compl.mpr fun wz => (mem_union.mp wz).elim
      (fun a => (mem_sdiff.mp a).2 hw) (fun a => mem_compl.mp (q.sub a) (pu hw))
  · intro w hw
    rcases mem_union.mp hw with a|a
    · exact mem_union.mpr (.inr a)
    · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨f.sub a,fun b => disjoint_left.mp d b a⟩))
  · rw [twice_union G qt];omega
  · rw [card_union_of_disjoint qt,f.size,across_sum G qt,across_union G d₁,across_union G d₁,
      across_sym G T Q]
    rw [show across G Q Q = twice G Q from rfl]
    omega

lemma saturated_false (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U T P Q : Finset V} {x : V} (first : FirstPivot G X x)
    (hm : Densest G A) (height : cut G X = cut G A + 2)
    (ord : A.card = (Fintype.card V + 1)/2)
    (f : Fan G U T) (p : Peel G (U \ T) P) (q : Peel G Uᶜ Q)
    (cu : cut G U = cut G A) (size : U.card = A.card)
    (balance : Q.card = P.card) (lower : 20 ≤ P.card)
    (upper : 2*(P.card + Q.card + 3) ≤ Fintype.card V)
    {j k : ℕ} (pj : 5*P.card+j ≤ across G P U)
    (qk : 5*Q.card+k ≤ across G Q (Uᶜ ∪ T)) (total : j+k = 9)
    (kl : 0 < k) (kh : k ≤ 4) : False := by
  let Z := (U \ P) ∪ Q
  obtain ⟨zc,cz,a,b,c,d,e,l⟩ := equality_data G h hn hm f p q cu size balance lower upper pj qk total
  obtain ⟨pz,op,sub,tw,cost⟩ := equality_cross G h f p q balance lower total a b c d e l
  have sy : Strong G Z := by
    by_contra wz
    have wy : Weak G Zᶜ := by
      intro s
      have le : Zᶜ.card ≤ A.card := by rw [card_compl];unfold Z;omega
      have dg := (strong_optimal G h n hn first.1 hm height s le
        ((cut_symm G Z).trans cz)).2
      have sum := sum_le_sum (show ∀ u ∈ P, 5 ≤ inside G Zᶜ u from fun _ hu => dg _ (pz hu))
      rw [sum_const,smul_eq_mul] at sum
      change P.card * 5 ≤ across G P ((U \ P) ∪ Q)ᶜ at sum
      omega
    obtain ⟨B,y,py,lt⟩ := neutral_pivot G h n (show Neutral G Z from ⟨wz,wy⟩)
    have := first.1.2 _ _ py
    unfold Z at lt
    omega
  have dg := (strong_optimal G h n hn first.1 hm height sy zc.le cz).2
  have cap := optimal_marked G h n hn first hm height ord cz zc dg
  have := saturation_cap G dg cap sub cost
  omega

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

lemma fan_edge (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U : Finset V} {v : V} {gap : ℕ} (first : FirstPivot G X v)
    (hm : Densest G A) (height : cut G X = cut G A + 2*gap)
    (cu : cut G U + 2 = cut G X) (size : U.card + gap = A.card+1)
    (deg : ∀ z ∈ U, 5 ≤ inside G U z)
    {x y : V} (hx : x ∈ roots G U) (hy : y ∈ roots G U) (xy : G.Adj x y) :
    ∃ T, Fan G U T := by
  have act := (all_active G h n hn first hm height cu size deg hx hy xy).1
  obtain ⟨z,hz,ax,ay⟩ := active_triangle G h n hn first cu deg hx hy act
  have xz := ax.1
  have yz := ay.1
  let T : Finset V := {x,y,z}
  have sub : T ⊆ roots G U := by intro w hw;simp [T] at hw;grind
  have cl : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → G.Adj a b := by
    intro a ha b hb ab
    have := xy.symm
    have := xz.symm
    have := yz.symm
    simp [T] at ha hb
    grind
  exact ⟨T,Subset.trans sub (filter_subset _ _),by simp [T,xy.ne,xz.ne,yz.ne],cl,
    fun _ a => (mem_filter.mp (sub a)).2,fun _ a _ b ne =>
    (all_active G h n hn first hm height cu size deg (sub a) (sub b) (cl _ a _ b ne)).2⟩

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

lemma cover_roots_false (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 28 ≤ Fintype.card V) {R D : Finset V} {y : V}
    (rc : 7 ≤ R.card) (dc : D.card = 5) (yr : y ∉ R)
    (all : ∀ d ∈ D, G.Adj y d)
    (hit : ∀ x ∈ R \ D, 4 ≤ inside G (D \ R) x) : False := by
  have a := card_sdiff_add_card_inter R D
  have b := card_sdiff_add_card_inter D R
  rw [inter_comm D R] at b
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (R \ D).card by omega)
  have f := hit x hx
  have i := inside_card G (D \ R) x
  obtain ⟨A,ar,ac⟩ := exists_subset_card_eq (show 5 ≤ (R \ D).card by omega)
  have ya : y ∉ A := fun t => yr (mem_sdiff.mp (ar t)).1
  have lo : ∀ z ∈ A, 4 ≤ inside G D z :=
    fun z hz => le_trans (hit z (ar hz)) (inside_mono G sdiff_subset z)
  have high : ∀ d ∈ D, 3 ≤ inside G A d := by
    intro d hd
    by_contra! low
    have c : 3 ≤ (A \ links G A d).card := by
      rw [card_sdiff_of_subset (show links G A d ⊆ A from filter_subset _ _),link_card,ac]
      omega
    obtain ⟨T,ta,tc⟩ := exists_subset_card_eq c
    have yt : y ∉ T := fun t => ya (mem_sdiff.mp (ta t)).1
    apply no_four_four G h hn (by omega) (X := insert y T) (Y := D.erase d)
      (by rw [card_insert_of_notMem yt,tc]) (by rw [card_erase_of_mem hd,dc])
    intro z hz e he
    rcases mem_insert.mp hz with eq|zt
    · exact eq.symm ▸ all e (mem_erase.mp he).2
    obtain ⟨za,out⟩ := mem_sdiff.mp (ta zt)
    have dz : ¬ G.Adj d z := fun t => out (mem_filter.mpr ⟨za,t⟩)
    have l := lo z za
    rw [inside_erase G hd z,if_neg dz,zero_add] at l
    have up := inside_card G (D.erase d) z
    have size := card_erase_of_mem hd
    exact all_links G (show inside G (D.erase d) z = (D.erase d).card by omega) e he
  let K := insert y A ∪ D
  have sz : K.card ≤ 11 := by
    have := card_union_le (insert y A) D
    rw [card_insert_of_notMem ya] at this
    unfold K
    omega
  have dk : D ⊆ K := fun _ t => mem_union.mpr (.inr t)
  have ak : insert y A ⊆ K := fun _ t => mem_union.mpr (.inl t)
  apply eleven_core_false G h hn n sz
  refine ⟨⟨y,ak (mem_insert_self _ _)⟩,?_⟩
  intro z hz
  rcases mem_union.mp hz with u|v
  · apply le_trans _ (inside_mono G dk z)
    rcases mem_insert.mp u with eq|za
    · subst z
      have d := inside_universal G (x := y) (S := D) (fun x hx => (all x hx).symm)
      omega
    exact lo z za
  · apply le_trans _ (inside_mono G ak z)
    have d := high z v
    unfold inside at d ⊢
    rw [sum_insert ya,if_pos (all z v).symm]
    omega

lemma cover_count {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {T A B : Finset V} (at' : A ⊆ T) (bt : B ⊆ T) (dis : Disjoint A B)
    (bi : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    twice G T = 2*across G A B := by
  have sub : B ⊆ T \ A := fun _ h =>
    mem_sdiff.mpr ⟨bt h,fun t => disjoint_left.mp dis t h⟩
  have zero : ∀ x ∈ (T \ A) \ B, inside G T x = 0 := by
    intro x hx
    obtain ⟨x',xb⟩ := mem_sdiff.mp hx
    obtain ⟨xt,xa⟩ := mem_sdiff.mp x'
    by_contra bad
    obtain ⟨y,hy,xy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
    exact (bi x xt y hy xy).elim (fun t => xa t.1) (fun t => xb t.1)
  have a : ∀ x ∈ A, inside G T x = inside G B x := by
    intro x hx
    rw [inside_split G bt x]
    have z : inside G (T \ B) x = 0 := by
      by_contra bad
      obtain ⟨y,hy,xy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
      obtain ⟨yt,yb⟩ := mem_sdiff.mp hy
      exact (bi x (at' hx) y yt xy).elim (fun t => yb t.2) (fun t => disjoint_left.mp dis hx t.1)
    rw [z,zero_add]
  have b : ∀ x ∈ B, inside G T x = inside G A x := by
    intro x hx
    rw [inside_split G at' x]
    have z : inside G (T \ A) x = 0 := by
      by_contra bad
      obtain ⟨y,hy,xy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
      obtain ⟨yt,ya⟩ := mem_sdiff.mp hy
      exact (bi x (bt hx) y yt xy).elim (fun t => disjoint_left.mp dis t.1 hx) (fun t => ya t.2)
    rw [z,zero_add]
  have s := sum_sdiff (f := inside G T) at'
  have t := sum_sdiff (f := inside G T) sub
  rw [sum_congr rfl zero,sum_const_zero,zero_add,sum_congr rfl b] at t
  rw [sum_congr rfl a,← t,cross_sum G B A] at s
  rw [twice,across,← s,two_mul]

lemma cover_edge_bound {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (lim : A.card ≤ 3) (lim' : B.card ≤ 3)
    (many : 8 ≤ across G A B) : A.card = 3 ∧ ∀ a ∈ A, 2 ≤ inside G B a := by
  have cap : ∀ x : V, inside G B x ≤ 3 := fun x => (inside_card G B x).trans lim'
  have t : (∑ x ∈ A, inside G B x) ≤ ∑ _x ∈ A, 3 := sum_le_sum fun x _ => cap x
  rw [sum_const,smul_eq_mul] at t
  unfold across at many
  refine ⟨by omega,?_⟩
  intro a ha
  have u : (∑ x ∈ A.erase a, inside G B x) ≤ ∑ _x ∈ A.erase a, 3 := sum_le_sum fun x _ => cap x
  rw [sum_const,smul_eq_mul,card_erase_of_mem ha] at u
  have := sum_erase_add A (inside G B) ha
  omega

lemma cover_two_false (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 28 ≤ Fintype.card V)
    {A B I : Finset V} {x y : V}
    (ic : I.card = 2) (ac : A.card ≤ 3) (bc : B.card ≤ 3)
    (ai : Disjoint A I) (bi : Disjoint B I) (ab : Disjoint A B)
    (xy : x ≠ y) (xa : ∀ a ∈ A, G.Adj x a) (xi : ∀ w ∈ I, G.Adj x w)
    (yb : ∀ b ∈ B, G.Adj y b) (yi : ∀ w ∈ I, G.Adj y w)
    (xb : x ∉ B) (ya : y ∉ A)
    (many : 8 ≤ across G A B)
    (wit : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → ∃ w ∈ I, G.Adj a w ∧ G.Adj b w) : False := by
  obtain ⟨an,ad⟩ := cover_edge_bound G ac bc many
  obtain ⟨bn,bd⟩ := cover_edge_bound G bc ac ((across_sym G A B) ▸ many)
  let W := I.filter (fun w => 0 < inside G A w ∧ 0 < inside G B w)
  have wi : W ⊆ I := filter_subset _ _
  have pair : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → ∃ w ∈ W, G.Adj a w ∧ G.Adj b w := by
    intro a ha b hb ab
    obtain ⟨w,hw,aw,bw⟩ := wit a ha b hb ab
    exact ⟨w,mem_filter.mpr ⟨hw,(inside_pos G).mpr ⟨a,ha,aw.symm⟩,
      (inside_pos G).mpr ⟨b,hb,bw.symm⟩⟩,aw,bw⟩
  have aw : ∀ a ∈ A, 0 < inside G W a := by
    intro a ha
    obtain ⟨b,hb,ab⟩ := (inside_pos G).mp (show 0 < inside G B a by have := ad a ha;omega)
    obtain ⟨w,hw,aw,_⟩ := pair a ha b hb ab
    exact (inside_pos G).mpr ⟨w,hw,aw⟩
  have bw : ∀ b ∈ B, 0 < inside G W b := by
    intro b hb
    obtain ⟨a,ha,ba⟩ := (inside_pos G).mp (show 0 < inside G A b by have := bd b hb;omega)
    obtain ⟨w,hw,_,bw⟩ := pair a ha b hb ba.symm
    exact (inside_pos G).mpr ⟨w,hw,bw⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨w,hw,_⟩ := (inside_pos G).mp (aw a ha)
  have wc := card_le_card wi
  have wp := card_pos.mpr (show W.Nonempty from ⟨w,hw⟩)
  have dis : Disjoint (A ∪ B) W := by
    apply disjoint_left.mpr
    intro z hz t
    exact (mem_union.mp hz).elim (fun za => disjoint_left.mp ai za (wi t))
      (fun zb => disjoint_left.mp bi zb (wi t))
  let T := (A ∪ B) ∪ W
  have yt : y ∉ T := by
    intro z
    rcases mem_union.mp z with u|v
    · exact (mem_union.mp u).elim ya (fun b => (yb y b).ne rfl)
    exact (yi y (wi v)).ne rfl
  have xt : x ∉ insert y T := by
    intro z
    rcases mem_insert.mp z with t|u
    · exact xy t
    rcases mem_union.mp u with i|j
    · exact (mem_union.mp i).elim (fun a => (xa x a).ne rfl) xb
    exact (xi x (wi j)).ne rfl
  let K := insert x (insert y T)
  have size : K.card ≤ 11 := by
    unfold K T
    rw [card_insert_of_notMem xt,card_insert_of_notMem yt,card_union_of_disjoint dis,
      card_union_of_disjoint ab]
    omega
  apply eleven_core_false G h hn n size
  refine ⟨⟨x,mem_insert_self _ _⟩,?_⟩
  intro z hz
  have d : inside G K z = (if G.Adj z x then 1 else 0) +
      ((if G.Adj z y then 1 else 0) + (inside G A z + inside G B z + inside G W z)) := by
    unfold K T inside
    rw [sum_insert xt,sum_insert yt,sum_union dis,sum_union ab]
  rw [d]
  rcases mem_insert.mp hz with eq|t
  · subst z
    have a' := inside_universal G (x := x) (S := A) (fun u hu => (xa u hu).symm)
    have w' := inside_universal G (x := x) (S := W) (fun u hu => (xi u (wi hu)).symm)
    omega
  rcases mem_insert.mp t with eq|t
  · subst z
    have b' := inside_universal G (x := y) (S := B) (fun u hu => (yb u hu).symm)
    have w' := inside_universal G (x := y) (S := W) (fun u hu => (yi u (wi hu)).symm)
    omega
  rcases mem_union.mp t with i|j
  · rcases mem_union.mp i with za|zb
    · rw [if_pos (xa z za).symm]
      have := aw z za
      have := ad z za
      omega
    · rw [if_pos (yb z zb).symm]
      have := bw z zb
      have := bd z zb
      omega
  · rw [if_pos (xi z (wi j)).symm,if_pos (yi z (wi j)).symm]
    obtain ⟨za,zb⟩ := (mem_filter.mp j).2
    omega

lemma two_covers (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 28 ≤ Fintype.card V) {H C D : Finset V} {x y : V}
    (xh : x ∉ H) (yh : y ∉ H) (xy : x ≠ y) (ch : C ⊆ H) (dh : D ⊆ H)
    (cc : C.card ≤ 5) (dc : D.card ≤ 5)
    (xc : ∀ z ∈ C, G.Adj x z) (yd : ∀ z ∈ D, G.Adj y z)
    (covC : ∀ u ∈ H, ∀ v ∈ H, G.Adj u v → u ∈ C ∨ v ∈ C)
    (covD : ∀ u ∈ H, ∀ v ∈ H, G.Adj u v → u ∈ D ∨ v ∈ D)
    (deg : ∀ z ∈ H, inside G H z ≤ 5)
    (tri : ∀ u ∈ H, ∀ v ∈ H, G.Adj u v → ∃ w ∈ H, G.Adj u w ∧ G.Adj v w)
    (many : 36 ≤ twice G H) : 4 ≤ (C ∩ D).card := by
  let I := C ∩ D
  let A := C \ I
  let B := D \ I
  let T := H \ I
  change 4 ≤ I.card
  have ic : I ⊆ C := inter_subset_left
  have id : I ⊆ D := inter_subset_right
  have ih := Subset.trans ic ch
  have ac : A.card = C.card - I.card := card_sdiff_of_subset ic
  have bc : B.card = D.card - I.card := card_sdiff_of_subset id
  have at' : A ⊆ T := fun _ t => mem_sdiff.mpr ⟨ch (mem_sdiff.mp t).1,(mem_sdiff.mp t).2⟩
  have bt : B ⊆ T := fun _ t => mem_sdiff.mpr ⟨dh (mem_sdiff.mp t).1,(mem_sdiff.mp t).2⟩
  have th : T ⊆ H := sdiff_subset
  have ab : Disjoint A B := by
    apply disjoint_left.mpr
    intro z za zb
    exact (mem_sdiff.mp za).2 (mem_inter.mpr ⟨(mem_sdiff.mp za).1,(mem_sdiff.mp zb).1⟩)
  have cross : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
    intro u hu v hv uv
    obtain ⟨uh,ui⟩ := mem_sdiff.mp hu
    obtain ⟨vh,vi⟩ := mem_sdiff.mp hv
    rcases covC u uh v vh uv with uc|vc
    · have ud : u ∉ D := fun a => ui (mem_inter.mpr ⟨uc,a⟩)
      exact .inl ⟨mem_sdiff.mpr ⟨uc,ui⟩,mem_sdiff.mpr ⟨(covD u uh v vh uv).resolve_left ud,vi⟩⟩
    · have vd : v ∉ D := fun a => vi (mem_inter.mpr ⟨vc,a⟩)
      exact .inr ⟨mem_sdiff.mpr ⟨(covD u uh v vh uv).resolve_right vd,ui⟩,mem_sdiff.mpr ⟨vc,vi⟩⟩
  have support : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → ∃ w ∈ I, G.Adj u w ∧ G.Adj v w := by
    intro u hu v hv uv
    obtain ⟨w,wh,uw,vw⟩ := tri u (th hu) v (th hv) uv
    refine ⟨w,?_,uw,vw⟩
    by_contra wi
    have wt : w ∈ T := mem_sdiff.mpr ⟨wh,wi⟩
    have no := disjoint_left.mp ab
    rcases cross u hu v hv uv with ⟨ua,vb⟩|⟨ub,va⟩
    · have wb := ((cross u hu w wt uw).resolve_right (fun t => no ua t.1)).2
      have wa := ((cross v hv w wt vw).resolve_left (fun t => no t.1 vb)).2
      exact no wa wb
    · have wa := ((cross u hu w wt uw).resolve_left (fun t => no t.1 ub)).2
      have wb := ((cross v hv w wt vw).resolve_right (fun t => no va t.1)).2
      exact no wa wb
  have splitE : twice G T + 2*across G I H = twice G H + twice G I := twice_diff G ih
  have cap : across G I H ≤ I.card*5 := by
    have s : (∑ z ∈ I, inside G H z) ≤ ∑ _z ∈ I, 5 := sum_le_sum fun z hz => deg z (ih hz)
    rw [sum_const,smul_eq_mul] at s
    exact s
  have bip := cover_count G at' bt ab cross
  by_contra! bad
  by_cases small : I.card ≤ 1
  · have point : ∀ z ∈ T, inside G T z ≤ 5*inside G I z := by
      intro z hz
      by_cases e : inside G T z = 0
      · omega
      obtain ⟨v,hv,zv⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero e)
      obtain ⟨w,hw,zw,_⟩ := support z hz v hv zv
      have i := (inside_pos G).mpr (show ∃ u ∈ I, G.Adj z u from ⟨w,hw,zw⟩)
      have := (inside_mono G th z).trans (deg z (th hz))
      omega
    have t := sum_le_sum point
    rw [← mul_sum] at t
    change twice G T ≤ 5*across G T I at t
    have l := across_diff G th I
    rw [across_sym G I T] at l
    omega
  by_cases two : I.card = 2
  · apply cover_two_false G h hn n (A := A) (B := B) two (by omega) (by omega)
      (disjoint_left.mpr fun _ u v => (mem_sdiff.mp u).2 v)
      (disjoint_left.mpr fun _ u v => (mem_sdiff.mp u).2 v) ab xy
      (fun z hz => xc z (mem_sdiff.mp hz).1) (fun z hz => xc z (ic hz))
      (fun z hz => yd z (mem_sdiff.mp hz).1) (fun z hz => yd z (id hz))
      (fun t => xh (th (bt t))) (fun t => yh (th (at' t))) (by omega)
    exact fun a ha b hb => support a (at' ha) b (bt hb)
  have three : I.card = 3 := by omega
  have up : across G A B ≤ A.card*2 := by
    have s : (∑ z ∈ A, inside G B z) ≤ ∑ _z ∈ A, 2 :=
      sum_le_sum fun z _ => (inside_card G B z).trans (by omega)
    rw [sum_const,smul_eq_mul] at s
    exact s
  have iso : ∀ z ∈ I, inside G H z ≤ 4 + inside G I z := by
    intro z hz
    have d := deg z (ih hz)
    by_cases e : inside G I z = 0
    · have sub : links G H z ⊆ A ∪ B := by
        intro v hv
        obtain ⟨vh,zv⟩ := mem_filter.mp hv
        obtain ⟨w,wh,zw,vw⟩ := tri z (ih hz) v vh zv
        have no : ∀ a, G.Adj z a → a ∉ I := by
          intro a za ai
          have := (inside_pos G).mpr (show ∃ b ∈ I, G.Adj z b from ⟨a,ai,za⟩)
          omega
        have t := cross v (mem_sdiff.mpr ⟨vh,no v zv⟩) w (mem_sdiff.mpr ⟨wh,no w zw⟩) vw
        exact mem_union.mpr (t.imp And.left And.left)
      have s := (card_le_card sub).trans (card_union_le A B)
      rw [link_card] at s
      omega
    omega
  have l := sum_le_sum iso
  rw [sum_add_distrib,sum_const,smul_eq_mul] at l
  change across G I H ≤ I.card*4 + twice G I at l
  omega

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def liveLow (U : Finset V) : Finset V :=
  (roots G U).filter (fun z => 0 < inside G (roots G U) z)

def movingRoots (J : Finset V) : Finset V :=
  (roots G J).filter (fun x => 0 < (liveLow G (J.erase x)).card)

lemma live_edge {U : Finset V} {x y : V} (hx : x ∈ roots G U) (hy : y ∈ roots G U)
    (xy : G.Adj x y) : x ∈ liveLow G U :=
  mem_filter.mpr ⟨hx,(inside_pos G).mpr ⟨y,hy,xy⟩⟩

lemma moving_edge {J : Finset V} {x y z : V} (hx : x ∈ roots G J)
    (hy : y ∈ roots G (J.erase x)) (hz : z ∈ roots G (J.erase x))
    (yz : G.Adj y z) : x ∈ movingRoots G J :=
  mem_filter.mpr ⟨hx,card_pos.mpr ⟨y,live_edge G hy hz yz⟩⟩

lemma root_covered {J : Finset V}
    (ind : ∀ x ∈ roots G J, ∀ y ∈ roots G J, ¬ G.Adj x y)
    {x z : V} (hx : x ∈ roots G J) (hz : z ∈ roots G (J.erase x))
    (nz : ¬ G.Adj x z) :
    z ∈ roots G J ∧ ∀ u ∈ roots G (J.erase x), G.Adj z u →
      G.Adj x u ∧ u ∈ roots G (J.erase z) := by
  have xj := (mem_filter.mp hx).1
  obtain ⟨zt,dz⟩ := mem_filter.mp hz
  have zj := (mem_erase.mp zt).2
  have zr : z ∈ roots G J := by
    have d := inside_erase G xj z
    rw [if_neg nz,zero_add,dz] at d
    exact mem_filter.mpr ⟨zj,d⟩
  refine ⟨zr,?_⟩
  intro u hu zu
  obtain ⟨ut,du⟩ := mem_filter.mp hu
  have uj := (mem_erase.mp ut).2
  have a := inside_erase G xj u
  have xu : G.Adj x u := by
    by_contra bad
    rw [if_neg bad,zero_add,du] at a
    exact ind z zr u (mem_filter.mpr ⟨uj,a⟩) zu
  have b := inside_erase G zj u
  rw [if_pos xu,du] at a
  rw [if_pos zu] at b
  exact ⟨xu,mem_filter.mpr ⟨mem_erase.mpr ⟨zu.ne.symm,uj⟩,by omega⟩⟩

lemma seven_moving {J : Finset V} {x : V}
    (ind : ∀ x ∈ roots G J, ∀ y ∈ roots G J, ¬ G.Adj x y)
    (hx : x ∈ movingRoots G J)
    (many : 11 ≤ (liveLow G (J.erase x)).card)
    (tri : ∀ u ∈ roots G (J.erase x), ∀ v ∈ roots G (J.erase x), G.Adj u v →
      ∃ w ∈ roots G (J.erase x), G.Adj u w ∧ G.Adj v w) :
    7 ≤ (movingRoots G J).card := by
  let P := liveLow G (J.erase x)
  let C := links G J x
  have xr := (mem_filter.mp hx).1
  have cc : C.card = 5 := (link_card G J x).trans (mem_filter.mp xr).2
  have out : x ∉ P := by
    intro a
    exact notMem_erase _ _ (mem_filter.mp (mem_filter.mp a).1).1
  have sub : P \ C ⊆ (movingRoots G J).erase x := by
    intro z hz
    obtain ⟨zp,zc⟩ := mem_sdiff.mp hz
    obtain ⟨zt,dz⟩ := mem_filter.mp zp
    obtain ⟨ne,zj⟩ := mem_erase.mp (mem_filter.mp zt).1
    have nz : ¬ G.Adj x z := fun t => zc (mem_filter.mpr ⟨zj,t⟩)
    obtain ⟨zr,switch⟩ := root_covered G ind xr zt nz
    obtain ⟨u,hu,zu⟩ := (inside_pos G).mp dz
    obtain ⟨v,hv,zv,uv⟩ := tri z zt u hu zu
    exact mem_erase.mpr ⟨ne,moving_edge G zr (switch u hu zu).2 (switch v hv zv).2 uv⟩
  have a := card_le_card sub
  rw [card_erase_of_mem hx] at a
  have b := card_sdiff_add_card_inter P C
  have d := card_le_card (show P ∩ C ⊆ C from inter_subset_right)
  change 11 ≤ P.card at many
  omega

lemma rotate_covers [Fintype V] (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 28 ≤ Fintype.card V) {J D : Finset V} {y : V}
    (ind : ∀ x ∈ roots G J, ∀ z ∈ roots G J, ¬ G.Adj x z)
    (yj : y ∉ J) (dc : D.card = 5) (yd : ∀ z ∈ D, G.Adj y z)
    (non : (movingRoots G J).Nonempty)
    (many : ∀ x ∈ movingRoots G J, 11 ≤ (liveLow G (J.erase x)).card)
    (edges : ∀ x ∈ movingRoots G J, 36 ≤ twice G (roots G (J.erase x)))
    (tri : ∀ x ∈ movingRoots G J, ∀ u ∈ roots G (J.erase x), ∀ v ∈ roots G (J.erase x),
      G.Adj u v → ∃ w ∈ roots G (J.erase x), G.Adj u w ∧ G.Adj v w)
    (cov : ∀ x ∈ movingRoots G J, x ∉ D →
      ∀ u ∈ roots G (J.erase x), ∀ v ∈ roots G (J.erase x), G.Adj u v → u ∈ D ∨ v ∈ D) :
    False := by
  obtain ⟨r,hr⟩ := non
  have count := seven_moving G ind hr (many r hr) (tri r hr)
  have yr : y ∉ movingRoots G J := fun t => yj (mem_filter.mp (mem_filter.mp t).1).1
  apply cover_roots_false G h hn n count dc yr yd
  intro x hxd
  obtain ⟨hx,xd⟩ := mem_sdiff.mp hxd
  have xr := (mem_filter.mp hx).1
  have xj := (mem_filter.mp xr).1
  let H := roots G (J.erase x)
  let C := links G H x
  let E := D ∩ H
  have ht : H ⊆ J.erase x := filter_subset _ _
  have hj := Subset.trans ht (erase_subset x J)
  have xh : x ∉ H := fun t => notMem_erase _ _ (ht t)
  have yh : y ∉ H := fun t => yj (hj t)
  have xy : x ≠ y := fun e => yj (e ▸ xj)
  have ch : C ⊆ H := filter_subset _ _
  have eh : E ⊆ H := inter_subset_right
  have cc : C.card ≤ 5 := by
    unfold C
    rw [link_card]
    exact (inside_mono G hj x).trans (mem_filter.mp xr).2.le
  have ec : E.card ≤ 5 := (card_le_card (show E ⊆ D from inter_subset_left)).trans dc.le
  have xc : ∀ z ∈ C, G.Adj x z := fun z hz => (mem_filter.mp hz).2
  have ye : ∀ z ∈ E, G.Adj y z := fun z hz => yd z (mem_inter.mp hz).1
  have coverC : ∀ u ∈ H, ∀ v ∈ H, G.Adj u v → u ∈ C ∨ v ∈ C := by
    intro u hu v hv uv
    by_cases xu : G.Adj x u
    · exact .inl (mem_filter.mpr ⟨hu,xu⟩)
    exact .inr (mem_filter.mpr ⟨hv,((root_covered G ind xr hu xu).2 v hv uv).1⟩)
  have coverE : ∀ u ∈ H, ∀ v ∈ H, G.Adj u v → u ∈ E ∨ v ∈ E := by
    intro u hu v hv uv
    exact (cov x hx xd u hu v hv uv).imp (fun t => mem_inter.mpr ⟨t,hu⟩)
      (fun t => mem_inter.mpr ⟨t,hv⟩)
  have deg : ∀ z ∈ H, inside G H z ≤ 5 :=
    fun z hz => (inside_mono G ht z).trans (mem_filter.mp hz).2.le
  have four := two_covers G h hn n xh yh xy ch eh cc ec xc ye coverC coverE deg (tri x hx) (edges x hx)
  have sub : C ∩ E ⊆ links G (D \ movingRoots G J) x := by
    intro z hz
    obtain ⟨zc,ze⟩ := mem_inter.mp hz
    have xz := xc z zc
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp ze).1,
      fun t => ind x xr z (mem_filter.mp t).1 xz⟩,xz⟩
  rw [← link_card]
  exact four.trans (card_le_card sub)

end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma rotation_end (h : Eight G) (n : 28 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {v : V} {gap : ℕ}
    (p : FirstPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2*gap)
    (jc : J.card + gap = A.card + 2) (cj : cut G J + 4 = cut G X)
    (mn : ∀ x ∈ J, 5 ≤ inside G J x)
    (ms : ∀ x ∈ roots G J, ∀ z ∈ J.erase x, 5 ≤ inside G (J.erase x) z)
    (outside : Jᶜ.Nonempty)
    (non : (movingRoots G J).Nonempty)
    (many : ∀ x ∈ movingRoots G J, 11 ≤ (liveLow G (J.erase x)).card)
    (edges : ∀ x ∈ movingRoots G J, 36 ≤ twice G (roots G (J.erase x))) : False := by
  have ind : ∀ x ∈ roots G J, ∀ y ∈ roots G J, ¬ G.Adj x y := by
    intro x hx y hy xy
    obtain ⟨yj,dy⟩ := mem_filter.mp hy
    have d := inside_erase G (mem_filter.mp hx).1 y
    rw [if_pos xy,dy] at d
    have l := ms x hx y (mem_erase.mpr ⟨xy.ne.symm,yj⟩)
    omega
  have co : Core G J := by
    obtain ⟨r,hr⟩ := non
    exact ⟨⟨r,(mem_filter.mp (mem_filter.mp hr).1).1⟩,fun x hx => le_trans (by decide) (mn x hx)⟩
  obtain ⟨y,hy,low⟩ := weak_point G (strong_weak G h hn co) outside
  have yj := mem_compl.mp hy
  have i := inside_add G h y J
  obtain ⟨D,s,dc⟩ := exists_subset_card_eq (show 5 ≤ (links G J y).card by rw [link_card];omega)
  have yd : ∀ d ∈ D, G.Adj y d := fun d hd => (mem_filter.mp (s hd)).2
  have dy : inside G D y = 5 := by
    rw [inside_universal G (x := y) (S := D) (fun d hd => (yd d hd).symm),dc]
  have cut : ∀ x ∈ roots G J, cut G (J.erase x) + 2 = cut G X := by
    intro x hx
    obtain ⟨xj,dx⟩ := mem_filter.mp hx
    have a := active_remove G h xj
    omega
  have act : ∀ x ∈ roots G J, ∀ a ∈ roots G (J.erase x), ∀ b ∈ roots G (J.erase x),
      G.Adj a b → Active G (J.erase x) a b := by
    intro x hx a ha b hb ab
    by_contra bad
    have f := (inactive_structure G h (by omega) hn p hm height (cut x hx) (ms x hx) ha hb ab bad).1
    have c := (delete_data G (mem_filter.mp hx).1).1
    omega
  apply rotate_covers G h hn n ind yj dc yd non many edges
  · intro x hx a ha b hb ab
    have xr := (mem_filter.mp hx).1
    obtain ⟨w,hw,aw,bw⟩ := active_triangle G h (by omega) hn p (cut x xr) (ms x xr)
      ha hb (act x xr a ha b hb ab)
    exact ⟨w,hw,aw.1,bw.1⟩
  · intro x hx xd a ha b hb ab
    have xr := (mem_filter.mp hx).1
    have sub : D ⊆ J.erase x := fun d hd =>
      mem_erase.mpr ⟨fun eq => xd (eq ▸ hd),(mem_filter.mp (s hd)).1⟩
    exact active_hit G h hn p (cut x xr) (ms x xr)
      (fun t => yj (mem_erase.mp t).2) sub dy ha hb (act x xr a ha b hb ab)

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

lemma live_prefix [Fintype V] {U T P : Finset V} (f : Fan G U T)
    (deg : ∀ z ∈ U, 5 ≤ inside G U z) (p : Peel G (U \ T) P)
    (cap : PeelCapacity G (U \ T) P) :
    2*P.card + 6 ≤ 2*(liveLow G U).card + 5*highCount G P U := by
  let H := P.filter (fun z => 6 ≤ inside G U z)
  let L := P \ H
  let I := L \ liveLow G U
  have hp : H ⊆ P := filter_subset _ _
  have lp : L ⊆ P := sdiff_subset
  have ip : I ⊆ P := Subset.trans sdiff_subset lp
  have pu : P ⊆ U := Subset.trans p.sub sdiff_subset
  have low : L ⊆ roots G U := by
    intro z hz
    obtain ⟨zp,zh⟩ := mem_sdiff.mp hz
    have d := deg z (pu zp)
    have ne : ¬ 6 ≤ inside G U z := fun t => zh (mem_filter.mpr ⟨zp,t⟩)
    exact mem_filter.mpr ⟨pu zp,by omega⟩
  have tr : T ⊆ roots G U := fun z hz => mem_filter.mpr ⟨f.sub hz,f.low z hz⟩
  have avoid : ∀ u ∈ I, ∀ z ∈ roots G U, ¬ G.Adj u z := by
    intro u hu z hz uz
    obtain ⟨ul,un⟩ := mem_sdiff.mp hu
    exact un (live_edge G (low ul) hz uz)
  have bound := cap I ip H hp (by
    intro u hu z hz uz
    by_contra zh
    exact avoid u hu z (low (mem_sdiff.mpr ⟨hz,zh⟩)) uz)
  have d : ∀ u ∈ I, inside G (U \ T) u = 5 := by
    intro u hu
    have a : inside G U u = 5 := (mem_filter.mp (low (mem_sdiff.mp hu).1)).2
    have z : inside G T u = 0 := by
      by_contra bad
      obtain ⟨t,ht,ut⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
      exact avoid u hu t (tr ht) ut
    rw [inside_split G f.sub u,z,add_zero] at a
    exact a
  rw [across,sum_congr rfl d,sum_const,smul_eq_mul] at bound
  have tl : T ⊆ liveLow G U := by
    intro z hz
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (T.erase z).card by
      rw [card_erase_of_mem hz,f.size];decide)
    obtain ⟨ne,yt⟩ := mem_erase.mp hy
    exact live_edge G (tr hz) (tr yt) (f.adj z hz y yt ne.symm)
  have sub : L ∩ liveLow G U ⊆ liveLow G U \ T := fun z hz =>
    mem_sdiff.mpr ⟨(mem_inter.mp hz).2,(mem_sdiff.mp (p.sub (lp (mem_inter.mp hz).1))).2⟩
  have a := card_le_card sub
  rw [card_sdiff_of_subset tl] at a
  have c := card_sdiff_add_card_inter L (liveLow G U)
  change I.card + (L ∩ liveLow G U).card = L.card at c
  have lv : L.card = P.card - H.card := card_sdiff_of_subset hp
  have b := card_le_card tl
  have m := f.size
  change 2*P.card + 6 ≤ 2*(liveLow G U).card + 5*H.card
  omega

lemma peel_two_counts [Fintype V] (h : Eight G) {U T P : Finset V} (f : Fan G U T)
    (deg : ∀ z ∈ U, 5 ≤ inside G U z) (p : Peel G (U \ T) P)
    (cap : PeelCapacity G (U \ T) P)
    (many : 2*11 + 5*highCount G P U ≤ 2*P.card+7)
    (_edge : 18 + 5*highCount G P U ≤ 2*P.card+3) :
    11 ≤ (liveLow G U).card ∧ 36 ≤ twice G (roots G U) := by
  have l := live_prefix G f deg p cap
  have d := peel_density G h (Trimming.done U) f f.sub p
  have pu : P ⊆ U := Subset.trans p.sub sdiff_subset
  rw [inter_eq_left.mpr pu] at d
  obtain ⟨S,sub,_,e⟩ := high_delete G f deg p.sub
  have m := twice_mono G sub
  omega

end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma exchange_triangle (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U T : Finset V} {v r z a : V} (p : FirstPivot G X v)
    (hm : Densest G A) (height : cut G X = cut G A + 2)
    (f : Fan G U T) (uc : U.card = A.card) (du : ∀ x ∈ U, 5 ≤ inside G U x)
    (hr : r ∈ (Uᶜ ∪ T)ᶜ) (low : inside G (Uᶜ ∪ T)ᶜ r ≤ 3)
    (rt : inside G T r = 2) (zt : z ∈ T) (rz : ¬ G.Adj r z)
    (aw : a ∈ Uᶜ ∪ T) (at' : a ∉ T) (da : inside G (Uᶜ ∪ T) a = 5)
    (za : G.Adj z a) (ra : ¬ G.Adj r a) :
    Fan G U (insert r (T.erase z)) ∧ a ∈ Uᶜ ∪ insert r (T.erase z) ∧
    inside G (Uᶜ ∪ insert r (T.erase z)) a = 4 := by
  have ru : r ∈ U := by
    by_contra bad
    exact mem_compl.mp hr (mem_union.mpr (.inl (mem_compl.mpr bad)))
  have rn : r ∉ T := fun t => mem_compl.mp hr (mem_union.mpr (.inr t))
  have dr : inside G U r = 5 := by
    have eq : (Uᶜ ∪ T)ᶜ = U \ T := by ext; simp
    rw [eq] at low
    have l := du r ru
    have d := inside_split G f.sub r
    omega
  have re : r ∉ T.erase z := fun t => rn (mem_erase.mp t).2
  have join : ∀ x ∈ T.erase z, G.Adj r x := by
    apply all_links
    have e := inside_erase G zt r
    rw [if_neg (show ¬ G.Adj z r from fun t => rz t.symm),zero_add,rt] at e
    rw [card_erase_of_mem zt,f.size,e.symm]
  let S := insert r (T.erase z)
  have sub : S ⊆ roots G U := by
    intro x hx
    rcases mem_insert.mp hx with eq|t
    · exact eq.symm ▸ (show r ∈ roots G U from mem_filter.mpr ⟨ru,dr⟩)
    have xt := (mem_erase.mp t).2
    exact mem_filter.mpr ⟨f.sub xt,f.low x xt⟩
  have adj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y := by
    intro x hx y hy ne
    rcases mem_insert.mp hx with eq|xt
    · subst x
      exact join y ((mem_insert.mp hy).resolve_left ne.symm)
    rcases mem_insert.mp hy with eq|yt
    · subst y
      exact (join x xt).symm
    exact f.adj x (mem_erase.mp xt).2 y (mem_erase.mp yt).2 ne
  have cu := (fan_height G h p f).2
  have fan : Fan G U S := by
    refine ⟨Subset.trans sub (filter_subset _ _),?_,adj,
      fun x hx => (mem_filter.mp (sub hx)).2,?_⟩
    · unfold S
      rw [card_insert_of_notMem re,card_erase_of_mem zt,f.size]
    · intro x hx y hy ne
      exact (all_active G h n hn (gap := 1) p hm height cu (by omega) du
        (sub hx) (sub hy) (adj x hx y hy ne)).2
  have out : a ∈ Uᶜ := (mem_union.mp aw).resolve_right at'
  refine ⟨fan,mem_union.mpr (.inl out),?_⟩
  have eq : Uᶜ ∪ insert r (T.erase z) = insert r ((Uᶜ ∪ T).erase z) := by
    ext x
    have zu := f.sub zt
    simp only [mem_union,mem_insert,mem_erase,mem_compl]
    by_cases xz : x = z
    · subst x; simp [zu]
    tauto
  have rw' : r ∉ (Uᶜ ∪ T).erase z := fun t => mem_compl.mp hr (mem_erase.mp t).2
  have zw : z ∈ Uᶜ ∪ T := mem_union.mpr (.inr zt)
  have d := inside_erase G zw a
  rw [da,if_pos za] at d
  have e : inside G ((Uᶜ ∪ T).erase z) a = 4 := by omega
  rw [eq,inside,sum_insert rw',if_neg (show ¬ G.Adj a r from fun t => ra t.symm),zero_add]
  exact e

lemma walk_star {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {x : V} {P : Finset V} (adj : ∀ y ∈ P, G.Adj x y) :
    WalkSet G (insert x P) := by
  induction P using Finset.induction_on with
  | empty =>
    apply WalkSet.step WalkSet.empty (notMem_empty x)
    rw [card_insert_of_notMem (notMem_empty x),card_empty]
    omega
  | @insert y Q fresh ih =>
    have all : ∀ z ∈ Q, G.Adj x z := fun z hz => adj z (mem_insert_of_mem hz)
    have xy := adj y (mem_insert_self _ _)
    have out : y ∉ insert x Q := fun t => (mem_insert.mp t).elim xy.ne.symm fresh
    have eq : insert x (insert y Q) = insert y (insert x Q) := by ext; simp [or_left_comm]
    rw [eq]
    apply WalkSet.step (ih all) out
    rw [← eq,card_insert_of_notMem (show x ∉ insert y Q from fun t => (adj x t).ne rfl),
      twice_insert G (show x ∉ insert y Q from fun t => (adj x t).ne rfl)]
    have d := inside_universal G (S := insert y Q) (x := x) (fun z hz => (adj z hz).symm)
    omega

lemma forest_limits {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V}
    (forest : ∀ P ⊆ D, WalkSet G P → P.Nonempty → P.card ≤ 4 ∧ twice G P < 2*P.card) :
    (∀ x ∈ D, inside G D x ≤ 3) ∧
    (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, G.Adj x y → G.Adj x z → ¬ G.Adj y z) := by
  have aux : ∀ x ∈ D, inside G D x ≤ 3 ∧ twice G (links G D x) = 0 := by
    intro x hx
    let P := links G D x
    have all : ∀ z ∈ P, G.Adj x z := fun z hz => (mem_filter.mp hz).2
    have xp : x ∉ P := fun t => (all x t).ne rfl
    have sub : P ⊆ D := filter_subset _ _
    obtain ⟨a,b⟩ := forest _ (insert_subset hx sub) (walk_star G all) ⟨x,mem_insert_self _ _⟩
    rw [card_insert_of_notMem xp] at a b
    rw [twice_insert G xp,inside_universal G (S := P) (x := x) (fun z hz => (all z hz).symm)] at b
    have c : P.card = inside G D x := link_card G D x
    obtain ⟨k,hk⟩ := twice_even G P
    change inside G D x ≤ 3 ∧ twice G P = 0
    omega
  refine ⟨fun x hx => (aux x hx).1,?_⟩
  intro x hx y hy z hz xy xz yz
  have e := (aux x hx).2
  have yp : y ∈ links G D x := mem_filter.mpr ⟨hy,xy⟩
  have zp : z ∈ links G D x := mem_filter.mpr ⟨hz,xz⟩
  have d := (inside_pos G).mpr (show ∃ w ∈ links G D x, G.Adj y w from ⟨z,zp,yz⟩)
  have s := sum_erase_add (links G D x) (inside G (links G D x)) yp
  unfold twice at e
  omega

lemma forest_cover_lower {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {D A : Finset V}
    (ad : A ⊆ D) (deg : ∀ z ∈ D, inside G D z ≤ 3)
    (cov : ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → x ∈ A ∨ y ∈ A)
    (many : 14 ≤ twice G D) : 3 ≤ A.card := by
  have z : twice G (D \ A) = 0 := by
    apply sum_eq_zero
    intro x hx
    by_contra bad
    obtain ⟨y,hy,xy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
    obtain ⟨xd,xa⟩ := mem_sdiff.mp hx
    obtain ⟨yd,ya⟩ := mem_sdiff.mp hy
    exact (cov x xd y yd xy).elim xa ya
  have a := twice_diff G ad
  have t : (∑ x ∈ A, inside G D x) ≤ ∑ _x ∈ A, 3 := sum_le_sum fun x hx => deg x (ad hx)
  rw [sum_const,smul_eq_mul] at t
  change across G A D ≤ A.card*3 at t
  omega

lemma forest_live {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V} {r : ℕ} (ok : r = 3 ∨ r = 4)
    (forest : ∀ P ⊆ D, WalkSet G P → P.Nonempty → P.card ≤ r ∧ twice G P < 2*P.card)
    (many : 2*r+8 ≤ twice G D) :
    11 ≤ (D.filter (fun z => 0 < inside G D z)).card := by
  let L := D.filter (fun z => 0 < inside G D z)
  have ld : L ⊆ D := filter_subset _ _
  have no : ∀ z ∈ D \ L, inside G D z = 0 := by
    intro z hz
    obtain ⟨zd,zl⟩ := mem_sdiff.mp hz
    exact Nat.eq_zero_of_not_pos (fun t => zl (mem_filter.mpr ⟨zd,t⟩))
  have z : twice G (D \ L) = 0 := by
    apply sum_eq_zero
    intro x hx
    exact Nat.eq_zero_of_le_zero (le_trans (inside_mono G sdiff_subset x) (no x hx).le)
  have e := walk_split G ld (fun x hx =>
    Nat.eq_zero_of_le_zero (le_trans (inside_mono G ld x) (no x hx).le))
  have t := walk_forest G (S := L) (r := r) (fun P pl => forest P (Subset.trans pl ld))
  change 11 ≤ L.card
  rcases ok with e|e
  · have := t.2.2.2.1 e;omega
  · have := t.2.2.2.2 e;omega

lemma forest_cap_small {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {L M D : Finset V} (ml : M ⊆ L) (mc : M.card ≤ 5)
    (cover : ∀ x ∈ L, ∀ y ∈ L, G.Adj x y → x ∈ M ∨ y ∈ M)
    (deg : ∀ z ∈ L, inside G L z ≤ 5)
    (tri : ∀ x ∈ L, ∀ y ∈ L, G.Adj x y → ∃ z ∈ L, G.Adj x z ∧ G.Adj y z)
    (dl : D ⊆ L) {r : ℕ} (ok : r = 3 ∨ r = 4)
    (forest : ∀ P ⊆ D, WalkSet G P → P.Nonempty → P.card ≤ r ∧ twice G P < 2*P.card) :
    twice G D ≤ 2*r+6 := by
  by_contra! bad
  obtain ⟨k,hk⟩ := twice_even G D
  have many : 14 ≤ twice G D := by omega
  have f4 : ∀ P ⊆ D, WalkSet G P → P.Nonempty → P.card ≤ 4 ∧ twice G P < 2*P.card := by
    intro P ps g ne
    obtain ⟨c,e⟩ := forest P ps g ne
    exact ⟨by omega,e⟩
  obtain ⟨max,free⟩ := forest_limits G f4
  let A := M ∩ D
  let V' := D.filter (fun z => 0 < inside G D z)
  let E := M \ D
  have vd : V' ⊆ D := filter_subset _ _
  have ad : A ⊆ D := inter_subset_right
  have el : E ⊆ L := Subset.trans sdiff_subset ml
  have vc : 11 ≤ V'.card := forest_live G ok forest (by omega)
  have ec : E.card + A.card = M.card := card_sdiff_add_card_inter M D
  have cv : ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → x ∈ A ∨ y ∈ A := by
    intro x hx y hy xy
    exact (cover x (dl hx) y (dl hy) xy).imp
      (fun t => mem_inter.mpr ⟨t,hx⟩) (fun t => mem_inter.mpr ⟨t,hy⟩)
  have ac := forest_cover_lower G ad max cv many
  have pay : ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → x ∉ A →
      0 < inside G E x ∧ 0 < inside G E y := by
    intro x hx y hy xy xa
    obtain ⟨z,hz,xz,yz⟩ := tri x (dl hx) y (dl hy) xy
    have zd : z ∉ D := fun t => free x hx y hy z t xy xz yz
    have xm : x ∉ M := fun t => xa (mem_inter.mpr ⟨t,hx⟩)
    have zm := (cover x (dl hx) z hz xz).resolve_left xm
    have ze : z ∈ E := mem_sdiff.mpr ⟨zm,zd⟩
    exact ⟨(inside_pos G).mpr ⟨z,ze,xz⟩,(inside_pos G).mpr ⟨z,ze,yz⟩⟩
  have ext : ∀ x ∈ V' \ A, 0 < inside G E x := by
    intro x hx
    obtain ⟨xv,xa⟩ := mem_sdiff.mp hx
    obtain ⟨xd,pos⟩ := mem_filter.mp xv
    obtain ⟨y,yd,xy⟩ := (inside_pos G).mp pos
    exact (pay x xd y yd xy xa).1
  have bound : ∀ S ⊆ V', (∀ x ∈ S, 0 < inside G E x) → S.card ≤ E.card * 5 := by
    intro S sv all
    have low : (∑ _x ∈ S, 1) ≤ ∑ x ∈ S, inside G E x := sum_le_sum fun x hx => all x hx
    have high : (∑ x ∈ E, inside G S x) ≤ ∑ _x ∈ E, 5 :=
      sum_le_sum fun x hx => (inside_mono G (Subset.trans sv (Subset.trans vd dl)) x).trans
        (deg x (el hx))
    rw [sum_const,smul_eq_mul,mul_one,cross_sum] at low
    rw [sum_const,smul_eq_mul] at high
    exact low.trans high
  have outside := bound (V' \ A) sdiff_subset ext
  have count := card_sdiff_add_card_inter V' A
  have ct := card_le_card (show V' ∩ A ⊆ A from inter_subset_right)
  have three : A.card = 3 := by omega
  have full : ∀ x ∈ V', 0 < inside G E x := by
    intro x hx
    by_cases xa : x ∈ A
    · by_contra no
      have small : ∀ u ∈ D, ∀ v ∈ D, G.Adj u v → u ∈ A.erase x ∨ v ∈ A.erase x := by
        intro u hu v hv uv
        by_cases ux : u = x
        · subst u
          have va : v ∈ A := by
            by_contra miss
            exact no (pay v hv x hu uv.symm miss).2
          exact .inr (mem_erase.mpr ⟨uv.ne.symm,va⟩)
        by_cases vx : v = x
        · subst v
          have ua : u ∈ A := by
            by_contra miss
            exact no (pay u hu x hv uv miss).2
          exact .inl (mem_erase.mpr ⟨ux,ua⟩)
        exact (cv u hu v hv uv).imp (fun t => mem_erase.mpr ⟨ux,t⟩)
          (fun t => mem_erase.mpr ⟨vx,t⟩)
      have l := forest_cover_lower G (Subset.trans (erase_subset x A) ad) max small many
      rw [card_erase_of_mem xa,three] at l
      omega
    exact ext x (mem_sdiff.mpr ⟨hx,xa⟩)
  have := bound V' Subset.rfl full
  omega

lemma tree_exchange (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A W : Finset V} {v : V}
    (p : FirstPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2)
    (st : Strong G W) (cw : cut G W + 2 = cut G X)
    {r : V} (rw' : r ∉ W) {M S P : Finset V} (mw : M ⊆ W)
    (dr : inside G M r = 5) (sw : S ⊆ roots G W) (sm : Disjoint S M)
    (ps : P ⊆ S) (walk : WalkSet G P)
    (away : ∀ x ∈ S \ P, inside G P x = 0)
    (full : W.card + 1 = P.card + A.card ∨
      (W.card = P.card + A.card ∧ 2*P.card ≤ twice G P)) :
    ∃ Z : Finset V, Z.card = A.card ∧ cut G Z = cut G A ∧
      (∀ x ∈ Z, 5 ≤ inside G Z x) ∧ S \ P ⊆ roots G Z := by
  let D := W \ P
  have pw : P ⊆ W := Subset.trans (Subset.trans ps sw) (filter_subset _ _)
  have low : ∀ x ∈ P, inside G W x = 5 := fun _ hx => (mem_filter.mp (sw (ps hx))).2
  have md : M ⊆ D := fun _ a => mem_sdiff.mpr ⟨mw a,fun b => disjoint_left.mp sm (ps b) a⟩
  have mark := inside_mono G md r
  obtain ⟨s,c⟩ := walk_strong G h n hn p.1 st cw rw' pw low (by rw [dr] at mark; exact mark) walk
  have sd : S \ P ⊆ roots G D := by
    intro x hx
    obtain ⟨xw,xd⟩ := mem_filter.mp (sw (mem_sdiff.mp hx).1)
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨xw,(mem_sdiff.mp hx).2⟩,?_⟩
    rw [inside_split G pw,away _ hx,add_zero] at xd
    exact xd
  have size : D.card = W.card-P.card := card_sdiff_of_subset pw
  have a := degree_count G h A
  have pc := card_le_card pw
  change Strong G D at s
  change cut G D ≤ cut G X at c
  rcases full with tree|⟨cyc,edges⟩
  · have rd : r ∉ D := fun b => rw' (mem_sdiff.mp b).1
    let Z := insert r D
    have zc : Z.card = A.card := by unfold Z;rw [card_insert_of_notMem rd];omega
    have ze : Z.erase r = D := erase_insert rd
    have zr : r ∈ Z := mem_insert_self _ _
    have e := erase_degree G h zr
    have i := inside_erase G zr r
    rw [ze] at e i
    simp at i
    have ub := hm _ zc
    have b := degree_count G h Z
    have cz : cut G Z = cut G A := by omega
    have sy := strong_mono G s (show D ⊆ Z from subset_insert _ _)
    have dg := (strong_optimal G h n hn p.1 hm height sy zc.le cz).2
    refine ⟨Z,zc,cz,dg,?_⟩
    intro x hx
    obtain ⟨xd,dx⟩ := mem_filter.mp (sd hx)
    have xm : x ∉ M := fun t => disjoint_left.mp sm (mem_sdiff.mp hx).1 t
    have xz := subset_insert r D xd
    refine mem_filter.mpr ⟨xz,?_⟩
    have x' := inside_erase G zr x
    rw [ze,dx] at x'
    have ir := inside_split G md r
    have ie := inside_pos G (S := D \ M) (x := r)
    split at x'
    · rename_i rx
      have := ie.mpr ⟨x,mem_sdiff.mpr ⟨xd,xm⟩,rx⟩
      omega
    · omega
  · have dc : D.card = A.card := by omega
    have e := low_drop G h pw low
    change cut G D + _ = _ at e
    have b := degree_count G h D
    have ub := hm _ dc
    have cd : cut G D = cut G A := by omega
    exact ⟨D,dc,cd,(strong_optimal G h n hn p.1 hm height s dc.le cd).2,sd⟩

lemma optimal_forest (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A Z : Finset V} {v : V} (p : FirstPivot G X v)
    (hm : Densest G A) (height : cut G X = cut G A + 2)
    (ord : A.card = (Fintype.card V + 1)/2)
    (cz : cut G Z = cut G A) (zc : Z.card = A.card)
    (deg : ∀ x ∈ Z, 5 ≤ inside G Z x) 
    {D : Finset V} (dl : D ⊆ roots G Z) {t : ℕ} (ok : t = 3 ∨ t = 4)
    (forest : ∀ P ⊆ D, WalkSet G P → P.Nonempty → P.card ≤ t ∧ twice G P < 2*P.card) :
    twice G D ≤ 2*t+6 := by
  have core : Core G Z := ⟨card_pos.mp (by omega),fun x hx => le_trans (by decide) (deg x hx)⟩
  have w := strong_weak G h hn core
  obtain ⟨r,hr,dr⟩ := weak_point G w (card_pos.mp (by rw [card_compl];omega))
  have sz : 5 ≤ (links G Z r).card := by
    rw [link_card]
    have := inside_add G h r Z
    omega
  obtain ⟨M,ms,mc⟩ := exists_subset_card_eq sz
  have mz : M ⊆ Z := Subset.trans ms (filter_subset _ _)
  have mark : inside G M r = 5 :=
    (inside_universal G (fun _ hw => (mem_filter.mp (ms hw)).2.symm)).trans mc
  have cz' : cut G Z + 2 = cut G X := by omega
  apply forest_cap_small G (L:=roots G Z) (M:=M ∩ roots G Z) inter_subset_right
    ((card_le_card inter_subset_left).trans mc.le) _ _ _ dl ok forest
  · intro x hx y hy xy
    have a := (all_active G h n hn p hm (gap:=1) (by omega) cz' (by omega) deg hx hy xy).1
    rcases active_hit G h hn p cz' deg (mem_compl.mp hr) mz mark hx hy a with t|t
    · exact .inl (mem_inter.mpr ⟨t,hx⟩)
    · exact .inr (mem_inter.mpr ⟨t,hy⟩)
  · intro x hx
    exact (inside_mono G (show roots G Z ⊆ Z from filter_subset _ _) x).trans
      (mem_filter.mp hx).2.le
  · intro x hx y hy xy
    have a := (all_active G h n hn p hm (gap:=1) (by omega) cz' (by omega) deg hx hy xy).1
    obtain ⟨z,hz,xz,yz⟩ := active_triangle G h n hn p cz' deg hx hy a
    exact ⟨z,hz,xz.1,yz.1⟩

lemma walk_residual {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S P : Finset V} {t : ℕ} (ok : t = 3 ∨ t = 4)
    (bound : ∀ A ⊆ S, WalkSet G A → A.card ≤ t ∧
      (A.Nonempty → 2*A.card ≤ twice G A → A.card ≤ t-1))
    (ps : P ⊆ S) (walk : WalkSet G P)
    (full : P.card = t ∨ (P.card+1 = t ∧ 2*P.card ≤ twice G P)) :
    twice G P ≤ 2*(t-1) ∧ (∀ x ∈ S \ P, inside G P x = 0) ∧
    (∀ Q ⊆ S \ P, WalkSet G Q → Q.Nonempty → Q.card ≤ t ∧ twice G Q < 2*Q.card) := by
  have ne : P.Nonempty := card_pos.mp (by omega)
  have e := bound P ps walk
  have l : 2*P.card ≤ twice G P + 2 := by
    cases walk with
    | empty => simp
    | step _ _ a => exact a
  refine ⟨?_,?_,?_⟩
  · have c := twice_cap G P
    obtain ⟨k,hk⟩ := twice_even G P
    have := e.2 ne
    rcases (show P.card = 2 ∨ P.card = 3 ∨ P.card = 4 by omega) with r|r|r <;>
      rw [r] at c <;> omega
  · intro x hx
    obtain ⟨xs,xp⟩ := mem_sdiff.mp hx
    by_contra bad
    have ext : WalkSet G (insert x P) := by
      apply WalkSet.step walk xp
      rw [card_insert_of_notMem xp,twice_insert G xp]
      omega
    obtain ⟨a,b⟩ := bound _ (insert_subset xs ps) ext
    have c := b ⟨x,mem_insert_self _ _⟩
    rw [card_insert_of_notMem xp,twice_insert G xp] at c
    rw [card_insert_of_notMem xp] at a
    omega
  · intro Q qs q qn
    have sub : Q ⊆ S := Subset.trans qs sdiff_subset
    refine ⟨(bound Q sub q).1,?_⟩
    by_contra! bad
    have dis : Disjoint Q P := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (qs a)).2 b
    have a := (bound _ (union_subset sub ps) (walk_append G q bad walk dis)).1
    rw [card_union_of_disjoint dis] at a
    have tiny := twice_cap G Q
    have := card_pos.mpr qn
    have qc : Q.card = 1 := by omega
    rw [qc] at tiny
    omega

lemma forest_bound (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A W : Finset V} {v : V}
    (p : FirstPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2)
    (ord : A.card = (Fintype.card V + 1)/2)
    (st : Strong G W) (cw : cut G W + 2 = cut G X)
    {r : V} (rw' : r ∉ W) {M S : Finset V} (mw : M ⊆ W)
    (dr : inside G M r = 5) (sw : S ⊆ roots G W) (sm : Disjoint S M)
    {t : ℕ} (ok : t = 3 ∨ t = 4) (size : W.card + 1 = A.card+t)
    (many : 4*t+4 < twice G S) :
    ∀ Q ⊆ S, WalkSet G Q → Q.Nonempty → Q.card ≤ t-1 ∧ twice G Q < 2*Q.card := by
  have mark : 5 ≤ inside G (W \ S) r := by
    rw [← dr]
    exact inside_mono G (fun _ a => mem_sdiff.mpr ⟨mw a,fun b => disjoint_left.mp sm b a⟩) _
  have bound := walk_bound G h n hn p.1 hm (gap:=1) (by omega) st cw rw'
    (Subset.trans sw (filter_subset _ _)) (fun _ a => (mem_filter.mp (sw a)).2) mark
  rw [show W.card + 1 - A.card = t by omega] at bound
  intro Q qs q ne
  by_contra bad
  have c := bound Q qs q
  have u := c.2 ne
  have e : Q.card = t ∨ (Q.card+1 = t ∧ 2*Q.card ≤ twice G Q) := by
    have b := twice_cap G Q
    have pos := card_pos.mpr ne
    by_cases eq : Q.card = 1
    · rw [eq] at b;omega
    by_cases eq : Q.card = 2
    · rw [eq] at b;omega
    omega
  obtain ⟨lo,away,forest⟩ := walk_residual G ok bound qs q e
  obtain ⟨Z,zc,cz,dz,sz⟩ := tree_exchange G h n hn p hm height st cw rw' mw dr sw sm qs q away
    (by omega)
  have z := optimal_forest G h n hn p hm height ord cz zc dz sz ok forest
  have a := walk_split G qs away
  omega

lemma high_delete_with
    {D T W : Finset V} (f : Fan G W T) (dw : ∀ x ∈ W, 5 ≤ inside G W x)
    (sub : D ⊆ W \ T) :
    ∃ S ⊆ roots G W, T ⊆ S ∧ S.card + highCount G D W = D.card+3 ∧
      twice G (D ∪ T) + 10*D.card ≤
        twice G S + 2*across G D W + 10*highCount G D W := by
  let H := D.filter (fun x => 6 ≤ inside G W x)
  have hd : H ⊆ D := filter_subset _ _
  have dt : Disjoint D T := disjoint_left.mpr fun _ a => (mem_sdiff.mp (sub a)).2
  have du : D ∪ T ⊆ W := union_subset (Subset.trans sub sdiff_subset) f.sub
  have hu : H ⊆ D ∪ T := Subset.trans hd subset_union_left
  have low : ∀ x ∈ D \ H, inside G W x = 5 := by
    intro x hx
    obtain ⟨xd,xn⟩ := mem_sdiff.mp hx
    have a := dw _ (mem_sdiff.mp (sub xd)).1
    have b : ¬ 6 ≤ inside G W x := fun h => xn (mem_filter.mpr ⟨xd,h⟩)
    omega
  refine ⟨(D ∪ T) \ H,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨u,nh⟩ := mem_sdiff.mp hx
    refine mem_filter.mpr ⟨du u,?_⟩
    exact (mem_union.mp u).elim (fun xd => low _ (mem_sdiff.mpr ⟨xd,nh⟩)) (f.low x)
  · exact fun _ hx => mem_sdiff.mpr ⟨mem_union.mpr (.inr hx),fun h => disjoint_left.mp dt (hd h) hx⟩
  · change _ + H.card = _
    rw [card_sdiff_of_subset hu, Nat.sub_add_cancel (card_le_card hu),card_union_of_disjoint dt,f.size]
  · have e := twice_diff G hu
    have le : across G H (D ∪ T) ≤ across G H W := sum_le_sum fun x _ => inside_mono G du x
    have eq := across_diff G hd W
    rw [across_sym G W D,across_sym G W H,across_sym G W (D \ H)] at eq
    have k : across G (D \ H) W = (D.card-H.card)*5 := by
      unfold across
      rw [sum_congr rfl low,sum_const,smul_eq_mul,card_sdiff_of_subset hd]
    have := card_le_card hd
    unfold highCount
    change _ ≤ _ + 10 * H.card
    omega

lemma dense_unmarked (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A W : Finset V} {v : V}
    (p : FirstPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2)
    (ord : A.card = (Fintype.card V + 1)/2)
    (st : Strong G W) (cw : cut G W + 2 = cut G X)
    {r : V} (rw' : r ∉ W) {M S : Finset V} (mw : M ⊆ W)
    (dr : inside G M r = 5) (mc : M.card = 5) (em : 2 ≤ twice G M)
    (sw : S ⊆ roots G W)
    {t : ℕ} (ok : t = 3 ∨ t = 4) (size : W.card + 1 = A.card+t)
    (many : t+18 ≤ S.card) (dense : 4*S.card ≤ twice G S + 18) :
    t = 4 ∧ S.card = 22 ∧ twice G M = 2 ∧ M ⊆ S ∧
      ∀ z ∈ S \ M, 0 < inside G (S \ M) z := by
  let I := S ∩ M
  let D := S \ M
  have im : I ⊆ M := inter_subset_right
  have is' : I ⊆ S := inter_subset_left
  have ds : D ⊆ S := sdiff_subset
  have sm : Disjoint D M := disjoint_left.mpr fun _ a => (mem_sdiff.mp a).2
  have max := card_le_card im
  have eq : S \ I = D := by ext;simp [I,D]
  have dc : D.card + I.card = S.card := card_sdiff_add_card_inter _ _
  have cost : across G I S ≤ I.card*5 := by
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    exact fun x hx => (inside_mono G (Subset.trans sw (filter_subset _ _)) x).trans
      (mem_filter.mp (sw (is' hx))).2.le
  have edge := twice_diff G is'
  rw [eq] at edge
  have cover : I.card = 5 → I = M := fun a => eq_of_subset_of_card_le im (by omega)
  have lower : I.card = 5 → 2 ≤ twice G I := fun a => (cover a).symm ▸ em
  have count : 4*t+4 < twice G D := by omega
  have forest := forest_bound G h n hn p hm height ord st cw rw' mw dr
    (Subset.trans ds sw) sm ok size count
  obtain ⟨_,_,e2,e3,_⟩ := walk_forest G forest
  obtain ⟨k,hk⟩ := twice_even G D
  have t4 : t = 4 := by omega
  have cap := e3 (by omega)
  have sz : I.card = 5 := by omega
  have i := cover sz
  have m : M ⊆ S := i ▸ is'
  rw [i] at edge cost
  refine ⟨t4,by omega,by omega,m,?_⟩
  intro z hz
  change z ∈ D at hz
  change 0 < inside G D z
  by_contra! bad
  have shrunk := (walk_forest G (S:=D.erase z) (r:=3) (by
    intro P ps w ne
    have a := forest P (Subset.trans ps (erase_subset _ _)) w ne
    exact ⟨by omega,a.2⟩)).2.2.2.1 rfl
  have co := delete_data G hz
  omega

lemma all_pins (h : Eight G) {T Z : Finset V} (f : Fan G Z T)
    (w : Weak G Zᶜ) (meet : ∀ x ∈ Zᶜ, inside G Zᶜ x ≤ 3 → 2 ≤ inside G T x) :
    ∃ r ∈ Zᶜ, inside G Zᶜ r ≤ 3 ∧ ∃ M ⊆ Z, M.card = 5 ∧ inside G M r = 5 ∧
      2 ≤ twice G M ∧ links G T r ⊆ M := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by rw [f.size];decide)
  have ne : Zᶜ.Nonempty := by
    have := inside_add G h a Z
    have := f.low a ha
    have := inside_card G Zᶜ a
    exact card_pos.mp (by omega)
  obtain ⟨r,hr,dr⟩ := weak_point G w ne
  have tr : 2 ≤ (links G T r).card := by rw [link_card]; exact meet _ hr (by omega)
  have sz : 5 ≤ (links G Z r).card := by
    rw [link_card]
    have := inside_add G h r Z
    omega
  have sub : links G T r ⊆ links G Z r := filter_subset_filter _ f.sub
  obtain ⟨M,pm,mz,mc⟩ := exists_subsuperset_card_eq sub
    (by rw [link_card];have := inside_card G T r;have := f.size;omega) sz
  refine ⟨r,hr,by omega,M,Subset.trans mz (filter_subset _ _),mc,
    (inside_universal G (fun _ hw => (mem_filter.mp (mz hw)).2.symm)).trans mc,?_,pm⟩
  obtain ⟨x,hx,y,hy,yx⟩ := two_in tr
  have xy := f.adj _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 yx.symm
  have pos := (inside_pos G).mpr (show ∃ y ∈ M, G.Adj x y from ⟨y,pm hy,xy⟩)
  have s := sum_erase_add M (inside G M) (pm hx)
  obtain ⟨k,hk⟩ := twice_even G M
  unfold twice at hk ⊢
  omega

lemma swap_marked (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U T : Finset V} {v r : V} (p : FirstPivot G X v)
    (hm : Densest G A) (height : cut G X = cut G A + 2)
    (f : Fan G U T) (uc : U.card = A.card) (du : ∀ x ∈ U, 5 ≤ inside G U x)
    (hr : r ∈ (Uᶜ ∪ T)ᶜ) (low : inside G (Uᶜ ∪ T)ᶜ r ≤ 3)
    (meet : 2 ≤ inside G T r) {M S : Finset V}
    (mark : links G T r ⊆ M) (em : twice G M = 2) (dm : inside G M r = 5)
    (mw : M ⊆ Uᶜ ∪ T) (ts : T ⊆ S) (sw : S ⊆ roots G (Uᶜ ∪ T))
    (no : ∀ z ∈ S \ M, 0 < inside G (S \ M) z) :
    ∃ T', Fan G U T' ∧ ∃ a ∈ Uᶜ ∪ T', inside G (Uᶜ ∪ T') a = 4 := by
  have rev := fan_reverse G h hn f
  have et := (fan_contacts G f (empty_subset _)).1
  have out : ¬ T ⊆ M := fun sub => by have := twice_mono G sub;omega
  obtain ⟨z,zt,zm⟩ := not_subset.mp out
  have rz : ¬ G.Adj r z := fun a => zm (mark (mem_filter.mpr ⟨zt,a⟩))
  have rt : inside G T r = 2 := by
    have a := inside_card G T r
    have b := f.size
    have d : inside G T r ≠ T.card := fun t => rz (all_links G t z zt)
    omega
  have tn : ∀ y ∈ T, y ≠ z → y ∈ M := by
    have c := inside_erase G zt r
    rw [if_neg (fun a => rz a.symm)] at c
    have e : inside G (T.erase z) r = (T.erase z).card := by
      rw [card_erase_of_mem zt,f.size];omega
    exact fun y yt yz => mark (mem_filter.mpr ⟨yt,all_links G e _ (mem_erase.mpr ⟨yz,yt⟩)⟩)
  obtain ⟨a,ha,za⟩ := (inside_pos G).mp (no _ (mem_sdiff.mpr ⟨ts zt,zm⟩))
  obtain ⟨aw,da⟩ := mem_filter.mp (sw (mem_sdiff.mp ha).1)
  have am := (mem_sdiff.mp ha).2
  have at' : a ∉ T := fun y => am (tn a y za.ne.symm)
  have ra : ¬ G.Adj r a := by
    intro edge
    have ru : r ∈ U := by
      by_contra bad
      exact mem_compl.mp hr (mem_union.mpr (.inl (mem_compl.mpr bad)))
    have deg := du r ru
    have b := inside_add G h r U
    have d := inside_split G rev.sub r
    rw [show (Uᶜ ∪ T) \ T = Uᶜ by ext y;have : y ∈ T → y ∈ U := fun o => f.sub o;simp;tauto] at d
    have e := inside_split G mw r
    have c := (inside_pos G).mpr (show ∃ y ∈ (Uᶜ ∪ T) \ M, G.Adj r y from
      ⟨a,mem_sdiff.mpr ⟨aw,am⟩,edge⟩)
    omega
  obtain ⟨f',a',d'⟩ := exchange_triangle G h n hn p hm height f uc du hr low rt zt rz aw at' da za ra
  exact ⟨_,f',a,a',d'⟩

lemma force_exchange (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U T W Q : Finset V} {x : V} (first : FirstPivot G X x)
    (hm : Densest G A) (ord : A.card = (Fintype.card V + 1)/2)
    (height : cut G X = cut G A + 2)
    (f : Fan G U T) (uc : U.card = A.card) (du : ∀ z ∈ U, 5 ≤ inside G U z)
    (l : Fan G W T) (dw : ∀ z ∈ W, 5 ≤ inside G W z) (ww : Weak G Wᶜ)
    (meet : ∀ x ∈ Wᶜ, inside G Wᶜ x ≤ 3 → 2 ≤ inside G T x)
    (path : Trimming G T (Uᶜ ∪ T) W) (q : Peel G ((Uᶜ ∪ T) \ T) Q)
    {t : ℕ} (ok : t = 3 ∨ t = 4) (size : W.card + 1 = A.card+t)
    (many : 19+t ≤ (Q ∩ W).card+2) (k : highCount G (Q ∩ W) W = 2) :
    (∀ a ∈ Uᶜ ∪ T, 5 ≤ inside G (Uᶜ ∪ T) a) ∧
    ∃ T', Fan G U T' ∧ ∃ a ∈ Uᶜ ∪ T', inside G (Uᶜ ∪ T') a = 4 := by
  have a := peel_density G h path l subset_union_right q
  have sub : Q ∩ W ⊆ W \ T := fun _ hy =>
    mem_sdiff.mpr ⟨(mem_inter.mp hy).2,(mem_sdiff.mp (q.sub (mem_inter.mp hy).1)).2⟩
  obtain ⟨S,s,ts,sc,lo⟩ := high_delete_with G l dw sub
  have le := card_le_card (show Q ∩ W ⊆ Q from inter_subset_left)
  obtain ⟨r,hr,low,M,mw,mc,dr,em,mark⟩ := all_pins G h l ww meet
  have st : Strong G W := ⟨W,Subset.rfl,card_pos.mp (by omega),fun z hz => le_trans (by decide) (dw z hz)⟩
  obtain ⟨t4,_,me,_,no⟩ := dense_unmarked G h n hn first hm height ord st
    (fan_height G h first l).2 (mem_compl.mp hr) mw dr mc em s ok size (by omega) (by omega)
  have eq : W = Uᶜ ∪ T := by
    apply eq_of_subset_of_card_le (trim_cut G h path).1
    have := card_union_le Uᶜ T
    rw [card_compl,f.size] at this
    omega
  subst W
  exact ⟨dw,swap_marked G h n hn first hm height f uc du hr low (meet _ hr low)
    mark me dr mw ts s no⟩

lemma tight_pin (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A D M : Finset V} {v r m : V} {gap : ℕ}
    (p : FirstPivot G X v) (hm : Densest G A)
    (height : cut G X = cut G A + 2*gap)
    (dc : D.card + gap = A.card) (cd : cut G D ≤ cut G X)
    (sd : Strong G D) (rd : r ∉ D) (md : M ⊆ D)
    (dr : inside G M r = 5) (mem : m ∈ M) (low : inside G D m ≤ 4) :
    0 < inside G M m := by
  have dm := md mem
  have erase := erase_degree G h dm
  have small := card_erase_of_mem dm
  have ne := card_pos.mpr (show D.Nonempty from ⟨m,dm⟩)
  have weak : Weak G (D.erase m) := by
    intro bad
    have a := extend_core_bound G h hn hm _ bad (by omega)
    have b := degree_count G h A
    have c := degree_count G h (D.erase m)
    omega
  have first : MinPivot G D m := by
    rcases pivot_transition G h n p.1 sd dm weak with t|t
    · omega
    · exact ⟨t,fun _ _ q => cd.trans (p.1.2 _ _ q)⟩
  have core := min_core G h hn first
  have a := inside_mono G md r
  have b := inside_add G h r D
  have r' : r ∈ Dᶜ := mem_compl.mpr rd
  have d' := (pivot_contact G h hn first r' (by omega)).2
  have size : (D.erase m).Nonempty := by
    have := inside_card G D m
    have := core.2 _ dm
    exact card_pos.mp (by omega)
  obtain ⟨z,hz,dz⟩ := weak_point G weak size
  have zd := (mem_erase.mp hz).2
  have ze := inside_erase G dm z
  have zc := core.2 _ zd
  have mz : G.Adj m z := by by_contra bad;rw [if_neg bad] at ze;omega
  rw [if_pos mz] at ze
  have e := erase_degree G h zd
  have f := card_erase_of_mem zd
  have zw : Weak G (D.erase z) := by
    intro bad
    have a := extend_core_bound G h hn hm _ bad (by omega)
    have b := degree_count G h A
    have c := degree_count G h (D.erase z)
    omega
  have q : MinPivot G D z := by
    rcases pivot_transition G h n p.1 sd zd zw with t|t
    · omega
    · exact ⟨t,first.2⟩
  have zr := (pivot_contact G h hn q r' (by omega)).1
  have zm : z ∈ M := by
    by_contra bad
    have y := inside_split G md r
    have k : 0 < inside G (D \ M) r :=
      (inside_pos G).mpr ⟨z,mem_sdiff.mpr ⟨zd,bad⟩,zr.symm⟩
    omega
  exact (inside_pos G).mpr ⟨z,zm,mz⟩

lemma pinned_miss (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A W M P : Finset V} {v r m : V} {gap : ℕ}
    (p : FirstPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2*gap)
    (st : Strong G W) (cw : cut G W + 2 = cut G X)
    (rw' : r ∉ W) (mw : M ⊆ W) (dr : inside G M r = 5)
    (mem : m ∈ M) (ml : inside G W m = 5) (iso : inside G M m = 0)
    (ps : P ⊆ roots G W \ M) (walk : WalkSet G P)
    (full : W.card + gap = P.card + A.card) : inside G P m = 0 := by
  have pw : P ⊆ W := Subset.trans (Subset.trans ps sdiff_subset) (filter_subset _ _)
  have low : ∀ x ∈ P, inside G W x = 5 :=
    fun _ a => (mem_filter.mp (mem_sdiff.mp (ps a)).1).2
  have md : M ⊆ W \ P := fun _ a => mem_sdiff.mpr ⟨mw a,
    fun b => (mem_sdiff.mp (ps b)).2 a⟩
  have mark := inside_mono G md r
  obtain ⟨s,c⟩ := walk_strong G h n hn p.1 st cw rw' pw low (by omega) walk
  have size := card_sdiff_of_subset pw
  have := card_le_card pw
  have e := inside_split G pw m
  by_contra bad
  have hit := tight_pin G h n hn p hm height (by omega) c s
    (fun a => rw' (mem_sdiff.mp a).1) md dr mem (by omega)
  omega

lemma zero_misses (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A W M D : Finset V} {v r m : V} {gap : ℕ}
    (p : FirstPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2*gap)
    (st : Strong G W) (cw : cut G W + 2 = cut G X)
    (rw' : r ∉ W) (mw : M ⊆ W) (dr : inside G M r = 5)
    (mem : m ∈ M) (ml : inside G W m = 5) (iso : inside G M m = 0)
    (ds : D ⊆ roots G W \ M) (full : W.card + gap = A.card+2) :
    twice G D + inside G D m ≤ D.card := by
  have dw : D ⊆ W := Subset.trans (Subset.trans ds sdiff_subset) (filter_subset _ _)
  have md : M ⊆ W \ D := fun _ a => mem_sdiff.mpr ⟨mw a,fun b => (mem_sdiff.mp (ds b)).2 a⟩
  have bound := walk_bound G h n hn p.1 hm height st cw rw' dw
    (fun _ a => (mem_filter.mp (mem_sdiff.mp (ds a)).1).2)
    (show 5 ≤ inside G (W \ D) r by rw [← dr]; exact inside_mono G md _)
  let L := links G D m
  have ld : L ⊆ D := filter_subset _ _
  have iso' : ∀ x ∈ L, inside G D x = 0 := by
    intro x hx
    by_contra bad
    obtain ⟨y,hy,xy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
    have pair : ({x,y} : Finset V) ⊆ D := by
      intro z hz
      simp at hz
      rcases hz with rfl|rfl
      · exact ld hx
      · exact hy
    have walk : WalkSet G {x,y} := by
      apply walk_star G
      intro z hz
      rw [mem_singleton.mp hz]
      exact xy
    have miss := pinned_miss G h n hn p hm height st cw rw' mw dr mem ml iso
      (Subset.trans pair ds) walk (by simp [xy.ne];omega)
    have a : 0 < inside G {x,y} m := (inside_pos G).mpr ⟨x,by simp,(mem_filter.mp hx).2⟩
    omega
  have low : across G L D = 0 := by
    unfold across;rw [sum_congr rfl iso',sum_const_zero]
  have e := twice_diff G ld
  have l : ∀ x ∈ D \ L, inside G (D \ L) x ≤ 5 :=
    fun x a => (inside_mono G (Subset.trans sdiff_subset dw) x).trans
      (mem_filter.mp (mem_sdiff.mp (ds (mem_sdiff.mp a).1)).1).2.le
  have f := walk_cap G l (fun _ b => bound _ (Subset.trans b sdiff_subset))
  rw [show W.card+gap-A.card = 2 by omega] at f
  simp [componentCap,card_sdiff_of_subset ld] at f
  have sz : L.card = inside G D m := link_card G D m
  have := card_le_card ld
  omega

lemma two_dense_false (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A W M S : Finset V} {v r : V} {gap : ℕ}
    (p : FirstPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2*gap)
    (st : Strong G W) (cw : cut G W + 2 = cut G X)
    (rw' : r ∉ W) (mw : M ⊆ W) (dr : inside G M r = 5)
    (mc : M.card = 5) (sw : S ⊆ roots G W) (full : W.card + gap = A.card+2)
    (dense : S.card + 42 ≤ twice G S) : False := by
  let I := S ∩ M
  let D := S \ M
  have im : I ⊆ M := inter_subset_right
  have is' : I ⊆ S := inter_subset_left
  have ds : D ⊆ S := sdiff_subset
  have sm : Disjoint D M := disjoint_left.mpr fun _ a => (mem_sdiff.mp a).2
  have max := card_le_card im
  have eq : S \ I = D := by ext;simp [I,D]
  have dc : D.card + I.card = S.card := card_sdiff_add_card_inter _ _
  have cost : across G I S ≤ I.card*5 := by
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    exact fun x hx => (inside_mono G (Subset.trans sw (filter_subset _ _)) x).trans
      (mem_filter.mp (sw (is' hx))).2.le
  have edge := twice_diff G is'
  rw [eq] at edge
  have sz := Subset.trans sw (show roots G W ⊆ W from filter_subset _ _)
  have dw := Subset.trans ds sz
  have mark : M ⊆ W \ D := fun _ a => mem_sdiff.mpr ⟨mw a,fun b => (mem_sdiff.mp b).2 a⟩
  have cap := walk_cap G (S:=D) (fun _ hx => (inside_mono G dw _).trans
    (mem_filter.mp (sw (ds hx))).2.le) (walk_bound G h n hn p.1 hm height st cw rw' dw
      (fun _ a => (mem_filter.mp (sw (ds a))).2) (dr.ge.trans (inside_mono G mark r)))
  rw [show W.card+gap-A.card = 2 by omega] at cap
  simp [componentCap] at cap
  have i : I = M := eq_of_subset_of_card_le im (by omega)
  have ms : M ⊆ S := i ▸ is'
  rw [i] at edge cost dc
  have iso : ∃ m ∈ M, inside G M m = 0 := by
    by_contra! bad
    have t := sum_le_sum (show ∀ m ∈ M, 1 ≤ inside G M m from
      fun m a => Nat.pos_of_ne_zero (bad m a))
    rw [sum_const,smul_eq_mul] at t
    change M.card * 1 ≤ twice G M at t
    omega
  obtain ⟨m,mem,low⟩ := iso
  have miss := zero_misses G h n hn p hm height st cw rw' mw dr mem
    (mem_filter.mp (sw (ms mem))).2 low (D:=D)
    (fun _ a => mem_sdiff.mpr ⟨sw (ds a),(mem_sdiff.mp a).2⟩) full
  have t : across G (M.erase m) S ≤ (M.erase m).card * 5 := by
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    exact fun x hx => (inside_mono G sz x).trans
      (mem_filter.mp (sw (ms (mem_erase.mp hx).2))).2.le
  have k := sum_erase_add M (inside G S) mem
  change across G (M.erase m) S + inside G S m = across G M S at k
  rw [inside_split G ms m,low] at k
  change across G (M.erase m) S + (inside G D m + 0) = across G M S at k
  rw [card_erase_of_mem mem] at t
  omega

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

lemma walk_through {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : Finset V} {x : V} (xd : x ∈ D) :
    ∃ P ⊆ D, x ∈ P ∧ WalkSet G P ∧
      (∀ y ∈ D \ P, inside G P y = 0) ∧ twice G D = twice G P + twice G (D \ P) := by
  let good := fun P : Finset V => x ∈ P ∧ WalkSet G P
  have sg : good {x} := ⟨mem_singleton_self _,walk_star G (P:=∅) (by simp)⟩
  obtain ⟨P,hp,mx⟩ := exists_max_image (D.powerset.filter good) Finset.card
    ⟨{x},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr xd),sg⟩⟩
  obtain ⟨sp,xp,p⟩ := mem_filter.mp hp
  have ps := mem_powerset.mp sp
  have no : ∀ y ∈ D \ P, inside G P y = 0 := by
    intro y hy
    obtain ⟨ys,yp⟩ := mem_sdiff.mp hy
    by_contra bad
    have lo : 2*P.card ≤ twice G P + 2 := by
      cases p with
      | empty => simp
      | step _ _ ok => exact ok
    have ext : good (insert y P) := by
      refine ⟨mem_insert_of_mem xp,WalkSet.step p yp ?_⟩
      rw [card_insert_of_notMem yp,twice_insert G yp]
      omega
    have extra := mx _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ys ps),ext⟩)
    rw [card_insert_of_notMem yp] at extra
    omega
  exact ⟨P,ps,xp,p,no,walk_split G ps no⟩

lemma live_full_walk {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : Finset V} {t : ℕ} (ok : t = 3 ∨ t = 4)
    (forest : ∀ P ⊆ D, WalkSet G P → P.Nonempty → P.card ≤ t ∧ twice G P < 2*P.card)
    (high : 12 ≤ twice G D) (size : (activeSet G D).card + t ≤ 12)
    {x : V} (act : x ∈ activeSet G D) :
    ∃ P ⊆ D, x ∈ P ∧ WalkSet G P ∧ P.card = t := by
  let L := activeSet G D
  have ld := active_sub G D
  have e := active_twice G D
  obtain ⟨P,pl,xp,w,_,c⟩ := walk_through G act
  have pd := Subset.trans pl ld
  obtain ⟨pc,pe⟩ := forest _ pd w ⟨_,xp⟩
  obtain ⟨k,hk⟩ := twice_even G P
  have f := walk_forest G (S:=L \ P) (r:=t)
    (fun _ b => forest _ (Subset.trans b (Subset.trans sdiff_subset ld)))
  have b := card_sdiff_of_subset pl
  have a := card_le_card pl
  unfold L at f
  have r := f.2.2.2.1
  have r' := f.2.2.2.2
  exact ⟨P,pd,xp,w,by omega⟩

lemma nine_live {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {L M D : Finset V} (ml : M ⊆ L) (mc : M.card ≤ 5)
    (cover : ∀ x ∈ L, ∀ y ∈ L, G.Adj x y → x ∈ M ∨ y ∈ M)
    (deg : ∀ z ∈ L, inside G L z ≤ 5)
    (tri : ∀ x ∈ L, ∀ y ∈ L, G.Adj x y → ∃ z ∈ L, G.Adj x z ∧ G.Adj y z)
    (dl : D ⊆ L)
    (forest : ∀ P ⊆ D, WalkSet G P → P.Nonempty → P.card ≤ 4 ∧ twice G P < 2*P.card)
    (size : twice G D ≤ 12) : (activeSet G D).card ≤ 9 := by
  obtain ⟨_,free⟩ := forest_limits G forest
  let A := M ∩ D
  let V' := activeSet G D
  let E := M \ D
  have vd : V' ⊆ D := active_sub G D
  have ad : A ⊆ D := inter_subset_right
  have el : E ⊆ L := Subset.trans sdiff_subset ml
  have ec : E.card + A.card = M.card := card_sdiff_add_card_inter M D
  have pay : ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → x ∉ A →
      0 < inside G E x ∧ 0 < inside G E y := by
    intro x hx y hy xy xa
    obtain ⟨z,hz,xz,yz⟩ := tri x (dl hx) y (dl hy) xy
    have zd : z ∉ D := fun t => free x hx y hy z t xy xz yz
    have xm : x ∉ M := fun t => xa (mem_inter.mpr ⟨t,hx⟩)
    have zm := (cover x (dl hx) z hz xz).resolve_left xm
    have ze : z ∈ E := mem_sdiff.mpr ⟨zm,zd⟩
    exact ⟨(inside_pos G).mpr ⟨z,ze,xz⟩,(inside_pos G).mpr ⟨z,ze,yz⟩⟩
  have ext : ∀ x ∈ V' \ A, 0 < inside G E x := by
    intro x hx
    obtain ⟨xv,xa⟩ := mem_sdiff.mp hx
    obtain ⟨xd,pos⟩ := mem_filter.mp xv
    obtain ⟨y,yd,xy⟩ := (inside_pos G).mp pos
    exact (pay x xd y yd xy xa).1
  have bound : ∀ S ⊆ V', (∀ x ∈ S, 0 < inside G E x) → S.card ≤ E.card * 5 := by
    intro S sv all
    have low : (∑ _x ∈ S, 1) ≤ ∑ x ∈ S, inside G E x := sum_le_sum fun x hx => all x hx
    have high : (∑ x ∈ E, inside G S x) ≤ ∑ _x ∈ E, 5 :=
      sum_le_sum fun x hx => (inside_mono G (Subset.trans sv (Subset.trans vd dl)) x).trans
        (deg x (el hx))
    rw [sum_const,smul_eq_mul,mul_one,cross_sum] at low
    rw [sum_const,smul_eq_mul] at high
    exact low.trans high
  have outside := bound (V' \ A) sdiff_subset ext
  have count := card_sdiff_add_card_inter V' A
  have ct := card_le_card (show V' ∩ A ⊆ A from inter_subset_right)
  have low : (V' \ A).card ≤ 6 := by
    have cv : twice G (D \ A) = 0 := by
      apply zero_away
      intro x hx y hy xy
      obtain ⟨xd,xa⟩ := mem_sdiff.mp hx
      obtain ⟨yd,ya⟩ := mem_sdiff.mp hy
      exact (cover _ (dl xd) _ (dl yd) xy).elim
        (fun xm => xa (mem_inter.mpr ⟨xm,xd⟩)) (fun ym => ya (mem_inter.mpr ⟨ym,yd⟩))
    have d := twice_diff G ad
    have sub : V' \ A ⊆ D \ A := fun _ hx =>
      mem_sdiff.mpr ⟨vd (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    have z := across_diff G ad A
    change across G A D = twice G A + _ at z
    have u : (V' \ A).card ≤ across G (V' \ A) A := by
      calc
        _ = ∑ _x ∈ V' \ A, (1 : ℕ) := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro x hx
          obtain ⟨xv,xa⟩ := mem_sdiff.mp hx
          obtain ⟨xd,pos⟩ := mem_filter.mp xv
          obtain ⟨y,yd,xy⟩ := (inside_pos G).mp pos
          have ym := (cover x (dl xd) y (dl yd) xy).resolve_left
            (fun xm => xa (mem_inter.mpr ⟨xm,xd⟩))
          exact (inside_pos G).mpr ⟨y,mem_inter.mpr ⟨ym,yd⟩,xy⟩
    rw [across_sym] at u
    have t : across G A (V' \ A) ≤ across G A (D \ A) :=
      sum_le_sum fun x _ => inside_mono G sub x
    omega
  change V'.card ≤ 9
  omega

lemma optimal_nine (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A Z : Finset V} {v : V} (p : FirstPivot G X v)
    (hm : Densest G A) (height : cut G X = cut G A + 2)
    (ord : A.card = (Fintype.card V + 1)/2)
    (cz : cut G Z = cut G A) (zc : Z.card = A.card)
    (deg : ∀ x ∈ Z, 5 ≤ inside G Z x) 
    {D : Finset V} (dl : D ⊆ roots G Z) {t : ℕ} (ok : t = 3 ∨ t = 4)
    (forest : ∀ P ⊆ D, WalkSet G P → P.Nonempty → P.card ≤ t ∧ twice G P < 2*P.card) :
    twice G D ≤ 2*t+6 ∧ (t = 3 → (activeSet G D).card ≤ 9) := by
  have core : Core G Z := ⟨card_pos.mp (by omega),fun x hx => le_trans (by decide) (deg x hx)⟩
  have w := strong_weak G h hn core
  obtain ⟨r,hr,dr⟩ := weak_point G w (card_pos.mp (by rw [card_compl];omega))
  have sz : 5 ≤ (links G Z r).card := by
    rw [link_card]
    have := inside_add G h r Z
    omega
  obtain ⟨M,ms,mc⟩ := exists_subset_card_eq sz
  have mz : M ⊆ Z := Subset.trans ms (filter_subset _ _)
  have mark : inside G M r = 5 :=
    (inside_universal G (fun _ hw => (mem_filter.mp (ms hw)).2.symm)).trans mc
  have cz' : cut G Z + 2 = cut G X := by omega
  let N := M ∩ roots G Z
  have sub : N ⊆ roots G Z := inter_subset_right
  have count : N.card ≤ 5 := (card_le_card (show N ⊆ M from inter_subset_left)).trans mc.le
  have cover : ∀ x ∈ roots G Z, ∀ y ∈ roots G Z, G.Adj x y → x ∈ N ∨ y ∈ N := by
    intro x hx y hy xy
    have a := (all_active G h n hn p hm (gap:=1) (by omega) cz' (by omega) deg hx hy xy).1
    rcases active_hit G h hn p cz' deg (mem_compl.mp hr) mz mark hx hy a with t|t
    · exact .inl (mem_inter.mpr ⟨t,hx⟩)
    · exact .inr (mem_inter.mpr ⟨t,hy⟩)
  have lo : ∀ x ∈ roots G Z, inside G (roots G Z) x ≤ 5 := by
    intro x hx
    exact (inside_mono G (show roots G Z ⊆ Z from filter_subset _ _) x).trans
      (mem_filter.mp hx).2.le
  have tri : ∀ x ∈ roots G Z, ∀ y ∈ roots G Z, G.Adj x y →
      ∃ z ∈ roots G Z, G.Adj x z ∧ G.Adj y z := by
    intro x hx y hy xy
    have a := (all_active G h n hn p hm (gap:=1) (by omega) cz' (by omega) deg hx hy xy).1
    obtain ⟨z,hz,xz,yz⟩ := active_triangle G h n hn p cz' deg hx hy a
    exact ⟨z,hz,xz.1,yz.1⟩
  have a := forest_cap_small G sub count cover lo tri dl ok forest
  refine ⟨a,fun eq => nine_live G sub count cover lo tri dl ?_ (by omega)⟩
  intro Q qd q ne
  obtain ⟨c,e⟩ := forest _ qd q ne
  exact ⟨by omega,e⟩

lemma tight_forest {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : Finset V} {t : ℕ} (ok : t = 3 ∨ t = 4)
    (forest : ∀ P ⊆ D, WalkSet G P → P.Nonempty → P.card ≤ t ∧ twice G P < 2*P.card)
    (high : 12 ≤ twice G D) (size : (activeSet G D).card + t ≤ 12)
    {m : V} (miss : ∀ P ⊆ D, WalkSet G P → P.card = t → inside G P m = 0) :
    12 ≤ D.card + t - inside G D m := by
  let L := activeSet G D
  have l : L ⊆ D := active_sub G D
  have f := walk_forest G (S:=L) (r:=t) (fun _ a => forest _ (Subset.trans a l))
  have h := active_twice G D
  have a := f.2.2.2.1
  have b := f.2.2.2.2
  have e : inside G L m = 0 := by
    by_contra bad
    obtain ⟨x,hx,mx⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
    obtain ⟨P,ps,xp,p,pc⟩ := live_full_walk G ok forest high size hx
    have v : 0 < inside G P m := (inside_pos G).mpr ⟨x,xp,mx⟩
    exact v.ne' (miss _ ps p pc)
  have c := lower_inside G l m
  change twice G L = twice G D at h
  omega

lemma marked_three (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A W M D : Finset V} {v r m : V}
    (p : FirstPivot G X v) (hm : Densest G A) (height : cut G X = cut G A+2)
    (ord : A.card = (Fintype.card V + 1)/2)
    (st : Strong G W) (cw : cut G W + 2 = cut G X)
    (rw' : r ∉ W) (mw : M ⊆ W) (dr : inside G M r = 5)
    (mem : m ∈ M) (ml : inside G W m = 5) (iso : inside G M m = 0)
    (ds : D ⊆ roots G W \ M) (full : W.card = A.card+2)
    (size : D.card ≤ 15) (many : 16 ≤ twice G D)
    (md : 4 ≤ inside G D m) : False := by
  have dw : D ⊆ W := Subset.trans (Subset.trans ds sdiff_subset) (filter_subset _ _)
  have mark : M ⊆ W \ D := fun _ a => mem_sdiff.mpr ⟨mw a,fun b => (mem_sdiff.mp (ds b)).2 a⟩
  have bound := walk_bound G h n hn p.1 hm (gap:=1) (by omega) st cw rw' dw
    (fun _ a => (mem_filter.mp (mem_sdiff.mp (ds a)).1).2)
    (show 5 ≤ inside G (W \ D) r by rw [← dr]; exact inside_mono G mark _)
  rw [show W.card+1-A.card = 3 by omega] at bound
  have ex : ∃ P ⊆ D, WalkSet G P ∧ P.card = 3 := by
    by_contra! bad
    have forest : ∀ Q ⊆ D, WalkSet G Q → Q.Nonempty →
        Q.card ≤ 2 ∧ twice G Q < 2*Q.card := by
      intro Q qs q ne
      have := (bound _ qs q).1
      have := bad _ qs q
      have pos := card_pos.mpr ne
      have b := twice_cap G Q
      rcases (show Q.card = 1 ∨ Q.card = 2 by omega) with eq|eq <;> rw [eq] at b <;> omega
    have := (walk_forest G forest).2.2.1 rfl
    omega
  obtain ⟨P,pd,w,pc⟩ := ex
  obtain ⟨pe,away,forest⟩ := walk_residual G (.inl rfl) bound pd w (.inl pc)
  have sub : D ⊆ roots G W := Subset.trans ds sdiff_subset
  have dis : Disjoint D M := disjoint_left.mpr fun _ a => (mem_sdiff.mp (ds a)).2
  obtain ⟨Z,zc,cz,dz,sz⟩ := tree_exchange G h n hn p hm height st cw rw' mw dr sub dis pd w away
    (.inl (by omega))
  have live := (optimal_nine G h n hn p hm height ord cz zc dz sz (.inl rfl) forest).2 rfl
  have all : ∀ Q ⊆ D, WalkSet G Q → Q.card = 3 → inside G Q m = 0 :=
    fun _ a q qc => pinned_miss G h n hn p hm (gap:=1) (by omega) st cw rw' mw dr mem ml iso
      (Subset.trans a ds) q (by omega)
  have a := walk_split G pd away
  have e := inside_split G pd m
  rw [all _ pd w pc] at e
  have b := tight_forest G (.inl rfl) forest (by omega) (by omega)
    (m:=m) (fun _ b => all _ (Subset.trans b sdiff_subset))
  rw [card_sdiff_of_subset pd] at b
  omega

lemma three_dense_false (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A W : Finset V} {v : V}
    (p : FirstPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2)
    (ord : A.card = (Fintype.card V + 1)/2)
    (st : Strong G W) (cw : cut G W + 2 = cut G X)
    {r : V} (rw' : r ∉ W) {M S : Finset V} (mw : M ⊆ W)
    (dr : inside G M r = 5) (mc : M.card = 5) (em : 2 ≤ twice G M)
    (sw : S ⊆ roots G W)
    (size : W.card = A.card+2)
    (many : 20 ≤ S.card) (dense : 4*S.card ≤ twice G S + 18) (low32 : 64 ≤ twice G S) : False := by
  have sc : S.card = 20 := by
    by_contra bad
    have f := (dense_unmarked G h n hn p hm height ord st cw rw' mw dr mc em sw
      (t:=3) (.inl rfl) (by omega) (by omega) (by omega)).1
    omega
  let I := S ∩ M
  let D := S \ M
  have im : I ⊆ M := inter_subset_right
  have is' : I ⊆ S := inter_subset_left
  have ds : D ⊆ S := sdiff_subset
  have sm : Disjoint D M := disjoint_left.mpr fun _ a => (mem_sdiff.mp a).2
  have max := card_le_card im
  have eq : S \ I = D := by ext;simp [I,D]
  have dc : D.card + I.card = S.card := card_sdiff_add_card_inter _ _
  have cost : across G I S ≤ I.card*5 := by
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    exact fun x hx => (inside_mono G (Subset.trans sw (filter_subset _ _)) x).trans
      (mem_filter.mp (sw (is' hx))).2.le
  have edge := twice_diff G is'
  rw [eq] at edge
  have cover : I.card = 5 → I = M := fun a => eq_of_subset_of_card_le im (by omega)
  have lower : I.card = 5 → 2 ≤ twice G I := fun a => (cover a).symm ▸ em
  have lim : twice G D ≤ 16 := by
    by_contra! bad
    have forest := forest_bound G h n hn p hm height ord st cw rw' mw dr
      (Subset.trans ds sw) sm (t:=3) (.inl rfl) (by omega) bad
    have le := (walk_forest G forest).2.2.1 rfl
    omega
  have i := cover (by omega)
  have ms : M ⊆ S := i ▸ is'
  rw [i] at edge cost dc
  have sz := Subset.trans sw (show roots G W ⊆ W from filter_subset _ _)
  have iso : ∃ m ∈ M, inside G M m = 0 := by
    by_contra! bad
    have t := sum_le_sum (show ∀ m ∈ M, 1 ≤ inside G M m from
      fun m a => Nat.pos_of_ne_zero (bad m a))
    rw [sum_const,smul_eq_mul] at t
    change M.card * 1 ≤ twice G M at t
    omega
  obtain ⟨m,mem,low⟩ := iso
  apply marked_three G h n hn p hm height ord st cw rw' mw dr mem
    (mem_filter.mp (sw (ms mem))).2 low (D:=D)
    (fun _ a => mem_sdiff.mpr ⟨sw (ds a),(mem_sdiff.mp a).2⟩) size (by omega) (by omega)
  have t : across G (M.erase m) S ≤ (M.erase m).card * 5 := by
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    exact fun x hx => (inside_mono G sz x).trans
      (mem_filter.mp (sw (ms (mem_erase.mp hx).2))).2.le
  have k := sum_erase_add M (inside G S) mem
  change across G (M.erase m) S + inside G S m = across G M S at k
  rw [inside_split G ms m,low] at k
  change across G (M.erase m) S + (inside G D m + 0) = across G M S at k
  rw [card_erase_of_mem mem] at t
  omega

lemma forest_cover_upper {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D A : Finset V} (ad : A ⊆ D) (deg : ∀ z ∈ D, inside G D z ≤ 3)
    (cover : ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → x ∈ A ∨ y ∈ A) :
    (activeSet G D).card ≤ 4*A.card := by
  let V' := activeSet G D
  have le : (V' \ A).card ≤ across G (V' \ A) A := by
    calc
      _ = ∑ _x ∈ V' \ A, (1 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        obtain ⟨xv,xa⟩ := mem_sdiff.mp hx
        obtain ⟨xd,pos⟩ := mem_filter.mp xv
        obtain ⟨y,yd,xy⟩ := (inside_pos G).mp pos
        exact (inside_pos G).mpr ⟨y,(cover x xd y yd xy).resolve_left xa,xy⟩
  have sub : V' \ A ⊆ D := Subset.trans sdiff_subset (active_sub G D)
  rw [across_sym] at le
  have hi : across G A (V' \ A) ≤ A.card * 3 := by
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    exact fun x hx => (inside_mono G sub x).trans (deg _ (ad hx))
  have a := card_sdiff_add_card_inter V' A
  have := card_le_card (show V' ∩ A ⊆ A from inter_subset_right)
  change V'.card ≤ _
  omega

lemma eight_live {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {L M D : Finset V} (mc : M.card = 5)
    (cover : ∀ x ∈ L, ∀ y ∈ L, G.Adj x y → x ∈ M ∨ y ∈ M)
    (deg : ∀ z ∈ L, inside G L z ≤ 5)
    (tri : ∀ x ∈ L, ∀ y ∈ L, G.Adj x y → ∃ z ∈ L, G.Adj x z ∧ G.Adj y z)
    (dl : D ⊆ L)
    (forest : ∀ P ⊆ D, WalkSet G P → P.Nonempty → P.card ≤ 4 ∧ twice G P < 2*P.card)
    (ec : 2 ≤ (M \ D).card)
    (special : ∃ u ∈ M \ D, inside G D u ≤ 3) :
    (activeSet G D).card ≤ 8 := by
  obtain ⟨mx,free⟩ := forest_limits G forest
  let V' := activeSet G D
  let A := M ∩ D
  let E := (M \ D) ∩ L
  have ad : A ⊆ D := inter_subset_right
  have count : (M \ D).card + A.card = M.card := card_sdiff_add_card_inter _ _
  have cv : ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → x ∈ A ∨ y ∈ A := by
    intro x hx y hy xy
    exact (cover x (dl hx) y (dl hy) xy).imp
      (fun t => mem_inter.mpr ⟨t,hx⟩) (fun t => mem_inter.mpr ⟨t,hy⟩)
  by_contra! bad
  have bound := forest_cover_upper G ad mx cv
  have ma : A.card = 3 := by omega
  have pay : ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → x ∉ A →
      0 < inside G E x ∧ 0 < inside G E y := by
    intro x hx y hy xy xa
    obtain ⟨z,hz,xz,yz⟩ := tri x (dl hx) y (dl hy) xy
    have zd : z ∉ D := fun t => free x hx y hy z t xy xz yz
    have xm : x ∉ M := fun t => xa (mem_inter.mpr ⟨t,hx⟩)
    have zm := (cover x (dl hx) z hz xz).resolve_left xm
    have ze : z ∈ E := mem_inter.mpr ⟨mem_sdiff.mpr ⟨zm,zd⟩,hz⟩
    exact ⟨(inside_pos G).mpr ⟨z,ze,xz⟩,(inside_pos G).mpr ⟨z,ze,yz⟩⟩
  have full : ∀ x ∈ V', 0 < inside G E x := by
    intro x hx
    by_cases xa : x ∈ A
    · by_contra no
      have small : ∀ u ∈ D, ∀ v ∈ D, G.Adj u v → u ∈ A.erase x ∨ v ∈ A.erase x := by
        intro u hu v hv uv
        by_cases ux : u = x
        · subst u
          have va : v ∈ A := by
            by_contra miss
            exact no (pay v hv x hu uv.symm miss).2
          exact .inr (mem_erase.mpr ⟨uv.ne.symm,va⟩)
        by_cases vx : v = x
        · subst v
          have ua : u ∈ A := by
            by_contra miss
            exact no (pay u hu x hv uv miss).2
          exact .inl (mem_erase.mpr ⟨ux,ua⟩)
        exact (cv u hu v hv uv).imp (fun t => mem_erase.mpr ⟨ux,t⟩)
          (fun t => mem_erase.mpr ⟨vx,t⟩)
      have l := forest_cover_upper G (Subset.trans (erase_subset x A) ad) mx small
      rw [card_erase_of_mem xa,ma] at l
      omega
    · obtain ⟨xd,pos⟩ := mem_filter.mp hx
      obtain ⟨y,yd,xy⟩ := (inside_pos G).mp pos
      exact (pay x xd y yd xy xa).1
  obtain ⟨u,um,ud⟩ := special
  have le := sum_le_sum (show ∀ x ∈ V', 1 ≤ inside G E x from full)
  rw [sum_const,smul_eq_mul,mul_one,cross_sum] at le
  have rem : E.erase u ⊆ (M \ D).erase u := fun _ hx =>
    mem_erase.mpr ⟨(mem_erase.mp hx).1,(mem_inter.mp (mem_erase.mp hx).2).1⟩
  have vc : V' ⊆ D := active_sub G D
  have t : ∑ x ∈ E.erase u, inside G V' x ≤ (E.erase u).card * 5 := by
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    exact fun x hx => (inside_mono G (Subset.trans vc dl) x).trans
      (deg _ (mem_inter.mp (mem_erase.mp hx).2).2)
  have k := card_le_card rem
  rw [card_erase_of_mem um] at k
  change 8 < V'.card at bad
  by_cases ue : u ∈ E
  · have a := sum_erase_add E (inside G V') ue
    have := inside_mono G vc u
    omega
  · rw [erase_eq_of_notMem ue] at t k
    omega

lemma optimal_special (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A Z : Finset V} {v : V} (p : FirstPivot G X v)
    (hm : Densest G A) (height : cut G X = cut G A + 2)
    (cz : cut G Z = cut G A) (zc : Z.card = A.card)
    (deg : ∀ x ∈ Z, 5 ≤ inside G Z x)
    {D : Finset V} (dl : D ⊆ roots G Z)
    (forest : ∀ P ⊆ D, WalkSet G P → P.Nonempty → P.card ≤ 4 ∧ twice G P < 2*P.card)
    {w : V} (wz : w ∉ Z) (dw : 5 ≤ inside G Z w)
    {F : Finset V} (fz : F ⊆ Z) (fd : Disjoint F D) (fw : 2 ≤ inside G F w)
    (hi : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → inside G D a ≤ 3 ∨ inside G D b ≤ 3) :
    (activeSet G D).card ≤ 8 := by
  obtain ⟨a,ha,b,hb,ba⟩ := two_in
    (show 2 ≤ (links G F w).card by rw [link_card];exact fw)
  have af := (mem_filter.mp ha).1
  have bf := (mem_filter.mp hb).1
  have sub : ({a,b} : Finset V) ⊆ links G Z w := by
    have l : links G F w ⊆ links G Z w := filter_subset_filter _ fz
    intro z hz
    simp at hz
    rcases hz with rfl|rfl
    · exact l ha
    · exact l hb
  obtain ⟨M,pm,mz,mc⟩ := exists_subsuperset_card_eq sub (n:=5) (by simp [ba.symm])
    (by rw [link_card];exact dw)
  have mark : inside G M w = 5 :=
    (inside_universal G (fun _ hw => (mem_filter.mp (mz hw)).2.symm)).trans mc
  have am : a ∈ M \ D := mem_sdiff.mpr ⟨pm (by simp),disjoint_left.mp fd af⟩
  have bm : b ∈ M \ D := mem_sdiff.mpr ⟨pm (by simp),disjoint_left.mp fd bf⟩
  have ec : 2 ≤ (M \ D).card := by
    have := card_le_card (show ({a,b} : Finset V) ⊆ M \ D from
      insert_subset am (singleton_subset_iff.mpr bm))
    simpa [ba.symm] using this
  have cz' : cut G Z + 2 = cut G X := by omega
  apply eight_live G mc _ _ _ dl forest ec
  · rcases hi a af b bf ba.symm with t|t
    · exact ⟨a,am,t⟩
    · exact ⟨b,bm,t⟩
  · intro x hx y hy xy
    have a := (all_active G h n hn p hm (gap:=1) (by omega) cz' (by omega) deg hx hy xy).1
    exact active_hit G h hn p cz' deg wz (Subset.trans mz (filter_subset _ _)) mark hx hy a
  · intro x hx
    exact (inside_mono G (show roots G Z ⊆ Z from filter_subset _ _) x).trans
      (mem_filter.mp hx).2.le
  · intro x hx y hy xy
    have a := (all_active G h n hn p hm (gap:=1) (by omega) cz' (by omega) deg hx hy xy).1
    obtain ⟨z,hz,xz,yz⟩ := active_triangle G h n hn p cz' deg hx hy a
    exact ⟨z,hz,xz.1,yz.1⟩

lemma tree_exact (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A W : Finset V} {v : V}
    (p : FirstPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2)
    (st : Strong G W) (cw : cut G W + 2 = cut G X)
    {r : V} (rw' : r ∉ W) {M S P : Finset V} (mw : M ⊆ W)
    (dr : inside G M r = 5) (sw : S ⊆ roots G W) (sm : Disjoint S M)
    (ps : P ⊆ S) (walk : WalkSet G P)
    (away : ∀ x ∈ S \ P, inside G P x = 0)
    (tree : W.card + 1 = P.card + A.card) :
    let Z := insert r (W \ P)
    Z.card = A.card ∧ cut G Z = cut G A ∧
      (∀ x ∈ Z, 5 ≤ inside G Z x) ∧ S \ P ⊆ roots G Z := by
  let D := W \ P
  have pw : P ⊆ W := Subset.trans (Subset.trans ps sw) (filter_subset _ _)
  have low : ∀ x ∈ P, inside G W x = 5 := fun _ hx => (mem_filter.mp (sw (ps hx))).2
  have md : M ⊆ D := fun _ a => mem_sdiff.mpr ⟨mw a,fun b => disjoint_left.mp sm (ps b) a⟩
  have mark := inside_mono G md r
  obtain ⟨s,c⟩ := walk_strong G h n hn p.1 st cw rw' pw low (by rw [dr] at mark; exact mark) walk
  have sd : S \ P ⊆ roots G D := by
    intro x hx
    obtain ⟨xw,xd⟩ := mem_filter.mp (sw (mem_sdiff.mp hx).1)
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨xw,(mem_sdiff.mp hx).2⟩,?_⟩
    rw [inside_split G pw,away _ hx,add_zero] at xd
    exact xd
  have size : D.card = W.card-P.card := card_sdiff_of_subset pw
  have a := degree_count G h A
  have pc := card_le_card pw
  change Strong G D at s
  change cut G D ≤ cut G X at c

  have rd : r ∉ D := fun b => rw' (mem_sdiff.mp b).1
  let Z := insert r D
  have zc : Z.card = A.card := by unfold Z;rw [card_insert_of_notMem rd];omega
  have ze : Z.erase r = D := erase_insert rd
  have zr : r ∈ Z := mem_insert_self _ _
  have e := erase_degree G h zr
  have i := inside_erase G zr r
  rw [ze] at e i
  simp at i
  have ub := hm _ zc
  have b := degree_count G h Z
  have cz : cut G Z = cut G A := by omega
  have sy := strong_mono G s (show D ⊆ Z from subset_insert _ _)
  have dg := (strong_optimal G h n hn p.1 hm height sy zc.le cz).2
  refine ⟨zc,cz,dg,?_⟩
  intro x hx
  obtain ⟨xd,dx⟩ := mem_filter.mp (sd hx)
  have xm : x ∉ M := fun t => disjoint_left.mp sm (mem_sdiff.mp hx).1 t
  have xz := subset_insert r D xd
  refine mem_filter.mpr ⟨xz,?_⟩
  have x' := inside_erase G zr x
  rw [ze,dx] at x'
  have ir := inside_split G md r
  have ie := inside_pos G (S := D \ M) (x := r)
  split at x'
  · rename_i rx
    have := ie.mpr ⟨x,mem_sdiff.mpr ⟨xd,xm⟩,rx⟩
    omega
  · omega

lemma cycle_free (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A W : Finset V} {v : V}
    (p : FirstPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2)
    (st : Strong G W) (cw : cut G W + 2 = cut G X)
    {r : V} (rw' : r ∉ W) {M S : Finset V} (mw : M ⊆ W)
    (dr : inside G M r = 5) (sw : S ⊆ roots G W) (sm : Disjoint S M)
    (size : W.card = A.card+3) (many : 18 ≤ twice G S) :
    ∀ Q ⊆ S, WalkSet G Q → Q.Nonempty → Q.card ≤ 4 ∧ twice G Q < 2*Q.card := by
  have mark : 5 ≤ inside G (W \ S) r := by
    rw [← dr]
    exact inside_mono G (fun _ a => mem_sdiff.mpr ⟨mw a,fun b => disjoint_left.mp sm b a⟩) _
  have bound := walk_bound G h n hn p.1 hm (gap:=1) (by omega) st cw rw'
    (Subset.trans sw (filter_subset _ _)) (fun _ a => (mem_filter.mp (sw a)).2) mark
  rw [show W.card + 1 - A.card = 4 by omega] at bound
  intro Q qs q ne
  obtain ⟨pc,pe⟩ := bound _ qs q
  refine ⟨pc,?_⟩
  by_contra! bad
  have lo := pe ne bad
  have qc : Q.card = 3 := by
    have b := twice_cap G Q
    have pos := card_pos.mpr ne
    by_cases eq : Q.card = 1
    · rw [eq] at b;omega
    by_cases eq : Q.card = 2
    · rw [eq] at b;omega
    omega
  obtain ⟨e,away,_⟩ := walk_residual G (.inr rfl) bound qs q (.inr ⟨by omega,bad⟩)
  let D := W \ Q
  have qw := Subset.trans (Subset.trans qs sw) (show roots G W ⊆ W from filter_subset _ _)
  have cl : ∀ x ∈ Q, inside G W x = 5 := fun _ hx => (mem_filter.mp (sw (qs hx))).2
  have md : M ⊆ D := fun _ a => mem_sdiff.mpr ⟨mw a,fun b => disjoint_left.mp sm (qs b) a⟩
  have a := inside_mono G md r
  obtain ⟨s,_⟩ := walk_strong G h n hn p.1 st cw rw' qw cl (by change 5 ≤ inside G D r;omega) q
  have d : D.card = A.card := by unfold D;rw [card_sdiff_of_subset qw];omega
  have drop : cut G D + twice G Q = cut G W + 2*Q.card := low_drop G h qw cl
  have e1 := degree_count G h D
  have e2 := degree_count G h A
  have e3 := hm D d
  have cd : cut G D = cut G A := by omega
  have deg := (strong_optimal G h n hn p.1 hm height s d.le cd).2
  have cz : cut G D + 2 = cut G X := by omega
  have low : S \ Q ⊆ roots G D := by
    intro x hx
    obtain ⟨xs,xq⟩ := mem_sdiff.mp hx
    obtain ⟨xw,dx⟩ := mem_filter.mp (sw xs)
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨xw,xq⟩,?_⟩
    have b := inside_split G qw x
    rw [away _ hx,dx,add_zero] at b
    exact b.symm
  have zero : twice G (S \ Q) = 0 := by
    apply zero_away
    intro x hx y hy xy
    have act := (all_active G h n hn p hm (gap:=1) (by omega) cz (by omega) deg (low hx) (low hy) xy).1
    have rd : r ∉ D := fun b => rw' (mem_sdiff.mp b).1
    exact (active_hit G h hn p cz deg rd md dr (low hx) (low hy) act).elim
      (disjoint_left.mp sm (mem_sdiff.mp hx).1) (disjoint_left.mp sm (mem_sdiff.mp hy).1)
  rw [walk_split G qs away,zero] at many
  omega

lemma big_live_walk {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : Finset V} {t : ℕ} (ok : t = 3 ∨ t = 4)
    (forest : ∀ P ⊆ D, WalkSet G P → P.Nonempty → P.card ≤ t ∧ twice G P < 2*P.card)
    (high : 18 ≤ twice G D) (size : (activeSet G D).card ≤ 12)
    {x : V} (act : x ∈ activeSet G D) :
    ∃ P ⊆ D, x ∈ P ∧ WalkSet G P ∧ P.card = t := by
  let L := activeSet G D
  have ld := active_sub G D
  have e := active_twice G D
  obtain ⟨P,pl,xp,w,_,c⟩ := walk_through G act
  have pd := Subset.trans pl ld
  obtain ⟨pc,pe⟩ := forest _ pd w ⟨_,xp⟩
  obtain ⟨k,hk⟩ := twice_even G P
  have f := walk_forest G (S:=L \ P) (r:=t)
    (fun _ b => forest _ (Subset.trans b (Subset.trans sdiff_subset ld)))
  have b := card_sdiff_of_subset pl
  have a := card_le_card pl
  unfold L at f
  have r := f.2.2.2.1
  have r' := f.2.2.2.2
  exact ⟨P,pd,xp,w,by omega⟩

lemma big_tight_forest {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : Finset V} {t : ℕ} (ok : t = 3 ∨ t = 4)
    (forest : ∀ P ⊆ D, WalkSet G P → P.Nonempty → P.card ≤ t ∧ twice G P < 2*P.card)
    (high : 18 ≤ twice G D) (size : (activeSet G D).card ≤ 12)
    {m : V} (miss : ∀ P ⊆ D, WalkSet G P → P.card = t → inside G P m = 0) :
    12 ≤ D.card - inside G D m := by
  let L := activeSet G D
  have l : L ⊆ D := active_sub G D
  have f := walk_forest G (S:=L) (r:=t) (fun _ a => forest _ (Subset.trans a l))
  have h := active_twice G D
  have a := f.2.2.2.1
  have b := f.2.2.2.2
  have e : inside G L m = 0 := by
    by_contra bad
    obtain ⟨x,hx,mx⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
    obtain ⟨P,ps,xp,p,pc⟩ := big_live_walk G ok forest high size hx
    have v : 0 < inside G P m := (inside_pos G).mpr ⟨x,xp,mx⟩
    exact v.ne' (miss _ ps p pc)
  have c := lower_inside G l m
  change twice G L = twice G D at h
  omega

lemma tree_live {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S P : Finset V}
    (forest : ∀ Q ⊆ S, WalkSet G Q → Q.Nonempty → Q.card ≤ 4 ∧ twice G Q < 2*Q.card)
    (ps : P ⊆ S) (walk : WalkSet G P) (pc : 3 ≤ P.card) (x : V) (xp : x ∈ P) :
    0 < inside G P x := by
  obtain ⟨a,b⟩ := delete_data G xp
  have e := (forest _ ps walk ⟨x,xp⟩).1
  have l : 2*P.card ≤ twice G P + 2 := by
    cases walk with
    | empty => simp
    | step _ _ l => exact l
  have f := (walk_forest G (S:=P.erase x) (r:=3) (by
    intro Q sub w ne
    have := card_le_card sub
    exact ⟨by omega,(forest _ (Subset.trans sub (Subset.trans (erase_subset _ _) ps)) w ne).2⟩)).2.2.2.1 rfl
  omega

lemma active_idem {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) : activeSet G (activeSet G D) = activeSet G D := by
  apply Subset.antisymm (active_sub _ _)
  intro x hx
  obtain ⟨xd,p⟩ := mem_filter.mp hx
  obtain ⟨y,yd,xy⟩ := (inside_pos G).mp p
  exact mem_filter.mpr ⟨hx,(inside_pos G).mpr ⟨y,mem_filter.mpr
    ⟨yd,(inside_pos G).mpr ⟨x,xd,xy.symm⟩⟩,xy⟩⟩

lemma active_split {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {P S D : Finset V} (ps : P ⊆ S) (ds : D ⊆ S)
    (away : ∀ x ∈ S \ P, inside G P x = 0) :
    (activeSet G D).card ≤ P.card + (activeSet G (S \ P)).card := by
  refine le_trans (card_le_card (show activeSet G D ⊆ P ∪ activeSet G (S \ P) from ?_))
    (card_union_le _ _)
  intro x hx
  obtain ⟨xd,pos⟩ := mem_filter.mp hx
  by_cases xp : x ∈ P
  · exact mem_union.mpr (.inl xp)
  have xr := mem_sdiff.mpr ⟨ds xd,xp⟩
  have i := inside_split G ps x
  have j := inside_mono G ds x
  rw [away x xr] at i
  exact mem_union.mpr (.inr (mem_filter.mpr ⟨xr,by omega⟩))

lemma two_special (h : Eight G) {W U T P : Finset V} {r w : V}
    (du : ∀ x ∈ U, 5 ≤ inside G U x)
    (eq : W = Uᶜ ∪ T) (pw : P ⊆ W)
    (low : ∀ x ∈ P, inside G W x = 5)
    (live : ∀ x ∈ P, 0 < inside G P x)
    (miss : ∀ x ∈ P, ¬ G.Adj r x)
    (rw' : r ∉ W)
    (wz : w ∉ insert r (W \ P)) (dw : 5 ≤ inside G (insert r (W \ P)) w) :
    2 ≤ inside G (insert r T) w := by
  have wp : w ∉ P := by
    intro a
    have b := inside_split G pw w
    rw [low w a] at b
    have c := live w a
    have r' : r ∉ W \ P := fun x => rw' (mem_sdiff.mp x).1
    have d := inside_erase G (mem_insert_self r (W \ P)) w
    rw [erase_insert r',if_neg (miss w a)] at d
    omega
  have wu : w ∈ U := by
    by_contra no
    apply wz
    apply mem_insert_of_mem
    exact mem_sdiff.mpr ⟨by rw [eq];exact mem_union.mpr (.inl (mem_compl.mpr no)),wp⟩
  have u : U \ insert r T ⊆ (insert r (W \ P))ᶜ := by
    intro x hx
    obtain ⟨xu,xf⟩ := mem_sdiff.mp hx
    apply mem_compl.mpr
    intro a
    rcases mem_insert.mp a with b|b
    · exact xf (mem_insert.mpr (.inl b))
    · have xw := (mem_sdiff.mp b).1
      rw [eq] at xw
      exact xf (mem_insert_of_mem ((mem_union.mp xw).resolve_left (fun e => mem_compl.mp e xu)))
  have i := inside_mono G u w
  have j := inside_add G h w (insert r (W \ P))
  have k := du w wu
  have l := inside_split G (show U ∩ insert r T ⊆ U from inter_subset_left) w
  rw [show U \ (U ∩ insert r T) = U \ insert r T by ext;simp] at l
  have m := inside_mono G (show U ∩ insert r T ⊆ insert r T from inter_subset_right) w
  omega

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

lemma four_live_limit (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U W T : Finset V} {v r : V}
    (p : FirstPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2)
    (ord : A.card = (Fintype.card V + 1)/2)
    (st : Strong G W) (cw : cut G W + 2 = cut G X)
    (eq : W = Uᶜ ∪ T) (f : Fan G W T) (du : ∀ x ∈ U, 5 ≤ inside G U x)
    (rw' : r ∉ W) {M S P : Finset V} (mw : M ⊆ W)
    (dr : inside G M r = 5) (sw : S ⊆ roots G W) (sm : Disjoint S M)
    (size : W.card = A.card+3)
    (miss : ∀ x ∈ S, ¬ G.Adj r x)
    (iso : ∀ x ∈ T, x ∈ S → inside G S x = 0)
    (forest : ∀ Q ⊆ S, WalkSet G Q → Q.Nonempty → Q.card ≤ 4 ∧ twice G Q < 2*Q.card)
    (ps : P ⊆ S) (walk : WalkSet G P) (pc : P.card = 4) :
    (activeSet G S).card ≤ 12 := by
  have bound : ∀ Q ⊆ S, WalkSet G Q → Q.card ≤ 4 ∧
      (Q.Nonempty → 2*Q.card ≤ twice G Q → Q.card ≤ 4-1) := by
    intro Q qs q
    rcases Q.eq_empty_or_nonempty with e|ne
    · subst Q;simp
    exact ⟨(forest _ qs q ne).1,fun _ bad => False.elim ((forest _ qs q ne).2.not_ge bad)⟩
  obtain ⟨_,away,res⟩ := walk_residual G (.inr rfl) bound ps walk (.inl pc)
  let Z := insert r (W \ P)
  obtain ⟨zc,cz,deg,dl⟩ := tree_exact G h n hn p hm height st cw rw' mw dr sw sm
    ps walk away (by omega)
  change Z.card = _ at zc
  have core : Core G Z := ⟨card_pos.mp (by omega),fun x hx => le_trans (by decide) (deg x hx)⟩
  obtain ⟨w,wz,dw⟩ := weak_point G (strong_weak G h hn core)
    (card_pos.mp (by rw [card_compl];omega))
  have w5 : 5 ≤ inside G Z w := by have := inside_add G h w Z;omega
  have pw := Subset.trans (Subset.trans ps sw) (show roots G W ⊆ W from filter_subset _ _)
  have live := tree_live G forest ps walk (by omega)
  have two := two_special G h du eq pw (fun _ a => (mem_filter.mp (sw (ps a))).2)
    live (fun _ a => miss _ (ps a)) rw' (mem_compl.mp wz) w5
  let D := activeSet G (S \ P)
  have ds : D ⊆ S := Subset.trans (active_sub _ _) sdiff_subset
  have pt : Disjoint P T := by
    apply disjoint_left.mpr
    intro x xp xt
    have := inside_mono G ps x
    have := live x xp
    have := iso x xt (ps xp)
    omega
  have dt : Disjoint D T := by
    apply disjoint_left.mpr
    intro x xd xt
    have := inside_mono G (show S \ P ⊆ S from sdiff_subset) x
    have b := (mem_filter.mp xd).2
    have := iso x xt (ds xd)
    omega
  have fz : insert r T ⊆ Z := by
    apply insert_subset_insert
    exact fun x a => mem_sdiff.mpr ⟨f.sub a,fun b => disjoint_left.mp pt b a⟩
  have dw' : D ⊆ W := Subset.trans (Subset.trans ds sw) (filter_subset _ _)
  have fd : Disjoint (insert r T) D := by
    apply disjoint_left.mpr
    intro x xf xd
    rcases mem_insert.mp xf with e|e
    · subst x;exact rw' (dw' xd)
    exact disjoint_left.mp dt xd e
  have hi : ∀ a ∈ insert r T, inside G D a ≤ 3 := by
    intro x hx
    rcases mem_insert.mp hx with e|xt
    · subst x
      have : inside G D r = 0 := Nat.eq_zero_of_not_pos fun a => by
        obtain ⟨b,bd,rb⟩ := (inside_pos G).mp a
        exact miss b (ds bd) rb
      omega
    have b := inside_split G f.sub x
    rw [f.low _ xt,fan_pair_deg G f _ xt] at b
    have sub : D ⊆ W \ T := fun _ a => mem_sdiff.mpr ⟨dw' a,disjoint_left.mp dt a⟩
    exact (inside_mono G sub x).trans (by omega)
  have cap := optimal_special G h n hn p hm height cz zc deg
    (Subset.trans (active_sub G (S \ P)) dl)
    (fun _ a => res _ (Subset.trans a (active_sub _ _))) (mem_compl.mp wz) w5 fz fd two
    (fun a ha _ _ _ => .inl (hi _ ha))
  rw [active_idem] at cap
  have a := active_split G ps (Subset.refl S) away
  omega

lemma dense_twenty_one (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A W : Finset V} {v : V}
    (p : FirstPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2)
    (ord : A.card = (Fintype.card V + 1)/2)
    (st : Strong G W) (cw : cut G W + 2 = cut G X)
    {r : V} (rw' : r ∉ W) {M S : Finset V} (mw : M ⊆ W)
    (dr : inside G M r = 5) (mc : M.card = 5) (em : 2 ≤ twice G M)
    (sw : S ⊆ roots G W)
    (size : W.card = A.card+3)
    (many : S.card = 21) (dense : 66 ≤ twice G S) :
    M ⊆ S ∧ twice G M ≤ 4 ∧ (S \ M).card = 16 ∧
      18 ≤ twice G (S \ M) ∧ twice G (S \ M) ≤ 20 ∧
      ∃ m ∈ M, inside G M m = 0 ∧ 28 ≤ twice G (S \ M) + 2*inside G (S \ M) m := by
  let I := S ∩ M
  let D := S \ M
  have im : I ⊆ M := inter_subset_right
  have is' : I ⊆ S := inter_subset_left
  have ds : D ⊆ S := sdiff_subset
  have sm : Disjoint D M := disjoint_left.mpr fun _ a => (mem_sdiff.mp a).2
  have max := card_le_card im
  have eq : S \ I = D := by ext;simp [I,D]
  have dc : D.card + I.card = S.card := card_sdiff_add_card_inter _ _
  have cost : across G I S ≤ I.card*5 := by
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    exact fun x hx => (inside_mono G (Subset.trans sw (filter_subset _ _)) x).trans
      (mem_filter.mp (sw (is' hx))).2.le
  have edge := twice_diff G is'
  rw [eq] at edge
  have cover : I.card = 5 → I = M := fun a => eq_of_subset_of_card_le im (by omega)
  have lower : I.card = 5 → 2 ≤ twice G I := fun a => (cover a).symm ▸ em
  have cap : twice G D ≤ 20 ∨ 3*twice G D ≤ 4*D.card := by
    by_cases high : twice G D ≤ 20
    · exact .inl high
    have forest := forest_bound G h n hn p hm height ord st cw rw' mw dr
      (Subset.trans ds sw) sm (.inr rfl) (by omega) (by omega)
    exact .inr ((walk_forest G forest).2.2.2.1 rfl)
  obtain ⟨w,hw⟩ := twice_even G D
  have i := cover (by omega)
  have ms : M ⊆ S := i ▸ is'
  have sz := Subset.trans sw (show roots G W ⊆ W from filter_subset _ _)
  rw [i] at edge cost dc
  change M ⊆ S ∧ twice G M ≤ 4 ∧ D.card = 16 ∧
      18 ≤ twice G D ∧ twice G D ≤ 20 ∧
      ∃ m ∈ M, inside G M m = 0 ∧ 28 ≤ twice G D + 2*inside G D m
  refine ⟨ms,by omega,by omega,by omega,by omega,?_⟩
  have iso : ∃ m ∈ M, inside G M m = 0 := by
    by_contra! bad
    have t := sum_le_sum (show ∀ m ∈ M, 1 ≤ inside G M m from
      fun m a => Nat.pos_of_ne_zero (bad m a))
    rw [sum_const,smul_eq_mul] at t
    change M.card * 1 ≤ twice G M at t
    omega
  obtain ⟨m,mem,low⟩ := iso
  have t : across G (M.erase m) S ≤ (M.erase m).card * 5 := by
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    exact fun x hx => (inside_mono G sz x).trans
      (mem_filter.mp (sw (ms (mem_erase.mp hx).2))).2.le
  have k := sum_erase_add M (inside G S) mem
  change across G (M.erase m) S + inside G S m = across G M S at k
  rw [inside_split G ms m,low] at k
  change across G (M.erase m) S + (inside G D m + 0) = across G M S at k
  rw [card_erase_of_mem mem] at t
  exact ⟨m,mem,low,by omega⟩

lemma pin_here (h : Eight G) {T Z : Finset V} (f : Fan G Z T)
    {r : V} (_hr : r ∈ Zᶜ) (dr : inside G Zᶜ r ≤ 3) (meet : 2 ≤ inside G T r) :
    ∃ M ⊆ Z, M.card = 5 ∧ inside G M r = 5 ∧ 2 ≤ twice G M ∧ links G T r ⊆ M := by
  have tr : 2 ≤ (links G T r).card := by rw [link_card]; exact meet
  have sz : 5 ≤ (links G Z r).card := by
    rw [link_card]
    have := inside_add G h r Z
    omega
  have sub : links G T r ⊆ links G Z r := filter_subset_filter _ f.sub
  obtain ⟨M,pm,mz,mc⟩ := exists_subsuperset_card_eq sub
    (by rw [link_card];have := inside_card G T r;have := f.size;omega) sz
  refine ⟨M,Subset.trans mz (filter_subset _ _),mc,
    (inside_universal G (fun _ hw => (mem_filter.mp (mz hw)).2.symm)).trans mc,?_,pm⟩
  obtain ⟨x,hx,y,hy,yx⟩ := two_in tr
  have xy := f.adj _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 yx.symm
  have pos := (inside_pos G).mpr (show ∃ y ∈ M, G.Adj x y from ⟨y,pm hy,xy⟩)
  have s := sum_erase_add M (inside G M) (pm hx)
  obtain ⟨k,hk⟩ := twice_even G M
  unfold twice at hk ⊢
  omega

lemma triangle_missed (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U T : Finset V} {v r : V} (p : FirstPivot G X v)
    (hm : Densest G A) (height : cut G X = cut G A + 2)
    (f : Fan G U T) (uc : U.card = A.card) (du : ∀ x ∈ U, 5 ≤ inside G U x)
    (hr : r ∈ (Uᶜ ∪ T)ᶜ) (low : inside G (Uᶜ ∪ T)ᶜ r ≤ 3)
    (meet : 2 ≤ inside G T r) {M : Finset V}
    (mark : links G T r ⊆ M) (em : twice G M ≤ 4) (dm : inside G M r = 5)
    (mw : M ⊆ Uᶜ ∪ T)
    (no : ¬ ∃ T', Fan G U T' ∧ ∃ a ∈ Uᶜ ∪ T', inside G (Uᶜ ∪ T') a = 4) :
    inside G (Uᶜ ∪ T)ᶜ r = 3 ∧
    (∀ x ∈ (Uᶜ ∪ T) \ M, ¬ G.Adj r x) ∧
    ∃ z ∈ T, z ∉ M ∧
      ∀ b ∈ T, b ∈ roots G (Uᶜ ∪ T) \ M → inside G (roots G (Uᶜ ∪ T) \ M) b = 0 := by
  have rev := fan_reverse G h hn f
  have et := (fan_contacts G f (empty_subset _)).1
  have out : ¬ T ⊆ M := fun sub => by have := twice_mono G sub;omega
  obtain ⟨z,zt,zm⟩ := not_subset.mp out
  have rz : ¬ G.Adj r z := fun a => zm (mark (mem_filter.mpr ⟨zt,a⟩))
  have rt : inside G T r = 2 := by
    have a := inside_card G T r
    have b := f.size
    have d : inside G T r ≠ T.card := fun t => rz (all_links G t z zt)
    omega
  have tn : ∀ y ∈ T, y ≠ z → y ∈ M := by
    have c := inside_erase G zt r
    rw [if_neg (fun a => rz a.symm)] at c
    have e : inside G (T.erase z) r = (T.erase z).card := by
      rw [card_erase_of_mem zt,f.size];omega
    exact fun y yt yz => mark (mem_filter.mpr ⟨yt,all_links G e _ (mem_erase.mpr ⟨yz,yt⟩)⟩)
  have dr : inside G (Uᶜ ∪ T) r = 5 := by
    have ru : r ∈ U := by
      by_contra bad
      exact mem_compl.mp hr (mem_union.mpr (.inl (mem_compl.mpr bad)))
    have deg := du r ru
    have b := inside_add G h r U
    have d := inside_split G rev.sub r
    rw [show (Uᶜ ∪ T) \ T = Uᶜ by ext y;have : y ∈ T → y ∈ U := fun o => f.sub o;simp;tauto] at d
    have := inside_add G h r (Uᶜ ∪ T)
    omega
  have miss : ∀ x ∈ (Uᶜ ∪ T) \ M, ¬ G.Adj r x := by
    intro x hx rx
    have e := inside_split G mw r
    have c := (inside_pos G).mpr (show ∃ y ∈ (Uᶜ ∪ T) \ M, G.Adj r y from ⟨x,hx,rx⟩)
    omega
  refine ⟨by have := inside_add G h r (Uᶜ ∪ T);omega,miss,z,zt,zm,?_⟩
  intro b bt bo
  have bz : b = z := Classical.byContradiction fun t => (mem_sdiff.mp bo).2 (tn b bt t)
  subst b
  apply Nat.eq_zero_of_not_pos
  intro pos
  obtain ⟨a,ha,za⟩ := (inside_pos G).mp pos
  obtain ⟨aw,da⟩ := mem_filter.mp (mem_sdiff.mp ha).1
  have am := (mem_sdiff.mp ha).2
  have at' : a ∉ T := fun y => am (tn a y za.ne.symm)
  have ra := miss a (mem_sdiff.mpr ⟨aw,am⟩)
  obtain ⟨f',a',d'⟩ := exchange_triangle G h n hn p hm height f uc du hr low rt zt rz aw at' da za ra
  exact no ⟨_,f',a,a',d'⟩

lemma short_forest (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U W T : Finset V} {v r m : V}
    (p : FirstPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2)
    (ord : A.card = (Fintype.card V + 1)/2)
    (st : Strong G W) (cw : cut G W + 2 = cut G X)
    (eq : W = Uᶜ ∪ T) (f : Fan G W T) (du : ∀ x ∈ U, 5 ≤ inside G U x)
    (rw' : r ∉ W) {M D : Finset V} (mw : M ⊆ W)
    (dr : inside G M r = 5) (ds : D ⊆ roots G W \ M)
    (size : W.card = A.card+3)
    (miss : ∀ x ∈ W \ M, ¬ G.Adj r x)
    (iso : ∀ x ∈ T, x ∈ roots G W \ M → inside G (roots G W \ M) x = 0)
    (mem : m ∈ M) (ml : inside G W m = 5) (mi : inside G M m = 0)
    (dc : D.card = 16) (many : 18 ≤ twice G D)
    (use : 28 ≤ twice G D + 2*inside G D m) :
    ∀ Q ⊆ roots G W \ M, WalkSet G Q → Q.Nonempty →
      Q.card ≤ 3 ∧ twice G Q < 2*Q.card := by
  let S := roots G W \ M
  have sw : S ⊆ roots G W := sdiff_subset
  have sm : Disjoint S M := disjoint_left.mpr fun _ a => (mem_sdiff.mp a).2
  have forest := cycle_free G h n hn p hm height st cw rw' mw dr sw sm size
    (many.trans (twice_mono G ds))
  intro Q qs q ne
  obtain ⟨pc,pe⟩ := forest _ qs q ne
  refine ⟨?_,pe⟩
  by_contra! large
  have skip : ∀ x ∈ S, ¬ G.Adj r x := fun x a => miss x (mem_sdiff.mpr
    ⟨(mem_filter.mp (sw a)).1,(mem_sdiff.mp a).2⟩)
  have cap := four_live_limit G h n hn p hm height ord st cw eq f du rw' mw dr
    sw sm size skip iso forest qs q (by omega)
  have ad : activeSet G D ⊆ activeSet G S := by
    intro x a
    obtain ⟨xd,pos⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨ds xd,pos.trans_le (inside_mono G ds x)⟩
  have bound := (card_le_card ad).trans cap
  have edge := (walk_forest G (S:=activeSet G D) (r:=4)
    (fun _ a => forest _ (Subset.trans a (Subset.trans (active_sub G D) ds)))).2.2.2.2 rfl
  rw [active_twice] at edge
  have pin : ∀ P ⊆ D, WalkSet G P → P.card = 4 → inside G P m = 0 :=
    fun P pd walk full => pinned_miss G h n hn p hm (gap:=1) (by omega) st cw
      rw' mw dr mem ml mi (Subset.trans pd ds) walk (by omega)
  have charge := big_tight_forest G (.inr rfl) (fun _ a => forest _ (Subset.trans a ds))
    many bound pin
  omega

structure ShortInfo (W S M : Finset V) (r m : V) : Prop where
  marked : M ⊆ S
  degree : inside G M r = 5
  count : M.card = 5
  miss : ∀ x ∈ W \ M, ¬ G.Adj r x
  out : inside G Wᶜ r = 3
  mem : m ∈ M
  empty : inside G M m = 0
  charge : 28 ≤ twice G (S \ M) + 2*inside G (S \ M) m
  size : (S \ M).card = 16
  heavy : 18 ≤ twice G (S \ M)
  iso : ∃ z ∈ S \ M, inside G (S \ M) z = 0
  forest : ∀ Q ⊆ roots G W \ M, WalkSet G Q → Q.Nonempty →
      Q.card ≤ 3 ∧ twice G Q < 2*Q.card

lemma short_info (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U W T S : Finset V} {v r : V}
    (p : FirstPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2)
    (ord : A.card = (Fintype.card V + 1)/2)
    (st : Strong G W) (cw : cut G W + 2 = cut G X)
    (eq : W = Uᶜ ∪ T) (f : Fan G U T) (uc : U.card = A.card) (du : ∀ x ∈ U, 5 ≤ inside G U x)
    (size : W.card = A.card+3)
    (sw : S ⊆ roots G W) (ts : T ⊆ S) (sc : S.card = 21) (dense : 66 ≤ twice G S)
    (no : ¬ ∃ T', Fan G U T' ∧ ∃ a ∈ Uᶜ ∪ T', inside G (Uᶜ ∪ T') a = 4)
    (hr : r ∈ Wᶜ) (low : inside G Wᶜ r ≤ 3) (meet : 2 ≤ inside G T r) :
    ∃ M m, ShortInfo G W S M r m := by
  subst W
  have rev := fan_reverse G h hn f
  obtain ⟨M,mw,mc,dr,em,mark⟩ := pin_here G h rev hr low meet
  obtain ⟨ms,me,dc,many,_,m,mem,empty,charge⟩ := dense_twenty_one G h n hn p hm height
    ord st cw (mem_compl.mp hr) mw dr mc em sw size sc dense
  obtain ⟨d,miss,z,zt,zm,iso⟩ := triangle_missed G h n hn p hm height f uc du hr low meet
    mark me dr mw no
  have ds : S \ M ⊆ roots G (Uᶜ ∪ T) \ M := fun _ a =>
    mem_sdiff.mpr ⟨sw (mem_sdiff.mp a).1,(mem_sdiff.mp a).2⟩
  have zd := mem_sdiff.mpr ⟨ts zt,zm⟩
  have iz := (inside_mono G ds z).trans (iso z zt (ds zd)).le
  exact ⟨M,m,ms,dr,mc,miss,d,mem,empty,charge,dc,many,⟨z,zd,Nat.eq_zero_of_le_zero iz⟩,
    short_forest G h n hn p hm height ord st cw rfl rev du (mem_compl.mp hr) mw dr ds size
      miss iso mem (mem_filter.mp (sw (ms mem))).2 empty dc many charge⟩

lemma path_good (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A Z D : Finset V} {v : V}
    (p : FirstPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2)
    (ord : A.card = (Fintype.card V + 1)/2)
    (st : Strong G Z) (cw : cut G Z ≤ cut G A)
    (zc : Z.card = A.card+1) (dl : D ⊆ roots G Z) (many : 14 ≤ twice G D)
    (forest : ∀ Q ⊆ D, WalkSet G Q → Q.Nonempty →
      Q.card ≤ 3 ∧ twice G Q < 2*Q.card) :
    ∀ x ∈ Z, 5 ≤ inside G Z x := by
  intro x hx
  by_contra! bad
  have e := erase_degree G h hx
  have s : Strong G (Z.erase x) := by
    by_contra w
    rcases pivot_transition G h n p.1 st hx w with t|t
    · omega
    · have := p.1.2 _ _ t;omega
  have c : (Z.erase x).card = A.card := by rw [card_erase_of_mem hx];omega
  have i := hm _ c
  have j := degree_count G h (Z.erase x)
  have k := degree_count G h A
  have cut' : cut G (Z.erase x) = cut G A := by omega
  have deg := (strong_optimal G h n hn p.1 hm height s c.le cut').2
  have low : D ⊆ roots G (Z.erase x) := by
    intro y yd
    obtain ⟨yz,dy⟩ := mem_filter.mp (dl yd)
    have yx : y ≠ x := by rintro rfl;omega
    have a := inside_erase G hx y
    have b := mem_erase.mpr ⟨yx,yz⟩
    have := deg y b
    exact mem_filter.mpr ⟨b,by omega⟩
  have := optimal_forest G h n hn p hm height ord cut' c deg low (.inl rfl) forest
  omega

lemma mark_walk (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X W S M P : Finset V} {v r m : V}
    (p : MinPivot G X v) (st : Strong G W) (cw : cut G W + 2 = cut G X)
    (sw : S ⊆ roots G W) (rw' : r ∉ W) (a : ShortInfo G W S M r m)
    (ps : P ⊆ S \ M) (walk : WalkSet G P) :
    Strong G (W \ P) ∧ cut G (W \ P) ≤ cut G X ∧
    M ⊆ W \ P ∧ P ⊆ W := by
  have sz := Subset.trans sw (show roots G W ⊆ W from filter_subset _ _)
  have pw : P ⊆ W := Subset.trans (Subset.trans ps sdiff_subset) sz
  have mw : M ⊆ W \ P := fun _ b => mem_sdiff.mpr ⟨sz (a.marked b),
    fun c => (mem_sdiff.mp (ps c)).2 b⟩
  have low : ∀ x ∈ P, inside G W x = 5 :=
    fun _ b => (mem_filter.mp (sw (mem_sdiff.mp (ps b)).1)).2
  have mark : 5 ≤ inside G (W \ P) r := a.degree.ge.trans (inside_mono G mw r)
  obtain ⟨s,c⟩ := walk_strong G h n hn p st cw rw' pw low mark walk
  exact ⟨s,c,mw,pw⟩

lemma path_core (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A W S M P : Finset V} {v r m : V}
    (p : FirstPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2)
    (ord : A.card = (Fintype.card V + 1)/2)
    (st : Strong G W) (cw : cut G W + 2 = cut G X)
    (size : W.card = A.card+3) (sw : S ⊆ roots G W) (rw' : r ∉ W)
    (a : ShortInfo G W S M r m)
    (ps : P ⊆ S \ M) (walk : WalkSet G P) (pc : P.card = 3)
    (away : ∀ x ∈ (S \ M) \ P, inside G P x = 0) :
    Core G (W \ insert m P) := by
  obtain ⟨s,c,md,pw⟩ := mark_walk G h n hn p.1 st cw sw rw' a ps walk
  let Z := insert r (W \ P)
  have ro : r ∉ W \ P := fun b => rw' (mem_sdiff.mp b).1
  have rz := mem_insert_self r (W \ P)
  have er : Z.erase r = W \ P := erase_insert ro
  have cz := erase_degree G h rz
  have i := inside_erase G rz r
  change inside G Z r = _ + inside G (Z.erase r) r at i
  rw [er] at i
  change cut G (Z.erase r) + 8 = cut G Z + 2*inside G Z r at cz
  rw [er] at cz
  have l := a.degree.ge.trans (inside_mono G md r)
  have zc : Z.card = A.card+1 := by
    unfold Z;rw [card_insert_of_notMem ro,card_sdiff_of_subset pw];omega
  have sub : S \ M ⊆ roots G W \ M :=
    fun _ b => mem_sdiff.mpr ⟨sw (mem_sdiff.mp b).1,(mem_sdiff.mp b).2⟩
  have forest := fun Q (qs : Q ⊆ S \ M) => a.forest Q (Subset.trans qs sub)
  have me := a.heavy
  rw [walk_split G ps away] at me
  have f := (forest P ps walk (card_pos.mp (by omega))).2
  obtain ⟨k,hk⟩ := twice_even G P
  have low : (S \ M) \ P ⊆ roots G Z := by
    intro y hy
    obtain ⟨yd,yp⟩ := mem_sdiff.mp hy
    obtain ⟨ys,ym⟩ := mem_sdiff.mp yd
    obtain ⟨yw,dy⟩ := mem_filter.mp (sw ys)
    have j := inside_erase G rz y
    change inside G Z y = _ + inside G (Z.erase r) y at j
    rw [er,if_neg (a.miss y (mem_sdiff.mpr ⟨yw,ym⟩))] at j
    have u := inside_split G pw y
    rw [away _ hy] at u
    exact mem_filter.mpr ⟨mem_insert_of_mem (mem_sdiff.mpr ⟨yw,yp⟩),by omega⟩
  have zs : Strong G Z := strong_mono G s (subset_insert _ _)
  have deg := path_good G h n hn p hm height ord zs (by omega) zc low (by omega)
    (fun _ b => forest _ (Subset.trans b sdiff_subset))
  have eq : W \ insert m P = (W \ P).erase m := by ext;simp;tauto
  rw [eq]
  refine ⟨card_pos.mp (by rw [card_erase_of_mem (md a.mem),card_sdiff_of_subset pw];omega),?_⟩
  intro y hy
  have yz : y ∈ Z := mem_insert_of_mem (mem_erase.mp hy).2
  have b := deg y yz
  have j := inside_erase G rz y
  change inside G Z y = _ + inside G (Z.erase r) y at j
  rw [er] at j
  have u := inside_erase G (md a.mem) y
  by_cases ym : y ∈ M
  · have my : ¬ G.Adj m y := fun adj =>
      ((inside_pos G).mpr ⟨y,ym,adj⟩).ne' a.empty
    rw [if_neg my] at u
    split at j <;> omega
  · have yw := (mem_sdiff.mp (mem_erase.mp hy).2).1
    rw [if_neg (a.miss y (mem_sdiff.mpr ⟨yw,ym⟩))] at j
    split at u <;> omega

lemma unmarked_four (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {W S P : Finset V} (sw : S ⊆ roots G W)
    (all : ∀ w ∈ Wᶜ, inside G Wᶜ w ≤ 3 → ∃ N b, ShortInfo G W S N w b)
    (ps : P ⊆ S) (walk : WalkSet G P) (pc : P.card = 4) (core : Core G (W \ P))
    (live : ∀ x ∈ P, 0 < inside G P x) : False := by
  have pw := Subset.trans (Subset.trans ps sw) (show roots G W ⊆ W from filter_subset _ _)
  have eq : (W \ P)ᶜ = Wᶜ ∪ P := by ext;simp;tauto
  have sub : Wᶜ ⊆ (W \ P)ᶜ := by rw [eq];exact subset_union_left
  have ne : (W \ P)ᶜ.Nonempty := by
    rw [eq]
    exact (card_pos.mp (show 0 < P.card by omega)).mono subset_union_right
  obtain ⟨w,hw,dw⟩ := weak_point G (strong_weak G h hn core) ne
  have wp : w ∉ P := by
    intro a
    have c := live w a
    have i := inside_split G pw w
    rw [(mem_filter.mp (sw (ps a))).2] at i
    have j := inside_add G h w (W \ P)
    omega
  have ww : w ∈ Wᶜ := by rw [eq] at hw;exact (mem_union.mp hw).resolve_right wp
  obtain ⟨N,b,t⟩ := all w ww (by have := inside_mono G sub w;omega)
  have low := t.out
  have i := inside_add G h w W
  have j := inside_add G h w (W \ P)
  have k := inside_split G pw w
  have pn : P ⊆ roots G W \ N := by
    intro x xp
    refine mem_sdiff.mpr ⟨sw (ps xp),?_⟩
    intro xn
    have wx := all_links G (t.degree.trans t.count.symm) x xn
    have pos := (inside_pos G).mpr ⟨x,xp,wx⟩
    omega
  have := (t.forest P pn walk (card_pos.mp (by omega))).1
  omega

lemma path_miss (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A W S M P : Finset V} {v r m : V}
    (p : FirstPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2)
    (ord : A.card = (Fintype.card V + 1)/2)
    (st : Strong G W) (cw : cut G W + 2 = cut G X)
    (size : W.card = A.card+3) (sw : S ⊆ roots G W) (rw' : r ∉ W)
    (all : ∀ w ∈ Wᶜ, inside G Wᶜ w ≤ 3 → ∃ N b, ShortInfo G W S N w b)
    (a : ShortInfo G W S M r m)
    (ps : P ⊆ S \ M) (walk : WalkSet G P) (pc : P.card = 3)
    : inside G P m = 0 := by
  have e : 2*P.card ≤ twice G P + 2 := by
    cases walk with
    | empty => simp
    | step _ _ b => exact b
  have sub : S \ M ⊆ roots G W \ M :=
    fun _ b => mem_sdiff.mpr ⟨sw (mem_sdiff.mp b).1,(mem_sdiff.mp b).2⟩
  have grow : ∀ x ∉ P, 0 < inside G P x → WalkSet G (insert x P) := by
    intro x xp pos
    apply WalkSet.step walk xp
    rw [card_insert_of_notMem xp,twice_insert G xp]
    omega
  have away : ∀ x ∈ (S \ M) \ P, inside G P x = 0 := by
    intro x hx
    obtain ⟨xd,xp⟩ := mem_sdiff.mp hx
    apply Nat.eq_zero_of_not_pos
    intro pos
    have c := (a.forest _ (insert_subset (sub xd) (Subset.trans ps sub)) (grow _ xp pos)
      (insert_nonempty _ _)).1
    rw [card_insert_of_notMem xp] at c
    omega
  have core := path_core G h n hn p hm height ord st cw size sw rw' a ps walk pc away
  have mp : m ∉ P := fun b => (mem_sdiff.mp (ps b)).2 a.mem
  apply Nat.eq_zero_of_not_pos
  intro pos
  apply unmarked_four G h hn sw all (insert_subset (a.marked a.mem) (Subset.trans ps sdiff_subset))
    (grow m mp pos) (by rw [card_insert_of_notMem mp,pc]) core
  intro x hx
  refine lt_of_lt_of_le ?_ (inside_mono G (subset_insert m P) x)
  rcases mem_insert.mp hx with hx|hx
  · subst x;exact pos
  refine tree_live G (S:=roots G W \ M) ?_ (Subset.trans ps sub) walk pc.ge x hx
  intro Q qs q ne
  have b := a.forest _ qs q ne
  exact ⟨b.1.trans (by decide),b.2⟩

lemma pair_miss (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A W S M P : Finset V} {v r m : V}
    (p : FirstPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2)
    (st : Strong G W) (cw : cut G W + 2 = cut G X)
    (size : W.card = A.card+3) (sw : S ⊆ roots G W) (rw' : r ∉ W)
    (a : ShortInfo G W S M r m)
    (ps : P ⊆ S \ M) (walk : WalkSet G P) (pc : P.card = 2)
    : inside G P m ≤ 1 := by
  obtain ⟨s,c,md,pw⟩ := mark_walk G h n hn p.1 st cw sw rw' a ps walk
  have mm := md a.mem
  have low := (mem_filter.mp (sw (a.marked a.mem))).2
  have im := inside_split G pw m
  by_contra! high
  have small : inside G (W \ P) m < 4 := by omega
  have ss := strong_erase G s small
  have yc : ((W \ P).erase m).card = A.card := by
    rw [card_erase_of_mem mm,card_sdiff_of_subset pw];omega
  have eq := erase_degree G h mm
  have ca := degree_count G h A
  have cb := degree_count G h ((W \ P).erase m)
  have dens := hm _ yc
  have good := (strong_optimal G h n hn p.1 hm height ss yc.le (by omega)).2
  have sub : S \ M ⊆ roots G W \ M :=
    fun _ b => mem_sdiff.mpr ⟨sw (mem_sdiff.mp b).1,(mem_sdiff.mp b).2⟩
  have forest := fun Q (qs : Q ⊆ S \ M) => a.forest Q (Subset.trans qs sub)
  have bound := (walk_forest G forest).2.2.2.1 rfl
  rw [a.size] at bound
  have use := a.charge
  have ip := inside_card G P m
  have i := inside_split G ps m
  obtain ⟨y,hy,my⟩ := (inside_pos G).mp
    (show 0 < inside G ((S \ M) \ P) m from by omega)
  obtain ⟨yd,yp⟩ := mem_sdiff.mp hy
  obtain ⟨yw,dy⟩ := mem_filter.mp (sw (mem_sdiff.mp yd).1)
  have ye := mem_erase.mpr ⟨my.ne.symm,mem_sdiff.mpr ⟨yw,yp⟩⟩
  have j := inside_erase G mm y
  rw [if_pos my] at j
  have k := inside_mono G (show W \ P ⊆ W from sdiff_subset) y
  have := good y ye
  omega

lemma path_weight {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : Finset V} {m : V}
    (forest : ∀ Q ⊆ D, WalkSet G Q → Q.Nonempty → Q.card ≤ 3 ∧ twice G Q < 2*Q.card)
    (pair : ∀ P ⊆ D, WalkSet G P → P.card = 2 → inside G P m ≤ 1)
    (path : ∀ P ⊆ D, WalkSet G P → P.card = 3 → inside G P m = 0) :
    3*twice G D + 2*inside G D m ≤ 4*D.card := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with eq|⟨x,hx⟩
    · simp [eq,twice,inside]
    obtain ⟨P,ps,xp,w,_,e⟩ := walk_through G hx
    have sub : D \ P ⊆ D := sdiff_subset
    have lt : D \ P ⊂ D := ⟨sub,fun a => (mem_sdiff.mp (a hx)).2 xp⟩
    have l := ih _ lt (fun _ a => forest _ (Subset.trans a sub))
      (fun _ a => pair _ (Subset.trans a sub)) (fun _ a => path _ (Subset.trans a sub))
    have ne : P.Nonempty := ⟨x,xp⟩
    obtain ⟨pc,pe⟩ := forest P ps w ne
    have b := pair P ps w
    have c := path P ps w
    have d := card_sdiff_of_subset ps
    have f := card_le_card ps
    have i := inside_split G ps m
    have j := inside_card G P m
    obtain ⟨k,hk⟩ := twice_even G P
    omega

lemma short_swap (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U W T S : Finset V} {v : V}
    (p : FirstPivot G X v) (hm : Densest G A) (height : cut G X = cut G A + 2)
    (ord : A.card = (Fintype.card V + 1)/2)
    (st : Strong G W) (cw : cut G W + 2 = cut G X)
    (eq : W = Uᶜ ∪ T) (f : Fan G U T) (uc : U.card = A.card) (du : ∀ x ∈ U, 5 ≤ inside G U x)
    (size : W.card = A.card+3)
    (sw : S ⊆ roots G W) (ts : T ⊆ S) (sc : S.card = 21) (dense : 66 ≤ twice G S)
    (ww : Weak G Wᶜ) (l : Fan G W T)
    (meet : ∀ x ∈ Wᶜ, inside G Wᶜ x ≤ 3 → 2 ≤ inside G T x) :
    ∃ T', Fan G U T' ∧ ∃ a ∈ Uᶜ ∪ T', inside G (Uᶜ ∪ T') a = 4 := by
  by_contra no
  have all : ∀ w ∈ Wᶜ, inside G Wᶜ w ≤ 3 → ∃ N b, ShortInfo G W S N w b :=
    fun w hw low => short_info G h n hn p hm height ord st cw eq f uc du size sw ts sc dense no
      hw low (meet _ hw low)
  obtain ⟨r,hr,low,_⟩ := all_pins G h l ww meet
  obtain ⟨M,m,a⟩ := all r hr low
  have sub : S \ M ⊆ roots G W \ M :=
    fun _ b => mem_sdiff.mpr ⟨sw (mem_sdiff.mp b).1,(mem_sdiff.mp b).2⟩
  obtain ⟨z,zd,iz⟩ := a.iso
  have small := erase_subset z (S \ M)
  have pair := fun {P : Finset V} => pair_miss (P:=P) G h n hn p hm height st cw size sw (mem_compl.mp hr) a
  have bound := path_weight G (D:=(S \ M).erase z) (m:=m)
    (fun _ b => a.forest _ (Subset.trans b (Subset.trans small sub)))
    (fun _ b => pair (Subset.trans b small))
    (fun _ b => path_miss G h n hn p hm height ord st cw size sw (mem_compl.mp hr) all a
      (Subset.trans b small))
  obtain ⟨u,e⟩ := delete_data G zd
  have i := inside_erase G zd m
  have c := a.charge
  have d := a.size
  have j := a.heavy
  split at i <;> omega

set_option maxHeartbeats 3000000 in
lemma small_numbers {b g d p q j k u v : ℕ} (hg : g ≤ 1)
    (large : 43 ≤ b)
    (z : PrefixTest b g g d p q j k u v) :
    20 ≤ p ∧ 2 ≤ k ∧ 5 ≤ j ∧
    (k = 2 → (1+2*g+d-u = 2 ∧ 43 + v ≤ 3*q-14) ∨
      (g = 1 ∧ q ≥ 20 ∧ ((1+2*g+d-u = 3 ∧ v ≤ 1) ∨ (1+2*g+d-u = 4 ∧ v = 0)))) := by
  obtain ⟨a,c,e,f,i,l,s,m,w,x,y⟩ := z
  have first : 2*p+3 ≤ 5*j + 22 := by
    rw [show 1+g-g = 1 by omega] at x
    unfold markedCap at x
    dsimp only at x
    split_ifs at x <;> omega
  have pq : 20 ≤ p ∧ 19 ≤ q ∧ 5 ≤ j := by omega
  have pos : 1 ≤ 1+g+g+d-u := by omega
  unfold markedCap componentCap at y
  dsimp only at y
  split_ifs at y <;> omega

set_option maxHeartbeats 4000000 in
lemma small_exchange (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U T W Q : Finset V} {x : V} {gap : ℕ} (first : FirstPivot G X x)
    (hm : Densest G A) (ord : A.card = (Fintype.card V + 1)/2)
    (height : cut G X = cut G A + 2*gap)
    (f : Fan G U T) (uc : U.card+gap = A.card+1) (du : ∀ z ∈ U, 5 ≤ inside G U z)
    (l : Fan G W T) (dw : ∀ z ∈ W, 5 ≤ inside G W z) (ww : Weak G Wᶜ)
    (meet : ∀ x ∈ Wᶜ, inside G Wᶜ x ≤ 3 → 2 ≤ inside G T x)
    (path : Trimming G T (Uᶜ ∪ T) W) (q : Peel G ((Uᶜ ∪ T) \ T) Q)
    (ok : (W.card+gap = A.card+2 ∧ 57 ≤ 2*Q.card+(Q ∩ W).card) ∨
      (gap = 1 ∧ 20 ≤ Q.card ∧ ((W.card = A.card+2 ∧ 19 ≤ (Q ∩ W).card) ∨
      (W.card = A.card+3 ∧ (Q ∩ W).card = Q.card))))
    (k : highCount G (Q ∩ W) W = 2) :
    (∀ a ∈ Uᶜ ∪ T, 5 ≤ inside G (Uᶜ ∪ T) a) ∧
    ∃ T', Fan G U T' ∧ ∃ a ∈ Uᶜ ∪ T', inside G (Uᶜ ∪ T') a = 4 := by
  have a := peel_density G h path l subset_union_right q
  have sub : Q ∩ W ⊆ W \ T := fun _ hy =>
    mem_sdiff.mpr ⟨(mem_inter.mp hy).2,(mem_sdiff.mp (q.sub (mem_inter.mp hy).1)).2⟩
  obtain ⟨S,s,ts,sc,lo⟩ := high_delete_with G l dw sub
  have le := card_le_card (show Q ∩ W ⊆ Q from inter_subset_left)
  obtain ⟨r,hr,low,M,mw,mc,dr,em,mark⟩ := all_pins G h l ww meet
  have st : Strong G W := ⟨W,Subset.rfl,card_pos.mp (by omega),fun z hz => le_trans (by decide) (dw z hz)⟩
  have full := (fan_height G h first l).2
  rcases ok with ⟨size,cap⟩|⟨one,many,choice⟩
  · exact False.elim (two_dense_false G h n hn first hm height st full (mem_compl.mp hr)
      mw dr mc s size (by omega))
  subst gap
  rcases choice with ⟨size,cap⟩|⟨size,cap⟩
  · exact False.elim (three_dense_false G h n hn first hm (by omega) ord st full
      (mem_compl.mp hr) mw dr mc em s size (by omega) (by omega) (by omega))
  by_cases large : 21 ≤ Q.card
  · exact force_exchange G h n hn first hm ord (by omega) f (by omega) du l dw ww meet
      path q (t:=4) (.inr rfl) (by omega) (by omega) k
  have eq : W = Uᶜ ∪ T := by
    apply eq_of_subset_of_card_le (trim_cut G h path).1
    have := card_union_le Uᶜ T
    rw [card_compl,f.size] at this
    omega
  subst W
  exact ⟨dw,short_swap G h n hn first hm (by omega) ord st full rfl f (by omega) du size
    s ts (by omega) (by omega) ww l meet⟩

set_option maxHeartbeats 5000000 in
lemma rotation_choice (h : Eight G) (n : 86 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U T : Finset V} {x : V} {gap : ℕ} (first : FirstPivot G X x)
    (hm : Densest G A) (ord : A.card = (Fintype.card V + 1)/2)
    (height : cut G X = cut G A + 2*gap) (bal : X.card + gap = A.card)
    (lim : gap ≤ 1) (f : Fan G U T) (uc : U.card = X.card + 1)
    (du : ∀ z ∈ U, 5 ≤ inside G U z) :
    (11 ≤ (liveLow G U).card ∧ 36 ≤ twice G (roots G U)) ∨
      ((∀ a ∈ Uᶜ ∪ T, 5 ≤ inside G (Uᶜ ∪ T) a) ∧
       ∃ T', Fan G U T' ∧ ∃ a ∈ Uᶜ ∪ T', inside G (Uᶜ ∪ T') a = 4) := by
  let b := Fintype.card V / 2
  let d := b+1-A.card
  let g := A.card-X.card
  let p := (b-2-g)/2
  let q := p+g-1
  have n' : 16 ≤ Fintype.card V := by omega
  have a := first_size G h hn first
  have e := pivot_floor G h n' hn first
  have gl : g ≤ gap := by
    have := pivot_height G h hn first hm (by rw [card_compl];omega)
    omega
  have cu := (fan_height G h first f).2
  have rev := fan_reverse G h hn f
  obtain ⟨W,l,dw,path⟩ := trim_fan G h hn n' rev
  obtain ⟨wc,cw⟩ := fan_height G h first l
  obtain ⟨sub,_⟩ := trim_cut G h path
  have eq : U ∩ W = T := by
    ext z
    constructor
    · intro hz
      obtain ⟨uz,wz⟩ := mem_inter.mp hz
      exact (mem_union.mp (sub wz)).resolve_left (fun a => mem_compl.mp a uz)
    · exact fun a => mem_inter.mpr ⟨f.sub a,l.sub a⟩
  have aux : ∀ X, Fan G X T → Weak G Xᶜ := by
    intro X q bad
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < T.card by rw [f.size]; decide)
    exact hn (disjoint_cores G h ⟨_,erase_subset z X,fan_core G h hn q hz⟩ bad)
  have wu := aux _ f
  have ww := aux _ l
  have we : Weak G (U \ T) := by
    rw [show U \ T = (Uᶜ ∪ T)ᶜ by ext; simp]
    exact aux _ rev
  have yc := card_compl U
  have tc := f.size
  have ec := card_sdiff_of_subset f.sub
  obtain ⟨P,ps,hp,cap⟩ := peel_with_capacity G we p (by omega)
  obtain ⟨Q,qs,hq⟩ := peel_exists G wu q (by omega)
  have cc : cut G U + 2 = cut G A + 2*gap := by omega
  have charge := dual_charge G h hn hm f path du dw hp hq gap g cc (by omega)
    (by omega) (by omega) (by omega)
  obtain ⟨mu,mw⟩ := opposing_contacts G h f l path eq du dw
  have left := one_prefix G h n' hn first hm height f du wu mu (.done U) f.sub hp
  have pu : P ∩ U = P := inter_eq_left.mpr (Subset.trans hp.sub sdiff_subset)
  rw [pu] at left
  let B := Uᶜ ∪ T
  have tb : T ⊆ B := subset_union_right
  have bt : B \ T = Uᶜ := by
    ext y
    have a : y ∈ T → y ∈ U := fun z => f.sub z
    simp [B]
    tauto
  have qb : Peel G (B \ T) Q := by rw [bt];exact hq
  have right := one_prefix G h n' hn first hm height l dw ww mw path tb qb
  have wb : W ⊆ B := (trim_cut G h path).1
  have bc := card_sdiff_of_subset tb
  rw [bt] at bc
  have bw := card_sdiff_of_subset wb
  have wbsize := card_le_card wb
  have vk : (Q \ W).card + (Q ∩ W).card = Q.card := card_sdiff_add_card_inter _ _
  have vu : (Q \ W).card ≤ (B \ W).card :=
    card_le_card (fun _ y => mem_sdiff.mpr ⟨(mem_sdiff.mp (qb.sub (mem_sdiff.mp y).1)).1,
      (mem_sdiff.mp y).2⟩)
  let j := highCount G P U
  let k := highCount G (Q ∩ W) W
  let u := (B \ W).card
  let v := (Q \ W).card
  have test : PrefixTest b gap g d p q j k u v := by
    refine ⟨by omega,gl,rfl,by omega,by omega,by omega,by omega,vu,charge,?_,?_⟩
    · have ml := left.2
      unfold j
      rw [ps,show U.card+gap-A.card = 1+gap-g by omega,show U.card-X.card = 1 by omega] at ml
      omega
    · have mr := right.2
      unfold k
      rw [qs,show (Q ∩ W).card = q-v by omega,
        show W.card+gap-A.card = 1+gap+g+d-u by omega,
        show W.card-X.card = 1+2*g+d-u by omega] at mr
      omega
  
  
  have gg : g = gap := by omega
  rw [gg] at test
  obtain ⟨lp,lk,lj,exc⟩ := small_numbers lim (by omega) test
  have small : j + k ≤ 8 := by
    by_contra! bad
    have c : j+k ≤ 8+gap := charge
    have pj := high_charge G (show P ⊆ U from Subset.trans hp.sub sdiff_subset) du
    have qq := high_charge G (show Q ∩ W ⊆ W from inter_subset_right) dw
    have qt := trim_charge G h path (show Q ⊆ B from Subset.trans qb.sub sdiff_subset)
      (by
        rw [show (B \ Q) \ T = Uᶜ \ Q by ext z; have : z ∈ T → z ∈ U := fun a => f.sub a;simp [B];tauto]
        exact hq.ends)
    exact saturated_false G h n' hn first hm (by omega) ord f hp hq (by omega)
      (by omega) (by omega) (by omega) (by omega) pj (k:=k) (by omega) (by omega) (by omega) (by omega)
  by_cases ks : 3 ≤ k
  · exact .inl (peel_two_counts G h f du hp cap (by omega) (by omega))
  have k2 : k = 2 := by omega
  have cond := exc k2
  right
  exact small_exchange G h n' hn first hm ord height f (by omega) du l dw ww mw path qb
    (by omega) k2

lemma rotation_rich (h : Eight G) (n : 86 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U T : Finset V} {x : V} {gap : ℕ} (first : FirstPivot G X x)
    (hm : Densest G A) (ord : A.card = (Fintype.card V + 1)/2)
    (height : cut G X = cut G A + 2*gap) (bal : X.card + gap = A.card)
    (lim : gap ≤ 1) (f : Fan G U T) (uc : U.card = X.card + 1)
    (du : ∀ z ∈ U, 5 ≤ inside G U z) :
    11 ≤ (liveLow G U).card ∧ 36 ≤ twice G (roots G U) := by
  rcases rotation_choice G h n hn first hm ord height bal lim f uc du with r|⟨_,T',ft,a,ha,da⟩
  · exact r
  rcases rotation_choice G h n hn first hm ord height bal lim ft uc du with r|⟨deg,_⟩
  · exact r
  · have := deg a ha;omega

lemma rotate_core (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A U J : Finset V} (l : Layers G A U J)
    {X Z : Finset V} {v : V} {gap : ℕ}
    (p : FirstPivot G X v) (height : cut G X = cut G A + 2*gap)
    (lim : gap ≤ 1) (zc : Z.card + gap = A.card+1)
    (cz : cut G Z + 2 = cut G X) (low : ∀ x ∈ Z, 4 ≤ inside G Z x) :
    ∀ x ∈ Z, 5 ≤ inside G Z x := by
  have ord := l.order
  by_cases gg : gap = 0
  · intro x hx
    have a := erase_degree G h hx
    have b := l.max₀ (Z.erase x) (by rw [card_erase_of_mem hx];omega)
    have c := degree_count G h (Z.erase x)
    have d := degree_count G h A
    rw [card_erase_of_mem hx] at c
    omega
  · have sy : Strong G Z := ⟨Z,Subset.rfl,card_pos.mp (by omega),low⟩
    exact (strong_optimal G h n hn p.1 l.max₀ (by omega) sy (by omega) (by omega)).2

lemma rotation_start (h : Eight G) (n : 28 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A U J : Finset V} (l : Layers G A U J)
    {X : Finset V} {v : V} {gap : ℕ}
    (p : FirstPivot G X v) (height : cut G X = cut G A + 2*gap)
    (lim : gap ≤ 1) (bal : X.card + gap = A.card) :
    ∃ B : Finset V, B.card + gap = A.card + 2 ∧ cut G B + 4 = cut G X ∧
      (∀ x ∈ B, 5 ≤ inside G B x) ∧
      (∀ x ∈ roots G B, ∀ z ∈ B.erase x, 5 ≤ inside G (B.erase x) z) ∧
      Bᶜ.Nonempty ∧ (movingRoots G B).Nonempty := by
  have n' : 16 ≤ Fintype.card V := by omega
  obtain ⟨Z,T,f,zc,cz,dz⟩ := initial_fan G h hn n' p
  have ord := l.order
  have co : Core G Z := ⟨card_pos.mp (by omega),fun x hx => le_trans (by decide) (dz x hx)⟩
  obtain ⟨y,hy,dy⟩ := weak_point G (strong_weak G h hn co) (card_pos.mp (by rw [card_compl];omega))
  have yz := mem_compl.mp hy
  let B := insert y Z
  have bc : B.card = Z.card+1 := card_insert_of_notMem yz
  have c : twice G B = twice G Z + 2*inside G Z y := twice_insert G yz
  have d := degree_count G h Z
  have a := degree_count G h A
  have iy := inside_add G h y Z
  have u := l.first
  have e := l.edges₁
  have j := l.second
  have e' := l.edges₂
  have yd : inside G Z y = 5 := by
    by_cases zero : gap = 0
    · have := l.max₂ B (by omega);omega
    · have := l.max₁ B (by omega);omega
  have yb : y ∈ B := mem_insert_self _ _
  have be : B.erase y = Z := erase_insert yz
  have by' : inside G B y = 5 := by
    have i := inside_erase G yb y
    simp [be,yd] at i
    exact i
  have db : ∀ x ∈ B, 5 ≤ inside G B x := by
    intro x hx
    rcases mem_insert.mp hx with eq|m
    · rw [eq];exact by'.ge
    · exact (dz x m).trans (inside_mono G (subset_insert _ _) x)
  have cb : cut G B + 4 = cut G X := by have := degree_count G h B;omega
  refine ⟨B,by omega,cb,db,?_,card_pos.mp (by rw [card_compl];omega),
    y,mem_filter.mpr ⟨mem_filter.mpr ⟨yb,by'⟩,?_⟩⟩
  · intro x hx
    obtain ⟨xb,dx⟩ := mem_filter.mp hx
    have cc := erase_degree G h xb
    apply rotate_core G h n' hn l p height lim (by rw [card_erase_of_mem xb];omega) (by omega)
    intro z hz
    have := db z (mem_erase.mp hz).2
    have i := inside_erase G xb z
    split at i <;> omega
  · rw [be]
    obtain ⟨r,hr,s,hs,sr⟩ := two_in (show 2 ≤ T.card by rw [f.size];decide)
    exact card_pos.mpr ⟨s,live_edge G (mem_filter.mpr ⟨f.sub hs,f.low _ hs⟩)
      (mem_filter.mpr ⟨f.sub hr,f.low _ hr⟩) (f.adj _ hs _ hr sr)⟩

theorem internal_86 (h : Eight G) (n : 86 ≤ Fintype.card V) :
    ∃ part : V → Bool, IsInternal G part := by
  by_contra hn
  have n' : 16 ≤ Fintype.card V := by omega
  obtain ⟨A,U,J,l⟩ := layers_of_no_internal G h hn n'
  obtain ⟨X,v,p⟩ := first_pivot G h n'
  obtain ⟨gap,height,_⟩ := gap_exists G h hn p l.max₀ l.order
  obtain ⟨bal,lim⟩ := gap_balance G h (by omega) hn p height l
  obtain ⟨B,bc,cb,mn,ms,out,non⟩ := rotation_start G h (by omega) hn l p height lim bal
  have rich : ∀ x ∈ movingRoots G B,
      11 ≤ (liveLow G (B.erase x)).card ∧ 36 ≤ twice G (roots G (B.erase x)) := by
    intro x hx
    obtain ⟨xr,live⟩ := mem_filter.mp hx
    obtain ⟨xb,dx⟩ := mem_filter.mp xr
    have sz := card_erase_of_mem xb
    have c := erase_degree G h xb
    obtain ⟨y,hy⟩ := card_pos.mp live
    obtain ⟨yr,yl⟩ := mem_filter.mp hy
    obtain ⟨z,zr,yz⟩ := (inside_pos G).mp yl
    obtain ⟨T,f⟩ := fan_edge G h n' hn p l.max₀ height (by omega) (by omega)
      (ms x xr) yr zr yz
    exact rotation_rich G h n hn p l.max₀ l.order height bal lim f (by omega) (ms x xr)
  exact rotation_end G h (by omega) hn p l.max₀ height bc cb mn ms out non
    (fun _ a => (rich _ a).1) (fun _ a => (rich _ a).2)

theorem degree_eight_86 (W : Type) [Finite W] (K : SimpleGraph W)
    (n : 86 ≤ Nat.card W)
    (h : ∀ x, Nat.card {y : W // K.Adj x y} = 8) :
    ∃ part : W → Bool, IsInternal K part := by
  let _ := Fintype.ofFinite W
  exact internal_86 K (eight_of_card K h)
    (by simpa only [Nat.card_eq_fintype_card] using n)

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

open OMA.S_ban_linial_internal_partitions_eight_regular
theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1.H2 := by
  exact degree_eight_86
