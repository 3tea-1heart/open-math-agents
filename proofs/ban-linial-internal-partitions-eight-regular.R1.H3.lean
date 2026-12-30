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

lemma low_pair_small (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) (m : Fintype.card V ≤ 20)
    {A U J : Finset V} (l : Layers G A U J) :
    ∃ x ∈ U, ∃ y ∈ U, inside G U x = 5 ∧ inside G U y = 5 ∧ G.Adj x y := by
  have aa := l.order
  have ua := l.first
  have ue := l.edges₁
  have cap := core_cap G h hn A ⟨_,Subset.rfl,l.core⟩ (by rw [card_compl];omega)
  let R := U.filter (fun x => inside G U x = 5)
  have rc : 6 ≤ R.card := by
    have k := min_five_count G l.deg₁
    unfold R
    omega
  by_contra! bad
  have sub : ∀ x ∈ R, U.filter (fun y => G.Adj x y) ⊆ U \ R := by
    intro x xr y yr
    obtain ⟨xu,dx⟩ := mem_filter.mp xr
    obtain ⟨yu,xy⟩ := mem_filter.mp yr
    exact mem_sdiff.mpr ⟨yu,fun hy => bad x xu y yu dx (mem_filter.mp hy).2 xy⟩
  have count : ∀ x ∈ R, (U.filter (fun y => G.Adj x y)).card = 5 := by
    intro x xr
    have dx := (mem_filter.mp xr).2
    rwa [inside,sum_boole,Nat.cast_id] at dx
  obtain ⟨x,xr⟩ := card_pos.mp (show 0 < R.card by omega)
  have le := card_le_card (sub x xr)
  rw [count x xr] at le
  have eq : (U \ R).card = U.card - R.card := card_sdiff_of_subset (filter_subset _ _)
  apply no_four_four G h hn (by omega) (X := R) (Y := U \ R) (by omega) (by omega)
  intro y yr z zr
  have same := eq_of_subset_of_card_le (sub y yr) (by rw [count y yr]; omega)
  rw [← same] at zr
  exact (mem_filter.mp zr).2

lemma dense_tight_pivot (h : Eight G) {S : Finset V}
    (hm : Densest G S) (hc : Core G S)
    {x : V} (hx : x ∈ S) (dx : inside G S x = 4) : Pivot G S x := by
  have ne : x ∈ (S.erase x)ᶜ := mem_compl.mpr (notMem_erase _ _)
  refine ⟨hx,⟨_,Subset.rfl,hc⟩,⟨_,Subset.rfl,⟨x,ne⟩,?_⟩⟩
  intro y hy
  have e := inside_erase G hx y
  have d := inside_add G h y (S.erase x)
  by_cases xy : x = y
  · subst y
    simp at e
    omega
  have ys : y ∈ Sᶜ := mem_compl.mpr fun a => mem_compl.mp hy (mem_erase.mpr ⟨Ne.symm xy,a⟩)
  have a := inside_add G h y S
  have b := swap_bound G h hm hx ys
  omega

lemma low_pair_pivot (h : Eight G)
    {A U J : Finset V} (l : Layers G A U J)
    {x y : V} (hx : x ∈ U) (hy : y ∈ U)
    (dx : inside G U x = 5) (dy : inside G U y = 5) (xy : G.Adj x y) :
    Pivot G (U.erase x) y ∧ cut G (U.erase x) = cut G A := by
  have e := twice_insert G (notMem_erase x U)
  rw [insert_erase hx] at e
  have d := inside_erase G hx x
  simp at d
  have sz := l.first
  have cnt := l.edges₁
  have eq : twice G (U.erase x) = twice G A := by omega
  have cs : (U.erase x).card = A.card := by rw [card_erase_of_mem hx];omega
  have ys : y ∈ U.erase x := mem_erase.mpr ⟨xy.ne.symm,hy⟩
  have hm : Densest G (U.erase x) := by
    intro T ht
    rw [eq]
    exact l.max₀ T (ht.trans cs)
  have co : Core G (U.erase x) := by
    refine ⟨⟨_,ys⟩,?_⟩
    intro z hz
    have a := l.deg₁ z (mem_erase.mp hz).2
    have b := inside_erase G hx z
    split at b <;> omega
  have t := inside_erase G hx y
  rw [if_pos xy] at t
  refine ⟨dense_tight_pivot G h hm co ys (by omega),?_⟩
  have a := degree_count G h (U.erase x)
  have b := degree_count G h A
  omega

lemma small_order_gap_zero (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) (m : Fintype.card V ≤ 20)
    {A U J S : Finset V} (l : Layers G A U J) {v : V} (p : FirstPivot G S v) :
    cut G S = cut G A ∧ S.card = A.card := by
  obtain ⟨x,hx,y,hy,dx,dy,xy⟩ := low_pair_small G h hn n m l
  obtain ⟨p₀,d⟩ := low_pair_pivot G h l hx hy dx dy xy
  have i := first_size G h hn p
  have aa := l.order
  have lower := pivot_height G h hn p l.max₀ (by rw [card_compl];omega)
  have upper := p.1.2 _ _ p₀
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

lemma optimum_degrees {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V} (hm : Densest G A)
    {T : Finset V} (size : T.card = A.card+1) (e : twice G T = twice G A + 10) :
    ∀ x ∈ T, 5 ≤ inside G T x := by
  intro x hx
  obtain ⟨s,t⟩ := delete_data G hx
  have := hm (T.erase x) (by omega)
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
lemma cycle_bound_thin {H : Finset V} {x : V} (hx : x ∈ H)
    (reg : ∀ z ∈ H, inside G H z = 6)
    (sparse : ∀ S ⊆ H, S.card ≤ 5 → S.Nonempty → twice G S < 2*S.card) :
    ThinBall G (H.erase x) 4 ∧ (roots G (H.erase x)).card = 6 := by
  let B := H.erase x
  have deg : ∀ z ∈ B, 5 ≤ inside G B z := by
    intro z hz
    have d := inside_erase G hx z
    rw [reg z (mem_erase.mp hz).2] at d
    unfold B
    split at d <;> omega
  have eq : roots G B = links G H x := by
    ext z
    simp only [roots,links,mem_filter]
    constructor
    · rintro ⟨hz,dz⟩
      have zh := (mem_erase.mp hz).2
      refine ⟨zh,?_⟩
      have d := inside_erase G hx z
      change inside G H z = _ + inside G B z at d
      by_contra bad
      rw [if_neg bad,reg z zh] at d
      omega
    · rintro ⟨zh,xz⟩
      have d := inside_erase G hx z
      rw [reg z zh,if_pos xz] at d
      exact ⟨mem_erase.mpr ⟨xz.ne.symm,zh⟩,by unfold B;omega⟩
  change ThinBall G B 4 ∧ (roots G B).card = 6
  refine ⟨?_,by rw [eq,link_card,reg x hx]⟩
  have upper : ∀ S ⊆ B, S.card ≤ 4 → rootScore G (roots G B) S ≤ 2*S.card := by
    intro S sub size
    have sh : S ⊆ H := Subset.trans sub (erase_subset _ _)
    have xs : x ∉ S := fun t => notMem_erase _ _ (sub t)
    have l := sparse _ (insert_subset hx sh) (by rw [card_insert_of_notMem xs];omega)
      ⟨x,mem_insert_self _ _⟩
    rw [card_insert_of_notMem xs,twice_insert G xs] at l
    have q : S ∩ roots G B = links G S x := by
      rw [eq]
      ext z
      simp only [mem_inter,links,mem_filter]
      exact ⟨fun t => ⟨t.1,t.2.2⟩,fun t => ⟨t.1,sh t.1,t.2⟩⟩
    rw [rootScore,q,link_card]
    obtain ⟨k,hk⟩ := twice_even G S
    omega
  intro P g size y hy
  obtain ⟨yb,fresh⟩ := mem_sdiff.mp hy
  have low := (grow_score G deg g).1
  have c := card_insert_of_notMem fresh
  have high := upper _ (insert_subset yb (grow_sub G g)) (by omega)
  have a := score_erase G (roots G B) (mem_insert_self y P)
  rw [erase_insert fresh] at a
  have d := inside_erase G (mem_insert_self y P) y
  rw [erase_insert fresh] at d
  simp at d
  have l := deg y yb
  unfold deletionCost at a
  split at a
  · omega
  · rename_i out
    have ne : inside G B y ≠ 5 := fun t => out (mem_filter.mpr ⟨yb,t⟩)
    omega

lemma cycle_bound_size {H : Finset V} (non : H.Nonempty)
    (reg : ∀ z ∈ H, inside G H z = 6)
    (sparse : ∀ S ⊆ H, S.card ≤ 5 → S.Nonempty → twice G S < 2*S.card) :
    62 ≤ H.card := by
  obtain ⟨x,hx⟩ := non
  let B := H.erase x
  obtain ⟨thin,rc⟩ := cycle_bound_thin G hx reg sparse
  change ThinBall G B 4 at thin
  change (roots G B).card = 6 at rc
  have deg : ∀ z ∈ B, 5 ≤ inside G B z := by
    intro z hz
    have d := inside_erase G hx z
    rw [reg z (mem_erase.mp hz).2] at d
    unfold B
    split at d <;> omega
  have light : lights G B = B := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    apply card_le_card
    intro z hz
    exact mem_filter.mpr ⟨hz,(inside_mono G (erase_subset x H) z).trans (reg z (mem_erase.mp hz).2).le⟩
  have e : ∀ S : Finset V, across G S (B \ lights G B) = 0 := by
    intro S
    rw [light,sdiff_self,across_sym,across]
    exact sum_empty
  have a := ball_expansion G thin (i := 0) (by decide) deg
  have c := ball_across G thin (i := 1) (by decide) deg
  rw [e,show shellBall G B 0 = roots G B from rfl] at a
  rw [e] at c
  change (shellBall G B 1).card + 0 = 5*(roots G B).card + (roots G B).card at a
  let D := shellBall G B 2 \ shellBall G B 1
  change across G D (shellBall G B 1) + 0 = 4*(shellBall G B 1).card + (roots G B).card at c
  have sub : shellBall G B 1 ⊆ shellBall G B 2 := ball_next G B 1
  have bh : shellBall G B 2 ⊆ H :=
    Subset.trans (ball_light G B 2) (Subset.trans (filter_subset _ _) (erase_subset x H))
  have t : across G D (shellBall G B 1) ≤ D.card * 6 := by
    have u : ∀ z ∈ D, inside G (shellBall G B 1) z ≤ 6 := by
      intro z hz
      exact (inside_mono G (Subset.trans sub bh) z).trans (reg z (bh (mem_sdiff.mp hz).1)).le
    have l := sum_le_sum u
    rw [sum_const,smul_eq_mul] at l
    exact l
  have sz : D.card = (shellBall G B 2).card - (shellBall G B 1).card := card_sdiff_of_subset sub
  have lim := card_le_card (ball_light G B 2)
  rw [light] at lim
  have be : B.card = H.card - 1 := card_erase_of_mem hx
  omega

section
variable [Fintype V]
lemma third_sparse (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A H : Finset V} (hm : Densest G A) (ac : 4 ≤ A.card)
    (hc : H.card = A.card+3) (he : twice G H = twice G A + 32)
    (reg : ∀ z ∈ H, inside G H z = 6) :
    ∀ S ⊆ H, S.card ≤ 5 → S.Nonempty → twice G S < 2*S.card := by
  suffices aux : ∀ k : ℕ, ∀ S ⊆ H, S.card = k → S.card ≤ 5 → S.Nonempty →
      twice G S < 2*S.card from fun S sh => aux _ S sh rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k prev =>
    intro S sh sk small non
    have ih : ∀ T : Finset V, T.card < S.card → T ⊆ H → T.Nonempty →
        twice G T < 2*T.card :=
      fun T lt sub ne => prev T.card (by omega) T sub rfl (by omega) ne
    by_contra! dense
    have cs := card_pos.mpr non
    have t := twice_cap G S
    have lo : 3 ≤ S.card := by
      by_contra! bad
      rcases (show S.card = 1 ∨ S.card = 2 by omega) with e|e <;> rw [e] at t <;> omega
    have eq := twice_diff G sh
    have a : across G S H = S.card*6 := by
      unfold across
      rw [sum_congr rfl (show ∀ z ∈ S, inside G H z = 6 from fun z hz => reg z (sh hz)),
        sum_const,smul_eq_mul]
    have r := card_sdiff_of_subset sh
    have four : 4 ≤ S.card := by
      by_contra! bad
      have := hm (H \ S) (by omega)
      omega
    have min : ∀ x ∈ S, 2 ≤ inside G S x := by
      intro x hx
      obtain ⟨c,e⟩ := delete_data G hx
      have := ih (S.erase x) (by omega) (Subset.trans (erase_subset _ _) sh)
        (card_pos.mp (by omega))
      omega
    have wk : Weak G (H \ S) := bad_weak G h hn hm (by omega) (by omega)
    obtain ⟨z,hz,low⟩ := weak_point G wk (card_pos.mp (by omega))
    obtain ⟨zh,zs⟩ := mem_sdiff.mp hz
    let Q := links G S z
    have qs : Q ⊆ S := filter_subset _ _
    have qc : 3 ≤ Q.card := by
      have d := inside_split G sh z
      rw [reg z zh] at d
      unfold Q
      rw [link_card]
      omega
    have ind : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y := by
      intro x hx y hy xy
      obtain ⟨xs,zx⟩ := mem_filter.mp hx
      obtain ⟨ys,zy⟩ := mem_filter.mp hy
      have out : z ∉ ({x,y} : Finset V) := by simp [zx.ne,zy.ne]
      have xn : x ∉ ({y} : Finset V) := by simp [xy.ne]
      have size : ({z,x,y} : Finset V).card = 3 := by
        rw [card_insert_of_notMem out,card_insert_of_notMem xn,card_singleton]
      have sub : ({z,x,y} : Finset V) ⊆ H :=
        insert_subset zh (insert_subset (sh xs) (singleton_subset_iff.mpr (sh ys)))
      have up := ih {z,x,y} (by omega) sub ⟨z,mem_insert_self _ _⟩
      have d : inside G {x,y} z = 2 := by
        rw [inside_universal G (S := {x,y}) (x := z) (by
          intro w hw
          rcases mem_insert.mp hw with e|w'
          · exact e.symm ▸ zx.symm
          exact (mem_singleton.mp w').symm ▸ zy.symm),card_insert_of_notMem xn,card_singleton]
      have e : inside G {y} x = 1 := by rw [inside,sum_singleton,if_pos xy]
      rw [twice_insert G out,twice_insert G xn,d,e,size] at up
      omega
    have diff := card_sdiff_of_subset qs
    have connect : ∀ x ∈ Q, 2 ≤ inside G (S \ Q) x := by
      intro x hx
      have d := min x (qs hx)
      have no : inside G Q x = 0 := by
        by_contra bad
        obtain ⟨y,hy,xy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
        exact ind x hx y hy xy
      rw [inside_split G qs x,no,add_zero] at d
      exact d
    obtain ⟨x,hx,y,hy,ne⟩ := two_in (show 2 ≤ Q.card by omega)
    have d := connect x hx
    have l := inside_card G (S \ Q) x
    have five : S.card = 5 := by omega
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (S \ Q).card by omega)
    have all : ∀ v ∈ Q, G.Adj v w := by
      intro v hv
      have low := connect v hv
      have high := inside_card G (S \ Q) v
      exact all_links G (show inside G (S \ Q) v = (S \ Q).card by omega) w hw
    have xw := all x hx
    have yw := all y hy
    obtain ⟨xs,zx⟩ := mem_filter.mp hx
    obtain ⟨ys,zy⟩ := mem_filter.mp hy
    have ws := (mem_sdiff.mp hw).1
    have zw : z ≠ w := fun t => zs (t.symm ▸ ws)
    have out : z ∉ ({w,x,y} : Finset V) := by simp [zx.ne,zy.ne,zw]
    have wn : w ∉ ({x,y} : Finset V) := by simp [xw.ne.symm,yw.ne.symm]
    have xn : x ∉ ({y} : Finset V) := by simp [ne.symm]
    have size : ({z,w,x,y} : Finset V).card = 4 := by
      rw [card_insert_of_notMem out,card_insert_of_notMem wn,card_insert_of_notMem xn,card_singleton]
    have sub : ({z,w,x,y} : Finset V) ⊆ H := insert_subset zh
      (insert_subset (sh ws) (insert_subset (sh xs) (singleton_subset_iff.mpr (sh ys))))
    have up := ih {z,w,x,y} (by omega) sub ⟨z,mem_insert_self _ _⟩
    have a1 : inside G {x,y} w = 2 := by
      rw [inside,sum_insert xn,sum_singleton,if_pos xw.symm,if_pos yw.symm]
    have a2 : 2 ≤ inside G {w,x,y} z := by
      rw [inside,sum_insert wn,sum_insert xn,sum_singleton,if_pos zx,if_pos zy]
      omega
    rw [twice_insert G out,twice_insert G wn,size] at up
    omega

lemma ninth_max (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A U J : Finset V} (l : Layers G A U J) (size : A.card + 3 ≤ 61)
    (deficit : twice G A + 14 ≤ 6*A.card)
    (H : Finset V) (hc : H.card = A.card+3) :
    twice G H ≤ twice G A + 30 := by
  have a := l.order
  have j := l.second
  have je := l.edges₂
  have d := degree_count G h H
  have e := degree_count G h Hᶜ
  rw [cut_symm] at e
  have sc := card_compl H
  have sm := small_set_cap G h hn Hᶜ (by omega) (by rw [compl_compl];omega)
  have ex : ∃ x ∈ H, inside G H x ≤ 6 := by
    by_contra! high
    have lo : (∑ _x ∈ H, 7) ≤ ∑ x ∈ H, inside G H x := sum_le_sum fun x hx => high x hx
    rw [sum_const,smul_eq_mul] at lo
    change H.card * 7 ≤ twice G H at lo
    omega
  by_contra! bad
  have up : ∀ x ∈ H, twice G H ≤ twice G A + 20 + 2*inside G H x := by
    intro x hx
    obtain ⟨c,k⟩ := delete_data G hx
    have := l.max₂ (H.erase x) (by omega)
    omega
  have low : ∀ x ∈ H, 6 ≤ inside G H x := by
    intro x hx
    have := up x hx
    omega
  obtain ⟨x,hx,dx⟩ := ex
  have bound := up x hx
  have min : H.card * 6 ≤ twice G H := by
    have s := sum_le_sum low
    rw [sum_const,smul_eq_mul] at s
    exact s
  have eq : twice G H = twice G A + 32 := by omega
  have reg := regular_lower G low (by change twice G H = H.card*6;omega)
  have sparse := third_sparse G h hn l.max₀ (by omega) hc eq reg
  have := cycle_bound_size G ⟨x,hx⟩ reg sparse
  omega

lemma ninth_extension (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A U J : Finset V} (l : Layers G A U J) (size : A.card + 3 ≤ 61)
    (deficit : twice G A + 14 ≤ 6*A.card) :
    ∃ H : Finset V, J ⊆ H ∧ H.card = A.card+3 ∧ twice G H = twice G A+30 ∧
      Densest G H ∧ ∀ z ∈ H, 5 ≤ inside G H z := by
  have a := l.order
  have j := l.second
  have e := l.edges₂
  have c : Core G J := ⟨card_pos.mp (by omega),fun x hx => le_trans (by decide) (l.deg₂ x hx)⟩
  obtain ⟨y,hy,dy⟩ := weak_point G (strong_weak G h hn c) (card_pos.mp (by rw [card_compl];omega))
  have yj := mem_compl.mp hy
  have hc : (insert y J).card = A.card + 3 := by rw [card_insert_of_notMem yj];omega
  have cap := ninth_max G h n hn l size deficit
  have up := cap _ hc
  have t := twice_insert G yj
  have k := inside_add G h y J
  have he : twice G (insert y J) = twice G A + 30 := by omega
  refine ⟨insert y J,subset_insert _ _,hc,he,?_,?_⟩
  · intro S hs
    rw [he]
    exact cap S (hs.trans hc)
  exact optimum_degrees G l.max₂ (by omega) (by omega)

end
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def ReadyThree (J P : Finset V) : Prop :=
  Grow G J P ∨ ∃ x ∈ P, Grow G J (P.erase x) ∧ inside G J x ≤ 5 + inside G (P.erase x) x

structure ThreeLimit (J X A : Finset V) (gap : ℕ) : Prop where
  size : J.card+gap=A.card+3
  height : cut G X = cut G A + 2*gap
  max : Densest G A
  thin : ThinBall G J 3
  level : ∀ P ⊆ J, ReadyThree G J P → P.card = 3 →
    cut G (J \ P) = cut G X ∧ Strong G (J \ P)

lemma three_limit (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U B J : Finset V} {v : V} {gap t : ℕ}
    (p : MinPivot G X v) (l : Layers G A U B) (height : cut G X = cut G A + 2*gap)
    (jc : J.card = A.card+t) (je : twice G J = twice G A+10*t) (st : Strong G J)
    (lim : t+gap = 3) : ThreeLimit G J X A gap := by
  have small : ∀ S ⊆ J, A.card < S.card → S.card < J.card →
      twice G S + 10*A.card ≤ twice G A + 10*S.card := by
    intro S _ sa sj
    by_cases c : S.card = A.card+1
    · have := l.max₁ S (c.trans l.first.symm)
      rw [l.edges₁] at this
      omega
    have b := l.second
    have := l.max₂ S (by omega)
    rw [l.edges₂] at this
    omega
  have thin := thin_ball G h n hn p l.max₀ height jc je st small
  rw [lim] at thin
  refine ⟨by omega,height,l.max₀,thin,?_⟩
  intro P sub g pc
  rcases g with g|⟨x,hx,g,d⟩
  · obtain ⟨a,b⟩ := grow_cut G h n hn p l.max₀ height jc je st small g (by omega)
    exact ⟨by omega,b⟩
  have c := card_erase_of_mem hx
  obtain ⟨a,b⟩ := grow_cut G h n hn p l.max₀ height jc je st small g (by omega)
  have y : x ∈ J \ P.erase x := mem_sdiff.mpr ⟨sub hx,notMem_erase _ _⟩
  have k := thin _ g (by omega) x y
  have i := inside_split G (grow_sub G g) x
  have eq : (J \ P.erase x).erase x = J \ P := by ext; simp;grind
  have e := erase_degree G h y
  rw [eq] at e
  refine ⟨by omega,?_⟩
  by_contra bad
  rw [← eq] at bad
  rcases pivot_transition G h n p b y bad with bad|q
  · rw [eq] at bad;omega
  have := p.2 _ _ q
  omega

lemma three_bad_low (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {gap : ℕ} (d : ThreeLimit G J X A gap)
    {S : Finset V} (size : S.card = 4) (sub : S ⊆ J)
    (grow : ∀ x ∈ S, ReadyThree G J (S.erase x))
    {x : V} (xs : x ∈ S)
    (last : inside G J x ≤ 4 + inside G (S.erase x) x) : Weak G (J \ S) ∧ cut G (J \ S) ≤ cut G X := by
  have e := d.level _ (Subset.trans (erase_subset x S) sub) (grow _ xs) (by rw [card_erase_of_mem xs,size])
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

lemma three_bad_full (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {gap : ℕ} {v : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card)
    {S : Finset V} (size : S.card = 4) (sub : S ⊆ J)
    (grow : ∀ x ∈ S, ReadyThree G J (S.erase x))
    {x : V} (xs : x ∈ S)
    (last : inside G J x ≤ 4 + inside G (S.erase x) x) :
    ∃ w ∈ J, inside G J w = 7 ∧ ∀ z ∈ S, G.Adj w z := by
  obtain ⟨weak,low⟩ := three_bad_low G h hn d size sub grow xs last
  obtain ⟨w,hw,dw⟩ := weak_point G weak (card_pos.mp (by rw [card_sdiff_of_subset sub];omega))
  have seeing : ∀ z ∈ S, G.Adj w z ∧ inside G (J \ S) w = 3 := by
    intro z hz
    obtain ⟨c,s⟩ := d.level _ (Subset.trans (erase_subset z S) sub) (grow _ hz) (by rw [card_erase_of_mem hz,size])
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

lemma three_star (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {gap : ℕ} {v : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card)
    {x : V} (xj : x ∈ J) (dx : inside G J x = 7)
    {T : Finset V} (tr : T ⊆ roots G J) (tc : T.card = 3) (adj : ∀ z ∈ T, G.Adj x z) :
    Weak G (J \ insert x T) ∧
    ∃ w ∈ J, inside G J w = 7 ∧ G.Adj w x ∧ ∀ z ∈ T, G.Adj w z := by
  have xt : x ∉ T := fun h => (adj x h).ne rfl
  have sc : (insert x T).card = 4 := by rw [card_insert_of_notMem xt,tc]
  have sj : insert x T ⊆ J := insert_subset xj (Subset.trans tr (filter_subset _ _))
  have gx : ∀ z ∈ insert x T, ReadyThree G J ((insert x T).erase z) := by
    intro z hz
    rcases mem_insert.mp hz with e|zt
    · subst z
      rw [erase_insert xt]
      exact .inl (grow_roots G tr)
    have xz := (adj z zt).ne
    have eq : ((insert x T).erase z).erase x = T.erase z := by ext a; simp;grind
    refine .inr ⟨x,mem_erase.mpr ⟨xz,mem_insert_self _ _⟩,?_,?_⟩
    · rw [eq]
      exact grow_roots G (Subset.trans (erase_subset _ _) tr)
    rw [eq,inside_universal G (fun a ha => (adj a (mem_erase.mp ha).2).symm),
      card_erase_of_mem zt,tc,dx]
  have last : inside G J x ≤ 4 + inside G ((insert x T).erase x) x := by
    rw [erase_insert xt,inside_universal G (fun a ha => (adj a ha).symm),tc,dx]
  have xs := mem_insert_self x T
  obtain ⟨w,wj,dw,all⟩ := three_bad_full G h n hn p d jc sc sj gx xs last
  exact ⟨(three_bad_low G h hn d sc sj gx xs last).1,w,wj,dw,all x xs,
    fun a ha => all a (mem_insert_of_mem ha)⟩

def buds (J : Finset V) := shellBall G J 1 \ roots G J

lemma bud_parent {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {J : Finset V} (thin : ThinBall G J 3) {x : V} (hx : x ∈ buds G J) :
    x ∈ lights G J ∧ x ∉ roots G J ∧ inside G (roots G J) x = 1 := by
  obtain ⟨xb,nx⟩ := mem_sdiff.mp hx
  have a := ball_light G J 1 xb
  have b := ball_parent G (i := 0) thin (by decide) a nx
  have c : x ∈ roots G J ∨ 0 < inside G (roots G J) x := (mem_filter.mp xb).2
  exact ⟨a,nx,le_antisymm b (c.resolve_left nx)⟩

lemma three_path (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {gap : ℕ} {v : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card)
    {x y r s : V} (hx : x ∈ buds G J) (hy : y ∈ buds G J) (xy : G.Adj x y)
    (rr : r ∈ roots G J) (sr : s ∈ roots G J) (xr : G.Adj x r) (ys : G.Adj y s) :
    r ≠ s ∧ ∃ w ∈ J, inside G J w = 7 ∧ G.Adj w r ∧ G.Adj w s ∧ G.Adj w x ∧ G.Adj w y := by
  obtain ⟨xl,nx,_⟩ := bud_parent G d.thin hx
  obtain ⟨yl,ny,_⟩ := bud_parent G d.thin hy
  obtain ⟨xj,dx⟩ := mem_filter.mp xl
  have x0 := xr.ne
  have x1 : x ≠ s := by grind
  have y0 : y ≠ r := by grind
  have y1 := ys.ne
  have ne := xy.ne
  have rs : r ≠ s := by
    intro eq
    subst s
    have g : Grow G J {y,r} := grow_add G yl ys (by simp) (grow_seed G rr .empty)
    have m := d.thin _ g (by simp [y0]) x (mem_sdiff.mpr ⟨xj,by simp [ne,x0]⟩)
    exact y0 (adjacent_unique G (by omega : inside G {y,r} x ≤ 1) (by simp) (by simp) xy xr)
  let S : Finset V := {r,x,y,s}
  have sc : S.card = 4 := by simp [S,x0.symm,y0.symm,rs,ne,x1,y1]
  have sj : S ⊆ J := insert_subset (mem_filter.mp rr).1
    (insert_subset xj (insert_subset (mem_filter.mp yl).1 (singleton_subset_iff.mpr (mem_filter.mp sr).1)))
  have gx : ∀ z ∈ S, ReadyThree G J (S.erase z) := by
    intro z hz
    left
    simp [S] at hz
    dsimp [S]
    rcases hz with e|e|e|e <;> subst z
    · rw [show ({r,x,y,s} : Finset V).erase r = {x,y,s} by ext;simp;grind]
      exact grow_add G xl xy (by simp) (grow_add G yl ys (by simp) (grow_seed G sr .empty))
    · rw [show ({r,x,y,s} : Finset V).erase x = {r,y,s} by ext;simp;grind]
      exact grow_seed G rr (grow_add G yl ys (by simp) (grow_seed G sr .empty))
    · rw [show ({r,x,y,s} : Finset V).erase y = {s,x,r} by ext;simp;grind]
      exact grow_seed G sr (grow_add G xl xr (by simp) (grow_seed G rr .empty))
    · rw [show ({r,x,y,s} : Finset V).erase s = {y,x,r} by ext;simp;grind]
      exact grow_add G yl xy.symm (by simp) (grow_add G xl xr (by simp) (grow_seed G rr .empty))
  have last : inside G J x ≤ 4 + inside G (S.erase x) x := by
    by_contra! bad
    exact y0 (adjacent_unique G (by omega : inside G (S.erase x) x ≤ 1)
      (by simp [S,ne.symm]) (by simp [S,x0.symm]) xy xr)
  obtain ⟨w,wj,dw,a⟩ := three_bad_full G h n hn p d jc sc sj gx (by simp [S]) last
  exact ⟨rs,w,wj,dw,a r (by simp [S]),a s (by simp [S]),a x (by simp [S]),a y (by simp [S])⟩

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma charge_twice {B W : Finset V} (f : V → Finset V)
    (sf : ∀ w ∈ W, f w ⊆ B)
    (cover : ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → ∃ w ∈ W, x ∈ f w ∧ y ∈ f w) :
    twice G B ≤ ∑ w ∈ W, twice G (f w) := by
  have step : ∀ x ∈ B, inside G B x ≤
      ∑ w ∈ W, if x ∈ f w then inside G (f w) x else 0 := by
    intro x hx
    have sub : links G B x ⊆ (W.filter (fun w => x ∈ f w)).biUnion (fun w => links G (f w) x) := by
      intro y hy
      obtain ⟨yb,xy⟩ := mem_filter.mp hy
      obtain ⟨w,hw,xw,yw⟩ := cover x hx y yb xy
      exact mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨hw,xw⟩,mem_filter.mpr ⟨yw,xy⟩⟩
    have d := (card_le_card sub).trans card_biUnion_le
    simp only [link_card,sum_filter] at d
    exact d
  have cost := sum_le_sum step
  rw [sum_comm (s := B) (t := W)] at cost
  refine cost.trans (sum_le_sum ?_)
  intro w hw
  have eq : B.filter (fun x => x ∈ f w) = f w := by
    ext x
    exact mem_filter.trans ⟨fun a => a.2,fun a => ⟨sf w hw a,a⟩⟩
  rw [← sum_filter,eq]
  exact le_rfl

lemma bipartite_five {B C : Finset V} (sub : C ⊆ B) (small : B.card ≤ 5)
    (c : twice G C = 0) (d : twice G (B \ C) = 0) : twice G B ≤ 12 := by
  have e := twice_diff G sub
  rw [across_diff G sub] at e
  change twice G (B \ C) + 2 * (twice G C + _) = _ at e
  have u : across G C (B \ C) ≤ C.card * (B \ C).card := by
    have a := sum_le_sum (s := C) (fun x _ => inside_card G (B \ C) x)
    rw [sum_const,smul_eq_mul] at a
    exact a
  have v := card_le_card sub
  have k := card_sdiff_of_subset sub
  rcases (show C.card = 0 ∨ C.card = 1 ∨ C.card = 2 ∨ C.card = 3 ∨ C.card = 4 ∨ C.card = 5 by omega)
    with a|a|a|a|a|a <;> rw [a] at u <;> omega

def paidBuds (J : Finset V) (w : V) : Finset V :=
  (links G (buds G J) w).filter (fun x =>
    inside G J w = 7 ∧ 2 ≤ inside G (roots G J) w ∧
      ∃ r ∈ roots G J, G.Adj w r ∧ G.Adj x r)

lemma paid_sub (J : Finset V) (w : V) : paidBuds G J w ⊆ buds G J :=
  Subset.trans (filter_subset _ _) (filter_subset _ _)

lemma paid_card (J : Finset V) (w : V) :
    (paidBuds G J w).card + inside G (roots G J) w + inside G (J \ lights G J) w ≤
    inside G J w := by
  have a := card_le_card (show paidBuds G J w ⊆ links G (buds G J) w from filter_subset _ _)
  rw [link_card] at a
  have b := inside_mono G (ball_light G J 1) w
  have c := inside_split G (ball_roots G J 1) w
  have d := inside_split G (show lights G J ⊆ J from filter_subset _ _) w
  unfold buds at a
  omega

variable [Fintype V]
lemma buds_charged (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {gap : ℕ} {v : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card) :
    twice G (buds G J) ≤ ∑ w ∈ J \ lights G J, twice G (paidBuds G J w) := by
  apply charge_twice G _ (fun w _ => paid_sub G J w)
  intro x hx y hy xy
  obtain ⟨r,rr,xr⟩ := (inside_pos G).mp
    (show 0 < inside G (roots G J) x by rw [(bud_parent G d.thin hx).2.2];decide)
  obtain ⟨s,sr,ys⟩ := (inside_pos G).mp
    (show 0 < inside G (roots G J) y by rw [(bud_parent G d.thin hy).2.2];decide)
  obtain ⟨ne,w,wj,dw,wr,ws,wx,wy⟩ := three_path G h n hn p d jc hx hy xy rr sr xr ys
  have two : 2 ≤ inside G (roots G J) w := by
    by_contra! bad
    exact ne (adjacent_unique G (by omega) rr sr wr ws)
  have nl : w ∉ lights G J := by
    intro t
    have a : inside G J w ≤ 6 := (mem_filter.mp t).2
    omega
  exact ⟨w,mem_sdiff.mpr ⟨wj,nl⟩,
    mem_filter.mpr ⟨mem_filter.mpr ⟨hx,wx⟩,dw,two,r,rr,wr,xr⟩,
    mem_filter.mpr ⟨mem_filter.mpr ⟨hy,wy⟩,dw,two,s,sr,ws,ys⟩⟩

lemma paid_two (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {gap : ℕ} {v : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card)
    {w : V} (dw : inside G J w = 7) (two : inside G (roots G J) w = 2) :
    twice G (paidBuds G J w) ≤ 12 := by
  let B := paidBuds G J w
  have indep : ∀ r ∈ roots G J, ∀ C ⊆ B, (∀ x ∈ C, G.Adj x r) → twice G C = 0 := by
    intro r rr C sub adj
    have z : ∀ x ∈ C, inside G C x = 0 := by
      intro x hx
      by_contra bad
      obtain ⟨y,hy,xy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
      exact (three_path G h n hn p d jc (paid_sub G J w (sub hx)) (paid_sub G J w (sub hy))
        xy rr rr (adj x hx) (adj y hy)).1 rfl
    rw [twice,sum_congr rfl z,sum_const_zero]
  obtain ⟨a,b,_,ab⟩ := card_eq_two.mp (show (links G (roots G J) w).card = 2 by rw [link_card,two])
  have ar := (mem_filter.mp (show a ∈ links G (roots G J) w by simp [ab])).1
  have br := (mem_filter.mp (show b ∈ links G (roots G J) w by simp [ab])).1
  have small := paid_card G J w
  let C := B.filter (fun x => G.Adj x a)
  have sub : C ⊆ B := filter_subset _ _
  refine bipartite_five G sub (by omega) (indep a ar C sub (fun _ hx => (mem_filter.mp hx).2))
    (indep b br _ sdiff_subset ?_)
  intro x hx
  obtain ⟨xb,xc⟩ := mem_sdiff.mp hx
  obtain ⟨r,rr,wr,xr⟩ := (mem_filter.mp xb).2.2.2
  have rw' : r ∈ links G (roots G J) w := mem_filter.mpr ⟨rr,wr⟩
  simp [ab] at rw'
  rcases rw' with e|e
  · subst r; exact False.elim (xc (mem_filter.mpr ⟨xb,xr⟩))
  subst r
  exact xr

lemma three_partner (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {gap : ℕ} {v : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card)
    {w : V} (wj : w ∈ J) (dw : inside G J w = 7) (many : 3 ≤ inside G (roots G J) w) :
    1 ≤ inside G (J \ lights G J) w ∧
    ∃ z ∈ J \ lights G J, G.Adj w z ∧ inside G J z = 7 ∧ 3 ≤ inside G (roots G J) z := by
  obtain ⟨T,ts,tc⟩ := exists_subset_card_eq
    (show 3 ≤ (links G (roots G J) w).card by rw [link_card];exact many)
  have tr := Subset.trans ts (filter_subset _ _)
  obtain ⟨_,z,zj,dz,zw,adj⟩ := three_star G h n hn p d jc wj dw tr tc (fun _ ha => (mem_filter.mp (ts ha)).2)
  have zh : z ∈ J \ lights G J := by
    refine mem_sdiff.mpr ⟨zj,?_⟩
    intro l
    have u : inside G J z ≤ 6 := (mem_filter.mp l).2
    omega
  have a := (inside_pos G).mpr (show ∃ x ∈ J \ lights G J, G.Adj w x from ⟨z,zh,zw.symm⟩)
  have b := inside_mono G tr z
  rw [inside_universal G (fun _ ha => (adj _ ha).symm),tc] at b
  exact ⟨a,z,zh,zw.symm,dz,b⟩

def ninthPenalty (r : ℕ) : ℕ :=
  if r ≤ 2 then 28 else if r = 3 then 24 else if r = 4 then 18 else if r = 5 then 10 else 0

def ninthWeight (J : Finset V) (w : V) : ℕ :=
  if inside G J w = 8 then 40 else ninthPenalty (inside G (roots G J) w)

lemma paid_point (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {gap : ℕ} {v : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card)
    {w : V} (wh : w ∈ J \ lights G J) :
    ninthWeight G J w + 10*inside G (roots G J) w + twice G (paidBuds G J w) ≤
      60*(inside G J w - 6) := by
  obtain ⟨wj,nl⟩ := mem_sdiff.mp wh
  have ne : ¬ inside G J w ≤ 6 := fun t => nl (mem_filter.mpr ⟨wj,t⟩)
  have b := inside_add G h w J
  have small := paid_card G J w
  have zero : (inside G J w ≠ 7 ∨ inside G (roots G J) w < 2) → twice G (paidBuds G J w) = 0 := by
    intro test
    have e : paidBuds G J w = ∅ := by
      ext x
      simp only [paidBuds,mem_filter,notMem_empty,iff_false]
      rintro ⟨_,a,c,_⟩
      omega
    rw [e,twice,sum_empty]
  unfold ninthWeight
  split
  · have := zero (.inl (by omega))
    omega
  have dw : inside G J w = 7 := by omega
  by_cases low : inside G (roots G J) w ≤ 2
  · have a : twice G (paidBuds G J w) ≤ 12 := by
      rcases lt_or_eq_of_le low with t|t
      · rw [zero (.inr t)];decide
      exact paid_two G h n hn p d jc dw t
    rw [ninthPenalty,if_pos low]
    omega
  have u := (three_partner G h n hn p d jc wj dw (by omega)).1
  have c := twice_cap G (paidBuds G J w)
  have ar : (paidBuds G J w).card = 0 ∨ (paidBuds G J w).card = 1 ∨
      (paidBuds G J w).card = 2 ∨ (paidBuds G J w).card = 3 := by omega
  unfold ninthPenalty
  rcases ar with e|e|e|e <;> rw [e] at c <;> split_ifs <;> omega

lemma ninth_budget (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {gap K : ℕ} {v : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card)
    (deg : ∀ x ∈ J, 5 ≤ inside G J x) (k : twice G J + K = 6*J.card) :
    61*K + twice G (J \ shellBall G J 1) + (∑ w ∈ J \ lights G J, ninthWeight G J w)
      ≤ 6*J.card := by
  let R := roots G J
  let P := shellBall G J 1
  let F := J \ lights G J
  have rp : R ⊆ P := ball_roots G J 1
  have pl : P ⊆ lights G J := ball_light G J 1
  have pj : P ⊆ J := Subset.trans pl (filter_subset _ _)
  have z : twice G R + 2*R.card = 2*R.card := ball_tree G (i := 0) d.thin (by decide)
  have a : across G (P \ R) R + across G R F = 4*R.card + R.card :=
    ball_across G (i := 0) d.thin (by decide) deg
  have b : P.card + across G R F = 5*R.card + R.card :=
    ball_expansion G (i := 0) d.thin (by decide) deg
  have c : across G P J + R.card = 6*P.card := light_sum G deg rp pl
  have e := twice_diff G pj
  have f := twice_diff G rp
  rw [across_diff G rp,across_sym G R (P \ R)] at f
  change twice G (P \ R) + 2*(twice G R + across G (P \ R) R) = twice G P + twice G R at f
  have u : twice G (J \ P) + 60*R.card ≤ twice G J + twice G (P \ R) + 10*across G R F := by
    omega
  have q := sum_le_sum (s := F) (fun _ hw => paid_point G h n hn p d jc hw)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at q
  change (∑ w ∈ F, ninthWeight G J w) + 10*across G F R + (∑ w ∈ F, twice G (paidBuds G J w)) ≤
    60*heavyCost G J at q
  rw [across_sym] at q
  have ch : twice G (P \ R) ≤ ∑ w ∈ F, twice G (paidBuds G J w) := buds_charged G h n hn p d jc
  have t : heavyCost G J + 6*J.card = twice G J + R.card := heavy_budget G deg
  change 61*K + twice G (J \ P) + (∑ w ∈ F, ninthWeight G J w) ≤ 6*J.card
  omega

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma nat_sum_sub {S T : Finset V} (f : V → ℕ) (sub : T ⊆ S) :
    (∑ x ∈ T, f x) ≤ ∑ x ∈ S, f x := by
  have := sum_sdiff (f := f) sub
  omega

lemma mate_even {F : Finset V} (one : ∀ w ∈ F, inside G F w = 1)
    {r : V} (share : ∀ w ∈ F, ∀ z ∈ F, G.Adj w z → G.Adj w r → G.Adj z r) :
    ∃ k, inside G F r = 2*k := by
  let T := links G F r
  have regular : ∀ w ∈ T, inside G T w = 1 := by
    intro w hw
    obtain ⟨wf,rw⟩ := mem_filter.mp hw
    have u := inside_mono G (show T ⊆ F from filter_subset _ _) w
    have a := one w wf
    obtain ⟨z,zf,wz⟩ := (inside_pos G).mp (show 0 < inside G F w by omega)
    have b := (inside_pos G).mpr
      (show ∃ z ∈ T, G.Adj w z from ⟨z,mem_filter.mpr ⟨zf,(share w wf z zf wz rw.symm).symm⟩,wz⟩)
    omega
  obtain ⟨k,c⟩ := twice_even G T
  rw [twice,sum_congr rfl regular,sum_const,smul_eq_mul,mul_one] at c
  exact ⟨k,(link_card G F r).symm.trans c⟩

variable [Fintype V]
lemma three_shared (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {gap : ℕ} {v : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card)
    {w z : V} (wj : w ∈ J) (dw : inside G J w = 7) (many : 3 ≤ inside G (roots G J) w)
    (only : inside G (J \ lights G J) w ≤ 1)
    (zh : z ∈ J \ lights G J) (wz : G.Adj w z) :
    links G (roots G J) w ⊆ links G (roots G J) z := by
  intro r hr
  let E := links G (roots G J) w
  have c : 2 ≤ (E.erase r).card := by
    rw [card_erase_of_mem hr,link_card]
    omega
  obtain ⟨P,ps,pc⟩ := exists_subset_card_eq c
  have rp : r ∉ P := fun a => notMem_erase _ _ (ps a)
  have sub : insert r P ⊆ E := insert_subset hr (Subset.trans ps (erase_subset _ _))
  have tr := Subset.trans sub (filter_subset _ _)
  obtain ⟨_,y,yj,dy,yw,adj⟩ := three_star G h n hn p d jc wj dw tr
    (by rw [card_insert_of_notMem rp,pc]) (fun _ ha => (mem_filter.mp (sub ha)).2)
  have yh : y ∈ J \ lights G J := by
    refine mem_sdiff.mpr ⟨yj,?_⟩
    intro l
    have u : inside G J y ≤ 6 := (mem_filter.mp l).2
    omega
  have e := adjacent_unique G only zh yh wz yw.symm
  subst z
  exact mem_filter.mpr ⟨(mem_filter.mp hr).1,adj r (mem_insert_self _ _)⟩

lemma ninth_matching (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {gap : ℕ} {v : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card)
    (limit : (∑ w ∈ J \ lights G J, ninthWeight G J w) ≤ 26) :
    ∀ w ∈ J \ lights G J, inside G J w = 7 ∧ 5 ≤ inside G (roots G J) w ∧
      inside G (J \ lights G J) w = 1 := by
  let F := J \ lights G J
  let R := roots G J
  let wt := ninthWeight G J
  have base : ∀ w ∈ F, inside G J w = 7 ∧ 3 ≤ inside G R w ∧
      1 ≤ inside G F w ∧ wt w = ninthPenalty (inside G R w) := by
    intro w hw
    have b := (nat_sum_sub wt (singleton_subset_iff.mpr hw)).trans limit
    rw [sum_singleton] at b
    obtain ⟨wj,nl⟩ := mem_sdiff.mp hw
    have ne : ¬ inside G J w ≤ 6 := fun t => nl (mem_filter.mpr ⟨wj,t⟩)
    have c := inside_add G h w J
    unfold wt ninthWeight at b
    split at b
    · omega
    rename_i e
    have dw : inside G J w = 7 := by omega
    have many : 3 ≤ inside G (roots G J) w := by
      by_contra! bad
      rw [ninthPenalty,if_pos (by omega)] at b
      omega
    exact ⟨dw,many,(three_partner G h n hn p d jc wj dw many).1,if_neg e⟩
  have one : ∀ w ∈ F, inside G F w = 1 := by
    intro w hw
    obtain ⟨dw,mw,lo,_⟩ := base w hw
    by_contra bad
    have small := paid_card G J w
    change (paidBuds G J w).card + inside G R w + inside G F w ≤ inside G J w at small
    have cost : ∀ z ∈ insert w (links G F w), 10 ≤ wt z := by
      intro z hz
      have zf : z ∈ F := (insert_subset hw (filter_subset _ _)) hz
      obtain ⟨dz,mz,_,wz⟩ := base z zf
      have low : inside G R z ≤ 5 := by
        rcases mem_insert.mp hz with e|a
        · subst z;omega
        by_contra! big
        have c := paid_card G J z
        change (paidBuds G J z).card + inside G R z + inside G F z ≤ inside G J z at c
        have onez : inside G F z ≤ 1 := by omega
        have q := three_shared G h n hn p d jc (mem_sdiff.mp zf).1 dz mz onez hw (mem_filter.mp a).2.symm
        have le := card_le_card q
        rw [link_card,link_card] at le
        change inside G R z ≤ inside G R w at le
        omega
      rw [wz,ninthPenalty]
      split_ifs <;> omega
    have a := (sum_le_sum cost).trans ((nat_sum_sub wt
      (show insert w (links G F w) ⊆ F from insert_subset hw (filter_subset _ _))).trans limit)
    have nw : w ∉ links G F w := fun a => (mem_filter.mp a).2.ne rfl
    rw [sum_const,smul_eq_mul,card_insert_of_notMem nw,link_card] at a
    omega
  intro w hw
  obtain ⟨dw,mw,_,ew⟩ := base w hw
  have ow := one w hw
  obtain ⟨z,zf,wz⟩ := (inside_pos G).mp (show 0 < inside G F w by omega)
  obtain ⟨dz,mz,_,ez⟩ := base z zf
  have e := Subset.antisymm
    (three_shared G h n hn p d jc (mem_sdiff.mp hw).1 dw mw ow.le zf wz)
    (three_shared G h n hn p d jc (mem_sdiff.mp zf).1 dz mz (one z zf).le hw wz.symm)
  have eq := congrArg Finset.card e
  rw [link_card,link_card] at eq
  change inside G R w = inside G R z at eq
  have a := (nat_sum_sub wt (show ({w,z} : Finset V) ⊆ F from
    insert_subset hw (singleton_subset_iff.mpr zf))).trans limit
  rw [sum_insert (by simp [wz.ne]),sum_singleton,ew,ez,← eq,ninthPenalty] at a
  refine ⟨dw,?_,ow⟩
  change 5 ≤ inside G R w
  split_ifs at a <;> omega

set_option maxHeartbeats 1200000 in
lemma ninth_no_heavy (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {gap : ℕ} {v : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card)
    (deg : ∀ x ∈ J, 5 ≤ inside G J x)
    (rc : 4 ≤ (roots G J).card)
    (limit : (∑ w ∈ J \ lights G J, ninthWeight G J w) ≤ 26) :
    lights G J = J := by
  let R := roots G J
  let F := J \ lights G J
  let D := lights G J \ R
  have lj : lights G J ⊆ J := filter_subset _ _
  have rl : R ⊆ lights G J := ball_light G J 0
  have fj : F ⊆ J := sdiff_subset
  have dj : D ⊆ J := Subset.trans sdiff_subset lj
  have matching := ninth_matching G h n hn p d jc limit
  have one : ∀ w ∈ F, inside G F w = 1 := fun _ hw => (matching _ hw).2.2
  have rootcap : ∀ r ∈ R, inside G F r ≤ 4 := by
    intro r hr
    have c : inside G J r = 5 := (mem_filter.mp hr).2
    have u := inside_mono G fj r
    have share : ∀ w ∈ F, ∀ z ∈ F, G.Adj w z → G.Adj w r → G.Adj z r := by
      intro w hw z hz wz wr
      obtain ⟨dw,mw,ow⟩ := matching w hw
      have a := three_shared G h n hn p d jc (fj hw) dw (by omega) ow.le hz wz
      exact (mem_filter.mp (a (mem_filter.mpr ⟨hr,wr⟩))).2
    obtain ⟨k,e⟩ := mate_even G one share
    omega
  have count := sum_le_sum rootcap
  rw [sum_const,smul_eq_mul] at count
  change across G R F ≤ R.card*4 at count
  have expansion : (shellBall G J 1).card + across G R F = 5*R.card + R.card :=
    ball_expansion G (i := 0) d.thin (by decide) deg
  have dc : 4 ≤ D.card := by
    have := card_le_card (ball_light G J 1)
    change 4 ≤ R.card at rc
    unfold D
    rw [card_sdiff_of_subset rl]
    omega
  have loss : ∀ w ∈ F, 10*inside G D w ≤ ninthWeight G J w := by
    intro w hw
    obtain ⟨dw,mw,ow⟩ := matching w hw
    have a := inside_split G lj w
    have b := inside_split G rl w
    unfold D R
    rw [ninthWeight,if_neg (by omega),ninthPenalty]
    unfold R at b
    split_ifs <;> omega
  have total := (sum_le_sum loss).trans limit
  rw [← mul_sum] at total
  change 10*across G F D ≤ 26 at total
  rw [across_sym] at total
  suffices strong : Strong G D by
    apply Subset.antisymm lj
    intro w wj
    by_contra wl
    obtain ⟨dw,mw,_⟩ := matching w (mem_sdiff.mpr ⟨wj,wl⟩)
    obtain ⟨T,ts,tc⟩ := exists_subset_card_eq
      (show 3 ≤ (links G (roots G J) w).card by rw [link_card];omega)
    have tr := Subset.trans ts (filter_subset _ _)
    have weak := (three_star G h n hn p d jc wj dw tr tc (fun _ ha => (mem_filter.mp (ts ha)).2)).1
    obtain ⟨C,cd,core⟩ := strong
    apply weak
    refine ⟨C,?_,core⟩
    intro z hz
    refine mem_sdiff.mpr ⟨dj (cd hz),?_⟩
    obtain ⟨zl,nr⟩ := mem_sdiff.mp (cd hz)
    intro bad
    rcases mem_insert.mp bad with e|zt
    · subst z;exact wl zl
    exact nr (tr zt)
  have left : ∀ x ∈ D, 5 ≤ inside G D x + inside G F x := by
    intro x hx
    obtain ⟨xl,nr⟩ := mem_sdiff.mp hx
    have r := ball_parent G (i := 0) d.thin (by decide) xl nr
    change inside G R x ≤ 1 at r
    have b : inside G (lights G J) x = inside G D x + inside G R x := inside_split G rl x
    have a : inside G J x = inside G F x + inside G (lights G J) x := inside_split G lj x
    have u := deg x (dj hx)
    have ne : inside G J x ≠ 5 := fun e => nr (mem_filter.mpr ⟨dj hx,e⟩)
    omega
  by_contra weak
  obtain ⟨x,hx,dx⟩ := weak_point G weak (card_pos.mp (by omega))
  have erase : Weak G (D.erase x) := fun ⟨C,cs,c⟩ =>
    weak ⟨C,Subset.trans cs (erase_subset _ _),c⟩
  obtain ⟨y,hy,dy⟩ := weak_point G erase (card_pos.mp (by rw [card_erase_of_mem hx];omega))
  obtain ⟨ne,yd⟩ := mem_erase.mp hy
  have a := left x hx
  have b := left y yd
  have c := inside_erase G hx y
  have pair := nat_sum_sub (inside G F) (show ({y,x} : Finset V) ⊆ D from
    insert_subset yd (singleton_subset_iff.mpr hx))
  rw [sum_insert (by simp [ne]),sum_singleton] at pair
  unfold across at total
  split at c <;> omega

end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma twenty_roots {R B : Finset V} (p : PairLayer G R B)
    (rc : R.card = 20) (bc : B.card ≤ 21)
    (light : ∀ x ∈ B, inside G B x + inside G R x = 6) : False := by
  let Y := B.filter (fun x => inside G R x = 5)
  let Z := B \ Y
  have yb : Y ⊆ B := filter_subset _ _
  have high : ∀ x ∈ B, 2 ≤ inside G R x → 0 < inside G B x := by
    intro x hx d
    obtain ⟨r,hr,s,hs,ne⟩ := two_in (show 2 ≤ (links G R x).card by rw [link_card];exact d)
    obtain ⟨rr,xr⟩ := mem_filter.mp hr
    obtain ⟨sr,xs⟩ := mem_filter.mp hs
    obtain ⟨y,hy,_,xy,_⟩ := p.pairs x hx (light x hx) r rr s sr ne.symm xr.symm xs.symm
    exact (inside_pos G).mpr ⟨_,hy,xy⟩
  have cap : ∀ x ∈ B, inside G R x ≤ 5 := by
    intro x hx
    have act := high x hx
    by_contra! bad
    have a := act (by omega)
    have := light x hx
    omega
  have partner : ∀ x ∈ Y, ∃ y ∈ Y, G.Adj x y ∧ ∀ r ∈ R, G.Adj r x → G.Adj r y := by
    intro x hx
    have d : inside G R x = 5 := (mem_filter.mp hx).2
    obtain ⟨y,hy,_,xy,c⟩ := pair_mate G p (yb hx) (light x (yb hx)) (by omega)
    have sub : links G R x ⊆ links G R y := by
      intro r hr
      obtain ⟨rr,xr⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨rr,(c r rr xr.symm).symm⟩
    have u := card_le_card sub
    rw [link_card,link_card] at u
    have := cap y hy
    exact ⟨y,mem_filter.mpr ⟨hy,by omega⟩,xy,c⟩
  have oneB : ∀ x ∈ Y, inside G B x = 1 := by
    intro x hx
    have d : inside G R x = 5 := (mem_filter.mp hx).2
    have := light x (yb hx)
    omega
  have oneY : ∀ x ∈ Y, inside G Y x = 1 := by
    intro x hx
    obtain ⟨y,hy,xy,_⟩ := partner x hx
    have a := (inside_pos G).mpr (show ∃ z ∈ Y, G.Adj x z from ⟨y,hy,xy⟩)
    have b := inside_mono G yb x
    have := oneB x hx
    omega
  have odd : ∀ r ∈ R, 1 ≤ inside G Z r := by
    intro r hr
    have share : ∀ x ∈ Y, ∀ z ∈ Y, G.Adj x z → G.Adj x r → G.Adj z r := by
      intro x hx z hz xz xr
      obtain ⟨y,hy,xy,c⟩ := partner x hx
      have e := adjacent_unique G (oneY x hx).le hz hy xz xy
      subst z
      exact (c r hr xr.symm).symm
    obtain ⟨k,e⟩ := mate_even G oneY share
    have a : inside G B r = inside G Z r + inside G Y r := inside_split G yb r
    have := p.roots r hr
    omega
  have low : ∀ z ∈ Z, inside G R z ≤ 4 := by
    intro z hz
    obtain ⟨zb,ny⟩ := mem_sdiff.mp hz
    have a : inside G R z ≠ 5 := fun d => ny (mem_filter.mpr ⟨zb,d⟩)
    have := cap z zb
    omega
  have bounds := sum_le_sum low
  rw [sum_const,smul_eq_mul] at bounds
  change across G Z R ≤ Z.card*4 at bounds
  rw [across_sym] at bounds
  have all : across G R B = 100 := by
    rw [across,sum_congr rfl p.roots,sum_const,smul_eq_mul,rc]
  have mate : across G R Y = Y.card*5 := by
    have d : ∀ x ∈ Y, inside G R x = 5 := fun _ hx => (mem_filter.mp hx).2
    rw [across_sym,across,sum_congr rfl d,sum_const,smul_eq_mul]
  have a : across G R B = across G R Y + across G R Z := across_diff G yb R
  have b : Z.card = B.card - Y.card := card_sdiff_of_subset yb
  have c := card_le_card yb
  have u := sum_le_sum odd
  rw [sum_const,smul_eq_mul] at u
  change R.card*1 ≤ across G R Z at u
  have unique := regular_lower G odd (by change across G R Z = R.card*1;omega)
  have tiny : ∀ z ∈ Z, inside G R z ≤ 1 := by
    intro z hz
    obtain ⟨zb,ny⟩ := mem_sdiff.mp hz
    by_contra! bad
    obtain ⟨r,hr,s,hs,ne⟩ := two_in (show 2 ≤ (links G R z).card by rw [link_card];omega)
    obtain ⟨rr,zr⟩ := mem_filter.mp hr
    obtain ⟨sr,zs⟩ := mem_filter.mp hs
    obtain ⟨y,hy,_,zy,ry,_⟩ := p.pairs z zb (light z zb) r rr s sr ne.symm zr.symm zs.symm
    by_cases ym : y ∈ Y
    · obtain ⟨x,hx,yx,_⟩ := partner y ym
      exact ny ((adjacent_unique G (oneB y ym).le (yb hx) zb yx zy.symm) ▸ hx)
    exact zy.ne (adjacent_unique G (unique r rr).le hz (mem_sdiff.mpr ⟨hy,ym⟩) zr.symm ry)
  have small := sum_le_sum tiny
  rw [sum_const,smul_eq_mul] at small
  change across G Z R ≤ Z.card*1 at small
  rw [across_sym] at small
  omega

lemma ninth_subpair (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A D R : Finset V} (hm : Densest G A) (le : D.card ≤ A.card+3)
    (eq : twice G D + 10*A.card = twice G A + 10*D.card)
    (sub : R ⊆ D) (rc : 4 ≤ R.card)
    (lo : ∀ r ∈ R, inside G D r = 5)
    (hi : ∀ x ∈ D \ R, inside G D x = 6)
    (isol : ∀ r ∈ R, inside G R r = 0) : PairLayer G R (D \ R) := by
  have dc := card_le_card sub
  have independent : ∀ r ∈ R, ∀ s ∈ R, ¬ G.Adj r s := by
    intro r rr s sr rs
    have a := (inside_pos G).mpr (show ∃ y ∈ R, G.Adj r y from ⟨s,sr,rs⟩)
    rw [isol r rr] at a
    omega
  constructor
  · intro r rr
    have a := inside_split G sub r
    rw [lo r rr,isol r rr] at a
    omega
  intro x xb _ r rr s sr ne rx sx
  have rd := sub rr
  have sd := sub sr
  have xd := (mem_sdiff.mp xb).1
  have se : s ∈ D.erase r := mem_erase.mpr ⟨ne.symm,sd⟩
  have xe : x ∈ (D.erase r).erase s :=
    mem_erase.mpr ⟨sx.ne.symm,mem_erase.mpr ⟨rx.ne.symm,xd⟩⟩
  obtain ⟨ra,rb⟩ := delete_data G rd
  obtain ⟨sa,sb⟩ := delete_data G se
  obtain ⟨xa,xc⟩ := delete_data G xe
  have ds := inside_erase G rd s
  have dx := inside_erase G rd x
  have ex := inside_erase G se x
  rw [if_neg (independent r rr s sr)] at ds
  rw [if_pos rx] at dx
  rw [if_pos sx] at ex
  have a := lo r rr
  have b := lo s sr
  have c := hi x xb
  have weak : Weak G (((D.erase r).erase s).erase x) := bad_weak G h hn hm (by omega) (by omega)
  obtain ⟨y,hy,dy⟩ := weak_point G weak (card_pos.mp (by omega))
  have yd := (mem_erase.mp (mem_erase.mp (mem_erase.mp hy).2).2).2
  have u := inside_erase G rd y
  have v := inside_erase G se y
  have w := inside_erase G xe y
  have yn : y ∉ R := by
    intro yr
    have := lo y yr
    rw [if_neg (independent r rr y yr)] at u
    rw [if_neg (independent s sr y yr)] at v
    split at w <;> omega
  have yb := mem_sdiff.mpr ⟨yd,yn⟩
  have f := hi y yb
  refine ⟨y,yb,(inside_split G sub y).symm.trans f,?_⟩
  split at u <;> split at v <;> split at w <;> first | omega | exact ⟨by assumption,by assumption,by assumption⟩

lemma ninth_buds_pair (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {gap : ℕ} {v : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card)
    (deg : ∀ x ∈ J, 5 ≤ inside G J x)
    (je : twice G J + 10*A.card = twice G A + 10*J.card)
    (rc : 1 ≤ (roots G J).card) (all : lights G J = J) :
    let D := J \ roots G J
    let R := buds G J
    R ⊆ D ∧ R.card = 5*(roots G J).card ∧ PairLayer G R (D \ R) ∧
      (∀ x ∈ D \ R, inside G D x = 6) ∧ (∀ r ∈ R, inside G R r = 0) := by
  let D := J \ roots G J
  let R := buds G J
  have rj : roots G J ⊆ J := filter_subset _ _
  have rs := ball_roots G J 1
  have rd : R ⊆ D := by
    intro r hr
    obtain ⟨a,b⟩ := mem_sdiff.mp hr
    exact mem_sdiff.mpr ⟨(mem_filter.mp (ball_light G J 1 a)).1,b⟩
  have size : D.card = J.card - (roots G J).card := card_sdiff_of_subset rj
  have j := d.size
  have small := card_le_card rj
  have exp := ball_expansion G (i := 0) d.thin (by decide) deg
  rw [all,show J \ J = ∅ by ext;simp,show shellBall G J 0 = roots G J from rfl,across_sym,across,sum_empty] at exp
  change (shellBall G J 1).card + 0 = 5*(roots G J).card + (roots G J).card at exp
  have c : R.card = 5*(roots G J).card := by
    unfold R buds
    rw [card_sdiff_of_subset rs]
    omega
  have z : twice G (roots G J) + 2*(roots G J).card = 2*(roots G J).card :=
    ball_tree G (i := 0) d.thin (by decide)
  have b := twice_diff G rj
  have a : ∀ x ∈ roots G J, inside G J x = 5 := fun _ hx => (mem_filter.mp hx).2
  rw [across,sum_congr rfl a,sum_const,smul_eq_mul] at b
  change twice G D + _ = _ at b
  have eq : twice G D + 10*A.card = twice G A + 10*D.card := by omega
  have six : ∀ x ∈ D, inside G J x = 6 := by
    intro x hx
    obtain ⟨xj,nr⟩ := mem_sdiff.mp hx
    have e : inside G J x ≠ 5 := fun k => nr (mem_filter.mpr ⟨xj,k⟩)
    have u : inside G J x ≤ 6 :=
      (mem_filter.mp (show x ∈ lights G J from all.symm ▸ xj)).2
    have := deg x xj
    omega
  have lo : ∀ r ∈ R, inside G D r = 5 := by
    intro r hr
    have e : inside G J r = inside G D r + inside G (roots G J) r := inside_split G rj r
    rw [six r (rd hr),(bud_parent G d.thin hr).2.2] at e
    omega
  have hi : ∀ x ∈ D \ R, inside G D x = 6 := by
    intro x hx
    obtain ⟨xd,nx⟩ := mem_sdiff.mp hx
    have e : inside G J x = inside G D x + inside G (roots G J) x := inside_split G rj x
    rw [six x xd] at e
    by_contra bad
    have u : 0 < inside G (roots G J) x := by omega
    have xl : x ∈ lights G J := by rw [all]; exact (mem_sdiff.mp xd).1
    exact nx (mem_sdiff.mpr ⟨mem_filter.mpr ⟨xl,.inr u⟩,(mem_sdiff.mp xd).2⟩)
  have zero := buds_charged G h n hn p d jc
  rw [all,show J \ J = ∅ by ext;simp,sum_empty] at zero
  have isol : ∀ r ∈ R, inside G R r = 0 := by
    intro r hr
    have a := nat_sum_sub (inside G R) (singleton_subset_iff.mpr hr)
    rw [sum_singleton] at a
    exact Nat.eq_zero_of_le_zero (a.trans zero)
  have pair := ninth_subpair G h hn d.max (by omega) eq rd (by omega) lo hi isol
  exact ⟨rd,c,pair,hi,isol⟩

lemma ninth_too_many (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {gap : ℕ} {v : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card)
    (deg : ∀ x ∈ J, 5 ≤ inside G J x)
    (je : twice G J + 10*A.card = twice G A + 10*J.card)
    (cap : J.card ≤ 45) (rc : (roots G J).card = 4) (all : lights G J = J) : False := by
  obtain ⟨rd,c,pair,hi,_⟩ := ninth_buds_pair G h n hn p d jc deg je (by omega) all
  have a := card_sdiff_of_subset (show roots G J ⊆ J from filter_subset _ _)
  exact twenty_roots G pair (by omega) (by rw [card_sdiff_of_subset rd];omega)
    (fun x hx => (inside_split G rd x).symm.trans (hi x hx))

theorem ninth_small (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {gap K : ℕ} {v : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card)
    (deg : ∀ x ∈ J, 5 ≤ inside G J x)
    (je : twice G J + 10*A.card = twice G A + 10*J.card)
    (cap : J.card ≤ 45) (k : twice G J + K = 6*J.card) : K ≤ 2 := by
  have budget := ninth_budget G h n hn p d jc deg k
  have t := heavy_budget G deg
  obtain ⟨q,eq⟩ := twice_even G J
  by_contra! bad
  have all := ninth_no_heavy G h n hn p d jc deg (by omega) (by omega)
  rw [heavyCost,all,show J \ J = ∅ by ext;simp,sum_empty] at t
  exact ninth_too_many G h n hn p d jc deg je cap (by omega) all

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def tenMiddle (J : Finset V) := (J \ roots G J) \ buds G J

structure TenMarks (J D : Finset V) : Prop where
  sub : D ⊆ J
  size : D.card = 5
  avoid : ∀ x ∈ roots G J \ D, inside G (buds G J \ D) x ≤ (D ∩ roots G J).card
  rotate : ∀ u ∈ buds G J \ D, ∀ p ∈ tenMiddle G J \ D, ∀ q ∈ tenMiddle G J \ D,
    G.Adj u p → G.Adj u q → G.Adj p q →
    (∀ v ∈ buds G J \ D, G.Adj v p → G.Adj v q → v = u) ∧
    ∀ x ∈ roots G J, G.Adj u x → ∃ w ∈ D ∩ buds G J, G.Adj w x ∧ G.Adj w p ∧ G.Adj w q

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def Unpaired (B : Finset V) (u p : V) : Prop :=
  ∀ w ∈ B, G.Adj u w → ¬ G.Adj p w

lemma unpaired_unique {R B : Finset V} (pair : PairLayer G R B)
    {p u : V} (pb : p ∈ B) (light : inside G B p + inside G R p = 6)
    (ur : u ∈ R) (up : G.Adj u p) (free : Unpaired G B u p) :
    ∀ v ∈ R, G.Adj v p → v = u := by
  intro v vr vp
  by_contra ne
  obtain ⟨w,wb,_,pw,_,uw⟩ := pair.pairs p pb light v vr u ur ne vp up
  exact free w wb uw pw

structure TenFrame (R B : Finset V) : Prop where
  rc : R.card = 10
  bc : B.card ≤ 33
  pair : PairLayer G R B
  light : ∀ p ∈ B, inside G B p + inside G R p = 6
  clash : ∀ u ∈ R, ∀ p ∈ B, ∀ v ∈ R, ∀ q ∈ B, G.Adj u p → G.Adj v q →
    G.Adj p q → Unpaired G B u p →
    ∃ w ∈ B, G.Adj q w ∧ G.Adj v w ∧ (G.Adj u w ∨ G.Adj p w)

lemma unpaired_degree {R B : Finset V} (a : TenFrame G R B)
    {p u : V} (pb : p ∈ B) (ur : u ∈ R) (up : G.Adj u p) (free : Unpaired G B u p) :
    inside G B p = 5 := by
  have d := a.light p pb
  have eq : links G R p = {u} := by
    ext v
    constructor
    · intro hv
      obtain ⟨vr,pv⟩ := mem_filter.mp hv
      exact mem_singleton.mpr (unpaired_unique G a.pair pb d ur up free v vr pv.symm)
    intro hv
    rw [mem_singleton.mp hv]
    exact mem_filter.mpr ⟨ur,up.symm⟩
  have c := link_card G R p
  rw [eq,card_singleton] at c
  omega

variable [Fintype V]
set_option maxHeartbeats 900000 in
lemma ten_frame (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A S R : Finset V} (hm : Densest G A) (le : S.card ≤ A.card+3)
    (eq : twice G S + 10*A.card = twice G A + 10*S.card)
    (sub : R ⊆ S) (rc : R.card = 10) (bc : (S \ R).card ≤ 33)
    (pair : PairLayer G R (S \ R)) (hi : ∀ x ∈ S \ R, inside G S x = 6)
    (isol : ∀ r ∈ R, inside G R r = 0) : TenFrame G R (S \ R) := by
  have light : ∀ p ∈ S \ R, inside G (S \ R) p + inside G R p = 6 :=
    fun x hx => (inside_split G sub x).symm.trans (hi x hx)
  have lo : ∀ r ∈ R, inside G S r = 5 := by
    intro r hr
    rw [inside_split G sub,pair.roots r hr,isol r hr]
  refine ⟨rc,bc,pair,light,?_⟩
  intro u ur p pb v vr q qb up vq pq free
  have uv : u ≠ v := by
    intro e
    subst v
    exact free q qb vq pq
  obtain ⟨ps,pr⟩ := mem_sdiff.mp pb
  obtain ⟨qs,qr⟩ := mem_sdiff.mp qb
  have uq : u ≠ q := by grind
  have pv : p ≠ v := by grind
  have a := up.ne
  have b := vq.ne
  have c := pq.ne
  let T : Finset V := {u,p,v,q}
  have tc : T.card = 4 := by simp [T,a,uv,uq,pv,c,b]
  have ts : T ⊆ S := insert_subset (sub ur) (insert_subset ps (insert_subset (sub vr)
    (singleton_subset_iff.mpr qs)))
  have acrossT : across G T S = 22 := by
    simp [across,T,a,uv,uq,pv,c,b,lo u ur,lo v vr,hi p pb,hi q qb]
  have six : 6 ≤ twice G T := by
    simp [-sum_boole,twice,inside,T,a,uv,uq,pv,c,b,up,up.symm,pq,pq.symm,vq,vq.symm]
    omega
  have dc := card_sdiff_of_subset ts
  have ds := card_le_card sub
  have count := twice_diff G ts
  have weak : Weak G (S \ T) := bad_weak G h hn hm (by omega) (by omega)
  obtain ⟨w,hw,dw⟩ := weak_point G weak (card_pos.mp (by omega))
  obtain ⟨ws,nw⟩ := mem_sdiff.mp hw
  have splitw := inside_split G ts w
  have splitT : inside G T w = (if G.Adj w u then 1 else 0) +
      ((if G.Adj w p then 1 else 0) + ((if G.Adj w v then 1 else 0) +
      (if G.Adj w q then 1 else 0))) := by
    simp [-sum_boole,inside,T,a,uv,uq,pv,c,b]
  have wr : w ∉ R := by
    intro rw'
    have nu : ¬ G.Adj w u := fun wu => by
      have t := (inside_pos G).mpr (show ∃ y ∈ R, G.Adj w y from ⟨u,ur,wu⟩)
      rw [isol w rw'] at t
      omega
    have nv : ¬ G.Adj w v := fun wv => by
      have t := (inside_pos G).mpr (show ∃ y ∈ R, G.Adj w y from ⟨v,vr,wv⟩)
      rw [isol w rw'] at t
      omega
    have np : ¬ G.Adj w p := fun wp => nw (show w ∈ T by
      rw [unpaired_unique G pair pb (light p pb) ur up free w rw' wp]
      exact mem_insert_self _ _)
    rw [if_neg nu,if_neg np,if_neg nv] at splitT
    have := lo w rw'
    split at splitT <;> omega
  have wb := mem_sdiff.mpr ⟨ws,wr⟩
  have d := hi w wb
  refine ⟨w,wb,?_⟩
  have miss : ¬ (G.Adj w u ∧ G.Adj w p) := fun m => free w wb m.1.symm m.2.symm
  split_ifs at splitT <;> first | omega | grind [SimpleGraph.adj_comm]

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def touches (S T : Finset V) := S.filter (fun x => 0 < inside G T x)
def avoidsTwo (P I W : Finset V) := P.filter (fun x => inside G I x = 0 ∧ inside G W x = 0)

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

lemma no_inside {x : V} {S : Finset V} (d : inside G S x = 0) {y : V} (hy : y ∈ S) :
    ¬ G.Adj x y := fun xy => (Nat.ne_of_gt ((inside_pos G).mpr ⟨y,hy,xy⟩)) d

lemma ten_independent {R B Z : Finset V} (a : TenFrame G R B) (sub : Z ⊆ B)
    (free : ∀ p ∈ Z, ∃ u ∈ R, G.Adj u p ∧ Unpaired G B u p) :
    (∀ p ∈ Z, inside G B p = 5) ∧ ∀ p ∈ Z, inside G Z p = 0 := by
  constructor
  · intro p hp
    obtain ⟨u,ur,up,b⟩ := free p hp
    exact unpaired_degree G a (sub hp) ur up b
  intro p hp
  by_contra bad
  obtain ⟨q,hq,pq⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
  obtain ⟨u,ur,up,b⟩ := free p hp
  obtain ⟨v,vr,vq,c⟩ := free q hq
  obtain ⟨w,wb,qw,vw,_⟩ := a.clash u ur p (sub hp) v vr q (sub hq) up vq pq b
  exact c w wb vw qw

lemma ten_five {R B L : Finset V} (a : TenFrame G R B) (sub : L ⊆ R)
    (lc : 5 ≤ L.card) (free : ∀ u ∈ L, ∀ p ∈ B, G.Adj u p → Unpaired G B u p) :
    False := by
  let Z := touches G B L
  have zb : Z ⊆ B := filter_subset _ _
  have all : ∀ p ∈ Z, ∃ u ∈ R, G.Adj u p ∧ Unpaired G B u p := by
    intro p hp
    obtain ⟨pb,t⟩ := mem_filter.mp hp
    obtain ⟨u,ul,pu⟩ := (inside_pos G).mp t
    exact ⟨u,sub ul,pu.symm,free u ul p pb pu.symm⟩
  obtain ⟨d,z⟩ := ten_independent G a zb all
  have c : across G Z L = L.card*5 := by
    rw [touches_sum,across_sym]
    exact ten_uniform fun u hu => a.pair.roots u (sub hu)
  have small : ∀ p ∈ Z, inside G L p ≤ 1 := by
    intro p hp
    have := a.light p (zb hp)
    have := d p hp
    have := inside_mono G sub p
    omega
  have bound : across G Z L ≤ Z.card*1 := ten_sum small
  have count : across G Z B = Z.card*5 := ten_uniform d
  have zero : across G Z Z = Z.card*0 := ten_uniform z
  have low : ∀ x ∈ B \ Z, inside G Z x ≤ 6 := by
    intro x hx
    have := a.light x (mem_sdiff.mp hx).1
    have := inside_mono G zb x
    omega
  have cap : across G (B \ Z) Z ≤ (B \ Z).card*6 := ten_sum low
  rw [across_diff G zb,across_sym G Z (B \ Z)] at count
  rw [card_sdiff_of_subset zb] at cap
  have := a.bc
  omega

structure TenSplit (R B I W : Finset V) : Prop where
  frame : TenFrame G R B
  ir : I ⊆ R
  wb : W ⊆ B
  three : I.card + W.card = 3
  common : ∀ u ∈ R \ I, ∀ p ∈ B \ W, ∀ q ∈ B \ W, G.Adj u p → G.Adj u q → G.Adj p q →
    (∀ v ∈ R \ I, G.Adj v p → G.Adj v q → v = u) ∧ ∃ w ∈ I, G.Adj w p

lemma ten_free {R B I W : Finset V} (s : TenSplit G R B I W) {p u : V}
    (pb : p ∈ B \ W) (ip : inside G I p = 0) (wp : inside G W p = 0)
    (ur : u ∈ R \ I) (up : G.Adj u p) : Unpaired G B u p := by
  intro q qb uq pq
  have qw := mem_sdiff.mpr ⟨qb,fun t => no_inside G wp t pq⟩
  obtain ⟨w,wi,ww⟩ := (s.common u ur p pb q qw up uq pq).2
  exact no_inside G ip wi ww.symm

lemma ten_marked_pair {R B I W : Finset V} (s : TenSplit G R B I W) {p u v : V}
    (pb : p ∈ B \ W) (ur : u ∈ R \ I) (vr : v ∈ R \ I) (ne : v ≠ u)
    (up : G.Adj u p) (vp : G.Adj v p) :
    ∃ w ∈ W, G.Adj p w ∧ G.Adj u w ∧ G.Adj v w := by
  have b := (mem_sdiff.mp pb).1
  obtain ⟨w,wb,_,pw,uw,vw⟩ := s.frame.pair.pairs p b (s.frame.light p b)
    u (mem_sdiff.mp ur).1 v (mem_sdiff.mp vr).1 ne.symm up vp
  refine ⟨w,?_,pw,uw,vw⟩
  by_contra nw
  exact ne ((s.common u ur p pb w (mem_sdiff.mpr ⟨wb,nw⟩) up uw pw).1 v vr vp vw)

lemma ten_parents {J D : Finset V} (thin : ThinBall G J 3)
    (rc : (roots G J).card = 2) (marks : TenMarks G J D)
    (f : TenFrame G (buds G J) (tenMiddle G J)) (all : lights G J = J) :
    roots G J ⊆ D := by
  have count : ∀ x ∈ roots G J, inside G (buds G J) x = 5 := by
    intro x hx
    have eq : links G J x = links G (buds G J) x := by
      ext y
      constructor
      · intro hy
        obtain ⟨yj,xy⟩ := mem_filter.mp hy
        have yl : y ∈ lights G J := by rw [all];exact yj
        have ny : y ∉ roots G J := by
          intro yr
          have g := grow_roots G (singleton_subset_iff.mpr hx)
          have t := thin _ g (by simp) y (mem_sdiff.mpr ⟨yj,by simp [xy.ne.symm]⟩)
          have u := (inside_pos G).mpr
            (show ∃ z ∈ ({x} : Finset V), G.Adj y z from ⟨x,mem_singleton_self _,xy.symm⟩)
          have dy : inside G J y = 5 := (mem_filter.mp yr).2
          omega
        have pos := (inside_pos G).mpr (show ∃ z ∈ roots G J, G.Adj y z from ⟨x,hx,xy.symm⟩)
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨yl,.inr pos⟩,ny⟩,xy⟩
      intro hy
      obtain ⟨yb,xy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨(mem_filter.mp (bud_parent G thin yb).1).1,xy⟩
    rw [← link_card,← eq,link_card]
    exact (mem_filter.mp hx).2
  intro x xr
  by_contra xd
  let C := links G (D ∩ buds G J) x
  have sub : C ⊆ D \ roots G J := by
    intro y hy
    obtain ⟨yd,yb⟩ := mem_inter.mp (mem_filter.mp hy).1
    exact mem_sdiff.mpr ⟨yd,(bud_parent G thin yb).2.1⟩
  have eq : C = D \ roots G J := by
    have size := marks.size
    have avoid := marks.avoid x (mem_sdiff.mpr ⟨xr,xd⟩)
    have dc := card_sdiff_add_card_inter D (roots G J)
    have split := inside_split G (show D ∩ buds G J ⊆ buds G J from inter_subset_right) x
    have e : buds G J \ (D ∩ buds G J) = buds G J \ D := by ext; simp
    rw [e,count x xr,← link_card G (D ∩ buds G J)] at split
    apply eq_of_subset_of_card_le sub
    unfold C
    omega
  obtain ⟨z,zr⟩ := card_pos.mp (show 0 < ((roots G J).erase x).card by rw [card_erase_of_mem xr,rc];decide)
  obtain ⟨ne,rz⟩ := mem_erase.mp zr
  have avoid : ∀ w ∈ D ∩ buds G J, ¬ G.Adj w z := by
    intro w hw wz
    obtain ⟨wd,wb⟩ := mem_inter.mp hw
    have wc : w ∈ C := eq.symm ▸ (mem_sdiff.mpr ⟨wd,(bud_parent G thin wb).2.1⟩)
    exact ne (adjacent_unique G (bud_parent G thin wb).2.2.le rz xr wz (mem_filter.mp wc).2.symm)
  have middle : ∀ p ∈ tenMiddle G J, p ∉ D := by
    intro p hp pd
    obtain ⟨pj,pn⟩ := mem_sdiff.mp hp
    have pc : p ∈ C := eq.symm ▸ (mem_sdiff.mpr ⟨pd,(mem_sdiff.mp pj).2⟩)
    exact pn (mem_inter.mp (mem_filter.mp pc).1).2
  apply ten_five G f (show links G (buds G J) z ⊆ buds G J from filter_subset _ _)
    (by rw [link_card,count z rz])
  intro u hu p pb up q qb uq pq
  obtain ⟨ub,zu⟩ := mem_filter.mp hu
  have ud : u ∉ D := fun t => avoid u (mem_inter.mpr ⟨t,ub⟩) zu.symm
  have rot := marks.rotate u (mem_sdiff.mpr ⟨ub,ud⟩) p (mem_sdiff.mpr ⟨pb,middle p pb⟩)
    q (mem_sdiff.mpr ⟨qb,middle q qb⟩) up uq pq
  obtain ⟨w,hw,wz,_⟩ := rot.2 z rz zu.symm
  exact avoid w hw wz

lemma ten_split {J D : Finset V} (thin : ThinBall G J 3)
    (rc : (roots G J).card = 2) (marks : TenMarks G J D)
    (f : TenFrame G (buds G J) (tenMiddle G J)) (all : lights G J = J) :
    TenSplit G (buds G J) (tenMiddle G J) (D ∩ buds G J) (D ∩ tenMiddle G J) := by
  refine ⟨f,inter_subset_right,inter_subset_right,?_,?_⟩
  · have a := ten_parents G thin rc marks f all
    have b := card_sdiff_of_subset a
    have c := card_sdiff_add_card_inter (D \ roots G J) (buds G J)
    have d : (D \ roots G J) ∩ buds G J = D ∩ buds G J := by
      ext x
      have u : x ∈ buds G J → x ∉ roots G J := fun h => (bud_parent G thin h).2.1
      simp;tauto
    have e : (D \ roots G J) \ buds G J = D ∩ tenMiddle G J := by
      ext x
      have u : x ∈ D → x ∈ J := fun h => marks.sub h
      simp [tenMiddle];tauto
    rw [d,e] at c
    have := marks.size
    omega
  have a : buds G J \ (D ∩ buds G J) = buds G J \ D := by ext;simp
  have b : tenMiddle G J \ (D ∩ tenMiddle G J) = tenMiddle G J \ D := by ext;simp
  rw [a,b]
  intro u hu p hp q hq up uq pq
  have rot := marks.rotate u hu p hp q hq up uq pq
  have deg := (bud_parent G thin (mem_sdiff.mp hu).1).2.2
  obtain ⟨x,xr,ux⟩ := (inside_pos G).mp (show 0 < inside G (roots G J) u by omega)
  obtain ⟨w,hw,_,wp,_⟩ := rot.2 x xr ux
  exact ⟨rot.1,w,hw,wp⟩

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma ten_anchor {R B I W : Finset V} (s : TenSplit G R B I W)
    {q : V} (hq : q ∈ touches G (B \ W) (R \ I))
    {P : Finset V} (defP : P = touches G (B \ W) (R \ I))
    (special : Prop)
    (test : special → I.card = 0 ∧ q ∈ touches G P (avoidsTwo G P I W)) :
    ∃ u ∈ R \ I, (special → ¬ G.Adj q u) ∧
      ∀ v ∈ R \ I, G.Adj q v → v ≠ u →
      ∃ w ∈ W, G.Adj q w ∧ G.Adj u w ∧ G.Adj v w := by
  obtain ⟨qb,dq⟩ := mem_filter.mp hq
  by_cases a : special
  · obtain ⟨empty,qa⟩ := test a
    obtain ⟨p,hp,qp⟩ := (inside_pos G).mp (mem_filter.mp qa).2
    obtain ⟨pp,ip,wp⟩ := mem_filter.mp hp
    rw [defP] at pp
    obtain ⟨pb,dp⟩ := mem_filter.mp pp
    obtain ⟨u,ur,pu⟩ := (inside_pos G).mp dp
    have b := ten_free G s pb ip wp ur pu.symm
    refine ⟨u,ur,fun _ qu => b q (mem_sdiff.mp qb).1 qu.symm qp.symm,?_⟩
    intro v vr qv _
    obtain ⟨w,wb,qw,vw,t⟩ := s.frame.clash u (mem_sdiff.mp ur).1 p (mem_sdiff.mp pb).1
      v (mem_sdiff.mp vr).1 q (mem_sdiff.mp qb).1 pu.symm qv.symm qp.symm b
    have ww : w ∈ W := by
      by_contra nw
      obtain ⟨z,zi,_⟩ := (s.common v vr q qb w (mem_sdiff.mpr ⟨wb,nw⟩) qv.symm vw qw).2
      have := card_pos.mpr (show I.Nonempty from ⟨z,zi⟩)
      omega
    exact ⟨w,ww,qw,t.resolve_right (no_inside G wp ww),vw⟩
  obtain ⟨u,ur,qu⟩ := (inside_pos G).mp dq
  exact ⟨u,ur,fun m => (a m).elim,fun _ vr qv ne => ten_marked_pair G s qb ur vr ne qu.symm qv.symm⟩

lemma ten_charge {U W : Finset V} {q u : V} (special : Prop) [Decidable special]
    (hu : u ∈ U) (avoid : special → ¬ G.Adj q u)
    (cover : ∀ v ∈ U, G.Adj q v → v ≠ u →
      ∃ w ∈ W, G.Adj q w ∧ G.Adj u w ∧ G.Adj v w) :
    inside G U q + (if special then 1 else 0) ≤
    1 + ∑ w ∈ W, (if G.Adj w q then 1 else 0)*(inside G U w - 1) := by
  let A := W.filter (fun w => G.Adj w q)
  let F := A.filter (fun w => G.Adj u w)
  have sub : links G (U.erase u) q ⊆ F.biUnion (links G (U.erase u)) := by
    intro v hv
    obtain ⟨ve,qv⟩ := mem_filter.mp hv
    obtain ⟨ne,vu⟩ := mem_erase.mp ve
    obtain ⟨w,ww,qw,uw,vw⟩ := cover v vu qv ne
    exact mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_filter.mpr ⟨ww,qw.symm⟩,uw⟩,mem_filter.mpr ⟨ve,vw.symm⟩⟩
  have b := (card_le_card sub).trans card_biUnion_le
  have eq : ∀ w ∈ F, inside G (U.erase u) w = inside G U w - 1 := by
    intro w hw
    have t := inside_erase G hu w
    rw [if_pos (mem_filter.mp hw).2] at t
    omega
  simp only [link_card] at b
  rw [sum_congr rfl eq] at b
  have a := b.trans (nat_sum_sub (fun w => inside G U w - 1) (show F ⊆ A from filter_subset _ _))
  unfold A at a
  rw [sum_filter] at a
  simp only [ite_mul,one_mul,zero_mul]
  have d := inside_erase G hu q
  by_cases t : special
  · rw [if_neg (show ¬ G.Adj u q from fun e => avoid t e.symm)] at d
    rw [if_pos t]
    omega
  rw [if_neg t]
  split at d <;> omega

def tenCost (d : ℕ) := d + (6-d)*(d-1)

lemma ten_lower {R B I W P T : Finset V} (s : TenSplit G R B I W)
    (defP : P = touches G (B \ W) (R \ I))
    (test : ∀ q ∈ T, I.card = 0 ∧ q ∈ touches G P (avoidsTwo G P I W)) :
    (R \ I).card*5 + T.card ≤ P.card + ∑ w ∈ W, tenCost (inside G (R \ I) w) := by
  let U := R \ I
  have tp : T ⊆ P := fun q h => (mem_filter.mp (test q h).2).1
  have step : ∀ q ∈ P, inside G U q + (if q ∈ T then 1 else 0) ≤
      1 + ∑ w ∈ W, (if G.Adj w q then 1 else 0)*(inside G U w - 1) := by
    intro q hq
    obtain ⟨u,hu,avoid,c⟩ := ten_anchor G s (show q ∈ touches G (B \ W) (R \ I) by rw [← defP];exact hq)
      defP (q ∈ T) (test q)
    exact ten_charge G (q ∈ T) hu avoid c
  have bound := sum_le_sum step
  have same : P.filter (fun q => q ∈ T) = T := by
    ext q
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨tp h,h⟩⟩
  rw [sum_add_distrib,sum_boole,Nat.cast_id,same,sum_add_distrib,sum_const,smul_eq_mul,mul_one,
    sum_comm (s := P) (t := W)] at bound
  simp only [← sum_mul] at bound
  change across G P U + T.card ≤ P.card + ∑ w ∈ W, inside G P w * (inside G U w - 1) at bound
  have pb : P ⊆ B := by rw [defP]; exact Subset.trans (filter_subset _ _) sdiff_subset
  have ur : U ⊆ R := sdiff_subset
  have cap : ∀ w ∈ W, inside G P w * (inside G U w - 1) ≤ (6-inside G U w)*(inside G U w-1) := by
    intro w hw
    have := inside_mono G pb w
    have := inside_mono G ur w
    have := s.frame.light w (s.wb hw)
    exact Nat.mul_le_mul_right _ (by omega)
  have cost := sum_le_sum cap
  have cnt : across G U B = U.card*5 := ten_uniform (fun u hu => s.frame.pair.roots u (ur hu))
  rw [across_diff G s.wb,across_sym G U W,across_sym G U (B \ W)] at cnt
  have cover : across G P U = across G (B \ W) U := by rw [defP]; exact touches_sum G _ _
  rw [← cover] at cnt
  change U.card*5 + T.card ≤ P.card + ∑ w ∈ W, tenCost (inside G U w)
  unfold tenCost
  rw [sum_add_distrib]
  unfold across at cnt bound
  omega

lemma ten_upper {R B I W P Z A : Finset V} (s : TenSplit G R B I W)
    (defP : P = touches G (B \ W) (R \ I))
    (defZ : Z = avoidsTwo G P I W)
    (defA : A = touches G P Z) :
    P.card ≤ Z.card + (5*I.card + ∑ w ∈ W, (6 - inside G (R \ I) w)) ∧
    A.card + Z.card ≤ P.card ∧
    5*Z.card + 6*(W.card + P.card) ≤ 198 + 4*A.card := by
  let U := R \ I
  have pn : P ⊆ B \ W := by rw [defP]; exact filter_subset _ _
  have pb := Subset.trans pn sdiff_subset
  have zp : Z ⊆ P := by rw [defZ];exact filter_subset _ _
  have zn := Subset.trans zp pn
  have zb := Subset.trans zn sdiff_subset
  have dz : ∀ p ∈ Z, inside G I p = 0 ∧ inside G W p = 0 := by
    intro p hp
    rw [defZ] at hp
    exact (mem_filter.mp hp).2
  have pos : ∀ p ∈ P, 0 < inside G U p := by
    intro p hp
    rw [defP] at hp
    exact (mem_filter.mp hp).2
  have free : ∀ p ∈ Z, ∃ u ∈ R, G.Adj u p ∧ Unpaired G B u p := by
    intro p hp
    obtain ⟨u,hu,pu⟩ := (inside_pos G).mp (pos p (zp hp))
    exact ⟨u,(mem_sdiff.mp hu).1,pu.symm,ten_free G s (zn hp) (dz p hp).1 (dz p hp).2 hu pu.symm⟩
  obtain ⟨five,zero⟩ := ten_independent G s.frame zb free
  have boundary : A ⊆ P \ Z := by
    intro p hp
    rw [defA] at hp
    obtain ⟨pp,t⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨pp,fun z => (Nat.ne_of_gt t) (zero p z)⟩
  have one : ∀ p ∈ P \ Z, 1 ≤ inside G I p + inside G W p := by
    intro p hp
    obtain ⟨pp,np⟩ := mem_sdiff.mp hp
    by_contra! low
    apply np
    rw [defZ]
    exact mem_filter.mpr ⟨pp,by omega,by omega⟩
  have size := card_sdiff_of_subset zp
  have le := card_le_card zp
  refine ⟨?_,by have := card_le_card boundary;omega,?_⟩
  · have a := sum_le_sum one
    rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib] at a
    change (P \ Z).card ≤ across G (P \ Z) I + across G (P \ Z) W at a
    rw [across_sym G _ I,across_sym G _ W] at a
    have sub := Subset.trans (show P \ Z ⊆ P from sdiff_subset) pb
    have ci : ∀ i ∈ I, inside G (P \ Z) i ≤ 5 :=
      fun i hi => (inside_mono G sub i).trans (s.frame.pair.roots i (s.ir hi)).le
    have cw : ∀ w ∈ W, inside G (P \ Z) w ≤ 6 - inside G (R \ I) w := by
      intro w hw
      have := inside_mono G sub w
      have := inside_mono G (show R \ I ⊆ R from sdiff_subset) w
      have := s.frame.light w (s.wb hw)
      omega
    have ai := ten_sum ci
    have aw := sum_le_sum cw
    unfold across at a
    omega
  have four : ∀ p ∈ A, inside G Z p ≤ 4 := by
    intro p hp
    have pp := (mem_sdiff.mp (boundary hp)).1
    have := one p (boundary hp)
    have := s.frame.light p (pb pp)
    have := inside_mono G zn p
    have := inside_split G s.wb p
    have := inside_split G s.ir p
    have t : 0 < inside G (R \ I) p := pos p pp
    omega
  have six : ∀ x ∈ (B \ W) \ P, inside G Z x ≤ 6 := by
    intro x hx
    have := s.frame.light x (mem_sdiff.mp (mem_sdiff.mp hx).1).1
    have := inside_mono G zb x
    omega
  have total : across G Z B = Z.card*5 := ten_uniform five
  have none : across G Z W = Z.card*0 := ten_uniform (fun p hp => (dz p hp).2)
  have ac : across G P Z = across G A Z := by rw [defA,touches_sum]
  rw [across_diff G s.wb,none,across_diff G pn,across_sym G Z P,
    across_sym G Z ((B \ W) \ P),ac] at total
  have upper : across G A Z ≤ A.card*4 := ten_sum four
  have cap : across G ((B \ W) \ P) Z ≤ ((B \ W) \ P).card*6 := ten_sum six
  have pn' := card_le_card pn
  have bc := s.frame.bc
  have wb := card_le_card s.wb
  rw [card_sdiff_of_subset pn,card_sdiff_of_subset s.wb] at cap
  rw [card_sdiff_of_subset s.wb] at pn'
  omega

lemma ten_cost_bounds {R B I W : Finset V} (s : TenSplit G R B I W) :
    let cost := ∑ w ∈ W, tenCost (inside G (R \ I) w)
    let spare := ∑ w ∈ W, (6 - inside G (R \ I) w)
    11*cost + 9*spare ≤ 128*W.card ∧ 11*cost + 5*spare ≤ 120*W.card := by
  have point : ∀ w ∈ W, 11*tenCost (inside G (R \ I) w) + 9*(6-inside G (R \ I) w) ≤ 128 ∧
      11*tenCost (inside G (R \ I) w) + 5*(6-inside G (R \ I) w) ≤ 120 := by
    intro w hw
    have low := inside_mono G (show R \ I ⊆ R from sdiff_subset) w
    have := s.frame.light w (s.wb hw)
    have c : inside G (R \ I) w ≤ 6 := by omega
    generalize inside G (R \ I) w = d at c ⊢
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have a := ten_sum (P := W) (fun w hw => (point w hw).1)
  have b := ten_sum (P := W) (fun w hw => (point w hw).2)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at a b
  dsimp only
  omega

theorem ten_split_false {R B I W : Finset V} (s : TenSplit G R B I W) : False := by
  let P := touches G (B \ W) (R \ I)
  let Z := avoidsTwo G P I W
  let A := touches G P Z
  obtain ⟨a,b,c⟩ := ten_upper G s (P := P) (Z := Z) (A := A) rfl rfl rfl
  obtain ⟨d,e⟩ := ten_cost_bounds G s
  have u := card_sdiff_of_subset s.ir
  have v := s.frame.rc
  have t := s.three
  by_cases empty : I.card = 0
  · have f := ten_lower G s (P := P) (T := A) rfl (fun _ h => ⟨empty,h⟩)
    omega
  have f := ten_lower G s (P := P) (T := ∅) rfl (by simp)
  omega

variable [Fintype V]
theorem ten_light (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J D : Finset V} {gap : ℕ} {v : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card)
    (deg : ∀ x ∈ J, 5 ≤ inside G J x)
    (je : twice G J + 10*A.card = twice G A + 10*J.card)
    (cap : J.card ≤ 45) (rc : (roots G J).card = 2) (all : lights G J = J)
    (marks : TenMarks G J D) : False := by
  obtain ⟨rd,c,pair,hi,isol⟩ := ninth_buds_pair G h n hn p d jc deg je (by omega) all
  let S := J \ roots G J
  have rj : roots G J ⊆ J := filter_subset _ _
  have size : S.card = J.card - (roots G J).card := card_sdiff_of_subset rj
  have j := d.size
  have small := card_le_card rj
  have z : twice G (roots G J) + 2*(roots G J).card = 2*(roots G J).card :=
    ball_tree G (i := 0) d.thin (by decide)
  have b := twice_diff G rj
  have a : ∀ x ∈ roots G J, inside G J x = 5 := fun _ hx => (mem_filter.mp hx).2
  rw [across,sum_congr rfl a,sum_const,smul_eq_mul] at b
  change twice G S + _ = _ at b
  have eq : twice G S + 10*A.card = twice G A + 10*S.card := by omega
  have bc : (tenMiddle G J).card ≤ 33 := by
    unfold tenMiddle
    rw [card_sdiff_of_subset rd]
    unfold S at size
    omega
  have f := ten_frame G h hn d.max (by omega : S.card ≤ A.card+3) eq rd (by omega) bc pair hi isol
  exact ten_split_false G (ten_split G d.thin rc marks f all)

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def heavyMiddle (J : Finset V) := tenMiddle G J ∩ lights G J

structure HeavyMarks (J D : Finset V) : Prop where
  sub : D ⊆ J
  size : D.card = 5
  avoid : ∀ x ∈ roots G J \ D, inside G (buds G J \ D) x ≤ (D ∩ roots G J).card
  bound : ∀ w ∈ J, inside G J w = 7 → inside G (roots G J) w ≤ 5
  exposure : ∀ w ∈ J \ D, inside G J w = 7 →
    inside G (roots G J \ D) w ≤ 2 ∧
    (inside G (roots G J \ D) w = 2 → ∀ r ∈ roots G J \ D, G.Adj w r →
      ∀ u ∈ buds G J \ D, G.Adj u r → ¬ G.Adj w u)
  rotate : ∀ x ∈ roots G J, ∀ u ∈ buds G J \ D, G.Adj u x →
    ∀ p ∈ heavyMiddle G J \ D, ∀ q ∈ J \ D, inside G J q = 6 → ¬ G.Adj q x →
    G.Adj u p → G.Adj u q → G.Adj p q →
    (∀ v ∈ buds G J \ D, G.Adj v p → G.Adj v q → v = u) ∧
    ∃ w ∈ D, G.Adj w x ∧ G.Adj w p ∧ G.Adj w q ∧
      (w ∈ buds G J ∨ (inside G J w = 7 ∧ G.Adj w u))

end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma adjacent_tight (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {S : Finset V} {x : V} (p : MinPivot G S x)
    {y : V} (hy : y ∈ S) (dt : inside G S y = 4)
    {z : V} (hz : z ∈ S) (dz : inside G S z = 4) (yz : G.Adj y z) : MinPivot G S y := by
  refine ⟨⟨hy,p.1.2.1,?_⟩,p.2⟩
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
    have := p.2 _ _ pz
    omega
  have ne : x ≠ y := by
    intro eq
    subst y
    exact out p.1.2.2
  have o : (S.erase x)ᶜ ⊆ ((S.erase y).erase x)ᶜ := by
    intro z hz
    apply mem_compl.mpr
    intro a
    obtain ⟨u,b⟩ := mem_erase.mp a
    exact mem_compl.mp hz (mem_erase.mpr ⟨u,(mem_erase.mp b).2⟩)
  have p' : MinPivot G (S.erase y) x :=
    ⟨⟨mem_erase.mpr ⟨ne,p.1.1⟩,st,strong_mono G p.1.2.2 o⟩, by rw [same]; exact p.2⟩
  have z' := (min_core G h hn p').2 z (mem_erase.mpr ⟨yz.ne.symm,hz⟩)
  have i := inside_erase G hy z
  rw [if_pos yz] at i
  omega

lemma exact_marks {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D S : Finset V} {y : V}
    (ds : D ⊆ S) (m : inside G D y = 5) (cap : inside G S y ≤ 5) :
    inside G S y = 5 ∧ ∀ z ∈ S, G.Adj y z → z ∈ D := by
  have i := inside_split G ds y
  refine ⟨by omega,?_⟩
  intro z zs yz
  by_contra zd
  have pos : 0 < inside G (S \ D) y :=
    (inside_pos G).mpr ⟨z,mem_sdiff.mpr ⟨zs,zd⟩,yz⟩
  omega

lemma marked_exchange {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {J D : Finset V} {x y : V} (hm : Densest G J)
    (dj : D ⊆ J) (md : inside G D y = 5) (out : y ∉ J)
    (xr : x ∈ roots G J \ D) :
    twice G (insert y (J.erase x)) = twice G J ∧
    inside G (J.erase x) y = 5 ∧ ∀ z ∈ J.erase x, G.Adj y z → z ∈ D := by
  obtain ⟨root,xd⟩ := mem_sdiff.mp xr
  obtain ⟨xj,dx⟩ := mem_filter.mp root
  obtain ⟨c,e⟩ := delete_data G xj
  have yo : y ∉ J.erase x := fun t => out (mem_erase.mp t).2
  have i := twice_insert G yo
  have a := hm _ ((card_insert_of_notMem yo).trans c)
  have sub : D ⊆ J.erase x := fun z b => mem_erase.mpr ⟨fun eq => xd (eq ▸ b),dj b⟩
  have b := exact_marks G sub md (by omega)
  exact ⟨by have := b.1;omega,b⟩

def RootMaximum (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) : Prop :=
  ∀ K, K.card = J.card → twice G K = twice G J → (roots G K).card ≤ (roots G J).card

lemma max_avoid {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {J D : Finset V} {x y : V} (hm : Densest G J)
    (best : RootMaximum G J) (thin : ThinBall G J 3)
    (_deg : ∀ t ∈ J, 5 ≤ inside G J t)
    (dj : D ⊆ J) (md : inside G D y = 5) (out : y ∉ J)
    (xr : x ∈ roots G J \ D) :
    inside G (buds G J \ D) x ≤ (D ∩ roots G J).card := by
  let K := insert y (J.erase x)
  obtain ⟨r,xd⟩ := mem_sdiff.mp xr
  obtain ⟨xj,dx⟩ := mem_filter.mp r
  obtain ⟨ek,dy,all⟩ := marked_exchange G hm dj md out xr
  have yo : y ∉ J.erase x := fun t => out (mem_erase.mp t).2
  have c : K.card = J.card := (card_insert_of_notMem yo).trans (delete_data G xj).1
  have cap := best K c ek
  have yk : y ∈ K := mem_insert_self _ _
  have er : K.erase y = J.erase x := erase_insert yo
  have yr : y ∈ roots G K := by
    have i := inside_erase G yk y
    simp only [er,dy,SimpleGraph.irrefl,if_false,zero_add] at i
    exact mem_filter.mpr ⟨yk,i⟩
  let R := (roots G J \ D).erase x
  let L := links G (buds G J \ D) x
  have add : ∀ z ∈ J.erase x, z ∉ D → inside G K z = inside G (J.erase x) z := by
    intro z zj zd
    have i := inside_erase G yk z
    rw [er,if_neg (fun a => zd (all z zj a)),zero_add] at i
    exact i
  have low : ∀ z ∈ J.erase x, 5 ≤ inside G (J.erase x) z := by
    intro z zj
    have b := thin {x} (.step .empty xj (notMem_empty x) (by omega) (by omega)) (by simp) z
      (mem_sdiff.mpr ⟨(mem_erase.mp zj).2,by simpa using (mem_erase.mp zj).1⟩)
    have g := inside_split G (singleton_subset_iff.mpr xj) z
    rw [show J \ {x} = J.erase x by ext;simp;tauto] at g
    omega
  have rk : R ⊆ roots G K := by
    intro z hz
    obtain ⟨zx,b⟩ := mem_erase.mp hz
    obtain ⟨zr,zd⟩ := mem_sdiff.mp b
    obtain ⟨zj,dz⟩ := mem_filter.mp zr
    have zj' := mem_erase.mpr ⟨zx,zj⟩
    refine mem_filter.mpr ⟨mem_insert_of_mem zj',?_⟩
    rw [add _ zj' zd]
    exact le_antisymm ((inside_mono G (erase_subset x J) z).trans dz.le) (low _ zj')
  have lk : L ⊆ roots G K := by
    intro z hz
    obtain ⟨b,xz⟩ := mem_filter.mp hz
    obtain ⟨zb,zd⟩ := mem_sdiff.mp b
    obtain ⟨zl,_,_⟩ := bud_parent G thin zb
    obtain ⟨zj,dz⟩ := mem_filter.mp zl
    have zj' := mem_erase.mpr ⟨xz.ne.symm,zj⟩
    refine mem_filter.mpr ⟨mem_insert_of_mem zj',?_⟩
    rw [add _ zj' zd]
    have i := inside_erase G xj z
    rw [if_pos xz] at i
    have := low _ zj'
    omega
  have dis : Disjoint R L := by
    apply disjoint_left.mpr
    intro z zr zl
    exact (bud_parent G thin (mem_sdiff.mp (mem_filter.mp zl).1).1).2.1
      (mem_sdiff.mp (mem_erase.mp zr).2).1
  have yo' : y ∉ R ∪ L := by
    intro b
    rcases mem_union.mp b with a|a
    · exact out (mem_filter.mp (mem_sdiff.mp (mem_erase.mp a).2).1).1
    exact out (mem_filter.mp (bud_parent G thin (mem_sdiff.mp (mem_filter.mp a).1).1).1).1
  have cost := card_le_card (insert_subset yr (union_subset rk lk))
  rw [card_insert_of_notMem yo',card_union_of_disjoint dis] at cost
  unfold R L at cost
  rw [link_card,card_erase_of_mem xr] at cost
  have b := card_sdiff_add_card_inter (roots G J) D
  rw [inter_comm] at b
  omega

lemma marked_pivot (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X F D : Finset V} {a b x y : V}
    (p : FirstPivot G X a) (q : MinPivot G Fᶜ b)
    (sz : F.card+1 = X.card) (xf : x ∉ F) (yf : y ∉ F) (xy : x ≠ y)
    (dx : inside G F x = 4) (sub : D.erase x ⊆ F) (dc : D.card = 5)
    (adj : ∀ z ∈ D, G.Adj y z) :
    x ∈ D ∧ (∀ w ∈ F, inside G F w < 4 → w ∈ D ∧ G.Adj w x) ∧
    ∀ w ∈ F, w ∉ D → 5 ≤ inside G (insert x F) w := by
  have xo := mem_compl.mpr xf
  have yo := mem_compl.mpr yf
  have good := (min_core G h hn q).2 y yo
  have i := inside_add G h y F
  have xd : x ∈ D := by
    by_contra out
    rw [erase_eq_of_notMem out] at sub
    have low := inside_mono G sub y
    have := inside_universal G (S:=D) (x:=y) (fun z hz => (adj z hz).symm)
    omega
  have exact' : inside G (D.erase x) y = 4 := by
    have d := inside_universal G (S:=D.erase x) (x:=y)
      (fun z hz => (adj z (mem_erase.mp hz).2).symm)
    rw [d,card_erase_of_mem xd,dc]
  have dy : inside G Fᶜ y = 4 := by have := inside_mono G sub y;omega
  have cap : ∀ z ∈ F, G.Adj y z → z ∈ D := by
    intro z zf yz
    by_contra zd
    have pos : 0 < inside G (F \ D.erase x) y := (inside_pos G).mpr
      ⟨z,mem_sdiff.mpr ⟨zf,fun t => zd (mem_erase.mp t).2⟩,yz⟩
    have := inside_split G sub y
    omega
  have x4 : inside G Fᶜ x = 4 := by have := inside_add G h x F;omega
  have xp := adjacent_tight G h hn n q xo x4 yo dy (adj x xd).symm
  have yp := adjacent_tight G h hn n q yo dy xo x4 (adj x xd)
  refine ⟨xd,?_,?_⟩
  · intro w wf dw
    have a := pivot_contact G h hn xp (mem_compl.mpr (fun t => mem_compl.mp t wf))
      (by rw [compl_compl];exact dw)
    have b := pivot_contact G h hn yp (mem_compl.mpr (fun t => mem_compl.mp t wf))
      (by rw [compl_compl];exact dw)
    exact ⟨cap _ wf b.1,a.1.symm⟩
  · have rev := min_reverse G h hn xp
    have e : (Fᶜ.erase x)ᶜ = insert x F := by ext;simp
    rw [e] at rev
    have least : FirstPivot G (insert x F) x :=
      ⟨rev,fun T t a => by rw [card_insert_of_notMem xf,sz];exact p.2 _ _ a⟩
    have yo' : y ∈ (insert x F)ᶜ := mem_compl.mpr fun b =>
      (mem_insert.mp b).elim xy.symm yf
    have d : inside G (insert x F)ᶜ y < 4 := by
      rw [← e,compl_compl]
      have a := inside_erase G xo y
      rw [if_pos (adj x xd).symm] at a
      omega
    intro w wf wd
    have wi : w ∈ insert x F := mem_insert_of_mem wf
    have a := (min_core G h hn rev).2 w wi
    by_contra! bad
    have wp := first_tight G h n least wi (by omega)
    exact wd (cap _ wf (pivot_contact G h hn wp yo' d).1.symm)

lemma bud_degree {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {J : Finset V} (thin : ThinBall G J 3)
    (deg : ∀ z ∈ J, 5 ≤ inside G J z) {u : V} (ub : u ∈ buds G J) :
    u ∈ J ∧ inside G J u = 6 := by
  obtain ⟨ul,nr,_⟩ := bud_parent G thin ub
  obtain ⟨uj,du⟩ := mem_filter.mp ul
  have := deg u uj
  have : inside G J u ≠ 5 := fun t => nr (mem_filter.mpr ⟨uj,t⟩)
  exact ⟨uj,by omega⟩

lemma bud_cut (h : Eight G)
    {X A J : Finset V} {gap : ℕ} {x u : V}
    (d : ThreeLimit G J X A gap)
    (je : twice G J + 10*A.card = twice G A + 10*J.card)
    (xr : x ∈ roots G J) (uj : u ∈ J) (du : inside G J u = 6) (ux : G.Adj u x) :
    let U := (J.erase x).erase u
    cut G U + 2 = cut G X ∧ U.card + gap = A.card+1 ∧
      ∀ z ∈ U, 5 ≤ inside G U z := by
  obtain ⟨xj,dx⟩ := mem_filter.mp xr
  have ue := mem_erase.mpr ⟨ux.ne,uj⟩
  have i := inside_erase G xj u
  rw [if_pos ux.symm] at i
  have j := erase_degree G h xj
  have k := erase_degree G h ue
  have a := degree_count G h J
  have b := degree_count G h A
  have c := d.size
  have g := d.height
  have e := (delete_data G ue).1
  have f := (delete_data G xj).1
  refine ⟨by omega,by omega,?_⟩
  intro z hz
  have gr : Grow G J {x} := .step .empty xj (notMem_empty x) (by omega) (by omega)
  have pos : 0 < inside G {x} u := (inside_pos G).mpr ⟨x,mem_singleton_self _,ux⟩
  have gu : Grow G J {u,x} := .step gr uj (by simpa using ux.ne) du.le (by omega)
  have sub : ({u,x} : Finset V) ⊆ J := insert_subset uj (singleton_subset_iff.mpr xj)
  have eq : J \ {u,x} = (J.erase x).erase u := by ext;simp;tauto
  have t := d.thin _ gu (by rw [card_insert_of_notMem (by simpa using ux.ne),card_singleton];decide)
    z (eq.symm ▸ hz)
  have l := inside_split G sub z
  rw [eq] at l
  omega

lemma bud_rotate (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J D : Finset V} {gap : ℕ} {a x u y p q : V}
    (first : FirstPivot G X a) (bal : X.card + gap = A.card)
    (d : ThreeLimit G J X A gap)
    (je : twice G J + 10*A.card = twice G A + 10*J.card)
    (deg : ∀ z ∈ J, 5 ≤ inside G J z)
    (dj : D ⊆ J) (dc : D.card = 5) (out : y ∉ J) (adj : ∀ z ∈ D, G.Adj y z)
    (xr : x ∈ roots G J) (ub : u ∈ buds G J \ D) (ux : G.Adj u x)
    (pj : p ∈ J \ D) (dp : inside G J p = 6) (px : ¬ G.Adj p x)
    (qj : q ∈ J \ D) (dq : inside G J q = 6) (qx : ¬ G.Adj q x)
    (up : G.Adj u p) (uq : G.Adj u q) (pq : G.Adj p q) :
    (∀ v ∈ buds G J \ D, G.Adj v p → G.Adj v q → v = u) ∧
    ∃ w ∈ D, G.Adj w x ∧ G.Adj w p ∧ G.Adj w q ∧
      (w ∈ buds G J ∨ (inside G J w = 7 ∧ G.Adj w u)) := by
  obtain ⟨uj,du⟩ := bud_degree G d.thin deg (mem_sdiff.mp ub).1
  obtain ⟨cu,size,good⟩ := bud_cut G h d je xr uj du ux
  obtain ⟨xj,dx⟩ := mem_filter.mp xr
  let U := (J.erase x).erase u
  have ue := mem_erase.mpr ⟨ux.ne,uj⟩
  have low : ∀ z ∈ J \ D, inside G J z = 6 → ¬ G.Adj z x → G.Adj u z →
      z ∈ roots G U := by
    intro z zj dz zx uz
    have ne : z ≠ x := by rintro rfl;omega
    have i := inside_erase G xj z
    have j := inside_erase G ue z
    rw [if_neg (fun b => zx b.symm)] at i
    rw [if_pos uz] at j
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨uz.ne.symm,mem_erase.mpr
      ⟨ne,(mem_sdiff.mp zj).1⟩⟩,by unfold U;omega⟩
  have pr := low p pj dp px up
  have qr := low q qj dq qx uq
  obtain ⟨act,piv⟩ := all_active G h n hn first d.max d.height cu size good pr qr pq
  obtain ⟨w,wr,pw,qw⟩ := active_triangle G h n hn (Z:=U) first cu good pr qr act
  let F := (U.erase p).erase q
  have pu := (mem_filter.mp pr).1
  have qp := mem_erase.mpr ⟨pq.ne.symm,(mem_filter.mp qr).1⟩
  obtain ⟨wu,dw⟩ := mem_filter.mp wr
  have wp := pw.1.symm
  have wq := qw.1.symm
  have wf : w ∈ F := mem_erase.mpr ⟨wq.ne,mem_erase.mpr ⟨wp.ne,wu⟩⟩
  have sz : F.card+1 = X.card := by
    have c := (delete_data G pu).1
    have e := (delete_data G qp).1
    change U.card+gap = _ at size
    unfold F;omega
  have ds : D.erase x ⊆ F := by
    intro z hz
    obtain ⟨zx,zd⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨fun eq => (mem_sdiff.mp qj).2 (eq ▸ zd),
      mem_erase.mpr ⟨fun eq => (mem_sdiff.mp pj).2 (eq ▸ zd),
      mem_erase.mpr ⟨fun eq => (mem_sdiff.mp ub).2 (eq ▸ zd),
      mem_erase.mpr ⟨zx,dj zd⟩⟩⟩⟩
  have xf : x ∉ F := fun b =>
    notMem_erase x J (mem_erase.mp (mem_erase.mp (mem_erase.mp b).2).2).2
  have yf : y ∉ F := fun b =>
    out (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp b).2).2).2).2
  have x4 : inside G F x = 4 := by
    have i := inside_erase G xj x
    simp at i
    have j := inside_erase G ue x
    have k := inside_erase G pu x
    have l := inside_erase G qp x
    rw [if_pos ux] at j
    rw [if_neg px] at k
    rw [if_neg qx] at l
    unfold F U at *
    omega
  obtain ⟨_,force,avoid⟩ := marked_pivot G h n hn (F:=F) first (min_reverse G h hn piv) sz
    xf yf (fun e => out (e ▸ xj)) x4 ds dc adj
  have drop : ∀ v, G.Adj v p → G.Adj v q → inside G U v = inside G F v + 2 := by
    intro v vp vq
    have i := inside_erase G pu v
    have j := inside_erase G qp v
    rw [if_pos vp.symm] at i
    rw [if_pos vq.symm] at j
    unfold F;omega
  have w3 := drop w wp wq
  obtain ⟨wd,wx⟩ := force w wf (by omega)
  constructor
  · intro v vb vp vq
    obtain ⟨vj,dv⟩ := bud_degree G d.thin deg (mem_sdiff.mp vb).1
    have vx : v ≠ x := by rintro rfl;omega
    by_contra vu
    have vf : v ∈ F := mem_erase.mpr ⟨vq.ne,mem_erase.mpr ⟨vp.ne,
      mem_erase.mpr ⟨vu,mem_erase.mpr ⟨vx,vj⟩⟩⟩⟩
    have av := avoid v vf (mem_sdiff.mp vb).2
    have i := inside_erase G xj v
    have j := inside_mono G (erase_subset u (J.erase x)) v
    have k := inside_erase G (mem_insert_self x F) v
    rw [erase_insert xf] at k
    have l := drop v vp vq
    change inside G U v ≤ _ at j
    omega
  · refine ⟨w,wd,wx,wp,wq,?_⟩
    have i := inside_erase G xj w
    have j := inside_erase G ue w
    change inside G (J.erase x) w = _ + inside G U w at j
    rw [if_pos wx.symm] at i
    split at j
    · rename_i uw
      exact .inr ⟨by omega,uw.symm⟩
    · left
      have wj := dj wd
      have dl : w ∈ lights G J := mem_filter.mpr ⟨wj,by omega⟩
      have pos : 0 < inside G (roots G J) w := (inside_pos G).mpr ⟨x,xr,wx⟩
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨dl,.inr pos⟩,
        fun b => by have := (mem_filter.mp b).2;omega⟩

lemma exposed_exchange (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U B J D : Finset V} {gap : ℕ} {a x y w : V}
    (p : MinPivot G X a) (l : Layers G A U B)
    (d : ThreeLimit G J X A gap) (hm : Densest G J) (lim : gap ≤ 1)
    (je : twice G J + 10*A.card = twice G A + 10*J.card)
    (dj : D ⊆ J) (md : inside G D y = 5) (out : y ∉ J)
    (wj : w ∈ J \ D) (dw : inside G J w = 7)
    (xr : x ∈ roots G J \ D) (wx : G.Adj w x) :
    inside G ((roots G J \ D).erase x) w +
      inside G (links G (buds G J \ D) x) w ≤ 1 := by
  have thin := d.thin
  let K := insert y (J.erase x)
  obtain ⟨r,xd⟩ := mem_sdiff.mp xr
  obtain ⟨xj,dx⟩ := mem_filter.mp r
  obtain ⟨ek,dy,all⟩ := marked_exchange G hm dj md out xr
  have yo : y ∉ J.erase x := fun t => out (mem_erase.mp t).2
  have c : K.card = J.card := (card_insert_of_notMem yo).trans (delete_data G xj).1
  have yk : y ∈ K := mem_insert_self _ _
  have er : K.erase y = J.erase x := erase_insert yo
  let R := (roots G J \ D).erase x
  let L := links G (buds G J \ D) x
  have add : ∀ z ∈ J.erase x, z ∉ D → inside G K z = inside G (J.erase x) z := by
    intro z zj zd
    have i := inside_erase G yk z
    rw [er,if_neg (fun a => zd (all z zj a)),zero_add] at i
    exact i
  have low : ∀ z ∈ J.erase x, 5 ≤ inside G (J.erase x) z := by
    intro z zj
    have b := thin {x} (.step .empty xj (notMem_empty x) (by omega) (by omega)) (by simp) z
      (mem_sdiff.mpr ⟨(mem_erase.mp zj).2,by simpa using (mem_erase.mp zj).1⟩)
    have g := inside_split G (singleton_subset_iff.mpr xj) z
    rw [show J \ {x} = J.erase x by ext;simp;tauto] at g
    omega
  have rk : R ⊆ roots G K := by
    intro z hz
    obtain ⟨zx,b⟩ := mem_erase.mp hz
    obtain ⟨zr,zd⟩ := mem_sdiff.mp b
    obtain ⟨zj,dz⟩ := mem_filter.mp zr
    have zj' := mem_erase.mpr ⟨zx,zj⟩
    refine mem_filter.mpr ⟨mem_insert_of_mem zj',?_⟩
    rw [add _ zj' zd]
    exact le_antisymm ((inside_mono G (erase_subset x J) z).trans dz.le) (low _ zj')
  have lk : L ⊆ roots G K := by
    intro z hz
    obtain ⟨b,xz⟩ := mem_filter.mp hz
    obtain ⟨zb,zd⟩ := mem_sdiff.mp b
    obtain ⟨zl,_,_⟩ := bud_parent G thin zb
    obtain ⟨zj,dz⟩ := mem_filter.mp zl
    have zj' := mem_erase.mpr ⟨xz.ne.symm,zj⟩
    refine mem_filter.mpr ⟨mem_insert_of_mem zj',?_⟩
    rw [add _ zj' zd]
    have i := inside_erase G xj z
    rw [if_pos xz] at i
    have := low _ zj'
    omega
  have dis : Disjoint R L := by
    apply disjoint_left.mpr
    intro z zr zl
    exact (bud_parent G thin (mem_sdiff.mp (mem_filter.mp zl).1).1).2.1
      (mem_sdiff.mp (mem_erase.mp zr).2).1
  have core : Core G K := by
    refine ⟨⟨_,yk⟩,?_⟩
    intro z zk
    have i := inside_erase G yk z
    rw [er] at i
    rcases mem_insert.mp zk with e|e
    · subst z;omega
    · have := low z e;omega
  have s := d.size
  change twice G K = twice G J at ek
  have dk := three_limit G h n hn p l d.height (J:=K) (t:=3-gap) (by omega) (by omega)
    ⟨K,Subset.rfl,core⟩ (by omega)
  have we := mem_erase.mpr ⟨wx.ne,(mem_sdiff.mp wj).1⟩
  have wk : w ∈ K := mem_insert_of_mem we
  have i := inside_erase G xj w
  rw [if_pos wx.symm] at i
  have j := add w we (mem_sdiff.mp wj).2
  have wl : w ∈ lights G K := mem_filter.mpr ⟨wk,by omega⟩
  have nr : w ∉ roots G K := fun b => by have := (mem_filter.mp b).2;omega
  have cap : inside G (roots G K) w ≤ 1 := ball_parent G (i:=0) dk.thin (by decide) wl nr
  have high := (inside_mono G (union_subset rk lk) w).trans cap
  unfold inside at high
  rw [sum_union dis] at high
  exact high

lemma exposure_rule (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U B J D : Finset V} {gap : ℕ} {a y w : V}
    (p : MinPivot G X a) (l : Layers G A U B)
    (d : ThreeLimit G J X A gap) (hm : Densest G J) (lim : gap ≤ 1)
    (je : twice G J + 10*A.card = twice G A + 10*J.card)
    (dj : D ⊆ J) (md : inside G D y = 5) (out : y ∉ J)
    (wj : w ∈ J \ D) (dw : inside G J w = 7)
    : inside G (roots G J \ D) w ≤ 2 ∧
      (inside G (roots G J \ D) w = 2 → ∀ r ∈ roots G J \ D, G.Adj w r →
        ∀ u ∈ buds G J \ D, G.Adj u r → ¬ G.Adj w u) := by
  have cost : ∀ x ∈ roots G J \ D, G.Adj w x →
      inside G (roots G J \ D) w + inside G (links G (buds G J \ D) x) w ≤ 2 := by
    intro x xr wx
    have i := inside_erase G xr w
    rw [if_pos wx.symm] at i
    have := exposed_exchange G h n hn p l d hm lim je dj md out wj dw xr wx
    omega
  constructor
  · by_contra! bad
    obtain ⟨x,xr,wx⟩ := (inside_pos G).mp (show 0 < inside G (roots G J \ D) w by omega)
    have := cost x xr wx
    omega
  · intro cnt r rr wr u ub ur wu
    have := cost r rr wr
    have pos : 0 < inside G (links G (buds G J \ D) r) w :=
      (inside_pos G).mpr ⟨u,mem_filter.mpr ⟨ub,ur.symm⟩,wu⟩
    omega

lemma middle_light {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {J D : Finset V} {p : V} (deg : ∀ z ∈ J, 5 ≤ inside G J z)
    (hp : p ∈ heavyMiddle G J \ D) :
    p ∈ J \ D ∧ inside G J p = 6 ∧ ∀ x ∈ roots G J, ¬ G.Adj p x := by
  obtain ⟨a,pd⟩ := mem_sdiff.mp hp
  obtain ⟨pm,pl⟩ := mem_inter.mp a
  obtain ⟨pr,pb⟩ := mem_sdiff.mp pm
  obtain ⟨pj,nr⟩ := mem_sdiff.mp pr
  have lo := deg p pj
  have hi := (mem_filter.mp pl).2
  have ne : inside G J p ≠ 5 := fun b => nr (mem_filter.mpr ⟨pj,b⟩)
  refine ⟨mem_sdiff.mpr ⟨pj,pd⟩,by omega,?_⟩
  intro x xr px
  exact pb (mem_sdiff.mpr ⟨mem_filter.mpr ⟨pl,.inr ((inside_pos G).mpr ⟨x,xr,px⟩)⟩,nr⟩)

lemma heavy_marks (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U B J D : Finset V} {gap : ℕ} {a y : V}
    (first : FirstPivot G X a) (bal : X.card + gap = A.card) (l : Layers G A U B)
    (d : ThreeLimit G J X A gap) (hm : Densest G J) (lim : gap ≤ 1)
    (best : RootMaximum G J)
    (je : twice G J + 10*A.card = twice G A + 10*J.card)
    (deg : ∀ z ∈ J, 5 ≤ inside G J z)
    (dj : D ⊆ J) (dc : D.card = 5) (out : y ∉ J) (adj : ∀ z ∈ D, G.Adj y z)
    (bound : ∀ w ∈ J, inside G J w = 7 → inside G (roots G J) w ≤ 5) :
    HeavyMarks G J D := by
  have md := (inside_universal G (fun z hz => (adj z hz).symm)).trans dc
  refine ⟨dj,dc,fun _ b => max_avoid G hm best d.thin deg dj md out b,bound,
    fun _ wj dw => exposure_rule G h n hn first.1 l d hm lim je dj md out wj dw,?_⟩
  intro x xr u ub ux p hp q qj dq qx up uq pq
  obtain ⟨pj,dp,miss⟩ := middle_light G deg hp
  exact bud_rotate G h n hn first bal d je deg dj dc out adj xr ub ux pj dp
    (miss _ xr) qj dq qx up uq pq

lemma all_light_marks {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {J D : Finset V} (thin : ThinBall G J 3) (deg : ∀ z ∈ J, 5 ≤ inside G J z)
    (all : lights G J = J) (marks : HeavyMarks G J D) :
    TenMarks G J D := by
  refine ⟨marks.sub,marks.size,marks.avoid,?_⟩
  intro u ub p hp q hq up uq pq
  have sub : tenMiddle G J \ D ⊆ heavyMiddle G J \ D := by
    intro z hz
    obtain ⟨zm,zd⟩ := mem_sdiff.mp hz
    have zj := (mem_sdiff.mp (mem_sdiff.mp zm).1).1
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨zm,all.symm ▸ zj⟩,zd⟩
  obtain ⟨qj,dq,miss⟩ := middle_light G deg (sub hq)
  have apply' : ∀ x ∈ roots G J, G.Adj u x →
      (∀ v ∈ buds G J \ D, G.Adj v p → G.Adj v q → v = u) ∧
      ∃ w ∈ D ∩ buds G J, G.Adj w x ∧ G.Adj w p ∧ G.Adj w q := by
    intro x xr ux
    obtain ⟨unique,w,wd,wx,wp,wq,o⟩ := marks.rotate _ xr _ ub ux _ (sub hp)
      _ qj dq (miss _ xr) up uq pq
    have wl : w ∈ lights G J := by rw [all];exact marks.sub wd
    have dw := (mem_filter.mp wl).2
    have wb := o.resolve_right (fun a => by have := a.1;omega)
    exact ⟨unique,w,mem_inter.mpr ⟨wd,wb⟩,wx,wp,wq⟩
  obtain ⟨_,_,i⟩ := bud_parent G thin (mem_sdiff.mp ub).1
  obtain ⟨x,xr,ux⟩ := (inside_pos G).mp (show 0 < inside G (roots G J) u by omega)
  exact ⟨(apply' x xr ux).1,fun z zr uz => (apply' z zr uz).2⟩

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

structure TwinStar (G : SimpleGraph V) [DecidableRel G.Adj]
    (J T : Finset V) (a b : V) : Prop where
  roots : T ⊆ OMA.S_ban_linial_internal_partitions_eight_regular.roots G J
  count : T.card = 6
  left : a ∈ J
  right : b ∈ J
  seven : inside G J a = 7
  seven' : inside G J b = 7
  edge : G.Adj a b
  both : ∀ x ∈ T, G.Adj a x ∧ G.Adj b x

lemma six_star (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {gap : ℕ} {v : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card)
    {a : V} (aj : a ∈ J) (da : inside G J a = 7) (many : 6 ≤ inside G (roots G J) a) :
    ∃ T b, TwinStar G J T a b := by
  obtain ⟨_,b,bh,ab,db,_⟩ := three_partner G h n hn p d jc aj da (by omega)
  have lo := inside_split G (show lights G J ⊆ J from filter_subset _ _) a
  have sub : roots G J ⊆ lights G J := fun x hx => by
    obtain ⟨xj,dx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xj,dx.le.trans (by decide)⟩
  have := inside_mono G sub a
  have both := three_shared G h n hn p d jc aj da (by omega) (by omega) bh ab
  obtain ⟨T,ts,tc⟩ := exists_subset_card_eq
    (show 6 ≤ (links G (roots G J) a).card by rw [link_card];exact many)
  exact ⟨T,b,Subset.trans ts (filter_subset _ _),tc,aj,(mem_sdiff.mp bh).1,da,db,ab,
    fun x hx => ⟨(mem_filter.mp (ts hx)).2,(mem_filter.mp (both (ts hx))).2⟩⟩

lemma no_more_links {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {J T : Finset V} {a b x : V} (bj : b ∈ J) (ab : G.Adj a b)
    (tj : T ⊆ J) (tb : b ∉ T) (tc : T.card = 6)
    (da : inside G J a = 7) (all : ∀ z ∈ T, G.Adj a z)
    (xj : x ∈ J) (xt : x ∉ T) (xb : x ≠ b) : ¬ G.Adj a x := by
  intro ax
  have sub := insert_subset bj tj
  have i := inside_split G sub a
  have d : inside G (insert b T) a = (insert b T).card :=
    inside_universal G (fun z hz => by
      rcases mem_insert.mp hz with e|e
      · subst z;exact ab.symm
      · exact (all z e).symm)
  rw [d,card_insert_of_notMem tb] at i
  have pos : 0 < inside G (J \ insert b T) a :=
    (inside_pos G).mpr ⟨x,mem_sdiff.mpr ⟨xj,fun t => (mem_insert.mp t).elim xb xt⟩,ax⟩
  omega

lemma twin_no {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {J T : Finset V} {a b x : V} (s : TwinStar G J T a b)
    (hx : x ∈ J \ insert a (insert b T)) : ¬ G.Adj a x ∧ ¬ G.Adj b x := by
  obtain ⟨xj,xt⟩ := mem_sdiff.mp hx
  simp only [mem_insert,not_or] at xt
  have tj := Subset.trans s.roots (show roots G J ⊆ J from filter_subset _ _)
  have bt : b ∉ T := fun y => (s.both b y).2.ne rfl
  have at' : a ∉ T := fun y => (s.both a y).1.ne rfl
  exact ⟨no_more_links G s.right s.edge tj bt s.count s.seven
    (fun z hz => (s.both z hz).1) xj xt.2.2 xt.2.1,
    no_more_links G s.left s.edge.symm tj at' s.count s.seven'
    (fun z hz => (s.both z hz).2) xj xt.2.2 xt.1⟩

lemma twin_seven (h : Eight G) (n : 28 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J T : Finset V} {gap : ℕ} {v a b x : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card)
    (s : TwinStar G J T a b)
    (hx : x ∈ J \ insert a (insert b T)) (dx : inside G J x = 7) :
    inside G T x ≤ 2 := by
  by_contra! high
  obtain ⟨P,sub,pc⟩ := exists_subset_card_eq (show 3 ≤ (links G T x).card by
    rw [link_card];exact high)
  have pt := Subset.trans sub (show links G T x ⊆ T from filter_subset _ _)
  obtain ⟨_,z,_,_,zx,all⟩ := three_star G h (by omega) hn p d jc (mem_sdiff.mp hx).1 dx
    (Subset.trans pt s.roots) pc (fun _ t => (mem_filter.mp (sub t)).2)
  have out := (mem_sdiff.mp hx).2
  simp only [mem_insert,not_or] at out
  have miss := twin_no G s hx
  exact pair_obstacle G h hn n s.edge out.1 out.2.1
    (fun e => miss.1 (e ▸ zx)) (fun e => miss.2 (e ▸ zx)) zx.ne.symm
    (fun y hy => ⟨(s.both y (pt hy)).1,(s.both y (pt hy)).2,
      (mem_filter.mp (sub hy)).2,all _ hy⟩) (.inr ⟨pc,zx.symm⟩)

lemma twin_inter (h : Eight G) (n : 28 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {J T : Finset V} {a b x y : V}
    (s : TwinStar G J T a b)
    (hx : x ∈ J \ insert a (insert b T)) (hy : y ∈ J \ insert a (insert b T))
    (xy : x ≠ y) :
    inside G T x + inside G T y ≤ 9 ∧
    (G.Adj x y → inside G T x + inside G T y ≤ 8) := by
  have u : links G T x ∪ links G T y ⊆ T :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have j := card_union_add_card_inter (links G T x) (links G T y)
  rw [link_card,link_card] at j
  have l := card_le_card u
  rw [s.count] at l
  have ax := (mem_sdiff.mp hx).2
  have by' := (mem_sdiff.mp hy).2
  simp only [mem_insert,not_or] at ax by'
  have cap : ∀ k, k ≤ (links G T x ∩ links G T y).card →
      (k = 4 ∨ (k = 3 ∧ G.Adj x y)) → False := by
    intro k le sz
    obtain ⟨P,ps,pc⟩ := exists_subset_card_eq le
    refine pair_obstacle G h hn n (T:=P) s.edge ax.1 ax.2.1 by'.1 by'.2.1 xy ?_ (pc.symm ▸ sz)
    intro z zp
    obtain ⟨zx,zy⟩ := mem_inter.mp (ps zp)
    have t := s.both z (mem_filter.mp zx).1
    exact ⟨t.1,t.2,(mem_filter.mp zx).2,(mem_filter.mp zy).2⟩
  exact ⟨by by_contra! bad;exact cap 4 (by omega) (.inl rfl),
    fun e => by by_contra! bad;exact cap 3 (by omega) (.inr ⟨rfl,e⟩)⟩

lemma twin_loss {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {J T : Finset V} {a b x : V} (s : TwinStar G J T a b)
    (hx : x ∈ J \ insert a (insert b T)) :
    inside G J x = inside G (J \ insert a (insert b T)) x + inside G T x := by
  have sub := insert_subset s.left (insert_subset s.right (Subset.trans s.roots
    (show roots G J ⊆ J from filter_subset _ _)))
  have i := inside_split G sub x
  have b' : b ∉ T := fun y => (s.both b y).2.ne rfl
  have a' : a ∉ insert b T := fun y =>
    (mem_insert.mp y).elim s.edge.ne (fun t => (s.both a t).1.ne rfl)
  have j := inside_erase G (mem_insert_self a (insert b T)) x
  have k := inside_erase G (mem_insert_self b T) x
  rw [erase_insert a',if_neg (twin_no G s hx).1] at j
  rw [erase_insert b',if_neg (twin_no G s hx).2] at k
  omega

lemma twin_impossible (h : Eight G) (n : 28 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J T : Finset V} {gap : ℕ} {v a b : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 10 ≤ J.card)
    (deg : ∀ x ∈ J, 5 ≤ inside G J x)
    (s : TwinStar G J T a b) : False := by
  let P := insert a (insert b T)
  let B := J \ P
  let E := B.filter (fun x => 5 ≤ inside G T x)
  have eb : E ⊆ B := filter_subset _ _
  have ec : E.card ≤ 1 := by
    by_contra! bad
    obtain ⟨x,hx,y,hy,ne⟩ := two_in (show 2 ≤ E.card by omega)
    have l := (twin_inter G h n hn s (eb hy) (eb hx) ne).1
    have i := (mem_filter.mp hx).2
    have j := (mem_filter.mp hy).2
    omega
  have pc : P.card ≤ 8 := by
    have := card_insert_le a (insert b T)
    have := card_insert_le b T
    have := s.count
    unfold P;omega
  have sub := insert_subset s.left (insert_subset s.right (Subset.trans s.roots
    (show roots G J ⊆ J from filter_subset _ _)))
  have bc : B.card = J.card-P.card := card_sdiff_of_subset sub
  obtain ⟨Y,yt,yc⟩ := exists_subset_card_eq (show 3 ≤ T.card by rw [s.count];decide)
  have wk := (three_star G h (by omega) hn p d (by omega) s.left s.seven
    (Subset.trans yt s.roots) yc (fun _ hy => (s.both _ (yt hy)).1)).1
  apply wk
  have incl : insert a Y ⊆ P := insert_subset_insert a (Subset.trans yt (subset_insert _ _))
  refine ⟨B \ E,fun _ t => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp t).1).1,
    fun z => (mem_sdiff.mp (mem_sdiff.mp t).1).2 (incl z)⟩,
    card_pos.mp (by rw [card_sdiff_of_subset eb];omega),?_⟩
  intro x hx
  obtain ⟨xb,xe⟩ := mem_sdiff.mp hx
  have xj := (mem_sdiff.mp xb).1
  have dx := deg x xj
  have i := twin_loss G s xb
  change inside G J x = inside G B x + inside G T x at i
  have j := inside_split G eb x
  have k := inside_card G E x
  have l : inside G T x ≤ 4 := by
    by_contra! high
    exact xe (mem_filter.mpr ⟨xb,high⟩)
  have m := inside_mono G s.roots x
  by_cases five : inside G J x = 5
  · have z : inside G T x = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro pos
      obtain ⟨y,yt,xy⟩ := (inside_pos G).mp pos
      obtain ⟨yj,dy⟩ := mem_filter.mp (s.roots yt)
      have b := d.thin {y} (.step .empty yj (notMem_empty y) (by omega) (by omega)) (by simp)
        x (mem_sdiff.mpr ⟨xj,by simpa using xy.ne⟩)
      have pos' : 0 < inside G {y} x := (inside_pos G).mpr ⟨y,mem_singleton_self _,xy⟩
      omega
    omega
  by_cases six : inside G J x = 6
  · have xl : x ∈ lights G J := mem_filter.mpr ⟨xj,six.le⟩
    have nr : x ∉ roots G J := fun t => five (mem_filter.mp t).2
    have cap : inside G (roots G J) x ≤ 1 := ball_parent G (i:=0) d.thin (by decide) xl nr
    omega
  by_cases seven : inside G J x = 7
  · have := twin_seven G h n hn p d (by omega) s xb seven
    omega
  by_contra! bad
  obtain ⟨y,ye,xy⟩ := (inside_pos G).mp (show 0 < inside G E x by omega)
  have high := (mem_filter.mp ye).2
  have := (twin_inter G h n hn s xb (eb ye) xy.ne).2 xy
  omega

lemma adjusted_size (h : Eight G) (n : 16 ≤ Fintype.card V) (upper : Fintype.card V ≤ 85)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U B : Finset V} {v : V} {gap : ℕ} (p : FirstPivot G X v)
    (l : Layers G A U B) (height : cut G X = cut G A + 2*gap) :
    X.card+gap = A.card ∧ gap ≤ 1 ∧ A.card+3 ≤ 45+gap := by
  have ord := l.order
  have bal : X.card+gap = A.card ∧ gap ≤ 1 := by
    by_cases small : Fintype.card V ≤ 20
    · obtain ⟨e,c⟩ := small_order_gap_zero G h hn n small l p
      omega
    exact gap_balance G h (by omega) hn p height l
  refine ⟨bal.1,bal.2,?_⟩
  by_contra! bad
  obtain ⟨a,b,j,k,u,v',test⟩ := test_of_pivot G h (by omega) hn p l.max₀ ord height
  rw [show Fintype.card V = 85 by omega,show gap = 0 by omega,
    show A.card = 43 by omega,show X.card = 43 by omega] at test
  change PrefixTest 42 0 0 0 a b j k u v' at test
  obtain ⟨_,_,e,f,_,_,s,m,w,x,y⟩ := test
  simp [markedCap,show u = 0 by omega] at x y
  omega

lemma choose_roots {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (best : Densest G H) [Fintype V] :
    ∃ J : Finset V, J.card = H.card ∧ twice G J = twice G H ∧
      Densest G J ∧ RootMaximum G J := by
  let P := (univ : Finset (Finset V)).filter
    (fun S => S.card = H.card ∧ twice G S = twice G H)
  obtain ⟨J,hj,max⟩ := exists_max_image P (fun Z => (roots G Z).card)
    ⟨H,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
  obtain ⟨_,jc,je⟩ := mem_filter.mp hj
  exact ⟨J,jc,je,fun T tc => (best _ (tc.trans jc)).trans je.ge,
    fun T tc te => max T (mem_filter.mpr ⟨mem_univ _,tc.trans jc,te.trans je⟩)⟩

lemma maximum_layer (h : Eight G) (n : 16 ≤ Fintype.card V) (upper : Fintype.card V ≤ 85)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U B : Finset V} {v : V} {gap : ℕ} (p : FirstPivot G X v)
    (l : Layers G A U B) (height : cut G X = cut G A + 2*gap)
    (large : twice G A + 14 ≤ 6*A.card + 4*gap) :
    ∃ J, ThreeLimit G J X A gap ∧ Densest G J ∧ RootMaximum G J ∧
      (∀ x ∈ J, 5 ≤ inside G J x) ∧
      twice G J + 10*A.card = twice G A + 10*J.card ∧ twice G J + 2 = 6*J.card := by
  obtain ⟨bal,lim,cap⟩ := adjusted_size G h n upper hn p l height
  have ord := l.order
  have c := l.second
  have e := l.edges₂
  have base : ∃ H, H.card+gap = A.card+3 ∧
      twice G H + 10*A.card = twice G A + 10*H.card ∧ Densest G H := by
    by_cases one : gap = 1
    · exact ⟨B,by omega,by omega,l.max₂⟩
    obtain ⟨H,_,hc,he,hm,_⟩ := ninth_extension G h n hn l (by omega) (by omega)
    exact ⟨H,by omega,by omega,hm⟩
  obtain ⟨H,hc,he,hm⟩ := base
  obtain ⟨J,jc,je,jm,best⟩ := choose_roots G H hm
  have deg : ∀ x ∈ J, 5 ≤ inside G J x := by
    intro x hx
    obtain ⟨u,t⟩ := delete_data G hx
    by_cases one : gap = 1
    · have := l.max₁ (J.erase x) (by have := l.first;omega)
      have := l.edges₁
      omega
    have := l.max₂ (J.erase x) (by omega)
    omega
  have core : Core G J := ⟨card_pos.mp (by omega),fun x hx => le_trans (by decide) (deg x hx)⟩
  have d := three_limit G h n hn p.1 l height (J:=J) (t:=3-gap) (by omega) (by omega)
    ⟨J,Subset.rfl,core⟩ (by omega)
  have k := ninth_small G h n hn p.1 d (by omega) deg (by omega) (by omega)
    (K:=6*J.card-twice G J) (by omega)
  exact ⟨J,d,jm,best,deg,by omega,by omega⟩

lemma positive_deficit (h : Eight G) (n : 16 ≤ Fintype.card V)
    (upper : Fintype.card V ≤ 85)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U B : Finset V} {v : V} {gap : ℕ} (p : FirstPivot G X v)
    (l : Layers G A U B) (height : cut G X = cut G A + 2*gap)
    (large : twice G A + 14 ≤ 6*A.card + 4*gap) :
    ∃ J D, ThreeLimit G J X A gap ∧ 21 ≤ J.card ∧ J.card ≤ 45 ∧
      (∀ x ∈ J, 5 ≤ inside G J x) ∧ twice G J + 10*A.card = twice G A + 10*J.card ∧
      twice G J + 2 = 6*J.card ∧ (J \ lights G J).Nonempty ∧ HeavyMarks G J D := by
  obtain ⟨bal,lim,cap⟩ := adjusted_size G h n upper hn p l height
  obtain ⟨J,d,jm,best,deg,je,k⟩ := maximum_layer G h n upper hn p l height large
  have ord := l.order
  have size := d.size
  have jc : 5 ≤ J.card := by omega
  have cost := ninth_budget G h n hn p.1 d jc deg k
  have j21 : 21 ≤ J.card := by omega
  have n28 : 28 ≤ Fintype.card V := by omega
  have bound : ∀ w ∈ J, inside G J w = 7 → inside G (roots G J) w ≤ 5 := by
    intro w wj dw
    by_contra! high
    obtain ⟨T,b,s⟩ := six_star G h n hn p.1 d jc wj dw high
    exact twin_impossible G h n28 hn p.1 d (by omega) deg s
  have core : Core G J := ⟨card_pos.mp (by omega),fun x hx => le_trans (by decide) (deg x hx)⟩
  obtain ⟨y,hy,dy⟩ := weak_point G (strong_weak G h hn core) (card_pos.mp (by rw [card_compl];omega))
  obtain ⟨D,ds,dc⟩ := exists_subset_card_eq
    (show 5 ≤ (links G J y).card by rw [link_card];have := inside_add G h y J;omega)
  have marks := heavy_marks G h n hn p bal l d jm lim best je deg
    (Subset.trans ds (filter_subset _ _)) dc (mem_compl.mp hy) (fun _ a => (mem_filter.mp (ds a)).2)
    bound
  refine ⟨J,D,d,j21,by omega,deg,je,k,?_,marks⟩
  by_contra bad
  have all : lights G J = J := Subset.antisymm (filter_subset _ _)
    (fun z hz => Classical.byContradiction (fun no => bad ⟨z,mem_sdiff.mpr ⟨hz,no⟩⟩))
  have t := heavy_budget G deg
  rw [heavyCost,all,show J \ J = ∅ by ext;simp,sum_empty] at t
  exact ten_light G h n hn p.1 d jc deg je (by omega) (by omega) all
    (all_light_marks G d.thin deg all marks)

end
lemma heavy_numbers {s i j k z u v t pay r pen : ℕ}
    (many : 1 ≤ u+v) (roots : s = 2+u+2*v)
    (marks : i+j+k+z ≤ 5) (marked : z ≤ u+v)
    (weight : pen ≤ 148)
    (cost : 352+317*u+628*v ≤ 100*i+122*j+pay+61*r)
    (maximal : (5-k)*(s-k) ≤ i+t)
    (upper : t ≤ 2*u+3*z+8*v)
    (base : pay+61*r ≤ 341*u+14*z+488*v)
    (budget : 7*(pay+61*r) ≤ 7*(317*u+488*v+14*z)+6*pen)
    (empty : i = 0 → z = 0 → 3*(pay+61*r) ≤ 3*(317*u+488*v)+2*pen)
    (two : k = 2 → z = 0 → v = 0 → t = 2*u → pay+61*r ≤ 324*u) : False := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with e|e|e|e
  · rw [e] at maximal
    omega
  · rw [e] at maximal
    omega
  · rw [e] at maximal
    by_cases vv : v = 0
    · by_cases zz : z = 0
      · by_cases tu : t = 2*u
        · have := two e zz vv tu
          omega
        omega
      omega
    omega
  by_cases ii : i = 0
  · by_cases zz : z = 0
    · have := empty ii zz
      omega
    omega
  omega

def heavySlots (r : ℕ) := 7 - r - (if 3 ≤ r then 1 else 0)
def heavyLinks (r a b c d e : ℕ) :=
  (a + d + e*(b+c) + (if a = 0 then 0 else r-1)) - 1
def heavyBill (r a b c d e : ℕ) :=
  11*(a+d)+59*b+10*a*b+11*a*c+17*c+
    (heavySlots r-a-b-c-d)*(9+11*heavyLinks r a b c d e)

def HeavyValid (r a b c d e : ℕ) : Prop :=
  let pay := heavyBill r a b c d e + 61*r
  pay ≤ 341+14*e ∧ 7*pay ≤ 7*(317+14*e)+6*ninthPenalty r ∧
  (c = 0 → e = 0 → 3*pay ≤ 3*317+2*ninthPenalty r) ∧
  (e = 0 → r ≤ 4 → (r = 2 → a = 0) → (r = 3 → b = 0) → pay ≤ 324)

instance heavyValidDec (r a b c d e : ℕ) : Decidable (HeavyValid r a b c d e) := by
  unfold HeavyValid
  infer_instance

set_option maxHeartbeats 1400000 in
lemma heavy_table :
    ∀ r : Fin 6, 2 ≤ r.val →
    ∀ a : Fin (heavySlots r.val + 1),
    ∀ b : Fin (heavySlots r.val - a.val + 1), b.val ≤ (r.val-1)*a.val →
    ∀ c : Fin (heavySlots r.val - a.val - b.val + 1),
    ∀ d : Fin (heavySlots r.val - a.val - b.val - c.val + 1),
    ∀ e : Fin 2, HeavyValid r.val a.val b.val c.val d.val e.val := by
  decide +kernel

lemma heavy_cell {r a b c d e : ℕ} (lo : 2 ≤ r) (hi : r ≤ 5)
    (fit : a+b+c+d ≤ heavySlots r) (largest : b ≤ (r-1)*a) (flag : e ≤ 1) :
    HeavyValid r a b c d e :=
  heavy_table ⟨r,by omega⟩ lo ⟨a,by change a < heavySlots r + 1;omega⟩
    ⟨b,by change b < heavySlots r - a + 1;omega⟩ largest
    ⟨c,by change c < heavySlots r - a - b + 1;omega⟩
    ⟨d,by change d < heavySlots r - a - b - c + 1;omega⟩ ⟨e,by omega⟩

def plainBill (c d : ℕ) := 11*d+(c-d)*(9+11*(d-1))

lemma plain_table {c d : ℕ} (small : c ≤ 8) (fit : d ≤ c) :
    (c = 6 → plainBill c d ≤ 128) ∧
    (6 ≤ c → c ≤ 7 → plainBill c d + 61*(7-c) ≤ 317) ∧
    plainBill c d + 61*(8-c) ≤ 488 := by
  have a : ∀ x : Fin 9, ∀ y : Fin 9, y.val ≤ x.val →
      (x.val = 6 → plainBill x.val y.val ≤ 128) ∧
      (6 ≤ x.val → x.val ≤ 7 → plainBill x.val y.val + 61*(7-x.val) ≤ 317) ∧
      plainBill x.val y.val + 61*(8-x.val) ≤ 488 := by decide +kernel
  exact a ⟨c,by omega⟩ ⟨d,by omega⟩ fit

section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
def classLeaders (J D : Finset V) (w : V) :=
  let R := links G (roots G J) w
  let f := inside G (paidBuds G J w \ D)
  R.filter (fun r => ∀ x ∈ R, f x ≤ f r)

def mainBuds (J D : Finset V) (w : V) :=
  let C := classLeaders G J D w
  if h : C.Nonempty then links G (paidBuds G J w \ D) (C.max' h) else ∅

lemma class_choice (J D : Finset V) (w : V) :
    mainBuds G J D w ⊆ paidBuds G J w \ D ∧
    (∀ x ∈ links G (roots G J) w, inside G (paidBuds G J w \ D) x ≤ (mainBuds G J D w).card) ∧
    (∀ u ∈ mainBuds G J D w, ∀ v ∈ mainBuds G J D w, ∃ r ∈ roots G J, G.Adj u r ∧ G.Adj v r) := by
  let C := classLeaders G J D w
  by_cases h : C.Nonempty
  · have e : mainBuds G J D w = links G (paidBuds G J w \ D) (C.max' h) := dif_pos h
    have cr := C.max'_mem h
    obtain ⟨hr,m⟩ := mem_filter.mp cr
    rw [e]
    refine ⟨filter_subset _ _,?_,?_⟩
    · rw [link_card];exact m
    exact fun u hu v hv => ⟨_,(mem_filter.mp hr).1,(mem_filter.mp hu).2.symm,(mem_filter.mp hv).2.symm⟩
  have e : mainBuds G J D w = ∅ := dif_neg h
  rw [e]
  refine ⟨empty_subset _,?_,by simp⟩
  intro x hx
  obtain ⟨r,hr,m⟩ := exists_max_image (links G (roots G J) w) (inside G (paidBuds G J w \ D)) ⟨x,hx⟩
  exact (h ⟨r,mem_filter.mpr ⟨hr,m⟩⟩).elim

def rejected (J D : Finset V) (w : V) :=
  (paidBuds G J w \ D) \ mainBuds G J D w

def markedBuds (J D : Finset V) (w : V) := paidBuds G J w ∩ D
def otherBuds (J : Finset V) (w : V) := links G (buds G J) w \ paidBuds G J w

def omitted (J D : Finset V) :=
  (J \ lights G J).biUnion (rejected G J D)

def retained (J D : Finset V) :=
  (buds G J \ D) \ omitted G J D

lemma main_sub (J D : Finset V) (w : V) :
    mainBuds G J D w ⊆ paidBuds G J w \ D := (class_choice G J D w).1

lemma omitted_sub (J D : Finset V) : omitted G J D ⊆ buds G J \ D := by
  intro u hu
  obtain ⟨w,_,hw⟩ := mem_biUnion.mp hu
  obtain ⟨a,b⟩ := mem_sdiff.mp (mem_sdiff.mp hw).1
  exact mem_sdiff.mpr ⟨paid_sub G J w a,b⟩

lemma retained_sub (J D : Finset V) : retained G J D ⊆ buds G J \ D := sdiff_subset

lemma retained_main {J D : Finset V} {w u : V} (wh : w ∈ J \ lights G J)
    (ur : u ∈ retained G J D) (ue : u ∈ paidBuds G J w) : u ∈ mainBuds G J D w := by
  by_contra n
  obtain ⟨a,b⟩ := mem_sdiff.mp ur
  exact b (mem_biUnion.mpr ⟨w,wh,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ue,(mem_sdiff.mp a).2⟩,n⟩⟩)

lemma buds_slots (J D : Finset V) (w : V) :
    (mainBuds G J D w).card + (rejected G J D w).card + (markedBuds G J D w).card +
      (otherBuds G J w).card = inside G (buds G J) w := by
  have a := main_sub G J D w
  have b := card_sdiff_of_subset a
  have c := card_le_card a
  have u : paidBuds G J w ⊆ links G (buds G J) w := filter_subset _ _
  have e := card_sdiff_of_subset u
  have f := card_le_card u
  have t := card_sdiff_add_card_inter (paidBuds G J w) D
  rw [link_card] at e f
  unfold rejected markedBuds otherBuds
  omega

lemma buds_classes {J D Q : Finset V} {w : V}
    (q : Q ⊆ links G (roots G J) w)
    (cover : ∀ u ∈ paidBuds G J w \ D, ∃ r ∈ Q, G.Adj u r) :
    (mainBuds G J D w).card + (rejected G J D w).card ≤ Q.card*(mainBuds G J D w).card := by
  let S := paidBuds G J w \ D
  have a : ∀ u ∈ S, 1 ≤ inside G Q u := fun _ hu => (inside_pos G).mpr (cover _ hu)
  have b : ∀ r ∈ Q, inside G S r ≤ (mainBuds G J D w).card :=
    fun r hr => (class_choice G J D w).2.1 r (q hr)
  have c := sum_le_sum a
  rw [sum_const,smul_eq_mul,mul_one] at c
  change S.card ≤ across G S Q at c
  rw [across_sym] at c
  have d := c.trans (ten_sum b)
  have e : mainBuds G J D w ⊆ S := main_sub G J D w
  have t : (rejected G J D w).card = S.card - (mainBuds G J D w).card :=
    card_sdiff_of_subset e
  have := card_le_card e
  omega

lemma buds_largest {J D : Finset V} {w : V} :
    (rejected G J D w).card ≤ (inside G (roots G J) w - 1)*(mainBuds G J D w).card := by
  have bound := buds_classes G (J := J) (D := D) (w := w) Subset.rfl (by
    intro u hu
    obtain ⟨r,rr,wr,ur⟩ := (mem_filter.mp (mem_sdiff.mp hu).1).2.2.2
    exact ⟨r,mem_filter.mpr ⟨rr,wr⟩,ur⟩)
  rw [link_card] at bound
  rw [Nat.sub_mul,one_mul]
  omega

lemma exposure_limits {J D : Finset V} (m : HeavyMarks G J D)
    {w : V} (wj : w ∈ J \ D) (dw : inside G J w = 7)
    (two : inside G (roots G J \ D) w = 2) (k : (D ∩ roots G J).card = 2) :
    inside G (roots G J) w ≤ 4 ∧
    (inside G (roots G J) w = 2 → (mainBuds G J D w).card = 0) ∧
    (inside G (roots G J) w = 3 → (rejected G J D w).card = 0) := by
  let Q := links G (D ∩ roots G J) w
  have sub : Q ⊆ links G (roots G J) w := by
    intro r hr
    obtain ⟨a,b⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨(mem_inter.mp a).2,b⟩
  have q := inside_split G (show D ∩ roots G J ⊆ roots G J from inter_subset_right) w
  have eq : roots G J \ (D ∩ roots G J) = roots G J \ D := by ext;simp
  rw [eq,two,← link_card G (D ∩ roots G J) w] at q
  change inside G (roots G J) w = 2+Q.card at q
  have cap : Q.card ≤ 2 := (card_filter_le _ _).trans k.le
  have bound := buds_classes G (D := D) sub (by
    intro u hu
    obtain ⟨ue,ud⟩ := mem_sdiff.mp hu
    obtain ⟨r,rr,wr,ur⟩ := (mem_filter.mp ue).2.2.2
    have rd : r ∈ D := by
      by_contra n
      exact (m.exposure w wj dw).2 two r (mem_sdiff.mpr ⟨rr,n⟩) wr u
        (mem_sdiff.mpr ⟨paid_sub G J w ue,ud⟩) ur (mem_filter.mp (mem_filter.mp ue).1).2
    exact ⟨r,mem_filter.mpr ⟨mem_inter.mpr ⟨rd,rr⟩,wr⟩,ur⟩)
  refine ⟨by omega,?_,?_⟩
  · intro a;rw [show Q.card = 0 by omega] at bound;omega
  intro a;rw [show Q.card = 1 by omega] at bound;omega

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
def heavyAlloc (J D : Finset V) (w : V) : ℕ :=
  if inside G J w = 7 ∧ 2 ≤ inside G (roots G J) w then
    heavyBill (inside G (roots G J) w) (mainBuds G J D w).card (rejected G J D w).card
      (markedBuds G J D w).card (otherBuds G J w).card (if w ∈ D then 1 else 0)
  else plainBill (inside G J w - inside G (roots G J) w) (inside G (buds G J) w)

structure HBound (r t e f pen pay i k : ℕ) : Prop where
  avoid : t ≤ 2+3*e+6*f
  base : pay+61*r ≤ 341+14*e+147*f
  budget : 7*(pay+61*r) ≤ 7*(317+14*e+171*f)+6*pen
  empty : i = 0 → e = 0 → 3*(pay+61*r) ≤ 3*(317+171*f)+2*pen
  two : k = 2 → e = 0 → f = 0 → t = 2 → pay+61*r ≤ 324

lemma slot_eq (J : Finset V) (w : V) :
    inside G (buds G J) w + inside G (roots G J) w + inside G (J \ lights G J) w ≤
    inside G J w := by
  have b := inside_mono G (ball_light G J 1) w
  have c := inside_split G (ball_roots G J 1) w
  have d := inside_split G (show lights G J ⊆ J from filter_subset _ _) w
  unfold buds
  omega

lemma heavySplit (J : Finset V) (w : V) :
    inside G J w = inside G (J \ lights G J) w + (inside G (heavyMiddle G J) w +
      inside G (buds G J) w + inside G (roots G J) w) := by
  have a := inside_split G (show lights G J ⊆ J from filter_subset _ _) w
  have b := inside_split G (show roots G J ⊆ lights G J from ball_light G J 0) w
  have sub : buds G J ⊆ lights G J \ roots G J := by
    intro u hu
    obtain ⟨ub,un⟩ := mem_sdiff.mp hu
    exact mem_sdiff.mpr ⟨ball_light G J 1 ub,un⟩
  have c := inside_split G sub w
  have eq : (lights G J \ roots G J) \ buds G J = tenMiddle G J ∩ lights G J := by
    ext; simp [tenMiddle,lights];tauto
  rw [eq] at c
  unfold heavyMiddle
  omega

variable [Fintype V]
lemma actual_slots (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J : Finset V} {gap : ℕ} {v : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card)
    {w : V} (wj : w ∈ J) (dw : inside G J w = 7) :
    inside G (buds G J) w + inside G (heavyMiddle G J) w ≤ heavySlots (inside G (roots G J) w) := by
  have a := heavySplit G J w
  unfold heavySlots
  split
  · rename_i many
    have := (three_partner G h n hn p d jc wj dw many).1
    omega
  omega

lemma heavy_bound (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J D : Finset V} {gap : ℕ} {v : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card) (m : HeavyMarks G J D)
    {w : V} (wh : w ∈ J \ lights G J) :
    HBound (inside G (roots G J) w) (inside G (roots G J \ D) w)
      (if w ∈ D then 1 else 0) (if inside G J w = 8 then 1 else 0)
      (ninthWeight G J w) (heavyAlloc G J D w) (D ∩ buds G J).card (D ∩ roots G J).card := by
  obtain ⟨wj,nl⟩ := mem_sdiff.mp wh
  have ne : ¬ inside G J w ≤ 6 := fun t => nl (mem_filter.mpr ⟨wj,t⟩)
  have up := inside_add G h w J
  have s := slot_eq G J w
  have t := inside_mono G (show roots G J \ D ⊆ roots G J from sdiff_subset) w
  have av : inside G (roots G J \ D) w ≤ 2+3*(if w ∈ D then 1 else 0)+
      6*(if inside G J w = 8 then 1 else 0) := by
    by_cases eight : inside G J w = 8
    · rw [if_pos eight];omega
    have dw : inside G J w = 7 := by omega
    have lim := m.bound w wj dw
    rw [if_neg eight]
    split
    · omega
    rename_i a
    have := (m.exposure w (mem_sdiff.mpr ⟨wj,a⟩) dw).1
    omega
  unfold heavyAlloc
  by_cases act : inside G J w = 7 ∧ 2 ≤ inside G (roots G J) w
  · rw [if_pos act]
    obtain ⟨dw,lo⟩ := act
    have lim := m.bound w wj dw
    have q := actual_slots G h n hn p d jc wj dw
    have e := buds_slots G J D w
    have b := heavy_cell lo lim (show (mainBuds G J D w).card + (rejected G J D w).card +
        (markedBuds G J D w).card + (otherBuds G J w).card ≤ heavySlots (inside G (roots G J) w)
        by omega) (buds_largest G) (show (if w ∈ D then 1 else 0) ≤ 1 by split <;> decide)
    unfold HeavyValid at b
    dsimp only at b
    obtain ⟨a,c,g,l⟩ := b
    refine ⟨av,?_,?_,?_,?_⟩
    · omega
    · rw [show ninthWeight G J w = ninthPenalty (inside G (roots G J) w) from if_neg (show inside G J w ≠ 8 by omega)];omega
    · intro empty flag
      have sub : markedBuds G J D w ⊆ D ∩ buds G J := by
        intro x hx
        exact mem_inter.mpr ⟨(mem_inter.mp hx).2,paid_sub G J w (mem_inter.mp hx).1⟩
      have := card_le_card sub
      have := g (by omega) flag
      rw [show ninthWeight G J w = ninthPenalty (inside G (roots G J) w) from if_neg (show inside G J w ≠ 8 by omega)]
      omega
    intro k flag _ two
    have wd : w ∉ D := by intro a;rw [if_pos a] at flag;omega
    obtain ⟨le,x,y⟩ := exposure_limits G m (mem_sdiff.mpr ⟨wj,wd⟩) dw two k
    exact l flag le x y
  have no := act
  rw [if_neg no]
  have ht := plain_table (show inside G J w - inside G (roots G J) w ≤ 8 by omega)
    (show inside G (buds G J) w ≤ inside G J w - inside G (roots G J) w by omega)
  by_cases eight : inside G J w = 8
  · have := ht.2.2
    rw [show 8-(inside G J w-inside G (roots G J) w) = inside G (roots G J) w by omega] at this
    refine ⟨av,?_,?_,?_,?_⟩ <;> (try rw [if_pos eight]) <;> intros <;> omega
  have dw : inside G J w = 7 := by omega
  have low : inside G (roots G J) w ≤ 1 := by omega
  have := ht.2.1 (by omega) (by omega)
  rw [show 7-(inside G J w-inside G (roots G J) w) = inside G (roots G J) w by omega] at this
  refine ⟨av,?_,?_,?_,?_⟩ <;> intros <;> omega

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma heavy_total {F : Finset V} (r t e f pen pay : V → ℕ) {i k : ℕ}
    (bound : ∀ w ∈ F, HBound (r w) (t w) (e w) (f w) (pen w) (pay w) i k)
    {u v s j z : ℕ}
    (many : F.Nonempty) (roots : s = 2+u+2*v) (count : F.card = u+v)
    (marked : ∑ w ∈ F, e w = z) (num : ∑ w ∈ F, f w = v)
    (marks : i+j+k+z ≤ 5) (zm : z ≤ u+v)
    (weight : ∑ w ∈ F, pen w ≤ 148)
    (cost : 352+317*u+628*v ≤ 100*i+122*j+(∑ w ∈ F, pay w)+61*(∑ w ∈ F, r w))
    (maximal : (5-k)*(s-k) ≤ i+(∑ w ∈ F, t w)) : False := by
  have positive := card_pos.mpr many
  apply heavy_numbers (by omega) roots marks zm weight cost maximal
  · have a := sum_le_sum (s := F) (fun w hw => (bound w hw).avoid)
    simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at a
    omega
  · have a := sum_le_sum (s := F) (fun w hw => (bound w hw).base)
    simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at a
    omega
  · have a := sum_le_sum (s := F) (fun w hw => (bound w hw).budget)
    simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at a
    omega
  · intro ii zz
    have point : ∀ w ∈ F, 3*(pay w+61*r w) ≤ 3*(317+171*f w)+2*pen w := by
      intro w hw
      have a := nat_sum_sub e (singleton_subset_iff.mpr hw)
      rw [sum_singleton,marked] at a
      exact (bound w hw).empty ii (by omega)
    have a := sum_le_sum point
    simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at a
    omega
  intro kk zz vv tt
  have point : ∀ w ∈ F, pay w+61*r w ≤ 324 := by
    intro w hw
    have b := nat_sum_sub e (singleton_subset_iff.mpr hw)
    have c := nat_sum_sub f (singleton_subset_iff.mpr hw)
    rw [sum_singleton,marked] at b
    rw [sum_singleton,num] at c
    have t2 : t w = 2 := by
      have le : ∀ x ∈ F, t x ≤ 2 := by
        intro x hx
        have l := nat_sum_sub e (singleton_subset_iff.mpr hx)
        have m := nat_sum_sub f (singleton_subset_iff.mpr hx)
        rw [sum_singleton,marked] at l
        rw [sum_singleton,num] at m
        have := (bound x hx).avoid
        omega
      have s' := ten_sum (P := F.erase w) (fun x hx => le x (mem_erase.mp hx).2)
      rw [card_erase_of_mem hw] at s'
      have d := sum_erase_add F t hw
      have := le w hw
      omega
    exact (bound w hw).two kk (by omega) (by omega) t2
  have a := ten_sum point
  rw [sum_add_distrib,← mul_sum] at a
  omega

lemma heavy_parts (J : Finset V) :
    ((lights G J \ roots G J) \ buds G J) = heavyMiddle G J := by
  ext; simp [heavyMiddle,tenMiddle,lights];tauto

lemma heavy_counts {J D : Finset V} (dj : D ⊆ J) :
    (D ∩ buds G J).card + (D ∩ heavyMiddle G J).card + (D ∩ roots G J).card +
      (D ∩ (J \ lights G J)).card = D.card := by
  have a := card_sdiff_add_card_inter D (lights G J)
  have b := card_sdiff_add_card_inter (D ∩ lights G J) (roots G J)
  have c := card_sdiff_add_card_inter ((D ∩ lights G J) \ roots G J) (buds G J)
  have e : D \ lights G J = D ∩ (J \ lights G J) := by
    ext x
    have f : x ∈ D → x ∈ J := fun h => dj h
    simp;tauto
  have f : (D ∩ lights G J) ∩ roots G J = D ∩ roots G J := by
    ext x
    have u : x ∈ roots G J → x ∈ lights G J := fun h => ball_light G J 0 h
    simp;tauto
  have g : ((D ∩ lights G J) \ roots G J) ∩ buds G J = D ∩ buds G J := by
    ext x
    have t : x ∈ buds G J → x ∈ lights G J ∧ x ∉ roots G J := fun h =>
      ⟨ball_light G J 1 (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
    simp;tauto
  have i : ((D ∩ lights G J) \ roots G J) \ buds G J = D ∩ heavyMiddle G J := by
    rw [← heavy_parts]; ext;simp;tauto
  rw [e] at a
  rw [f] at b
  rw [g,i] at c
  omega

lemma heavy_maximal {J D : Finset V} (m : HeavyMarks G J D) (thin : ThinBall G J 3) :
    (5-(D ∩ roots G J).card)*((roots G J).card-(D ∩ roots G J).card) ≤
      (D ∩ buds G J).card + across G (J \ lights G J) (roots G J \ D) := by
  let I := D ∩ buds G J
  let U := roots G J \ D
  let k := (D ∩ roots G J).card
  have low : ∀ r ∈ U, 5-k ≤ inside G I r + inside G (J \ lights G J) r := by
    intro r hr
    have a := m.avoid r hr
    obtain ⟨rj,dr⟩ := mem_filter.mp (mem_sdiff.mp hr).1
    have rl : inside G (lights G J) r = inside G (buds G J) r := by
      have eq : links G (lights G J) r = links G (buds G J) r := by
        ext x
        constructor
        · intro hx
          obtain ⟨xl,rx⟩ := mem_filter.mp hx
          have pos := (inside_pos G).mpr (show ∃ y ∈ roots G J, G.Adj x y from
            ⟨r,(mem_sdiff.mp hr).1,rx.symm⟩)
          have nr : x ∉ roots G J := by
            intro xr
            have g := grow_roots G (singleton_subset_iff.mpr xr)
            have u := thin _ g (by simp) r (mem_sdiff.mpr ⟨rj,by simp [rx.ne]⟩)
            have t := (inside_pos G).mpr
              (show ∃ y ∈ ({x} : Finset V), G.Adj r y from ⟨x,mem_singleton_self _,rx⟩)
            omega
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨xl,.inr pos⟩,nr⟩,rx⟩
        intro hx
        obtain ⟨xb,rx⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨(bud_parent G thin xb).1,rx⟩
      rw [← link_card,eq,link_card]
    have b := inside_split G (show lights G J ⊆ J from filter_subset _ _) r
    have c := inside_split G (show I ⊆ buds G J from inter_subset_right) r
    have e : buds G J \ I = buds G J \ D := by ext; simp [I]
    rw [e] at c
    unfold k
    omega
  have hi : ∀ x ∈ I, inside G U x ≤ 1 := fun x hx =>
    (inside_mono G (show U ⊆ roots G J from sdiff_subset) x).trans
      (bud_parent G thin (mem_inter.mp hx).2).2.2.le
  have sum := sum_le_sum low
  rw [sum_const,smul_eq_mul,sum_add_distrib] at sum
  change U.card*(5-k) ≤ across G U I + across G U (J \ lights G J) at sum
  rw [across_sym G U I,across_sym G U (J \ lights G J)] at sum
  have cap : across G I U ≤ I.card*1 := ten_sum hi
  have e := card_sdiff_add_card_inter (roots G J) D
  rw [inter_comm] at e
  have uc : U.card = (roots G J).card - k := by unfold U k;omega
  rw [uc,mul_comm] at sum
  change (5-k)*((roots G J).card-k) ≤ I.card + across G (J \ lights G J) U
  omega

variable [Fintype V]
set_option maxHeartbeats 1200000 in
theorem heavy_end (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J D : Finset V} {gap : ℕ} {v : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card) (deg : ∀ x ∈ J, 5 ≤ inside G J x)
    (cap : J.card ≤ 45) (k : twice G J+2 = 6*J.card)
    (someHeavy : (J \ lights G J).Nonempty) (m : HeavyMarks G J D)
    (cost : 55*(buds G J).card ≤ 6*(heavyMiddle G J).card + 100*(D ∩ buds G J).card +
      122*(D ∩ heavyMiddle G J).card + ∑ w ∈ J \ lights G J, heavyAlloc G J D w) : False := by
  let F := J \ lights G J
  let a := (weightThree G J).card
  let b := F.card-a
  have fa : F.card = b+a := by
    have q := card_le_card (show weightThree G J ⊆ F from filter_subset _ _)
    unfold a b
    omega
  have z := heavy_counts G m.sub
  have mark := m.size
  have e := (weight_sum G h J).1
  have t := heavy_budget G deg
  have rootEq : (roots G J).card = 2+b+2*a := by
    change heavyCost G J = F.card+a at e
    omega
  have mz : (D ∩ F).card ≤ F.card := card_le_card inter_subset_right
  have e7 : ∑ w ∈ F, (if w ∈ D then 1 else 0 : ℕ) = (D ∩ F).card := by
    rw [sum_boole,Nat.cast_id,show F.filter (fun w => w ∈ D) = D ∩ F by ext;simp;tauto]
  have e8 : ∑ w ∈ F, (if inside G J w = 8 then 1 else 0 : ℕ) = a := by
    rw [sum_boole,Nat.cast_id];rfl
  have budget := ninth_budget G h n hn p d jc deg k
  have count := heavy_counts G (show J ⊆ J from Subset.rfl)
  have lm : heavyMiddle G J ⊆ J :=
    fun _ hx => (mem_filter.mp (mem_inter.mp hx).2).1
  have bj : buds G J ⊆ J := fun _ hx => (mem_filter.mp (bud_parent G d.thin hx).1).1
  have exp := ball_expansion G (i := 0) d.thin (by decide) deg
  change (shellBall G J 1).card + across G (roots G J) F =
      5*(roots G J).card + (roots G J).card at exp
  rw [across_sym] at exp
  have bc : (buds G J).card = (shellBall G J 1).card-(roots G J).card :=
    card_sdiff_of_subset (ball_roots G J 1)
  have le := card_le_card (ball_roots G J 1)
  rw [inter_eq_right.mpr bj,inter_eq_right.mpr lm,
    inter_eq_right.mpr (show roots G J ⊆ J from filter_subset _ _),
    inter_eq_right.mpr (show J \ lights G J ⊆ J from sdiff_subset)] at count
  change _ + F.card = J.card at count
  have tight : 352+317*b+628*a ≤ 100*(D ∩ buds G J).card+122*(D ∩ heavyMiddle G J).card+
      (∑ w ∈ F, heavyAlloc G J D w)+61*across G F (roots G J) := by
    unfold F at *
    omega
  exact heavy_total (inside G (roots G J)) (inside G (roots G J \ D))
    (fun w => if w ∈ D then 1 else 0) (fun w => if inside G J w = 8 then 1 else 0)
    (ninthWeight G J) (heavyAlloc G J D) (fun _ hw => heavy_bound G h n hn p d jc m hw)
    someHeavy rootEq fa e7 e8 (by unfold F at *;omega) (by omega)
    (by unfold F at *;omega) tight (heavy_maximal G m d.thin)

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
def heavyTouch (J D : Finset V) :=
  touches G (heavyMiddle G J \ D) (retained G J D)
def sponsors (J D : Finset V) :=
  ((D ∩ buds G J) ∪ (D ∩ heavyMiddle G J)) ∪ (J \ lights G J)
def heavyClean (J D : Finset V) :=
  (heavyTouch G J D).filter (fun p => inside G (sponsors G J D) p = 0)
def allowance (J D : Finset V) (w : V) :=
  if w ∈ buds G J then inside G (buds G J) w else
  if inside G J w = 7 ∧ 2 ≤ inside G (roots G J) w then
    heavyLinks (inside G (roots G J) w) (mainBuds G J D w).card (rejected G J D w).card
      (markedBuds G J D w).card (otherBuds G J w).card (if w ∈ D then 1 else 0)
  else inside G (buds G J) w - 1

structure HGeom (J D : Finset V) : Prop where
  marks : HeavyMarks G J D
  thin : ThinBall G J 3
  deg : ∀ x ∈ J, 5 ≤ inside G J x
  high : ∀ x, inside G J x ≤ 8
  slots : ∀ w ∈ J, inside G J w = 7 →
    inside G (buds G J) w + inside G (heavyMiddle G J) w ≤ heavySlots (inside G (roots G J) w)
  path : ∀ x ∈ buds G J, ∀ y ∈ buds G J, G.Adj x y →
    ∀ r ∈ roots G J, ∀ s ∈ roots G J, G.Adj x r → G.Adj y s →
    r ≠ s ∧ ∃ w ∈ J, inside G J w = 7 ∧ G.Adj w r ∧ G.Adj w s ∧ G.Adj w x ∧ G.Adj w y
  fall : ∀ P, Grow G J P → 2 ≤ P.card → P.card ≤ 5 →
    ∀ x ∈ lights G J, x ∉ P → 2 ≤ inside G P x →
    ∃ y ∈ J \ insert x P, inside G J y ≤ 3 + inside G (insert x P) y

lemma grow_keep {J P : Finset V} (g : Grow G J P) :
    twice G J ≤ twice G (J \ P) + 10*P.card := by
  induction g with
  | empty => simp
  | @step P x prev hx fresh _ ok ih =>
    have sub := grow_sub G prev
    have y := mem_sdiff.mpr ⟨hx,fresh⟩
    have d := inside_split G sub x
    have e := (delete_data G y).2
    rw [show J \ insert x P = (J \ P).erase x by ext; simp;tauto,card_insert_of_notMem fresh]
    omega

lemma heavy_geom [Fintype V] (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J D : Finset V} {gap : ℕ} {v : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card) (deg : ∀ x ∈ J, 5 ≤ inside G J x)
    (je : twice G J + 10*A.card = twice G A + 10*J.card)
    (k : twice G J+2 = 6*J.card) (m : HeavyMarks G J D) : HGeom G J D := by
  refine ⟨m,d.thin,deg,fun x => by have := inside_add G h x J;omega,
    fun _ hw dw => actual_slots G h n hn p d jc hw dw,
    fun _ hx _ hy xy _ rr _ sr xr ys => three_path G h n hn p d jc hx hy xy rr sr xr ys,?_⟩
  intro P g lo hi x xl xp two
  have large := ninth_budget G h n hn p d jc deg k
  have size := d.size
  have u := grow_sub G g
  have sub := insert_subset (mem_filter.mp xl).1 u
  have c := card_sdiff_of_subset sub
  rw [card_insert_of_notMem xp] at c
  have e := grow_keep G g
  have b := (delete_data G (mem_sdiff.mpr ⟨(mem_filter.mp xl).1,xp⟩)).2
  rw [show (J \ P).erase x = J \ insert x P by ext; simp;tauto] at b
  have t := inside_split G u x
  have a : inside G J x ≤ 6 := (mem_filter.mp xl).2
  have w : Weak G (J \ insert x P) := bad_weak G h hn d.max (by omega) (by omega)
  obtain ⟨y,hy,dy⟩ := weak_point G w (card_pos.mp (by omega))
  exact ⟨y,hy,by have := inside_split G sub y;omega⟩

lemma middle_info {J D : Finset V} (a : HGeom G J D) {p : V} (pm : p ∈ heavyMiddle G J) :
    p ∈ J ∧ p ∈ lights G J ∧ p ∉ roots G J ∧ p ∉ buds G J ∧ inside G J p = 6 ∧
    inside G (roots G J) p = 0 := by
  obtain ⟨b,pl⟩ := mem_inter.mp pm
  obtain ⟨c,nb⟩ := mem_sdiff.mp b
  obtain ⟨pj,nr⟩ := mem_sdiff.mp c
  have dl : inside G J p ≤ 6 := (mem_filter.mp pl).2
  have ne : inside G J p ≠ 5 := fun e => nr (mem_filter.mpr ⟨pj,e⟩)
  have := a.deg p pj
  refine ⟨pj,pl,nr,nb,by omega,?_⟩
  exact Nat.eq_zero_of_not_pos fun pos => nb (mem_sdiff.mpr ⟨mem_filter.mpr ⟨pl,.inr pos⟩,nr⟩)

lemma bud_info {J D : Finset V} (a : HGeom G J D) {u : V} (hu : u ∈ buds G J) :
    u ∈ J ∧ u ∈ lights G J ∧ u ∉ roots G J ∧ inside G J u = 6 ∧
    ∃ x ∈ roots G J, G.Adj u x := by
  obtain ⟨l,nr,d⟩ := bud_parent G a.thin hu
  obtain ⟨uj,dl⟩ := mem_filter.mp l
  have ne : inside G J u ≠ 5 := fun e => nr (mem_filter.mpr ⟨uj,e⟩)
  have := a.deg u uj
  exact ⟨uj,l,nr,by omega,(inside_pos G).mp (by omega : 0 < inside G (roots G J) u)⟩

lemma bud_witness {J D : Finset V} (a : HGeom G J D)
    {x y : V} (hx : x ∈ buds G J) (hy : y ∈ buds G J) (xy : G.Adj x y) :
    ∃ w ∈ J \ lights G J, x ∈ paidBuds G J w ∧ y ∈ paidBuds G J w := by
  obtain ⟨_,_,_,_,r,rr,xr⟩ := bud_info G a hx
  obtain ⟨_,_,_,_,s,sr,ys⟩ := bud_info G a hy
  obtain ⟨ne,w,wj,dw,wr,ws,wx,wy⟩ := a.path x hx y hy xy r rr s sr xr ys
  have two : 2 ≤ inside G (roots G J) w := by
    by_contra! bad
    exact ne (adjacent_unique G (by omega) rr sr wr ws)
  have nl : w ∉ lights G J := by
    intro t
    have a : inside G J w ≤ 6 := (mem_filter.mp t).2
    omega
  exact ⟨w,mem_sdiff.mpr ⟨wj,nl⟩,
    mem_filter.mpr ⟨mem_filter.mpr ⟨hx,wx⟩,dw,two,r,rr,wr,xr⟩,
    mem_filter.mpr ⟨mem_filter.mpr ⟨hy,wy⟩,dw,two,s,sr,ws,ys⟩⟩

lemma retained_independent {J D : Finset V} (a : HGeom G J D)
    {u v : V} (hu : u ∈ retained G J D) (hv : v ∈ retained G J D) : ¬ G.Adj u v := by
  intro uv
  have ub := (mem_sdiff.mp (retained_sub G J D hu)).1
  have vb := (mem_sdiff.mp (retained_sub G J D hv)).1
  obtain ⟨w,wh,wu,wv⟩ := bud_witness G a ub vb uv
  obtain ⟨r,rr,ur,vr⟩ := (class_choice G J D w).2.2 u
    (retained_main G wh hu wu) v (retained_main G wh hv wv)
  exact (a.path u ub v vb uv r rr r rr ur vr).1 rfl

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
def sees (w x : V) : ℕ := if G.Adj w x then 1 else 0

lemma sees_le {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (w x : V) : sees G w x ≤ 1 := by unfold sees;split <;> decide
lemma sees_one {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {w x : V} : sees G w x = 1 ↔ G.Adj w x := by simp [sees]
lemma sees_zero {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {w x : V} : sees G w x = 0 ↔ ¬ G.Adj w x := by simp [sees]

lemma see_insert (w x : V) (P : Finset V) :
    inside G (insert x P) w ≤ sees G w x + inside G P w := by
  by_cases xp : x ∈ P
  · rw [insert_eq_of_mem xp];omega
  rw [inside,sum_insert xp]
  exact le_rfl

lemma see_pair (w x y : V) :
    inside G {x,y} w ≤ sees G w x + sees G w y ∧
    (x = y → inside G {x,y} w ≤ 1) := by
  constructor
  · have a := see_insert G w x {y}
    rw [show inside G {y} w = sees G w y by simp [-sum_boole,inside,sees]] at a
    exact a
  intro e;subst y
  rw [insert_eq_of_mem (mem_singleton_self x)]
  exact (inside_card G {x} w).trans (by simp)

lemma higher {J D : Finset V} (a : HGeom G J D) {z : V} (zj : z ∈ J)
    (nr : z ∉ roots G J) : 6 ≤ inside G J z := by
  have := a.deg z zj
  have ne : inside G J z ≠ 5 := fun h => nr (mem_filter.mpr ⟨zj,h⟩)
  omega

lemma six_bud {J : Finset V} {z x : V} (zj : z ∈ J) (dz : inside G J z = 6)
    (xr : x ∈ roots G J) (zx : G.Adj z x) : z ∈ buds G J := by
  have zl : z ∈ lights G J := mem_filter.mpr ⟨zj,by omega⟩
  have pos := (inside_pos G).mpr (show ∃ y ∈ roots G J, G.Adj z y from ⟨x,xr,zx⟩)
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨zl,.inr pos⟩,
    fun a => (by have d : inside G J z = 5 := (mem_filter.mp a).2;omega)⟩

lemma misses_parent {J D : Finset V} (a : HGeom G J D) {w x u : V}
    (wj : w ∈ J) (dw : inside G J w = 6) (ub : u ∈ buds G J)
    (xr : x ∈ roots G J) (ux : G.Adj u x) (wu : G.Adj w u) : ¬ G.Adj w x :=
  fun wx => (a.path w (six_bud G wj dw xr wx) u ub wu x xr x xr wx ux).1 rfl

lemma no_heavy_square {J D : Finset V} (a : HGeom G J D) {u v x y w : V}
    (ux : G.Adj u x) (vy : G.Adj v y) (xr : x ∈ roots G J) (yr : y ∈ roots G J)
    (xy : x ≠ y) (hu : u ∈ retained G J D) (hv : v ∈ retained G J D)
    (wj : w ∈ J) (dw : inside G J w = 7) (wu : G.Adj w u) (wv : G.Adj w v)
    (wx : G.Adj w x) (wy : G.Adj w y) : False := by
  have wh : w ∈ J \ lights G J := by
    refine mem_sdiff.mpr ⟨wj,fun t => ?_⟩
    have d : inside G J w ≤ 6 := (mem_filter.mp t).2
    omega
  have two : 2 ≤ inside G (roots G J) w := by
    by_contra! bad
    exact xy (adjacent_unique G (by omega) xr yr wx wy)
  have ub := (mem_sdiff.mp (retained_sub G J D hu)).1
  have vb := (mem_sdiff.mp (retained_sub G J D hv)).1
  have um := retained_main G wh hu
    (mem_filter.mpr ⟨mem_filter.mpr ⟨ub,wu⟩,dw,two,x,xr,wx,ux⟩)
  have vm := retained_main G wh hv
    (mem_filter.mpr ⟨mem_filter.mpr ⟨vb,wv⟩,dw,two,y,yr,wy,vy⟩)
  obtain ⟨r,rr,ur,vr⟩ := (class_choice G J D w).2.2 u um v vm
  exact xy ((adjacent_unique G (bud_parent G a.thin ub).2.2.le xr rr ux ur).trans
    (adjacent_unique G (bud_parent G a.thin vb).2.2.le rr yr vr vy))

lemma root_miss {J D : Finset V} (a : HGeom G J D) {u x w : V}
    (ub : u ∈ buds G J) (xr : x ∈ roots G J) (ux : G.Adj u x)
    (wr : w ∈ roots G J) (ne : w ≠ x) : sees G w u = 0 ∧ sees G w x = 0 := by
  refine ⟨(sees_zero G).mpr (fun wu => ne (adjacent_unique G
    (bud_parent G a.thin ub).2.2.le wr xr wu.symm ux)),(sees_zero G).mpr ?_⟩
  intro wx
  obtain ⟨wj,dw⟩ := mem_filter.mp wr
  have g := grow_roots G (singleton_subset_iff.mpr xr)
  have c := a.thin _ g (by simp) w (mem_sdiff.mpr ⟨wj,by simp [ne]⟩)
  have := (inside_pos G).mpr (show ∃ y ∈ ({x} : Finset V), G.Adj w y from
    ⟨x,mem_singleton_self _,wx⟩)
  omega

lemma nonroot_sponsor {J D : Finset V} {w : V} (wj : w ∈ J) (nr : w ∉ roots G J)
    (test : w ∈ lights G J → w ∈ D) : w ∈ sponsors G J D := by
  by_cases wl : w ∈ lights G J
  · apply mem_union.mpr;left
    by_cases wb : w ∈ buds G J
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨test wl,wb⟩))
    exact mem_union.mpr (.inr (mem_inter.mpr ⟨test wl,mem_inter.mpr
      ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨wj,nr⟩,wb⟩,wl⟩⟩))
  exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨wj,wl⟩))

def Branch (J D : Finset V) (u v x y p : V) : Prop :=
  (∃ w ∈ sponsors G J D, G.Adj p w ∧ G.Adj w u ∧ G.Adj w v) ∨
  (x ≠ y ∧ ∃ w ∈ J, G.Adj p w ∧
    ((G.Adj w u ∧ G.Adj w y) ∨ (G.Adj w v ∧ G.Adj w x)) ∧
    (w ∈ buds G J ∨ (inside G J w = 7 ∧ G.Adj w x ∧ G.Adj w y)))

set_option maxHeartbeats 1300000 in
lemma heavy_branch {J D : Finset V} (a : HGeom G J D) {u v x y p : V}
    (hu : u ∈ buds G J \ D) (hv : v ∈ buds G J \ D) (uv : u ≠ v)
    (xr : x ∈ roots G J) (yr : y ∈ roots G J) (ux : G.Adj u x) (vy : G.Adj v y)
    (pm : p ∈ heavyMiddle G J \ D) (pu : G.Adj p u) (pv : G.Adj p v)
    (keep : x ≠ y → u ∈ retained G J D ∧ v ∈ retained G J D) :
    Branch G J D u v x y p := by
  have ub := (mem_sdiff.mp hu).1
  have vb := (mem_sdiff.mp hv).1
  obtain ⟨_,ul,un,_,_⟩ := bud_info G a ub
  obtain ⟨_,vl,vn,_,_⟩ := bud_info G a vb
  obtain ⟨_,pl,pn,_,_,_⟩ := middle_info G a (mem_sdiff.mp pm).1
  let P : Finset V := {u,v,x,y}
  have g : Grow G J P := grow_add G ul ux (by simp)
    (grow_add G vl vy (by simp) (grow_seed G xr (grow_seed G yr .empty)))
  have p0 : p ∉ P := by
    have := pu.ne
    have := pv.ne
    simp [P];grind
  have pair : 2 ≤ inside G P p := by
    by_contra! bad
    exact uv (adjacent_unique G (by omega : inside G P p ≤ 1) (by simp [P]) (by simp [P]) pu pv)
  have small : P.card ≤ 5 := by
    have t := card_insert_le u ({v,x,y} : Finset V)
    have := card_insert_le v ({x,y} : Finset V)
    have := card_insert_le x ({y} : Finset V)
    unfold P
    rw [card_singleton] at this
    omega
  obtain ⟨w,hw,dw⟩ := a.fall P g (pair.trans (inside_card G P p)) small p pl p0 pair
  obtain ⟨wj,nw⟩ := mem_sdiff.mp hw
  have h1 := see_insert G w p P
  have h2 : inside G P w ≤ sees G w u + inside G {v,x,y} w := see_insert G w u _
  have h3 := see_insert G w v {x,y}
  obtain ⟨h4,h5⟩ := see_pair G w x y
  have wp := sees_le G w p
  have wu := sees_le G w u
  have wv := sees_le G w v
  have wx := sees_le G w x
  have wy := sees_le G w y
  have wr : w ∉ roots G J := by
    intro r
    obtain ⟨u0,x0⟩ := root_miss G a ub xr ux r (by intro e;apply nw;simp [P,e])
    obtain ⟨v0,y0⟩ := root_miss G a vb yr vy r (by intro e;apply nw;simp [P,e])
    have b : inside G J w = 5 := (mem_filter.mp r).2
    omega
  have six := higher G a wj wr
  have no : inside G J w = 7 → sees G w u + sees G w v + inside G {x,y} w ≤ 3 := by
    intro seven
    by_contra! bad
    have xy : x ≠ y := fun e => by have := h5 e;omega
    obtain ⟨k,l⟩ := keep xy
    exact no_heavy_square G a ux vy xr yr xy k l wj seven
      ((sees_one G).mp (by omega)) ((sees_one G).mp (by omega))
      ((sees_one G).mp (by omega)) ((sees_one G).mp (by omega))
  have pw : G.Adj p w := by
    apply SimpleGraph.Adj.symm
    apply (sees_one G).mp
    by_cases low : inside G J w = 6
    · by_contra! bad
      have miss : sees G w u + sees G w x ≤ 1 := by
        by_contra! t
        exact misses_parent G a wj low ub xr ux ((sees_one G).mp (by omega)) ((sees_one G).mp (by omega))
      have miss' : sees G w v + sees G w y ≤ 1 := by
        by_contra! t
        exact misses_parent G a wj low vb yr vy ((sees_one G).mp (by omega)) ((sees_one G).mp (by omega))
      omega
    by_cases se : inside G J w = 7
    · have := no se;omega
    omega
  by_cases both : sees G w u + sees G w v = 2
  · have u1 : G.Adj w u := (sees_one G).mp (by omega)
    have v1 : G.Adj w v := (sees_one G).mp (by omega)
    refine .inl ⟨w,nonroot_sponsor G wj wr ?_,pw,u1,v1⟩
    intro wl
    have lim : inside G J w ≤ 6 := (mem_filter.mp wl).2
    have low : inside G J w = 6 := by omega
    by_contra wd
    have rot := a.marks.rotate x xr u hu ux p pm w (mem_sdiff.mpr ⟨wj,wd⟩) low
      (misses_parent G a wj low ub xr ux u1) pu.symm u1.symm pw
    exact uv (rot.1 v hv pv.symm v1.symm).symm
  have miss : inside G J w = 6 → sees G w u + sees G w x ≤ 1 := by
    intro low
    by_contra! t
    exact misses_parent G a wj low ub xr ux ((sees_one G).mp (by omega)) ((sees_one G).mp (by omega))
  have miss' : inside G J w = 6 → sees G w v + sees G w y ≤ 1 := by
    intro low
    by_contra! t
    exact misses_parent G a wj low vb yr vy ((sees_one G).mp (by omega)) ((sees_one G).mp (by omega))
  have hit : (G.Adj w u ∧ G.Adj w y) ∨ (G.Adj w v ∧ G.Adj w x) := by
    simp only [← sees_one G]
    by_cases low : inside G J w = 6
    · have bound := ball_parent G (i := 0) a.thin (by decide) (show w ∈ lights G J from mem_filter.mpr ⟨wj,by omega⟩) wr
      have sub : ({x,y} : Finset V) ⊆ roots G J := insert_subset xr (singleton_subset_iff.mpr yr)
      have c := (inside_mono G sub w).trans bound
      have := miss low;have := miss' low;omega
    omega
  have diff : x ≠ y := by
    intro e
    have := h5 e
    have low : inside G J w = 6 := by omega
    rcases hit with h|h
    · exact misses_parent G a wj low ub xr ux h.1 (e.symm ▸ h.2)
    exact misses_parent G a wj low vb yr vy h.1 (e ▸ h.2)
  refine .inr ⟨diff,w,wj,pw,hit,?_⟩
  by_cases low : inside G J w = 6
  · left
    rcases hit with t|t
    · exact six_bud G wj low yr t.2
    exact six_bud G wj low xr t.2
  exact .inr ⟨by omega,(sees_one G).mp (by omega),(sees_one G).mp (by omega)⟩

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma clean_avoids {J D : Finset V} (a : HGeom G J D) {p w : V}
    (pc : p ∈ heavyClean G J D) (wj : w ∈ J) (pw : G.Adj p w) :
    w ∉ D ∧ inside G J w = 6 := by
  obtain ⟨pp,z⟩ := mem_filter.mp pc
  have pm := (mem_sdiff.mp (mem_filter.mp pp).1).1
  have nr : w ∉ roots G J := fun wr => no_inside G (middle_info G a pm).2.2.2.2.2 wr pw
  have free : w ∉ sponsors G J D := fun t => no_inside G z t pw
  have low := higher G a wj nr
  have high : inside G J w ≤ 6 := by
    by_contra bad
    exact free (nonroot_sponsor G wj nr (fun wl => (bad (mem_filter.mp wl).2).elim))
  exact ⟨fun wd => free (nonroot_sponsor G wj nr (fun _ => wd)),by omega⟩

lemma clean_pair {J D : Finset V} (a : HGeom G J D) {u x p w : V}
    (pc : p ∈ heavyClean G J D) (hu : u ∈ buds G J \ D)
    (xr : x ∈ roots G J) (ux : G.Adj u x) (pu : G.Adj p u)
    (wj : w ∈ J) (nw : w ≠ u) :
    sees G w u + sees G w p ≤ 1 ∧
    (inside G J w = 6 → G.Adj w x → sees G w u + sees G w p = 0) := by
  obtain ⟨pp,z⟩ := mem_filter.mp pc
  have pm := (mem_filter.mp pp).1
  have ub := (mem_sdiff.mp hu).1
  have a1 := sees_le G w u
  have b1 := sees_le G w p
  constructor
  · by_contra! bad
    have wu : G.Adj w u := (sees_one G).mp (by omega)
    have wp : G.Adj w p := (sees_one G).mp (by omega)
    obtain ⟨wd,dw⟩ := clean_avoids G a pc wj wp.symm
    obtain ⟨t,td,_,tp,_,info⟩ := (a.marks.rotate x xr u hu ux p pm w
      (mem_sdiff.mpr ⟨wj,wd⟩) dw (misses_parent G a wj dw ub xr ux wu)
      pu.symm wu.symm wp.symm).2
    have dt := (clean_avoids G a pc (a.marks.sub td) tp.symm).1
    exact dt td
  intro dw wx
  have z1 : sees G w u = 0 :=
    (sees_zero G).mpr (fun wu => misses_parent G a wj dw ub xr ux wu wx)
  rw [z1,zero_add]
  apply (sees_zero G).mpr
  intro wp
  have wd := (clean_avoids G a pc wj wp.symm).1
  have hw := mem_sdiff.mpr ⟨six_bud G wj dw xr wx,wd⟩
  rcases heavy_branch G a hu hw nw.symm xr xr ux wx pm pu wp.symm (fun ne => (ne rfl).elim) with q|q
  · obtain ⟨t,ts,pt,_⟩ := q
    exact no_inside G z ts pt
  exact q.1 rfl

set_option maxHeartbeats 1600000 in
lemma clean_independent {J D : Finset V} (a : HGeom G J D)
    {p q : V} (pc : p ∈ heavyClean G J D) (qc : q ∈ heavyClean G J D) : ¬ G.Adj p q := by
  intro pq
  have pp := (mem_filter.mp pc).1
  have qq := (mem_filter.mp qc).1
  obtain ⟨pm,t⟩ := mem_filter.mp pp
  obtain ⟨qm,s⟩ := mem_filter.mp qq
  obtain ⟨u,hu,pu⟩ := (inside_pos G).mp t
  obtain ⟨v,hv,qv⟩ := (inside_pos G).mp s
  have ru := retained_sub G J D hu
  have rv := retained_sub G J D hv
  have ub := (mem_sdiff.mp ru).1
  have vb := (mem_sdiff.mp rv).1
  obtain ⟨_,ul,_,_,x,xr,ux⟩ := bud_info G a ub
  obtain ⟨_,vl,_,_,y,yr,vy⟩ := bud_info G a vb
  obtain ⟨pj,pl,pn,pb,_,pmiss⟩ := middle_info G a (mem_sdiff.mp pm).1
  obtain ⟨qj,ql,qn,qb,_,qmiss⟩ := middle_info G a (mem_sdiff.mp qm).1
  let P : Finset V := {q,u,v,x,y}
  have g : Grow G J P := grow_add G ql qv (by simp) (grow_add G ul ux (by simp)
    (grow_add G vl vy (by simp) (grow_seed G xr (grow_seed G yr .empty))))
  have p0 : p ∉ P := by have := pq.ne;simp [P];grind
  have uq : u ≠ q := by grind
  have pair : 2 ≤ inside G P p := by
    by_contra! bad
    exact uq (adjacent_unique G (by omega : inside G P p ≤ 1) (by simp [P]) (by simp [P]) pu pq)
  have small : P.card ≤ 5 := by
    have := card_insert_le q ({u,v,x,y} : Finset V)
    have := card_insert_le u ({v,x,y} : Finset V)
    have := card_insert_le v ({x,y} : Finset V)
    have := card_insert_le x ({y} : Finset V)
    unfold P
    rw [card_singleton] at this
    omega
  obtain ⟨w,hw,dw⟩ := a.fall P g (pair.trans (inside_card G P p)) small p pl p0 pair
  obtain ⟨wj,nw⟩ := mem_sdiff.mp hw
  have h1 := see_insert G w p P
  have h2 : inside G P w ≤ sees G w q + inside G {u,v,x,y} w := see_insert G w q _
  have h3 := see_insert G w u {v,x,y}
  have h4 := see_insert G w v {x,y}
  obtain ⟨h5,h6⟩ := see_pair G w x y
  have wx := sees_le G w x
  have wy := sees_le G w y
  have wr : w ∉ roots G J := by
    intro r
    obtain ⟨u0,x0⟩ := root_miss G a ub xr ux r (by intro e;apply nw;simp [P,e])
    obtain ⟨v0,y0⟩ := root_miss G a vb yr vy r (by intro e;apply nw;simp [P,e])
    have wp := (sees_zero G).mpr (show ¬ G.Adj w p from fun t => no_inside G pmiss r t.symm)
    have wq := (sees_zero G).mpr (show ¬ G.Adj w q from fun t => no_inside G qmiss r t.symm)
    have b : inside G J w = 5 := (mem_filter.mp r).2
    omega
  have six := higher G a wj wr
  obtain ⟨a1,a2⟩ := clean_pair G a pc ru xr ux pu wj (by intro e;apply nw;simp [P,e])
  obtain ⟨b1,b2⟩ := clean_pair G a qc rv yr vy qv wj (by intro e;apply nw;simp [P,e])
  by_cases low : inside G J w = 6
  · have bound := ball_parent G (i := 0) a.thin (by decide)
      (show w ∈ lights G J from mem_filter.mpr ⟨wj,by omega⟩) wr
    have sub : ({x,y} : Finset V) ⊆ roots G J := insert_subset xr (singleton_subset_iff.mpr yr)
    have c := (inside_mono G sub w).trans bound
    by_cases t : sees G w x = 1
    · have := a2 low ((sees_one G).mp t);omega
    have := b2 low ((sees_one G).mp (by omega))
    omega
  have wq := (sees_zero G).mpr (show ¬ G.Adj w q from fun t => low (clean_avoids G a qc wj t.symm).2)
  have wp := (sees_zero G).mpr (show ¬ G.Adj w p from fun t => low (clean_avoids G a pc wj t.symm).2)
  have diff : x ≠ y := fun e => by have := h6 e;omega
  exact no_heavy_square G a ux vy xr yr diff hu hv wj (by omega)
    ((sees_one G).mp (by omega)) ((sees_one G).mp (by omega))
    ((sees_one G).mp (by omega)) ((sees_one G).mp (by omega))

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
structure BudOrder (J D : Finset V) (p : V) where
  key : V → ℕ
  inj : Function.Injective key
  parent : V → V
  rel : ∀ u ∈ links G (retained G J D) p, parent u ∈ roots G J ∧ G.Adj u (parent u)
  base : V
  mem : base ∈ links G (retained G J D) p
  least : ∀ u ∈ links G (retained G J D) p, key base ≤ key u

lemma bud_order [Fintype V] {J D : Finset V} (a : HGeom G J D)
    {p : V} (hp : p ∈ heavyTouch G J D) : Nonempty (BudOrder G J D p) := by
  let T := links G (retained G J D) p
  let key := fun x => (Fintype.equivFin V x).val
  have nx : T.Nonempty := card_pos.mp (by rw [link_card]; exact (mem_filter.mp hp).2)
  obtain ⟨x,xt,least⟩ := exists_min_image T key nx
  have choose : ∀ u, ∃ y, u ∈ T → y ∈ roots G J ∧ G.Adj u y := by
    intro u
    by_cases hu : u ∈ T
    · obtain ⟨_,_,_,_,r,rr,ur⟩ := bud_info G a
        (mem_sdiff.mp (retained_sub G J D (mem_filter.mp hu).1)).1
      exact ⟨r,fun _ => ⟨rr,ur⟩⟩
    exact ⟨u,fun t => (hu t).elim⟩
  exact ⟨⟨key,fun _ _ e => (Fintype.equivFin V).injective (Fin.ext e),
    fun u => (choose u).choose,fun u => (choose u).choose_spec,x,xt,least⟩⟩

namespace BudOrder
variable {G} {J D : Finset V} {p : V} (b : BudOrder G J D p)
abbrev remote (v : V) :=
  b.parent v ≠ b.parent b.base ∧
  ∀ u ∈ links G (retained G J D) p, b.parent u = b.parent v → b.key v ≤ b.key u

def fringe (q : V) := (links G (retained G J D) p).filter (fun v =>
  b.remote v ∧ ((G.Adj q b.base ∧ G.Adj q (b.parent v)) ∨
    (G.Adj q v ∧ G.Adj q (b.parent b.base))))

def spanRoots (w : V) := (links G (retained G J D) p).filter (fun v =>
  b.remote v ∧ G.Adj w (b.parent b.base) ∧ G.Adj w (b.parent v))

def later (w : V) :=
  let Y := links G (links G (retained G J D) p) w
  Y.filter (fun v => ∃ u ∈ Y, b.key u < b.key v)

lemma per_parent {u v : V}
    (hu : u ∈ links G (retained G J D) p) (hv : v ∈ links G (retained G J D) p)
    (a : b.remote u) (c : b.remote v) (e : b.parent u = b.parent v) : u = v :=
  b.inj (le_antisymm (a.2 v hv e.symm) (c.2 u hu e))

lemma earlier {v : V} (hv : v ∈ links G (retained G J D) p) (ne : v ≠ b.base) :
    (∃ u ∈ links G (retained G J D) p, b.key u < b.key v ∧ b.parent u = b.parent v) ∨
    (b.remote v ∧ b.key b.base < b.key v) := by
  have a := b.least v hv
  have diff : b.key v ≠ b.key b.base := fun e => ne (b.inj e)
  have low : b.key b.base < b.key v := by omega
  by_cases f : ∃ u ∈ links G (retained G J D) p, b.key u < b.key v ∧ b.parent u = b.parent v
  · exact .inl f
  exact .inr ⟨⟨fun e => f ⟨b.base,b.mem,low,e.symm⟩,fun u hu e =>
    le_of_not_gt fun c => f ⟨u,hu,c,e⟩⟩,low⟩

lemma later_sub (w : V) :
    b.later w ⊆ links G (links G (retained G J D) p) w := filter_subset _ _

lemma later_size (w : V) :
    (b.later w).card ≤ inside G (links G (retained G J D) p) w - 1 := by
  let Y := links G (links G (retained G J D) p) w
  have sub : b.later w ⊆ Y := b.later_sub w
  rw [← link_card]
  by_cases h : Y.Nonempty
  · obtain ⟨u,hu,t⟩ := exists_min_image Y b.key h
    have s : b.later w ⊆ Y.erase u := by
      intro v hv
      obtain ⟨x,hx,lt⟩ := (mem_filter.mp hv).2
      exact mem_erase.mpr ⟨fun e => (not_lt.mpr (t x hx)) (e ▸ lt),sub hv⟩
    have := card_le_card s
    rw [card_erase_of_mem hu] at this
    exact this
  have := card_le_card sub
  have c := not_nonempty_iff_eq_empty.mp h
  rw [c,card_empty] at this
  exact this.trans (Nat.zero_le _)

lemma span_size (w : V) :
    (b.spanRoots w).card ≤ inside G (roots G J) w - 1 := by
  by_cases empty : b.spanRoots w = ∅
  · rw [empty,card_empty];omega
  obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr empty
  have x : b.parent b.base ∈ links G (roots G J) w :=
    mem_filter.mpr ⟨(b.rel b.base b.mem).1,(mem_filter.mp hv).2.2.1⟩
  have sub : (b.spanRoots w).image b.parent ⊆ (links G (roots G J) w).erase (b.parent b.base) := by
    intro r hr
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
    obtain ⟨yt,ym,_,wy⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨ym.1,mem_filter.mpr ⟨(b.rel y yt).1,wy⟩⟩
  have inj : Set.InjOn b.parent (b.spanRoots w : Set V) := by
    intro u hu z hz e
    obtain ⟨ut,um,_⟩ := mem_filter.mp hu
    obtain ⟨zt,zm,_⟩ := mem_filter.mp hz
    exact b.per_parent ut zt um zm e
  have := card_le_card sub
  rw [card_image_of_injOn inj,card_erase_of_mem x,link_card] at this
  exact this

lemma fringe_one (a : HGeom G J D) {q : V} (qb : q ∈ buds G J)
    (miss : ¬ G.Adj q (b.parent b.base)) : (b.fringe q).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨ut,au,cu⟩ := mem_filter.mp hu
  obtain ⟨vt,av,cv⟩ := mem_filter.mp hv
  exact b.per_parent ut vt au av (adjacent_unique G (bud_parent G a.thin qb).2.2.le
    (b.rel u ut).1 (b.rel v vt).1 (cu.resolve_right (fun t => miss t.2)).2
    (cv.resolve_right (fun t => miss t.2)).2)

lemma fringe_size (a : HGeom G J D) {q : V} (qb : q ∈ buds G J) :
    (b.later q ∪ b.fringe q).card ≤ inside G (links G (retained G J D) p) q := by
  by_cases hit : G.Adj q (b.parent b.base)
  · rw [← link_card]
    apply card_le_card
    apply union_subset (b.later_sub _)
    intro u hu
    obtain ⟨ut,um,or⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨ut,(or.resolve_left ?_).1⟩
    exact fun t => um.1 (adjacent_unique G (bud_parent G a.thin qb).2.2.le
      (b.rel u ut).1 (b.rel _ b.mem).1 t.2 hit)
  by_cases empty : b.fringe q = ∅
  · rw [empty,union_empty];have := b.later_size q;omega
  obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr empty
  have qu := ((mem_filter.mp hu).2.2.resolve_right (fun t => hit t.2)).1
  have pos := (inside_pos G).mpr (show ∃ v ∈ links G (retained G J D) p, G.Adj q v from ⟨_,b.mem,qu⟩)
  have := b.later_size q
  have := b.fringe_one a qb hit
  have := card_union_le (b.later q) (b.fringe q)
  omega

end BudOrder
end
section
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
namespace BudOrder
variable {J D : Finset V} {p : V} (b : BudOrder G J D p)
lemma omitted_one (a : HGeom G J D) (hp : p ∈ heavyTouch G J D)
    {q : V} (qo : q ∈ omitted G J D) (pq : G.Adj p q) : (b.fringe q).card ≤ 1 := by
  obtain ⟨qb,qd⟩ := mem_sdiff.mp (omitted_sub G J D qo)
  by_cases hit : G.Adj q (b.parent b.base)
  · have adj : ∀ u ∈ b.fringe q, G.Adj q u := by
      intro u hu
      obtain ⟨ut,um,or⟩ := mem_filter.mp hu
      exact (or.resolve_left (fun t => um.1
        (adjacent_unique G (bud_parent G a.thin qb).2.2.le
          (b.rel u ut).1 (b.rel _ b.mem).1 t.2 hit))).1
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨vu,pv⟩ := mem_filter.mp (mem_filter.mp hv).1
    obtain ⟨ur,_⟩ := mem_filter.mp (mem_filter.mp hu).1
    obtain ⟨qj,_,_,dq,_⟩ := bud_info G a qb
    obtain ⟨vr,vd⟩ := mem_sdiff.mp (retained_sub G J D vu)
    obtain ⟨yr,vy⟩ := b.rel v (mem_filter.mp hv).1
    have rot := a.marks.rotate _ yr v (mem_sdiff.mpr ⟨vr,vd⟩) vy p (mem_filter.mp hp).1
      q (mem_sdiff.mpr ⟨qj,qd⟩) dq (misses_parent G a qj dq vr yr vy (adj _ hv))
      pv.symm (adj _ hv).symm pq
    exact rot.1 u (retained_sub G J D ur) (mem_filter.mp (mem_filter.mp hu).1).2.symm (adj _ hu).symm
  exact b.fringe_one a qb hit

def group (w : V) :=
  if w ∈ buds G J then b.later w ∪ b.fringe w else
  if inside G J w = 7 ∧ 2 ≤ inside G (roots G J) w ∧ 0 < (mainBuds G J D w).card
  then b.later w ∪ b.spanRoots w else b.later w

def extra (w : V) :=
  if w ∈ D ∧ (w ∈ buds G J ∨
      (inside G J w = 7 ∧ 0 < inside G (links G (retained G J D) p) w))
  then (links G (links G (omitted G J D) p) w).biUnion b.fringe else ∅

def tickets (w : V) := b.group w ∪ b.extra w

lemma later_paid (w : V) : b.later w ⊆ b.tickets w := by
  intro x hx
  refine mem_union.mpr (.inl ?_)
  unfold group
  split_ifs <;> first | exact hx | exact mem_union.mpr (.inl hx)

lemma extra_bound (a : HGeom G J D) (hp : p ∈ heavyTouch G J D) (w : V) :
    (b.extra w).card ≤ inside G (omitted G J D) w := by
  unfold extra
  split
  · let Q := links G (links G (omitted G J D) p) w
    have bound : ∀ q ∈ Q, (b.fringe q).card ≤ 1 :=
      fun _ h => b.omitted_one a hp (mem_filter.mp (mem_filter.mp h).1).1 (mem_filter.mp (mem_filter.mp h).1).2
    have t := ten_sum bound
    rw [mul_one,link_card] at t
    exact card_biUnion_le.trans (t.trans (inside_mono G (filter_subset _ _) _))
  rw [card_empty];omega

lemma rotate_extra (a : HGeom G J D) (hp : p ∈ heavyTouch G J D)
    {u q v : V} (ut : u ∈ links G (retained G J D) p)
    (qb : q ∈ buds G J) (qd : q ∉ D) (pq : G.Adj p q) (qu : G.Adj q u)
    (vf : v ∈ b.fringe q) :
    ∃ w ∈ links G (sponsors G J D) p, v ∈ b.tickets w := by
  obtain ⟨ur,pu⟩ := mem_filter.mp ut
  obtain ⟨x,ux⟩ := b.rel u ut
  obtain ⟨qj,_,_,dq,_⟩ := bud_info G a qb
  have hu := retained_sub G J D ur
  have rot := a.marks.rotate _ x u hu ux p (mem_filter.mp hp).1 q
    (mem_sdiff.mpr ⟨qj,qd⟩) dq (misses_parent G a qj dq (mem_sdiff.mp hu).1 x ux qu)
    pu.symm qu.symm pq
  obtain ⟨w,wd,_,wp,wq,kind⟩ := rot.2
  have qo : q ∈ omitted G J D := by
    by_contra no
    exact retained_independent G a (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨qb,qd⟩,no⟩) ur qu
  have ws : w ∈ sponsors G J D := by
    rcases kind with wb|⟨dw,_⟩
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_inter.mpr ⟨wd,wb⟩))))
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨a.marks.sub wd,fun l => by
      have t : inside G J w ≤ 6 := (mem_filter.mp l).2
      omega⟩))
  refine ⟨w,mem_filter.mpr ⟨ws,wp.symm⟩,mem_union.mpr (.inr ?_)⟩
  have c : w ∈ D ∧ (w ∈ buds G J ∨
      (inside G J w = 7 ∧ 0 < inside G (links G (retained G J D) p) w)) :=
    ⟨wd,kind.imp_right (fun t => ⟨t.1,(inside_pos G).mpr ⟨u,ut,t.2⟩⟩)⟩
  rw [extra,if_pos c]
  exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨qo,pq⟩,wq⟩,vf⟩

lemma tree_cover (a : HGeom G J D) (hp : p ∈ heavyTouch G J D)
    {v : V} (hv : v ∈ links G (retained G J D) p) (ne : v ≠ b.base) :
    ∃ w ∈ links G (sponsors G J D) p, v ∈ b.tickets w := by
  obtain ⟨u,ut,lo,kind⟩ : ∃ u ∈ links G (retained G J D) p, b.key u < b.key v ∧
      (b.parent u = b.parent v ∨ u = b.base ∧ b.remote v) := by
    rcases b.earlier hv ne with ⟨u,ut,lt,e⟩|⟨r,lt⟩
    · exact ⟨u,ut,lt,.inl e⟩
    exact ⟨b.base,b.mem,lt,.inr ⟨rfl,r⟩⟩
  obtain ⟨ur,pu⟩ := mem_filter.mp ut
  obtain ⟨vr,pv⟩ := mem_filter.mp hv
  obtain ⟨xr,ux⟩ := b.rel u ut
  obtain ⟨yr,vy⟩ := b.rel v hv
  have uv : u ≠ v := fun e => (ne_of_lt lo) (congrArg b.key e)
  rcases heavy_branch G a (retained_sub G J D ur) (retained_sub G J D vr) uv xr yr ux vy
      (mem_filter.mp hp).1 pu pv (fun _ => ⟨ur,vr⟩) with ⟨w,ws,pw,wu,wv⟩|⟨xy,w,wj,pw,adj,ty⟩
  · exact ⟨w,mem_filter.mpr ⟨ws,pw⟩,b.later_paid w (mem_filter.mpr
      ⟨mem_filter.mpr ⟨hv,wv⟩,u,mem_filter.mpr ⟨ut,wu⟩,lo⟩)⟩
  obtain ⟨e,rem⟩ := kind.resolve_left xy
  subst u
  rcases ty with wb|⟨dw,wx,wy⟩
  · have vf : v ∈ b.fringe w := mem_filter.mpr ⟨hv,rem,adj⟩
    by_cases wd : w ∈ D
    · have ws : w ∈ sponsors G J D :=
        mem_union.mpr (.inl (mem_union.mpr (.inl (mem_inter.mpr ⟨wd,wb⟩))))
      refine ⟨w,mem_filter.mpr ⟨ws,pw⟩,mem_union.mpr (.inl ?_)⟩
      rw [group,if_pos wb]
      exact mem_union.mpr (.inr vf)
    rcases adj with t|t
    · exact b.rotate_extra a hp ut wb wd pw t.1 vf
    exact b.rotate_extra a hp hv wb wd pw t.1 vf
  have nl : w ∉ lights G J := by
    intro l
    have t : inside G J w ≤ 6 := (mem_filter.mp l).2
    omega
  have wh := mem_sdiff.mpr ⟨wj,nl⟩
  have nb : w ∉ buds G J := fun t => nl (bud_parent G a.thin t).1
  have two : 2 ≤ inside G (roots G J) w := by
    by_contra! bad
    exact xy (adjacent_unique G (by omega) xr yr wx wy)
  have pos : 0 < (mainBuds G J D w).card := by
    apply card_pos.mpr
    rcases adj with t|t
    · exact ⟨_,retained_main G wh ur (mem_filter.mpr ⟨mem_filter.mpr
        ⟨(mem_sdiff.mp (retained_sub G J D ur)).1,t.1⟩,dw,two,_,xr,wx,ux⟩)⟩
    exact ⟨_,retained_main G wh vr (mem_filter.mpr ⟨mem_filter.mpr
      ⟨(mem_sdiff.mp (retained_sub G J D vr)).1,t.1⟩,dw,two,_,yr,wy,vy⟩)⟩
  refine ⟨w,mem_filter.mpr ⟨mem_union.mpr (.inr wh),pw⟩,mem_union.mpr (.inl ?_)⟩
  rw [group,if_neg nb,if_pos ⟨dw,two,pos⟩]
  exact mem_union.mpr (.inr (mem_filter.mpr ⟨hv,rem,wx,wy⟩))

end BudOrder
lemma retained_card {J D : Finset V} {w : V} (wh : w ∈ J \ lights G J) :
    inside G (retained G J D) w ≤ (mainBuds G J D w).card + (otherBuds G J w).card := by
  have sub : links G (retained G J D) w ⊆ mainBuds G J D w ∪ otherBuds G J w := by
    intro u hu
    obtain ⟨ur,wu⟩ := mem_filter.mp hu
    by_cases ue : u ∈ paidBuds G J w
    · exact mem_union.mpr (.inl (retained_main G wh ur ue))
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨(mem_sdiff.mp (retained_sub G J D ur)).1,wu⟩,ue⟩))
  rw [← link_card]
  exact (card_le_card sub).trans (card_union_le _ _)

namespace BudOrder
variable {J D : Finset V} {p : V} (b : BudOrder G J D p)
set_option maxHeartbeats 700000 in
lemma ticket_size (a : HGeom G J D) (hp : p ∈ heavyTouch G J D)
    {w : V} (ws : w ∈ sponsors G J D) : (b.tickets w).card ≤ allowance G J D w := by
  let T := links G (retained G J D) p
  have wj : w ∈ J := by
    rcases mem_union.mp ws with t|t
    · rcases mem_union.mp t with z|z <;> exact a.marks.sub (mem_inter.mp z).1
    exact (mem_sdiff.mp t).1
  have tr : T ⊆ retained G J D := filter_subset _ _
  have total : inside G T w + inside G (omitted G J D) w ≤ inside G (buds G J) w := by
    have e := inside_split G (omitted_sub G J D) w
    have c := inside_mono G (show buds G J \ D ⊆ buds G J from sdiff_subset) w
    have d := inside_mono G tr w
    unfold retained at d
    omega
  have base : (b.later w).card ≤ inside G T w - 1 := b.later_size w
  have extra : (b.extra w).card ≤ inside G (omitted G J D) w := b.extra_bound a hp w
  have sum : (b.tickets w).card ≤ (b.group w).card + (b.extra w).card := card_union_le _ _
  have zero : (b.extra w).card ≠ 0 → w ∈ D ∧ (w ∈ buds G J ∨
      (inside G J w = 7 ∧ 0 < inside G T w)) := by
    intro nz
    by_contra bad
    exact nz (by rw [BudOrder.extra,if_neg bad,card_empty])
  by_cases wb : w ∈ buds G J
  · rw [allowance,if_pos wb]
    have u : (b.group w).card ≤ inside G T w := by
      rw [group,if_pos wb]
      exact b.fringe_size a wb
    omega
  rw [allowance,if_neg wb]
  have ext : (b.extra w).card ≠ 0 → w ∈ D ∧ 0 < inside G T w :=
    fun z => ⟨(zero z).1,((zero z).2.resolve_left wb).2⟩
  by_cases costly : inside G J w = 7 ∧ 2 ≤ inside G (roots G J) w
  · rw [if_pos costly]
    have wh : w ∈ J \ lights G J := by
      refine mem_sdiff.mpr ⟨wj,fun wl => ?_⟩
      have lim : inside G J w ≤ 6 := (mem_filter.mp wl).2
      omega
    have low := costly.2
    have slots := buds_slots G J D w
    have le := (inside_mono G tr w).trans (retained_card (D := D) wh)
    have covered : (b.later w).card + (b.extra w).card ≤
        ((mainBuds G J D w).card + (otherBuds G J w).card +
         (if w ∈ D then 1 else 0)*((rejected G J D w).card+(markedBuds G J D w).card))-1 := by
      by_cases no : (b.extra w).card = 0
      · omega
      obtain ⟨wd,pos⟩ := ext no
      rw [if_pos wd];omega
    unfold heavyLinks
    rw [group,if_neg wb] at sum
    by_cases empty : (mainBuds G J D w).card = 0
    · rw [if_pos empty]
      rw [if_neg (by omega : ¬ (inside G J w = 7 ∧ 2 ≤ inside G (roots G J) w ∧
        0 < (mainBuds G J D w).card))] at sum
      omega
    rw [if_neg empty]
    have c := card_union_le (b.later w) (b.spanRoots w)
    have d := b.span_size w
    rw [if_pos ⟨costly.1,costly.2,Nat.pos_of_ne_zero empty⟩] at sum
    omega
  rw [if_neg costly]
  rw [group,if_neg wb,if_neg (fun z => costly ⟨z.1,z.2.1⟩)] at sum
  by_cases no : (b.extra w).card = 0
  · omega
  have := ext no
  omega

end BudOrder
lemma heavy_tree [Fintype V] {J D : Finset V} (a : HGeom G J D)
    {p : V} (hp : p ∈ heavyTouch G J D) :
    inside G (retained G J D) p ≤ 1 + ∑ w ∈ sponsors G J D,
      (if G.Adj w p then 1 else 0)*allowance G J D w := by
  obtain ⟨b⟩ := bud_order G a hp
  let S := (sponsors G J D).filter (fun w => G.Adj w p)
  let T := links G (retained G J D) p
  have sub : T.erase b.base ⊆ S.biUnion b.tickets := by
    intro v hv
    obtain ⟨ne,vt⟩ := mem_erase.mp hv
    obtain ⟨w,hw,t⟩ := b.tree_cover a hp vt ne
    obtain ⟨ws,pw⟩ := mem_filter.mp hw
    exact mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨ws,pw.symm⟩,t⟩
  have cost := ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum (s := S)
    (fun _ hw => b.ticket_size a hp (mem_filter.mp hw).1))
  rw [card_erase_of_mem b.mem,link_card] at cost
  unfold S at cost
  rw [sum_filter] at cost
  simp only [ite_mul,one_mul,zero_mul]
  omega

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
def contactBill (J D : Finset V) (w : V) :=
  inside G (heavyTouch G J D) w * (9 + 11*allowance G J D w)
def fullBill (J D : Finset V) (w : V) :=
  contactBill G J D w + 11*inside G (retained G J D) w

lemma touch_sub (J D : Finset V) : heavyTouch G J D ⊆ heavyMiddle G J \ D :=
  filter_subset _ _

lemma retain_buds (J D : Finset V) : retained G J D ⊆ buds G J :=
  Subset.trans (retained_sub G J D) sdiff_subset

lemma sponsor_disjoint {J D : Finset V} (a : HGeom G J D) :
    Disjoint (D ∩ buds G J) (D ∩ heavyMiddle G J) ∧
    Disjoint ((D ∩ buds G J) ∪ (D ∩ heavyMiddle G J)) (J \ lights G J) := by
  constructor
  · exact disjoint_left.mpr fun _ x y => (middle_info G a (mem_inter.mp y).2).2.2.2.1 (mem_inter.mp x).2
  apply disjoint_left.mpr
  intro x hx hh
  apply (mem_sdiff.mp hh).2
  rcases mem_union.mp hx with k|k
  · exact (bud_info G a (mem_inter.mp k).2).2.1
  exact (mem_inter.mp (mem_inter.mp k).2).2

lemma sponsor_degree {J D : Finset V} (a : HGeom G J D) (x : V) :
    inside G J x = inside G (roots G J) x + inside G (retained G J D) x +
      inside G (omitted G J D) x + inside G (heavyMiddle G J \ D) x + inside G (sponsors G J D) x := by
  have b := heavySplit G J x
  have l := inside_split G (show D ∩ buds G J ⊆ buds G J from inter_subset_right) x
  have m := inside_split G (show D ∩ heavyMiddle G J ⊆ heavyMiddle G J from inter_subset_right) x
  rw [show buds G J \ (D ∩ buds G J) = buds G J \ D by ext;simp] at l
  rw [show heavyMiddle G J \ (D ∩ heavyMiddle G J) = heavyMiddle G J \ D by ext;simp] at m
  have r := inside_split G (omitted_sub G J D) x
  have s := across_union G (sponsor_disjoint G a).2 {x}
  rw [across_union G (sponsor_disjoint G a).1] at s
  simp only [across,sum_singleton] at s
  unfold retained sponsors
  omega

lemma clean_bounds [Fintype V] {J D : Finset V} (a : HGeom G J D) :
    let P := heavyTouch G J D
    let Z := heavyClean G J D
    let M := heavyMiddle G J \ D
    5*Z.card ≤ across G Z (omitted G J D) + 6*(M.card-P.card) + 4*(P.card-Z.card) := by
  intro P Z M
  let K := retained G J D
  let O := omitted G J D
  let S := sponsors G J D
  have zp : Z ⊆ P := filter_subset _ _
  have pm : P ⊆ M := touch_sub G J D
  have zm := Subset.trans zp pm
  have high : ∀ x ∈ Z, inside G O x + inside G M x = 5 := by
    intro x hx
    obtain ⟨xp,avoid⟩ := mem_filter.mp hx
    obtain ⟨_,_,_,_,dx,miss⟩ := middle_info G a (mem_sdiff.mp (pm xp)).1
    have u := heavy_tree a xp
    have c : ∀ w ∈ S, (if G.Adj w x then 1 else 0)*allowance G J D w = 0 := by
      intro w hw
      rw [if_neg (fun t => no_inside G avoid hw t.symm),zero_mul]
    rw [sum_congr rfl c,sum_const_zero] at u
    have t : 0 < inside G (retained G J D) x := (mem_filter.mp xp).2
    have b := sponsor_degree G a x
    unfold O M
    omega
  have four : ∀ x ∈ P \ Z, inside G Z x ≤ 4 := by
    intro x hx
    obtain ⟨xp,nz⟩ := mem_sdiff.mp hx
    have t : 0 < inside G (retained G J D) x := (mem_filter.mp xp).2
    have n : inside G (sponsors G J D) x ≠ 0 := fun e => nz (mem_filter.mpr ⟨xp,e⟩)
    have dx := (middle_info G a (mem_sdiff.mp (pm xp)).1).2.2.2.2.1
    have b := sponsor_degree G a x
    have u : inside G Z x ≤ inside G (heavyMiddle G J \ D) x := inside_mono G zm x
    omega
  have six : ∀ x ∈ M \ P, inside G Z x ≤ 6 := by
    intro x hx
    have dx := (middle_info G a (mem_sdiff.mp (mem_sdiff.mp hx).1).1).2.2.2.2.1
    have s : Z ⊆ J := fun _ hz => (middle_info G a (mem_sdiff.mp (zm hz)).1).1
    exact (inside_mono G s x).trans dx.le
  have none : ∀ x ∈ Z, inside G Z x = 0 := by
    intro x hx
    apply Nat.eq_zero_of_not_pos
    intro t
    obtain ⟨y,hy,xy⟩ := (inside_pos G).mp t
    exact clean_independent G a hx hy xy
  have zero : across G Z Z = Z.card*0 := ten_uniform none
  have total := ten_uniform high
  rw [sum_add_distrib] at total
  change across G Z O + across G Z M = _ at total
  rw [across_diff G pm,across_diff G zp,across_sym G Z (P \ Z),across_sym G Z (M \ P)] at total
  have c : across G (P \ Z) Z ≤ (P \ Z).card*4 := ten_sum four
  have d : across G (M \ P) Z ≤ (M \ P).card*6 := ten_sum six
  rw [card_sdiff_of_subset zp] at c
  rw [card_sdiff_of_subset pm] at d
  change 5*Z.card ≤ across G Z O + _ + _
  omega

lemma contact_count [Fintype V] {J D : Finset V} (a : HGeom G J D) :
    let P := heavyTouch G J D
    let Z := heavyClean G J D
    let K := retained G J D
    let S := sponsors G J D
    11*across G P K + 9*(P.card-Z.card) ≤ 11*P.card + ∑ w ∈ S, contactBill G J D w := by
  intro P Z K S
  have zp : Z ⊆ P := filter_subset _ _
  have one : ∀ p ∈ P \ Z, 1 ≤ inside G S p := by
    intro p hp
    obtain ⟨pp,nz⟩ := mem_sdiff.mp hp
    exact Nat.pos_of_ne_zero (fun z => nz (mem_filter.mpr ⟨pp,z⟩))
  have t := sum_le_sum one
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset zp] at t
  have bound := t.trans (nat_sum_sub (inside G S) (show P \ Z ⊆ P from sdiff_subset))
  change P.card - Z.card ≤ across G P S at bound
  rw [across_sym] at bound
  have tree := sum_le_sum (s := P) (fun p hp => heavy_tree a hp)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_comm (s := P) (t := sponsors G J D)] at tree
  simp only [← sum_mul] at tree
  change across G P K ≤ P.card + ∑ w ∈ S, inside G P w * allowance G J D w at tree
  have c : ∀ w ∈ S, contactBill G J D w = 9*inside G P w + 11*(inside G P w * allowance G J D w) := by
    intro w _
    unfold contactBill P
    rw [Nat.mul_add,Nat.mul_comm _ 9,← Nat.mul_assoc,Nat.mul_comm _ 11,Nat.mul_assoc]
  rw [sum_congr rfl c,sum_add_distrib,← mul_sum,← mul_sum]
  unfold across at bound
  omega

lemma leaf_load {J D : Finset V} (a : HGeom G J D) :
    let K := retained G J D
    let O := omitted G J D
    let I := D ∩ buds G J
    let P := heavyTouch G J D
    5*K.card = across G P K + across G O K + across G I K +
      across G (D ∩ heavyMiddle G J) K + across G (J \ lights G J) K := by
  intro K O I P
  have load : ∀ x ∈ K, inside G O x + inside G (heavyMiddle G J \ D) x +
      inside G (sponsors G J D) x = 5 := by
    intro x hx
    have xb := retain_buds G J D hx
    have dx := (bud_info G a xb).2.2.2.1
    have one := (bud_parent G a.thin xb).2.2
    have z : inside G (retained G J D) x = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro t
      obtain ⟨y,hy,xy⟩ := (inside_pos G).mp t
      exact retained_independent G a hx hy xy
    have := sponsor_degree G a x
    unfold O
    omega
  have b := ten_uniform load
  rw [sum_add_distrib,sum_add_distrib] at b
  change across G K O + across G K (heavyMiddle G J \ D) +
    across G K (sponsors G J D) = K.card*5 at b
  unfold sponsors at b
  rw [across_union G (sponsor_disjoint G a).2,across_union G (sponsor_disjoint G a).1,
    across_sym G K O,across_sym G K (heavyMiddle G J \ D),across_sym G K (D ∩ buds G J),
    across_sym G K (D ∩ heavyMiddle G J),across_sym G K (J \ lights G J),
    ← touches_sum G (heavyMiddle G J \ D) K] at b
  unfold P I heavyTouch K
  unfold K at b
  omega

set_option maxHeartbeats 700000 in
lemma traffic [Fintype V] {J D : Finset V} (a : HGeom G J D) :
    55*(retained G J D).card ≤ 6*(heavyMiddle G J \ D).card +
      across G (omitted G J D) (heavyClean G J D) +
      11*across G (omitted G J D) (retained G J D) +
      11*across G (D ∩ buds G J) (retained G J D) +
      (∑ w ∈ D ∩ buds G J, contactBill G J D w) +
      (∑ w ∈ D ∩ heavyMiddle G J, fullBill G J D w) +
      ∑ w ∈ J \ lights G J, fullBill G J D w := by
  have e := clean_bounds G a
  have f := contact_count G a
  have b := leaf_load G a
  dsimp only at e f b
  rw [across_sym G (heavyClean G J D)] at e
  unfold sponsors at f
  rw [sum_union (sponsor_disjoint G a).2,sum_union (sponsor_disjoint G a).1] at f
  have zp := card_le_card (show heavyClean G J D ⊆ heavyTouch G J D from filter_subset _ _)
  have pm := card_le_card (touch_sub G J D)
  unfold fullBill
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
  unfold across at b e f ⊢
  omega

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
def extraBill (J D : Finset V) (w : V) :=
  let a := (mainBuds G J D w).card
  let b := (rejected G J D w).card
  let c := (markedBuds G J D w).card
  59*b + 10*(a*b) + 11*(a*c) + 17*c

lemma p_slots (J D : Finset V) (w : V) :
    inside G (heavyTouch G J D) w ≤ inside G (heavyMiddle G J) w :=
  inside_mono G (Subset.trans (touch_sub G J D) sdiff_subset) w

lemma plain_limit {J D : Finset V} {w : V} {c : ℕ}
    (cap : inside G (buds G J) w + inside G (heavyMiddle G J) w ≤ c)
    (e : allowance G J D w = inside G (buds G J) w - 1) :
    fullBill G J D w ≤ plainBill c (inside G (buds G J) w) := by
  have r := inside_mono G (retain_buds G J D) w
  have b := p_slots G J D w
  unfold fullBill contactBill plainBill
  rw [e,Nat.add_comm]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega))

lemma middle_bill {J D : Finset V} (a : HGeom G J D)
    {w : V} (wm : w ∈ heavyMiddle G J) : fullBill G J D w ≤ 128 := by
  obtain ⟨_,_,_,wb,dw,_⟩ := middle_info G a wm
  have s := heavySplit G J w
  have e : allowance G J D w = inside G (buds G J) w - 1 := by
    rw [allowance,if_neg wb,if_neg (by omega :
      ¬ (inside G J w = 7 ∧ 2 ≤ inside G (roots G J) w))]
  apply (plain_limit G (c := 6) (by omega) e).trans
  exact (plain_table (by decide : 6 ≤ 8) (by omega)).1 rfl

lemma heavy_fee {J D : Finset V} (a : HGeom G J D)
    {w : V} (wh : w ∈ J \ lights G J) :
    fullBill G J D w + extraBill G J D w ≤ heavyAlloc G J D w := by
  obtain ⟨wj,nl⟩ := mem_sdiff.mp wh
  have wb : w ∉ buds G J := fun t => nl (bud_parent G a.thin t).1
  by_cases active : inside G J w = 7 ∧ 2 ≤ inside G (roots G J) w
  · have slots := a.slots w wj active.1
    have c := buds_slots G J D w
    have t := p_slots G J D w
    have pos := retained_card (D := D) (mem_sdiff.mpr ⟨wj,nl⟩)
    have u : inside G (heavyTouch G J D) w ≤ heavySlots (inside G (roots G J) w) -
        (mainBuds G J D w).card - (rejected G J D w).card -
        (markedBuds G J D w).card - (otherBuds G J w).card := by omega
    have ct := Nat.mul_le_mul_right (9 + 11*allowance G J D w) u
    rw [heavyAlloc,if_pos active]
    unfold fullBill contactBill extraBill heavyBill
    dsimp only
    rw [allowance,if_neg wb,if_pos active] at ct ⊢
    simp only [Nat.mul_assoc] at ct ⊢
    omega
  have empty : paidBuds G J w = ∅ := by
    ext x
    simp only [paidBuds,mem_filter,notMem_empty,iff_false]
    exact fun z => active ⟨z.2.1,z.2.2.1⟩
  have zero : extraBill G J D w = 0 := by
    simp [extraBill,rejected,markedBuds,empty]
  rw [zero,add_zero,heavyAlloc,if_neg active]
  have s := heavySplit G J w
  exact plain_limit G (by omega) (by rw [allowance,if_neg wb,if_neg active])

lemma leaf_slots {J D : Finset V} (a : HGeom G J D)
    {w : V} (wb : w ∈ buds G J) (high : 0 < inside G (J \ lights G J) w) :
    inside G (buds G J) w + inside G (heavyMiddle G J) w ≤ 4 := by
  have d := (bud_info G a wb).2.2.2.1
  have t := (bud_parent G a.thin wb).2.2
  have s := heavySplit G J w
  omega

lemma leaf_bill {J D : Finset V} (a : HGeom G J D)
    {w : V} (wb : w ∈ buds G J) :
    contactBill G J D w ≤ 45 + (if 0 < inside G (buds G J) w then 17 else 0) := by
  have d := (bud_info G a wb).2.2.2.1
  have t := (bud_parent G a.thin wb).2.2
  have s := heavySplit G J w
  have l := p_slots G J D w
  rw [contactBill,allowance,if_pos wb]
  by_cases pos : 0 < inside G (buds G J) w
  · rw [if_pos pos]
    obtain ⟨y,yb,wy⟩ := (inside_pos G).mp pos
    obtain ⟨z,zh,zw,_⟩ := bud_witness G a wb yb wy
    have u := leaf_slots G a wb ((inside_pos G).mpr ⟨z,zh,(mem_filter.mp (mem_filter.mp zw).1).2.symm⟩)
    rcases (show inside G (buds G J) w = 1 ∨ inside G (buds G J) w = 2 ∨
        inside G (buds G J) w = 3 ∨ inside G (buds G J) w = 4 by omega)
      with e|e|e|e <;> rw [e] <;> omega
  rw [if_neg pos,show inside G (buds G J) w = 0 by omega]
  omega

lemma omitted_slots {J D : Finset V} (a : HGeom G J D) :
    across G (omitted G J D) (heavyClean G J D) + across G (omitted G J D) (retained G J D) ≤
      (omitted G J D).card*4 := by
  unfold across
  rw [← sum_add_distrib]
  apply ten_sum
  intro x hx
  have xb := (mem_sdiff.mp (omitted_sub G J D hx)).1
  obtain ⟨w,wh,t⟩ := mem_biUnion.mp hx
  have xe := (mem_sdiff.mp (mem_sdiff.mp t).1).1
  have wx : G.Adj w x := (mem_filter.mp (mem_filter.mp xe).1).2
  have := leaf_slots G a xb ((inside_pos G).mpr ⟨w,wh,wx.symm⟩)
  have := inside_mono G (retain_buds G J D) x
  have := inside_mono G (show heavyClean G J D ⊆ heavyTouch G J D from filter_subset _ _) x
  have := p_slots G J D x
  omega

lemma charge_across {K T F : Finset V} (A B : V → Finset V)
    (cover : ∀ x ∈ K, ∀ y ∈ T, G.Adj x y → ∃ w ∈ F, x ∈ A w ∧ y ∈ B w) :
    across G T K ≤ ∑ w ∈ F, (A w).card*(B w).card := by
  have step : ∀ x ∈ K, inside G T x ≤
      ∑ w ∈ F, (if x ∈ A w then 1 else 0)*(B w).card := by
    intro x hx
    have sub : links G T x ⊆ (F.filter (fun w => x ∈ A w)).biUnion B := by
      intro y hy
      obtain ⟨yt,xy⟩ := mem_filter.mp hy
      obtain ⟨w,hw,xw,yw⟩ := cover x hx y yt xy
      exact mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨hw,xw⟩,yw⟩
    have d := (card_le_card sub).trans card_biUnion_le
    rw [link_card,sum_filter] at d
    simp only [ite_mul,one_mul,zero_mul]
    exact d
  have c := sum_le_sum step
  rw [sum_comm (s := K) (t := F)] at c
  simp only [← sum_mul,sum_boole,Nat.cast_id] at c
  rw [across_sym]
  apply c.trans
  apply sum_le_sum
  intro w _
  exact Nat.mul_le_mul_right _ (card_le_card (fun _ h => (mem_filter.mp h).2))

lemma marked_edges {J D : Finset V} (a : HGeom G J D) :
    across G (D ∩ buds G J) (retained G J D) ≤
      ∑ w ∈ J \ lights G J, (mainBuds G J D w).card*(markedBuds G J D w).card := by
  apply charge_across
  intro x hx y hy xy
  obtain ⟨yd,yb⟩ := mem_inter.mp hy
  obtain ⟨w,wh,xw,yw⟩ := bud_witness G a (retain_buds G J D hx) yb xy
  exact ⟨w,wh,retained_main G wh hx xw,mem_inter.mpr ⟨yw,yd⟩⟩

lemma omitted_edges {J D : Finset V} (a : HGeom G J D) :
    across G (omitted G J D) (retained G J D) ≤
      ∑ w ∈ J \ lights G J, (mainBuds G J D w).card*(rejected G J D w).card := by
  apply charge_across
  intro x hx y hy xy
  obtain ⟨yb,yd⟩ := mem_sdiff.mp (omitted_sub G J D hy)
  have xb := retain_buds G J D hx
  obtain ⟨w,wh,xw,yw⟩ := bud_witness G a xb yb xy
  have xm := retained_main G wh hx xw
  refine ⟨w,wh,xm,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨yw,yd⟩,?_⟩⟩
  intro ym
  obtain ⟨r,rr,xr,yr⟩ := (class_choice G J D w).2.2 x xm y ym
  exact (a.path x xb y yb xy r rr r rr xr yr).1 rfl

lemma marked_active {J D : Finset V} (a : HGeom G J D) :
    (touches G (D ∩ buds G J) (buds G J)).card ≤
      ∑ w ∈ J \ lights G J, (markedBuds G J D w).card := by
  apply le_trans (b := ((J \ lights G J).biUnion (markedBuds G J D)).card) _ card_biUnion_le
  apply card_le_card
  intro x hx
  obtain ⟨xm,pos⟩ := mem_filter.mp hx
  obtain ⟨xd,xb⟩ := mem_inter.mp xm
  obtain ⟨y,yb,xy⟩ := (inside_pos G).mp pos
  obtain ⟨w,wh,xw,_⟩ := bud_witness G a xb yb xy
  exact mem_biUnion.mpr ⟨w,wh,mem_inter.mpr ⟨xw,xd⟩⟩

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma active_bill {J D : Finset V} (a : HGeom G J D) :
    (∑ w ∈ D ∩ buds G J, contactBill G J D w) ≤
      (D ∩ buds G J).card*45 + 17*(∑ w ∈ J \ lights G J, (markedBuds G J D w).card) := by
  have step : ∀ w ∈ D ∩ buds G J, contactBill G J D w ≤
      45 + 17*(if 0 < inside G (buds G J) w then 1 else 0) := by
    intro w hw
    have e := leaf_bill G a (mem_inter.mp hw).2
    split <;> rename_i t
    · rw [if_pos t] at e;exact e
    rw [if_neg t] at e;exact e
  have e := sum_le_sum step
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,sum_boole,Nat.cast_id] at e
  exact e.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (marked_active G a)) _)

set_option maxHeartbeats 1000000 in
lemma payment [Fintype V] {J D : Finset V} (a : HGeom G J D) :
    55*(buds G J).card ≤ 6*(heavyMiddle G J).card + 100*(D ∩ buds G J).card +
      122*(D ∩ heavyMiddle G J).card + ∑ w ∈ J \ lights G J, heavyAlloc G J D w := by
  have h1 := traffic G a
  have h2 := active_bill G a
  have h3 : (∑ w ∈ D ∩ heavyMiddle G J, fullBill G J D w) ≤
      (D ∩ heavyMiddle G J).card*128 :=
    ten_sum fun _ hw => middle_bill G a (mem_inter.mp hw).2
  have h4 := sum_le_sum (s := J \ lights G J) (fun _ hw => heavy_fee (D := D) G a hw)
  unfold extraBill at h4
  dsimp only at h4
  simp only [sum_add_distrib,← mul_sum] at h4
  have h5 := omitted_edges G a
  have h6 := marked_edges G a
  have h7 := omitted_slots G a
  have h8 : (omitted G J D).card ≤ ∑ w ∈ J \ lights G J, (rejected G J D w).card :=
    card_biUnion_le
  have u := card_sdiff_add_card_inter (buds G J) D
  have v := card_sdiff_add_card_inter (heavyMiddle G J) D
  rw [inter_comm] at u v
  have z : (retained G J D).card = (buds G J \ D).card - (omitted G J D).card :=
    card_sdiff_of_subset (omitted_sub G J D)
  have le := card_le_card (omitted_sub G J D)
  omega

theorem ten_heavy [Fintype V] (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A J D : Finset V} {gap : ℕ} {v : V} (p : MinPivot G X v)
    (d : ThreeLimit G J X A gap) (jc : 5 ≤ J.card) (deg : ∀ x ∈ J, 5 ≤ inside G J x)
    (je : twice G J + 10*A.card = twice G A + 10*J.card)
    (cap : J.card ≤ 45) (k : twice G J+2 = 6*J.card)
    (someHeavy : (J \ lights G J).Nonempty) (m : HeavyMarks G J D) : False :=
  heavy_end G h n hn p d jc deg cap k someHeavy m
    (payment G (heavy_geom G h n hn p d jc deg je k m))

end
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem zero_gap (h : Eight G) (n : 16 ≤ Fintype.card V)
    (upper : Fintype.card V ≤ 85)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {X A U B : Finset V} {v : V} (p : FirstPivot G X v)
    (l : Layers G A U B) :
    X.card = A.card ∧ cut G X = cut G A ∧
      (twice G A + 12 = 6*A.card ∨
      (Fintype.card V + 1 = 2*A.card ∧ twice G A + 10 = 6*A.card)) := by
  obtain ⟨gap,height,_⟩ := gap_exists G h hn p l.max₀ l.order
  obtain ⟨bal,lim,_⟩ := adjusted_size G h n upper hn p l height
  have z : twice G A + 14 > 6*A.card + 4*gap := by
    by_contra! large
    obtain ⟨J,D,d,jc,cap,deg,je,k,heavy,marks⟩ := positive_deficit G h n upper hn p l height large
    exact ten_heavy G h n hn p.1 d (by omega) deg je cap k heavy marks
  have ord := l.order
  have a := degree_count G h A
  have b := degree_count G h Aᶜ
  have c := weak_cap G Aᶜ l.weak (by rw [card_compl];omega)
  rw [cut_symm,card_compl] at b
  rw [card_compl] at c
  obtain ⟨w,hw⟩ := twice_even G A
  omega

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
structure SmallCycleData (L F : Finset V) : Prop where
  lower : 10 ≤ L.card
  upper : L.card ≤ 45
  few : F.card ≤ 2
  reg : ∀ x ∈ L, inside G L x + inside G F x = 6
  cap : ∀ w ∈ F, inside G L w ≤ 7 ∨ F.card = 1 ∧ inside G L w ≤ 8
  load : across G L F ≤ 14
  triangle : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, G.Adj x y → G.Adj y z → ¬ G.Adj z x
  square : ∀ x ∈ L, ∀ y ∈ L, ∀ u ∈ L, ∀ v ∈ L,
    G.Adj x y → G.Adj y u → G.Adj u v → G.Adj v x → x ≠ u → y ≠ v →
    ∃ w ∈ F, G.Adj w x ∧ G.Adj w y
  pent : ∀ x ∈ L, ∀ y ∈ L, ∀ u ∈ L, ∀ v ∈ L, ∀ z ∈ L,
    inside G F x = 0 → inside G F y = 0 →
    G.Adj x y → G.Adj y u → G.Adj u z → G.Adj z v → ¬ G.Adj v x

structure CycleData (L F : Finset V) : Prop where
  triangle : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, G.Adj x y → G.Adj y z → ¬ G.Adj z x
  dense : ∀ S ⊆ L, 4 ≤ S.card → S.card ≤ 5 → 2*S.card ≤ twice G S →
    (∃ w ∈ F, 4 ≤ inside G S w) ∨ ∃ w ∈ L, 3 ≤ inside G S w

lemma avoid_edge {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {L F : Finset V} (c : CycleData G L F)
    {w x y : V} (wl : w ∈ L) (xl : x ∈ L) (yl : y ∈ L) (xy : G.Adj x y) :
    sees G w x + sees G w y ≤ 1 := by
  have := sees_le G w x
  have := sees_le G w y
  by_contra! bad
  exact c.triangle w wl x xl y yl ((sees_one G).mp (by omega)) xy
    ((sees_one G).mp (by omega)).symm

lemma cycle_square {L F : Finset V} (c : CycleData G L F)
    {x y u v : V} (xl : x ∈ L) (yl : y ∈ L) (ul : u ∈ L) (vl : v ∈ L)
    (xy : G.Adj x y) (yu : G.Adj y u) (uv : G.Adj u v) (vx : G.Adj v x)
    (xu : x ≠ u) (yv : y ≠ v) : ∃ w ∈ F, G.Adj w x ∧ G.Adj w y := by
  let S : Finset V := {x,y,u,v}
  have sub : S ⊆ L := insert_subset xl (insert_subset yl (insert_subset ul (singleton_subset_iff.mpr vl)))
  have size : S.card = 4 := by simp [S,xy.ne,xu,vx.ne.symm,yu.ne,yv,uv.ne]
  have d : 2*S.card ≤ twice G S := by
    rw [size]
    simp [-sum_boole,twice,inside,S,xy.ne,xu,vx.ne.symm,yu.ne,yv,uv.ne,
      xy,xy.symm,yu,yu.symm,uv,uv.symm,vx,vx.symm]
    omega
  rcases c.dense S sub size.ge (by omega) d with ⟨w,hw,h⟩|⟨w,hw,h⟩
  · have all := all_links G (show inside G S w = S.card by have := inside_card G S w; omega)
    exact ⟨w,hw,all x (by simp [S]),all y (by simp [S])⟩
  have a : inside G S w ≤ sees G w x + inside G {y,u,v} w := see_insert G w x _
  have := see_insert G w y {u,v}
  have := (see_pair G w u v).1
  have := avoid_edge G c hw xl yl xy
  have := avoid_edge G c hw ul vl uv
  omega

lemma cycle_pent {L F : Finset V} (c : CycleData G L F)
    {x y u v z : V} (xl : x ∈ L) (yl : y ∈ L) (ul : u ∈ L) (vl : v ∈ L) (zl : z ∈ L)
    (cx : inside G F x = 0) (cy : inside G F y = 0)
    (xy : G.Adj x y) (yu : G.Adj y u) (uz : G.Adj u z) (zv : G.Adj z v) (vx : G.Adj v x) : False := by
  have xu : x ≠ u := fun e => c.triangle u ul z zl v vl uz zv (e ▸ vx)
  have xz : x ≠ z := fun e => c.triangle x xl y yl u ul xy yu (e.symm ▸ uz)
  have yz : y ≠ z := fun e => c.triangle y yl v vl x xl (e.symm ▸ zv) vx xy
  have yv : y ≠ v := fun e => c.triangle y yl u ul z zl yu uz (e.symm ▸ zv)
  have uv : u ≠ v := fun e => c.triangle x xl y yl u ul xy yu (e.symm ▸ vx)
  let S : Finset V := {x,y,u,z,v}
  have sub : S ⊆ L := insert_subset xl (insert_subset yl (insert_subset ul
    (insert_subset zl (singleton_subset_iff.mpr vl))))
  have size : S.card = 5 := by simp [S,xy.ne,xu,xz,vx.ne.symm,yu.ne,yz,yv,uz.ne,uv,zv.ne]
  have d : 2*S.card ≤ twice G S := by
    rw [size]
    simp [-sum_boole,twice,inside,S,xy.ne,xu,xz,vx.ne.symm,yu.ne,yz,yv,uz.ne,uv,zv.ne,
      xy,xy.symm,yu,yu.symm,uz,uz.symm,zv,zv.symm,vx,vx.symm]
    omega
  have upper : ∀ w, inside G S w ≤ sees G w x + sees G w y + sees G w u + sees G w z + sees G w v := by
    intro w
    have a : inside G S w ≤ sees G w x + inside G {y,u,z,v} w := see_insert G w x _
    have := see_insert G w y {u,z,v}
    have := see_insert G w u {z,v}
    have := (see_pair G w z v).1
    omega
  rcases c.dense S sub (by omega) size.le d with ⟨w,hw,h⟩|⟨w,hw,h⟩
  · have := upper w
    have := (sees_zero G).mpr (show ¬ G.Adj w x from fun wx => no_inside G cx hw wx.symm)
    have := (sees_zero G).mpr (show ¬ G.Adj w y from fun wy => no_inside G cy hw wy.symm)
    have := sees_le G w u
    have := sees_le G w z
    have := sees_le G w v
    omega
  have := upper w
  have := avoid_edge G c hw xl yl xy
  have := avoid_edge G c hw yl ul yu
  have := avoid_edge G c hw ul zl uz
  have := avoid_edge G c hw zl vl zv
  have := avoid_edge G c hw vl xl vx
  omega

lemma exceptional_data [Fintype V] (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A H : Finset V} (hm : Densest G A) (hc : H.card = A.card+3) (lo : 12 ≤ H.card)
    (hi : H.card ≤ 45) (he : twice G H = twice G A + 32) (sum : twice G H = 6*H.card+2)
    (deg : ∀ x ∈ H, 6 ≤ inside G H x) :
    ∃ L F, SmallCycleData G L F := by
  let L := H.filter (fun x => inside G H x = 6)
  let F := H \ L
  have lh : L ⊆ H := filter_subset _ _
  have fl : ∀ w ∈ F, 7 ≤ inside G H w := by
    intro w hw
    obtain ⟨wh,nw⟩ := mem_sdiff.mp hw
    have ne : inside G H w ≠ 6 := fun e => nw (mem_filter.mpr ⟨wh,e⟩)
    have := deg w wh
    omega
  have six : ∀ w ∈ L, inside G H w = 6 := fun _ hw => (mem_filter.mp hw).2
  have fc : F.card = H.card - L.card := card_sdiff_of_subset lh
  have lc := card_le_card lh
  have u := sum_sdiff (f := inside G H) lh
  change (∑ x ∈ F, inside G H x) + (∑ x ∈ L, inside G H x) = twice G H at u
  rw [ten_uniform six] at u
  have low := sum_le_sum fl
  rw [sum_const,smul_eq_mul] at low
  have lim : F.card ≤ 2 := by omega
  have c : CycleData G L F := by
    constructor
    · intro x xl y yl z zl xy yz zx
      let S : Finset V := {x,y,z}
      have sub : S ⊆ L := insert_subset xl (insert_subset yl (singleton_subset_iff.mpr zl))
      have size : S.card = 3 := by simp [S,xy.ne,zx.ne.symm,yz.ne]
      have e : twice G S = 6 := by
        simp [-sum_boole,twice,inside,S,xy.ne,zx.ne.symm,yz.ne,xy,xy.symm,yz,yz.symm,zx,zx.symm]
      have sh := Subset.trans sub lh
      have d := twice_diff G sh
      have t : across G S H = S.card*6 := ten_uniform (fun w hw => six w (sub hw))
      have sz := card_sdiff_of_subset sh
      have := hm (H \ S) (by omega)
      omega
    intro S sub a b dense
    have sh := Subset.trans sub lh
    have d := twice_diff G sh
    have t : across G S H = S.card*6 := ten_uniform (fun w hw => six w (sub hw))
    have sz := card_sdiff_of_subset sh
    have wk : Weak G (H \ S) := bad_weak G h hn hm (by omega) (by omega)
    obtain ⟨w,hw,dw⟩ := weak_point G wk (card_pos.mp (by omega))
    have wh := (mem_sdiff.mp hw).1
    have e := inside_split G sh w
    by_cases wl : w ∈ L
    · right; exact ⟨w,wl,by have := six w wl;omega⟩
    have wf : w ∈ F := mem_sdiff.mpr ⟨wh,wl⟩
    exact .inl ⟨w,wf,by have := fl w wf;omega⟩
  refine ⟨L,F,by omega,by omega,lim,?_,?_,?_,c.triangle,?_,?_⟩
  · intro w hw
    have e := inside_split G lh w
    rw [six w hw] at e
    unfold F
    omega
  · intro w hw
    have a := inside_mono G lh w
    by_cases f : F.card = 2
    · have := regular_lower G fl (by omega) w hw
      left;omega
    have := card_pos.mpr (show F.Nonempty from ⟨w,hw⟩)
    have := inside_add G h w H
    right;omega
  · rw [across_sym]
    have a : across G F L ≤ ∑ x ∈ F, inside G H x := sum_le_sum fun x _ => inside_mono G lh x
    omega
  · exact fun _ x _ y _ z _ w => cycle_square G c x y z w
  exact fun _ x _ y _ u _ v _ z => cycle_pent G c x y u v z

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma sparse_other {L F : Finset V} (a : SmallCycleData G L F)
    {x z : V} (xl : x ∈ L) (clean : inside G F x = 0) (zl : z ∈ L) (ne : z ≠ x) :
    inside G (links G L x) z ≤ 1 := by
  by_contra! bad
  obtain ⟨u,hu,v,hv,diff⟩ := two_in (show 2 ≤ (links G (links G L x) z).card by rw [link_card];omega)
  obtain ⟨ut,zu⟩ := mem_filter.mp hu
  obtain ⟨vt,zv⟩ := mem_filter.mp hv
  obtain ⟨ul,xu⟩ := mem_filter.mp ut
  obtain ⟨vl,xv⟩ := mem_filter.mp vt
  obtain ⟨w,wf,wx,_⟩ := a.square x xl u ul z zl v vl xu zu.symm zv xv.symm ne.symm diff.symm
  exact no_inside G clean wf wx.symm

lemma clean_edge {L F : Finset V} (a : SmallCycleData G L F)
    {x y : V} (xl : x ∈ L) (yl : y ∈ L) (cx : inside G F x = 0) (cy : inside G F y = 0) :
    ¬ G.Adj x y := by
  intro xy
  let X := links G L x
  let Y := links G L y
  let P := X ∪ Y
  have sub : P ⊆ L := union_subset (filter_subset _ _) (filter_subset _ _)
  have dis : Disjoint X Y := by
    apply disjoint_left.mpr
    intro t tx ty
    obtain ⟨tl,xt⟩ := mem_filter.mp tx
    exact a.triangle x xl y yl t tl xy (mem_filter.mp ty).2 xt.symm
  have size : P.card = 12 := by
    rw [card_union_of_disjoint dis,link_card,link_card]
    have := a.reg x xl
    have := a.reg y yl
    omega
  have one : ∀ z ∈ L \ {x,y}, inside G P z ≤ 1 := by
    intro z hz
    obtain ⟨zl,nz⟩ := mem_sdiff.mp hz
    have zx : z ≠ x := fun e => nz (by simp [e])
    have zy : z ≠ y := fun e => nz (by simp [e])
    have dx : inside G X z ≤ 1 := sparse_other G a xl cx zl zx
    have dy : inside G Y z ≤ 1 := sparse_other G a yl cy zl zy
    have d := across_union G dis {z}
    simp only [across,sum_singleton] at d
    change inside G P z = _ at d
    by_contra! bad
    obtain ⟨u,hu,zu⟩ := (inside_pos G).mp (show 0 < inside G Y z by omega)
    obtain ⟨v,hv,zv⟩ := (inside_pos G).mp (show 0 < inside G X z by omega)
    obtain ⟨ul,yu⟩ := mem_filter.mp hu
    obtain ⟨vl,xv⟩ := mem_filter.mp hv
    exact a.pent x xl y yl u ul v vl z zl cx cy xy yu zu.symm zv xv.symm
  have pair : ({x,y} : Finset V) ⊆ L := insert_subset xl (singleton_subset_iff.mpr yl)
  have two : ({x,y} : Finset V).card = 2 := by simp [xy.ne]
  have b : ∀ z ∈ ({x,y} : Finset V), inside G P z ≤ 6 := by
    intro z hz
    have := a.reg z (pair hz)
    have := inside_mono G sub z
    omega
  have u := ten_sum one
  have v := ten_sum b
  rw [card_sdiff_of_subset pair,two] at u
  rw [two] at v
  have t := sum_sdiff (f := inside G P) pair
  have e := ten_uniform (P := P) (fun z hz => a.reg z (sub hz))
  rw [sum_add_distrib,size] at e
  have k := (nat_sum_sub (inside G F) sub).trans a.load
  rw [cross_sum G P L] at e
  have := a.upper
  omega

lemma no_clean {L F : Finset V} (a : SmallCycleData G L F) :
    ∀ x ∈ L, 0 < inside G F x := by
  let T := touches G L F
  let C := L \ T
  have tl : T ⊆ L := filter_subset _ _
  have small : T.card ≤ 14 := by
    have pos : ∀ x ∈ T, 1 ≤ inside G F x := fun _ h => (mem_filter.mp h).2
    have u := sum_le_sum pos
    rw [sum_const,smul_eq_mul,mul_one] at u
    exact u.trans ((nat_sum_sub (inside G F) tl).trans a.load)
  have clean : ∀ x ∈ C, inside G F x = 0 := by
    intro x hx
    obtain ⟨xl,xt⟩ := mem_sdiff.mp hx
    exact Nat.eq_zero_of_not_pos fun t => xt (mem_filter.mpr ⟨xl,t⟩)
  have all : ∀ x ∈ C, inside G T x = 6 := by
    intro x hx
    have xl := (mem_sdiff.mp hx).1
    have z : inside G C x = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro d
      obtain ⟨y,hy,xy⟩ := (inside_pos G).mp d
      exact clean_edge G a xl (mem_sdiff.mp hy).1 (clean x hx) (clean y hy) xy
    have e : inside G L x = inside G C x + inside G T x := inside_split G tl x
    have := a.reg x xl
    have := clean x hx
    omega
  have cap : ∀ x ∈ T, inside G C x ≤ 6 := by
    intro x hx
    have := a.reg x (tl hx)
    have := inside_mono G (show C ⊆ L from sdiff_subset) x
    omega
  have u := ten_uniform all
  rw [cross_sum] at u
  have v := ten_sum cap
  have cc : C.card = L.card - T.card := card_sdiff_of_subset tl
  intro x xl
  by_contra! neg
  have cx : inside G F x = 0 := by omega
  let S := links G L x
  have sl : S ⊆ L := filter_subset _ _
  have sc : S.card = 6 := by rw [link_card];have := a.reg x xl;omega
  have st : S ⊆ T := by
    intro y hy
    obtain ⟨yl,xy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨yl,Nat.pos_of_ne_zero fun e => clean_edge G a xl yl cx e xy⟩
  have zero : ∀ y ∈ S, inside G S y = 0 := by
    intro y hy
    apply Nat.eq_zero_of_not_pos
    intro d
    obtain ⟨z,hz,yz⟩ := (inside_pos G).mp d
    obtain ⟨yl,xy⟩ := mem_filter.mp hy
    obtain ⟨zl,xz⟩ := mem_filter.mp hz
    exact a.triangle x xl y yl z zl xy yz xz.symm
  have one : ∀ z ∈ (L \ S).erase x, inside G S z ≤ 1 := by
    intro z hz
    obtain ⟨ne,h⟩ := mem_erase.mp hz
    exact sparse_other G a xl cx (mem_sdiff.mp h).1 ne
  have xs : x ∈ L \ S := mem_sdiff.mpr ⟨xl,fun t => (mem_filter.mp t).2.ne rfl⟩
  have inc := sum_sdiff (f := inside G S) sl
  have e := sum_erase_add (L \ S) (inside G S) xs
  rw [ten_uniform zero] at inc
  have b := ten_sum one
  rw [card_erase_of_mem xs,card_sdiff_of_subset sl] at b
  have sx := inside_card G S x
  have q := ten_uniform (P := S) (fun z hz => a.reg z (sl hz))
  rw [sum_add_distrib,cross_sum G S L] at q
  have d := sum_sdiff (f := inside G F) st
  have f := (nat_sum_sub (inside G F) tl).trans a.load
  have pos : ∀ z ∈ T \ S, 1 ≤ inside G F z := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have z := sum_le_sum pos
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset st] at z
  omega

end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
lemma square_branches {L F : Finset V} (a : SmallCycleData G L F)
    {x w : V} (xl : x ∈ L) (dx : inside G F x = 1)
    (wf : w ∈ F) (wx : G.Adj w x)
    (small : L.card ≤ 14) :
    4 ≤ inside G (links G L w) x ∧ (L.card ≤ 12 → 5 ≤ inside G (links G L w) x) := by
  let S := links G L x
  let X := links G L w
  let Y := S \ X
  let U := (L \ S).erase x
  let B := fun y => (links G L y).erase x
  have sc : S.card = 5 := by rw [link_card];have := a.reg x xl;omega
  have uc : U.card = L.card-6 := by
    have xs : x ∈ L \ S := mem_sdiff.mpr ⟨xl,fun h => (mem_filter.mp h).2.ne rfl⟩
    rw [card_erase_of_mem xs,card_sdiff_of_subset (show S ⊆ L from filter_subset _ _)]
    omega
  have ys : Y ⊆ S := sdiff_subset
  have sub : ∀ y ∈ S, B y ⊆ U := by
    intro y hy z hz
    obtain ⟨yl,xy⟩ := mem_filter.mp hy
    obtain ⟨ne,h⟩ := mem_erase.mp hz
    obtain ⟨zl,yz⟩ := mem_filter.mp h
    exact mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨zl,fun zs =>
      a.triangle x xl y yl z zl xy yz (mem_filter.mp zs).2.symm⟩⟩
  have size : ∀ y ∈ S, (B y).card + inside G F y = 5 := by
    intro y hy
    obtain ⟨yl,xy⟩ := mem_filter.mp hy
    have i := a.reg y yl
    have := inside_card G F y
    have := a.few
    have e : x ∈ links G L y := mem_filter.mpr ⟨xl,xy.symm⟩
    rw [card_erase_of_mem e,link_card]
    omega
  have three : ∀ y ∈ S, 3 ≤ (B y).card := by
    intro y hy
    have := size y hy
    have := inside_card G F y
    have := a.few
    omega
  have miss : ∀ y ∈ Y, ¬ G.Adj w y := by
    intro y hy wy
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_filter.mp (ys hy)).1,wy⟩)
  have four : ∀ y ∈ Y, 4 ≤ (B y).card := by
    intro y hy
    have e := inside_erase G wf y
    rw [if_neg (miss y hy)] at e
    have := inside_card G (F.erase w) y
    have := a.few
    have := card_erase_of_mem wf
    have := size y (ys hy)
    omega
  have dis : ∀ y ∈ Y, ∀ z ∈ S, y ≠ z → Disjoint (B y) (B z) := by
    intro y hy z hz ne
    apply disjoint_left.mpr
    intro t ty tz
    obtain ⟨yl,xy⟩ := mem_filter.mp (ys hy)
    obtain ⟨zl,xz⟩ := mem_filter.mp hz
    obtain ⟨tx,yt⟩ := mem_erase.mp ty
    obtain ⟨tl,yt'⟩ := mem_filter.mp yt
    have zt := (mem_filter.mp (mem_erase.mp tz).2).2
    obtain ⟨u,uf,ux,uy⟩ := a.square x xl y yl t tl z zl xy yt' zt.symm xz.symm tx.symm ne
    have e := adjacent_unique G dx.le uf wf ux.symm wx.symm
    exact miss y hy (e ▸ uy)
  have atMost : Y.card ≤ 1 := by
    by_contra! bad
    obtain ⟨y,hy,z,hz,ne⟩ := two_in (show 2 ≤ Y.card by omega)
    have pair : ({y,z} : Finset V) ⊆ S := insert_subset (ys hy) (singleton_subset_iff.mpr (ys hz))
    have c : ({y,z} : Finset V).card = 2 := by simp [ne.symm]
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (S \ {y,z}).card by rw [card_sdiff_of_subset pair,c,sc];decide)
    obtain ⟨ts,nt⟩ := mem_sdiff.mp ht
    have dy := dis y hy t ts (fun e => nt (by simp [e]))
    have dz := dis z hz t ts (fun e => nt (by simp [e]))
    have ds : Disjoint (B y ∪ B z) (B t) := disjoint_union_left.mpr ⟨dy,dz⟩
    have d := card_le_card (union_subset (union_subset (sub y (ys hy)) (sub z (ys hz))) (sub t ts))
    rw [card_union_of_disjoint ds,card_union_of_disjoint (dis y hy z (ys hz) ne.symm)] at d
    have := four y hy
    have := four z hz
    have := three t ts
    omega
  have low : L.card ≤ 12 → Y.card = 0 := by
    intro c
    by_contra bad
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (S.erase y).card by rw [card_erase_of_mem (ys hy),sc];decide)
    obtain ⟨ne,zs⟩ := mem_erase.mp hz
    have d := card_le_card (union_subset (sub y (ys hy)) (sub z zs))
    rw [card_union_of_disjoint (dis y hy z zs ne.symm)] at d
    have := four y hy
    have := three z zs
    omega
  have eq : S ∩ X = links G X x := by
    ext y
    simp [S,X,links];tauto
  have c := card_sdiff_add_card_inter S X
  rw [eq,link_card] at c
  change Y.card + inside G X x = S.card at c
  change 4 ≤ inside G X x ∧ (L.card ≤ 12 → 5 ≤ inside G X x)
  constructor
  · omega
  intro t;have := low t;omega

lemma no_small_cycle_data {L F : Finset V} (a : SmallCycleData G L F) : False := by
  have all := no_clean G a
  have pos : ∀ x ∈ L, 1 ≤ inside G F x := all
  have load := a.load
  have low := a.lower
  have b := sum_le_sum pos
  rw [sum_const,smul_eq_mul,mul_one] at b
  change L.card ≤ across G L F at b
  have small : L.card ≤ 14 := b.trans load
  have many : F.card = 2 := by
    have lim : ∀ w ∈ F, inside G L w ≤ 8 := by
      intro w hw
      rcases a.cap w hw with h|h <;> omega
    have u : across G F L ≤ F.card*8 := ten_sum lim
    rw [across_sym] at u
    have := a.few
    omega
  have one : ∃ x ∈ L, inside G F x = 1 := by
    by_contra! bad
    have lim : ∀ x ∈ L, 2 ≤ inside G F x := by
      intro x hx
      have := bad x hx
      have := all x hx
      omega
    have u := sum_le_sum lim
    rw [sum_const,smul_eq_mul] at u
    change L.card*2 ≤ across G L F at u
    omega
  obtain ⟨x,xl,dx⟩ := one
  obtain ⟨w,wf,xw⟩ := (inside_pos G).mp (all x xl)
  let X := links G L w
  let A := links G X x
  have al : A ⊆ L := Subset.trans (filter_subset _ _) (filter_subset _ _)
  have xc : X.card ≤ 7 := by
    rw [link_card]
    rcases a.cap w wf with t|t <;> omega
  have dual : ∀ y ∈ A, 2 ≤ inside G F y := by
    intro y hy
    obtain ⟨yx,xy⟩ := mem_filter.mp hy
    obtain ⟨yl,wy⟩ := mem_filter.mp yx
    have := all y yl
    by_contra! bad
    have dy : inside G F y = 1 := by omega
    have ax : 4 ≤ inside G X x := (square_branches G a xl dx wf xw.symm small).1
    have ay : 4 ≤ inside G X y := (square_branches G a yl dy wf wy small).1
    have dis : Disjoint (links G X x) (links G X y) := by
      apply disjoint_left.mpr
      intro z zx zy
      obtain ⟨zl,xz⟩ := mem_filter.mp zx
      exact a.triangle x xl y yl z (mem_filter.mp zl).1 xy (mem_filter.mp zy).2 xz.symm
    have cap := card_le_card (show links G X x ∪ links G X y ⊆ X from
      union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint dis,link_card,link_card] at cap
    omega
  have sum := sum_sdiff (f := inside G F) al
  have l := sum_le_sum (s := L \ A) (fun y hy => pos y (mem_sdiff.mp hy).1)
  have u := sum_le_sum dual
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset al] at l
  rw [sum_const,smul_eq_mul] at u
  have := card_le_card al
  have c : A.card = inside G X x := link_card G X x
  obtain ⟨e,f⟩ := square_branches G a xl dx wf xw.symm small
  change 4 ≤ inside G X x at e
  change L.card ≤ 12 → 5 ≤ inside G X x at f
  unfold across at load
  have := f (by omega)
  omega

theorem eleven_max [Fintype V] (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A U J : Finset V} (l : Layers G A U J) (size : A.card+3 ≤ 45)
    (H : Finset V) (hc : H.card = A.card+3) : twice G H ≤ twice G A+30 := by
  by_cases deficit : twice G A + 14 ≤ 6*A.card
  · exact ninth_max G h n hn l (by omega) deficit H hc
  by_contra! bad
  have a := l.order
  have d := degree_count G h H
  have e := degree_count G h Hᶜ
  rw [cut_symm] at e
  have sc := card_compl H
  have sm := small_set_cap G h hn Hᶜ (by omega) (by rw [compl_compl];omega)
  obtain ⟨u,ue⟩ := twice_even G A
  obtain ⟨v,ve⟩ := twice_even G H
  have low : 12 ≤ H.card := by omega
  have excess : twice G H = twice G A + 32 := by omega
  have total : twice G H = 6*H.card+2 := by omega
  have deg : ∀ x ∈ H, 6 ≤ inside G H x := by
    intro x hx
    obtain ⟨c,k⟩ := delete_data G hx
    have j := l.second
    have := l.max₂ (H.erase x) (by omega)
    rw [l.edges₂] at this
    omega
  obtain ⟨L,F,data⟩ := exceptional_data G h hn l.max₀ hc low (by omega) excess total deg
  exact no_small_cycle_data G data

end
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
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

structure OrderedLayers (A : Finset V) : Prop where
  bounds : LevelBounds G A
  maximal : Densest G A
  count : twice G A + 12 = 6*A.card ∨
    (Fintype.card V + 1 = 2*A.card ∧ twice G A + 10 = 6*A.card)
  least : ∃ X v, FirstPivot G X v ∧ X.card = A.card ∧ cut G X = cut G A
  limit : A.card + 3 ≤ 45

lemma ordered_layers (h : Eight G) (n : 16 ≤ Fintype.card V)
    (upper : Fintype.card V ≤ 85) (hn : ¬ ∃ part : V → Bool, IsInternal G part) :
    ∃ A, OrderedLayers G A := by
  obtain ⟨A,U,J,l⟩ := layers_of_no_internal G h hn n
  obtain ⟨X,v,p⟩ := first_pivot G h n
  obtain ⟨c,t,e⟩ := zero_gap G h n upper hn p l
  have cap : A.card+3 ≤ 45 :=
    (adjusted_size G h n upper hn p l (gap:=0) (by omega)).2.2
  exact ⟨A,make_bounds G l (eleven_max G h n hn l cap),l.max₀,e,⟨X,v,p,c,t⟩,cap⟩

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

open OMA.S_ban_linial_internal_partitions_eight_regular Finset
open scoped Classical
theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1.H3 := by
  intro V _ _ G _
  dsimp only
  intro h range hn
  obtain ⟨A,l⟩ := ordered_layers G (eight_of_card G h) (by omega) range.2 hn
  exact ⟨A,l.bounds.ord,l.bounds.top,l.count,l.least,l.limit⟩
