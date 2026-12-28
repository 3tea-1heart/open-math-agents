import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-
Degree eight, orders sixteen through eighteen.

The shared cut and layer arguments below come from the merged H2 proof.
The order sixteen argument uses a second layer in place of the rotations
of Appendix D of arXiv:2612.27709. For orders seventeen and eighteen we
start from the tight-set approach of yuka30240 on the LTS Wiki. The two
budget values are upper bounds on the degree sum of a nine-vertex set.
All searches below are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ban-linial-internal-partitions-eight-regular.R1.H2.lean (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ban-linial-internal-partitions-eight-regular.R1.H2.lean (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ban-linial-internal-partitions-eight-regular.R1.H2.lean (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ban-linial-internal-partitions-eight-regular.R1.H2.lean (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ban-linial-internal-partitions-eight-regular.R1.H2.lean (via LTS Wiki)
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

-- A second-layer version of the frame argument in Appendix D of arXiv:2612.27709.
namespace S16

variable {J S T X M H I A : Finset V} {x y : V}
omit [Fintype V] in
lemma del (hx : x ∈ S) : twice G (S.erase x) + 2 * inside G S x = twice G S := by
  have e := twice_insert G (notMem_erase x S)
  have d := inside_erase G hx x
  simp only [G.loopless.irrefl, ↓reduceIte, zero_add] at d
  rw [insert_erase hx, ← d] at e
  exact e.symm

omit [Fintype V] in
lemma ins (hx : x ∉ S) (z : V) :
    inside G (insert x S) z = (if G.Adj x z then 1 else 0) + inside G S z := by
  simp only [inside, sum_insert hx, G.adj_comm z x]

omit [Fintype V] in
lemma counts (sub : S ⊆ T) (z : V) :
    inside G S z + inside G (T \ S) z = inside G T z := by
  rw [Nat.add_comm]
  exact sum_sdiff sub

omit [Fintype V] in
lemma total (sub : S ⊆ T) :
    twice G (T \ S) + 2 * (∑ v ∈ S, inside G T v) = twice G T + twice G S := by
  have s : twice G S + (∑ v ∈ S, inside G (T \ S) v) = ∑ v ∈ S, inside G T v := by
    unfold twice
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => counts G sub v
  have d : (∑ v ∈ T \ S, inside G S v) = ∑ v ∈ S, inside G (T \ S) v := by
    unfold inside
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by simp only [G.adj_comm w v]
  have t : (∑ v ∈ T \ S, inside G S v) + twice G (T \ S) = ∑ v ∈ T \ S, inside G T v := by
    unfold twice
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => counts G sub v
  have a : (∑ v ∈ S, inside G T v) + (∑ v ∈ T \ S, inside G T v) = twice G T := by
    rw [Nat.add_comm]
    exact sum_sdiff sub
  omega

omit [Fintype V] in
lemma eqsum {f : V → ℕ} {k : ℕ} (d : ∀ z ∈ S, k ≤ f z) (e : ∑ z ∈ S, f z = S.card * k)
    (hx : x ∈ S) : f x = k := by
  have a : (S.erase x).card • k ≤ ∑ z ∈ S.erase x, f z :=
    card_nsmul_le_sum _ _ _ fun z hz => d z (mem_erase.mp hz).2
  rw [smul_eq_mul, card_erase_of_mem hx, Nat.sub_mul, one_mul] at a
  have b := add_sum_erase S f hx
  have := d x hx
  omega

omit [Fintype V] [DecidableEq V] in
lemma row (S : Finset V) (z : V) :
    inside G S z = (S.filter fun w => G.Adj z w).card := by
  simp [inside]

omit [Fintype V] [DecidableEq V] in
lemma le (S : Finset V) (z : V) : inside G S z ≤ S.card := by
  rw [row]
  exact card_filter_le _ _

omit [Fintype V] [DecidableEq V] in
lemma equal (e : inside G S x = S.card) (hy : y ∈ S) : G.Adj x y := by
  rw [row] at e
  exact (mem_filter.mp ((eq_of_subset_of_card_le (filter_subset _ S) e.ge).symm ▸ hy :
    y ∈ S.filter fun w => G.Adj x w)).2

omit [Fintype V] [DecidableEq V] in
lemma allDegree (d : ∀ z ∈ S, G.Adj x z) : inside G S x = S.card := by
  rw [row, filter_true_of_mem d]

omit [Fintype V] [DecidableEq V] in
lemma noneDegree (d : ∀ z ∈ S, ¬ G.Adj x z) : inside G S x = 0 := by
  exact sum_eq_zero fun z hz => if_neg (d z hz)

omit [Fintype V] in
lemma cover (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (n : inside G S x = S.card - 1) :
    G.Adj x y := by
  have e := inside_erase G hx x
  simp only [G.loopless.irrefl, ↓reduceIte, zero_add] at e
  exact equal G (by rw [← e, card_erase_of_mem hx, n]) (mem_erase.mpr ⟨ne.symm,hy⟩ : y ∈ S.erase x)

omit [Fintype V] in
lemma near (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y)
    {v : V} (n : S.card ≤ inside G S v + 1) (a : ¬ G.Adj v x) : G.Adj v y := by
  have d := inside_erase G hx v
  rw [if_neg (mt SimpleGraph.Adj.symm a)] at d
  have e := le G (S.erase x) v
  have c := card_erase_of_mem hx
  exact equal G (by omega : inside G (S.erase x) v = (S.erase x).card)
    (mem_erase.mpr ⟨ne.symm, hy⟩)

omit [Fintype V] in
lemma only {v : V} (hx : x ∈ S) (hy : y ∈ S) (n : inside G S v = 1)
    (a : G.Adj v x) (b : G.Adj v y) : x = y := by
  by_contra! ne
  have e := inside_erase G hx v
  have f := inside_erase G (mem_erase.mpr ⟨ne.symm,hy⟩ : y ∈ S.erase x) v
  rw [if_pos a.symm] at e
  rw [if_pos b.symm] at f
  omega


structure Setup (A J X M : Finset V) : Prop where
  a : A.card = 8
  edges : twice G A = 36
  dense : Densest G A
  j : J.card = 10
  top : twice G J = 56
  deg : ∀ z ∈ J, 5 ≤ inside G J z
  sub : X ⊆ J
  x : X.card = 4
  roots : ∀ z ∈ X, inside G J z = 5
  mdef : M = J \ X

omit [Fintype V] in
lemma Setup.i (s : Setup G A J X M) {v w : V} (hv : v ∈ J) (hw : w ∈ J)
    (dv : inside G J v = 5) (dw : inside G J w = 5) : ¬ G.Adj v w :=
  independent_roots G s.dense (by rw [s.j,s.a]) (by rw [s.top,s.edges]) hv hw dv dw

omit [Fintype V] in
lemma Setup.m (s : Setup G A J X M) : M.card = 6 := by
  rw [s.mdef,card_sdiff_of_subset s.sub,s.j,s.x]

omit [Fintype V] in
lemma Setup.mx (s : Setup G A J X M) (z : V) : inside G X z + inside G M z = inside G J z := by
  rw [s.mdef]
  exact counts G s.sub z

omit [Fintype V] in
lemma Setup.mj (s : Setup G A J X M) : M ⊆ J := by rw [s.mdef]; exact sdiff_subset

omit [Fintype V] in
lemma Setup.xdeg (s : Setup G A J X M) (hx : x ∈ X) : inside G M x = 5 := by
  have a := s.mx G x
  have b := s.roots x hx
  have c := noneDegree G (S := X) (x := x) fun z hz => s.i G (s.sub hx) (s.sub hz) b (s.roots z hz)
  omega

omit [Fintype V] in
lemma Setup.sum (s : Setup G A J X M) : twice G M = 16 := by
  have a := total G s.sub
  have c : twice G X = 0 := sum_eq_zero fun z hz =>
    noneDegree G fun w hw => s.i G (s.sub hz) (s.sub hw) (s.roots z hz) (s.roots w hw)
  have d : ∑ z ∈ X, inside G J z = 20 := by
    rw [sum_congr rfl s.roots,sum_const,smul_eq_mul,s.x]
  rw [← s.mdef,d,c,s.top] at a
  omega

omit [Fintype V] in
lemma Setup.rm (s : Setup G A J X M) {v : V} (hv : v ∈ M) (d : inside G J v = 5) :
    inside G M v = 5 := by
  have a := s.mx G v
  have b := noneDegree G (S := X) (x := v) fun z hz =>
    s.i G (s.mj G hv) (s.sub hz) d (s.roots z hz)
  omega

omit [Fintype V] in
lemma Setup.min (s : Setup G A J X M) {v : V} (hv : v ∈ M) :
    2 ≤ inside G M v ∧ (inside G M v = 2 → inside G J v = 6 ∧ ∀ z ∈ X, G.Adj v z) := by
  have a := s.mx G v
  have b := s.deg v (s.mj G hv)
  have c := le G X v
  have e := s.rm G hv
  rw [s.x] at c
  refine ⟨by omega, fun d => ⟨by omega, fun z hz => equal G (by rw [s.x]; omega) hz⟩⟩

lemma Setup.link (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 16) (s : Setup G A J X M)
    {v : V} (hv : v ∈ M) (dv : inside G M v = 2)
    (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y) :
    ∃ z ∈ M, G.Adj v z ∧ G.Adj x z ∧ G.Adj y z ∧ inside G J z = 6 := by
  obtain ⟨e,a⟩ := (s.min G hv).2 dv
  have xj := s.sub hx
  have yj := s.sub hy
  have vj := s.mj G hv
  have ax := a x hx
  have ay := a y hy
  have y' : y ∈ J.erase x := mem_erase.mpr ⟨ne.symm,yj⟩
  have v' : v ∈ J.erase x := mem_erase.mpr ⟨ax.ne,vj⟩
  have dy := inside_erase G xj y
  rw [if_neg (s.i G xj yj (s.roots x hx) (s.roots y hy)),s.roots y hy] at dy
  have dt := inside_erase G xj v
  rw [if_pos ax.symm,e] at dt
  have eq := del G xj
  rw [s.roots x hx,s.top] at eq
  have dd : ∀ z ∈ J.erase x, 5 ≤ inside G (J.erase x) z := by
    intro z hz
    have b := (mem_erase.mp hz).2
    have c := s.deg z b
    have d := inside_erase G xj z
    split at d
    · have t := s.i G xj b (s.roots x hx)
      by_contra! bad
      exact t (by omega) (by assumption)
    · omega
  obtain ⟨z,hz,dz,vz,yz⟩ := low_triangle G h hn s.dense s.a.ge
    (by rw [card_compl,s.a,n]; decide)
    (by rw [card_erase_of_mem xj,s.j,s.a]) (by rw [s.edges]; omega)
    dd v' y' (by omega) (by omega) ay
  have zj := (mem_erase.mp hz).2
  have dz' := inside_erase G xj z
  have z5 : inside G J z ≠ 5 := fun d => s.i G yj zj (s.roots y hy) d yz
  refine ⟨z,?_,vz,?_,yz,?_⟩
  · rw [s.mdef]
    exact mem_sdiff.mpr ⟨zj,fun t => z5 (s.roots z t)⟩
  · split at dz' <;> first | assumption | omega
  · split at dz' <;> omega


lemma Setup.pair (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 16) (s : Setup G A J X M)
    {v : V} (hv : v ∈ M) (dv : inside G M v = 2) :
    ∃ z ∈ M, G.Adj v z ∧ inside G M z = 2 := by
  by_contra! bad
  have nonempty : X.Nonempty := card_pos.mp (by rw [s.x]; decide)
  have block : ∀ z ∈ M.filter (G.Adj v), ∃ w ∈ X, G.Adj w z → inside G J z ≠ 6 := by
    intro z hz
    obtain ⟨zm,vz⟩ := mem_filter.mp hz
    by_cases de : inside G J z = 6
    · by_contra! fail
      have a := allDegree G (x := z) (S := X) fun w hw => (fail w hw).1.symm
      rw [s.x] at a
      have := s.mx G z
      exact bad z zm vz (by omega)
    · obtain ⟨w,hw⟩ := nonempty
      exact ⟨w,hw,fun _ => de⟩
  rw [row] at dv
  obtain ⟨a,b,_,e⟩ := card_eq_two.mp dv
  obtain ⟨x,hx,xa⟩ := block a (by rw [e]; simp)
  obtain ⟨y,hy,yb⟩ := block b (by rw [e]; simp)
  have usePair : ∀ p ∈ X, p ≠ x →
      ∃ z ∈ M.filter (G.Adj v), G.Adj x z ∧ G.Adj p z ∧ inside G J z = 6 := by
    intro p hp pn
    rw [← row] at dv
    obtain ⟨z,hz,vz,xz,pz,dz⟩ := s.link G h hn n hv dv hx hp pn.symm
    exact ⟨z,mem_filter.mpr ⟨hz,vz⟩,xz,pz,dz⟩
  by_cases eq : y = x
  · subst y
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (X.erase x).card by
      rw [card_erase_of_mem hx,s.x]; decide)
    obtain ⟨z,hz,xz,_,dz⟩ := usePair p (mem_erase.mp hp).2 (mem_erase.mp hp).1
    rw [e] at hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact xa xz dz
    · exact yb xz dz
  · obtain ⟨z,hz,xz,yz,dz⟩ := usePair y hy eq
    rw [e] at hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact xa xz dz
    · exact yb yz dz

structure Frame (A J X M H I : Finset V) : Prop extends Setup G A J X M where
  hdef : H = M.filter fun w => inside G M w = 2
  idef : I = M \ H
  two : H.card = 2
  four : I.card = 4
  hh : twice G H = 2
  ii : twice G I = 10
  deg3 : ∀ z ∈ I, inside G M z = 3

lemma Setup.frame (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 16) (s : Setup G A J X M) :
    ∃ H I, Frame G A J X M H I := by
  let H := M.filter fun w => inside G M w = 2
  let I := M \ H
  have sub : H ⊆ M := filter_subset _ _
  have dv : ∀ z ∈ H, inside G M z = 2 := fun z hz => (mem_filter.mp hz).2
  have dh : ∀ z ∈ H, 1 ≤ inside G H z := by
    intro z hz
    obtain ⟨w,wm,zw,dw⟩ := s.pair G h hn n (sub hz) (dv z hz)
    rw [row]
    exact card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_filter.mpr ⟨wm,dw⟩,zw⟩⟩
  have di : ∀ z ∈ I, 3 ≤ inside G M z := by
    intro z hz
    obtain ⟨hm,hx⟩ := mem_sdiff.mp hz
    have := (s.min G hm).1
    have : inside G M z ≠ 2 := fun a => hx (mem_filter.mpr ⟨hm,a⟩)
    omega
  have low : H.card • (1:ℕ) ≤ twice G H := card_nsmul_le_sum _ _ _ dh
  have high : I.card • (3:ℕ) ≤ ∑ z ∈ I, inside G M z := card_nsmul_le_sum _ _ _ di
  rw [smul_eq_mul,mul_one] at low
  rw [smul_eq_mul] at high
  have a : (∑ z ∈ H, inside G M z) = H.card * 2 := by
    rw [sum_congr rfl dv,sum_const,smul_eq_mul]
  have b : (∑ z ∈ I, inside G M z) + (∑ z ∈ H, inside G M z) = twice G M := sum_sdiff sub
  have c : twice G I + 2 * (∑ z ∈ H, inside G M z) = twice G M + twice G H := total G sub
  have t : I.card = 6 - H.card := by rw [show I = M \ H from rfl,card_sdiff_of_subset sub,s.m G]
  have m := s.sum G
  have r := card_le_card sub
  rw [s.m G] at r
  have u := twice_cap G I
  have ch : H.card = 2 := by
    have : 2 ≤ H.card := by omega
    have upper : H.card < 6 := by
      by_contra! r'
      have mh := eq_of_subset_of_card_le sub (by rw [s.m G]; exact r')
      have a' := a
      rw [mh] at a'
      change twice G M = _ at a'
      rw [s.m G] at a'
      omega
    have ic : I.card = 4 ∨ I.card = 3 ∨ I.card = 2 ∨ I.card = 1 := by omega
    rcases ic with e | e | e | e <;> rw [e] at u <;> omega
  have v := twice_cap G H
  rw [ch] at v
  refine ⟨H,I,s,rfl,rfl,ch,by omega,by omega,by omega,?_⟩
  intro z hz
  exact eqsum di (by omega) hz


omit [Fintype V] in
lemma Frame.hm (s : Frame G A J X M H I) : H ⊆ M := by
  rw [s.hdef]
  exact filter_subset _ _

omit [Fintype V] in
lemma Frame.im (s : Frame G A J X M H I) : I ⊆ M := by
  rw [s.idef]
  exact sdiff_subset

omit [Fintype V] in
lemma Frame.iOf (s : Frame G A J X M H I) (m : x ∈ M) (nh : x ∉ H) : x ∈ I := by
  rw [s.idef]
  exact mem_sdiff.mpr ⟨m,nh⟩

omit [Fintype V] in
lemma Frame.dh (s : Frame G A J X M H I) (hx : x ∈ H) :
    inside G M x = 2 ∧ ∀ z ∈ X, G.Adj x z := by
  have d := s.hdef ▸ hx
  exact ⟨(mem_filter.mp d).2, ((s.min G (s.hm G hx)).2 (mem_filter.mp d).2).2⟩

omit [Fintype V] in
lemma Frame.h1 (s : Frame G A J X M H I) (hx : x ∈ H) : inside G H x = 1 := by
  have a := del G hx
  have c := twice_cap G (H.erase x)
  rw [card_erase_of_mem hx,s.two] at c
  rw [s.hh] at a
  omega

omit [Fintype V] in
lemma Frame.hpair (s : Frame G A J X M H I) (hx : x ∈ H) (hy : y ∈ H) (ne : x ≠ y) :
    G.Adj x y :=
  cover G hx hy ne (by rw [s.h1 G hx,s.two])

omit [Fintype V] in
lemma Frame.i1 (s : Frame G A J X M H I) (hx : x ∈ I) : inside G H x ≤ 1 := by
  have a := del G hx
  have c := twice_cap G (I.erase x)
  rw [card_erase_of_mem hx,s.four] at c
  rw [s.ii] at a
  have b := counts G (s.hm G) x
  rw [← s.idef,s.deg3 x hx] at b
  omega

omit [Fintype V] in
lemma Frame.six (s : Frame G A J X M H I) (hx : x ∈ M) : inside G J x = 6 := by
  have a : ∀ z ∈ M, 6 ≤ inside G J z := by
    intro z hz
    have u : inside G M z ≤ 3 := by
      by_cases e : z ∈ H
      · rw [(s.dh G e).1]; decide
      · rw [s.deg3 z (s.iOf G hz e)]
    have b := s.deg z (s.mj G hz)
    have c := s.rm G hz
    omega
  apply eqsum a _ hx
  have b : (∑ z ∈ M, inside G J z) + (∑ z ∈ X, inside G J z) = twice G J := by
    rw [s.mdef]; exact sum_sdiff s.sub
  rw [sum_congr (rfl : X = X) s.roots,sum_const,smul_eq_mul,s.x,s.top] at b
  rw [s.m G]
  omega

omit [Fintype V] in
lemma Frame.x3 (s : Frame G A J X M H I) (hx : x ∈ M) : 3 ≤ inside G X x := by
  have a := s.mx G x
  rw [s.six G hx] at a
  by_cases e : x ∈ H
  · have := (s.dh G e).1; omega
  · have := s.deg3 x (s.iOf G hx e); omega

omit [Fintype V] in
lemma Frame.cap (s : Frame G A J X M H I) (hx : x ∈ J) : inside G J x ≤ 6 := by
  by_cases e : x ∈ X
  · rw [s.roots x e]; decide
  · exact (s.six G (by rw [s.mdef]; exact mem_sdiff.mpr ⟨hx,e⟩)).le

omit [Fintype V] in
lemma independent_split (a : T.card = 4) (b : twice G T = 10)
    (l : ∀ z ∈ S, ∀ w ∈ S, ¬ G.Adj z w)
    (r : ∀ z ∈ T \ S, ∀ w ∈ T \ S, ¬ G.Adj z w) : False := by
  let U := T ∩ S
  have sub : U ⊆ T := inter_subset_left
  have u : U ⊆ S := inter_subset_right
  have e : T \ U = T \ S := by ext; simp [U]
  have q : twice G U = 0 := sum_eq_zero fun z hz => noneDegree G fun w hw => l z (u hz) w (u hw)
  have d : twice G (T \ U) = 0 := by
    rw [e]
    exact sum_eq_zero fun z hz => noneDegree G (r z hz)
  have y : (∑ z ∈ U, inside G T z) ≤ U.card • (T \ U).card := by
    apply sum_le_card_nsmul
    intro z hz
    have p := counts G sub z
    have v := noneDegree G (S := U) (x := z) fun w hw => l z (u hz) w (u hw)
    have := le G (T \ U) z
    omega
  have p := total G sub
  rw [smul_eq_mul,card_sdiff_of_subset sub,a] at y
  have f := card_le_card sub
  have g : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 ∨ U.card = 3 ∨ U.card = 4 := by omega
  rcases g with h | h | h | h | h <;> rw [h] at y <;> omega

omit [Fintype V] in
lemma Frame.indep (s : Frame G A J X M H I) (sub : S ⊆ J) (sz : S.card = 3)
    (free : ∀ z ∈ S, ∀ w ∈ S, ¬ G.Adj z w) : S ⊆ X := by
  have mc : ∀ z ∈ J, z ∉ X → z ∈ M := by
    intro z hz h'
    rw [s.mdef]
    exact mem_sdiff.mpr ⟨hz,h'⟩
  intro z hz
  by_contra zx
  have zm := mc z (sub hz) zx
  have sm : S ⊆ M := by
    intro w hw
    apply mc w (sub hw)
    intro wx
    have ex := card_le_one.mpr (show ∀ a ∈ S ∩ X, ∀ b ∈ S ∩ X, a = b by
      intro a ha b hb
      obtain ⟨sa,ax⟩ := mem_inter.mp ha
      obtain ⟨sb,bx⟩ := mem_inter.mp hb
      by_contra! ne
      have r := s.x3 G zm
      exact free z hz b sb (near G ax bx ne (by rw [s.x]; omega) (free z hz a sa)))
    have em := card_le_one.mpr (show ∀ a ∈ S \ X, ∀ b ∈ S \ X, a = b by
      intro a ha b hb
      obtain ⟨sa,ax⟩ := mem_sdiff.mp ha
      obtain ⟨sb,bx⟩ := mem_sdiff.mp hb
      by_contra! ne
      exact free w hw b sb (near G (mc a (sub sa) ax) (mc b (sub sb) bx) ne
        (by rw [s.m G,s.xdeg G wx]) (free w hw a sa)))
    have := card_inter_add_card_sdiff S X
    omega
  have u : (S ∩ H).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨sa,ah⟩ := mem_inter.mp ha
    obtain ⟨sb,bh⟩ := mem_inter.mp hb
    by_contra! ne
    exact free a sa b sb (s.hpair G ah bh ne)
  have d : (∑ a ∈ S, inside G M a) + (S ∩ H).card = 3 * S.card := by
    have c : (S ∩ H).card = ∑ a ∈ S, if a ∈ H then 1 else 0 := by
      simp
    rw [c,← sum_add_distrib]
    have c' : ∀ a ∈ S, inside G M a + (if a ∈ H then 1 else 0) = 3 := by
      intro a ha
      split
      · rw [(s.dh G (by assumption)).1]
      · rw [s.deg3 a (s.iOf G (sm ha) (by assumption))]
    rw [sum_congr rfl c',sum_const,smul_eq_mul,mul_comm]
  have y := total G sm
  have q : twice G S = 0 := sum_eq_zero fun a ha => noneDegree G (free a ha)
  have a := s.sum G
  have i : twice G (M \ S) = 0 := by omega
  exfalso
  apply independent_split G s.four s.ii free
  intro v hv w hw vw
  have sub' : I \ S ⊆ M \ S := sdiff_subset_sdiff (s.im G) Subset.rfl
  have r : inside G (M \ S) v ≤ twice G (M \ S) :=
    single_le_sum (f := inside G (M \ S)) (fun _ _ => Nat.zero_le _) (sub' hv)
  have t := inside_erase G (sub' hw) v
  rw [if_pos vw.symm] at t
  omega


lemma frame_of_max (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 16) (a : A.card = 8) (e : twice G A = 36) (d : Densest G A)
    (j : J.card = 10) (m : twice G J = 56) : ∃ X M H I, Frame G A J X M H I := by
  have c : Aᶜ.card = 8 := by rw [card_compl,n,a]
  have low : ∀ z ∈ J, 5 ≤ inside G J z := by
    intro z hz
    have u := layer_bound G h hn d (by omega) (by omega) (by omega) (J.erase z)
      (by rw [card_erase_of_mem hz,j,a])
    have := del G hz
    omega
  let R := J.filter fun z => inside G J z = 5
  have r : R ⊆ J := filter_subset _ _
  have b : (J \ R).card • (6:ℕ) ≤ ∑ z ∈ J \ R, inside G J z := by
    apply card_nsmul_le_sum
    intro z hz
    obtain ⟨zj,zr⟩ := mem_sdiff.mp hz
    have q : inside G J z ≠ 5 := fun eq => zr (mem_filter.mpr ⟨zj,eq⟩)
    have := low z zj
    omega
  have v : ∀ z ∈ R, inside G J z = 5 := fun z hz => (mem_filter.mp hz).2
  have t := sum_sdiff (f := inside G J) r
  rw [sum_congr (rfl : R = R) v,sum_const,smul_eq_mul] at t
  rw [card_sdiff_of_subset r,j,smul_eq_mul] at b
  unfold twice at m
  obtain ⟨X,xr,xc⟩ := exists_subset_card_eq (show 4 ≤ R.card by omega)
  have s : Setup G A J X (J \ X) :=
    ⟨a,e,d,j,m,low,Subset.trans xr r,xc,fun z hz => v z (xr hz),rfl⟩
  exact ⟨X,J \ X,s.frame G h hn n⟩

lemma Frame.join (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 16) (s : Frame G A J X M H I)
    {k : V} (kj : k ∉ J) (kd : inside G J k = 5) : ∀ z ∈ X, G.Adj k z := by
  have swap : ∀ z ∈ X, ¬ G.Adj k z → ∃ X' M' H' I',
      Frame G A (insert k (J.erase z)) X' M' H' I' := by
    intro z hz nz
    have zj := s.sub hz
    have ke : k ∉ J.erase z := fun hx => kj (mem_erase.mp hx).2
    have e := del G zj
    have d := inside_erase G zj k
    rw [if_neg (mt SimpleGraph.Adj.symm nz)] at d
    rw [s.roots z hz,s.top] at e
    apply frame_of_max G h hn n s.a s.edges s.dense
    · rw [card_insert_of_notMem ke,card_erase_of_mem zj,s.j]
    · rw [twice_insert G ke]; omega
  intro x hx
  by_contra nx
  have xj := s.sub hx
  have ke : k ∉ J.erase x := fun hx' => kj (mem_erase.mp hx').2
  obtain ⟨Y,N,D,E,f⟩ := swap x hx nx
  have yk : k ∈ Y := by
    by_contra nk
    have q := f.six G (x := k) (by rw [f.mdef]; exact mem_sdiff.mpr ⟨mem_insert_self _ _,nk⟩)
    have d := inside_erase G xj k
    rw [if_neg (mt SimpleGraph.Adj.symm nx)] at d
    rw [ins G ke] at q
    simp only [G.loopless.irrefl, ↓reduceIte] at q
    omega
  have u : Y.erase k ⊆ J.erase x := by
    intro z hz
    exact (mem_insert.mp (f.sub (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1
  have free : ∀ z ∈ Y.erase k, ∀ w ∈ Y.erase k, ¬ G.Adj z w := by
    intro z hz w hw
    have zy := (mem_erase.mp hz).2
    have wy := (mem_erase.mp hw).2
    exact f.i G (f.sub zy) (f.sub wy) (f.roots z zy) (f.roots w wy)
  have i := s.indep G (Subset.trans u (erase_subset _ _))
    (by rw [card_erase_of_mem yk,f.x]) free
  have eq : Y.erase k = X.erase x := by
    apply eq_of_subset_of_card_le
    · exact fun z hz => mem_erase.mpr ⟨(mem_erase.mp (u hz)).1,i hz⟩
    · rw [card_erase_of_mem yk,card_erase_of_mem hx,s.x,f.x]
  have no : ∀ z ∈ X, ¬ G.Adj k z := by
    intro z hz
    by_cases ex : z = x
    · exact ex.symm ▸ nx
    have y : z ∈ Y := (mem_erase.mp (eq.symm ▸ mem_erase.mpr ⟨ex,hz⟩ : z ∈ Y.erase k)).2
    exact f.i G (f.sub yk) (f.sub y) (f.roots k yk) (f.roots z y)
  have ki : ∃ v ∈ I, G.Adj k v := by
    by_contra! bad
    have q := counts G (s.hm G) k
    rw [← s.idef,noneDegree G bad] at q
    have r := s.mx G k
    rw [noneDegree G no] at r
    have p := le G H k
    rw [s.two] at p
    omega
  obtain ⟨v,hv,kv⟩ := ki
  have vm := s.im G hv
  have vj := s.mj G vm
  obtain ⟨z,hz,nz⟩ : ∃ z ∈ X, ¬ G.Adj z v := by
    by_contra! bad
    have b := s.mx G v
    rw [allDegree G (fun z hz => (bad z hz).symm),s.x,s.deg3 v hv,s.six G vm] at b
    omega
  obtain ⟨Y',N',D',E',g⟩ := swap z hz (no z hz)
  have ze := s.sub hz
  have kn : k ∉ J.erase z := fun a => kj (mem_erase.mp a).2
  have vne : v ≠ z := by
    intro ev
    have a := s.six G vm
    rw [ev,s.roots z hz] at a
    omega
  have a := g.cap G (mem_insert_of_mem (mem_erase.mpr ⟨vne,vj⟩ : v ∈ J.erase z))
  have d := inside_erase G ze v
  rw [s.six G vm,if_neg nz] at d
  rw [ins G kn,if_pos kv] at a
  omega


omit [Fintype V] in
lemma Frame.edge (s : Frame G A J X M H I) {k : V} (km : inside G M k = 1) :
    ∃ p ∈ H, ∃ q ∈ M, G.Adj p q ∧ ¬ G.Adj k p ∧ ¬ G.Adj k q ∧
      ∀ b ∈ M, G.Adj p b → ¬ G.Adj q b := by
  obtain ⟨p,ph,kp⟩ : ∃ p ∈ H, ¬ G.Adj k p := by
    by_contra! bad
    have a := inside_mono G (s.hm G) k
    rw [allDegree G bad,s.two,km] at a
    omega
  have pd := (s.dh G ph).1
  obtain ⟨q,qm,pq,kq⟩ : ∃ q ∈ M, G.Adj p q ∧ ¬ G.Adj k q := by
    by_contra! bad
    have sub : M.filter (G.Adj p) ⊆ M.filter (G.Adj k) :=
      fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,bad z (mem_filter.mp hz).1 (mem_filter.mp hz).2⟩
    have u : inside G M p ≤ inside G M k := by rw [row,row]; exact card_le_card sub
    omega
  refine ⟨p,ph,q,qm,pq,kp,kq,?_⟩
  intro b bm pb qb
  have cross : ∀ z, G.Adj p z → ∀ v ∈ I, G.Adj p v → G.Adj z v → z ∉ H := by
    intro z pz v vi pv zv zh
    have a := s.i1 G vi
    have d := inside_erase G ph v
    have e := inside_erase G (mem_erase.mpr ⟨pz.ne.symm,zh⟩ : z ∈ H.erase p) v
    rw [if_pos pv] at d
    rw [if_pos zv] at e
    omega
  by_cases qh : q ∈ H
  · by_cases bh : b ∈ H
    · exact qb.ne (only G qh bh (s.h1 G ph) pq pb)
    · exact cross q pq b (s.iOf G bm bh) pb qb qh
  · by_cases bh : b ∈ H
    · exact cross b pb q (s.iOf G qm qh) pq qb.symm bh
    · have c := counts G (s.hm G) p
      rw [← s.idef,s.h1 G ph,pd] at c
      exact qb.ne (only G (s.iOf G qm qh) (s.iOf G bm bh) (by omega : inside G I p = 1) pq pb)


-- Delete both ends of the edge, then put k in. Any of the marked
-- vertices may be removed to give a core class of a minimum bisection.
structure Finish (D L F : Finset V) (k : V) : Prop where
  nine : D.card = 9
  edges : twice G D = 44
  sub : L ⊆ D
  many : 3 ≤ L.card
  free : ∀ z ∈ L, ∀ w ∈ L, ¬ G.Adj z w
  marks : ∀ z ∈ L, inside G D z = 4
  kD : k ∈ D
  kd : inside G D k = 5
  kL : ∀ z ∈ L, G.Adj k z
  safe : ∀ z ∈ D, 4 ≤ inside G D z ∧ (inside G D z = 4 → ∀ w ∈ L, ¬ G.Adj z w)
  five : F.card = 5
  tight : twice G F = 18
  out : F ⊆ Dᶜ
  back : ∀ z ∉ D, G.Adj k z → z ∈ F

lemma Frame.finish (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 16) (s : Frame G A J X M H I) :
    ∃ D L F k, Finish G D L F k := by
  have front : Core G J :=
    ⟨card_pos.mp (by rw [s.j]; decide),fun v hv => (by decide : 4 ≤ 5).trans (s.deg v hv)⟩
  have weak := strong_weak G h hn front
  have cc : Jᶜ.card = 6 := by rw [card_compl,n,s.j]
  have ec : twice G Jᶜ = 24 := by
    have a := degree_count G h J
    have b := degree_count G h Jᶜ
    rw [s.j,s.top] at a
    rw [cc,cut_symm] at b
    omega
  obtain ⟨k,kc,dk⟩ := weak_point G weak (card_pos.mp (by omega))
  have kj := mem_compl.mp kc
  let F := Jᶜ.erase k
  have cf : F.card = 5 := by unfold F; rw [card_erase_of_mem kc,cc]
  have ef : twice G F + 2 * inside G Jᶜ k = 24 := (del G kc).trans ec
  have sf := small_set_cap G h hn F (by omega) (by rw [card_compl,n,cf]; decide)
  have kd : inside G J k = 5 := by have := inside_add G h k J; omega
  have sees := s.join G h hn n kj kd
  have km := s.mx G k
  rw [allDegree G sees,s.x,kd] at km
  obtain ⟨p,ph,q,qm,pq,kp,kq,noTri⟩ := s.edge G (k := k) (by omega)
  have pm := s.hm G ph
  have pj := s.mj G pm
  have qj := s.mj G qm
  have qe : q ∈ J.erase p := mem_erase.mpr ⟨pq.ne.symm,qj⟩
  let T := (J.erase p).erase q
  have tj : T ⊆ J := Subset.trans (erase_subset _ _) (erase_subset _ _)
  have kt : k ∉ T := fun hk => kj (tj hk)
  let D := insert k T
  let L := X.filter (G.Adj q)
  have lx : L ⊆ X := filter_subset _ _
  have xt : X ⊆ T := by
    intro z hz
    have a := s.roots z hz
    have ep : z ≠ p := by intro e; rw [e,s.six G pm] at a; omega
    have eq : z ≠ q := by intro e; rw [e,s.six G qm] at a; omega
    exact mem_erase.mpr ⟨eq,mem_erase.mpr ⟨ep,s.sub hz⟩⟩
  have kD : k ∈ D := mem_insert_self _ _
  have kd' : inside G D k = 5 := by
    have a := inside_erase G pj k
    have b := inside_erase G qe k
    rw [if_neg (mt SimpleGraph.Adj.symm kp)] at a
    rw [if_neg (mt SimpleGraph.Adj.symm kq)] at b
    unfold D T
    rw [ins G kt,if_neg (G.loopless.irrefl k)]
    unfold T
    omega
  have xf : ∀ z ∈ X, ∀ w ∈ X, ¬ G.Adj z w :=
    fun z hz w hw => s.i G (s.sub hz) (s.sub hw) (s.roots z hz) (s.roots w hw)
  have xd : ∀ z ∈ X, inside G D z = 4 ∨ inside G D z = 5 := by
    intro z hz
    have a := inside_erase G pj z
    have b := inside_erase G qe z
    rw [if_pos ((s.dh G ph).2 z hz),s.roots z hz] at a
    unfold D T
    rw [ins G kt,if_pos (sees z hz)]
    unfold T
    split at b <;> omega
  refine ⟨D,L,F,k,?_,?_,Subset.trans lx (Subset.trans xt (subset_insert _ _)),?_,
    fun z hz w hw => xf z (lx hz) w (lx hw),?_,kD,kd',fun z hz => sees z (lx hz),
    ?_,cf,by omega,?_,?_⟩
  · unfold D T
    rw [card_insert_of_notMem kt,card_erase_of_mem qe,card_erase_of_mem pj,s.j]
  · have a := del G pj
    have b := del G qe
    have c := inside_erase G pj q
    rw [s.top,s.six G pm] at a
    rw [s.six G qm,if_pos pq] at c
    unfold D T at kd' ⊢
    rw [ins G kt,if_neg (G.loopless.irrefl k)] at kd'
    rw [twice_insert G kt]
    unfold T at kd' ⊢
    omega
  · simpa only [row] using s.x3 G qm
  · intro z hz
    have a := inside_erase G pj z
    have b := inside_erase G qe z
    rw [if_pos ((s.dh G ph).2 z (lx hz)),s.roots z (lx hz)] at a
    rw [if_pos (mem_filter.mp hz).2] at b
    unfold D T
    rw [ins G kt,if_pos (sees z (lx hz))]
    unfold T
    omega
  · intro z hz
    by_cases zx : z ∈ X
    · exact ⟨by have := xd z zx; omega,fun _ w hw => xf z zx w (lx hw)⟩
    have hi : 5 ≤ inside G D z := by
      rcases mem_insert.mp hz with rfl | zt
      · exact kd'.ge
      have zm : z ∈ M := by rw [s.mdef]; exact mem_sdiff.mpr ⟨tj zt,zx⟩
      have a := inside_erase G pj z
      have b := inside_erase G qe z
      rw [s.six G zm] at a
      unfold D T
      rw [ins G kt]
      unfold T
      by_cases pz : G.Adj p z
      · rw [if_pos pz] at a
        rw [if_neg (noTri z zm pz)] at b
        omega
      · rw [if_neg pz] at a
        split at b <;> omega
    exact ⟨by omega,fun e => by omega⟩
  · intro z hz
    obtain ⟨zk,zc⟩ := mem_erase.mp hz
    exact mem_compl.mpr fun zd => mem_compl.mp zc (tj ((mem_insert.mp zd).resolve_left zk))
  · intro z zd kz
    refine mem_erase.mpr ⟨kz.ne.symm,mem_compl.mpr fun zj => zd (mem_insert_of_mem ?_)⟩
    have zp : z ≠ p := fun e => kp (e ▸ kz)
    have zq : z ≠ q := fun e => kq (e ▸ kz)
    exact mem_erase.mpr ⟨zq,mem_erase.mpr ⟨zp,zj⟩⟩


variable {D L F : Finset V} {k : V}
lemma Finish.witness (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 16) (s : Finish G D L F k) (hx : x ∈ L) :
    ∃ u ∈ F, inside G F u = 3 ∧ ¬ G.Adj u x ∧ ∀ y ∈ L, y ≠ x → G.Adj u y := by
  let B := D.erase x
  have xd := s.sub hx
  have cb : B.card = 8 := by unfold B; rw [card_erase_of_mem xd,s.nine]
  have eb : twice G B = 36 := by
    have a := del G xd
    rw [s.edges,s.marks x hx] at a
    unfold B
    omega
  have dense : Densest G B := by
    intro T ct
    have := small_set_cap G h hn T (by omega) (by rw [card_compl]; omega)
    omega
  have core : Core G B := by
    refine ⟨card_pos.mp (by omega),fun z hz => ?_⟩
    obtain ⟨_,zd⟩ := mem_erase.mp hz
    obtain ⟨d,e⟩ := s.safe z zd
    have a := inside_erase G xd z
    unfold B
    by_cases eq : inside G D z = 4
    · rw [if_neg (mt SimpleGraph.Adj.symm (e eq x hx))] at a
      omega
    · split at a <;> omega
  have cc : Bᶜ.card = 8 := by rw [card_compl,n,cb]
  obtain ⟨u,uc,du⟩ := weak_point G (strong_weak G h hn core) (card_pos.mp (by omega))
  have force : ∀ z ∈ B, inside G B z = 4 → G.Adj u z := by
    intro z hz dz
    have a := swap_bound G h dense hz uc
    by_contra bad
    rw [if_neg (mt SimpleGraph.Adj.symm bad)] at a
    omega
  have kx := s.kL x hx
  have uk := force k (mem_erase.mpr ⟨kx.ne,s.kD⟩) (by
    have a := inside_erase G xd k
    rw [s.kd,if_pos kx.symm] at a
    unfold B
    omega)
  have ud : u ∉ D := by
    intro uD
    have ex : u = x := by
      by_contra! e
      exact mem_compl.mp uc (mem_erase.mpr ⟨e,uD⟩)
    subst u
    have a := inside_erase G xd x
    have b := inside_add G h x B
    rw [s.marks x hx,if_neg (G.loopless.irrefl x)] at a
    unfold B at du b
    omega
  have uf := s.back u ud uk.symm
  have d : 3 ≤ inside G F u := by
    have a := del G uf
    have b := twice_cap G (F.erase u)
    rw [card_erase_of_mem uf,s.five] at b
    rw [s.tight] at a
    omega
  have sub : F ⊆ Bᶜ.erase x := by
    intro z hz
    have zd := mem_compl.mp (s.out hz)
    refine mem_erase.mpr ⟨fun e => zd (e.symm ▸ xd),mem_compl.mpr ?_⟩
    exact fun zb => zd (mem_erase.mp zb).2
  have x' : x ∈ Bᶜ := mem_compl.mpr (notMem_erase _ _)
  have a := inside_erase G x' u
  have b := inside_mono G sub u
  refine ⟨u,uf,by omega,?_,?_⟩
  · intro ux
    rw [if_pos ux.symm] at a
    omega
  · intro y hy ne
    apply force y (mem_erase.mpr ⟨ne,s.sub hy⟩)
    have r := inside_erase G xd y
    rw [s.marks y hy,if_neg (s.free x hx y hy)] at r
    unfold B
    omega

lemma Finish.absurd (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 16) (s : Finish G D L F k) : False := by
  let R := F.filter fun u => inside G F u = 3
  have sub : R ⊆ F := filter_subset _ _
  have c : R.card ≤ 2 := by
    have a : ∀ u ∈ R, inside G F u = 3 := fun _ hu => (mem_filter.mp hu).2
    have b : (∑ u ∈ F \ R, inside G F u) ≤ (F \ R).card • (4:ℕ) := by
      apply sum_le_card_nsmul
      intro u hu
      have uf := (mem_sdiff.mp hu).1
      have d := inside_erase G uf u
      have z := le G (F.erase u) u
      rw [if_neg (G.loopless.irrefl u)] at d
      rw [card_erase_of_mem uf,s.five] at z
      omega
    have t := sum_sdiff (f := inside G F) sub
    rw [sum_congr (rfl : R = R) a,sum_const,smul_eq_mul] at t
    rw [card_sdiff_of_subset sub,s.five,smul_eq_mul] at b
    have d := s.tight
    unfold twice at d
    have e := card_le_card sub
    rw [s.five] at e
    omega
  have u : ∀ z : V, ∃ u : V, z ∈ L →
      u ∈ R ∧ ¬ G.Adj u z ∧ ∀ y ∈ L, y ≠ z → G.Adj u y := by
    intro z
    by_cases hz : z ∈ L
    · obtain ⟨v,hv,d,a,b⟩ := s.witness G h hn n hz
      exact ⟨v,fun _ => ⟨mem_filter.mpr ⟨hv,d⟩,a,b⟩⟩
    · exact ⟨z,fun e => (hz e).elim⟩
  let f := fun z => Classical.choose (u z)
  have hf := fun z => Classical.choose_spec (u z)
  have many := s.many
  obtain ⟨x,hx,y,hy,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show R.card < L.card by omega) (f := f) (fun z hz => (hf z hz).1)
  have a : ¬ G.Adj (f y) y := (hf y hy).2.1
  rw [← e] at a
  exact a ((hf x hx).2.2 y hy ne.symm)

end S16

lemma sixteen (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 16) : False := by
  obtain ⟨A,U,J,s⟩ := layers_of_no_internal G h hn n.ge
  have a : A.card = 8 := by rw [s.order,n]
  have b : 36 ≤ twice G A := by
    have c : U.card • (5:ℕ) ≤ twice G U := card_nsmul_le_sum _ _ _ s.deg₁
    rw [s.first,a,smul_eq_mul,s.edges₁] at c
    obtain ⟨k,hk⟩ := twice_even G A
    omega
  have d := small_set_cap G h hn A (by omega) (by rw [card_compl]; omega)
  have e : twice G A = 36 := by omega
  obtain ⟨X,M,H,I,f⟩ := S16.frame_of_max G h hn n a e s.max₀
    (J := J) (by rw [s.second,a]) (by rw [s.edges₂,e])
  obtain ⟨D,L,F,k,g⟩ := f.finish G h hn n
  exact g.absurd G h hn n

-- Choose a numbering that maximizes a symmetric weighted adjacency sum.
omit [Fintype V] in
lemma degree_label {n : ℕ} (J : Finset V) (d : Fin n → ℕ)
    (h : ∀ k : ℕ, (J.filter fun x => inside G J x = k).card = (univ.filter fun i => d i = k).card) :
    ∃ f : Fin n → V, Function.Injective f ∧ univ.image f = J ∧ ∀ i, inside G J (f i) = d i := by
  classical
  let Q (k : ℕ) := J.filter fun x => inside G J x = k
  let e (k : ℕ) : {i : Fin n // d i = k} ≃ ↥(Q k) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_coe, ← h])
  let f (i : Fin n) := (e (d i) ⟨i, rfl⟩).val
  have fe (k : ℕ) (i : Fin n) (hi : d i = k) : f i = (e k ⟨i, hi⟩).val := by
    subst k
    rfl
  have hf (i : Fin n) : f i ∈ J ∧ inside G J (f i) = d i :=
    mem_filter.mp (e (d i) ⟨i,rfl⟩).property
  refine ⟨f, ?_, ?_, fun i => (hf i).2⟩
  · intro i j hij
    have hd := (hf i).2.symm.trans ((congrArg (inside G J) hij).trans (hf j).2)
    rw [fe _ i hd, fe _ j rfl] at hij
    exact congrArg Subtype.val ((e _).injective (Subtype.ext hij))
  · ext x
    constructor
    · rintro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (hf i).1
    · intro hx
      let y : Q (inside G J x) := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
      let i := (e _).symm y
      refine mem_image.mpr ⟨i.val,mem_univ _,?_⟩
      rw [fe _ _ i.property]
      exact congrArg Subtype.val ((e _).apply_symm_apply y)

namespace Label
variable {n : ℕ}

def rest (i j : Fin n) := univ.filter fun k => k ≠ i ∧ k ≠ j

lemma split {i j : Fin n} (h : j ≠ i) (g : Fin n → ℕ) :
    (∑ k, g k) = g i + g j + ∑ k ∈ rest i j, g k := by
  have hr : rest i j = (univ.erase i).erase j := by
    ext k
    simp [rest, and_comm]
  rw [hr, ← add_sum_erase univ g (mem_univ i),
    ← add_sum_erase (univ.erase i) g (mem_erase.mpr ⟨h,mem_univ _⟩), Nat.add_assoc]

def term (f : Fin n → V) (i j : Fin n) :=
  if G.Adj (f i) (f j) then (2^i.val * 2^j.val : ℕ) else 0

def total (f : Fin n → V) := ∑ i, ∑ j, term G f i j

def row (f : Fin n → V) (i j k : Fin n) :=
  ∑ z ∈ rest i j, if G.Adj (f k) (f z) then (2^z.val : ℕ) else 0

def block (f : Fin n → V) (i j : Fin n) :=
  ∑ x ∈ rest i j, ∑ y ∈ rest i j, term G f x y

omit [Fintype V] [DecidableEq V] in
lemma decomp (f : Fin n → V) {i j : Fin n} (h : j ≠ i) :
    total G f = block G f i j + 2 * term G f i j +
      2 * (2^i.val * row G f i j i + 2^j.val * row G f i j j) := by
  have sym (k l : Fin n) : term G f k l = term G f l k := by
    simp only [term, G.adj_comm (f k) (f l), Nat.mul_comm (2^k.val) (2^l.val)]
  have diag (k : Fin n) : term G f k k = 0 := by simp [term]
  have hr (k : Fin n) : (∑ z ∈ rest i j, term G f k z) = 2^k.val * row G f i j k := by
    rw [row, mul_sum]
    exact sum_congr rfl fun z _ => by simp [term]
  have hc (k : Fin n) : (∑ z ∈ rest i j, term G f z k) = 2^k.val * row G f i j k :=
    (sum_congr rfl fun z _ => sym z k).trans (hr k)
  unfold total block
  rw [split h (fun x => ∑ y, term G f x y)]
  simp only [split h (term G f _), sum_add_distrib, diag, hr, hc, sym j i]
  omega

lemma sort_num {a b x y : ℕ} (h : b < a)
    (he : a * y + b * x ≤ a * x + b * y) : y ≤ x := by
  by_contra! bad
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_lt h
  have hold := Nat.mul_le_mul_left r (Nat.le_of_lt bad)
  rw [hr, Nat.add_mul, Nat.add_mul b r, Nat.one_mul,
      Nat.add_mul (b+r), Nat.add_mul b r, Nat.one_mul] at he
  omega

omit [Fintype V] [DecidableEq V] in
lemma sort_pair (f : Fin n → V) {i j : Fin n} (h : j < i)
    (he : total G (f ∘ Equiv.swap i j) ≤ total G f) :
    row G f i j j ≤ row G f i j i := by
  let g := f ∘ Equiv.swap i j
  have fix (k : Fin n) (hk : k ∈ rest i j) : g k = f k := by
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hk
    simp [g, Equiv.swap_apply_of_ne_of_ne ha hb]
  have hb : block G g i j = block G f i j := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    simp only [term, fix x hx, fix y hy]
  have gi : g i = f j := by simp [g]
  have gj : g j = f i := by simp [g]
  have ht : term G g i j = term G f i j := by
    simp only [term, gi, gj, G.adj_comm (f j) (f i)]
  have hi : row G g i j i = row G f i j j := by
    exact sum_congr rfl fun z hz => by simp only [gi, fix z hz]
  have hj : row G g i j j = row G f i j i := by
    exact sum_congr rfl fun z hz => by simp only [gj, fix z hz]
  rw [decomp G g h.ne, decomp G f h.ne, hb, ht, hi, hj] at he
  apply sort_num (Nat.pow_lt_pow_right (show 1 < 2 by omega) (show j.val < i.val from h))
  omega

end Label

lemma ordered_label {n : ℕ} (J : Finset V) (d : Fin n → ℕ)
    (h : ∀ k : ℕ, (J.filter fun x => inside G J x = k).card = (univ.filter fun i => d i = k).card) :
    ∃ f : Fin n → V, Function.Injective f ∧ univ.image f = J ∧ (∀ i, inside G J (f i) = d i) ∧
      ∀ i j : Fin n, j < i → d i = d j →
        (∑ k : Fin n, if k ≠ i ∧ k ≠ j ∧ G.Adj (f j) (f k) then 2^k.val else 0 : ℕ) ≤
        (∑ k : Fin n, if k ≠ i ∧ k ≠ j ∧ G.Adj (f i) (f k) then 2^k.val else 0 : ℕ) := by
  classical
  let P (f : Fin n → V) := Function.Injective f ∧ univ.image f = J ∧ ∀ i, inside G J (f i) = d i
  have hp : (univ.filter P).Nonempty := by
    obtain ⟨f,hf⟩ := degree_label G J d h
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  obtain ⟨f,hf,hmax⟩ := exists_max_image (univ.filter P) (Label.total G) hp
  obtain ⟨hin,hfJ,hfd⟩ := (mem_filter.mp hf).2
  refine ⟨f,hin,hfJ,hfd,?_⟩
  intro i j hji hd
  have hf' : P (f ∘ Equiv.swap i j) := by
    refine ⟨hin.comp (Equiv.swap i j).injective,?_,?_⟩
    · rw [image_comp, image_univ_of_surjective (Equiv.swap i j).surjective,hfJ]
    · intro k
      rw [Function.comp_apply, hfd]
      by_cases hi : k = i
      · subst k
        rw [Equiv.swap_apply_left,hd]
      by_cases hj : k = j
      · subst k
        rw [Equiv.swap_apply_right,hd]
      rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have e := Label.sort_pair G f hji (hmax _ (mem_filter.mpr ⟨mem_univ _,hf'⟩))
  simpa only [Label.row, Label.rest, sum_filter, and_assoc, ite_and] using e

lemma Label.sum_idx {n : ℕ} (g : ℕ → ℕ) :
    (∑ i : Fin n, g i.val) = ∑ i ∈ range n, g i := by
  refine sum_bij (fun k _ => k.val) (fun k _ => mem_range.mpr k.isLt)
    (fun _ _ _ _ hk => Fin.ext hk) ?_ (fun _ _ => rfl)
  exact fun k hk => ⟨⟨k,mem_range.mp hk⟩,mem_univ _,rfl⟩

lemma ordered_block {n : ℕ} (J : Finset V) (d : ℕ → ℕ)
    (h : ∀ k : ℕ, (J.filter fun x => inside G J x = k).card = ((range n).filter fun i => d i = k).card)
    {x y : V} (hx : x ∉ J) (hy : y ∉ J) (he : x ≠ y) :
    ∃ f : ℕ → V, Set.InjOn f ↑(range (n+2)) ∧ (range n).image f = J ∧
      f n = x ∧ f (n+1) = y ∧ (∀ i < n, inside G J (f i) = d i) ∧
      ∀ i < n, ∀ j < i, d i = d j →
        (∑ k ∈ range n, if k ≠ i ∧ k ≠ j ∧ G.Adj (f j) (f k) then 2^k else 0 : ℕ) ≤
        (∑ k ∈ range n, if k ≠ i ∧ k ≠ j ∧ G.Adj (f i) (f k) then 2^k else 0 : ℕ) := by
  have hc (k : ℕ) : (J.filter fun x => inside G J x = k).card =
      (univ.filter fun i : Fin n => d i.val = k).card := by
    rw [h]
    simpa using (Label.sum_idx (n:=n) (fun i => if d i = k then 1 else 0)).symm
  obtain ⟨g,hg,hJ,hd,ho⟩ := ordered_label G J (fun i : Fin n => d i.val) hc
  let f (i : ℕ) := if hi : i < n then g ⟨i,hi⟩ else if i = n then x else y
  have fg (i : Fin n) : f i.val = g i := by simp [f, i.isLt]
  have fJ : (range n).image f = J := by
    rw [← hJ]
    ext a
    constructor
    · intro ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨⟨i,mem_range.mp hi⟩,mem_univ _,(fg _).symm⟩
    · intro ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,fg _⟩
  have fx : f n = x := by simp [f]
  have fy : f (n+1) = y := by simp [f]
  refine ⟨f,?_,fJ,fx,fy,?_,?_⟩
  · have ne (i : ℕ) (hi : i < n) : f i ≠ x ∧ f i ≠ y := by
      have t : f i ∈ J := fJ ▸ mem_image_of_mem f (mem_range.mpr hi)
      exact ⟨fun e => hx (e ▸ t),fun e => hy (e ▸ t)⟩
    intro i hi j hj e
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    have ai : i < n ∨ i = n ∨ i = n+1 := by omega
    have bj : j < n ∨ j = n ∨ j = n+1 := by omega
    rcases ai with ai|rfl|rfl <;> rcases bj with bj|rfl|rfl
    · exact congrArg Fin.val (hg ((fg ⟨i,ai⟩).symm.trans (e.trans (fg ⟨j,bj⟩))))
    · exact False.elim ((ne i ai).1 (e.trans fx))
    · exact False.elim ((ne i ai).2 (e.trans fy))
    · exact False.elim ((ne j bj).1 (e.symm.trans fx))
    · rfl
    · exact False.elim (he (fx.symm.trans (e.trans fy)))
    · exact False.elim ((ne j bj).2 (e.symm.trans fy))
    · exact False.elim (he (fx.symm.trans (e.symm.trans fy)))
    · rfl
  · intro i hi
    have a := hd ⟨i,hi⟩
    rw [← fg] at a
    exact a
  · intro i hi j hj e
    have hh := ho ⟨i,hi⟩ ⟨j,by omega⟩ hj e
    simp only [← fg, ne_eq, Fin.ext_iff] at hh
    rw [← Label.sum_idx, ← Label.sum_idx]
    exact hh

namespace Label

lemma bits {n m : ℕ} (h : m < 2^n) :
    m = ∑ k : Fin n, if m.testBit k.val then 2^k.val else 0 := by
  rw [sum_idx (fun k => if m.testBit k then 2^k else 0)]
  induction n generalizing m with
  | zero =>
    simp only [Nat.pow_zero] at h
    simp [show m = 0 by omega]
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have hi := ih (m := m/2) (by omega)
    have hs : (∑ k ∈ range n, if m.testBit (k+1) then 2^(k+1) else 0) = m/2 * 2 := by
      conv => rhs; rw [hi, sum_mul]
      exact sum_congr rfl fun k _ => by
        have hb := Nat.testBit_div_two_pow (n:=1) m k
        rw [Nat.pow_one] at hb
        simp [hb, Nat.pow_succ]
    rw [sum_range_succ']
    simp only [Nat.pow_zero, hs,
      ← Nat.mod_two_eq_one_iff_testBit_zero]
    split <;> omega

def mask {n : ℕ} (i j : Fin n) :=
  (2^n-1) ^^^ ((1 <<< i.val) ||| (1 <<< j.val))

lemma mask_bit {n : ℕ} (i j k : Fin n) (a : ℕ) :
    (a &&& mask i j).testBit k.val = true ↔ k ≠ i ∧ k ≠ j ∧ a.testBit k.val = true := by
  simp [mask, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.shiftLeft_eq,
    Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one, k.isLt, Fin.ext_iff]
  tauto

lemma mask_lt {n : ℕ} (i j : Fin n) : mask i j < 2^n := by
  by_contra! h
  obtain ⟨k,hk,hk'⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
  have h1 : ¬ k < n := by omega
  have h2 : i.val ≠ k := by omega
  have h3 : j.val ≠ k := by omega
  simp [mask, Nat.testBit_xor, Nat.testBit_or, Nat.shiftLeft_eq,
    Nat.testBit_two_pow_sub_one, h1,h2,h3] at hk'

lemma mask_order {n : ℕ} (i j : Fin n) (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    {a b : ℕ} (ha : ∀ k : Fin n, a.testBit k.val = true → P k)
    (hb : ∀ k : Fin n, Q k → b.testBit k.val = true)
    (h : (∑ k : Fin n, if k ≠ i ∧ k ≠ j ∧ P k then 2^k.val else 0 : ℕ) ≤
        (∑ k : Fin n, if k ≠ i ∧ k ≠ j ∧ Q k then 2^k.val else 0 : ℕ)) :
    a &&& mask i j ≤ b &&& mask i j := by
  rw [bits (Nat.lt_of_le_of_lt Nat.and_le_right (mask_lt i j) : a &&& mask i j < 2^n),
      bits (Nat.lt_of_le_of_lt Nat.and_le_right (mask_lt i j) : b &&& mask i j < 2^n)]
  refine le_trans ?_ (le_trans h ?_)
  · refine sum_le_sum fun k _ => ?_
    simp only [mask_bit]
    split
    · next hk => rw [if_pos (show k ≠ i ∧ k ≠ j ∧ P k from ⟨hk.1,hk.2.1,ha k hk.2.2⟩)]
    · exact Nat.zero_le _
  · refine sum_le_sum fun k _ => ?_
    simp only [mask_bit]
    split
    · next hk => rw [if_pos (show k ≠ i ∧ k ≠ j ∧ b.testBit k.val = true from ⟨hk.1,hk.2.1,hb k hk.2.2⟩)]
    · exact Nat.zero_le _
end Label

-- Rank the twelve-point sets to avoid completing the remaining five vertices.
namespace Opt

def tri (T : Finset V) : Prop :=
  ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z

def edge (C : Finset V) : Prop :=
  ∃ x ∈ C, ∃ y ∈ C, G.Adj x y

noncomputable def value (K R T : Finset V) : ℕ :=
  4*R.card + (if tri G T then 2 else 0) +
    (if edge G (K.filter fun x => 2 ≤ inside G R x) then 1 else 0)

noncomputable def score (S K : Finset V) : ℕ :=
  value G K (K.filter fun x => inside G S x = 3) (K.filter fun x => inside G S x = 1)

noncomputable def rank (H : Finset V) : ℕ :=
  value G H (H.filter fun x => inside G H x = 5) (H.filter fun x => inside G H x = 7)

omit [Fintype V] [DecidableEq V] in
lemma mono {K R T K' R' T' : Finset V} (hk : K ⊆ K') (hr : R ⊆ R') (ht : T ⊆ T') :
    value G K R T ≤ value G K' R' T' := by
  have a : tri G T → tri G T' := by
    rintro ⟨x,hx,y,hy,z,hz,e⟩
    exact ⟨x,ht hx,y,ht hy,z,ht hz,e⟩
  have sub : (K.filter fun x => 2 ≤ inside G R x) ⊆ K'.filter fun x => 2 ≤ inside G R' x := by
    intro x hx
    obtain ⟨hxp,hxd⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hk hxp,hxd.trans (inside_mono G hr x)⟩
  have b : edge G (K.filter fun x => 2 ≤ inside G R x) →
      edge G (K'.filter fun x => 2 ≤ inside G R' x) := by
    rintro ⟨x,hx,y,hy,e⟩
    exact ⟨x,sub hx,y,sub hy,e⟩
  unfold value
  have cr := card_le_card hr
  apply Nat.add_le_add
  · apply Nat.add_le_add (Nat.mul_le_mul_left _ cr)
    split
    · next h => rw [if_pos (a h)]
    · exact Nat.zero_le _
  split
  · next h => rw [if_pos (b h)]
  · exact Nat.zero_le _

lemma score_le (h : Eight G) (S K : Finset V) (sub : K ⊆ Sᶜ) :
    score G S K ≤ rank G Sᶜ := by
  apply mono G sub
  · intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨sub a,by have := inside_add G h x S; omega⟩
  · intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨sub a,by have := inside_add G h x S; omega⟩

variable (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
  (n : Fintype.card V = 17)

include h hn n in
lemma cap (T : Finset V) (a : 9 ≤ T.card) (b : T.card ≤ 12) :
    twice G T + 46 ≤ 10*T.card := by
  have tc := card_compl T
  have b₁ := small_set_cap G h hn Tᶜ (by omega) (by rw [compl_compl]; omega)
  have b₂ := degree_count G h T
  have b₃ := degree_count G h Tᶜ
  rw [cut_symm] at b₃
  omega

include h hn n in
lemma dense {J : Finset V} (c : J.card = 11) (t : twice G J = 64) : Densest G J := by
  intro S hs
  have := cap G h hn n S (by omega) (by omega)
  omega

include h hn n in
lemma init (hm : ∃ B : Finset V, B.card = 8 ∧ twice G B = 36) :
    ∃ H : Finset V, H.card = 12 ∧ twice G H = 74 ∧ 4 ≤ rank G H := by
  obtain ⟨A,U,J,s⟩ := layers_of_no_internal G h hn (by omega)
  have a := s.order
  have j := s.second
  have t := s.edges₂
  obtain ⟨B,b,e⟩ := hm
  have b₁ := degree_count G h B
  have b₂ := degree_count G h Bᶜ
  rw [cut_symm] at b₂
  have bc := card_compl B
  have e₁ := s.max₀ Bᶜ (by omega)
  have c : Core G J := ⟨card_pos.mp (by omega),fun y hy => (by decide : 4 ≤ 5).trans (s.deg₂ y hy)⟩
  have jc := card_compl J
  obtain ⟨x,hx,dx⟩ := weak_point G (strong_weak G h hn c) (card_pos.mp (by omega))
  have ne := mem_compl.mp hx
  have d₁ := inside_add G h x J
  have d₂ := twice_insert G ne
  have ci := card_insert_of_notMem ne
  have bd := cap G h hn n (insert x J) (by omega) (by omega)
  have xJ := mem_insert_self x J
  have di := inside_erase G xJ x
  simp only [G.loopless.irrefl, ↓reduceIte, zero_add, erase_insert ne] at di
  have lo : 0 < ((insert x J).filter fun y => inside G (insert x J) y = 5).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨xJ,by omega⟩⟩
  refine ⟨insert x J,by omega,by omega,?_⟩
  unfold rank value
  omega

include h hn n in
lemma choose (hm : ∃ B : Finset V, B.card = 8 ∧ twice G B = 36) :
    ∃ (J : Finset V) (x : V), x ∉ J ∧ J.card = 11 ∧ twice G J = 64 ∧
      (∀ y ∈ J, 5 ≤ inside G J y) ∧ inside G J x = 5 ∧
      ∀ S ⊆ insert x J, S.card = 5 → twice G S = 18 →
        score G S (insert x J \ S) ≤ rank G (insert x J) := by
  obtain ⟨H₀,c₀,t₀,r₀⟩ := init G h hn n hm
  let family := univ.filter fun H : Finset V => H.card = 12 ∧ twice G H = 74
  have h₀ : H₀ ∈ family := mem_filter.mpr ⟨mem_univ _,c₀,t₀⟩
  obtain ⟨H,hH,hmax⟩ := exists_max_image family (rank G) ⟨H₀,h₀⟩
  obtain ⟨c,t⟩ := (mem_filter.mp hH).2
  have best : 4 ≤ rank G H := r₀.trans (hmax H₀ h₀)
  have nz : 0 < (H.filter fun y => inside G H y = 5).card := by
    unfold rank value at best
    split at best <;> split at best <;> omega
  obtain ⟨x,hx'⟩ := card_pos.mp nz
  obtain ⟨hx,dx⟩ := mem_filter.mp hx'
  have cj := card_erase_of_mem hx
  have di := inside_erase G hx x
  simp only [G.loopless.irrefl, ↓reduceIte, zero_add] at di
  have tj := twice_insert G (notMem_erase x H)
  rw [insert_erase hx] at tj
  refine ⟨H.erase x,x,notMem_erase _ _,by omega,by omega,?_,by omega,?_⟩
  · intro y hy
    have e := twice_insert G (notMem_erase y (H.erase x))
    rw [insert_erase hy] at e
    have hc := card_erase_of_mem hy
    have bd := cap G h hn n ((H.erase x).erase y) (by omega) (by omega)
    have := inside_mono G (erase_subset y (H.erase x)) y
    omega
  intro S _ sc st
  rw [insert_erase hx]
  have scc := card_compl S
  have ds := degree_count G h S
  have dc := degree_count G h Sᶜ
  rw [cut_symm] at dc
  have sub : H \ S ⊆ Sᶜ := fun _ hz => mem_compl.mpr (mem_sdiff.mp hz).2
  exact (score_le G h S _ sub).trans
    (hmax Sᶜ (mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩))

end Opt

omit [Fintype V] in
lemma Opt.rise {x : V} {J : Finset V} (hx : x ∉ J) (low : ∀ y ∈ J, 5 ≤ inside G J y) :
    rank G (insert x J) ≤
      4*((J.filter fun y => inside G J y = 5).card + 1 -
        inside G (J.filter fun y => inside G J y = 5) x) + 3 := by
  let R := J.filter fun y => inside G J y = 5
  let U := R.filter fun y => G.Adj x y
  let W := (insert x J).filter fun y => inside G (insert x J) y = 5
  have sub : W ⊆ insert x (R \ U) := by
    intro y hy
    obtain ⟨hy',dy⟩ := mem_filter.mp hy
    rcases mem_insert.mp hy' with rfl|a
    · exact mem_insert_self _ _
    have b := low _ a
    have e := inside_erase G (mem_insert_self x J) y
    rw [erase_insert hx] at e
    split at e
    · omega
    exact mem_insert_of_mem (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨a,by omega⟩, fun h => (by assumption : ¬ G.Adj x y) (mem_filter.mp h).2⟩)
  have u : U ⊆ R := filter_subset _ _
  have e : U.card = inside G R x := by simp [U, inside]
  have c := card_le_card sub
  have d : x ∉ R \ U := fun h => hx (mem_filter.mp (mem_sdiff.mp h).1).1
  rw [card_insert_of_notMem d, card_sdiff_of_subset u, e] at c
  have q := card_le_card u
  rw [e] at q
  unfold rank value
  change 4 * W.card + _ + _ ≤ 4 * (R.card + 1 - inside G R x) + 3
  split <;> split <;> omega

-- Rows have thirteen bits. Board a stores known edges and b stores known nonedges.
namespace Census

def row (a i : ℕ) := (a >>> (13*i)) &&& 8191
def high (b i : ℕ) := 8191 ^^^ row b i
def bitPair (i j : ℕ) := 1 <<< (13*i+j) ||| 1 <<< (13*j+i)
def bound (d i : ℕ) := (d >>> (4*i)) &&& 15
def spanMask (i : ℕ) := if i == 12 then 4095 else 2047
def foldBits (m k : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun i t => if m.testBit i then t + f i else t) k
def lookup (x : ℕ) :=
  (0x76656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*x)) &&& 15

def pop (m : ℕ) := lookup (m%128) + lookup ((m >>> 7)%64)

lemma pop_correct (m : ℕ) : pop m = foldBits m 13 (fun _ => 1) := by
  have splitBits (x i j : ℕ) :
      foldBits x (i+j) (fun _ => 1) =
        foldBits x i (fun _ => 1) + foldBits (x >>> i) j (fun _ => 1) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change (if x.testBit (i+j) then foldBits x (i+j) (fun _ => 1) + 1 else
        foldBits x (i+j) (fun _ => 1)) =
          foldBits x i (fun _ => 1) + (if (x >>> i).testBit j then
            foldBits (x >>> i) j (fun _ => 1) + 1 else foldBits (x >>> i) j (fun _ => 1))
      rw [Nat.testBit_shiftRight,ih]
      split <;> simp [Nat.add_assoc]
  have clipBits (x k j : ℕ) (h : j ≤ k) :
      foldBits (x % 2^k) j (fun _ => 1) = foldBits x j (fun _ => 1) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change (if (x % 2^k).testBit j then foldBits (x % 2^k) j (fun _ => 1) + 1 else
        foldBits (x % 2^k) j (fun _ => 1)) =
          (if x.testBit j then foldBits x j (fun _ => 1) + 1 else foldBits x j (fun _ => 1))
      rw [ih (by omega),Nat.testBit_mod_two_pow]
      simp [show j < k by omega]
  have t : ∀ i : Fin 128, lookup i.val = foldBits i.val 7 (fun _ => 1) := by decide +kernel
  have u : ∀ i : Fin 64, lookup i.val = foldBits i.val 6 (fun _ => 1) := by decide +kernel
  have p := t ⟨m % 128,Nat.mod_lt _ (by decide)⟩
  have q := u ⟨(m >>> 7) % 64,Nat.mod_lt _ (by decide)⟩
  exact ((congrArg₂ Nat.add p q).trans
    (congrArg₂ Nat.add (clipBits m 7 7 le_rfl) (clipBits (m >>> 7) 6 6 le_rfl))).trans
      (splitBits m 7 6).symm


def minD (m a k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun i t => t && (!(m.testBit i) || 4 ≤ pop (row a i &&& m))) k

def wrongDegree (d a b i : ℕ) : Bool :=
  i < 13 && (pop (high b i &&& spanMask i) < bound d i ||
    (i < 11 && bound d i < pop (row a i &&& 2047)))
def wrongOrder (d a b i j : ℕ) : Bool :=
  let z := 2047 ^^^ ((1 <<< i) ||| (1 <<< j))
  i < 11 && j < i && bound d i == bound d j &&
    (high b i &&& z) < (row a j &&& z)
def noTriangle (r l a b x y z : ℕ) : Bool :=
  let p := r ^^^ (1 <<< x)
  let q := p ||| (row a x &&& l)
  let u := p ||| (high b x &&& l)
  x < 11 && y < 11 && z < 11 && r.testBit x && q.testBit y && q.testBit z &&
    (row a y).testBit z && (high b y &&& high b z &&& u) == 0
def tooMany (budget a b m : ℕ) : Bool :=
  let k := pop m
  if k == 9 then
    let i := if m.testBit 12 then 12 else 11
    let s := m &&& spanMask i
    let extra := 5 - pop (high b i &&& (spanMask i ^^^ s))
    m.testBit i && budget < foldBits s 13 (fun v => pop (row a v &&& s)) +
      2 * max extra (pop (row a i &&& s))
  else
    k < 9 && minD m a 13 && 10*k + budget < 90 + foldBits m 13 (fun v => pop (row a v &&& m)) &&
      0 < k

def points (m : ℕ) := (range 13).filter (fun i => m.testBit i)
lemma point {m i : ℕ} : i ∈ points m ↔ i < 13 ∧ m.testBit i = true := by
  simp [points]

lemma fold_eq (m : ℕ) (f : ℕ → ℕ) : foldBits m 13 f = ∑ i ∈ points m, f i := by
  suffices ∀ k, foldBits m k f = ∑ i ∈ range k, if m.testBit i then f i else 0 by
    rw [points, sum_filter, this]
  intro k
  induction k with
  | zero => simp [foldBits]
  | succ k ih =>
    rw [sum_range_succ, ← ih]
    change (if m.testBit k then foldBits m k f + f k else foldBits m k f) = _
    split <;> simp

lemma pop_eq (m : ℕ) : pop m = (points m).card := by simp [pop_correct, fold_eq]

lemma points_inter (m k : ℕ) : points (m &&& k) = points m ∩ points k := by
  ext i
  simp only [point, mem_inter, Nat.testBit_and, Bool.and_eq_true]
  tauto

lemma full (k : ℕ) (hk : k ≤ 13) : points (2^k-1) = range k := by
  ext i
  simp only [point, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, mem_range]
  omega

lemma md_ok {m a : ℕ} (t : minD m a 13 = true) :
    ∀ v ∈ points m, 4 ≤ pop (row a v &&& m) := by
  suffices ∀ k, minD m a k = true → ∀ v < k, m.testBit v = true → 4 ≤ pop (row a v &&& m)
    from fun v hv => this 13 t v (point.mp hv).1 (point.mp hv).2
  intro k
  induction k with
  | zero => intro _ v hv; omega
  | succ k ih =>
    intro h v hv e
    change (minD m a k && (!(m.testBit k) || 4 ≤ pop (row a k &&& m))) = true at h
    obtain ⟨u,w⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with lt|rfl
    · exact ih u v lt e
    simpa [e] using w

def Fits (f : ℕ → V) (a b : ℕ) : Prop :=
  ∀ i < 13, ∀ j < 13, ((row a i).testBit j = true → G.Adj (f i) (f j)) ∧
    (G.Adj (f i) (f j) → (high b i).testBit j = true)

lemma row_bit {j : ℕ} (h : j < 13) (a i : ℕ) :
    (row a i).testBit j = a.testBit (13*i+j) := by
  simp only [row, show 8191 = 2^13-1 by decide, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight, h, decide_true, Bool.and_true]

lemma high_bit {j : ℕ} (h : j < 13) (b i : ℕ) :
    (high b i).testBit j = !b.testBit (13*i+j) := by
  simp only [high, row_bit h, show 8191 = 2^13-1 by decide, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, h, decide_true]
  cases b.testBit (13*i+j) <;> rfl

lemma pair_bit {i j x y : ℕ} (hj : j < 13) (hi : i < 13) (hy : y < 13) :
    (bitPair i j).testBit (13*x+y) = true ↔ (x=i ∧ y=j) ∨ (x=j ∧ y=i) := by
  simp only [bitPair, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq]
  omega

variable {f : ℕ → V} {a b d r l : ℕ}
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma branch (h : Fits G f a b) {i j : ℕ} (hi : i < 13) (hj : j < 13) :
    Fits G f (a ||| bitPair i j) b ∨ Fits G f a (b ||| bitPair i j) := by
  by_cases e : G.Adj (f i) (f j)
  · left
    intro x hx y hy
    refine ⟨?_,(h x hx y hy).2⟩
    rw [row_bit hy, Nat.testBit_or, Bool.or_eq_true, pair_bit hj hi hy]
    rintro (q|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact (h x hx y hy).1 (by rwa [row_bit hy])
    · exact e
    · exact e.symm
  right
  intro x hx y hy
  refine ⟨(h x hx y hy).1,fun p => ?_⟩
  have q := (h x hx y hy).2 p
  have ne : (bitPair i j).testBit (13*x+y) ≠ true := by
    rw [Ne, pair_bit hj hi hy]
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact e p
    · exact e p.symm
  rw [high_bit hy] at q
  simp [high_bit hy, Nat.testBit_or, Bool.eq_false_iff.mpr ne, q]

-- Semantic conditions on a labelled set. Only the upper budget needs optimality.
variable {budget : ℕ}

def Q (f : ℕ → V) (d x y : ℕ) : Prop :=
  (bound d y = 5 ∧ x ≠ y) ∨ (bound d y = 6 ∧ G.Adj (f x) (f y))

structure Data (f : ℕ → V) (d r l budget : ℕ) : Prop where
  inj : Set.InjOn f ↑(range 13)
  R : ∀ i < 11, r.testBit i = true ↔ bound d i = 5
  L : ∀ i < 11, l.testBit i = true ↔ bound d i = 6
  rowLow : ∀ i < 13, bound d i ≤ inside G ((points (spanMask i)).image f) (f i)
  rowHigh : ∀ i < 11, inside G ((range 11).image f) (f i) ≤ bound d i
  ord : ∀ a b, Fits G f a b → ∀ i j, wrongOrder d a b i j ≠ true
  tri : ∀ x < 11, bound d x = 5 → ∀ y < 11, ∀ z < 11, Q G f d x y → Q G f d x z →
    G.Adj (f y) (f z) → ∃ w < 11, Q G f d x w ∧ G.Adj (f y) (f w) ∧ G.Adj (f z) (f w)
  cap : ∀ S : Finset V, S.card = 9 → twice G S ≤ budget
  core : ∀ S : Finset V, S.card < 9 → Core G S → twice G S + 90 ≤ 10*S.card + budget
  best : budget = 44 →
    twice G ((range 11).image f) = 64 ∧ twice G ((range 12).image f) = 74 ∧
    (∀ v ∈ (range 11).image f, 5 ≤ inside G ((range 11).image f) v) ∧
    (∀ S ⊆ (range 12).image f, S.card = 5 → twice G S = 18 →
        Opt.score G S ((range 12).image f \ S) ≤ Opt.rank G ((range 12).image f))
  extra : ∀ i, i = 11 ∨ i = 12 → 5 ≤ bound d i

omit [Fintype V] in
lemma injM (t : Data G f d r l budget) (m : ℕ) : Set.InjOn f ↑(points m) :=
  t.inj.mono (show (↑(points m) : Set ℕ) ⊆ ↑(range 13) from
    fun _ e => (mem_filter.mp e).1)

omit [Fintype V] in
lemma pop_le (t : Data G f d r l budget) (h : Fits G f a b) (m i : ℕ) (hi : i < 13) :
    pop (row a i &&& m) ≤ inside G ((points m).image f) (f i) := by
  rw [pop_eq, points_inter, inside, sum_image (injM G t m), sum_boole, Nat.cast_id]
  apply card_le_card
  intro j hj
  obtain ⟨u,v⟩ := mem_inter.mp hj
  obtain ⟨hj',e⟩ := point.mp u
  exact mem_filter.mpr ⟨v,(h i hi j hj').1 e⟩

omit [Fintype V] in
lemma le_pop (t : Data G f d r l budget) (h : Fits G f a b) (m i : ℕ) (hi : i < 13) :
    inside G ((points m).image f) (f i) ≤ pop (high b i &&& m) := by
  rw [pop_eq, points_inter, inside, sum_image (injM G t m), sum_boole, Nat.cast_id]
  apply card_le_card
  intro j hj
  obtain ⟨u,v⟩ := mem_filter.mp hj
  have hj' := (point.mp u).1
  exact mem_inter.mpr ⟨point.mpr ⟨hj',(h i hi j hj').2 v⟩,u⟩

omit [Fintype V] in
lemma degree_ok (t : Data G f d r l budget) (h : Fits G f a b) (i : ℕ) :
    wrongDegree d a b i ≠ true := by
  simp only [Ne, wrongDegree, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  rintro ⟨hi,lo|⟨hj,hg⟩⟩
  · exact lo.not_ge ((t.rowLow i hi).trans (le_pop G t h _ _ hi))
  · have u := pop_le G t h 2047 i hi
    rw [show points 2047 = range 11 from full 11 (by decide)] at u
    exact hg.not_ge (u.trans (t.rowHigh i hj))

omit [Fintype V] in
lemma qbit (t : Data G f d r l budget) {x y : ℕ} (hx : x < 11) (hy : y < 11)
    (b5 : bound d x = 5) (m : ℕ) :
    ((r ^^^ (1 <<< x)) ||| (m &&& l)).testBit y = true ↔
    (bound d y = 5 ∧ x ≠ y) ∨ (bound d y = 6 ∧ m.testBit y = true) := by
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases e : x = y
  · subst y
    have u := (t.R x hx).mpr b5
    have v : l.testBit x ≠ true := fun p => by have := (t.L x hx).mp p;omega
    simp [u,v,b5]
  · simp [e,t.R y hy,t.L y hy,and_comm]

omit [Fintype V] in
lemma tri_ok (t : Data G f d r l budget) (h : Fits G f a b) (x y z : ℕ) :
    noTriangle r l a b x y z ≠ true := by
  simp only [Ne, noTriangle, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rintro ⟨⟨⟨⟨⟨⟨⟨hx,hy⟩,hz⟩,bx⟩,by1⟩,bz⟩,e⟩,no⟩
  have dx := (t.R x hx).mp bx
  have hx' : x < 13 := by omega
  have qp (v : ℕ) (hv : v < 11)
      (p : ((r ^^^ (1 <<< x)) ||| (row a x &&& l)).testBit v = true) : Q G f d x v :=
    ((qbit G t hx hv dx _).mp p).imp_right
      (fun ⟨s,u⟩ => ⟨s,(h x hx' v (by omega)).1 u⟩)
  obtain ⟨w,hw,q,u,v⟩ := t.tri x hx dx y hy z hz (qp y hy by1) (qp z hz bz)
    ((h y (by omega) z (by omega)).1 e)
  have hw' : w < 13 := by omega
  have mq := (qbit G t hx hw dx (high b x)).mpr (Or.imp_right
    (fun ⟨s,k⟩ => ⟨s,(h x hx' w hw').2 k⟩) q)
  have p := congrArg (fun k : ℕ => k.testBit w) no
  simp only [Nat.testBit_and, mq, (h y (by omega) w hw').2 u,
    (h z (by omega) w hw').2 v, Nat.zero_testBit, Bool.and_true] at p
  contradiction

omit [Fintype V] in
lemma edge_le (t : Data G f d r l budget) (h : Fits G f a b) (m : ℕ) :
    foldBits m 13 (fun v => pop (row a v &&& m)) ≤ twice G ((points m).image f) := by
  rw [fold_eq, twice, sum_image (injM G t m)]
  exact sum_le_sum fun i hi => pop_le G t h m i (point.mp hi).1

omit [Fintype V] in
lemma min_confirm (t : Data G f d r l budget) (h : Fits G f a b) (m : ℕ)
    (p : 0 < pop m) (q : minD m a 13 = true) : Core G ((points m).image f) := by
  rw [pop_eq] at p
  refine ⟨(card_pos.mp p).image _,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (md_ok q i hi).trans (pop_le G t h m i (point.mp hi).1)

lemma span_points {i : ℕ} (hi : i = 11 ∨ i = 12) : points (spanMask i) = range i := by
  rcases hi with rfl|rfl
  · exact full 11 (by decide)
  · exact full 12 (by decide)

omit [Fintype V] in
lemma extra_le (t : Data G f d r l budget) (h : Fits G f a b) {i : ℕ} (hi : i = 11 ∨ i = 12)
    {s : ℕ} (sub : points s ⊆ range i) :
    5 - pop (high b i &&& (spanMask i ^^^ s)) ≤ inside G ((points s).image f) (f i) := by
  have lo := (t.extra i hi).trans (t.rowLow i (by omega))
  rw [span_points hi] at lo
  have dt : points (spanMask i ^^^ s) = range i \ points s := by
    ext v
    rw [← span_points hi, mem_sdiff]
    rw [← span_points hi] at sub
    have e := @sub v
    simp only [point,Nat.testBit_xor] at e ⊢
    cases e1 : (spanMask i).testBit v <;> cases e2 : s.testBit v <;>
      simp [e1,e2] at e ⊢
    tauto
  have u := le_pop G t h (spanMask i ^^^ s) i (by omega)
  rw [dt] at u
  have rowSum : inside G ((range i \ points s).image f) (f i) +
      inside G ((points s).image f) (f i) = inside G ((range i).image f) (f i) := by
    have cut : Set.InjOn f ↑(range i) :=
      t.inj.mono (show (↑(range i) : Set ℕ) ⊆ ↑(range 13) from
        fun x hx => mem_range.mpr (by have := mem_range.mp hx;omega))
    have small : Set.InjOn f ↑(range i \ points s) :=
      cut.mono (show (↑(range i \ points s) : Set ℕ) ⊆ ↑(range i) from
        fun _ hx => (mem_sdiff.mp hx).1)
    rw [inside, inside, inside, sum_image small, sum_image (injM G t s), sum_image cut]
    exact sum_sdiff sub
  omega

omit [Fintype V] in
lemma cap_ok (t : Data G f d r l budget) (h : Fits G f a b) (m : ℕ) :
    tooMany budget a b m ≠ true := by
  intro bad
  unfold tooMany at bad
  dsimp only at bad
  split at bad
  · rename_i k
    let i := if m.testBit 12 then 12 else 11
    let s := m &&& spanMask i
    have hi : i = 11 ∨ i = 12 := by unfold i; split <;> simp
    have ih : i < 13 := by omega
    obtain ⟨bit,cap⟩ := Bool.and_eq_true_iff.mp bad
    have im := point.mpr (show i < 13 ∧ m.testBit i = true from ⟨ih,bit⟩)
    have sub : points s ⊆ range i := by
      unfold s
      rw [points_inter, span_points hi]
      exact inter_subset_right
    have er : points s = (points m).erase i := by
      unfold s
      rw [points_inter, span_points hi]
      ext v
      rw [mem_inter,mem_range,mem_erase]
      have ord : v ∈ points m → v ≤ i := by
        intro e
        obtain ⟨p,q⟩ := point.mp e
        by_cases v12 : v = 12
        · subst v; simp [i,q]
        omega
      exact ⟨fun p => ⟨p.2.ne,p.1⟩,fun p => ⟨p.2,lt_of_le_of_ne (ord p.2) p.1⟩⟩
    have ct : (points s).card = 8 := by
      rw [er, card_erase_of_mem im, ← pop_eq]
      exact congrArg (fun k : ℕ => k-1) (beq_iff_eq.mp k)
    have out : f i ∉ (points s).image f := by
      intro p
      obtain ⟨v,hv,eq⟩ := mem_image.mp p
      have lt := mem_range.mp (sub hv)
      exact lt.ne (t.inj (mem_range.mpr (by omega)) (mem_range.mpr ih) eq)
    have e := t.cap (insert (f i) ((points s).image f)) (by
      rw [card_insert_of_notMem out, card_image_of_injOn (injM G t s), ct])
    rw [twice_insert G out] at e
    have z := max_le (extra_le G t h hi sub) (pop_le G t h s i ih)
    exact (of_decide_eq_true cap).not_ge
      (le_trans (Nat.add_le_add (edge_le G t h s) (Nat.mul_le_mul_left 2 z)) e)
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at bad
    obtain ⟨⟨⟨low,md⟩,u⟩,p⟩ := bad
    have c := t.core _ (by rw [card_image_of_injOn (injM G t m), ← pop_eq]; exact low)
      (min_confirm G t h m p md)
    rw [card_image_of_injOn (injM G t m), ← pop_eq] at c
    have := edge_le G t h m
    omega

def Safe (d r l budget a b : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj]
    (g : ℕ → W), Data K g d r l budget → Fits K g a b → False

lemma fork {d r l budget a b : ℕ} (i j : ℕ) (hi : i < 13) (hj : j < 13)
    (yes : Safe d r l budget (a ||| bitPair i j) b) (no : Safe d r l budget a (b ||| bitPair i j)) :
    Safe d r l budget a b := by
  intro W _ _ K _ g t h
  exact (branch K h hi hj).elim (yes K g t) (no K g t)

def Start (d r l b : ℕ) : Prop :=
  (∀ i : Fin 11, (r.testBit i.val = true ↔ bound d i.val = 5) ∧
    (l.testBit i.val = true ↔ bound d i.val = 6)) ∧
  (∀ i j : Fin 13, (high b i.val).testBit j.val = true ∨ i.val = j.val ∨
    (i.val < 11 ∧ j.val < 11 ∧ bound d i.val = 5 ∧ bound d j.val = 5)) ∧
  bound d 11 = 5 ∧ bound d 12 = 5

def Covered (budget d : ℕ) : Prop := ∃ r l b, Start d r l b ∧ Safe d r l budget 0 b

omit [Fintype V] [DecidableEq V] in
lemma order_ok {dcode lo hi : ℕ} {g : ℕ → V}
    (h : ∀ i < 11, ∀ j < i, bound dcode i = bound dcode j →
        (∑ k ∈ range 11, if k ≠ i ∧ k ≠ j ∧ G.Adj (g j) (g k) then 2^k else 0 : ℕ) ≤
        (∑ k ∈ range 11, if k ≠ i ∧ k ≠ j ∧ G.Adj (g i) (g k) then 2^k else 0 : ℕ))
    (hf : Fits G g lo hi) (i j : ℕ) : wrongOrder dcode lo hi i j ≠ true := by
  intro bad
  simp only [wrongOrder, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at bad
  obtain ⟨⟨⟨hi',hj⟩,hd⟩,lt⟩ := bad
  have hr := h i hi' j hj hd
  rw [← Label.sum_idx, ← Label.sum_idx] at hr
  apply Nat.not_lt_of_le _ lt
  apply Label.mask_order (a:=row lo j) (b:=high hi i) (n:=11) ⟨i,hi'⟩ ⟨j,by omega⟩
    (fun k => G.Adj (g j) (g k.val)) (fun k => G.Adj (g i) (g k.val))
  · exact fun k => (hf j (by omega) k.val (by omega)).1
  · exact fun k => (hf i (by omega) k.val (by omega)).2
  · simpa only [ne_eq, Fin.ext_iff] using hr

-- The degree histogram leaves five possibilities for budget 42 and nine for 44.
def freq {α : Type} (S : Finset α) (f : α → ℕ) (k : ℕ) := (S.filter fun w => f w = k).card

lemma freq_out {α : Type} {S : Finset α} {f : α → ℕ}
    (lo : ∀ x ∈ S, 5 ≤ f x) (hi : ∀ x ∈ S, f x ≤ 8)
    {k : ℕ} (out : k < 5 ∨ 8 < k) : freq S f k = 0 := by
  apply card_eq_zero.mpr
  apply filter_false_of_mem
  intro z hz
  have := lo z hz
  have := hi z hz
  omega

lemma freq_sum {α : Type} {S : Finset α} {f : α → ℕ}
    (lo : ∀ x ∈ S, 5 ≤ f x) (hi : ∀ x ∈ S, f x ≤ 8) :
    freq S f 5 + freq S f 6 + freq S f 7 + freq S f 8 = S.card ∧
    5 * freq S f 5 + 6 * freq S f 6 + 7 * freq S f 7 + 8 * freq S f 8 = ∑ x ∈ S, f x := by
  have r (k : ℕ) : freq S f k = ∑ x ∈ S, if f x = k then 1 else 0 := by simp [freq]
  simp only [r, mul_sum, ← sum_add_distrib]
  have a : S.card = ∑ _ ∈ S, (1:ℕ) := by simp
  constructor
  · rw [a]
    apply sum_congr rfl
    intro z hz
    have := lo z hz
    have := hi z hz
    have : f z = 5 ∨ f z = 6 ∨ f z = 7 ∨ f z = 8 := by omega
    rcases this with d|d|d|d <;> rw [d] <;> decide
  · apply sum_congr rfl
    intro z hz
    have := lo z hz
    have := hi z hz
    have : f z = 5 ∨ f z = 6 ∨ f z = 7 ∨ f z = 8 := by omega
    rcases this with d|d|d|d <;> rw [d] <;> decide

omit [Fintype V] in
lemma freq_roots {J : Finset V} (c : J.card = 11)
    (ind : ∀ x ∈ J, ∀ y ∈ J, inside G J x = 5 → inside G J y = 5 → ¬ G.Adj x y) :
    freq J (inside G J) 5 ≤ 6 := by
  let R := J.filter fun x => inside G J x = 5
  change R.card ≤ 6
  by_contra! bad
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨xj,xd⟩ := mem_filter.mp hx
  have sub : J.filter (G.Adj x) ⊆ J \ R := by
    intro y hy
    obtain ⟨yj,xy⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨yj,fun yr => ind x xj y yj xd (mem_filter.mp yr).2 xy⟩
  have b := card_le_card sub
  rw [card_sdiff_of_subset (show R ⊆ J from filter_subset _ _),c] at b
  have e : (J.filter (G.Adj x)).card = 5 := by simpa [inside] using xd
  omega

def Table (d a b c e : ℕ) : Prop :=
  (∀ i ∈ range 11, 5 ≤ bound d i ∧ bound d i ≤ 8) ∧
  freq (range 11) (bound d) 5 = a ∧ freq (range 11) (bound d) 6 = b ∧
  freq (range 11) (bound d) 7 = c ∧ freq (range 11) (bound d) 8 = e

lemma table_ok {α : Type} {S : Finset α} {f : α → ℕ}
    (lo : ∀ x ∈ S, 5 ≤ f x) (hi : ∀ x ∈ S, f x ≤ 8)
    {d a b c e : ℕ} (t : Table d a b c e)
    (fa : freq S f 5 = a) (fb : freq S f 6 = b)
    (fc : freq S f 7 = c) (fe : freq S f 8 = e) :
    ∀ k, (S.filter fun x => f x = k).card = ((range 11).filter fun i => bound d i = k).card := by
  intro k
  change freq S f k = freq (range 11) (bound d) k
  obtain ⟨u,v,w,y,z⟩ := t
  have r : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k < 5 ∨ 8 < k := by omega
  rcases r with rfl|rfl|rfl|rfl|o
  · exact fa.trans v.symm
  · exact fb.trans w.symm
  · exact fc.trans y.symm
  · exact fe.trans z.symm
  · rw [freq_out lo hi o, freq_out (fun i h => (u i h).1) (fun i h => (u i h).2) o]


set_option maxHeartbeats 800000 in
omit [Fintype V] in
lemma degree_cases {J : Finset V} (c : J.card = 11) (t : twice G J ≤ 62)
    (low : ∀ x ∈ J, 5 ≤ inside G J x) (hi : ∀ x ∈ J, inside G J x ≤ 8)
    (ind : ∀ x ∈ J, ∀ y ∈ J, inside G J x = 5 → inside G J y = 5 → ¬ G.Adj x y) :
    ∃ d : ℕ, (d = 0x5555555566666 ∨
      d = 0x5555556666666 ∨
      d = 0x5555555666667 ∨
      d = 0x5555555566677 ∨
      d = 0x5555555566668) ∧
      ∀ k, (J.filter fun x => inside G J x = k).card =
        ((range 11).filter fun i => bound d i = k).card := by
  obtain ⟨size,total⟩ := freq_sum low hi
  change _ = twice G J at total
  have roots := freq_roots G c ind
  obtain ⟨n,ev⟩ := twice_even G J
  let tag := 100*twice G J + 10*freq J (inside G J) 5 + freq J (inside G J) 8
  have each : tag = 6060 ∨ tag = 6240 ∨ tag = 6250 ∨ tag = 6260 ∨ tag = 6261 := by
    unfold tag
    have ca : n = 30 ∨ n = 31 := by omega
    have cb : freq J (inside G J) 8 = 0 ∨ freq J (inside G J) 8 = 1 := by omega
    rcases ca with i|i <;> rcases cb with j|j <;> omega
  unfold tag at each
  rcases each with q|q|q|q|q
  · exact ⟨0x5555555566666, by decide +kernel,
      table_ok low hi (a := 6) (b := 5) (c := 0) (e := 0)
        (by unfold Table; decide +kernel) (by omega) (by omega) (by omega) (by omega)⟩
  · exact ⟨0x5555556666666, by decide +kernel,
      table_ok low hi (a := 4) (b := 7) (c := 0) (e := 0)
        (by unfold Table; decide +kernel) (by omega) (by omega) (by omega) (by omega)⟩
  · exact ⟨0x5555555666667, by decide +kernel,
      table_ok low hi (a := 5) (b := 5) (c := 1) (e := 0)
        (by unfold Table; decide +kernel) (by omega) (by omega) (by omega) (by omega)⟩
  · exact ⟨0x5555555566677, by decide +kernel,
      table_ok low hi (a := 6) (b := 3) (c := 2) (e := 0)
        (by unfold Table; decide +kernel) (by omega) (by omega) (by omega) (by omega)⟩
  · exact ⟨0x5555555566668, by decide +kernel,
      table_ok low hi (a := 6) (b := 4) (c := 0) (e := 1)
        (by unfold Table; decide +kernel) (by omega) (by omega) (by omega) (by omega)⟩

set_option maxHeartbeats 800000 in
omit [Fintype V] in
lemma degree_cases64 {J : Finset V} (c : J.card = 11) (t : twice G J = 64)
    (low : ∀ x ∈ J, 5 ≤ inside G J x) (hi : ∀ x ∈ J, inside G J x ≤ 8)
    (ind : ∀ x ∈ J, ∀ y ∈ J, inside G J x = 5 → inside G J y = 5 → ¬ G.Adj x y) :
    ∃ d : ℕ, (d = 0x5555666666666 ∨
      d = 0x5555566766666 ∨
      d = 0x5555556666677 ∨
      d = 0x5555555666777 ∨
      d = 0x5555555567777 ∨
      d = 0x5555556866666 ∨
      d = 0x5555555666678 ∨
      d = 0x5555555566778 ∨
      d = 0x5555555566688) ∧
      ∀ k, (J.filter fun x => inside G J x = k).card =
        ((range 11).filter fun i => bound d i = k).card := by
  obtain ⟨size,total⟩ := freq_sum low hi
  change _ = twice G J at total
  have roots := freq_roots G c ind
  let tag := 100*twice G J + 10*freq J (inside G J) 5 + freq J (inside G J) 8
  have each : tag = 6420 ∨ tag = 6430 ∨ tag = 6440 ∨ tag = 6450 ∨ tag = 6460 ∨ tag = 6441 ∨ tag = 6451 ∨ tag = 6461 ∨ tag = 6462 := by
    unfold tag
    have cb : freq J (inside G J) 8 = 0 ∨ freq J (inside G J) 8 = 1 ∨
        freq J (inside G J) 8 = 2 := by omega
    rcases cb with j|j|j <;> omega
  unfold tag at each
  rcases each with q|q|q|q|q|q|q|q|q
  · exact ⟨0x5555666666666, by decide +kernel,
      table_ok low hi (a := 2) (b := 9) (c := 0) (e := 0)
        (by unfold Table; decide +kernel) (by omega) (by omega) (by omega) (by omega)⟩
  · exact ⟨0x5555566766666, by decide +kernel,
      table_ok low hi (a := 3) (b := 7) (c := 1) (e := 0)
        (by unfold Table; decide +kernel) (by omega) (by omega) (by omega) (by omega)⟩
  · exact ⟨0x5555556666677, by decide +kernel,
      table_ok low hi (a := 4) (b := 5) (c := 2) (e := 0)
        (by unfold Table; decide +kernel) (by omega) (by omega) (by omega) (by omega)⟩
  · exact ⟨0x5555555666777, by decide +kernel,
      table_ok low hi (a := 5) (b := 3) (c := 3) (e := 0)
        (by unfold Table; decide +kernel) (by omega) (by omega) (by omega) (by omega)⟩
  · exact ⟨0x5555555567777, by decide +kernel,
      table_ok low hi (a := 6) (b := 1) (c := 4) (e := 0)
        (by unfold Table; decide +kernel) (by omega) (by omega) (by omega) (by omega)⟩
  · exact ⟨0x5555556866666, by decide +kernel,
      table_ok low hi (a := 4) (b := 6) (c := 0) (e := 1)
        (by unfold Table; decide +kernel) (by omega) (by omega) (by omega) (by omega)⟩
  · exact ⟨0x5555555666678, by decide +kernel,
      table_ok low hi (a := 5) (b := 4) (c := 1) (e := 1)
        (by unfold Table; decide +kernel) (by omega) (by omega) (by omega) (by omega)⟩
  · exact ⟨0x5555555566778, by decide +kernel,
      table_ok low hi (a := 6) (b := 2) (c := 2) (e := 1)
        (by unfold Table; decide +kernel) (by omega) (by omega) (by omega) (by omega)⟩
  · exact ⟨0x5555555566688, by decide +kernel,
      table_ok low hi (a := 6) (b := 3) (c := 0) (e := 2)
        (by unfold Table; decide +kernel) (by omega) (by omega) (by omega) (by omega)⟩

-- A lower bound on the number of new degree-five vertices can already suffice.
def riseBad (r a s : ℕ) : Bool :=
  let m := s &&& 2047
  let w := r &&& 2047
  pop m == 5 &&
  foldBits m 13 (fun v => pop (row a v &&& m)) == 18 &&
  (pop w + 1 - pop (row a 11 &&& w) <
    foldBits (2047 ^^^ m) 13 (fun v => if pop (row a v &&& m) = 3 then 1 else 0))

namespace Rise

lemma full11 : points 2047 = range 11 := full 11 (by decide)

lemma clip (m : ℕ) : points (m &&& 2047) ⊆ range 11 := by
  rw [points_inter,full11]
  exact inter_subset_right

omit [Fintype V] [DecidableEq V] in
lemma subinj (inj : Set.InjOn f ↑(range 13)) (s : ℕ) : Set.InjOn f ↑(points s) :=
  inj.mono (show (↑(points s) : Set ℕ) ⊆ ↑(range 13) from fun _ e => (mem_filter.mp e).1)

omit [Fintype V] in
lemma degree (inj : Set.InjOn f ↑(range 13))
    (ex : ∀ i < 11, ∀ j < 11, (row a i).testBit j = true ↔ G.Adj (f i) (f j))
    {m : ℕ} (sub : points m ⊆ range 11) {i : ℕ} (hi : i < 11) :
    pop (row a i &&& m) = inside G ((points m).image f) (f i) := by
  rw [pop_eq,points_inter,inside,sum_image (subinj inj m),sum_boole,Nat.cast_id]
  congr 1
  ext j
  rw [mem_inter,mem_filter]
  by_cases jm : j ∈ points m
  · have hj := mem_range.mp (sub jm)
    simp [point (m := row a i), jm,show j < 13 by omega,ex i hi j hj]
  · simp [jm]

omit [Fintype V] in
lemma rankCap (inj : Set.InjOn f ↑(range 13))
    (rr : ∀ i < 11, r.testBit i = true ↔ inside G ((range 11).image f) (f i) = 5)
    (low : ∀ v ∈ (range 11).image f, 5 ≤ inside G ((range 11).image f) v)
    (last : ∀ i < 11, (row a 11).testBit i = true → G.Adj (f 11) (f i)) :
    Opt.rank G ((range 12).image f) ≤
      4*(pop (r &&& 2047) + 1 - pop (row a 11 &&& (r &&& 2047))) + 3 := by
  let w := r &&& 2047
  have fresh : f 11 ∉ (range 11).image f := by
    intro q
    obtain ⟨i,hi,e⟩ := mem_image.mp q
    have lt := mem_range.mp hi
    exact lt.ne (inj (mem_range.mpr (by omega)) (mem_range.mpr (by decide)) e)
  have eq : (((range 11).image f).filter fun x => inside G ((range 11).image f) x = 5) =
      (points w).image f := by
    unfold w
    rw [points_inter,full11]
    ext z
    constructor
    · intro hz
      obtain ⟨u,d⟩ := mem_filter.mp hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp u
      have lt := mem_range.mp hi
      exact mem_image.mpr ⟨i,mem_inter.mpr ⟨point.mpr ⟨by omega,(rr i lt).mpr d⟩,hi⟩,rfl⟩
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨v,u⟩ := mem_inter.mp hi
      exact mem_filter.mpr ⟨mem_image_of_mem f u,(rr i (mem_range.mp u)).mp (point.mp v).2⟩
  have q : pop (row a 11 &&& w) ≤ inside G ((points w).image f) (f 11) := by
    rw [pop_eq,points_inter,inside,sum_image (subinj inj w),sum_boole,Nat.cast_id]
    apply card_le_card
    intro i hi
    obtain ⟨u,v⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨v,last i (mem_range.mp (clip r v)) (point.mp u).2⟩
  have h := Opt.rise G fresh low
  rw [eq,card_image_of_injOn (subinj inj w),← pop_eq] at h
  rw [show range 12 = insert 11 (range 11) from range_add_one,image_insert]
  change _ ≤ 4*(pop w + 1 - pop (row a 11 &&& w)) + 3
  omega

lemma rest {m : ℕ} (sub : points m ⊆ range 11) :
    points (2047 ^^^ m) = range 11 \ points m := by
  rw [← full11] at sub ⊢
  ext i
  rw [mem_sdiff]
  have hi := @sub i
  simp only [point,Nat.testBit_xor] at hi ⊢
  cases e : (2047:ℕ).testBit i <;> cases q : m.testBit i <;> (simp [e,q] at hi ⊢ <;> tauto)

omit [Fintype V] in
lemma tally (inj : Set.InjOn f ↑(range 13))
    (ex : ∀ i < 11, ∀ j < 11, (row a i).testBit j = true ↔ G.Adj (f i) (f j))
    {m : ℕ} (sub : points m ⊆ range 11) :
    4 * foldBits (2047 ^^^ m) 13 (fun v => if pop (row a v &&& m) = 3 then 1 else 0) ≤
      Opt.score G ((points m).image f) ((range 12).image f \ (points m).image f) := by
  let W := points (2047 ^^^ m)
  let K := (range 12).image f \ (points m).image f
  let S := (points m).image f
  have sub' : W.image f ⊆ K := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [show W = _ from rest sub] at hi
    obtain ⟨ir,im⟩ := mem_sdiff.mp hi
    have lt := mem_range.mp ir
    refine mem_sdiff.mpr ⟨mem_image_of_mem f (mem_range.mpr (by omega)),?_⟩
    intro h
    obtain ⟨j,hj,e⟩ := mem_image.mp h
    have ij := inj (mem_range.mpr (point.mp hj).1) (mem_range.mpr (by omega)) e
    exact im (ij ▸ hj)
  have q :
      foldBits (2047 ^^^ m) 13 (fun v => if pop (row a v &&& m) = 3 then 1 else 0) =
      ((W.image f).filter fun v => inside G S v = 3).card := by
    rw [fold_eq, ← Nat.cast_id ((W.image f).filter fun v => inside G S v = 3).card,
      ← sum_boole, sum_image (subinj inj (2047 ^^^ m))]
    refine sum_congr rfl fun i hi => ?_
    have lt : i < 11 := mem_range.mp (mem_sdiff.mp ((rest sub) ▸ hi : i ∈ range 11 \ points m)).1
    rw [degree G inj ex sub lt]
  have b := card_le_card (filter_subset_filter (fun v => inside G S v = 3) sub')
  rw [q]
  change _ ≤ Opt.score G S K
  unfold Opt.score Opt.value
  omega

end Rise

omit [Fintype V] in
lemma rise_ok (inj : Set.InjOn f ↑(range 13))
    (ex : ∀ i < 11, ∀ j < 11, (row a i).testBit j = true ↔ G.Adj (f i) (f j))
    (rr : ∀ i < 11, r.testBit i = true ↔ inside G ((range 11).image f) (f i) = 5)
    (low : ∀ v ∈ (range 11).image f, 5 ≤ inside G ((range 11).image f) v)
    (last : ∀ i < 11, (row a 11).testBit i = true → G.Adj (f 11) (f i))
    (opt : ∀ S ⊆ (range 12).image f, S.card = 5 → twice G S = 18 →
      Opt.score G S ((range 12).image f \ S) ≤ Opt.rank G ((range 12).image f))
    (s : ℕ) : riseBad r a s ≠ true := by
  intro bad
  simp only [riseBad,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at bad
  obtain ⟨⟨five,nine⟩,more⟩ := bad
  have sub := Rise.clip s
  have t := Rise.rankCap G inj rr low last
  have b := Rise.tally G inj ex sub
  have a := opt ((points (s &&& 2047)).image f) (image_mono f (by
      intro i hi
      exact mem_range.mpr (lt_trans (mem_range.mp (sub hi)) (by decide)))) (by
        rw [card_image_of_injOn (Rise.subinj inj _),← pop_eq,five]) (by
        rw [twice,sum_image (Rise.subinj inj _),← nine,fold_eq]
        exact sum_congr rfl fun i hi => (Rise.degree G inj ex sub (mem_range.mp (sub hi))).symm)
  omega

-- Compare the two local ranks on a fully determined twelve-point set.
namespace Val

def keep (m : ℕ) (p : ℕ → Bool) (n := 13) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun i t => if m.testBit i && p i then t ||| (1 <<< i) else t) n

def hit (m : ℕ) (p : ℕ → Bool) (n := 13) : Bool :=
  Nat.rec (motive := fun _ => Bool) false
    (fun i t => t || (m.testBit i && p i)) n

def edges (a m : ℕ) := hit m fun i => (row a i &&& m) != 0
def tris (a m : ℕ) := hit m fun i => edges a (row a i &&& m)
def byDeg (a m s : ℕ) (p : ℕ → Bool) :=
  keep m fun i => p (pop (row a i &&& s))
def val (a m r t : ℕ) :=
  4 * pop r + (if tris a t then 2 else 0) +
    (if edges a (byDeg a m r fun d => 2 ≤ d) then 1 else 0)

lemma keep_bit (m : ℕ) (p : ℕ → Bool) (n i : ℕ) :
    (keep m p n).testBit i = true ↔ i < n ∧ m.testBit i = true ∧ p i = true := by
  induction n with
  | zero => simp [keep]
  | succ n ih =>
    change (if m.testBit n && p n then keep m p n ||| (1 <<< n) else keep m p n).testBit i = true ↔ _
    split
    · rename_i hp
      simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq, ih]
      by_cases he : i = n
      · subst i
        simp [Bool.and_eq_true_iff.mp hp]
      have eq : i < n + 1 ↔ i < n := by omega
      simp [Ne.symm he,eq]
    · rename_i hp
      rw [ih]
      by_cases he : i = n
      · subst i
        simp only [Bool.and_eq_true_iff] at hp
        simp [hp]
      exact and_congr_left' (by omega)

lemma keep_points (m : ℕ) (p : ℕ → Bool) :
    points (keep m p) = (points m).filter fun i => p i := by
  ext i
  simp only [point, mem_filter, keep_bit]
  tauto

lemma hit_iff (m : ℕ) (p : ℕ → Bool) :
    hit m p = true ↔ ∃ i ∈ points m, p i = true := by
  suffices ∀ n, hit m p n = true ↔ ∃ i < n, m.testBit i = true ∧ p i = true by
    rw [this]
    simp only [point, and_assoc]
  intro n
  induction n with
  | zero => simp [hit]
  | succ n ih =>
    change (hit m p n || (m.testBit n && p n)) = true ↔ _
    rw [Bool.or_eq_true, Bool.and_eq_true, ih]
    constructor
    · rintro (⟨i,hi,q⟩|q)
      · exact ⟨i,by omega,q⟩
      exact ⟨n,by omega,q⟩
    · rintro ⟨i,hi,q⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with v|rfl
      · exact Or.inl ⟨i,v,q⟩
      exact Or.inr q

lemma nonzero (a m i : ℕ) :
    ((row a i &&& m) != 0) = true ↔ ∃ j ∈ points m, (row a i).testBit j = true := by
  simp only [bne_iff_ne]
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow
      (x:=row a i &&& m) (n:=0) (by simp;omega)
    rw [Nat.testBit_and, Bool.and_eq_true] at hj
    have lt : j < 13 := by
      have e := hj.1
      simp only [row, Nat.testBit_and, Bool.and_eq_true, show 8191 = 2^13-1 by decide,
        Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at e
      exact e.2
    exact ⟨j,point.mpr ⟨lt,hj.2⟩,hj.1⟩
  rintro ⟨j,hj,dj⟩ e
  have t := congrArg (fun x : ℕ => x.testBit j) e
  simp [Nat.testBit_and,dj,(point.mp hj).2] at t

def small (m : ℕ) : Prop := points m ⊆ range 12

lemma lt {m i : ℕ} (hm : small m) (hi : i ∈ points m) : i < 12 := mem_range.mp (hm hi)

lemma small_deg {m : ℕ} (hm : small m) (a s : ℕ) (p : ℕ → Bool) :
    small (byDeg a m s p) := by
  unfold small byDeg
  rw [keep_points]
  exact Subset.trans (filter_subset _ _) hm

omit [Fintype V] [DecidableEq V] in
lemma restricted {m : ℕ} (inj : Set.InjOn f ↑(range 13)) :
    Set.InjOn f ↑(points m) :=
  inj.mono (show (↑(points m) : Set ℕ) ⊆ ↑(range 13) from fun _ h => (mem_filter.mp h).1)

variable (inj : Set.InjOn f ↑(range 13))
  (ex : ∀ i < 12, ∀ j < 12, (row a i).testBit j = true ↔ G.Adj (f i) (f j))

include ex in
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma edges_iff {m : ℕ} (hm : small m) :
    edges a m = true ↔ ∃ i ∈ points m, ∃ j ∈ points m, G.Adj (f i) (f j) := by
  rw [edges,hit_iff]
  simp only [nonzero]
  constructor
  · rintro ⟨i,hi,j,hj,e⟩
    exact ⟨i,hi,j,hj,(ex i (lt hm hi) j (lt hm hj)).mp e⟩
  rintro ⟨i,hi,j,hj,e⟩
  exact ⟨i,hi,j,hj,(ex i (lt hm hi) j (lt hm hj)).mpr e⟩

include ex in
omit [Fintype V] [DecidableRel G.Adj] in
lemma edges_ok {m : ℕ} (hm : small m) :
    edges a m = true ↔ Opt.edge G ((points m).image f) := by
  rw [edges_iff G ex hm]
  constructor
  · rintro ⟨i,hi,j,hj,e⟩
    exact ⟨_,mem_image_of_mem _ hi,_,mem_image_of_mem _ hj,e⟩
  rintro ⟨x,hx,y,hy,e⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact ⟨i,hi,j,hj,e⟩

include ex in
omit [Fintype V] [DecidableRel G.Adj] in
lemma tris_ok {m : ℕ} (hm : small m) :
    tris a m = true ↔ Opt.tri G ((points m).image f) := by
  rw [tris,hit_iff]
  have sm (i : ℕ) : small (row a i &&& m) := by
    rw [small,points_inter]
    exact Subset.trans inter_subset_right hm
  constructor
  · rintro ⟨i,hi,e⟩
    obtain ⟨j,hj,k,hk,p⟩ := (edges_iff G ex (sm i)).mp e
    rw [points_inter] at hj hk
    obtain ⟨u,v⟩ := mem_inter.mp hj
    obtain ⟨w,z⟩ := mem_inter.mp hk
    exact ⟨_,mem_image_of_mem _ hi,_,mem_image_of_mem _ v,_,mem_image_of_mem _ z,
      (ex i (lt hm hi) j (lt hm v)).mp (point.mp u).2,
      (ex i (lt hm hi) k (lt hm z)).mp (point.mp w).2,p⟩
  rintro ⟨x,hx,y,hy,z,hz,e,d,p⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
  refine ⟨i,hi,(edges_iff G ex (sm i)).mpr ⟨j,?_,k,?_,p⟩⟩
  · rw [points_inter]
    exact mem_inter.mpr ⟨point.mpr ⟨(point.mp hj).1,(ex i (lt hm hi) j (lt hm hj)).mpr e⟩,hj⟩
  rw [points_inter]
  exact mem_inter.mpr ⟨point.mpr ⟨(point.mp hk).1,(ex i (lt hm hi) k (lt hm hk)).mpr d⟩,hk⟩

include ex inj in
omit [Fintype V] in
lemma pop_exact {m i : ℕ} (hm : small m) (hi : i < 12) :
    pop (row a i &&& m) = inside G ((points m).image f) (f i) := by
  rw [pop_eq, points_inter, inside, sum_image (restricted inj), sum_boole, Nat.cast_id]
  congr 1
  ext j
  rw [mem_inter,mem_filter]
  constructor
  · rintro ⟨h,t⟩
    exact ⟨t,(ex i hi j (lt hm t)).mp (point.mp h).2⟩
  rintro ⟨t,h⟩
  exact ⟨point.mpr ⟨(point.mp t).1,(ex i hi j (lt hm t)).mpr h⟩,t⟩

include ex inj in
omit [Fintype V] in
lemma byDeg_ok {m s : ℕ} (hm : small m) (hs : small s) (p : ℕ → Bool) :
    (points (byDeg a m s p)).image f =
      ((points m).image f).filter fun x => p (inside G ((points s).image f) x) := by
  rw [byDeg, keep_points]
  ext x
  rw [mem_image,mem_filter]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨h,u⟩ := mem_filter.mp hi
    exact ⟨mem_image_of_mem _ h,by rwa [← pop_exact G inj ex hs (lt hm h)]⟩
  rintro ⟨h,u⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact ⟨i,mem_filter.mpr ⟨hi,by rwa [pop_exact G inj ex hs (lt hm hi)]⟩,rfl⟩

include ex inj in
omit [Fintype V] in
lemma val_ok {m r t : ℕ} (hm : small m) (hr : small r) (ht : small t) :
    val a m r t = Opt.value G ((points m).image f) ((points r).image f) ((points t).image f) := by
  have eq := edges_ok G ex (small_deg hm a r (fun d => 2 ≤ d))
  rw [byDeg_ok G inj ex hm hr] at eq
  simp only [decide_eq_true_eq] at eq
  simp only [val, Opt.value, pop_eq, card_image_of_injOn (restricted inj), tris_ok G ex ht, eq]

def eval (a m s l h : ℕ) := val a m (byDeg a m s fun d => d == l) (byDeg a m s fun d => d == h)

include ex inj in
omit [Fintype V] in
lemma eval_ok {m s : ℕ} (hm : small m) (hs : small s) (l h : ℕ) :
    eval a m s l h = Opt.value G ((points m).image f)
      (((points m).image f).filter fun x => inside G ((points s).image f) x = l)
      (((points m).image f).filter fun x => inside G ((points s).image f) x = h) := by
  rw [eval, val_ok G inj ex hm (small_deg hm _ _ _) (small_deg hm _ _ _)]
  simp only [byDeg_ok G inj ex hm hs, beq_iff_eq]

def better (a s k : ℕ) : Bool :=
  let u := pop (byDeg a 4095 4095 fun d => d == 5)
  let v := pop (byDeg a k s fun d => d == 3)
  if u == v then eval a 4095 4095 5 7 < eval a k s 3 1 else u < v

lemma better_ok (a s k : ℕ) (h : better a s k = true) :
    eval a 4095 4095 5 7 < eval a k s 3 1 := by
  unfold better at h
  dsimp only at h
  split at h
  · exact of_decide_eq_true h
  have bd := of_decide_eq_true h
  unfold eval val
  split <;> split <;> split <;> split <;> omega

end Val

def scoreBad (a s : ℕ) : Bool :=
  let u := s &&& 4095
  pop u == 5 && foldBits u 13 (fun i => pop (row a i &&& u)) == 18 &&
    Val.better a u (4095 ^^^ u)

omit [Fintype V] in
lemma score_ok (inj : Set.InjOn f ↑(range 13))
    (ex : ∀ i < 12, ∀ j < 12, (row a i).testBit j = true ↔ G.Adj (f i) (f j))
    (opt : ∀ S ⊆ (range 12).image f, S.card = 5 → twice G S = 18 →
      Opt.score G S ((range 12).image f \ S) ≤ Opt.rank G ((range 12).image f))
    (s : ℕ) : scoreBad a s ≠ true := by
  intro bad
  simp only [scoreBad, Bool.and_eq_true, beq_iff_eq] at bad
  obtain ⟨⟨c,e⟩,b⟩ := bad
  let u := s &&& 4095
  have p : points 4095 = range 12 := full 12 (by decide)
  have d : Val.small 4095 := p.subset
  have sub : Val.small u := by
    rw [Val.small,show u = s &&& 4095 from rfl,points_inter,p]
    exact inter_subset_right
  have er : points (4095 ^^^ u) = range 12 \ points u := by
    ext i
    have h : i ∈ points u → i ∈ points 4095 := fun q => p.symm ▸ sub q
    rw [mem_sdiff,← p]
    simp only [point,Nat.testBit_xor] at h ⊢
    cases e1 : (4095:ℕ).testBit i <;> cases e2 : u.testBit i <;>
      (simp [e1,e2] at h ⊢ <;> tauto)
  have small : Val.small (4095 ^^^ u) := by rw [Val.small,er]; exact sdiff_subset
  have ci : Set.InjOn f ↑(range 12) :=
    inj.mono (show (↑(range 12) : Set ℕ) ⊆ ↑(range 13) from
      fun i hi => mem_range.mpr (by have := mem_range.mp hi; omega))
  have sd : (points (4095 ^^^ u)).image f = (range 12).image f \ (points u).image f := by
    rw [er]
    ext x
    rw [mem_sdiff]
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨h,n⟩ := mem_sdiff.mp hi
      refine ⟨mem_image_of_mem _ h,?_⟩
      intro he
      obtain ⟨j,hj,hij⟩ := mem_image.mp he
      exact n (ci (sub hj) h hij ▸ hj)
    rintro ⟨h,n⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨hi,fun t => n (mem_image_of_mem _ t)⟩,rfl⟩
  have co : ((points u).image f).card = 5 := by
    rw [card_image_of_injOn (Val.restricted inj), ← pop_eq]
    exact c
  have eo : twice G ((points u).image f) = 18 := by
    rw [twice, sum_image (Val.restricted inj)]
    rw [fold_eq] at e
    exact (sum_congr rfl fun i hi => (Val.pop_exact G inj ex sub (Val.lt sub hi)).symm).trans e
  have cmp := Val.better_ok a u _ b
  rw [Val.eval_ok G inj ex d d, Val.eval_ok G inj ex small sub, sd,p] at cmp
  exact cmp.not_ge (opt _ (image_subset_image sub) co eo)

omit [Fintype V] in
lemma rows_exact (inj : Set.InjOn f ↑(range 13)) (fits : Fits G f a b)
    {k : ℕ} (hk : k ≤ 13)
    (eq : foldBits (2^k-1) 13 (fun i => pop (row a i &&& (2^k-1))) =
      twice G ((range k).image f)) :
    ∀ i < k, ∀ j < k, (row a i).testBit j = true ↔ G.Adj (f i) (f j) := by
  intro i hi j hj
  refine ⟨(fits i (by omega) j (by omega)).1,fun e => ?_⟩
  by_contra ne
  have sub : Set.InjOn f ↑(range k) :=
    inj.mono (show (↑(range k) : Set ℕ) ⊆ ↑(range 13) from
      fun z hz => mem_range.mpr (lt_of_lt_of_le (mem_range.mp hz) hk))
  rw [fold_eq,full k hk,twice,sum_image sub] at eq
  have incl (v : ℕ) (hv : v ∈ range k) :
      points (row a v) ∩ range k ⊆ (range k).filter fun w => G.Adj (f v) (f w) := by
    intro w hw
    obtain ⟨p,q⟩ := mem_inter.mp hw
    exact mem_filter.mpr ⟨q,(fits v (lt_of_lt_of_le (mem_range.mp hv) hk)
      w (point.mp p).1).1 (point.mp p).2⟩
  apply Nat.ne_of_lt _ eq
  refine sum_lt_sum ?_ ⟨i,mem_range.mpr hi,?_⟩
  · intro v hv
    rw [pop_eq,points_inter,full k hk,inside,sum_image sub,sum_boole,Nat.cast_id]
    exact card_le_card (incl v hv)
  rw [pop_eq,points_inter,full k hk,inside,sum_image sub,sum_boole,Nat.cast_id]
  refine card_lt_card ⟨incl i (mem_range.mpr hi),?_⟩
  intro bad
  exact ne (point.mp (mem_inter.mp (bad (mem_filter.mpr ⟨mem_range.mpr hj,e⟩))).1).2

def better (budget r a s : ℕ) (strong : Bool) : Bool :=
  budget == 44 &&
  if strong then
    foldBits 4095 13 (fun i => pop (row a i &&& 4095)) == 74 && scoreBad a s
  else
    foldBits 2047 13 (fun i => pop (row a i &&& 2047)) == 64 && riseBad r a s

omit [Fintype V] in
lemma better_ok (t : Data G f d r l budget) (h : Fits G f a b) (s : ℕ) (strong : Bool) :
    better budget r a s strong ≠ true := by
  intro ht
  unfold better at ht
  obtain ⟨bd,tst⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨e11,e12,lo,best⟩ := t.best (beq_iff_eq.mp bd)
  split at tst
  · obtain ⟨e,q⟩ := Bool.and_eq_true_iff.mp tst
    have ex := rows_exact G t.inj h (k:=12) (by decide) (by rw [e12]; exact beq_iff_eq.mp e)
    exact score_ok G t.inj ex best s q
  · obtain ⟨e,q⟩ := Bool.and_eq_true_iff.mp tst
    have ex := rows_exact G t.inj h (k:=11) (by decide) (by rw [e11]; exact beq_iff_eq.mp e)
    have rr (i : ℕ) (hi : i < 11) :
        r.testBit i = true ↔ inside G ((range 11).image f) (f i) = 5 := by
      have u := t.rowLow i (by omega)
      rw [show spanMask i = 2047 by simp [spanMask,show i ≠ 12 by omega],
        show points 2047 = range 11 from full 11 (by decide)] at u
      rw [le_antisymm (t.rowHigh _ hi) u]
      exact t.R i hi
    exact rise_ok G t.inj ex rr lo (fun i hi => (h 11 (by decide) i (by omega)).1) best s q

-- Each certificate is a preorder stream. A successful traversal returns the
-- unread suffix. Zero denotes failure and a final one terminates the stream.
def walk (d r l budget fuel : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ _ => 0)
    (fun _ go a b c =>
      let i := c &&& 15
      let j := (c >>> 4) &&& 15
      let x := (c >>> 8) &&& 15
      let y := (c >>> 12) &&& 15
      if i < 13 then
        let e := bitPair i j
        let k := go (a ||| e) b (c >>> 8)
        if j < 13 && k != 0 then go a (b ||| e) k else 0
      else if i == 13 then
        if j < 13 then if wrongDegree d a b j then c >>> 8 else 0
        else if j == 13 then if wrongOrder d a b x y then c >>> 16 else 0
        else if better budget r a ((c >>> 8) &&& 4095) (j == 15) then c >>> 20 else 0
      else if i == 14 then if noTriangle r l a b j x y then c >>> 16 else 0
      else if tooMany budget a b ((c >>> 4) &&& 8191) then c >>> 17 else 0) fuel

lemma walk_safe (d r l budget fuel : ℕ) :
    ∀ a b c, walk d r l budget fuel a b c ≠ 0 → Safe d r l budget a b := by
  induction fuel with
  | zero => intro _ _ _ h; exact False.elim (h rfl)
  | succ n ih =>
    intro a b c h
    unfold walk at h
    dsimp only at h
    split at h
    · rename_i hi
      split at h
      · rename_i e
        obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp e
        exact fork _ _ hi (of_decide_eq_true u) (ih _ _ _ (bne_iff_ne.mp v)) (ih _ _ _ h)
      contradiction
    intro W _ _ K _ g t f
    split at h
    · split at h
      · rw [if_neg (degree_ok K t f _)] at h
        contradiction
      split at h
      · rw [if_neg (t.ord _ _ f _ _)] at h
        contradiction
      rw [if_neg (better_ok K t f _ _)] at h
      contradiction
    split at h
    · rw [if_neg (tri_ok K t f _ _ _)] at h
      contradiction
    rw [if_neg (cap_ok K t f _)] at h
    contradiction

-- Chunks keep the integers reduced by the kernel short.
inductive Pack where
  | node (i j : ℕ) (yes no : Pack)
  | word (c : ℕ)

def verify (d r l budget : ℕ) (a b : ℕ) : Pack → Bool
  | .word c => walk d r l budget 90 a b c == 1
  | .node i j y n =>
    let e := bitPair i j
    i < 13 && j < 13 && verify d r l budget (a ||| e) b y &&
      verify d r l budget a (b ||| e) n

lemma verify_ok (d r l budget a b : ℕ) (p : Pack) (ok : verify d r l budget a b p = true) :
    Safe d r l budget a b := by
  induction p generalizing a b with
  | word c =>
    simp only [verify, beq_iff_eq] at ok
    exact walk_safe _ _ _ _ 90 _ _ c (by rw [ok]; decide)
  | node i j y n ih it =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact fork i j ok.1.1.1 ok.1.1.2 (ih _ _ ok.1.2) (it _ _ ok.2)

-- The following compressed certificates use a binary split on each unknown edge.
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma run42_0 : Covered 42 0x5555555566666 := by
  refine ⟨2016,31,374167257864166455617955562492660896549415537360897,by unfold Start; decide +kernel,?_⟩
  exact
    (verify_ok 0x5555555566666 2016 31 42 0 374167257864166455617955562492660896549415537360897 (.word 0x1adadadadad9d9d9d9d9d8d8d8d8d8d7d7d7d7d7d6d6d6d6d6d5d5d5d5d5d645e4d044d144d244d34051525354506162636460717273747081828384809192939490a1a2a3a4a) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece42_1_1 : Safe 0x5555556666666 1920 127 42 168800657026720608358053862481185858387968 374167257737565462440067438626710890764840894219265 :=
  (verify_ok 0x5555556666666 1920 127 42 168800657026720608358053862481185858387968 374167257737565462440067438626710890764840894219265 (.node 9 1
(.word 0x19d) (.node 9 0
(.word 0x19d) (.node 8 6
(.node 8 5
(.node 8 4
(.node 8 3
(.node 8 2
(.word 0x17d46dd4756dd577d35dd3745dd477d24dd2734dd377d7d867e45dd466d01dd060d847e5d45506d061623dd261d847e5d45516d066d166d26361d0d5d055d255d355d45516d066d166d266d364656071723dd277d01dd070d0d0d0d0d0d867e35dd3645dd461d5d155d255d355d456d166d266d366d46561020304050607d07171d1d1d1d1d1d0d867e6d266d366d466d56600121314151617d077d1727374757678d088d18) (.node 8 1
(.node 8 0
(.word 0x18d) (.node 7 6
(.node 7 5
(.node 7 4
(.word 0x17d7d967e45dd466d947e56dd45060d947e5d45506d06160d947e5d45506d066d16260d947e5d45506d066d166d26360d2d45dd425d155d255d355d45506d066d166d266d36465607177d867e45dd466d1d56dd51060d847e5d45506d06161d847e5d45516d066d16261d847e5d45516d066d166d26361d0d5d055d255d355d45516d066d166d266d364656070d0d0d0d0d0d968e967e6d263645dd461d938e4d34415d155d255d355d456d166d266d366d46561020304050607d0717277d867e35dd3645dd466d1d56dd51060d2d2d2d2d1d837e4d3441021232425d155d255d355d45506d06161d0d5d055d255d355d45516d066d162634dd361d0d5d055d255d355d45516d066d166d266d364656070d0d0d0d0d0d967e35dd3645dd462d937e4d34425d155d255d355d456d166d266d366d46561020304050607d071778dd2737) (.word 0x17d7d7d968e34dd36967e867e6d1626967e6d2636466d927e56dd2556dd3556dd45060d927e5d255d355d45506d06160d817e5d155d255d355d45506d066d162634dd360d927e5d255d355d45506d066d166d266d36465607172734dd37)) (.word 0x17d35dd3745dd47)) (.word 0x17d46dd4756dd57))) (.word 0x18d01dd08))) (.word 0x18d8d7d46dd4756dd577d7d7d7d968e45dd46967e23dd26867e6d066d166d2636967e6d266d3646560717273745dd477d23dd277d7d968e967e867e6d066d166d2636466d01dd06948e56dd456d0616948e56dd456d066d1626948e56dd456d066d166d2636937e2d2d2d2d1d0d4d044d3441021232425d055d155d2535937e5d35456d066d166d266d36465607177d01dd07968e967e23dd26867e6d166d2636466d948e56dd45060d948e5d45506d061623dd260d948e5d45506d066d166d26360d817e5d155d255d355d45506d066d166d266d3646567d071727377d7d967e45dd466d01dd06947e56dd456d061623dd26947e56dd456d066d166d26363d45dd432d1d4d144d34425d055d155d25353d4d345d055d155d255d35456d066d166d266d364656071778dd2778dd37475767081823dd28)) (.word 0x18d24dd2834dd38)) (.word 0x18d35dd3845dd48)) (.word 0x18d46dd4856dd58)))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece42_1_2 : Safe 0x5555556666666 1920 127 42 168800326991351615118771065234989655261184 374167257737566293207564804199131455644287929173505 :=
  (verify_ok 0x5555556666666 1920 127 42 168800326991351615118771065234989655261184 374167257737566293207564804199131455644287929173505 (.node 8 3
(.node 8 2
(.word 0x189dd) (.node 8 1
(.node 8 0
(.word 0x18d) (.node 7 6
(.node 7 5
(.node 7 4
(.word 0x17d7da67e45dd462d56dd520da47e5d45506d066d16262da47e5d45526d066d166d26362d0d5d055d155d355d45526d066d166d266d36465607177d867e45dd466d847e56dd45060d847e5d45506d06160d847e5d45506d066d16260d847e5d45506d066d166d26360d2d45dd425d155d255d355d45506d066d166d266d364656070d0d0d0d0d0da68ea67e6d263645dd462da38e4d34425d155d255d355d456d166d266d366d46561020304050607d0717277d867e35dd3645dd462d56dd520d2d2d2d2d1d837e4d3441021232425d155d255d355d45506d066d162634dd362d0d5d055d155d355d45526d066d166d266d364656070d0d0d0d0d0da67e35dd3645dd462d5d255d355d456d166d266d366d46561020304050607d071779dd2737) (.word 0x17d7d7da68e34dd36a67e867e6d1626a67e6d2636466da27e56dd2556dd3556dd45060da27e5d255d355d45506d06160d817e5d155d255d355d45506d066d162634dd360da27e5d255d355d45506d066d166d266d36465607172734dd37)) (.word 0x17d35dd3745dd47)) (.word 0x17d46dd4756dd57))) (.node 8 0
(.node 7 6
(.node 7 5
(.node 7 4
(.word 0x17d7da67e45dd462d56dd52a47e56dd456d066d16262da47e5d45526d066d166d26362d2d938e4d34425d055d155d355d45526d066d166d266d36465607177d967e45dd466d1d56dd5106947e56dd456d06161d947e5d45516d066d16261d947e5d45516d066d166d26361d2d45dd425d055d255d355d45516d066d166d266d36465607867e45dd466d847e56dd45060d847e5d45506d06160d847e5d45506d066d16260d847e5d45506d066d166d26360d2d45dd425d155d255d355d45506d066d166d266d3646567d0717277d967e35dd3645dd462d56dd521d2d2d2d2d1d937e4d3441021232425d055d255d355d45516d066d162634dd362d1d5d155d355d45526d066d166d266d3646560778dd1779dd2737) (.word 0x17d7d7d968e34dd36a67e967e6d1626a67e6d2636466da27e56dd2556dd3556dd4506a27e56dd2556dd3556dd456d0616917e807e5d0515917e5d152556dd3556dd456d066d162634dd36a27e917e5d1525a27e5d2535a27e5d255d35456d066d166d266d36465607172734dd37)) (.word 0x17d35dd3745dd47)) (.word 0x17d46dd4756dd57)) (.word 0x18d)))) (.node 8 2
(.node 8 1
(.node 8 0
(.word 0x18d) (.node 7 6
(.node 7 5
(.node 7 4
(.word 0x17d7da67e45dd466da47e56dd45060da47e5d45506d06160da47e5d45506d066d16260da47e5d45506d066d166d26360d3d45dd435d155d255d355d45506d066d166d266d36465607177d967e45dd466d947e56dd45060d947e5d45506d06160d947e5d45506d066d16260d947e5d45506d066d166d26360d3d45dd435d155d255d355d45506d066d166d266d364656070d0d0d0d0d0da69ea67e6d263645dd463da27e4d24435d155d255d355d456d166d266d366d46561020304050607d07172778dd37) (.node 7 3
(.word 0x17d7da67ea68e867e6d162636a67e867e6d166d2636466da37e56dd3556dd45060da37e5d355d45506d06160da37e5d355d45506d066d16260d817e5d155d255d355d45506d066d166d26360da37e5d355d45506d066d166d266d36465607177d967e867e968e6d162636967e867e6d2636466d937e56dd3556dd45060d937e5d355d45506d06160d937e5d355d45506d066d16260d827e5d255d355d45506d066d166d26360d937e5d355d45506d066d166d266d364656070d0d0d0d0d0da69ea68e6d2636a67e6d266d3646a39ea28e918e4d1424345d155d255d355d456d166d266d366d46561020304050607d071727) (.word 0x17d7d7da69ea67e967e6d162636a67e967e6d1626a67e6d2636466d3d3d3d3da27e56dd250313234356dd3556dd45060da27e5d255d355d45506d06160d917e5d155d255d355d45506d066d16260da27e5d255d355d45506d066d166d26360da27e5d255d355d45506d066d166d266d364656071727))) (.word 0x17d7d7d7da69ea68e968e6d16263645dd46a67e967e6d1626867e6d166d2636a67e6d266d3646560717273745dd47)) (.word 0x17d46dd4756dd57))) (.node 8 0
(.node 7 6
(.node 7 5
(.node 7 4
(.word 0x17d7da67e45dd466da47e56dd4506a47e56dd456d0616a47e56dd456d066d1626a47e56dd456d066d166d26363d45dd432d1d4d144d34425d055d155d25353d4d345d055d155d255d35456d066d166d266d36465607177d967e45dd466d1d56dd5106947e56dd456d06161d947e5d45516d066d16261d947e5d45516d066d166d26361d3d45dd435d055d255d355d45516d066d166d266d3646560778dd172778dd37) (.word 0x17d7d7d968ea67e967e6d1626a67e6d2636466d948e56dd4506948e56dd456d0616948e56dd456d066d1626948e56dd456d066d166d26363d3d3d3da27e917e5d152503132343a27e5d2535a27e5d255d35456d066d166d266d3646560717277d7d968ea67e867e6d066d166d2636466d948e56dd4506948e56dd456d0616948e56dd456d066d1626948e56dd456d066d166d2636a37e807e5d055d155d2535a37e5d35456d066d166d266d36465607177d968e967e867e6d066d166d2636466d1d56dd5106948e56dd456d06161d948e5d45516d066d16261d948e5d45516d066d166d26361d937e5d355d45516d066d166d266d36465607968e867e967e6d1626867e6d2636466d948e56dd45060d948e5d45506d06160d948e5d45506d066d16260d948e5d45506d066d166d26360d827e5d255d355d45506d066d166d266d3646567d07172737)) (.word 0x17d7d7d7d968e45dd46a67e967e6d1626867e6d066d166d2636a67e6d266d3646560717273745dd47)) (.word 0x17d46dd4756dd57)) (.word 0x18d))) (.node 8 1
(.node 8 0
(.node 7 6
(.node 7 5
(.node 7 4
(.word 0x17d7da67e45dd462d56dd52a47e56dd456d066d16262da47e5d45526d066d166d26362d3d45dd435d055d155d355d45526d066d166d266d364656071778dd2778dd37) (.word 0x17d7d7da68ea67e967e6d1626a67e6d2636466da48e56dd4506a48e56dd456d0616a48e56dd456d066d1626a48e56dd456d066d166d26363d3d3d3da27e917e5d152503132343a27e5d2535a27e5d255d35456d066d166d266d3646560717277d7da68ea67e867e6d066d166d2636462d56dd52a48e56dd456d066d16262da48e5d45526d066d166d26362da37e5d355d45526d066d166d266d36465607177da68e967e867e6d066d166d2636466da48e56dd4506a48e56dd456d0616a48e56dd456d066d1626a48e56dd456d066d166d2636937e807e5d055d155d2535937e5d35456d066d166d266d36465607a68ea67e867e6d1626867e6d166d2636466da48e56dd45060da48e5d45506d06160da48e5d45506d066d16260da48e5d45506d066d166d26360d817e5d155d255d355d45506d066d166d266d3646567d07172737)) (.word 0x17d7d7d7da68e45dd46a67e967e6d1626867e6d066d166d2636a67e6d266d3646560717273745dd47)) (.word 0x17d46dd4756dd57)) (.word 0x18d)) (.word 0x18d)))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece42_1_3 : Safe 0x5555556666666 1920 127 42 168800326666833061460343185530329027837952 374167257737566293532083357857559335348948556596737 :=
  (verify_ok 0x5555556666666 1920 127 42 168800326666833061460343185530329027837952 374167257737566293532083357857559335348948556596737 (.node 8 3
(.word 0x134dd) (.node 8 2
(.node 8 1
(.node 8 0
(.node 7 6
(.word 0x17d34dd377d7d7da69ea67e967e6d162636a68e968e6d1626a68e6d263646a67e967e6d1626a67e6d2636867e6d066d166d266d3646560717277d7da67e34dd36a68e968e6d1626a68e6d263646a67e34dd36867e6d066d166d266d36465607177d967e34dd36a68e968e6d1626a68e6d263646967e34dd36867e6d066d166d266d36465607a69e34dd36a68e968e6d1626a68e6d263646a67e967e6d162634dd36867e6d166d266d3646567d07172737477d7d7da69e34dd36a67e967e6d1626a67e6d2636466d4d4d4d4d3d3d3da27e56dd2503132356dd350414243456dd45064d4d4d4d3d3d3d0da27e5d25501d011d211d5103132356dd350414243456dd456d06164d4d4d4d3d3d3d0d917e5d15502d022d122d5203132356dd350414243456dd456d066d162634dd363d3d3d3da27e917e5d152503132343a27e5d2535a27e5d255d35456d066d166d266d36465607172778dd3778dd4757) (.node 7 5
(.word 0x156dd) (.node 7 4
(.node 7 3
(.node 7 2
(.node 7 1
(.node 7 0
(.node 6 5
(.node 6 4
(.node 6 3
(.word 0x1a28e918e0d0d0d0da47e947e4d1424a27e3d234d144d2434102030405d05152534dd35a28e918e5d1525a28e5d2535456d066d166d26) (.node 6 2
(.node 6 1
(.word 0x16d) (.node 6 0
(.word 0x16d) (.node 5 4
(.word 0x1918e0da39e4d34405d0515918e5d152556dd35) (.node 5 3
(.word 0x1918e0d0d0d0da47e947e4d1424a27e3d234d144d2434102030405d0515918e5d1525) (.node 5 2
(.word 0x1918e0d0d0da27e2d322d422030405d0515) (.node 5 1
(.node 5 0
(.node 4 3
(.node 4 2
(.word 0x21a1a7a3af7cf77e7b7d7ef6f5db9f56d77aedcfab76e7b5a5debb73ead7cfed6b9ff4b2b5d5fadcdb777d757f369abf5b3b8b7b7bd7bbebd75ff7ababf9b6d7fadb67fceead3cfed699ff4b8b7b7bb7b6bfd53ff3689ff4b4f3fb5bdab7fd31ff169aff5b64ffd59d958dbd9fdbcfebe7f74ffaeafe2dd77eb6eddf6bab54ff95cdbdb6bfd75fee9ff7b5fc5b9efd6ead53fe5736bebf66ef95b5afeadacedd3fed9ff5bafcdc5aeefdaebe56cbbfab5b6fafa75fc6d4f7e76a7bf9b6b4b0b012d12132d3220304d044d14) (.node 4 1
(.node 4 0
(.word 0x14d) (.node 0 3
(.node 0 2
(.node 0 1
(.node 1 3
(.word 0x11d) (.node 3 2
(.node 2 1
(.word 0x12d) (.node 11 0
(.node 11 4
(.word 0xaeefdd3fed73f8b65dfadd5ba7fd8fbeb699ff8b2b73efa75fc6d3aff169d7f7b6b) (.node 11 6
(.word 0xb7b7decfeaf3f7b53df9dcdbd9fd4f7e769e7f7b1b) (.node 11 9
(.node 11 10
(.node 11 3
(.word 0x2e3bf) (.node 11 5
(.word 0x2e3bf) (.node 11 1
(.word 0x2e3bf) (.node 11 7
(.node 11 2
(.word 0x2e9ff) (.node 11 8
(.node 12 0
(.word 0x1e6eff677fb9bf1d7f4c6c8cf4efdb77f6c7f78d9f65fdd1fbe6e2fcf26e7e991939d6dfed6fc79fdb1f237ffab3fbc9b9fb64aefcf2977f5899b73f95dfbe58efeb255fe592bbf3c9c5cdb9feecfe3cfed8f9f63fa4ffbe527fd3295feb959b9bf93dfb646bfd7293ff58799aff8b3fb6427fd3293ff5929ff9c2c1c) (.word 0xfb73fb3bfdcdfabeffdc3ef23afef898d9f72fcdcdae6fb6566e8fef2767e98f977afdc5fde4eafdf0f2eedf9bd8dfac9f3fb64e7fd31f36cbf7932ff3c2c9c8cbbe7fd97fee5f9bd65f6ce4efd6167dc3e33567f3899d6dfcdb3c7b652efeb133557f39d2df2ce96fc61e5e5bf3f577f9e5f6ced2fd6669fcb3747f3979bb3f8f3fb646bfcf234fe595adfac8c7c5cfb97ef8ff767f1d7f6c4cb6f7e6ee8fe72b3fe995e7f6c8ce4dfde52bfd72b1f2ef5f9ba9bf4cd55fae6a6fe73937f5998ff8cbcb6f7c63fe3331ff791aff5c7c3cbbb7e79ff3734feb91d7f6cccffc6266a3fe73a4ff5979ba7f84ffa6527feb23cfed8f999ff96f7b646bfd7293ff5929ff9c3c2c1c)) (.word 0x1bd))) (.word 0x2f67f))))) (.word 0x2baff)) (.word 0x2daff)))) (.word 0x2f7cf77e7b777d7cff7aedcf2b6e6fb5d5aeafced767e9736bf3f6d6fd5a6bfced34fe56b716f6efaf7bd7aeefef5ee5f36d9ff4b6d7fadd5a79fdad31fe76f716f76f5d7fb27fead13fe969e7f6b7b4f7fa27fd2d93ff56a9ff9b3b2b1b))) (.word 0x13d))) (.word 0x10d)) (.word 0x10d)) (.word 0x10d))) (.word 0x14da27e917e0d1d407e012d12203d03132304))) (.word 0x1a39e)) (.word 0x15d)) (.word 0x15d))))))) (.node 6 1
(.node 6 0
(.word 0x16d) (.node 5 4
(.word 0x1a28e56dd2556dd35) (.node 5 3
(.word 0x1a28e0d0d0d0da47e947e4d1424a27e3d234d144d2434102030405d055d1525) (.node 5 2
(.node 5 1
(.word 0x10d0d0d0d917e1d311d41102030405d05) (.node 5 0
(.node 4 3
(.node 4 2
(.node 4 1
(.word 0x14d) (.node 4 0
(.word 0x14d) (.node 0 3
(.node 0 2
(.node 2 3
(.word 0x12d) (.node 3 1
(.node 2 1
(.word 0x12d) (.node 1 0
(.node 11 0
(.node 11 4
(.word 0xb6f7dd3feb5bf8b53dfadcdba7fd4f7eb699ff8b1b73efa75fc6d3aff169d7f7b6b) (.node 11 6
(.word 0xafafdecfecdbf7b66df9dd5bd9fd8fbe769e7f7b2b) (.node 11 9
(.node 11 10
(.node 11 3
(.word 0x2e6bf) (.node 11 5
(.word 0x2e6bf) (.node 11 1
(.word 0x2e6bf) (.node 11 8
(.node 11 2
(.word 0x2f67f) (.node 11 7
(.node 12 0
(.word 0x1ebaff797fb6bf1d7f6c4c7cfb2fddd7f537f7899e9dfdc5fc66e8fd725b7ed8f939cbdfed6fc67fd32323bffb4bfbc96dfa64dafd729b7f58d9adbf9b5fc659afeb253fe5936bf5c9c3cd6dfef2fe33fe9919e9bfab3fc6559fdb293fe7959be3f93dfa646bfcf295ff58b99aff8b3fb6427fd3293ff5929ff9c2c1c) (.word 0xfdd3fbcbfdb5fa7effb63ef23aff18d899edafcdcdadafa6566e2fef2797ed9196fafdd1fde4eafe3172dbdf9bda5fac9cffa64f9fdb23353bf792aff5c2c9c7cbbe7fb6bf97bf9b678f4cab5fd6366cafe71736d7f99df4cec6fd66e2fe72333793be99cadf5ce4efd66a77e7331ff1859796fcff6d7f2b7d7331fe5979bcbf8cffa646bfd7231fe595adfac8c7c3cf6d7ee6ff797f1d7f4c6cbbb7e6ee2fe72bcfed959ff4c7ceb1fde54bfcf2b232ef5f9bb63f6cd95f9e6d8fe73ac7f599a7f8cbcb7d7e69fef234ff191e7f6c7c5cbbb7e79ff3734feb91d7f6cccffc626723feb364ff3979da7f84ffa64a7fe723cfed8f999ffa6f7b646bfd7293ff5929ff9c3c2c1c)) (.word 0x1bd))) (.word 0x2e9ff))))) (.word 0x2baff)) (.word 0x2daff)))) (.word 0x2efcf7be7b7d7d73ff7af74f2b6dafa5d5aeafd6d797ed736bdbf6d6fd5a6bfd6d31fe5676f716f7af77d7af6fef5db5f36de7f6b6cff9dd5a67fd2d34feb716f6f76f6d7faa7fe6d13fe969e7f6b7b4f7fa27fd2d93ff56a9ff9b3b2b1b)) (.word 0x11d))) (.word 0x13d))) (.word 0x10d)) (.word 0x10d)))) (.word 0x29b44fd22fc1a3a80fc025a24407a062646081a1a1a7af7af77d7afcfef6f5db5f36d77aedaf9b76d7b5a5debb6be6dbcfed6d9ff4b1b6d6fadd5af6fdb5bf569adf5b3b8b7b7be7bbf3db5ff7adadfab5d7fadae7fcee6d3cfed699ff4b8b7b7bb7aebfd93ff5689ff4b4f3fb5bdb37fd31ff169aff5b54ffcd9d8d95bd9fd7cfede7f74ffaf4fe2dd7beb6edbf6b9b64ff8dd5bdaebfdb5fee9ff7b6fc5b9efd6e6d93fe3756dedf56df8dab6fe6dacedd3feb9ff6b9fd5c5b6f7d6e7e36b73f9b5b5f9fa75fcad5b7e76cdbfab6b4b0b2d12231d311020304d0414)) (.word 0x1a39e)) (.word 0x15d))) (.word 0x1a28e))))) (.word 0x16da28e918ea39e4da27e917e0d1d407e012d12203d031323040d0d0d3d608e2d12231d311020304d04140d0d3d1d608e012d12132d3220304d044d1424345d051525a28e918e5d152535a28e56dd2556dd354506)))) (.word 0x16d6da28e56dd2556dd3556dd4506166d5d5da39e4d4da27e34dd2304144d3d3d2d807e1d01120d200313827e2d022d1223043d3d2d817e1d01021d210313827e2d022d12234d041424340515918e56dd152556dd3556dd45065d5da39e4d4d3d34dd231d3104144d3d3d2d817e1d01021d210313827e2d022d1223043d3d0d2d022d1203231d314d0414243405155da39e4d4da27e34dd2304143d3d827e2d022d1203132d322434050d0d0d4d4da27e2d3214342d422030405d05152556dd3556dd456d06162634dd36)) (.word 0x1a69e34dd36a68e968ea59ea58e958e0d0d0da27e2d322d422030405d05152535a58e958e0da39e4d34405d05152556dd35456d061626a68e968e6d16263646)) (.word 0x17d)) (.word 0x17d)) (.word 0x17d)) (.word 0x17d)) (.word 0x17d)))) (.word 0x18d)) (.word 0x18d)) (.word 0x18d))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece42_1_4 : Safe 0x5555556666666 1920 127 42 168799163835725664902774439645797989483008 374167257737567456606579669658948126461601278608385 :=
  (verify_ok 0x5555556666666 1920 127 42 168799163835725664902774439645797989483008 374167257737567456606579669658948126461601278608385 (.node 8 1
(.node 8 0
(.word 0x18d) (.node 7 6
(.node 7 5
(.word 0x17d23dd277d7da69ea67e968e6d166d2636466da49e56dd4506a49e56dd456d0616a49e56dd456d066d1626a49e56dd456d066d166d2636a37e918e5d155d2535a37e5d35456d066d166d266d36465607177da69e867e23dd26968e6d166d2636466da49e56dd4506a49e56dd456d061623dd26a49e56dd456d066d166d2636918e907e5d051523dd25918e5d155d2535918e5d155d255d35456d066d166d266d36465607a69ea67e23dd26967e6d166d2636466da49e56dd45060da49e5d45506d061623dd260da49e5d45506d066d166d26360d917e5d155d255d355d45506d066d166d266d3646567d0717273778dd47) (.word 0x17d7d7d7da69ea67e23dd26968e6d166d263646a67e23dd26967e6d066d166d2636a67e6d266d364656071727377d23dd277d7da69ea68e867e6d1626968e6d166d263646a67e967e6d066d166d2636867e6d166d266d36465607177da69e867e23dd26968e6d166d263646867e23dd26967e6d066d166d2636867e6d266d36465607a69ea68e23dd26968e6d166d263646a67e23dd26967e6d166d2636867e6d166d266d3646567d0717273747)) (.node 7 5
(.word 0x156dd) (.node 7 4
(.node 7 3
(.node 7 2
(.node 7 1
(.node 7 0
(.node 6 5
(.node 6 4
(.node 6 3
(.node 6 2
(.word 0x16d) (.node 6 1
(.word 0x16d) (.node 6 0
(.word 0x16d) (.node 5 4
(.word 0x1918e0da47e4d244d34405d0515918e5d1525918e5d155d2535) (.node 5 3
(.word 0x1918e0d0da28e3d233d4330405d0515918e5d1525) (.node 5 2
(.word 0x1918e0d0d0d0da47ea37e2d324d1424a27e3d234d144d2434102030405d0515) (.node 5 1
(.node 5 0
(.node 4 3
(.word 0x4b4b4b43475ef9edfcf77cfdedeb773eadaef5bb9f56ddcf6b3bbd6ee7d5afcfdad73fe7696ba7f5b8b76efae9fe2d54feb65736f6f6ef6f77aebfef574ff16eb7f5b74ff95d5abcfdad53fe7736f6f7af75bfa67fe2d13fe76af3f6b7b4effaa5fe6d56feb6c9ffab2b4b1b7b9fbbcfd7cfed9ff5d3fcdb6bfd6dbbbed75699ff4b8b7b75bfaebfdb3fef67f9b6b7fadd5a67fd2e2d7cfecddf4b6b3fd5b595ba7fdb3feb79f9b4cffa5c5aebfdcf3e96caffab5b77cfa5bfc6d2dfe5696ff8b6b3b0b014d144002123d033d1332947e4d044d1424) (.node 4 2
(.node 4 1
(.word 0x10d0d0d3d817e2d12231d311020304d04) (.node 4 0
(.node 3 2
(.node 3 1
(.node 3 0
(.word 0x13d) (.node 0 2
(.node 2 1
(.word 0x12d) (.node 1 0
(.node 11 0
(.node 11 3
(.word 0xaebfdb3fee6bf9b657fadd5b67fd8fbeb6a9ff9b4b6befab6fc6d5b7f36adbf7b6b) (.node 11 6
(.word 0xbbd7dee7e9ebf7b4b7f95c5bdcfd2dfe569ebf7b1b) (.node 11 8
(.node 11 10
(.node 11 2
(.word 0x2d2ff) (.node 11 5
(.word 0x2d2ff) (.node 11 1
(.word 0x2d2ff) (.node 11 7
(.node 11 4
(.word 0x2d9ff) (.node 11 9
(.node 12 0
(.word 0x1e6effa77fdabf2dbf3c6c9cecefd777f6c7f78d9f71fdd1fbe6e1fcb26d7e793919e75ff5afc7afdb1f257ff9abfbc9b5fb646bfcb295ff5879b6bf8d7fbe54bfeb236fe991aff2c8c5cdb5feeafe3d7ed8f9f63fa4ffbe527fcf295feb959b8ff8b7fb646bfd7293ff5859ab7f939fb6427fcf293ff5919ff8c4c1c) (.word 0xf773fd3bfed5fb3effda3ef25b7ef878d9f6afcdcdb6afb6566e8fef2757e78f976efdc3fde4e9fdf0b2ef5f9be95fac9f9fb64e7fcf1f36e3f79337f2c4c8c9cbbe7fdc7fed5f9be71f6ce4efd6267da3e73357f1879e75fcdab67b652bfeb0f334ff19e35f4cf1afce165e57f3f35ffaf1f6cf58fd66acfd33747f1979babf979fb64adfcb2567e996b5fac9c7c5cfb57ef8ff757f2dbf6c3caef7e6ee8fe32d3fe796f3f6c9ce47fde52bfd72b1f2eddf9b98ff3ccd3fae663fe3391ff59a97f9cbcaef7ca5fe7331ff791aff5c7c2cbbd7ebcff37357eb92dbf6cd4ffce1e665fe33c67f5979bb3f84ff9e527feb25e7ed8f9a9ff8ef7b64adfd7293ff5919ff8c2c4c1c)) (.word 0x1bd))) (.word 0x2f73f))))) (.word 0x2bb7f)) (.word 0x2eb7f)))) (.word 0x2f7cf6fe7bb77d7e7f7addcf4b76afb5d5ae9fcad757e7716bebf75afd5aadfcad567e96b736f6deef7b77aebfef5ed5f16e9ff3b75bfadd5abcfdad52fe56f736f7af5dbfb27fead13fe76af3f6b7b57bfa27fced93ff5699ff8b2b4b1b)) (.word 0x11d))) (.word 0x10d))) (.word 0x13d1d1d307e012d022103)) (.word 0x1a28e)) (.word 0x14d))) (.word 0x1a47e))) (.word 0x15d)) (.word 0x15d)))))))) (.node 6 2
(.word 0x123dd) (.node 6 1
(.word 0x15d5d3d3d3d4d23dd241d410313232d2d2d4d3d917e1d01031d31041d41021232947e4d044d142434051523dd255da47e4da28e3d1d1d307e012d0221030d1d509e012d12203d031323040d0d0d3d817e2d12231d311020304d0414242d2d2d0d1d509e014d144002123d033d1332947e4d044d142434050d0d0d0d817e1d211d311d41102030405d05150d0d0d0da47e23dd24a27e3d234d144d2434102030405d055d1525355d3d3d3da47e23dd24031323947e4d044d144d2434050da47e4d244d34405d051556dd2556dd35456d06) (.node 6 0
(.node 5 4
(.word 0x1918e56dd1556dd2556dd35) (.node 5 3
(.node 5 2
(.word 0x1918e5d15) (.node 5 1
(.node 5 0
(.word 0x15d) (.node 4 3
(.node 4 2
(.word 0x1947e4d044d14) (.node 2 3
(.node 3 1
(.word 0x13d) (.node 3 0
(.word 0x13d) (.node 2 1
(.node 2 0
(.node 0 4
(.node 4 1
(.word 0x14d) (.node 1 0
(.node 11 0
(.node 11 3
(.word 0xbb77db3feb2ff9b4b7fb5c5b67fd2dfed6a9ff9b1b6befa6bfc6d55ff369aff7b5b) (.node 11 5
(.word 0xaf9fdecfecaff7b657f95d5bdcfd8fbe56af3f7b4b) (.node 11 8
(.node 11 10
(.node 11 2
(.word 0x2d67f) (.node 11 6
(.word 0x2d67f) (.node 11 1
(.word 0x2d67f) (.node 11 9
(.node 11 4
(.word 0x2f73f) (.node 11 7
(.node 12 0
(.word 0x1f3cffbc7fdb3f1aff5c3c7cfb8fdde7f31ff7879d9dfdc3fce6f0fdb235feb8f919cddff6afca7fcf27257ffb27fbc8d7f9e4d9fdb295ff58b99aff9b3fce559feb233fe99367f6c8c2ccd7fee9fe53fe7939d8ffb39fce52bfd7293fe5959be3f8b7f9e4b5fcb29aff58d9ad7f939fae427fcf293ff5919ff8c4c1c) (.word 0xfde3fde3fed9fa7eff6b3ef255ff38b879daefcdcdb6cf9e566e1fef274feb9395eefde1fde4f1fe71b2b7df9bed1fac9cff9e4fcfd727333bf791d7f6c4c8c7cbbe7f6bbf9bbf9b56cf3cb33fd62e6d1fe31b36cffa9df3cf4afd66e1fe32733793be79cd5f6ce4efd66677e3352ff3899795fcfed77f357db352fe9979ba7f94ff9e4b5fdb252fe996d5fac9c7c2ced77ee3ff74ff2aff3c5cbb77e6ee1fe32de7eb969ff3c7cf31fde595fcb2b272eddf9bb63f5cda3f966d8fe33cc7f59ad3f9cbcaf77eb4fef25a7f391e7f5c7c6cbbd7ebcff375a7ed92bbf5cd4ffce1e725feb36a7f1979ed3f84ff9e467fe325e7eb8f9a9ffa5f7ae4b5fdb293ff5919ff8c2c4c1c)) (.word 0x1bd))) (.word 0x2d9ff))))) (.word 0x2bd7f)) (.word 0x2ed7f)))) (.word 0x2dfcf7be7bbe7d73ff7af78f4b76cf9dd5af1fdad74feb716baff76afd5ab5fdad52fe9656f736f6ef6f77aebfef5b5df16ef3f5b74ff95d5aa7fced5a7ed736f6f7af76bfa67fe2d13fe76af3f5b7b57bfa27fced93ff5699ff8b2b4b1b)) (.word 0x11d))) (.word 0x10d)) (.word 0x12d)) (.word 0x12d)))) (.word 0x12d))) (.word 0x348fc9b451c7a3a3a60fc025a0442061a3af6ef6f77afafef6f5b5df16b77adaef8b6d77ad9ddeb6bbe2dde7eb6e9ff3b1b76afb5d5aebfddabf56ad5f6b2b9b7b7be7b7f3ddaff7aed5fab5ebfb5ae7fcae2d5e7eb6a9ff3b9b7b7bd7af5fd93ff5689ff3b579fadbdb2ffd52ff36ad7f6b4cffc5958da5bdcfd7e7eef3f6cffaeafe6dbbbed6daff5b8b64ff8dd5bdaf5fddafed9ff7bafcdb5bfdae2d93fe3756ef5f4d7f8da6bfe2d6cadb3feb9ff735fd5cdbb77d6d7e36b6bf8b6b5f5faaefd2d35fe56caffab5b3b0b012d12203d031323040d0d0d3d817e2d12231d311020304d041424))) (.word 0x1918e))) (.word 0x15d5d3d3d3da47e23dd240313232d2d2d4d3d917e1d01130d30043d907e1d01031d314d0414021232947e4d044d142434051523dd25))) (.word 0x16d))))) (.word 0x16d6da49e56dd45061623dd266da49e56dd4506a49e56dd456d0616a49e56dd456d066d162636)) (.word 0x1a69ea68e23dd26968ea59ea58e958e0da47e4d244d34405d051525958e0da47e4d244d34405d051556dd2535456d0616968e6d16263646)) (.word 0x17d)) (.word 0x17d)) (.word 0x17d)) (.word 0x17d)) (.word 0x17d))))) (.word 0x18d01dd08)) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece42_1_5 : Safe 0x5555556666666 1920 127 42 168799163754596026488167757949991804469760 374167257737567456687709308073554808157407463621633 :=
  (verify_ok 0x5555556666666 1920 127 42 168799163754596026488167757949991804469760 374167257737567456687709308073554808157407463621633 (.node 8 1
(.node 8 0
(.node 7 6
(.word 0x17d7d7d7da69ea68e967e6d066d166d263646a67e867e6d066d1626967e6d066d166d2636a67e6d266d364656071727377d7d7da69ea68e867e6d066d166d263646a67e867e6d066d1626a67e6d2636867e6d066d166d266d3646560717277d7da69ea68e968e6d066d166d263646a67e967e6d066d166d2636867e6d066d166d266d36465607177d01dd07a69ea68e968e6d066d166d263646a67e867e6d1626967e6d166d2636867e6d166d266d3646567d07172737477d7d7da69ea68ea67e6d2636466d01dd06a49e56dd456d0616a49e56dd456d066d1626a49e56dd456d066d166d2636a38ea27e5d2535a38e5d35456d066d166d266d3646560717277d7da69ea67e967e6d066d166d2636462d56dd52a49e56dd456d066d16262da49e5d45526d066d166d26362da37e5d355d45526d066d166d266d364656071778dd273778dd4757) (.node 7 5
(.word 0x156dd) (.node 7 4
(.node 7 3
(.node 7 2
(.node 7 1
(.node 7 0
(.node 6 5
(.node 6 4
(.node 6 3
(.word 0x15d5d2d2d2d2d4d01dd043d907e1d01031d314d0414947e4d044d14340212324205155d01dd05a47e4da37e3d1d1d217e012d0221030d1d52ae012d12203d031323040d0d0d3d52ae2d12231d311020304d0414242d837e3d033d1332947e4d044d1424345d0515252d2d837e3d033d133d433242a47e4d01dd040da37e3d23304d041424837e3d033d133d23345d055d1525352d947e4d044d144d3442a47e947e4d044d1424947e4d044d144d24345d055d15252d947e4d044d144d34425d055d155d2535456d066d166d26) (.node 6 2
(.node 6 1
(.word 0x16d) (.node 6 0
(.word 0x16d) (.node 5 4
(.word 0x1a38e56dd35) (.node 5 3
(.node 5 2
(.word 0x1a47e4d01dd040d0da37e2d3220304d0414244d01dd040da27e3d23304d0414947e4d044d1424345d055d15) (.node 5 1
(.node 5 0
(.word 0x15d) (.node 4 3
(.word 0x12d837e3d033d1332947e4d044d1424) (.node 4 2
(.node 4 1
(.node 4 0
(.word 0x14d) (.node 0 3
(.node 0 2
(.node 0 1
(.node 1 3
(.word 0x11d) (.node 3 2
(.node 2 1
(.word 0x12d) (.node 11 2
(.node 11 1
(.word 0xbb5fd73fed2ffab4b7fb5c5ae7fd2dfed6c9ffab3b5bbfa6bfced95ff569aff7b5b) (.node 11 5
(.word 0xb7b7dedbeaaff7b557f85cdbdf3d4efe16af6f7b4b) (.node 11 8
(.node 11 9
(.node 11 0
(.word 0x2b57f) (.node 11 6
(.word 0x2b57f) (.node 11 3
(.word 0x2b6df) (.node 11 10
(.node 11 4
(.word 0x2f76f) (.node 11 7
(.node 12 2
(.word 0x1f3b7fbd3fdadf1aff5c1c7cfba7dddbf31ff7839b97fec6fd6475fdb235feb8f919ad7ff6afd27fc72b297ffd2dfbc8d7f8e49dfdb255ff38b99affab6fd64d5fe7233fe991d7f6c8c0ccd7ff6b7e93fe3959b8ffb3e7d64abfd7253fe1939decf8b7f8e5377c325bbf38d9cddfa3e7ae427fc7253ff3919ff8c4c3c) (.word 0xfdcbfde9fed6f97bfee8fef295ff58b839babfcdcd9d5f8e4e7637ef2b5beb9593ebfee67de5737eb1b2777f9b772f9cacff8e57f3d72b332ff791d7f6c4c8c7cbb9feeaff5aff9b363f1cb36fce2e7537e31b3adbfc97f1cf4afce7637e32b33752fe39ad5f6cd4bfce665fe3393bf5899793f3fdd5feb57db352fe9979dadfa4ff8e5377db293be996d5f9cac7c0cdd5ff63ffb5bf4aff1c5cbb5fe6ceafe32df9eb969ff1c7cf367de5977c3272b2ed7f9bd6cf5cea6f8675b3e33cd9f39cdcfacbc9f5ff373ef29b9f591edf5c7c6cbbd7f3f3f375aded92bbf5ce4ffd60e6a77e73ab9f1979edcf84ff8e467fe32577eb8f9c9ff95dfae5377db253ff3919ff8c0c4c3c)) (.word 0x1bd))) (.word 0x2b9ff))))) (.word 0x2dddf)) (.word 0x2eddf)))) (.word 0x2bf3f7b9fbbdbdb3ff7af72f4b5d5f8dcdb737dadb5beb716daff76afcdb377dad93be9616f756f6bf5f5fb6bfef5757f16efcf5b74ff85cdb27fc6d9b9ed756f6f7af76efa67fe2d13fe36abbf5b7b67efa27fc6d53ff3699ff8b0b4b3b))) (.word 0x13d))) (.word 0x10d)) (.word 0x10d)) (.word 0x10d))) (.word 0x5368df8f4747485f804b408840c3475ed7ebebf6f77dedeaeafe2d6ef5757f16babf5b1bbd5d5fc5bbf3d6dd3fe3676ed5f6b9b6d7fbb57e6d9abed61756f6f73f5f9fbb5fef5dabf36dddf6b6cff85c5b3f3d6d93fe3756f6f7af6eefaa7fe6d13fe36abbf5b7b55ffb277ead9bbed699ff8b0b3b4b7be7b7f3ddebeb9ff76afd5af5fdad75feb716a9ff3b9b7b6eefbb5fd73fef75fab5b7fb5c5aa7fcee6ddebe9aff3b4d7fc5ad85b67fd73fee6efab54ff9dcdbb5fdadde769d7f8b6b6f77a9dfd2d35fe16aaff9b5b1b2b012d12203d03132304)) (.word 0x1a47e)))) (.word 0x15d01dd05))) (.word 0x1a38e))))) (.node 6 1
(.node 6 0
(.word 0x16d) (.node 5 4
(.word 0x1a38e56dd35) (.node 5 3
(.node 5 2
(.node 5 1
(.word 0x15d) (.node 5 0
(.word 0x15d) (.node 4 3
(.word 0x12d837e3d033d1332947e4d044d1424) (.node 4 2
(.node 4 1
(.word 0x4343434f5ee7ebf3f77b7dedeaf4fe6daef57a7f36bd3f6b1bbd5e9fcdb7f3dadb3fe3696dadf5b8b76bfb6b7e2d95beb61756f6f6bf5f5fb6bfef5b5bf16ebdf5b74ff85cdb3f3dad93fe3756f6f7af75efa67fe2d13fe369dbf6b7b4effb277ead97beb6a9ff9b0b4b3b7be7bbf3dbdbeb9ff6d6fd5aebfd6d7afed73699ff4b8b7b75efb6bfd73fef6dfab5b7fadcda67fd2e2dbdbead7f4b56bfcdb585ba7fd73fed76fab4cffa5c5b6bfdcede96aaff9b5b77b7a5bfced2dfe1696ff8b6b1b2b2d12231d311020304d04) (.node 4 0
(.node 3 2
(.node 3 1
(.node 3 0
(.word 0x13d) (.node 0 2
(.node 2 1
(.word 0x12d) (.node 1 0
(.node 11 2
(.node 11 1
(.word 0xb6bfd73fee57fab557fadcdae7fd4efeb6c9ffab4b5bbfb37bced9aff56ad7f7b6b) (.node 11 6
(.word 0xbbd7deebe9d7f7b4b7f85c5bdf3d2dfe169eef7b3b) (.node 11 8
(.node 11 9
(.node 11 0
(.word 0x2b2ff) (.node 11 5
(.word 0x2b2ff) (.node 11 3
(.word 0x2b2ff) (.node 11 7
(.node 11 4
(.word 0x2b9ff) (.node 11 10
(.node 12 2
(.word 0x1d6bffa5ffdabf4d7f1c6cacdcbfcf5ffad9f78d9f74fed67be7637c32adde395919e75ff5afcbd7db1f297ff9aefbc93bfb646bfc3255ff3839d6ef8d7fbe4cbfe7237be991aff0c8c5ceb77f6bbe3dded8f9f6cf94ffbe4a7fc7255feb939d8ff8b7fb646bfd7253ff3819cbdfa3e7b6427fc7253ff3919ff8c4c3c) (.word 0xef4ffd2ffed5fb3bffd8bef29afef838d9f6afcdcd9e9fb64e76b3ef2b5de38f976bfec6fde56b7df032ee7f9b3d3f9cafe7b6567fc71f3ae9f7953df0c4c8cacbb9ffdd3fed5f9b373f6cd4bfce267d8beb335df1839e75fcd9b1fb64abfe707335bf19e35f4cf1afd6065e4fcff35ffcf4f6cf5a7ce72f3d33b59f1979daefa7e7b652f7c32979e996b5f9cac7c5cfb57f7b3fb5df4def6c1c9edfe6ddabe32d3fe396fcf6cacd47fde4abfd7271f2ed7f9b98ff1ccd6fae663fe3351ff39c9dfacbc9edfd277eb331ff791aff5c7c0cbbd7f3f3f3735deb91dbf6ce4ffd60e6677e33c79f3979dbcf84ff8e4a7fe723b7ed8f9c9ff8edfb652f7d7253ff3919ff8c0c4c3c)) (.word 0x1bd))) (.word 0x2f75f))))) (.word 0x2dbdf)) (.word 0x2ebdf)))) (.word 0x2f73f5f9fbb5fdbf9f7abd3f4b5e9fb5cdb6b7c2db5de3716deef75afcdb2f7c2d979e96b756f6bebf7b5fb6bfef5ed5f16e9ff1b75efadcdb3f3dad93be16f756f7af6defaa7fe6d13fe369dbf6b7b67efa27fc6d53ff3699ff8b0b4b3b)) (.word 0x11d))) (.word 0x10d))) (.word 0x13d1d1d217e012d022103)) (.word 0x1a37e)) (.word 0x14d))) (.word 0x1a47e))))) (.word 0x12d2d2d2d5d4d3d807e1d01130d30043d907e1d01031d314d0414947e4d044d143405908e1d011d311d415d051502123242)) (.word 0x1a38e)))) (.word 0x16d01dd06)))) (.word 0x16d6da49e56dd4506166d01dd06a49e56dd456d0616266d01dd06a49e56dd456d0616a49e56dd456d066d162636)) (.word 0x1a69ea68e6d01dd06a59ea58e2d947e4d044d144d344256dd2535456d0616968e6d066d16263646)) (.word 0x17d)) (.word 0x17d)) (.word 0x17d)) (.word 0x17d)) (.word 0x17d)))) (.word 0x18d)) (.word 0x18d)) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece42_1_6 : Safe 0x5555556666666 1920 127 42 168799163247684339196868453032575591514880 374167257737567457255775271995901069336973288686593 :=
  (verify_ok 0x5555556666666 1920 127 42 168799163247684339196868453032575591514880 374167257737567457255775271995901069336973288686593 (.node 7 1
(.node 7 0
(.word 0x17d) (.node 6 5
(.node 6 4
(.word 0x1a68e23dd26968e6d066d166d2636) (.node 6 3
(.node 6 2
(.word 0x1968e6d066d16) (.node 6 1
(.word 0x1a49e5d4d4d2d2d2d3d908e1d01031d310212320414917e0d0d0d3d817e2d12231d311020304d0414242d2d2d0d917e4d144002123d033d1332917e4d142434050d0d0d0d817e1d211d311d41102030405d05150d0d0d0d4d3d817e2d12231d3114917e4d1424917e4d144d2434102030405d055d15250d0da28e3d233d4330405d055d155d2535456d06) (.node 6 0
(.node 5 4
(.node 5 3
(.word 0x53534b4b4b475df9edfcf7bcfdedeb7b3ead6ef5bd9f56decf5b3bbd6f67d5afcfd6d79fe76d6b97f4b7b7b6fae5fded62fe96573716ebef6df7ae7fef572fef6f57f4b7a7f95d5adcfd6d69fe773716efaf7abfa73fded29fe76b73f5b8b4f7fad1fe6d6afe96d4ffab2b6b1b7b9fbbcfd76fed9ff5cbfcdb67fd2dbdbeb7569cff6b8b7b7abfae7fdb3feeb7f9b65ffa5d5a73fdaded76fed6df6b65bfd5ad95bd3fdb3feaf9f9b4e7fb5bdae7fdcf3ed6c9ffab4b7bcfa2ffc6d17fe568bff7b5b3b0b0102123d033d13320414917e0da28e3d23304d041424a28e3d23345d055d155d25) (.node 5 2
(.node 5 1
(.word 0x15d) (.node 5 0
(.word 0x15d) (.node 4 3
(.word 0x1917e0da28e3d23304d0414917e4d1424) (.node 4 2
(.word 0x1917e0d0da28e2d3220304d0414) (.node 4 1
(.node 4 0
(.node 3 2
(.node 3 1
(.word 0x10d1d208e012d12203d03) (.node 3 0
(.node 1 2
(.node 2 0
(.word 0x12d) (.node 1 0
(.node 11 0
(.node 11 2
(.word 0xae7fdb3fee37f9b64ffa5d5b73fd8fbe96b4ff9b6b67efaadfc6d56ff369b7f8b5b) (.node 11 5
(.word 0xbde7dde7e9b7f8b45ff9dbdbbcfd17fe769b7f8b1b) (.node 11 7
(.node 11 10
(.node 11 3
(.word 0x2c9ff) (.node 11 4
(.word 0x2c9ff) (.node 11 1
(.word 0x2c9ff) (.node 11 8
(.node 11 6
(.word 0x2dcff) (.node 11 9
(.node 12 0
(.word 0x1eb6ffd37fed3f2b7f2c5c9cee6fd7b7f567f78b9ef1fdc9fc66e2fcf256fe5938f9e79ffacfc6dfd72326bff997fbc95bfae467fcf293ff5859ab7f8cffc6527feb23b7ed919ff3c7c4cd5bfee5fe36feb919eb3faa7fc6527fcb293fe9959b8ff85ffae467fd3293ff5879b5bf939fae453fcb2a9ff591cff7c6c1c) (.word 0xf7b3fe9bff69fb3effad3ef266ff1858b9eb6fcdcdbb4fae566e4fef272fe59196befdc5fde4e6fe30f2dedf9bf49fac9f9fae4f3fcb2335e3f792dbf3c6c7c9cb7e7fbc7fd6df9be71f5cea6fd6367ad3e7332fef859e79fcda5e7ae547feb0b3337ef9e59f6cf2cfce1e5e57f3f33ffb71f5cfa8fd66d4fdb3727ef979b97f9b9fae4d6fcf26a7ed9759fac9c8c4cf5b7eecff72ff337f5c2cadf7e6ee4fdf2e9fe59773f5c9ce87fde547fd32b232d7df9b98ff2cccdfa6663fdf3a1ff59b4bf9cbcadf7cd2fe7331ff7919ff4c8c3cb7b7ebcff3732fe99367f5cda7fce16672fdf3ca7f5979bd3f8a7f96553feb26e7eb919b4ff8f77ae4d6fd32a9ff591cff7c3c6c1c)) (.word 0x1bd))) (.word 0x2ef3f))))) (.word 0x2bdbf)) (.word 0x2f5bf)))) (.word 0x2efcf6fe7bdb7d7e7f7adecf6b7b4fadd5ae6fced72fe56f6bb7f7acfd5ad6fced6a7ed6973716dbef75f7ae7fef5d6def6f4ff2b7adfa5d5adcfd6d697e771736ef6f5edfb53fead29fe56b73f5b8b5bdfa53fcada9ff569cff7b3b6b1b)) (.word 0x11d))) (.word 0x11d)) (.word 0x13d))) (.word 0x1a28e)) (.word 0x14d)) (.word 0x14d)))))) (.node 5 1
(.word 0x14d4d2d2d2d3d918e1d01031d3102123204144da28e3d1d1d409e012d0221030d1d208e012d12203d031323040d0d0d3d817e2d12231d311020304d0414242d2d2d0d1d409e014d144002123d033d13320da28e3d23304d044d1424345d05) (.node 5 0
(.node 4 3
(.node 4 2
(.word 0x1917e4d14) (.node 2 3
(.node 3 1
(.word 0x13d) (.node 3 0
(.word 0x13d) (.node 2 1
(.node 2 0
(.node 1 4
(.node 4 0
(.word 0x14d) (.node 1 0
(.node 11 0
(.node 11 3
(.word 0xbdb7db9fea9ff9b45ffadbdb73fd17feb6a9ff9b1b67efa67fc6d53ff3699ff8b4b) (.node 11 4
(.word 0xaedfdd6fed1ff8b68ff95d5bbcfd8fbe56b73f8b6b) (.node 11 7
(.node 11 10
(.node 11 2
(.word 0x2cb7f) (.node 11 5
(.word 0x2cb7f) (.node 11 1
(.word 0x2cb7f) (.node 11 9
(.node 11 6
(.word 0x2ef3f) (.node 11 8
(.node 12 0
(.word 0x1f3cffdc7fed3f19ff4c3c8cf78fdbe7f31ff7879dcdfdc3fce6e8fd7233fe9918f9d6dffb2fca7fcf2726bffa97fbc8cff9e4adfd72a3ff589999ff95bfce52dfeb239fed92b7f5c7c2cccffee5fe53fe7939d8ffb39fce547fd32a9fe5959bb3f85ff9e4adfcb296ff58b9b67f939fa6453fcf2a9ff591cff7c6c1c) (.word 0xfbe3fee3ff69fabeff673ef263ff389879d9efcdcdbb4f9e566e1fef272fe99395befdd1fde4e9fe7172bbdf9bf61fac9e7f9e4fcfd327339bf791e7f5c6c7c8cb7e7f67bfadbf9b4bcf3cb1bfd6266a9fdf17356ffb4df3cfa2fd66e1fdf27337a9be79d65f5cea6fd66737df368ff38d9795fcfecf7f597d7368fed979b97f9a7f9e4d9fd7268fed9765fac9c8c2cecf7ee3ff72ff31ff3c4cb5f7e6ee1fdf2ee7e9974ff3c8cf19fde58dfcb2b272d7df9bab3f4cd53f966acfdf3c67f59ab3f9cbcadf7ed8fef26c7f391b7f4c8c5cb7d7ebcff376c7eb935bf4cda7fce1e751feb35c7ef979f63f8a7f9e473fdf26e7e9919b4ffaaf7a64d9fd72a9ff591cff7c2c6c1c)) (.word 0x1bd))) (.word 0x2dcff))))) (.word 0x2be7f)) (.word 0x2f67f)))) (.word 0x2dfcf77e7bde7d79ff7aef8f6b7b4f9dd5ae9fd6d72fe96f6b9ff7b2fd5ad9fd6d68fed6571736ebef6df7ae7fef5b3def6f73f4b7a7f95d5ad3fced6c7eb73716efaf7b3fa73fded29fe76b73f4b8b5bbfa53fceda9ff569cff7b2b6b1b)) (.word 0x11d))) (.word 0x11d)) (.word 0x12d)) (.word 0x12d)))) (.word 0x12d))) (.word 0x29a9a5a5a5a7b231c3a02261a60042464082922fd451c7a3a3aebef6df7aedfef6f5b3def6977ad9ef7b6cf7a595deb67bdedee7e96f4ff2b1b7b4fadd5ae7fded3f56b69f5b3b9b8b77e7b7f3ded7f7af69fab5f5fadaf3fceded6e7e96b4ff2b9b8b77b7afafda9ff5694ff2b5b9fa5c5b57fd697f36b6bf5b4e7fbd9d8db5bbcfd7e7ef73f6e7fae5fe6dbdbeb6d9ff4b7b6a7f8dd5c5afafded7edcff77cfcdb2ffd6deda9fe3756f79f4cff8da67fded2cedb9febcff71bfd5cdbdb7d56fe36ab7f7b5b5dbfad5fdad33fe76d1ffab4b2b0b012d0221030d1d208e012d12203d0313234d041424)) (.word 0x15d))))) (.word 0x1a49e)) (.word 0x16d)))) (.word 0x1a68e23dd26))) (.word 0x1a69e45dd46))) (.word 0x17d01dd07)) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece42_1_7 : Safe 0x5555556666666 1920 127 42 168799163247674435676554169990367808586496 374167257737567457255785175516215352379181071614977 :=
  (verify_ok 0x5555556666666 1920 127 42 168799163247674435676554169990367808586496 374167257737567457255785175516215352379181071614977 (.node 7 1
(.node 7 0
(.node 6 5
(.node 6 4
(.word 0x1a68e968e6d066d1626968e6d066d166d2636) (.node 6 3
(.word 0x16d01dd06a49e2d2d2d2d5da37e837e3d033d134d044d143405908e1d011d311d415d051502123242a37e2d837e3d033d13320da28e3d23304d044d1424345d055d15252d2d837e3d033d133d4332425d055d155d2535456d0616968e6d066d1626) (.node 6 2
(.node 6 1
(.node 6 0
(.word 0x16d) (.node 5 4
(.node 5 3
(.word 0x14d4d2d2d2d3d908e1d01031d3102123204144da38e3d1d1d42ae012d0221030d1d208e012d12203d031323040d0d0d3d42ae2d12231d311020304d0414242d837e3d033d13320da38e3d23304d044d1424345d055d155d25) (.node 5 2
(.node 5 1
(.word 0x15d) (.node 5 0
(.word 0x15d) (.node 4 3
(.node 4 2
(.word 0x10d0da38e2d3220304d044d14) (.node 4 1
(.node 4 0
(.word 0x14d) (.node 0 3
(.node 0 2
(.node 0 1
(.node 1 3
(.word 0x11d) (.node 3 2
(.node 2 1
(.word 0x12d) (.node 11 2
(.node 11 1
(.word 0xbd9fd79fec9ffab45ffadbdaf3fd17feb6c9ffab3b57bfa67fced93ff5699ff8b4b) (.node 11 4
(.word 0xb6f7dd7beb1ff8b58ff85cdbbf3d4efe16b76f8b6b) (.node 11 7
(.node 11 9
(.node 11 0
(.word 0x2ae7f) (.node 11 5
(.word 0x2ae7f) (.node 11 3
(.word 0x2abdf) (.node 11 10
(.node 11 6
(.word 0x2ef6f) (.node 11 8
(.node 12 2
(.word 0x1f3b7fdd3fecdf19ff4c1c8cf7a7dbdbf31ff7839bc7fec6fd6479fd7233fe9918f9b67ffb2fd27fc72b2abffc9dfbc8cff8e49dfd7263ff389999ffa5efd64b9fe7239fed91e7f5c7c0cccfff677e93fe3959b8ffb3e7d64c7fd3269fe1939dbcf85ff8e52f7c3257bf38b9d6dfa3e7a6453fc7269ff391cff7c6c3c) (.word 0xfbcbfee9ff66f9bbfee4fef2a3ff589839b9bfcdcd9cdf8e4e7637ef2b3be99593bbfed67de56b7eb1727b7f9b6f2f9cae7f8e57f3d32b338ff791e7f5c6c7c8cb79fee6ff6cff9b2b3f1cb1efce2672b7df17397bfd47f1cfa2fce7637df2b33768fe39b65f5cda3fce671fdf3a9bf58d9793f3fdcdfed97d7368fed979d9dfaa7f8e55b7d72a9bed9765f9cac8c0cdcdff63ffb3bf51ff1c4cb5dfe6ce6fdf2ef9e9974ff1c8cf1e7de58f7c3272b2d77f9bcbcf4ce56f8672f3df3c79f39cbcfacbc9ddff5b3ef2ad9f591bdf4c8c5cb7d7f3f3f376cdeb935bf4cea7fd60e6d37e739d9ef979f6cf8a7f8e473fdf26b7e9919d4ff9adfa655b7d7269ff391cff7c0c6c3c)) (.word 0x1bd))) (.word 0x2bcff))))) (.word 0x2dedf)) (.word 0x2f6df)))) (.word 0x2bf3f779fbddbdb9ff7aef2f6b5cdf8dcdb6b7d6db3be96f6d9ff7b2fcdb5b7d6da9bed6171756ebbf5ddfb67fef5737ef6f7cf4b7a7f85cdb53fc6dad9eb75716efaf7b6fa73fded29fe36b5bf4b8b6befa53fc6d69ff369cff7b0b6b3b))) (.word 0x13d))) (.word 0x10d)) (.word 0x10d)) (.word 0x10d))) (.word 0x5368e38f47475d77ebbbf6defdedeae6fded2ef5737ef6b9bf4b0bbd5cdfbdbdf3d2de9fe1676f66f5b9b6cffbd9be6dacdeb6375716ef3f5f9fbd9fef5ecdf36deef5b6e7f8dbdb5f3d2da9fe175716ef9f6f77ad3fe6d29fe16b5bf4b8b5affb53beadaddeb69cff7b1b3b6b77e7b7f3deedebcff6cefd5af9fd6d73fe96f6b4ff3b9b8b6f77bd9fd79feef6fab55ffadbdad3fcee6deede99ff3b4cffbda58db73fd79fee3dfab5a7f9dcdbd9fd97be769e7f7b5b6defa9dfdad33fe36b1ff9b4b0b2b012d0221030d1d208e012d12203d03132304))) (.word 0x1a37e)))) (.node 5 1
(.word 0x68df8b4b4b534f6423874040c74c41075040848c8343434f5de7ebf3f7bb7dedeaf8fe6d6ef57c7f36be3f5b1bbd5f1fcdb7f3d6db9fe36d6d9df4b7b7b3fb677deda3be96175716ebbf5ddfb67fef5b3bef6f5df4b7a7f85cdb5f3d6da9fe375716efaf7aefa73fded29fe369ebf5b8b4f7fb537eadabbe96b4ff9b0b6b3b7be7bbf3db7beb9ff6cefd5ae7fd2d7cfeb7369cff6b8b7b7aefb67fd73feebdfab55ffa5cda73fdadedb7beb67f6b5b3fcdad85bd3fd73fecf6fab4e7fb5bdb67fdceded6a9ff9b4b7bb7a2ffced17fe168bff7b5b1b2b2d12231d311020304d044d1424345d05) (.node 5 0
(.node 4 3
(.node 4 2
(.node 4 1
(.word 0x14d) (.node 4 0
(.word 0x14d) (.node 3 2
(.node 3 1
(.word 0x10d1d208e012d12203d03) (.node 3 0
(.node 1 2
(.node 2 0
(.word 0x12d) (.node 1 0
(.node 11 2
(.node 11 0
(.word 0xb67fd73fee67fab54ffa5cdaf3fd4efe96d4ffab6b57bfb2f7cedacff56b67f8b5b) (.node 11 5
(.word 0xbddbddede9e7f8b45ff8dbdbbf3d17fe369bdf8b3b) (.node 11 7
(.node 11 9
(.node 11 1
(.word 0x2a9ff) (.node 11 4
(.word 0x2a9ff) (.node 11 3
(.word 0x2a9ff) (.node 11 8
(.node 11 6
(.word 0x2bcff) (.node 11 10
(.node 12 2
(.word 0x1db3ffd1ffecdf567f0c5cacde3fcf9ff979f78b9ef4fece7c6763bc7297be1958f9e76ffab7c6f7d7232abff99dfbc93bfae467fc7253ff3819cbdf8cffc64a7fe723bded919ff1c7c4ce5eff677e37beb919ebcf9a7fc64a7fc3253fe9939d8ff85ffae467fd3253ff3839d5efa3e7ae453fc3269ff391cff7c6c3c) (.word 0xef8ffe8fff66fb3bffac7ef2acff1818b9eb9fcdcd9f1fae4e7673ef2b3be19196bbfec77de567be3072de7f9b3e3f9cafe7ae573fc32339e9f794def1c6c7cacb79ffbd3fd73f9b2f3f5cda3fce367ac7eb333bef819e76fcd959fae4c7fe703333def9e56f6cf2b7d60e5e4fcff33ffd74f5cfaa7ce7573db3b39ef979d9dfabe7ae557bc72ab9ed9756f9cac8c4cf5cff6f3fb3bf53df5c0c9ddfe6dae7df2e9fe1977cf5cacd87fde4c7fd327232d77f9b98ff0cccf7a6663fdf361ff39d4efacbc9ddfd53beb331ff7919ff4c8c1cb7cff3f3f3733be991ebf5cea7fd606673bdf3cb9f3979ddcf8a7f864d3fe723d7eb919d4ff8f5fae557bd3269ff391cff7c1c6c3c)) (.word 0x1bd))) (.word 0x2ef6f))))) (.word 0x2ddef)) (.word 0x2f5ef)))) (.word 0x2ef3f5f9fbd9fdbf9f7abe3f6b5f1fadcdb67bc6db3be16f6dbdf7ab7cdb57bc6dab9ed6975716bbbf75dfb67fef5d73ef6f4ff0b7af7a5cdb5f3d6da9de371756ef9f6ef7ad3fe6d29fe169ebf5b8b6bf7a53fc2d69ff369cff7b1b6b3b)) (.word 0x11d))) (.word 0x11d)) (.word 0x13d))) (.word 0x1a38e)))) (.word 0x12d2d2d4d3d807e1d01130d30043d908e1d01031d314d0414021232)) (.word 0x1a37e)) (.word 0x15d))))) (.word 0x1a49e))) (.word 0x16d01dd06)) (.word 0x1a68e)))) (.word 0x1a69e45dd46)) (.word 0x17d)) (.word 0x17d)) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece42_1_8 : Safe 0x5555556666666 1920 127 42 168799163247615014554667895206051603022592 374167257737567457255814886077158777966522364085249 :=
  (verify_ok 0x5555556666666 1920 127 42 168799163247615014554667895206051603022592 374167257737567457255814886077158777966522364085249 (.node 7 3
(.node 7 2
(.node 7 1
(.node 7 0
(.node 6 5
(.word 0x1a68e23dd266d01dd06a49ea57e957e5d055d1525957e5d055d155d2535456d0616968e6d066d162636a68e23dd26968e6d066d166d263646) (.node 6 4
(.node 6 3
(.node 6 2
(.word 0x1968e6d066d16) (.node 6 1
(.node 6 0
(.word 0x16d) (.node 5 4
(.node 5 3
(.word 0x15d4d4d2d2d2d908e1d0102123d033d133204144da27e1d1d42ae012d02213d033d132304a27e0d1d42ae012d12203d033d13234d041424a27e3d2334054d4d2d2d1d123d033d133204144da27e0d1d409e012d12203d033d1323042d0d3d03321d211d314d041424a27e3d23345d0515957e5d055d1525) (.node 5 2
(.node 5 1
(.word 0x14d4d3d3d2d907e1d01021d2103231d3104144da28e0d1d409e013d13302d022d1223043d3d0d2d022d1203231d314d0414244da28e0d1d409e012d12203d033d1323042d0d3d03321d211d314d04140da28e3d23304d044d1424345d05) (.node 5 0
(.node 4 3
(.node 4 2
(.word 0x1a28e1d2d123d033d13234d044d14) (.node 4 1
(.word 0x68a383475b5febaff75efdedeae9fdecaef574fef6ba7f2b0bbd5d3fbdbdf3cadee7e16b6f5af3b8b75bfbd6be2dcb5e76375736dcff5e7fbd6fef5eb5f16efaf3b779f8dbdb9f3cadce7e175736dedf77d7adcfe2d4e7e16b67f2b9b5bbfb9cbeadcf5e76af3f7b1b5b6b77e7b7f3debdebdbf75afd5af6fced76fe56f6b73f5b9b8b77d7bd6fd7b7eddefab4dff9dbdadcfd6e2debdeab7f5b55bfbd958dbbcfd7b7ed3dfab5b9fadc5bd6fd97beb69dbf7b3b75efa57fdad2bfe3695ff8b2b0b4b012d12203d033d13234d04) (.node 4 0
(.node 3 2
(.node 3 1
(.word 0x13d) (.node 3 0
(.word 0x13d) (.node 1 2
(.node 2 0
(.word 0x12d) (.node 1 0
(.node 11 4
(.node 11 1
(.word 0xbd6fd7b7ecb7fab45ff9dbdafcfd17fe76cb7fab5b4effaadfd6d96ff56ab7f9b2b) (.node 11 2
(.word 0xbaf7db7beb37f9b4aff85c5b7f3d2bfe16b5ef9b6b) (.node 11 7
(.node 11 8
(.node 11 0
(.word 0x29dbf) (.node 11 3
(.word 0x29dbf) (.node 11 5
(.word 0x29bdf) (.node 11 10
(.node 11 6
(.word 0x2ddef) (.node 11 9
(.node 12 4
(.word 0x1eaf7fd73feb5f2b7f2c1c9ceee7d77bf567f7839bd3ff58fd64b6fcf256fe5938f9b5bffacfd2dfc72b2ceffcb5fbc8aff8e457fcf22bff1859ab7fa5efd6476fe323b7ed91dbf3c7c0cd5bffad7e96fe3959bb3fabe7d64cdfcb26e7e1919ebcf85ff8e52f7c3237bf1879e79fa3e79649cfc726e7f192f3f7c6c5c) (.word 0xf73bfeb9ff5af9affee1fef2c6ff585839ba7fcdcd9d3f8e467ac7ef2d6be59593afff5c7de5ae7eb0f279ff9b5cef8cb79f8e5bf3cb2b35a7f792dbf3c6c7c9cae7fee9ff6b7f9b18ff1ca9efc61672e7df0f397bfe53f1cfa8fc67ac7df2b3376a7e39b59f3cda9fc66b4fdf3ce3f58d9793cffdd3fed67cf36a7ed979eb5fb39f8e59e7cf2ce3ed9759f8cac9c0cdd3ffacffd6bf637f1c2cad7fe6ce9fdf2ef9e59773f1c9ce9e7de54f7c3232b2b5ff9bcbcf2ce5cf8672f3df3a79f19cbcfacbc9d7ff9e3ef2cf1f592bdf2c9c3caf77f3f3f369dde79367f2cf39fd60e6dc7e339f1ef979f78f939f8e4bcfdf26cfe5939e73f9b3f9659e7cf26e7f192f3f7c0c6c5c)) (.word 0x1bd))) (.word 0x2bdbf))))) (.word 0x2ef9f)) (.word 0x2f79f)))) (.word 0x2bcff6e7fbd7bdde7f7adcef6b5d3f8dc5bae7cedd6be56f6eb7f7acfc5b9e7cedce3ed6173756daff5d7fbadfef574fef6f7cf2b7b9f85c5b9cfc6dcf1e775736deef7bcfabcfded4e7e36b67f2b9b73efa9cfc6d6e7f16af3f7b0b6b5b)) (.word 0x11d))) (.word 0x11d)))) (.word 0x1a28e)) (.word 0x14d)))) (.node 4 2
(.node 4 1
(.node 4 0
(.word 0x14d) (.node 3 2
(.node 2 1
(.word 0x12d) (.node 2 0
(.word 0x12d) (.node 0 3
(.node 3 1
(.word 0x13d) (.node 1 0
(.node 11 4
(.node 11 0
(.word 0xbadfd76fed5bfab4aff95c5afcfd2bfe56d5bfab6b4effb2f7d6dab7f56b5bf9b3b) (.node 11 3
(.word 0xbd7bdbbdeadbf9b45ff8dbdb7f3d17fe36abdf9b5b) (.node 11 7
(.node 11 8
(.node 11 1
(.word 0x29b7f) (.node 11 2
(.word 0x29b7f) (.node 11 5
(.word 0x29b7f) (.node 11 9
(.node 11 6
(.word 0x2bdbf) (.node 11 10
(.node 12 4
(.word 0x1dadffd4ffeb5f55bf0c3cacde9fcf6ff979f7879ddcff5a7ce537bc7297be1958f9d5effab7caf7cf272ceffab5fbc8aff9e457fc722bff1819cbdf95bfce46dfe323bded92b7f1c7c2ce5effad7e57be7939dbcf9b9fce46dfc3236fe5919eb3f85ff9e4adfcb236ff1839e76fa3e79e49cfc326e7f192f3f7c6c5c) (.word 0xef2ffea7ff5afaafff637ef2cb7f381879dadfcdcd9e5f9e467ad3ef2d6be19395afff597de5adbe7072b9ff9b3cbf8cb7e79e5bcfc32739b9f794def1c6c7cacae7ff773fb5bf9b1cff3c8e7fc6367637eb356bef819d5efcd8c7f9e4cdfe303356def9d56f6ceab7d60e5e4f3ff56ffe5cf3cfaa7c679d3db3d69ef979eb5fb3e79e59dbc72ce9ed9756f8cac9c2ced6ffaf3fd6bf63df3c0c9d7fe6d6b7df2ee7e1977cf3cacd99fde4cdfcb23272b5ff9bab3f0cd5b7966acfdf3667f19e72facbc9d7fd9cbeb3567f792b7f2c9c1caf6ff3f3f36adbe592ebf3cf39fd6066bcbdf3ae9f1979ef4f939f864dcfe325d7e7939e73f975f9e59dbcb26e7f192f3f7c1c6c5c)) (.word 0x1bd))) (.word 0x2ddef))))) (.word 0x2ef6f)) (.word 0x2f76f)))) (.word 0x2dcff5e7fbd6fddf9f7abcbf6b5e5f9dc5badbc6dd6be16f6ebdf7ab7c5b9dbc6dce9ed6575736baff6d7fbadfef5b5bef6f73f0b7bb795c5b9f3cedce5e373756dedf77b7adcfe2d4e7e16aebf3b9b73f7a9cfc2d6e7f16af3f7b1b6b5b)) (.word 0x11d))) (.word 0x10d)))) (.word 0x1a28e))) (.word 0x5368a387475b9febcff7af7dedeaf2fe2ceef5797f16bcbf3b1bbd5e5fc5bbf3cedde7e36d6eb5f2b7b7adfbad7dedc6be56175736daff5d7fbadfef5d6bef6f75f2b7b9f85c5b9f3cedce7e375736deef7bafabcfded4e7e36aebf3b9b57dfb9c7eadcebe56b73f8b0b6b5b7be7b7f3dd7bebb7f75afd5aedfcad7b7e7716af3f6b9b7b7bafbadfd76fedbdfab4dff95c5abcfdadedd7beb5bf6b5adfc59d85bdcfd76fecdefab579fb5bdbadfdabded69b7f8b2b7af7a2ffd6d17fe168bff7b3b1b4b013d03312d022d122304)) (.word 0x14d4da28e3d2d908e1d01120d20032d908e1d01021d213d0313230414))) (.word 0x15d))) (.word 0x1a57e))) (.word 0x1a59e))) (.word 0x16d01dd06))) (.word 0x1a68e23dd26)) (.word 0x1a69e))) (.word 0x17d)) (.word 0x17d)) (.word 0x17d)) (.word 0x17d)) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma run42_1 : Covered 42 0x5555556666666 := by
  refine ⟨1920,127,374167257733482074037016177065150395475659667292161,by unfold Start; decide +kernel,?_⟩
  exact
    (fork 10 6 (by decide) (by decide)
    (fork 10 5 (by decide) (by decide)
    (fork 10 4 (by decide) (by decide)
    (fork 10 3 (by decide) (by decide)
    (fork 10 2 (by decide) (by decide)
    (fork 10 1 (by decide) (by decide)
    (verify_ok 0x5555556666666 1920 127 42 171502312928153295108334167602674173739008 374167257733482074037016177065150395475659667292161 (.word 0x1ad) (by decide +kernel))
    (fork 10 0 (by decide) (by decide)
    (verify_ok 0x5555556666666 1920 127 42 170141183460469541254480669172947092505600 374167257736204332972383684772857392335113821372417 (.word 0x1ad) (by decide +kernel))
    (fork 9 6 (by decide) (by decide)
    (fork 9 5 (by decide) (by decide)
    (fork 9 4 (by decide) (by decide)
    (fork 9 3 (by decide) (by decide)
    (fork 9 2 (by decide) (by decide)
    piece42_1_1
    (fork 9 1 (by decide) (by decide)
    (fork 9 0 (by decide) (by decide)
    (verify_ok 0x5555556666666 1920 127 42 168800490873221135243569749505268967801344 374167257737566127054065331084647342668405394129921 (.word 0x19d) (by decide +kernel))
    (fork 8 6 (by decide) (by decide)
    (fork 8 5 (by decide) (by decide)
    (fork 8 4 (by decide) (by decide)
    piece42_1_2
    piece42_1_3)
    (verify_ok 0x5555556666666 1920 127 42 168800326017795954134044998998277696258048 374167257737566293856601911525429642176339260753409 (.word 0x18d35dd3845dd48) (by decide +kernel)))
    (verify_ok 0x5555556666666 1920 127 42 168800324719721662129085636529386432757760 374167257737566294505639096204090818113179192673793 (.word 0x18d46dd4856dd58) (by decide +kernel))))
    (verify_ok 0x5555556666666 1920 127 42 168799992412722715900117410577621358477312 374167257737566459361064277313615568620170468410369 (.word 0x19d01dd09) (by decide +kernel))))
    (fork 9 2 (by decide) (by decide)
    (verify_ok 0x5555556666666 1920 127 42 168799327798724823442180958392650601332736 374167257737566791668063223542583794853376151274497 (.word 0x123dd) (by decide +kernel))
    (fork 9 1 (by decide) (by decide)
    (fork 9 0 (by decide) (by decide)
    (fork 8 6 (by decide) (by decide)
    (fork 8 5 (by decide) (by decide)
    (fork 8 4 (by decide) (by decide)
    (verify_ok 0x5555556666666 1920 127 42 168799163916855303317382274122336933249536 374167257737567456282061116000520246756940651185153 (.word 0x18d8d7d46dd4756dd577d7d7d7da68e45dd46a67e23dd26867e6d066d166d2636a67e6d266d3646560717273745dd477d23dd277d7da68ea67e867e6d066d166d2636462d56dd52a48e56dd456d066d16262da48e5d45526d066d166d26362da37e5d355d45526d066d166d266d36465607177d01dd07a68ea67e23dd26867e6d166d2636466da48e56dd4506a48e56dd456d061623dd26a48e56dd456d066d166d26363d3d3d3d2d2d2d0d817e5d155002124d044d144223dd2503132343817e5d155d2535817e5d155d255d35456d066d166d266d3646567d071727377d7da67e45dd463d56dd532da47e5d45526d066d166d26363d2d5d255d45536d066d166d266d364656071779dd2779dd37475767081889dd2889dd38) (by decide +kernel))
    (fork 8 3 (by decide) (by decide)
    (fork 8 2 (by decide) (by decide)
    piece42_1_4
    piece42_1_5)
    (verify_ok 0x5555556666666 1920 127 42 168799163592336749658954394417676305826304 374167257737567456768838946488161489993916777251841 (.word 0x18d23dd28) (by decide +kernel))))
    (fork 8 4 (by decide) (by decide)
    (verify_ok 0x5555556666666 1920 127 42 168799163267818195991084087590285601669632 374167257737567456931098223326818433288991982765057 (.word 0x145dd) (by decide +kernel))
    (fork 8 3 (by decide) (by decide)
    (fork 8 2 (by decide) (by decide)
    (fork 8 1 (by decide) (by decide)
    (fork 8 0 (by decide) (by decide)
    (fork 7 6 (by decide) (by decide)
    (verify_ok 0x5555556666666 1920 127 42 168799163247694281398086020728909092356864 374167257737567457255616776985246312993652610188289 (.word 0x17d7d7d7da69e45dd46a67e23dd26967e6d066d166d2636a67e6d266d3646560717273778dd4778dd57) (by decide +kernel))
    (fork 7 5 (by decide) (by decide)
    (fork 7 4 (by decide) (by decide)
    (fork 7 3 (by decide) (by decide)
    (fork 7 2 (by decide) (by decide)
    piece42_1_6
    piece42_1_7)
    (verify_ok 0x5555556666666 1920 127 42 168799163247654628635925603835600678421248 374167257737567457255795079036529635491740418851841 (.word 0x17d23dd27) (by decide +kernel)))
    piece42_1_8)
    (verify_ok 0x5555556666666 1920 127 42 168799163247535786387431264385588413858560 374167257737567457255854500163137700157436477850625 (.word 0x17d45dd47) (by decide +kernel))))
    (verify_ok 0x5555556666666 1920 127 42 168799163227253376783779593961641162572288 374167257737567457275899186588897983417599861474561 (.word 0x18d) (by decide +kernel)))
    (verify_ok 0x5555556666666 1920 127 42 168799163186688557576476253113746657903104 374167257737567457296181596192549653841547114857473 (.word 0x18d) (by decide +kernel)))
    (verify_ok 0x5555556666666 1920 127 42 168799163105558919161869571417940472889856 374167257737567457336746415399852994689458795201537 (.word 0x18d) (by decide +kernel)))
    (verify_ok 0x5555556666666 1920 127 42 168799162943299642332656207885624974246400 374167257737567457417876053814459676525968108831745 (.word 0x18d) (by decide +kernel)))))
    (verify_ok 0x5555556666666 1920 127 42 168799161645225350327696845416733710746112 374167257737567457580135408005479609225831914685441 (.word 0x18d46dd4856dd58) (by decide +kernel)))
    (verify_ok 0x5555556666666 1920 127 42 168798995491725877213212732440851175702528 374167257737567622435560589115004359732823186228737 (.word 0x19d) (by decide +kernel)))
    (verify_ok 0x5555556666666 1920 127 42 168798663184726930984244506489086101422080 374167257737567788589060062229488472708705725465601 (.word 0x19d) (by decide +kernel)))))
    (verify_ok 0x5555556666666 1920 127 42 168796004728735361152496393031956327038976 374167257737568120896059008458459004221970668602369 (.word 0x19d24dd2934dd39) (by decide +kernel)))
    (verify_ok 0x5555556666666 1920 127 42 168790687816752221470115311872236624805888 374167257737570779352050578309091971924560596452353 (.word 0x19d35dd3945dd49) (by decide +kernel)))
    (verify_ok 0x5555556666666 1920 127 42 168780053992785787400627170743220019658752 374167257737576096264033872696199031893857499366401 (.word 0x19d46dd4956dd59) (by decide +kernel)))))
    (verify_ok 0x5555556666666 1920 127 42 163335536122050771985213177024243008798720 374167257738926591907751192480564389194636678152193 (.word 0x1ad02dd0a12dd1a) (by decide +kernel)))
    (verify_ok 0x5555556666666 1920 127 42 152446500380580741154385189023476472610816 374167257744371109778486207895978383476426203480065 (.word 0x1ad13dd1a23dd2a) (by decide +kernel)))
    (verify_ok 0x5555556666666 1920 127 42 130668428897640679492724602461824879689728 374167257755260145519956238726810982037311260213249 (.word 0x1ad24dd2a34dd3a) (by decide +kernel)))
    (verify_ok 0x5555556666666 1920 127 42 87112285931760556131633720847601386913792 374167257777038217002896300426241277089883160068097 (.word 0x1ad35dd3a45dd4a) (by decide +kernel)))
    (verify_ok 0x5555556666666 1920 127 42 0 374167257820594359968776733196784116323261054205953 (.word 0x1ad46dd4a56dd5a) (by decide +kernel)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece42_2_1 : Safe 0x5555555666667 1984 62 42 0 374167257820604995090975954281886376264489601351681 :=
  (verify_ok 0x5555555666667 1984 62 42 0 374167257820604995090975954281886376264489601351681 (.node 10 5
(.node 10 4
(.node 10 3
(.node 10 2
(.node 10 1
(.node 10 0
(.word 0x1ad) (.node 9 5
(.node 9 4
(.node 9 3
(.node 9 2
(.node 9 1
(.word 0x18d45dd488d34dd388d23dd288d12dd188d7d45dd477d34dd377d23dd277d7d6d45dd466d34dd366d6d6d857e856e5d2535837e4d345d055d155d255d35450616266d6d856e34dd35836e4d345d055d155d255d3545061667dd2636465607177d6d45dd466d34dd366d23dd266d6d756e34dd35736e4d345d055d155d255d354506166d756e24dd2534dd351d4d144d244d345d055d155d255d35450668dd16263646560778dd1727374757080d0d0d0d0d0d0d7d45dd477d34dd377d23dd277d12dd176d45dd46756e5d255d355d45567d1727374757102030405060708d0818283848589d09) (.word 0x19d8d45dd488d34dd388d23dd288d8d7d45dd477d34dd377d7d7d6d45dd466d6d6d6d958e957e5d2535956e5d255d3545061626366d6d6d958e956e5d2535938e4d345d055d155d255d354506162667dd3646560717277d7d6d45dd466d34dd366d6d6d957e956e5d2535937e4d345d055d155d255d35450616266d6d956e34dd35936e4d345d055d155d255d3545061668dd26364656071778dd2737475708188d7d45dd477d34dd377d23dd277d7d6d45dd466d34dd366d6d6d857e856e5d2535837e4d345d055d155d255d35450616266d6d856e34dd35836e4d345d055d155d255d3545061667dd2636465607177d6d45dd466d34dd366d23dd266d6d756e34dd35736e4d345d055d155d255d354506166d1d756e5d255d355d45510669dd16263646560779dd17273747570889dd182838485809)) (.word 0x19d12dd19)) (.word 0x19d23dd29)) (.word 0x19d34dd39)) (.word 0x19d45dd49))) (.node 10 0
(.node 9 5
(.node 9 4
(.node 9 3
(.node 9 2
(.word 0x19d8d45dd488d34dd388d23dd288d8d7d45dd477d34dd377d7d7d6d45dd466d6d6d6d958e957e5d2535956e5d255d3545061626366d6d6d958e956e5d2535938e4d345d055d155d255d354506162667dd3646560717277d7d6d45dd466d34dd366d6d6d957e956e5d2535937e4d345d055d155d255d35450616266d6d956e34dd35936e4d345d055d155d255d3545061668dd26364656071778dd2737475708188d7d45dd477d34dd377d23dd277d7d6d45dd466d34dd366d6d6d857e856e5d2535837e4d345d055d155d255d35450616266d6d856e34dd35836e4d345d055d155d255d3545061667dd2636465607177d1d1d1d1d1d1d6d45dd46756e5d255d355d4556012131415161077add1727374757088add1828384858099add19) (.word 0x19d9d8d45dd488d34dd388d8d8d7d45dd477d7d7d7d6d6d6d6d6da59ea58e958e5d152535a57e957e5d1525857e5d155d25354506162636466d6d6d6da59ea58e5d2535a56e5d255d35450616263667dd4656071727377d7d7d6d45dd466d6d6d6da59ea57e5d2535a56e5d255d3545061626366d6d6da59ea56e5d25353d4d345d055d155d255d354506162668dd36465607172778dd3747570818288d8d7d45dd477d34dd377d7d7d6d45dd466d6d6d6da58ea57e5d2535a56e5d255d3545061626366d6d6da58ea56e5d2535a38e4d345d055d155d255d354506162667dd3646560717277d7d6d45dd466d34dd366d6d6da57ea56e5d2535a37e4d345d055d155d255d35450616266d6d2da56e5d355d4552061669dd26364656071779dd27374757081889dd283848580919)) (.word 0x19d23dd29)) (.word 0x19d34dd39)) (.word 0x19d45dd49)) (.word 0x1ad))) (.word 0x1ad12dd1a)) (.word 0x1ad23dd2a)) (.word 0x1ad34dd3a)) (.word 0x1ad45dd4a)) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma run42_2 : Covered 42 0x5555555666667 := by
  refine ⟨1984,62,374167257820604995090975954281886376264489601351681,by unfold Start; decide +kernel,?_⟩
  exact
    piece42_2_1

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma run42_3 : Covered 42 0x5555555566677 := by
  refine ⟨2016,28,374167257864166455617955562492660896549415537360897,by unfold Start; decide +kernel,?_⟩
  exact
    (verify_ok 0x5555555566677 2016 28 42 0 374167257864166455617955562492660896549415537360897 (.word 0x1adadadadad9d9d9d9d9d8d8d8d8d8d7d7d7d7d7d6d6d6d6d6d5d5d5d5d5d645e4d244d34051525354506162636460717273747081828384809192939490a1a2a3a4a) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma run42_4 : Covered 42 0x5555555566668 := by
  refine ⟨2016,30,374167257864166455617955562492660896549415537360897,by unfold Start; decide +kernel,?_⟩
  exact
    (verify_ok 0x5555555566668 2016 30 42 0 374167257864166455617955562492660896549415537360897 (.word 0x1adadadadad9d9d9d9d9d8d8d8d8d8d7d7d7d7d7d6d6d6d6d6d5d5d5d5d5d645e4d144d244d34051525354506162636460717273747081828384809192939490a1a2a3a4a) (by decide +kernel))

lemma covered {d : ℕ} (hd : d = 0x5555555566666 ∨ d = 0x5555556666666 ∨ d = 0x5555555666667 ∨ d = 0x5555555566677 ∨ d = 0x5555555566668) : Covered 42 d := by
  rcases hd with rfl|rfl|rfl|rfl|rfl
  · exact run42_0
  · exact run42_1
  · exact run42_2
  · exact run42_3
  · exact run42_4

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_0_1 : Safe 0x5555666666666 1536 511 44 675202663808358797488081241877839179939840 374167257231163956066039068171393399296777777071617 :=
  (verify_ok 0x5555666666666 1536 511 44 675202663808358797488081241877839179939840 374167257231163956066039068171393399296777777071617 (.node 8 4
(.word 0x27acfbac6fa25ba2efa03bae01a1a1a1a1a1a7aadbaa6da25bac23a3a3a3a7a8bba865a7a9eff4effa6ffd2ffeff0f7b6b5b4b01fedab01fed9b234d43425d2535123141516d1626360120304050607d0717273747dd4547dd6457dd5646dd7456dd573d67dd637d02dd7012dd171d1d0d0d3d2d5d526d62536d3650607d7051617d17273745dd473d2d1d6d6113dd716223dd27632d1d0d6d607d70617d17627d273757678d088d188d288d38) (.node 8 3
(.node 8 2
(.word 0x18d) (.node 8 1
(.word 0x18d) (.node 8 0
(.word 0x18d) (.node 7 6
(.word 0x14a9e3d2d67dd627d01dd700d0d2d1d5d516d61625d2550607d0717275367dd367d02dd7012dd171d1d0d0d2d5d526d6250607d7051617d1727374567dd467d02dd7012dd171d1d0d0d3d2d5d526d62536d3650607d7051617d17272d1d0d6d607d70617d17627d2737477d02dd7012dd171d1d0d0d4a9e5d456d4650607d7051617d17272d1d0d6d607d70617d17627d273778dd4757) (.word 0x14a9e57dd4567dd647d12dd177d01dd700d0d0d0d0d0d3d56dd536d12dd611d1d1d1d3d5d3d4f7fa77fd37fe97ff7f87bdb5ada580ff6d580ff6cd91a6a12921969ea7bfd3bfe9bff4bffbfc3dedad6d2c07fb6ac07fb66c8d350d097494d448c50545b45898d95b7514f4b4753505b5858934910d9f74d9180480c1014181f41c5c9df40b75c04b745c7474747474343434343475b4f574f53dfe9dff4dffa5ffdfe1ef6d6b69603fdb5603fdb36469a84a486adba6a4c5a5a7a9eff4effa6ffd2ffeff0f7b6b5b4b01fedab01fed9b234d43425d53526d263656dd452d4d426d62460120304050607d7021314151617d1727374757dd5656dd75))))) (.word 0x18d03dd0813dd1823dd28))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_0_2 : Safe 0x5555666666666 1536 511 44 675202663402809640613468297549139851345920 374167257231163957100640067058986941778201245927169 :=
  (verify_ok 0x5555666666666 1536 511 44 675202663402809640613468297549139851345920 374167257231163957100640067058986941778201245927169 (.node 7 2
(.node 7 1
(.word 0x17d) (.node 1 6
(.node 1 5
(.node 1 4
(.node 1 3
(.node 1 2
(.word 0x10d0d0d0d0d1d4a9e6d23dd622d3d6e7fa7bfd8fff7b7ad6bf1b0b7f07b5bfa3cedf69e57177afe0f6b7f479dbed3cad96fe36cb7f0b7bab5b65ffb1ffd1ffeff0fab7b6b4effa6ffdee1ed6b6d5ff7d87bdbec3d6eae2d2d57fea7ffbd7f87a5af23ced799e56bcef1b5e6f85bdb5af3fef6f57d5ef6377abe9f7b5b5f8d85bf83dadfd1e76fb4f2b5b5affbec3dedf61eb6971603fdb5736469a8684da4c6cba4aba6a8aba47baa45a7acbff63ffa3ffef6f59d7e3616fe0f5b7e87a5bfa3cedfa9e5756f6d6daff4f7fdebf83d6dfd1e76fd4f2b6abf8db55fc2eadadabff7afd0f6b4cff9dbf53cad33fe3699ff0b7b4bffbfc3eadfe1ef6b69716b5ff53ffdebfc3d2d751e76bacf2b5d778daeb7c2e2d6d75ff7b7abeaf8b1bbd5f4fc5abafc6c2dfc1eb6fe8f3b7ea795b5aaffdfa1f16fd0f6b4b7b01fedab9b234d43425d25353d4d345d35456d266d36464a9e5d456d46560120304050607d70) (.word 0x11d)) (.word 0x11d)) (.word 0x11d)) (.word 0x11d)) (.word 0x11d))) (.node 7 1
(.node 7 0
(.word 0x17d) (.node 0 6
(.node 0 5
(.node 0 4
(.node 0 3
(.node 0 2
(.node 1 0
(.node 6 5
(.word 0x14a9e58dd4567dd64) (.node 6 4
(.node 6 3
(.word 0x25a5a5a3a3a7a5acbff63ffa3ffef6f5b9de56377adcdf2b679f8d85bf83d6dfa1e96dc8f3bab7b6b6affa77fef5b5fed5df6b0b7e87a5b6bbcedb5de56daef1bab7b4f7fa6ffdfe1ed696daff7f07b5bfc3d2ead6e2d57fea7ffbdbd5e77958ddeaf37cad5e7e3616fe0f5b7e87a5af23cededad6bff7abaff5aefb585bf43d2d75de76baef2b5d778dbdaebfdfc1ed6ff0f4b5b8b01fedab9b12314d435d545d5341516d613242526d26) (.node 6 2
(.word 0x8e8e8e8e9eae9eb2ffd8ffe8fffbdbd679f8d85bf83d6dfa1e96fd8f3b7f2795d5bdb5b6bfd3dff7ad5ff6ed7bd8dbf83d6dfb1e76fe4f2b6aef85d5b5a77fd37feff0f6b5bbd6aefb5bfc3d6dfb1e76d5df2b6cd78db577c2ead2e2d75feabffbd7f87adbf63ced6bbe56b9af1b5aef85c5a5a9ffef6f55e7e3616fe0f5b7e87a5bf63cedfc9e56f77ab5ff5ed7bd8dbf83d6d6bbe96fd8f3b7f2795ad77c2e2dac07fb6ae6c8d3509490cb4f597fec7ff47ffdedeb3cfc6c2dfc1eb6fd0f4b7f479dbf53caeadedadabfe9dffbd6d7fbfa3dacedfa1e96fd4f2b6d578db6afc2eaded3dfe9bff7f87b5a5b6bfdfc1ed6ff0f4bab5b8b5d7faaffef5fe1eb6b5df3b5aa795ad5fc6d6abe171696a7ffbdbd579f8d85bf83d6dfa1e96fe8f3b7ea795bdad7fef5fa1e96fd4f2b7b7f07adbfa3ced6afe36b55f0b8b6b01fedab9b234d43425d25353d4d345d3545123141516d16) (.word 0x12d2d2d6d2d3d5d3d65ffb1ffd1fff7b7ade6f5b2b7e87a5bf63cedfc5e36ce3f0bab7b6b6affa77fef5b5fedd9f6b0b7e87a5bf63cedb5de56fe2f1bab7b4f7fa6ffdfe1ed696daff7f07b5bfc3d2ead6e2d6bfea7ffbd5d7fbdc7dac2dfe1e96baef3b5d7795bf8bc6e2d6d75ff7b7abdcf8b2b7f07adbf63cedfc5e36ae3f0b6b55ffbf43e2dfa1ed696f603fdb5736269a82a2863a7acbff63ffa3ffef6f5b5be5616fe0f5b7e87a5bfa3cedfa5e3756f6d6daff4f7fdebf83d6dfd1e76d57f2b7e978db55fc2eadadabff7afd0f6b4cff9da67fcadba5e3699ff0b7b4bffbfc3eadfe1ef6b69716b5ff53ffdebfc3d2d751e76bacf2b5d778daeb7c2e2d6d75ff7b7abd6f8b2bbd5f4fc5aeb7cac2dfc1eb6fe8f3b7e978db5aaffdfa1f16fd0f6b4b7b01fedab9b134d43415d15353d4d345d35451261324252))) (.node 5 4
(.node 6 3
(.word 0x25a5ada5a3a7a5adcff4f7fb1ffef6f5b97e3616fe0f6b7f479dbed3cae2ef5fc1ed6fe8f3b7da795b2dfc6d96fe16f756b6cbff63ffa3ffdfe1f56f6d69dff4dffbdc3dad6dabfefb0f7b7d87add5c5a5aaffd4fff7aff0f4b5e479daf3bcad795e36bcbf0b7b6b5e7fdedeaedbdec6ef57d3ef6bcbf1b0b7f07b5bfa3cedf69e56b6b5ff7d87bdbec3d6d2e2c07fb6ae6c48c5350d057544c974d58509487474b4f4f4b5abfec7ff4bffdedeb5d7cac2dfc1ed6fb0f4b7f479dbecbc6eae2d6d97fe9bffbd6e7fbfa3d6cedf61e96dccf2b7d978db737c2eae2d3dfe9dff7f87ada5b73fdfc1eb6ff0f4bab6b7b5e7fad7fef5fe1ed6abbf3b55bf95aacbc6d567e16f696a7ffbdbd5baf9585bf83dadf61e96fe8f3b7d978dc5aaffef5f61e96fb2f1b8b7f07b5bfa3ced56fe56ab3f0b7b5b01fedab9b1231234d43425d525d3541516d1626) (.node 6 2
(.node 6 1
(.node 5 3
(.word 0x25a5a3a7a5ad5ff63ffa5ffef6f5b5de56377ad75f2b6d5f8d85bf83dadf61e96da8f3bab8b5b65ffa6ffef5b9fecbbf5b0b7d87a5b73bcedb9de56dcef1bab8b4f7fa77fdfe1eb696dcff7f07adbfc3d2eadaded6bfea7ffbdbd5d77958ddeadd7cad757e3616fe0f6b7d87a5aea3cee2d6d57ff7abcff55dfad85bec3d2d79de76bcef2b5e778dc5af3fdfc1eb6ff0f4b6b7b01fedab9b12314d43415d5132425d25) (.word 0x27a7a7a5aba5ad5ff63ffa5ffef6f5aebe5616fe0f6b7d87a5bee3cedfc5e375716b6cbff4dffdeb73fdb73eb616fb0f4b7dc79db73bcadfc5e3757169eff4effbfc3d6d2db9fefe0f5b7f87a5d5b5bdaf3fd6bff7aff0f6b7dc79dae73cad577e36abbf0b7b4b53ffdedeadd7cac2dfc1ed6fb0f4b7dc79dbf8bc6e2ef557febbcf8b2b7f07b5aaefd2df71e76fe2f1b55df85bdad80ff6d5cd8926a0a8a10e96b57fd8ffe97ffbdbd6f37b58dbec3d2df71e76fe4f2b6b2f85d5c5adb2ffd37ff7adcff6dcfad85bec3d2df71e76fe4f2b6e778dd5c5a7bfd3bfeff0f5b4b6e7fbf83d6dfe1e9756d6f6b5ff53ffdedeaf9bdac6df61e96fb8f3b7f2795ad97c2e2d6d57ff7abcff5dcfad85bec3d2df71e76fe4f2b5e778dc5af3fdfc1eb6ff0f4b6b7b01fedab9b124d42415d1525132343)) (.word 0x16d)) (.word 0x16d))) (.word 0x14a9e)))) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d))) (.word 0x17d01dd70))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_0_3 : Safe 0x5555666666666 1536 511 44 675202663402789833572839731394372721180672 374167257231163957100659874099615507932968376092417 :=
  (verify_ok 0x5555666666666 1536 511 44 675202663402789833572839731394372721180672 374167257231163957100659874099615507932968376092417 (.node 7 2
(.word 0x123dd) (.node 7 1
(.node 7 0
(.node 6 5
(.word 0x14a9e58dd4567dd46) (.node 6 4
(.node 6 3
(.node 6 2
(.word 0x23a3a3a3a1a1a1a1a3aba47baa45a7acbff63ffa3ffef6f59afe3616fe0f5b7e87a5bfa3cedfa9e5756f6d6d5ff4effdebf43d2dfd1e76fd4f2b6d5f8db6afc2eaded3dfe9bff7f87b5a5b6bfdfc1ed6ff0f4bab5b8b55ffa9ffef6f55afe3616fe0f5b7e87a5bfa3cedfa9e56f6d6b5ffbd7e87a5bfa3cedfa9e56babf1b5d5f85bdaebfdfc1ed6ff0f4b5b8b01fedab9b234d43425d25353d4d345d354501203040506d60213141516d16) (.word 0x4b4b4b4b4b5b407758034343434f574f597fec7ff47ffdedeb577cac2dfc1eb6fd0f4b7ec79dbf8bc6eadedadabfe9dffbd7e87a5bf63cedb4fe56fe2f1b6d3f85d5bda7bfd37feff0f6b4b6d7fbf83dadfe1e9756b716abff53ffdedead77cac2dfc1eb6fd0f4b7ec79dbf8bc6dedad6bff7afd0f4b7ec79dae9fcadfc5e36ba7f0b7b5d7fbf83dadfe1e96b71603fdb5736269a82a2863a7acbff63ffa3ffef6f5bd9eb656fd0f4b7f479dbf4bc6d9a7e1756f6d6d5ff4effdebf43d2dfd1e76dadf2b7e978db6b7c2eaded3dfe9bff7f87b5a5b6bfdfc1ed6ff0f4bab5b8b55ffa9ffef6f57d9eb656fd0f4b7f479dbf4bc6d5a7e16f6d6b5ffbd7e87a5bfa3ced75be56fd2f1b5d6f85bdaebfdfc1ed6ff0f4b5b8b01fedab9b134d43415d15353d4d345d3545013040506d06160212324252)) (.word 0x27a7a7a7a5a5ada5a7ada5aba03baa01a3acbff63ffa3ffef6f5b59e7656fe0f5b7e87a5bf8bc6dfa3e1756f6d6d5ff4effdebf43d2db5de76daef2b7f178dbf47c2eaded3dfe9bff7f87b5a5b6bfdfc1ed6d3cf4bab5b8b55ffa9ffef6f5759e7656fe0f5b7e87a5bf8bc6dfa3e16f6d6b5ffbd7e87a5aebbced75de56fe2f1b7e8f85bdaebfdfc1ed6b3cf4b5b8b01fedab9b014d41405d05151d4d145d15450216301260425223dd2613234353)) (.node 5 4
(.node 6 3
(.node 6 2
(.word 0x5b40775803434343434f4f574b4f4b5abfec7ff4bffdedeb4f7cecadfc1ed6fb0f4b7f178dbec7c2eae2d6d97fe9bffbd7d87a5b73bcedb9de56fe2f1b7d8f85d5c5a7bfd3bfeff0f5b4b6e7fbf83d6dfe1e9756d6f6b5ff53ffdedeacf7cecadfc1ed6fb0f4b7f178dbec7c2e2d6d57ff7afb0f4b5e779daf3bcadfc5e36fb1f0b8b5e7fbf83d6dfe1e96d6f603fdb573624629a8284a247ba4a46865a5a3a7a5ad5ff63ffa5ffef6f596fe5636fe0f6b7d87a5bfa3cedf63e175716b6cbff4dffdebec3d2dfd1e76dcef2b6e778dbec7c2eae2d3dfe9dff7f87ada5b73fdfc1eb6ff0f4bab6b7b5affa9ffef6f556fe5636fe0f6b7d87a5bfa3cedf63e1716b6abffbd7d87a5bfa3ced79de56bcef1b7d8f85c5af3fdfc1eb6ff0f4b6b7b01fedab9b12314d43415d5132425d253501203040506d0616) (.word 0x4b4b4b5b4b5b4b4f4f4f5740775403475abfec7ff4bffdedeb78fdac2df61e96d3cf3b7da795bf8bc6eae2d6d97fe9bffbd7d87a5b72fcedf69e56fe2f1b6e5f85d5c5a7bfd3bfeff0f5b4b6e7fbf83d6dfe1e9756d6f6b5ff53ffdedeaf8fdac2df61e96b3cf3b7da795bf8bc6e2d6d57ff7afb0f4b5e5f9dbed3cadfc5e36bcbf0b8b5e7fbf83d6dfe1e96d6f603fdb5736029a8280ba0a2a0626863a3a1a7a3ad5ff63ffa5ffef6f5b87e3616fe0f6b7d87a5bfa3cedf69e575716b6cbff4dffdebec3d2dfd1e76fb4f2b6e5f8db72fc2eae2d3dfe9dff7f87ada5b73fdfc1eb6cd3f4bab6b7b5affa9ffef6f5787e3616fe0f6b7d87a5bfa3cedf69e5716b6abffbd7d87a5bfa3cedf69e56bcbf1b5e5f85c5af3fdfc1eb6ad3f4b6b7b01fedab9b01304d43405d5031415d153502601216324252)) (.word 0x16d23dd26)) (.word 0x14a9e)))) (.word 0x17d)) (.word 0x17d))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_0_4 : Safe 0x5555666666666 1536 511 44 675201333931325905245907845977193331032064 374167257231165285943071960413566795197423625979393 :=
  (verify_ok 0x5555666666666 1536 511 44 675201333931325905245907845977193331032064 374167257231165285943071960413566795197423625979393 (.node 8 4
(.node 8 3
(.node 8 2
(.word 0x18d) (.node 8 1
(.word 0x18d) (.node 8 0
(.word 0x18d) (.node 7 6
(.word 0x15a9e68dd5678dd75) (.node 7 5
(.node 7 4
(.node 7 3
(.word 0x969696968e8e8e8e8686868696968eb5dfdabfec7ff4bffbea3eae2d6ced97fe9bffbdbd7d47ad9ddeb2dfd6d33fe76577acb7f5b4cff9db75bcac6ef596feb699ff3b6eaf95b74fc6c2db21e975716cf7f4effdeb643d2daafe56d57f1b6abf85d5bf83d6e2d3bfefc8fab7f47ad9db5bdadbfd5dff7b7afe0f6b5bbd5a7fb5aabfd6caef569fed6aaff5b5e77958ddead3fdad55feb6bcdf2b5e5f8d85ae23cee2ded57feb5ffbd5c479da67fcad33fe3699ff0b7b7d87adc5ad7fdfa1ef6ff0f5b6b4b02fedab9b014d3420125d54305d536d646d656d634050607d70314151617d17324252627d27) (.word 0x1389e7d02dd7012dd171d1d1d1d1d0d0d0d0d2d2d3d2d1d4effa6ffd2ffe8fff7f07c5bdb5adb6dfd9eff7ad5ff02ffd7b2b7f07adb56fd2dab7e36d5bf0b8b6b6affb2ffdf91f16fc8f6b7b63ffbfa3e2dfd1ef6b67756b6ff577fdedebf83dad6ef5691ed6fe8f5b3bbd037fd6b5f57adaebbcec6ef40dff5ad7d3eb6badf3b5a5f8d85bed3cae2ded6bfeabffbd5ed78daf67c2e2dfa1ed6fd8f3b7da795bda9ffdf61f16fb0f7b5b4b02fedab9b0120324d435d545d5342526d626d46306d564050607d7021314151617d172736)) (.node 6 4
(.node 6 5
(.word 0x167dd) (.node 5 4
(.word 0x145ae) (.node 7 3
(.word 0x2fa05bae025ba2e3a3a3a3a3a1a1a1a1a5a5a7a5a3ad5ff4effb3dfef6f5aa1ed6977a05ffad6db6f4b1bbd02ffd6b6dafa5b54fc6c2df59e5716cbffbd6ed78db767c2e2df91ed6fd8f4b7d67959dd5bda6ffd2ffe8fff7f07c5bdb5b3dfd97fefe8f6b3bbd7f07b5bfc3d2df51e76facf2b6b9f8db5cfc2e2ead6d75feaeffbd5aff81bfebd95bf83d6d6b7e76b5bf1b5adf85c5b5ad7fd57fefd0f8b7e87b5bda9ffdfe1f16ff0f7b5b4b02fedab9b0120324d435d5342526d626d36304050607d7021314151617d1727) (.word 0x2713cbababafa25ba2efa03bae01a1a1a5a5a3a3a5a5a3a9dff4dffa5ffd1ffefe0f8b7b6b5b6dbfb3dfef5abfe05ffaf616fe0f5b6a87a5b577cadab7e3716d6d5ff65ffbf23e2df91ed6f6c7ff7f47c5bfa3ded6ceead75feaeffbd5aff81bfebd85bf83d6d691e76b5df2b5adf8dc5b5ad7fd57fefd0f8b7e87b5bda9ffdfe1f16ff0f7b5b4b02fedab9b014d34201231416d6132426d263040607d071727051525359e3563)))) (.word 0x148ae))) (.word 0x15a9e67dd56)))))) (.node 8 2
(.node 8 1
(.word 0x18d) (.node 8 0
(.word 0x18d) (.node 7 6
(.word 0x15a9e68dd5678dd75) (.node 7 5
(.node 7 4
(.word 0xbe80eeb806869e9acf299b4f319e9acf29969b4f2e9aa936931b2b28303e838b8e8e86869e9acf299b4f319eaea9b69b2b28303eb828b0be8b938e8e8e8e8e86868686869bcf16969e8eadbfd6bfea7ff4bffbec3e6e2d6d2d57fe9bffbdbd7d87ada5deaaa3d6df71e96777a0affab6bbaf4b5e779d8dde82bfeadaee7d2d79be76b4ff1b0b7ea795cdc5abbfef5fc1eb6fe8f3b6ea795b75bc6dbabe17169dff7e87cdbfc3d6d2dadedbafed77fbd65ff827fec595bf83dad977e96cbbf1b65df85bdadb2ffdabfefa8f7b7d47adc5b57fdfd1ef6fe8f5b6b3b02fed9bab01234d43426d64625d25369e365d455d653520304050607d7021314151617d177d2737) (.node 6 4
(.node 6 5
(.word 0x167dd) (.node 6 3
(.word 0x1369e) (.node 5 4
(.word 0x145ae) (.node 7 3
(.node 5 3
(.node 7 2
(.word 0x4747474747434343434b4f4b4758ffea7ff02fedab9b5affa5ffd75fefe0f6b7f87a5cdadb5dfdabfefa8f5b3b02fed9bab8b5d7fabbfef5fc1eb6fe8f3b6ea795b75bc6dbabe1716d69dff55ffbf43e2dfa1ed736abff7f87c5bfc3dad6d2dbafecbffbd6f978db7c7c2e2dfc1ed6ff0f4b7d6795adb2ffdf51f16fe8f6b3b02fed9bab7b0120324d43425d52306d624050607d7021314151617d17) (.word 0x5f40775c0343434343434b4b5b4b474f4b53bfe9bff4bffdea3ffdbe9f1656ff0f4b7f479dabafc6d5d7e16f6d6b6dd7f6bbfb2ffef5b6de36df1f0b8b7f07b5bfc3d2df59e56f6b6cbff6affbea3dedf51eb716d5ff7f47bdbfa3d6daceead75feaeff5affdeaf5bcad7d3e16f6fe0f5b7f479dbf4bc6e2dad6bfeabff7e87c5bf43daded4ffeff0f8b7f87bdada5817f6d5cd8918a6a1a0aea89930a1290e8e969e9e96a77fd37fe97ff47ffbf83e2dedad6dbafed77f65ffdeb6dbcadf55e36df1f0b8b7f07b5bfc3d2ded6d97fed5ff7d47bdbea3d6e2dabfefe8f7b7f47adb59dd5aebfd5dfeb5ffbd7ea795af5bc6d7d3e16f6fe0f5b7f479dc5b5ad7fd57fefd0f8b7e87b5bda9ffdfe1f16ff0f7b5b4b02fedab9b1231234d43425d5241516d16260120304050607d0717)) (.word 0x1379e)) (.word 0x13d359e53))))) (.word 0x148ae))) (.word 0x15a9e67dd56))))) (.word 0x18d02dd0812dd18))) (.node 8 3
(.node 8 2
(.node 8 1
(.word 0x18d) (.node 8 0
(.word 0x18d) (.node 7 6
(.word 0x15a9e68dd5678dd57) (.node 7 5
(.node 7 4
(.node 5 4
(.node 6 5
(.word 0x158dd) (.node 6 4
(.word 0x146ae) (.node 7 3
(.word 0x8e8e8e8e8e8686868696969e968eb5dfdabfec7ff4bffbea3eae2d6ced97fe9bffbdbd6587ada5debea3d6df71e96777a09ffab6dd6f4b6dd79d8dde827feadb757d2db73e76d57f1b0b7e6795d5c5b3dfef5fc1eb6ff0f4b5e6795af3bc6d79be17169dff7e47d5bfa3d6cedaded79feb6ffbd55ff82bfec595bf83dad577e76abbf1b55df85bdadaaffd6bfefb0f7b7d87adc5ad7fdfe1ef6ff0f5b6b4b04fedab9b0120324d436d6342625d525d35304050607d7021314151617d177d27) (.node 3 6
(.node 5 3
(.word 0x1359e) (.node 7 2
(.word 0x4747474747434343434b4f4b4758ffea7ff04fedab9b6affa5ffdb6fefe0f6b7f479dd5adadbfd6bfefb0f5b4b04fedab9b8b6dbfb3dfef5fc1eb6ff0f4b5e6795af3bc6d79be1716d69dff65ffbf23e2df91ed756cbff7f47c5bfa3dad6ced79feabffbd5f578dafa7c2e2dfc1ed6fe8f3b7da795adaaffdf61f16ff0f6b4b04fedab9b7b0120324d43425d52306d624050607d7021314151617d17) (.word 0x5f40775c0343434343434b4b5b4b474f4b5b6fecbff4dffb57fdf91ef6fe8f5bab8b3b4effa5ffef51ffebecf8b2b7f87a5bfa3ced9e7e36cf3f0b7b5b67bfb57fef5bade56df1f0b7b7f07adbfc3d2df95e3716d5ff7e47bdbfa3d6ceeadad79feb6ff55ffdeaedbc6d7d3e1716fe0f6b7f479dbed3caded6d57feb5ff7d87bdbec3d6e2d6bfeff0f7b7f87adb5a5827f6d5cd8918a6a1a0aea89930a1290e8e969e9e96b6dfd97fe9bff6affbf23dedfd1eb7571676d5ff4effb3dfef5bade36df1f0b8b7f87a5bf23cedf99e5756f6c7ff4bffbf83eae2d9efefe0f8b7f479dbdadb5af3fd6dfeabffbd5db795becbc6d7d3e1716fe0f6b7f479dbdadaaffd6bfefb0f7b7d87adc5ad7fdfe1ef6ff0f5b6b4b04fedab9b1231234d43425d5241516d16260120304050607d0717))) (.word 0x1389e))))) (.word 0x147ae)) (.word 0x14d45ae5446ae644d58dd5467dd6456)) (.word 0x15a9e67dd56))))) (.word 0x18d02dd0812dd18)) (.word 0x31a25ba311a03ba10b53ccfbaac9a8b5ca88d5c8c9ab1baa8cfba8cac8f5cdadada7a6b3ca61a1a1a1a6f3c5a3a7a7a5a3a9dff4dffa5ffd1ffefe0f8b7b6b5b6ebfb5dfef597fe09ffb1616fe0f6b6587a5b2f7cad977e36f6b6cbff6affbea3dedf51eb716d5ff7f47bdbfa3d6daceead79feb6ffbd55ff82bfec585bf83dad551e76abdf2b55df8dbdadaaffd6bfefb0f7b7d87adc5ad7fdfe1ef6ff0f5b6b4b04fedab9b012132314d43415d51425d2535203040507d077d177d2737061626369e3646ae4658dd564547575a9e68dd5678dd57678d081828))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_0_5 : Safe 0x5555666666666 1536 511 44 675201332957770176573144103371430915211264 374167257231165287241383975596417544830098757142017 :=
  (verify_ok 0x5555666666666 1536 511 44 675201332957770176573144103371430915211264 374167257231165287241383975596417544830098757142017 (.node 7 4
(.node 8 3
(.word 0x1389e8d02dd0812dd187d01dd700d0d0d0d0d0d4d3d4d3d0cff98a0919216a696867fc4904c874b433fe247a64629a284868adba6a6d3c5a3a7a62dac2c47a466a6cadba8a8d5c5a5a3abaa2dac2a4c49a488a8c02406080a0c0fa0e2e3a3a3a1a1a1a3adaba9a19ff432d422556dd3526369e3d533656dd4546ae4d5446012030407d702131417d17278d088d182837) (.node 7 3
(.word 0x178dd) (.node 8 2
(.node 8 1
(.node 8 0
(.word 0x18d) (.node 7 2
(.node 7 1
(.node 7 0
(.word 0x17d) (.node 0 6
(.node 0 5
(.node 0 4
(.node 0 3
(.node 0 2
(.node 1 0
(.node 6 4
(.word 0x146ae3d3d2d4d425d526d6253634d3445) (.node 5 4
(.word 0x156dd) (.node 6 3
(.node 5 3
(.node 6 2
(.node 6 1
(.word 0x16d) (.node 5 2
(.word 0x27e4f) (.node 5 1
(.node 4 3
(.node 4 2
(.word 0x11d2d6ebfb67fd3bfec7ffbd7b578db577c2e2ef5fd1f16eeaf1b66ef85bdb1e7d2d8fbe5756d676db7f4dffb1ffef5f55e36d3bf0b8bbd7f47c5beabc6d977e16f6c79f4b63ef95d59da5ffd1ffefe0f8b7b63ffde835fe9dbf8bc6daebe17177ade6f8b06bfd3b7f178db3d7c2ded8f3e96c7df2bab6b5b5b7fabbfd73ff7afe4f2b196fd1b5d5f85adbf53dad73de7716f6b9ff53ffdebee3cedf65e36b3bf0b8bbd5dd7c5bee3cedf65e36abbf0b7b53ef95ada9ffdfa9f16fd4f7b6b4b06bedab9b123d32314d14) (.word 0x12d4d2d6ebfb67fd3bfec7ffbd7e6795b577c2e2ef5fd1f16fccf2b66ef85bdb1e7d2d8f7e3756d676db7f4dffb1ffef5ed9e56d3bf0b8bbd7f47c5bbb3cad977e16f6c79f4b63df8dd59da5ffd1ffefe0f8b7b63ffde836fe9dbf93cadae7e17177ade6f8b06dfd3b7f2795b3cfc2ded8f3e96c7bf1bab6b5b5b7fabbfd73ff7a32dfa56fe2f1b5e6f85b5becbd6d73de7716f6b9ff53ffdebf63cedfa9e56b5df0b8bbd5ee7c5bf63cedfa9e56addf0b7b53df8db5a9ffdf65f16fb2f7b5b4b06dedab9b123d314132)) (.word 0x534f534f5bafed9ff4effb1ffef5f99e56f6af1b6aef85c5debfa3e2df99e56eeaf1b66ef85bdb1f7d2eadaced8ffe97ff6dbfdebfc3d2dfc9e56fe2f1b6bbd06bfd6b69dfa5bdb3cadf55e3676d33f0bab8b6dbfdeaeabe2d17fe968bff2b45ff8da2ffc2ced1fff7aff0f4b06bfd3b7f2795bf8bc6d9ebe1756fe0f8b6b7b5b5b7fabbfd73fefd4f6b7d97adc5bdae7fd4ffefd4f8b7ea7bdb5a9ffdf65f16fb2f7b5b4b269edab9b2d1231412324)) (.word 0x15d)))) (.word 0x16d12dd16)) (.word 0x1369e)) (.word 0x13d56dd53)))) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d))) (.node 7 0
(.node 6 4
(.word 0x146ae3d56dd53369e2d1d0d4d406d60614d414256dd251d0d5d506d60516d1626353645) (.node 5 4
(.word 0x156dd) (.node 6 3
(.node 5 3
(.node 6 2
(.node 6 1
(.word 0x10d0d0d0d0d5d4d3d4d3d6dbfb67fd37fec7ffbd776795b2efc6ddd3e16f6f6af8b63dfa5d5ad9db1ffd2ffedd7f7b57adbdabceeae2dbafe8fffbd7f87a5bf8bc6eadfc1f16aedf2b576f85addeaf33e2d5dbeb68dff4b576f95a37fc6d5dbe1676f6d6b6ff577fae7fef5fc9e56fe2f1b7d8f85adbf53dad73be7716f6a7ff5cffdeadbbcadf65e36fb1f0b5b7ea7b5ae77cee2d73ff7abb3f8b55ef95becbc6df63e16b6fd4f6b5cef9dbda5835f6d5cd968918a09192169681bfc48c874b5bafed9ff4effb1ffef59bbe56dc6f1b774f85bdbdabe2d8f7e9756d6769bff4bffa3ffdfc1f16f6d6db7f63ffdebf93cadfc5e36ee9f0b7b7b57c5b1efd2dad8ffef6af8b65cfbd9dd5adadbfd5dfeb9ffbd7f2795bf8bc6df63e16b6fd4f6b5cef9dc5bdae7fd4fff7afb8f3b5b3795acefc6df63e1716ab9f7b5b53ffbf53e2dfa9ef6d6960d7db5736247a64629a2848682a7e4f2501203040506d06) (.word 0x8e8e8eb68eae8ea69ea69eb6dfdb3fe9bff63ffdebdb3caded5e36d3bf0b8b774fbdb1efd2ead6ced8ffe8fff6ebfbba7d6ddd3e7756f6dd7f4bffdebfc3d2dfc3e1756fe0f7b5b7795adbbc6d6ef5799ef6b6ef5b4affa5adbbcad6dde3695ff0b3b8b6b5b7fabbfd73ff7afe4f2b7d978dbf87c2d6dfa9ed6b9ef3b8b7b53ffae7fef567de56fb2f1b7d8f85adbf53dad73de7716b9ffbd5d9fc5abb7cadf65e36fb1f0b5b7ea7b5ae7bceded2c1afb6ae6cb408c1008c90b4b40dfe04641a5aaeff53ffa3ffd73ff7aae5f2b7d978daaefc2d6dfa9ed6b9ef3b9b7b4b4effa6ffd2ffefe0f7b6b5b5b7fae7fef5fc9e56fb2f1b7f0f85adbf53dad73de76f6b9ff7ea7b5acebd6d2e6e2dbafedb7f63ffdebf93caded5e36fe1f0b8b774fbdb1efd2dad6db3fec7ffbd6af795bdabc6db8be1716ee9f7b63dfa5b5b1ffda75f16ee9f7b5b3b06bed9bab023d32304d0424340150216056dd52314151)) (.node 6 1
(.node 6 0
(.node 5 2
(.word 0x156dd) (.node 2 4
(.node 2 3
(.node 5 1
(.node 2 1
(.node 0 5
(.node 2 0
(.node 4 3
(.node 4 1
(.word 0x21a3ab6ff53ffa5ffd73ff7ab5ef2b7e978db5debfc3dad67de56fb2f1b5b5ce79dae77c2e6e2d2d5dfe8fff5cffdeab77cadfa5e36d77aff0f6b55ef95becbc6d6d739e76b9df0b9b4b4effa6ffdfc1ed6b6b9ffbd196fd4b5e6f95bf8bc6daef57c7ed632dfa96badf2b7f178dadae73ced73be173716f6dd7f6dbfb1ffef5aede560d7fa36fe1f0b8b774fbdb1efd2dad6db3fec7ffbd6af795bdabc6db3be1716ee9f7b63dfa5b5b1ffef5af5ed6d3ef2b7b578db677c2e2ddd3ef6c7bf4b5b3b06bed9bab013d31304d04) (.word 0x23a9a3ab6ff53ffa5ffd73ff7ab5ef2b7e8f85b5debfc3dad67de56fb1f0b5b5ce79dae7bc6e6e2d2d5dfe8fff5cffdeab77cadfa3e16d77aff0f6b55ef95bec7c2d6d739e76b9ef1b9b4b4effa6ffdfc1ed6b6b9ffbd195fd4b5e7795bf87c2daef57c7ed632bfa96baef2b7f0f85adae73ced73de373716f6dd7f6dbfb1ffef59ebe56fe2f1b06bfd0b7b7b57c5b1efd2dad6db3fec7ffbd66ef95b67bc6ddd3e16f6f6af8b63dfa5b5b1ffef59f3ed6cbdf2b6cf78dbba7c2deded5f16c7bf4b5b3b06bed9bab013d304031)) (.word 0x534f534f56dfea7ff4bffae7fef56bde56fd2f1b7e8f85b5debfc3dad67de56fb2f1b7d8f85adae7bcee6e2d2d73fe9dff577fdebfa3cedfc5e36fe1f0b8bbd195fd8b56ef9dbf4bc6dfa3e1696acdf2b9b6b577fdeb3c7dad17fe768bff2b45ff8da2ffc2d2d37ff7a32bfa96fe8f3b5d7795bf8bc6dfc3e1736fe0f6b8b5b7b6ebfb6dfd8ffef6af8b774fbdb5adb67fd8ffef6af8b774fbdb5b1ffded5f16ee9f7b5b3b594ed9bab1d0130401314)) (.word 0x12d)) (.word 0x15d)) (.word 0x12d)) (.word 0x15d)) (.word 0x12d)) (.word 0x12d))) (.word 0x16d)) (.word 0x16d))) (.word 0x1369e)) (.word 0x13d56dd53)))) (.word 0x17d))) (.word 0x17d12dd17))) (.word 0x18d01dd08)) (.word 0x18d12dd18)))) (.word 0x148ae)) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_0_6 : Safe 0x5555666666666 1536 511 44 675201332633251622914716223666770287788032 374167257231165287565902529254845424534759384565249 :=
  (verify_ok 0x5555666666666 1536 511 44 675201332633251622914716223666770287788032 374167257231165287565902529254845424534759384565249 (.node 7 4
(.word 0x178dd) (.node 8 3
(.node 7 3
(.node 8 2
(.node 8 1
(.node 8 0
(.word 0x18d) (.node 7 2
(.node 7 1
(.node 7 0
(.word 0x17d) (.node 0 6
(.node 0 5
(.node 0 4
(.node 0 3
(.node 0 2
(.node 1 0
(.node 6 4
(.node 5 4
(.node 6 3
(.word 0x1369e2d3d325d52356d26) (.node 5 3
(.word 0x156dd) (.node 6 2
(.node 6 1
(.word 0x16d) (.node 5 2
(.word 0x27e4f) (.node 5 1
(.node 4 3
(.node 4 2
(.word 0x23a5ad77f63ffa5ffdb3ff7afccf2b63df8db577c2dadf55eb6d9ef4bab8b3b4effa6ffd1ffefe0f8b6b5b67bfb67fef463bf4adfc5e36dd5f0b6b7d57adb67bd2e2db3ff7addcf8b7e6795b1efc6d9bbe16d6faaf5b6cf7a59dd5bdaf3fd75fea7ffbd7f2795adafc2e2ef57cdf16fe4f2b575f85bda9e7ced4f7e36d6b6b9ff53ffdebf53cad6bbe17177aff0f8b7ea795ab77c2ded4f3e76a7bf1b6b53ffde83afeb5bdd3cad677e17177aff0f8b075fd6b77a795aaefc2ded4f3e76a7bf1b5b4b075edab9b123d32314d14) (.word 0x25a9a5ad77f63ffa5ffdb3ff7ac7df2b7d578db4efc2d6df99ed6d9ef4bab8b3b4effa6ffd1ffefe0f8b6b5b67bfb67fef5fc9e5631dfa36db3f0b5b7e67b5b67bd2e2db3ff7adbaf8b63ef95beabc6d977e16b6fccf6b6cf7a59dd5bdaf3fd75fea7ffbd7f178dadb7c2e2ef57cdf16fe2f1b576f85bda9e7ced4fbe56d6b6b9ff53ffdebdcbc6d6bbe17177aff0f8b77978dab77c2ded4f3e76a7df2b6b53ffde839feb5becbc6d677e17177aff0f8b073fd6b7d978daaefc2ded4f3e76a7df2b5b4b073edab9b123d314132)) (.word 0x534f534f579feb9ff4effa9ffef5fa9e56f72f1b5aef85c5debfc3e2dfa9e56ef2f1b56ef85bda9f7cee6dad2d4ffe97ff5d7fdebfa3cedfc9e56fe2f1b6bbd073fd6b59df9dbdd3cadf65e3696b2bf0b9b8b5d7fdeb6cbe2d17fe768bff2b45ff8da2ffc2d2d1fff7a0e7fa96fe8f3b7f2795bf8bc6d5dbe1736fe0f8b6b7b5b6bbfb3dfdb3fefccf6b7d57adc5bdb67fd8ffefccf8b7e67bdb5b1ffdf55f16faaf7b5b3b471ed9bab2d1231412324)) (.word 0x15d)))) (.word 0x16d12dd16)))) (.word 0x146ae)) (.word 0x14d56dd54)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d))) (.node 7 0
(.node 6 4
(.node 5 4
(.node 6 3
(.word 0x1369e2d1d0d3d306d60613d133256dd251d0d5d506d60516d162635) (.node 5 3
(.word 0x156dd) (.node 6 2
(.node 6 1
(.node 6 0
(.word 0x16d) (.node 0 5
(.word 0x10d0d0d0d5d4d3d4d3d67bfb1ffd1ffed9ffbd65ef95beabc6df53e16b6fccf6b6cefa5d5bd9db67fd3bfed77f7e67bdbf33ceeadadaefe9bffbd7f87a5bf93caeadfc1ed6babf1b5d5f85bddeaeafded6d5ed693ff4b49ff95aeafc6d757e1676b716bcff5d7fa9ffef5fc9e56fe2f1b778f85bdbdcbe2d4f7e76d6b6b9ff53ffdebf53cad79de36ef1f0b7b7b97c5a9efcedad4fff7aaf5f6b77a795aaefc6dde3e16f6f72f8b53df9dada5839f6d5cd968918a0919216a696b5dfd8ffe97ff6cffdeb59bcada77e36fa9f0b5b7e67b5b677d2eae2ced3bfe9bff47ffbf83e2dad6d9efed9ffbd7f2795bf8bc6df53e16b6fccf6b6cefa5c5b67fdf99ed6cb9f5b3bab7b5e7faebfd4fff7afe4f2b7f178dbbc7c2dedee5f16a7bf3b6b5b5cffa9ffef55bbe56bc6f1b778f85bdbdcbe2d4f7e76d6a7ff7b97c5aae7ded6d2c1cfb6ae6c48f4c504c874b431fe247a64629a2848682a7e4f2501203040) (.word 0x10d))) (.node 1 5
(.node 1 4
(.word 0x8eb68eae8ea69ea69eb5dfd8ffe97ff6cffdeb4fbcadf55e36fa9f0b5b7e67b5b67bd2eae2cedb3fe9dff67bfbf33e2df99e7756d6cf7f4dffdebfc3d2dfc9e5756fe0f6b5d5f8daeafc2e2ef5757f16ae9f6b45ffa5a2ffcad757e36babf0b3b5b7b5e7faebfd4fff7afe4f2b7b978dbf87c2e2dde3ef6a7bf3b6b5b5cffa9ffef5fa9e56f72f1b5e6f85c5bbc7ded4f7e76d6a7ffbd5bb7b5bdd3cadee5e36b3bf0b8b778fbda9efced6d2c1cfb6ae6cb408c1008c90b534b59efec7ff47ffb67fef59cbe56faaf1b65df85adbf33dadb3de9756f6769dff4dffa5ffdfc1ef6d6b6d77f6cffdebf93cadf55e36fe1f0b5b7e67b5b67bd2dedb3fefccf6b69d7ad9dd5c5af3fd75fea7ffbd7f2795bdcbc6dfc3e1716ef1f7b53df9db5adae7fd4fff7ab5ef2b7b978daf17c2e2dde3ef6a7bf3b6b53ffacebe2dde3ef6b6960e7db5736047a6080641a5a18ff023d32304d0424340150216056dd5231) (.word 0x11d)) (.word 0x11d))) (.node 6 1
(.node 6 0
(.node 5 2
(.word 0x156dd) (.node 2 4
(.node 2 3
(.node 5 1
(.node 2 1
(.node 0 5
(.node 2 0
(.node 4 3
(.node 4 1
(.word 0x21a3ad77f63ffa5ffdb3ff7ad5ef2b7e4f85b5debfa3dada7de56fa9f0b5b6ce7a5b67bc6eae2ced9efe8fff6cffdeb377cadf93e16d77afe8f6b65ef95bea7c2d6db39e96d9ef1bab3b4effa6ffdfc1ed6b6d9ffbd18dfd3b6eb795bf87c2daef5bc7ed631bfa76db6f2b7f0f85adb673d2db3de375716f6bcff5d7fa9ffef55dbe56fe2f1b073fd0b7b7b97c5a9efcedad6d73fea7ffbd56ef95ae7bc6dde3e16f6f72f8b53df9db5a9ffef55f3ed6abdf2b5cf78dbbc7c2dedee5f16a7bf3b5b4b073edab9b013d31304d04) (.word 0x23a9a3ad77f63ffa5ffdb3ff7ad5ef2b7e578db5debfa3dada7de56faaf1b5b6ce7a5b677c2eae2ced9efe8fff6cffdeb377cadf95e36d77afe8f6b65ef95beabc6d6db39e96d9df0bab3b4effa6ffdfc1ed6b6d9ffbd18efd3b6eaf95bf8bc6daef5bc7ed631dfa76db5f2b7f178dadb673d2db3be175716f6bcff5d7fa9ffef56dde560e7fa36fe1f0b8b778fbda9efcedad6d73fea7ffbd5af795bdcbc6d73be1716ef1f7b53df9db5a9ffef56f5ed6b3ef2b7b978dae77c2e2dde3ef6a7bf3b5b4b073edab9b013d304031)) (.word 0x534f534f5aefec7ff4bffb67fef5abde56fcaf1b7e4f85b5debfa3dada7de56faaf1b7d4f85adb67bd2eae2cedb3fe9dff67bfdebfc3d2dfc5e36fe1f0b8bbd18dfd8b66efa5bf2bc6df93e1676cd5f2bab6b67bfdeaba7dad17fe968bff2b45ff8da2ffc2ced37ff7aff0f4b18dfd3b6db795bf8bc6dfc3e1756fe0f6b8b5b7b5e7faebfd4ffef72f8b778fbdb5adae7fd4ffef72f8b778fbdb5a9ffdee5f16ef1f7b5b4b38cedab9b1d0130401314)) (.word 0x12d)) (.word 0x15d)) (.word 0x12d)) (.word 0x15d)) (.word 0x12d)) (.word 0x12d))) (.word 0x16d)) (.word 0x16d))))) (.word 0x146ae)) (.word 0x14d56dd54)) (.word 0x17d))) (.word 0x17d12dd17))) (.word 0x18d01dd08)) (.word 0x18d12dd18)) (.word 0x1389e)) (.word 0x18d8d8d7d7d7d4d56dd5446ae3d56dd53369e6d02dd0612dd165d01dd500d0d0d0d4d3d4d3d03ff98a0919216a69681ffc4904c874b40ffe247a64629a28486802406080ba0a2a3a3a3a1a1a1a9a3a07ff01432d422030405d502131415d15256d066d16263536454607172778dd37081828))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_0_7 : Safe 0x5555666666666 1536 511 44 675196682282377765347761403253089460289536 374167257231169937592020100311713237921527496721921 :=
  (verify_ok 0x5555666666666 1536 511 44 675196682282377765347761403253089460289536 374167257231169937592020100311713237921527496721921 (.node 8 4
(.node 8 3
(.word 0x18d) (.node 8 2
(.word 0x18d) (.node 8 1
(.word 0x18d) (.node 8 0
(.word 0x18d) (.node 7 6
(.word 0x27a473c46cfba6c6f3c5a473c64cfba4c6c3a3a3a1a1a4f3c1a3a2cff0120326d6230607d702131617d17273745dd477d01dd700d3d239e23369e6d2636607d071723dd271d0d379e6d36607d70617d177d27371d0d3d239e236d36607d70617d177d374757) (.node 7 5
(.node 7 4
(.word 0x5f40775c0343434343434f48e788cda7874749a787475748f74953537fe97ff47ffb7cfdfd1e76fd4f2b8b7b6b04fedab04fed9b243d345d25353d4d345d354512312341516d16623645dd463d239e23369e6d2636560120304050607d071723dd27379e7d2737) (.node 7 3
(.word 0x26f3c3a3a3a1a1a1a3ada47ba4c6d3cda4c6c573f4648ae5d456d4656014050607d704151617d1772) (.node 7 2
(.word 0x123dd) (.node 7 1
(.node 7 0
(.node 6 5
(.word 0x13d239e2367dd36) (.node 6 4
(.word 0x27a473c466d3c3a3a1a1a3a5b3f0140506d6041516d166236) (.node 5 4
(.node 6 3
(.node 2 6
(.node 3 2
(.node 6 1
(.node 6 0
(.word 0x16d) (.node 0 5
(.node 0 4
(.node 0 3
(.node 0 2
(.word 0x21a7aba5a7a5acbff63ffa3ffdbe7f7acebf5b7ec7a59ddeb39fd6dfa9e96fccf3b2b6f178db78fc2eadedad37fe97ff6f9faf3bced79de56f6d6df3f6ddfbd73dacedb6fef5cf6b6ae79d95d5c5af3fd5dff7b7abeaf7b3bbd5f37bdacf7cecaef555fef6bb9f3b5daf9585bf83dadfc5e3716b6adff55ffbfc3dad6ef6f5b61ef6b6b5cf6b5ae79dad73cad6bde36b5df0b8b4b01fedab9b12314d41425123dd25432d1d3d2d6ddfb6dfd97fe97ffbd7b67adb57bc6da7be1756bcef7b5af7a5c59d95b1ffd2ffedf3fbd7b67adad7bd2daebe1656fe8f3b6f978dd5c5a3ffdbe7f7acb7f5b7ea7a5b35fc2cadfd1e76df2f1bab6f9fbfa3ced79de5716f6d6bcff577fdedeafb3decaef57d5ef6aaff2b1bbd557fbdaed7cad757e3616fe0f6b7f479dc5adab7fd57feff0f6b5bbdbd6d87bdadad7fd72fef6b3df5b0b7f87b5ad7bced6bde56b56f1b8b4b01fedab9b12314d43415d51425d253501) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d))) (.word 0x16d01dd60)) (.word 0x1269e)) (.word 0x1369e)) (.word 0x13d239e23)) (.word 0x148ae)))) (.word 0x17d)) (.word 0x17d))))) (.word 0x17d23dd27379e279e7d01dd700d0d6d23dd26369e1d5d23dd523d53316d16263630607d071723723767dd6467dd5645dd47))))))) (.node 8 3
(.word 0x158ae67dd564d45ae5446ae644d45ae5467dd465647ae389e7d01dd700d0d0d0d0d0d2d239e321d2d1d3d3d2d6f9fb6dfd9eff7abcff7e67d5bda5ffdfa9f56fd4f7b4b4b7fadad3fc6d69be1716d656dbbf65ffa6ffef5f91ef6d5df4bab4b7fadad3fc6d69be171656c7ff47ffbf23eadeef579fefc8fab7b4bffb5e7ead377ef696fe8f5b5a6795ad3fc6d69be1716d676bcff5b7faaffef576de56bcef1b5f4f85c5bf83dadfd1e76f6b6b5ffbd7f87b5aa7bced53fe56a9ff1b54ff85bdaaffef5b61ef6bbaf3b5db795b6cbc6db67e1716ff0f6b5b4b24dedab9b1231234d4341425d525d53516d162646ae462d5d526d26560120304050607d071736279e271d1d0d0d2d269e6d36625d5250607d7051617d177d273745475758ae67dd56389e4d45ae5446ae6467dd56361d0d4d45ae546d466d56607d70617d173778dd4757678d088d188d28) (.node 8 2
(.word 0x123dd) (.node 8 1
(.node 8 0
(.word 0x18d) (.node 7 6
(.word 0x158ae67dd564d45ae5446ae644d45ae5468dd465678dd4757) (.node 7 5
(.node 7 4
(.node 5 4
(.node 7 3
(.word 0x1379e7d27) (.node 7 2
(.word 0x123dd) (.node 7 1
(.node 7 0
(.word 0x17d) (.node 0 6
(.node 0 5
(.node 0 4
(.node 0 3
(.node 0 2
(.node 1 0
(.node 6 5
(.word 0x13d369e6d26635d35) (.node 6 4
(.word 0x146ae) (.node 6 3
(.node 2 6
(.node 6 1
(.word 0x16d) (.node 3 2
(.node 5 3
(.word 0x25a3a7a5adbbf6dbfb2ffef52ffec7dfab4b5c77bdadb7d6d69de36b4ff0b8b3b2b63ffa5ffdbe7f7af6cf5b7ea7a5bf1bc6cadfd1e76df1f0bab8b47ffb7cfef59ebeb6fd4f4b7e378d95bfa3cedbe3e1756df3f7f479daf3bcae2dedad79feb5ffbd7f87b5aa7bced53fe56a9ff1b54ff85bda5aaffef6f5b61ef696b6ff5e77bda6cbd2c6dfd1e76b6df2b5b4f85c5adbfdfc1ef6ff0f4b6b5b01fedab9b12314d43415d51425d25) (.word 0x27aba5a7a5adbbf6dbfb2ffef52ffef5cfab4b5c77bda5bfd6d69de36b4ff0b8b3b2b63ffa5ffdbe7f7ad79f5b7ec7a5bf2bc6ceef5aebeb6fd4f4b5a7f9dbf1bc6cadbe3e175716df3f47ffdeb3e7d6dfb1e96cf9f0bab5e77c5af2bc6ced1fff7acf5f5b7ea7a5b3d7c2ead79df16bcef3b5e378d95bdb5adbfd6bfea7ffbd5dd79daedbcadb65e369b3f0b8b7f87b5ada5ab7fd57fefe0f6b5bbdbd6d87ada5af3fdb67eb6a9ff4b0b5e77b5af3bced79de56bcef1b8b7b24dedab9b12314d41425123dd2543)) (.word 0x1269e))) (.word 0x1369e)) (.word 0x13d239e23)))) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d))) (.node 7 0
(.node 6 5
(.word 0x13d239e23369e1d0d5d506d60516d166236) (.node 6 4
(.word 0x146ae) (.node 6 3
(.node 2 6
(.node 3 2
(.node 6 1
(.node 6 0
(.word 0x16d) (.node 0 5
(.node 0 4
(.node 0 3
(.node 0 2
(.node 1 0
(.node 5 3
(.word 0x12d1d3d2d5e7fad7fd5bff7adf3f5eb7cdb5a6efced36fe569b3f1b6d8f85c5bda5adbfd4fff7a97ff7f07cdb5a6efced36fe569b3f1b6d8f85c5a5aaffd1ffefe0f9b6bbd6f9fbf83e6dadb61e96fe8f3b4dbf95a6cfc6db63e1716f6b6dbbf6dbfdeb1ffd69df1636cbdf7b65efadb2f7d2d97be167656c7ff6f9fdebdb3d6dfa9e96d57f0b2b7f479db7cbc6e2dbe7f7add6f8b24efd5b7ea7a5b35fc2cadfd1e76df2f1b7b6b24eed9bab12314d43415d51425d25) (.word 0x27aba5a7a5adbbf6dbfb2ffd37ff7afccf7b7ae7a5d5a5bfd6d69de36b4ff0b8b3b2b63ffa3ffdbe7f7a49dfab6fd8f4b3bbd24efd5b7ea7a5bf33cecadbc5e36de3f0bab7b6f9fdeaf3fc07ff6aded2ffefd8fab7ec7bda5a5bfd6d69de36b4ff0b3bbd5e7f80ffed5bda5ffdfa9f56fd4f7b4b4b7fadad3bced69de36b4ff0b2b8b6b5e7fadbfef5fc1ed6abdf3b55ef95bf8bc6d57be16f6b6b5ffbd7f87b5aa77ced53be56a9ff1b54ef85bddea9ffdfc5f1636abdf7b7f87b5aaf7ced57be56abdf0b5b4b24eedab9b12314d41425123dd2543)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d))) (.node 1 5
(.node 1 4
(.node 1 3
(.node 1 2
(.node 0 6
(.node 1 0
(.word 0x13d5d2d3d2d6ddfb6dfd97ff7abcdf7b4b7fadad7bd2d69de36b4ff0b8b3b2b63ffa3ffdbe7f7acf9f5b7ec7a59ddeb3d7d6dfa9e96fccf3b2b6f1f8db787c2eadedbe7f7abcdf7b4b5fadad7bd2d69de36b4ff0b3bbd5e6fbda59fd6d6bde96b4ff3b5a778dad3fc2cae2dad79feb6ff55ffdeaeebced76de56db2f1b8b7f07b5bf87c2ded6d5bfeabff7f87b5addedeb6c3ded6d6bfefe1f7b7f0fad85bfc3dad6bde76b5ef2b5af78dc5a580ff6d5cd811826a0212811ee92a196869e96b6efdb6fecbffbd4bffb4fbead2d79bef6b6ef5b5a778dad3fc2e2cecad8ffe97ff6f9fdebdb3d6dfa9e96d76f1b2b7f479db7c7c2eae2d1ffedf3f7f479db357caeadbe7efe8f3b5e6f95c5bdb5adbfd6bfea7ffbd5dd79daedbcad67de369b3f0b8b7f87b5ada5aaffef6f5b61eb696bcff5b77adae5fd2c6dfd1e76bcdf2b5e6f85c5af3fdfc1eb6ad5f4b6b7b01fedab9b02304d43405d50425d2535) (.word 0x11d)) (.word 0x16d)) (.word 0x11d)) (.word 0x11d)) (.word 0x11d)) (.word 0x11d))) (.word 0x1269e)) (.word 0x1369e)) (.word 0x13d239e23)))) (.word 0x17d))))) (.word 0x147ae)) (.word 0x14d45ae5446ae644d45ae5467dd4656)) (.word 0x158ae67dd56)))) (.word 0x18d01dd08))))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_0_8 : Safe 0x5555666666666 1536 511 44 675196681633340658021463216721038128709632 374167257231169938241057207638011424453578828301825 :=
  (verify_ok 0x5555666666666 1536 511 44 675196681633340658021463216721038128709632 374167257231169938241057207638011424453578828301825 (.node 8 4
(.word 0x145dd) (.node 8 3
(.node 8 2
(.node 8 1
(.word 0x18d) (.node 8 0
(.word 0x18d) (.node 7 6
(.word 0x15d45ae4568dd5678dd57) (.node 7 5
(.node 4 7
(.node 5 4
(.node 7 3
(.word 0x23a3a3a1a1a1a3ada34ff26289e3d236d623645dd4656ae6d4656012030607d702131617d177d27) (.node 7 2
(.word 0x123dd) (.node 7 1
(.node 7 0
(.word 0x17d) (.node 0 6
(.node 0 5
(.node 0 4
(.node 0 3
(.node 0 2
(.node 1 0
(.node 6 5
(.word 0x156ae1d3d45dd435d53516d166d3646) (.node 6 4
(.word 0x145dd) (.node 6 3
(.node 6 2
(.word 0x474747475748f74953537fe97ff47ffaf3fdfd1eb6fd4f4b8b7b6b0b3edab0b3ed9b3d23425d523d4335123141516d16) (.node 6 1
(.node 3 2
(.node 5 3
(.word 0x5353474b56dfeb5ff53ffa5ffef5f71e76bb6f1b59ef85cdb7cbdadb6de5716b696abff4dffaf3fef5f71e76db6f2b5cef85a5bfa3d6d79de3737168fff5e7fdea97fcedfa9e56ad7f0b4b7f47adaf3bc6e6d79fefe8f5b6f97a5c5b5bdb7cfd9f7f7b7adf8f6b4bbd6f57b5b1efd2c6ef58f7ed6db9f4b6b5f8d85bf23dedfd1eb71676db7fbd7e67bdb1dfd6d8efe96c77f1b63bf85b5b1ffef5699ed6facf5b7ce7a5b65bc6da7be1716fccf7b3b2b037ed9bab125d52513d1341243d43) (.word 0x2baba9a9a7ac7ff53ff81bf6d5cdaaffd1ffebcffbd575f9dbf93cad6ef5fe1eb6adbf3b7ea795a5af2bc6d797e1736d6cfbf67bfbf33cecac0dfb66eaded37fe97ff5e7fb7cbd6dbe5e96f6d6df3fbdbd6f57b5addeb76bdada7beb6977ac7bf6b6b6fadb577d2c2df91ef6fcaf1b3bbdbd5a67b59db6d3dedb69eb6db4f4b6db78db6d7c2caead79feb6ff7da7bdadad7fdf69ef6bb4f5b4b037edab9b8b2d1231412445dd341525)) (.word 0x1289e)) (.word 0x16d))) (.word 0x16d23dd26)))) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d))) (.word 0x17d01dd70)))) (.word 0x147ae)) (.word 0x157ae)) (.word 0x15d45ae4567dd56))))) (.node 8 1
(.node 8 0
(.word 0x18d) (.node 7 6
(.word 0x15d45ae4568dd5678dd57) (.node 7 5
(.node 4 7
(.node 5 4
(.node 7 3
(.word 0x10d0d6d269e262d239e32269e1d3d13236d16263645dd4656ae2d239e326d266d36465630607d077d177d27) (.node 7 2
(.word 0x1279e) (.node 6 3
(.node 7 1
(.node 7 0
(.word 0x17d) (.node 0 6
(.node 0 5
(.node 0 4
(.node 0 3
(.node 0 2
(.node 1 0
(.node 6 5
(.word 0x156ae6d46) (.node 6 4
(.word 0x145dd) (.node 6 2
(.node 6 1
(.word 0x16d) (.node 3 2
(.node 5 3
(.word 0x14d4d1d2d6f9fb6dfd9eff7abcff6eb7d5bda5bfd6d2bfe9694ff1b5a6f85c5b595b6efd97ff7a9bff7e47d5bda5bfd6d2bfe9694ff1b5a6f85c595b1ffd1ffefc8fab7bbd5e7fbf23eadedfd1eb695ff4b5a6795a53fc6d69be1716d676b6ff5affdea9ffdb65f1636a7df6b53ef9da9f7cad4fbe16b696abff5e7fdebee3cedfa9e56b97f0b4b7f47adaf3bc6e2d79ff7abd6f8b4b2fd3b7ea795ab5fc2d2dfd1eb6bcef1b6b7b4b2edab9b125d52513d1341243d43) (.word 0xaeaea6a69eb7cfdb6fecf7fbd5e7fb7d3eaded2dfeb695ff4b4a7f8dad37c2e2dacadb77ecbffbd4dffbf23eaded2dfeb695ff4b4a7f8dad37c2e2cad8ffe8fff7e47d5bddeaf3fdf91f56f696ff5b4affa5ad33cad69fe36b4df0b8b6b3b5b7fad7fef54ffedb2f8b1b53efb5a9f7ced4fbe56a7df0b5b4b55ffaf3fef5377e76fe4f2b6d978daddeb6cbd6d377e76fd4f2b6d978da5af2fc2e2d79ff7a06ffb16965fa76fe4f2b5bbd037fd8b7f87ada597e9dbf53cad2d795e36bcbf0b6b7b4b2edab9b2d1231412445dd341525)) (.word 0x1269e))) (.word 0x12d239e32)))) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d))) (.node 7 0
(.node 6 5
(.word 0x156ae67dd46) (.node 6 4
(.word 0x145dd) (.node 6 2
(.node 3 2
(.node 6 1
(.node 6 0
(.word 0x16d) (.node 0 5
(.node 0 4
(.node 0 3
(.node 0 2
(.node 1 0
(.node 5 3
(.word 0x29a9a3a5ab6ff5affa9ffef52ffeabdf9b2b6b97b5b6e7cedb65e36db3f0b8b5b4b55ffa6ffd79ff7afb8f3b7ea795bf4bc6d2dfd1eb6bcdf0b9b8b47ffaf3fef55bbe76fd4f2b7e978da5bfa3d6d79be1736bcff7f47adb7cbd2e2dadedbe7edb7fbd7e67bdb1dbd6d8efe96c77f1b63bf85b595b1ffef6f5699ed656dbbf6f97b5a53bcac6dfd1eb6db9f4b6d4f85c5b6efdf91ed6fccf2b7b3b037ed9bab125d52513d1341243d43) (.word 0x2baba9a9a7ab6ff5affa9ffef52ffefb4f9b2b6b97b5a6efcedb65e36db3f0b8b5b4b55ffa6ffd79ff7abadf3b7f2795bf8bc6d6ef5b67eb6b9df3b7ea795bf4bc6d2d79be173716bcff47ffdeabb7cedfc9e56aedf0b9b6f97c5b78bc6d6d1fff7aaddf3b7ea795ab77c2e6dbe5f16df2f5b6e978da5b5bdb6efdb6fec7ffbd6b77adb57bd2d69de3694ff0b8b7e67bd9d95b3dfd8ffefc8f7b3bbdbd5a679d95b7cfd69fe76c77f2b0b6f97bdb7cbd6dbe5e96df2f1b8b6b4b1ed9bab2d1231412445dd341525)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d))) (.node 1 5
(.node 1 4
(.node 1 3
(.node 1 2
(.node 0 6
(.node 1 0
(.word 0x15d5d4d4d3d5b7fad7fd4fff7adf1f6b4ddf9db6dbcadb65e36db3f0b8b5b4b55ffa3ffd79ff7aaedf3b7f2795addebfc3d6d5bbe76fd4f2b4b5e5f8daf27c2e6dad79ff7adf1f6b4d5f9db6dbcadb65e36db3f0b5bbd6f8fb5b6cfd6d337e76db6f2b6d978db6cfc2d2e2dedb77edb7f63ffdeb5bbd6dabde96d3ef1b7e4f85c5bf33dececad8fff7b7ab4cf3b2b6f9fad3bcedaede5636df1f5b6f8fa5b7c7c2e2dbe7efc8f3b7e6795bdb581bf6cdd5968118201222ee9a0292a6a68696b6efdb6fecbffbd4dffbf23eaded2dfeb695ff4b5a778da53fc2e2cecad8ffe97ffbdbd5a679d95b7cfdb75e76d57f2b1b7f47adb7c7d2dbe3e1757168fff5e7fbfa3d6dbe3e9716df3f7e479db357caeadedad6dfeb5ff53ffdebfc3dadf71e76b3ef2b5dd78db6cfc2e2d6d2d57febcffbd7dc79dbf53cad775e3696fe8f5b5e6f85c5af3fdfd1eb6ad5f4b6b7b037edab9b025d52503d0340243d4335) (.word 0x11d)) (.word 0x16d)) (.word 0x11d)) (.word 0x11d)) (.word 0x11d)) (.word 0x11d))) (.word 0x1269e)) (.word 0x12d239e32)))) (.word 0x17d))) (.word 0x1389e)))) (.word 0x147ae)) (.word 0x157ae)) (.word 0x15d45ae4567dd56)))) (.word 0x18d01dd08))) (.word 0x18d8d5d45ae4567dd5657ae47ae7d01dd073d239e23369e269e6d5d23dd252d5d2d5d4d3d3d4d2d01ff900a1809a022ee9a28090aa10e8e8e8ea691ee92168d3fc09177490d00484c50434343435348f749074b407fe249a84827a266802406080ba0a2a4a6a0c1a1a1a1a1aba47ba4a5aba9a7a3a62828bba68a2849a47ba483a5a34ff124d42413d13345d15253501203040506d061623623645dd4656ae3d239e2367dd3646567d071723dd27379e7d27374574575d45ae4568dd5678dd5767081823dd28))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_0_9 : Safe 0x5555666666666 1536 511 44 675186381089928831165669367780498556846080 374167257231180239108987588152233153098779027588609 :=
  (verify_ok 0x5555666666666 1536 511 44 675186381089928831165669367780498556846080 374167257231180239108987588152233153098779027588609 (.node 8 3
(.word 0x18d) (.node 8 2
(.word 0x18d) (.node 8 1
(.word 0x18d) (.node 8 0
(.word 0x18d) (.node 7 6
(.node 7 5
(.node 7 4
(.word 0x10d0d0d0d0d0d3d56dd536d12dd611d1d1d139e1d5d23dd254d4bffa3ffdbf3edf5f5e679d95b7cfd755e76b96f2b1b8b7b01fedab01fed9b243d345d253512323141516d16263646dd4545dd643d56dd532d1d5d516d61526d26363d2d5d526d62536d3646560120304050607d077d177d277d37) (.word 0x5f522b95b7515b48f74984f7584b4b4b4747475b4b4b474f574f52ffe8fff6fafb7cfd74de5636baff6fcfaf73cad7b5e36d6df9f5ee795af6bc6d2cee2dec07fb6ac07fb66c0d3501410c34f52ffe8fff6fcfb7d7d759e7656df3f5d579dae9bcac6e2dec07fb6ac07fb66c0d350d017414d4f534d174d51404804980c505444b7584c909487474744e78743434343475748f7495352ffe8fff6fcfb7d7d799e7656df3f5d7faf5bdad7ade9656baaf3b1b8b7b01fedab01fed9b243d345d25353d4d345d354501203040506d6021323141516d1626364648ae56dd453d1d2d5d5223dd625113dd61532d1d0d5d506d60516d61526d263646560713dd1723dd27379e7d177d2737)) (.node 7 4
(.word 0x145dd) (.node 7 3
(.node 7 2
(.node 7 1
(.word 0x17d) (.node 7 0
(.word 0x17d) (.node 0 6
(.node 0 5
(.node 0 4
(.node 0 3
(.node 2 3
(.node 0 2
(.node 1 0
(.node 6 5
(.node 6 4
(.word 0x11d1d1d1d5d23dd254d4bffa3ffd75fedf9f6fafa7b7cecadbe7ebeaf3b5eb7958db5b7e7d73de56b96f1b4b8b7b20fedab20fed9b243d345d25353d4d345d3545123141516d166d266d36) (.node 5 4
(.node 6 3
(.word 0x23a3a5a7a5adf9f6f9fb5efef573feae1fb57168cff6b477fadaa7fd2d51fe16f67636df5f6bbfdeae7fdf2df57168cff6b477fadaa7fd2d51fe16f63697ff5e7fa3bfd6d53fe96f6c7ff7e67c5bf33deeacecad79feaeffbdbd6f07bdb5bfa3ced66de56b37f1b59bf85c5adae7fd5bff7ab9ef7b5e479dbf53cad79de36bcdf0b8b6b55ffa9ffdbe1ef6d6b37f8b5b4b570edab9b12314d43425d525d3541516d166d26) (.node 6 2
(.word 0x123dd) (.node 6 1
(.node 5 3
(.word 0x4b474f4b5bf3edf3f6bdfdeae7fdf95f57168cff6b477fadaa7fd2d51fe16f67636df5f6bbfdeae7fdf8df57168cff6b477fadaa7fd2d51fe16f636c7ff4bffdebeb3d6c07ff46da7be1756bcef6b5cf7a5c5deae7fdb79f57168cff6b477fadaa7fd2d51de36a8ff0b7b3b2b5e7fae7fd5bff7abd6f7b7f479dbf53cadfa5e36b57f0b8b6b4b59ffaaffef5779e96fb4f2b5f578dafa7c2e2dfd1e76f77aaeff5e77c5bda9ffdae1f16df0f7b4b5f479da9bfcad4dfe36a6ff0b6b5b570edab9b12314d43415d51425d25) (.word 0x13d5d2d3d2d5e7fae7fd5bff7adf0f7b4bdf9da5dfcad2e7e36971f0b8b6b4b59ffa9ffef5ae1e9697bf3b4bbf95b5cfc6dae3e1716d6aeffbd6fcfbee3e6cedbebefb4f9b6de79d95b7cfdfc5f36beaf3b5f37958db783dadbe3e1716abff6f87c5b7c3dad2ded6dbf3edf3f6bdfdebf2be2ded8f7ed6c7bf5b63dfa5b1efc2cec6dbebed77fbd7e37c5bdb1dfdad8efeb6c77f4b63bf858db1ffdb39f16f9cf7b3b2b570ed9bab12314d41425123dd2543)) (.word 0x16d)))) (.word 0x148ae))) (.word 0x16d23dd265d4d3d139e2d12312445dd34251d129e213d13353645dd64)) (.word 0x10d)) (.word 0x10d)) (.word 0x1279e)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)))) (.word 0x1379e12dd71)) (.word 0x17d13dd1723dd27)))) (.node 7 5
(.word 0x156dd) (.node 7 4
(.word 0x146dd) (.node 7 3
(.node 7 2
(.node 7 1
(.word 0x868686868686b45722eeb224572b6ea2b689ee8b11ee932eaea69ea69e81ffcc5048c911774d05495744b7544747534b40ffe247a64847a866282ba2a4a6a7a7a5a8bba843a5a07ff124d42415d1525132345dd342d1d4d415d51425d2535456d166d263646560120304050607d07) (.word 0x93cf345722eeb224572b6ea2b6b6ae91ee9296ae96aea69e9ea69681ffc8050c04d014117750c4855087474757475348f749134b40ffe04808bba486802a04262821a9a47ba483a253c427a266860ba0a2a4a6a7a8dba86adba6a8a0c2c47ba4c3a3a3a3ada3ababa9a9a7a07ff30402445dd3405254d4d0d2d03ff812ea9281e81a0121ea19a9e96a2eea1069681ffc093509017414940d1b74d15b754d14058084c5054434343434357534f44e78b448c4911774d094744a7884f44cd4f44e78b5177491340ffe285a484a24268bba683a7a62baa26a8a02406080a0da0c2c3a3a3a3a1a1a1aba5a3a07ff01204d425423dd523d533040506d60213141516d162636465623)) (.word 0x17d12dd17)) (.word 0x17d23dd27))))))))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_0_10 : Safe 0x5555666666666 1536 511 44 675186380927669554336454851608153428066304 374167257231180239433506141810661032803439655011841 :=
  (verify_ok 0x5555666666666 1536 511 44 675186380927669554336454851608153428066304 374167257231180239433506141810661032803439655011841 (.node 8 2
(.word 0x18d) (.node 8 1
(.word 0x18d) (.node 8 0
(.word 0x18d) (.node 7 3
(.node 7 6
(.node 7 5
(.word 0x10d0d4d56dd5446ae644d56dd542d46ae5d45526d26465650607d077d277d47) (.node 6 5
(.node 7 4
(.word 0x10d0d0d0d0d47ae2d2d1d1d3d3d2d1d6fcfb7d7d8fff7a96df6b5977adae7bd2d65fe17177ab9ffdc0fdab8b46efb5aebbd6d53de96a9ff0b7b3b2b6f9fb5dfd9efeb8ef8b7b2b63ffdea5afdad65deb6b9ef4b597f95acbfc2e2ef573ffb81fb57168dbf6b5d77adaa7bd2d53fe56a9ff0b7b3b1b5b7facffd4fff7adf0f5b5ee795af6bc6d7b3e1716fd8f3b6b4b5cffab7fef573de96b88f3bdc0fd2bdc0fd1b5c7f85c5b5aaffef5be1e96be9f0b6b5d77c5bfa3ced75de56baef1b5b7b20fedab9b015d452132314d435d5341516d6142526d266d364620304050607d077d177d27) (.node 7 2
(.word 0x8686868693cf0686a6a2d72a0e8e8ea3572696b7e7dbe7ed7bfbd47ffbeabead6d71df168dff6b54ffa5aa3fc2decec6daefec7ff4bffdebf33dadbb9e9756b2ff5b5c778dae3fc2e2ced9eff7a8fff67afd5ada37fdad53fe96a8ef1b547f859db7d7d719e76b8ef1b8b7b2b5e7fae7fd5bff7adf0f7b4bdf9dbf53cadae7e36bcdf0b8b6b4b55ffa9ffef5be1e96cf5f2b5f578dafa7c2dedfd1e76d6baffbd6f07bdb5acffdbe1ef6d70f6b4b7f479dacbfcad65fe36b2bf0b8b5b28eedab9b12423d345d525d35453141516d166d266d3646012032304050607d077d17) (.node 7 1
(.word 0x112dd) (.node 7 0
(.node 6 4
(.node 5 4
(.node 6 3
(.word 0x12d1d0d5d506d60516d61526d26) (.node 6 2
(.word 0x23a3a3a273c3a1a1a1a9a5a3ad77f63ffa5ffdbf3f7abcef6b7d57adb4efd2c6df99e56de9f0bab8b3b67bfa3ffdbf3f7acf3f6b7d57adb2efd2c6df99e56de9f0bab3b6fcfb7d7d71fe7656df3f5c7f9dae3bcac6e2ded79feb9ff56ffdeb7c3ded6bde76fd4f2b5bb78daf37c2e2dad2d67fea7ffbd5bb7a5addbcad7d5e36be9f0b8b7f479db5aaffef5be1e96bccf2b6b5d5fc5bfa3ced757e36babf0b7b5b20fedab9b0120423d345d525d353040506d6021323141516d16) (.word 0x25a5a5a3a3ada3a1a1a5a5a3ad77f63ffa5ffdbf3f7abcdf6b7d67ad95deaf2fdadf55eb6d3ef2b1b6ecfa5b727c2eae2cedbf3edf5fbd5c7fc5af37dad75deb6a9ff4b547f859d95b3dfef5797ed6baef5b54ffa5aa3fcad51fe1676df3f5c7f9dae3bcae2c6ded79feb9ff56ffdeb7c3ded67de76b76f2b5bb78daf27c2e2dad2d67fea7ffbd5bb7a5afb3cad7d5e36bc9f0b8b7f479db5aaffef5be1e96bc9f0b6b5d77c5bfa3ced75de56baef1b7b5b20fedab9b014d342012305d53405d503160415112dd61324252))) (.word 0x146ae)) (.word 0x14d45ae54)) (.word 0x17d))))) (.word 0x158ae))) (.node 5 7
(.word 0x156dd) (.node 7 4
(.word 0x147ae) (.node 6 5
(.node 7 2
(.node 7 1
(.node 7 0
(.word 0x17d) (.node 0 6
(.node 0 5
(.node 0 4
(.node 0 3
(.node 0 2
(.node 1 0
(.node 6 4
(.node 5 4
(.node 6 3
(.word 0x15d12dd511d1d4d2d6fafb5dfd9eff7abcff7e57d5b5aebfdf4df569ebf6b5b5cffb76beadbb5ed6db6f5b4b5c7795ae3fc2e2dec6d8ffe8fffbdbd65bf958db723dadbd1eb6df8f4b6f4f85d5bdb5f7daf7eb8ef2b1b6fcfae3bcad715e36f71676bcff5cffdeab7fca3bf62ded4bfe76a5ff2b52ff8da97fc2dad2d75fea7ffbd7da795aedbc6dae3e1716ab7f7b51ff9da5a9ffdfd1f16fe8f7b6b5b28eedab9b123d32423d4331415d15252d3d325d52356d166d26) (.node 5 3
(.word 0x156dd) (.node 6 2
(.node 6 1
(.word 0x16d) (.node 5 2
(.word 0x11d1d1d4d6fcfb7d7dafbf7ab8ef8b46ffb5a2ffd6d13fe9688ff0b7b3b2b67bfb1ffef51bfed68bff5b54ffa5aa3bcad51fe16f676d7bfbd5e7fb76beadad75fedbafab5f37b5adae7fdf35f56ddaf6b6dd7ada5ae2bced71fe16f6d77f5c77bdae3bcecae2c6d79feb9ffbd56ffbf63e2ded4bfe76a5ff2b52ff8da97fc2dad2d75ff7aabff7dc7c5bda8ffced47fe56a3ff1b51ff85a5a9ffdfc9f16be4f7b6b5b28eedab9b3d23432d421231415d15) (.node 5 1
(.node 4 3
(.node 4 2
(.word 0x474b579feb9ff56ffdeb7d7dfb1f36f6979f3b6baf95a5efc6dae3e1716d696baff55ffdeb7d7df71f36f6979f3b6baf95a5efc6dae3e171696a7ff47ffde83afea5bf8bc6d5cfe1736df8f3b6fa795bddeb7d7d7cdf36f6d70f4b4bcf9db5d7cad2f7e36d71f0b8b6b5b67bfb1ffef6f551de5636df9f66ef95b6afc6c2dbf1ed6df8f5b6fc7a5bd9db5f7daf7ed77f5c779d958db7e7ef5f8ded6faaf5b6dd7a5b7e3cedbc7e1636df4f2b7b8b28eed9bab123d32314d14) (.word 0x4b534b579feb9ff56ffdeb7cfdfb1f36f6979f3b4bef95b5cfc6dae3e1716d696baff55ffdeb7cfdf71f36f6979f3b4bef95b5cfc6dae3e171696a7ff47ffde839fea5bf93cad5cfe1736df8f3b6f978dbddeb7cfd7cdf36f6d70f4b4bcf9da5f7cadae7e36d71f0b8b6b5b67bfb1ffef6f551de5636df9f6e6f95b2efc6c2dbf1ed6df8f5b6fc7a5bd9db5f7daf7ed77f5c779d958db7e7ef5f99ed6fa6f5b6ee7a5b7e3cedbcbe1656df2f1b7b8b28eed9bab123d314132)) (.word 0x14d3d4d3d4bffa3ffdbebebcff5d7fa7b7dad6d73feddcf6b6dd7ada59db7cfd715e76b8ef2b1b8b7b471edab471ed9b2d1231412324)) (.word 0x15d)))) (.word 0x16d12dd16)))) (.word 0x146ae)) (.word 0x14d56dd54)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d))) (.node 7 0
(.node 3 2
(.node 6 4
(.node 5 4
(.node 6 3
(.word 0x8e8e8eb6a6a68e86968eb5efdaefec7ff4bffdebf33daca3bf56dbb9e9756b8ef1b5c7f85c59d95b3dfd1fff7b7acb7f2b1b6e47b5b7a3d6dbf1e96de9f0bab3b6fcfb7d7d719e7656df3f5c779dae3bcac6e2ded79feb9ffbd56ffb7c7e2ded4bfe76a5ff2b52ff8da97fc2dad2d75fea7ffbd59f795adebc6dae3e1716ab7f7b51ff9da5a9ffdfd1f16fe8f7b6b5b28eedab9b01205d52503d302142403d43603d533141510d1d129e213d31306d06161d0d3d306d60316d1626) (.node 5 3
(.word 0x156dd) (.node 6 2
(.node 6 1
(.word 0x10d0d4d3d139e2d1231241d129e213d133420306d06) (.node 1 5
(.node 1 4
(.node 1 3
(.node 2 5
(.word 0x156dd) (.node 0 6
(.node 1 2
(.word 0xae8ea6a69eb7e7dbe7ed7bfbd5c77c5a37fdad757eb689ff4b547f85bd9d8db5dfd8ffe97ffbd7e67b5b7b3d6dbb9e9756b8ef1b5c7f85c59db3dfef51bfed68bff5b44ffa5aa3bc6d51fe1676df5f5c679dae3bc6e2decad79feb9ffbd56ffbf53e2ded4bfe76a5ff2b52ff8da97fc2dad2d4fff7b7ab76f6b4b5d7fbf93dad6ede9656babf3b5d5f8dacafc2e2d57ff7adf1f4b7f2795b5aeafe2d757e76babf1b5d5f85bdad94776d5cd96811820120696b7e7dbe7ed7bfbd5c77c5a37fdad17feb689ff4b447f85bd9d8db5dfd8ffe97ffbd7e67b5b7b3d6dbb9e9756b8ef1b5c7f85c59db3dfef51bfed68bff5b44ffa5aa3bc6d51fe1676df5f5c679dae3bc6e2decad79feb9ffbd56ffbf63e2ded4bfe76a5ff2b52ff8da97fc2dad2d57fea7ffbd6f8fa5bfa3cedfc9e56ae7f1b5f2f85bdb5aebfef57cbef6fe8f3b7f2795adebc6d7cbe16d6b3af4b8b5b28eedab9b024d42403d03340150) (.word 0x11d)) (.word 0x16d))) (.word 0x11d)) (.word 0x11d)) (.word 0x11d))) (.node 6 1
(.node 6 0
(.node 5 2
(.word 0x156dd) (.node 2 4
(.node 5 1
(.node 2 1
(.node 0 5
(.node 3 1
(.node 2 0
(.node 4 3
(.word 0x21a3abcff5cffab7fef52ffeb5ef9b2b6f8fbda5efcedae7e36d71f0b8b6b4b5d7faaffef52ffeb3ef9b2b6f8fbda5efcedae7e36d71f0b8b4b53ffdea5ffd6ddf3656d70f4b4bdf9db5cfc6dae3e17177adf1f8b6f8fa5b7e3ced9ebe56de3f1b6f0f85bdb5adb5efdaefec7ffbd6ee7b5b6f3d6daf5e36d9df0b8b7ce7a59d95b3dfef6f551de5636df8f6b6fc7adb7e3d2cedbebedf8f3b6f1f8dc5b7e7d9ebe56de3f1b0b7b28eed9bab014d41403d03) (.word 0xa6a69eb7e7dbe7ed7bfbd5c77c5a37fdad17feb689ff4b547f85bd9d8db5dfd8ffe97ffbd6e6fb5b6b7d6db3be9756b8ef1b5c6f85c59db3dfef51bfed68bff5b54ffa5aa3bc6d11be1676df5f5c679dae3bc6e2decad79feb9ffbd56ffb7c7e2ded4bfe76a5ff2b52ff8da97fc2dad2d75ff7aabff6f8fc5bda8ffced47fe56a3ff1b51ff85a5a9ffef5ae1e96b76f2b6b978dafa7c2e2ef57d5f16df1f4b67af95bf8bc6d7d3e16f6b6af3b6b5b28dedab9b1d01304014)) (.word 0x12d)) (.word 0x1129e)) (.word 0x15d)) (.word 0x12d)) (.word 0x15d)) (.word 0x12d))) (.word 0x16d)) (.word 0x16d))))) (.word 0x146ae)) (.word 0x14d56dd54)) (.word 0x1279e)) (.word 0x17d))) (.word 0x17d12dd17)) (.word 0x158ae))))) (.word 0x1389e))))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_0_11 : Safe 0x5555666666666 1536 511 44 675186380765410277507241488075837929422848 374167257231180239595765418639874396335755153655297 :=
  (verify_ok 0x5555666666666 1536 511 44 675186380765410277507241488075837929422848 374167257231180239595765418639874396335755153655297 (.node 8 2
(.word 0x123dd) (.node 8 1
(.word 0x113dd) (.node 8 0
(.node 7 6
(.node 7 5
(.word 0x14d56dd5446ae644d56dd5446ae3d56dd532d1d5d516d61526d263645465678dd1778dd2778dd3778dd47) (.node 6 5
(.node 7 4
(.node 6 4
(.node 7 3
(.word 0x1379e7d177d27) (.node 7 2
(.word 0x123dd) (.node 7 1
(.word 0x113dd) (.node 7 0
(.node 6 3
(.node 6 2
(.word 0x16d) (.node 2 5
(.node 2 4
(.node 2 3
(.node 1 6
(.word 0x16d) (.node 1 5
(.node 1 4
(.node 1 3
(.node 0 6
(.word 0x16d) (.node 2 1
(.node 0 2
(.node 1 0
(.node 5 4
(.word 0x13d4d345d35) (.node 5 3
(.word 0x21a7abaff5cffacffd57fedf0f8b7b5b4b56ffa9ffd1fff7afe8f3b5f6795afabc6e6dbe1e96df1f0b7b5b6fcfb7d7d6dde76577b7ab97f7b4b5b7fae5fded72fe9616b6ef5b7f479dadb3cae6dbe7eb6af9b5b779dadbbcac6e2dadbebedf3fbdbd6cbfc5bdb1ffdb2ff16a9ff7b0b63b7b5b1fbd6d8fde965636df9fbdbd5c6fc5bdb1fbdad8fdeb6c7cf4b2bbdbd5c5fc5bdb1fbdad8fdeb6c7af4b63f7958db1ffdbd3f16de9f7b0b3b5d0ed9bab034d43405d05) (.word 0x27aba7abaff5cffacffd57fedf0f8b7b5b4b5b7fa9ffd2fff7afd8f3b5ee795af6bc6e6dbe1eb6df1f0b8b4b6fcfb7d7d5bde76577b7aba7f8b5b56ffae9fe2d74feb616adef4b7ec79dab73cae6dbe7eadaf9b56f79dab7bcac6dedadbebedf3fbdbd6d3fc5bdb1ffd65ff16da7f7b0b63b7b5b1fbd6d8fde965636df9fbdbd5c6fc5bdb1fbdad8f9eb6c7ef4b2bbdbd5c5fc5bdb1fbdad8f5eb6c7ef4b63f7958db1ffdbb3f16dd9f7b0b3b5e0ed9bab034d405043))) (.word 0x11d)) (.word 0x12d)) (.word 0x12d))) (.word 0x11d)) (.word 0x11d)) (.word 0x11d))) (.word 0x12d)) (.word 0x12d)) (.word 0x12d))) (.word 0x13d3d3d1d1d3d2d6d2d3d2d2d1d6fcfb7d7d8fff7a97ff6be7d5a5a5b7dad65feb6b2ff0b8bbd47ffb3f3ead6d71bf168ddf6b54ffa5aa7fc2dececad8ffe97ff6f9fdeb5ebdadaf5eb6d7af4b6b5f859ddeb5dbdadaedeb6d76f4b597f9db59fc2caeae2dbe7f7a8fff67d7d5adae2fe2d1b7ed6a9ff4b54ff859ddea3ffd9edf56b6b87f8b46bfb5aa7fd2d53fe76a9ff0b2b7b1b5b7facffd4fff7adf0f5b5ecf9daf57cad7a7e36dd1f0b8b6b4b56ffaaffef5be1e96be9f3b5f2f95af8fc6dbc3e16d6b77abaff6f07b5adae7fdba1ed6df0f5b4b5c7f9dae3fcad71fe36b8ff0b8b7b5c1edab9b015d452012304d40425d50605223dd6231415113dd61234353)) (.word 0x17d))))) (.word 0x147ae)) (.node 7 3
(.node 7 2
(.node 7 1
(.word 0x17d) (.node 7 0
(.word 0x17d) (.node 3 2
(.node 6 4
(.node 5 4
(.node 6 3
(.word 0x8e8e8e8e868686a6968eacffd4ffe97ffbdbd59bfada5af23ced799e56bcef1b5e6f85cdc5b5af3fd75fe8fffbd7f479dd467e95afabc6e6dbc1f16df1f0b6b5b56ffaaffdbe1ed6b6b9ff6f87b5b7c3d6e2d2dedbf3edf3f6bdfdeae3fe2ded8f7ed6c7bf5b63dfa5b1efc2cec6d8ffedf5fbd67b7b5b3dbd6d9ede96a8ff0b1b7e679dbdb7d7df99e76d37f1b8b2b570ed9bab0120423d345d525d353040506d60213141516d166d26) (.node 6 2
(.word 0x123dd) (.node 6 1
(.node 6 0
(.word 0x16d) (.node 0 5
(.node 0 4
(.node 0 3
(.node 0 2
(.node 1 0
(.node 5 3
(.word 0x968e9e96af3fd73feadffbd6f87bda5efced2efe56973f1b4b8f85c5b5a5aebfd67feabff6f87c5bda5a9ffef5ae1e9697bf3b4bbf95a5cfc6dae3e17168fffbd7f479dafb3cad7d5e3736de0f8b6f87a5b7c7c2dedad6dbf3edf3f6bdfdebf2be2ded8f7ed6c7bf5b63dfa5b1efc2cec6daefec7ffbd7e67b5beb3d6da7be96b8ff1b6d6f85c59db7d7ef5b5bf16fccf6b7d67adb3f3d2db5be1676cd6f1b7b2b570ed9bab12314d43415d51425d25) (.word 0x13d5d2d3d2d6fcfb7cfdaf7f7a8fff67d7d5adae3fe2d1bfed6a9ff4b547f85bd9d8db7d7daeff7a8fff67b7d5adae3fe2d1bfed6a9ff4b547f85bd8db1ffef579ded6b2ff5b5cefa5ae3fc6d71be17177a8fff67e7d5adae3fe2d1bfed6a9ff4b54778daa3fc2dececad5bfeabff53ffdeab7bd2d7d5e76be6f2b5f1f85bdbf8bc6dad6d79febaffbd5e77bdb5acafced64fe56fe2f1b597f85adacffef5ae1eb6fe2f1b6b5cefbdae77ced73be56b9df0b4b8b570edab9b12314d41425123dd2543)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d))) (.node 1 5
(.node 1 4
(.node 1 3
(.node 1 2
(.node 0 6
(.node 1 0
(.node 5 3
(.word 0x25a1a7a5abcff5cffab7fef5be1ef697bf3b6eaf95a5cfc6dae3e1716d696b3ff53ffdeb5c3d2d2f7e76977f2b4b9f8db5c7c2e2dad1ffedf9f5d7795aeabc6e2d75ff7abcdf8b5f6795afabc6d7d3e16d6abef4b7f479dcdbdadb7e7dbe7ed7bfbd7d57c5bdb1efdad8f7eb6c7bf4b63df859d8db5dfd8fff7afccf6b7d67adb757d2d71fe36dcdf0b8b3b6fafdebeb3d6ceef59edeb6cbef3b1b6eafc5b757dadbabe96cd5f0b7b2b570ed9bab02304d43405d50425d25) (.word 0x9eae969e96af3fd73feadffbd6f87bda5efced2efe56973f1b6b8f85c5b5a5aebfd67feabff6f87c5bda5a9ffef5ae1e9697bf3b4bbf95b5cfc6d2c3e17168fffbd5f4f9daf97cad7c7e3736de0f8b6f87a5b787c2dedad6dbf3edf3f6bdfdeae3fe2ded8f7ed6c7bf5b63dfa5b1efc2cec6dbebed77fbd5c7fc5bdb1dfdad8efeb6c77f4b63bf858db1ffef565feb6f9cf4b5c7f8db737c2e2ef5bb9f16cfcf5b54f7a5aa3bc6db9be16f6cdcf6b3b2b561ed9bab02304d40425023dd2543)) (.word 0x11d)) (.word 0x16d)) (.word 0x11d)) (.word 0x11d)) (.word 0x11d)) (.word 0x11d))))) (.word 0x146ae)) (.word 0x14d45ae54)) (.word 0x1279e)))) (.word 0x1379e12dd71)) (.word 0x17d13dd1723dd27))) (.word 0x158ae))) (.node 5 7
(.word 0x156dd) (.node 7 4
(.word 0x147ae) (.node 6 5
(.node 7 3
(.node 7 2
(.node 7 1
(.word 0x29aadbaa88d5cda27ba2c47ba4cdaba25ba2a3a3a3aba3a9a7a9a7a07ff304023242d4d2d03ff812019069681ffc08f4c8c1341090d0054084c5043434343534f534f40ffe628246489a25ba823a5a07ff123d32314d142434012030405d0515252d2d2d1d5d1d0d2d1d03ff8090201e9818a820ab6e8a8919212b6e929a83096e8b0686868686aea691ee9216a69681ffc4904c874b40ffe247a64629a2848682a47ba4a3a3a9a5a07ff123d32423d4331415d155d253501203040506d066d16263645467d07) (.word 0x5f49e79355b75511ab9b4f4f5b4b574b4f574b5340ffe821a80042a6024a084c0adbaa42686adba6a2c47ba4c3a3a3a3ada3a5aba5a9a07ff430d400250424d4d3d03ff982012069681ffc09350900f40cd1741494055b74d58084c50544b574b5744a78b53534f40ffe6080281a3a07ff014d41403d03340213501215421d1d1d5d1d4d4d3d03ff982012069681ffc09350900f40cd0054084c504343534f44e78b448c490744a7884f44cd080c174145494b4b44a79343534b4740ffe024082baa2a07a60807a86262484adba4a6ada0c2c3a3a3a3a3aba9a47ba481a5a07ff024d42403d03340523dd250d3d305d5035016d60213141516d16263645462307)) (.word 0x17d12dd17)) (.word 0x17d23dd27)) (.word 0x158ae))))) (.word 0x18d)))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_0_12 : Safe 0x5555666666666 1536 511 44 675186380116373170180943301543786597842944 374167257231180239758024695478531339630830359168513 :=
  (verify_ok 0x5555666666666 1536 511 44 675186380116373170180943301543786597842944 374167257231180239758024695478531339630830359168513 (.node 8 4
(.word 0x145dd) (.node 7 6
(.node 7 5
(.word 0x178dd) (.node 7 4
(.word 0x178dd) (.node 8 3
(.node 8 2
(.node 8 1
(.word 0x18d) (.node 8 0
(.word 0x18d) (.node 7 3
(.node 7 2
(.word 0x10d0d5d45ae4556ae1d139e5d23dd523d5332316d166d36645630607d077d17) (.node 3 2
(.node 7 1
(.word 0x10d0d0d0d179e5d5d5d45ae5d0d4d4d1d5e7faebfd4fff7a96df3b6ba795b7cbc6daebe17177adf3fb88fd9b8b475f9db7d3cad9e5e36cf3f0b7b6b5b5cffacffd57fedf0f8b7b5b53ffdeb5d7d6d2bbe76d74f2b6f978db5d7c2e2ef5be7f711fb3716cf3f5b46df9db7d3cad9e5e36cf3f0b7b6b4b6befb5dfd8fff7adeaf5b6ed7a5ae3bcadb97e1716fcaf6b3b1b6f9fb3efef5b81ed7711fab7711fa96df2f1b6f8f85c59db3dfef571de36dcdf0b3b6fa7c5b7d3dadbe9eb6df4f4b2b7b037ed9bab012d2141243d3420516d626d61642545653d533d6331304050607d07) (.node 7 0
(.node 6 5
(.node 4 6
(.node 5 4
(.node 6 3
(.word 0x11d0d3d306d60316d16) (.node 6 2
(.word 0x11d1d0d5d0d2d02523d53306d6021316d16) (.node 6 1
(.word 0x10d0d5d4d3d139e2d12312445dd34251d129e213d133520306d06) (.node 1 5
(.node 1 4
(.word 0x47475b47575753534f5aefec7ff4bffb7e7ef5ae9ed6577ad76f6b69f7958db7a7d6dbb3e96dc9f0bab8b3b6fcfb7d7ef51ffedf4fab6b5c67c5aabfd6d53fe96a8ff0b3b2b67dfb3dfd71de7656df3f5c779dae3bcae2c6ded57fea7ff5e7fdeabafcedfc9e56b77acf1f5b56df9dbf53cad2d797e36bc9f0b7b6b5e7faebfef5be3ef6de9f3b7f2795addbc6dad65fe16b6b9ffbd6f8fbdb767cedfa9e56b76f1b6b59f7adac7fc2d2e2c0dfb6ae6cb408c100911774d01495353434b5aefec7ff4bffb7e7ef5af9ed6577ad7af6b69f7958db7a3d6dbf1e96de9f0bab8b3b6fcfb7d7ef51ffefccfab6b5c67c5aabfd6d53fe96a8ff0b3b2b67dfb3dfd71de7656df3f5c779dae3bcae2c6ded57fea7ff5e7fdeaa7fcedfa9e56ad7f1b4b7f47adaf37c2dedad75feb9ff59f7ada5af3fef57abef6df8f3b7ea795ad5fc6d2dfd1eb6bcdf0b6b8b037edab9b025d52503d0340243d433501602131) (.word 0x11d)) (.word 0x11d))))) (.word 0x146ae)) (.word 0x156ae)) (.word 0x15d45ae45)) (.word 0x17d))) (.word 0x1289e))) (.word 0x17d179e1723dd72)))) (.word 0xc69c4f3eaea2d722ab572357168e96968e8e3fc048048c44b7584c874744e7874757534be3e808bba680a1a5a38ff025d52503d0335016d60213231516d16264564560778dd1778dd27370812dd18)) (.word 0x18d13dd1823dd28)))) (.word 0x168ae))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_0_13 : Safe 0x5555666666666 1536 511 44 675186378818298878175983939074895334342656 374167257231180240407061880157192515567670291088897 :=
  (verify_ok 0x5555666666666 1536 511 44 675186378818298878175983939074895334342656 374167257231180240407061880157192515567670291088897 (.node 8 5
(.word 0x156dd) (.node 7 6
(.word 0x178dd) (.node 7 5
(.word 0x178dd) (.node 4 8
(.word 0x146dd) (.node 7 4
(.word 0x178dd) (.node 8 3
(.node 8 2
(.node 8 1
(.node 8 0
(.word 0x18d) (.node 7 3
(.node 7 2
(.node 7 1
(.word 0x10d0d0d0d0d0d6d45dd4656ae46ae6d23dd266d12dd165d23dd254d5d4d4bffa3ffd79febaff6f47b5adae7fdba9ed6db2f5b4b8b7b073edab073ed9b2d123d313d2341512d52243d43356d1626364564560120304050607d07) (.node 7 0
(.node 6 5
(.node 4 6
(.node 5 4
(.node 6 3
(.node 6 2
(.word 0x16d5d23dd255d5d4d4d4d1d3d1d4bffa3ffd79feb9ff6ea7b5a5b7e7d75fedf4f6b6fa7a595a6afc6d6e2dec1cfb6ac1cfb66c04b480c08434752ffe8fff5e7faebfdbd1ed6b6df5f5cffb7e3dadbf1eb676997f1b4b8b7b073edab073ed9b012d21203d03131d2d123d13230414241d4d2d2d1d4bffa3ffd79febaff6f47b5adae7fdbb1ed6db8f5b4b8b7b073edab073ed9b0120123d304046dd42413d133d233405151d4d23dd423d433156dd152535060d0d5d23dd254d189e2d123d31243d433520306d0616) (.word 0x16d6d5d5d5d4d4d4d3d3d2d4bffa3ffd79febaff6fafb7abcedbd5e36d6b6b9ff6fafb76bcedbb5e36d6db4f5b4b8b7b073edab073ed9b1d0120301d2113189e0d2d203d30132d122304142445dd340515255d5d4d4d4d2d3d2d4bffa3ffd79febaff6f47b5adae7fdbf3edd6f2b6eb78db5b7e7db6de56db6f1b5b4b8b7b073edab073ed9b1d0120301d3112189e0d2d20123d033d13230414242d46dd423d2334051556dd25350616)) (.word 0x16d23dd26)) (.word 0x146ae)) (.word 0x156ae)) (.word 0x16d45dd46)) (.word 0x17d))) (.word 0x17d12dd17)) (.word 0x17d23dd27))) (.node 8 0
(.node 7 3
(.node 7 2
(.word 0x16d45dd4656ae46ae6d23dd265d4d3d139e131d139e312d12232445dd34252d129e121d129e213d132356dd25355d23dd254d1d129e21139e311d2d123d1323241d129e213d133d233435263645645678dd17) (.node 7 1
(.node 3 2
(.node 7 0
(.node 3 1
(.node 6 5
(.node 4 6
(.node 5 4
(.node 6 3
(.node 3 5
(.word 0x13d) (.node 5 2
(.node 5 1
(.node 3 4
(.word 0x13d) (.node 4 2
(.node 0 5
(.node 4 1
(.node 0 4
(.node 3 0
(.word 0x13d) (.node 6 2
(.word 0x21a3adf5f6f9fb5dfd9efeb8ef8b7b2b1b67dfb1ffd1fff7afccf6b6f67adb773d2ead71de36b8ff0b7b2b5e7fdedeb6cfdec6dafbedf1f7b6d9f8d85bf33dadaf9e5756baff6b67d5b5f3dad6d73fed5cfab6be7b5b5f3d6d2e2ced75feb9ffbdbd5d9fc5bda9ffd767f16cf3f7b0b51f79da9fbcad4fde36b696bcffbdbd6f0fc5bda9fbced4fde56a6ef1b5bbdbd6e8fc5bda9fbd6d4fde76a7ef2b52f78da5a9ffd79bf16bcdf7b0b6b38aedab9b016d61602d022d12) (.word 0x2dada5adf5f6f9fb5dfd9efeb8ef8b7b2b1b6befb1ffd2fff7afcaf6b6f57adb76bd2ead71de56b8ff0b8b1b5e7fdedeb6d7e2cad9f7edf1f8b6daf9585bf2bdad9f5e3756baff6757d5b3ebdad6d73fecdafab67d7b5b3ebd6d2deced75feb9ffbdbd5dafc5bda9ffdaebf16bb5f7b0b51f79da9fbcad4fde36b696bcffbdbd6f0fc5bda9fbced4dde56a7ef1b5bbdbd6e8fc5bda9fbd6d4fde76a5ef2b53f78da5a9ffd797f16bcbf7b0b6b38cedab9b1d0120601d2116))) (.word 0x14d)) (.word 0x14d)) (.word 0x15d)) (.word 0x14d))) (.word 0x15d)) (.word 0x15d))) (.word 0x16d6d5d5d6d5d4d4d3d4d5e7faebfd4fff7a97ff5b77cd8da5b7cedaebe56d75f0b8bbd47ffabbbe6cadbc3f168ebf3b679f8db3cfc2dedad6d4ffe97ff5cffdead7bced6bde56b5ef1b5aef85b5deb5d7dad67de76b3ef2b59f78dacf7c2d6e6e2d73ff7a8fff56f7cd95b747e2d1b7e76cf3f1b679f85b5dea3ffd57df3656db1f8b679fb5a2efced9e7e36cf3f0b5b7b4b6befb5dfd8fff7adcbf6b6d5fadb66fd2d71de56b8bf0b8b3b1b67dfb3dfef5b9bed6dadf5b6cefa5ae3bc6d71be1676577adf5f5c679d95b7cfd715e76b8ef2b1b6f8fb5b7c7d6dbe3e96df1f0b8b7b389ed9bab1d012d2041302d12402446dd340560152556dd531626)) (.word 0x146ae)) (.word 0x156ae)) (.word 0x16d45dd46)) (.word 0x1179e)) (.word 0x17d)) (.word 0x1289e)) (.word 0x17d))) (.word 0x17d23dd27)) (.word 0x18d))) (.word 0x18d12dd18)) (.word 0x18d23dd28))))))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma run44_0 : Covered 44 0x5555666666666 := by
  refine ⟨1536,511,374167257210744521748290663646329227368105636806657,by unfold Start; decide +kernel,?_⟩
  exact
    (fork 10 8 (by decide) (by decide)
    (fork 10 7 (by decide) (by decide)
    (fork 10 6 (by decide) (by decide)
    (fork 10 5 (by decide) (by decide)
    (fork 10 4 (by decide) (by decide)
    (fork 10 3 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 686009272484334987204723546964417704886272 374167257210744521748290663646329227368105636806657 (.word 0x1ad) (by decide +kernel))
    (fork 10 2 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 680564754613599971789309552682628179558400 374167257221633557489760694477157215368872172994561 (.word 0x1ad) (by decide +kernel))
    (fork 10 1 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 677842495678232464081602555823105322778624 374167257227078075360495709892571209087849183854593 (.word 0x1ad) (by decide +kernel))
    (fork 10 0 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 676481366210548710227749057393378241545216 374167257229800334295863217600278205947303337934849 (.word 0x1ad) (by decide +kernel))
    (fork 9 8 (by decide) (by decide)
    (fork 9 7 (by decide) (by decide)
    (fork 9 6 (by decide) (by decide)
    (fork 9 5 (by decide) (by decide)
    (fork 9 4 (by decide) (by decide)
    (fork 9 3 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675203988492460928505168667999435325702144 374167257231161463763546971454131704377030410781697 (.word 0x19d) (by decide +kernel))
    (fork 9 2 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675203323878463036047232215814464568557568 374167257231162792991542756370004608465565667836929 (.word 0x19d) (by decide +kernel))
    (fork 9 1 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675202991571464089818263989862665142927360 374167257231163457605540648827941060369130167747585 (.word 0x19d) (by decide +kernel))
    (fork 9 0 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675202825417964616703779876886782603690496 374167257231163789912539595056909286320895242028033 (.word 0x19d) (by decide +kernel))
    (fork 8 7 (by decide) (by decide)
    (fork 8 6 (by decide) (by decide)
    (fork 8 5 (by decide) (by decide)
    piece44_0_1
    (fork 8 4 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675202663483840243820210935050448475783168 374167257231163956715076175497691585828829108651521 (.word 0x145dd) (by decide +kernel))
    (fork 8 3 (by decide) (by decide)
    (fork 8 2 (by decide) (by decide)
    (fork 8 1 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675202663443275424612906441421804036685824 374167257231163957039594729156119465533489736074753 (.word 0x18d) (by decide +kernel))
    (fork 8 0 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675202663422993015009254770997856783302912 374167257231163957080159548363422806381384240743937 (.word 0x18d) (by decide +kernel))
    (fork 7 6 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675202663402869100416257856917230210514944 374167257231163957100441957967074476805331492030209 (.word 0x2953cfa7a7a7a7afa5a5ada5a7ada5a3a8bba821a3a1cff014d41405d05150216301260425267dd26701323435367dd361723dd277d01dd700d0d0d0d0d0d2d2d2d6d2d3d45dd431d3d0e7f89a6a1a0ae8a9a89309921290e8e8e8e9ea2eea1969e873fc8d350d097494d448c50545b45898b4b4b47474f4b439fe24629a86baa682a2dac26484a4da4c6c02406080a0c0fa0e2e3a3a3a3a3a1a1a1a1a1a3a7a8bba865a7a1cff234d43425d253501206d626d36304050607d7021314151617d1727374568dd6478dd7468dd5678dd57) (by decide +kernel))
    (fork 7 5 (by decide) (by decide)
    (fork 7 4 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675202663402829447654097440023921796579328 374167257231163957100600452977729233148652170528513 (.word 0x17d01dd700d0d0d0d0d0d6d23dd262d2d2d6d2d3d45dd431d3d4f7fa77fd37fe97ff7f87bdb5ada5827f6d5827f6cd89a6a1a0ae8a9a9ea69a2e9aa289309921290e8e8e8e9ea2eea1969ea7bfd3bfe9bff4bffbfc3dedad6d2c13fb6ac13fb66c8d350d097494d4f534d174d51448c50545b45898d9177518f4b575488f75894cb4757545b58549b498d9580480c1014181f41c5c8f749c7474747474343434343475b4f517750cb4f53dfe9dff4dffa5ffdfe1ef6d6b69609fdb5609fdb36469a8684ba4a6a7a9a68ba6a8a4c5a9a7a9eff4effa6ffd2ffeff0f7b6b5b4b04fedab04fed9b234245dd345d535d45526d263645dd462d5d526d62560120304050607d7021314151617d177d2737) (by decide +kernel))
    (fork 7 3 (by decide) (by decide)
    piece44_0_2
    piece44_0_3))
    (verify_ok 0x5555666666666 1536 511 44 675202663402710605405603100573909532016640 374167257231163957100679681144965863969115359692545 (.word 0x52a79f48f749df5f5b5b5b4f517750cb4b4b4f4f4b439fe4060268bba68246484ba03baa01a1a1a1a7a7a1cff31232d2d0e7f89190e96873fc48f4c8c5345090d00480c10174145494d4185898b4b5b4b5b4b4f4f439fe60268bba68ba03baa01a3a1cff013d31305d05153502601216325267dd263607177d01dd700d0d0d0d0d6d23dd266d3d3d0e7f9891a2ee9a1696873fc48c874b439fe247a6462ba2a4a6a2c3a3a1cff12316d16263601203050607d071727374567dd6467dd5645dd47) (by decide +kernel))))))
    (verify_ok 0x5555666666666 1536 511 44 675202663321580966990996418878103347003392 374167257231163957120724367570726147229295921088001 (.word 0x18d02dd0812dd18) (by decide +kernel)))
    (verify_ok 0x5555666666666 1536 511 44 675202663159321690161783055345787848359936 374167257231163957201854005985332829065805234718209 (.word 0x18d13dd1823dd28) (by decide +kernel)))))
    (verify_ok 0x5555666666666 1536 511 44 675202661861247398156823692876896584859648 374167257231163957364113360176352761765669040571905 (.node 8 5
    (.word 0x156dd) (.node 7 6
    (.word 0x178dd) (.node 7 5
    (.word 0x178dd) (.node 4 8
    (.word 0x146dd) (.node 7 4
    (.word 0x178dd) (.node 8 3
    (.node 8 2
    (.node 8 1
    (.node 8 0
    (.word 0x18d) (.node 7 3
    (.node 7 2
    (.node 7 1
    (.word 0x868686868686b54f22eeb2254f2b6ea2b689ee8b11ee932eaea69ea69e81ffcc5048c911774d05495744b7544747534b40ffe247a64847a866282ba2a4a6a7a7a5a8bba843a5a07ff124d42415d1525132345dd342d1d4d415d51425d2535456d166d263646560120304050607d07) (.word 0x5aa791775912a795b7515b5b4f517750cb4b574b57534f4f534b40ffe40286026808bba68a0242a64843a3a3aba3a9a47ba485a9a5a07ff02403245dd243401502131410d0d0d0d4d23dd242d4d2d03ff8920990e9681ffc48f4c8c5345090d00480c10174145494d4f51b750d5b74d51418588f749874747475b475757534f534f40ffe608046488bba680a4a5aba5a9a5a07ff0240325045dd43420d0d4d2d03ff811e99211ea198202e82929a9e9e96a2eea1069681ffc093509017414940c8d1b74d15b754d14058084c505443434343435757534f534f40ffe628246488bba682a4a5aba5a9a5a07ff1241325145dd43421d1d4d2d03ff891e99211ea198a0ae8a929a9e9e96a2eea10e9681ffc493509057454944c8d1774d0b47535057545097494d5140480c10141b41858747474743434343475748f7495340ffe847a866a7a07ff234d345d354501203040506d60213141516d1626364656)) (.word 0x17d12dd17)) (.word 0x17d23dd27))) (.word 0x18d01dd08)) (.word 0x18d12dd18)) (.word 0x18d23dd28))))))) (by decide +kernel)))
    (verify_ok 0x5555666666666 1536 511 44 675202659264465143589295763910900068646912 374167257231163958662821322738921328262774293284353 (.word 0x18a9e47dd8457dd8567dd68) (by decide +kernel)))))))
    (fork 9 3 (by decide) (by decide)
    (fork 9 2 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675201994650467251131357006445870051229696 374167257231164122219538541285879817834160185164801 (.word 0x19d) (by decide +kernel))
    (fork 9 1 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675201662343468304902388780494070625599488 374167257231164786833536433743816269737724685075457 (.word 0x19d) (by decide +kernel))
    (fork 9 0 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675201496189968831787904667518188086362624 374167257231165119140535379972784495689489759355905 (.word 0x19d) (by decide +kernel))
    (fork 8 7 (by decide) (by decide)
    (fork 8 6 (by decide) (by decide)
    (fork 8 5 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675201334580363012572206032509244662611968 374167257231165285294034853087268608665372294399489 (.word 0x18d02dd0812dd184d57dd5467dd4647ae4756dd754d67dd6447ae3d67dd631d379e6d36617d17374647359e3545ae4567dd567d01dd700d0d4d56dd5446ae464d5d456d465650607d07171d1d0d0d4d5d456d4650607d7051617d172778dd3778dd4757678d088d18284d57dd5467dd6447ae4756dd754d67dd6447ae2d67dd621d0d6d607d70617d17272d1d6d617d71627d2737464745ae4567dd567d02dd7012dd171d1d0d0d4d5d456d4650607d7051617d17272d1d0d6d607d70617d17627d273778dd4757678d088d188d28383d359e53369e6357dd56379e3756dd753d67dd63379e2d67dd621d0d6d607d70617d172736373d369e632d1d379e6d36617d17627d273747359e3567dd567d02dd7012dd171d1d0d0d48ae5d456d4650607d7051617d17272d1d0d6d607d70617d17627d27372d1d0d6d607d70617d17627d274757678d088d188d288d3848) (by decide +kernel))
    piece44_0_4)
    (fork 8 5 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675201333282288720567246670040353399111680 374167257231165286592109145092227971134263557899777 (.word 0x156dd) (by decide +kernel))
    (fork 7 6 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675201332633410108251603239851622746030080 374167257231165287241146252418526157666314889479681 (.word 0x178dd) (by decide +kernel))
    (fork 5 7 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675201332633330841408185114328765256695808 374167257231165287241304747429180914009635567977985 (.word 0x178dd) (by decide +kernel))
    (fork 6 5 (by decide) (by decide)
    (fork 8 4 (by decide) (by decide)
    piece44_0_5
    piece44_0_6)
    (verify_ok 0x5555666666666 1536 511 44 675201332633251613240948483508302067531776 374167257231165287241383985270185284988566977398273 (.word 0x15a9e) (by decide +kernel)))))))
    (verify_ok 0x5555666666666 1536 511 44 675201330036469358673420554542305551319040 374167257231165287890817107654796537631368810612225 (.word 0x18a9e57dd8567dd68) (by decide +kernel))))))
    (verify_ok 0x5555666666666 1536 511 44 675200000808473573757547650453770294263808 374167257231165451447534326201752721922695442220033 (.word 0x19d03dd0913dd1923dd29) (by decide +kernel))))
    (fork 9 4 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675197342352482003906914682751180366413824 374167257231166780675530111136512785536750113014785 (.word 0x145dd) (by decide +kernel))
    (fork 9 3 (by decide) (by decide)
    (fork 9 2 (by decide) (by decide)
    (fork 9 1 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675197010045483057677944151237915423277056 374167257231169439131521680968260898993879887397889 (.word 0x19d) (by decide +kernel))
    (fork 9 0 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675196843891983584563460038262032884040192 374167257231169771438520627197229124945644961678337 (.word 0x19d) (by decide +kernel))
    (fork 8 7 (by decide) (by decide)
    (fork 8 6 (by decide) (by decide)
    (fork 8 5 (by decide) (by decide)
    piece44_0_7
    piece44_0_8)
    (verify_ok 0x5555666666666 1536 511 44 675196680335266366016503854252146865209344 374167257231169938890094392316672600390418760222209 (.word 0x16a9e78dd67) (by decide +kernel)))
    (verify_ok 0x5555666666666 1536 511 44 675196677738484111448975925286150348996608 374167257231169940188802354879241166887524012934657 (.word 0x18a9e67dd86) (by decide +kernel)))))
    (verify_ok 0x5555666666666 1536 511 44 675196013124486218991039473382585849085952 374167257231170103745519573426197350897444387308545 (.word 0x19d02dd0912dd19) (by decide +kernel)))
    (verify_ok 0x5555666666666 1536 511 44 675194683896490434075166569294050592030720 374167257231170768359517465884133803082415144453121 (.word 0x19d13dd1923dd29) (by decide +kernel)))))
    (fork 9 5 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675189366984507139688059509324753689116672 374167257231172097587513405523619845506047015928833 (.word 0x156dd) (by decide +kernel))
    (fork 9 4 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675186708528515569837426541622163761266688 374167257231177414499496545206000926665766718161921 (.word 0x146dd) (by decide +kernel))
    (fork 8 7 (by decide) (by decide)
    (fork 9 3 (by decide) (by decide)
    (fork 9 2 (by decide) (by decide)
    (fork 9 1 (by decide) (by decide)
    (fork 9 0 (by decide) (by decide)
    (verify_ok 0x5555666666666 1536 511 44 675186544971798351290468052050777869386240 374167257231180072955488115037749040122896492545025 (.word 0x19d) (by decide +kernel))
    (fork 8 6 (by decide) (by decide)
    (fork 8 5 (by decide) (by decide)
    (fork 8 4 (by decide) (by decide)
    piece44_0_9
    (fork 8 3 (by decide) (by decide)
    piece44_0_10
    piece44_0_11))
    piece44_0_12)
    piece44_0_13))
    (verify_ok 0x5555666666666 1536 511 44 675186046511299931947015713123130260062208 374167257231180405262487061266717266074661566825473 (.word 0x19d01dd09) (by decide +kernel)))
    (verify_ok 0x5555666666666 1536 511 44 675185381897302039489079261219565760151552 374167257231180737569486007495685492026460992455681 (.word 0x19d12dd19) (by decide +kernel)))
    (verify_ok 0x5555666666666 1536 511 44 675184052669306254573206357131030503096320 374167257231181402183483899953621944211431749600257 (.word 0x19d23dd29) (by decide +kernel)))
    (verify_ok 0x5555666666666 1536 511 44 675184050072524000005678428165033986883584 374167257231180075552270369605276969088893008757761 (.word 0x17a9e) (by decide +kernel))))))
    (verify_ok 0x5555666666666 1536 511 44 675162782423323790751483737850572798164992 374167257231182731412747180708326394691491599500289 (.word 0x18a9e47dd9457dd5967dd69) (by decide +kernel)))
    (verify_ok 0x5555666666666 1536 511 44 675120236742864956373895558963651168698368 374167257231204009444005805831719883263952040248321 (.word 0x19d48dd4958dd5968dd6978dd79) (by decide +kernel)))))))
    (verify_ok 0x5555666666666 1536 511 44 653342165259924894712234972401999575777280 374167257232522593231230725307989813929757229727745 (.word 0x1ad04dd0a14dd1a24dd2a34dd3a) (by decide +kernel)))
    (verify_ok 0x5555666666666 1536 511 44 609786022294044771351144090787776083001344 374167257254300664714170787007420108982329129582593 (.word 0x1ad15dd1a25dd2a35dd3a45dd4a) (by decide +kernel)))
    (verify_ok 0x5555666666666 1536 511 44 522673736362284215219510369940174696087552 374167257297856807680051219777962948215707023720449 (.word 0x1ad26dd2a36dd3a46dd4a56dd5a) (by decide +kernel)))
    (verify_ok 0x5555666666666 1536 511 44 348449164496228420725806112132115965411328 374167257384969093614346458140033485176164367482881 (.word 0x1ad37dd3a47dd4a57dd5a67dd6a) (by decide +kernel)))
    (verify_ok 0x5555666666666 1536 511 44 0 374167257559193686244519084372135339500221602217985 (.word 0x1ad48dd4a58dd5a68dd6a78dd7a) (by decide +kernel)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_1_1 : Safe 0x5555566766666 1792 223 44 337601314057243704232602364981164267012096 374167257568764138198764195726698007395301469471745 :=
  (verify_ok 0x5555566766666 1792 223 44 337601314057243704232602364981164267012096 374167257568764138198764195726698007395301469471745 (.node 9 2
(.word 0x19d) (.node 9 1
(.word 0x19d) (.node 9 0
(.word 0x19d) (.node 8 7
(.node 8 6
(.node 8 5
(.node 8 4
(.word 0x18d02dd0812dd18798e46dd74498e67dd467d01dd700d0d2d248e42268e623a9e4d346d364640607d07171d1d0d0d3a9e4d346d6340607d7041617d17271d1d0d0d2d4d426d6240607d7041617d177d273747498e7d01dd700d2d248e426d26607d07171d278e6d26617d17271d0d6d607d70617d1737461d1d0d0d3a9e4d346d6340607d7041617d177d374757678d088d1828798e36dd7346dd47398e2d67dd627d01dd700d0d6d12dd611d5d34dd354d54416d162640607d0717273467dd6367dd4634dd375d398e46dd3437dd3636dd733546dd454767dd567d02dd7012dd171d1d0d0d2d398e4d43426d626d6340607d7041617d172734dd372d1d0d6d607d70617d17627d274757678d088d188d2838) (.node 8 3
(.word 0x134dd) (.node 7 6
(.node 8 2
(.node 8 1
(.node 8 0
(.word 0x18d) (.node 7 5
(.word 0x2fa753c5a251c244d1c1a1a2d1c1a1a9a7aba5a4a4669ba6a48ba25ba2a1e7f252d1d4d415d51425d25354501201240506d0661263434dd632d128e12268e6d1626462d128e1267dd26560712dd170d278e1d128e216d6162607d077d172734dd370d2d128e12268e6d6126607d077d2747) (.word 0x13a9e7d12dd17278e1d128e2167dd16260d0d0d0d0d0d6d12dd61178e5d34dd355d3d2d23255d2d34dd233d65ffa6ffc0efb6ae2d8ffe97ff03bedab8b4fbfa7bfddb1e9676de7f77c7a5bbe3ceeadedad57fea7ff5f3fbbe3d2ddf1e76f6d6077db56077db1736265a469a28482a9a7acbff4dff81df6d5c5b1ffd2ffe077db57169f7f4f7fbb63d2cedbcfeef8f4b77c79dd5bdb5aaffd4ffebe7f77c7a5bbe3cededac0efb6ac0efb62e6c4d04b48d7544b50894d51449b458980480c1014181f41c5c9cd19f758d9f7518d374ddf4ea78b44a38489a3834343574d73e6a6b9f453040506d066126342d128e12268e6d1626360712dd170d278e1d128e216d6162607d077d17270d2d128e12268e6d6126607d077d27374767dd56))) (.word 0x18d01dd08)) (.word 0x18d12dd18)) (.word 0x1698e)))) (.node 8 4
(.word 0x18d12dd188d01dd08798e46dd745d498e47dd4646dd744567dd56498e3a9e2d248e4d41421d148e4d24416d1626342d1d0d4d406d60416d61426d263612dd170d278e6d26607d077d17270d0d2d248e4d41426d2640607d077d2737460d0d3a9e46dd342d248e4d41426d26363a9e4d346d36462d3a9e4d34426d266d365640607d077d277d374757678d0818288d02dd0812dd18798e36dd7346dd475d5d398e2d2d1d3d314d41324267dd26278e1d67dd610d0d1d4d416d6140607d071726273437dd6336dd7346dd47354567dd567d01dd700d0d2d248e5d34dd354d544342268e2634dd632d248e4d34426d26462d248e1d4d416d6143426d266d465640607d07171d278e0d6d607d7062617d172734dd371d1d0d0d398e4d436d6340607d7041617d177d374757678d088d182838) (.node 8 3
(.word 0x134dd) (.node 8 2
(.node 8 1
(.node 8 0
(.node 7 6
(.node 7 5
(.node 7 4
(.node 7 3
(.word 0x17d) (.node 7 2
(.word 0x17d) (.node 7 1
(.word 0x17d) (.node 7 0
(.word 0x17d) (.node 6 5
(.word 0xb6816eb0096e8b134736b0368b131696968e8e8e86868696968eb2ffd8ffeefcf77d7a79bcac6ddf3e9e5f2b4f1f8d85bdb5bbf3ddf5ee3ff55b7bda9bbdacac6dc7feef9f55af95aacfc6deddf3ea6df2b535f8db585cdb6dfda7fe9bffbd7747adbb63d2dbd9e56deaf1b6f4f85d5bd9daedfd67ff7aee8f5b76c7a5afb3cad7d5e36be9f0b7b3b6e0edab9b6b7fa5ffef5de1eb6ed8f3b6fa795b7cbc6dbe3e175696b6ffbd7787adbb63ced7e9e56bf2f1b5f8f85a5b7076d5cddedeb7076d5cda7dfdde1f56ef0f9b4b4f7fbba3eaddd1f36ed8f4b3b4f3fada79fcad3cfe369e7f0b7b6b8b014d3420125d54305d5340506d603141516d163242526d26362d1d3a9e4d34416d16426d266d3646) (.word 0x4ea79b44b7459b40775803434345a38343574d71e6a5a5a3a7ae3ff69ffacffdac3b6ae6e2d97fe9bffbdbd75c7a59db79fdd73e96cb9f3b0b6f37adb79bcadbcde375716ebdf75dfab9bcac6ef6f5d71e9676be7f75cfa5aae7cec2dac3b6ad7cdeb6be6f2b5f378dc5cdbdb79fdadfe9eff76c7d5bd9db1ffd2fff7ade6f5b76c79db7d3cadbe5e36df1f0bab8b4fbfbbc3eaddb1e76f696efcf77d7af9bcac6ddf3ea6ff2b537f8d85adbfef5db1e76bf1f0b4b6b0edab5f37bdaf9bd6d7cde56be6f1b8b9b6b135d5351234d14524d24450120123040506d061626346d02dd6012dd16268e6d606d1626363a9e2d1d4d4112dd6142268e6d606d1626342d1d0d4d406d60416d16426d263646)))))) (.word 0x17d02dd0712dd17278e3a9e6d01dd600d0d0d168e0d0d5d34dd355d3d2d23255d2d34dd233d65ffa6ffc0efb6ae2d8ffeefcf77d7a71bcac6ddf3e9c7f2b4e3f8d85bda7dfd3dfe95ff4b3b03bedab8b6b55ffa9ffddf9eef9f57af9585bbabc6dedac0efb6ac0efb62e6c4cb48d3450905534f597fe9bff03bedab8b63ffa5ffc0efb6ae2d3efe9eff76c7a59db79fdde1e96ee8f3bab7b6b55ffa9ffddf9eefaf4e37958daf97c2dedac0efb6ac0efb62e6c4d04b48d7544b50894d514048048c10141b41858d0d3758c7434ea7974df1e6a9aa86880dac082da2cda6c8c3a3a1a1a3a1e7f0120506d6021516d1656267d077d172734dd37)) (.word 0x57575757574ea79f44b745df407741db44b7459b45e381a393534f4f597fe9bff03bedab8b63ffa5ffc0efb6ae2d3efe9eff76c7a59db79fddf1e96ef8f3bab7b6b55ffa9ffd7cfeef8f4b77c79dbdb581df6d581df6c5cd8e8098099691820a16a101090306814726896ea096a1109036830b133e838b939a33eeb1b3eea31a6e9bbe816e83896e8b93c71d4f3680eeb0068e8696968ea7dfd3dfe9bff4bffbb63dedad2ced97fec7ff77d7bbe7d9cfe3616ef4f2b7b6b03bed8bab55ffa9ffddf5eef9f573f8d85bbd3cadedac0efb6ac0efb62e6c048048f4c8c0c53505350901b41858d0df1e6c3a753c9a6882da2cda6c8c4cfa0efa2e4e6b8f3747051525354567dd56)) (.word 0x1698e)) (.word 0x18d)) (.word 0x18d)) (.word 0x18d))))) (.word 0x1798e36dd8346dd48)) (.word 0x18d37dd3847dd4867dd68))))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_1_2 : Safe 0x5555566766666 1792 223 44 337600653338102358347153204231081289580544 374167257568765965887258399986023250411484335851009 :=
  (verify_ok 0x5555566766666 1792 223 44 337600653338102358347153204231081289580544 374167257568765965887258399986023250411484335851009 (.node 8 5
(.node 8 4
(.word 0x18d01dd08798e46dd74498e67dd463d46dd4336ae363d47dd4367dd36460d0d2d249e42269e2637ae4d346d364640607d077d27374767dd56498e3d34ae432d249e426d26360d279e6d26607d07270d37ae6d36607d0737460d0d3d46dd4336ae363d4d436d36463d34ae436d366d465640607d077d374757678d08187a8e46dd744a8e67dd467d01dd700d0d3d46dd4336ae633d4d346d364640607d07171d1d0d0d3d4d436d6340607d7041617d17271d1d0d0d37ae4d346d6340607d7041617d17374767dd564a8e7d01dd700d3d34ae436d36607d07171d3d34ae436d36617d17271d37ae6d36617d1737461d1d0d0d3d4d436d6340607d7041617d177d374757678d088d182889dd38) (.node 8 3
(.word 0x1698e8d01dd084a9e67dd463a8e2d249e42269e620d1d138e316d61607d077d172767dd46360d2d249e42269e622d249e426d2646607d077d2737474a9e3a8e2d249e42279e276d26360d1d138e316d616d36607d077d1737460d3a8e2d249e426d266d4636607d077d277d3747578d0818677a9e6a9e7a8e6a8e798e1d698e6d26617d1772363746474a9e67dd463a8e298e1d0d6d607d70716d16621d0d6d607d70617d1727361d298e0d6d607d7062617d177d2737474a9e3a8e298e1d6d617d17726d26361d298e6d26617d177d2737461d3a8e298e6d2636617d177d277d374757678d088d1828) (.word 0x16a8e8d8d4a9e67dd463d34ae4336ae633d34ae4367dd36462d249e42269e622d249e421d018e016d1626467d177d2737474a9e7d01dd07178e3d34ae436d36167d0717279e3d34ae436d36262737ae2d249e426d26367d2737463d34ae4336ae363d34ae432d249e426d2636467d277d37475708188d01dd084a9e67dd46298e3d36ae6334ae3467dd46260d3d34ae4336ae633d34ae436d3646607d07270d298e1d128e216d6162607d077d177d2737474a9e298e3d34ae436d36260d3d34ae436d36607d072737ae298e6d26367d2737460d298e3d34ae436d366d4662607d077d277d3747578d08182867))) (.node 8 4
(.node 8 3
(.word 0x18d01dd08798e46dd745d498e47dd4646dd744567dd56498e3a8e2d249e421d269e4d24416d1626342d249e426d26360d178e6d16607d07170d279e6d26607d07270d2d249e426d26607d077d2737460d0d2d249e42269e623a8e4d346d364640607d077d277d374757678d08187a9e46dd745d4a9e47dd4646dd744567dd564a9e7d01dd700d0d3a8e298e4d24346d266d3640607d07171d0d6d607d70617d17271d0d6d607d70617d1737461d1d0d0d3a8e4d436d6340607d7041617d177d374757678d088d1828) (.word 0x18d8d798e46dd745d498e47dd4646dd744567dd56498e7d01dd07178e3d34ae436d36167d0717279e3d34ae436d36262737ae2d249e426d26367d2737463d46dd4336ae363d46dd432d249e426d2636463d34ae4336ae363d34ae436d3646567d277d3747576708188d01dd087a8e46dd745d4a8e47dd4646dd744567dd564a8e3d34ae431d0d148e4d42406d60416d16360d178e6d16607d07170d3d34ae436d36607d07270d37ae6d36607d0737460d0d3d46dd4336ae633d4d346d36463d34ae436d366d465640607d077d374757678d081828)) (.node 8 3
(.node 8 2
(.word 0x18d01dd087a9e6a9e7a8e6a8e798e0d698e6d26607d7072363746475d4a9e67dd463a8e298e1d138e0d3d30326d6031178e176d16620d0d1d138e3d32316d6130607d077d1727360d0d298e1d138e3d32316d616d366230607d077d177d2737473567dd564a9e3a8e298e0d6d607d70726d26360d298e6d26607d077d2737463a8e0d298e6d26607d07367d277d374757678d0818) (.node 8 1
(.node 8 0
(.node 7 6
(.node 7 5
(.word 0x2953c751c5a493c844f3ce4da4c6c5a493c843a1a4d3cba6f4f524d4542406d60416d16267d077d177d273767dd56463a8e2d249e42269e622d249e426d2646367d277d3747) (.word 0x15d5d5d5d5d4a9e67dd463a8e2d249e42269e62279e6d01dd600d1d0d2d2d1d71ffb4ffd67fe257db573716cbff4dffdedebad3d2cadbd5eb6dc8f3b6e578db72fc2eae2dd6febb7f12bedab8b55ffdeaf3bcac4aff46c4aff42e2ddf1f56ee8f5b77c7a59dcdbdb7afdaf7eef5fbd77a7d5b767c2e2dde1eb6ef8f3b57b78dbda5b1ffddf9eaf6f1b4e3f85bdb5bfd2ffeed4fab4b4e7fbdc595bbdbddebea6ff1b0b77e7a9bfc6d4dfe1676b6ffbd7f47adbbe3cedde9e56af6f1b5eaf85bddebbd3dedde1eb6fd8f3b77a795af5bc6d7abe1696257db571736d60240247a6460629a8280da0c2c486f4f267d077d172734ae3467dd46362d249e42269e622d249e421d269e4d24416d1626467d177d273747051525354567dd56)) (.word 0x1698e)) (.word 0x18d)) (.word 0x18d))) (.node 8 2
(.node 8 1
(.node 8 0
(.node 7 6
(.node 7 5
(.word 0x2953c531c7a695c86da6c4c7a695c863a6d5c1aba6f8f354d45406d6034416d16367d077d172737ae298e6d26367d273767dd5646298e3d36ae6334ae343d34ae436d3646267d277d3747) (.word 0x15d5d5d5d5d4a9e67dd463d34ae4336ae633d34ae4367dd3646298e37ae6d01dd600d1d0d2d2d1d71ffb4ffd67fe24fdb573716abff4dffdedebae3d2ced7cdeb6bc4f2b5e378daf1fc2e6e2dd77edbbf127ed9b8b65ffdeb73bcec49ff46c49ff42e2dde9f36ee4f5b77a7a595d5bdb5bfd3dff7acfbf6ecfc585bbc3d6ddf1e76ef4f2b67d78dd5bdb1ffd2fff7aef0f5b77c79dbf53cadbb5e36dd9f0bab8b67dfdebbe3eadbb3e1716ef0f5b77c79dbbd3cad9f5e36f696efcf77d7ad9fcac6ddf3ea67f2b533f8d85af9fd6efeef8f7b4b5b7fbb63deddb1e967624fdb571736d60240247a6460629a8280da0c2c686f8f36249e241d37ae4d34416d166d3646267d077d177d273747051525354567dd56)) (.word 0x16a8e)) (.word 0x18d)) (.word 0x18d)) (.word 0x18d))))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_1_3 : Safe 0x5555566766666 1792 223 44 337600652040028066342193841762190026080256 374167257568765967185332691990982612880375599351297 :=
  (verify_ok 0x5555566766666 1792 223 44 337600652040028066342193841762190026080256 374167257568765967185332691990982612880375599351297 (.node 8 4
(.word 0x146dd) (.node 8 3
(.node 7 3
(.node 2 8
(.node 7 2
(.node 8 5
(.node 8 1
(.node 8 0
(.word 0x18d) (.node 7 6
(.node 7 5
(.word 0x17d) (.node 7 4
(.word 0x17d) (.node 7 1
(.word 0x17d) (.node 7 0
(.word 0x17d) (.node 0 6
(.word 0x21a1a1a1a953c1a9aba7a7a271c5a2462464a5a5a251c247a62643a271c7a6462ba2a4a6aa8493c483a271c3a5a246462da2c4c695c683a271c7a4662da2c6c3a3a3a271c9a5ae7bf73bfb1ffef54ffeeccfab6b5d77ada8ffd2d47fe36a3ff0b9b3b2b6bdfb4ffef52ffe21ffb5676be4f5b4bbfa5a5dfc6d2efe16d656b77f59ffdea5efd2c43ff4ad2f7e36bcdf0b6b5d77ad9db3876d5cdc5b6bfd3dff7aef5f7f27c595b3efdbe5f16ccff2b1b7787adb3e7cedde3e1756d69bffbd77afcc67ec595b3efdbe5f16c9ff2b1b7787adb3e7cedde3e1756cfbfbd7787d5b7cbc6e2dde1eb6cf9f3b57af95bbc7c2dad2ddf3eef3f5d7fb387ed5ab3fdad53fe967636baffbd7f479dafcbc6d7cbe16d77aef0f6b98cfd3b5f978dacdfc2d2d9c3b6ad75deb716baff77afbf93e2e633f4ed9c3f46ead5ebed6af5f4b2b9b7b125d525d35453231249e4241516d1634ae346d266d3656014620304050) (.word 0x10d)))))) (.word 0x17a9e46dd74))) (.word 0x18d01dd08)) (.node 8 1
(.node 8 0
(.node 7 6
(.node 7 5
(.word 0x17d) (.node 7 4
(.word 0x17d) (.node 7 1
(.word 0x17d) (.node 7 0
(.word 0x17d) (.node 6 4
(.node 6 5
(.node 6 3
(.word 0x23a3a3a1a1a1aba3a47bf01543d533040506d603141516d16) (.node 4 3
(.word 0x134ae) (.node 6 2
(.word 0x23a3a3a1a1a1aba3a277f01452d522040506d602141516d16) (.node 4 2
(.word 0x1249e) (.node 4 5
(.node 4 1
(.node 4 0
(.node 6 1
(.node 6 0
(.word 0x16d) (.node 0 5
(.node 0 3
(.node 0 2
(.node 1 0
(.node 5 3
(.word 0x4b574b5b5fed3ff4dffdebbdbe633f62cadde1eb6cf8f3b77978db3e7c2eaded2daf7ec7ffbd4bffbbb3eaced2efeb6977f4b4bbf8da5dfc2e2cad3dff7aef0f5b67c79dabdbcadde5e36cf9f0b4bbd7787adbbc3d2ddf1e76eecf2b77978db3e7c2eadedad75feb3ffbd57bfae5fe2c2dde1eb6eb8f3b57b795bbcbc6ded2d6eff7aaf7f5e3fc585bbc3d6dde1e96eecf2b77978dbddea9ffd79df1636ee8f7b7747adbbe3d2ddd9e56e79f0b3b6b73dfb9dfddd9e7656efcf77cfbab7cac2dde5e36f621fdb175736247a62a2643a5a277f123d32315d1525) (.word 0x574f574f5b5fed3ff4dffdeb3efdb37f1616ef0f5b67d79dbad3cadde5e3756f696d7bf63ffdea5ffddd9f5676977f5b4bbfa5a5dfc6d2efe1716569effbd7787adb3ebced5e9e56ef2f1b57af85a5deb3efdb97f1616ef0f5b7787a5bbb3ceddc9e56ef2f1bab7b6b5d7facffef5df5f319fb1676ef0f5b57a795bbcbc6d5ebe16f696b77fbd7787adbbc3d2dde9e56ef2f1b57af85bda9ffef52f7e96bcef1b4bdf85c5bbb3deddd9eb6eecf2b3b6b73dfb9dfddd9e7656efcf779fbab7cedd6be5616ef2f1b7b10fed8bab9b2d1231512325)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d)) (.word 0x10d))) (.word 0x16d01dd60)) (.word 0x14d)) (.word 0x14d)) (.word 0x14d)))))) (.word 0x15d5d5d5d6d6d4d4d3d2d128e1d1012133d01dd30138e0d2d20123d0313230414249e2406166d01dd600d028e2d212d32206d06162634ae346d01dd600d038e3d313d23306d06161d0d3d306d60316d16263605152535)) (.word 0x14a9e)))))) (.word 0x17a9e46dd74)) (.word 0x18d)) (.word 0x18d))) (.word 0x1298e)) (.word 0x1798e)) (.word 0x13a8e)) (.word 0x17a8e))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_1_4 : Safe 0x5555566766666 1792 223 44 337598327189268229755028073069037267976192 374167257568768292036251023588803137916849035953665 :=
  (verify_ok 0x5555566766666 1792 223 44 337598327189268229755028073069037267976192 374167257568768292036251023588803137916849035953665 (.node 8 5
(.node 8 4
(.word 0x189dd) (.node 8 3
(.word 0x189dd) (.node 8 2
(.node 8 1
(.word 0x29a695c68cfba8c8f5c7a695c86cfba6c8c1a1a1a1a1a1ada25bac2331cba367f151b3f9289368b131a6eb19bd70cc72eaeaea6896e8a1eb2ffd57fe05fdb5736c7ff53ff817f6d5cdb3f7d9f7ebc6f2b1b77cfaf9bcad7cde3736f6d69bff4bffb7e7d7cde56be6f1b7b6b02fedab02fed9b8b132d234d14241525352d2d1d3d65ffaaffc0bfb6ae6d8ffea7ff02fedab9b67efb3efd78de5636ef9f5f3795af9bc6e6dedad37fe97ff6fcfaf9bcad7cde36f6d605fdb5605fdb371626baa6a2469a28a49a488a2468dac2da4cda6c8c02406080a0c0fa0efa2efa4e6e8ecfbaacfa9a695c688d5c1a1a331c1a6d5c1a9a7aba5a4a4669ba6a48ba25ba2a3a7f252d1d4d415d51425d2535450134201240506d066d166d2663464d34ae3467dd46560712dd170d4d34ae3446ae6d3646607d072734dd370d47ae3d34ae436d3646607d077d3747578d08) (.word 0x18d4d34ae3467dd4647ae3d34ae4367dd3646298e1d129e210d028e206d0616267d077d177d273747298e7d078e4d34ae346d460607179e4d34ae346d461617264d34ae3446ae1d129e216d166d2663467d172734dd3747ae298e3d34ae436d3626467d277d37475708)) (.word 0x18d12dd18)))) (.node 8 4
(.node 8 3
(.node 8 2
(.node 8 1
(.word 0x18d) (.node 8 0
(.word 0x18d) (.node 7 5
(.word 0x2531cfa3a253c421a2d3c1a1aba7a5a464a5a69ba46491c5a46482e7f2535012012506d061634dd631d129e216d1646070d179e6d16607d071767dd56260d6d169e611d129e216d162634dd631d129e216d616d26461d129e216d616d2656607d077d172734dd370d298e1d129e216d6162607d077d177d2747) (.word 0x57575757574a6399f7499b45a7858744a78859f745898343435b534f474c4d3748c509238b4c890585e78b449b58498048181f41c5c9d9f758d9f7518d374dca639f4ea38744a788434f4f4b4b4757cfeb6ff577fdeb763dadb71eb69bdf2b4ddf8da667c2e2deced5efeabff53ffb763dedaced67fe97ffbd439fd2b439fd1b9b6fc7adb763cedbb3e16d77adf9f439fd9b6b6dc7adb6e7ced37be569bbf1b6dcf85bdc5a5b4ffd8fff7b7ad6ef2b1b6fc7adb743d2dbb1e76dd9f0b8b6b6defb6efddcde5636df9f773795bb9bc6dadedcdfee3ffbd73d7adbbe3cedfa9e56ef2f1b778f85b5a5baefddcded6ee6f2b7b439ed8b9bab01201230314d41238e324d42406d0616341d129e216d1636070d179e6d16607d071767dd46260d0d3a8e1d169e6d62614d14341d129e216d616d263640607d077d17270d298e1d129e216d6162607d077d177d273747051525354567dd56)))) (.node 8 1
(.word 0x112dd) (.node 8 0
(.node 7 5
(.word 0x17d078e2d129e12269e6d6126060712dd17279e0d0d0d6d169e0d038e0d5d34dd355d3d2d23255d2d34dd233d55ffa6ffc0efb66e2d4ffe97ff03bed9b8b57bfabbfdbb1e9676be7f6fc7a5b7e3cee2dedad97fec7ff6fcfbb9bcaddc5e36f6d6077db36077db1756265a469a28482a9a7aaf7f577faaffd4ffedd8f7b6b4b3b65ffb1ffdbf3eee4f2b77378dbdb581df6cdd5a6ffd2ffebe7f6fc7a5b7e3cededac0efb6ac0efb66e2c4d04b48d7544b50894d51404d0804984c101401a3818d3758c744a7885b45918744a7885b4595899f41df45c9cd374dc3434340e3974b73e6a5b9f4534304050068e062d129e12269e6d1626362d129e12269e6d1626462d129e12269e6d6126567d077d277d3747) (.word 0x15d5d5d5d5d3a8e7d12dd17279e1d129e2167dd16260d0d6d6d0d0d4d12dd143d57bfabbfd57fea7ff6ec7bdb5a59db2ffd8ffeef6f773fb767d2c2ddd5e76f6d6273db37569bff4bffaf9fef5bf1eb6ef4f2b6ed78da5deb7e3d6d3bbe96ddcf2b77578d9daf1fc2dedac4e7b6ac4e7b66e2cb448c53504b4c89004818498c1001a3819f41c5c9cd19f758d9f7518d374ddf4ea38b44a78489a781e38b73e08da0cc24c685a253c244d3cda2c4c6c0e25ba2e4f3c1a1ada2d3c1a071c7a3aaf7f577faaffd4ffedd8f7b6b4b3b65ffb1ffdbf3eee6f2b77378dbdb581df6cdd5a6ffd2ffebe7f6fcfa6f7cad3b7e3696dd8f3b7b6b03bedab03bed9b8b01312d234d414d24342012613040068e061d129e216d16361d129e216d1646267d077d17270d0d038e1d3d134d41343040068e0634dd362d129e12269e6d1626467d077d177d273747051525354567dd56)) (.word 0x18d)))) (.node 8 2
(.node 8 1
(.node 8 0
(.word 0x18d) (.node 7 5
(.word 0x2951cfa7a695c861a1a1a6d5cba9a25ba28491c9a28482a4f9f45343040506d066d26360712dd170d3d34ae436d36607d07270d37ae6d36607d073767dd56460d3d34ae4336ae633d34ae436d3646607d077d3747) (.word 0x575757575752a399f7518f4d2b90cdab98cf4d2b90d9f74d9183434343434deb9b44b758474b5d77ee3ff65ffaaffef5fa9e96eecf3bab5f37adaf1bc6d78fe1736f656dbbf69ffa6ffef489ff52c89ff4eead7cdeb6bc6f1b5e3f85bd95acffef6f5775e9676be6f5b5e2795af1bc6d78fe16f644fdb573716e6ff5b7fdedeb1bfcac6c89fb66dbf1eb6dd8f3b6ecf85d5c5af9fd5dfedd8f8b3b6fcfb3f7c89ff62cad9f7edbaf8b7737958dbbe3e6eaded9fbecfbf4bbf958db7e7d2efe56977f1b8b5bbfbbe3eaddf1ef6ef8f3b9b4b6b123d32316d16264d144d24344d12dd14248e4d14242d3d234d24346d263637ae4d346d364601203040607d077d177d273747051525354567dd56))) (.word 0x18d5d4a8e67dd463d34ae4336ae633d34ae4367dd3646298e37ae1d129e210d048e4d42406d0616341d129e216d16361d129e216d1646267d077d177d2737474567dd564a8e298e3d34ae436d36263d34ae431d129e216d166d26367d172737ae298e6d26367d273746298e3d34ae4336ae633d34ae436d3646267d277d37475708)) (.word 0x18d12dd18))) (.node 8 3
(.word 0x134dd) (.node 8 2
(.node 8 1
(.node 8 0
(.node 7 5
(.word 0x5f41e3934d2b8d11ab9b4d918181c4b745d34d2b8d11ab834663834357474fe2a3a7f25012012506d066d1663464d34ae3467dd46567d077d172734dd3747ae3d34ae430d0d0d198e0d36ae0d5d5d5d4d12dd143d65ffaaffc0bfb6ae6d8ffea7ff02fedab9b67efb3efd78de5636efcf77cfaf97cac2ddd5e3736f6d69bff4bffb7e7d7cde56be6f1b7b6b02fedab02fed9b8b132d234d14241525352d2d1d3d65ffaaffc0bfb6ae6d8ffea7ff02fedab9b67efb3efd78de5636efcf77cfaf97cac2d7cde3736f6d69bff4bffb7e7d7cde56be6f1b7b6b02fedab02fed9b8b135d5351234d14524d2445013420123040506d066d166d26363d34ae436d3656467d077d177d277d3747) (.word 0x15d5d5d5d5d4d34ae3467dd4647ae3d34ae4367dd36466d12dd166d198e068e1b3f81090306814726896ea096a1109036830b131a6eb19bd736834703096eb0868e8696968eb3f7d9f7ecbff63ffaf1bdedacac6d57fea7ff77e7af1bc6d78fe16f6d605fdb57369bff4bffb7e7d7cfe977f4b4eef9d95af1bc6dedac0bfb6ac0bfb66e2c048048f4c8c0c53505350901b419b45898d0343466383435344b7450f59fbecfbf65ffb1ffd78def6d65636abff53ffbbf3ddf3ebd5f2b0b77578dbdb5893f6d5cda6ffd2ffedf9fbd6fa7adbbd3d2d79de76577adeaf5b5eb7a5bbabced3afe5636dd9f0b7b6b127edab127ed9b8b132d234d14242d3d234d243401201230406d066d166d2636467d077d177d273747051525354567dd56)) (.word 0x18d)) (.word 0x18d)) (.word 0x18d))))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_1_5 : Safe 0x5555566766666 1792 223 44 337598325891193937750068710600146004475904 374167257568768293334325315593762500385740299453953 :=
  (verify_ok 0x5555566766666 1792 223 44 337598325891193937750068710600146004475904 374167257568768293334325315593762500385740299453953 (.node 8 5
(.node 8 4
(.node 8 3
(.node 8 2
(.word 0x2531cf51c69bae61a1a1a1a1a751c1adada2d3cbababa7ae7bf737fb1ffef54ffe48ffb56d6bb4f5b51ff9da8ffc6d47fe17369656d7bf69ffdea5ffdba9f5696be6f5b4b7f9da5bfc6d2dfe16d656b6ff59ffdebfc3d6d4f7e7648ffa56a7bf1b5eaf85b5a5a9c76d5cdc5bb9fd5eff7adbdf7da7cd95b3efdde5f36cd7f2b1b67cfb5b6e3d6db73e175696aeffbd6defd627ecd95b3efddd5f36ccff2b1b67cfb5b6e3d6db73e1756cfbfbd6dc7d5baebc6e6d9f3ed6db8f5b4def95b6e7c2d2cedbf3edbbf5f3fa9c7ed5a75fd2d39fe76d636be7fbd7f87b5aeebc6d7abe16977b589fad6db8f4b5dd78dacbfc2ced4e3b6ad7cdeb736be7f6defbed3e6eb13f5ad4e3f46ead37be969bdf3b2b8b7b132d234d14514d2435452d5212162636ae361d169e6d62614d14466d169e611d129e216d162636ae361d4d416d614656013420304050607d077d177d37477a8e7d377d4757278d088d18) (.word 0x1798e12dd81)) (.node 7 4
(.node 8 2
(.node 8 1
(.word 0x2f31c25bae21a1a1a1a331c1a1a7a695c866d5cc67a695c866d5cbababa7ae7bf737fb1ffd4fff7a24ffad6fb4f5b61ff9db0ffc6ead5abe17369656d7bf69ffa5ffef5fc9eb644ffa96c6ff3b637f8dd5a757c2dacad6dfeb3ffbd7f87ada9efced7a9e56bd6f1b5eaf85b5a599376d5cdc5bbe7d9fbf7abb7f7da7d5a5abbfddd9f56addf4b3b573fb5ae9bd6d74fe173656cfbfbd5dbf9937ed5a5abbfddd5f56adbf4b3b573fb5ae9bd6d74fe17377a9bff7577d59dae9be6d5cfed6ba6f5b4dbfa5ae9fc2cac6d7cfebaff6fcf9937ecda777cad3b7e36d676df9fbd7f27b5b6f3cedbabe16577a64dfad6dbaf3b5d3795b4efc2c6cc9bb66dbf1eb756df9f5dbfbed3eaf343f5acc9bf4ee6d36fe569b7f1b4b8b7b132d234d14514d2425354d54346d166d2636463d34ae4336ae633d34ae436d364656012012304050607d077d1727798e7d177d2737798e7d177d27578d08) (.word 0x1298e3d34ae4336ae633d34ae431d129e21169e611d129e216d162636467d177d3727)) (.word 0x18d12dd18)) (.word 0x14a8e))) (.word 0x17a8e34dd83)) (.node 8 4
(.node 8 3
(.node 8 2
(.node 8 1
(.word 0x17a8e34dd733a8e798e12dd710d0d198e0d5d5d6d169e612d62254d64456d169e165d3d138e132d234d14452d522636ae365d3d138e132d234d14254d546d364656201240607d077d172734798e7d177d2737477a8e34dd73798e7d177d2747578d08) (.word 0x634a639ea38d375ccea397575757575b5b5b45a78f4f40e38757cfeb6ff577fdea6ffd75df3636dd9f6b6dc7adb6f3cadb73e1716f676b3ff53ffa5ffef57e9eb6ef4f2b53df8dcdb767cedbb3e1716d6af7fbd4dffaedbe6c6dbb3ed6db8f5b6de795b6e7c2e2ef537feebaf9b1b6dcfc5b767dadb73eb6dbcf2b6dcf859dbda5b5efda7ff7aee4f5b77a7a5b1bbceddcde36c6ff0b6b2b6defb6efddcde5636df9f773795bb9bc6dadeddddeee7f735f9d85b9efdde9ef6eb4f2b4b266ed8b9bab012d204d144030132d322d421206162636ae361d169e0d4d406d6062614d144605152535456d169e161d129e210d169e0d5d028e2d234d24452d522012406d06162636ae361d129e21169e611d129e216d16264656347d077d177d37477a8e7d377d47572708)) (.word 0x18d12dd18)) (.word 0x31b1b1a951cf31c25bae2331cbababababa7a695c866d5cc67a695c866d5c1a1a3a5a3ad7bf69ffb1ffd2fff7adf4f5b77a7a5b1bfceead78fe36bc7f0b8b6b2b5b7facffef5de1eb6ef8f3b77a795a9ebc6d4f7e16d696e7bf737fbad3d2cad1e3b62eae6ddf9eefafbd4dffbabbeaced74ff36bc7f6b5d3fadaedbd2cac6d9fbecfbf5d3f958dbbe7d70fe56b87f1b9b0b5d7fb7e7ef5b69eb6dbcf3b2bbd6dd7adb6ebcedb6de56368f1db36dd9f0bab6fcfaf1fe6d78fe56bc7f1b6b6fcfaedbe6d76de56bb6f1b4b8b7b01203d32316d616d2630604d044d144d2434364605152535453d34ae4336ae633d34ae430d36ae048e4d414d2434406d06364656127d077d1727798e7d177d2737798e7d177d275747081828)) (.word 0x18d34dd38))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_1_6 : Safe 0x5555566766666 1792 223 44 337598323943448790508838968166200819843072 374167257568768295931107570161290429351736815666689 :=
  (verify_ok 0x5555566766666 1792 223 44 337598323943448790508838968166200819843072 374167257568768295931107570161290429351736815666689 (.node 8 4
(.node 3 8
(.node 4 3
(.node 8 2
(.node 1 8
(.node 8 0
(.word 0x18d) (.node 2 1
(.node 7 5
(.node 7 4
(.node 7 3
(.word 0x10d0d0d0d0d0d6d6d5d5d4d1d41512d422534dd355d12dd153d138e132d23252d3d235d25354d144d2445162634dd366d12dd16269e6d16262d3d236d62364d24466d12dd16269e6d162634dd362d1d4d415d516d61524d246d2646560120304050607d077d177d27) (.node 6 4
(.node 7 2
(.word 0x10d0d279e1d138e0d2d0232314d416d616240607d077d17) (.node 7 1
(.word 0x112dd) (.node 7 0
(.node 6 5
(.word 0x16d3d3d3d5d12dd151d5d2d1d5d7facffd37ff7aef9f6fc7c59dabdfd7e9f16a9ff3b2b7787adabcfc6dde3e1736f696b6ff4bffdebbe7dbf1f1676af7f5fa7c5a97fcecadde1eb6af3f1b778f85cda5abdfddf3ecedf2b46df8d9daf9fdbf3eef0f9b5fa795afcbc6d2dbf1e7716f6d6df9f67efb4ffef5b79e96dbcf3b6d6f85bddebb97dedaf9e96d7cf3b6b6f85b5b4fbd6e2cada7feee7fbd6dd7adae9fcae2d9b7e96cdbf3b64df85bdbb9fef5af5eb6b67f2b8b66dfbdb36fd2d9b7e76c5bf0b6b1b77cfbbd7dddbe21ffa967656ef3fbd76d7bdbb6bdada7deb6edaf4b66df859dbb9fc43ff52d65fe76563621fdb17375602409a809a48a0821a5a3a2e7f01204d414d24405d0515250313232d1d12dd514d14421d0d4d405d50415d1525352d0d4d405d50524d24450667dd1667dd2667dd36) (.word 0x2da25ba2c4d3c1a1aba25ba2a7a271c265a464a409a829aa880da0c2c4cdabababa5a9a3a5a3abe7f5dbfabdfef5bf3eef1f9b7b6fc7ada57fcad2bfe3695ff0b8b6b4b5d7facffd37feef9f4d1fd8b56ef95ab6fc6e6ded2d5dfeef9f4aff95a57fc6d2d6dfedf9f4d1fd9b7b4affa5a57fcad2bfe3716d676ef9f77afb3f7ef5dd9ef6eecf6b7767adbb97c2e6da7de967656ef3f67dfdebbabdeddd5ed6eeaf5b771f85cdb4fbd2ceddcfed3ff5977cdbabbdedcdded676d3ef4b2b1b69ffb7e7ef5b79e76db5f0b2bbd6dd79dae9fcadb67e1636df8f5b7b6fcfdebb97ded2bfe76d5df0b2bbd771fbda57fcedabde56d5bf0b1b6fc7adb5b7e7da7de56d3ef1b4b4d1ed9b8bab01203d30314012dd4132248e0d2d204d40234d14240515255d12dd151d2d0d3d30234d404d24410d0d2d3d234d4230405d051525352d1d0d4d405d50514d14524d24450612dd16269e6d162636)) (.word 0x17d)))) (.word 0x147ae))) (.node 7 3
(.word 0x134dd) (.node 7 2
(.node 7 1
(.word 0x10d0d0d0d0d0d6d6d4d1d41612d422634dd3646ae5d5d4d1d41512d422534dd355d12dd153d138e132d23252d3d235d25354d144d24456d2636466d12dd164d3d2d235d35542d422667dd3667dd46560120304050607d07) (.node 7 0
(.node 6 2
(.node 6 5
(.word 0xb6a69e96919a6ea9921e9ea69ea6868eb6efda7fe9bffbd67efb7d3e2d2ddcfebe6f8b64ffa58dbb93d6d9dbe76ee5f0bab7b2b6bdfa5ffef59fbedf4f8b4b773faf9be2d8bfe9636ee4f5b676f9dbb97c2eacad9fbecfbf573f958db7e7d7cfeee4fab6fa7a5b7b3cecad7cde3716f6d6be7f57bfacffef576de56bb6f1b5d9f85bddebbc7ded6ede56b76f1b5b9f85b5acfbd6e2d2d67feef9fbd5d77adb6e7d2e2d59fe56acff1b547f85bdbbe7ef56ddeb6d79f4b8b567fbdab3fcad59fe36a4ff0b6b3b77cfbbd7dddbe237fa967656ef3fbd7677bdbb3bdada75eb6d3bf4b69df859dbb9fc46ff52dd9de765636237db17573602baa2a05a042860805a84265aa4461a1a4f9f30405d5035450667dd1667dd3667dd46) (.word 0x5b5b53574d374d4b54890f4f57534750544b5084cb5488d753534f4f4b5debeee7f57bfdeb3efdde5f36f6d3ff59f7cdb35fdecad8f7ed6d3af5b69df85d5a58dbbb7d5dff7acfbf7757cdbdb4ffd67df36ccff7b2b63dfb5b4ebd6da77e175636cfdf67dfa4ffcac6ddf3eb3ff69d7d5baebdedcf5ed636b3ef2b9b4b3b59ffa6ffd7cff7abb6f2b5db78daed7c2d2ef5b73e96baef2b5d778daeb7c2ced7cdeb736f6be7f6fcfdebbc7ded6edeb73695ff2b4aff8da55fc2d2dbf3f7aee9f7b5b77adcda57fd2d2bfe5695ff1b4a7f859db5b7e7db7bf7aee5f7b7727adb57bd2dabde76ee5f0b6b2b6ddfb5efcb17f5edada7fe58bfaf6d5ef6b2b1b2c5ed9bab8b1d012030134034dd23143d138e0d2d204d4014132d3224050d4d148e1d13412d42205d05150d2d205d50253545061634dd3646ae0d0d5d34dd351d138e314d14452d232d5220406d066d163646)) (.word 0x1279e)) (.word 0x17d))) (.word 0x17d12dd17)))) (.node 6 5
(.word 0x167dd) (.node 7 4
(.node 7 3
(.node 7 2
(.word 0x10d0d0d0d279e0d5d6d5d5d1d6fcfb6f7d9fbf7abe7f6ee7d5bdad9bd6d2efe9696ff3b5b3f85c5b595b6efda7fe9bff773f923fec5b35fd2d99fe7756f656cfbf773fa5dfd2d2dfe7656d7bf5f3f923fed5bda5dfd2d2dfe76b67f2b8b6b1b5bbfadbfd67feef8f6b4b3b57bfabbfddf3eedcf2b5dd78da59daf9fef5df1ed6bbcf2b5dd78dacdfc2d2ef5df1ed6db8f4b5de795aeebc6d65fe1676be6f5b8b7b773fbbe7ef59bbef6ed5f0b2bbd7797bdacdfcadce7e1636ef8f6b4b77cfdeb377deddb9e96ecdf0b2bbd7757bdb4efd2d65fe56e6bf0b1b77c7b59dbbe7ddcde56ee6f1b5b247ed8bab9b013d313d234d41534d24516134dd634d64452d522062304050607d077d17) (.node 7 1
(.word 0x112dd) (.node 7 0
(.node 6 4
(.word 0x16d12dd16269e0d0d5d5d5d0d2d1d5f3faddfd5eff7adf9f5eb7cdb5b6e3d6d37be569bbf1b6dcf85c5bda5adbfd67fe97ff77cfa4cfec5ab77cad5b7e3736d696aeff77cfa6f7cad377e3696baff6fcfa4cfecdb5b6e7d2d37be569bbf1b8b7b3b6defb6efda7feee6f7b2b1b67efb3efddcfeed6f4b6b779d958db7e7ef5dcdef6d7cf4b6be79db4f7c2caef5dcdef6d7af4b6bd79dad9bcada77e1636df8f5b8b6b77cfbb9fef55afed6ed5f0b4bbd7767b5b4f7d2dd5be1676ee6f7b2b773fdeab5fdaddade56ed3f0b4bbd7757b5b4efd2d65fe56eabf0b3b7737bd8dbb9fddf1e96ef8f3b5b499ed8b9bab01203d313d234d414d42305152354d5440506d0616265d34dd352d0d3d30234d404d244567dd2636) (.word 0x2dadaba69ba6ababa7a25ba26471c1a5a407a602646491c5a649a28482a4aba25ba2a3a69ba62291c1a7a60269a0828491c5a469a28481a1a5a3a13ff01203d313d234d414d4230405d0515253545162634dd36)) (.word 0x17d)))) (.word 0x147ae7d12dd17279e5d3d138e0d2d204d4014132d32251d138e0d2d02324d40314d144567dd16260d5d0d6d12dd612d6220524d54407d07172767dd3646)) (.word 0x17d7d6d6d5d12dd154d148e1d31142d4225162667dd3667dd46172734dd37)))) (.word 0x1198e))) (.word 0x1298e)) (.word 0x18d12dd18)) (.word 0x13a8e)) (.word 0x14a8e)) (.word 0x18d34dd38)) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_1_7 : Safe 0x5555566766666 1792 223 44 337598323294411683182540781634149488263168 374167257568768296580144677487588615883788147246593 :=
  (verify_ok 0x5555566766666 1792 223 44 337598323294411683182540781634149488263168 374167257568768296580144677487588615883788147246593 (.node 8 4
(.node 8 3
(.node 8 2
(.node 8 1
(.node 8 0
(.node 4 3
(.node 2 1
(.node 7 5
(.node 7 4
(.node 7 3
(.node 7 2
(.word 0x17d) (.node 7 1
(.word 0x17d) (.node 7 0
(.word 0x17d) (.node 6 5
(.word 0x2da25ba2c4d3c1a1a1a1a1ababa9a3a82a25a844a69ba6aba25ba2a7aefcf77d7bbdbdddde91ff4b3b2b1b773fabbfddf3ecfbf7657cd8db4f7caeaced9fbecfbf48ff958dbbe7d5ebe56b37f1b9b4b0b5f3faddfef5bf3eef0f9b6b4dffacdfe6dbb5ed6369b9f5b4def95b6e7c2ded2d67ff7a9bff5e77cd8da6e7d6db73e969bdf2b6dcf85bda5ffdbf3ebcef2b6ed78dbdad3fe6dacedbf3edbdfbd7727bdb5b4f7d6da7be96d3df3b69ef8595b4ffef5bb5e96ddaf3b773795ad9fc2dadb37ef6d3bf5b1b266ed9bab8b132d235d15252d3d235d25354d144d244501203040506d06162634dd365d2d4d048e1d3d31304012dd14321d0d248e3d32304d40314d1424155d12dd151d2d0d3d30234d404d24410d0d2d3d234d4230405d051525352d1d0d4d405d50514d14524d244512dd16269e6d162646) (.word 0xb6b6ae9a6e9aaeaea682471e896e8991c716901e89918182096e8a124726a01699268a120a92ae896e8a9681470e9a6e898a470e89a6820a00811a6e9192471691a6a0268a120686968e84ffc0480f4c4f48d35053508c10174145494d5145898d374d9b44b74589a78343575757434b475bf3edbdf67efdeaf9fddc9f56f6b67f5b4abfa5a57fced6cfe1716d656dbbf67dfdeaf9fddc5f56f6b67f5b4abfa5a57fced6cfe1716d69bff5f3fa55fd2d2bfe76d6d3ff6737bdbb9bdaeacac6d7cfebaff5b7fbba3dedaceddddeee7f77cfbab7cadd57e3676164cddb1756efcf77d7ad5fcac6ddf3eb57f2b5abf8d85acffef5de1eb6ef8f3b7b266edab5abfb5ad5fcad6afe36b57f0b8b4b9b01203d313d234d414d42305152354d5440506d0616265d34dd352d0d3d30234d404d2445269e6d16263646))))) (.node 6 4
(.node 7 2
(.word 0x93cf36aeaeae9e8693e7d00b408c140b4c894d4743434745cfe0240a09a80a29a288a0c1aba1a5a04a49aa880da0c2c1aba1a5a04a49aa880da0c6c1a1a1a3a3a1aba3abe7f5d7fadbfd5dfedf9f77c7cdb773cae2ddd5e36f6d676b3ff4dffdeabdfd7adf1636ef0f5b77c79dbbd3cad5ebe1736f6af7f77e7b1efc6d8f3e167697ffbd5abf95af5bc6e6dbf3eef0f9b77a795af5bc6dedaf3eb6d79f3b6bcf85c5b5a5b6efda7ff7acfdf6ee7c59dbb93d6dde9e96ee6f1b67af85bd95b5efef59fbeddcf8b3b7727adbbd3d2ddcde36cf5f0b2b6fcfbb93caddcde36f6d6efcf77cfbbd7d45fe765616efaf773fb0efd2ddd5e7616ee6f2b1b10fed8b9bab013d23532d522031514d414d24304d5440506d066d166d3656267d077d17) (.node 7 1
(.word 0x112dd) (.node 7 0
(.node 6 5
(.node 6 3
(.word 0x167dd) (.node 6 2
(.word 0x167dd) (.node 6 1
(.word 0x167dd) (.node 6 0
(.node 5 4
(.word 0x25a3a5a3a2e7f0120514d14524d24) (.word 0xae9eae9eae9ea696869020096e8a0eaebfd67fe9bffbd77cfb767e2cedde1eb6af4f2b57b78dbbc7c2e6ded2d6dfe97ffbd77cfb767e2cedde1eb6af4f2b57b78dbbc7c2e6d2d5efeefcf675f8db367c2ced7cfedd9f4b4ecf9dc5bdb5b3f7d9f7ed3ff7737bdbb9bdacac6ddf9eef3f775fb8fbd2ceddcde5636ef9f77afa8bfcecaddc7e361736d3ffbdbd7737958db767d2dbb3e76d99f0b7bbdbd7737958db767dedbb3e96dd9f3b6acf85b5b7e7da7de56d3ef1b5b10fed9b8bab012d204d404d14240350131523255d12dd151d5d2d1d2d1d57bfabbfddf9eefaf48f7958dbbe7d23fe5691ff1b0b4b3b67efb3efda7feee7f65f7a5babbcededdcfec7ef4b73779db5958da7876cdd5a6ffd2ffedf9f5f3fa7d7d2d3dbe76569d3f1b7b6b4f0edab4f0ed9b8b01203d3031234d404d2450412d4d048e1d3d31304012dd14321d0d248e3d32304d40314d14245d05152535)) (.word 0x16d))))) (.word 0xb6896e8b134f2eaeaea682471e896e8991c716901e89918182096e8a124726a01699268a120a929a868686ae896e8a8b9fc94048141341115b4185899b574b48e38f4c0f44cc8749238f48d3500c5345090d4b474b47434b4755efeaeff77e7bbebd27fe5636ef9f49ff95a4ffc6c2d2ced9fbecfbf773fb0fbd2da7de7656369e1db37569bff4bffaf9fdbf3e9f5f2b4f9f8da5b7e7d3bbe569dbf1b3b7b6b4f0edab4f0ed9b8b015d3520503d3031234d40514d14524d24450612dd16269e6d162636)) (.word 0x17d)))) (.word 0x147ae))) (.node 7 3
(.word 0x134dd) (.node 7 2
(.node 7 1
(.node 7 0
(.word 0x17d) (.node 6 5
(.word 0x16d12dd164d5d34dd352d52243d3d5d4d1d41512d42132d52234d3d2d028e1d01201334dd2314248e0d4d40142d022d32240d2d205d502535452667dd3667dd46) (.word 0xb6b6ae896e8aa69e8e8996918a16a1128b131a6e9b23572e9a6e9aaeaea682471e896e8991c716901e89918182096e8a124726a01699268a120a92ae896e8a9681470e9a6e898a470e89a6820a00811a6e9192471691a6a0268a120686968e84ffc0480f4c4f48d35053508c10174145494d5144b745834343435757574757cfebb7f57bfdeb7e7dde1f36f6d79f5b4aef95a57fc6daf3e1716d696baff577fdeb7e7ddd1f36f6d79f5b4aef95a57fc6daf3e1716d69bff6fcfa577cad2bfe36d6b3ff57c7bdbbe3dae6d2cedb77ed3ffbd67efb577e2c2ddc9eb6ef4f4b77679dbb9bc6decadafbed7bf7737958db7e7ddcde56ee2f1b7b6b77b7bb9fddf3eef4f2b759f8da585bbe7ddd9e56eeaf1b3b2a6ed8b9bab013d313d234d41534d2451452d52203040506d066d16263646))) (.node 7 0
(.node 6 2
(.node 6 5
(.node 6 4
(.word 0x167dd) (.node 6 3
(.word 0x167dd) (.node 6 1
(.word 0x167dd) (.node 6 0
(.node 5 4
(.word 0x9eae9ea6ae9ea6b3f7d9f7eef6f7777a47bd2ceddcfe91ff4b48ff9d85958dabdfd5dfeb3ff77cfaafbcadd75e36f6ef9f53f795b9ebc6dad2cecb93b6ae6d37fe97ff5f3fb7e7d3ebe569f3f1b4b4e6f9dbdb597276d597276cdc58e809690209828a016a109a816a9118e8eae8ea69e86981a6e91821eb6efda7fe9bffbd773faf1fe2c6ddc9eb6cf4f4b67e79dbb97c2eadecadaf7e97ffbd773faf1fe2c6ddc9eb6cf4f4b67e79dbb97c2eacad9fbecfbf573f958db7e7d78fe569c7f1b8b7b6b57bfabbfd67feef8f7b77c7b5a59dbbe7ddd7eef6f77c79db0efc2d2c6ddf9eef6f71f79d8dbb97c2caead67ff7b7aef8f4b3b5e3f95af1fc6d70fe16f77b7aef8f4b3b5e3fbdaf1fcad78fe36b47f0b6b5f3facfbd2d67de76b6237db5717365a04609a805a644802a062829a7a5a051c3a02402669ba4628491c1a9a80285a045a6448ba0a2a9a7a4f9f30402d322d422535) (.word 0x14d5d34dd352d5224)) (.word 0x16d))))) (.word 0xb6b6ae9a6e9aae9e969192aea69e8e899a6e918a1e924716900ea0899699120aa6a69e9eaeb3f7d9f7eef6f7777a4ffd2ceddcfe93ff4b49ff9d85958dabdfd5dfeef9f51f795acfbc6d2cecb93b6ae6d37fe97ff5f3fb7e7d3ebe569d7f1b4b6fcfa7b7cad39fe3676f6d65c9db565c9db37163a025a40a03aa26026805a64285a844a6a8a0c2c69ba6c8d5cba69ba6ababa7a1a4f9f402d0230502d32255d2d028e1d34dd13148e1d134d0414010234dd23248e2d234d404d1424150d0d1d4d415d5140502d022535456d066d163646)) (.word 0x1279e)) (.word 0x17d))) (.word 0x17d12dd17)))) (.word 0x2bababababafafada9ada3ac2285a844ccfba6ccfba8c2e4e69ba6e8f5cfa25ba2efa4f3cda3a2e7f016067dd6126070d6d12dd612d62207d0717274d0467dd364d14467d6d6d6d4d3d2d0d203034dd134034dd2312dd14248e4d402d324d142406162634dd366d12dd16269e0d038e3d313d23306d0616262d67dd263d23364d044d24460712dd17279e0d1d018e1034dd134d414d64402d022d42267d077d17273747051525354567dd56)) (.word 0x1198e)) (.word 0x13a8e)) (.word 0x18d)) (.word 0x18d)) (.word 0x18d)) (.word 0x18d)) (.word 0x18d)) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_1_8 : Safe 0x5555566766666 1792 223 44 337594667917264779634348379732909307723776 374167257568769455110747335409079088555021171704833 :=
  (verify_ok 0x5555566766666 1792 223 44 337594667917264779634348379732909307723776 374167257568769455110747335409079088555021171704833 (.node 9 3
(.node 9 2
(.node 9 1
(.word 0x19d) (.node 9 0
(.word 0x19d) (.node 8 7
(.node 8 6
(.node 8 5
(.word 0x189dd) (.node 8 4
(.node 8 3
(.word 0x18d01dd08798e36dd7346dd475d67dd655d6d168e16269e2634dd632d398e6d366247dd2447dd3446452d2d1d148e0d1d3d13304d40434167dd16324267dd2667dd46560d0d178e5d2d498e4d43426d626d46456d566140607d07170d0d279e5d1d148e4d43416d616d46456d566240607d077d172734dd370d0d5d46dd452d398e4d34426d266d365640607d077d277d374757678d08187a8e36dd7346dd475d67dd657d01dd700d0d0d5d5d3a8e1d3d314d413434dd633a8e4d346d364635451d3a8e5d34dd354d5443416d166d366d46563040607d07171d1d0d0d5d3a8e4d43456d63406d56607d7041617d172734dd371d0d5d46dd456d56607d70617d174757678d088d1828) (.word 0x18d798e46dd745d67dd65498e5d3a9e2d47dd42279e726d263647dd342d249e4d34421d269e4d24416d16262d249e4d34426d26367d177d27374567dd56465d46dd452d2d239e1d168e6d60614d14343242269e262d1d148e4d40416d16426d26362d249e4d34426d2646567d177d277d37475767188d01dd087a8e46dd745d67dd654a8e5d3a9e0d0d298e4d427d7240706d066d263647dd340d0d298e4d426d6240607d077d27374567dd56460d0d5d46dd453a9e298e4d24346d266d365640607d077d277d374757678d081828)) (.node 8 3
(.word 0x134dd) (.node 8 2
(.node 8 1
(.node 8 0
(.node 7 6
(.node 7 5
(.node 7 4
(.word 0x4a6397575757574ea79b407758034f4f4b4b475c7fec7ff53ffbbebddf3ec6ff1b0b77a795d5cdb5b3efd97feefcf4f3f8da79fc2dacaddf9eefaf5e37958dbbe7d56be56abbf1b0b9b7b6b7fb4ffd2fff7ade6f5b76c79dbf53cadbe5e36df1f0bab6b4b4fbfa7bfd377e9676dbbf6f37b5b79bcaeaded67ff7b7aeb8f4b3b5f37adaf13cad78de36bc7f0b7b5f3fdebbe3ded7e9eb6ef4f2b439fd1b5eaf85a5ad3fcedad0e7b6ae6e2c048048c0c535048e78c9350901b41858d0df1e6c3a753c9a6882da2cda6c8c0a2a4a6a8a3a1a753cba6f8f354d5434406d60416d166d3656267d077d177d277d37) (.word 0x4a6397575f407741c5e38340a393434740504b5088481b419b51859f41c5c54959f75589975757574ea79b5b41a3934f4b474484cd3748c5092787434b481350104b4488c90058059b40775805a3834b40849b4185898d0d3758cea79b40775805a39b5805874353501b58105b45898d0df1e6c8c2a4a6a8ada03bac02d1cdac02c3a3a1a1a3a1e7f0120506d6021516d162667dd6367dd46567d077d172734dd37)) (.word 0x15d67dd65)) (.word 0x16a8e)) (.word 0x18d)) (.word 0x18d)) (.word 0x18d))))) (.word 0x17a8e36dd8346dd48)) (.word 0x18d37dd3847dd4867dd68)))) (.word 0x19d02dd0912dd19)) (.node 9 2
(.node 9 1
(.node 9 0
(.word 0x19d) (.node 8 7
(.node 8 6
(.node 8 5
(.word 0x189dd) (.node 8 4
(.word 0x18d12dd187a8e46dd745d67dd654a8e5d3d36ae6347dd3437ae1d298e4d24416d166d26367d177d27374567dd56465d46dd453d34ae4336ae633d34ae436d3646567d374757677a8e46dd745d67dd654a8e5d3d36ae6347dd340d37ae6d36607d07374567dd56460d5d46dd453d34ae436d366d4656607d077d374757678d08182889dd38) (.node 8 3
(.word 0x18d12dd187a9e7a8e798e5d67dd657d577237475d67dd654a9e5d3a8e298e1d149e0d4d406d60427d70417d17276d166d2636298e1d149e0d4d406d6042416d16267d077d177d27374567dd56463a8e298e5d1d0d149e4d42406d60416d166d46456d56267d07367d177d277d374757677a9e7a8e5d67dd65798e7d177d275773475d67dd654a9e5d5d5d3a8e0d0d0d4d12dd14249e4d14242d3d234d24347d273040706d066d26360d0d4d12dd14249e4d142434ae346d266d3640607d077d273715354567dd56460d0d3a8e5d5d4d12dd14249e4d142434ae34516d626d46456d563640607d077d277d374757678d081828) (.word 0xc6c6c6b5472eb3eeb2a54f2eaeaeaeaebe83c71e9a5721b69b0303896e8b9e9a572186868cc7069b571e8eb6bfda7fecbff4dffb7e7dfa9e5624ffa375716f696df9f6bdfb3efd78df16f6369eff4bffbbd3ded2d8fff7adecf3b6f378db797c2e2dde9ef6ef4f5b77a7a5d595b5b9efdc7feefcf5e378daf1fc2dacaddf9eefaf5d3f958dbbe7d70fe56b87f1b0b7b5f3faebfef5db1ef6be6f5b5a7f95ad6fc6d6b7e16d676bb7fbd77c7bdb5acffddb1ef6b5bf6b3b59bfadacdfcad66fe36b37f0b4b127edab8b9b01312d234d414d2434201230406d066d166d26367d077d172737ae0d0d4d12dd14249e4d14242d3d234d243430406d066d26367d077d2737051525354567dd56465d3d34ae4336ae633d34ae430d36ae4d34406d063646453d34ae4336ae633d34ae436d3646567d077d37475767081828)))) (.node 8 4
(.word 0x146dd) (.node 3 8
(.node 7 3
(.node 8 5
(.node 8 2
(.node 8 1
(.word 0x17a9e46dd744a9e798e12dd710d0d198e0d5d3d34ae341d149e146d1636138e132d232d42255d4d2d24254d149e14249e4d14244534ae346d166d266d3656201240607d077d172746798e7d177d2747798e7d177d2757678d08) (.node 8 0
(.node 7 2
(.node 7 6
(.node 7 5
(.word 0x17d) (.word 0x2953cbababada2d3c5a3a5a051c407a606246253c241a071c493c5a4264609a0848282c3a293c3a5a2484821a071c1a5a046460da0c2c4c3a3a293c1a7a609a808462821a071c7a4660da0c2c6c4a6a8a3a293c3aba7a071c605a644a1a071c1a5a0464609a088a4284821a1a1a071c2d3c1a1aba9a5a844a5a3a7abaff59ffa6ffef55efebb5f8b0b7787adbb6bcedde9e56ef2f1b9b7b4b5bbfa9ffef5bd1eb697bf4b6f6795a5efc6d2f7e1716769effbd57bfaf97e2c2dde1eb6edaf3b77a795bbcbc6e6d5eff7abf4f9b6f8f85c5bbcbd6ddb5e76ef4f2b77978da5bdb5b9efdceff7adecf6b6d67adb0f7d2d87fe36dadf0b3b2b77d7bbdbdb5be7656ef3f6d6f9db6b7cac2dedb7bedaff69dfa58db5efdbd9ef6de4f2b6b12ded9b8bab135d535125129e124d2445012041323040506d06161d149e1d0d2d206d602142416d162634ae341d0d038e3d23306d60316d163656467d077d177d47)) (.word 0x17a9e46dd74)) (.word 0x1298e)) (.word 0x18d))) (.word 0x18d12dd18)) (.word 0x18d8d8d7a9e46dd745d5d5d5d4a9e798e12dd71198e4d149e143d3d249e038e1d104130132d3224169e0d1d01416d06160d2d206d602634ae340d038e3d313d23306d0636127d077d172746798e7d177d274715253565798e7d177d275767081828)) (.word 0x13a8e)) (.word 0x17a8e)))) (.word 0x18d3a8e3847dd4867dd68))) (.word 0x19d01dd09)) (.word 0x19d12dd19))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_1_9 : Safe 0x5555566766666 1792 223 44 337593175132710271182171742416308837286400 374167257568773442794734690156700106100686203143169 :=
  (verify_ok 0x5555566766666 1792 223 44 337593175132710271182171742416308837286400 374167257568773442794734690156700106100686203143169 (.node 8 6
(.word 0xc6c6c6aeb3eeb2be816e83896e8baeaeaeaeaea69a571a23571b5716968e9fc8048d3748d34077500347474fe025a42409a08284868da0cda2cda4cc68c0a2a4a6a8a9a695c68cfba8cacfa0efa2e4e69ba6e8f5cbaba7a695c866d5c4f8f343635453d34ae436d3656467d37475708182889dd3889dd4889dd58) (.node 8 5
(.node 8 4
(.node 8 3
(.node 8 2
(.node 8 1
(.word 0x18d) (.node 8 0
(.word 0x18d) (.node 7 2
(.node 7 5
(.word 0x17a8e7d377d47) (.node 7 4
(.node 7 3
(.word 0x17d) (.node 7 1
(.word 0x17d) (.node 7 0
(.word 0x17d) (.node 4 3
(.node 6 5
(.node 6 4
(.word 0x16d01dd60169e6d60161d0d4d406d60416d16261d0d4d406d60416d1636) (.word 0xb6b6834f2eaeaea69e968e890991c7118a2680ee8206814f16890126820a12028a92ae9e91c706968126a0121192aeae9691c7190e8e869684ffc08f4c8c0493410c534509014557407741434f4b4f4b427fe04602426471c469a4880ba0a2a4a6a8a02c02cda03bac01a1a1a2d3c1abababa7a3aee7f737fabbfef5b7bf589fb3656cf8f6b6dc7adb3ebc6db73e1756f676e7bf63ffdea9ffdbe9f56d6a3ff5b51ff9da8ffc6d47fe173656af7fbd67c7b5b6e3d6d37be56cfaf1b6dcf859ddeb7e3dadb71eb6db8f3b6fa795b3ebc6db73e1756f696be7f5b7fdea6ffd71ff3636de8f6b6dc7ada6f7cadb73e16f676b3ffbd4dffae5fe6c6db71eb6db8f3b6fa795b6e7c2deef52ffebd5f9b0b6f87bdb7c3d6dbf1e76df4f2b6bd78db5a5b5efda7fedf4f6b2b6fe7b7ebdbcde5636db9f0b7b247ed9bab8b01312d234d41534d2451452d5220123040506d06162636ae36)) (.word 0x2bababababadadada7a7a9a03ba801a3ae7bf737fb1ffef54ffedf4fab6b51ffada8ffced47fe36a3ff0b9b4b2b57bfabbfef59f5ed6db8f5b4de795b6ebc6d37be169676cfbf773fdeb7d3dadda5e36ed3f0b4bbd76d7b5bb6bd2ddb5e36ecbf0b3b772fadcdbb9fdb69e96dacf3b2bab7b5f3fadbfef5bf5f589fb36d6db8f5b4de795b6ebc6d37be16f676b3ffbd6dc7adb6e3cedb79e56dbaf1b4def85bda5ffef54f7e76bd6f1b53df85cdb7d3dedbe9eb6df4f2b6b4b6df7b6f7da77e3616dfaf6bdfb797dec2dbe9e56d648fdb375716025a42409a08280626471c463a5a429a82480c2c4c6d5c6c3a3a1a1a3a47bf0130604d4031614d14460515253545)) (.word 0x13a8e))))) (.word 0x17a8e34dd73))) (.word 0x1298e)))) (.word 0x18d02dd8012dd18)) (.word 0x14a8e8d12dd188d01dd08798e12dd71198e5d3d34ae4336ae633d34ae4336ae0d069e6d616d26604d04343646453d34ae4336ae633d34ae430d0d0d0d36ae5d5d1d5d1d5b7facffd4fff7adf0f5b6fc79db7d3cad2f5e3697bf0b8b6b4b73dfb9bfef5be9ed6db4f5b61ff9db0ffc6d87fe169656d7bf69ffb793dacad1e3b66e2eadbf9edfafbd4dffb6bbeaced74ff16be6f6b5d3fadae5fd2cac6d9fbecfbf5d3f958db7e7d70fe56b87f1b8b0b5d7fbbe7ef5dc9eb6eecf3b2bbd7757adbbabceddcde56368f1db16ed9f0bab77cfaf9be2d7cde56be6f1b6b77cfae5fe2d72fe56b97f1b4b9b7b013d2352314d414d2451354d5434203040506d066d166d26364656127d077d1727798e7d177d2737798e7d177d27578d08182847)) (.word 0x17a8e34dd83)) (.word 0x31a69ba70951cbababa7a695c866d5cc67a695c866d5c478f343646798e7d077d177d2737354565798e7d077d177d2757478d12dd188d01dd085d5d5d5d7a8e34dd733a8e798e12dd71198e6d6d069e3d238e2d42231d130160163d138e0d2d204d4014132d322636ae360d069e6d616d26604d0446127d077d172734798e7d177d273747152545657a8e34dd73798e7d177d2747578d0818283848))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_1_10 : Safe 0x5555566766666 1792 223 44 337593173184965123940941999982363652653568 374167257568773446689591236729187397535573982856193 :=
  (verify_ok 0x5555566766666 1792 223 44 337593173184965123940941999982363652653568 374167257568773446689591236729187397535573982856193 (.node 8 4
(.node 3 8
(.node 4 3
(.node 8 2
(.node 8 1
(.node 8 0
(.word 0x18d) (.node 2 1
(.node 7 5
(.node 7 4
(.node 7 3
(.node 7 2
(.word 0x17d) (.node 7 1
(.word 0x17d) (.node 7 0
(.word 0x17d) (.node 6 5
(.word 0xb6896e8b36834f2eaea6ae9ea69e84ffcc1004d40b48c50b5085494d374d57574b48e38347427fe029a82807a062646491c5a469a28480a2a7a271c1a7a3a13ff01305d51504d4014132d23251d2d34dd234d24410d2d34dd234d24405d05151d0d4d405d50415d1525354502600d0d0d0d0d5d5d4d1d41512d422534dd355d12dd153d138e132d23252d3d235d25354d144d244501203040506d06162634dd366d069e0612dd16269e6d606d16260d0d2d3d234d4230406d066d263646) (.word 0xb6b6ae9a6e9aaeae9e896e8991c70696901e98099192471699268a120a92ae896e8a8e9a6e988a47069e9809a6820a12471691a68a120686968e84ffc0480f4c4f48d35053508c10174145494d5145898d374d9b44b7459b41a797574744e38c4523834f4c04d341050b48cb50894d4744e3834f40c8d3500c53451140980343575757434b47537fe97ff6fe7b7ebd5cfe5636df9f573f95ab9fc6c2dedad9fbecfbf69ffb39bdeddcded65636971db1756af7f577facffddf3eaddf2b56df8dbdbbe7d5bbe56adbf1b6b4b3b4b8edab4b8ed8b9b01203d313d234d414d42305152354d5440506d0616266d069e0612dd16269e6d606d16263646))))) (.node 6 4
(.node 7 2
(.word 0x1279e6d069e5d3d138e132d234d14452d5202060d5d0d2d02524d54406d06160d5d0d2d02524d54406d06360d1d138e0d2d0232314d41406d066d1656267d077d17) (.node 7 1
(.word 0x112dd) (.node 7 0
(.node 6 0
(.node 6 5
(.word 0x2ba7ababa7a9a5a1a408025ba283a033c025a409a284806a02a464aba25ba2a3aba5a3a5a3abaff59ffa6ffef5df3edb8f8b3b778fadab5fcad5a7e36ef1f0b9b7b4b57bfabbfddf3ed7cf2b6bd78da59dadbfef52ffeb57f9b0b6bc7adb5e3cedaf9e56d7af1b4b5f3fb7e3d2d3f1e76f716d6ef9f779fdeb3efdda7f3616dbaf7b6bd7b5b4ebd6da7de967636eedf773fb4fbcec6ddebed3cf3b69f78da595b6fbda7fedf9f6d6f95b6ebc6dec2dbf9edf9f6b6f9585b5ebc6dac4bbb66e2eac0480f4c0c48d350134914104b4745cfe024025ba82491c1a5a409a80469a2848ba0a2a4a6a5a3a5a3a2e7f0120514d14524d24456d166d266d36) (.node 6 3
(.word 0x2ba5a471c7a2664491c3a7a26469a28486a5a3a5a3a1a5a3aef9f77afb3f7ef567fed3cfab4b567fbda93fdad65feb6b2ff0b9b3b2b779fb3efef567fed3afab4b567fbda93fdad65feb6b2ff0b9b3b57bfabbfd27de9676ee7f61f7a5b4fbceeacac6d6dfeb3ffbd4bffad3fe6c2daf1eb6df8f3b6be795b5ebc6dad2d76febaff6dc7a59daf9fdbf1e96df8f3b6b7b6df7b4ffdbf3edb5f2b6d9f8dbd85b7e7daf9e56d7af1b6b12eed9bab8b015d3520503d3031234d40514d14524d24456d166d26) (.word 0xb6896e8b134f2eaeae9e93e7cc0b48c1494d474744e39757475df3eef5f67efdeabbfddb9f56d6b3ff76e7d5bb73dad2d55fef6a2ff5b597f85cd9d95bbcfd9f7f7aaeff771fd5b5acffda75f56b5ef6b4b557fbda8bfd6d65fe173676af7f577fa4fbd2ceddcfed3ef4b69f79dd5958daebfd67ff7a9bff5d3fcd95b6e3d6db71e76dbaf1b4ddf85bda5adbfd2fff7ab5ef1b778f85cdb7e3d6dbf1e76d7cf2b4b5f3fb7e3d2dbf1e76f6d6d7ef69ffb7e7dab9e56ee3f1b6b0b6fe7b7e7d74fe5616dbaf1b7b12eed9bab8b013d3050352d25234d4031514d144d2445026d1626))) (.word 0x1079e)) (.word 0x17d)))) (.word 0x147ae))) (.node 7 3
(.word 0x134dd) (.node 7 2
(.node 7 1
(.node 7 0
(.word 0x17d) (.node 6 5
(.word 0x5b44b7459b41a793534f4f53574f5debeee7f57bfdeb4ffd63ff3656cbaf7b67d7b5b4ebd6da77e17569636eedf577fdeb4ffd63ff3656cbaf7b67d7b5b4ebd6da77e175636cfdf67dfa4ffcac6ddf3ea1ff2b58ff8dcda59db7ebdb7debe7f6befb7e3dedbcde3756975f4b4b6f9db595b5f7daf7e91ff2b1b4dffb7e7d2fbe569e7f1b6b6fcfb397cadb65e3756f616be7fbdbd778fbdb5ac7fcad63fe36b17f0b4bbdbd774fbdb5ac7fd2d63fe56b1ff1b587f859dacffd7cdef6be6f6b5b2c5edab9b8b1d0130501d514013532d2314542d422d5202060d4d12dd412d422d52206d06162667dd3667dd46) (.word 0x5b5b5744b745534523874c450b508945898d374d91ab9b41a78184b745834343435757574759fbecfbf69ffa5ffddcfecf6f4b67779dd5b5bb9fd36fe969aff3b7b2b1b57bfabbfddf3eb3ff55dfbda9efdac6d4bbe5696768f1db57369bff4bffaf9fdbf1e96df8f3b7b6b478edab478ed9b8b013d313d234d41534d2451452d52203040506d066d16263646))) (.node 7 0
(.node 6 5
(.word 0xb6b693cf0b4f2ea69e868196919206a002a692471691920ea08aa68a470e898a16a1128090300b36a6ae9a6e9a96a9121eae9ea6ae9ea6b3f7d9f7eaf7f577fa47bd2ceddcfed3ef4b69f79dd5958dabdfd5dfeb3ff77cfaa7fcad577e36f6ef9f52ff95a9efc6dad2cec4ebb6ae6d37fe97ff6fcfaf9bcad3cde36f6d6275db56275db37163a025a408260a2805a8426a05aa446ba3a033c9a1a805a480402a09a7a4f9f304034dd233d138e0d2d204d4014132d32245d05151d019e012d205d152535450667dd162667dd3667dd46) (.node 6 4
(.word 0x51ab89e79b574d374d57574f49f3e605a460a4a5a69ba46491c5a469a28483aba3a3aef5f773fabdfef59f7eedaf9b7b6bd7b5b4ebd6da7de56c7bf0bab4b1b77cfb3efd5dff7aedaf7b765fb5d5acffda75f56edaf7b6bd7b5a5acbfd6d65fe173636aeff59ffa5ffd6bdf36d6dbcf7b4b776fb4fbd2da7de37565676dbef69ffb7e7d74fe569a7f1b7b0b4bffaf9fdbf1e96df8f3b7b6fe7b7e7d9cbe5616d5af1bab6b5f3faedfef5de3ef6d6b37f5b59bf95acdfc6d66fe1696baffbd774fbdb5acffdbf1ef6d78f6b4b597fadacbfcad65fe36b2ff0b3b287edab9b8b013d304d403150411d34dd31148e0d3d30134d04145d05152d232d4225354506169e6d601602079e5d5d1d34dd31148e0d3d30134d04142d4235452d52026d066d162636) (.word 0xb6b6b6ae9a6e9aae9e969192aea68a470e898a1e89c70ea0899699120aa6a69e9eaea6ffd2ffedf9f5f3fb3d7d2d9dbe7656cfbf5f3fa7dbd2d3dde7716ac6f2b1b7b6b67efb3efddcfed3ef4b69f79d958d89d76c5d5abdfd5dfeb3ff77cfaaf7cad5b7e36f6a5bf6b4b3b13aedab13aed8b9b1d012d20501d513013402d23142d4225354506162634dd36))) (.word 0x17d))) (.word 0x17d12dd17)))) (.node 6 5
(.word 0x167dd) (.word 0x15d5d5d5d5d7d7d6d4d6d1d61142d422667dd3667dd46172734dd3747ae7d12dd17279e3d138e132d23203d138e132d32260d6d12dd612d62207d0717274d0467dd364d14467d079e6d6d4d3d2d0d203034dd134034dd2312dd14248e2d324d1424162634dd366d12dd161d138e3d23316d16262d6d263d23364d144d2446060712dd17279e0d0d069e3d1d5f3faddfd5eff7adf9f76cfcdb5b6e3d6d379e569bef1b6dcf85c5bda5adbfd5dff7adf9f76cfcdb5b6e3d6d379e569bef1b6dcf85c5bda6ffdbf9ec7bf1b66cf85b5acffddb3ef6ad9f6b9b4b3b67efb3efddcfed3ef4b69f79d958dbb9fef6f5a7de5636ed9f7b76cfb5bb47c2d2ef6f5a7de5636ed9f7b76cfb5bb67d2dd93e1676ef9f773795bb9bc6d6e6db7dedbdf69df8d85b5efdbf9ed3ef1b4b3f8595b7f3dbcde36db9f0b7b6b247ed9b8bab013034dd134d416d636d466140602d022d322d42267d077d172737470515253545))) (.word 0x1198e))) (.word 0x18d01dd80)) (.word 0x18d12dd18)) (.word 0x13a8e)) (.word 0x14a8e)) (.word 0x18d34dd38)) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_1_11 : Safe 0x5555566766666 1792 223 44 337593172535928016614643813450312321073664 374167257568773447338628344055485584067625314436097 :=
  (verify_ok 0x5555566766666 1792 223 44 337593172535928016614643813450312321073664 374167257568773447338628344055485584067625314436097 (.node 8 4
(.node 8 3
(.node 8 2
(.node 8 1
(.node 8 0
(.node 4 3
(.node 7 5
(.node 7 4
(.node 7 3
(.word 0x2bababababadadada9a05ba0825ba28491c3a5a247a26469a089a28480c2c4c69ba6cda25ba2cda03bac01a071c7a627a6460da0c2c4c5a4d3cdac0dac2c47a466c9a089a488c0a2a4a6a8ada25ba2cda03bac02d3cba69ba6ababa9a091c7a25ba26471c5a407a2646060825ba28491c9a805a649a28482a4aba25ba2a3a69ba62291c1a7a60269a0828491c5a469a809a28481a1a5a3a13ff01203d313d234d414d4230405d0515253545126d06162634dd366d02dd0612dd16269e6d606d16265d34dd352d1d3d314d41324d24456d166d263646567d077d177d27) (.word 0x51eb9f40b741c4b745c9e79757575b40775805a7834b40849b418587434f4c1b580c5b458d93411345094d51575757575340775003452383475df9eefaf77b7b3fbd61ff36765636af7f577facffd977ef6c7bf6b4b3b776fbb9fda77e7636ef5f61df9db0efc6d2eac2dbf5edbbf6bdfaf9fddcbf56bd5f4b4f6f9dbdb585b4ffdbf9eba7f1b5d3f85bdb7f3d6cfe36b67f0b6b2b5d7facffef574feb6dbaf3b5eb78daf57c2ded63fe5696be7fbd77a7bda5adbfcb93f5edaf5e9676b67f5b5b3f95ad9fc6d6cfe16d6257db573716025a42407a6462609a0828491c9a809a825a64480a2a4a6a3a3a1a1a3a2e7f0120504d4021514d14456d066d166d3656267d077d172746)) (.word 0x5f44b745df407741d7575757575b5b5344b7450f49238b48075044cb4c8905898d374d91ab9b41a78184b75845e7834f475b77ed3ff4dffb7f3d9fbeb87f8b0b77378dd5bd95a5ffd7cfedfcf67b78db3e7c2d2dbf9eceef1b67cf859dbdb5f7daf7ece6f2b1b6fe7b39bc6d9f3e16f756d6efcf77b7bbbbd67fed3bfab55dfbdad6fdad2cec6ddcfeef9f59bf95acdfc6d2ddf3eb2ff2b597f8d9d85af9fd76ff7aef4f7b6b59bfadacdfcad66fe36b37f0b4b5d7fdebbb3dedad67fe273faf6d79f6b4b597fadacbfcad65fe36b2ff0b3b2a6edab8b9b013034dd134d41402d022d322d42126d066d1626364605152535456d12dd166d179e069e5d4d3d1d132d23142d42152d520212065d3d5d4d12dd41512d4223255d12dd154d3d198e1d101d211334dd2314248e2d202d122d32242535162667dd3667dd46567d07172734dd37)) (.word 0x15d67dd65)) (.word 0x13a8e)) (.word 0x18d)) (.word 0x18d)) (.word 0x18d)) (.word 0x18d)) (.word 0x18d)) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_1_12 : Safe 0x5555566766666 1792 223 44 261336857797816350625337978655660117590016 374167257602792374890858042110814400001366724460545 :=
  (verify_ok 0x5555566766666 1792 223 44 261336857797816350625337978655660117590016 374167257602792374890858042110814400001366724460545 (.node 10 4
(.node 10 3
(.node 10 2
(.node 10 1
(.word 0x1ad) (.node 10 0
(.word 0x1ad) (.node 9 7
(.node 9 6
(.node 9 5
(.word 0x19add) (.node 9 4
(.node 9 3
(.node 9 2
(.word 0x18d37dd3847dd4867dd688d26dd2836dd3846dd485d5d5d5d8d24dd2834dd388d798e46dd74498e67dd461d46dd41168e6d601623dd261d148e4d04416d16361d4d416d61467d177d3747671823dd288d01dd08798e36dd7346dd47398e1d1d2d3d324d42314167dd160d178e6d61607d071767dd260d0d1d4d416d6140607d077d17273467dd6334dd370d0d398e4d346d3640607d077d3747678d0818798e26dd7236dd7346dd471d67dd610d0d1d498e4d434d42416d6140607d071724dd7267dd4634dd371d0d6d607d70617d1747678d088d18283848354565758add5868789d099d19) (.node 9 1
(.node 9 0
(.word 0x19d) (.node 8 7
(.node 8 6
(.node 8 5
(.word 0x18add) (.node 5 7
(.word 0x15d5d5d5d5d8d8d8d7a8e798e7a9e7d377d4771272a8e67dd26198e0d028e4d149e1d13412d4221206d066d26167d077d172767dd4634dd372a8e198e6d16267d177d27476708182834dd387a8e46dd744a8e67dd463a9e46dd342d24ae4d34426d26363a9e4d346d36467d277d374767798e46dd74498e67dd463a9e46dd341d149e4d34416d16363a9e4d346d36467d177d3747677a9e7a8e798e7d17273746dd744a9e4a8e498e4d14243467dd460d0d3a9e4d346d3640607d077d3747678d0818288d798e36dd7346dd47398e2d2d1d0d068e607d70713d134d404d41324267dd2627ae1d0d4d406d607d70416d16267d17273467dd6367dd4634dd37398e46dd342d24ae4d34426d2636398e4d346d36467d277d374767087a8e36dd7346dd473a8e2d2d0d3d304d40324267dd260d27ae6d26607d07273467dd6334dd370d0d3a8e4d346d3640607d077d3747678d081889dd2838481525354565) (.word 0x15d))) (.word 0x31b1b1a551d1a331cf53c6dba6e8dba8ebabababababada9a293c3a6228495c1a031c205a405a2446482c9a7a5a051c403a422669ba4628495c5a64484c69bac6753c7a5a273c3a822426475c46495c3a031c205a24469a28481a7a273c629a82475c649a4880da0c2c1a7a273c629a82475c649a4880da0c4c681a051c1a127f0121206d063646057d70157d37257d473545657d576717082718285836dd3846dd48)) (.word 0x18d37dd3847dd4867dd68))) (.word 0x19d01dd09))) (.node 9 2
(.word 0x123dd) (.node 9 1
(.node 9 0
(.node 8 7
(.node 8 6
(.word 0x15d5d5d5d5d8d23dd287a9e7a8e798e7d077d1773474a9e67dd463a8e2d2d23ae1d3d134d41346d1632426d26367d177d277d3747678d01dd087a9e798e7a8e7d277d3771474a9e67dd46198e0d049e3d2d1d12314d424d3441406d066d266d366d46167d077d177d277d3747678d081828387a8e46dd744a8e67dd463d46dd4336ae6d26363d4d346d36467d37476789dd2889dd384815354565758add58) (.word 0x15d8d7a9e46dd747a8e23dd72798e7d707d17376728758d23dd288d8d3a8e7a9e46dd745d5d5d5d4a9e7d01dd70098e2d2d2d23ae6d069e4d4060341d6112324226ae3d2d1d121323ae2334ae0d3d03234d0434246d06262d23ae3d43326d2636017d0717798e7d707d172746798e7d707d174715354565798e7d707d1757673708188d01dd80198e7a9e46dd745d5d5d5d4a9e7a8e23dd722a8e6d069e2d4d128e1d31411224ae2434ae4d243404060d049e0d1d0141406d06160d049e26ae4d4241406d06262d128e1224ae423d133d436d2636237d077d2737467a8e7d277d3747153545657a8e7d277d375767178d081828385846dd48)) (.node 8 6
(.word 0x167dd) (.node 8 4
(.word 0x147dd) (.node 8 5
(.node 8 3
(.node 8 2
(.node 8 1
(.node 0 8
(.node 3 2
(.node 1 0
(.node 7 6
(.node 7 5
(.node 7 4
(.node 7 3
(.node 7 2
(.word 0x17d) (.node 7 1
(.word 0x17d) (.node 7 0
(.word 0x17d) (.node 6 5
(.node 6 4
(.word 0x26f5cbada03ba0c2d3c1a9a0828da0c2c4d5c3a9a2848da2c4c7a067a266a8dba8a68bababa9a9a2f3f14405024ae24153d43355d4d01dd04149e4d041424ae241d3d134d4134051d2d0d3d305d505224ae24513d133d4335456d066d166d2636) (.word 0x16d6d37ae5d5d4d2d1d12144d01dd04149e4d041424501546dd4534061626ae266d01dd06169e6d06165d4d24ae243d43355d5d4d4d3d01dd03138e1d123d0313041424ae241d149e4d04413d133405151d4d4d1d0d2d5bbfadbfd67fe97ff76c7cdb5a59dabefd5efeefcf4f778da7b7c2cecad777ebb7f4f679d95afcfdbd9e769ecf2b6b8b7b6f77b7b7dadfeef3f5d9fc5b2efcedd2fe56f63616d3ff6fe7bbcbc6dde3e16f6dfcf77978dbbc7c2dad2ddf5eef9f779f919fe9d8d85bbf3ef5dadef6ed6f6b7797adb5bbcec6ef5dabef6ed5f6b778fadb5b7ced66fe3616edcf4b2b127ed8b9bab025d5250123d03401424ae24513d133d4335456d066d162636)) (.word 0x15d46dd45))))) (.word 0x2fa03ba0eba8dba8adaba9a093c083a822a7a9a3a288dba48268dba688a2c47ba4c6d5c2f3cbaba9a47ba48695c1a7a609a8048684a6aba47ba4aba5a495c9a68843a242a3a47ba24271c3a247a0626695c9a48681a7a5ad7df6b7fb4ffd2ffeed2fab6b4b1b67f7b3f7dde7e9bbf3b4dbf958d85b7bbdbdbe9b3f1b0b6fe7aecfc6d367e169716f6bf3f5ddfadbfddf1ef6ef8f4b6b3b5dbfacffddf9edecf8b57778dbb37c2deced6dfeef4f7b77a7a5b595bbf3ddf5eef6f46cfd3b2b1b779fdebb67deddf1eb6ed9f4b59df8d9ddebb57dedde9eb6ed5f4b6b6f9dacdfc6cadda7ed61625bdb17573604603a249a869a8480ba0a3a622a4a6a8a28da0cda2c4c6c2f3cba7a695c9a48683a622a8dbaa828bababa7a695c4fcf24341d311525353d2d1d1247dd241347dd34451667dd2667dd3646567d071723dd27)) (.word 0x14a9e5d5d5d5d5d7d7d4d4d3d0d30401d311447dd240747dd341723dd2737ae7d01dd07179e4d1d1424ae246d26167d07173d43366d6d4d4d3d0d30401d311423dd2434ae1d4d142d12243d1334061623dd264d6d01dd062d028e021d12161424ae241d2d126d61263d033d133d43367d172737051525354567dd5646)) (.word 0x15d67dd65)) (.word 0x17a9e46dd74)) (.word 0x1098e)) (.word 0x12a8e)) (.word 0x18d)) (.word 0x18d)) (.word 0x18d)) (.word 0x18d)) (.word 0x18d))))) (.word 0x19d)) (.word 0x19d)))) (.word 0x19d24dd2934dd39))) (.word 0x19d26dd2936dd3946dd49)) (.word 0x19d37dd3947dd4967dd69)))) (.word 0x1ad02dd0a12dd1a)) (.word 0x1ad13dd1a23dd2a)) (.word 0x1ad24dd2a34dd3a)) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma run44_1 : Covered 44 0x5555566766666 := by
  refine ⟨1792,223,374167257559236231924977918749723518387143231684609,by unfold Start; decide +kernel,?_⟩
  exact
    (fork 10 7 (by decide) (by decide)
    (fork 10 6 (by decide) (by decide)
    (fork 10 5 (by decide) (by decide)
    (fork 10 4 (by decide) (by decide)
    (fork 10 3 (by decide) (by decide)
    (fork 10 2 (by decide) (by decide)
    (verify_ok 0x5555566766666 1792 223 44 343004625858841581894331428551278750334976 374167257559236231924977918749723518387143231684609 (.word 0x1ad) (by decide +kernel))
    (fork 10 1 (by decide) (by decide)
    (verify_ok 0x5555566766666 1792 223 44 340282366923474074186624431691755893555200 374167257564680749795712934165137512106120242544641 (.word 0x1ad) (by decide +kernel))
    (fork 10 0 (by decide) (by decide)
    (verify_ok 0x5555566766666 1792 223 44 338921237455790320332770933262028812321792 374167257567403008731080441872844508965574396624897 (.word 0x1ad) (by decide +kernel))
    (fork 9 7 (by decide) (by decide)
    (fork 9 6 (by decide) (by decide)
    (fork 9 5 (by decide) (by decide)
    (fork 9 4 (by decide) (by decide)
    (fork 9 3 (by decide) (by decide)
    piece44_1_1
    (fork 9 2 (by decide) (by decide)
    (fork 9 1 (by decide) (by decide)
    (verify_ok 0x5555566766666 1792 223 44 337600981750244758003634138747958584147968 374167257568765467426759980642570911483836726526977 (.word 0x19d) (by decide +kernel))
    (fork 9 0 (by decide) (by decide)
    (verify_ok 0x5555566766666 1792 223 44 337600815596745284889150025772076044911104 374167257568765799733758926871539137435601800807425 (.word 0x19d) (by decide +kernel))
    (fork 8 7 (by decide) (by decide)
    (fork 8 6 (by decide) (by decide)
    piece44_1_2
    piece44_1_3)
    (verify_ok 0x5555566766666 1792 223 44 337600649443245811774665912796193509867520 374167257568765968484040654553551179377480852063745 (.word 0x18d3a8e3847dd4867dd68) (by decide +kernel)))))
    (verify_ok 0x5555566766666 1792 223 44 337599984829247919316729460892629009956864 374167257568766132040757873100507363387401226437633 (.word 0x19d02dd0912dd19) (by decide +kernel))))
    (fork 9 3 (by decide) (by decide)
    (verify_ok 0x5555566766666 1792 223 44 337598655601252134400854251524034492628992 374167257568766796654755765558446120852431243854849 (.word 0x134dd) (by decide +kernel))
    (fork 7 6 (by decide) (by decide)
    (fork 9 2 (by decide) (by decide)
    (fork 9 1 (by decide) (by decide)
    (fork 9 0 (by decide) (by decide)
    (verify_ok 0x5555566766666 1792 223 44 337598489447911156297024894610032023306752 374167257568768125882751550474319024940966500910081 (.word 0x19d) (by decide +kernel))
    (fork 8 7 (by decide) (by decide)
    (fork 8 6 (by decide) (by decide)
    piece44_1_4
    piece44_1_5)
    (fork 8 6 (by decide) (by decide)
    (verify_ok 0x5555566766666 1792 223 44 337598324592485975187500144103040751763456 374167257568768294633033278156331066882845552166401 (.word 0x167dd) (by decide +kernel))
    (fork 8 5 (by decide) (by decide)
    piece44_1_6
    piece44_1_7))))
    (verify_ok 0x5555566766666 1792 223 44 337597990987412736953572555682384413982720 374167257568768458189750496703287250892731575190529 (.word 0x19d01dd09) (by decide +kernel)))
    (verify_ok 0x5555566766666 1792 223 44 337597326373414844495636103778819914072064 374167257568768790496749442932255476844531000820737 (.word 0x19d12dd19) (by decide +kernel)))
    (verify_ok 0x5555566766666 1792 223 44 337597326373256349484981347435499235573760 374167257568768125882910045484973781284287179408385 (.word 0x16a9e) (by decide +kernel)))))
    (fork 9 4 (by decide) (by decide)
    piece44_1_8
    (fork 9 3 (by decide) (by decide)
    (verify_ok 0x5555566766666 1792 223 44 337593338689268994718473170364314790395904 374167257568772113566738905240827202012150946087937 (.word 0x134dd) (by decide +kernel))
    (fork 9 2 (by decide) (by decide)
    (fork 9 1 (by decide) (by decide)
    (fork 9 0 (by decide) (by decide)
    (fork 7 6 (by decide) (by decide)
    (fork 8 7 (by decide) (by decide)
    piece44_1_9
    (fork 8 6 (by decide) (by decide)
    (verify_ok 0x5555566766666 1792 223 44 337593173834002308619603175919203584573952 374167257568773445391516944724228035066682719355905 (.word 0x167dd) (by decide +kernel))
    (fork 8 5 (by decide) (by decide)
    piece44_1_10
    piece44_1_11)))
    (verify_ok 0x5555566766666 1792 223 44 337593172535769521603989057106991642575360 374167257568773442794893185167354862444006881641473 (.word 0x16a9e) (by decide +kernel)))
    (verify_ok 0x5555566766666 1792 223 44 337593006382270048489504944131109107531776 374167257568773608948234163271184219076568738186753 (.word 0x19d) (by decide +kernel)))
    (verify_ok 0x5555566766666 1792 223 44 337592674075271102260536718179344033251328 374167257568773775101733636385668332052451277423617 (.word 0x19d) (by decide +kernel)))
    (verify_ok 0x5555566766666 1792 223 44 337592009461273209802600266275779533340672 374167257568774107408732582614636558004250703053825 (.word 0x19d) (by decide +kernel))))))
    (verify_ok 0x5555566766666 1792 223 44 337581375637306775733112125146762928193536 374167257568774772022730629796186148524318074618881 (.word 0x17a9e36dd9346dd49) (by decide +kernel)))
    (verify_ok 0x5555566766666 1792 223 44 337560107988106566478917434832301739474944 374167257568785405847964404980892697709762658190337 (.word 0x19d37dd3947dd4967dd69) (by decide +kernel))))))
    (verify_ok 0x5555566766666 1792 223 44 326671072246636535648089446831535203287040 374167257570125267666447949580551506387909767872513 (.word 0x1ad03dd0a13dd1a23dd2a) (by decide +kernel)))
    (verify_ok 0x5555566766666 1792 223 44 304893000763696473986428860269883610365952 374167257581014303407917980411384104948794824605697 (.word 0x1ad14dd1a24dd2a34dd3a) (by decide +kernel)))
    piece44_1_12)
    (verify_ok 0x5555566766666 1792 223 44 174224571866055794493704257808058730676224 374167257646348517856738474881357239234744618598401 (.word 0x1ad26dd2a36dd3a46dd4a) (by decide +kernel)))
    (verify_ok 0x5555566766666 1792 223 44 0 374167257733460803791033713243427776195201962360833 (.word 0x1ad37dd3a47dd4a67dd6a) (by decide +kernel)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_2_1 : Safe 0x5555556666677 1920 124 44 168780053992785787400627170743220019658752 374167257733482074037016177065150395475659667292161 :=
  (verify_ok 0x5555556666677 1920 124 44 168780053992785787400627170743220019658752 374167257733482074037016177065150395475659667292161 (.node 10 1
(.word 0x1ad) (.node 10 0
(.word 0x1ad) (.node 9 6
(.node 9 5
(.node 9 4
(.node 9 3
(.node 9 2
(.word 0x18d46dd4856dd588d35dd3845dd488d24dd2834dd388d7d46dd4756dd57687e45dd74587e7d23dd27498e56dd451d397e5d35516d166d36467d01dd700d0d498e5d456d4650607d0717273756687e45dd64487e56dd451d0d5d506d60516d1646564757670823dd288d01dd800d0d0d7d46dd4756dd577d35dd3745dd477d587e297e5d256d26562734dd37687e45dd64487e5d456d46561d687e6d636d466d56617d17374757675060708d08181d0d7d46dd4756dd57687e6d626d366d466d5667608d80618d1828384858689d099d19) (.node 9 1
(.node 9 0
(.word 0x19d) (.node 8 6
(.node 8 5
(.node 8 4
(.node 8 3
(.word 0x17d46dd4756dd577d35dd3745dd477d587e2a7e56dd251d0d5d506d60516d162634dd361d2a7e5d25516d166d2646562734dd37687e45dd64487e56dd452d25ae5d355d45526d2646561d1d687e45dd64487e5d456d465651610d0d687e45dd64487e5d456d465650607d0717271d1d687e35dd6345dd462d5d526d2656516178dd1779dd27374757670d0d0d7d46dd4756dd577d35dd3745dd477d587e2a7e5d256d26562734dd37687e45dd64487e5d456d4656687e35dd6345dd462d5d526d26567d27374757675060708d081889dd28) (.word 0x17d46dd4756dd57687e45dd74587e7d498e56dd450d2a7e5d25506d066d264627498e56dd452d397e5d35526d266d3646498e56dd451d397e5d35516d166d36460d0d498e5d456d4650607d0717273756687e45dd64487e56dd452d25ae5d355d45526d26465678dd274757677d46dd4756dd577d7d397e287e698e6d466d562636273745dd477d597e498e56dd451d287e5d25516d166d26465627587e498e56dd451d397e5d35516d166d3646561d1d698e697e6d3646498e5d456d465651610d0d698e697e6d3646498e5d456d465650607d07172737687e45dd64487e56dd451d0d5d506d60516d1646561d1d697e45dd64497e5d456d4656516178dd172778dd374757670d0d7d46dd4756dd577d7d397e287e6d2636273745dd47698e697e6d3646498e5d456d4656697e45dd64497e5d456d465678dd3747576750608d081828)) (.word 0x18d598e7d287e2756dd57687e287e697e6d366d4626727d4d3d287e56dd250d2d206d60262356dd532456dd4534dd360d287e5d25506d066d26462778dd3778dd475767562834dd38)) (.word 0x18d35dd3845dd48)) (.word 0x18d46dd4856dd58))) (.word 0x19d01dd09))) (.word 0x19d8d46dd4856dd58698e45dd84598e8d23dd287d497e4756dd57697e497e687e6d3646477d4a9e56dd453a8e2a7e5d25356d266d3646274a9e56dd452d387e5d35526d266d364678dd273778dd4757678d01dd087d497e4756dd57697e497e687e6d266d3646747d23dd274a9e56dd450d387e5d35506d066d36464a9e56dd451d0d5d506d60516d16460d0d4a9e5d456d4650607d0717273778dd4757678d08182838568d7d46dd4756dd57687e45dd74587e7d23dd27498e56dd452d3a7e5d35526d266d36467d01dd07498e56dd450d0d3d34ae4d42435d35405d45506d066d36467d0717273756687e45dd64487e56dd453d35ae5d255d45536d36465679dd374757670889dd2889dd384858680923dd29)) (.word 0x19d24dd2934dd39)) (.word 0x19d35dd3945dd49)) (.word 0x19d46dd4956dd59)))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_2_2 : Safe 0x5555556666677 1920 124 44 166077733477355208192410413718098501697536 374167257740287721375434946334417887624363750999041 :=
  (verify_ok 0x5555556666677 1920 124 44 166077733477355208192410413718098501697536 374167257740287721375434946334417887624363750999041 (.node 9 2
(.word 0x19add) (.node 9 1
(.node 9 0
(.word 0x19d) (.node 8 6
(.node 8 5
(.node 8 4
(.node 8 3
(.word 0x17d46dd4756dd577d35dd3745dd477d587e2d56dd520d267e5d25506d062634dd362d257e526d2646562734dd372d2d687e45dd64487e5d456d46565262687e45dd64487e56dd452d257e5d45526d264656272d2d687e35dd6345dd461d5d516d165678dd1752627add27374757670d0d0d7d46dd4756dd577d35dd3745dd47587e2d5d526d265634dd37687e45dd64487e5d456d46562d687e6d636d466d56627d27374757675060708d08188add28) (.word 0x17d46dd4756dd57687e45dd74587e2d2d498e5d456d465262498e56dd452d257e5d35526d264627562d2d687e45dd64487e5d456d4656526278dd274757677d46dd4756dd577d7d397e287e698e6d466d562636273745dd477d597e498e56dd450d287e5d25506d066d26465627587e498e56dd452d258e5d45526d264656698e697e687e6d263646498e56dd451d397e5d35516d166d3646560d0d698e697e6d3646498e5d456d465650607d07172737687e45dd64487e56dd452d258e5d45526d264656697e45dd64497e56dd451d0d5d506d60516d16465678dd172778dd374757670d0d7d46dd4756dd577d7d397e287e6d2636273745dd47698e697e6d3646498e5d456d4656697e45dd64497e5d456d465678dd3747576750608d081828)) (.word 0x31b1ab31cfa50fc4eadbaaed0fc50fcd2fcda6cda8c4ce4fafa50fcadba4a1a1a1e5f20506d062634dd360d287e5d25506d066d2646072778dd3778dd47576756082834dd38)) (.word 0x18d35dd3845dd48)) (.word 0x18d46dd4856dd58))) (.node 9 0
(.node 8 6
(.node 8 5
(.node 8 4
(.node 8 3
(.word 0x17d46dd4756dd577d35dd3745dd477d587e2d56dd521d267e5d25516d162634dd362d257e526d2646562734dd372d2d687e45dd64487e5d456d46565262687e45dd64487e56dd452d257e5d45526d264656272d2d1d1d587e5d535d45516d566179dd1752627add273747576789dd188add28) (.node 8 2
(.word 0x17d46dd4756dd577d7d397e287e698e6d466d562636273745dd477d597e498e56dd451d287e5d25516d166d26465627698e697e687e6d263646498e56dd451d397e5d35516d166d36465637687e45dd64487e56dd452d258e5d45526d2646561d1d697e45dd64497e5d456d4656516178dd172778dd374757677d46dd4756dd577d7d397e287e698e6d466d562636273745dd477d597e498e56dd450d287e5d25506d066d26465627587e498e56dd452d258e5d45526d264656698e697e687e6d263646498e56dd451d397e5d35516d166d3646560d0d698e697e6d3646498e5d456d465650607d07172737687e45dd64487e56dd452d258e5d45526d264656697e45dd64497e56dd451d0d5d506d60516d1646560d0d697e45dd64497e5d456d465650607d07172778dd374757678d0818) (.word 0x17d46dd4756dd57687e45dd74587e2d2d498e5d456d465262498e56dd452d257e5d35526d264627562d2d687e45dd64487e5d456d4656526278dd27475767))) (.word 0x18d8d8d598e7d287e2756dd57687e287e697e6d366d4626727d7d7d4d3d287e56dd251d5d1d0f3f80a810868e879fc04b4848174145474b449745495b419b458988d5b74d4915b7514d374d8a1f8f4f474f434f4b4b4753efe9eff4effa6ffdcf1ed6b69676d5ff69ffb9efdbcdf16de6f2b6b5b01fed7bab73dfb97fdc7febe5f6b5b2b01fed8b01fed7b9b012012304d42405d5031415d1523435d355d45256d066d166d266d364607172778dd3778dd4757675608182834dd38)) (.word 0x18d35dd3845dd48)) (.word 0x18d46dd4856dd58)) (.word 0x19d)))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_2_3 : Safe 0x5555556666677 1920 124 44 166076404249359423276537509629563244642304 374167257740289050603430731250290791712899008054273 :=
  (verify_ok 0x5555556666677 1920 124 44 166076404249359423276537509629563244642304 374167257740289050603430731250290791712899008054273 (.node 9 2
(.node 9 1
(.node 9 0
(.word 0x19d) (.node 8 6
(.node 8 5
(.node 8 4
(.word 0x17d46dd4756dd57687e45dd74587e498e56dd453d35ae5d45536d3646498e56dd452d259e5d45526d2646498e56dd453a7e297e5d25356d266d3646273756687e45dd64487e56dd453d35ae5d45536d36465679dd374757677d46dd4756dd577d7d3a7e287e6a8e6d466d562636273745dd475a7e4a8e56dd453d35ae5d45536d364656587e4a8e56dd450d3a7e5d35506d066d3646566a8e6a7e687e6d2636464a8e56dd451d3a7e5d35516d166d3646560d0d6a8e6a7e6d36464a8e5d456d465650607d071727376a7e45dd644a7e56dd453d35ae5d45536d36465679dd374757670d0d7d46dd4756dd577d7d3a7e287e6d2636273745dd476a8e6a7e6d36464a8e5d456d46566a7e45dd644a7e5d456d465679dd3747576750608d08182889dd38) (.word 0x18d5a8e7d287e2756dd57687e287e6a7e6d366d4626724a9e56dd453d35ae5d45536d364678dd3757675628598e7d387e3756dd57687e387e697e6d266d4636737d4a9e56dd453a8e297e5d25356d266d3646274a9e56dd452d259e5d45526d264678dd273778dd475767567d7d7d3a7e297e287e6a9e5a9e4d45464a9e56dd450d0d3a8e3d53306d36604d04465623423427374756dd576a9e6a8e698e6d2636466a7e697e6d2636687e6d266d3646567d5a7e4a9e56dd453a8e287e5d25356d266d36465627597e4a9e56dd45387e298e5d25356d266d3646566a9e6a7e697e6d2636464a9e56dd451d3a7e5d35516d166d36465678dd17273778dd4757670d0d0d7d7d7d3a7e297e4a9e4d454d64423472374756dd576a9e6a8e6d36466a7e6d366d46566a9e6a7e6d36464a9e5d456d465678dd4757674050608d08182838)) (.word 0x18d8d3a8e298e7d7d3a7e297e287e4d0d3d306d60642d423d4323523527377d287e27387e287e6a9e45dd640d3a7e3d343d53306d0656237237476a9e6d466d56672636283845dd48)) (.word 0x18d46dd4856dd58))) (.node 8 6
(.node 8 5
(.node 8 4
(.word 0x17d46dd4756dd57687e45dd74587e498e56dd453d35ae5d45536d3646498e56dd452d259e5d45526d2646498e56dd453a7e297e5d25356d266d3646273756687e45dd64487e56dd453d35ae5d45536d36465679dd374757677d46dd4756dd577d7d3a7e287e6a8e6d466d562636273745dd475a7e4a8e56dd453d35ae5d45536d3646566a8e6a7e687e6d2636464a8e56dd451d3a7e5d35516d166d36465637687e45dd64487e56dd453d35ae5d45536d3646561d1d6a7e45dd644a7e5d456d4656516179dd172779dd3747576789dd182889dd38) (.node 8 3
(.node 8 2
(.word 0x17d7d7d3a7e297e287e6a9e5a9e4d45464a9e56dd451d1d3a8e3d53316d36614d14465623423427374756dd576a9e6a8e698e6d2636466a7e697e6d2636687e6d266d3646565a7e4a9e56dd451d3a8e5d35516d166d364656597e4a9e56dd451d387e5d35516d166d3646561d1d6a9e6a7e6d36464a9e5d456d4656516178dd17273778dd4757677d7d7d3a7e297e287e6a9e5a9e4d45464a9e56dd450d0d3a8e3d53306d36604d04465623423427374756dd576a9e6a8e698e6d2636466a7e697e6d2636687e6d266d3646567d5a7e4a9e56dd453a8e287e5d25356d266d36465627597e4a9e56dd45387e298e5d25356d266d3646566a9e6a7e697e6d2636464a9e56dd451d3a7e5d35516d166d3646560d0d6a9e6a7e6d36464a9e5d456d465650607d0717273778dd4757678d0818) (.word 0x1598e7d387e3756dd57687e387e697e6d266d4636737d4a9e56dd453a8e297e5d25356d266d3646274a9e56dd452d259e5d45526d264678dd273778dd47576756)) (.word 0x18d5a8e7d287e2756dd57687e287e6a7e6d366d4626724a9e56dd453d35ae5d45536d364678dd3757675628))) (.word 0x18d8d3a8e298e7d45dd477d7d3a7e297e287e4d4d1d3d315d51546d61642d423d4323523527377d287e27387e287e6a9e45dd641d3a7e3d343d53316d16566a9e45dd640d3a7e3d343d53306d06567d071723723747576a9e6d466d56672636283845dd48)) (.word 0x18d46dd4856dd58))) (.word 0x18d46dd4856dd58698e45dd84598e7d497e4756dd57697e497e687e6d2646474a9e56dd453d35ae5d45536d364678dd3757677d497e4756dd57697e497e687e6d3646477d4a9e56dd452d257e526d2646272d2d4a9e5d456d46526278dd273778dd4757677d497e4756dd57697e497e687e6d266d3646747d4a9e56dd453a8e287e5d25356d266d3646274a9e56dd452d387e5d35526d266d36464a9e56dd451d3a7e5d35516d166d364678dd17273778dd4757677d497e4756dd57697e497e687e6d266d3646747d4a9e56dd453a8e287e5d25356d266d3646274a9e56dd450d3a7e5d35506d066d36463778dd4757678d08182838567d46dd4756dd57687e45dd74587e2d2d498e5d456d465262498e56dd452d257e5d35526d264627562d2d687e45dd64487e5d456d4656526279dd2747576789dd2889dd38485868)) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_2_4 : Safe 0x5555556666677 1920 124 44 152446500380580741154385189023476472610816 374167257744371109778486207895978383476426203480065 :=
  (verify_ok 0x5555556666677 1920 124 44 152446500380580741154385189023476472610816 374167257744371109778486207895978383476426203480065 (.node 10 2
(.word 0x123dd) (.node 10 1
(.node 10 0
(.node 9 6
(.node 9 5
(.node 9 4
(.node 9 3
(.word 0x19add) (.node 9 2
(.word 0x19add) (.node 9 1
(.node 9 0
(.node 8 6
(.word 0x5a639177611663a348f74a1f525f91d5b755da5f925f9a1f9b4d9191d2a795b7514f4d6394db4d918b4b52a797515b5194989e3749cdd5d9e34077421f525f91d5b755da5f925f9a1f9b499b4d919d1f48f749d2a795b7514b4e1f974d549b499b4d919f52a795b7514f4b4757474ce7e02a0821a3a673f014d41405d05154223dd25432d2d1d1d0d0d2d2d1d73dfb9dfdcbfee3ff4f67b5ad9d95b57fda7fef73f4f7fbdcbeadaf5e96769ecf2b6b5b01fed9b8b66ffb2ffdde7e9eff778fd5b3e7d2ced3d9e56d6b603fdb3603fdb16f6029a6840246080baa06282ba2a6484ba4a6a7a5a3a9a82baa284ba4a86ba6a8ada0cda2cda4cda6c8c0e953cadba8a1a1a671f40506d06467d0717273778dd4757678d08182838567d46dd4756dd57687e45dd74587e7d23dd27498e56dd453d357e5d25536d364637563d2d687e6d466d56627add27637add374757678add288add384858) (.word 0x18d46dd4856dd58)) (.word 0x19d)) (.word 0x19d)))) (.node 6 5
(.node 9 3
(.node 9 2
(.word 0x19d01dd098d4a8e4856dd586a8e4a8e8d23dd28398e7d4a7e475a7e4a7e487e387e2d0d4d405d50524d2434735474576d066d266d76367d4a7e475a7e4a7e7d23dd27397e387e2d1d4d416d61624d24345d155d2553698e23dd621d597e5d525d53516d1636698e23dd620d597e5d525d53506d06367d07172737457457698e6d266d36677d4a7e475a7e4a7e7d23dd27397e0d387e4d34405d0553698e23dd620d597e5d525d53506d06362737457457698e6d266d36678d0818283846848d23dd287d4a7e4756dd576a7e4a7e687e6d3646474d56dd5446ae398e5d35456d364679dd4757677d4a7e4756dd576a7e4a7e687e6d266d3646747d23dd274d56dd5446ae387e5d35456d36464d56dd541d46ae5d45516d164678dd17273779dd4757677d4a7e4756dd576a7e4a7e687e6d266d3646744d56dd540d46ae5d45506d064679dd4757678d0818283889dd4858689d0919) (.word 0x19d8d4a8e4856dd586a8e4a8e698e398e2d7d4a7e475a7e487e4a7e397e5d3545734757528d01dd087d4a7e475a7e4a7e597e397e2d0d4d405d50425d2535734547578d0818286d066d266d76368346487d4a7e4756dd576a7e4a7e697e6d3646474d56dd543d359e536d364678dd3779dd4757677d4a7e4756dd576a7e4a7e687e6d3646477d4d56dd542d257e526d2646272d2d4d5d546d46526279dd273779dd47576789dd283889dd48586809)) (.word 0x19d23dd29)) (.word 0x15a9e))) (.word 0x16a9e45dd94)) (.word 0x19d46dd4956dd59)) (.word 0x1ad)) (.word 0x1ad))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma run44_2 : Covered 44 0x5555556666677 := by
  refine ⟨1920,124,374167257733482074037016177065150395475659667292161,by unfold Start; decide +kernel,?_⟩
  exact
    (fork 10 6 (by decide) (by decide)
    (fork 10 5 (by decide) (by decide)
    (fork 10 4 (by decide) (by decide)
    (fork 10 3 (by decide) (by decide)
    (fork 10 2 (by decide) (by decide)
    piece44_2_1
    (fork 10 1 (by decide) (by decide)
    (fork 10 0 (by decide) (by decide)
    (verify_ok 0x5555556666677 1920 124 44 167418924525102033546773672313424235725824 374167257738926591907751192480564389194636678152193 (.word 0x1ad) (by decide +kernel))
    (fork 9 6 (by decide) (by decide)
    (fork 9 5 (by decide) (by decide)
    (fork 9 4 (by decide) (by decide)
    (fork 9 3 (by decide) (by decide)
    piece44_2_2
    piece44_2_3)
    (verify_ok 0x5555556666677 1920 124 44 166073745793367853444789396172433470259200 374167257740290379831426516166166001081493525382145 (.word 0x19d5a9e8d298e2856dd58698e298e8d34dd384a8e7d297e27597e287e297e287e3d3d0d4d405d5043532d3224527472576d066d366d76467d297e27597e297e7d34dd374a7e287e3d3d1d4d416d6143632d32245d155d35546a8e34dd631d5a7e5d535d45516d16466a8e34dd630d5a7e5d535d45506d06467d071737472572576a8e6d366d46677d297e27597e297e7d34dd374a7e0d6a8e6d636d46605d05546a8e34dd630d5a7e5d535d45506d064637472572576a8e6d366d46678d0818384826828d7d287e2756dd57687e287e6a7e6d366d4626724d56dd543d35ae5d45536d364679dd3779dd4757672889dd3889dd485868562934dd39) (by decide +kernel)))
    (verify_ok 0x5555556666677 1920 124 44 166068428881384713762408315012713768026112 374167257740293038287418086016798968784083453232129 (.word 0x19d35dd3945dd49) (by decide +kernel)))
    (verify_ok 0x5555556666677 1920 124 44 166057795057418279692920173883697162878976 374167257740298355199401380403906028753380356146177 (.word 0x19d46dd4956dd59) (by decide +kernel))))
    (verify_ok 0x5555556666677 1920 124 44 163335536122050771985213177024243008798720 374167257741648850843118700188271386054090832232449 (.word 0x1ad01dd0a) (by decide +kernel))))
    piece44_2_4)
    (verify_ok 0x5555556666677 1920 124 44 130668428897640679492724602461824879689728 374167257755260145519956238726810982037311260213249 (.word 0x1ad24dd2a34dd3a) (by decide +kernel)))
    (verify_ok 0x5555556666677 1920 124 44 87112285931760556131633720847601386913792 374167257777038217002896300426241277089883160068097 (.word 0x1ad35dd3a45dd4a) (by decide +kernel)))
    (verify_ok 0x5555556666677 1920 124 44 0 374167257820594359968776733196784116323261054205953 (.word 0x1ad46dd4a56dd5a) (by decide +kernel)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma run44_3 : Covered 44 0x5555555666777 := by
  refine ⟨1984,56,374167257820604995090975954281886376264489601351681,by unfold Start; decide +kernel,?_⟩
  exact
    (verify_ok 0x5555555666777 1984 56 44 0 374167257820604995090975954281886376264489601351681 (.word 0x1ad45dd4aad34dd3a9d45dd495a9e4a9e8d45dd48598e7d45dd47587e3d6d45dd465d65537add3747578add384858459add3994599d45dd499d34dd394a9e8d45dd48598e7d45dd47587e6d45dd463d576e69dd64635d355679dd37475789dd384858458d45dd488d34dd38498e7d45dd47587e6d45dd46576e3a9e4d34645d355678dd374757457d45dd477d34dd37487e6d45dd46576e398e4d34645d3556456d45dd466d34dd36476e387e4d345d3545576e34dd53376e4d345d35453646563747573848583949593a4a5a) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma run44_4 : Covered 44 0x5555555567777 := by
  refine ⟨2016,16,374167257864166455617955562492660896549415537360897,by unfold Start; decide +kernel,?_⟩
  exact
    (verify_ok 0x5555555567777 2016 16 44 0 374167257864166455617955562492660896549415537360897 (.word 0x1ad9d4a9e49a4) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_5_1 : Safe 0x5555556866666 1920 95 44 168800657026720608358053862481185858387968 374167257737565462440067438626710890764840894219265 :=
  (verify_ok 0x5555556866666 1920 95 44 168800657026720608358053862481185858387968 374167257737565462440067438626710890764840894219265 (.node 9 1
(.word 0x19d) (.node 9 0
(.word 0x19d) (.node 8 6
(.node 8 5
(.node 8 4
(.node 8 3
(.node 8 2
(.word 0x17d36dd3746dd477d34dd377d23dd275d46dd45687e34dd631d387e4d34416d166d3646567d01dd700d5d46dd45687e6d266d366d4656607d07172737477d24dd2734dd377d7d487e1d46dd410d047e4d41406d061623dd261d147e4d04416d16361d147e4d04416d165646071723dd277d01dd700d5d36dd3546dd45687e6d366d4656607d07171d0d687e6d626d636d64607d70617d1727374757678d088d18) (.word 0x18d01dd087d36dd3746dd477d34dd377d5d46dd45698e697e6d2636398e297e4d24346d266d364656275d46dd45697e34dd630d397e4d34406d066d3646565d46dd45687e34dd631d387e4d34416d166d3646560d5d46dd45698e6d366d4656607d07172737477d7d297e187e698e6d366d461626172734dd377d7d497e398e46dd340d047e4d14406d0636398e187e4d14346d166d3656460717487e398e46dd341d148e4d34416d16361d148e4d34416d1656460d0d0d5d698e498e3d3436398e4d346d36463546dd45698e6d366d46563040607d0717275d36dd3546dd45687e34dd631d387e4d34416d166d3646560d5d36dd3546dd45697e6d366d4656607d071778dd27374757678d0818)) (.node 8 2
(.word 0x123dd) (.node 8 1
(.node 8 0
(.node 6 4
(.node 7 6
(.word 0xbeb4bf11eeb1343f36b0368b1b13be91ee93aea36ea29cbf2e968e9e98a6a09926921aa6aa1a368b3693369b2b3e80ee83aea36ea2868c3f268a203683368b2b3e838b939ba3be91ee939cbf343f36b0368b1b3e80eeb80c3f34bf3693369b0b3e838b939bbebeaeaeaeae9e96b680ee832687cfd00750458491b74904d1b74d08f7498b4b4b5340775003475cfdee7df737fb8ffd3a7ed6963616d6ff69ffbdf3d3e7e369d3f0b6b4b02fed9b8b677fb2ffddf9e9f3f1b4e9f85b5a5817f6cd817f6c5bd809e989826820a01091919f3c90b474f4c53504c93490d1b419b459b498d8145494d51b7515748f7494b4f4cf9e469a6884ba03baa01a3a1f3f014d41405d051525353d2d1d4d415d51524d24534d34456d066d166d266d3656071778dd2778dd374757) (.node 7 4
(.word 0x146dd) (.node 7 5
(.node 7 3
(.node 7 2
(.node 7 1
(.node 0 7
(.node 3 2
(.node 1 0
(.node 6 5
(.node 6 3
(.word 0x2bababa9a9a7a03ba0626fc3a247a062608283a291c9a80825a24483a291c9a08827a26680a2a4a3a3a291c3a1a5adaff677fa7bfdbe7ed77f6767bd95bde3ceeae2dad3f7e9f7f4dffb973dacecad97feefcf6b978db5c7c2dadbe7ed78f3b69bf95c5d5a5bdebdef3ef73f517f9d8d85b9fbdcfbeb37f1b0b7be7acdfc6d66fe171656eeef776faabfc6c2ddf9eab7f1b55bf85a5aebfd7e7ef78f3b576795b5afcfd6f1e76b37f2b4b668edab8b7b9b025d5250123d034d424041513d133d43355d4d01dd04148e4d04141d0d3d304d40314d14241d3d134d4134055d01dd050d048e4d14405d0515251d148e4d40413d1335456d066d166d26) (.word 0x16d01dd06168e5d23dd255d2d33e7a10e890a8e91ee8909bf0e891e8189869e9826a01a069e96a7efd3efe9eff4dffb973dad2cecadaf7ed77f7be7b2bfc6d95be167656ceff65ffbbf3d9dde36cf3f0b6b4b0aded8b7bab7be7bdebdeedeaaff3b2b1b5bdfaddfd55be7656f73f756f9dbab7caeac2d5dfeabff77e7abbbc6d5e7e16d69615bdb5615bdb16f73604603a249a869a8480ba0a3a622a4a6a1a1a1aba7a3a62a247ba4a5a9fbf4fbfa7bfd37fee5cf6b4b3b2b6bdfb5dfdef9ecaff1b656f859d95b3bfdbe7eebcf3b75e795a5856f6c5bdd5bdebdef3ef73f557f9d8d85addfdef9eaaff1b556f859dbdf3dcade36e2df0bab2b577fafcfdd79e76ebcf2b4b0adedab0aded8b7b9b123d315d515d25350230504d044d244d3445146d061623dd26)) (.word 0x15d5d5d5d6d6d4d4d3d0d30401d311446dd240646dd341623dd266d01dd06168e0d027e201d12146d06161d2d126d61263d033d13360515253546dd45)) (.word 0x1087e)) (.word 0x1297e)) (.word 0x17d)) (.word 0x17d)) (.word 0x17d)) (.word 0x17d)) (.word 0x17d)))) (.word 0x1498e)) (.word 0x18d)) (.word 0x18d)))) (.word 0x18d24dd2834dd38)) (.word 0x18d34dd388d23dd287d36dd3746dd475d5d7d34dd37698e697e6d2636398e4d346d3646697e34dd63397e4d346d364678dd273747456578dd57678d01dd087d36dd3746dd475d5d7d34dd377d23dd27697e34dd63397e4d346d3646687e24dd6234dd361d4d416d16460d697e6d626d366d46607d0717273747456578dd57678d0818283848)) (.word 0x18d36dd3846dd48)))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_5_2 : Safe 0x5555556866666 1920 95 44 168799992412722715900117410577621358477312 374167257737566127054065331084647342668405394129921 :=
  (verify_ok 0x5555556866666 1920 95 44 168799992412722715900117410577621358477312 374167257737566127054065331084647342668405394129921 (.node 9 1
(.node 9 0
(.word 0x19d) (.node 8 6
(.node 8 5
(.node 8 4
(.node 8 3
(.node 8 2
(.word 0x189dd) (.node 8 1
(.word 0x17d36dd3746dd477d34dd377d5d46dd456a8e6a7e6d26363a8e2a7e4d24346d266d364656275d46dd456a7e34dd632d3a7e4d34426d266d3646565d46dd45687e34dd630d387e4d34406d066d3646560d5d46dd456a8e6d366d4656607d07172737477d7d2a7e187e6a8e6d366d461626172734dd374a7e3a8e46dd342d24ae4d34426d26362d3a8e4d34426d266d3656467d487e3a8e46dd340d047e4d24406d06363a8e2a7e4d24346d266d365646070d0d0d5d6a8e4a8e3d34363a8e4d346d36463546dd456a8e6d366d46563040607d0717275d36dd3546dd45687e34dd632d387e4d34426d266d3646560d5d36dd3546dd456a7e6d366d4656607d071779dd27374757678d08) (.word 0x17d36dd3746dd477d34dd377d5d46dd45698e6a7e6d2636398e2a7e4d24346d266d364656275d46dd456a7e34dd632d3a7e4d34426d266d3646565d46dd45697e34dd631d397e4d34416d166d3646565d46dd45687e34dd630d387e4d34406d066d3646567d07172737477d2a7e7d197e687e6d061617262734dd374a7e398e46dd342d24ae4d34426d26362d398e4d34426d266d365646497e398e46dd341d149e4d34416d16361d398e4d34416d166d365646487e398e46dd342a7e197e4d14246d166d2636398e2a7e4d24346d266d3656467d0717275d36dd3546dd45697e34dd632d397e4d34426d266d36465678dd1779dd2737475767))) (.node 8 2
(.node 8 1
(.node 8 0
(.word 0x18d) (.node 7 6
(.word 0x17d7d5d6a9e4a9e698e2a7e6d26613d233436697e6a7e6d2661687e6d166d263646356a9e6a8e6d26366a7e6d266d36465627377d5d46dd456a9e6a7e6d26363a9e2a7e4d24346d266d364656275d46dd456a7e6a8e6d26363a7e2a8e4d24346d266d3646565d46dd45697e687e6d2636397e287e4d24346d266d3646560d5d46dd456a9e6d366d4656607d07172737477d7d2a7e197e6a9e6d366d46162617277d3a7e187e6a8e6d266d46163617397e287e698e6d166d4626360d6a9e6a8e6d26366a7e6d266d3646607d071727377d4a7e3a9e46dd342a8e187e4d14246d166d26363a9e2a8e4d24346d266d36564617497e3a9e46dd34287e198e4d14246d166d26363a9e287e4d24346d266d3656460d0d6a9e6a7e6d26363a9e4d346d364640607d07172778dd374757) (.word 0x17d7d7d2a7e197e187e5d3a9e3d343d633546dd456a9e4a9e3d34363a9e5d2a8e2d422d62253d5346dd45340d3d306d6036465612312371273746dd47))) (.word 0x18d498e7d7d7d2a7e7d197e087e5d3a9e3d343d633546dd453a9e5d2a8e2d422d62253d5346dd45342a8e5d1d2d214d14452d52246d163d536d2636560213702317273746dd47697e6a7e6d2661687e6d066d26367d5d46dd453a9e2a7e4d24346d266d3656275d46dd453a7e2a8e4d24346d266d36565d46dd451d397e4d34416d166d36565d46dd453a9e287e4d24346d266d36567d07172737477d7d2a7e197e6d162617273a7e687e6d0636397e687e6d066d2636287e697e6d166d36267d071727377d3a9e46dd342a8e197e4d14246d166d26363a9e2a8e4d24346d266d3656173a9e46dd341d149e4d34416d16361d149e4d34416d165678dd172778dd374757674608)) (.word 0x18d8d4a8e7d7d7d2a7e197e7d087e5d3a9e3d433d633546dd453a9e5d198e1d411d61153d5346dd45342d198e1d411224ae243d346d166d2636560170312317273746dd47697e6a7e6d2661687e6d606d16367d5d46dd453a9e2a7e4d24346d266d3656275d46dd452d3a7e4d34426d266d36565d46dd45397e198e4d14346d166d36565d46dd453a9e187e4d14346d166d36567d07172737477d7d2a7e197e6d162617273a7e687e6d606d1636397e687e6d0636187e6a7e6d266d36167d071727373a9e46dd342d24ae4d34426d26362d3a9e4d34426d266d365678dd27475767460818))) (.word 0x18d8d2a8e8d198e7d7d7d7d5d5d6a9e34dd633a9e2a7e197e3d13234d144d24346d364635456a9e6d366d4656172737477d34dd377d7d2a7e197e4a9e5d287e2d202d12254d54343a9e4d346d63466a9e6d366d4656142417277d7d3a7e087e6a9e34dd365d197e1d311d41152d197e1d311223ae234d144d24456d36466a9e6d366d4656013470177d397e087e6a9e34dd365d2a7e2d322d42252a7e5d1d2d213d13352d52234d144d2445466a9e6d366d4656023470187e6a9e34dd630d0d5d3a9e4d34452d5220406d066d36466a9e6d366d4656127d0717273747576a9e6d366d4667160826182834dd38)) (.word 0x18d34dd388d8d7d7d7d2a7e197e5d46dd456a9e4a9e3d34363a9e5d3d3546dd45345d2a8e198e4d14246d16453d536d26364656132317273746dd475d5d6a9e6a8e6d26366a7e6d266d36466a9e6a7e6d26363a9e4d346d364678dd3747456578dd576718287d36dd3746dd475d5d7d34dd376a8e6a7e6d26363a8e4d346d36466a7e34dd633a7e4d346d364678dd273747456578dd57677d36dd3746dd475d5d7d34dd37698e6a7e6d2636398e4d346d36466a7e34dd633a7e4d346d3646697e34dd63397e4d346d364678dd17273747456578dd57677d36dd3746dd475d5d7d34dd376a9e6a7e6d26363a9e4d346d36466a7e34dd633a7e4d346d3646697e34dd63397e4d346d36460d6a9e6d366d46607d0717273747456578dd57678d0818283848)) (.word 0x18d36dd3846dd48))) (.word 0x19d01dd09)) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_5_3 : Safe 0x5555556866666 1920 95 44 168798663184726930984244506489086101422080 374167257737566791668063223542583794853376151274497 :=
  (verify_ok 0x5555556866666 1920 95 44 168798663184726930984244506489086101422080 374167257737566791668063223542583794853376151274497 (.node 9 2
(.word 0x123dd) (.node 9 1
(.node 9 0
(.node 6 4
(.node 8 6
(.node 8 5
(.node 8 4
(.node 8 3
(.word 0x189dd) (.node 8 2
(.word 0x189dd) (.node 8 1
(.node 8 0
(.node 7 6
(.word 0x17d6a7e23dd62687e6d606d1636277d23dd275d46dd452d3a7e4d34426d266d36567d01dd075d46dd45187e5d3d0d1d10314d40514d344d54146d066d166d36567d07172737477d23dd273a7e687e6d606d16367d01dd70187e6a7e6d266d36167d071727373d46dd432d24ae4d34426d26363d34ae4d24436d365679dd2779dd374757) (.node 7 4
(.word 0x146dd) (.node 7 5
(.node 7 3
(.node 7 2
(.node 7 1
(.node 0 7
(.node 3 2
(.node 1 0
(.node 6 5
(.node 6 3
(.word 0x4dab97574b534077500750448f407740c4df87448f40c4d3450901454b57574b4b5cfdee7df5bdfaddfd15fe7656f73f617f9db2bfcaeac6c2def5ef79f7b9fa6bfcec6c2dafded7df4d3f8d85bdf3d74fe36ba7f0b9b2b8b577faaffd7e7ecfcf3b67e795b5a5b3fbd9fbecaff1b0b0a7ed9bab4f7fa6ffdbf9e9faf1b4fcf85b5a5853f6d5853f6cdc5bd8126a009268a2828a12e80ee82868dcfd0174145494f40cf44cd4b4b4b574077414f5cfdee7df5bdfaddfd11fe7656f73f657f9db2bfcaeac6c2def5ef79f7b9fa6bfcec6c2dafded7df4d3f8d85bdf3d64fe36b27f0b9b2b8b577faaffd7e7ecfcf3b47e795b5a5b3fbd9fbecaff1b0b0a7ed9bab4f7fb7f3d767e36bb3f0b4b0a7edab0a7ed9b8b7b031d135d05151d3d135d1535024d40124d14524d2445346d066d166d26) (.word 0x16d01dd065d23dd255d2d1d21153d4d1d1423dd241334ae1d23dd12137e1d123d03134d1424343d34ae3d2d75efbabfd97feabff7397d5cda58db9fbdcfbef73f575f9dab9fcac6c2d9fdecfdf571f8d85bbf3d7c7e36ae3f0b9b7b6b7be7bdebdeede92ff3b2b1b6befbdcfd757e76ba7f2b9b7b9fa6afced34fe563616bebf5f3fa6bfcecad7e7e9bdf3b4def95a5b6bfdbf9ef72f1b4f1f85b5b7f3dae5e36d3df0b4b362ed9bab7b8b02301d124d405d5042431d311d411525353d2d1d1246dd241346dd34456d061623dd26)) (.word 0x15d5d5d5d6d3d1d3146dd341623dd2636ae2d6d01dd601d611246dd24344d4d3d0d30401d311423dd244d01dd042d027e021d12141d2d124d14243d033d13346d1626360515253546dd45)) (.word 0x1087e)) (.word 0x12a7e)) (.word 0x17d)) (.word 0x17d)) (.word 0x17d)) (.word 0x17d)) (.word 0x17d)))) (.word 0x18d)) (.word 0x18d)))) (.node 8 3
(.node 8 2
(.word 0x18d01dd80198e7d7d7d7d5d5d6a8e23dd622a8e4a7e187e2d12423d133d43236d263625356a8e6d266d3656172737477d7d7d7d2a7e097e6a8e23dd265d187e1d121d31154d187e1d211424ae423d133d43356d26366a8e6d266d36560123701727377d23dd277d3a7e187e3a8e5d497e4d404d14453d53232a8e3d326d62366a8e6d266d36561343177d097e287e6a8e23dd265d5d4a7e1d4d412d12423d133d4325354a7e4d244d3445366a8e6d266d3656230470197e6a8e23dd620d4a7e4d424d43406d0636147d0717273747576a8e6d266d3667168d0818) (.word 0x18d8d3a8e7d7d7d7d5d5d6d01dd60098e497e387e0d03401d311d41016d0616698e6d606d16260515698e6d606d1656071737477d7d7d7d2a7e097e6d01dd065d4d387e3d0334049e401d311d4115387e3d033d13356d0616698e6d066d1626698e6d066d16560123701727377d7d7d2a7e087e6d01dd065d497e3d23ae324d43401d311d4115497e4d044d144516698e6d066d1626698e6d066d165601247017273a7e2d5d2d3d23354d5442698e6d606d1626698e6d606d6156347d01dd70197e187e198e5d4a7e4d424d34451d5101098e1d106d6016698e6d606d165613417d071727374757698e6d606d1667360818)) (.word 0x18d23dd28))) (.node 8 4
(.word 0x18d23dd288d8d7d7d7d7d2a7e097e5d46dd453a8e5d387e3d303d133546dd45345d5d2d4d01dd401d411224ae24387e3d303d13340515387e3d033d13356d166d26365601237017273746dd475d5d6a7e3a8e4d34746d266d36456578dd576708188d01dd087d7d7d7d2a7e097e5d46dd45198e5d187e1d121d311546dd54145d187e1d121d31154d049e04187e1d121d311446dd2446dd34456d061623dd26198e5d5d187e1d123d1315350d5d187e3d131d12513d53304d0445146d066d16365601237017273746dd475d5d687e198e4d14746d166d266d36456578dd57678d08182838) (.word 0x18d8d8d8d5d7d6a8e23dd62698e6d606d163627657d7d7d7d2a7e097e5d5d6a8e23dd264d6d01dd601d611424ae24698e6d606d61263d433615356a8e23dd26698e6d066d1636560123701727377d23dd273a7e5d497e4d404d14456a8e698e6d606d1662698e6d606d163656347d01dd70197e5d4a7e4d244d34456a8e23dd62698e6d606d163656147d0717273747575d6a8e6d266d366578dd576708182838))) (.node 8 4
(.word 0x146dd) (.node 8 5
(.node 8 3
(.node 8 2
(.node 8 1
(.node 0 8
(.node 7 6
(.word 0x178dd) (.node 7 4
(.word 0x146dd) (.node 7 5
(.node 7 3
(.node 7 2
(.node 7 1
(.node 0 7
(.node 3 2
(.node 1 0
(.node 6 5
(.node 6 3
(.node 6 2
(.word 0x15d23dd254d5d5d4d4d7b9fb9dfd6efef7cf6d778db6b7c2eae2cadcfdee7df73dfa63fcac6c2dafded7df4d5f8d85bdf3d757e36babf0b9b8b3b779fabdfddf9edaef1b6d6f85d595b3fbd9fbe9abf1b0b77e7aeafc6d757e1736769eff6fe7aecfc6d767e1696467db56467db3716f65a047a605a247a268082a0a25aa4487a866ababa9a9a7a1a60803a622847ba489a03ba08293c9a08283a5a249a28487a26680a2a47ba4aba03ba0a1a093c5a1aff021d124d4214405d05151d2d125d51253d033d1335456d066d16) (.word 0x4dab9b40774185a79757574b5ef9ef7af73f7b5fbd64ff37165636e7df73dfb9dfd31fe765636b7bf5bbfa6b7cecadee7ed2df3b6d6f95d5c585a7bfd37fedfcf67d78da3cfc2dad2db7bedaff67d7a58db7f3d9f5e36cedf0b6bab5dbfaebfd5f5e9676bf3f57d79dab9fcadaddf9eefaf553f958dbbcfd95be76e75f2b0b1a5ed8bab9b7b021d124d04504d2452451d51146d06163d033d133d5334)) (.word 0x16d6d5d23dd255d5d4d0d40501d41155d01dd054d4d4d73f7b9f7dcf7ee77f4c7f9d958d85b5fbdafbef73f4d5f9da69fcac6c2d6f7ef7cf5d3f8dae9fc2cac98fb6ae6e2d3dfe9bff6fe7abcfc6d5e7e16d696cfef67efbbcfd9d7e76ce7f2b1b0b263ed8bab57dfbbf3d74fe36ba7f0b2b263edab263ed8b9b7b2d023d302d123d1340245d50341d411525354d4d3d0d30401d311446dd2446dd3445061623dd26)) (.word 0x15d5d6d23dd264d24ae2d62243d4336253546dd45)) (.word 0x1097e)) (.word 0x12a7e)) (.word 0x17d)) (.word 0x17d)) (.word 0x17d)) (.word 0x17d)) (.word 0x17d)))) (.word 0x18d)) (.word 0x18d)) (.word 0x18d)) (.word 0x18d)) (.word 0x18d)))) (.word 0x14a9e)) (.word 0x19d)) (.word 0x19d))) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma run44_5 : Covered 44 0x5555556866666 := by
  refine ⟨1920,95,374167257733482074037016177065150395475659667292161,by unfold Start; decide +kernel,?_⟩
  exact
    (fork 10 6 (by decide) (by decide)
    (fork 10 5 (by decide) (by decide)
    (fork 10 4 (by decide) (by decide)
    (fork 10 3 (by decide) (by decide)
    (fork 10 2 (by decide) (by decide)
    (fork 10 1 (by decide) (by decide)
    (verify_ok 0x5555556866666 1920 95 44 171502312928153295108334167602674173739008 374167257733482074037016177065150395475659667292161 (.word 0x1ad) (by decide +kernel))
    (fork 10 0 (by decide) (by decide)
    (verify_ok 0x5555556866666 1920 95 44 170141183460469541254480669172947092505600 374167257736204332972383684772857392335113821372417 (.word 0x1ad) (by decide +kernel))
    (fork 9 6 (by decide) (by decide)
    (fork 9 5 (by decide) (by decide)
    (fork 9 4 (by decide) (by decide)
    (fork 9 3 (by decide) (by decide)
    (fork 9 2 (by decide) (by decide)
    piece44_5_1
    piece44_5_2)
    piece44_5_3)
    (verify_ok 0x5555556866666 1920 95 44 168796004728735361152496393031956327038976 374167257737568120896059008458459004221970668602369 (.word 0x19d24dd2934dd39) (by decide +kernel)))
    (verify_ok 0x5555556866666 1920 95 44 168790687816752221470115311872236624805888 374167257737570779352050578309091971924560596452353 (.word 0x19d34dd399d23dd298d36dd3846dd485d5d5d8d34dd387d7d2a7e3a9e46dd34397e3d303d133623273746dd474879dd6735457589dd58688d36dd3846dd485d8d34dd387d7d8d26dd2836dd38273746dd474879dd677589dd5868293949) (by decide +kernel)))
    (verify_ok 0x5555556866666 1920 95 44 168780053992785787400627170743220019658752 374167257737576096264033872696199031893857499366401 (.word 0x19d36dd3946dd49) (by decide +kernel)))))
    (verify_ok 0x5555556866666 1920 95 44 163335536122050771985213177024243008798720 374167257738926591907751192480564389194636678152193 (.word 0x1ad02dd0a12dd1a) (by decide +kernel)))
    (verify_ok 0x5555556866666 1920 95 44 152446500380580741154385189023476472610816 374167257744371109778486207895978383476426203480065 (.word 0x1ad13dd1a23dd2a) (by decide +kernel)))
    (verify_ok 0x5555556866666 1920 95 44 130668428897640679492724602461824879689728 374167257755260145519956238726810982037311260213249 (.word 0x1ad24dd2a34dd3a) (by decide +kernel)))
    (verify_ok 0x5555556866666 1920 95 44 87112285931760556131633720847601386913792 374167257777038217002896300426241277089883160068097 (.word 0x1ad34dd3aad23dd2aad12dd1a9d36dd3946dd495d9d34dd398d8d9d26dd2936dd39283846dd84498add86859add59692a3a4a) (by decide +kernel)))
    (verify_ok 0x5555556866666 1920 95 44 0 374167257820594359968776733196784116323261054205953 (.word 0x1ad36dd3a46dd4a) (by decide +kernel)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma piece44_6_1 : Safe 0x5555555666678 1984 60 44 0 374167257820604995090975954281886376264489601351681 :=
  (verify_ok 0x5555555666678 1984 60 44 0 374167257820604995090975954281886376264489601351681 (.node 10 5
(.node 10 4
(.node 10 3
(.node 10 2
(.node 10 1
(.word 0x19d45dd499d34dd399d23dd298d45dd488d34dd388d498e7d45dd477d7d397e287e5d253527376d45dd46576e3a9e4d34645d255d355678dd37475745287d45dd477d34dd37487e6d45dd46576e398e4d34645d255d3556456d45dd466d34dd36476e387e4d345d35452d576e5d355d455269dd2636465679dd2737475789dd283848588d45dd488d34dd388d23dd287d45dd477d34dd37487e6d45dd46576e398e4d34645d255d3556456d45dd466d34dd36476e387e4d345d3545576e34dd53376e4d345d354536465678dd273747577d45dd477d34dd377d23dd276d45dd466d34dd36476e387e4d345d3545576e34dd53376e4d345d35453646561d6d45dd46576e5d255d355d45565179dd172737475789dd18283848580d8d45dd488d34dd388d23dd287d45dd477d34dd376d45dd46576e5d255d355d45564757384858509d091929394959ad0a) (.word 0x19d45dd499d34dd399d23dd298d45dd488d34dd388d498e7d45dd477d7d397e287e5d253527376d45dd46576e3a9e4d34645d255d355678dd37475745287d45dd477d34dd37487e6d45dd46576e398e4d34645d255d3556456d45dd466d34dd36476e387e4d345d35452d576e5d355d455269dd2636465679dd2737475789dd283848588d45dd488d34dd388d23dd287d45dd477d34dd37487e6d45dd46576e398e4d34645d255d3556456d45dd466d34dd36476e387e4d345d3545576e34dd53376e4d345d354536465678dd273747571d1d7d45dd477d34dd377d23dd276d45dd46576e5d355d45567add2737475751718add18283848589add1929394959)) (.word 0x19d45dd499d34dd399d4a9e8d45dd488d8d3a8e298e7d6d6d6d3a6e296e4d24342636465d65475d75253528388d7d45dd477d7d3a7e287e5d253527376d45dd463d3a6e69dd64635d355679dd3747572889dd38485845298d45dd488d34dd388d498e7d45dd477d7d397e287e5d253527376d45dd46576e3a9e4d34645d255d355678dd37475745287d45dd477d34dd377d487e6d45dd462d2d276e4d6442625d255645272d2d6d45dd46256e5d355d455652627add273747578add283848589add29394959)) (.word 0x1ad23dd2a)) (.word 0x1ad34dd3a)) (.word 0x1ad45dd4a)) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma run44_6 : Covered 44 0x5555555666678 := by
  refine ⟨1984,60,374167257820604995090975954281886376264489601351681,by unfold Start; decide +kernel,?_⟩
  exact
    piece44_6_1

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma run44_7 : Covered 44 0x5555555566778 := by
  refine ⟨2016,24,374167257864166455617955562492660896549415537360897,by unfold Start; decide +kernel,?_⟩
  exact
    (verify_ok 0x5555555566778 2016 24 44 0 374167257864166455617955562492660896549415537360897 (.word 0x1ad9d8d7d6d5d465e4d434546474849a4) (by decide +kernel))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma run44_8 : Covered 44 0x5555555566688 := by
  refine ⟨2016,28,374167257864166455617955562492660896549415537360897,by unfold Start; decide +kernel,?_⟩
  exact
    (verify_ok 0x5555555566688 2016 28 44 0 374167257864166455617955562492660896549415537360897 (.word 0x1ad9d8d7d6d5d465e4d424d344546474849a4) (by decide +kernel))

lemma coveredMax {d : ℕ} (hd : d = 0x5555666666666 ∨ d = 0x5555566766666 ∨ d = 0x5555556666677 ∨ d = 0x5555555666777 ∨ d = 0x5555555567777 ∨ d = 0x5555556866666 ∨ d = 0x5555555666678 ∨ d = 0x5555555566778 ∨ d = 0x5555555566688) : Covered 44 d := by
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact run44_0
  · exact run44_1
  · exact run44_2
  · exact run44_3
  · exact run44_4
  · exact run44_5
  · exact run44_6
  · exact run44_7
  · exact run44_8

-- Every counterexample supplies a labelled graph satisfying the conditions.
lemma for_triangle (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 17 ≤ Fintype.card V)
    {A J : Finset V} (hm : Densest G A) (ca : A.card = 9)
    (cj : J.card = 11) (ej : twice G J = twice G A + 20)
    (inj : Set.InjOn f ↑(range 13)) (im : (range 11).image f = J)
    (deg : ∀ i < 11, inside G J (f i) = bound d i)
    (x : ℕ) (hx : x < 11) (dx : bound d x = 5)
    (y : ℕ) (hy : y < 11) (z : ℕ) (hz : z < 11)
    (qy : Q G f d x y) (qz : Q G f d x z) (yz : G.Adj (f y) (f z)) :
    ∃ w < 11, Q G f d x w ∧ G.Adj (f y) (f w) ∧ G.Adj (f z) (f w) := by
  have jf (i : ℕ) (hi : i < 11) : f i ∈ J := im ▸ mem_image_of_mem f (mem_range.mpr hi)
  have jx := jf x hx
  have fx : inside G J (f x) = 5 := (deg x hx).trans dx
  have sz : (J.erase (f x)).card = A.card + 1 := by rw [card_erase_of_mem jx,cj,ca]
  have val : twice G (J.erase (f x)) = twice G A + 10 := by
    have e := twice_insert G (notMem_erase (f x) J)
    rw [insert_erase jx] at e
    have u := inside_erase G jx (f x)
    simp at u
    omega
  have mn : ∀ v ∈ J.erase (f x), 5 ≤ inside G (J.erase (f x)) v := by
    intro v hv
    have e := twice_insert G (notMem_erase v (J.erase (f x)))
    rw [insert_erase hv] at e
    have u := hm ((J.erase (f x)).erase v) (by rw [card_erase_of_mem hv];omega)
    have := inside_mono G (erase_subset v (J.erase (f x))) v
    omega
  have iffQ (v : ℕ) (hv : v < 11) :
      Q G f d x v ↔ f v ∈ J.erase (f x) ∧ inside G (J.erase (f x)) (f v) = 5 := by
    have e := inside_erase G jx (f v)
    rw [deg v hv] at e
    have ne : f v ≠ f x ↔ x ≠ v := by
      exact ⟨fun t eq => t (congrArg f eq.symm),
        fun t eq => t (inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) eq.symm)⟩
    simp only [Q, mem_erase, ne, jf v hv, and_true]
    constructor
    · rintro (⟨dv,xv⟩|⟨dv,xv⟩)
      · have := mn (f v) (mem_erase.mpr ⟨ne.mpr xv,jf v hv⟩)
        exact ⟨xv,by omega⟩
      · rw [if_pos xv] at e
        exact ⟨ne.mp xv.ne.symm,by omega⟩
    · rintro ⟨xv,dv⟩
      split at e
      · exact Or.inr ⟨by omega,by assumption⟩
      exact Or.inl ⟨by omega,xv⟩
  obtain ⟨fy,dy⟩ := (iffQ _ hy).mp qy
  obtain ⟨fz,dz⟩ := (iffQ _ hz).mp qz
  obtain ⟨v,hv,dv,u,w⟩ := low_triangle G h hn hm (by omega) (by rw [card_compl];omega)
    sz val mn fy fz dy dz yz
  have q := (mem_erase.mp hv).2
  rw [← im] at q
  obtain ⟨i,hi,rfl⟩ := mem_image.mp q
  exact ⟨i,mem_range.mp hi,(iffQ i (mem_range.mp hi)).mpr ⟨hv,dv⟩,u,w⟩

omit [Fintype V] in
lemma firstFit {J : Finset V} (im : (range 11).image f = J)
    (deg : ∀ i < 11, inside G J (f i) = bound d i)
    (ind : ∀ x ∈ J, ∀ y ∈ J, inside G J x = 5 → inside G J y = 5 → ¬ G.Adj x y)
    (st : Start d r l b) : Fits G f 0 b := by
  intro i hi j hj
  refine ⟨by simp [row],fun a => ?_⟩
  rcases st.2.1 ⟨i,hi⟩ ⟨j,hj⟩ with v|u|⟨si,sj,di,dj⟩
  · exact v
  · exact False.elim (a.ne (congrArg f u))
  have jf (k : ℕ) (hk : k < 11) : f k ∈ J := im ▸ mem_image_of_mem f (mem_range.mpr hk)
  exact False.elim (ind _ (jf i si) _ (jf j sj) ((deg _ si).trans di) ((deg _ sj).trans dj) a)

lemma more (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {J : Finset V} (core : Core G J) (small : J.card < Fintype.card V) :
    ∃ x ∉ J, 5 ≤ inside G J x := by
  obtain ⟨x,hx,dx⟩ := weak_point G (strong_weak G h hn core)
    (card_pos.mp (by rw [card_compl];omega))
  have := inside_add G h x J
  exact ⟨x,mem_compl.mp hx,by omega⟩

lemma handle_small (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 17 ≤ Fintype.card V) {A U J : Finset V} (t : Layers G A U J) (ca : A.card = 9)
    (e : twice G A ≤ 42) : False := by
  have cj : J.card = 11 := by rw [t.second,ca]
  have co : Core G J := ⟨card_pos.mp (by omega),fun v hv => le_trans (by decide) (t.deg₂ v hv)⟩
  obtain ⟨x,hx,dx⟩ := more G h hn co (by omega)
  have cx : Core G (insert x J) := by
    refine ⟨⟨x,mem_insert_self _ _⟩,fun v hv => ?_⟩
    have := inside_mono G (subset_insert x J) v
    rcases mem_insert.mp hv with rfl|hz
    · omega
    · exact (co.2 _ hz).trans this
  obtain ⟨y,hy,dy⟩ := more G h hn cx (by rw [card_insert_of_notMem hx];omega)
  simp only [mem_insert,not_or] at hy
  have hi (z : V) (_ : z ∈ J) : inside G J z ≤ 8 := by
    have := inside_add G h z J
    omega
  obtain ⟨d,ds,k⟩ := degree_cases G cj (by rw [t.edges₂];omega) t.deg₂ hi t.independent
  obtain ⟨r,l,b,st,ok⟩ := covered ds
  obtain ⟨g,inj,im,gx,gy,deg,ord⟩ := ordered_block G (n:=11) J (bound d) k hx hy.2 (Ne.symm hy.1)
  refine ok G g ?_ (firstFit G im deg t.independent st)
  refine ⟨inj,fun i hi => (st.1 ⟨i,hi⟩).1,fun i hi => (st.1 ⟨i,hi⟩).2,?_,?_,
    fun _ _ p => order_ok G ord p,for_triangle G h hn n t.max₀ ca cj t.edges₂ inj im deg,
    fun S hs => (t.max₀ S (hs.trans ca.symm)).trans e,?_,fun q => by contradiction,?_⟩
  · intro i hi
    by_cases w : i < 11
    · rw [show spanMask i = 2047 by simp [spanMask,show i ≠ 12 by omega],
        show points 2047 = range 11 from full 11 (by decide),im,deg i w]
    rcases show i = 11 ∨ i = 12 by omega with rfl|rfl
    · rw [span_points (Or.inl rfl),im,gx,st.2.2.1]
      exact dx
    · change g 12 = y at gy
      rw [span_points (Or.inr rfl),show range 12 = insert 11 (range 11) from range_add_one,
        image_insert,im,gx,gy,st.2.2.2]
      exact dy
  · intro i hi
    rw [im,deg i hi]
  · intro S hs hc
    have := extend_core_bound G h hn t.max₀ S ⟨S,Subset.rfl,hc⟩ (by omega)
    omega
  · rintro i (rfl|rfl)
    · exact st.2.2.1.ge
    exact st.2.2.2.ge

lemma handle_max (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 17) {A : Finset V} (hm : Densest G A) (ca : A.card = 9)
    (e : twice G A = 44) : False := by
  have m : ∃ B : Finset V, B.card = 8 ∧ twice G B = 36 := by
    have a := degree_count G h A
    have b := degree_count G h Aᶜ
    rw [cut_symm,card_compl] at b
    exact ⟨Aᶜ,by rw [card_compl];omega,by omega⟩
  obtain ⟨J,x,hx,cj,ej,lo,dx,best⟩ := Opt.choose G h hn n m
  have ind : ∀ u ∈ J, ∀ v ∈ J, inside G J u = 5 → inside G J v = 5 → ¬ G.Adj u v :=
    fun _ hu _ hv => independent_roots G hm (by omega) (by omega) hu hv
  have cx : Core G (insert x J) := by
    refine ⟨⟨x,mem_insert_self _ _⟩,fun v hv => ?_⟩
    have := inside_mono G (subset_insert x J) v
    rcases mem_insert.mp hv with rfl|hz
    · omega
    · have := lo v hz; omega
  obtain ⟨y,hy,dy⟩ := more G h hn cx (by rw [card_insert_of_notMem hx];omega)
  simp only [mem_insert,not_or] at hy
  have hi (z : V) (_ : z ∈ J) : inside G J z ≤ 8 := by have := inside_add G h z J; omega
  obtain ⟨d,ds,k⟩ := degree_cases64 G cj ej lo hi ind
  obtain ⟨r,l,b,st,ok⟩ := coveredMax ds
  obtain ⟨g,inj,im,gx,gy,deg,ord⟩ := ordered_block G (n:=11) J (bound d) k hx hy.2 (Ne.symm hy.1)
  have im' : (range 12).image g = insert x J := by
    rw [show range 12 = insert 11 (range 11) from range_add_one,image_insert,im,gx]
  refine ok G g ?_ (firstFit G im deg ind st)
  refine ⟨inj,fun i hi => (st.1 ⟨i,hi⟩).1,fun i hi => (st.1 ⟨i,hi⟩).2,?_,?_,
    fun _ _ p => order_ok G ord p,for_triangle G h hn (by omega) hm ca cj (by omega) inj im deg,
    fun S hs => (hm S (hs.trans ca.symm)).trans e.le,?_,?_,?_⟩
  · intro i hi
    by_cases w : i < 11
    · rw [show spanMask i = 2047 by simp [spanMask,show i ≠ 12 by omega],
        show points 2047 = range 11 from full 11 (by decide),im,deg i w]
    rcases show i = 11 ∨ i = 12 by omega with rfl|rfl
    · rw [span_points (Or.inl rfl),im,gx,st.2.2.1,dx]
    · change g 12 = y at gy
      rw [span_points (Or.inr rfl),im',gy,st.2.2.2]
      exact dy
  · intro i hi
    rw [im,deg i hi]
  · intro S hs hc
    have := extend_core_bound G h hn hm S ⟨S,Subset.rfl,hc⟩ (by omega)
    omega
  · intro _
    rw [im,im']
    exact ⟨ej,by rw [twice_insert G hx,ej,dx],lo,best⟩
  · rintro i (rfl|rfl)
    · exact st.2.2.1.ge
    exact st.2.2.2.ge

lemma conclusion (h : Eight G) (n : 16 ≤ Fintype.card V ∧ Fintype.card V ≤ 18) :
    ∃ part : V → Bool, IsInternal G part := by
  by_contra hn
  by_cases small : Fintype.card V = 16
  · exact sixteen G h hn small
  obtain ⟨A,U,J,t⟩ := layers_of_no_internal G h hn n.1
  have ca : A.card = 9 := by rw [t.order];omega
  by_cases u : twice G A ≤ 42
  · exact handle_small G h hn (by omega) t ca u
  have cap := core_cap G h hn A ⟨A,Subset.rfl,t.core⟩ (by rw [card_compl];omega)
  obtain ⟨k,hk⟩ := twice_even G A
  exact handle_max G h hn (by omega) t.max₀ ca (by omega)

end Census
end
end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular
open scoped Classical
theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1.H1 := by
  intro V _ G n deg
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at n
  exact Census.conclusion G (eight_of_card G deg) n
