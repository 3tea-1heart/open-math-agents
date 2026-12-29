import OMAReductions.R_atsp_subtour_factor_two_R1

-- Credit: @qwe75983 with OpenAI Codex

namespace Tour

open Finset
noncomputable section

variable {V : Type} (c : V → V → ℝ)

def cost (x : V) : List V → V → ℝ
  | [], z => c x z
  | y :: t, z => c x y + cost y t z

lemma via (x y z : V) (s t : List V) :
    cost c x (s ++ y :: t) z = cost c x s y + cost c y t z := by
  induction s generalizing x with
  | nil => rfl
  | cons u s ih => simp only [List.cons_append, cost, ih, add_assoc]

lemma shorten (ht : ∀ x y z, c x z ≤ c x y + c y z)
    {s t : List V} (h : s.Sublist t) (x z : V) :
    cost c x s z ≤ cost c x t z := by
  induction h generalizing x with
  | slnil => exact le_rfl
  | cons u h ih =>
    refine (ih x).trans ?_
    rw [cost]
    rename_i s t
    cases t with
    | nil => exact ht x u z
    | cons v l =>
      rw [cost, cost, ← add_assoc]
      exact add_le_add_left (ht x u v) _
  | cons_cons u h ih =>
    rw [cost, cost]
    exact add_le_add_right (ih u) _

lemma list_sum (n : ℕ) (p : Fin (n+1) → V) (z : V) :
    cost c (p 0) (List.ofFn fun i : Fin n => p i.succ) z =
      (∑ i : Fin n, c (p i.castSucc) (p i.succ)) + c (p (Fin.last n)) z := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    rw [List.ofFn_succ, cost, Fin.sum_univ_succ, add_assoc (c _ _)]
    exact congrArg (c (p 0) (p (Fin.succ 0)) + ·) (ih fun i => p i.succ)

lemma cycle_eq (n : ℕ) (p : Fin (n+1) → V) :
    (∑ i : Fin (n+1), c (p i) (p ⟨(i.val+1)%(n+1), Nat.mod_lt _ (by omega)⟩)) =
      cost c (p 0) (List.ofFn fun i : Fin n => p i.succ) (p 0) := by
  rw [list_sum, Fin.sum_univ_castSucc]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    congr 2
    apply Fin.ext
    exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
  · congr 2
    apply Fin.ext
    exact Nat.mod_self _

lemma perm_list {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (hall : ∀ v, v ∈ l) : ∃ p : Equiv.Perm (Fin n), List.ofFn p = l := by
  have he : l.toFinset = univ := by ext; simp [hall]
  have len : n = l.length := by
    simp only [← List.toFinset_card_of_nodup hl, he, card_univ, Fintype.card_fin]
  let g : Fin n → Fin n := fun i => l.get (Fin.cast len i)
  have eq : List.ofFn g = l := by
    conv_rhs => rw [← List.ofFn_get l]
    exact (List.ofFn_congr len.symm l.get).symm
  have hs : Function.Surjective g := fun v => List.mem_ofFn.mp (eq.symm ▸ hall v)
  exact ⟨Equiv.ofBijective g (Finite.surjective_iff_bijective.mp hs), eq⟩

lemma hamilton {n : ℕ} (d : Fin n → Fin n → ℝ)
    (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (x : Fin n) (s : List (Fin n)) (hs : ∀ y, y ∈ x :: s) :
    ∃ p : Equiv.Perm (Fin n), ∀ hn : 0 < n,
      (∑ i : Fin n, d (p i) (p ⟨(i.val+1)%n, Nat.mod_lt _ hn⟩)) ≤ cost d x s x := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ n =>
    let t := (s.filter fun y => y != x).dedup
    have ht' : (x :: t).Nodup := by simp [t, List.nodup_dedup]
    have all : ∀ y, y ∈ x :: t := by
      intro y
      by_cases h : y = x
      · simp [h]
      simpa [t,h] using hs y
    obtain ⟨p, hp⟩ := perm_list _ ht' all
    rw [List.ofFn_succ, List.cons.injEq] at hp
    refine ⟨p, fun hn => ?_⟩
    rw [cycle_eq, hp.1, hp.2]
    exact shorten d ht ((List.dedup_sublist _).trans List.filter_sublist) x x

variable [Fintype V] [DecidableEq V]

def weight (r : V → V → ℕ) : ℝ := ∑ i, ∑ j, c i j * r i j

/-- Unused arcs after a walk from x to y via s. Arcs into unvisited vertices
are untouched. The balance equation remembers the two endpoints. -/
structure PartialTour (m r : V → V → ℕ) (x : V) (s : List V) (y : V) : Prop where
  bal : ∀ i, (∑ j, r i j) + (if i = x then 1 else 0) =
    (∑ j, r j i) + (if i = y then 1 else 0)
  keep : ∀ j, j ≠ x → j ∉ s → j ≠ y → ∀ i, r i j = m i j
  bill : cost c x s y + weight c r = weight c m

variable {c} {m r : V → V → ℕ} {x y : V} {s : List V}

lemma rotate (h : PartialTour c m r x s x) {u : V} (hu : u ∈ x :: s) :
    ∃ l, PartialTour c m r u l u := by
  rcases List.mem_cons.mp hu with rfl | hu
  · exact ⟨s,h⟩
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hu
  refine ⟨b ++ x :: a, ⟨?_,?_,?_⟩⟩
  · intro i
    have hh := h.bal i
    omega
  · intro j hj hn _ i
    simp only [List.mem_append, List.mem_cons] at hn
    have ne : j ≠ x := fun e => hn (.inr (.inl e))
    apply h.keep j ne _ ne i
    simp only [List.mem_append, List.mem_cons]
    tauto
  · rw [via, add_comm (cost c u b x), ← via]
    exact h.bill

def mass (r : V → V → ℕ) : ℕ := ∑ i, ∑ j, r i j

lemma stuck
    (h : PartialTour c m r x s y)
    (least : ∀ (t : V → V → ℕ) (a : V) (l : List V) (b : V),
      PartialTour c m t a l b → mass r ≤ mass t) (z : V) : r y z = 0 := by
  by_contra hn
  let t (i j : V) := r i j - (if i = y then if j = z then 1 else 0 else 0)
  have diff (i j : V) :
      r i j = t i j + (if i = y then if j = z then 1 else 0 else 0) := by
    unfold t
    split_ifs <;> subst_vars <;> omega
  have row (i : V) : (∑ j, r i j) = (∑ j, t i j) + (if i = y then 1 else 0) := by
    simp_rw [diff i, sum_add_distrib]
    by_cases hi : i = y <;> simp [hi]
  have col (j : V) : (∑ i, r i j) = (∑ i, t i j) + (if j = z then 1 else 0) := by
    simp_rw [fun i => diff i j, sum_add_distrib]
    simp
  have sub : mass r = mass t + 1 := by
    unfold mass
    simp_rw [row]
    simp [sum_add_distrib]
  have w : weight c r = weight c t + c y z := by
    unfold weight
    simp_rw [diff, Nat.cast_add, mul_add, sum_add_distrib]
    simp [apply_ite Nat.cast, mul_ite, sum_ite_irrel]
  have h' : PartialTour c m t x (s ++ [y]) z := by
    constructor
    · intro i
      have hh := h.bal i
      rw [row,col] at hh
      omega
    · intro j hx hs hz i
      simp only [List.mem_append, List.mem_singleton, not_or] at hs
      simpa only [diff i j, if_neg hz, ite_self, add_zero] using h.keep j hx hs.1 hs.2 i
    · rw [via, cost]
      rw [← h.bill,w]
      ring
  have := least t x (s ++ [y]) z h'
  omega

/-- Minimize the number of remaining arcs. A free endpoint could still
move, so the walk closes. Rotating then excludes any outgoing arc from
its vertex set to an unvisited vertex. -/
theorem covering_walk (root : V) (diag : ∀ u, c u u = 0)
    (pos : ∀ u v, 0 ≤ c u v)
    (balanced : ∀ i, ∑ j, m i j = ∑ j, m j i)
    (cut : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      0 < ∑ i ∈ S, ∑ j ∈ univ \ S, m i j) :
    ∃ (u : V) (l : List V), (∀ i, i ∈ u :: l) ∧ cost c u l u ≤ weight c m := by
  classical
  let feasible (k : ℕ) := ∃ (r : V → V → ℕ) (x : V) (s : List V) (y : V),
    PartialTour c m r x s y ∧ mass r = k
  have init : ∃ k, feasible k := by
    refine ⟨mass m, m, root, [], root, ⟨?_, ?_, ?_⟩, rfl⟩
    · intro i
      rw [balanced i]
    · intros
      rfl
    · rw [cost, diag, zero_add]
  obtain ⟨r,x,s,y,h,hm⟩ := Nat.find_spec init
  have least (t : V → V → ℕ) (a : V) (l : List V) (b : V)
      (ht : PartialTour c m t a l b) : mass r ≤ mass t := by
    rw [hm]
    exact Nat.find_min' init ⟨t,a,l,b,ht,rfl⟩
  have eq : y = x := by
    by_contra hy
    have hy' := h.bal y
    simp [stuck h least, hy] at hy'
  subst y
  let S := (x :: s).toFinset
  have full : S = univ := by
    by_contra ne
    have hc := cut S ⟨x, List.mem_toFinset.mpr List.mem_cons_self⟩ ne
    obtain ⟨u,hu,ho⟩ := exists_ne_zero_of_sum_ne_zero hc.ne'
    obtain ⟨v,hv,hp⟩ := exists_ne_zero_of_sum_ne_zero ho
    obtain ⟨l,hl⟩ := rotate h (List.mem_toFinset.mp hu)
    have hv' : v ≠ x ∧ v ∉ s := by simpa [S] using hv
    exact hp ((h.keep v hv'.1 hv'.2 hv'.1 u).symm.trans (stuck hl least v))
  refine ⟨x,s,fun i => List.mem_toFinset.mp (full.symm ▸ mem_univ i : i ∈ S), ?_⟩
  rw [← h.bill]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ =>
    sum_nonneg fun j _ => mul_nonneg (pos i j) (Nat.cast_nonneg _))

end
end Tour

theorem OMA.solution : OMA.R_atsp_subtour_factor_two_R1.H1 := by
  intro n hn c hc m _ hout hin hcut
  obtain ⟨x,s,hs,hle⟩ := Tour.covering_walk (m := m) (⟨0,by omega⟩ : Fin n)
    hc.1.1.1 hc.1.1.2.1 (fun i => (hout i).trans (hin i).symm)
    (fun S hS ne => lt_of_lt_of_le (by decide : 0 < 2) (hcut S hS ne))
  obtain ⟨p,hp⟩ := Tour.hamilton c hc.1.1.2.2 x s hs
  exact (hc.1.2.2 p).trans ((hp (by omega)).trans hle)
