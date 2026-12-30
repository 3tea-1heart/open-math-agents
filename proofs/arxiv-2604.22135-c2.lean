import OMAStatements.S_arxiv_2604_22135_c2

namespace OMA.P_arxiv_2604_22135_c2
open OMA.S_arxiv_2604_22135_c2 BinaryTree

abbrev T := BinaryTree Unit

def sz : T → ℕ
  | .nil => 0
  | .node _ l r => sz l + sz r + 1

/-- length of the left spine -/
def fa : T → ℕ
  | .nil => 0
  | .node _ l _ => fa l + 1

/-- distance of the last entry from the maximum -/
def lb : T → ℕ
  | .nil => 0
  | .node _ _ .nil => 0
  | .node _ l r => sz l + 1 + lb r

def Ok (m : ℕ) : T → Prop
  | .nil => True
  | .node _ l r => Ok m l ∧ Ok m r ∧ lb l + 1 ≤ m ∧ (r ≠ .nil → sz l + fa r ≤ m)

def w : T → List ℕ
  | .nil => []
  | .node _ l r => (w l).map (· + sz r) ++ (sz l + sz r) :: w r

lemma sz_eq (t : T) : sz t = t.numNodes := by
  induction t with
  | nil => rfl
  | node u l r h1 h2 => simp [sz, h1, h2, BinaryTree.numNodes]

lemma sz_eq_zero {t : T} : sz t = 0 ↔ t = .nil := by
  cases t <;> simp [sz]

lemma lb_node {u : Unit} {l r : T} (h : r ≠ .nil) : lb (.node u l r) = sz l + 1 + lb r := by
  cases r with
  | nil => exact absurd rfl h
  | node => rfl

lemma lb_node_nil {u : Unit} {l : T} : lb (.node u l .nil) = 0 := rfl

lemma fa_pos {t : T} (h : t ≠ .nil) : 1 ≤ fa t := by
  cases t with
  | nil => exact absurd rfl h
  | node => simp [fa]

lemma fa_le (t : T) : fa t ≤ sz t := by
  induction t with
  | nil => simp [fa, sz]
  | node u l r h1 h2 => simp only [fa, sz]; omega

lemma lb_lt {t : T} (h : t ≠ .nil) : lb t + 1 ≤ sz t := by
  induction t with
  | nil => exact absurd rfl h
  | node u l r h1 h2 =>
    by_cases hr : r = .nil
    · subst hr; simp [lb, sz]
    · have := h2 hr
      rw [lb_node hr]; simp only [sz]; omega

lemma w_length (t : T) : (w t).length = sz t := by
  induction t with
  | nil => rfl
  | node u l r h1 h2 => simp [w, sz, h1, h2]; omega

lemma w_lt (t : T) : ∀ x ∈ w t, x < sz t := by
  induction t with
  | nil => simp [w]
  | node u l r h1 h2 =>
    intro x hx
    simp only [w, List.mem_append, List.mem_map, List.mem_cons] at hx
    simp only [sz]
    rcases hx with ⟨y, hy, rfl⟩ | rfl | hx
    · have := h1 y hy; omega
    · omega
    · have := h2 x hx; omega

lemma w_nodup (t : T) : (w t).Nodup := by
  induction t with
  | nil => simp [w]
  | node u l r h1 h2 =>
    simp only [w]
    rw [List.nodup_append]
    refine ⟨h1.map (fun a b h => by simpa using h), ?_, ?_⟩
    · rw [List.nodup_cons]
      exact ⟨fun h => by have := w_lt r _ h; omega, h2⟩
    · intro a ha b hb
      simp only [List.mem_map, List.mem_cons] at ha hb
      obtain ⟨y, hy, rfl⟩ := ha
      have := w_lt l y hy
      rcases hb with rfl | hb
      · omega
      · have := w_lt r b hb; omega

lemma perm_range_iff {l : List ℕ} {n : ℕ} :
    l.Perm (List.range n) ↔ l.length = n ∧ l.Nodup ∧ ∀ x ∈ l, x < n := by
  constructor
  · intro h
    exact ⟨by simpa using h.length_eq, h.nodup_iff.2 List.nodup_range,
      fun x hx => by simpa using h.mem_iff.1 hx⟩
  · rintro ⟨h1, h2, h3⟩
    have : l.Subperm (List.range n) :=
      List.subperm_of_subset h2 (fun x hx => by simpa using h3 x hx)
    exact this.perm_of_length_le (by simp [h1])

lemma w_perm (t : T) : (w t).Perm (List.range (sz t)) :=
  perm_range_iff.2 ⟨w_length t, w_nodup t, w_lt t⟩

def Tr (l : List ℕ) : Prop := l.Triplewise fun x y z => ¬ (x < z ∧ z < y)

lemma w_tr (t : T) : Tr (w t) := by
  induction t with
  | nil => simp [w, Tr]
  | node u l r h1 h2 =>
    unfold Tr at *
    simp only [w]
    rw [List.triplewise_append, List.triplewise_cons]
    refine ⟨?_, ⟨?_, h2⟩, ?_, ?_⟩
    · rw [List.triplewise_map]
      exact h1.imp (fun {a b c} h => by omega)
    · refine List.pairwise_of_forall_mem_list ?_
      intro a ha b hb
      have := w_lt r _ ha
      have := w_lt r _ hb
      omega
    · intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨y, hy, rfl⟩ := ha
      rw [List.pairwise_cons]
      refine ⟨fun b hb => ?_, List.pairwise_of_forall_mem_list ?_⟩
      · have := w_lt r _ hb
        omega
      · intro b hb c hc
        have := w_lt r _ hb
        have := w_lt r _ hc
        omega
    · intro a ha
      refine List.pairwise_of_forall_mem_list ?_
      intro b hb c hc
      simp only [List.mem_map] at hb hc
      obtain ⟨y, hy, rfl⟩ := hb
      obtain ⟨z, hz, rfl⟩ := hc
      have h3 := w_lt l _ hy
      have h4 := w_lt l _ hz
      rcases List.mem_cons.1 ha with rfl | ha
      · omega
      · have := w_lt r _ ha
        omega

lemma w_head (t : T) : ∀ x ∈ (w t).head?, x + fa t = sz t := by
  induction t with
  | nil => simp [w]
  | node u l r h1 h2 =>
    intro x hx
    simp only [w, List.head?_append, List.head?_map, List.head?_cons] at hx
    cases hl : (w l).head? with
    | none =>
      have : l = .nil := by
        rw [List.head?_eq_none_iff] at hl
        rw [← sz_eq_zero, ← w_length, hl]; rfl
      subst this
      simp [w] at hx
      subst hx
      simp [fa, sz]
    | some y =>
      have := h1 y (by simp [hl])
      simp [hl] at hx
      simp only [fa, sz]; omega

lemma w_last (t : T) : ∀ x ∈ (w t).getLast?, x + 1 + lb t = sz t := by
  induction t with
  | nil => simp [w]
  | node u l r h1 h2 =>
    intro x hx
    simp only [w, List.getLast?_append, List.getLast?_cons] at hx
    by_cases hr : r = .nil
    · subst hr
      simp [w, sz] at hx
      simp [lb, sz]; omega
    · cases hl : (w r).getLast? with
      | none =>
        rw [List.getLast?_eq_none_iff] at hl
        exact absurd (sz_eq_zero.1 (by rw [← w_length, hl]; rfl)) hr
      | some y =>
        have := h2 y (by simp [hl])
        simp [hl] at hx
        rw [lb_node hr]; simp only [sz]; omega

def Rm (m : ℕ) (x y : ℕ) : Prop := x ≤ y + m ∧ y ≤ x + m

lemma w_ne_nil {t : T} (h : t ≠ .nil) : w t ≠ [] := by
  intro h'
  exact h (sz_eq_zero.1 (by rw [← w_length, h']; rfl))

lemma w_chain {m : ℕ} (hm : 1 ≤ m) (t : T) : (w t).IsChain (Rm m) ↔ Ok m t := by
  induction t with
  | nil => simp [w, Ok]
  | node u l r h1 h2 =>
    simp only [w, Ok]
    rw [List.isChain_append, List.isChain_cons, h2, List.isChain_map]
    have e : (w l).IsChain (fun a b => Rm m (a + sz r) (b + sz r)) ↔ (w l).IsChain (Rm m) := by
      have : (fun a b => Rm m (a + sz r) (b + sz r)) = Rm m := by
        funext a b; simp only [Rm, eq_iff_iff]; omega
      rw [this]
    rw [e, h1]
    have e1 : (∀ x ∈ ((w l).map (· + sz r)).getLast?, ∀ y ∈ ((sz l + sz r) :: w r).head?, Rm m x y)
        ↔ lb l + 1 ≤ m := by
      by_cases hl : l = .nil
      · subst hl; simp [w, lb, hm]
      · have h3 := w_last l
        rw [List.getLast?_eq_getLast_of_ne_nil (w_ne_nil hl)] at h3
        have h3 := h3 _ rfl
        have h4 := lb_lt hl
        rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil (w_ne_nil hl)]
        simp [Rm]; omega
    have e2 : (∀ y ∈ (w r).head?, Rm m (sz l + sz r) y) ↔ (r ≠ .nil → sz l + fa r ≤ m) := by
      by_cases hl : r = .nil
      · subst hl; simp [w]
      · have h3 := w_head r
        rw [List.head?_eq_some_head (w_ne_nil hl)] at h3
        have h3 := h3 _ rfl
        have h4 := fa_le r
        rw [List.head?_eq_some_head (w_ne_nil hl)]
        simp [Rm, hl]; omega
    rw [e1, e2]
    exact ⟨fun ⟨h1, ⟨h2, h3⟩, h4⟩ => ⟨h1, h3, h4, h2⟩, fun ⟨h1, h3, h4, h2⟩ => ⟨h1, ⟨h2, h3⟩, h4⟩⟩

lemma w_inj : ∀ t t' : T, w t = w t' → t = t' := by
  intro t
  induction t with
  | nil =>
    intro t' h
    by_contra h'
    exact w_ne_nil (Ne.symm h') h.symm
  | node u l r h1 h2 =>
    intro t' h
    cases t' with
    | nil => exact absurd h (w_ne_nil (by simp))
    | node u' l' r' =>
      have hs : sz l + sz r = sz l' + sz r' := by
        have := congrArg List.length h
        rw [w_length, w_length] at this
        simp only [sz] at this; omega
      simp only [w] at h
      have n1 : ∀ x ∈ (w l).map (· + sz r), x ≠ sz l + sz r := by
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have := w_lt l y hy; omega
      have n2 : ∀ x ∈ (w l').map (· + sz r'), x ≠ sz l + sz r := by
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have := w_lt l' y hy; omega
      rw [← hs] at h
      have key : ∀ (A B C D : List ℕ) (c : ℕ), (∀ x ∈ A, x ≠ c) → (∀ x ∈ B, x ≠ c) →
          A ++ c :: C = B ++ c :: D → A = B ∧ C = D := by
        intro A
        induction A with
        | nil =>
          intro B C D c ha hb h
          cases B with
          | nil => simpa using h
          | cons b B =>
            simp at h
            exact absurd h.1.symm (hb b (by simp))
        | cons a A ih =>
          intro B C D c ha hb h
          cases B with
          | nil =>
            simp at h
            exact absurd h.1 (ha a (by simp))
          | cons b B =>
            simp only [List.cons_append, List.cons.injEq] at h
            obtain ⟨h3, h4⟩ := h
            have := ih B C D c (fun x hx => ha x (by simp [hx])) (fun x hx => hb x (by simp [hx])) h4
            simp [h3, this.1, this.2]
      obtain ⟨h3, h4⟩ := key _ _ _ _ _ n1 n2 h
      have h5 := h2 _ h4
      subst h5
      have h6 := h1 l' (List.map_injective_iff.2 (fun a b h => by simpa using h) h3)
      rw [h6]

lemma w_surj : ∀ (n : ℕ) (l : List ℕ), l.Perm (List.range n) → Tr l → ∃ t, w t = l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl ht
    obtain ⟨h1, h2, h3⟩ := perm_range_iff.1 hl
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨.nil, (List.length_eq_zero_iff.1 h1).symm⟩
    · have hmem : n - 1 ∈ l := hl.mem_iff.2 (by simp; omega)
      obtain ⟨X, Y, rfl⟩ := List.append_of_mem hmem
      have hall : ∀ x, x < n ↔ x ∈ X ++ (n-1) :: Y := fun x => by
        rw [hl.mem_iff]; simp
      unfold Tr at ht
      rw [List.triplewise_append, List.triplewise_cons] at ht
      obtain ⟨t1, ⟨-, t2⟩, t3, -⟩ := ht
      rw [List.nodup_append, List.nodup_cons] at h2
      obtain ⟨d1, ⟨d2, d3⟩, d4⟩ := h2
      have hXY : ∀ x ∈ X, ∀ y ∈ Y, y < x := by
        intro x hx y hy
        have := t3 x hx
        rw [List.pairwise_cons] at this
        have h5 := this.1 y hy
        have h6 := h3 y (by simp [hy])
        have h7 : y ≠ n - 1 := fun h => d2 (h ▸ hy)
        have h8 : x ≠ y := d4 x hx y (by simp [hy])
        omega
      have hlen : X.length + Y.length + 1 = n := by simpa [add_assoc] using h1
      -- `Y` fills an initial interval
      have hY : ∀ y ∈ Y, y < Y.length := by
        intro y hy
        have : (Finset.range (y+1)) ⊆ Y.toFinset := by
          intro z hz
          have hz : z ≤ y := by simpa [Nat.lt_succ_iff] using hz
          have h6 := h3 y (by simp [hy])
          have h7 := (hall z).1 (by omega)
          simp only [List.mem_append, List.mem_cons] at h7
          rcases h7 with h7 | h7 | h7
          · have := hXY z h7 y hy; omega
          · exfalso
            have h7' : y ≠ n - 1 := fun h => d2 (h ▸ hy)
            omega
          · simpa using h7
        have := Finset.card_le_card this
        rw [Finset.card_range, List.toFinset_card_of_nodup d3] at this
        omega
      have hYp : Y.Perm (List.range Y.length) := perm_range_iff.2 ⟨rfl, d3, hY⟩
      have hX : ∀ x ∈ X, Y.length ≤ x := by
        intro x hx
        by_contra h
        have : x ∈ Y := hYp.mem_iff.2 (by simpa using h)
        exact absurd (hXY x hx x this) (lt_irrefl _)
      have hXe : (X.map (· - Y.length)).map (· + Y.length) = X := by
        rw [List.map_map]
        conv_rhs => rw [← List.map_id X]
        apply List.map_congr_left
        intro x hx
        have := hX x hx
        simp; omega
      have hXn : (X.map (· - Y.length)).Nodup := by
        have := d1
        rw [← hXe] at this
        exact this.of_map
      have hXp : (X.map (· - Y.length)).Perm (List.range X.length) := by
        refine perm_range_iff.2 ⟨by simp, hXn, ?_⟩
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have h6 := h3 y (by simp [hy])
        have h7 : y ≠ n - 1 := d4 y hy _ (by simp)
        have := hX y hy
        omega
      have hXt : Tr (X.map (· - Y.length)) := by
        rw [← hXe, List.triplewise_map] at t1
        exact t1.imp (fun {a b c} h => by omega)
      obtain ⟨tl, h7⟩ := ih X.length (by omega) _ hXp hXt
      obtain ⟨tr, h8⟩ := ih Y.length (by omega) _ hYp t2
      refine ⟨.node () tl tr, ?_⟩
      have s1 : sz tr = Y.length := by rw [← w_length, h8]
      have s2 : sz tl = X.length := by rw [← w_length, h7]; simp
      simp only [w]
      rw [h7, h8, s1, s2, hXe]
      congr 2; omega

/-! ### from permutations to lists -/

def L {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (π i : ℕ)

lemma L_inj {n : ℕ} : Function.Injective (L (n := n)) := by
  intro π σ h
  have := List.ofFn_injective h
  ext i
  exact congrFun this i

lemma L_perm {n : ℕ} (π : Equiv.Perm (Fin n)) : (L π).Perm (List.range n) := by
  refine perm_range_iff.2 ⟨by simp [L], ?_, ?_⟩
  · exact List.nodup_ofFn.2 (fun i j h => π.injective (Fin.ext h))
  · intro x hx
    simp only [L, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (π i).2

lemma L_surj {n : ℕ} (l : List ℕ) (h : l.Perm (List.range n)) :
    ∃ π : Equiv.Perm (Fin n), L π = l := by
  obtain ⟨h1, h2, h3⟩ := perm_range_iff.1 h
  subst h1
  let f : Fin l.length → Fin l.length := fun i => ⟨l[i], h3 _ (List.getElem_mem _)⟩
  have hf : Function.Injective f := by
    intro i j hij
    have : l[i] = l[j] := congrArg Fin.val hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff h2).1 this)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), ?_⟩
  apply List.ext_getElem
  · simp [L]
  · intro i h1 h2
    simp [L, f]

lemma L_tr {n : ℕ} (π : Equiv.Perm (Fin n)) : Tr (L π) ↔ Avoids132 π := by
  unfold Tr Avoids132 L
  rw [List.triplewise_iff_getElem]
  constructor
  · rintro h ⟨i, j, k, h1, h2, h3, h4⟩
    exact h i j k h1 h2 (by simp) (by simpa using ⟨h3, h4⟩)
  · intro h i j k h1 h2 h3 h4
    simp only [List.length_ofFn] at h3
    simp only [List.getElem_ofFn] at h4
    exact h ⟨⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, h3⟩, h1, h2, h4.1, h4.2⟩

lemma L_chain {m n : ℕ} (π : Equiv.Perm (Fin n)) :
    (L π).IsChain (Rm m) ↔ AdjacencyBound m π := by
  unfold AdjacencyBound L
  rw [List.isChain_iff_getElem]
  constructor
  · intro h i j hij
    have := h i (by simp; omega)
    simp only [List.getElem_ofFn, Rm] at this
    have e : (⟨(i:ℕ)+1, by omega⟩ : Fin n) = j := Fin.ext hij
    rw [e] at this
    rw [abs_le]
    simp only [Fin.eta] at this
    omega
  · intro h i hi
    simp only [List.length_ofFn] at hi
    have := h ⟨i, by omega⟩ ⟨i+1, hi⟩ rfl
    rw [abs_le] at this
    simp only [List.getElem_ofFn, Rm]
    omega

def Trees (m n : ℕ) : Set T := {t | sz t = n ∧ Ok m t}

lemma trees_fin (n : ℕ) : {t : T | sz t = n}.Finite := by
  have : {t : T | sz t = n} = (treesOfNumNodesEq n : Set T) := by
    ext t; simp [sz_eq]
  rw [this]; exact Finset.finite_toSet _

lemma ncard_sz (n : ℕ) : {t : T | sz t = n}.ncard = catalan n := by
  have : {t : T | sz t = n} = (treesOfNumNodesEq n : Set T) := by
    ext t; simp [sz_eq]
  rw [this, Set.ncard_coe_finset, treesOfNumNodesEq_card_eq_catalan]

lemma image_eq {m n : ℕ} (hm : 1 ≤ m) (p : List ℕ → Prop) :
    L '' {π ∈ permClass m n | p (L π)} = w '' {t ∈ Trees m n | p (w t)} := by
  ext l
  constructor
  · rintro ⟨π, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    obtain ⟨t, ht⟩ := w_surj n _ (L_perm π) ((L_tr π).2 h1)
    refine ⟨t, ⟨⟨?_, ?_⟩, ht ▸ h3⟩, ht⟩
    · rw [← w_length, ht]; simp [L]
    · rw [← w_chain hm, ht, L_chain]; exact h2
  · rintro ⟨t, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    obtain ⟨π, hπ⟩ := L_surj (n := n) (w t) (h1 ▸ w_perm t)
    refine ⟨π, ⟨⟨?_, ?_⟩, by rw [hπ]; exact h3⟩, hπ⟩
    · rw [← L_tr, hπ]; exact w_tr t
    · rw [← L_chain, hπ, w_chain hm]; exact h2

lemma ncard_eq {m n : ℕ} (hm : 1 ≤ m) (p : List ℕ → Prop) :
    {π ∈ permClass m n | p (L π)}.ncard = {t ∈ Trees m n | p (w t)}.ncard := by
  rw [← Set.ncard_image_of_injective _ L_inj, image_eq hm,
    Set.ncard_image_of_injective _ (fun t t' => w_inj t t')]

lemma A_eq {m n : ℕ} (hm : 1 ≤ m) : A m n = (Trees m n).ncard := by
  have := ncard_eq (n := n) hm (fun _ => True)
  simpa [A] using this

def st (m : ℕ) (t : T) : Fin (m + 1) × Bool :=
  (⟨min (fa t - 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩, decide (lb t = 0))

lemma stateCount_eq {m n : ℕ} (hm : 1 ≤ m) (s : Fin (m + 1) × Bool) :
    stateCount m n s = {t ∈ Trees m (n+1) | st m t = s}.ncard := by
  let q : List ℕ → Prop := fun l =>
    ((⟨min (n - l.head?.getD 0) m, Nat.lt_succ_of_le (min_le_right _ _)⟩,
      decide (l.getLast?.getD 0 = n)) : Fin (m + 1) × Bool) = s
  have h := ncard_eq (n := n + 1) hm q
  have e1 : {π ∈ permClass m (n+1) | q (L π)} = {π ∈ permClass m (n + 1) | state m π = s} := by
    ext π
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    have a1 : (L π).head?.getD 0 = π 0 := by simp [L, List.ofFn_succ]
    have a2 : (L π).getLast?.getD 0 = π (Fin.last n) := by
      rw [List.getLast?_eq_getElem?]
      have hl : (L π).length = n + 1 := by simp [L]
      rw [hl]
      simp only [L, List.getElem?_ofFn, Nat.add_sub_cancel, Nat.lt_succ_self, dif_pos, Option.getD_some]
      rfl
    simp only [q, a1, a2, state, Fin.ext_iff, Fin.val_last]
  have e2 : {t ∈ Trees m (n+1) | q (w t)} = {t ∈ Trees m (n+1) | st m t = s} := by
    ext t
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    rintro ⟨h1, -⟩
    have hne : t ≠ .nil := by rintro rfl; simp [sz] at h1
    have a1 := w_head t
    have a2 := w_last t
    rw [List.head?_eq_some_head (w_ne_nil hne)] at a1
    rw [List.getLast?_eq_getLast_of_ne_nil (w_ne_nil hne)] at a2
    have a1 := a1 _ rfl
    have a2 := a2 _ rfl
    have a3 := fa_pos hne
    simp only [q, st, List.head?_eq_some_head (w_ne_nil hne),
      List.getLast?_eq_getLast_of_ne_nil (w_ne_nil hne), Option.getD_some]
    have b1 : n - (w t).head (w_ne_nil hne) = fa t - 1 := by omega
    have b2 : ((w t).getLast (w_ne_nil hne) = n) ↔ lb t = 0 := by omega
    simp only [b1, b2]
  rw [e1, e2] at h
  exact h

end OMA.P_arxiv_2604_22135_c2

namespace OMA.P_arxiv_2604_22135_c2
open OMA.S_arxiv_2604_22135_c2 BinaryTree

/-- `r` attached at the end of the right spine of the first argument -/
def rapp : T → T → T
  | .nil, r => r
  | .node _ l s, r => .node () l (rapp s r)

lemma rapp_ne {S r : T} (hr : r ≠ .nil) : rapp S r ≠ .nil := by
  cases S <;> simp [rapp, hr]

lemma sz_rapp (S r : T) : sz (rapp S r) = sz S + sz r := by
  induction S with
  | nil => simp [rapp, sz]
  | node u l s h1 h2 => simp only [rapp, sz, h2]; omega

lemma fa_rapp {S r : T} (hS : S ≠ .nil) : fa (rapp S r) = fa S := by
  cases S with
  | nil => exact absurd rfl hS
  | node => simp [rapp, fa]

lemma lb_rapp (S : T) {r : T} (hr : r ≠ .nil) : lb (rapp S r) = sz S + lb r := by
  induction S with
  | nil => simp [rapp, sz]
  | node u l s h1 h2 =>
    simp only [rapp]
    rw [lb_node (rapp_ne hr), h2]; simp only [sz]; omega

lemma lb_le (t : T) : lb t ≤ sz t := by
  by_cases h : t = .nil
  · subst h; simp [lb]
  · have := lb_lt h; omega

lemma ok_rapp {m : ℕ} (S : T) {r : T} (hr : r ≠ .nil) :
    Ok m (rapp S r) ↔ Ok m S ∧ Ok m r ∧ (S ≠ .nil → sz S - lb S + (fa r - 1) ≤ m) := by
  have h0 := fa_pos hr
  induction S with
  | nil => simp [rapp, Ok]
  | node u l s h1 h2 =>
    simp only [rapp, Ok, h2]
    by_cases hs : s = .nil
    · subst hs
      simp [rapp, Ok, hr, sz, lb]
      have : sz l + 1 + (fa r - 1) = sz l + fa r := by omega
      rw [this]
      grind
    · have h3 := lb_lt hs
      have : sz (.node u l s) - lb (.node u l s) = sz s - lb s := by
        rw [lb_node hs]; simp only [sz]; omega
      rw [this, fa_rapp hs]
      simp [rapp_ne hr, hs]
      grind

lemma exists_rapp (t : T) (ht : t ≠ .nil) :
    ∃ S r, r ≠ .nil ∧ lb r = 0 ∧ t = rapp S r ∧ sz S = lb t := by
  induction t with
  | nil => exact absurd rfl ht
  | node u l s h1 h2 =>
    by_cases hs : s = .nil
    · subst hs
      exact ⟨.nil, .node u l .nil, by simp, rfl, rfl, rfl⟩
    · obtain ⟨S, r, h3, h4, h5, h6⟩ := h2 hs
      exact ⟨.node u l S, r, h3, h4, by simp [rapp, h5], by rw [lb_node hs, ← h6]; simp only [sz]; omega⟩

lemma rapp_inj : ∀ (S S' r r' : T), r ≠ .nil → r' ≠ .nil → lb r = 0 → lb r' = 0 →
    rapp S r = rapp S' r' → S = S' ∧ r = r' := by
  intro S
  induction S with
  | nil =>
    intro S' r r' h1 h2 h3 h4 h
    have := congrArg lb h
    rw [lb_rapp _ h1, lb_rapp _ h2, h3, h4] at this
    simp only [sz] at this
    have : S' = .nil := sz_eq_zero.1 (by omega)
    subst this
    exact ⟨rfl, h⟩
  | node u l s h1 h2 =>
    intro S' r r' h3 h4 h5 h6 h
    cases S' with
    | nil =>
      have := congrArg lb h
      rw [lb_rapp _ h3, lb_rapp _ h4, h5, h6] at this
      simp only [sz] at this
      omega
    | node u' l' s' =>
      simp only [rapp, BinaryTree.node.injEq, true_and] at h
      obtain ⟨h7, h8⟩ := h
      obtain ⟨h9, h10⟩ := h2 _ _ _ h3 h4 h5 h6 h8
      exact ⟨by rw [h7, h9], h10⟩

/-! ### finitely many states -/

abbrev St (m : ℕ) := Fin (m + 1) × Bool

/-- the pieces that take a tree in state `t` to a tree in state `s` -/
def Piece (m k : ℕ) (s t : St m) : Set (Bool × T) :=
  {e | sz e.2 = k ∧ Ok m e.2 ∧
    ((e.1 = false ∧ lb e.2 + 1 ≤ m ∧ s.1.1 = min (fa e.2) m ∧ s.2 = false ∧ k + t.1.1 + 1 ≤ m) ∨
     (e.1 = true ∧ t.2 = true ∧ s.2 = true ∧ (e.2 = .nil → s.1.1 = min (t.1.1 + 1) m) ∧
      (e.2 ≠ .nil → s.1.1 = min (fa e.2) m ∧ k - lb e.2 + t.1.1 ≤ m)))}

def TS (m n : ℕ) (s : St m) : Set T := {t ∈ Trees m n | st m t = s}

lemma TS_fin (m n : ℕ) (s : St m) : (TS m n s).Finite :=
  (trees_fin n).subset (fun _ h => h.1.1)

lemma Piece_fin (m k : ℕ) (s t : St m) : (Piece m k s t).Finite := by
  refine ((Set.finite_univ (α := Bool)).prod (trees_fin k)).subset ?_
  rintro ⟨b, e⟩ h
  exact ⟨trivial, h.1⟩

def glue (e : Bool × T) (r : T) : T :=
  if e.1 then .node () (rapp e.2 r) .nil else .node () e.2 r

lemma st_eq {m : ℕ} {t : T} {s : St m} :
    st m t = s ↔ min (fa t - 1) m = s.1.1 ∧ (lb t = 0 ↔ s.2 = true) := by
  obtain ⟨⟨s1, h1⟩, s2⟩ := s
  simp only [st, Prod.mk.injEq, Fin.mk.injEq]
  cases s2 <;> simp

lemma glue_mem {m n k : ℕ} {s t : St m} {e : Bool × T} {r : T} (hk : k < m) (hn : 0 < n)
    (he : e ∈ Piece m k s t) (hr : r ∈ TS m n t) : glue e r ∈ TS m (n + k + 1) s := by
  obtain ⟨b, e⟩ := e
  obtain ⟨h1, h2, h3⟩ := he
  obtain ⟨⟨h4, h5⟩, h6⟩ := hr
  rw [st_eq] at h6
  obtain ⟨h7, h8⟩ := h6
  have hne : r ≠ .nil := by rintro rfl; simp [sz] at h4; omega
  have hf := fa_pos hne
  have htm := t.1.2
  simp only at h1 h2 h3
  rcases h3 with ⟨rfl, c1, c2, c3, c4⟩ | ⟨rfl, c1, c2, c3, c4⟩
  · refine ⟨⟨by simp [glue, sz]; omega, ?_⟩, ?_⟩
    · simp only [glue]
      exact ⟨h2, h5, c1, fun _ => by omega⟩
    · rw [st_eq]
      simp only [glue, Bool.false_eq_true, if_false, fa, lb_node hne, c3]
      refine ⟨by omega, by simp⟩
  · have h9 : lb r = 0 := h8.2 c1
    refine ⟨⟨by simp [glue, sz, sz_rapp]; omega, ?_⟩, ?_⟩
    · simp only [glue, if_true, Ok, ok_rapp e hne, lb_rapp e hne]
      refine ⟨⟨h2, h5, fun he => ?_⟩, trivial, by omega, by simp⟩
      have := (c4 he).2
      have := lb_lt he
      omega
    · rw [st_eq]
      simp only [glue, if_true, fa, lb, c2]
      refine ⟨?_, by simp⟩
      by_cases he : e = .nil
      · have := c3 he
        subst he; simp only [rapp]; omega
      · have := (c4 he).1
        rw [fa_rapp he]; omega

lemma glue_inj {m k k' : ℕ} {s t t' : St m} {e e' : Bool × T} {r r' : T} {n n' : ℕ}
    (hn : 0 < n) (hn' : 0 < n')
    (he : e ∈ Piece m k s t) (he' : e' ∈ Piece m k' s t') (hr : r ∈ TS m n t)
    (hr' : r' ∈ TS m n' t') (h : glue e r = glue e' r') : e = e' ∧ r = r' := by
  obtain ⟨b, e⟩ := e
  obtain ⟨b', e'⟩ := e'
  have hne : r ≠ .nil := by rintro rfl; have := hr.1.1; simp [sz] at this; omega
  have hne' : r' ≠ .nil := by rintro rfl; have := hr'.1.1; simp [sz] at this; omega
  have k1 := (st_eq.1 hr.2).2
  have k2 := (st_eq.1 hr'.2).2
  obtain ⟨-, -, h3⟩ := he
  obtain ⟨-, -, h3'⟩ := he'
  simp only at h3 h3'
  rcases h3 with ⟨rfl, -⟩ | ⟨rfl, c1, -⟩ <;> rcases h3' with ⟨rfl, -⟩ | ⟨rfl, c1', -⟩
  · simp [glue] at h; simp [h]
  · simp [glue] at h; exact absurd h.2 hne
  · simp [glue] at h; exact absurd h.2.symm hne'
  · simp [glue] at h
    have := rapp_inj _ _ _ _ hne hne' (k1.2 c1) (k2.2 c1') h
    simp [this.1, this.2]

lemma glue_surj {m n : ℕ} {s : St m} {t : T} (ht : t ∈ TS m n s) (hn : m < n) :
    ∃ k < m, ∃ s' : St m, ∃ e ∈ Piece m k s s', ∃ r ∈ TS m (n - 1 - k) s', glue e r = t := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := ht
  cases t with
  | nil => simp [sz] at h1; omega
  | node u l r =>
    simp only [Ok] at h2
    obtain ⟨o1, o2, o3, o4⟩ := h2
    rw [st_eq] at h3
    simp only [sz] at h1
    by_cases hr : r = .nil
    · subst hr
      have hl : l ≠ .nil := by rintro rfl; simp [sz] at h1; omega
      obtain ⟨S, r, p1, p2, rfl, p3⟩ := exists_rapp l hl
      rw [ok_rapp S p1] at o1
      rw [lb_rapp S p1, p2] at o3
      rw [sz_rapp] at h1
      simp only [fa, lb] at h3
      have hf := fa_pos p1
      refine ⟨sz S, by omega, st m r, (true, S), ⟨rfl, o1.1, Or.inr ⟨rfl, ?_, ?_, ?_, ?_⟩⟩, r,
        ⟨⟨by simp only [sz] at h1; omega, o1.2.1⟩, rfl⟩, rfl⟩
      · simp [st, p2]
      · simpa using h3.2
      · intro h
        simp only at h
        subst h
        simp only [rapp] at h3
        simp only [st]; omega
      · intro h
        have h : S ≠ .nil := h
        have h4 := o1.2.2 h
        rw [fa_rapp h] at h3
        have h5 : lb S + 1 ≤ sz S := lb_lt h
        have h6 := h3.1
        change s.1.1 = min (fa S) m ∧ sz S - lb S + min (fa r - 1) m ≤ m
        constructor <;> omega
    · have hf := fa_pos hr
      have h4 := o4 hr
      simp only [fa] at h3
      rw [lb_node hr] at h3
      refine ⟨sz l, by omega, st m r, (false, l), ⟨rfl, o1, Or.inl ⟨rfl, o3, ?_, ?_, ?_⟩⟩, r,
        ⟨⟨by omega, o2⟩, rfl⟩, rfl⟩
      · simp only; omega
      · have := h3.2
        cases hs : s.2
        · rfl
        · rw [hs] at this; simp at this
      · simp only [st]; omega

lemma TS_rec {m : ℕ} (n : ℕ) (s : St m) :
    (TS m (n + m + 1) s).ncard =
      ∑ j : Fin m, ∑ t, (Piece m (m - 1 - j) s t).ncard * (TS m (n + j + 1) t).ncard := by
  let X := Σ p : Fin m × St m, (Piece m (m - 1 - p.1) s p.2) × (TS m (n + p.1 + 1) p.2)
  let f : X → TS m (n + m + 1) s := fun x => ⟨glue x.2.1.1 x.2.2.1, by
    have := glue_mem (n := n + x.1.1 + 1) (k := m - 1 - x.1.1) (by have := x.1.1.2; omega)
      (by omega) x.2.1.2 x.2.2.2
    have e : n + x.1.1 + 1 + (m - 1 - x.1.1) + 1 = n + m + 1 := by have := x.1.1.2; omega
    rwa [e] at this⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨j, t⟩, ⟨e, he⟩, ⟨r, hr⟩⟩ ⟨⟨j', t'⟩, ⟨e', he'⟩, ⟨r', hr'⟩⟩ h
      have h := congrArg Subtype.val h
      simp only [f] at h he he' hr hr'
      obtain ⟨rfl, rfl⟩ := glue_inj (by omega) (by omega) he he' hr hr' h
      have h1 : j = j' := by
        have := hr.1.1; have := hr'.1.1
        exact Fin.ext (by omega)
      subst h1
      have h2 : t = t' := hr.2.symm.trans hr'.2
      subst h2
      rfl
    · rintro ⟨t, ht⟩
      obtain ⟨k, hk, s', e, he, r, hr, h⟩ := glue_surj ht (by omega)
      have e1 : m - 1 - (m - 1 - k) = k := by omega
      have e2 : n + (m - 1 - k) + 1 = n + m + 1 - 1 - k := by omega
      exact ⟨⟨(⟨m - 1 - k, by omega⟩, s'), ⟨e, by simpa only [e1] using he⟩,
        ⟨r, by simpa only [e2] using hr⟩⟩, Subtype.ext h⟩
  have h1 := Nat.card_eq_of_bijective f hf
  have : ∀ p : Fin m × St m, Finite ((Piece m (m - 1 - p.1) s p.2) × (TS m (n + p.1 + 1) p.2)) := by
    intro p
    have := (Piece_fin m (m - 1 - p.1) s p.2).to_subtype
    have := (TS_fin m (n + p.1 + 1) p.2).to_subtype
    infer_instance
  rw [Nat.card_sigma, Fintype.sum_prod_type] at h1
  simp only [Nat.card_prod, Nat.card_coe_set_eq] at h1
  exact h1.symm

lemma stateCount_rec {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (s : St m) :
    stateCount m (n + m) s =
      ∑ j : Fin m, ∑ t, (Piece m (m - 1 - j) s t).ncard * stateCount m (n + j) t := by
  simp only [stateCount_eq hm]
  exact TS_rec n s

lemma A_eq_sum {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : A m (n + 1) = ∑ s, stateCount m n s := by
  rw [A_eq hm]
  simp only [stateCount_eq hm]
  have h1 : Trees m (n+1) = ⋃ s, TS m (n+1) s := by
    ext t; simp [TS]
  have hfin : (Trees m (n+1)).Finite := (trees_fin (n+1)).subset (fun _ h => h.1)
  conv_lhs => rw [h1]
  rw [Set.ncard_iUnion_of_finite (fun s => TS_fin m (n+1) s), finsum_eq_sum_of_fintype]
  · rfl
  · intro s s' hs
    rw [Function.onFun, Set.disjoint_left]
    intro t h h'
    exact hs (h.2.symm.trans h'.2)

/-! ### linear recurrence and rational generating function -/

lemma exists_rec {m : ℕ} (hm : 1 ≤ m) :
    ∃ E : LinearRecurrence ℤ, E.IsSolution fun n => (A m n : ℤ) := by
  classical
  let I := Fin m × St m
  let M : Matrix I I ℤ := fun x y =>
    if x.1.1 + 1 < m then (if y.1.1 = x.1.1 + 1 ∧ y.2 = x.2 then 1 else 0)
    else ((Piece m (m - 1 - y.1) x.2 y.2).ncard : ℤ)
  let v : ℕ → I → ℤ := fun n x => (stateCount m (n + x.1) x.2 : ℤ)
  have hv : ∀ n, v (n + 1) = M.mulVec (v n) := by
    intro n
    funext x
    obtain ⟨j, s⟩ := x
    simp only [v, Matrix.mulVec, dotProduct, M]
    by_cases h : j.1 + 1 < m
    · simp only [h, if_true]
      rw [Finset.sum_eq_single (⟨j.1 + 1, h⟩, s)]
      · simp; congr 1; omega
      · rintro ⟨j', s'⟩ - hne
        rw [if_neg, zero_mul]
        rintro ⟨h1, h2⟩
        exact hne (Prod.ext (Fin.ext h1) h2)
      · simp
    · simp only [h, if_false]
      have : n + 1 + j.1 = n + m := by have := j.2; omega
      rw [this, stateCount_rec hm, Fintype.sum_prod_type]
      push_cast
      rfl
  have hv2 : ∀ i n, v (n + i) = (M ^ i).mulVec (v n) := by
    intro i
    induction i with
    | zero => intro n; simp
    | succ i ih => intro n; rw [← add_assoc, hv, ih, Matrix.mulVec_mulVec, ← pow_succ']
  let p := M.charpoly
  have hp : ∀ n x, ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * v (n + i) x = 0 := by
    intro n x
    have h1 : Polynomial.aeval M p = 0 := Matrix.aeval_self_charpoly M
    rw [Polynomial.aeval_eq_sum_range] at h1
    have h2 := congrFun (congrArg (fun Q : Matrix I I ℤ => Q.mulVec (v n)) h1) x
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.zero_mulVec, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
    rw [← h2]
    apply Finset.sum_congr rfl
    intro i _
    rw [hv2]
  have hA : ∀ n, (A m (n + 1) : ℤ) = ∑ s, v n (⟨0, hm⟩, s) := by
    intro n
    rw [A_eq_sum hm]; simp [v]
  have hpA : ∀ n, ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (A m (n + i + 1) : ℤ) = 0 := by
    intro n
    simp only [hA, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun s _ => hp n _
  have hmon : p.coeff p.natDegree = 1 := (Matrix.charpoly_monic M).coeff_natDegree
  refine ⟨⟨p.natDegree + 1, fun i => if i.1 = 0 then 0 else - p.coeff (i.1 - 1)⟩, ?_⟩
  intro n
  have h := hpA n
  rw [Finset.sum_range_succ, hmon] at h
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, if_true, zero_mul, zero_add, Fin.val_succ, Nat.succ_ne_zero, if_false,
    Nat.add_sub_cancel, neg_mul, Finset.sum_neg_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i * (A m (n + (i + 1)) : ℤ))]
  simp only [← add_assoc]
  linarith

lemma rational_of_rec (u : ℕ → ℤ) (E : LinearRecurrence ℤ) (hE : E.IsSolution u) :
    ∃ P Q : Polynomial ℤ, Q.coeff 0 = 1 ∧
      PowerSeries.mk u * (Q : PowerSeries ℤ) = (P : PowerSeries ℤ) := by
  let d := E.order
  let Q : Polynomial ℤ := 1 - ∑ i : Fin d, Polynomial.C (E.coeffs i) * Polynomial.X ^ (d - i.1)
  refine ⟨PowerSeries.trunc d (PowerSeries.mk u * (Q : PowerSeries ℤ)), Q, ?_, ?_⟩
  · simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_zero, sub_zero]
    intro i _
    have := i.2
    rw [if_neg (by omega), mul_zero]
  · ext N
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with h
    · rfl
    · obtain ⟨n, rfl⟩ : ∃ n, N = n + d := ⟨N - d, by omega⟩
      have e : (Q : PowerSeries ℤ) = 1 - ∑ i : Fin d, PowerSeries.C (E.coeffs i) *
          (PowerSeries.X : PowerSeries ℤ) ^ (d - i.1) := by
        simp only [Q, Polynomial.coe_sub, Polynomial.coe_one]
        congr 1
        rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
        simp only [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
          Polynomial.coe_X]
      rw [e, mul_sub, mul_one, Finset.mul_sum, map_sub, map_sum, PowerSeries.coeff_mk, hE n,
        sub_eq_zero]
      apply Finset.sum_congr rfl
      intro i _
      have := i.2
      have e2 : n + d = (n + i.1) + (d - i.1) := by omega
      rw [mul_left_comm, PowerSeries.coeff_C_mul]
      conv_rhs => rw [e2]
      rw [PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_mk]

end OMA.P_arxiv_2604_22135_c2

namespace OMA.P_arxiv_2604_22135_c2
open Filter Topology

/-! ### analysis -/

lemma poly_lt_pow (D : ℝ) (k : ℕ) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ n : ℕ in atTop, D * (n : ℝ) ^ k < r ^ n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k hr).const_mul D
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have : 0 < r ^ n := by positivity
  rw [← mul_div_assoc, div_lt_one this] at hn
  exact hn

/-- growth constant of a sequence -/
noncomputable def gr (u : ℕ → ℕ) (s : ℕ) : ℝ := ⨆ q : ℕ, (u q : ℝ) ^ (1 / ((q + s : ℕ) : ℝ))

structure Super (u : ℕ → ℕ) (s : ℕ) : Prop where
  pos : 1 ≤ s
  zero : 1 ≤ u 0
  le : ∀ q, u q ≤ 4 ^ q
  mul : ∀ p q, u p * u q ≤ u (p + q + s)

variable {u : ℕ → ℕ} {s : ℕ}

lemma root_pow {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : N ≠ 0) : (x ^ (1 / (N : ℝ))) ^ N = x := by
  rw [one_div, Real.rpow_inv_natCast_pow hx hN]

lemma root_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {N : ℕ} (hN : N ≠ 0) (h : x ≤ y ^ N) :
    x ^ (1 / (N : ℝ)) ≤ y := by
  by_contra h'
  push Not at h'
  have := pow_lt_pow_left₀ h' hy hN
  rw [root_pow hx hN] at this
  linarith

lemma lt_root {x y : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : N ≠ 0) (h : y ^ N < x) :
    y < x ^ (1 / (N : ℝ)) := by
  by_contra h'
  push Not at h'
  have := pow_le_pow_left₀ (Real.rpow_nonneg hx _) h' N
  rw [root_pow hx hN] at this
  linarith

lemma Super.root_le_four (h : Super u s) (q : ℕ) : (u q : ℝ) ^ (1 / ((q + s : ℕ) : ℝ)) ≤ 4 := by
  have h1 := h.pos
  refine root_le (by positivity) (by norm_num) (by omega) ?_
  calc (u q : ℝ) ≤ 4 ^ q := by exact_mod_cast h.le q
    _ ≤ 4 ^ (q + s) := pow_le_pow_right₀ (by norm_num) (by omega)

lemma Super.bdd (h : Super u s) :
    BddAbove (Set.range fun q : ℕ => (u q : ℝ) ^ (1 / ((q + s : ℕ) : ℝ))) :=
  ⟨4, by rintro _ ⟨q, rfl⟩; exact h.root_le_four q⟩

lemma Super.gr_le_four (h : Super u s) : gr u s ≤ 4 := ciSup_le h.root_le_four

lemma Super.one_le (h : Super u s) : 1 ≤ gr u s := by
  refine le_trans ?_ (le_ciSup h.bdd 0)
  exact Real.one_le_rpow (by exact_mod_cast h.zero) (by positivity)

lemma Super.le_gr (h : Super u s) (q : ℕ) : (u q : ℝ) ≤ gr u s ^ (q + s) := by
  have h1 := h.pos
  rw [← root_pow (x := (u q : ℝ)) (by positivity) (N := q + s) (by omega)]
  exact pow_le_pow_left₀ (by positivity) (le_ciSup h.bdd q) _

lemma Super.pow_le (h : Super u s) (q k : ℕ) : u q ^ (k + 1) ≤ u (k * (q + s) + q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc u q ^ (k + 1 + 1) = u q ^ (k + 1) * u q := pow_succ _ _
      _ ≤ u (k * (q + s) + q) * u q := Nat.mul_le_mul_right _ ih
      _ ≤ u (k * (q + s) + q + q + s) := h.mul _ _
      _ = _ := by congr 1; ring

lemma Super.mono_succ (h : Super u s) (q : ℕ) : u q ≤ u (q + s) := by
  calc u q = u q * 1 := (mul_one _).symm
    _ ≤ u q * u 0 := Nat.mul_le_mul_left _ h.zero
    _ ≤ _ := h.mul q 0

lemma Super.gr_le (h : Super u s) {C ρ : ℝ} (hρ : 0 < ρ)
    (hu : ∀ q, (u q : ℝ) ≤ C * (q + 1) * ρ ^ q) : gr u s ≤ ρ := by
  have hs := h.pos
  refine ciSup_le fun q => ?_
  by_contra hc
  push Not at hc
  set y := (u q : ℝ) ^ (1 / ((q + s : ℕ) : ℝ)) with hy
  have hyp : y ^ (q + s) = u q := root_pow (by positivity) (by omega)
  have hr : 1 < (y / ρ) ^ (q + s) := one_lt_pow₀ ((one_lt_div hρ).2 hc) (by omega)
  have hC : 0 ≤ C := by
    have := hu 0
    have h0 : (0:ℝ) ≤ u 0 := by positivity
    simp at this; linarith
  obtain ⟨k, hk, hk1⟩ := ((poly_lt_pow (C * (q + s) / ρ ^ s) 1 hr).and (eventually_ge_atTop 1)).exists
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 : ((u q : ℝ)) ^ (k + 1) ≤ u (k * (q + s) + q) := by exact_mod_cast h.pow_le q k
  have h2 := h1.trans (hu _)
  rw [div_pow, hyp, div_pow, lt_div_iff₀ (by positivity)] at hk
  have h3 : (C * (q + s) / ρ ^ s * ((k + 1 : ℕ) : ℝ) ^ 1) * (ρ ^ (q + s)) ^ (k + 1)
      = C * ((q + s) * (k + 1)) * ρ ^ (k * (q + s) + q) := by
    have e : (ρ ^ (q + s)) ^ (k + 1) = ρ ^ (k * (q + s) + q) * ρ ^ s := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [e]; push_cast; field_simp
  rw [h3] at hk
  have h4 : C * (((k * (q + s) + q : ℕ) : ℝ) + 1) * ρ ^ (k * (q + s) + q) ≤
      C * ((q + s) * (k + 1)) * ρ ^ (k * (q + s) + q) := by
    have : (1:ℝ) ≤ s := by exact_mod_cast hs
    gcongr
    push_cast
    nlinarith
  linarith

lemma Super.eventually_lt (h : Super u s) {a : ℕ → ℕ} (ha : ∀ q n, q ≤ n → u q ≤ a n)
    {x : ℝ} (hx : x < gr u s) : ∀ᶠ n : ℕ in atTop, x < (a n : ℝ) ^ (1 / (n : ℝ)) := by
  have hs := h.pos
  have ha1 : ∀ n, 1 ≤ a n := fun n => h.zero.trans (ha 0 n (Nat.zero_le _))
  rcases lt_or_ge x 1 with hx1 | hx1
  · filter_upwards with n
    exact hx1.trans_le (Real.one_le_rpow (by exact_mod_cast ha1 n) (by positivity))
  · obtain ⟨q, hq⟩ := exists_lt_of_lt_ciSup hx
    set y := (u q : ℝ) ^ (1 / ((q + s : ℕ) : ℝ)) with hy
    have hyp : y ^ (q + s) = u q := root_pow (by positivity) (by omega)
    have hxp : 0 < x := by linarith
    have hr : 1 < y / x := (one_lt_div hxp).2 hq
    filter_upwards [poly_lt_pow (y ^ q) 0 hr, eventually_ge_atTop (q + 1)] with n h1 h2
    refine lt_root (by positivity) (by omega) ?_
    rw [pow_zero, mul_one, div_pow, lt_div_iff₀ (by positivity)] at h1
    set k := (n - q) / (q + s) with hk
    have h3 : k * (q + s) ≤ n - q := Nat.div_mul_le_self _ _
    have h4 : n - q < (k + 1) * (q + s) := by
      have := Nat.lt_div_mul_add (a := n - q) (b := q + s) (by omega)
      rw [add_mul, one_mul]; exact this
    have h5 : u q ^ (k + 1) ≤ a n := (h.pow_le q k).trans (ha _ _ (by omega))
    have h6 : y ^ ((k + 1) * (q + s)) ≤ a n := by
      rw [mul_comm, pow_mul, hyp]; exact_mod_cast h5
    have hy1 : 1 ≤ y := by linarith
    have h7 : y ^ n ≤ y ^ q * y ^ ((k + 1) * (q + s)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hy1 (by omega)
    have hyq : 0 < y ^ q := by positivity
    have h8 : y ^ q * x ^ n < y ^ q * a n :=
      (h1.trans_le h7).trans_le (mul_le_mul_of_nonneg_left h6 hyq.le)
    exact lt_of_mul_lt_mul_left h8 hyq.le

lemma tendsto_root {a : ℕ → ℕ} {α C : ℝ} (hα : 0 < α)
    (hlow : ∀ x < α, ∀ᶠ n : ℕ in atTop, x < (a n : ℝ) ^ (1 / (n : ℝ)))
    (hup : ∀ n : ℕ, 1 ≤ n → (a n : ℝ) ≤ C * (n : ℝ) ^ 2 * α ^ n) :
    Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 α) := by
  rw [tendsto_order]
  refine ⟨hlow, fun x hx => ?_⟩
  obtain ⟨y, hy, hyx⟩ := exists_between hx
  have hr : 1 < y / α := (one_lt_div hα).2 hy
  filter_upwards [poly_lt_pow C 2 hr, eventually_ge_atTop 1] with n h1 h2
  refine lt_of_le_of_lt ?_ hyx
  refine root_le (by positivity) (by linarith) (by omega) ?_
  rw [div_pow, lt_div_iff₀ (by positivity)] at h1
  linarith [hup n h2]

end OMA.P_arxiv_2604_22135_c2

namespace OMA.P_arxiv_2604_22135_c2
open BinaryTree Filter Topology

/-! ### words of trees -/

def rs : List T → T
  | [] => .nil
  | l :: v => .node () l (rs v)

def wt : List T → ℕ
  | [] => 0
  | l :: v => sz l + 1 + wt v

lemma sz_rs (v : List T) : sz (rs v) = wt v := by
  induction v with
  | nil => rfl
  | cons l v ih => simp only [rs, sz, wt, ih]; omega

lemma rs_inj : Function.Injective rs := by
  intro v
  induction v with
  | nil => intro v' h; cases v' with
    | nil => rfl
    | cons => simp [rs] at h
  | cons l v ih => intro v' h; cases v' with
    | nil => simp [rs] at h
    | cons l' v' =>
      simp only [rs, BinaryTree.node.injEq, true_and] at h
      rw [h.1, ih h.2]

lemma rs_surj (t : T) : ∃ v, rs v = t := by
  induction t with
  | nil => exact ⟨[], rfl⟩
  | node u l r h1 h2 => obtain ⟨v, rfl⟩ := h2; exact ⟨l :: v, rfl⟩

lemma wt_append (v v' : List T) : wt (v ++ v') = wt v + wt v' := by
  induction v with
  | nil => simp [wt]
  | cons l v ih => simp only [List.cons_append, wt, ih]; omega

def Wd (P : List T → Prop) (n : ℕ) : Set (List T) := {v | P v ∧ wt v = n}

lemma Wd_all (n : ℕ) : {v : List T | wt v = n}.ncard = catalan n := by
  rw [← ncard_sz, ← Set.ncard_image_of_injective _ rs_inj]
  congr 1
  ext t
  constructor
  · rintro ⟨v, hv, rfl⟩; exact (sz_rs v).trans hv
  · intro h; obtain ⟨v, rfl⟩ := rs_surj t; exact ⟨v, (sz_rs v).symm.trans h, rfl⟩

lemma Wd_all_fin (n : ℕ) : {v : List T | wt v = n}.Finite := by
  refine Set.Finite.of_finite_image ((trees_fin n).subset ?_) rs_inj.injOn
  rintro _ ⟨v, hv, rfl⟩; exact (sz_rs v).trans hv

lemma Wd_fin (P : List T → Prop) (n : ℕ) : (Wd P n).Finite :=
  (Wd_all_fin n).subset fun _ h => h.2

noncomputable def cnt (P : List T → Prop) (n : ℕ) : ℕ := (Wd P n).ncard

lemma catalan_le (n : ℕ) : catalan n ≤ 4 ^ n := by
  have h1 := succ_mul_catalan_eq_centralBinom n
  have h2 := Nat.centralBinom_le_four_pow n
  nlinarith [Nat.zero_le (n * catalan n)]

lemma cnt_le (P : List T → Prop) (n : ℕ) : cnt P n ≤ 4 ^ n :=
  ((Set.ncard_le_ncard (fun _ h => h.2) (Wd_all_fin n)).trans (Wd_all n).le).trans (catalan_le n)

lemma append_inj_wt : ∀ (v v' a a' : List T), wt v = wt v' → v ++ a = v' ++ a' → v = v' ∧ a = a' := by
  intro v
  induction v with
  | nil =>
    intro v' a a' h1 h2
    cases v' with
    | nil => exact ⟨rfl, h2⟩
    | cons => simp only [wt] at h1; omega
  | cons l v ih =>
    intro v' a a' h1 h2
    cases v' with
    | nil => simp only [wt] at h1; omega
    | cons l' v' =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, h3⟩ := h2
      simp only [wt] at h1
      obtain ⟨rfl, rfl⟩ := ih v' a a' (by omega) h3
      exact ⟨rfl, rfl⟩

lemma super_cnt {P : List T → Prop} (sep : T) (h0 : P [])
    (hs : ∀ v v', P v → P v' → P (v ++ sep :: v')) : Super (cnt P) (sz sep + 1) where
  pos := by omega
  zero := by
    exact (Set.ncard_pos (Wd_fin P 0)).2 ⟨[], h0, rfl⟩
  le := cnt_le P
  mul p q := by
    unfold cnt
    rw [← Set.ncard_prod]
    refine Set.ncard_le_ncard_of_injOn (fun x => x.1 ++ sep :: x.2) ?_ ?_ (Wd_fin P _)
    · rintro ⟨v, v'⟩ ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨hs _ _ h1 h3, ?_⟩
      simp only at h2 h4
      simp only [wt_append, wt]; omega
    · rintro ⟨v, v'⟩ ⟨⟨h1, h2⟩, h3, h4⟩ ⟨a, a'⟩ ⟨⟨h5, h6⟩, h7, h8⟩ h
      obtain ⟨h9, h10⟩ := append_inj_wt _ _ _ _ (h2.trans h6.symm) h
      simp only [List.cons.injEq, true_and] at h10
      exact Prod.ext h9 h10

/-! ### insertion of a new letter -/

section ins
variable (sep z : T)

/-- all results of inserting `sep, z, sep` after some of the letters -/
noncomputable def Bs : List T → Finset (List T)
  | [] => {[]}
  | l :: v => (Bs v).image (fun a => l :: a) ∪ (Bs v).image (fun a => l :: sep :: z :: sep :: a)

variable {sep z}

lemma Bs_cons {l : T} {v a : List T} : a ∈ Bs sep z (l :: v) ↔
    ∃ b ∈ Bs sep z v, a = l :: b ∨ a = l :: sep :: z :: sep :: b := by
  simp only [Bs, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨b, h, rfl⟩ | ⟨b, h, rfl⟩)
    · exact ⟨b, h, Or.inl rfl⟩
    · exact ⟨b, h, Or.inr rfl⟩
  · rintro ⟨b, h, rfl | rfl⟩
    · exact Or.inl ⟨b, h, rfl⟩
    · exact Or.inr ⟨b, h, rfl⟩

lemma Bs_no (hz : z ≠ sep) {v b : List T} (hv : z ∉ v) : sep :: z :: b ∉ Bs sep z v := by
  intro h
  cases v with
  | nil => simp [Bs] at h
  | cons l v =>
    rw [Bs_cons] at h
    obtain ⟨c, hc, h | h⟩ := h
    · simp only [List.cons.injEq] at h
      obtain ⟨-, rfl⟩ := h
      cases v with
      | nil => simp [Bs] at hc
      | cons l' v =>
        rw [Bs_cons] at hc
        obtain ⟨d, -, h | h⟩ := hc <;> simp only [List.cons.injEq] at h <;> simp [h.1] at hv
    · simp only [List.cons.injEq] at h
      exact hz h.2.1

lemma Bs_inj (hz : z ≠ sep) : ∀ (v v' a : List T), z ∉ v → z ∉ v' → a ∈ Bs sep z v →
    a ∈ Bs sep z v' → v = v' := by
  intro v
  induction v with
  | nil =>
    intro v' a _ _ h1 h2
    simp only [Bs, Finset.mem_singleton] at h1
    subst h1
    cases v' with
    | nil => rfl
    | cons => rw [Bs_cons] at h2; obtain ⟨b, -, h | h⟩ := h2 <;> simp at h
  | cons l v ih =>
    intro v' a h1 h2 h3 h4
    rw [Bs_cons] at h3
    obtain ⟨b, hb, h3⟩ := h3
    cases v' with
    | nil =>
      simp only [Bs, Finset.mem_singleton] at h4
      subst h4
      simp at h3
    | cons l' v' =>
      rw [Bs_cons] at h4
      obtain ⟨b', hb', h4⟩ := h4
      have g1 : z ∉ v := fun h => h1 (by simp [h])
      have g2 : z ∉ v' := fun h => h2 (by simp [h])
      rcases h3 with rfl | rfl <;> rcases h4 with h4 | h4 <;> simp only [List.cons.injEq] at h4
      · obtain ⟨rfl, rfl⟩ := h4
        rw [ih v' b g1 g2 hb hb']
      · obtain ⟨rfl, rfl⟩ := h4
        exact absurd hb (Bs_no hz g1)
      · obtain ⟨rfl, rfl⟩ := h4
        exact absurd hb' (Bs_no hz g2)
      · obtain ⟨rfl, -, -, -, rfl⟩ := h4
        rw [ih v' b g1 g2 hb hb']

lemma Bs_sum (hz : z ≠ sep) (x : ℝ) : ∀ v : List T, z ∉ v →
    ∑ a ∈ Bs sep z v, x ^ wt a = x ^ wt v * (1 + x ^ (2 * (sz sep + 1) + (sz z + 1))) ^ v.length := by
  intro v
  induction v with
  | nil => simp [Bs, wt]
  | cons l v ih =>
    intro hv
    have g1 : z ∉ v := fun h => hv (by simp [h])
    rw [Bs, Finset.sum_union, Finset.sum_image, Finset.sum_image]
    · simp only [wt, List.length_cons]
      have e1 : ∀ a : List T, x ^ (sz l + 1 + wt a) = x ^ (sz l + 1) * x ^ wt a := fun a => pow_add _ _ _
      have e2 : ∀ a : List T, x ^ (sz l + 1 + (sz sep + 1 + (sz z + 1 + (sz sep + 1 + wt a)))) =
          x ^ (sz l + 1) * x ^ (2 * (sz sep + 1) + (sz z + 1)) * x ^ wt a := by
        intro a; rw [← pow_add, ← pow_add]; congr 1; ring
      simp only [e1, e2]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ih g1]
      ring
    · intro a _ b _ h; simpa using h
    · intro a _ b _ h; simpa using h
    · rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨b, hb, rfl⟩ := h1
      obtain ⟨c, hc, h⟩ := h2
      simp only [List.cons.injEq, true_and] at h
      rw [← h] at hb
      exact Bs_no hz g1 hb

lemma len_le (v : List T) : v.length ≤ wt v := by
  induction v with
  | nil => simp [wt]
  | cons l v ih => simp only [wt, List.length_cons]; omega

lemma Bs_wt : ∀ v a : List T, a ∈ Bs sep z v →
    wt a ≤ wt v + (2 * (sz sep + 1) + (sz z + 1)) * v.length := by
  intro v
  induction v with
  | nil => intro a h; simp only [Bs, Finset.mem_singleton] at h; subst h; simp [wt]
  | cons l v ih =>
    intro a h
    rw [Bs_cons] at h
    obtain ⟨b, hb, h⟩ := h
    have := ih b hb
    rw [List.length_cons, Nat.mul_succ]
    rcases h with rfl | rfl <;> simp only [wt] <;> omega

lemma wt_le_len {M : ℕ} (v : List T) (h : ∀ l ∈ v, sz l + 1 ≤ M) : wt v ≤ M * v.length := by
  induction v with
  | nil => simp [wt]
  | cons l v ih =>
    have h1 := ih fun a ha => h a (by simp [ha])
    have h2 := h l (by simp)
    simp only [wt, List.length_cons, mul_add, mul_one]; omega

lemma gr_lt {P P' : List T → Prop} {M : ℕ} (hz : z ≠ sep) (hM : 0 < M)
    (hP : Super (cnt P) (sz sep + 1)) (hP' : Super (cnt P') (sz sep + 1))
    (h1 : ∀ v, P v → z ∉ v) (h2 : ∀ v, P v → ∀ l ∈ v, sz l + 1 ≤ M)
    (h3 : ∀ v, P v → ∀ a ∈ Bs sep z v, P' a) :
    gr (cnt P) (sz sep + 1) < gr (cnt P') (sz sep + 1) := by
  classical
  set s := sz sep + 1 with hs
  set K := 2 * s + (sz z + 1) with hK
  set g := gr (cnt P') s with hg
  have hg1 : 1 ≤ g := hP'.one_le
  have hg0 : 0 < g := by linarith
  set x : ℝ := g⁻¹ with hx
  have hx0 : 0 < x := inv_pos.2 hg0
  set θ : ℝ := (1 + x ^ K) ^ (1 / (M : ℝ)) with hθ
  have hθM : θ ^ M = 1 + x ^ K := root_pow (by positivity) (by omega)
  have hθ1 : 1 < θ := by
    refine lt_root (by positivity) (by omega) ?_
    rw [one_pow]; have : 0 < x ^ K := by positivity
    linarith
  have hθ0 : 0 < θ := by linarith
  have key : gr (cnt P) s ≤ g / θ := by
    refine hP.gr_le (C := g ^ s * (1 + K)) (by positivity) fun n => ?_
    -- weighted count
    let F := (Wd_fin P n).toFinset
    let G : ℕ → Finset (List T) := fun N => (Wd_fin P' N).toFinset
    have a1 : ∑ v ∈ F, ∑ a ∈ Bs sep z v, x ^ wt a = ∑ a ∈ F.biUnion (Bs sep z), x ^ wt a := by
      rw [Finset.sum_biUnion]
      intro v hv v' hv' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a h4 h5
      have hv := (Set.Finite.mem_toFinset _).1 hv
      have hv' := (Set.Finite.mem_toFinset _).1 hv'
      exact hne (Bs_inj hz v v' a (h1 v hv.1) (h1 v' hv'.1) h4 h5)
    have a2 : F.biUnion (Bs sep z) ⊆ (Finset.range (n * (1 + K) + 1)).biUnion G := by
      intro a ha
      rw [Finset.mem_biUnion] at ha
      obtain ⟨v, hv, ha⟩ := ha
      have hv := (Set.Finite.mem_toFinset _).1 hv
      rw [Finset.mem_biUnion]
      refine ⟨wt a, ?_, (Set.Finite.mem_toFinset _).2 ⟨h3 v hv.1 a ha, rfl⟩⟩
      have b1 := Bs_wt v a ha
      have b2 := len_le v
      rw [hv.2] at b1 b2
      rw [Finset.mem_range]
      have : K * v.length ≤ K * n := Nat.mul_le_mul_left _ b2
      calc wt a ≤ n + K * v.length := b1
        _ < n * (1 + K) + 1 := by rw [mul_add, mul_one, mul_comm n K]; omega
    have a3 : ∑ a ∈ F.biUnion (Bs sep z), x ^ wt a ≤ ((n * (1 + K) + 1 : ℕ) : ℝ) * g ^ s := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg a2 fun _ _ _ => by positivity).trans ?_
      rw [Finset.sum_biUnion]
      · calc _ ≤ ∑ N ∈ Finset.range (n * (1 + K) + 1), g ^ s := by
              apply Finset.sum_le_sum
              intro N _
              have : ∑ a ∈ G N, x ^ wt a = (cnt P' N : ℝ) * x ^ N := by
                rw [Finset.sum_congr rfl (g := fun _ => x ^ N), Finset.sum_const, nsmul_eq_mul]
                · congr 2; exact (Set.ncard_eq_toFinset_card _ _).symm
                · intro a ha
                  rw [((Set.Finite.mem_toFinset _).1 ha).2]
              rw [this]
              calc (cnt P' N : ℝ) * x ^ N ≤ g ^ (N + s) * x ^ N :=
                    mul_le_mul_of_nonneg_right (hP'.le_gr N) (by positivity)
                _ = g ^ s := by rw [hx, pow_add, inv_pow]; field_simp
          _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · intro N _ N' _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro a h4 h5
        exact hne (((Set.Finite.mem_toFinset _).1 h4).2.symm.trans ((Set.Finite.mem_toFinset _).1 h5).2)
    have a4 : (cnt P n : ℝ) * (x ^ n * θ ^ n) ≤ ∑ v ∈ F, ∑ a ∈ Bs sep z v, x ^ wt a := by
      have : (cnt P n : ℝ) * (x ^ n * θ ^ n) = ∑ v ∈ F, x ^ n * θ ^ n := by
        rw [Finset.sum_const, nsmul_eq_mul]
        congr 2; exact Set.ncard_eq_toFinset_card _ _
      rw [this]
      apply Finset.sum_le_sum
      intro v hv
      have hv := (Set.Finite.mem_toFinset _).1 hv
      rw [Bs_sum hz x v (h1 v hv.1), hv.2, ← hθM, ← pow_mul]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hθ1.le ?_) (by positivity)
      have := wt_le_len v (h2 v hv.1)
      rwa [hv.2] at this
    rw [a1] at a4
    have a5 := a4.trans a3
    have e : x ^ n * θ ^ n = ((g / θ) ^ n)⁻¹ := by
      rw [hx, ← mul_pow, ← inv_pow]; congr 1; field_simp
    rw [e, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at a5
    refine a5.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    push_cast
    have : 0 < g ^ s := by positivity
    have hK0 : (0:ℝ) ≤ K := by positivity
    nlinarith [mul_nonneg this.le hK0]
  exact key.trans_lt (div_lt_self hg0 hθ1)

end ins

end OMA.P_arxiv_2604_22135_c2

namespace OMA.P_arxiv_2604_22135_c2
open BinaryTree Filter Topology

/-! ### the descending words -/

def PD (m : ℕ) (v : List T) : Prop := Ok m (rs v) ∧ ∀ l ∈ v, sz l + 1 ≤ m

lemma PD_tail {m : ℕ} {l : T} {v : List T} (h : PD m (l :: v)) : PD m v :=
  ⟨h.1.2.1, fun a ha => h.2 a (by simp [ha])⟩

lemma rs_ne {l : T} {v : List T} : rs (l :: v) ≠ .nil := by simp [rs]

lemma rs_gap {m : ℕ} (v : List T) (h : ∀ l ∈ v, sz l + 1 ≤ m) : sz (rs v) - lb (rs v) ≤ m := by
  induction v with
  | nil => simp [rs, sz]
  | cons l v ih =>
    have h1 := ih fun a ha => h a (by simp [ha])
    have h2 := h l (by simp)
    by_cases hv : rs v = .nil
    · simp only [rs, hv, lb, sz]; omega
    · simp only [rs]; rw [lb_node hv]; simp only [sz]; omega

lemma rs_append (v v' : List T) : rs (v ++ v') = rapp (rs v) (rs v') := by
  induction v with
  | nil => rfl
  | cons l v ih => simp only [List.cons_append, rs, rapp, ih]

lemma fa_rs_le {m : ℕ} {v : List T} (h : ∀ l ∈ v, sz l + 1 ≤ m) : fa (rs v) ≤ m := by
  cases v with
  | nil => simp [rs, fa]
  | cons l v => have := h l (by simp); have := fa_le l; simp only [rs, fa]; omega

lemma PD_super {m : ℕ} (hm : 1 ≤ m) : Super (cnt (PD m)) (sz .nil + 1) := by
  refine super_cnt .nil ⟨trivial, by simp⟩ ?_
  intro v v' h h'
  refine ⟨?_, ?_⟩
  · rw [rs_append, ok_rapp _ rs_ne]
    refine ⟨h.1, ?_, fun _ => ?_⟩
    · simp only [rs, Ok, true_and, lb, sz]
      exact ⟨h'.1, by omega, fun _ => by have := fa_rs_le h'.2; omega⟩
    · have := rs_gap v h.2
      simp only [rs, fa]; omega
  · intro l hl
    simp only [List.mem_append, List.mem_cons] at hl
    rcases hl with hl | rfl | hl
    · exact h.2 l hl
    · simpa [sz] using hm
    · exact h'.2 l hl

/-- the new letter: a decreasing sequence of length `m` -/
def comb : ℕ → T
  | 0 => .nil
  | n + 1 => .node () .nil (comb n)

lemma comb_sz (n : ℕ) : sz (comb n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [comb, sz, ih]

lemma comb_fa (n : ℕ) : fa (comb n) ≤ 1 := by
  cases n <;> simp [comb, fa]

lemma comb_fa' (n : ℕ) (h : 1 ≤ n) : fa (comb n) = 1 := by
  cases n with
  | zero => omega
  | succ => simp [comb, fa]

lemma comb_ne {n : ℕ} (h : 1 ≤ n) : comb n ≠ .nil := by
  cases n with
  | zero => omega
  | succ => simp [comb]

lemma comb_lb (n : ℕ) : lb (comb n) = n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rfl
    · simp only [comb]; rw [lb_node (comb_ne h), ih]; simp only [sz]; omega

lemma comb_ok {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : Ok m (comb n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨trivial, ih, hm, fun _ => ?_⟩
    have := comb_fa n
    simp only [sz]; omega

lemma ok_mono {m m' : ℕ} (h : m ≤ m') (t : T) (ht : Ok m t) : Ok m' t := by
  induction t with
  | nil => trivial
  | node u l r h1 h2 =>
    obtain ⟨a, b, c, d⟩ := ht
    exact ⟨h1 a, h2 b, by omega, fun hr => (d hr).trans h⟩

lemma PD_ins {m : ℕ} (hm : 1 ≤ m) : ∀ v, PD m v → ∀ a ∈ Bs .nil (comb m) v,
    PD (m + 1) a ∧ fa (rs a) = fa (rs v) ∧ (rs a = .nil ↔ rs v = .nil) := by
  intro v
  induction v with
  | nil =>
    intro h a ha
    simp only [Bs, Finset.mem_singleton] at ha
    subst ha
    exact ⟨⟨trivial, by simp⟩, rfl, Iff.rfl⟩
  | cons l v ih =>
    intro h a ha
    rw [Bs_cons] at ha
    obtain ⟨b, hb, ha⟩ := ha
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := ih (PD_tail h) b hb
    obtain ⟨o1, o2, o3, o4⟩ := h.1
    have hl := h.2 l (by simp)
    have o1' := ok_mono (Nat.le_succ m) _ o1
    rcases ha with rfl | rfl
    · refine ⟨⟨⟨o1', c1, by omega, fun hr => ?_⟩, ?_⟩, rfl, by simp [rs]⟩
      · rw [c3]
        have := o4 (fun h' => hr (c4.2 h')); omega
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact c2 x hx
    · have hf := fa_rs_le (PD_tail h).2
      refine ⟨⟨?_, ?_⟩, rfl, by simp [rs]⟩
      · simp only [rs, Ok, true_and, lb, fa, sz, comb_sz, comb_lb, comb_fa' m hm, c3]
        refine ⟨o1', ⟨⟨comb_ok (by omega) m, ⟨c1, by omega, fun _ => by omega⟩, by omega,
          fun _ => by omega⟩, by omega, fun _ => by omega⟩, by omega, fun _ => by omega⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | rfl | hx
        · omega
        · simp [sz]
        · rw [comb_sz]
        · simp [sz]
        · exact c2 x hx

lemma gD_lt {m : ℕ} (hm : 1 ≤ m) : gr (cnt (PD m)) 1 < gr (cnt (PD (m + 1))) 1 :=
  gr_lt (sep := .nil) (z := comb m) (M := m) (comb_ne hm) hm (PD_super hm) (PD_super (by omega))
    (fun v hv h => by have := hv.2 _ h; rw [comb_sz] at this; omega)
    (fun v hv => hv.2) (fun v hv a ha => (PD_ins hm v hv a ha).1)

/-! ### the ascending words -/

def il : List T → T
  | [] => .nil
  | S :: v => rapp S (.node () (il v) .nil)

def ga : List T → ℕ
  | [] => 0
  | .nil :: v => ga v + 1
  | S :: _ => fa S - 1

lemma ga_ne {S : T} {v : List T} (h : S ≠ .nil) : ga (S :: v) = fa S - 1 := by
  cases S with
  | nil => exact absurd rfl h
  | node => rfl

def J0 (m : ℕ) : List T → Prop
  | [] => True
  | S :: v => J0 m v ∧ Ok m S ∧ sz S + 1 ≤ m ∧ (S ≠ .nil → sz S - lb S + 1 + ga v ≤ m)

def PJ (m : ℕ) (v : List T) : Prop := J0 m v ∧ ga v + 2 ≤ m

def one : T := .node () .nil .nil

lemma one_ne : one ≠ .nil := by simp [one]

lemma il_node_ne {v : List T} : (BinaryTree.node () (il v) .nil : T) ≠ .nil := by simp

lemma sz_il (v : List T) : sz (il v) = wt v := by
  induction v with
  | nil => rfl
  | cons S v ih => simp only [il, sz_rapp, sz, ih, wt]; omega

lemma il_inj : Function.Injective il := by
  intro v
  induction v with
  | nil =>
    intro v' h
    cases v' with
    | nil => rfl
    | cons => exact absurd h.symm (rapp_ne il_node_ne)
  | cons S v ih =>
    intro v' h
    cases v' with
    | nil => exact absurd h (rapp_ne il_node_ne)
    | cons S' v' =>
      obtain ⟨h1, h2⟩ := rapp_inj _ _ _ _ il_node_ne il_node_ne rfl rfl h
      simp only [BinaryTree.node.injEq, true_and, and_true] at h2
      rw [h1, ih h2]

lemma ga_append (v v' : List T) (h : ga v' = 0) : ga (v ++ v') = ga v := by
  induction v with
  | nil => simpa [ga] using h
  | cons S v ih =>
    by_cases hS : S = .nil
    · subst hS; simp only [List.cons_append, ga, ih]
    · rw [List.cons_append, ga_ne hS, ga_ne hS]

lemma one_J {m : ℕ} (hm : 2 ≤ m) {v : List T} (h : PJ m v) : PJ m (one :: v) := by
  refine ⟨⟨h.1, ⟨trivial, trivial, by simp [lb]; omega, by simp⟩, by simp [one, sz]; omega, fun _ => ?_⟩, ?_⟩
  · have := h.2; simp [one, sz, lb]; omega
  · simp [ga, one, fa]; omega

lemma J0_append {m : ℕ} {v v' : List T} (h : J0 m v) (h' : J0 m v') (h0 : ga v' = 0) :
    J0 m (v ++ v') := by
  induction v with
  | nil => exact h'
  | cons S v ih =>
    obtain ⟨a, b, c, d⟩ := h
    refine ⟨ih a, b, c, fun hS => ?_⟩
    have := ga_append v v' h0
    change sz S - lb S + 1 + ga (v ++ v') ≤ m
    rw [this]; exact d hS

lemma PJ_super {m : ℕ} (hm : 2 ≤ m) : Super (cnt (PJ m)) (sz one + 1) := by
  refine super_cnt one ⟨trivial, by simpa [ga] using hm⟩ ?_
  intro v v' h h'
  have h1 := one_J hm h'
  have h0 : ga (one :: v') = 0 := by simp [ga, one, fa]
  exact ⟨J0_append h.1 h1.1 h0, by rw [ga_append _ _ h0]; exact h.2⟩

lemma J0_sz {m : ℕ} {v : List T} (h : J0 m v) : ∀ l ∈ v, sz l + 1 ≤ m := by
  induction v with
  | nil => simp
  | cons S v ih =>
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact h.2.2.1
    · exact ih h.1 l hl

lemma PJ_ins {m : ℕ} (hm : 2 ≤ m) : ∀ v, PJ m v → ∀ a ∈ Bs one (comb m) v,
    PJ (m + 1) a ∧ ga a ≤ ga v := by
  intro v
  induction v with
  | nil =>
    intro h a ha
    simp only [Bs, Finset.mem_singleton] at ha
    subst ha
    exact ⟨⟨trivial, by simp [ga]; omega⟩, le_rfl⟩
  | cons S v ih =>
    intro h a ha
    rw [Bs_cons] at ha
    obtain ⟨b, hb, ha⟩ := ha
    obtain ⟨⟨o1, o2, o3, o4⟩, o5⟩ := h
    have hga : ga v + 2 ≤ m := by
      by_cases hS : S = .nil
      · subst hS; simp only [ga] at o5; omega
      · have h1 := o4 hS
        have h2 := lb_lt hS
        omega
    obtain ⟨⟨c1, c2⟩, c3⟩ := ih ⟨o1, hga⟩ b hb
    have o2' := ok_mono (Nat.le_succ m) _ o2
    rcases ha with rfl | rfl
    · have hle : ga (S :: b) ≤ ga (S :: v) := by
        by_cases hS : S = .nil
        · subst hS; simp only [ga]; omega
        · rw [ga_ne hS, ga_ne hS]
      refine ⟨⟨⟨c1, o2', by omega, fun hS => ?_⟩, by omega⟩, hle⟩
      have := o4 hS; omega
    · have q1 : PJ (m + 1) (one :: b) := one_J (by omega) ⟨c1, c2⟩
      have g1 : ∀ x, ga (one :: x) = 0 := fun x => by simp [ga, one, fa]
      have g2 : ga (comb m :: one :: b) = 0 := by
        rw [ga_ne (comb_ne (by omega)), comb_fa' m (by omega)]
      have q2 : PJ (m + 1) (comb m :: one :: b) := by
        refine ⟨⟨q1.1, comb_ok (by omega) m, by rw [comb_sz], fun _ => ?_⟩, by omega⟩
        rw [comb_sz, comb_lb, g1]; omega
      have q3 := one_J (by omega) q2
      have hle : ga (S :: one :: comb m :: one :: b) ≤ ga (S :: v) := by
        by_cases hS : S = .nil
        · subst hS
          have := g1 (comb m :: one :: b)
          simp only [ga] at this ⊢; omega
        · rw [ga_ne hS, ga_ne hS]
      refine ⟨⟨⟨q3.1, o2', by omega, fun hS => ?_⟩, by omega⟩, hle⟩
      have := o4 hS
      rw [g1]; omega

lemma gJ_lt {m : ℕ} (hm : 2 ≤ m) : gr (cnt (PJ m)) 2 < gr (cnt (PJ (m + 1))) 2 :=
  gr_lt (sep := one) (z := comb m) (M := m)
    (fun h => by have := congrArg sz h; rw [comb_sz] at this; simp [one, sz] at this; omega)
    (by omega) (PJ_super hm) (PJ_super (by omega))
    (fun v hv h => by have := J0_sz hv.1 _ h; rw [comb_sz] at this; omega)
    (fun v hv => J0_sz hv.1) (fun v hv a ha => (PJ_ins hm v hv a ha).1)

/-! ### lower bounds -/

noncomputable def a (m n : ℕ) : ℕ := (Trees m n).ncard

lemma Trees_fin (m n : ℕ) : (Trees m n).Finite := (trees_fin n).subset fun _ h => h.1

def KK (m n : ℕ) : Set T := {t | sz t = n ∧ Ok m t ∧ lb t + 1 ≤ m}

lemma KK_fin (m n : ℕ) : (KK m n).Finite := (trees_fin n).subset fun _ h => h.1

lemma a_le_four (m n : ℕ) : a m n ≤ 4 ^ n :=
  ((Set.ncard_le_ncard (fun _ h => h.1) (trees_fin n)).trans (ncard_sz n).le).trans (catalan_le n)

lemma cntD_le {m : ℕ} (hm : 1 ≤ m) {q n : ℕ} (h : q ≤ n) : cnt (PD m) q ≤ a m n := by
  have h1 : cnt (PD m) q ≤ cnt (PD m) n := monotone_nat_of_le_succ (PD_super hm).mono_succ h
  refine h1.trans (Set.ncard_le_ncard_of_injOn rs ?_ rs_inj.injOn (Trees_fin m n))
  rintro v ⟨h2, h3⟩
  exact ⟨(sz_rs v).trans h3, h2.1⟩

lemma fa_il (v : List T) : fa (il v) ≤ ga v + 1 := by
  induction v with
  | nil => simp [il, fa]
  | cons S v ih =>
    by_cases hS : S = .nil
    · subst hS; simp only [il, rapp, fa, ga]; omega
    · rw [il, fa_rapp hS, ga_ne hS]; omega

lemma il_KK {m : ℕ} (hm : 1 ≤ m) (v : List T) (h : J0 m v) : Ok m (il v) ∧ lb (il v) + 1 ≤ m := by
  induction v with
  | nil => exact ⟨trivial, by simpa [il, lb] using hm⟩
  | cons S v ih =>
    obtain ⟨a, b, c, d⟩ := h
    obtain ⟨e, f⟩ := ih a
    refine ⟨?_, ?_⟩
    · rw [il, ok_rapp _ il_node_ne]
      refine ⟨b, ⟨e, trivial, f, by simp⟩, fun hS => ?_⟩
      have := d hS
      have := fa_il v
      simp only [fa]; omega
    · rw [il, lb_rapp _ il_node_ne]; simpa [lb] using c

lemma cntJ_le {m : ℕ} (hm : 2 ≤ m) {q n : ℕ} (h : q ≤ n) : cnt (PJ m) q ≤ a m n := by
  have h1 : cnt (PJ m) q ≤ (KK m q).ncard := by
    refine Set.ncard_le_ncard_of_injOn il ?_ il_inj.injOn (KK_fin m q)
    rintro v ⟨h2, h3⟩
    exact ⟨(sz_il v).trans h3, il_KK (by omega) v h2.1⟩
  have h2 : (KK m q).ncard ≤ (KK m n).ncard := by
    refine monotone_nat_of_le_succ (f := fun n => (KK m n).ncard) (fun k => ?_) h
    refine Set.ncard_le_ncard_of_injOn (fun t => .node () t .nil) ?_ ?_ (KK_fin m _)
    · rintro t ⟨a, b, c⟩
      exact ⟨by simp [sz, a], ⟨b, trivial, c, by simp⟩, by simp [lb]; omega⟩
    · intro t _ t' _ h; simpa using h
  exact (h1.trans h2).trans (Set.ncard_le_ncard (fun t h => ⟨h.1, h.2.1⟩) (Trees_fin m n))

/-! ### upper bounds -/

def nl (r : ℕ) : List T := List.replicate r .nil

lemma nl_succ (r : ℕ) : nl (r + 1) = .nil :: nl r := rfl

lemma ga_nl (r : ℕ) (v : List T) : ga (nl r ++ v) = r + ga v := by
  induction r with
  | zero => simp [nl]
  | succ r ih => rw [nl_succ, List.cons_append]; simp only [ga, ih]; omega

lemma J0_nl {m : ℕ} (hm : 1 ≤ m) (r : ℕ) {v : List T} (h : J0 m v) : J0 m (nl r ++ v) := by
  induction r with
  | zero => simpa [nl] using h
  | succ r ih =>
    rw [nl_succ, List.cons_append]
    exact ⟨ih, trivial, by simpa [sz] using hm, fun h => absurd rfl h⟩

lemma KK_dec {m : ℕ} (hm : 2 ≤ m) : ∀ (n : ℕ) (t : T), sz t = n → Ok m t → lb t + 1 ≤ m →
    (∃ r, t = il (nl r) ∧ fa t = r) ∨
    ∃ r v e, e ≤ 1 ∧ PJ m v ∧ t = il (nl r ++ (v ++ nl e)) ∧ fa t = 1 + r + ga v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht h1 h2
    by_cases h0 : t = .nil
    · subst h0; exact Or.inl ⟨0, rfl, rfl⟩
    · obtain ⟨S, r, p1, p2, rfl, p3⟩ := exists_rapp t h0
      cases r with
      | nil => exact absurd rfl p1
      | node u t' r' =>
        have hr' : r' = .nil := by
          by_contra h
          rw [lb_node h] at p2; omega
        subst hr'
        rw [ok_rapp _ p1] at h1
        obtain ⟨o1, ⟨o2, -, o3, -⟩, o4⟩ := h1
        rw [sz_rapp] at ht
        simp only [sz] at ht
        simp only [fa] at o4
        by_cases hS : S = .nil
        · subst hS
          rcases ih _ (by omega) t' rfl o2 o3 with ⟨r, e1, e2⟩ | ⟨r, v, e, e1, e2, e3, e4⟩
          · exact Or.inl ⟨r + 1, by rw [nl_succ, il, ← e1], by simp only [rapp, fa]; omega⟩
          · exact Or.inr ⟨r + 1, v, e, e1, e2, by rw [nl_succ, List.cons_append, il, ← e3],
              by simp only [rapp, fa]; omega⟩
        · right
          have o5 := o4 hS
          have s1 := fa_le S
          have s2 : sz S + 1 ≤ m := by omega
          have s3 := fa_pos hS
          have s4 := lb_lt hS
          have s5 : ∀ v, ga (S :: v) = fa S - 1 := fun v => ga_ne hS
          rcases ih _ (by omega) t' rfl o2 o3 with ⟨r, e1, e2⟩ | ⟨r, v, e, e1, e2, e3, e4⟩
          · rcases Nat.eq_zero_or_pos r with rfl | hr
            · refine ⟨0, [S], 0, by omega, ⟨⟨trivial, o1, s2, fun _ => ?_⟩, ?_⟩, ?_, ?_⟩
              · simp only [ga]; omega
              · rw [s5]; omega
              · simp only [nl, List.replicate_zero, List.nil_append, List.append_nil, il]
                rw [e1]; rfl
              · rw [fa_rapp hS, s5]; omega
            · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
              have g := ga_nl k []
              rw [List.append_nil] at g
              refine ⟨0, S :: nl k, 1, le_rfl, ⟨⟨?_, o1, s2, fun _ => ?_⟩, ?_⟩, ?_, ?_⟩
              · have := J0_nl (m := m) (by omega) k (v := []) trivial
                rwa [List.append_nil] at this
              · rw [g]; simp only [ga]; omega
              · rw [s5]; omega
              · have : nl k ++ nl 1 = nl (k + 1) := by
                  simp only [nl, List.replicate_append_replicate]
                rw [List.cons_append, this]
                simp only [nl, List.replicate_zero, List.nil_append, il]
                rw [e1]; rfl
              · rw [fa_rapp hS, s5]; omega
          · refine ⟨0, S :: (nl r ++ v), e, e1, ⟨⟨J0_nl (by omega) r e2.1, o1, s2, fun _ => ?_⟩, ?_⟩,
              ?_, ?_⟩
            · rw [ga_nl]; omega
            · rw [s5]; omega
            · rw [List.cons_append, List.append_assoc]
              conv_rhs => rw [nl, List.replicate_zero, List.nil_append, il, ← e3]
            · rw [fa_rapp hS, s5]; omega

lemma wt_nl (r : ℕ) : wt (nl r) = r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [nl_succ]; simp only [wt, sz, ih]; omega

lemma KK_le {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 1 ≤ α) (h : gr (cnt (PJ m)) 2 ≤ α) (q : ℕ) :
    ((KK m q).ncard : ℝ) ≤ 2 * (q + 1) * α ^ (q + 2) := by
  classical
  have hs := PJ_super hm
  have h1 : KK m q ⊆ ⋃ p ∈ (Finset.range (q + 1) ×ˢ Finset.range 2),
      (fun v => il (nl p.1 ++ (v ++ nl p.2))) '' (Wd (PJ m) (q - p.1 - p.2)) := by
    rintro t ⟨t1, t2, t3⟩
    simp only [Set.mem_iUnion, Finset.mem_product, Finset.mem_range]
    rcases KK_dec hm _ t rfl t2 t3 with ⟨r, e1, -⟩ | ⟨r, v, e, e1, e2, e3, -⟩
    · have : r = q := by rw [← t1, e1, sz_il, wt_nl]
      subst this
      exact ⟨(r, 0), ⟨by simp, by simp⟩, [], ⟨⟨trivial, by simpa [ga] using hm⟩, by simp [wt]⟩,
        by simp [nl, e1]⟩
    · have : r + (wt v + e) = q := by
        rw [← t1, e3, sz_il, wt_append, wt_append, wt_nl, wt_nl]
      exact ⟨(r, e), ⟨by simp only; omega, by simp only; omega⟩, v, ⟨e2, by simp only; omega⟩, e3.symm⟩
  have hfin : ∀ p : ℕ × ℕ, ((fun v => il (nl p.1 ++ (v ++ nl p.2))) ''
      (Wd (PJ m) (q - p.1 - p.2))).Finite := fun p => (Wd_fin _ _).image _
  have h2 : (KK m q).ncard ≤ ∑ p ∈ (Finset.range (q + 1) ×ˢ Finset.range 2),
      cnt (PJ m) (q - p.1 - p.2) := by
    refine (Set.ncard_le_ncard h1 (Set.Finite.biUnion (Finset.finite_toSet _) fun p _ => hfin p)).trans ?_
    refine (Finset.set_ncard_biUnion_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    exact Set.ncard_image_le (Wd_fin _ _)
  have h3 : ((KK m q).ncard : ℝ) ≤ ∑ p ∈ (Finset.range (q + 1) ×ˢ Finset.range 2),
      (cnt (PJ m) (q - p.1 - p.2) : ℝ) := by exact_mod_cast h2
  refine h3.trans ?_
  have h4 : ∀ p ∈ (Finset.range (q + 1) ×ˢ Finset.range 2),
      (cnt (PJ m) (q - p.1 - p.2) : ℝ) ≤ α ^ (q + 2) := by
    intro p _
    have h5 := hs.le_gr (q - p.1 - p.2)
    have h6 : 0 ≤ gr (cnt (PJ m)) (sz one + 1) := by linarith [hs.one_le]
    calc _ ≤ _ := h5
      _ ≤ α ^ (q - p.1 - p.2 + 2) := pow_le_pow_left₀ h6 h _
      _ ≤ _ := pow_le_pow_right₀ hα (by omega)
  refine (Finset.sum_le_sum h4).trans ?_
  rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

lemma tree_dec {m : ℕ} (hm : 1 ≤ m) (t : T) (h0 : t ≠ .nil) (h : Ok m t) :
    ∃ v l, PD m v ∧ Ok m l ∧ lb l + 1 ≤ m ∧ t = rapp (rs v) (.node () l .nil) := by
  induction t with
  | nil => exact absurd rfl h0
  | node u l r h1 h2 =>
    obtain ⟨o1, o2, o3, o4⟩ := h
    by_cases hr : r = .nil
    · subst hr
      exact ⟨[], l, ⟨trivial, by simp⟩, o1, o3, rfl⟩
    · obtain ⟨v, l', p1, p2, p3, p4⟩ := h2 hr o2
      have h4 := o4 hr
      have h5 := fa_pos hr
      refine ⟨l :: v, l', ⟨⟨o1, p1.1, o3, fun hv => ?_⟩, ?_⟩, p2, p3, by rw [p4]; rfl⟩
      · rw [p4, fa_rapp hv] at h4; exact h4
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact p1.2 x hx

lemma a_le {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 1 ≤ α) (hJ : gr (cnt (PJ m)) 2 ≤ α)
    (hD : gr (cnt (PD m)) 1 ≤ α) (n : ℕ) (hn : 1 ≤ n) :
    (a m n : ℝ) ≤ (4 * α ^ 2) * (n : ℝ) ^ 2 * α ^ n := by
  classical
  have hs := PD_super (m := m) (by omega)
  have h1 : Trees m n ⊆ ⋃ p ∈ Finset.range n,
      (fun x : List T × T => rapp (rs x.1) (.node () x.2 .nil)) ''
        (Wd (PD m) p ×ˢ KK m (n - 1 - p)) := by
    rintro t ⟨t1, t2⟩
    simp only [Set.mem_iUnion, Finset.mem_range]
    have h0 : t ≠ .nil := by rintro rfl; simp [sz] at t1; omega
    obtain ⟨v, l, p1, p2, p3, p4⟩ := tree_dec (by omega) t h0 t2
    rw [p4, sz_rapp, sz_rs] at t1
    simp only [sz] at t1
    exact ⟨wt v, by omega, (v, l), ⟨⟨p1, rfl⟩, ⟨by simp only; omega, p2, p3⟩⟩, p4.symm⟩
  have hfin : ∀ p : ℕ, (Wd (PD m) p ×ˢ KK m (n - 1 - p)).Finite :=
    fun p => (Wd_fin _ _).prod (KK_fin _ _)
  have h2 : a m n ≤ ∑ p ∈ Finset.range n, cnt (PD m) p * (KK m (n - 1 - p)).ncard := by
    refine (Set.ncard_le_ncard h1
      (Set.Finite.biUnion (Finset.finite_toSet _) fun p _ => (hfin p).image _)).trans ?_
    refine (Finset.set_ncard_biUnion_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    refine (Set.ncard_image_le (hfin p)).trans ?_
    rw [Set.ncard_prod]; rfl
  have h3 : (a m n : ℝ) ≤ ∑ p ∈ Finset.range n,
      (cnt (PD m) p : ℝ) * ((KK m (n - 1 - p)).ncard : ℝ) := by exact_mod_cast h2
  refine h3.trans ?_
  have h4 : ∀ p ∈ Finset.range n, (cnt (PD m) p : ℝ) * ((KK m (n - 1 - p)).ncard : ℝ) ≤
      2 * n * α ^ (n + 2) := by
    intro p hp
    have hp := Finset.mem_range.1 hp
    have h6 : 0 ≤ gr (cnt (PD m)) (sz .nil + 1) := by linarith [hs.one_le]
    have h5 : (cnt (PD m) p : ℝ) ≤ α ^ (p + 1) := (hs.le_gr p).trans (pow_le_pow_left₀ h6 hD _)
    have h7 := KK_le hm hα hJ (n - 1 - p)
    have h8 : ((n - 1 - p : ℕ) : ℝ) + 1 ≤ n := by
      have : n - 1 - p + 1 ≤ n := by omega
      exact_mod_cast this
    calc _ ≤ α ^ (p + 1) * (2 * (((n - 1 - p : ℕ) : ℝ) + 1) * α ^ (n - 1 - p + 2)) :=
          mul_le_mul h5 h7 (by positivity) (by positivity)
      _ = 2 * (((n - 1 - p : ℕ) : ℝ) + 1) * α ^ (n + 2) := by
          have : n + 2 = (p + 1) + (n - 1 - p + 2) := by omega
          rw [this, pow_add]; ring
      _ ≤ _ := by gcongr
  refine (Finset.sum_le_sum h4).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_add]
  have : 0 ≤ (n:ℝ)^2 * α ^ n * α ^ 2 := by positivity
  nlinarith

/-! ### `m = 1` -/

lemma ok_one (t : T) (h : Ok 1 t) :
    (fa t ≤ 1 → t = comb (sz t)) ∧ (lb t = 0 → t = il (nl (sz t))) ∧ (fa t ≤ 1 ∨ lb t = 0) := by
  induction t with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl, Or.inl (by simp [fa])⟩
  | node u l r h1 h2 =>
    obtain ⟨o1, o2, o3, o4⟩ := h
    have i1 := h1 o1
    have i2 := h2 o2
    have p : r ≠ .nil → l = .nil ∧ fa r ≤ 1 := by
      intro hr
      have := o4 hr
      have := fa_pos hr
      exact ⟨sz_eq_zero.1 (by omega), by omega⟩
    refine ⟨fun h => ?_, fun h => ?_, ?_⟩
    · have hl : l = .nil := by
        by_contra hl
        have := fa_pos hl
        simp only [fa] at h; omega
      subst hl
      have hr : fa r ≤ 1 := by
        by_cases hr : r = .nil
        · subst hr; simp [fa]
        · exact (p hr).2
      simp only [sz, zero_add, comb]
      rw [← i2.1 hr]
    · have hr : r = .nil := by
        by_contra hr
        rw [lb_node hr] at h; omega
      subst hr
      simp only [sz, add_zero]
      rw [nl_succ, il, ← i1.2.1 (by omega)]; rfl
    · by_cases hr : r = .nil
      · subst hr; exact Or.inr rfl
      · left; simp only [fa, (p hr).1]; omega

lemma a_one_le (n : ℕ) : a 1 n ≤ 2 := by
  classical
  have : Trees 1 n ⊆ (({comb n, il (nl n)} : Finset T) : Set T) := by
    rintro t ⟨rfl, h⟩
    obtain ⟨h1, h2, h3 | h3⟩ := ok_one t h
    · simp [← h1 h3]
    · simp [← h2 h3]
  refine (Set.ncard_le_ncard this (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_le_two

/-! ### the limits -/

noncomputable def al (m : ℕ) : ℝ :=
  if m = 1 then 1 else max (gr (cnt (PD m)) 1) (gr (cnt (PJ m)) 2)

lemma al_lim {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ => (a m n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (al m)) := by
  have hD := PD_super hm
  by_cases h1 : m = 1
  · subst h1
    rw [al, if_pos rfl]
    refine tendsto_root (C := 2) one_pos (fun x hx => ?_) (fun n hn => ?_)
    · exact hD.eventually_lt (fun q n h => cntD_le le_rfl h) (hx.trans_le hD.one_le)
    · have h2 : (a 1 n : ℝ) ≤ 2 := by exact_mod_cast a_one_le n
      have h3 : (1:ℝ) ≤ n := by exact_mod_cast hn
      rw [one_pow, mul_one]
      nlinarith
  · have h2 : 2 ≤ m := by omega
    have hJ := PJ_super h2
    rw [al, if_neg h1]
    have hα : 1 ≤ max (gr (cnt (PD m)) 1) (gr (cnt (PJ m)) 2) := le_max_of_le_left hD.one_le
    refine tendsto_root (by linarith) (fun x hx => ?_)
      (fun n hn => a_le h2 hα (le_max_right _ _) (le_max_left _ _) n hn)
    rcases lt_max_iff.1 hx with hx | hx
    · exact hD.eventually_lt (fun q n h => cntD_le hm h) hx
    · exact hJ.eventually_lt (fun q n h => cntJ_le h2 h) hx

lemma gD_le_al (m : ℕ) (hm : 2 ≤ m) : gr (cnt (PD m)) 1 ≤ al m := by
  rw [al, if_neg (by omega)]; exact le_max_left _ _

lemma al_lt {m : ℕ} (hm : 1 ≤ m) : al m < al (m + 1) := by
  have h2 := gD_le_al (m + 1) (by omega)
  have h3 := gD_lt hm
  by_cases h1 : m = 1
  · have : 1 ≤ gr (cnt (PD m)) 1 := (PD_super hm).one_le
    have h4 : al m = 1 := by rw [al, if_pos h1]
    linarith
  · conv_lhs => rw [al, if_neg h1]
    refine max_lt (h3.trans_le h2) ((gJ_lt (by omega)).trans_le ?_)
    rw [al, if_neg (by omega)]; exact le_max_right _ _

lemma al_le_four {m : ℕ} (hm : 1 ≤ m) : al m ≤ 4 := by
  rw [al]
  split_ifs with h
  · norm_num
  · exact max_le (PD_super hm).gr_le_four (PJ_super (by omega)).gr_le_four

lemma ok_small {m : ℕ} (hm : 1 ≤ m) (t : T) (h : sz t ≤ m) : Ok m t := by
  induction t with
  | nil => trivial
  | node u l r h1 h2 =>
    simp only [sz] at h
    have := lb_le l
    have := fa_le r
    exact ⟨h1 (by omega), h2 (by omega), by omega, fun _ => by omega⟩

lemma sz_le_wt {v : List T} : ∀ l ∈ v, sz l + 1 ≤ wt v := by
  induction v with
  | nil => simp
  | cons l v ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simp only [wt]; omega
    · have := ih x hx; simp only [wt]; omega

lemma catalan_le_gD {m : ℕ} (hm : 1 ≤ m) : (catalan m : ℝ) ≤ gr (cnt (PD m)) 1 ^ (m + 1) := by
  have h : catalan m = cnt (PD m) m := by
    rw [← Wd_all, cnt]
    congr 1
    ext v
    constructor
    · intro h
      have h : wt v = m := h
      exact ⟨⟨ok_small hm _ (by rw [sz_rs, h]), fun l hl => by have := sz_le_wt l hl; omega⟩, h⟩
    · exact fun h => h.2
  rw [h]; exact (PD_super hm).le_gr m

lemma al_tendsto : Tendsto al atTop (𝓝 4) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    rcases le_or_gt x 0 with hx0 | hx0
    · filter_upwards [eventually_ge_atTop 2] with m hm
      have : 1 ≤ gr (cnt (PD m)) 1 := (PD_super (by omega)).one_le
      linarith [gD_le_al m hm]
    · have hr : 1 < 4 / x := (one_lt_div hx0).2 hx
      filter_upwards [poly_lt_pow (4 * x) 2 hr, eventually_ge_atTop 2] with m h1 h2
      refine lt_of_lt_of_le ?_ (gD_le_al m h2)
      by_contra hc
      push Not at hc
      have h3 := catalan_le_gD (m := m) (by omega)
      have h0 : 0 ≤ gr (cnt (PD m)) 1 := zero_le_one.trans (PD_super (by omega)).one_le
      have h4 := h3.trans (pow_le_pow_left₀ h0 hc _)
      have h5 := Nat.four_pow_le_two_mul_self_mul_centralBinom m (by omega)
      rw [← succ_mul_catalan_eq_centralBinom] at h5
      have h6 : (4:ℝ) ^ m ≤ 2 * m * ((m + 1) * catalan m) := by exact_mod_cast h5
      rw [div_pow, lt_div_iff₀ (by positivity)] at h1
      have h7 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      have h8 : 2 * (m:ℝ) * ((m + 1) * catalan m) ≤ 4 * (m:ℝ) ^ 2 * x ^ (m + 1) := by
        calc 2 * (m:ℝ) * ((m + 1) * catalan m) ≤ 2 * (m:ℝ) * ((m + m) * x ^ (m + 1)) := by gcongr
          _ = _ := by ring
      have h9 : 4 * x * (m:ℝ) ^ 2 * x ^ m = 4 * (m:ℝ) ^ 2 * x ^ (m + 1) := by ring
      linarith
  · intro x hx
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (al_le_four hm).trans_lt hx

end OMA.P_arxiv_2604_22135_c2

open OMA.P_arxiv_2604_22135_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_22135_c2.main := by
  refine ⟨fun m hm => ⟨⟨fun j s t => (Piece m (m - 1 - j) s t).ncard, stateCount_rec hm⟩,
    exists_rec hm, ?_⟩, al, fun m hm => ?_, by simp [al], fun m hm => al_lt hm,
    fun m hm => (al_lt hm).trans_le (al_le_four (by omega)), al_tendsto⟩
  · obtain ⟨E, hE⟩ := exists_rec hm
    exact rational_of_rec _ E hE
  · have := al_lim hm
    simp only [a, ← A_eq hm] at this
    exact this
