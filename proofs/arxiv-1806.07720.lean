import OMAStatements.S_arxiv_1806_07720
-- Earlier partial proof by: gpt-6.3-astra

open OMA.S_arxiv_1806_07720

namespace H
section Loose
open Finset

variable {N k : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
abbrev Edge (N : ℕ) := Finset (Fin N)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
abbrev Colour (N : ℕ) := Edge N → Bool

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
def block (d : ℕ) (f : ℕ → Fin N) (A : Edge N) (x : Fin N) :=
  Set.InjOn f (Set.Iio d) ∧ (range d).image f = A ∧ f 0 = x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
lemma enumerate {A : Edge N} {d : ℕ} (h : A.card=d) {x : Fin N} (m : x∈A) :
    ∃ f, block d f A x := (by
  have pos : 0<d := h ▸ card_pos.mpr ⟨x,m⟩
  let e := Fintype.equivFinOfCardEq (show Fintype.card A = d by simpa using h)
  let u : Fin d := ⟨0,pos⟩
  let g := (Equiv.swap u (e ⟨x,m⟩)).trans e.symm
  let f (j : ℕ) := if p : j<d then (g ⟨j,p⟩).val else x
  refine ⟨f,?_,?_,?_⟩
  · intro i p j q z
    simp only [Set.mem_Iio] at p q
    simp only [f,dif_pos p,dif_pos q] at z
    exact congrArg Fin.val (g.injective (Subtype.ext z))
  · ext y
    constructor
    · intro z
      obtain ⟨j,e,rfl⟩ := mem_image.mp z
      simp only [f,dif_pos (mem_range.mp e)]
      exact (g ⟨j,mem_range.mp e⟩).prop
    · intro z
      obtain ⟨j,hj⟩ := g.surjective ⟨y,z⟩
      exact mem_image.mpr ⟨j.val,mem_range.mpr j.isLt,by simp [f,j.isLt,hj]⟩
  · change f u.val = x
    simp [f,g,u,pos])
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
lemma exchange {f : Edge N → Bool} {P Q : Edge N} (eq : P.card = Q.card)
    (ne : f P ≠ f Q) : ∃ U W : Edge N, U ⊆ P∪Q ∧ W ⊆ P∪Q ∧ U.card=P.card ∧ W.card=P.card ∧
      (U∪W).card=P.card+1 ∧ f U ≠ f W := (by
  induction n : (P\Q).card using Nat.strong_induction_on generalizing P with
  | h n ih =>
    have a : ¬P ⊆ Q := fun u => ne (congrArg f (eq_of_subset_of_card_le u eq.ge))
    have b : ¬Q ⊆ P := fun u => ne (congrArg f (eq_of_subset_of_card_le u eq.le).symm)
    obtain ⟨x,xp,xq⟩ := not_subset.mp a
    obtain ⟨y,yq,yp⟩ := not_subset.mp b
    let T := insert y (P.erase x)
    have small : T ⊆ P∪Q := insert_subset (mem_union_right _ yq)
      ((erase_subset _ _).trans subset_union_left)
    have sz : T.card = P.card := by
      unfold T
      rw [card_insert_of_notMem (fun m => yp (mem_of_mem_erase m)),
        card_erase_of_mem xp,Nat.sub_add_cancel (card_pos.mpr ⟨x,xp⟩)]
    by_cases r : f P = f T
    · have sub : T\Q ⊂ P\Q := by
        constructor
        · intro z m
          obtain ⟨v,w⟩ := mem_sdiff.mp m
          rcases mem_insert.mp v with e|e
          · exact False.elim (w (e.symm ▸ yq))
          exact mem_sdiff.mpr ⟨mem_of_mem_erase e,w⟩
        · intro u
          have mt := (mem_sdiff.mp (u (mem_sdiff.mpr ⟨xp,xq⟩))).1
          rcases mem_insert.mp mt with e|e
          · exact yp (e ▸ xp)
          exact notMem_erase _ _ e
      obtain ⟨U,W,l,m,h,j,o,g⟩ := ih _ (by rw [←n];exact card_lt_card sub) (sz.trans eq) (fun h => ne (r.trans h)) rfl
      have s : T∪Q ⊆ P∪Q := union_subset small subset_union_right
      exact ⟨U,W,l.trans s,m.trans s,h.trans sz,j.trans sz,by omega,g⟩
    refine ⟨P,T,subset_union_left,small,rfl,sz,?_,r⟩
    have e : P∪T = insert y P := by ext; simp [T];tauto
    rw [e,card_insert_of_notMem yp])
end Loose

section Paths
open Finset

/-- A loose path with `l` edges, all of colour `b`, from the end `x` to the end `y`,
whose vertex set is exactly `S`. -/
def LPath {N : ℕ} (col : Finset (Fin N) → Bool) (b : Bool) (k l : ℕ) (x y : Fin N)
    (S : Finset (Fin N)) : Prop :=
  ∃ f : ℕ → Fin N, Set.InjOn f (Set.Iio (l * (k - 1) + 1)) ∧
    (range (l * (k - 1) + 1)).image f = S ∧ f 0 = x ∧ f (l * (k - 1)) = y ∧
    ∀ i < l, col ((range k).image (fun j => f (i * (k - 1) + j))) = b

variable {N k l r : ℕ} {col : Finset (Fin N) → Bool} {b : Bool} {x y z : Fin N}
  {S T E : Finset (Fin N)}

theorem LPath.card (h : LPath col b k l x y S) : S.card = l * (k - 1) + 1 := (by
  obtain ⟨f, inj, rfl, -, -, -⟩ := h
  rw [card_image_of_injOn, card_range]
  simpa only [coe_range] using inj)

theorem LPath.left_mem (h : LPath col b k l x y S) : x ∈ S := (by
  obtain ⟨f, -, rfl, rfl, -, -⟩ := h
  exact mem_image_of_mem f (mem_range.mpr (by omega)))

theorem LPath.right_mem (h : LPath col b k l x y S) : y ∈ S := (by
  obtain ⟨f, -, rfl, -, rfl, -⟩ := h
  exact mem_image_of_mem f (mem_range.mpr (by omega)))

theorem LPath.ne (h : LPath col b k l x y S) (hk : 2 ≤ k) (hl : 1 ≤ l) : x ≠ y := (by
  obtain ⟨f, inj, -, rfl, rfl, -⟩ := h
  have pos : 0 < l * (k - 1) := Nat.mul_pos hl (by omega)
  intro e
  have := inj (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) e
  omega)

/-- One edge is a path between any two of its vertices. -/
theorem LPath.single (hE : E.card = k) (hx : x ∈ E) (hy : y ∈ E) (hne : x ≠ y)
    (hc : col E = b) : LPath col b k 1 x y E := (by
  obtain ⟨f, inj, im, h0⟩ := enumerate (d := k - 1)
    (by rw [card_erase_of_mem hy, hE] : (E.erase y).card = k - 1)
    (mem_erase.mpr ⟨hne, hx⟩)
  have pos : 1 < k := by
    rw [← hE]; exact one_lt_card.mpr ⟨x, hx, y, hy, hne⟩
  have ran : ∀ j, j < k - 1 → f j ∈ E.erase y := fun j hj => by
    rw [← im]; exact mem_image_of_mem f (mem_range.mpr hj)
  have whole : (range k).image (fun j => if j < k - 1 then f j else y) = E := by
    ext v
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      split_ifs with h
      · exact mem_of_mem_erase (ran j h)
      · exact hy
    · intro hv
      by_cases e : v = y
      · exact ⟨k - 1, by omega, by rw [if_neg (by omega), e]⟩
      · have : v ∈ E.erase y := mem_erase.mpr ⟨e, hv⟩
        rw [← im] at this
        obtain ⟨j, hj, rfl⟩ := mem_image.mp this
        have hj := mem_range.mp hj
        exact ⟨j, by omega, if_pos hj⟩
  refine ⟨fun j => if j < k - 1 then f j else y, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj e
    simp only [Set.mem_Iio, one_mul] at hi hj
    dsimp only at e
    split_ifs at e with p q q
    · exact inj p q e
    · exact absurd e (ne_of_mem_erase (ran i p))
    · exact absurd e.symm (ne_of_mem_erase (ran j q))
    · omega
  · rw [one_mul, Nat.sub_add_cancel (by omega)]; exact whole
  · simp only [if_pos (show 0 < k - 1 by omega), h0]
  · simp
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp only [zero_mul, zero_add]
    rw [whole, hc])

/-- Reversal. -/
theorem LPath.symm (h : LPath col b k l x y S) : LPath col b k l y x S := (by
  obtain ⟨f, inj, rfl, rfl, rfl, edges⟩ := h
  refine ⟨fun j => f (l * (k - 1) - j), ?_, ?_, by simp, by simp, ?_⟩
  · intro i hi j hj e
    simp only [Set.mem_Iio] at hi hj
    have := inj (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) e
    omega
  · ext v
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨_, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨l * (k - 1) - j, by omega, by congr 1; omega⟩
  · intro i hi
    rw [← edges (l - 1 - i) (by omega)]
    congr 1
    have e : l * (k - 1) = (l - 1 - i) * (k - 1) + i * (k - 1) + (k - 1) := by
      obtain ⟨t, rfl⟩ : ∃ t, l = t + i + 1 := ⟨l - 1 - i, by omega⟩
      rw [show t + i + 1 - 1 - i = t by omega]; ring
    ext v
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨k - 1 - j, by omega, by congr 1; omega⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨k - 1 - j, by omega, by congr 1; omega⟩)

/-- Concatenation of two paths that share exactly their common end. -/
theorem LPath.trans (h : LPath col b k l x y S) (g : LPath col b k r y z T)
    (hST : S ∩ T = {y}) : LPath col b k (l + r) x z (S ∪ T) := (by
  obtain ⟨f, fi, rfl, rfl, fy, fe⟩ := h
  obtain ⟨g, gi, rfl, gy, rfl, ge⟩ := g
  have len : (l + r) * (k - 1) = l * (k - 1) + r * (k - 1) := add_mul _ _ _
  let q : ℕ → Fin N := fun j => if j < l * (k - 1) then f j else g (j - l * (k - 1))
  have qf : ∀ j ≤ l * (k - 1), q j = f j := by
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with h | rfl
    · exact if_pos h
    · simp only [q, lt_irrefl, if_false, Nat.sub_self]; rw [gy, fy]
  have qg : ∀ j, q (l * (k - 1) + j) = g j := by
    intro j
    simp only [q, if_neg (show ¬ l * (k - 1) + j < l * (k - 1) by omega), Nat.add_sub_cancel_left]
  have cross : ∀ i j, i < l * (k - 1) → j < r * (k - 1) + 1 → f i ≠ g j := by
    intro i j hi hj e
    have m : f i ∈ (range (l * (k - 1) + 1)).image f ∩ (range (r * (k - 1) + 1)).image g :=
      mem_inter.mpr ⟨mem_image_of_mem f (mem_range.mpr (by omega)),
        e ▸ mem_image_of_mem g (mem_range.mpr hj)⟩
    rw [hST, mem_singleton, ← fy] at m
    have := fi (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) m
    omega
  refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj e
    simp only [Set.mem_Iio, len] at hi hj
    simp only [q] at e
    split_ifs at e with u v v
    · exact fi (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) e
    · exact absurd e (cross _ _ u (by omega))
    · exact absurd e.symm (cross _ _ v (by omega))
    · have := gi (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) e
      omega
  · ext v
    simp only [mem_union, mem_image, mem_range, len]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_or_ge j (l * (k - 1)) with h | h
      · exact Or.inl ⟨j, by omega, (qf j h.le).symm⟩
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
        exact Or.inr ⟨t, by omega, (qg t).symm⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨j, by omega, qf j (by omega)⟩
      · exact ⟨_, by omega, qg j⟩
  · exact qf 0 (Nat.zero_le _)
  · rw [len]; exact qg _
  · intro i hi
    rcases Nat.lt_or_ge i l with h | h
    · rw [← fe i h]
      congr 1
      apply image_congr
      intro j hj
      have hj := mem_range.mp hj
      have : (i + 1) * (k - 1) ≤ l * (k - 1) := Nat.mul_le_mul_right _ h
      rw [add_mul, one_mul] at this
      exact qf _ (by omega)
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [← ge t (by omega)]
      congr 1
      apply image_congr
      intro j _
      show q ((l + t) * (k - 1) + j) = _
      rw [add_mul, add_assoc]
      exact qg _)

inductive Pause10 : Prop
  | go

/-- Two paths between the same ends that share nothing else close to a cycle. -/
theorem LPath.close (hk : 2 ≤ k) (hl : 1 ≤ l) (hr : 1 ≤ r)
    (h : LPath col b k l x y S) (g : LPath col b k r y x T)
    (hST : S ∩ T = {x, y}) : HasCycle N k (l + r) col b := (by
  obtain ⟨f, fi, rfl, fx, fy, fe⟩ := h
  obtain ⟨g, gi, rfl, gy, gx, ge⟩ := g
  have len : (k - 1) * (l + r) = l * (k - 1) + r * (k - 1) := by ring
  have lp : 0 < l * (k - 1) := Nat.mul_pos hl (by omega)
  have rp : 0 < r * (k - 1) := Nat.mul_pos hr (by omega)
  let q : ℕ → Fin N := fun j => if j < l * (k - 1) then f j else g (j - l * (k - 1))
  have qf : ∀ j ≤ l * (k - 1), q (j % ((k - 1) * (l + r))) = f j := by
    intro j hj
    rw [len, Nat.mod_eq_of_lt (by omega)]
    rcases Nat.lt_or_eq_of_le hj with h | rfl
    · exact if_pos h
    · simp only [q, lt_irrefl, if_false, Nat.sub_self]; rw [gy, fy]
  have qg : ∀ j ≤ r * (k - 1), q ((l * (k - 1) + j) % ((k - 1) * (l + r))) = g j := by
    intro j hj
    rw [len]
    rcases Nat.lt_or_eq_of_le hj with h | rfl
    · rw [Nat.mod_eq_of_lt (by omega)]
      simp only [q, if_neg (show ¬ l * (k - 1) + j < l * (k - 1) by omega),
        Nat.add_sub_cancel_left]
    · rw [Nat.mod_self]
      simp only [q, if_pos lp]; rw [fx, gx]
  have cross : ∀ i j, i < l * (k - 1) → j < r * (k - 1) → f i ≠ g j := by
    intro i j hi hj e
    have m : f i ∈ (range (l * (k - 1) + 1)).image f ∩ (range (r * (k - 1) + 1)).image g :=
      mem_inter.mpr ⟨mem_image_of_mem f (mem_range.mpr (by omega)),
        e ▸ mem_image_of_mem g (mem_range.mpr (by omega))⟩
    rw [hST, mem_insert, mem_singleton] at m
    rcases m with m | m
    · rw [e, ← gx] at m
      have := gi (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) m
      omega
    · rw [← fy] at m
      have := fi (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) m
      omega
  refine ⟨q, ?_, ?_⟩
  · intro i hi j hj e
    simp only [Set.mem_Iio, len] at hi hj
    simp only [q] at e
    split_ifs at e with u v v
    · exact fi (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) e
    · exact absurd e (cross _ _ u (by omega))
    · exact absurd e.symm (cross _ _ v (by omega))
    · have := gi (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) e
      omega
  · intro i hi
    rcases Nat.lt_or_ge i l with h | h
    · rw [← fe i h]
      congr 1
      apply image_congr
      intro j hj
      have hj := mem_range.mp hj
      have : (i + 1) * (k - 1) ≤ l * (k - 1) := Nat.mul_le_mul_right _ h
      rw [add_mul, one_mul] at this
      exact qf _ (by omega)
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [← ge t (by omega)]
      congr 1
      apply image_congr
      intro j hj
      have hj := mem_range.mp hj
      have : (t + 1) * (k - 1) ≤ r * (k - 1) := Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at this
      show q (((l + t) * (k - 1) + j) % ((k - 1) * (l + r))) = _
      rw [add_mul, add_assoc]
      exact qg _ (by omega))

/-- A cycle is two paths between the same ends, of any prescribed positive lengths. -/
theorem cycle_split (hk : 2 ≤ k) (hl : 1 ≤ l) (hr : 1 ≤ r) (h : HasCycle N k (l + r) col b) :
    ∃ x y S T, LPath col b k l x y S ∧ LPath col b k r y x T ∧ S ∩ T = {x, y} := (by
  obtain ⟨f, inj, edges⟩ := h
  have len : (k - 1) * (l + r) = l * (k - 1) + r * (k - 1) := by ring
  have lp : 0 < l * (k - 1) := Nat.mul_pos hl (by omega)
  have rp : 0 < r * (k - 1) := Nat.mul_pos hr (by omega)
  let g : ℕ → Fin N := fun j => f ((l * (k - 1) + j) % ((k - 1) * (l + r)))
  have gs : ∀ j < r * (k - 1), g j = f (l * (k - 1) + j) := by
    intro j hj
    simp only [g]
    rw [Nat.mod_eq_of_lt (by omega)]
  have gt : g (r * (k - 1)) = f 0 := by
    simp only [g]
    rw [len, Nat.mod_self]
  have fi : ∀ i j, i < l * (k - 1) + r * (k - 1) → j < l * (k - 1) + r * (k - 1) →
      f i = f j → i = j := fun i j hi hj e =>
    inj (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) e
  refine ⟨f 0, f (l * (k - 1)), (range (l * (k - 1) + 1)).image f,
    (range (r * (k - 1) + 1)).image g, ⟨f, ?_, rfl, rfl, rfl, ?_⟩,
    ⟨g, ?_, rfl, by rw [gs 0 rp, add_zero], gt, ?_⟩, ?_⟩
  · intro i hi j hj e
    simp only [Set.mem_Iio] at hi hj
    exact fi i j (by omega) (by omega) e
  · intro i hi
    rw [← edges i (by omega)]
    congr 1
    apply image_congr
    intro j hj
    have hj := mem_range.mp hj
    have : (i + 1) * (k - 1) ≤ l * (k - 1) := Nat.mul_le_mul_right _ hi
    rw [add_mul, one_mul] at this
    show f _ = f _
    rw [Nat.mod_eq_of_lt (by omega)]
  · intro i hi j hj e
    simp only [Set.mem_Iio] at hi hj
    rcases Nat.lt_or_ge i (r * (k - 1)) with u | u <;>
      rcases Nat.lt_or_ge j (r * (k - 1)) with v | v
    · rw [gs i u, gs j v] at e
      have := fi _ _ (by omega) (by omega) e
      omega
    · obtain rfl : j = r * (k - 1) := by omega
      rw [gs i u, gt] at e
      have := fi _ _ (by omega) (by omega) e
      omega
    · obtain rfl : i = r * (k - 1) := by omega
      rw [gs j v, gt] at e
      have := fi _ _ (by omega) (by omega) e
      omega
    · omega
  · intro i hi
    rw [← edges (l + i) (by omega)]
    congr 1
    apply image_congr
    intro j _
    show f _ = f _
    rw [add_mul, add_assoc]
  · ext v
    simp only [mem_inter, mem_image, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, e⟩⟩
      rcases Nat.lt_or_ge j (r * (k - 1)) with u | u
      · rw [gs j u] at e
        have := fi _ _ (by omega) (by omega) e
        exact Or.inr (by congr 1; omega)
      · obtain rfl : j = r * (k - 1) := by omega
        rw [gt] at e
        exact Or.inl e.symm
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega, rfl⟩, ⟨_, by omega, gt⟩⟩
      · exact ⟨⟨_, by omega, rfl⟩, ⟨0, by omega, by rw [gs 0 rp, add_zero]⟩⟩)

/-- The vertex set of a one-edge path is an edge of its colour. -/
theorem LPath.edge (hk : 1 ≤ k) (h : LPath col b k 1 x y E) : E.card = k ∧ col E = b := (by
  refine ⟨by rw [h.card]; omega, ?_⟩
  obtain ⟨f, -, rfl, -, -, edges⟩ := h
  simpa only [zero_mul, zero_add, one_mul, Nat.sub_add_cancel hk] using edges 0 (by omega))

/-- A cycle with `n` edges is an edge `E` together with a path with `n - 1` edges. -/
theorem cycle_open {n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (h : HasCycle N k n col b) :
    ∃ x y S E, LPath col b k (n - 1) x y S ∧ x ≠ y ∧ x ∈ E ∧ y ∈ E ∧ E.card = k ∧
      col E = b ∧ S ∩ E = {x, y} := (by
  obtain ⟨n, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  obtain ⟨x, y, S, E, p, q, e⟩ := cycle_split hk (by omega) le_rfl h
  exact ⟨x, y, S, E, p, p.ne hk (by omega), q.right_mem, q.left_mem, (q.edge (by omega)).1,
    (q.edge (by omega)).2, e⟩)

/-- A path and one more edge through its two ends give a cycle. -/
theorem LPath.close_edge (hk : 2 ≤ k) (hl : 1 ≤ l) (h : LPath col b k l x y S)
    (hE : E.card = k) (hc : col E = b) (hSE : S ∩ E = {x, y}) :
    HasCycle N k (l + 1) col b := (by
  have hx : x ∈ E := (mem_inter.mp (by rw [hSE]; simp : x ∈ S ∩ E)).2
  have hy : y ∈ E := (mem_inter.mp (by rw [hSE]; simp : y ∈ S ∩ E)).2
  exact h.close hk hl le_rfl (LPath.single hE hy hx (h.ne hk hl).symm hc) hSE)

end Paths

section PathSplit
open Finset

/-- A path splits at any joint. -/
theorem LPath.split {N k l r : ℕ} {col : Finset (Fin N) → Bool} {b : Bool} {x z : Fin N}
    {U : Finset (Fin N)} (h : LPath col b k (l + r) x z U) :
    ∃ y S T, LPath col b k l x y S ∧ LPath col b k r y z T ∧ S ∩ T = {y} ∧ S ∪ T = U := (by
  obtain ⟨f, inj, rfl, rfl, rfl, edges⟩ := h
  have len : (l + r) * (k - 1) = l * (k - 1) + r * (k - 1) := add_mul _ _ _
  have fi : ∀ i j, i ≤ l * (k - 1) + r * (k - 1) → j ≤ l * (k - 1) + r * (k - 1) →
      f i = f j → i = j := fun i j hi hj e =>
    inj (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) e
  refine ⟨f (l * (k - 1)), (range (l * (k - 1) + 1)).image f,
    (range (r * (k - 1) + 1)).image (fun j => f (l * (k - 1) + j)),
    ⟨f, ?_, rfl, rfl, rfl, fun i hi => edges i (by omega)⟩,
    ⟨fun j => f (l * (k - 1) + j), ?_, rfl, rfl, by rw [len], ?_⟩, ?_, ?_⟩
  · intro i hi j hj e
    simp only [Set.mem_Iio] at hi hj
    exact fi i j (by omega) (by omega) e
  · intro i hi j hj e
    simp only [Set.mem_Iio] at hi hj
    have := fi _ _ (by omega) (by omega) e
    omega
  · intro i hi
    rw [← edges (l + i) (by omega)]
    congr 1
    apply image_congr
    intro j _
    show f _ = f _
    rw [add_mul, add_assoc]
  · ext v
    simp only [mem_inter, mem_image, mem_range, mem_singleton]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, e⟩⟩
      have := fi _ _ (by omega) (by omega) e
      congr 1; omega
    · rintro rfl
      exact ⟨⟨_, by omega, rfl⟩, ⟨0, by omega, rfl⟩⟩
  · ext v
    simp only [mem_union, mem_image, mem_range]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨j, by omega, rfl⟩
      · exact ⟨_, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_or_ge j (l * (k - 1)) with u | u
      · exact Or.inl ⟨j, by omega, rfl⟩
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le u
        exact Or.inr ⟨t, by omega, rfl⟩)

inductive Pause11 : Prop
  | go

end PathSplit
section Joint
open Finset
variable {N k n m : ℕ} {col : Finset (Fin N) → Bool}

inductive PauseN1 : Prop
  | go

/-- A path in each colour with private ends and room for the last two edges. -/
def Joint (col : Finset (Fin N) → Bool) (k n m : ℕ) : Prop :=
  ∃ a b u v S T, LPath col true k n a b S ∧ LPath col false k m u v T ∧
    a ∉ T ∧ b ∉ T ∧ u ∉ S ∧ v ∉ S ∧ 2 * (k-2) ≤ ((S ∪ T)ᶜ).card

inductive PauseN2 : Prop
  | go

/-- The existence statement used at the inductive step. -/
def Build (k : ℕ) : Prop :=
  ∀ n m : ℕ, 5 ≤ n → 3 ≤ m → m ≤ n →
    ∀ col : Finset (Fin ((k - 1) * n + (m - 1) / 2)) → Bool,
      HasCycle _ k (n - 1) col true → ¬ HasCycle _ k n col true →
      ¬ HasCycle _ k m col false → Joint col k (n-2) (m-2)

inductive PauseN3 : Prop
  | go

/-- A two-colouring of the d-sets of 2d points has a monochromatic pair meeting once. -/
theorem inter_one_mono {d : ℕ} {W : Finset (Fin N)} (hd : 2 ≤ d) (cW : W.card = 2*d)
    (f : Finset (Fin N) → Bool) :
    ∃ A ⊆ W, ∃ B ⊆ W, A.card = d ∧ B.card = d ∧ f A = f B ∧ ∃ t, A ∩ B = {t} := (by
  have common : ∀ U ⊆ W, ∀ V ⊆ W, U.card = d → V.card = d → (U ∪ V).card ≤ d+1 →
      ∃ B ⊆ W, B.card = d ∧ ∃ t, U ∩ B = {t} ∧ V ∩ B = {t} := by
    intro U sU V sV cU cV l
    have := card_union_add_card_inter U V
    obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (U ∩ V).card by omega)
    obtain ⟨tu,tv⟩ := mem_inter.mp ht
    have cw : d-1 ≤ (W \ (U ∪ V)).card := by
      rw [card_sdiff_of_subset (union_subset sU sV),cW]; omega
    obtain ⟨L,sL,cL⟩ := exists_subset_card_eq cw
    have out : ∀ i ∈ L, i ∉ U ∧ i ∉ V := by
      intro i hi
      simpa only [mem_union, not_or] using (mem_sdiff.mp (sL hi)).2
    refine ⟨insert t L,insert_subset (sU tu) (sL.trans sdiff_subset),?_, t, ?_, ?_⟩
    · rw [card_insert_of_notMem (fun h => (out t h).1 tu),cL]; omega
    · ext i; simp only [mem_inter,mem_insert,mem_singleton]; grind
    · ext i; simp only [mem_inter,mem_insert,mem_singleton]; grind
  obtain ⟨A,sA,cA⟩ := exists_subset_card_eq (show d ≤ W.card by omega)
  obtain ⟨B,sB,cB,t,i,-⟩ := common A sA A sA cA cA (by simp [cA])
  by_cases e : f A = f B
  · exact ⟨A,sA,B,sB,cA,cB,e,t,i⟩
  obtain ⟨U,V,hU,hV,u,v,l,dif⟩ := exchange (f := f) (cA.trans cB.symm) e
  have sU := hU.trans (union_subset sA sB)
  have sV := hV.trans (union_subset sA sB)
  obtain ⟨L,sL,cL,w,ul,vl⟩ := common U sU V sV (u.trans cA) (v.trans cA) (by omega)
  by_cases g : f U = f L
  · exact ⟨U,sU,L,sL,u.trans cA,cL,g,w,ul⟩
  have gl : f V = f L := by cases a : f U <;> cases b : f V <;> cases c : f L <;> grind
  exact ⟨V,sV,L,sL,v.trans cA,cL,gl,w,vl⟩)

inductive PauseN4 : Prop
  | go

/-- Four families indexed by d-sets. Think of rows as red path ends and columns as blue ends. -/
theorem rectangle {d : ℕ} {W : Finset (Fin N)} (hd : 2 ≤ d) (cW : W.card = 2*d)
    (f g h j : Finset (Fin N) → Bool)
    (cross : ∀ A ⊆ W, ∀ B ⊆ W, A.card = d → B.card = d → Disjoint A B →
      (f A = true → h B = false) ∧ (h B = false → j A = true) ∧
      (j A = true → g B = false) ∧ (g B = false → f A = true)) :
    ∃ A ⊆ W, ∃ B ⊆ W, A.card = d ∧ B.card = d ∧ f A = j B ∧ ∃ t, A ∩ B = {t} := (by
  obtain ⟨A,sA,B,sB,cA,cB,e,t,i⟩ := inter_one_mono hd cW f
  have cc : (W \ B).card = d := by rw [card_sdiff_of_subset sB, cW,cB]; omega
  obtain ⟨e1,e2,e3,e4⟩ := cross B sB _ sdiff_subset cB cc disjoint_sdiff
  have eq : f B = j B := by
    have h1 := fun u => e2 (e1 u)
    have h2 := fun u => e4 (e3 u)
    cases hf : f B <;> cases hj : j B <;> grind
  exact ⟨A,sA,B,sB,cA,cB,e.trans eq,t,i⟩)

inductive PauseN5 : Prop
  | go

/-- Complete a path by two specified edges. -/
theorem LPath.complete_two {x y z : Fin N} {S E F : Finset (Fin N)} {b : Bool}
    (P : LPath col b k n x y S) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (e : E.card = k) (f : F.card = k) (ce : col E = b) (cf : col F = b)
    (i : E ∩ F = {z}) (p : S ∩ E = {x}) (q : S ∩ F = {y}) :
    HasCycle N k (n+2) col b := (by
  have xy := P.ne hk hn
  have ze := mem_inter.mp (show z ∈ E ∩ F by rw [i]; simp)
  have xe := mem_inter.mp (show x ∈ S ∩ E by rw [p]; simp)
  have yf := mem_inter.mp (show y ∈ S ∩ F by rw [q]; simp)
  have xz : x ≠ z := by
    rintro rfl
    have : x ∈ S ∩ F := mem_inter.mpr ⟨xe.1, ze.2⟩
    rw [q,mem_singleton] at this
    exact xy this
  have zy : z ≠ y := by
    rintro rfl
    have : z ∈ S ∩ E := mem_inter.mpr ⟨yf.1, ze.1⟩
    rw [p,mem_singleton] at this
    exact xy this.symm
  have a := LPath.single e xe.2 ze.1 xz ce
  have b' := LPath.single f ze.2 yf.2 zy cf
  refine P.close hk hn (by decide : 1 ≤ 2) (a.trans b' i).symm ?_
  rw [inter_union_distrib_left,p,q,singleton_union])

inductive PauseN6 : Prop
  | go

theorem Joint.close (hk : 4 ≤ k) (hn : 1 ≤ n) (hm : 1 ≤ m) (p : Joint col k n m) :
    HasCycle N k (n+2) col true ∨ HasCycle N k (m+2) col false := (by
  obtain ⟨a,b,u,v,S,T,R,B,at',bt,us,vs,c⟩ := p
  obtain ⟨W,sW,cW⟩ := exists_subset_card_eq c
  have out : ∀ i ∈ W, i ∉ S ∧ i ∉ T := by
    intro i hi
    simpa only [mem_compl,mem_union,not_or] using sW hi
  have as' := R.left_mem
  have bs := R.right_mem
  have ut := B.left_mem
  have vt := B.right_mem
  have ab := R.ne (by omega) hn
  have uv := B.ne (by omega) hm
  let E := fun (x y : Fin N) (A : Finset (Fin N)) => insert x (insert y A)
  have size : ∀ x ∈ S, ∀ y ∈ T, x ∉ T → ∀ A ⊆ W, A.card = k-2 → (E x y A).card = k := by
    intro x hx y hy xt A sA cA
    unfold E
    rw [card_insert_of_notMem,card_insert_of_notMem,cA]
    · omega
    · exact fun z => (out y (sA z)).2 hy
    · simp only [mem_insert]; grind
  have ps : ∀ x ∈ S, ∀ y ∉ S, ∀ A ⊆ W, S ∩ E x y A = {x} := by
    intro x hx y hy A sA
    ext i; simp only [E,mem_inter,mem_insert,mem_singleton]; grind
  have pt : ∀ x ∉ T, ∀ y ∈ T, ∀ A ⊆ W, T ∩ E x y A = {y} := by
    intro x hx y hy A sA
    ext i; simp only [E,mem_inter,mem_insert,mem_singleton]; grind
  have au := size a as' u ut at'
  have av := size a as' v vt at'
  have bu := size b bs u ut bt
  have bv := size b bs v vt bt
  have r1 := ps a as' u us
  have r2 := ps a as' v vs
  have r3 := ps b bs u us
  have r4 := ps b bs v vs
  have b1 := pt a at' u ut
  have b2 := pt a at' v vt
  have b3 := pt b bt u ut
  have b4 := pt b bt v vt
  by_contra bad
  obtain ⟨nr,nb⟩ := not_or.mp bad
  have k2 : 2 ≤ k := by omega
  have cross : ∀ A ⊆ W, ∀ C ⊆ W, A.card = k-2 → C.card = k-2 → Disjoint A C →
      (col (E a u A) = true → col (E b u C) = false) ∧
      (col (E b u C) = false → col (E b v A) = true) ∧
      (col (E b v A) = true → col (E a v C) = false) ∧
      (col (E a v C) = false → col (E a u A) = true) := by
    intro A sA C sC cA cC d
    have no := disjoint_left.mp d
    refine ⟨fun e => Bool.eq_false_of_not_eq_true (fun f => nr (R.complete_two (z := u) k2 hn
        (au A sA cA) (bu C sC cC) e f ?_ (r1 A sA) (r3 C sC))),
      fun e => Bool.eq_true_of_not_eq_false (fun f => nb (B.complete_two (z := b) k2 hm
        (bu C sC cC) (bv A sA cA) e f ?_ (b3 C sC) (b4 A sA))),
      fun e => Bool.eq_false_of_not_eq_true (fun f => nr (R.complete_two (z := v) k2 hn
        (av C sC cC) (bv A sA cA) f e ?_ (r2 C sC) (r4 A sA))),
      fun e => Bool.eq_true_of_not_eq_false (fun f => nb (B.complete_two (z := a) k2 hm
        (au A sA cA) (av C sC cC) f e ?_ (b1 A sA) (b2 C sC)))⟩
    all_goals
      clear * - sA sC out no as' bs ut vt us vs at' bt ab uv E
      ext i; simp only [E,mem_insert,mem_inter,mem_singleton]; grind
  obtain ⟨A,sA,C,sC,cA,cC,h,t,i⟩ := rectangle (by omega) cW
    (fun A => col (E a u A)) (fun A => col (E a v A))
    (fun A => col (E b u A)) (fun A => col (E b v A)) cross
  have ii : E a u A ∩ E b v C = {t} := by
    clear * - sA sC out i as' bs ut vt us vs at' bt ab uv E
    ext z
    have := Finset.ext_iff.mp i z
    simp only [E,mem_insert,mem_inter,mem_singleton] at this ⊢
    grind
  cases e : col (E a u A) with
  | true => exact nr (R.complete_two k2 hn (au A sA cA) (bv C sC cC) e (h.symm.trans e) ii
      (r1 A sA) (r4 C sC))
  | false => exact nb (B.complete_two k2 hm (au A sA cA) (bv C sC cC) e (h.symm.trans e) ii
      (b1 A sA) (b4 C sC)))
end Joint

section Moves
open Finset
variable {N k n m : ℕ} {col : Finset (Fin N) → Bool}

inductive PauseN7 : Prop
  | go

/-- A red path of three edges from `x` to `y` with all inner points in `D`. -/
def Three3 (col : Finset (Fin N) → Bool) (k : ℕ) (x y : Fin N) (D : Finset (Fin N)) : Prop :=
  ∃ A M B : Finset (Fin N), ∃ s t : Fin N, A ⊆ D ∧ M ⊆ D ∧ B ⊆ D ∧
    A.card = k - 1 ∧ M.card = k ∧ B.card = k - 1 ∧ A ∩ M = {s} ∧ M ∩ B = {t} ∧ Disjoint A B ∧
    col (insert x A) = true ∧ col M = true ∧ col (insert y B) = true

inductive PauseN8 : Prop
  | go

/-- A red path of two edges from `x` or `p` to `y`, joined at `z`, with inner points in `D`. -/
def Pair (col : Finset (Fin N) → Bool) (k : ℕ) (x p y z : Fin N) (D A B : Finset (Fin N)) : Prop :=
  A ⊆ D ∧ B ⊆ D ∧ A.card = k - 1 ∧ B.card = k - 1 ∧ A ∩ B = {z} ∧
    (col (insert x A) = true ∨ col (insert p A) = true) ∧ col (insert y B) = true

inductive PauseN9 : Prop
  | go

/-- A blue path of two edges from `r` to `w`. -/
def Two (col : Finset (Fin N) → Bool) (k : ℕ) (r w : Fin N) (E F : Finset (Fin N)) : Prop :=
  E.card = k ∧ F.card = k ∧ col E = false ∧ col F = false ∧
    (∃ s, E ∩ F = {s} ∧ r ≠ s ∧ w ≠ s) ∧ r ∈ E ∧ w ∈ F

inductive PauseN10 : Prop
  | go

/-- The blue path grows by two edges at its end `r`, next to a red pair that keeps a spare `q`. -/
def Ext (col : Finset (Fin N) → Bool) (k : ℕ) (x p y r : Fin N) (D : Finset (Fin N)) : Prop :=
  ∃ A B E F : Finset (Fin N), ∃ z w q : Fin N, Pair col k x p y z (insert r D) A B ∧
    Two col k r w E F ∧ w ∈ D ∧ w ∉ A ∪ B ∧ E ∪ F ⊆ insert x (insert y (insert r D)) ∧
    ((E ∪ F) \ insert x (insert y (A ∪ B))).card ≤ 2 ∧ q ∈ insert y B ∧ q ≠ z ∧ q ∉ E ∪ F

inductive PauseN11 : Prop
  | go

/-- A first blue path of two edges next to a red pair with a spare at the right. -/
def Start (col : Finset (Fin N) → Bool) (k : ℕ) (x y : Fin N) (D : Finset (Fin N)) : Prop :=
  ∃ A B E F : Finset (Fin N), ∃ z w w' q : Fin N, Pair col k x x y z D A B ∧
    Two col k w w' E F ∧ w ∈ D ∧ w' ∈ D ∧ w ∉ A ∪ B ∧ w' ∉ A ∪ B ∧
    E ∪ F ⊆ insert x (insert y D) ∧
    ((E ∪ F) \ insert x (insert y (A ∪ B))).card ≤ 2 ∧ q ∈ insert y B ∧ q ≠ z ∧ q ∉ E ∪ F

inductive PauseN12 : Prop
  | go

/-- The same with a spare at both ends. -/
def Start2 (col : Finset (Fin N) → Bool) (k : ℕ) (x y : Fin N) (D : Finset (Fin N)) : Prop :=
  ∃ A B E F : Finset (Fin N), ∃ z w w' q a : Fin N, Pair col k x x y z D A B ∧
    Two col k w w' E F ∧ w ∈ D ∧ w' ∈ D ∧ w ∉ A ∪ B ∧ w' ∉ A ∪ B ∧
    E ∪ F ⊆ insert x (insert y D) ∧
    ((E ∪ F) \ insert x (insert y (A ∪ B))).card ≤ 2 ∧ q ∈ insert y B ∧ q ≠ z ∧ q ∉ E ∪ F ∧
    a ∈ insert x A ∧ a ≠ z ∧ a ∉ E ∪ F

inductive PauseN13 : Prop
  | go

/-- The first `i` edges `S1` of the red cycle carry a blue path `T` with `i` edges. -/
def State (col : Finset (Fin N) → Bool) (k n m i : ℕ) : Prop :=
  ∃ a a0 b b0 u v : Fin N, ∃ S1 S2 T : Finset (Fin N),
    LPath col true k i a b S1 ∧ LPath col true k i a b0 S1 ∧
    LPath col true k i a0 b S1 ∧ LPath col true k i a0 b0 S1 ∧
    LPath col true k (n - 1 - i) b0 a0 S2 ∧ S1 ∩ S2 = {a0, b0} ∧ LPath col false k i u v T ∧
    u ∉ S1 ∪ S2 ∧ v ∉ S1 ∪ S2 ∧ T ∩ S2 ⊆ {a0, b0} ∧ b ∉ T ∧ (n = m → a ∉ T) ∧
    (T \ (S1 ∪ S2)).card ≤ (i + 1) / 2 + 1

inductive PauseN14 : Prop
  | go

/-- A nonempty family of `j`-sets that is closed under single swaps is everything. -/
theorem swap_closure {V K₀ : Finset (Fin N)} {j : ℕ} (P : Finset (Fin N) → Prop)
    (h₀ : K₀ ⊆ V) (c₀ : K₀.card = j) (p₀ : P K₀)
    (step : ∀ K ⊆ V, K.card = j → P K → ∀ a ∈ K, ∀ w ∈ V, w ∉ K → P (insert w (K.erase a))) :
    ∀ K ⊆ V, K.card = j → P K := (by
  intro K sK cK
  induction e : (K \ K₀).card using Nat.strong_induction_on generalizing K₀ with
  | h n ih =>
    by_cases s : K ⊆ K₀
    · rwa [eq_of_subset_of_card_le s (by omega)]
    obtain ⟨w, wK, w0⟩ := not_subset.mp s
    have s' : ¬ K₀ ⊆ K := fun u => s (eq_of_subset_of_card_le u (by omega)).ge
    obtain ⟨a, a0, aK⟩ := not_subset.mp s'
    refine ih _ ?_ (K₀ := insert w (K₀.erase a)) ?_ ?_ (step K₀ h₀ c₀ p₀ a a0 w (sK wK) w0) rfl
    · rw [← e]
      apply card_lt_card
      refine ⟨fun i hi => ?_, fun u => ?_⟩
      · simp only [mem_sdiff, mem_insert, mem_erase] at hi ⊢; grind -lia -linarith -ring -order -ac
      · have := u (mem_sdiff.mpr ⟨wK, w0⟩)
        simp at this
    · exact insert_subset (sK wK) ((erase_subset _ _).trans h₀)
    · rw [card_insert_of_notMem (fun h => w0 (mem_of_mem_erase h)), card_erase_of_mem a0,
        Nat.sub_add_cancel (card_pos.mpr ⟨a, a0⟩), c₀])

inductive PauseN15 : Prop
  | go

theorem three_mk {x y s t : Fin N} {D A M B : Finset (Fin N)} (sA : A ⊆ D) (sM : M ⊆ D)
    (sB : B ⊆ D) (cA : A.card = k - 1) (cM : M.card = k) (cB : B.card = k - 1)
    (hs : ∀ i, i ∈ A ∧ i ∈ M ↔ i = s) (ht : ∀ i, i ∈ M ∧ i ∈ B ↔ i = t)
    (dis : ∀ i ∈ A, i ∉ B) (rA : col (insert x A) = true) (rM : col M = true)
    (rB : col (insert y B) = true) : Three3 col k x y D :=
  ⟨A, M, B, s, t, sA, sM, sB, cA, cM, cB, by ext i; simpa using hs i, by ext i; simpa using ht i,
    disjoint_left.mpr dis, rA, rM, rB⟩

inductive PauseN16 : Prop
  | go

theorem two_mk {r w s : Fin N} {E F : Finset (Fin N)} (cE : E.card = k) (cF : F.card = k)
    (bE : col E = false) (bF : col F = false) (hs : ∀ i, i ∈ E ∧ i ∈ F ↔ i = s)
    (rs : r ≠ s) (ws : w ≠ s) (rE : r ∈ E) (wF : w ∈ F) : Two col k r w E F :=
  ⟨cE, cF, bE, bF, ⟨s, by ext i; simpa using hs i, rs, ws⟩, rE, wF⟩

inductive PauseN17 : Prop
  | go

theorem card_two {a b : Fin N} {C : Finset (Fin N)} (hk : 4 ≤ k) (c : C.card = k - 2)
    (ab : a ≠ b) (ha : a ∉ C) (hb : b ∉ C) : (insert a (insert b C)).card = k := (by
  rw [card_insert_of_notMem (by simp [ab, ha]), card_insert_of_notMem hb, c]; omega)

inductive PauseN18 : Prop
  | go

theorem card_one {a : Fin N} {C : Finset (Fin N)} (hk : 4 ≤ k) (c : C.card = k - 2)
    (ha : a ∉ C) : (insert a C).card = k - 1 := (by
  rw [card_insert_of_notMem ha, c]; omega)

inductive PauseN19 : Prop
  | go

theorem core {x y z u w : Fin N} {U R : Finset (Fin N)} (hk : 4 ≤ k) (cU : U.card = 2 * (k - 2))
    (cR : R.card = k - 2) (xU : x ∉ U) (yU : y ∉ U) (zU : z ∉ U) (uU : u ∉ U) (wU : w ∉ U)
    (dis : Disjoint U R) (xR : x ∉ R) (yR : y ∉ R) (zR : z ∉ R) (uR : u ∉ R) (wR : w ∉ R)
    (nd : [x, y, z, u, w].Nodup) (red : col (insert y (insert z R)) = true) :
    Three3 col k x y (insert z (insert u (insert w (U ∪ R)))) ∨
      ∃ E F, Two col k u w E F ∧ E ∪ F ⊆ insert x (insert z (insert u (insert w U))) := (by
  by_contra! hno
  obtain ⟨n3, n2⟩ := hno
  have dis' : ∀ i ∈ U, i ∉ R := fun i hi => disjoint_left.mp dis hi
  clear dis
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨⟨xy, xz, xu, xw⟩, ⟨yz, yu, yw⟩, ⟨zu, zw⟩, uw, -⟩ := nd
  -- the red path `x + (c + A)`, `c + z + B`, `y + (z + R)` for `c = u, w`
  have R1 : ∀ c, (c = u ∨ c = w) → ∀ A ⊆ U, ∀ B ⊆ U, A.card = k - 2 → B.card = k - 2 →
      Disjoint A B → col (insert x (insert c A)) = true → col (insert c (insert z B)) = false := by
    intro c hc A sA B sB cA cB dAB rA
    rw [← Bool.not_eq_true]
    intro rB
    have dAB' : ∀ i ∈ A, i ∉ B := fun i hi => disjoint_left.mp dAB hi
    refine n3 (three_mk (s := c) (t := z) (A := insert c A) (M := insert c (insert z B))
      (B := insert z R) ?_ ?_ ?_ (card_one hk cA ?_) (card_two hk cB ?_ ?_ ?_) (card_one hk cR zR)
      ?_ ?_ ?_ rA rB red)
    all_goals clear n3 n2 rA rB red cA cB cU cR dAB
    all_goals simp only [subset_iff, mem_insert, mem_union] at *
    all_goals grind -lia -linarith -ring -order -ac
  have B1 : ∀ A ⊆ U, ∀ B ⊆ U, A.card = k - 2 → B.card = k - 2 →
      Disjoint A B → col (insert u (insert z B)) = false → col (insert w (insert z A)) = true := by
    intro A sA B sB cA cB dAB rA
    rw [← Bool.not_eq_false]
    intro rB
    have dAB' : ∀ i ∈ A, i ∉ B := fun i hi => disjoint_left.mp dAB hi
    refine n2 (insert u (insert z B)) (insert w (insert z A)) (two_mk (s := z)
      (card_two hk cB ?_ ?_ ?_) (card_two hk cA ?_ ?_ ?_) rA rB ?_ ?_ ?_ ?_ ?_) ?_
    all_goals clear n3 n2 rA rB red cA cB cU cR dAB
    all_goals simp only [subset_iff, mem_insert, mem_union] at *
    all_goals grind -lia -linarith -ring -order -ac
  have B2 : ∀ A ⊆ U, ∀ B ⊆ U, A.card = k - 2 → B.card = k - 2 →
      Disjoint A B → col (insert x (insert w B)) = false → col (insert x (insert u A)) = true := by
    intro A sA B sB cA cB dAB rA
    rw [← Bool.not_eq_false]
    intro rB
    have dAB' : ∀ i ∈ A, i ∉ B := fun i hi => disjoint_left.mp dAB hi
    refine n2 (insert x (insert u A)) (insert x (insert w B)) (two_mk (s := x)
      (card_two hk cA ?_ ?_ ?_) (card_two hk cB ?_ ?_ ?_) rB rA ?_ ?_ ?_ ?_ ?_) ?_
    all_goals clear n3 n2 rA rB red cA cB cU cR dAB
    all_goals simp only [subset_iff, mem_insert, mem_union] at *
    all_goals grind -lia -linarith -ring -order -ac
  obtain ⟨A, sA, B, sB, cA, cB, e, t, hAB⟩ := rectangle (d := k - 2) (W := U) (by omega) cU
    (fun A => col (insert x (insert u A))) (fun A => col (insert x (insert w A)))
    (fun A => col (insert u (insert z A))) (fun A => col (insert w (insert z A)))
    (fun A sA B sB cA cB dAB => ⟨R1 u (Or.inl rfl) A sA B sB cA cB dAB, B1 A sA B sB cA cB dAB,
      fun h => by
        rw [← Bool.not_eq_true]
        intro h'
        have := R1 w (Or.inr rfl) B sB A sA cB cA dAB.symm h'
        rw [h] at this
        exact absurd this (by decide),
      B2 A sA B sB cA cB dAB⟩)
  have hAB' : ∀ i, i ∈ A ∧ i ∈ B ↔ i = t := by
    intro i; rw [← mem_inter, hAB, mem_singleton]
  clear hAB R1 B1 B2
  cases h : col (insert x (insert u A))
  · rw [h] at e
    refine n2 (insert x (insert u A)) (insert w (insert z B)) (two_mk (s := t)
      (card_two hk cA ?_ ?_ ?_) (card_two hk cB ?_ ?_ ?_) h e.symm ?_ ?_ ?_ ?_ ?_) ?_
    all_goals clear n3 n2 h e red cA cB cU cR
    all_goals simp only [subset_iff, mem_insert, mem_union] at *
    all_goals grind -lia -linarith -ring -order -ac
  · rw [h] at e
    refine n3 (three_mk (s := t) (t := z) (A := insert u A) (M := insert w (insert z B))
      (B := insert z R) ?_ ?_ ?_ (card_one hk cA ?_) (card_two hk cB ?_ ?_ ?_) (card_one hk cR zR)
      ?_ ?_ ?_ h e.symm red)
    all_goals clear n3 n2 h e red cA cB cU cR
    all_goals simp only [subset_iff, mem_insert, mem_union] at *
    all_goals grind -lia -linarith -ring -order -ac)

inductive PauseN20 : Prop
  | go

theorem card_swap {a b : Fin N} {j : ℕ} {C : Finset (Fin N)} (hj : 1 ≤ j) (c : C.card = j)
    (ha : a ∈ C) (hb : b ∉ C) : (insert b (C.erase a)).card = j := (by
  rw [card_insert_of_notMem (fun h => hb (mem_of_mem_erase h)), card_erase_of_mem ha, c]; omega)

inductive PauseN21 : Prop
  | go

theorem pair_mk {x p y z : Fin N} {D K₁ K₂ : Finset (Fin N)} (hk : 4 ≤ k) (s₁ : K₁ ⊆ D)
    (s₂ : K₂ ⊆ D) (zD : z ∈ D) (z₁ : z ∉ K₁) (z₂ : z ∉ K₂) (c₁ : K₁.card = k - 2)
    (c₂ : K₂.card = k - 2) (dis : ∀ i ∈ K₁, i ∉ K₂)
    (r₁ : col (insert x (insert z K₁)) = true ∨ col (insert p (insert z K₁)) = true)
    (r₂ : col (insert y (insert z K₂)) = true) :
    Pair col k x p y z D (insert z K₁) (insert z K₂) := (by
  refine ⟨insert_subset zD s₁, insert_subset zD s₂, card_one hk c₁ z₁, card_one hk c₂ z₂, ?_,
    r₁, r₂⟩
  clear * - dis
  ext i; simp only [mem_inter, mem_insert, mem_singleton]; grind -lia -linarith -ring -order -ac)

inductive PauseN22 : Prop
  | go

theorem ext_mk {x p y r z w q c d : Fin N} {D A B E F : Finset (Fin N)}
    (P : Pair col k x p y z (insert r D) A B) (T : Two col k r w E F) (wD : w ∈ D) (wA : w ∉ A)
    (wB : w ∉ B) (hc : c ∈ insert r D) (hd : d ∈ insert r D)
    (sub : ∀ i, i ∈ E ∨ i ∈ F → i = x ∨ i = y ∨ i ∈ A ∨ i ∈ B ∨ i = c ∨ i = d)
    (qB : q ∈ insert y B) (qz : q ≠ z) (qE : q ∉ E) (qF : q ∉ F) : Ext col k x p y r D := (by
  refine ⟨A, B, E, F, z, w, q, P, T, wD, by simp [wA, wB], ?_, ?_, qB, qz, by simp [qE, qF]⟩
  · have sA := P.1
    have sB := P.2.1
    clear * - sA sB sub hc hd
    intro i hi
    have := sub i (by simpa using hi)
    rw [mem_insert, mem_insert]
    rcases this with h | h | h | h | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (sA h))
    · exact Or.inr (Or.inr (sB h))
    · exact Or.inr (Or.inr hc)
    · exact Or.inr (Or.inr hd)
  · refine (card_le_card (t := {c, d}) ?_).trans card_le_two
    clear * - sub
    intro i hi
    simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hi ⊢
    grind -lia -linarith -ring -order -ac)

inductive PauseN23 : Prop
  | go

theorem start_mk {x y z w w' q c d : Fin N} {D A B E F : Finset (Fin N)}
    (P : Pair col k x x y z D A B) (T : Two col k w w' E F) (wD : w ∈ D) (wA : w ∉ A)
    (wB : w ∉ B) (wD' : w' ∈ D) (wA' : w' ∉ A) (wB' : w' ∉ B) (hc : c ∈ D) (hd : d ∈ D)
    (sub : ∀ i, i ∈ E ∨ i ∈ F → i = x ∨ i = y ∨ i ∈ A ∨ i ∈ B ∨ i = c ∨ i = d)
    (qB : q ∈ insert y B) (qz : q ≠ z) (qE : q ∉ E) (qF : q ∉ F) : Start col k x y D := (by
  refine ⟨A, B, E, F, z, w, w', q, P, T, wD, wD', by simp [wA, wB], by simp [wA', wB'], ?_, ?_,
    qB, qz, by simp [qE, qF]⟩
  · have sA := P.1
    have sB := P.2.1
    clear * - sA sB sub hc hd
    intro i hi
    have := sub i (by simpa using hi)
    rw [mem_insert, mem_insert]
    rcases this with h | h | h | h | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (sA h))
    · exact Or.inr (Or.inr (sB h))
    · exact Or.inr (Or.inr hc)
    · exact Or.inr (Or.inr hd)
  · refine (card_le_card (t := {c, d}) ?_).trans card_le_two
    clear * - sub
    intro i hi
    simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hi ⊢
    grind -lia -linarith -ring -order -ac)

inductive PauseN24 : Prop
  | go

/-- The blue path `r, g, w` through the blue edge `{y, z, w} + (K₂ - b)`. -/
theorem two_E0 {y z r w g b : Fin N} {K₂ C : Finset (Fin N)} (hk : 4 ≤ k) (c₂ : K₂.card = k - 2)
    (bK : b ∈ K₂) (yK : y ∉ K₂) (zK : z ∉ K₂) (wK : w ∉ K₂) (rK : r ∉ K₂) (yz : y ≠ z)
    (yw : y ≠ w) (zw : z ≠ w) (ry : r ≠ y) (rz : r ≠ z) (rw' : r ≠ w)
    (hg : g ∈ insert y (insert z (K₂.erase b))) (cC : C.card = k - 2)
    (hC : ∀ i ∈ C, i ≠ r ∧ i ≠ y ∧ i ≠ z ∧ i ≠ w ∧ i ∉ K₂)
    (bF : col (insert r (insert g C)) = false)
    (bE : col (insert y (insert z (insert w (K₂.erase b)))) = false) :
    Two col k r w (insert r (insert g C)) (insert y (insert z (insert w (K₂.erase b)))) := (by
  have cE : (insert w (K₂.erase b)).card = k - 2 := card_swap (by omega) c₂ bK wK
  simp only [mem_insert, mem_erase] at hg
  refine two_mk (s := g) (card_two hk cC ?_ ?_ ?_) (card_two hk cE ?_ ?_ ?_) bF bE ?_ ?_ ?_ ?_ ?_
  all_goals clear bF bE cE cC c₂
  all_goals try simp only [mem_insert, mem_erase]
  all_goals grind -lia -linarith -ring -order -ac)

inductive PauseN25 : Prop
  | go

/-- Two sets of size `j` in a set with at least `2 j - 1` points that meet in one point. -/
theorem meet_once {V : Finset (Fin N)} {j : ℕ} (hj : 1 ≤ j) (hV : 2 * j - 1 ≤ V.card) :
    ∃ A ⊆ V, ∃ B ⊆ V, ∃ t, A.card = j ∧ B.card = j ∧ ∀ i, i ∈ A ∧ i ∈ B ↔ i = t := (by
  obtain ⟨A, sA, cA⟩ := exists_subset_card_eq (show j ≤ V.card by omega)
  obtain ⟨t, tA⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨L, sL, cL⟩ := exists_subset_card_eq (show j - 1 ≤ (V \ A).card by
    rw [card_sdiff_of_subset sA]; omega)
  have out : ∀ i ∈ L, i ∉ A := fun i hi => (mem_sdiff.mp (sL hi)).2
  refine ⟨A, sA, insert t L, insert_subset (sA tA) (sL.trans sdiff_subset), t, cA, ?_, ?_⟩
  · rw [card_insert_of_notMem (fun h => out t h tA), cL]; omega
  · clear * - out tA
    intro i; simp only [mem_insert]; grind -lia -linarith -ring -order -ac)

inductive PauseN26 : Prop
  | go

theorem rot_three (a b c : Fin N) (S : Finset (Fin N)) :
    insert a (insert b (insert c S)) = insert c (insert a (insert b S)) := (by
  rw [insert_comm b c, insert_comm a c])

inductive PauseN27 : Prop
  | go

/-- Step L1 of the plan. -/
theorem ell_one {x p y z : Fin N} {V K₁ K₂ : Finset (Fin N)} (hk : 4 ≤ k)
    (hV : 2 * k - 3 ≤ V.card) (xV : x ∉ V) (yV : y ∉ V) (zV : z ∉ V) (dis : ∀ i ∈ V, i ∉ K₂)
    (c₂ : K₂.card = k - 2) (xK : x ∉ K₂) (zK : z ∉ K₂) (xz : x ≠ z)
    (s₁ : K₁ ⊆ V) (c₁ : K₁.card = k - 2)
    (r₁ : col (insert x (insert z K₁)) = true ∨ col (insert p (insert z K₁)) = true)
    (r₂ : col (insert y (insert z K₂)) = true) :
    Three3 col k x y (insert z (V ∪ K₂)) ∨
      ∃ K ⊆ V, K.card = k - 2 ∧
        (col (insert x (insert z K)) = true ∨ col (insert p (insert z K)) = true) ∧
        ∃ w ∈ V, w ∉ K ∧ ∃ g ∈ insert x K₂, ∃ C ⊆ insert z K, C.card = k - 2 ∧
          col (insert w (insert g C)) = false := (by
  by_contra! hno
  obtain ⟨n3, n2⟩ := hno
  have all := swap_closure
    (P := fun K => col (insert x (insert z K)) = true ∨ col (insert p (insert z K)) = true)
    s₁ c₁ r₁ (by
      intro K sK cK rK a aK w wV wK
      left
      have h := n2 K sK cK rK w wV wK x (mem_insert_self _ _) (insert z (K.erase a))
        (insert_subset_insert _ (erase_subset _ _))
        (card_swap (by omega) cK aK (fun h => zV (sK h)))
      rw [ne_eq, Bool.not_eq_false] at h
      rwa [insert_comm w x, insert_comm w z] at h)
  have big : ∀ A ⊆ V, A.card = k - 1 → ∀ g ∈ insert x K₂, col (insert g A) = true := by
    intro A sA cA g hg
    obtain ⟨w, wA⟩ := card_pos.mp (show 0 < A.card by omega)
    have cE : (A.erase w).card = k - 2 := by rw [card_erase_of_mem wA]; omega
    have h := n2 (A.erase w) ((erase_subset _ _).trans sA) cE (all _ ((erase_subset _ _).trans sA) cE)
      w (sA wA) (notMem_erase _ _) g hg (A.erase w) (subset_insert _ _) cE
    rw [ne_eq, Bool.not_eq_false] at h
    rwa [insert_comm, insert_erase wA] at h
  obtain ⟨A, sA, B, sB, t, cA, cB, hAB⟩ := meet_once (V := V) (j := k - 1) (by omega) (by omega)
  obtain ⟨c, cK⟩ := card_pos.mp (show 0 < K₂.card by omega)
  have rA := big A sA cA x (mem_insert_self _ _)
  have rM := big B sB cB c (mem_insert_of_mem cK)
  refine n3 (three_mk (s := t) (t := c) (A := A) (M := insert c B) (B := insert z K₂) ?_ ?_ ?_ cA
    ?_ (card_one hk c₂ zK) ?_ ?_ ?_ rA rM r₂)
  case refine_4 => rw [card_insert_of_notMem (fun h => dis c (sB h) cK), cB]; omega
  all_goals clear * - sA sB cK hAB dis zV zK
  all_goals try simp only [subset_iff, mem_insert, mem_union] at *
  all_goals grind -lia -linarith -ring -order -ac)

inductive PauseN28 : Prop
  | go

theorem three_mono {x y : Fin N} {D D' : Finset (Fin N)} (h : Three3 col k x y D) (s : D ⊆ D') :
    Three3 col k x y D' := (by
  obtain ⟨A, M, B, p, q, sA, sM, sB, r⟩ := h
  exact ⟨A, M, B, p, q, sA.trans s, sM.trans s, sB.trans s, r⟩)

inductive PauseN29 : Prop
  | go

theorem pair_split {x p y z : Fin N} {D A B : Finset (Fin N)} (hk : 4 ≤ k)
    (P : Pair col k x p y z D A B) : ∃ K₁ K₂ : Finset (Fin N), z ∈ D ∧ (∀ i ∈ K₁, i ∈ D ∧ i ≠ z) ∧
      (∀ i ∈ K₂, i ∈ D ∧ i ≠ z) ∧ K₁.card = k - 2 ∧ K₂.card = k - 2 ∧ (∀ i ∈ K₁, i ∉ K₂) ∧
      (col (insert x (insert z K₁)) = true ∨ col (insert p (insert z K₁)) = true) ∧
      col (insert y (insert z K₂)) = true := (by
  obtain ⟨sA, sB, cA, cB, hAB, r₁, r₂⟩ := P
  have hz : z ∈ A ∩ B := by rw [hAB]; exact mem_singleton_self z
  obtain ⟨zA, zB⟩ := mem_inter.mp hz
  refine ⟨A.erase z, B.erase z, sA zA, fun i hi => ⟨sA (mem_of_mem_erase hi), ne_of_mem_erase hi⟩,
    fun i hi => ⟨sB (mem_of_mem_erase hi), ne_of_mem_erase hi⟩, by rw [card_erase_of_mem zA]; omega,
    by rw [card_erase_of_mem zB]; omega, ?_, by rwa [insert_erase zA], by rwa [insert_erase zB]⟩
  intro i hi hj
  have : i ∈ A ∩ B := mem_inter.mpr ⟨mem_of_mem_erase hi, mem_of_mem_erase hj⟩
  rw [hAB, mem_singleton] at this
  exact ne_of_mem_erase hi this)

inductive PauseN30 : Prop
  | go

/-- Either all sets `K` in `V` give a red edge `{y, z} + K`, or one swap changes the colour. -/
theorem boundary {y z : Fin N} {V K₀ : Finset (Fin N)} {j : ℕ} (h₀ : K₀ ⊆ V) (c₀ : K₀.card = j)
    (r₀ : col (insert y (insert z K₀)) = true) :
    (∀ K ⊆ V, K.card = j → col (insert y (insert z K)) = true) ∨
      ∃ K ⊆ V, K.card = j ∧ col (insert y (insert z K)) = true ∧ ∃ b ∈ K, ∃ w ∈ V, w ∉ K ∧
        col (insert y (insert z (insert w (K.erase b)))) = false := (by
  by_cases h : ∃ K ⊆ V, K.card = j ∧ col (insert y (insert z K)) = true ∧ ∃ b ∈ K, ∃ w ∈ V, w ∉ K ∧
        col (insert y (insert z (insert w (K.erase b)))) = false
  · exact Or.inr h
  refine Or.inl (swap_closure (P := fun K => col (insert y (insert z K)) = true) h₀ c₀ r₀ ?_)
  intro K sK cK rK a aK w wV wK
  rw [← Bool.not_eq_false]
  exact fun e => h ⟨K, sK, cK, rK, a, aK, w, wV, wK, e⟩)



inductive PauseN31 : Prop
  | go

/-- The case of `local_ext` in which every set gives a red right edge. -/
theorem local_free {x p y u v z : Fin N} {D Kx : Finset (Fin N)} (hk : 4 ≤ k)
    (cT : 2 * k - 3 ≤ (D.erase z \ Kx).card) (xD : x ∉ D) (yD : y ∉ D) (uD : u ∉ D)
    (zD : z ∈ D) (xy : x ≠ y) (xu : x ≠ u) (yu : y ≠ u) (sx : ∀ i ∈ Kx, i ∈ D ∧ i ≠ z)
    (cx : Kx.card = k - 2)
    (rx : col (insert x (insert z Kx)) = true ∨ col (insert p (insert z Kx)) = true)
    (all : ∀ K ⊆ D.erase z \ Kx, K.card = k - 2 → col (insert y (insert z K)) = true)
    (no : ¬ Three3 col k x y (insert u (insert v D))) : Ext col k x p y u D := (by
  obtain ⟨K, sK, cK⟩ := exists_subset_card_eq (show k - 2 ≤ (D.erase z \ Kx).card by clear * - hk cT; omega)
  obtain ⟨R, sR, cR⟩ := exists_subset_card_eq (show k - 2 ≤ ((D.erase z \ Kx) \ K).card by
    rw [card_sdiff_of_subset sK]; clear * - hk cT cK; omega)
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (((D.erase z \ Kx) \ K) \ R).card by
    rw [card_sdiff_of_subset sR, card_sdiff_of_subset sK]; clear * - hk cT cK cR; omega)
  have rK := all K sK cK
  have rR := all R (sR.trans sdiff_subset) cR
  have hK : ∀ i ∈ K, i ∈ D ∧ i ≠ z ∧ i ∉ Kx := by
    intro i hi; have := sK hi; simp only [mem_sdiff, mem_erase] at this; exact ⟨this.1.2, this.1.1, this.2⟩
  have hR : ∀ i ∈ R, i ∈ D ∧ i ≠ z ∧ i ∉ Kx ∧ i ∉ K := by
    intro i hi; have := sR hi; simp only [mem_sdiff, mem_erase] at this
    exact ⟨this.1.1.2, this.1.1.1, this.1.2, this.2⟩
  have hw' : w ∈ D ∧ w ≠ z ∧ w ∉ Kx ∧ w ∉ K ∧ w ∉ R := by
    simp only [mem_sdiff, mem_erase] at hw
    exact ⟨hw.1.1.1.2, hw.1.1.1.1, hw.1.1.2, hw.1.2, hw.2⟩
  clear hw sK sR all cT
  have cU : (Kx ∪ K).card = 2 * (k - 2) := by
    rw [card_union_of_disjoint (disjoint_right.mpr fun i hi => (hK i hi).2.2), cx, cK]; clear * - hk; omega
  have key := core (col := col) (x := x) (y := y) (z := z) (u := u) (w := w) (U := Kx ∪ K) (R := R)
    hk cU cR
    (by clear * - xD sx hK; simp only [mem_union]; grind -lia -linarith -ring -order -ac)
    (by clear * - yD sx hK; simp only [mem_union]; grind -lia -linarith -ring -order -ac)
    (by clear * - sx hK; simp only [mem_union]; grind -lia -linarith -ring -order -ac)
    (by clear * - uD sx hK; simp only [mem_union]; grind -lia -linarith -ring -order -ac)
    (by clear * - hw'; simp only [mem_union]; grind -lia -linarith -ring -order -ac)
    (by clear * - hR; rw [disjoint_left]; intro i; simp only [mem_union]; grind -lia -linarith -ring -order -ac)
    (by clear * - xD hR; grind -lia -linarith -ring -order -ac) (by clear * - yD hR; grind -lia -linarith -ring -order -ac) (by clear * - hR; grind -lia -linarith -ring -order -ac)
    (by clear * - uD hR; grind -lia -linarith -ring -order -ac) (by clear * - hw'; grind -lia -linarith -ring -order -ac)
    (by clear * - xD yD uD zD hw' xy xu yu; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]; grind -lia -linarith -ring -order -ac)
    rR
  rcases key with h | ⟨E, F, hT, hS⟩
  · refine (no (three_mono h ?_)).elim
    clear * - sx hK hR hw' zD
    intro i; simp only [mem_insert, mem_union]; grind -lia -linarith -ring -order -ac
  · have hS' : ∀ i, i ∈ E ∨ i ∈ F → i = x ∨ i = z ∨ i = u ∨ i = w ∨ i ∈ Kx ∨ i ∈ K := by
      intro i hi
      have := hS (mem_union.mpr hi)
      simpa only [mem_insert, mem_union] using this
    clear hS
    refine (ext_mk (A := insert z Kx) (B := insert z K) (c := u) (d := w) (q := y)
      (pair_mk hk ?_ ?_ (mem_insert_of_mem zD) ?_ ?_ cx cK ?_ rx rK) hT
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals clear * - sx hK hw' zD hS' xy yu yD
    all_goals try simp only [subset_iff, mem_insert]
    all_goals grind -lia -linarith -ring -order -ac)

inductive PauseN32 : Prop
  | go

/-- The edge `{x, u} + K₂` of `local_ext` is red. -/
theorem local_red {x p y u v z : Fin N} {D Kx K2 : Finset (Fin N)} (hk : 4 ≤ k)
    (cV : 2 * k - 3 ≤ (D.erase z \ K2).card) (xD : x ∉ D) (yD : y ∉ D) (uD : u ∉ D)
    (zD : z ∈ D) (xy : x ≠ y) (xu : x ≠ u) (yu : y ≠ u) (sx' : Kx ⊆ D.erase z)
    (cx : Kx.card = k - 2)
    (rx : col (insert x (insert z Kx)) = true ∨ col (insert p (insert z Kx)) = true)
    (h2 : ∀ i ∈ K2, i ∈ D ∧ i ≠ z ∧ i ∉ Kx) (c2 : K2.card = k - 2)
    (r2 : col (insert y (insert z K2)) = true)
    (no : ¬ Three3 col k x y (insert u (insert v D))) (e1 : ¬ Ext col k x p y u D) :
    col (insert x (insert u K2)) = true := (by
  rw [← Bool.not_eq_false]
  intro bX
  rcases ell_one (col := col) (x := x) (p := p) (y := y) (z := z) (V := D.erase z \ K2) (K₁ := Kx)
    (K₂ := K2) hk (by exact cV) (by simp [xD]) (by simp [yD]) (by simp)
    (fun i hi => (mem_sdiff.mp hi).2) c2 (fun h => xD (h2 x h).1) (fun h => (h2 z h).2.1 rfl)
    (fun h => xD (h ▸ zD))
    (fun i hi => mem_sdiff.mpr ⟨sx' hi, fun h => (h2 i h).2.2 hi⟩) cx rx r2 with
    h | ⟨K, sK, cK, rK, w', wV', wK', g, hg, C, sC, cC, bF⟩
  · refine no (three_mono h ?_)
    clear * - h2 zD
    intro i; simp only [mem_insert, mem_union, mem_sdiff, mem_erase]; grind -lia -linarith -ring -order -ac
  · have hK : ∀ i ∈ K, i ∈ D ∧ i ≠ z ∧ i ∉ K2 := by
      intro i hi; have := sK hi; simp only [mem_sdiff, mem_erase] at this; exact ⟨this.1.2, this.1.1, this.2⟩
    simp only [mem_sdiff, mem_erase] at wV'
    simp only [mem_insert] at hg
    have hC : ∀ i ∈ C, i = z ∨ i ∈ K := by
      intro i hi; simpa only [mem_insert] using sC hi
    clear sC sK
    refine e1 (ext_mk (A := insert z K) (B := insert z K2) (c := u) (d := w') (q := y)
      (pair_mk hk ?_ ?_ (mem_insert_of_mem zD) ?_ ?_ cK c2 ?_ rK r2)
      (two_mk (r := u) (w := w') (E := insert x (insert u K2)) (F := insert w' (insert g C)) (s := g)
        (card_two hk c2 ?_ ?_ ?_) (card_two hk cC ?_ ?_ ?_) bX bF ?_ ?_ ?_ ?_ ?_)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals clear * - h2 hK hC wV' hg wK' zD xD yD uD xy xu yu
    all_goals try simp only [subset_iff, mem_insert]
    all_goals grind -lia -linarith -ring -order -ac)

inductive PauseN33 : Prop
  | go

/-- The first red edge `{x, v, z} + J` of `local_ext`. -/
theorem local_first {x p y v z w b : Fin N} {D Kx K2 C : Finset (Fin N)} (hk : 4 ≤ k) (c2 : K2.card = k - 2) (h2 : ∀ i ∈ K2, i ∈ D ∧ i ≠ z ∧ i ∉ Kx)
    (bK : b ∈ K2) (xD : x ∉ D) (yD : y ∉ D) (vD : v ∉ D) (zD : z ∈ D) (hw : w ∈ D ∧ w ≠ z ∧ w ∉ Kx ∧ w ∉ K2)
    (xy : x ≠ y) (xv : x ≠ v) (yv : y ≠ v) (yz : y ≠ z) (yw : y ≠ w) (vz : v ≠ z) (vw : v ≠ w)
    (xz : x ≠ z) (xw : x ≠ w) (y2 : y ∉ K2) (z2 : z ∉ K2) (v2 : v ∉ K2) (x2 : x ∉ K2)
    (r2 : col (insert y (insert z K2)) = true)
    (bE : col (insert y (insert z (insert w (K2.erase b)))) = false)
    (e2 : ¬ Ext col k x p y v D)
    (sx : ∀ i ∈ Kx, i ∈ D ∧ i ≠ z) (cx : Kx.card = k - 2)
    (rx : col (insert x (insert z Kx)) = true ∨ col (insert p (insert z Kx)) = true)
    (sC : C ⊆ insert x Kx) (cC : C.card = k - 2) : col (insert v (insert z C)) = true := (by
  rw [← Bool.not_eq_false]
  intro bF
  have hC : ∀ i ∈ C, i = x ∨ i ∈ Kx := by
    intro i hi; simpa only [mem_insert] using sC hi
  clear sC
  refine e2 (ext_mk (A := insert z Kx) (B := insert z K2) (c := v) (d := w) (q := b)
      (pair_mk hk ?_ ?_ (mem_insert_of_mem zD) ?_ z2 cx c2 ?_ rx r2)
      (two_E0 (g := z) hk c2 bK y2 z2 hw.2.2.2 v2 yz yw hw.2.1.symm (Ne.symm yv) vz vw
        (mem_insert_of_mem (mem_insert_self _ _)) cC ?_ bF bE)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  all_goals clear * - h2 hC hw sx zD xD yD vD xy xv yv bK yz yw vz vw xz xw y2 z2 v2 x2
  all_goals try simp only [subset_iff, mem_insert, mem_erase]
  all_goals grind -lia -linarith -ring -order -ac)

inductive PauseN34 : Prop
  | go

/-- A red pair with `v` inside, in `local_ext`. -/
theorem local_big {x p y v z w b t g : Fin N} {D K2 J C : Finset (Fin N)} (hk : 4 ≤ k) (c2 : K2.card = k - 2) (h2 : ∀ i ∈ K2, i ∈ D ∧ i ≠ z)
    (bK : b ∈ K2) (xD : x ∉ D) (yD : y ∉ D) (vD : v ∉ D) (zD : z ∈ D) (hw : w ∈ D ∧ w ≠ z ∧ w ∉ K2)
    (xy : x ≠ y) (xv : x ≠ v) (yv : y ≠ v) (yz : y ≠ z) (yw : y ≠ w) (vz : v ≠ z) (vw : v ≠ w)
    (xz : x ≠ z) (xw : x ≠ w) (y2 : y ∉ K2) (z2 : z ∉ K2) (v2 : v ∉ K2) (x2 : x ∉ K2)
    (r2 : col (insert y (insert z K2)) = true)
    (bE : col (insert y (insert z (insert w (K2.erase b)))) = false)
    (e2 : ¬ Ext col k x p y v D)
    (hJ : ∀ i ∈ J, i ∈ D ∧ i ≠ z ∧ i ∉ K2 ∧ i ≠ w) (cJ : J.card = k - 3)
    (rJ : col (insert x (insert v (insert z J))) = true) (ht : t ∈ D ∧ t ≠ z ∧ t ∉ K2 ∧ t ≠ w)
    (hg : g ∈ insert y (insert z (K2.erase b))) (sC : C ⊆ insert x (insert t J))
    (cC : C.card = k - 2) : col (insert v (insert g C)) = true := (by
  rw [← Bool.not_eq_false]
  intro bF
  have hC : ∀ i ∈ C, i = x ∨ i = t ∨ i ∈ J := by
    intro i hi; simpa only [mem_insert] using sC hi
  have zJ : z ∉ J := fun h => (hJ z h).2.1 rfl
  have vJ : v ∉ insert z J := by
    rw [mem_insert, not_or]; exact ⟨vz, fun h => vD (hJ v h).1⟩
  have hT := two_E0 (col := col) (r := v) (g := g) (C := C) hk c2 bK y2 z2 hw.2.2 v2 yz yw
    hw.2.1.symm (Ne.symm yv) vz vw hg cC (by
      clear * - hC hJ ht xv xy xz xw x2 vD yD
      grind -lia -linarith -ring -order -ac) bF bE
  simp only [mem_insert, mem_erase] at hg
  clear sC bF bE
  have bz : b ≠ z := fun h => z2 (h ▸ bK)
  refine e2 (ext_mk (A := insert v (insert z J)) (B := insert z K2) (c := w) (d := t) (q := b)
      (z := z)
      ⟨insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem zD)
          fun i hi => mem_insert_of_mem (hJ i hi).1),
        insert_subset (mem_insert_of_mem zD) fun i hi => mem_insert_of_mem (h2 i hi).1,
        by rw [card_insert_of_notMem vJ, card_insert_of_notMem zJ, cJ]; clear * - hk; omega,
        card_one hk c2 z2, ?_, Or.inl rJ, r2⟩ hT
      hw.1 ?_ ?_ (mem_insert_of_mem hw.1) (mem_insert_of_mem ht.1) ?_
      (mem_insert_of_mem (mem_insert_of_mem bK)) bz ?_ ?_)
  · clear * - hJ v2 vz
    ext i
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h | h, h' | h'⟩
      · exact h'
      · exact absurd (h ▸ h') v2
      · exact h
      · exact h
      · exact h'
      · exact absurd h' (hJ i h).2.2.1
    · intro h; exact ⟨Or.inr (Or.inl h), Or.inl h⟩
  · simp only [mem_insert, not_or]
    exact ⟨fun h => vw h.symm, hw.2.1, fun h => (hJ w h).2.2.2 rfl⟩
  · simp only [mem_insert, not_or]
    exact ⟨hw.2.1, hw.2.2⟩
  · clear * - hC hg
    intro i
    simp only [mem_insert, mem_erase]
    rintro ((h | h | h) | (h | h | h | h))
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · subst h
      rcases hg with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h.2))))
    · rcases hC i h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h.2))))
  · simp only [mem_insert, not_or]
    refine ⟨fun h => v2 (h ▸ bK), fun h => ?_, fun h => ?_⟩
    · rcases hg with h' | h' | h'
      · exact y2 (h' ▸ h ▸ bK)
      · exact bz (h.trans h')
      · exact h'.1 h.symm
    · rcases hC b h with h' | h' | h'
      · exact x2 (h' ▸ bK)
      · exact ht.2.2.1 (h' ▸ bK)
      · exact (hJ b h').2.2.1 bK
  · simp only [mem_insert, not_or]
    exact ⟨fun h => y2 (h ▸ bK), bz, fun h => hw.2.2 (h ▸ bK), notMem_erase _ _⟩)

inductive PauseN35 : Prop
  | go

/-- The red path of three edges that ends `local_ext`. -/
theorem local_end {x y u v z w b : Fin N} {D G K2 : Finset (Fin N)} (hk : 4 ≤ k)
    (c2 : K2.card = k - 2) (h2 : ∀ i ∈ K2, i ∈ D ∧ i ≠ z) (bK : b ∈ K2) (uD : u ∉ D) (vD : v ∉ D)
    (uv : u ≠ v) (hG : ∀ i, i ∈ G ↔ i ∈ D ∧ i ≠ z ∧ i ∉ K2 ∧ i ≠ w) (cG : 2 * k - 4 ≤ G.card)
    (v2 : v ∉ K2) (ru : col (insert x (insert u K2)) = true)
    (fin : ∀ C ⊆ G, C.card = k - 2 → ∀ g ∈ insert y (insert z (K2.erase b)),
      col (insert v (insert g C)) = true) : Three3 col k x y (insert u (insert v D)) := (by
  obtain ⟨C, sC, cC⟩ := exists_subset_card_eq (show k - 2 ≤ G.card by clear * - hk cG; omega)
  obtain ⟨C', sC', cC'⟩ := exists_subset_card_eq (show k - 2 ≤ (G \ C).card by
    rw [card_sdiff_of_subset sC]; clear * - hk cG cC; omega)
  obtain ⟨g, hg⟩ := card_pos.mp (show 0 < (K2.erase b).card by rw [card_erase_of_mem bK]; clear * - hk c2; omega)
  have rM := fin C' (sC'.trans sdiff_subset) cC' g (mem_insert_of_mem (mem_insert_of_mem hg))
  have rB := fin C sC cC y (mem_insert_self _ _)
  have hC : ∀ i ∈ C, i ∈ D ∧ i ≠ z ∧ i ∉ K2 ∧ i ≠ w := fun i hi => (hG i).mp (sC hi)
  have hC' : ∀ i ∈ C', (i ∈ D ∧ i ≠ z ∧ i ∉ K2 ∧ i ≠ w) ∧ i ∉ C := fun i hi =>
    ⟨(hG i).mp (mem_sdiff.mp (sC' hi)).1, (mem_sdiff.mp (sC' hi)).2⟩
  rw [insert_comm] at rB
  have gK := mem_of_mem_erase hg
  refine (three_mk (s := g) (t := v) (A := insert u K2) (M := insert v (insert g C'))
    (B := insert v C) ?_ ?_ ?_ (card_one hk c2 ?_) (card_two hk cC' ?_ ?_ ?_) (card_one hk cC ?_)
    ?_ ?_ ?_ ru rM rB)
  all_goals clear * - h2 hC hC' gK uD vD uv v2
  all_goals try simp only [subset_iff, mem_insert]
  all_goals grind -lia -linarith -ring -order -ac)

inductive PauseN36 : Prop
  | go

theorem local_ext {x p y u v z : Fin N} {D A B : Finset (Fin N)} (hk : 4 ≤ k)
    (hD : 3 * k - 4 ≤ D.card) (xD : x ∉ D) (pD : p ∉ D) (yD : y ∉ D) (uD : u ∉ D) (vD : v ∉ D)
    (nd : [x, y, u, v].Nodup) (nd' : [p, y, u, v].Nodup) (P : Pair col k x p y z D A B)
    (no : ¬ Three3 col k x y (insert u (insert v D))) :
    Ext col k x p y u D ∨ Ext col k x p y v D := (by
  clear nd' pD
  obtain ⟨Kx, Ky, zD, sx, sy, cx, cy, dxy, rx, ry⟩ := pair_split hk P
  clear P
  by_contra! hno
  obtain ⟨e1, e2⟩ := hno
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨⟨xy, xu, xv⟩, ⟨yu, yv⟩, uv, -⟩ := nd
  have cOm : (D.erase z).card = D.card - 1 := card_erase_of_mem zD
  have sx' : Kx ⊆ D.erase z := fun i hi => mem_erase.mpr ⟨(sx i hi).2, (sx i hi).1⟩
  have cT : ((D.erase z) \ Kx).card = D.card - 1 - (k - 2) := by rw [card_sdiff_of_subset sx', cOm, cx]
  rcases boundary (col := col) (y := y) (z := z) (V := D.erase z \ Kx) (K₀ := Ky)
    (by intro i hi; simp only [mem_sdiff, mem_erase]; exact ⟨⟨(sy i hi).2, (sy i hi).1⟩, fun h => dxy i h hi⟩)
    cy ry with all | ⟨K2, s2, c2, r2, b, bK, w, wV, wK, bE⟩
  · exact e1 (local_free hk (by clear * - hk hD cT; omega) xD yD uD zD xy xu yu sx cx rx all no)
  have h2 : ∀ i ∈ K2, i ∈ D ∧ i ≠ z ∧ i ∉ Kx := by
    intro i hi; have := s2 hi; simp only [mem_sdiff, mem_erase] at this; exact ⟨this.1.2, this.1.1, this.2⟩
  have hw : w ∈ D ∧ w ≠ z ∧ w ∉ Kx ∧ w ∉ K2 := by
    simp only [mem_sdiff, mem_erase] at wV; exact ⟨wV.1.2, wV.1.1, wV.2, wK⟩
  clear s2 wV wK cT dxy sy cy ry
  have s2' : K2 ⊆ D.erase z := fun i hi => mem_erase.mpr ⟨(h2 i hi).2.1, (h2 i hi).1⟩
  have cV : (D.erase z \ K2).card = D.card - 1 - (k - 2) := by
    rw [card_sdiff_of_subset s2', cOm, c2]
  have hG : ∀ i, i ∈ (D.erase z \ K2).erase w ↔ i ∈ D ∧ i ≠ z ∧ i ∉ K2 ∧ i ≠ w := by
    intro i; simp only [mem_sdiff, mem_erase]
    exact ⟨fun h => ⟨h.2.1.2, h.2.1.1, h.2.2, h.1⟩, fun h => ⟨h.2.2.2, ⟨h.2.1, h.1⟩, h.2.2.1⟩⟩
  have cG : 2 * k - 4 ≤ ((D.erase z \ K2).erase w).card := by
    rw [card_erase_of_mem (by simp only [mem_sdiff, mem_erase]; exact ⟨⟨hw.2.1, hw.1⟩, hw.2.2.2⟩)]; clear * - hk hD cV; omega
  generalize (D.erase z \ K2).erase w = G at hG cG
  have ru := local_red hk (by clear * - hk hD cV; omega) xD yD uD zD xy xu yu sx' cx rx h2 c2 r2 no e1
  have yz : y ≠ z := fun h => yD (h ▸ zD)
  have yw : y ≠ w := fun h => yD (h ▸ hw.1)
  have vz : v ≠ z := fun h => vD (h ▸ zD)
  have vw : v ≠ w := fun h => vD (h ▸ hw.1)
  have xz : x ≠ z := fun h => xD (h ▸ zD)
  have xw : x ≠ w := fun h => xD (h ▸ hw.1)
  have y2 : y ∉ K2 := fun h => yD (h2 y h).1
  have z2 : z ∉ K2 := fun h => (h2 z h).2.1 rfl
  have v2 : v ∉ K2 := fun h => vD (h2 v h).1
  have x2 : x ∉ K2 := fun h => xD (h2 x h).1
  have hw' : w ∈ D ∧ w ≠ z ∧ w ∉ K2 := ⟨hw.1, hw.2.1, hw.2.2.2⟩
  have h2' : ∀ i ∈ K2, i ∈ D ∧ i ≠ z := fun i hi => ⟨(h2 i hi).1, (h2 i hi).2.1⟩
  have rv : ∀ C ⊆ insert x Kx, C.card = k - 2 → col (insert v (insert z C)) = true :=
    fun C sC cC => local_first hk c2 h2 bK xD yD vD zD hw xy xv yv yz yw vz vw xz xw y2 z2 v2 x2
      r2 bE e2 sx cx rx sC cC
  have big : ∀ J ⊆ G, J.card = k - 3 → col (insert x (insert v (insert z J))) = true →
      ∀ t ∈ G, t ∉ J → ∀ g ∈ insert y (insert z (K2.erase b)), ∀ C ⊆ insert x (insert t J),
        C.card = k - 2 → col (insert v (insert g C)) = true :=
    fun J sJ cJ rJ t tG _ g hg C sC cC => local_big hk c2 h2' bK xD yD vD zD hw' xy xv yv yz yw vz
      vw xz xw y2 z2 v2 x2 r2 bE e2 (fun i hi => (hG i).mp (sJ hi)) cJ rJ ((hG t).mp tG) hg sC cC
  clear hD cOm cV s2' r2 bE e2 e1 rx
  obtain ⟨a, ax⟩ := card_pos.mp (show 0 < Kx.card by clear * - hk cx; omega)
  have sG : ∀ i ∈ Kx, i ∈ G := fun i hi =>
    (hG i).mpr ⟨(sx i hi).1, (sx i hi).2, fun h => (h2 i h).2.2 hi, fun h => hw.2.2.1 (h ▸ hi)⟩
  have all := swap_closure (V := G) (K₀ := Kx.erase a) (j := k - 3)
    (P := fun J => col (insert x (insert v (insert z J))) = true)
    (fun i hi => sG i (mem_of_mem_erase hi)) (by rw [card_erase_of_mem ax]; clear * - hk cx; omega)
    (by
      have h := rv (insert x (Kx.erase a)) (insert_subset_insert _ (erase_subset _ _))
        (card_swap (by clear * - hk; omega) cx ax (fun h => xD (sx x h).1))
      rwa [rot_three] at h)
    (by
      intro J sJ cJ rJ c cJ' t tG tJ
      have h := big J sJ cJ rJ t tG tJ z (mem_insert_of_mem (mem_insert_self _ _))
        (insert x (insert t (J.erase c)))
        (insert_subset_insert _ (insert_subset_insert _ (erase_subset _ _))) (by
          rw [card_insert_of_notMem, card_swap (by clear * - hk; omega) cJ cJ' tJ]
          · clear * - hk; omega
          · intro h
            rcases mem_insert.mp h with h | h
            · exact xD (h ▸ ((hG t).mp tG).1)
            · exact xD ((hG x).mp (sJ (mem_of_mem_erase h))).1)
      rwa [rot_three] at h)
  have fin : ∀ C ⊆ G, C.card = k - 2 → ∀ g ∈ insert y (insert z (K2.erase b)),
      col (insert v (insert g C)) = true := by
    intro C sC cC g hg
    obtain ⟨t, tC⟩ := card_pos.mp (show 0 < C.card by clear * - hk cC; omega)
    have sJ : C.erase t ⊆ G := (erase_subset _ _).trans sC
    have cJ : (C.erase t).card = k - 3 := by rw [card_erase_of_mem tC]; clear * - hk cC; omega
    exact big _ sJ cJ (all _ sJ cJ) t (sC tC) (notMem_erase _ _) g hg C
      (by rw [insert_erase tC]; exact subset_insert _ _) cC
  exact no (local_end hk c2 h2' bK uD vD uv hG cG v2 ru fin))

inductive PauseN37 : Prop
  | go

theorem first_ni {a b : Fin N} {S : Finset (Fin N)} (h : a ≠ b) (h' : a ∉ S) : a ∉ insert b S :=
  fun m => (mem_insert.mp m).elim h h'

inductive PauseN38 : Prop
  | go

/-- The flexible case: the call of `core`. -/
theorem first_core {x y z u w : Fin N} {D H K R : Finset (Fin N)} (hk : 4 ≤ k) (xD : x ∉ D)
    (yD : y ∉ D) (xy : x ≠ y) (zD : z ∈ D) (hH : ∀ i ∈ H, i ∈ D ∧ i ≠ z) (cH : H.card = k - 2)
    (cK : K.card = k - 2) (cR : R.card = k - 2) (hK : ∀ i ∈ K, i ∈ D ∧ i ≠ z ∧ i ∉ H)
    (hR : ∀ i ∈ R, i ∈ D ∧ i ≠ z ∧ i ∉ H ∧ i ∉ K) (hu : u ∈ D ∧ u ≠ z ∧ u ∉ H ∧ u ∉ K ∧ u ∉ R)
    (hw : w ∈ D ∧ w ≠ z ∧ w ∉ H ∧ w ∉ K ∧ w ∉ R) (uw : u ≠ w)
    (rR : col (insert y (insert z R)) = true) (no : ¬ Three3 col k x y D) :
    ∃ E F, Two col k u w E F ∧
      ∀ i, i ∈ E ∨ i ∈ F → i = x ∨ i = z ∨ i = u ∨ i = w ∨ i ∈ H ∨ i ∈ K := (by
  have cU : (H ∪ K).card = 2 * (k - 2) := by
    rw [card_union_of_disjoint (disjoint_right.mpr fun i hi => (hK i hi).2.2), cH, cK]
    clear * -; omega
  have UD : ∀ i ∈ H ∪ K, i ∈ D ∧ i ≠ z := fun i hi =>
    (mem_union.mp hi).elim (hH i) (fun h => ⟨(hK i h).1, (hK i h).2.1⟩)
  have xz : x ≠ z := fun h => xD (h ▸ zD)
  have yz : y ≠ z := fun h => yD (h ▸ zD)
  have xu : x ≠ u := fun h => xD (h ▸ hu.1)
  have yu : y ≠ u := fun h => yD (h ▸ hu.1)
  have xw : x ≠ w := fun h => xD (h ▸ hw.1)
  have yw : y ≠ w := fun h => yD (h ▸ hw.1)
  have nd : [x, y, z, u, w].Nodup := by
    have zu := hu.2.1.symm
    have zw := hw.2.1.symm
    clear * - xy xz yz xu yu xw yw uw zu zw
    simp [*]
  rcases core (col := col) (U := H ∪ K) (R := R) hk cU cR (fun h => xD (UD x h).1)
      (fun h => yD (UD y h).1) (fun h => (UD z h).2 rfl)
      (fun h => (mem_union.mp h).elim hu.2.2.1 hu.2.2.2.1)
      (fun h => (mem_union.mp h).elim hw.2.2.1 hw.2.2.2.1)
      (disjoint_right.mpr fun i hi h => (mem_union.mp h).elim (hR i hi).2.2.1 (hR i hi).2.2.2)
      (fun h => xD (hR x h).1) (fun h => yD (hR y h).1) (fun h => (hR z h).2.1 rfl)
      hu.2.2.2.2 hw.2.2.2.2 nd rR with h | ⟨E, F, hT, hS⟩
  · refine absurd (three_mono h ?_) no
    exact insert_subset zD (insert_subset hu.1 (insert_subset hw.1
      (union_subset (fun i hi => (UD i hi).1) (fun i hi => (hR i hi).1))))
  · refine ⟨E, F, hT, fun i hi => ?_⟩
    have := hS (mem_union.mpr hi)
    clear * - this
    simpa only [mem_insert, mem_union] using this)

inductive PauseN39 : Prop
  | go

/-- The flexible case for chosen sets. -/
theorem first_flex {x y z u w : Fin N} {D H K R : Finset (Fin N)} (hk : 4 ≤ k) (xD : x ∉ D)
    (yD : y ∉ D) (xy : x ≠ y) (zD : z ∈ D) (hH : ∀ i ∈ H, i ∈ D ∧ i ≠ z) (cH : H.card = k - 2)
    (rH : col (insert x (insert z H)) = true) (cK : K.card = k - 2)
    (rK : col (insert y (insert z K)) = true) (cR : R.card = k - 2)
    (hK : ∀ i ∈ K, i ∈ D ∧ i ≠ z ∧ i ∉ H)
    (hR : ∀ i ∈ R, i ∈ D ∧ i ≠ z ∧ i ∉ H ∧ i ∉ K) (hu : u ∈ D ∧ u ≠ z ∧ u ∉ H ∧ u ∉ K ∧ u ∉ R)
    (hw : w ∈ D ∧ w ≠ z ∧ w ∉ H ∧ w ∉ K ∧ w ∉ R) (uw : u ≠ w)
    (rR : col (insert y (insert z R)) = true) (no : ¬ Three3 col k x y D) : Start col k x y D := (by
  obtain ⟨E, F, hT, hS⟩ := first_core hk xD yD xy zD hH cH cK cR hK hR hu hw uw rR no
  have yS : ∀ i, i ∈ E ∨ i ∈ F → y ≠ i := by
    rintro i hi rfl
    rcases hS _ hi with h | h | h | h | h | h
    · exact xy h.symm
    · exact yD (h ▸ zD)
    · exact yD (h ▸ hu.1)
    · exact yD (h ▸ hw.1)
    · exact yD (hH _ h).1
    · exact yD (hK _ h).1
  refine start_mk (A := insert z H) (B := insert z K) (c := u) (d := w) (q := y)
    (pair_mk hk (fun i h => (hH i h).1) (fun i h => (hK i h).1) zD (fun h => (hH z h).2 rfl)
      (fun h => (hK z h).2.1 rfl) cH cK (fun i h h' => (hK i h').2.2 h) (Or.inl rH) rK) hT
    hu.1 (first_ni hu.2.1 hu.2.2.1) (first_ni hu.2.1 hu.2.2.2.1)
    hw.1 (first_ni hw.2.1 hw.2.2.1) (first_ni hw.2.1 hw.2.2.2.1) hu.1 hw.1 (fun i hi => ?_)
    (mem_insert_self _ _) (fun h => yD (h ▸ zD)) (fun h => yS y (Or.inl h) rfl)
    (fun h => yS y (Or.inr h) rfl)
  rcases hS i hi with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl (h ▸ mem_insert_self _ _)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inl (mem_insert_of_mem h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_insert_of_mem h)))))

inductive PauseN40 : Prop
  | go

/-- The flexible case: all `d`-sets away from `H` give red edges at `y`. -/
theorem first_free {x y z : Fin N} {D H V : Finset (Fin N)} (hk : 4 ≤ k) (xD : x ∉ D)
    (yD : y ∉ D) (xy : x ≠ y) (zD : z ∈ D) (hH : ∀ i ∈ H, i ∈ D ∧ i ≠ z) (cH : H.card = k - 2)
    (rH : col (insert x (insert z H)) = true) (hV : ∀ i ∈ V, i ∈ D ∧ i ≠ z ∧ i ∉ H)
    (cV : 2 * k - 2 ≤ V.card)
    (all : ∀ K ⊆ V, K.card = k - 2 → col (insert y (insert z K)) = true)
    (no : ¬ Three3 col k x y D) : Start col k x y D := (by
  obtain ⟨K, sK, cK⟩ := exists_subset_card_eq (show k - 2 ≤ V.card by clear * - cV; omega)
  have c1 : (V \ K).card = V.card - (k - 2) := by rw [card_sdiff_of_subset sK, cK]
  obtain ⟨R, sR, cR⟩ := exists_subset_card_eq (show k - 2 ≤ (V \ K).card by
    clear * - cV c1 hk; omega)
  have c2 : ((V \ K) \ R).card = V.card - (k - 2) - (k - 2) := by
    rw [card_sdiff_of_subset sR, c1, cR]
  obtain ⟨u, w, hu, hw, uw⟩ := one_lt_card_iff.mp (show 1 < ((V \ K) \ R).card by
    clear * - cV c2 hk; omega)
  have hR := fun i (h : i ∈ R) => mem_sdiff.mp (sR h)
  have out : ∀ i ∈ (V \ K) \ R, i ∈ D ∧ i ≠ z ∧ i ∉ H ∧ i ∉ K ∧ i ∉ R := fun i hi =>
    have h := mem_sdiff.mp hi
    have h' := mem_sdiff.mp h.1
    ⟨(hV i h'.1).1, (hV i h'.1).2.1, (hV i h'.1).2.2, h'.2, h.2⟩
  exact first_flex hk xD yD xy zD hH cH rH cK (all K sK cK) cR (fun i h => hV i (sK h))
    (fun i h => ⟨(hV i (hR i h).1).1, (hV i (hR i h).1).2.1, (hV i (hR i h).1).2.2, (hR i h).2⟩)
    (out u hu) (out w hw) uw (all R (sR.trans sdiff_subset) cR) no)

inductive PauseN41 : Prop
  | go

/-- A red pair beside `K` against the blue edge `{y, z, w} + (K - b)`. -/
theorem first_big {x y z w b t g : Fin N} {D J K C : Finset (Fin N)} (hk : 4 ≤ k) (zD : z ∈ D)
    (xD : x ∉ D) (yD : y ∉ D) (xy : x ≠ y) (hK : ∀ i ∈ K, i ∈ D ∧ i ≠ z)
    (hw : w ∈ D ∧ w ≠ z ∧ w ∉ K) (cK : K.card = k - 2)
    (rK : col (insert y (insert z K)) = true) (bK : b ∈ K)
    (bE : col (insert y (insert z (insert w (K.erase b)))) = false)
    (hJ : ∀ i ∈ J, i ∈ D ∧ i ≠ z ∧ i ∉ K ∧ i ≠ w) (cJ : J.card = k - 2)
    (rJ : col (insert x (insert z J)) = true) (ht : t ∈ D ∧ t ≠ z ∧ t ∉ K ∧ t ≠ w) (tJ : t ∉ J)
    (hg : g ∈ insert y (insert z (K.erase b))) (sC : C ⊆ insert x J) (cC : C.card = k - 2)
    (bF : col (insert t (insert g C)) = false) : Start col k x y D := (by
  have hC : ∀ i ∈ C, i = x ∨ i ∈ J := fun i hi => mem_insert.mp (sC hi)
  have xK : x ∉ K := fun h => xD (hK x h).1
  have yK : y ∉ K := fun h => yD (hK y h).1
  have zK : z ∉ K := fun h => (hK z h).2 rfl
  have zJ : z ∉ J := fun h => (hJ z h).2.1 rfl
  have yb : b ≠ y := fun h => yK (h ▸ bK)
  have zb : b ≠ z := (hK b bK).2
  have hC' : ∀ i ∈ C, i ≠ t ∧ i ≠ y ∧ i ≠ z ∧ i ≠ w ∧ i ∉ K := by
    intro i hi
    rcases hC i hi with e | h
    · rw [e]
      exact ⟨fun h => xD (h ▸ ht.1), xy, fun h => xD (h ▸ zD), fun h => xD (h ▸ hw.1), xK⟩
    · have := hJ i h
      exact ⟨fun e => tJ (e ▸ h), fun e => yD (e ▸ this.1), this.2.1, this.2.2.2, this.2.2.1⟩
  have hT := two_E0 (col := col) hk cK bK yK zK hw.2.2 ht.2.2.1 (fun h => yD (h ▸ zD))
    (fun h => yD (h ▸ hw.1)) hw.2.1.symm (fun h => yD (h ▸ ht.1)) ht.2.1 ht.2.2.2 hg cC hC' bF bE
  have gB : g = y ∨ g ∈ insert z K := (mem_insert.mp hg).imp id
    (fun h => insert_subset_insert _ (erase_subset _ _) h)
  have gb : b ≠ g := fun h => by
    rw [← h] at hg
    exact first_ni yb (first_ni zb (notMem_erase _ _)) hg
  refine start_mk (A := insert z J) (B := insert z K) (c := w) (d := t) (q := b)
    (pair_mk hk (fun i h => (hJ i h).1) (fun i h => (hK i h).1) zD zJ zK cJ cK
      (fun i h => (hJ i h).2.2.1) (Or.inl rJ) rK) hT
    ht.1 (first_ni ht.2.1 tJ) (first_ni ht.2.1 ht.2.2.1)
    hw.1 (first_ni hw.2.1 (fun h => (hJ w h).2.2.2 rfl)) (first_ni hw.2.1 hw.2.2) hw.1 ht.1 ?_
    (mem_insert_of_mem (mem_insert_of_mem bK)) zb
    (first_ni (fun h => ht.2.2.1 (h ▸ bK)) (first_ni gb (fun h => (hC' b h).2.2.2.2 bK)))
    (first_ni yb (first_ni zb (first_ni (fun h => hw.2.2 (h ▸ bK)) (notMem_erase _ _))))
  rintro i (h | h)
  · rcases mem_insert.mp h with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    rcases mem_insert.mp h with h | h
    · rw [h]
      exact gB.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact (hC i h).elim Or.inl (fun h => Or.inr (Or.inr (Or.inl (mem_insert_of_mem h))))
  · rcases mem_insert.mp h with h | h
    · exact Or.inr (Or.inl h)
    rcases mem_insert.mp h with h | h
    · exact Or.inr (Or.inr (Or.inl (h ▸ mem_insert_self _ _)))
    rcases mem_insert.mp h with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_insert_of_mem (mem_of_mem_erase h))))))

inductive PauseN42 : Prop
  | go

/-- Two blue edges `{x, w} + K` and `{t, g} + C` next to a red pair. -/
theorem first_red {x y z w t g : Fin N} {D J K C : Finset (Fin N)} (hk : 4 ≤ k) (zD : z ∈ D)
    (xD : x ∉ D) (yD : y ∉ D) (xy : x ≠ y) (hK : ∀ i ∈ K, i ∈ D ∧ i ≠ z)
    (hw : w ∈ D ∧ w ≠ z ∧ w ∉ K) (cK : K.card = k - 2)
    (rK : col (insert y (insert z K)) = true)
    (hJ : ∀ i ∈ J, i ∈ D ∧ i ≠ z ∧ i ∉ K ∧ i ≠ w) (cJ : J.card = k - 2)
    (rJ : col (insert x (insert z J)) = true) (ht : t ∈ D ∧ t ≠ z ∧ t ∉ K ∧ t ≠ w) (tJ : t ∉ J)
    (hg : g ∈ insert x K) (sC : C ⊆ insert z J) (cC : C.card = k - 2)
    (bX : col (insert x (insert w K)) = false)
    (bF : col (insert t (insert g C)) = false) : Start col k x y D := (by
  have xK : x ∉ K := fun h => xD (hK x h).1
  have zK : z ∉ K := fun h => (hK z h).2 rfl
  have xw : x ≠ w := fun h => xD (h ▸ hw.1)
  have hC : ∀ i ∈ C, i ∈ D ∧ i ≠ w ∧ i ∉ K ∧ i ≠ t := by
    intro i hi
    rcases mem_insert.mp (sC hi) with e | h
    · rw [e]
      exact ⟨zD, hw.2.1.symm, zK, ht.2.1.symm⟩
    · exact ⟨(hJ i h).1, (hJ i h).2.2.2, (hJ i h).2.2.1, fun e => tJ (e ▸ h)⟩
  have oC : ∀ i ∈ C, i ∉ insert x (insert w K) := fun i h =>
    first_ni (fun e => xD (e ▸ (hC i h).1)) (first_ni (hC i h).2.1 (hC i h).2.2.1)
  have ot : t ∉ insert x (insert w K) :=
    first_ni (fun e => xD (e ▸ ht.1)) (first_ni ht.2.2.2 ht.2.2.1)
  have gE : g ∈ insert x (insert w K) := insert_subset_insert _ (subset_insert _ _) hg
  have tg : t ≠ g := fun h => ot (h ▸ gE)
  have wg : w ≠ g := fun h => first_ni xw.symm hw.2.2 (h ▸ hg)
  have yE : y ∉ insert x (insert w K) :=
    first_ni xy.symm (first_ni (fun h => yD (h ▸ hw.1)) (fun h => yD (hK y h).1))
  refine start_mk (A := insert z J) (B := insert z K) (c := w) (d := t) (q := y)
    (pair_mk hk (fun i h => (hJ i h).1) (fun i h => (hK i h).1) zD (fun h => (hJ z h).2.1 rfl) zK
      cJ cK (fun i h => (hJ i h).2.2.1) (Or.inl rJ) rK)
    (two_mk (s := g) (card_two hk cK xw xK hw.2.2)
      (card_two hk cC tg (fun h => (hC t h).2.2.2 rfl) (fun h => oC g h gE)) bX bF ?_ wg tg
      (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_self _ _))
    hw.1 (first_ni hw.2.1 (fun h => (hJ w h).2.2.2 rfl)) (first_ni hw.2.1 hw.2.2)
    ht.1 (first_ni ht.2.1 tJ) (first_ni ht.2.1 ht.2.2.1) hw.1 ht.1 ?_
    (mem_insert_self _ _) (fun h => yD (h ▸ zD)) yE
    (first_ni (fun h => yD (h ▸ ht.1)) (first_ni (fun h => yE (h ▸ gE)) (fun h => yD (hC y h).1)))
  · intro i
    constructor
    · rintro ⟨a, h⟩
      rcases mem_insert.mp h with h | h
      · exact absurd a (h ▸ ot)
      · exact (mem_insert.mp h).elim id (fun h => absurd a (oC i h))
    · intro h
      rw [h]
      exact ⟨gE, mem_insert_of_mem (mem_insert_self _ _)⟩
  · have hE : ∀ i ∈ insert x (insert w K), i = x ∨ i = y ∨ i ∈ insert z J ∨ i ∈ insert z K ∨
        i = w ∨ i = t := by
      intro i h
      rcases mem_insert.mp h with h | h
      · exact Or.inl h
      rcases mem_insert.mp h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_insert_of_mem h))))
    rintro i (h | h)
    · exact hE i h
    rcases mem_insert.mp h with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    rcases mem_insert.mp h with h | h
    · exact hE i (h ▸ gE)
    · exact Or.inr (Or.inr (Or.inl (sC h))))

inductive PauseN43 : Prop
  | go

/-- The red edge `{x, w} + K`. -/
theorem first_edge {x y z w : Fin N} {D G H K : Finset (Fin N)} (hk : 4 ≤ k) (zD : z ∈ D)
    (xD : x ∉ D) (yD : y ∉ D) (xy : x ≠ y) (hK : ∀ i ∈ K, i ∈ D ∧ i ≠ z)
    (hw : w ∈ D ∧ w ≠ z ∧ w ∉ K) (cK : K.card = k - 2)
    (rK : col (insert y (insert z K)) = true)
    (hG : ∀ i ∈ G, i ∈ D ∧ i ≠ z ∧ i ∉ K ∧ i ≠ w) (cG : 2 * k - 3 ≤ G.card)
    (sH : H ⊆ G) (cH : H.card = k - 2) (rH : col (insert x (insert z H)) = true)
    (no : ¬ Three3 col k x y D) (e : ¬ Start col k x y D) :
    col (insert x (insert w K)) = true := (by
  rw [← Bool.not_eq_false]
  intro bX
  rcases ell_one (col := col) (x := x) (p := x) (y := y) (z := z) (V := G) (K₁ := H)
    (K₂ := K) hk cG (fun h => xD (hG x h).1) (fun h => yD (hG y h).1)
    (fun h => (hG z h).2.1 rfl) (fun i hi => (hG i hi).2.2.1) cK (fun h => xD (hK x h).1)
    (fun h => (hK z h).2 rfl) (fun h => xD (h ▸ zD)) sH cH
    (Or.inl rH) rK with h | ⟨J, sJ, cJ, rJ, t, tG, tJ, g, hg, C, sC, cC, bF⟩
  · exact no (three_mono h (insert_subset zD (union_subset (fun i h => (hG i h).1)
      (fun i h => (hK i h).1))))
  · exact e (first_red hk zD xD yD xy hK hw cK rK (fun i h => hG i (sJ h)) cJ (or_self_iff.mp rJ)
      (hG t tG) tJ hg sC cC bX bF))

inductive PauseN44 : Prop
  | go

/-- All `(k-1)`-sets of `G` give red edges. -/
theorem first_full {x y z w b : Fin N} {D G H K : Finset (Fin N)} (hk : 4 ≤ k) (zD : z ∈ D)
    (xD : x ∉ D) (yD : y ∉ D) (xy : x ≠ y) (hK : ∀ i ∈ K, i ∈ D ∧ i ≠ z)
    (hw : w ∈ D ∧ w ≠ z ∧ w ∉ K) (cK : K.card = k - 2)
    (rK : col (insert y (insert z K)) = true) (bK : b ∈ K)
    (bE : col (insert y (insert z (insert w (K.erase b)))) = false)
    (hG : ∀ i ∈ G, i ∈ D ∧ i ≠ z ∧ i ∉ K ∧ i ≠ w)
    (sH : H ⊆ G) (cH : H.card = k - 2) (rH : col (insert x (insert z H)) = true)
    (e : ¬ Start col k x y D) : ∀ C ⊆ G, C.card = k - 1 →
      ∀ g ∈ insert y (insert z (K.erase b)), col (insert g C) = true := (by
  have big : ∀ J ⊆ G, J.card = k - 2 → col (insert x (insert z J)) = true →
      ∀ t ∈ G, t ∉ J → ∀ g ∈ insert y (insert z (K.erase b)), ∀ C ⊆ insert x J,
        C.card = k - 2 → col (insert t (insert g C)) = true := by
    intro J sJ cJ rJ t tG tJ g hg C sC cC
    rw [← Bool.not_eq_false]
    exact fun bF => e (first_big hk zD xD yD xy hK hw cK rK bK bE (fun i h => hG i (sJ h)) cJ rJ
      (hG t tG) tJ hg sC cC bF)
  have two : 1 ≤ k - 2 := by clear * - hk; omega
  have all := swap_closure (V := G) (K₀ := H) (j := k - 2)
    (P := fun J => col (insert x (insert z J)) = true) sH cH rH
    (by
      intro J sJ cJ rJ c cJ' t tG tJ
      have h := big J sJ cJ rJ t tG tJ z (mem_insert_of_mem (mem_insert_self _ _))
        (insert x (J.erase c)) (insert_subset_insert _ (erase_subset _ _))
        (card_swap two cJ cJ' (fun h => xD (hG x (sJ h)).1))
      rwa [insert_comm z x, insert_comm t x, insert_comm t z] at h)
  intro C sC cC g hg
  obtain ⟨t, tC⟩ := card_pos.mp (show 0 < C.card by clear * - cC hk; omega)
  have sJ : C.erase t ⊆ G := (erase_subset _ _).trans sC
  have cJ : (C.erase t).card = k - 2 := by rw [card_erase_of_mem tC, cC]; clear * -; omega
  have h := big _ sJ cJ (all _ sJ cJ) t (sC tC) (notMem_erase _ _) g hg (C.erase t)
    (subset_insert _ _) cJ
  rwa [insert_comm, insert_erase tC] at h)

inductive PauseN45 : Prop
  | go

/-- The last red path of three edges. -/
theorem first_three {x y z w b : Fin N} {D G K : Finset (Fin N)} (hk : 4 ≤ k)
    (hK : ∀ i ∈ K, i ∈ D ∧ i ≠ z) (hw : w ∈ D ∧ w ≠ z ∧ w ∉ K) (cK : K.card = k - 2) (bK : b ∈ K)
    (hG : ∀ i ∈ G, i ∈ D ∧ i ≠ z ∧ i ∉ K ∧ i ≠ w) (cG : 2 * k - 3 ≤ G.card)
    (ru : col (insert x (insert w K)) = true)
    (full : ∀ C ⊆ G, C.card = k - 1 → ∀ g ∈ insert y (insert z (K.erase b)),
      col (insert g C) = true) : Three3 col k x y D := (by
  obtain ⟨C, sC, C', sC', t, cC, cC', hCC⟩ := meet_once (V := G) (j := k - 1)
    (by clear * - hk; omega) (by clear * - hk cG; omega)
  obtain ⟨g, hg⟩ := card_pos.mp (show 0 < (K.erase b).card by
    rw [card_erase_of_mem bK, cK]; clear * - hk; omega)
  have gK := mem_of_mem_erase hg
  have gC : g ∉ C := fun h => (hG g (sC h)).2.2.1 gK
  have gC' : g ∉ C' := fun h => (hG g (sC' h)).2.2.1 gK
  have out : ∀ i ∈ insert w K, i ∉ G := fun i h h' =>
    first_ni (hG i h').2.2.2 (hG i h').2.2.1 h
  refine three_mk (s := g) (t := t) (A := insert w K) (M := insert g C) (B := C')
    (insert_subset hw.1 (fun i h => (hK i h).1))
    (insert_subset (hK g gK).1 (fun i h => (hG i (sC h)).1)) (fun i h => (hG i (sC' h)).1)
    (card_one hk cK hw.2.2) ?_ cC' (fun i => ⟨fun h => ?_, fun h => ?_⟩)
    (fun i => ⟨fun h => ?_, fun h => ?_⟩) (fun i h h' => out i h (sC' h')) ru
    (full C sC cC g (mem_insert_of_mem (mem_insert_of_mem hg)))
    (full C' sC' cC' y (mem_insert_self _ _))
  · rw [card_insert_of_notMem gC, cC]; clear * - hk; omega
  · exact (mem_insert.mp h.2).elim id (fun h' => absurd (sC h') (out i h.1))
  · rw [h]
    exact ⟨mem_insert_of_mem gK, mem_insert_self _ _⟩
  · exact (mem_insert.mp h.1).elim (fun e => absurd h.2 (e ▸ gC')) (fun h' => (hCC i).mp ⟨h', h.2⟩)
  · exact ((hCC i).mpr h).imp mem_insert_of_mem id)

inductive PauseN46 : Prop
  | go

theorem first_step {x y z : Fin N} {D A B : Finset (Fin N)} (hk : 4 ≤ k)
    (hD : 3 * k - 3 ≤ D.card) (xD : x ∉ D) (yD : y ∉ D) (xy : x ≠ y)
    (P : Pair col k x x y z D A B) (no : ¬ Three3 col k x y D) : Start col k x y D := (by
  obtain ⟨H, L, zD, hH, hL, cH, cL, dHL, rH, rL⟩ := pair_split hk P
  clear P
  by_contra e
  have rH : col (insert x (insert z H)) = true := or_self_iff.mp rH
  have cO : (D.erase z).card = D.card - 1 := card_erase_of_mem zD
  have sH : H ⊆ D.erase z := fun i hi => mem_erase.mpr ⟨(hH i hi).2, (hH i hi).1⟩
  have cV : (D.erase z \ H).card = D.card - 1 - (k - 2) := by
    rw [card_sdiff_of_subset sH, cO, cH]
  have hV : ∀ i ∈ D.erase z \ H, i ∈ D ∧ i ≠ z ∧ i ∉ H := fun i hi =>
    have h := mem_sdiff.mp hi
    have h' := mem_erase.mp h.1
    ⟨h'.2, h'.1, h.2⟩
  rcases boundary (col := col) (y := y) (z := z) (V := D.erase z \ H) (K₀ := L)
    (fun i hi => mem_sdiff.mpr ⟨mem_erase.mpr ⟨(hL i hi).2, (hL i hi).1⟩, fun h => dHL i h hi⟩)
    cL rL with all | ⟨K, sK, cK, rK, b, bK, w, wV, wK, bE⟩
  · exact e (first_free hk xD yD xy zD hH cH rH hV (by rw [cV]; clear * - hD hk; omega) all no)
  have hK : ∀ i ∈ K, i ∈ D ∧ i ≠ z := fun i h => ⟨(hV i (sK h)).1, (hV i (sK h)).2.1⟩
  have hw := hV w wV
  have hw' : w ∈ D ∧ w ≠ z ∧ w ∉ K := ⟨hw.1, hw.2.1, wK⟩
  have cG : 2 * k - 3 ≤ ((D.erase z \ K).erase w).card := by
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hw.2.1, hw.1⟩, wK⟩),
      card_sdiff_of_subset (fun i h => mem_erase.mpr ⟨(hK i h).2, (hK i h).1⟩), cO, cK]
    clear * - hD hk; omega
  have hG : ∀ i ∈ (D.erase z \ K).erase w, i ∈ D ∧ i ≠ z ∧ i ∉ K ∧ i ≠ w := fun i hi =>
    have h0 := mem_erase.mp hi
    have h := mem_sdiff.mp h0.2
    have h' := mem_erase.mp h.1
    ⟨h'.2, h'.1, h.2, h0.1⟩
  have sG : H ⊆ (D.erase z \ K).erase w := fun i hi => mem_erase.mpr
    ⟨fun h => hw.2.2 (h ▸ hi), mem_sdiff.mpr ⟨sH hi, fun h => (hV i (sK h)).2.2 hi⟩⟩
  exact no (first_three hk hK hw' cK bK hG cG
    (first_edge hk zD xD yD xy hK hw' cK rK hG cG sG cH rH no e)
    (first_full hk zD xD yD xy hK hw' cK rK bK bE hG sG cH rH e)))

inductive PauseN47 : Prop
  | go

theorem two_ins {a : Fin N} {K : Finset (Fin N)} (hk : 4 ≤ k) (h : a ∉ K) (c : K.card = k - 2) :
    (insert a K).card = k - 1 := (by
  rw [card_insert_of_notMem h, c]; omega)

inductive PauseN48 : Prop
  | go

theorem two_ins2 {a b : Fin N} {K : Finset (Fin N)} (hk : 4 ≤ k) (h : a ∉ insert b K) (h' : b ∉ K)
    (c : K.card = k - 2) : (insert a (insert b K)).card = k := (by
  rw [card_insert_of_notMem h, card_insert_of_notMem h', c]; omega)

inductive PauseN49 : Prop
  | go

theorem two_swap {a b : Fin N} {K : Finset (Fin N)} {j : ℕ} (h : a ∈ K) (h' : b ∉ K)
    (c : K.card = j) : (insert b (K.erase a)).card = j := (by
  have := card_pos.mpr ⟨a, h⟩
  rw [card_insert_of_notMem (fun m => h' (mem_of_mem_erase m)), card_erase_of_mem h]; omega)

inductive PauseN50 : Prop
  | go

theorem two_three_symm {x y : Fin N} {D : Finset (Fin N)} (h : Three3 col k x y D) :
    Three3 col k y x D := (by
  obtain ⟨A, M, B, s, t, sA, sM, sB, cA, cM, cB, i, j, d, rA, rM, rB⟩ := h
  exact ⟨B, M, A, t, s, sB, sM, sA, cB, cM, cA, by rw [inter_comm]; exact j,
    by rw [inter_comm]; exact i, d.symm, rB, rM, rA⟩)

inductive PauseN51 : Prop
  | go

theorem two_start_symm {x y : Fin N} {D : Finset (Fin N)} (h : Start2 col k x y D) :
    Start2 col k y x D := (by
  obtain ⟨A, B, E, F, z, w, w', q, a, ⟨sA, sB, cA, cB, i, rA, rB⟩, T, wD, wD', wn, wn', sub, card,
    qB, qz, qE, aA, az, aE⟩ := h
  exact ⟨B, A, E, F, z, w, w', a, q, ⟨sB, sA, cB, cA, by rw [inter_comm]; exact i, Or.inl rB,
    rA.elim id id⟩, T, wD, wD', by rwa [union_comm], by rwa [union_comm],
    by rw [insert_comm]; exact sub, by rw [union_comm B A, insert_comm]; exact card,
    aA, az, aE, qB, qz, qE⟩)

inductive PauseN52 : Prop
  | go

theorem two_start_mk {x y z w w' q a s : Fin N} {D A B E F : Finset (Fin N)}
    (sA : A ⊆ D) (sB : B ⊆ D) (cA : A.card = k - 1) (cB : B.card = k - 1) (i : A ∩ B = {z})
    (rA : col (insert x A) = true) (rB : col (insert y B) = true)
    (cE : E.card = k) (cF : F.card = k) (bE : col E = false) (bF : col F = false)
    (j : E ∩ F = {s}) (ws : w ≠ s) (ws' : w' ≠ s) (wE : w ∈ E) (wF : w' ∈ F)
    (wD : w ∈ D) (wD' : w' ∈ D) (wn : w ∉ A ∪ B) (wn' : w' ∉ A ∪ B)
    (sub : E ∪ F ⊆ insert x (insert y (insert w (insert w' (A ∪ B)))))
    (qB : q ∈ insert y B) (qz : q ≠ z) (qE : q ∉ E ∪ F)
    (aA : a ∈ insert x A) (az : a ≠ z) (aE : a ∉ E ∪ F) : Start2 col k x y D := (by
  refine ⟨A, B, E, F, z, w, w', q, a, ⟨sA, sB, cA, cB, i, Or.inl rA, rB⟩,
    ⟨cE, cF, bE, bF, ⟨s, j, ws, ws'⟩, wE, wF⟩, wD, wD', wn, wn', ?_, ?_, qB, qz, qE, aA, az, aE⟩
  · clear * - sub sA sB wD wD'
    intro i hi
    have h := sub hi
    have h1 := @sA i
    have h2 := @sB i
    simp only [mem_insert, mem_union] at h ⊢
    grind
  · refine (card_le_card (t := {w, w'}) ?_).trans card_le_two
    clear * - sub
    intro i hi
    have h := mem_sdiff.mp hi
    have h1 := sub h.1
    have h2 := h.2
    simp only [mem_insert, mem_union, mem_singleton] at h1 h2 ⊢
    grind)

inductive PauseN53 : Prop
  | go

theorem two_meet {x y z a b w v : Fin N} {D O K L : Finset (Fin N)} (hk : 4 ≤ k)
    (zD : z ∈ D) (OD : O ⊆ D) (zO : z ∉ O) (xD : x ∉ D) (yD : y ∉ D) (xy : x ≠ y)
    (sK : K ⊆ O) (sL : L ⊆ O) (cK : K.card = k - 2) (cL : L.card = k - 2) (dis : Disjoint K L)
    (rK : col (insert x (insert z K)) = true) (rL : col (insert y (insert z L)) = true)
    (aK : a ∈ K) (bL : b ∈ L) (wO : w ∈ O) (vO : v ∈ O) (wK : w ∉ K) (wL : w ∉ L)
    (vK : v ∉ K) (vL : v ∉ L) (wv : w ≠ v)
    (bK : col (insert x (insert z (insert w (K.erase a)))) = false)
    (bL' : col (insert y (insert z (insert v (L.erase b)))) = false) : Start2 col k x y D := (by
  have h1 := fun i (h : i ∈ K) => sK h
  have h2 := fun i (h : i ∈ L) => sL h
  have h3 := fun i (h : i ∈ O) => OD h
  have h4 := fun i (h : i ∈ K) => disjoint_left.mp dis h
  have c1 := two_swap aK wK cK
  have c2 := two_swap bL vL cL
  refine two_start_mk (A := insert z K) (B := insert z L) (z := z) (s := z) (w := w) (w' := v)
    (q := b) (a := a) ?_ ?_ (two_ins hk ?_ cK) (two_ins hk ?_ cL) ?_ rK rL
    (two_ins2 hk ?_ ?_ c1) (two_ins2 hk ?_ ?_ c2) bK bL' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
  all_goals
    clear * - h1 h2 h3 h4 zD zO xD yD xy aK bL wO vO wK wL vK vL wv
    first
    | (ext i; simp only [mem_inter, mem_insert, mem_erase, mem_singleton]; grind)
    | (intro i hi; simp only [mem_union, mem_insert, mem_erase] at hi ⊢; grind)
    | (simp only [mem_union, mem_insert, mem_erase]; grind)
    | grind)

inductive PauseN54 : Prop
  | go

theorem two_side {x y z a w : Fin N} {D O K L : Finset (Fin N)} (hk : 4 ≤ k)
    (zD : z ∈ D) (OD : O ⊆ D) (zO : z ∉ O) (cO : 3 * k - 3 ≤ O.card)
    (xD : x ∉ D) (yD : y ∉ D) (xy : x ≠ y)
    (sK : K ⊆ O) (sL : L ⊆ O) (cK : K.card = k - 2) (cL : L.card = k - 2) (dis : Disjoint K L)
    (rK : col (insert x (insert z K)) = true) (rL : col (insert y (insert z L)) = true)
    (aK : a ∈ K) (wO : w ∈ O) (wK : w ∉ K) (wL : w ∉ L)
    (bK : col (insert x (insert z (insert w (K.erase a)))) = false)
    (no : ¬ Three3 col k x y D) : Start2 col k x y D := (by
  by_contra S
  obtain ⟨V, hV⟩ : ∃ V, V = (O \ K).erase w := ⟨_, rfl⟩
  have cV : 2 * k - 2 ≤ V.card := by
    rw [hV, card_erase_of_mem (mem_sdiff.mpr ⟨wO, wK⟩), card_sdiff_of_subset sK, cK]; omega
  have Vm : ∀ i ∈ V, i ∈ O ∧ i ∉ K ∧ i ≠ w := by
    intro i hi
    rw [hV] at hi
    have := mem_erase.mp hi
    have := mem_sdiff.mp this.2
    grind
  have Vi : L ⊆ V := by
    intro i hi
    rw [hV]
    exact mem_erase.mpr ⟨fun e => wL (e ▸ hi),
      mem_sdiff.mpr ⟨sL hi, fun m => disjoint_left.mp dis m hi⟩⟩
  clear hV
  have VO : V ⊆ O := fun i hi => (Vm i hi).1
  have h1 := fun i (h : i ∈ K) => sK h
  have h3 := fun i (h : i ∈ O) => OD h
  have c1 := two_swap aK wK cK
  have all : ∀ M ⊆ V, M.card = k - 2 → col (insert y (insert z M)) = true := by
    refine swap_closure (fun M => col (insert y (insert z M)) = true) Vi cL rL ?_
    intro M sM cM pM b bM v vV vM
    by_contra h
    refine S (two_meet hk zD OD zO xD yD xy sK (sM.trans VO) cK cM ?_ rK pM aK bM wO (VO vV) wK
      (fun m => (Vm w (sM m)).2.2 rfl) (Vm v vV).2.1 vM (Vm v vV).2.2.symm bK
      (Bool.eq_false_of_not_eq_true h))
    exact disjoint_left.mpr fun i hi m => (Vm i (sM m)).2.1 hi
  have full : ∀ g ∈ insert x (insert z (K.erase a)), ∀ C ⊆ V, C.card = k - 1 →
      col (insert g C) = true := by
    intro g hg C sC cC
    by_contra h
    obtain ⟨u, uC⟩ := card_pos.mp (show 0 < C.card by omega)
    have cC' : (C.erase u).card = k - 2 := by rw [card_erase_of_mem uC]; omega
    have h2 := fun i (h : i ∈ C) => Vm i (sC h)
    simp only [mem_insert, mem_erase] at hg
    have gC : g ∉ C := by
      clear * - h1 h2 h3 hg xD zO
      grind
    have r := all _ ((erase_subset u C).trans sC) cC'
    refine S (two_start_mk (A := insert z K) (B := insert z (C.erase u)) (z := z) (s := g) (w := w)
      (w' := u) (q := y) (a := a) ?_ ?_ (two_ins hk ?_ cK) (two_ins hk ?_ cC') ?_ rK r
      (two_ins2 hk ?_ ?_ c1) (by rw [card_insert_of_notMem gC, cC]; omega) bK
      (Bool.eq_false_of_not_eq_true h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals
      clear * - h1 h2 h3 hg gC zD zO xD yD xy aK uC wO wK
      first
      | (ext i; simp only [mem_inter, mem_insert, mem_erase, mem_singleton]; grind)
      | (intro i hi; simp only [mem_union, mem_insert, mem_erase] at hi ⊢; grind)
      | (simp only [mem_union, mem_insert, mem_erase]; grind)
      | grind
  have pair : ∀ B ⊆ V, ∀ C ⊆ V, B.card = k - 1 → C.card = k - 1 → Disjoint B C →
      col (insert y B) = true ∨ col (insert y C) = true := by
    intro B sB C sC cB cC d
    by_contra h
    obtain ⟨e1, e2⟩ := not_or.mp h
    obtain ⟨u, uB⟩ := card_pos.mp (show 0 < B.card by omega)
    obtain ⟨v, vC⟩ := card_pos.mp (show 0 < C.card by omega)
    have cB' : (B.erase u).card = k - 2 := by rw [card_erase_of_mem uB]; omega
    have cC' : (C.erase v).card = k - 2 := by rw [card_erase_of_mem vC]; omega
    obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (C.erase v).card by omega)
    have cc := mem_erase.mp hc
    have h2 := fun i (h : i ∈ B) => Vm i (sB h)
    have h4 := fun i (h : i ∈ C) => Vm i (sC h)
    have h5 := fun i (h : i ∈ B) => disjoint_left.mp d h
    have cu : c ∉ B.erase u := fun m => h5 c (mem_of_mem_erase m) cc.2
    have r := all _ ((erase_subset v C).trans sC) cC'
    have r' := full x (mem_insert_self _ _) (insert c (B.erase u))
      (insert_subset (sC cc.2) ((erase_subset u B).trans sB)) (two_ins hk cu cB')
    have yB : y ∉ B := fun m => yD (OD (h2 y m).1)
    have yC : y ∉ C := fun m => yD (OD (h4 y m).1)
    refine S (two_start_mk (A := insert c (B.erase u)) (B := insert z (C.erase v)) (z := c) (s := y)
      (w := u) (w' := v) (q := z) (a := x) (E := insert y B) (F := insert y C)
      ?_ ?_ (two_ins hk cu cB') (two_ins hk ?_ cC') ?_ r' r
      (by rw [card_insert_of_notMem yB, cB]; omega) (by rw [card_insert_of_notMem yC, cC]; omega)
      (Bool.eq_false_of_not_eq_true e1) (Bool.eq_false_of_not_eq_true e2)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals
      clear * - h2 h3 h4 h5 zD zO xD yD xy yB yC uB vC cc
      first
      | (ext i; simp only [mem_inter, mem_insert, mem_erase, mem_singleton]; grind)
      | (intro i hi; simp only [mem_union, mem_insert, mem_erase] at hi ⊢; grind)
      | (simp only [mem_union, mem_insert, mem_erase]; grind)
      | grind
  obtain ⟨R, sR, cR, rR⟩ : ∃ R ⊆ V, R.card = k - 1 ∧ col (insert y R) = true := by
    obtain ⟨B, sB, cB⟩ := exists_subset_card_eq (show k - 1 ≤ V.card by omega)
    obtain ⟨C, sC, cC⟩ := exists_subset_card_eq (show k - 1 ≤ (V \ B).card by
      rw [card_sdiff_of_subset sB, cB]; omega)
    rcases pair B sB C (sC.trans sdiff_subset) cB cC
      (disjoint_left.mpr fun i hi m => (mem_sdiff.mp (sC m)).2 hi) with h | h
    · exact ⟨B, sB, cB, h⟩
    · exact ⟨C, sC.trans sdiff_subset, cC, h⟩
  obtain ⟨t, tR⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨C, sC, cC⟩ := exists_subset_card_eq (show k - 2 ≤ (V \ R).card by
    rw [card_sdiff_of_subset sR, cR]; omega)
  have h2 := fun i (h : i ∈ C) => mem_sdiff.mp (sC h)
  have tC : t ∉ C := fun m => (h2 t m).2 tR
  have r := full z (by simp) (insert t C) (insert_subset (sR tR) (sC.trans sdiff_subset))
    (two_ins hk tC cC)
  have h5 := fun i (h : i ∈ R) => Vm i (sR h)
  refine no ⟨insert z K, insert z (insert t C), R, z, t, ?_, ?_, ?_, two_ins hk ?_ cK,
    two_ins2 hk ?_ tC cC, cR, ?_, ?_, disjoint_left.mpr ?_, rK, r, rR⟩
  all_goals
    clear * - h1 h2 h3 h5 Vm zD zO tR tC
    first
    | (ext i; simp only [mem_inter, mem_insert, mem_singleton]; grind)
    | (intro i hi; simp only [mem_insert] at hi ⊢; grind)
    | (simp only [mem_insert]; grind)
    | grind)

inductive PauseN55 : Prop
  | go

theorem two_all {x y z : Fin N} {D O K L : Finset (Fin N)} (hk : 4 ≤ k)
    (zD : z ∈ D) (OD : O ⊆ D) (zO : z ∉ O) (cO : 3 * k - 3 ≤ O.card)
    (xD : x ∉ D) (yD : y ∉ D) (xy : x ≠ y)
    (sK : K ⊆ O) (sL : L ⊆ O) (cK : K.card = k - 2) (cL : L.card = k - 2) (dis : Disjoint K L)
    (rK : col (insert x (insert z K)) = true) (rL : col (insert y (insert z L)) = true)
    (no : ¬ Three3 col k x y D) (S : ¬ Start2 col k x y D) :
    ∀ M ⊆ O, M.card = k - 2 → col (insert x (insert z M)) = true := (by
  have key := swap_closure (V := O) (K₀ := K) (j := k - 2)
    (fun M => col (insert x (insert z M)) = true ∧ ∃ L ⊆ O, L.card = k - 2 ∧ Disjoint M L ∧
      col (insert y (insert z L)) = true) sK cK ⟨rK, L, sL, cL, dis, rL⟩ ?_
  · exact fun M sM cM => (key M sM cM).1
  rintro M sM cM ⟨rM, L, sL, cL, d, rL⟩ a aM w wO wM
  obtain ⟨L', sL', cL', d', rL', wL'⟩ : ∃ L' ⊆ O, L'.card = k - 2 ∧ Disjoint M L' ∧
      col (insert y (insert z L')) = true ∧ w ∉ L' := by
    by_cases wL : w ∈ L
    · obtain ⟨e, he⟩ := card_pos.mp (show 0 < (O \ (M ∪ L)).card by
        have := card_union_le M L
        rw [card_sdiff_of_subset (union_subset sM sL)]; omega)
      obtain ⟨eO, eU⟩ := mem_sdiff.mp he
      obtain ⟨eM, eL⟩ := not_or.mp (fun h => eU (mem_union.mpr h))
      refine ⟨insert e (L.erase w), insert_subset eO ((erase_subset _ _).trans sL),
        two_swap wL eL cL, ?_, ?_, ?_⟩
      · refine disjoint_left.mpr fun i hi m => ?_
        rcases mem_insert.mp m with h | h
        · exact eM (h ▸ hi)
        · exact disjoint_left.mp d hi (mem_of_mem_erase h)
      · by_contra h
        exact S (two_start_symm (two_side hk zD OD zO cO yD xD xy.symm sL sM cL cM d.symm rL rM
          wL eO eL eM (Bool.eq_false_of_not_eq_true h) (fun t => no (two_three_symm t))))
      · intro m
        rcases mem_insert.mp m with h | h
        · exact eL (h ▸ wL)
        · exact (mem_erase.mp h).1 rfl
    · exact ⟨L, sL, cL, d, rL, wL⟩
  refine ⟨?_, L', sL', cL', ?_, rL'⟩
  · by_contra h
    exact S (two_side hk zD OD zO cO xD yD xy sM sL' cM cL' d' rM rL' aM wO wM wL'
      (Bool.eq_false_of_not_eq_true h) no)
  · refine disjoint_left.mpr fun i hi m => ?_
    rcases mem_insert.mp hi with h | h
    · exact wL' (h ▸ m)
    · exact disjoint_left.mp d' (mem_of_mem_erase h) m)

inductive PauseN56 : Prop
  | go

theorem both_spares {x y z : Fin N} {D A B : Finset (Fin N)} (hk : 4 ≤ k)
    (hD : 3 * k - 2 ≤ D.card) (xD : x ∉ D) (yD : y ∉ D) (xy : x ≠ y)
    (P : Pair col k x x y z D A B) (no : ¬ Three3 col k x y D) :
    Start2 col k x y D ∨ ∀ C ⊆ D, z ∉ C → C.card = k - 1 → col (insert z C) = true := (by
  obtain ⟨sA, sB, cA, cB, i, rA, rB⟩ := P
  obtain ⟨zA, zB⟩ := mem_inter.mp (show z ∈ A ∩ B by rw [i]; exact mem_singleton_self z)
  have rA := rA.elim id id
  have zD := sA zA
  by_contra bad
  obtain ⟨S, st⟩ := not_or.mp bad
  simp only [not_forall] at st
  obtain ⟨A0, sA0, zA0, cA0, bA0⟩ := st
  obtain ⟨O, hO⟩ : ∃ O, O = D.erase z := ⟨_, rfl⟩
  have OD : O ⊆ D := by rw [hO]; exact erase_subset _ _
  have zO : z ∉ O := by rw [hO]; exact notMem_erase _ _
  have cO : 3 * k - 3 ≤ O.card := by rw [hO, card_erase_of_mem zD]; omega
  have sK : A.erase z ⊆ O := by rw [hO]; exact erase_subset_erase _ sA
  have sL : B.erase z ⊆ O := by rw [hO]; exact erase_subset_erase _ sB
  have s0 : A0 ⊆ O := by rw [hO]; exact subset_erase.mpr ⟨sA0, zA0⟩
  clear hO
  have cK : (A.erase z).card = k - 2 := by rw [card_erase_of_mem zA]; omega
  have cL : (B.erase z).card = k - 2 := by rw [card_erase_of_mem zB]; omega
  have dis : Disjoint (A.erase z) (B.erase z) := by
    refine disjoint_left.mpr fun t h h' => ?_
    have := mem_inter.mpr ⟨mem_of_mem_erase h, mem_of_mem_erase h'⟩
    rw [i, mem_singleton] at this
    exact (mem_erase.mp h).1 this
  rw [← insert_erase zA] at rA
  rw [← insert_erase zB] at rB
  have fx := two_all hk zD OD zO cO xD yD xy sK sL cK cL dis rA rB no S
  have fy := two_all hk zD OD zO cO yD xD xy.symm sL sK cL cK dis.symm rB rA
    (fun t => no (two_three_symm t)) (fun t => S (two_start_symm t))
  clear rA rB dis cK cL sK sL i zA zB cA cB sA sB sA0
  have bA := Bool.eq_false_of_not_eq_true bA0
  have cR : 2 * k - 2 ≤ (O \ A0).card := by rw [card_sdiff_of_subset s0]; omega
  have h0 := fun i (h : i ∈ A0) => s0 h
  have h3 := fun i (h : i ∈ O) => OD h
  have c0 : (insert z A0).card = k := by rw [card_insert_of_notMem zA0]; omega
  have one : ∀ C ⊆ O \ A0, C.card = k - 2 → ∀ g ∈ A0, col (insert x (insert g C)) = true := by
    intro C sC cC g gA
    by_contra h
    obtain ⟨u, uC⟩ := card_pos.mp (show 0 < C.card by omega)
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (A0.erase g).card by rw [card_erase_of_mem gA]; omega)
    obtain ⟨e, he⟩ := card_pos.mp (show 0 < ((O \ A0) \ C).card by
      rw [card_sdiff_of_subset sC]; omega)
    have hw := mem_erase.mp hw
    have he := mem_sdiff.mp he
    have he' := mem_sdiff.mp he.1
    have h2 := fun i (h : i ∈ C) => mem_sdiff.mp (sC h)
    have cw : (A0.erase w).card = k - 2 := by rw [card_erase_of_mem hw.2]; omega
    have cu := two_swap uC he.2 cC
    have r1 := fx (insert e (C.erase u)) (insert_subset he'.1
      ((erase_subset _ _).trans (sC.trans sdiff_subset))) cu
    have r2 := fy (A0.erase w) ((erase_subset _ _).trans s0) cw
    refine S (two_start_mk (A := insert z (insert e (C.erase u))) (B := insert z (A0.erase w)) (z := z)
      (s := g) (w := w) (w' := u) (q := y) (a := e) (E := insert z A0) (F := insert x (insert g C))
      ?_ ?_ (two_ins hk ?_ cu) (two_ins hk ?_ cw) ?_ r1 r2 c0 (two_ins2 hk ?_ ?_ cC) bA
      (Bool.eq_false_of_not_eq_true h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals
      clear * - h0 h2 h3 zD zO xD yD xy zA0 gA uC hw he he'
      first
      | (ext i; simp only [mem_inter, mem_insert, mem_erase, mem_singleton]; grind)
      | (intro i hi; simp only [mem_union, mem_insert, mem_erase] at hi ⊢; grind)
      | (simp only [mem_union, mem_insert, mem_erase]; grind)
      | grind
  have two : ∀ C ⊆ O \ A0, C.card = k - 1 → col (insert z C) = true := by
    intro C sC cC
    by_contra h
    obtain ⟨u, uC⟩ := card_pos.mp (show 0 < C.card by omega)
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < A0.card by omega)
    have h2 := fun i (h : i ∈ C) => mem_sdiff.mp (sC h)
    have cw : (A0.erase w).card = k - 2 := by rw [card_erase_of_mem hw]; omega
    have cu : (C.erase u).card = k - 2 := by rw [card_erase_of_mem uC]; omega
    have r1 := fx (A0.erase w) ((erase_subset _ _).trans s0) cw
    have r2 := fy (C.erase u) ((erase_subset _ _).trans (sC.trans sdiff_subset)) cu
    have zC : z ∉ C := fun m => zO (h2 z m).1
    refine S (two_start_mk (A := insert z (A0.erase w)) (B := insert z (C.erase u)) (z := z)
      (s := z) (w := w) (w' := u) (q := y) (a := x) (E := insert z A0) (F := insert z C)
      ?_ ?_ (two_ins hk ?_ cw) (two_ins hk ?_ cu) ?_ r1 r2 c0
      (by rw [card_insert_of_notMem zC]; omega) bA
      (Bool.eq_false_of_not_eq_true h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals
      clear * - h0 h2 h3 zD zO xD yD xy zA0 zC uC hw
      first
      | (ext i; simp only [mem_inter, mem_insert, mem_erase, mem_singleton]; grind)
      | (intro i hi; simp only [mem_union, mem_insert, mem_erase] at hi ⊢; grind)
      | (simp only [mem_union, mem_insert, mem_erase]; grind)
      | grind
  obtain ⟨C, sC, cC⟩ := exists_subset_card_eq (show k - 1 ≤ (O \ A0).card by omega)
  obtain ⟨t, tC⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨C', sC', cC'⟩ := exists_subset_card_eq (show k - 3 ≤ ((O \ A0) \ C).card by
    rw [card_sdiff_of_subset sC]; omega)
  obtain ⟨g, gA⟩ := card_pos.mp (show 0 < A0.card by omega)
  have h2 := fun i (h : i ∈ C) => mem_sdiff.mp (sC h)
  have h4 := fun i (h : i ∈ C') => mem_sdiff.mp (sC' h)
  have h5 := fun i (h : i ∈ C') => mem_sdiff.mp (h4 i h).1
  have tC' : t ∉ C' := fun m => (h4 t m).2 tC
  have ct : (insert t C').card = k - 2 := by rw [card_insert_of_notMem tC']; omega
  have cg : (A0.erase g).card = k - 2 := by rw [card_erase_of_mem gA]; omega
  have r1 := one (insert t C') (insert_subset (sC tC) (sC'.trans sdiff_subset)) ct g gA
  have r2 := two C sC cC
  have r3 := fy (A0.erase g) ((erase_subset _ _).trans s0) cg
  refine no ⟨insert g (insert t C'), insert z C, insert z (A0.erase g), t, z, ?_, ?_, ?_,
    two_ins hk ?_ ct, by rw [card_insert_of_notMem (fun m => zO (h2 z m).1)]; omega,
    two_ins hk ?_ cg, ?_, ?_, disjoint_left.mpr ?_, r1, r2, r3⟩
  all_goals
    clear * - h0 h2 h3 h4 h5 zD zO zA0 tC tC' gA
    first
    | (ext i; simp only [mem_inter, mem_insert, mem_erase, mem_singleton]; grind)
    | (intro i hi; simp only [mem_insert, mem_erase] at hi ⊢; grind)
    | (simp only [mem_insert, mem_erase]; grind)
    | grind)

inductive PauseN57 : Prop
  | go

theorem two_three_cycle {x y : Fin N} {R : Finset (Fin N)} (hk : 4 ≤ k) (hn : 4 ≤ n)
    (P : LPath col true k (n - 1 - 2) y x R) (h : Three3 col k x y Rᶜ) :
    HasCycle N k n col true := (by
  obtain ⟨A, M, B, s, t, sA, sM, sB, cA, cM, cB, i, j, d, rA, rM, rB⟩ := h
  have xR := P.right_mem
  have yR := P.left_mem
  have yx := P.ne (by omega) (by omega)
  have h1 := fun i (h : i ∈ A) => mem_compl.mp (sA h)
  have h2 := fun i (h : i ∈ M) => mem_compl.mp (sM h)
  have h3 := fun i (h : i ∈ B) => mem_compl.mp (sB h)
  have h4 := fun i (h : i ∈ A) => disjoint_left.mp d h
  have hs := mem_inter.mp (show s ∈ A ∩ M by rw [i]; exact mem_singleton_self s)
  have ht := mem_inter.mp (show t ∈ M ∩ B by rw [j]; exact mem_singleton_self t)
  have p1 : LPath col true k 1 x s (insert x A) :=
    LPath.single (by rw [card_insert_of_notMem (fun m => h1 x m xR)]; omega)
      (mem_insert_self _ _) (mem_insert_of_mem hs.1) (by rintro rfl; exact h1 _ hs.1 xR) rA
  have p2 : LPath col true k 1 s t M :=
    LPath.single cM hs.2 ht.1 (by rintro rfl; exact h4 _ hs.1 ht.2) rM
  have p3 : LPath col true k 1 t y (insert y B) :=
    LPath.single (by rw [card_insert_of_notMem (fun m => h3 y m yR)]; omega)
      (mem_insert_of_mem ht.2) (mem_insert_self _ _) (by rintro rfl; exact h3 _ ht.2 yR) rB
  have q := (p1.trans p2 (by
    clear * - i h2 xR
    ext v
    have := Finset.ext_iff.mp i v
    simp only [mem_inter, mem_insert, mem_singleton] at this ⊢
    grind)).trans p3 (by
    clear * - j h1 h2 h3 h4 xR yR yx
    ext v
    have := Finset.ext_iff.mp j v
    simp only [mem_inter, mem_union, mem_insert, mem_singleton] at this ⊢
    grind)
  have := q.close (by omega) (by omega) (by omega) P (by
    clear * - h1 h2 h3 xR yR
    ext v
    simp only [mem_inter, mem_union, mem_insert, mem_singleton]
    grind)
  rwa [show 1 + 1 + 1 + (n - 1 - 2) = n by omega] at this)

inductive PauseN58 : Prop
  | go

theorem two_state {x y z w w' q a : Fin N} {R A B E F : Finset (Fin N)} (hk : 4 ≤ k) (hn : 4 ≤ n)
    (P : LPath col true k (n - 1 - 2) y x R) (C : Pair col k x x y z Rᶜ A B)
    (T : Two col k w w' E F) (wD : w ∈ Rᶜ) (wD' : w' ∈ Rᶜ) (wn : w ∉ A ∪ B) (wn' : w' ∉ A ∪ B)
    (sub : E ∪ F ⊆ insert x (insert y Rᶜ))
    (c : ((E ∪ F) \ insert x (insert y (A ∪ B))).card ≤ 2)
    (qB : q ∈ insert y B) (qz : q ≠ z) (qE : q ∉ E ∪ F)
    (aA : a ∈ insert x A) (az : a ≠ z) (aE : n = m → a ∉ E ∪ F) : State col k n m 2 := (by
  obtain ⟨sA, sB, cA, cB, i, rA, rB⟩ := C
  have rA := rA.elim id id
  obtain ⟨cE, cF, bE, bF, ⟨s, j, ws, ws'⟩, wE, wF⟩ := T
  have xR := P.right_mem
  have yR := P.left_mem
  have yx := P.ne (by omega) (by omega)
  have h1 := fun i (h : i ∈ A) => mem_compl.mp (sA h)
  have h2 := fun i (h : i ∈ B) => mem_compl.mp (sB h)
  obtain ⟨zA, zB⟩ := mem_inter.mp (show z ∈ A ∩ B by rw [i]; exact mem_singleton_self z)
  obtain ⟨sE, sF⟩ := mem_inter.mp (show s ∈ E ∩ F by rw [j]; exact mem_singleton_self s)
  have eA : (insert x A).card = k := by
    rw [card_insert_of_notMem (fun m => h1 x m xR)]; omega
  have eB : (insert y B).card = k := by
    rw [card_insert_of_notMem (fun m => h2 y m yR)]; omega
  have i' : insert x A ∩ insert y B = {z} := by
    clear * - i h1 h2 xR yR yx
    ext v
    have := Finset.ext_iff.mp i v
    simp only [mem_inter, mem_insert, mem_singleton] at this ⊢
    grind
  have go : ∀ u ∈ insert x A, u ≠ z → ∀ v ∈ insert y B, v ≠ z →
      LPath col true k 2 u v (insert x A ∪ insert y B) := by
    intro u hu uz v hv vz
    exact (LPath.single eA hu (mem_insert_of_mem zA) uz rA).trans
      (LPath.single eB (mem_insert_of_mem zB) hv vz.symm rB) i'
  have T' : LPath col false k 2 w w' (E ∪ F) :=
    (LPath.single cE wE sE ws bE).trans (LPath.single cF sF wF ws'.symm bF) j
  have xz : x ≠ z := by rintro rfl; exact h1 _ zA xR
  have yz : y ≠ z := by rintro rfl; exact h1 _ zA yR
  have xm := mem_insert_self x A
  have ym := mem_insert_self y B
  have wR := mem_compl.mp wD
  have wR' := mem_compl.mp wD'
  have h3 : ∀ i ∈ E ∪ F, i = x ∨ i = y ∨ i ∉ R := by
    intro i hi
    have := sub hi
    simpa only [mem_insert, mem_compl] using this
  refine ⟨a, x, q, y, w, w', insert x A ∪ insert y B, R, E ∪ F, go a aA az q qB qz,
    go a aA az y ym yz, go x xm xz q qB qz, go x xm xz y ym yz, P, ?_, T', ?_, ?_, ?_, qE, aE,
    (card_le_card ?_).trans (c.trans (by norm_num))⟩
  · clear * - h1 h2 xR yR
    ext v
    simp only [mem_inter, mem_union, mem_insert, mem_singleton]
    grind
  · clear * - wR wn xR yR
    simp only [mem_union, mem_insert] at wn ⊢
    grind
  · clear * - wR' wn' xR yR
    simp only [mem_union, mem_insert] at wn' ⊢
    grind
  · clear * - h3
    intro v hv
    have := mem_inter.mp hv
    have := h3 v this.1
    simp only [mem_insert, mem_singleton]
    grind
  · refine sdiff_subset_sdiff subset_rfl ?_
    clear * -
    intro v hv
    simp only [mem_union, mem_insert] at hv ⊢
    grind)

inductive PauseN59 : Prop
  | go

theorem two_compl {l j : ℕ} {b : Bool} {x y : Fin N} {R : Finset (Fin N)}
    (hN : N = (k - 1) * n + (m - 1) / 2) (P : LPath col b k l x y R) (h : l + j = n) :
    Rᶜ.card + 1 = j * (k - 1) + (m - 1) / 2 := (by
  have h1 := card_compl_add_card R
  rw [P.card, Fintype.card_fin] at h1
  have h2 : (k - 1) * n = l * (k - 1) + j * (k - 1) := by rw [← h]; ring
  omega)

inductive PauseN60 : Prop
  | go

theorem two_pair {x y z : Fin N} {R S T : Finset (Fin N)} (hk : 4 ≤ k)
    (P1 : LPath col true k 1 x z S) (P2 : LPath col true k 1 z y T)
    (i : S ∩ T = {z}) (j : (S ∪ T) ∩ R = {x, y}) :
    Pair col k x x y z Rᶜ (S.erase x) (T.erase y) := (by
  have xz := P1.ne (by omega) le_rfl
  have zy := P2.ne (by omega) le_rfl
  have xS := P1.left_mem
  have yT := P2.right_mem
  obtain ⟨cS, rS⟩ := P1.edge (by omega)
  obtain ⟨cT, rT⟩ := P2.edge (by omega)
  have h1 : ∀ v, v ∈ S ∧ v ∈ T ↔ v = z := by
    intro v
    simpa only [mem_inter, mem_singleton] using Finset.ext_iff.mp i v
  have h2 : ∀ v, (v ∈ S ∨ v ∈ T) ∧ v ∈ R ↔ v = x ∨ v = y := by
    intro v
    simpa only [mem_inter, mem_union, mem_insert, mem_singleton] using Finset.ext_iff.mp j v
  refine ⟨?_, ?_, by rw [card_erase_of_mem xS, cS], by rw [card_erase_of_mem yT, cT], ?_,
    Or.inl (by rwa [insert_erase xS]), by rwa [insert_erase yT]⟩
  · clear * - h1 h2 xS yT xz zy
    intro v hv
    have := h1 v
    have := h1 y
    have := h2 v
    simp only [mem_erase, mem_compl] at hv ⊢
    grind
  · clear * - h1 h2 xS yT xz zy
    intro v hv
    have := h1 v
    have := h1 x
    have := h2 v
    simp only [mem_erase, mem_compl] at hv ⊢
    grind
  · clear * - h1 xz zy
    ext v
    have := h1 v
    simp only [mem_erase, mem_inter, mem_singleton]
    grind)

inductive PauseN61 : Prop
  | go

theorem two_turn {x y z : Fin N} {R S T : Finset (Fin N)} (hk : 4 ≤ k)
    (hN : N = (k - 1) * n + (m - 1) / 2) (hn : 4 ≤ n) (hm : 5 ≤ m)
    (P1 : LPath col true k 1 x z S) (P2 : LPath col true k 1 z y T)
    (P : LPath col true k (n - 1 - 2) y x R) (i : S ∩ T = {z}) (j : (S ∪ T) ∩ R = {x, y})
    (nr : ¬ HasCycle N k n col true) :
    State col k n m 2 ∨ ∀ C ⊆ Rᶜ, z ∉ C → C.card = k - 1 → col (insert z C) = true := (by
  have c := two_compl hN P (j := 3) (by omega)
  rcases both_spares (D := Rᶜ) hk (by omega) (fun h => mem_compl.mp h P.right_mem)
    (fun h => mem_compl.mp h P.left_mem) (P.ne (by omega) (by omega)).symm
    (two_pair hk P1 P2 i j) (fun h => nr (two_three_cycle hk hn P h)) with h | h
  · obtain ⟨A, B, E, F, z', w, w', q, a, C, T', wD, wD', wn, wn', sub, card, qB, qz, qE, aA, az,
      aE⟩ := h
    exact Or.inl (two_state hk hn P C T' wD wD' wn wn' sub card qB qz qE aA az (fun _ => aE))
  · exact Or.inr h)

inductive PauseN62 : Prop
  | go

theorem base_even (hk : 4 ≤ k) (hN : N = (k - 1) * n + (m - 1) / 2) (hn : 5 ≤ n) (hm : 3 ≤ m)
    (hmn : m ≤ n) (even : m % 2 = 0) (h : HasCycle N k (n - 1) col true)
    (nr : ¬ HasCycle N k n col true) : State col k n m 2 := (by
  obtain ⟨x, y, S, R, PS, P, i0⟩ := cycle_split (k := k) (l := 2) (r := n - 1 - 2) (by omega)
    (by omega) (by omega) (show HasCycle N k (2 + (n - 1 - 2)) col true by
      rwa [show 2 + (n - 1 - 2) = n - 1 by omega])
  obtain ⟨z, S1, S2, P1, P2, i, rfl⟩ := LPath.split (l := 1) (r := 1) PS
  by_cases e : n = m
  · rcases two_turn hk hN (by omega) (by omega) P1 P2 P i i0 nr with h | star1
    · exact h
    have P' := P
    rw [show n - 1 - 2 = 1 + (n - 4) by omega] at P'
    obtain ⟨y', S3, R', P3, PR, i3, rfl⟩ := P'.split
    have xz := P1.ne (by omega) le_rfl
    have zy := P2.ne (by omega) le_rfl
    have yy := P3.ne (by omega) le_rfl
    have yx := PR.ne (by omega) (by omega)
    have xy := P.ne (by omega) (by omega)
    have m1 := P1.left_mem
    have m2 := P1.right_mem
    have m3 := P2.left_mem
    have m4 := P2.right_mem
    have m5 := P3.left_mem
    have m6 := P3.right_mem
    have m7 := PR.left_mem
    have m8 := PR.right_mem
    have h1 : ∀ v, v ∈ S1 ∧ v ∈ S2 ↔ v = z := by
      intro v
      simpa only [mem_inter, mem_singleton] using Finset.ext_iff.mp i v
    have h2 : ∀ v, (v ∈ S1 ∨ v ∈ S2) ∧ (v ∈ S3 ∨ v ∈ R') ↔ v = x ∨ v = y := by
      intro v
      simpa only [mem_inter, mem_union, mem_insert, mem_singleton] using Finset.ext_iff.mp i0 v
    have h3 : ∀ v, v ∈ S3 ∧ v ∈ R' ↔ v = y' := by
      intro v
      simpa only [mem_inter, mem_singleton] using Finset.ext_iff.mp i3 v
    have hx1 := h1 x
    have hy1 := h1 y
    have hx3 := h3 x
    have hy3 := h3 y
    have j1 : R' ∩ S1 = {x} := by
      ext v
      have := h2 v
      simp only [mem_inter, mem_singleton]
      grind
    have j2 : S2 ∩ S3 = {y} := by
      ext v
      have := h2 v
      simp only [mem_inter, mem_singleton]
      grind
    have j3 : (S2 ∪ S3) ∩ (R' ∪ S1) = {z, y'} := by
      ext v
      have := h2 v
      have := h1 v
      have := h3 v
      simp only [mem_inter, mem_union, mem_insert, mem_singleton]
      grind
    have j4 : (S3 ∪ R') ∩ S1 = {x} := by
      ext v
      have := h2 v
      simp only [mem_inter, mem_union, mem_singleton]
      grind
    have PR' := PR.trans P1 j1
    rw [show n - 4 + 1 = n - 1 - 2 by omega] at PR'
    rcases two_turn hk hN (by omega) (by omega) P2 P3 PR' j2 j3 nr with h | star2
    · exact h
    exfalso
    have Q := P.trans P1 j4
    have c := two_compl hN Q (j := 2) (by omega)
    obtain ⟨A, sA, cA⟩ := exists_subset_card_eq (show k - 1 ≤ ((S3 ∪ R' ∪ S1)ᶜ).card by omega)
    obtain ⟨t, tA⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨C, sC, cC⟩ := exists_subset_card_eq (show k - 2 ≤ ((S3 ∪ R' ∪ S1)ᶜ \ A).card by
      rw [card_sdiff_of_subset sA]; omega)
    have hA : ∀ v ∈ A, v ∉ S3 ∧ v ∉ R' ∧ v ∉ S1 := by
      intro v hv
      have := mem_compl.mp (sA hv)
      simp only [mem_union, not_or] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    have hC : ∀ v ∈ C, v ∉ A ∧ v ∉ S3 ∧ v ∉ R' ∧ v ∉ S1 := by
      intro v hv
      have := mem_sdiff.mp (sC hv)
      have h' := mem_compl.mp this.1
      simp only [mem_union, not_or] at h'
      exact ⟨this.2, h'.1.1, h'.1.2, h'.2⟩
    have ct : (insert t C).card = k - 1 := by
      rw [card_insert_of_notMem (fun m => (hC t m).1 tA)]; omega
    have yA : y ∉ A := fun m => (hA y m).1 m5
    have zB : z ∉ insert t C := by
      intro m
      rcases mem_insert.mp m with h | h
      · exact (hA t tA).2.2 (h ▸ m2)
      · exact (hC z h).2.2.2 m2
    have r1 := star2 A (fun v hv => by
      have := hA v hv
      simp only [mem_compl, mem_union]
      grind) yA cA
    have r2 := star1 (insert t C) (fun v hv => by
      have := hA t tA
      have := hC v
      simp only [mem_compl, mem_union, mem_insert] at hv ⊢
      grind) zB ct
    have cyc := Q.complete_two (z := t) (E := insert y A) (F := insert z (insert t C)) (by omega)
      (by omega) (by rw [card_insert_of_notMem yA]; omega)
      (by rw [card_insert_of_notMem zB]; omega) r1 r2 (by
        clear * - hA hC tA yA zB zy m2 m5
        ext v
        simp only [mem_inter, mem_insert, mem_singleton] at zB ⊢
        grind) (by
        clear * - hA m5
        ext v
        simp only [mem_inter, mem_union, mem_insert, mem_singleton]
        grind) (by
        clear * - hA hC tA m2
        ext v
        simp only [mem_inter, mem_union, mem_insert, mem_singleton]
        grind)
    rw [show n - 1 - 2 + 1 + 2 = n by omega] at cyc
    exact nr cyc
  · have c := two_compl hN P (j := 3) (by omega)
    obtain ⟨A, B, E, F, z', w, w', q, C, T', wD, wD', wn, wn', sub, card, qB, qz, qE⟩ :=
      first_step (D := Rᶜ) hk (by omega) (fun h => mem_compl.mp h P.right_mem)
        (fun h => mem_compl.mp h P.left_mem) (P.ne (by omega) (by omega)).symm
        (two_pair hk P1 P2 i i0) (fun h => nr (two_three_cycle hk (by omega) P h))
    refine two_state hk (by omega) P C T' wD wD' wn wn' sub card qB qz qE (mem_insert_self _ _) ?_
      (fun h => absurd h e)
    rintro rfl
    have := mem_inter.mp (show x ∈ A ∩ B by rw [C.2.2.2.2.1]; exact mem_singleton_self x)
    exact mem_compl.mp (C.1 this.1) P.right_mem)

inductive PauseN63 : Prop
  | go

/-- Two edges that meet in one point form a path. -/
theorem three_two {b : Bool} {x y z : Fin N} {E F : Finset (Fin N)} (cE : E.card = k)
    (cF : F.card = k) (e : col E = b) (f : col F = b) (i : E ∩ F = {z}) (xE : x ∈ E) (yF : y ∈ F)
    (xz : x ≠ z) (yz : y ≠ z) : LPath col b k 2 x y (E ∪ F) := (by
  have h : z ∈ E ∩ F := by rw [i]; exact mem_singleton_self z
  exact (LPath.single cE xE (mem_inter.mp h).1 xz e).trans
    (LPath.single cF (mem_inter.mp h).2 yF yz.symm f) i)

inductive PauseN64 : Prop
  | go

theorem state_finish (hk : 4 ≤ k) (hN : N = (k - 1) * n + (m - 1) / 2) (hm : 3 ≤ m) (hmn : m ≤ n)
    (h : State col k n m (m - 2)) : Joint col k (n - 2) (m - 2) := (by
  obtain ⟨a, a0, b, b0, u, v, S1, S2, T, P1, P2, P3, P4, Q, I, BT, uS, vS, TS, bT, aT, c⟩ := h
  have k2 : 2 ≤ k := by omega
  have b0S := P4.right_mem
  have a0S := P4.left_mem
  have TS' : ∀ x, x ∈ T → x ∈ S2 → x = a0 ∨ x = b0 := fun x h h' => by
    simpa only [mem_insert, mem_singleton] using TS (mem_inter.mpr ⟨h, h'⟩)
  have I' : ∀ x, x ∈ S1 → x ∈ S2 → x = a0 ∨ x = b0 := fun x h h' => by
    have : x ∈ S1 ∩ S2 := mem_inter.mpr ⟨h, h'⟩
    rw [I] at this; simpa only [mem_insert, mem_singleton] using this
  rw [mem_union, not_or] at uS vS
  have room : ∀ S : Finset (Fin N), S1 ⊆ S → S ⊆ S1 ∪ S2 → S.card = (n - 2) * (k - 1) + 1 →
      2 * (k - 2) ≤ ((S ∪ T)ᶜ).card := by
    intro S h1 h2 cS
    have h3 : S ∪ T ⊆ S ∪ (T \ (S1 ∪ S2)) := by
      clear * - TS' a0S b0S h1
      intro x; simp only [mem_union, mem_sdiff]
      have := TS' x; have := @h1 x; grind
    have h4 := card_le_card h3
    have h5 := card_union_le S (T \ (S1 ∪ S2))
    have h6 := card_compl (S ∪ T)
    rw [Fintype.card_fin] at h6
    have key : (n - 2) * (k - 1) + 2 * (k - 1) = (k - 1) * n := by
      rw [← add_mul, Nat.sub_add_cancel (by omega), mul_comm]
    omega
  rcases Nat.lt_or_ge m n with lt | ge
  · rw [show n - 1 - (m - 2) = 1 + (n - m) by omega] at Q
    obtain ⟨g, E, R, e, r, i, un⟩ := Q.split
    have bg := e.ne k2 le_rfl
    have ga := r.ne k2 (by omega)
    have bE := e.left_mem
    have gR := r.left_mem
    have aR := r.right_mem
    have bR : b0 ∉ R := fun h => bg (mem_singleton.mp (by rw [← i]; exact mem_inter.mpr ⟨bE, h⟩))
    have RS : R ⊆ S2 := by rw [← un]; exact subset_union_right
    have p := r.trans P3 (by
      clear * - I' RS bR aR a0S
      ext x; simp only [mem_inter, mem_singleton]
      have := I' x; have := @RS x; grind)
    rw [show n - m + (m - 2) = n - 2 by omega] at p
    refine ⟨g, b, u, v, R ∪ S1, T, p, BT, ?_, bT, ?_, ?_, room _ subset_union_right ?_ p.card⟩
    · exact fun h => (TS' g h (RS gR)).elim ga bg.symm
    · rw [mem_union, not_or]; exact ⟨fun h => uS.2 (RS h), uS.1⟩
    · rw [mem_union, not_or]; exact ⟨fun h => vS.2 (RS h), vS.1⟩
    · exact union_subset (RS.trans subset_union_right) subset_union_left
  · obtain rfl : m = n := le_antisymm hmn ge
    exact ⟨a, b, u, v, S1, T, P1, BT, aT rfl, bT, uS.1, vS.1,
      room S1 (Subset.refl _) subset_union_left P1.card⟩)

inductive PauseN65 : Prop
  | go

/-- A blue edge with two new points at a red edge that closes a red path is a state. -/
theorem three_edge_state {x y w1 w2 : Fin N} {S J C : Finset (Fin N)} (hk : 4 ≤ k)
    (P : LPath col true k (n - 1 - 1) x y S) (xy : x ≠ y) (JS : ∀ i ∈ J, i ∉ S)
    (cJ : J.card = k - 2) (red : col (insert x (insert y J)) = true) (w1S : w1 ∉ S) (w2S : w2 ∉ S)
    (w1J : w1 ∉ J) (w2J : w2 ∉ J) (ww : w1 ≠ w2) (CJ : C ⊆ insert x (insert y J))
    (cC : C.card = k - 2) (blue : col (insert w1 (insert w2 C)) = false) : State col k n m 1 := (by
  have xS := P.left_mem
  have yS := P.right_mem
  have xJ : x ∉ J := fun h => JS x h xS
  have yJ : y ∉ J := fun h => JS y h yS
  have cE : (insert x (insert y J)).card = k := by
    rw [card_insert_of_notMem (by rw [mem_insert, not_or]; exact ⟨xy, xJ⟩),
      card_insert_of_notMem yJ, cJ]; omega
  have xE : x ∈ insert x (insert y J) := mem_insert_self _ _
  have yE : y ∈ insert x (insert y J) := mem_insert_of_mem (mem_insert_self _ _)
  have CJ' : ∀ i, i ∈ C → i = x ∨ i = y ∨ i ∈ J := fun i h => by
    simpa only [mem_insert] using CJ h
  have w1C : w1 ∉ C := fun h => by
    rcases CJ' w1 h with rfl | rfl | h
    exacts [w1S xS, w1S yS, w1J h]
  have w2C : w2 ∉ C := fun h => by
    rcases CJ' w2 h with rfl | rfl | h
    exacts [w2S xS, w2S yS, w2J h]
  have cT : (insert w1 (insert w2 C)).card = k := by
    rw [card_insert_of_notMem (by rw [mem_insert, not_or]; exact ⟨ww, w1C⟩),
      card_insert_of_notMem w2C, cC]; omega
  obtain ⟨l1, l2, l12, hl⟩ : ∃ l1 l2, l1 ≠ l2 ∧ insert x (insert y J) \ C = {l1, l2} :=
    card_eq_two.mp (by rw [card_sdiff_of_subset CJ, cE, cC]; omega)
  have spare : ∀ l, l = l1 ∨ l = l2 → l ∈ insert x (insert y J) ∧ l ∉ C := fun l h =>
    mem_sdiff.mp (by rw [hl]; simpa only [mem_insert, mem_singleton] using h)
  obtain ⟨a, b, ab, ax, by', ha, hb⟩ : ∃ a b, a ≠ b ∧ a ≠ x ∧ b ≠ y ∧
      (a = l1 ∨ a = l2) ∧ (b = l1 ∨ b = l2) := by
    by_cases h : l1 = x ∨ l2 = y
    · exact ⟨l2, l1, l12.symm, by grind, by grind, Or.inr rfl, Or.inl rfl⟩
    · rw [not_or] at h
      exact ⟨l1, l2, l12, h.1, h.2, Or.inl rfl, Or.inr rfl⟩
  obtain ⟨aE, aC⟩ := spare a ha
  obtain ⟨bE, bC⟩ := spare b hb
  have new : ∀ l, l ∈ insert x (insert y J) → l ∉ C → l ∉ insert w1 (insert w2 C) := by
    clear * - w1S w2S w1J w2J xS yS
    intro l; simp only [mem_insert]; grind
  refine ⟨a, y, b, x, w1, w2, insert x (insert y J), S, insert w1 (insert w2 C),
    LPath.single cE aE bE ab red, LPath.single cE aE xE ax red,
    LPath.single cE yE bE by'.symm red, LPath.single cE yE xE xy.symm red, P, ?_,
    LPath.single cT (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) ww blue,
    ?_, ?_, ?_, new b bE bC, fun _ => new a aE aC, ?_⟩
  · clear * - JS xS yS
    ext i; simp only [mem_inter, mem_insert, mem_singleton]; grind
  · clear * - w1S w1J xS yS
    simp only [mem_union, mem_insert]; grind
  · clear * - w2S w2J xS yS
    simp only [mem_union, mem_insert]; grind
  · clear * - JS CJ' w1S w2S
    intro i; simp only [mem_inter, mem_insert, mem_singleton]; grind
  · have : insert w1 (insert w2 C) \ (insert x (insert y J) ∪ S) ⊆ {w1, w2} := by
      clear * - CJ'
      intro i; simp only [mem_sdiff, mem_union, mem_insert, mem_singleton]; grind
    exact (card_le_card this).trans card_le_two)

inductive PauseN66 : Prop
  | go

theorem three_meet {V : Finset (Fin N)} (hk : 2 ≤ k) (hV : 2 * k - 3 ≤ V.card) :
    ∃ A ⊆ V, ∃ B ⊆ V, ∃ z, A.card = k - 1 ∧ B.card = k - 1 ∧ A ∩ B = {z} := (by
  obtain ⟨Z, sZ, cZ⟩ := exists_subset_card_eq hV
  obtain ⟨A, sA, cA⟩ := exists_subset_card_eq (s := Z) (n := k - 1) (by omega)
  obtain ⟨z, zA⟩ := card_pos.mp (by omega : 0 < A.card)
  refine ⟨A, sA.trans sZ, insert z (Z \ A), ?_, z, cA, ?_, ?_⟩
  · exact insert_subset (sZ (sA zA)) (sdiff_subset.trans sZ)
  · rw [card_insert_of_notMem (by rw [mem_sdiff]; exact fun h => h.2 zA),
      card_sdiff_of_subset sA, cZ, cA]; omega
  · clear * - zA
    ext i; simp only [mem_inter, mem_insert, mem_sdiff, mem_singleton]; grind)

inductive PauseN67 : Prop
  | go

theorem three_swap {x y i q : Fin N} {V J : Finset (Fin N)} (hk : 4 ≤ k)
    (cV : 2 * k - 2 ≤ V.card) (xV : x ∉ V) (yV : y ∉ V) (xy : x ≠ y)
    (good : ∀ J ⊆ V, J.card = k - 2 → col (insert x (insert y J)) = true →
      ∀ w1 ∈ V, ∀ w2 ∈ V, w1 ∉ J → w2 ∉ J → w1 ≠ w2 → ∀ C ⊆ insert x (insert y J),
      C.card = k - 2 → col (insert w1 (insert w2 C)) = true)
    (sJ : J ⊆ V) (cJ : J.card = k - 2) (red : col (insert x (insert y J)) = true) (iJ : i ∈ J)
    (qV : q ∈ V) (qJ : q ∉ J) : col (insert x (insert y (insert q (J.erase i)))) = true := (by
  have xJ : x ∉ J := fun h => xV (sJ h)
  have yJ : y ∉ J := fun h => yV (sJ h)
  obtain ⟨j, hj⟩ := card_pos.mp (by rw [card_erase_of_mem iJ, cJ]; clear * - hk; omega : 0 < (J.erase i).card)
  have hj' := mem_erase.mp hj
  have c2 : 1 < ((V \ J).erase q).card := by
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨qV, qJ⟩), card_sdiff_of_subset sJ, cJ]; clear * - hk cV; omega
  obtain ⟨t, ht, w, hw, tw⟩ := one_lt_card.mp c2
  rw [mem_erase, mem_sdiff] at ht hw
  obtain ⟨L, hL⟩ : ∃ L, L = (J.erase i).erase j := ⟨_, rfl⟩
  have Lm : ∀ s, s ∈ L ↔ s ≠ j ∧ s ≠ i ∧ s ∈ J := fun s => by
    rw [hL, mem_erase, mem_erase]
  have cL : L.card = k - 4 := by
    rw [hL, card_erase_of_mem hj, card_erase_of_mem iJ, cJ]; clear * - hk; omega
  have cC : (insert x (insert y L)).card = k - 2 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, cL]
    · clear * - hk; omega
    · rw [Lm]; exact fun h => yJ h.2.2
    · rw [mem_insert, Lm]; exact fun h => h.elim xy fun h => xJ h.2.2
  have r1 := good J sJ cJ red t ht.2.1 w hw.2.1 ht.2.2 hw.2.2 tw (insert x (insert y L))
    (by clear * - Lm; intro s; simp only [mem_insert, Lm]; grind) cC
  have cK : (insert t (insert w L)).card = k - 2 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, cL]
    · clear * - hk; omega
    · rw [Lm]; exact fun h => hw.2.2 h.2.2
    · rw [mem_insert, Lm]; exact fun h => h.elim tw fun h => ht.2.2 h.2.2
  have r2 := good (insert t (insert w L))
    (by clear * - Lm ht hw sJ; intro s; simp only [mem_insert, Lm]; grind) cK
    (by
      rw [← r1]; congr 1
      clear * -
      ext s; simp only [mem_insert]; grind)
    j (sJ hj'.2) q qV
    (by clear * - Lm ht hw hj'; simp only [mem_insert, Lm]; grind)
    (by clear * - Lm ht hw qJ; simp only [mem_insert, Lm]; grind)
    (by rintro rfl; exact qJ hj'.2) (insert x (insert y L))
    (by clear * - Lm; intro s; simp only [mem_insert]; grind) cC
  rw [← r2]; congr 1
  clear * - Lm hj'
  ext s; simp only [mem_insert, mem_erase, Lm]; grind)

inductive PauseN68 : Prop
  | go

theorem three_side {p x y : Fin N} {V A : Finset (Fin N)} (hk : 4 ≤ k)
    (cV : 2 * k - 2 ≤ V.card) (xV : x ∉ V) (yV : y ∉ V)
    (good : ∀ J ⊆ V, J.card = k - 2 → col (insert x (insert y J)) = true →
      ∀ w1 ∈ V, ∀ w2 ∈ V, w1 ∉ J → w2 ∉ J → w1 ≠ w2 → ∀ C ⊆ insert x (insert y J),
      C.card = k - 2 → col (insert w1 (insert w2 C)) = true)
    (all : ∀ K ⊆ V, K.card = k - 2 → col (insert x (insert y K)) = true)
    (hp : p = x ∨ p = y) (sA : A ⊆ V) (cA : A.card = k - 1) : col (insert p A) = true := (by
  obtain ⟨w1, h1, w2, h2, ww⟩ := one_lt_card.mp (by rw [cA]; clear * - hk; omega : 1 < A.card)
  obtain ⟨t, ht⟩ := card_pos.mp (by rw [card_sdiff_of_subset sA, cA]; clear * - hk cV; omega : 0 < (V \ A).card)
  rw [mem_sdiff] at ht
  obtain ⟨L, hL⟩ : ∃ L, L = (A.erase w1).erase w2 := ⟨_, rfl⟩
  have Lm : ∀ s, s ∈ L ↔ s ≠ w2 ∧ s ≠ w1 ∧ s ∈ A := fun s => by
    rw [hL, mem_erase, mem_erase]
  have cL : L.card = k - 3 := by
    rw [hL, card_erase_of_mem (mem_erase.mpr ⟨ww.symm, h2⟩), card_erase_of_mem h1, cA]; clear * - hk; omega
  have pV : p ∉ V := by rcases hp with rfl | rfl <;> assumption
  have cJ : (insert t L).card = k - 2 := by
    rw [card_insert_of_notMem (by rw [Lm]; exact fun h => ht.2 h.2.2), cL]; clear * - hk; omega
  have sJ : insert t L ⊆ V := by
    clear * - Lm ht sA; intro s; simp only [mem_insert, Lm]; grind
  have r := good (insert t L) sJ cJ (all _ sJ cJ) w1 (sA h1) w2 (sA h2)
    (by clear * - Lm ht h1; simp only [mem_insert, Lm]; grind)
    (by clear * - Lm ht h2; simp only [mem_insert, Lm]; grind) ww (insert p L)
    (by clear * - hp; intro s; simp only [mem_insert]; grind)
    (by rw [card_insert_of_notMem (by rw [Lm]; exact fun h => pV (sA h.2.2)), cL]; clear * - hk; omega)
  rw [← r]; congr 1
  clear * - Lm h1 h2
  ext s; simp only [mem_insert, Lm]; grind)

inductive PauseN69 : Prop
  | go

theorem three_replace {r : ℕ} {x y : Fin N} {S V : Finset (Fin N)} (hk : 4 ≤ k) (hr : 1 ≤ r)
    (cV : 2 * k - 3 ≤ V.card) (VS : ∀ i, i ∈ V → i ∉ S) (P : LPath col true k r x y S)
    (redx : ∀ A ⊆ V, A.card = k - 1 → col (insert x A) = true)
    (redy : ∀ A ⊆ V, A.card = k - 1 → col (insert y A) = true) :
    HasCycle N k (r + 2) col true := (by
  have xS := P.left_mem
  have yS := P.right_mem
  have xV : x ∉ V := fun h => VS x h xS
  have yV : y ∉ V := fun h => VS y h yS
  have k2 : 2 ≤ k := by clear * - hk; omega
  have xy := P.ne k2 hr
  obtain ⟨A, sA, B, sB, z, cA, cB, i⟩ := three_meet (V := V) k2 cV
  have i' : ∀ v, v ∈ A → v ∈ B → v = z := fun v h h' =>
    mem_singleton.mp (by rw [← i]; exact mem_inter.mpr ⟨h, h'⟩)
  have hz : z ∈ A ∩ B := by rw [i]; exact mem_singleton_self z
  rw [mem_inter] at hz
  have xA : x ∉ A := fun h => xV (sA h)
  have xB : x ∉ B := fun h => xV (sB h)
  have yA : y ∉ A := fun h => yV (sA h)
  have yB : y ∉ B := fun h => yV (sB h)
  have q : LPath col true k 2 x y (insert x A ∪ insert y B) :=
    three_two (z := z) (by rw [card_insert_of_notMem xA, cA]; clear * - hk; omega)
      (by rw [card_insert_of_notMem yB, cB]; clear * - hk; omega) (redx A sA cA)
      (redy B sB cB)
      (by
        clear * - i' hz xB yA xy
        ext v; simp only [mem_inter, mem_insert, mem_singleton]; grind)
      (mem_insert_self _ _) (mem_insert_self _ _) (by rintro rfl; exact xA hz.1)
      (by rintro rfl; exact yB hz.2)
  exact P.close k2 hr (by decide) q.symm (by
    have sA' : ∀ v, v ∈ A → v ∉ S := fun v h => VS v (sA h)
    have sB' : ∀ v, v ∈ B → v ∉ S := fun v h => VS v (sB h)
    clear * - sA' sB' xS yS
    ext v; simp only [mem_inter, mem_insert, mem_singleton, mem_union]; grind))

inductive PauseN70 : Prop
  | go

theorem base_odd (hk : 4 ≤ k) (hN : N = (k - 1) * n + (m - 1) / 2) (hn : 5 ≤ n) (hm : 3 ≤ m)
    (hmn : m ≤ n) (odd : m % 2 = 1) (h : HasCycle N k (n - 1) col true)
    (nr : ¬ HasCycle N k n col true) : State col k n m 1 := (by
  by_contra bad
  have k2 : 2 ≤ k := by clear * - hk; omega
  have h1 : 2 ≤ n - 1 := by clear * - hn; omega
  have h2 : n - 1 - 1 + 2 = n := by clear * - hn; omega
  have h3 : 1 ≤ n - 1 - 1 := by clear * - hn; omega
  obtain ⟨x, y, S, E, P, xy, xE, yE, cE, rE, SE⟩ := cycle_open k2 h1 h
  have xS := P.left_mem
  have yS := P.right_mem
  have cV : 2 * k - 2 ≤ Sᶜ.card := by
    have h1 := card_compl S
    rw [Fintype.card_fin, P.card] at h1
    have key : (n - 1 - 1) * (k - 1) + 2 * (k - 1) = (k - 1) * n := by
      rw [← add_mul, h2, mul_comm]
    clear * - h1 key hN hk odd hm
    omega
  have xV : x ∉ Sᶜ := fun h => mem_compl.mp h xS
  have yV : y ∉ Sᶜ := fun h => mem_compl.mp h yS
  obtain ⟨V, hV⟩ : ∃ V, V = Sᶜ := ⟨_, rfl⟩
  rw [← hV] at cV xV yV
  have VS : ∀ i, i ∈ V → i ∉ S := fun i h => mem_compl.mp (by rw [← hV]; exact h)
  have good : ∀ J ⊆ V, J.card = k - 2 → col (insert x (insert y J)) = true →
      ∀ w1 ∈ V, ∀ w2 ∈ V, w1 ∉ J → w2 ∉ J → w1 ≠ w2 → ∀ C ⊆ insert x (insert y J),
      C.card = k - 2 → col (insert w1 (insert w2 C)) = true := by
    intro J sJ cJ red w1 h1 w2 h2 n1 n2 ww C sC cC
    by_contra blue
    exact bad (three_edge_state hk P xy (fun i h => VS i (sJ h)) cJ red (VS _ h1) (VS _ h2) n1 n2
      ww sC cC (Bool.eq_false_of_not_eq_true blue))
  have all : ∀ K ⊆ V, K.card = k - 2 → col (insert x (insert y K)) = true := by
    refine swap_closure (K₀ := (E.erase x).erase y)
      (fun K => col (insert x (insert y K)) = true) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_erase, mem_erase] at hi
      rw [hV, mem_compl]
      intro h
      have : i ∈ S ∩ E := mem_inter.mpr ⟨h, hi.2.2⟩
      rw [SE, mem_insert, mem_singleton] at this
      exact this.elim hi.2.1 hi.1
    · rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm, yE⟩), card_erase_of_mem xE, cE]; clear * - hk; omega
    · show col (insert x (insert y ((E.erase x).erase y))) = true
      rw [insert_erase (mem_erase.mpr ⟨xy.symm, yE⟩), insert_erase xE]; exact rE
    · intro J sJ cJ red i iJ q qV qJ
      exact three_swap hk cV xV yV xy good sJ cJ red iJ qV qJ
  have := three_replace (r := n - 1 - 1) hk h3 (by clear * - cV hk; omega) VS P
    (fun A sA cA => three_side hk cV xV yV good all (Or.inl rfl) sA cA)
    (fun A sA cA => three_side hk cV xV yV good all (Or.inr rfl) sA cA)
  rw [h2] at this
  exact nr this)

inductive PauseN71 : Prop
  | go

theorem three_three_red {x y : Fin N} {D : Finset (Fin N)} (h : Three3 col k x y D) (xD : x ∉ D)
    (yD : y ∉ D) (xy : x ≠ y) : ∃ X, LPath col true k 3 x y X ∧ X ⊆ insert x (insert y D) := (by
  obtain ⟨A, M, B, s, t, sA, sM, sB, cA, cM, cB, i, j, d, e, f, g⟩ := h
  have hs : s ∈ A ∩ M := by rw [i]; exact mem_singleton_self s
  have ht : t ∈ M ∩ B := by rw [j]; exact mem_singleton_self t
  rw [mem_inter] at hs ht
  have pos : 1 ≤ k := by rw [← cM]; exact card_pos.mpr ⟨s, hs.2⟩
  have xA : x ∉ A := fun h => xD (sA h)
  have xM : x ∉ M := fun h => xD (sM h)
  have xB : x ∉ B := fun h => xD (sB h)
  have yA : y ∉ A := fun h => yD (sA h)
  have yM : y ∉ M := fun h => yD (sM h)
  have yB : y ∉ B := fun h => yD (sB h)
  have ds := disjoint_left.mp d
  have st : s ≠ t := by rintro rfl; exact ds hs.1 ht.2
  have xs : x ≠ s := by rintro rfl; exact xA hs.1
  have yt : y ≠ t := by rintro rfl; exact yB ht.2
  have i' : ∀ v, v ∈ A → v ∈ M → v = s := fun v h h' =>
    mem_singleton.mp (by rw [← i]; exact mem_inter.mpr ⟨h, h'⟩)
  have j' : ∀ v, v ∈ M → v ∈ B → v = t := fun v h h' =>
    mem_singleton.mp (by rw [← j]; exact mem_inter.mpr ⟨h, h'⟩)
  have p : LPath col true k 1 x s (insert x A) :=
    LPath.single (by rw [card_insert_of_notMem xA, cA]; omega) (mem_insert_self _ _)
      (mem_insert_of_mem hs.1) xs e
  have q : LPath col true k 2 s y (M ∪ insert y B) :=
    three_two cM (by rw [card_insert_of_notMem yB, cB]; omega) f g (z := t)
      (by clear * - j' ht yM; ext v; simp only [mem_inter, mem_insert, mem_singleton]; grind)
      hs.2 (mem_insert_self _ _) st yt
  refine ⟨_, p.trans q ?_, ?_⟩
  · clear * - i' hs ds xM xB yA xy
    ext v; simp only [mem_inter, mem_insert, mem_singleton, mem_union]; grind
  · clear * - sA sM sB
    intro v; simp only [mem_insert, mem_union]; grind)

inductive PauseN72 : Prop
  | go

theorem three_red_ext {i : ℕ} {a c y z : Fin N} {S A B : Finset (Fin N)} (hk : 4 ≤ k)
    (P : LPath col true k i a c S) (cA : A.card = k - 1) (cB : B.card = k - 1)
    (AA : ∀ x, x ∈ A → x ∉ S) (BB : ∀ x, x ∈ B → x ∉ S) (yS : y ∉ S) (yA : y ∉ A) (yB : y ∉ B)
    (iz : A ∩ B = {z}) (hc : col (insert c A) = true) (ry : col (insert y B) = true) :
    ∀ t ∈ insert y B, t ≠ z → LPath col true k (i + 2) a t (S ∪ insert y (A ∪ B)) := (by
  intro t ht tz
  have cS := P.right_mem
  have hz : z ∈ A ∩ B := by rw [iz]; exact mem_singleton_self z
  rw [mem_inter] at hz
  have iz' : ∀ v, v ∈ A → v ∈ B → v = z := fun v h h' =>
    mem_singleton.mp (by rw [← iz]; exact mem_inter.mpr ⟨h, h'⟩)
  have cy : c ≠ y := by rintro rfl; exact yS cS
  have cA' : c ∉ A := fun h => AA c h cS
  have cB' : c ∉ B := fun h => BB c h cS
  have cz : c ≠ z := by rintro rfl; exact cA' hz.1
  have U : S ∪ (insert c A ∪ insert y B) = S ∪ insert y (A ∪ B) := by
    clear * - cS
    ext v; simp only [mem_insert, mem_union]; grind
  have J : S ∩ (insert c A ∪ insert y B) = {c} := by
    clear * - cS AA BB yS
    ext v; specialize AA v; specialize BB v
    simp only [mem_inter, mem_insert, mem_singleton, mem_union]; grind
  have K : insert c A ∩ insert y B = {z} := by
    clear * - iz' hz cB' yA cy
    ext v; specialize iz' v
    simp only [mem_inter, mem_insert, mem_singleton]; grind
  rw [← U]
  exact P.trans (three_two (by rw [card_insert_of_notMem cA', cA]; omega)
    (by rw [card_insert_of_notMem yB, cB]; omega) hc ry K (mem_insert_self _ _) ht cz tz) J)

inductive PauseN73 : Prop
  | go

theorem three_ext_state {i : ℕ} {a a0 b b0 y r r' : Fin N} {S1 S2 R T D : Finset (Fin N)}
    (hk : 4 ≤ k) (hi : 1 ≤ i) (P1 : LPath col true k i a b S1) (P2 : LPath col true k i a b0 S1)
    (P3 : LPath col true k i a0 b S1) (P4 : LPath col true k i a0 b0 S1)
    (Q : LPath col true k (n - 1 - (i + 2)) y a0 R) (RS : R ⊆ S2) (I : S1 ∩ S2 = {a0, b0})
    (ya : y ≠ a0) (bR : b0 ∉ R) (BT : LPath col false k i r r' T) (rS : r ∉ S1 ∪ S2)
    (rS' : r' ∉ S1 ∪ S2) (TS : T ∩ S2 ⊆ {a0, b0}) (bT : b ∉ T) (aT : n = m → a ∉ T)
    (c : (T \ (S1 ∪ S2)).card ≤ (i + 1) / 2 + 1) (DD : ∀ x ∈ D, x ∉ S1 ∧ x ∉ R ∧ x ∉ T)
    (X : Ext col k b b0 y r D) : State col k n m (i + 2) := (by
  obtain ⟨A, B, E, F, z, w, q, ⟨sA, sB, cA, cB, iz, red, ry⟩,
    ⟨cE, cF, bE, bF, ⟨s, is, rs, ws⟩, rE, wF⟩, wD, wAB, sEF, cEF, qB, qz, qEF⟩ := X
  have aS := P1.left_mem
  have bS := P1.right_mem
  have a0S := P3.left_mem
  have b0S := P4.right_mem
  have yR := Q.left_mem
  have a0R := Q.right_mem
  have rT := BT.left_mem
  have rT' := BT.right_mem
  have k2 : 2 ≤ k := by clear * - hk; omega
  have rr := BT.ne k2 hi
  have ab := P1.ne k2 hi
  have a0b := P3.ne k2 hi
  have I' : ∀ x, x ∈ S1 → x ∈ S2 → x = a0 ∨ x = b0 := fun x h h' => by
    have : x ∈ S1 ∩ S2 := mem_inter.mpr ⟨h, h'⟩
    rw [I] at this; simpa only [mem_insert, mem_singleton] using this
  have TS' : ∀ x, x ∈ T → x ∈ S2 → x = a0 ∨ x = b0 := fun x h h' => by
    simpa only [mem_insert, mem_singleton] using TS (mem_inter.mpr ⟨h, h'⟩)
  have RS' : ∀ x, x ∈ R → x ∈ S2 := fun x h => RS h
  have DD' : ∀ x, x ∈ D → x ∉ S1 ∧ x ∉ R ∧ x ∉ T := DD
  have yb0 : y ≠ b0 := by rintro rfl; exact bR yR
  have yS : y ∉ S1 := fun h => (I' y h (RS yR)).elim ya yb0
  have yT : y ∉ T := fun h => (TS' y h (RS yR)).elim ya yb0
  have bR' : b ∉ R := fun h => (I' b bS (RS h)).elim a0b.symm (by rintro rfl; exact bR h)
  rw [mem_union, not_or] at rS rS' wAB qEF
  have AA : ∀ x, x ∈ A → x ∉ S1 ∧ x ∉ R ∧ x ≠ r' := fun x h => by
    rcases mem_insert.mp (sA h) with rfl | h
    · exact ⟨rS.1, fun h => rS.2 (RS h), rr⟩
    · exact ⟨(DD x h).1, (DD x h).2.1, by rintro rfl; exact (DD _ h).2.2 rT'⟩
  have BB : ∀ x, x ∈ B → x ∉ S1 ∧ x ∉ R ∧ x ≠ r' := fun x h => by
    rcases mem_insert.mp (sB h) with rfl | h
    · exact ⟨rS.1, fun h => rS.2 (RS h), rr⟩
    · exact ⟨(DD x h).1, (DD x h).2.1, by rintro rfl; exact (DD _ h).2.2 rT'⟩
  have yA : y ∉ A := fun h => (AA y h).2.1 yR
  have yB : y ∉ B := fun h => (BB y h).2.1 yR
  have yz : y ≠ z := by
    rintro rfl
    have : y ∈ A ∩ B := by rw [iz]; exact mem_singleton_self y
    exact yA (mem_inter.mp this).1
  have ext2 : ∀ t ∈ insert y B, t ≠ z →
      LPath col true k (i + 2) a t (S1 ∪ insert y (A ∪ B)) ∧
      LPath col true k (i + 2) a0 t (S1 ∪ insert y (A ∪ B)) := fun t ht tz => by
    have A1 : ∀ x, x ∈ A → x ∉ S1 := fun x h => (AA x h).1
    have B1 : ∀ x, x ∈ B → x ∉ S1 := fun x h => (BB x h).1
    rcases red with h | h
    · exact ⟨three_red_ext hk P1 cA cB A1 B1 yS yA yB iz h ry t ht tz,
        three_red_ext hk P3 cA cB A1 B1 yS yA yB iz h ry t ht tz⟩
    · exact ⟨three_red_ext hk P2 cA cB A1 B1 yS yA yB iz h ry t ht tz,
        three_red_ext hk P4 cA cB A1 B1 yS yA yB iz h ry t ht tz⟩
  have EF : ∀ x, x ∈ E ∨ x ∈ F → x = b ∨ x = y ∨ x = r ∨ x ∈ D := fun x h => by
    simpa only [mem_insert] using sEF (mem_union.mpr h)
  have qT : q ∉ T := fun h => by
    rcases mem_insert.mp qB with rfl | h'
    · exact yT h
    · rcases mem_insert.mp (sB h') with rfl | h'
      · exact qEF.1 rE
      · exact (DD q h').2.2 h
  have yB' := mem_insert_self y B
  refine ⟨a, a0, q, y, r', w, S1 ∪ insert y (A ∪ B), R, T ∪ (E ∪ F), (ext2 q qB qz).1,
    (ext2 y yB' yz).1, (ext2 q qB qz).2, (ext2 y yB' yz).2, Q, ?_,
    BT.symm.trans (three_two cE cF bE bF is rE wF rs ws) ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear * - I' AA BB a0S a0R yR bR RS'
    ext v; specialize I' v; specialize AA v; specialize BB v; specialize RS' v
    simp only [mem_inter, mem_insert, mem_singleton, mem_union]; grind
  · clear * - EF rE rT DD' bT yT
    ext v; specialize EF v; specialize DD' v
    simp only [mem_inter, mem_singleton, mem_union]; grind
  · have yS2 := RS yR
    clear * - rS' RS' AA BB yS2
    specialize RS' r'; specialize AA r'; specialize BB r'
    simp only [mem_insert, mem_union]; grind
  · clear * - wD DD' wAB yR
    specialize DD' w
    simp only [mem_insert, mem_union]; grind
  · clear * - TS' EF DD' RS' bR bR' rS
    intro v; specialize TS' v; specialize EF v; specialize DD' v; specialize RS' v
    simp only [mem_inter, mem_insert, mem_singleton, mem_union]; grind
  · clear * - qT qEF
    simp only [mem_union]; grind
  · intro e
    have := aT e
    clear * - this EF DD' ab aS yS rS
    specialize EF a; specialize DD' a
    simp only [mem_union]; grind
  · have sub : (T ∪ (E ∪ F)) \ (S1 ∪ insert y (A ∪ B) ∪ R) ⊆
        (T \ (S1 ∪ S2)).erase r ∪ ((E ∪ F) \ insert b (insert y (A ∪ B))) := by
      clear * - TS' a0S b0S bS rE
      intro v; specialize TS' v
      simp only [mem_sdiff, mem_erase, mem_insert, mem_union]; grind
    have rm : r ∈ T \ (S1 ∪ S2) := by
      rw [mem_sdiff, mem_union, not_or]; exact ⟨rT, rS⟩
    have h1 := card_le_card sub
    have h2 := card_union_le ((T \ (S1 ∪ S2)).erase r) ((E ∪ F) \ insert b (insert y (A ∪ B)))
    have h3 := card_erase_of_mem rm
    have h4 := card_pos.mpr ⟨r, rm⟩
    clear * - h1 h2 h3 h4 cEF c
    omega)

inductive PauseN74 : Prop
  | go

theorem three_cut {r : ℕ} {a b : Fin N} {S : Finset (Fin N)} (hk : 4 ≤ k) (hr : 1 ≤ r)
    (Q : LPath col true k (1 + (1 + r)) b a S) :
    ∃ z y, ∃ E F R : Finset (Fin N), E.card = k ∧ F.card = k ∧ col E = true ∧ col F = true ∧
      LPath col true k r y a R ∧ b ∈ E ∧ b ∉ F ∧ b ∉ R ∧ y ∈ F ∧ y ∉ E ∧
      E.erase b ∩ F.erase y = {z} ∧ a ∉ E ∧ a ∉ F ∧ y ≠ a ∧ (∀ x, x ∈ E → x ∉ R) ∧
      (∀ x, x ∈ F → x ∈ R → x = y) ∧ ∀ x, x ∈ S ↔ x ∈ E ∨ x ∈ F ∨ x ∈ R := (by
  have k2 : 2 ≤ k := by omega
  obtain ⟨z, E, R1, e1, q1, i1, u1⟩ := Q.split
  obtain ⟨y, F, R, e2, q2, i2, u2⟩ := q1.split
  have bz := e1.ne k2 le_rfl
  have zy := e2.ne k2 le_rfl
  have ya := q2.ne k2 hr
  have bE := e1.left_mem
  have zE := e1.right_mem
  have zF := e2.left_mem
  have yF := e2.right_mem
  have yR := q2.left_mem
  have aR := q2.right_mem
  obtain ⟨cE, rE⟩ := e1.edge (by omega)
  obtain ⟨cF, rF⟩ := e2.edge (by omega)
  subst u1
  subst u2
  have i1' : ∀ x, x ∈ E → x ∈ F ∨ x ∈ R → x = z := fun x h h' =>
    mem_singleton.mp (i1 ▸ mem_inter.mpr ⟨h, mem_union.mpr h'⟩)
  have i2' : ∀ x, x ∈ F → x ∈ R → x = y := fun x h h' =>
    mem_singleton.mp (i2 ▸ mem_inter.mpr ⟨h, h'⟩)
  have ER : ∀ x, x ∈ E → x ∉ R := fun x h h' =>
    zy (i2' z zF ((i1' x h (Or.inr h')) ▸ h'))
  refine ⟨z, y, E, F, R, cE, cF, rE, rF, q2, bE, fun h => bz (i1' b bE (Or.inl h)), ER b bE, yF,
    fun h => ER y h yR, ?_, fun h => ER a h aR, fun h => ya (i2' a h aR).symm, ya, ER, i2',
    fun x => by rw [mem_union, mem_union]⟩
  clear * - i1' bz zy zE zF
  ext x; specialize i1' x
  simp only [mem_inter, mem_erase, mem_singleton]
  constructor
  · rintro ⟨⟨-, h⟩, -, h'⟩; exact i1' h (Or.inl h')
  · rintro rfl; exact ⟨⟨bz.symm, zE⟩, zy, zF⟩)

inductive PauseN75 : Prop
  | go

theorem three_room {i : ℕ} {a b y z : Fin N} {S1 S2 T E F : Finset (Fin N)} (hk : 4 ≤ k)
    (hN : N = (k - 1) * n + (m - 1) / 2) (hmn : m ≤ n) (him : i + 4 ≤ m)
    (c1 : S1.card = i * (k - 1) + 1)
    (c2 : S2.card = (1 + (1 + (n - 1 - (i + 2)))) * (k - 1) + 1) (I : S1 ∩ S2 = {a, b})
    (ab : a ≠ b) (cE : E.card = k) (cF : F.card = k) (bE : b ∈ E) (yF : y ∈ F)
    (iz : E.erase b ∩ F.erase y = {z}) (ES : E ⊆ S2) (FS : F ⊆ S2)
    (c : (T \ (S1 ∪ S2)).card ≤ (i + 1) / 2 + 1) :
    3 * k - 4 ≤ (E.erase b ∪ F.erase y ∪ (S1 ∪ S2 ∪ T)ᶜ).card := (by
  have card2 : (E.erase b ∪ F.erase y).card = 2 * k - 3 := by
    have h1 := card_union_add_card_inter (E.erase b) (F.erase y)
    rw [iz, card_singleton, card_erase_of_mem bE, card_erase_of_mem yF, cE, cF] at h1
    clear * - h1 hk
    omega
  have h0 : Disjoint (E.erase b ∪ F.erase y) (S1 ∪ S2 ∪ T)ᶜ := by
    rw [disjoint_left]
    intro x hx h
    rw [mem_compl, mem_union, mem_union] at h
    apply h
    left; right
    rcases mem_union.mp hx with hx | hx
    · exact ES (mem_of_mem_erase hx)
    · exact FS (mem_of_mem_erase hx)
  rw [card_union_of_disjoint h0, card2]
  have h2 := card_union_add_card_inter S1 S2
  rw [I, card_pair ab, c1, c2] at h2
  have h3 : (S1 ∪ S2 ∪ T).card ≤ (S1 ∪ S2).card + (T \ (S1 ∪ S2)).card := by
    rw [← union_sdiff_self_eq_union]; exact card_union_le _ _
  have h4 := card_compl (S1 ∪ S2 ∪ T)
  rw [Fintype.card_fin] at h4
  have key : i * (k - 1) + (1 + (1 + (n - 1 - (i + 2)))) * (k - 1) + (k - 1) = (k - 1) * n := by
    obtain ⟨t, ht⟩ : ∃ t, n = i + 3 + t := ⟨n - i - 3, by omega⟩
    rw [ht, show 1 + (1 + (i + 3 + t - 1 - (i + 2))) = 2 + t by omega]
    ring
  generalize i * (k - 1) = p1 at *
  generalize (1 + (1 + (n - 1 - (i + 2)))) * (k - 1) = p2 at *
  generalize (k - 1) * n = p3 at *
  generalize (S1 ∪ S2 ∪ T)ᶜ.card = q1 at *
  generalize (S1 ∪ S2 ∪ T).card = q2 at *
  generalize (S1 ∪ S2).card = q3 at *
  generalize (T \ (S1 ∪ S2)).card = q4 at *
  clear * - h2 h3 h4 key hN hk him c
  omega)

inductive PauseN76 : Prop
  | go

theorem three_no {i r : ℕ} {a0 b b0 y : Fin N} {S1 S2 R D : Finset (Fin N)} (hk : 4 ≤ k)
    (hr : 1 ≤ r) (P3 : LPath col true k i a0 b S1) (Q : LPath col true k r y a0 R)
    (I : ∀ x, x ∈ S1 → x ∈ S2 → x = a0 ∨ x = b0) (RS : ∀ x, x ∈ R → x ∈ S2) (bR : b0 ∉ R)
    (yS : y ∉ S1) (bR' : b ∉ R) (DD : ∀ x, x ∈ D → x ∉ S1 ∧ x ∉ R)
    (nr : ¬ HasCycle N k (i + 3 + r) col true) : ¬ Three3 col k b y D := (by
  intro h
  have bS := P3.right_mem
  have a0S := P3.left_mem
  have yR := Q.left_mem
  have aR := Q.right_mem
  obtain ⟨X, pX, sX⟩ := three_three_red h (fun h => (DD b h).1 bS) (fun h => (DD y h).2 yR)
    (by rintro rfl; exact yS bS)
  have bX := pX.left_mem
  have yX := pX.right_mem
  have sX' : ∀ x, x ∈ X → x = b ∨ x = y ∨ x ∈ D := fun x h => by
    simpa only [mem_insert] using sX h
  have p := P3.trans pX (by
    clear * - sX' bX bS yS DD
    ext x; specialize sX' x; specialize DD x
    simp only [mem_inter, mem_singleton]; grind)
  exact nr (p.close (by omega) (by omega) hr Q (by
    clear * - sX' yX yR aR a0S bR' DD I RS bR
    ext x; specialize sX' x; specialize DD x; specialize I x; specialize RS x
    simp only [mem_inter, mem_union, mem_singleton, mem_insert]; grind)))

inductive PauseN77 : Prop
  | go

theorem three_free {a b y : Fin N} {S1 S2 T E F R : Finset (Fin N)}
    (I' : ∀ x, x ∈ S1 → x ∈ S2 → x = a ∨ x = b) (TS' : ∀ x, x ∈ T → x ∈ S2 → x = a ∨ x = b)
    (ES : ∀ x, x ∈ E → x ∈ S2) (FS : ∀ x, x ∈ F → x ∈ S2) (RS : ∀ x, x ∈ R → x ∈ S2)
    (aE : a ∉ E) (aF : a ∉ F) (bF : b ∉ F) (ER : ∀ x, x ∈ E → x ∉ R)
    (FR : ∀ x, x ∈ F → x ∈ R → x = y) :
    ∀ x ∈ E.erase b ∪ F.erase y ∪ (S1 ∪ S2 ∪ T)ᶜ, x ∉ S1 ∧ x ∉ R ∧ x ∉ T := (by
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · have : x ∈ S2 ∧ x ≠ a ∧ x ≠ b ∧ x ∉ R := by
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨h1, h2⟩ := mem_erase.mp hx
        exact ⟨ES x h2, fun e => aE (e ▸ h2), h1, ER x h2⟩
      · obtain ⟨h1, h2⟩ := mem_erase.mp hx
        exact ⟨FS x h2, fun e => aF (e ▸ h2), fun e => bF (e ▸ h2), fun h => h1 (FR x h2 h)⟩
    exact ⟨fun h => (I' x h this.1).elim this.2.1 this.2.2.1, this.2.2.2,
      fun h => (TS' x h this.1).elim this.2.1 this.2.2.1⟩
  · rw [mem_compl, mem_union, mem_union, not_or, not_or] at hx
    exact ⟨hx.1.1, fun h => hx.1.2 (RS x h), hx.2⟩)

inductive PauseN78 : Prop
  | go

theorem state_step {i : ℕ} (hk : 4 ≤ k) (hN : N = (k - 1) * n + (m - 1) / 2) (hmn : m ≤ n)
    (hi : 1 ≤ i) (him : i + 4 ≤ m) (nr : ¬ HasCycle N k n col true) (h : State col k n m i) :
    State col k n m (i + 2) := (by
  have e1 : n - 1 - i = 1 + (1 + (n - 1 - (i + 2))) := by clear * - hmn him; omega
  have e2 : i + 3 + (n - 1 - (i + 2)) = n := by clear * - hmn him; omega
  have hr : 1 ≤ n - 1 - (i + 2) := by clear * - hmn him; omega
  have k2 : 2 ≤ k := by clear * - hk; omega
  obtain ⟨a, a0, b, b0, u, v, S1, S2, T, P1, P2, P3, P4, Q, I, BT, uS, vS, TS, bT, aT, c⟩ := h
  rw [e1] at Q
  have a0b := P3.ne k2 hi
  have a0b0 := P4.ne k2 hi
  have uv := BT.ne k2 hi
  have bS := P1.right_mem
  have b0S := P4.right_mem
  have uT := BT.left_mem
  have vT := BT.right_mem
  obtain ⟨z, y, E, F, R, cE, cF, rE, rF, q, bE, bF, bR, yF, yE, iz, aE, aF, ya, ER, FR, Sm⟩ :=
    three_cut hk hr Q
  have yR := q.left_mem
  have I' : ∀ x, x ∈ S1 → x ∈ S2 → x = a0 ∨ x = b0 := fun x h h' => by
    have : x ∈ S1 ∩ S2 := mem_inter.mpr ⟨h, h'⟩
    rw [I] at this; simpa only [mem_insert, mem_singleton] using this
  have TS' : ∀ x, x ∈ T → x ∈ S2 → x = a0 ∨ x = b0 := fun x h h' => by
    simpa only [mem_insert, mem_singleton] using TS (mem_inter.mpr ⟨h, h'⟩)
  have ES : ∀ x, x ∈ E → x ∈ S2 := fun x h => (Sm x).mpr (Or.inl h)
  have FS : ∀ x, x ∈ F → x ∈ S2 := fun x h => (Sm x).mpr (Or.inr (Or.inl h))
  have RS : ∀ x, x ∈ R → x ∈ S2 := fun x h => (Sm x).mpr (Or.inr (Or.inr h))
  have b0y : b0 ≠ y := fun h => yE (h ▸ bE)
  have yS : y ∉ S1 := fun h => (I' y h (RS y yR)).elim ya b0y.symm
  have bR' : b ∉ R := fun h => (I' b bS (RS b h)).elim a0b.symm (fun e => bR (e ▸ h))
  have by' : b ≠ y := fun h => bR' (h ▸ yR)
  have cD := three_room hk hN hmn him P1.card Q.card I a0b0 cE cF bE yF iz ES FS c
  have P : Pair col k b b0 y z (E.erase b0 ∪ F.erase y ∪ (S1 ∪ S2 ∪ T)ᶜ)
      (E.erase b0) (F.erase y) :=
    ⟨subset_union_left.trans subset_union_left, subset_union_right.trans subset_union_left,
      by rw [card_erase_of_mem bE, cE], by rw [card_erase_of_mem yF, cF], iz,
      Or.inr (by rw [insert_erase bE]; exact rE), by rw [insert_erase yF]; exact rF⟩
  have DD := three_free I' TS' ES FS RS aE aF bF ER FR
  generalize E.erase b0 ∪ F.erase y ∪ (S1 ∪ S2 ∪ T)ᶜ = D at cD P DD
  have uS' := uS
  have vS' := vS
  rw [mem_union, not_or] at uS' vS'
  have bu : b ≠ u := fun h => uS'.1 (h ▸ bS)
  have bv : b ≠ v := fun h => vS'.1 (h ▸ bS)
  have b0u : b0 ≠ u := fun h => uS'.1 (h ▸ b0S)
  have b0v : b0 ≠ v := fun h => vS'.1 (h ▸ b0S)
  have yu : y ≠ u := fun h => uS'.2 (h ▸ RS y yR)
  have yv : y ≠ v := fun h => vS'.2 (h ▸ RS y yR)
  have DD2 : ∀ x, x ∈ insert u (insert v D) → x ∉ S1 ∧ x ∉ R := by
    intro x hx
    rcases mem_insert.mp hx with e | hx
    · rw [e]; exact ⟨uS'.1, fun h => uS'.2 (RS u h)⟩
    · rcases mem_insert.mp hx with e | hx
      · rw [e]; exact ⟨vS'.1, fun h => vS'.2 (RS v h)⟩
      · exact ⟨(DD x hx).1, (DD x hx).2.1⟩
  have no : ¬ Three3 col k b y (insert u (insert v D)) := by
    refine three_no hk hr P3 q I' RS bR yS bR' DD2 ?_
    rw [e2]
    exact nr
  have nd : ∀ p, p ≠ y → p ≠ u → p ≠ v → [p, y, u, v].Nodup := by
    intro p h1 h2 h3
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨h1, h2, h3⟩, ⟨yu, yv⟩, uv⟩
  rcases local_ext hk cD (fun h => (DD b h).1 bS) (fun h => (DD b0 h).1 b0S)
    (fun h => (DD y h).2.1 yR) (fun h => (DD u h).2.2 uT) (fun h => (DD v h).2.2 vT)
    (nd b by' bu bv) (nd b0 b0y b0u b0v) P no with X | X
  · exact three_ext_state hk hi P1 P2 P3 P4 q RS I ya bR BT uS vS TS bT aT c DD X
  · exact three_ext_state hk hi P1 P2 P3 P4 q RS I ya bR BT.symm vS uS TS bT aT c DD X)


inductive PauseN79 : Prop
  | go

theorem build (hk : 4 ≤ k) : Build k := (by
  intro n m hn hm hmn col h nr _
  have go : ∀ j i : ℕ, 1 ≤ i → i + 2 * j + 2 ≤ m → State col k n m i → State col k n m (i + 2 * j) := by
    intro j
    induction j with
    | zero => intro i _ _ h; simpa using h
    | succ j ih =>
      intro i hi l s
      have := ih (i + 2) (by omega) (by omega) (state_step hk rfl hmn hi (by omega) nr s)
      rwa [show i + 2 * (j + 1) = i + 2 + 2 * j by ring]
  refine state_finish hk rfl hm hmn ?_
  rcases Nat.mod_two_eq_zero_or_one m with e | e
  · have := go ((m - 4) / 2) 2 (by omega) (by omega) (base_even hk rfl hn hm hmn e h nr)
    rwa [show 2 + 2 * ((m - 4) / 2) = m - 2 by omega] at this
  · have := go ((m - 3) / 2) 1 (by omega) (by omega) (base_odd hk rfl hn hm hmn e h nr)
    rwa [show 1 + 2 * ((m - 3) / 2) = m - 2 by omega] at this)

end Moves

section LowerBound

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-1806.07720.R1.H2.R1.lean (via LTS Wiki)
/-- Two edges of a loose cycle that share a position are consecutive, and the shared
position is the last vertex of one and the first vertex of the other. -/
theorem shared_position {c m i i' j j' : ℕ} (hc : 2 ≤ c) (hi : i < m) (hi' : i' < m)
    (hj : j ≤ c) (hj' : j' ≤ c) (hne : i ≠ i')
    (h : (i * c + j) % (c * m) = (i' * c + j') % (c * m)) :
    (j = 0 ∧ j' = c) ∨ (j = c ∧ j' = 0) := (by
  have bound : ∀ a b : ℕ, a < m → b ≤ c → a * c + b ≤ c * m := by
    intro a b ha hb
    have : (a + 1) * c ≤ m * c := Nat.mul_le_mul_right c ha
    nlinarith
  have hb := bound i j hi hj
  have hb' := bound i' j' hi' hj'
  -- reduce the two residues
  have red : ∀ a b : ℕ, a < m → b ≤ c → a * c + b ≤ c * m →
      ((a * c + b) % (c * m) = a * c + b ∧ a * c + b < c * m) ∨
      ((a * c + b) % (c * m) = 0 ∧ a * c + b = c * m) := by
    intro a b _ _ hle
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl ⟨Nat.mod_eq_of_lt hlt, hlt⟩
    · exact Or.inr ⟨by rw [heq, Nat.mod_self], heq⟩
  -- equal values with distinct quotients
  have eqcase : ∀ a a' b b' : ℕ, a < a' → b ≤ c → b' ≤ c → a * c + b = a' * c + b' →
      b = c ∧ b' = 0 := by
    intro a a' b b' haa hb hb' he
    have : (a + 1) * c ≤ a' * c := Nat.mul_le_mul_right c haa
    constructor <;> nlinarith
  have topcase : ∀ a b : ℕ, a < m → b ≤ c → a * c + b = c * m → b = c := by
    intro a b ha hb he
    have : (a + 1) * c ≤ m * c := Nat.mul_le_mul_right c ha
    nlinarith
  have zerocase : ∀ a b : ℕ, a * c + b = 0 → b = 0 := by
    intro a b he; omega
  rcases red i j hi hj hb with ⟨r1, l1⟩ | ⟨r1, e1⟩ <;>
    rcases red i' j' hi' hj' hb' with ⟨r2, l2⟩ | ⟨r2, e2⟩
  · rw [r1, r2] at h
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact Or.inr (eqcase i i' j j' hlt hj hj' h)
    · have := eqcase i' i j' j hlt hj' hj h.symm
      exact Or.inl ⟨this.2, this.1⟩
  · rw [r1, r2] at h
    exact Or.inl ⟨zerocase i j h, topcase i' j' hi' hj' e2⟩
  · rw [r1, r2] at h
    exact Or.inr ⟨topcase i j hi hj e1, zerocase i' j' h.symm⟩
  · exfalso
    apply hne
    have h1 : i * c + j = i' * c + j' := by rw [e1, e2]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := eqcase i i' j j' hlt hj hj' h1
      have t1 := topcase i' j' hi' hj' e2
      omega
    · have := eqcase i' i j' j hlt hj' hj h1.symm
      have t1 := topcase i j hi hj e1
      omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-1806.07720.R1.H2.R1.lean (via LTS Wiki)
/-- The classical lower bound: below `(k - 1) n + ⌊(m - 1) / 2⌋` vertices, colour a `k`-set
true exactly when all its vertices lie below `(k - 1) n - 1`. A true `n`-cycle would need
`(k - 1) n` distinct small vertices, and a false `m`-cycle needs a large vertex in each of its
`m` edges while each vertex lies in at most two edges, so `m ≤ 2 ⌊(m - 1) / 2⌋`. -/
theorem lower_bound {k n m N : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hN : N < (k - 1) * n + (m - 1) / 2) : ¬ RamseyProp k n m N := (by
  classical
  have hLpos : 1 ≤ (k - 1) * n := by
    have : 1 * 1 ≤ (k - 1) * n := Nat.mul_le_mul (by omega) hn
    omega
  let col (e : Finset (Fin N)) : Bool := decide (∀ v ∈ e, v.val + 1 < (k - 1) * n)
  intro h
  rcases h col with ⟨f, inj, edges⟩ | ⟨f, inj, edges⟩
  · -- a true cycle uses (k - 1) n distinct vertices, all below (k - 1) n - 1
    have small (v : Fin ((k - 1) * n)) : (f v.val).val + 1 < (k - 1) * n := by
      have hq : v.val / (k - 1) < n := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have h1 := v.isLt
        have h2 : (k - 1) * n = n * (k - 1) := Nat.mul_comm _ _
        omega
      have red := edges (v.val / (k - 1)) hq
      have allSmall := of_decide_eq_true red
      apply allSmall (f v.val)
      apply Finset.mem_image.mpr
      refine ⟨v.val % (k - 1), Finset.mem_range.mpr (by
        have := Nat.mod_lt v.val (show 0 < k - 1 by omega); omega), ?_⟩
      congr 1
      rw [Nat.div_add_mod']
      exact Nat.mod_eq_of_lt v.isLt
    let enc (v : Fin ((k - 1) * n)) : Fin ((k - 1) * n - 1) :=
      ⟨(f v.val).val, by have := small v; omega⟩
    have inject : Function.Injective enc := by
      intro v w eq
      apply Fin.ext
      exact inj v.isLt w.isLt (Fin.ext (congrArg (fun z : Fin ((k - 1) * n - 1) => z.val) eq))
    have impossible := Fintype.card_le_of_injective enc inject
    simp only [Fintype.card_fin] at impossible
    omega
  · -- every false edge has a vertex at least (k - 1) n - 1
    have hit (i : Fin m) : ∃ j : Fin k,
        (k - 1) * n ≤ (f ((i.val * (k - 1) + j.val) % ((k - 1) * m))).val + 1 := by
      by_contra! none
      have c := edges i.val i.isLt
      have allSmall : ∀ v ∈ (Finset.range k).image
          (fun j => f ((i.val * (k - 1) + j) % ((k - 1) * m))), v.val + 1 < (k - 1) * n := by
        intro v hv
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        exact none ⟨j, Finset.mem_range.mp hj⟩
      have : col ((Finset.range k).image
          (fun j => f ((i.val * (k - 1) + j) % ((k - 1) * m)))) = true :=
        decide_eq_true allSmall
      rw [this] at c
      exact Bool.noConfusion c
    choose J hJ using hit
    let pos (i : Fin m) : ℕ := (i.val * (k - 1) + (J i).val) % ((k - 1) * m)
    have hJ' (i : Fin m) : (k - 1) * n ≤ (f (pos i)).val + 1 := hJ i
    let enc (i : Fin m) : Fin (N - ((k - 1) * n - 1)) × Bool :=
      (⟨(f (pos i)).val - ((k - 1) * n - 1), by have := (f (pos i)).isLt; have := hJ' i; omega⟩,
        decide ((J i).val = 0))
    have inject : Function.Injective enc := by
      intro i i' eq
      by_contra hne
      have hne' : i.val ≠ i'.val := fun e => hne (Fin.ext e)
      have e1 := congrArg Prod.fst eq
      have e2 := congrArg Prod.snd eq
      simp only [enc, Fin.mk.injEq] at e1 e2
      have hv : (f (pos i)).val = (f (pos i')).val := by
        have := hJ' i; have := hJ' i'; omega
      have hp : pos i = pos i' := by
        have hm : 0 < (k - 1) * m := Nat.mul_pos (by omega) (by have := i.isLt; omega)
        exact inj (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) (Fin.ext hv)
      have hsh := shared_position (c := k - 1) (m := m) (i := i.val) (i' := i'.val)
        (j := (J i).val) (j' := (J i').val) (by omega) i.isLt i'.isLt
        (by have := (J i).isLt; omega) (by have := (J i').isLt; omega) hne'
        (by simpa only [pos, Nat.mul_comm (k - 1) m] using hp)
      rcases hsh with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a, b] at e2; simp at e2; omega
      · rw [a, b] at e2; simp at e2; omega
    have card := Fintype.card_le_of_injective enc inject
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at card
    omega)

end LowerBound

section Transport

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-1806.07720.R1.lean (via LTS Wiki)
theorem cycle_push {M N k n : ℕ} (e : Fin M ↪ Fin N) (col : Finset (Fin N) → Bool)
    {b : Bool} (h : HasCycle M k n (fun s => col (s.image e)) b) : HasCycle N k n col b := (by
  obtain ⟨f,inj,edges⟩ := h
  refine ⟨fun v => e (f v), ?_, ?_⟩
  · intro x hx y hy eq
    exact inj hx hy (e.injective eq)
  intro i hi
  simpa only [Finset.image_image,Function.comp_def] using edges i hi)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-1806.07720.R1.lean (via LTS Wiki)
theorem reverse_cycle {N k n : ℕ} (col : Finset (Fin N) → Bool) {b : Bool}
    (h : HasCycle N k n (fun s => !(col s)) b) : HasCycle N k n col (!b) := (by
  obtain ⟨f,inj,edges⟩ := h
  refine ⟨f,inj,fun i hi => ?_⟩
  simpa using congrArg Bool.not (edges i hi))

end Transport
section Loose
open Finset
variable {N k : ℕ}


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
def cat (d : ℕ) (f g : ℕ → Fin N) (j : ℕ) :=
  if j < d then f j else g (j-d)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
lemma join {A B : Edge N} {d e : ℕ} {x y : Fin N} {f g : ℕ → Fin N}
    (p : 0 < d) (a : block d f A x) (b : block e g B y) (s : Disjoint A B) :
    block (d+e) (cat d f g) (A∪B) x := (by
  obtain ⟨af,rfl,xh⟩ := a
  obtain ⟨bg,rfl,yh⟩ := b
  have ne {i j} (hi : i < d) (hj : j < e) : f i ≠ g j := by
    intro q
    exact disjoint_left.mp s (mem_image.mpr ⟨i,mem_range.mpr hi,q⟩)
      (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩)
  refine ⟨?_,?_,by simp [cat,p,xh]⟩
  · intro i l j r h
    simp only [Set.mem_Iio] at l r
    unfold cat at h
    split_ifs at h with u v w
    · exact af u v h
    · exact False.elim (ne u (by omega : j-d<e) h)
    · exact False.elim (ne w (by omega : i-d<e) h.symm)
    · have := bg (show i-d < e by omega) (show j-d < e by omega) h
      omega
  · ext z
    simp only [mem_image,mem_range,mem_union]
    constructor
    · rintro ⟨i,m,rfl⟩
      unfold cat
      split
      · exact Or.inl ⟨i,by omega,rfl⟩
      · exact Or.inr ⟨i-d,by omega,rfl⟩
    · rintro (⟨i,m,rfl⟩|⟨i,m,rfl⟩)
      · exact ⟨i,by omega,if_pos m⟩
      · exact ⟨d+i,by omega,by simp [cat]⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
def clear (N k : ℕ) (c : Colour N) := ∀ b, ¬ HasCycle N k 4 c b

variable {c : Colour N} {b : Bool} {A B C D : Edge N}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
lemma four {d : ℕ} (p : 0 < d) (h : clear N (d+1) c)
    (a : A.card=d+1) (b' : B.card=d+1) (c' : C.card=d+1) (e : D.card=d+1)
    (ac : Disjoint A C) (bd : Disjoint B D)
    {x y z w : Fin N} (ax : A ∩ D = {x}) (ay : A ∩ B = {y})
    (bz : B ∩ C = {z}) (cw : C ∩ D = {w})
    (ca : c A=b) (cb : c B=b) (cc : c C=b) (cd : c D=b) : False := (by
  have mem {E F : Edge N} {u} (s : E∩F={u}) : u∈E ∧ u∈F :=
    mem_inter.mp (by rw [s];simp)
  have xx := mem ax
  have yy := mem ay
  have zz := mem bz
  have ww := mem cw
  have one {E F : Edge N} {u} (s : E∩F={u}) : Disjoint (E.erase u) F := by
    apply disjoint_left.mpr
    intro v r t
    have q := mem_inter.mpr ⟨(mem_erase.mp r).2,t⟩
    rw [s,mem_singleton] at q
    exact (mem_erase.mp r).1 q
  have sub {E F : Edge N} {u v : Fin N} (s : Disjoint E F) :
      Disjoint (E.erase u) (F.erase v) := s.mono (erase_subset _ _) (erase_subset _ _)
  have pair {E F : Edge N} {u v : Fin N} (s : E∩F={u}) :
      Disjoint (E.erase u) (F.erase v) := (one s).mono_right (erase_subset _ _)
  have ax' : x ∈ A.erase y := mem_erase.mpr
    ⟨fun e => disjoint_left.mp bd (e.symm ▸ yy.2) xx.2,xx.1⟩
  have by' : y ∈ B.erase z := mem_erase.mpr
    ⟨fun e => disjoint_left.mp ac yy.1 (e.symm ▸ zz.2),yy.2⟩
  have cz' : z ∈ C.erase w := mem_erase.mpr
    ⟨fun e => disjoint_left.mp bd zz.1 (e.symm ▸ ww.2),zz.2⟩
  have dw' : w ∈ D.erase x := mem_erase.mpr
    ⟨fun e => disjoint_left.mp ac (e.symm ▸ xx.1) ww.1,ww.2⟩
  obtain ⟨f,s⟩ := enumerate (by rw [card_erase_of_mem yy.1,a,Nat.add_sub_cancel] : (A.erase y).card=d) ax'
  obtain ⟨g,t⟩ := enumerate (by rw [card_erase_of_mem zz.1,b',Nat.add_sub_cancel] : (B.erase z).card=d) by'
  obtain ⟨j,u⟩ := enumerate (by rw [card_erase_of_mem ww.1,c',Nat.add_sub_cancel] : (C.erase w).card=d) cz'
  obtain ⟨l,v⟩ := enumerate (by rw [card_erase_of_mem xx.2,e,Nat.add_sub_cancel] : (D.erase x).card=d) dw'
  have m := join (by omega : 0<d+d) (join p s t (pair ay)) (join p u v (pair cw))
    (disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨sub ac,
      (pair (by rw [inter_comm];exact ax : D∩A={x})).symm⟩,
      disjoint_union_right.mpr ⟨pair bz,sub bd⟩⟩)
  let r := cat (d+d) (cat d f g) (cat d j l)
  apply h b
  refine ⟨r,by rw [Nat.add_sub_cancel,show d*4=d+d+(d+d) by omega];exact m.1,?_⟩
  intro i hi
  rw [Nat.add_sub_cancel]
  have face {P : Edge N} {i : ℕ} {q : ℕ → Fin N} {a b : Fin N} (e : block d q (P.erase b) a)
      (hb : b∈P) (first : ∀ k, k<d → r ((i*d+k)%(d*4)) = q k)
      (last : r ((i*d+d)%(d*4)) = b) :
      (range (d+1)).image (fun k => r ((i*d+k)%(d*4))) = P := by
    rw [range_add_one,image_insert,last,image_congr (g:=q) (fun k m => first k (mem_range.mp m)),e.2.1,
      insert_erase hb]
  interval_cases i
  · rw [face (i:=0) s yy.1 ?_ ?_]; exact ca
    · intro k hk
      rw [Nat.mod_eq_of_lt (by omega : 0*d+k<d*4)]
      unfold r cat;split_ifs <;> first | omega | (congr 1; omega)
    · rw [Nat.mod_eq_of_lt (by omega : 0*d+d<d*4)]
      apply Eq.trans _ t.2.2
      unfold r cat;split_ifs <;> first | omega | (congr 1; omega)
  · rw [face (i:=1) t zz.1 ?_ ?_]; exact cb
    · intro k hk
      rw [Nat.mod_eq_of_lt (by omega : 1*d+k<d*4)]
      unfold r cat;split_ifs <;> first | omega | (congr 1; omega)
    · rw [Nat.mod_eq_of_lt (by omega : 1*d+d<d*4)]
      apply Eq.trans _ u.2.2
      unfold r cat;split_ifs <;> first | omega | (congr 1; omega)
  · rw [face (i:=2) u ww.1 ?_ ?_]; exact cc
    · intro k hk
      rw [Nat.mod_eq_of_lt (by omega : 2*d+k<d*4)]
      unfold r cat;split_ifs <;> first | omega | (congr 1; omega)
    · rw [Nat.mod_eq_of_lt (by omega : 2*d+d<d*4)]
      apply Eq.trans _ v.2.2
      unfold r cat;split_ifs <;> first | omega | (congr 1; omega)
  · rw [face (i:=3) v xx.2 ?_ ?_]; exact cd
    · intro k hk
      rw [Nat.mod_eq_of_lt (by omega : 3*d+k<d*4)]
      unfold r cat;split_ifs <;> first | omega | (congr 1; omega)
    · rw [show 3*d+d=d*4 by omega,Nat.mod_self]
      apply Eq.trans _ s.2.2
      unfold r cat;split_ifs <;> omega)

inductive PauseN80 : Prop
  | go

/-- The trivial types `Pause1`, `Pause2`, ... carry no mathematics. Lean checks proofs in parallel, and
declaring an inductive type waits for the proofs before it, which keeps the memory peak low. -/
inductive Pause1 : Prop
  | go


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
def Mixed (k : ℕ) (c : Colour N) (U : Edge N) :=
  ∃ P Q : Edge N, P⊆U ∧ Q⊆U ∧ P.card=k ∧ Q.card=k ∧ c P ≠ c Q

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
lemma extract (m : Mixed k c A) :
    ∃ (P : Edge N) (x y : Fin N), insert x (insert y P) ⊆ A ∧
      P.card+1=k ∧ x∉P ∧ y∉P ∧ x≠y ∧ c (insert x P) ≠ c (insert y P) := (by
  obtain ⟨U,W,a,b,h,l,n⟩ := m
  obtain ⟨S,T,p,q,s,t,u,r⟩ := exchange (h.trans l.symm) n
  have st : (S\T).card=1 := by
    have g := card_union_add_card_inter S T
    have j := card_sdiff_add_card_inter S T
    omega
  have ts : (T\S).card=1 := by
    have g := card_union_add_card_inter S T
    have j := card_sdiff_add_card_inter T S
    rw [inter_comm] at j
    omega
  obtain ⟨x,hx⟩ := card_eq_one.mp st
  obtain ⟨y,hy⟩ := card_eq_one.mp ts
  obtain ⟨xs,xt⟩ := mem_sdiff.mp (show x∈S\T by simp [hx])
  obtain ⟨yt,ys⟩ := mem_sdiff.mp (show y∈T\S by simp [hy])
  have j : insert x (S∩T)=S := by
    rw [←singleton_union,←hx,sdiff_union_inter]
  have g : insert y (S∩T)=T := by
    rw [←singleton_union,←hy,inter_comm,sdiff_union_inter]
  have v : U∪W ⊆ A := union_subset a b
  refine ⟨S∩T,x,y,insert_subset (v (p xs)) (by rw [g]; exact q.trans v),?_,
    fun z => xt (mem_inter.mp z).2,fun z => ys (mem_inter.mp z).1,fun z => xt (z.symm ▸ yt),?_⟩
  · have cc := card_union_add_card_inter S T
    omega
  · rwa [j,g])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
lemma global_mixed (k : ℕ) (hk : 3≤k) (hN : N=(k-1)*4+1) (h : clear N k c) :
    Mixed k c univ := (by
  let d := k-1
  have p : 2≤d := by unfold d;omega
  have n : N=d*4+1 := hN
  let f (a : ℕ) : Fin N := ⟨a%N,Nat.mod_lt _ (by omega)⟩
  have fi : Set.InjOn f (Set.Iio (d*4)) := by
    intro a u b v e
    rw [Set.mem_Iio] at u v
    have z : a%N=b%N := congrArg Fin.val e
    rwa [Nat.mod_eq_of_lt (by omega : a<N),Nat.mod_eq_of_lt (by omega : b<N)] at z
  let E (i : ℕ) := (range k).image fun j => f ((i*d+j)%(d*4))
  have g (i) (l : i<4) : (E i).card=k := by
    unfold E
    rw [card_image_of_injOn,card_range]
    intro a u b v e
    simp only [coe_range,Set.mem_Iio] at u v
    have ok (j) : (i*d+j)%(d*4) ∈ Set.Iio (d*4) := Nat.mod_lt _ (by omega)
    have z := fi (ok a) (ok b) e
    have k' : k=d+1 := by unfold d;omega
    have r (j) (y : j<k) : (i*d+j)%(d*4) = if i*d+j=d*4 then 0 else i*d+j := by
      split
      · rw [‹i*d+j=d*4›,Nat.mod_self]
      exact Nat.mod_eq_of_lt (by interval_cases i <;>omega)
    rw [r _ u,r _ v] at z
    split_ifs at z <;> omega
  by_contra none
  apply h (c (E 0))
  refine ⟨f,fi,?_⟩
  intro i l
  by_contra bad
  exact none ⟨E i,E 0,subset_univ _,subset_univ _,g i l,g _ (by decide : 0<4),bad⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
lemma mix_of {U W : Edge N} (e : A.card=k) (f : B.card=k) (n : c A ≠ c B)
    (g : C.card=k) (j : D.card=k) (t : c C ≠ c D)
    (a : A⊆U) (b : B⊆U) (d : C⊆W) (l : D⊆W) (p : Disjoint U W) :
    ∃ U W, Mixed k c U ∧ Mixed k c W ∧ Disjoint U W :=
  ⟨U,W,⟨A,B,a,b,e,f,n⟩,⟨C,D,d,l,g,j,t⟩,p⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
lemma mix_two (e : A.card=k) (f : B.card=k) (n : c A ≠ c B)
    (g : C.card=k) (j : D.card=k) (t : c C ≠ c D)
    (p : Disjoint (A∪B) (C∪D)) :
    ∃ U W, Mixed k c U ∧ Mixed k c W ∧ Disjoint U W :=
  mix_of e f n g j t subset_union_left subset_union_right subset_union_left subset_union_right p

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
lemma split_set (U : Edge N) (m : ℕ) (h : 2*m≤U.card) :
    ∃ X Y : Edge N, X⊆U ∧ Y⊆U ∧ X.card=m ∧ Y.card=m ∧ Disjoint X Y := (by
  obtain ⟨X,a,b⟩ := exists_subset_card_eq (show m≤U.card by omega)
  have l : m ≤ (U\X).card := by rw [card_sdiff_of_subset a];omega
  obtain ⟨Y,q,r⟩ := exists_subset_card_eq l
  exact ⟨X,Y,a,q.trans sdiff_subset,b,r,disjoint_left.mpr (fun _ x y => (mem_sdiff.mp (q y)).2 x)⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
lemma opposite {a b c : Bool} (h : a≠c) (g : b≠c) : a=b := (by
  cases a <;> cases b <;> cases c <;> simp_all)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
set_option maxHeartbeats 1000000 in
lemma exclusive (h : ¬ ∃ U W, Mixed k c U ∧ Mixed k c W ∧ Disjoint U W)
    {P X Y : Edge N} {x y z : Fin N}
    (a : P.card+1=k) (b : X.card+1=k) (g : Y.card+1=k)
    (j : x∉P) (l : y∉P) (ne : x≠y)
    (w : Disjoint (insert z (X∪Y)) (insert x (insert y P))) (d : Disjoint X Y)
    (zx : z∉X) (zy : z∉Y)
    (n : c (insert x P) ≠ c (insert y P))
    (e : c (insert z X) = c (insert y P)) (f : c (insert z Y) = c (insert y P)) :
    c (insert y X) = c (insert y P) := (by
  have s := disjoint_left.mp w
  have o := disjoint_left.mp d
  simp only [mem_insert,mem_union] at s
  have p : y∉X := by grind
  have q : x∉Y := by grind
  by_contra bad
  apply h
  by_cases r : c (insert x Y) = c (insert y P)
  · apply mix_two (A:=insert y X) (B:=insert z X) (C:=insert x P) (D:=insert x Y)
      (by rw [card_insert_of_notMem p,b]) (by rw [card_insert_of_notMem zx,b])
      (by rwa [e]) (by rw [card_insert_of_notMem j,a]) (by rw [card_insert_of_notMem q,g])
      (by rwa [r])
    apply disjoint_left.mpr
    intro v u m
    simp only [mem_insert,mem_union] at u m
    grind
  apply mix_two (A:=insert y X) (B:=insert y P) (C:=insert x Y) (D:=insert z Y)
    (by rw [card_insert_of_notMem p,b]) (by rw [card_insert_of_notMem l,a]) bad
    (by rw [card_insert_of_notMem q,g]) (by rw [card_insert_of_notMem zy,g]) (by rwa [f])
  apply disjoint_left.mpr
  intro v u m
  simp only [mem_insert,mem_union] at u m
  grind)

inductive Pause2 : Prop
  | go

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
set_option maxHeartbeats 1000000 in
lemma shared (h : clear N k c) (hk : 3 ≤ k)
    {P X Y R : Edge N} {y m v w : Fin N}
    (a : P.card+1=k) (b : X.card+1=k) (g : Y.card+1=k) (l : R.card+2=k)
    (j : y∉P) (p : m∈P) (q : v∈X) (r : w∈Y)
    (d : Disjoint (X∪Y∪R) (insert y P)) (e : Disjoint X Y)
    (s : Disjoint R (X∪Y))
    (cc : c (insert y P) = c (insert y X))
    (dd : c (insert y P) = c (insert v (insert w R))) :
    c (insert m Y) ≠ c (insert y P) := (by
  intro t
  have ds := disjoint_left.mp d
  have es := disjoint_left.mp e
  have ss := disjoint_left.mp s
  simp only [mem_insert,mem_union] at ds ss
  have k' : k=k-1+1 := by omega
  have hc : clear N (k-1+1) c := by rwa [←k']
  have va : v∉insert w R := by simp only [mem_insert];grind
  refine four (d:=k-1) (x:=m) (y:=y) (z:=v) (w:=w) (by omega) hc
    (A:=insert y P) (B:=insert y X) (C:=insert v (insert w R)) (D:=insert m Y)
    (by rw [card_insert_of_notMem j]; omega)
    (by rw [card_insert_of_notMem (by grind : y∉X)]; omega)
    (by rw [card_insert_of_notMem va,card_insert_of_notMem (by grind : w∉R)];omega)
    (by rw [card_insert_of_notMem (by grind : m∉Y)]; omega)
    ?_ ?_ ?_ ?_ ?_ ?_ rfl cc.symm dd.symm t
  · apply disjoint_left.mpr;intros; simp only [mem_insert] at *;grind
  · apply disjoint_left.mpr;intros; simp only [mem_insert] at *;grind
  all_goals ext; simp only [mem_insert,mem_inter,mem_singleton];grind)

inductive Pause3 : Prop
  | go

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
set_option maxHeartbeats 1000000 in
lemma two (hk : 3≤k) (n : N=(k-1)*4+1) (h : clear N k c) :
    ∃ U W, Mixed k c U ∧ Mixed k c W ∧ Disjoint U W := (by
  by_contra none
  obtain ⟨P,x,y,_,a,p,q,xy,e⟩ := extract (global_mixed k hk n h)
  have aux (x y : Fin N) (p : x∉P) (q : y∉P) (xy : x≠y)
      (e : c (insert x P) ≠ c (insert y P))
      (all : ∀ E : Edge N, E⊆(insert x (insert y P))ᶜ → E.card=k → c E=c (insert y P)) :
      False := by
    let V := insert x (insert y P)
    have sz : V.card = k+1 := by
      unfold V; rw [card_insert_of_notMem (by simp [xy,p]),card_insert_of_notMem q,a]
    have m : Vᶜ.card=3*k-4 := by rw [card_compl,Fintype.card_fin];clear * - sz n hk;omega
    obtain ⟨X,Y,u,v,s,t,d⟩ := split_set Vᶜ (k-1) (by clear * - m hk; omega)
    let R := Vᶜ\(X∪Y)
    have r : R.card+2=k := by
      unfold R;rw [card_sdiff_of_subset (union_subset u v),card_union_of_disjoint d];clear * - m s t hk;omega
    have rs : Disjoint R (X∪Y) := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
    have rw' : R⊆Vᶜ := sdiff_subset
    have sup : X∪Y∪R ⊆ Vᶜ := union_subset (union_subset u v) rw'
    have ds : Disjoint (X∪Y∪R) V := disjoint_compl_left.mono_left sup
    obtain ⟨z,l⟩ := card_pos.mp (by clear * - r hk; omega : 0<R.card)
    have zx := fun w : z∈X => disjoint_left.mp rs l (mem_union_left _ w)
    have zy := fun w : z∈Y => disjoint_left.mp rs l (mem_union_right _ w)
    have mx := all (insert z X) (insert_subset (rw' l) u) (by rw [card_insert_of_notMem zx];clear * - s hk;omega)
    have my := all (insert z Y) (insert_subset (rw' l) v) (by rw [card_insert_of_notMem zy];clear * - t hk;omega)
    have dw : Disjoint (insert z (X∪Y)) V :=
      ds.mono_left (insert_subset (mem_union_right _ l) subset_union_left)
    have hX : X.card+1=k := by clear * - s hk; omega
    have hY : Y.card+1=k := by clear * - t hk; omega
    have l1 := exclusive none a hX hY
      p q xy dw d zx zy e mx my
    have l2 := exclusive none a hY hX
      p q xy (by rw [union_comm]; exact dw) d.symm zy zx e my mx
    obtain ⟨i,hi⟩ := card_pos.mp (by clear * - hX hk; omega : 0<X.card)
    obtain ⟨j,hj⟩ := card_pos.mp (by clear * - hY hk; omega : 0<Y.card)
    have s1 := disjoint_left.mp rs
    have s2 := disjoint_left.mp d
    simp only [mem_union] at s1
    have md : Disjoint (X∪Y∪R) (insert y P) := ds.mono_right (subset_insert _ _)
    have gh : c (insert i (insert j R)) = c (insert y P) := by
      apply all
      · exact insert_subset (u hi) (insert_subset (v hj) rw')
      rw [card_insert_of_notMem (by simp only [mem_insert];grind : i∉insert j R),
        card_insert_of_notMem (by grind : j∉R)]
      clear * - r
      omega
    obtain ⟨b,hb⟩ := card_pos.mp (by clear * - a hk; omega : 0<P.card)
    obtain ⟨c',hc⟩ := card_pos.mp (show 0<(P.erase b).card by rw [card_erase_of_mem hb];clear * - a hk;omega)
    obtain ⟨cb,cp⟩ := mem_erase.mp hc
    have u1 := shared h hk a hX hY r q hb hi hj
      md d rs l1.symm gh.symm
    have u2 := shared h hk a hY hX r q cp hj hi
      (by rw [union_comm Y X];exact md) d.symm (by rw [union_comm];exact rs)
      l2.symm (by rw [insert_comm j i];exact gh.symm)
    have w := disjoint_left.mp md
    simp only [mem_insert,mem_union] at w
    apply none
    apply mix_two (A:=insert b Y) (B:=insert y Y) (C:=insert c' X) (D:=insert z X)
      (by rw [card_insert_of_notMem (by grind : b∉Y)];exact hY)
      (by rw [card_insert_of_notMem (by grind : y∉Y)];exact hY) (by rwa [l2])
      (by rw [card_insert_of_notMem (by grind : c'∉X)];exact hX)
      (by rw [card_insert_of_notMem zx];exact hX) (by rwa [mx])
    apply disjoint_left.mpr
    intro j a b
    simp only [mem_insert,mem_union] at a b
    grind
  let V := insert x (insert y P)
  have mix : Mixed k c V := by
    refine ⟨insert x P,insert y P,insert_subset (mem_insert_self _ _)
      ((subset_insert y P).trans (subset_insert _ _)),subset_insert _ _,?_,?_,e⟩
    · rw [card_insert_of_notMem p,a]
    · rw [card_insert_of_notMem q,a]
  have m : V.card=k+1 := by
    unfold V;rw [card_insert_of_notMem (by simp [xy,p]),card_insert_of_notMem q,a]
  obtain ⟨E,w,t⟩ := exists_subset_card_eq (show k≤Vᶜ.card by rw [card_compl,Fintype.card_fin];clear * - m n hk;omega)
  have all (D) (d : D⊆Vᶜ) (s : D.card=k) : c D=c E := by
    by_contra bad
    exact none ⟨V,Vᶜ,mix,⟨D,E,d,w,s,t,bad⟩,disjoint_compl_right⟩
  by_cases g : c E=c (insert y P)
  · exact aux x y p q xy e (fun D d s => (all D d s).trans g)
  have g' : c E=c (insert x P) := opposite g e
  apply aux y x q p xy.symm e.symm
  intro D v d
  rw [insert_comm] at v
  exact (all D v d).trans g')

inductive Pause4 : Prop
  | go

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
lemma slots (Z : Edge N) (m : ℕ) (n : Z.card=2*m+1) (f g : Edge N → Bool)
    (cross : ∀ X Y : Edge N, X⊆Z → Y⊆Z → X.card=m → Y.card=m → Disjoint X Y → f X ≠ g Y)
    (same : ∀ X : Edge N, X⊆Z → X.card=m → f X = g X) : False := (by
  obtain ⟨X,Y,u,v,x,y,d⟩ := split_set Z m (by omega)
  have diff : g X ≠ g Y := by rw [←same X u x]; exact cross X Y u v x y d
  obtain ⟨A,B,a,b,i,j,r,ne⟩ := exchange (f:=g) (x.trans y.symm) diff
  have le := union_subset u v
  have s := a.trans le
  have t := b.trans le
  have sz : (Z\(A∪B)).card=m := by rw [card_sdiff_of_subset (union_subset s t)]; omega
  have dis : Disjoint (Z\(A∪B)) (A∪B) := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  apply ne
  exact opposite (cross _ _ sdiff_subset s sz (i.trans x) (dis.mono_right subset_union_left)).symm
    (cross _ _ sdiff_subset t sz (j.trans x) (dis.mono_right subset_union_right)).symm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
def fits (E P : Edge N) (x y : Fin N) :=
  ∀ z, z=x ∨ z=y → ∃ i, E∩insert z P={i}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
lemma select {x y : Fin N} (P : Edge N) (a : c (insert x P)≠c (insert y P)) (b : Bool) :
    ∃ z, (z=x ∨ z=y) ∧ c (insert z P)=b := (by
  by_cases h : c (insert x P)=b
  · exact ⟨x,.inl rfl,h⟩
  exact ⟨y,.inr rfl,by by_contra g;exact a (opposite h g)⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
lemma cross (hk : 3≤k) (h : clear N k c)
    {x y u v : Fin N} {P Q : Edge N}
    (p : P.card+1=k) (q : Q.card+1=k) (px : x∉P) (py : y∉P) (qu : u∉Q) (qv : v∉Q)
    (dis : Disjoint (insert x (insert y P)) (insert u (insert v Q)))
    (s : c (insert x P) ≠ c (insert y P)) (t : c (insert u Q) ≠ c (insert v Q))
    (a : A.card=k) (b : B.card=k) (ab : Disjoint A B)
    (ap : fits A P x y) (aq : fits A Q u v) (bp : fits B P x y) (bq : fits B Q u v) :
    c A ≠ c B := (by
  intro eq
  obtain ⟨z,m,l⟩ := select P s (c A)
  obtain ⟨w,n,r⟩ := select Q t (c A)
  obtain ⟨i,ai⟩ := ap z m
  obtain ⟨j,aj⟩ := aq w n
  obtain ⟨o,bo⟩ := bp z m
  obtain ⟨e,be⟩ := bq w n
  rw [inter_comm] at bo
  have d : Disjoint (insert z P) (insert w Q) := by
    apply dis.mono <;> intro i hi <;> simp only [mem_insert] at * <;> grind
  have L : z∉P := by grind
  have R : w∉Q := by grind
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  exact four (d:=k) (by omega) h a (by rw [card_insert_of_notMem L,p]) b
    (by rw [card_insert_of_notMem R,q]) ab d aj ai bo be rfl l eq.symm r)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
set_option maxHeartbeats 1500000 in
lemma finish (hk : 3≤k) (n : N=(k-1)*4+1) (h : clear N k c) : False := (by
  obtain ⟨U,W,a,b,d⟩ := two hk n h
  obtain ⟨P,x,y,s,p,px,py,xy,e⟩ := extract a
  obtain ⟨Q,u,v,t,q,qu,qv,uv,g⟩ := extract b
  have dis := d.mono s t
  let T := insert x (insert y P) ∪ insert u (insert v Q)
  let Z := Tᶜ
  have sz : Z.card=2*(k-3)+1 := by
    unfold Z T
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint dis,
      card_insert_of_notMem (by simp [xy,px] : x∉insert y P),card_insert_of_notMem py,
      card_insert_of_notMem (by simp [uv,qu] : u∉insert v Q),card_insert_of_notMem qv]
    clear * - hk n p q
    omega
  obtain ⟨i,ip⟩ := card_pos.mp (by clear * - p hk; omega : 0<P.card)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<(P.erase i).card by rw [card_erase_of_mem ip];clear * - p hk;omega)
  obtain ⟨ji,jp⟩ := mem_erase.mp hj
  obtain ⟨l,lq⟩ := card_pos.mp (by clear * - q hk; omega : 0<Q.card)
  obtain ⟨m,hm⟩ := card_pos.mp (show 0<(Q.erase l).card by rw [card_erase_of_mem lq];clear * - q hk;omega)
  obtain ⟨ml,mq⟩ := mem_erase.mp hm
  let L (X : Edge N) := insert x (insert y (insert l X))
  let R (X : Edge N) := insert u (insert v (insert i X))
  let F (X : Edge N) := insert j (insert m X)
  have facts := disjoint_left.mp dis
  simp only [mem_insert] at facts
  have outside {X : Edge N} (r : X⊆Z) :
      ∀ z∈X, ¬ ((z=x ∨ z=y ∨ z∈P) ∨ z=u ∨ z=v ∨ z∈Q) := by
    intro z m
    simpa only [Z,T,mem_compl,mem_union,mem_insert] using r m
  have dataL (X : Edge N) (r : X⊆Z) (w : X.card=k-3) :
      (L X).card=k ∧ fits (L X) P x y ∧ fits (L X) Q u v := by
    have ox := outside r
    unfold L
    refine ⟨?_,?_,?_⟩
    · rw [card_insert_of_notMem (by clear * - ox facts xy lq;simp only [mem_insert];grind : x∉insert y (insert l (X))),
        card_insert_of_notMem (by clear * - ox facts lq;simp only [mem_insert];grind : y∉insert l (X)),
        card_insert_of_notMem (by clear * - ox lq;grind : l∉X)];clear * - w hk;omega
    · intro z hz
      refine ⟨z,?_⟩
      ext w
      clear * - hz ox px py xy facts lq
      simp only [mem_inter,mem_insert,mem_singleton]
      grind
    · intro z hz
      refine ⟨l,?_⟩
      ext w
      clear * - hz ox facts lq
      simp only [mem_inter,mem_insert,mem_singleton]
      grind
  have dataR (X : Edge N) (r : X⊆Z) (w : X.card=k-3) :
      (R X).card=k ∧ fits (R X) P x y ∧ fits (R X) Q u v := by
    have ox := outside r
    unfold R
    refine ⟨?_,?_,?_⟩
    · rw [card_insert_of_notMem (by clear * - ox facts uv ip;simp only [mem_insert];grind : u∉insert v (insert i (X))),
        card_insert_of_notMem (by clear * - ox facts ip;simp only [mem_insert];grind : v∉insert i (X)),
        card_insert_of_notMem (by clear * - ox ip;grind : i∉X)];clear * - w hk;omega
    · intro z hz
      refine ⟨i,?_⟩
      ext w
      clear * - hz ox facts ip
      simp only [mem_inter,mem_insert,mem_singleton]
      grind
    · intro z hz
      refine ⟨z,?_⟩
      ext w
      clear * - hz ox facts ip qu qv uv
      simp only [mem_inter,mem_insert,mem_singleton]
      grind
  have dataF (X : Edge N) (r : X⊆Z) (w : X.card=k-2) :
      (F X).card=k ∧ fits (F X) P x y ∧ fits (F X) Q u v := by
    have ox := outside r
    unfold F
    refine ⟨?_,?_,?_⟩
    · rw [card_insert_of_notMem (by clear * - ox facts jp mq;simp only [mem_insert];grind : j∉insert m (X)),
        card_insert_of_notMem (by clear * - ox mq;grind : m∉X)];clear * - w hk;omega
    · intro z hz
      refine ⟨j,?_⟩
      ext w
      clear * - hz ox facts jp mq
      simp only [mem_inter,mem_insert,mem_singleton]
      grind
    · intro z hz
      refine ⟨m,?_⟩
      ext w
      clear * - hz ox facts jp mq
      simp only [mem_inter,mem_insert,mem_singleton]
      grind
  have conflict {D E : Edge N}
      (r : D.card=k ∧ fits D P x y ∧ fits D Q u v)
      (w : E.card=k ∧ fits E P x y ∧ fits E Q u v) (de : Disjoint D E) : c D ≠ c E :=
    cross hk h p q px py qu qv dis e g r.1 w.1 de r.2.1 r.2.2 w.2.1 w.2.2
  apply slots Z (k-3) sz (fun X => c (L X)) (fun X => c (R X))
  · intro X Y r w i' j' d'
    apply conflict (dataL X r i') (dataR Y w j')
    have a' := outside r
    have b' := outside w
    have z' := disjoint_left.mp d'
    apply disjoint_left.mpr
    intro z a b
    simp only [L,R,mem_insert] at a b
    clear * - a b a' b' z' facts lq ip px py qu qv
    grind
  intro X r w
  have sz' : (Z\X).card=k-2 := by rw [card_sdiff_of_subset r];clear * - sz w hk;omega
  have a' := outside r
  have b' := outside (show Z\X⊆Z from sdiff_subset)
  have z' := disjoint_left.mp (show Disjoint (Z\X) X from disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2))
  have f := dataF (Z\X) sdiff_subset sz'
  apply opposite (c:=c (F (Z\X)))
  · apply conflict (dataL X r w) f
    apply disjoint_left.mpr
    intro z a b
    simp only [L,F,mem_insert] at a b
    clear * - a b a' b' z' facts lq jp mq ml px py
    grind
  apply conflict (dataR X r w) f
  apply disjoint_left.mpr
  intro z a b
  simp only [R,F,mem_insert] at a b
  clear * - a b a' b' z' facts ip jp mq ji qu qv
  grind)

inductive Pause5 : Prop
  | go

end Loose

section Pivot
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H2.lean (via LTS Wiki)
def home (d j : ℕ) := j=0 ∨ j=d ∨ j=2*d ∨ j=3*d

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H2.lean (via LTS Wiki)
instance (d j) : Decidable (home d j) := by unfold home;infer_instance

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H2.lean (via LTS Wiki)
def raw (d j : ℕ) := if home d j then j+1 else j+2*d+1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H2.lean (via LTS Wiki)
def perm (d j : ℕ) := raw d j % (4*d)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H2.lean (via LTS Wiki)
def part (d j : ℕ) := if j=0 ∨ j=d then j+1 else j+2*d+1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H2.lean (via LTS Wiki)
lemma rem {d i : ℕ} (h : i < 8*d) :
    i % (4*d) = if i < 4*d then i else i - 4*d := (by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H2.lean (via LTS Wiki)
lemma inj_perm {d : ℕ} (h : 2 ≤ d) : Set.InjOn (perm d) (Set.Iio (d*4)) := (by
  intro a p b q e
  simp only [Set.mem_Iio] at p q
  have bnd (x) (m : x < d*4) : raw d x < 8*d := by unfold raw;split <;> omega
  unfold perm at e
  rw [rem (bnd a p),rem (bnd b q)] at e
  by_cases aa : home d a <;> by_cases bb : home d b <;>
    simp only [raw,aa,bb,↓reduceIte] at e <;> unfold home at aa bb <;> split_ifs at e <;> omega)

inductive Pause6 : Prop
  | go

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H2.lean (via LTS Wiki)
def tri (d j : ℕ) :=
  if j=0 then 1 else if j=1 then 0 else if j=d+1 then 2*d else
  if j < 2*d then j else if j=2*d then d+1 else j+1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H2.lean (via LTS Wiki)
lemma tri_small {d j : ℕ} (h : 2 ≤ d) (u : j < d*3) : tri d j < 4*d := (by
  unfold tri;split_ifs <;>omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H2.lean (via LTS Wiki)
lemma inj_tri {d : ℕ} (h : 2 ≤ d) : Set.InjOn (tri d) (Set.Iio (d*3)) := (by
  intro a p b q e
  unfold tri at e
  split_ifs at e <;> omega)

inductive Pause7 : Prop
  | go

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H2.lean (via LTS Wiki)
lemma perm_part {d i j : ℕ} (h : 2 ≤ d) (l : i<4) (u : j ≤ d) :
    perm d ((i*d+j)%(d*4)) = (i*d+part d j)%(4*d) := (by
  by_cases w : i*d+j < d*4
  · rw [Nat.mod_eq_of_lt w]
    have t : home d (i*d+j) ↔ j=0 ∨ j=d := by
      unfold home;interval_cases i <;> omega
    unfold perm raw part
    by_cases a : j=0 ∨ j=d
    · rw [if_pos (t.mpr a),if_pos a,add_assoc]
    · rw [if_neg (mt t.mp a),if_neg a,add_assoc,add_assoc,add_assoc]
  have m : i=3 ∧ j=d := by interval_cases i <;>omega
  obtain ⟨rfl,z⟩ := m; subst j
  rw [show 3*d+d = d*4 by omega,Nat.mod_self]
  unfold perm raw part
  rw [if_pos (by unfold home;omega),if_pos (by omega),show 3*d+(d+1) = 1+4*d by omega,Nat.add_mod_right])

variable {d : ℕ} {α : Type} [DecidableEq α]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H2.lean (via LTS Wiki)
def face (d m i : ℕ) (f : ℕ → α) :=
  (range (d+1)).image fun j => f ((i*d+j)%(d*m))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H2.lean (via LTS Wiki)
lemma face0 (h : 2 ≤ d) (f : ℕ → α) :
    face d 3 0 (f ∘ tri d) = (range (d+1)).image f := (by
  have aux (j) (m : j < d+1) : tri d j = if j=0 then 1 else if j=1 then 0 else j := by
    unfold tri;split_ifs <;> omega
  ext x
  simp only [face,mem_image,mem_range,Function.comp_apply,zero_mul,zero_add]
  constructor
  · rintro ⟨j,m,rfl⟩
    rw [Nat.mod_eq_of_lt (by omega : j<d*3),aux j m]
    exact ⟨_,by split_ifs <;> omega,rfl⟩
  · rintro ⟨j,m,rfl⟩
    let y := if j=0 then 1 else if j=1 then 0 else j
    have l : y < d+1 := by by_cases a : j=0 <;> by_cases b : j=1 <;> simp [y,a,b] <;> omega
    refine ⟨y,l,?_⟩
    rw [Nat.mod_eq_of_lt (by omega : y<d*3),aux y l]
    congr 1
    by_cases a : j=0 <;> by_cases b : j=1 <;> simp [y,a,b] <;> omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H2.lean (via LTS Wiki)
lemma face1 (h : 2 ≤ d) (f : ℕ → α) :
    face d 3 1 (f ∘ tri d) = (range (d+1)).image (fun j => f (d+j)) := (by
  let swap (j : ℕ) := if j=1 then d else if j=d then 1 else j
  have sz (j) (m : j < d+1) : swap j < d+1 := by unfold swap;split_ifs <;>omega
  have eq (j) (m : j < d+1) : tri d ((1*d+j)%(d*3)) = d+swap j := by
    rw [Nat.mod_eq_of_lt (by omega : 1*d+j<d*3)]
    unfold tri swap;split_ifs <;>omega
  ext x
  simp only [face,mem_image,mem_range,Function.comp_apply]
  constructor
  · rintro ⟨j,m,rfl⟩
    rw [eq j m]
    exact ⟨_,sz j m,rfl⟩
  · rintro ⟨j,m,rfl⟩
    refine ⟨swap j,sz j m,?_⟩
    rw [eq _ (sz j m),show swap (swap j) = j by unfold swap;split_ifs <;>omega])

inductive Pause8 : Prop
  | go

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H2.lean (via LTS Wiki)
lemma face2 (h : 2 ≤ d) (f : ℕ → α) :
    face d 3 2 (f ∘ tri d) = (range (d+1)).image (fun j => f (part d j)) := (by
  let swap (j : ℕ) := if j=0 then d else if j=d then 0 else j
  have sz (j) (m : j < d+1) : swap j < d+1 := by unfold swap;split_ifs <;>omega
  have eq (j) (m : j < d+1) : tri d ((2*d+j)%(d*3)) = part d (swap j) := by
    by_cases z : j=d
    · subst j
      rw [show 2*d+d = d*3 by omega,Nat.mod_self]
      unfold tri part swap;split_ifs <;>omega
    rw [Nat.mod_eq_of_lt (by omega : 2*d+j<d*3)]
    unfold tri part swap;split_ifs <;>omega
  ext x
  simp only [face,mem_image,mem_range,Function.comp_apply]
  constructor
  · rintro ⟨j,m,rfl⟩
    rw [eq j m]
    exact ⟨_,sz j m,rfl⟩
  · rintro ⟨j,m,rfl⟩
    refine ⟨swap j,sz j m,?_⟩
    rw [eq _ (sz j m),show swap (swap j) = j by unfold swap;split_ifs <;>omega])

inductive Pause9 : Prop
  | go

variable {N : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H2.lean (via LTS Wiki)
lemma rotate_inj (h : 2 ≤ d) {f : ℕ → Fin N} (inj : Set.InjOn f (Set.Iio (d*4)))
    {i : ℕ} (p : i<4) :
    Set.InjOn (fun j => f ((i*d+j)%(4*d))) (Set.Iio (4*d)) := (by
  intro a u b v e
  have t : i*d < 4*d := by interval_cases i <;> omega
  simp only [Set.mem_Iio] at u v
  have ok (j : ℕ) : (i*d+j)%(4*d) ∈ Set.Iio (d*4) := by
    rw [Set.mem_Iio,mul_comm d]
    exact Nat.mod_lt _ (by omega)
  have x := inj (ok a) (ok b) e
  rw [rem (by omega : i*d+a<8*d),rem (by omega : i*d+b<8*d)] at x
  split_ifs at x <;>omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H2.lean (via LTS Wiki)
lemma transform (h : 2 ≤ d) (col : Finset (Fin N) → Bool)
    (blue : HasCycle N (d+1) 4 col false) (none : ¬ HasCycle N (d+1) 3 col false) :
    HasCycle N (d+1) 4 col true := (by
  unfold HasCycle at *
  simp only [Nat.add_sub_cancel] at *
  obtain ⟨f,inj,edges⟩ := blue
  refine ⟨f ∘ perm d,?_,?_⟩
  · intro a p b q eq
    have ok (x) : perm d x ∈ Set.Iio (d*4) := by
      rw [Set.mem_Iio,mul_comm d]
      exact Nat.mod_lt _ (by omega)
    exact inj_perm h p q (inj (ok _) (ok _) eq)
  intro i l
  let g (j) := f ((i*d+j)%(4*d))
  have z : face d 4 i (f ∘ perm d) = (range (d+1)).image fun j => g (part d j) := by
    apply image_congr
    intro j r
    dsimp only [Function.comp_apply]
    rw [perm_part h l (Nat.le_of_lt_succ (mem_range.mp r))]
  by_contra w
  apply none
  refine ⟨g ∘ tri d,?_,?_⟩
  · intro a p b q eq
    exact inj_tri h p q (rotate_inj h inj l (tri_small h p) (tri_small h q) eq)
  intro k m
  change col (face d 3 k (g ∘ tri d)) = false
  interval_cases k
  · rw [face0 h]
    simpa only [g,mul_comm d 4] using edges i l
  · rw [face1 h]
    by_cases u : i=3
    · subst i
      have e (j) : g (d+j) = f ((0*d+j)%(d*4)) := by
        unfold g
        rw [show 3*d+(d+j) = j+4*d by omega,Nat.add_mod_right,zero_mul,zero_add,mul_comm d]
      simp_rw [e]
      exact edges _ (by decide : 0<4)
    · have e (j) : g (d+j) = f (((i+1)*d+j)%(d*4)) := by
        unfold g
        rw [add_mul,one_mul,add_assoc,mul_comm d 4]
      simp_rw [e]
      exact edges _ (by omega : i+1<4)
  · rw [face2 h,←z]
    exact Bool.eq_false_iff.mpr w)

end Pivot

inductive PauseN81 : Prop
  | go

/-- The lower half of the main statement. -/
theorem lower : ∀ k n m : ℕ, 3 ≤ k → 3 ≤ m → m ≤ n →
    ∀ N ∈ {N | RamseyProp k n m N}, (k - 1) * n + (m - 1) / 2 ≤ N := (by
  intro k n m hk hm hmn N hN
  by_contra hlt
  exact lower_bound hk (by omega) (by omega) (Nat.lt_of_not_le hlt) hN)

inductive PauseN82 : Prop
  | go

/-- The upper bound for all parameters gives the main statement. -/
theorem assemble (upper : ∀ k n m : ℕ, 3 ≤ k → 3 ≤ m → m ≤ n →
    RamseyProp k n m ((k - 1) * n + (m - 1) / 2)) :
    type_of% @OMA.S_arxiv_1806_07720.main :=
  fun k n m hk hm hmn => ⟨upper k n m hk hm hmn, lower k n m hk hm hmn⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
theorem four_four (k : ℕ) (hk : 3 ≤ k) : RamseyProp k 4 4 ((k - 1) * 4 + (4 - 1) / 2) := (by
  intro col
  by_contra bad
  apply finish (c := col) hk rfl
  intro b m
  cases b
  · exact bad (.inr m)
  exact bad (.inl m))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H2.lean (via LTS Wiki)
theorem four_three (k : ℕ) (hk : 3 ≤ k) : RamseyProp k 4 3 ((k - 1) * 4 + (3 - 1) / 2) := (by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have upper : RamseyProp (d + 1) 4 4 ((d + 1 - 1) * 4 + (3 - 1) / 2) := four_four (d + 1) hk
  intro col
  by_cases m : HasCycle _ (d + 1) 3 col false
  · exact Or.inr m
  exact Or.inl ((upper col).elim id (fun y => transform (by omega) col y m)))
section Triangle
open Finset

variable {N k : ℕ} {c : Finset (Fin N) → Bool}

inductive PauseN83 : Prop
  | go

/-- Three edges of one colour that meet pairwise in three different points. -/
theorem triangle {b : Bool} {A B E : Finset (Fin N)} {p q w : Fin N} (hk : 2 ≤ k)
    (cA : A.card = k) (cB : B.card = k) (cE : E.card = k)
    (EA : E ∩ A = {p}) (EB : E ∩ B = {q}) (AB : A ∩ B = {w}) (pq : p ≠ q)
    (rA : c A = b) (rB : c B = b) (rE : c E = b) : HasCycle N k 3 c b := (by
  have hp := mem_inter.mp (by rw [EA]; simp : p ∈ E ∩ A)
  have hq := mem_inter.mp (by rw [EB]; simp : q ∈ E ∩ B)
  have hw := mem_inter.mp (by rw [AB]; simp : w ∈ A ∩ B)
  have pw : p ≠ w := by
    rintro rfl
    have : p ∈ E ∩ B := mem_inter.mpr ⟨hp.1, hw.2⟩
    rw [EB, mem_singleton] at this
    exact pq this
  refine LPath.close_edge (l := 2) (x := q) (y := w) (S := E ∪ A) hk (by omega)
    ((LPath.single cE hq.1 hp.1 pq.symm rE).trans (LPath.single cA hp.2 hw.1 pw rA) EA)
    cB rB ?_
  rw [union_inter_distrib_right, EB, AB]
  rfl)

-- Adapted from the source below, with three edges in place of four.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1806.07720.R1.H2.R2.H1.lean (via LTS Wiki)
lemma global_mixed_three (k : ℕ) (hk : 3≤k) (hN : N=(k-1)*3+1) (h : ∀ b, ¬ HasCycle N k 3 c b) :
    Mixed k c univ := (by
  let d := k-1
  have p : 2≤d := by unfold d;omega
  have n : N=d*3+1 := hN
  let f (a : ℕ) : Fin N := ⟨a%N,Nat.mod_lt _ (by omega)⟩
  have fi : Set.InjOn f (Set.Iio (d*3)) := by
    intro a u b v e
    rw [Set.mem_Iio] at u v
    have z : a%N=b%N := congrArg Fin.val e
    rwa [Nat.mod_eq_of_lt (by omega : a<N),Nat.mod_eq_of_lt (by omega : b<N)] at z
  let E (i : ℕ) := (range k).image fun j => f ((i*d+j)%(d*3))
  have g (i) (l : i<3) : (E i).card=k := by
    unfold E
    rw [card_image_of_injOn,card_range]
    intro a u b v e
    simp only [coe_range,Set.mem_Iio] at u v
    have ok (j) : (i*d+j)%(d*3) ∈ Set.Iio (d*3) := Nat.mod_lt _ (by omega)
    have z := fi (ok a) (ok b) e
    have k' : k=d+1 := by unfold d;omega
    have r (j) (y : j<k) : (i*d+j)%(d*3) = if i*d+j=d*3 then 0 else i*d+j := by
      split
      · rw [‹i*d+j=d*3›,Nat.mod_self]
      exact Nat.mod_eq_of_lt (by interval_cases i <;>omega)
    rw [r _ u,r _ v] at z
    split_ifs at z <;> omega
  by_contra none
  apply h (c (E 0))
  refine ⟨f,fi,?_⟩
  intro i l
  by_contra bad
  exact none ⟨E i,E 0,subset_univ _,subset_univ _,g i l,g _ (by decide : 0<3),bad⟩)

inductive PauseN84 : Prop
  | go

set_option maxHeartbeats 2000000 in
/-- No colouring for `n = m = 3`. Outside a gadget there are `2k - 3` vertices. Two
edges through different points of `P` that cover them share one vertex, so they have
different colours. An edge through both free ends `x, y` forces the colours of all edges
from `P` to the outside to agree, one exchange at a time. -/
theorem three_core (hk : 3 ≤ k) (hN : N = (k - 1) * 3 + 1)
    (nc : ∀ b, ¬ HasCycle N k 3 c b) : False := (by
  have hk2 : 2 ≤ k := by omega
  obtain ⟨P, x, y, -, hP, hx, hy, hne, hc⟩ := extract (global_mixed_three k hk hN nc)
  obtain ⟨W, hW⟩ : ∃ W, W = (insert x (insert y P))ᶜ := ⟨_, rfl⟩
  have cW : W.card = 2 * k - 3 := by
    rw [hW, card_compl, Fintype.card_fin, card_insert_of_notMem (by simp [hne, hx]),
      card_insert_of_notMem hy]
    clear * - hP hk hN
    omega
  have out : ∀ v ∈ W, v ≠ x ∧ v ≠ y ∧ v ∉ P := by
    intro v hv
    simpa only [hW, mem_compl, mem_insert, not_or] using hv
  have claim1 : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ A ⊆ W, ∀ B ⊆ W, A.card = k - 1 →
      B.card = k - 1 → ∀ w, A ∩ B = {w} → c (insert p A) ≠ c (insert q B) := by
    intro p hp q hq pq A hA B hB cA cB w hw e
    obtain ⟨z, hz, rz⟩ := select P hc (c (insert p A))
    have oA := fun v h => out v (hA h)
    have oB := fun v h => out v (hB h)
    have hw' : ∀ v, v ∈ A ∧ v ∈ B ↔ v = w := fun v => by
      rw [← mem_inter, hw, mem_singleton]
    have pA : p ∉ A := fun h => (oA p h).2.2 hp
    have qB : q ∉ B := fun h => (oB q h).2.2 hq
    have zP : z ∉ P := by rcases hz with rfl | rfl <;> assumption
    refine nc _ (triangle (E := insert z P) (A := insert p A) (B := insert q B)
      (p := p) (q := q) (w := w) hk2
      (by rw [card_insert_of_notMem pA]; clear * - cA hk; omega) (by rw [card_insert_of_notMem qB]; clear * - cB hk; omega)
      (by rw [card_insert_of_notMem zP]; clear * - hP hk; omega) ?_ ?_ ?_ pq rfl e.symm rz)
    all_goals clear * - hz oA oB hw' zP hp hq pq hx hy
    all_goals ext v; simp only [mem_insert, mem_inter, mem_singleton]; grind
  have claim2 : ∀ q ∈ P, ∀ A ⊆ W, ∀ B ⊆ W, A.card = k - 2 →
      B.card = k - 1 → ∀ w, A ∩ B = {w} → c (insert x (insert y A)) ≠ c (insert q B) := by
    intro q hq A hA B hB cA cB w hw e
    obtain ⟨z, hz, rz⟩ := select P hc (c (insert x (insert y A)))
    have oA := fun v h => out v (hA h)
    have oB := fun v h => out v (hB h)
    have hw' : ∀ v, v ∈ A ∧ v ∈ B ↔ v = w := fun v => by
      rw [← mem_inter, hw, mem_singleton]
    have yA : y ∉ A := fun h => (oA y h).2.1 rfl
    have xA : x ∉ insert y A := by
      rw [mem_insert]; exact fun h => h.elim hne fun h => (oA x h).1 rfl
    have qB : q ∉ B := fun h => (oB q h).2.2 hq
    have zP : z ∉ P := by rcases hz with rfl | rfl <;> assumption
    refine nc _ (triangle (E := insert z P) (A := insert x (insert y A)) (B := insert q B)
      (p := z) (q := q) (w := w) hk2
      (by rw [card_insert_of_notMem xA, card_insert_of_notMem yA]; clear * - cA hk; omega)
      (by rw [card_insert_of_notMem qB]; clear * - cB hk; omega)
      (by rw [card_insert_of_notMem zP]; clear * - hP hk; omega) ?_ ?_ ?_ (fun h => zP (h ▸ hq)) rfl e.symm rz)
    all_goals clear * - hz oA oB hw' zP hq hx hy hne
    all_goals ext v; simp only [mem_insert, mem_inter, mem_singleton]; grind
  have claim3 : ∀ p ∈ P, ∀ q ∈ P, ∀ A ⊆ W, ∀ B ⊆ W, A.card = k - 1 → B.card = k - 1 →
      (A ∪ B).card ≤ k → c (insert p A) = c (insert q B) := by
    intro p hp q hq A hA B hB cA cB cU
    have := card_union_add_card_inter A B
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (A ∩ B).card by clear * - this cA cB cU hk; omega)
    obtain ⟨wA, wB⟩ := mem_inter.mp hw
    obtain ⟨O, hO, cO⟩ := exists_subset_card_eq (show k - 3 ≤ (W \ (A ∪ B)).card by
      rw [card_sdiff_of_subset (union_subset hA hB)]; clear * - cW cU hk; omega)
    have hO' : ∀ v ∈ O, v ∈ W ∧ v ∉ A ∧ v ∉ B := by
      intro v hv
      simpa only [mem_sdiff, mem_union, not_or] using hO hv
    have wO : w ∉ O := fun h => (hO' w h).2.1 wA
    have sub : insert w O ⊆ W := insert_subset (hA wA) fun v hv => (hO' v hv).1
    have cc : (insert w O).card = k - 2 := by rw [card_insert_of_notMem wO]; clear * - cO hk; omega
    exact opposite
      (claim2 p hp _ sub A hA cc cA w (by
        ext v; simp only [mem_insert, mem_inter, mem_singleton]; grind)).symm
      (claim2 q hq _ sub B hB cc cB w (by
        ext v; simp only [mem_insert, mem_inter, mem_singleton]; grind)).symm
  obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.mp (show 1 < P.card by clear * - hP hk; omega)
  obtain ⟨A, hA, cA⟩ := exists_subset_card_eq (show k - 1 ≤ W.card by clear * - cW hk; omega)
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < A.card by clear * - cA hk; omega)
  have hB : insert w (W \ A) ⊆ W := insert_subset (hA hw) sdiff_subset
  have cB : (insert w (W \ A)).card = k - 1 := by
    rw [card_insert_of_notMem (by simp [hw]), card_sdiff_of_subset hA]; clear * - cA cW hk; omega
  have diff : c (insert q A) ≠ c (insert q (insert w (W \ A))) := by
    rw [claim3 q hq p hp A hA A hA cA cA (by rw [union_self]; clear * - cA hk; omega)]
    refine claim1 p hp q hq pq A hA _ hB cA cB w ?_
    ext v; simp only [mem_insert, mem_inter, mem_singleton, mem_sdiff]; grind
  obtain ⟨S, T, hS, hT, cS, cT, cST, ne⟩ :=
    exchange (f := fun S => c (insert q S)) (cA.trans cB.symm) diff
  have le := union_subset hA hB
  exact ne (claim3 q hq q hq S (hS.trans le) T (hT.trans le)
    (by clear * - cS cA; omega) (by clear * - cT cA; omega) (by clear * - cST cA hk; omega)))

inductive Pause12 : Prop
  | go

inductive PauseN85 : Prop
  | go

/-- The upper bound for `n = m = 3`. -/
theorem three_three (k : ℕ) (hk : 3 ≤ k) : RamseyProp k 3 3 ((k - 1) * 3 + (3 - 1) / 2) := (by
  intro c
  by_contra bad
  refine three_core (c := c) hk rfl fun b m => ?_
  cases b
  · exact bad (.inr m)
  · exact bad (.inl m))

end Triangle

section Gadgets
open Finset

variable {N k : ℕ} {col : Finset (Fin N) → Bool}

inductive PauseN86 : Prop
  | go

/-- A `(k + 1)`-set `P ∪ {x, y}` where `P ∪ {x}` is red and `P ∪ {y}` is blue. -/
def Gadget (col : Finset (Fin N) → Bool) (k : ℕ) (G : Finset (Fin N)) : Prop :=
  ∃ (P : Finset (Fin N)) (x y : Fin N), x ∉ P ∧ y ∉ P ∧ x ≠ y ∧ P.card = k - 1 ∧
    G = insert x (insert y P) ∧ col (insert x P) = true ∧ col (insert y P) = false

inductive PauseN87 : Prop
  | go

theorem Gadget.card {G : Finset (Fin N)} (hk : 1 ≤ k) (h : Gadget col k G) :
    G.card = k + 1 := (by
  obtain ⟨P, x, y, hx, hy, hne, hP, rfl, -, -⟩ := h
  rw [card_insert_of_notMem (by simp [hne, hx]), card_insert_of_notMem hy, hP]
  omega)

end Gadgets

section Induction

inductive PauseN88 : Prop
  | go

/-- More vertices keep the Ramsey property. -/
theorem ramsey_mono {k n m M N : ℕ} (hMN : M ≤ N) (h : RamseyProp k n m M) :
    RamseyProp k n m N := fun col =>
  (h (fun s => col (s.image (Fin.castLEEmb hMN)))).imp (cycle_push _ col) (cycle_push _ col)

inductive PauseN89 : Prop
  | go

/-- The exact statement the induction step has to prove, for one uniformity `k`. -/
def Step (k : ℕ) : Prop :=
  ∀ n m : ℕ, 5 ≤ n → 3 ≤ m → m ≤ n →
    ∀ col : Finset (Fin ((k - 1) * n + (m - 1) / 2)) → Bool,
      HasCycle _ k (n - 1) col true → HasCycle _ k n col true ∨ HasCycle _ k m col false

inductive PauseN90 : Prop
  | go

/-- The induction step gives the upper bound for all `n ≥ m ≥ 3`. -/
theorem upper_of_step {k : ℕ} (hk : 3 ≤ k) (step : Step k) :
    ∀ n m : ℕ, 3 ≤ m → m ≤ n → RamseyProp k n m ((k - 1) * n + (m - 1) / 2) := (by
  intro n
  induction n with
  | zero => intro m hm hmn; omega
  | succ n ih =>
    intro m hm hmn
    by_cases small : n + 1 ≤ 4
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        (n = 2 ∧ m = 3) ∨ (n = 3 ∧ m = 3) ∨ (n = 3 ∧ m = 4) := by omega
      · exact three_three k hk
      · exact four_three k hk
      · exact four_four k hk
    have grow : (k - 1) * n ≤ (k - 1) * (n + 1) := Nat.mul_le_mul_left _ (by omega)
    intro col
    rcases Nat.lt_or_eq_of_le hmn with lt | rfl
    · rcases ramsey_mono (by omega) (ih m hm (by omega)) col with h | h
      · exact step (n + 1) m (by omega) hm hmn col h
      · exact Or.inr h
    · rcases ramsey_mono (by omega) (ih n (by omega) le_rfl) col with h | h
      · exact step (n + 1) (n + 1) (by omega) hm le_rfl col h
      · have h' : HasCycle _ k (n + 1 - 1) (fun s => !(col s)) true := by
          apply reverse_cycle (b := false)
          simpa using h
        rcases step (n + 1) (n + 1) (by omega) hm le_rfl _ h' with g | g
        · exact Or.inr (reverse_cycle col g)
        · exact Or.inl (reverse_cycle col g))

end Induction
section Merge
open Finset

inductive PauseN91 : Prop
  | go

/-- A loose cycle written as a periodic sequence. -/
structure Cyc {N : ℕ} (col : Finset (Fin N) → Bool) (b : Bool) (c a : ℕ) (F : ℕ → Fin N) :
    Prop where
  inj : ∀ s t, F s = F t → s < t + a * c → t < s + a * c → s = t
  per : ∀ s, F (s + a * c) = F s
  edge : ∀ i, col ((range (c + 1)).image (fun j => F (i * c + j))) = b

variable {N c a a' : ℕ} {col : Finset (Fin N) → Bool} {b : Bool} {F G : ℕ → Fin N}

inductive PauseN92 : Prop
  | go

theorem cyc_of {f : ℕ → Fin N} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (inj : Set.InjOn f (Set.Iio (c * a)))
    (edges : ∀ i < a, col ((range (c + 1)).image (fun j => f ((i * c + j) % (c * a)))) = b) :
    Cyc col b c a (fun s => f (s % (c * a))) := (by
  have pos : 0 < c * a := Nat.mul_pos hc ha
  have key : ∀ s t, s ≤ t → s % (c * a) = t % (c * a) → t < s + a * c → s = t := by
    intro s t hst e lt
    have d := (Nat.modEq_iff_dvd' hst).mp e
    have := Nat.eq_zero_of_dvd_of_lt d (by rw [Nat.mul_comm c a]; omega)
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro s t e h1 h2
    have e := inj (Set.mem_Iio.mpr (Nat.mod_lt _ pos)) (Set.mem_Iio.mpr (Nat.mod_lt _ pos)) e
    rcases le_total s t with h | h
    · exact key s t h e h2
    · exact (key t s h e.symm h1).symm
  · intro s
    show f _ = f _
    rw [Nat.mul_comm a c, Nat.add_mod_right]
  · intro i
    rw [← edges (i % a) (Nat.mod_lt _ ha)]
    congr 1
    apply image_congr
    intro j _
    show f _ = f _
    congr 1
    have e : i * c + j = (i % a * c + j) + c * a * (i / a) := by
      conv_lhs => rw [← Nat.mod_add_div i a]
      ring
    rw [e, Nat.add_mul_mod_self_left])

inductive PauseN93 : Prop
  | go

/-- An arc of a cycle. -/
theorem Cyc.seg (h : Cyc col b c a F) (hc : 1 ≤ c) (i r : ℕ) (hr : r + 1 ≤ a) :
    LPath col b (c + 1) r (F (i * c)) (F (i * c + r * c))
      ((Icc (i * c) (i * c + r * c)).image F) := (by
  have big : (r + 1) * c ≤ a * c := Nat.mul_le_mul_right c hr
  rw [add_mul, one_mul] at big
  refine ⟨fun j => F (i * c + j), ?_, ?_, rfl, rfl, ?_⟩
  · intro s hs t ht e
    simp only [Set.mem_Iio, Nat.add_sub_cancel] at hs ht
    have := h.inj _ _ e (by omega) (by omega)
    omega
  · ext v
    simp only [mem_image, mem_range, mem_Icc, Nat.add_sub_cancel]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨_, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j - i * c, by omega, by congr 1; omega⟩
  · intro t ht
    rw [← h.edge (i + t)]
    congr 1
    apply image_congr
    intro j _
    show F _ = F _
    rw [Nat.add_sub_cancel, add_mul, add_assoc])

inductive PauseN94 : Prop
  | go

theorem Cyc.glue (h : Cyc col b c a F) {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r)
    (hr : r < p + a * c) :
    (Icc p q).image F ∩ (Icc q r).image F = {F q} ∧
      (Icc p q).image F ∪ (Icc q r).image F = (Icc p r).image F := (by
  constructor
  · ext v
    simp only [mem_inter, mem_image, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, ⟨t, ht, e⟩⟩
      have := h.inj _ _ e (by omega) (by omega)
      congr 1; omega
    · rintro rfl
      exact ⟨⟨q, by omega, rfl⟩, ⟨q, by omega, rfl⟩⟩
  · ext v
    simp only [mem_union, mem_image, mem_Icc]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) <;> exact ⟨s, by omega, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      rcases le_total s q with u | u
      · exact Or.inl ⟨s, by omega, rfl⟩
      · exact Or.inr ⟨s, by omega, rfl⟩)

inductive PauseN95 : Prop
  | go

/-- The cycle without its edge `i`: the two ends may be any vertices of the neighbour edges
except their far junctions. -/
theorem Cyc.around (h : Cyc col b c a F) (hc : 1 ≤ c) (ha : 3 ≤ a) (i u w : ℕ)
    (hu : i * c + c ≤ u) (hu' : u < i * c + 2 * c)
    (hw : i * c + a * c < w + c) (hw' : w ≤ i * c + a * c) :
    LPath col b (c + 1) (a - 1) (F u) (F w) ((Icc (i * c + c) (i * c + a * c)).image F) := (by
  obtain ⟨r, rfl⟩ : ∃ r, a = r + 3 := ⟨a - 3, by omega⟩
  have e0 : (r + 3) * c = r * c + 3 * c := add_mul _ _ _
  have e1 : (i + 1) * c = i * c + c := by ring
  have e2 : (i + 2) * c = i * c + 2 * c := by ring
  have e3 : (i + 2 + r) * c = i * c + 2 * c + r * c := by ring
  have P := h.seg hc (i + 1) 1 (by omega)
  have Q := h.seg hc (i + 2) r (by omega)
  have R := h.seg hc (i + 2 + r) 1 (by omega)
  rw [e1, one_mul, show i * c + c + c = i * c + 2 * c by ring] at P
  rw [e2] at Q
  rw [e3, one_mul] at R
  have P' : LPath col b (c + 1) 1 (F u) (F (i * c + 2 * c)) _ :=
    LPath.single (P.edge (by omega)).1 (mem_image_of_mem F (mem_Icc.mpr (by omega)))
      (mem_image_of_mem F (mem_Icc.mpr (by omega)))
      (fun e => by have := h.inj _ _ e (by omega) (by omega); omega) (P.edge (by omega)).2
  have R' : LPath col b (c + 1) 1 (F (i * c + 2 * c + r * c)) (F w) _ :=
    LPath.single (R.edge (by omega)).1 (mem_image_of_mem F (mem_Icc.mpr (by omega)))
      (mem_image_of_mem F (mem_Icc.mpr (by omega)))
      (fun e => by have := h.inj _ _ e (by omega) (by omega); omega) (R.edge (by omega)).2
  obtain ⟨g1, g2⟩ := h.glue (p := i * c + c) (q := i * c + 2 * c) (r := i * c + 2 * c + r * c)
    (by omega) (by omega) (by omega)
  have T := P'.trans Q g1
  rw [g2] at T
  obtain ⟨g3, g4⟩ := h.glue (p := i * c + c) (q := i * c + 2 * c + r * c)
    (r := i * c + 2 * c + r * c + c) (by omega) (by omega) (by omega)
  have U := T.trans R' g3
  rw [g4] at U
  have f1 : 1 + r + 1 = r + 3 - 1 := by omega
  have f2 : i * c + 2 * c + r * c + c = i * c + (r + 3) * c := by omega
  rw [f1, f2] at U
  exact U)

inductive Pause14 : Prop
  | go

end Merge
section Three
open Finset

variable {N l : ℕ} {col : Finset (Fin N) → Bool} {b : Bool} {V W T S : Finset (Fin N)}

inductive PauseN96 : Prop
  | go

theorem card3 {a b c : Fin N} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    ({a, b, c} : Finset (Fin N)).card = 3 := card_eq_three.mpr ⟨a, b, c, h1, h2, h3, rfl⟩

inductive PauseN97 : Prop
  | go

/-- Two triples as a path. -/
theorem path2 {x c d e y : Fin N} (nd : [x, c, d, e, y].Nodup)
    (h1 : col {x, c, d} = b) (h2 : col {d, e, y} = b) :
    LPath col b 3 2 x y {x, c, d, e, y} := (by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at nd
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7⟩, ⟨a8, a9⟩, a10⟩ := nd
  have p := LPath.single (k := 3) (card3 a1 a2 a5) (x := x) (y := d) (by simp) (by simp) a2 h1
  have q := LPath.single (k := 3) (card3 a8 a9 a10) (x := d) (y := y) (by simp) (by simp) a9 h2
  have := p.trans q (by ext v; simp only [mem_inter, mem_insert, mem_singleton]; grind)
  convert this using 1
  clear * -; ext v; simp only [mem_union, mem_insert, mem_singleton]; tauto)

inductive PauseN98 : Prop
  | go

/-- Two triples close a path to a cycle. -/
theorem closeTwo {r u x1 y1 x2 : Fin N} (hl : 1 ≤ l) (P : LPath col b 3 l r u V)
    (n1 : x1 ∉ V) (n2 : y1 ∉ V) (n3 : x2 ∉ V) (d1 : x1 ≠ y1) (d2 : x1 ≠ x2) (d3 : y1 ≠ x2)
    (h1 : col {u, x1, y1} = b) (h2 : col {y1, x2, r} = b) : HasCycle N 3 (l + 2) col b := (by
  have ur := P.ne (by omega) hl
  have hr := P.left_mem
  have hu := P.right_mem
  have nd : [u, x1, y1, x2, r].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    grind
  refine P.close (by omega) hl (by omega) (path2 nd h1 h2) ?_
  ext v; simp only [mem_inter, mem_insert, mem_singleton]; grind)

inductive PauseN99 : Prop
  | go

/-- Three triples close a path to a cycle. -/
theorem closeThree {r u x1 y1 x2 y2 x3 : Fin N} (hl : 1 ≤ l) (P : LPath col b 3 l r u V)
    (n1 : x1 ∉ V) (n2 : y1 ∉ V) (n3 : x2 ∉ V) (n4 : y2 ∉ V) (n5 : x3 ∉ V)
    (nd : [x1, y1, x2, y2, x3].Nodup)
    (h1 : col {u, x1, y1} = b) (h2 : col {y1, x2, y2} = b) (h3 : col {y2, x3, r} = b) :
    HasCycle N 3 (l + 3) col b := (by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at nd
  have hu := P.right_mem
  have u1 : u ≠ x1 := fun e => n1 (e ▸ hu)
  have u2 : u ≠ y1 := fun e => n2 (e ▸ hu)
  have E := LPath.single (k := 3) (card3 u1 u2 nd.1.1) (x := u) (y := y1) (by simp) (by simp) u2 h1
  have Q := P.trans E (by ext v; simp only [mem_inter, mem_insert, mem_singleton]; grind)
  refine closeTwo (by omega) Q (x1 := x2) (y1 := y2) (x2 := x3) ?_ ?_ ?_ ?_ ?_ ?_ h2 h3
  all_goals first
    | (simp only [mem_union, mem_insert, mem_singleton]; grind)
    | grind)

inductive Pause22 : Prop
  | go

inductive PauseN100 : Prop
  | go

/-- The triple `S` joins, by two blue edges, all pairs of `W` that avoid one point, or all pairs
of `W` that contain one point. -/
def Conn (col : Finset (Fin N) → Bool) (W S : Finset (Fin N)) : Prop :=
  (∃ x0, ∀ x ∈ W, ∀ y ∈ W, x ≠ y → x ≠ x0 → y ≠ x0 →
    LPath col false 3 2 x y (insert x (insert y S))) ∨
  (∃ y ∈ W, ∀ x ∈ W, x ≠ y → LPath col false 3 2 x y (insert x (insert y S)))

inductive PauseN101 : Prop
  | go

theorem re {A B : Finset (Fin N)} (h : col A = b) (e : ∀ v, v ∈ A ↔ v ∈ B) : col B = b := (by
  rwa [← Finset.ext e])

inductive PauseN102 : Prop
  | go

set_option maxHeartbeats 4000000 in
/-- The local lemma (Lemma 2.3 of the paper), for two consecutive edges of a red cycle. -/
theorem local_conn {u p a q b r : Fin N} (hl : 1 ≤ l) (R : LPath col true 3 l r u V)
    (R' : LPath col true 3 l r p V) (ha : a ∉ V) (hq : q ∉ V) (hb : b ∉ V)
    (aq : a ≠ q) (ab : a ≠ b) (qb : q ≠ b)
    (hW : ∀ w ∈ W, w ∉ V ∧ w ≠ a ∧ w ≠ q ∧ w ≠ b)
    (e1 : col {p, a, q} = true) (e2 : col {q, b, r} = true)
    (no : ¬ HasCycle N 3 (l + 3) col true) :
    ∃ S v, (v = b ∨ v = r) ∧ v ∉ S ∧ S ⊆ {u, a, q, b, r} ∧ Conn col W S := (by
  have hr := R.left_mem
  have hu := R.right_mem
  have ur := R.ne (by omega) hl
  have key : ∀ {w x1 y1 x2 y2 x3 : Fin N}, LPath col true 3 l r w V → x1 ∉ V → y1 ∉ V → x2 ∉ V →
      y2 ∉ V → x3 ∉ V → [x1, y1, x2, y2, x3].Nodup → col {w, x1, y1} = true →
      col {y1, x2, y2} = true → col {y2, x3, r} = true → False :=
    fun P n1 n2 n3 n4 n5 nd h1 h2 h3 => no (closeThree hl P n1 n2 n3 n4 n5 nd h1 h2 h3)
  by_cases c1 : ∃ x ∈ W, col {u, a, x} = true
  · obtain ⟨x, hx, c⟩ := c1
    refine ⟨{a, q, b}, r, Or.inr rfl, by clear * - hr ha hq hb; simp; grind, by clear * -; intro v; simp; tauto,
      Or.inl ⟨x, fun y hy z hz yz yx zx => ?_⟩⟩
    have hx := hW x hx
    have hy := hW y hy
    have hz := hW z hz
    have g1 : col {y, q, a} = false := by
      by_contra g
      rw [Bool.not_eq_false] at g
      exact key R hx.1 ha hy.1 hq hb (by clear * - hx hy hz yz yx zx aq ab qb; simp; grind) (re c (by clear * -; simp; tauto))
        (re g (by clear * -; simp; tauto)) e2
    have g2 : col {a, b, z} = false := by
      by_contra g
      rw [Bool.not_eq_false] at g
      exact key R hx.1 ha hz.1 hb hq (by clear * - hx hy hz yz yx zx aq ab qb; simp; grind) (re c (by clear * -; simp; tauto))
        (re g (by clear * -; simp; tauto)) (re e2 (by clear * -; simp; tauto))
    convert path2 (by clear * - hx hy hz yz yx zx aq ab qb; simp; grind) g1 g2 using 1
    clear * -; ext v; simp only [mem_insert, mem_singleton]; tauto
  by_cases c2 : ∃ x ∈ W, col {b, r, x} = true
  · obtain ⟨x, hx, c⟩ := c2
    refine ⟨{a, q, b}, r, Or.inr rfl, by clear * - hr ha hq hb; simp; grind, by clear * -; intro v; simp; tauto,
      Or.inl ⟨x, fun y hy z hz yz yx zx => ?_⟩⟩
    have hx := hW x hx
    have hy := hW y hy
    have hz := hW z hz
    have g1 : col {y, q, b} = false := by
      by_contra g
      rw [Bool.not_eq_false] at g
      exact key R' ha hq hy.1 hb hx.1 (by clear * - hx hy hz yz yx zx aq ab qb; simp; grind) e1
        (re g (by clear * -; simp; tauto)) (re c (by clear * -; simp; tauto))
    have g2 : col {b, a, z} = false := by
      by_contra g
      rw [Bool.not_eq_false] at g
      exact key R' hq ha hz.1 hb hx.1 (by clear * - hx hy hz yz yx zx aq ab qb; simp; grind) (re e1 (by clear * -; simp; tauto))
        (re g (by clear * -; simp; tauto)) (re c (by clear * -; simp; tauto))
    convert path2 (by clear * - hx hy hz yz yx zx aq ab qb; simp; grind) g1 g2 using 1
    clear * -; ext v; simp only [mem_insert, mem_singleton]; tauto
  simp only [not_exists, not_and, Bool.not_eq_true] at c1 c2
  by_cases c3 : ∃ y ∈ W, col {a, q, y} = false
  · obtain ⟨y, hy, c⟩ := c3
    refine ⟨{u, a, q}, r, Or.inr rfl, by clear * - ur hr ha hq; simp; grind, by clear * -; intro v; simp; tauto,
      Or.inr ⟨y, hy, fun x hx xy => ?_⟩⟩
    have c1 := c1 x hx
    have hx := hW x hx
    have hy := hW y hy
    convert path2 (x := x) (c := u) (d := a) (e := q) (y := y) (by clear * - hx hy xy hu ha hq aq; simp; grind)
      (re c1 (by clear * -; simp; tauto)) c using 1
    clear * -; ext v; simp only [mem_insert, mem_singleton]; tauto
  by_cases c4 : ∃ y ∈ W, col {u, b, y} = false
  · obtain ⟨y, hy, c⟩ := c4
    refine ⟨{u, a, b}, r, Or.inr rfl, by clear * - ur hr ha hb; simp; grind, by clear * -; intro v; simp; tauto,
      Or.inr ⟨y, hy, fun x hx xy => ?_⟩⟩
    have c1 := c1 x hx
    have hx := hW x hx
    have hy := hW y hy
    convert path2 (x := x) (c := a) (d := u) (e := b) (y := y) (by clear * - hx hy xy hu ha hb ab; simp; grind)
      (re c1 (by clear * -; simp; tauto)) c using 1
    clear * -; ext v; simp only [mem_insert, mem_singleton]; tauto
  simp only [not_exists, not_and, Bool.not_eq_false] at c3 c4
  refine ⟨{u, a, r}, b, Or.inl rfl, by clear * - hr hu hb ab; simp; grind, by clear * -; intro v; simp; tauto,
    Or.inl ⟨a, fun x hx y hy xy _ _ => ?_⟩⟩
  have c1 := c1 x hx
  have c3 := c3 x hx
  have c4 := c4 x hx
  have hx := hW x hx
  have hy := hW y hy
  have g : col {a, r, y} = false := by
    by_contra g
    rw [Bool.not_eq_false] at g
    exact key R hb hx.1 hq ha hy.1 (by clear * - hx hy xy aq ab qb; simp; grind) c4 (re c3 (by clear * -; simp; tauto))
      (re g (by clear * -; simp; tauto))
  convert path2 (x := x) (c := u) (d := a) (e := r) (y := y) (by clear * - hx hy xy hu hr ha ur; simp; grind)
    (re c1 (by clear * -; simp; tauto)) g using 1
  clear * -; ext v; simp only [mem_insert, mem_singleton]; tauto)

inductive Pause23 : Prop
  | go

inductive PauseN103 : Prop
  | go

/-- With two fresh points a blue path between two points can be made longer by two edges. -/
theorem Conn.extend {x y z w : Fin N} (C : Conn col {x, y, z, w} S) (xy : x ≠ y) (zw : z ≠ w)
    (hz : z ∉ T) (hw : w ∉ T) (P : LPath col false 3 l x y T) (dS : ∀ v ∈ S, v ∉ T) :
    ∃ x' z', (x' = x ∨ x' = y) ∧ (z' = z ∨ z' = w) ∧
      LPath col false 3 (l + 2) x' z' (T ∪ insert z' S) := (by
  have hx := P.left_mem
  have hy := P.right_mem
  have go : ∃ x' z', (x' = x ∨ x' = y) ∧ (z' = z ∨ z' = w) ∧
      LPath col false 3 2 x' z' (insert x' (insert z' S)) := by
    rcases C with ⟨x0, C⟩ | ⟨y0, hy0, C⟩
    · by_cases h1 : x = x0
      · exact ⟨y, z, by simp, by simp, C y (by simp) z (by simp) (by grind) (by grind) (by grind)⟩
      by_cases h2 : z = x0
      · exact ⟨x, w, by simp, by simp, C x (by simp) w (by simp) (by grind) (by grind) (by grind)⟩
      · exact ⟨x, z, by simp, by simp, C x (by simp) z (by simp) (by grind) (by grind) (by grind)⟩
    · simp only [mem_insert, mem_singleton] at hy0
      rcases hy0 with rfl | rfl | rfl | rfl
      · refine ⟨_, z, Or.inl rfl, by simp, ?_⟩
        rw [insert_comm]
        exact (C z (by simp) (by grind)).symm
      · refine ⟨_, z, Or.inr rfl, by simp, ?_⟩
        rw [insert_comm]
        exact (C z (by simp) (by grind)).symm
      · exact ⟨x, _, by simp, Or.inl rfl, C x (by simp) (by grind)⟩
      · exact ⟨x, _, by simp, Or.inr rfl, C x (by simp) (by grind)⟩
  obtain ⟨x', z', h1, h2, Q⟩ := go
  have hx' : x' ∈ T := by rcases h1 with rfl | rfl <;> assumption
  have hz' : z' ∉ T := by rcases h2 with rfl | rfl <;> assumption
  have P' : ∃ e, (e = x ∨ e = y) ∧ LPath col false 3 l e x' T := by
    rcases h1 with rfl | rfl
    · exact ⟨y, Or.inr rfl, P.symm⟩
    · exact ⟨x, Or.inl rfl, P⟩
  obtain ⟨e, he, P'⟩ := P'
  refine ⟨e, z', he, h2, ?_⟩
  have := P'.trans Q (by ext v; simp only [mem_inter, mem_insert, mem_singleton]; grind)
  convert this using 1
  ext v; simp only [mem_union, mem_insert]; grind)

inductive Pause24 : Prop
  | go

inductive PauseN104 : Prop
  | go

/-- An edge of the cycle as a triple. -/
theorem Cyc.tri {a : ℕ} {F : ℕ → Fin N} (h : Cyc col b 2 a F) (i : ℕ) :
    col {F (2 * i), F (2 * i + 1), F (2 * i + 2)} = b := (by
  rw [← h.edge i]
  congr 1
  ext v
  simp only [mem_insert, mem_singleton, mem_image, mem_range]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by omega, by congr 1; omega⟩
    · exact ⟨1, by omega, by congr 1; omega⟩
    · exact ⟨2, by omega, by congr 1; omega⟩
  · rintro ⟨j, hj, rfl⟩
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · left; congr 1; omega
    · right; left; congr 1; omega
    · right; right; congr 1; omega)

inductive PauseN105 : Prop
  | go

/-- The cycle without its edges `i` and `i + 1`, with a free choice of the last end. -/
theorem Cyc.tail {a : ℕ} {F : ℕ → Fin N} (h : Cyc col b 2 a F) (ha : 3 ≤ a) (i w : ℕ)
    (hw : w = 2 * i + a * 2 ∨ w + 1 = 2 * i + a * 2) :
    LPath col b 3 (a - 2) (F (2 * i + 4)) (F w) ((Icc (2 * i + 4) (2 * i + a * 2)).image F) := (by
  obtain ⟨r, rfl⟩ : ∃ r, a = r + 3 := ⟨a - 3, by omega⟩
  have Q := h.seg (by omega) (i + 2) r (by omega)
  have R := h.seg (by omega) (i + 2 + r) 1 (by omega)
  rw [show (i + 2) * 2 = 2 * i + 4 by ring] at Q
  rw [show (i + 2 + r) * 2 = 2 * i + 4 + r * 2 by ring, one_mul] at R
  have R' : LPath col b 3 1 (F (2 * i + 4 + r * 2)) (F w) _ :=
    LPath.single (R.edge (by omega)).1 (mem_image_of_mem F (mem_Icc.mpr (by omega)))
      (mem_image_of_mem F (mem_Icc.mpr (by omega)))
      (fun e => by have := h.inj _ _ e (by omega) (by omega); omega) (R.edge (by omega)).2
  obtain ⟨g1, g2⟩ := h.glue (p := 2 * i + 4) (q := 2 * i + 4 + r * 2) (r := 2 * i + 4 + r * 2 + 2)
    (by omega) (by omega) (by omega)
  have T := Q.trans R' g1
  rw [g2] at T
  have f1 : r + 3 - 2 = r + 1 := by omega
  have f2 : 2 * i + 4 + r * 2 + 2 = 2 * i + (r + 3) * 2 := by omega
  rw [f2] at T
  rw [f1]
  exact T)

inductive PauseN106 : Prop
  | go

/-- The local lemma on the cycle: `v` is the free point handed over, `v'` the next one. -/
theorem Cyc.local {a : ℕ} {F : ℕ → Fin N} (h : Cyc col true 2 a F) (ha : 3 ≤ a)
    (no : ¬ HasCycle N 3 (a + 1) col true) (i v : ℕ) (hv : v = 2 * i ∨ v + 1 = 2 * i)
    (hW : ∀ w ∈ W, ∀ s, w ≠ F s) :
    ∃ S v', (v' = 2 * i + 4 ∨ v' = 2 * i + 3) ∧
      (∀ t ∈ S, ∃ s, t = F s ∧ (s = v ∨ 2 * i < s) ∧ s ≤ 2 * i + 4 ∧ s ≠ v') ∧ Conn col W S := (by
  have out : ∀ s, 2 * i < s → s < 2 * i + 4 →
      F s ∉ (Icc (2 * i + 4) (2 * i + a * 2)).image F := by
    intro s h1 h2 m
    obtain ⟨t, ht, e⟩ := mem_image.mp m
    rw [mem_Icc] at ht
    have := h.inj _ _ e (by omega) (by omega)
    omega
  have ne : ∀ s t, 2 * i < s → s < 2 * i + 4 → 2 * i < t → t < 2 * i + 4 → s ≠ t → F s ≠ F t := by
    intro s t _ _ _ _ st e
    exact st (h.inj _ _ e (by omega) (by omega))
  have R := h.tail ha i (v + a * 2) (by omega)
  have R' := h.tail ha i (2 * i + a * 2) (by omega)
  rw [h.per] at R R'
  have e1 := h.tri i
  have e2 := h.tri (i + 1)
  rw [show 2 * (i + 1) = 2 * i + 2 by ring] at e2
  obtain ⟨S, y, hy, yS, sub, C⟩ := local_conn (W := W) (by omega) R R'
    (out (2 * i + 1) (by omega) (by omega)) (out (2 * i + 2) (by omega) (by omega))
    (out (2 * i + 3) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega) (by omega)
      (by omega)) (ne _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
    (ne _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun w hw => ⟨fun m => by
      obtain ⟨t, _, e⟩ := mem_image.mp m
      exact hW w hw t e.symm, hW w hw _, hW w hw _, hW w hw _⟩) e1 e2
    (by rwa [show a - 2 + 3 = a + 1 by omega])
  have fin : ∀ v', y = F v' → ∀ t ∈ S,
      ∃ s, t = F s ∧ (s = v ∨ 2 * i < s) ∧ s ≤ 2 * i + 4 ∧ s ≠ v' := by
    intro v' hv' t ht
    have m := sub ht
    simp only [mem_insert, mem_singleton] at m
    have nt : t ≠ y := fun e => yS (e ▸ ht)
    rcases m with m | m | m | m | m
    · exact ⟨_, m, by omega, by omega, fun e => nt (by rw [m, hv', e])⟩
    · exact ⟨_, m, by omega, by omega, fun e => nt (by rw [m, hv', e])⟩
    · exact ⟨_, m, by omega, by omega, fun e => nt (by rw [m, hv', e])⟩
    · exact ⟨_, m, by omega, by omega, fun e => nt (by rw [m, hv', e])⟩
    · exact ⟨_, m, by omega, by omega, fun e => nt (by rw [m, hv', e])⟩
  rcases hy with rfl | rfl
  · exact ⟨S, 2 * i + 3, Or.inr rfl, fin _ rfl, C⟩
  · exact ⟨S, 2 * i + 4, Or.inl rfl, fin _ rfl, C⟩)

inductive PauseN107 : Prop
  | go

/-- A blue path with `2 * J` edges, ends and `J + 1` points in `W`, and the other points among the
first `2 * i` positions of the cycle, without position `v`. -/
def Chain (col : Finset (Fin N) → Bool) (F : ℕ → Fin N) (W : Finset (Fin N)) (J i v : ℕ)
    (x y : Fin N) (T : Finset (Fin N)) : Prop :=
  (v = 2 * i ∨ v + 1 = 2 * i) ∧ x ≠ y ∧ x ∈ W ∧ y ∈ W ∧ LPath col false 3 (2 * J) x y T ∧
    (∀ t ∈ T, t ∈ W ∨ ∃ s, t = F s ∧ s ≤ 2 * i ∧ s ≠ v) ∧ (T ∩ W).card = J + 1

inductive PauseN108 : Prop
  | go

theorem Conn.pick (C : Conn col W S) (hW : 3 ≤ W.card) :
    ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ LPath col false 3 2 x y (insert x (insert y S)) := (by
  rcases C with ⟨x0, C⟩ | ⟨y, hy, C⟩
  · have : 1 < (W.erase x0).card := by have := pred_card_le_card_erase (s := W) (a := x0); omega
    obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.mp this
    rw [mem_erase] at hx hy
    exact ⟨x, hx.2, y, hy.2, xy, C x hx.2 y hy.2 xy hx.1 hy.1⟩
  · have : 0 < (W.erase y).card := by have := pred_card_le_card_erase (s := W) (a := y); omega
    obtain ⟨x, hx⟩ := card_pos.mp this
    rw [mem_erase] at hx
    exact ⟨x, hx.2, y, hy, hx.1, C x hx.2 hx.1⟩)

inductive PauseN109 : Prop
  | go

theorem chain_one {a : ℕ} {F : ℕ → Fin N} (h : Cyc col true 2 a F) (ha : 3 ≤ a)
    (no : ¬ HasCycle N 3 (a + 1) col true) (hW : ∀ w ∈ W, ∀ s, w ≠ F s) (cW : 3 ≤ W.card) (i : ℕ) :
    ∃ v x y T, Chain col F W 1 (i + 2) v x y T := (by
  obtain ⟨S, v', hv', hS, C⟩ := h.local ha no i (2 * i) (Or.inl rfl) hW
  obtain ⟨x, hx, y, hy, xy, P⟩ := C.pick cW
  refine ⟨v', x, y, _, by omega, xy, hx, hy, P, ?_, ?_⟩
  · intro t ht
    simp only [mem_insert] at ht
    rcases ht with rfl | rfl | ht
    · exact Or.inl hx
    · exact Or.inl hy
    · obtain ⟨s, e, _, h2, h3⟩ := hS t ht
      exact Or.inr ⟨s, e, by omega, h3⟩
  · rw [show 1 + 1 = 2 from rfl, ← card_pair xy]
    congr 1
    ext t
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | ht, hw⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · obtain ⟨s, e, _⟩ := hS t ht
        exact absurd e (hW t hw s)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hx⟩
      · exact ⟨Or.inr (Or.inl rfl), hy⟩)

inductive PauseN110 : Prop
  | go

/-- One more pair of edges; `z` and `w` are two fresh points of a larger set `U`. -/
theorem Chain.step {a J i v : ℕ} {F : ℕ → Fin N} {U : Finset (Fin N)} {x y z w : Fin N}
    (h : Cyc col true 2 a F) (ha : 3 ≤ a)
    (no : ¬ HasCycle N 3 (a + 1) col true) (hU : ∀ w ∈ U, ∀ s, w ≠ F s) (hi : i + 2 < a)
    (C : Chain col F W J i v x y T) (WU : W ⊆ U) (hz : z ∈ U) (hw : w ∈ U) (zw : z ≠ w)
    (zT : z ∉ T) (wT : w ∉ T) :
    ∃ v' x' z' S, (x' = x ∨ x' = y) ∧ (z' = z ∨ z' = w) ∧
      (v' = 2 * (i + 2) ∨ v' + 1 = 2 * (i + 2)) ∧
      LPath col false 3 (2 * (J + 1)) x' z' (T ∪ insert z' S) ∧
      (∀ t ∈ S, ∃ s, t = F s ∧ s ≤ 2 * (i + 2) ∧ s ≠ v') ∧
      (∀ t ∈ T, t ∈ W ∨ ∃ s, t = F s ∧ s ≤ 2 * (i + 2) ∧ s ≠ v') := (by
  obtain ⟨hv, xy, hx, hy, P, hT, cT⟩ := C
  obtain ⟨S, v', hv', hS, C⟩ := h.local (W := {x, y, z, w}) ha no i v hv (by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [hU _ (WU hx), hU _ (WU hy), hU _ hz, hU _ hw])
  obtain ⟨x', z', h1, h2, Q⟩ := C.extend xy zw zT wT P (by
    intro t ht m
    obtain ⟨s, rfl, h1, h2, h3⟩ := hS t ht
    rcases hT _ m with m | ⟨s', e, h4, h5⟩
    · exact hU _ (WU m) s rfl
    · have := h.inj _ _ e (by omega) (by omega)
      omega)
  refine ⟨v', x', z', S, h1, h2, by omega, Q, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, e, _, h2, h3⟩ := hS t ht
    exact ⟨s, e, by omega, h3⟩
  · intro t ht
    rcases hT t ht with m | ⟨s, e, h4, h5⟩
    · exact Or.inl m
    · exact Or.inr ⟨s, e, by omega, by omega⟩)

inductive Pause25 : Prop
  | go

inductive PauseN111 : Prop
  | go

theorem chain {a : ℕ} {F : ℕ → Fin N} (h : Cyc col true 2 a F) (ha : 3 ≤ a)
    (no : ¬ HasCycle N 3 (a + 1) col true) (hW : ∀ w ∈ W, ∀ s, w ≠ F s) (i J : ℕ)
    (cW : J + 3 ≤ W.card) (hi : i + 2 * (J + 1) < a) :
    ∃ v x y T, Chain col F W (J + 1) (i + 2 * (J + 1)) v x y T := (by
  induction J with
  | zero => exact chain_one h ha no hW (by omega) i
  | succ J ih =>
    obtain ⟨v, x, y, T, C⟩ := ih (by omega) (by omega)
    have cT := C.2.2.2.2.2.2
    have : 1 < (W \ T).card := by
      have := card_sdiff_add_card_inter W T
      rw [inter_comm] at this
      omega
    obtain ⟨z, hz, w, hw, zw⟩ := one_lt_card.mp this
    rw [mem_sdiff] at hz hw
    obtain ⟨v', x', z', S, h1, h2, h3, Q, h4, h5⟩ := C.step h ha no hW (by omega) subset_rfl
      hz.1 hw.1 zw hz.2 hw.2
    have hx' : x' ∈ T ∧ x' ∈ W := by
      rcases h1 with rfl | rfl
      exacts [⟨C.2.2.2.2.1.left_mem, C.2.2.1⟩, ⟨C.2.2.2.2.1.right_mem, C.2.2.2.1⟩]
    have hz' : z' ∉ T ∧ z' ∈ W := by
      rcases h2 with rfl | rfl
      exacts [⟨hz.2, hz.1⟩, ⟨hw.2, hw.1⟩]
    refine ⟨v', x', z', _, by omega, fun e => hz'.1 (e ▸ hx'.1), hx'.2, hz'.2, Q, ?_, ?_⟩
    · intro t ht
      rw [mem_union, mem_insert] at ht
      rcases ht with ht | rfl | ht
      · exact h5 t ht
      · exact Or.inl hz'.2
      · exact Or.inr (h4 t ht)
    · have e : (T ∪ insert z' S) ∩ W = insert z' (T ∩ W) := by
        ext t
        simp only [mem_inter, mem_union, mem_insert]
        constructor
        · rintro ⟨ht | rfl | ht, hw⟩
          · exact Or.inr ⟨ht, hw⟩
          · exact Or.inl rfl
          · obtain ⟨s, e, _⟩ := h4 t ht
            exact absurd e (hW t hw s)
        · rintro (rfl | ⟨ht, hw⟩)
          · exact ⟨Or.inr (Or.inl rfl), hz'.2⟩
          · exact ⟨Or.inl ht, hw⟩
      rw [e, card_insert_of_notMem (fun m => hz'.1 (mem_inter.mp m).1), cT])

inductive PauseN112 : Prop
  | go

/-- A red triple `{z, F (2 a - 1), F 0}` makes the triples at the end of the cycle blue. -/
theorem blue_end {a v : ℕ} {F : ℕ → Fin N} {z w : Fin N} (h : Cyc col true 2 a F) (ha : 3 ≤ a)
    (no : ¬ HasCycle N 3 (a + 1) col true) (hz : ∀ s, z ≠ F s) (hw : ∀ s, w ≠ F s) (wz : w ≠ z)
    (g : col {z, F (2 * a - 1), F 0} = true) (hv : v + 2 = 2 * a ∨ v + 3 = 2 * a) :
    col {F v, w, F (2 * a - 1)} = false ∧ col {F v, w, z} = false := (by
  have P := h.around (by omega) ha (a - 1) (0 + a * 2) (v + a * 2) (by omega) (by omega)
    (by omega) (by omega)
  rw [h.per, h.per] at P
  have o : ∀ x, (∀ s, x ≠ F s) →
      x ∉ (Icc ((a - 1) * 2 + 2) ((a - 1) * 2 + a * 2)).image F := by
    intro x hx m
    obtain ⟨t, _, e⟩ := mem_image.mp m
    exact hx t e.symm
  have o' : F (2 * a - 1) ∉ (Icc ((a - 1) * 2 + 2) ((a - 1) * 2 + a * 2)).image F := by
    intro m
    obtain ⟨t, ht, e⟩ := mem_image.mp m
    rw [mem_Icc] at ht
    have := h.inj _ _ e (by omega) (by omega)
    omega
  constructor
  · by_contra c
    rw [Bool.not_eq_false] at c
    refine no ?_
    have := closeTwo (by omega) P (o w hw) o' (o z hz) (hw _) wz (hz _).symm c
      (re g (by clear * -; simp; tauto))
    rwa [show a - 1 + 2 = a + 1 by omega] at this
  · by_contra c
    rw [Bool.not_eq_false] at c
    refine no ?_
    have := closeTwo (by omega) P (o w hw) (o z hz) o' wz (hw _) (hz _) c g
    rwa [show a - 1 + 2 = a + 1 by omega] at this)

inductive PauseN113 : Prop
  | go

/-- Closing when `m = 2 s + 2` and there is a red triple. -/
theorem close_even_aux {a l v : ℕ} {F : ℕ → Fin N} {x y z t : Fin N} (h : Cyc col true 2 a F)
    (ha : 3 ≤ a) (no : ¬ HasCycle N 3 (a + 1) col true) (hl : 1 ≤ l)
    (hW : ∀ w ∈ W, ∀ s, w ≠ F s) (hz : z ∈ W) (g : col {z, F (2 * a - 1), F 0} = true)
    (hv : v + 2 = 2 * a ∨ v + 3 = 2 * a) (P : LPath col false 3 l x y T) (hx : x ∈ W) (hy : y ∈ W)
    (ht : t ∈ W) (tT : t ∉ T) (hT : ∀ t ∈ T, t ∈ W ∨ ∃ s, t = F s ∧ s ≤ 2 * a - 2 ∧ s ≠ v)
    (hh : z = t ∨ z = x ∨ z = y) : HasCycle N 3 (l + 2) col false := (by
  have xy := P.ne (by omega) hl
  have mx := P.left_mem
  have my := P.right_mem
  have B : ∀ w ∈ W, w ≠ z → _ := fun w hw wz => blue_end h ha no (hW z hz) (hW w hw) wz g hv
  have o1 : F v ∉ T := by
    intro m
    rcases hT _ m with m | ⟨s, e, h1, h2⟩
    · exact hW _ m _ rfl
    · have := h.inj _ _ e (by omega) (by omega)
      omega
  have o2 : F (2 * a - 1) ∉ T := by
    intro m
    rcases hT _ m with m | ⟨s, e, h1, h2⟩
    · exact hW _ m _ rfl
    · have := h.inj _ _ e (by omega) (by omega)
      omega
  have o3 : F v ≠ F (2 * a - 1) := by
    intro e
    have := h.inj _ _ e (by omega) (by omega)
    omega
  rcases hh with rfl | rfl | rfl
  · have b1 := (B y hy (fun e => tT (e ▸ my))).2
    have b2 := (B x hx (fun e => tT (e ▸ mx))).1
    exact closeTwo hl P tT o1 o2 (hW _ ht _) (hW _ ht _) o3 (re b1 (by clear * -; simp; tauto))
      (re b2 (by clear * -; simp; tauto))
  · have b1 := (B y hy xy.symm).1
    have b2 := (B t ht (fun e => tT (e ▸ mx))).2
    exact closeTwo hl P o2 o1 tT o3.symm (hW _ ht _).symm (hW _ ht _).symm (re b1 (by clear * -; simp; tauto))
      b2
  · have b1 := (B t ht (fun e => tT (e ▸ my))).2
    have b2 := (B x hx xy).1
    exact closeTwo hl P tT o1 o2 (hW _ ht _) (hW _ ht _) o3 (re b1 (by clear * -; simp; tauto))
      (re b2 (by clear * -; simp; tauto)))

inductive Pause26 : Prop
  | go

inductive PauseN114 : Prop
  | go

theorem fresh (h : (T ∩ W).card < W.card) : ∃ t ∈ W, t ∉ T := (by
  by_contra c
  push Not at c
  exact absurd h (not_lt.mpr (card_le_card (fun t ht => mem_inter.mpr ⟨c t ht, ht⟩))))

inductive PauseN115 : Prop
  | go

theorem close_even {a s : ℕ} {F : ℕ → Fin N} {z : Fin N} (h : Cyc col true 2 a F)
    (ha : 3 ≤ a) (no : ¬ HasCycle N 3 (a + 1) col true) (hs : 1 ≤ s) (hn : 2 * s + 1 ≤ a)
    (hW : ∀ w ∈ W, ∀ s, w ≠ F s) (cW : W.card = s + 2) (hz : z ∈ W)
    (g : col {z, F (2 * a - 1), F 0} = true) : HasCycle N 3 (2 * s + 2) col false := (by
  rcases Nat.lt_or_ge 1 s with s2 | s1
  · have hW0 : ∀ w ∈ W.erase z, ∀ s, w ≠ F s := fun w hw => hW w (mem_of_mem_erase hw)
    have cW0 : (W.erase z).card = s + 1 := by rw [card_erase_of_mem hz, cW]; omega
    obtain ⟨v, x, y, T, C⟩ := chain h ha no hW0 (a - 3 - 2 * (s - 1)) (s - 2) (by omega) (by omega)
    rw [show s - 2 + 1 = s - 1 by omega,
      show a - 3 - 2 * (s - 1) + 2 * (s - 1) = a - 3 by omega] at C
    obtain ⟨t, ht, tT⟩ := fresh (T := T) (W := W.erase z) (by rw [C.2.2.2.2.2.2]; omega)
    have zT : z ∉ T := by
      intro m
      rcases C.2.2.2.2.2.1 z m with m | ⟨s, e, _⟩
      · exact absurd rfl (ne_of_mem_erase m)
      · exact hW z hz s e
    have zt : z ≠ t := (ne_of_mem_erase ht).symm
    have htW := mem_of_mem_erase ht
    obtain ⟨v', x', z', S, h1, h2, h3, Q, h4, h5⟩ := C.step h ha no hW (by omega)
      (erase_subset _ _) hz htW zt zT tT
    rw [show s - 1 + 1 = s by omega] at Q
    rw [show a - 3 + 2 = a - 1 by omega] at h3 h4 h5
    have hx' : x' ∈ W := by
      rcases h1 with rfl | rfl
      exacts [mem_of_mem_erase C.2.2.1, mem_of_mem_erase C.2.2.2.1]
    have nS : ∀ q ∈ W, q ∉ S := fun q hq m => by
      obtain ⟨s, e, _⟩ := h4 q m
      exact hW q hq s e
    have hz' : z' ∈ W := by
      rcases h2 with rfl | rfl
      exacts [hz, htW]
    have hT : ∀ t ∈ T ∪ insert z' S, t ∈ W ∨ ∃ s, t = F s ∧ s ≤ 2 * a - 2 ∧ s ≠ v' := by
      intro q hq
      rw [mem_union, mem_insert] at hq
      rcases hq with hq | rfl | hq
      · rcases h5 q hq with m | ⟨s, e, h6, h7⟩
        · exact Or.inl (mem_of_mem_erase m)
        · exact Or.inr ⟨s, e, by omega, h7⟩
      · exact Or.inl hz'
      · obtain ⟨s, e, h6, h7⟩ := h4 q hq
        exact Or.inr ⟨s, e, by omega, h7⟩
    rcases h2 with rfl | rfl
    · refine close_even_aux h ha no (by omega) hW hz g (by omega) Q hx' hz' htW ?_ hT (by simp)
      simp only [mem_union, mem_insert, not_or]
      exact ⟨tT, zt.symm, nS _ htW⟩
    · refine close_even_aux h ha no (by omega) hW hz g (by omega) Q hx' hz' hz ?_ hT (by simp)
      simp only [mem_union, mem_insert, not_or]
      exact ⟨zT, zt, nS _ hz⟩
  · obtain rfl : s = 1 := by omega
    obtain ⟨v, x, y, T, C⟩ := chain_one h ha no hW (by omega) (a - 3)
    rw [show a - 3 + 2 = a - 1 by omega] at C
    obtain ⟨hv, xy, hx, hy, P, hT, cT⟩ := C
    have hT' : ∀ t ∈ T, t ∈ W ∨ ∃ s, t = F s ∧ s ≤ 2 * a - 2 ∧ s ≠ v := by
      intro q hq
      rcases hT q hq with m | ⟨s, e, h6, h7⟩
      · exact Or.inl m
      · exact Or.inr ⟨s, e, by omega, h7⟩
    by_cases zT : z ∈ T
    · obtain ⟨t, ht, tT⟩ := fresh (T := T) (W := W) (by omega)
      have e : ({x, y} : Finset (Fin N)) = T ∩ W := by
        apply eq_of_subset_of_card_le
        · intro q hq
          simp only [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl
          exacts [mem_inter.mpr ⟨P.left_mem, hx⟩, mem_inter.mpr ⟨P.right_mem, hy⟩]
        · rw [cT, card_pair xy]
      have m : z ∈ ({x, y} : Finset (Fin N)) := e ▸ mem_inter.mpr ⟨zT, hz⟩
      simp only [mem_insert, mem_singleton] at m
      exact close_even_aux h ha no (by omega) hW hz g (by omega) P hx hy ht tT hT' (Or.inr m)
    · exact close_even_aux h ha no (by omega) hW hz g (by omega) P hx hy hz zT hT' (Or.inl rfl))

inductive Pause27 : Prop
  | go

inductive PauseN116 : Prop
  | go

/-- Closing when `m = 2 s + 1` and there is a red triple. -/
theorem close_odd {a s : ℕ} {F : ℕ → Fin N} {z : Fin N} (h : Cyc col true 2 a F)
    (ha : 3 ≤ a) (no : ¬ HasCycle N 3 (a + 1) col true) (hs : 1 ≤ s) (hn : 2 * s ≤ a)
    (hW : ∀ w ∈ W, ∀ s, w ≠ F s) (cW : W.card = s + 2) (hz : z ∈ W)
    (g : col {z, F (2 * a - 1), F 0} = true) : HasCycle N 3 (2 * s + 1) col false := (by
  have B : ∀ w ∈ W, w ≠ z → ∀ v, (v + 2 = 2 * a ∨ v + 3 = 2 * a) → _ :=
    fun w hw wz v hv => blue_end h ha no (hW z hz) (hW w hw) wz g hv
  have ne : ∀ s t, s < 2 * a → t < 2 * a → s ≠ t → F s ≠ F t := by
    intro s t _ _ st e
    exact st (h.inj _ _ e (by omega) (by omega))
  have n1 := ne (2 * a - 3) (2 * a - 1) (by omega) (by omega) (by omega)
  have n2 := ne (2 * a - 3) (2 * a - 2) (by omega) (by omega) (by omega)
  have n3 := ne (2 * a - 2) (2 * a - 1) (by omega) (by omega) (by omega)
  have hW0 : ∀ w ∈ W.erase z, ∀ s, w ≠ F s := fun w hw => hW w (mem_of_mem_erase hw)
  have cW0 : (W.erase z).card = s + 1 := by rw [card_erase_of_mem hz, cW]; omega
  have zW := hW z hz
  rcases Nat.lt_or_ge 1 s with s2 | s1
  · obtain ⟨v, x, y, T, C⟩ := chain h ha no hW0 (a - 2 * s) (s - 2) (by omega) (by omega)
    rw [show s - 2 + 1 = s - 1 by omega, show a - 2 * s + 2 * (s - 1) = a - 2 by omega] at C
    obtain ⟨hv, xy, hx, hy, P, hT, cT⟩ := C
    obtain ⟨t, ht, tT⟩ := fresh (T := T) (W := W.erase z) (by rw [cT]; omega)
    have oF : ∀ p, 2 * a - 4 < p → p < 2 * a → F p ∉ T := by
      intro p h1 h2 m
      rcases hT _ m with m | ⟨s, e, h3, h4⟩
      · exact hW0 _ m _ rfl
      · exact ne _ _ (by omega) (by omega) (by omega) e
    have zT : z ∉ T := by
      intro m
      rcases hT z m with m | ⟨s, e, _⟩
      · exact absurd rfl (ne_of_mem_erase m)
      · exact hW z hz s e
    rw [mem_erase] at hx hy ht
    have tW := hW t ht.2
    have b1 := (B y hy.2 hy.1 (2 * a - 3) (by omega)).1
    have b2 := (B t ht.2 ht.1 (2 * a - 2) (by omega)).1
    have b3 := (B x hx.2 hx.1 (2 * a - 2) (by omega)).2
    have := closeThree (by omega) P (oF (2 * a - 3) (by omega) (by omega))
      (oF (2 * a - 1) (by omega) (by omega)) tT (oF (2 * a - 2) (by omega) (by omega)) zT
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨n1, (tW _).symm, n2, (zW _).symm⟩, ⟨(tW _).symm, n3.symm, (zW _).symm⟩,
          ⟨tW _, ht.1⟩, (zW _).symm⟩) (re b1 (by clear * -; simp; tauto)) (re b2 (by clear * -; simp; tauto)) (re b3 (by clear * -; simp; tauto))
    rwa [show 2 * (s - 1) + 3 = 2 * s + 1 by omega] at this
  · obtain rfl : s = 1 := by omega
    obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.mp (by omega : 1 < (W.erase z).card)
    rw [mem_erase] at hx hy
    have xW := hW x hx.2
    have yW := hW y hy.2
    have b1 := (B x hx.2 hx.1 (2 * a - 3) (by omega)).1
    have b2 := (B y hy.2 hy.1 (2 * a - 2) (by omega)).1
    have b3 := (B x hx.2 hx.1 (2 * a - 2) (by omega)).2
    have P := LPath.single (k := 3) (card3 (xW _).symm n1 (xW _)) (x := x) (y := F (2 * a - 1))
      (by simp) (by simp) (xW _) b1
    exact closeTwo le_rfl P (x1 := y) (y1 := F (2 * a - 2)) (x2 := z)
      (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨yW _, xy.symm, yW _⟩)
      (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨n2.symm, (xW _).symm, n3⟩)
      (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨zW _, hx.1.symm, zW _⟩) (yW _) hy.1 (zW _).symm (re b2 (by clear * -; simp; tauto))
      (re b3 (by clear * -; simp; tauto)))

inductive Pause28 : Prop
  | go

inductive PauseN117 : Prop
  | go

/-- When all triples of `W` with two consecutive points are blue, a blue path grows. -/
theorem run {p y : Fin N} {F : ℕ → Fin N} {L c lo hi : ℕ}
    (ne : ∀ s t, s < L → t < L → s ≠ t → F s ≠ F t) (hW : ∀ w ∈ W, ∀ s, w ≠ F s)
    (B : ∀ w ∈ W, ∀ s, col {w, F s, F (s + 1)} = false)
    (P : LPath col false 3 l p y T) (hy : y ∈ W)
    (hT : ∀ t ∈ T, t ∈ W ∨ ∃ s, t = F s ∧ lo ≤ s ∧ s < hi) (cT : (T ∩ W).card = c) (lh : lo ≤ hi)
    (J : ℕ) (cW : c + J ≤ W.card) (hL : hi + 3 * J ≤ L) :
    ∃ y' T', LPath col false 3 (l + 2 * J) p y' T' ∧ y' ∈ W ∧
      (∀ t ∈ T', t ∈ W ∨ ∃ s, t = F s ∧ lo ≤ s ∧ s < hi + 3 * J) ∧ (T' ∩ W).card = c + J := (by
  induction J with
  | zero => exact ⟨y, T, P, hy, hT, cT⟩
  | succ J ih =>
    obtain ⟨x, U, Q, hx, hU, cU⟩ := ih (by omega) (by omega)
    obtain ⟨z, hz, zU⟩ := fresh (T := U) (W := W) (by omega)
    have xU := Q.right_mem
    have xz : x ≠ z := fun e => zU (e ▸ xU)
    have n1 := ne (hi + 3 * J) (hi + 3 * J + 1) (by omega) (by omega) (by omega)
    have n2 := ne (hi + 3 * J) (hi + 3 * J + 2) (by omega) (by omega) (by omega)
    have n3 := ne (hi + 3 * J + 1) (hi + 3 * J + 2) (by omega) (by omega) (by omega)
    have oU : ∀ s, hi + 3 * J ≤ s → s < L → F s ∉ U := by
      intro s h1 h2 m
      rcases hU _ m with m | ⟨t, e, h3, h4⟩
      · exact hW _ m _ rfl
      · exact ne _ _ (by omega) (by omega) (by omega) e
    have o1 := oU (hi + 3 * J) (by omega) (by omega)
    have o2 := oU (hi + 3 * J + 1) (by omega) (by omega)
    have o3 := oU (hi + 3 * J + 2) (by omega) (by omega)
    have xW := hW x hx
    have zW := hW z hz
    have b1 := B x hx (hi + 3 * J)
    have b2 : col {z, F (hi + 3 * J + 1), F (hi + 3 * J + 2)} = false := B z hz (hi + 3 * J + 1)
    have b3 : col {F (hi + 3 * J + 1), F (hi + 3 * J + 2), z} = false := re b2 (by clear * -; simp; tauto)
    have nd : [x, F (hi + 3 * J), F (hi + 3 * J + 1), F (hi + 3 * J + 2), z].Nodup := by
      have x1 := xW (hi + 3 * J)
      have x2 := xW (hi + 3 * J + 1)
      have x3 := xW (hi + 3 * J + 2)
      have z1 := (zW (hi + 3 * J)).symm
      have z2 := (zW (hi + 3 * J + 1)).symm
      have z3 := (zW (hi + 3 * J + 2)).symm
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨x1, x2, x3, xz⟩, ⟨n1, n2, z1⟩, ⟨n3, z2⟩, z3⟩
    have R := path2 nd b1 b3
    have T' := Q.trans R (by clear * - xU o1 o2 o3 zU; ext v; simp only [mem_inter, mem_insert, mem_singleton]; grind)
    rw [show l + 2 * J + 2 = l + 2 * (J + 1) by ring] at T'
    have nz : z ∉ U ∩ W := fun m => zU (mem_inter.mp m).1
    refine ⟨z, _, T', hz, ?_, ?_⟩
    · intro t ht
      simp only [mem_union, mem_insert, mem_singleton] at ht
      rcases ht with ht | rfl | rfl | rfl | rfl | rfl
      · rcases hU t ht with m | ⟨s, e, h3, h4⟩
        · exact Or.inl m
        · exact Or.inr ⟨s, e, h3, by omega⟩
      · exact Or.inl hx
      · exact Or.inr ⟨_, rfl, by omega, by omega⟩
      · exact Or.inr ⟨_, rfl, by omega, by omega⟩
      · exact Or.inr ⟨_, rfl, by omega, by omega⟩
      · exact Or.inl hz
    · rw [show c + (J + 1) = (U ∩ W).card + 1 by omega,
        ← card_insert_of_notMem nz]
      congr 1
      ext t
      simp only [mem_inter, mem_union, mem_insert, mem_singleton]
      constructor
      · rintro ⟨ht | rfl | rfl | rfl | rfl | rfl, hw⟩
        · exact Or.inr ⟨ht, hw⟩
        · exact Or.inr ⟨xU, hw⟩
        · exact (hW _ hw _ rfl).elim
        · exact (hW _ hw _ rfl).elim
        · exact (hW _ hw _ rfl).elim
        · exact Or.inl rfl
      · rintro (rfl | ⟨ht, hw⟩)
        · exact ⟨by simp, hz⟩
        · exact ⟨Or.inl ht, hw⟩)

inductive Pause29 : Prop
  | go

inductive PauseN118 : Prop
  | go

/-- All triples blue, `m = 2 s + 2`. -/
theorem all_even {F : ℕ → Fin N} {L s : ℕ}
    (ne : ∀ s t, s < L → t < L → s ≠ t → F s ≠ F t) (hW : ∀ w ∈ W, ∀ s, w ≠ F s)
    (B : ∀ w ∈ W, ∀ s, col {w, F s, F (s + 1)} = false) (hs : 1 ≤ s) (cW : W.card = s + 2)
    (hL : 3 * s + 3 ≤ L) : HasCycle N 3 (2 * s + 2) col false := (by
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < W.card)
  have P : LPath col false 3 0 x x {x} := by
    refine ⟨fun _ => x, ?_, by simp, rfl, rfl, by intro i hi; omega⟩
    intro i hi j hj _
    simp only [Set.mem_Iio] at hi hj
    omega
  obtain ⟨y, T, Q, hy, hT, cT⟩ := run (lo := 0) (hi := 0) (c := 1) ne hW B P hx
    (by intro t ht; rw [mem_singleton] at ht; exact Or.inl (ht ▸ hx))
    (by rw [singleton_inter_of_mem hx, card_singleton]) le_rfl s (by omega) (by omega)
  have oT : ∀ t, 3 * s ≤ t → t < L → F t ∉ T := by
    intro t h1 h2 m
    rcases hT _ m with m | ⟨u, e, h3, h4⟩
    · exact hW _ m _ rfl
    · exact ne _ _ (by omega) (by omega) (by omega) e
  rw [Nat.zero_add] at Q
  have b2 : col {x, F (3 * s + 1), F (3 * s + 2)} = false := B x hx (3 * s + 1)
  exact closeTwo (by omega) Q (oT (3 * s) (by omega) (by omega))
    (oT (3 * s + 1) (by omega) (by omega)) (oT (3 * s + 2) (by omega) (by omega))
    (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega))
    (ne _ _ (by omega) (by omega) (by omega)) (B y hy (3 * s))
    (re b2 (by clear * -; simp; tauto)))

inductive PauseN119 : Prop
  | go

/-- All triples blue, `m = 2 s + 1`. -/
theorem all_odd {F : ℕ → Fin N} {L s : ℕ}
    (ne : ∀ s t, s < L → t < L → s ≠ t → F s ≠ F t) (hW : ∀ w ∈ W, ∀ s, w ≠ F s)
    (B : ∀ w ∈ W, ∀ s, col {w, F s, F (s + 1)} = false) (hs : 1 ≤ s) (cW : W.card = s + 2)
    (hL : 3 * s + 1 ≤ L) : HasCycle N 3 (2 * s + 1) col false := (by
  obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.mp (by omega : 1 < W.card)
  have xW := hW x hx
  have yW := hW y hy
  have n1 := ne 1 2 (by omega) (by omega) (by omega)
  have n2 := ne 1 3 (by omega) (by omega) (by omega)
  have n3 := ne 2 3 (by omega) (by omega) (by omega)
  have b1 : col {x, F 1, F 2} = false := B x hx 1
  have b2 : col {y, F 2, F 3} = false := B y hy 2
  have eW : ({F 1, x, F 2, F 3, y} : Finset (Fin N)) ∩ W = {x, y} := by
    ext t
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hw⟩
      · exact (hW _ hw _ rfl).elim
      · exact Or.inl rfl
      · exact (hW _ hw _ rfl).elim
      · exact (hW _ hw _ rfl).elim
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨by simp, hx⟩
      · exact ⟨by simp, hy⟩
  have P := path2 (x := F 1) (c := x) (d := F 2) (e := F 3) (y := y) (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨(xW _).symm, n1, n2, (yW _).symm⟩, ⟨xW _, xW _, xy⟩, ⟨n3, (yW _).symm⟩,
        (yW _).symm⟩)
    (re b1 (by clear * -; simp; tauto)) (re b2 (by clear * -; simp; tauto))
  obtain ⟨z, T, Q, hz, hT, cT⟩ := run (lo := 1) (hi := 4) (c := 2) ne hW B P hy
    (by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr ⟨_, rfl, by omega, by omega⟩
      · exact Or.inl hx
      · exact Or.inr ⟨_, rfl, by omega, by omega⟩
      · exact Or.inr ⟨_, rfl, by omega, by omega⟩
      · exact Or.inl hy)
    (by rw [eW, card_pair xy]) (by omega) (s - 1) (by omega) (by omega)
  have oT : F 0 ∉ T := by
    intro m
    rcases hT _ m with m | ⟨u, e, h3, h4⟩
    · exact hW _ m _ rfl
    · exact ne _ _ (by omega) (by omega) (by omega) e
  have zW := hW z hz
  have m1 := Q.left_mem
  have m2 := Q.right_mem
  have := Q.close_edge (E := {z, F 0, F 1}) (by omega) (by omega)
    (card3 (zW _) (zW _) (ne _ _ (by omega) (by omega) (by omega))) (B z hz 0)
    (by clear * - m1 m2 oT; ext v; simp only [mem_inter, mem_insert, mem_singleton]; grind)
  rwa [show 2 + 2 * (s - 1) + 1 = 2 * s + 1 by omega] at this)

inductive Pause30 : Prop
  | go

inductive PauseN120 : Prop
  | go

/-- The cycle read from another edge. -/
theorem Cyc.shift {a : ℕ} {F : ℕ → Fin N} (h : Cyc col b 2 a F) (i : ℕ) :
    Cyc col b 2 a (fun s => F (s + 2 * i)) := (by
  refine ⟨?_, ?_, ?_⟩
  · intro s t e h1 h2
    have := h.inj _ _ e (by omega) (by omega)
    omega
  · intro s
    show F (s + a * 2 + 2 * i) = F (s + 2 * i)
    rw [← h.per (s + 2 * i)]
    congr 1; omega
  · intro j
    rw [← h.edge (j + i)]
    congr 1
    apply image_congr
    intro t _
    show F _ = F _
    congr 1; ring)

inductive PauseN121 : Prop
  | go

/-- The cycle read backwards, from position `2 i`. -/
theorem Cyc.back {a : ℕ} {F : ℕ → Fin N} (h : Cyc col b 2 a F) (ha : 1 ≤ a) (i : ℕ) :
    Cyc col b 2 a (fun s => F (2 * i + 2 * a - s % (2 * a))) := (by
  refine cyc_of (f := fun s => F (2 * i + 2 * a - s)) ha (by omega) ?_ ?_
  · intro s hs t ht e
    simp only [Set.mem_Iio] at hs ht
    have := h.inj _ _ e (by omega) (by omega)
    omega
  · intro j hj
    rw [← h.tri (i + a - j - 1)]
    congr 1
    have e0 : (j * 2 + 0) % (2 * a) = j * 2 := Nat.mod_eq_of_lt (by omega)
    have e1 : (j * 2 + 1) % (2 * a) = j * 2 + 1 := Nat.mod_eq_of_lt (by omega)
    have e2 : F (2 * i + 2 * a - (j * 2 + 2) % (2 * a)) = F (2 * (i + a - j - 1)) := by
      rcases Nat.lt_or_ge (j * 2 + 2) (2 * a) with u | u
      · rw [Nat.mod_eq_of_lt u]
        congr 1; omega
      · rw [show j * 2 + 2 = 2 * a by omega, Nat.mod_self, ← h.per (2 * (i + a - j - 1))]
        congr 1; omega
    ext v
    simp only [mem_insert, mem_singleton, mem_image, mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      · right; right; rw [e0]; congr 1; omega
      · right; left; rw [e1]; congr 1; omega
      · left; exact e2
    · rintro (rfl | rfl | rfl)
      · exact ⟨2, by omega, e2⟩
      · exact ⟨1, by omega, by rw [e1]; congr 1; omega⟩
      · exact ⟨0, by omega, by rw [e0]; congr 1; omega⟩)

inductive PauseN122 : Prop
  | go

/-- A red triple next to the cycle gives the blue cycle. -/
theorem red_case {a m : ℕ} {F : ℕ → Fin N} {z : Fin N} (h : Cyc col true 2 a F)
    (ha : 4 ≤ a) (no : ¬ HasCycle N 3 (a + 1) col true) (hm : 3 ≤ m) (hn : m ≤ a + 1)
    (hW : ∀ w ∈ W, ∀ s, w ≠ F s) (cW : W.card = (m - 1) / 2 + 2) (hz : z ∈ W)
    (g : col {z, F (2 * a - 1), F 0} = true) : HasCycle N 3 m col false := (by
  rcases Nat.even_or_odd' m with ⟨s, rfl | rfl⟩
  · have := close_even (s := s - 1) h (by omega) no (by omega) (by omega) hW (by omega) hz g
    rwa [show 2 * (s - 1) + 2 = 2 * s by omega] at this
  · exact close_odd (s := s) h (by omega) no (by omega) (by omega) hW (by omega) hz g)

inductive PauseN123 : Prop
  | go

/-- The induction step for triples. -/
theorem cyc_step {a m : ℕ} {F : ℕ → Fin N} (h : Cyc col true 2 a F)
    (ha : 4 ≤ a) (no : ¬ HasCycle N 3 (a + 1) col true) (hm : 3 ≤ m) (hn : m ≤ a + 1)
    (hW : ∀ w ∈ W, ∀ s, w ≠ F s) (cW : W.card = (m - 1) / 2 + 2) : HasCycle N 3 m col false := (by
  by_contra c
  have B : ∀ w ∈ W, ∀ s, col {w, F s, F (s + 1)} = false := by
    intro w hw s
    by_contra g
    rw [Bool.not_eq_false] at g
    rcases Nat.even_or_odd' s with ⟨i, rfl | rfl⟩
    · refine c (red_case (h.back (by omega) i) ha no hm hn (fun w hw s => hW w hw _) cW hw ?_)
      have e1 : (2 * a - 1) % (2 * a) = 2 * a - 1 := Nat.mod_eq_of_lt (by omega)
      have e2 : 2 * i + 2 * a - (2 * a - 1) = 2 * i + 1 := by omega
      have e3 : F (2 * i + 2 * a - 0) = F (2 * i) := by
        rw [← h.per (2 * i)]; congr 1; omega
      simp only [e1, Nat.zero_mod, e2, e3]
      exact re g (by clear * -; simp; tauto)
    · refine c (red_case (h.shift (i + 1)) ha no hm hn (fun w hw s => hW w hw _) cW hw ?_)
      have e1 : F (2 * a - 1 + 2 * (i + 1)) = F (2 * i + 1) := by
        rw [← h.per (2 * i + 1)]; congr 1; omega
      have e2 : F (0 + 2 * (i + 1)) = F (2 * i + 1 + 1) := by congr 1; omega
      simp only [e1, e2]
      exact g
  have ne : ∀ s t, s < 2 * a → t < 2 * a → s ≠ t → F s ≠ F t := by
    intro s t _ _ st e
    exact st (h.inj _ _ e (by omega) (by omega))
  rcases Nat.even_or_odd' m with ⟨s, rfl | rfl⟩
  · refine c ?_
    have := all_even (s := s - 1) ne hW B (by omega) (by omega) (by omega)
    rwa [show 2 * (s - 1) + 2 = 2 * s by omega] at this
  · exact c (all_odd (s := s) ne hW B (by omega) (by omega) (by omega)))

inductive Pause31 : Prop
  | go

inductive PauseN124 : Prop
  | go

theorem step_three : Step 3 := (by
  intro n m hn hm hmn col hc
  by_cases no : HasCycle _ 3 n col true
  · exact Or.inl no
  refine Or.inr ?_
  obtain ⟨f, inj, edges⟩ := hc
  have h : Cyc col true 2 (n - 1) (fun s => f (s % (2 * (n - 1)))) :=
    cyc_of (f := f) (by omega) (by omega) inj edges
  refine cyc_step (W := ((range (2 * (n - 1))).image f)ᶜ) h (by omega)
    (by rwa [show n - 1 + 1 = n by omega]) hm (by omega) ?_ ?_
  · intro w hw s e
    refine mem_compl.mp hw ?_
    rw [e]
    exact mem_image_of_mem f (mem_range.mpr (Nat.mod_lt _ (by omega)))
  · rw [card_compl, Fintype.card_fin, card_image_of_injOn (by rw [coe_range]; exact inj),
      card_range]
    show 2 * n + (m - 1) / 2 - 2 * (n - 1) = (m - 1) / 2 + 2
    omega)

end Three
section Joint
theorem main_of_build (build : ∀ k, 4 ≤ k → Build k) :
    type_of% @OMA.S_arxiv_1806_07720.main := (by
  have step : ∀ k, 3 ≤ k → Step k := by
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with h | rfl
    · intro n m hn hm hmn col hc
      by_contra bad
      have hr := fun e => bad (Or.inl e)
      have hb := fun e => bad (Or.inr e)
      have paths := build k h n m hn hm hmn col hc hr hb
      have closed := Joint.close h (by omega) (by omega) paths
      rw [Nat.sub_add_cancel (by omega : 2 ≤ n), Nat.sub_add_cancel (by omega : 2 ≤ m)] at closed
      exact bad closed
    · exact step_three
  have upper := fun k hk => upper_of_step hk (step k hk)
  exact assemble (fun k n m hk => upper k hk n m))

end Joint
end H

inductive PauseN125 : Prop
  | go

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_07720.main :=
  H.main_of_build fun k hk => H.build hk
