import OMAReductions.R_arxiv_2507_10266_R2
import Mathlib

-- Credit: @ckpxgfnksd-max
-- Parent: @zxcipo753, #251095. Harutyunyan et al., arXiv:2507.10266, Conjecture 7.

namespace OMA.R_arxiv_2507_10266_R2_H1_R1

open OMA.S_arxiv_2507_10266 Finset
open scoped Classical

/- Call a pair weak if it lacks at least one of the two arcs.
A matching of weak pairs is encoded by an injection from S into its
complement. Identifying each pair saves |S| colors. At order Δ + 1,
if this fails, the weak pairs form exactly a triangle. -/

/-- Larger orders with no sufficient matching and a triangle of weak pairs. -/
def H1 : Prop :=
  ∀ (n Δ : ℕ) (D : Digraph n), (∀ v, ¬ D v v) → 9 ≤ Δ → Δ + 2 ≤ n →
    (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) →
    ¬ ContainsObstruction D Δ →
    (∀ v, inDegree D v * outDegree D v ≤ Δ ^ 2) →
    (∀ (S : Finset (Fin n)) (p : Fin n → Fin n), Set.InjOn p (S : Set _) →
      (∀ x ∈ S, p x ∉ S ∧ ¬ (D x (p x) ∧ D (p x) x)) → Δ - 1 < Sᶜ.card) →
    (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ¬ (D a b ∧ D b a) ∧ ¬ (D a c ∧ D c a) ∧ ¬ (D b c ∧ D c b)) →
    DiColorable D (Δ - 1)

/-- Larger orders with no sufficient matching and no such triangle. -/
def H2 : Prop :=
  ∀ (n Δ : ℕ) (D : Digraph n), (∀ v, ¬ D v v) → 9 ≤ Δ → Δ + 2 ≤ n →
    (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) →
    ¬ ContainsObstruction D Δ →
    (∀ v, inDegree D v * outDegree D v ≤ Δ ^ 2) →
    (∀ (S : Finset (Fin n)) (p : Fin n → Fin n), Set.InjOn p (S : Set _) →
      (∀ x ∈ S, p x ∉ S ∧ ¬ (D x (p x) ∧ D (p x) x)) → Δ - 1 < Sᶜ.card) →
    ¬ (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ¬ (D a b ∧ D b a) ∧ ¬ (D a c ∧ D c a) ∧ ¬ (D b c ∧ D c b)) →
    DiColorable D (Δ - 1)

variable {n k Δ : ℕ} {D : Digraph n}

private theorem enumerateVertices (T : Finset (Fin n)) (size : T.card = k) :
    ∃ e : Fin k ↪ Fin n, ∀ i, e i ∈ T := by
  let g : Fin k ≃ ↥T := (Fintype.equivFinOfCardEq
    (show Fintype.card ↥T = k by rw [Fintype.card_coe, size])).symm
  exact ⟨⟨fun i => (g i).val, fun _ _ h => g.injective (Subtype.ext h)⟩,
    fun i => (g i).property⟩

private theorem colorBy (T : Finset (Fin n)) (r : Fin n → Fin n)
    (size : T.card ≤ k) (mem : ∀ x, r x ∈ T)
    (ok : ∀ m : ℕ, 2 ≤ m → ∀ e : Fin m ↪ Fin n, IsCycle D e →
      (∀ i j, r (e i) = r (e j)) → False) : DiColorable D k := by
  let g := T.equivFin
  let v : Fin n → ↥T := fun x => ⟨r x, mem x⟩
  let f : Fin n → Fin k := fun x => Fin.castLE size (g (v x))
  refine ⟨f, ?_⟩
  intro m hm e cyc
  by_contra! same
  apply ok m hm e cyc
  intro i j
  have values := congrArg (Fin.val : Fin k → ℕ) (same i j)
  have eq : g (v (e i)) = g (v (e j)) := Fin.ext values
  exact congrArg Subtype.val (g.injective eq)

/-- Each fiber contains at most one vertex on each side of the matching. -/
private theorem matching (S : Finset (Fin n)) (p : Fin n → Fin n)
    (inj : Set.InjOn p (S : Set _))
    (hp : ∀ x ∈ S, p x ∉ S ∧ ¬ (D x (p x) ∧ D (p x) x))
    (size : Sᶜ.card ≤ k) : DiColorable D k := by
  let r (x) := if x ∈ S then p x else x
  apply colorBy Sᶜ r size
  · intro x
    apply mem_compl.mpr
    by_cases h : x ∈ S
    · simpa only [r, if_pos h] using (hp x h).1
    · simpa only [r, if_neg h] using h
  intro m hm e cyc same
  let side (i : Fin m) : Bool := decide (e i ∈ S)
  have uniqueSide : Function.Injective side := by
    intro i j eq
    have h := same i j
    apply e.injective
    by_cases hi : e i ∈ S <;> by_cases hj : e j ∈ S
    · exact inj hi hj (by simpa only [r, if_pos hi, if_pos hj] using h)
    · simp [side, hi, hj] at eq
    · simp [side, hi, hj] at eq
    · simpa only [r, if_neg hi, if_neg hj] using h
  have bound : m ≤ 2 := by simpa using Fintype.card_le_of_injective side uniqueSide
  have two : m = 2 := by omega
  subst m
  have xy : D (e 0) (e 1) := cyc 0
  have yx : D (e 1) (e 0) := cyc 1
  have ne := uniqueSide.ne (show (0 : Fin 2) ≠ 1 by decide)
  have eq := same 0 1
  by_cases hx : e 0 ∈ S <;> by_cases hy : e 1 ∈ S
  · exact ne (by simp [side, hx, hy])
  · simp only [r, if_pos hx, if_neg hy] at eq
    exact (hp _ hx).2 (by rw [eq]; exact ⟨xy, yx⟩)
  · simp only [r, if_neg hx, if_pos hy] at eq
    exact (hp _ hy).2 (by rw [← eq]; exact ⟨yx, xy⟩)
  · exact ne (by simp [side, hx, hy])

/-- An isolated weak triangle can use a single color. A cyclic one
would be joined in both directions to a biclique of size Δ - 2. -/
private theorem collapseTriangle (hΔ : 9 ≤ Δ) (order : n = Δ + 1) (obs : ¬ ContainsObstruction D Δ)
    (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (wab : ¬ (D a b ∧ D b a)) (wac : ¬ (D a c ∧ D c a)) (wbc : ¬ (D b c ∧ D c b))
    (meet : ∀ x y z w, x ≠ y → ¬ (D x y ∧ D y x) → z ≠ w → ¬ (D z w ∧ D w z) →
      x = z ∨ x = w ∨ y = z ∨ y = w) : DiColorable D (Δ - 1) := by
  let T : Finset (Fin n) := {a, b, c}
  have three : T.card = 3 := by simp [T, ab, ac, bc]
  have outside (x) (hx : x ∉ T) (y) (ne : x ≠ y) : D x y ∧ D y x := by
    by_contra fail
    have h₁ := meet x y a b ne fail ab wab
    have h₂ := meet x y a c ne fail ac wac
    have h₃ := meet x y b c ne fail bc wbc
    simp only [T, mem_insert, mem_singleton] at hx
    grind only
  let r (x) := if x ∈ T then c else x
  apply colorBy (insert c Tᶜ) r
  · have hc : c ∉ Tᶜ := by simp [T]
    rw [card_insert_of_notMem hc, card_compl, Fintype.card_fin, three]
    omega
  · intro x
    by_cases h : x ∈ T
    · simp [r, h]
    · simp [r, h]
  intro m hm e cyc same
  have inside (i) : e i ∈ T := by
    by_contra hi
    have fixedPoint (j) : e j = e i := by
      have eq := same j i
      by_cases hj : e j ∈ T
      · simp only [r, if_pos hj, if_neg hi] at eq
        exact False.elim (hi (by rw [← eq]; simp [T]))
      · simpa only [r, if_neg hj, if_neg hi] using eq
    have eq := e.injective ((fixedPoint ⟨0, by omega⟩).trans
      (fixedPoint ⟨1, by omega⟩).symm)
    have bad : (0 : ℕ) = 1 := congrArg Fin.val eq
    omega
  have le : m ≤ 3 := by
    let v : Fin m → ↥T := fun i => ⟨e i, inside i⟩
    have iv : Function.Injective v := fun _ _ h => e.injective (congrArg Subtype.val h)
    simpa only [Fintype.card_fin, Fintype.card_coe, three] using
      Fintype.card_le_of_injective v iv
  rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl
  · have weak (x y) (hx : x ∈ T) (hy : y ∈ T) (ne : x ≠ y) : ¬ (D x y ∧ D y x) := by
      simp only [T, mem_insert, mem_singleton] at hx hy
      grind only
    exact weak _ _ (inside 0) (inside 1) (e.injective.ne (by decide)) ⟨cyc 0, cyc 1⟩
  · have size : Tᶜ.card = Δ - 2 := by rw [card_compl, Fintype.card_fin, three]; omega
    obtain ⟨f, hf⟩ := enumerateVertices Tᶜ size
    apply obs
    refine ⟨f, e, ?_, cyc, ?_⟩
    · intro i j ne
      exact (outside _ (mem_compl.mp (hf i)) _ (f.injective.ne ne)).1
    · intro i j
      have ne : f i ≠ e j := fun eq => mem_compl.mp (hf i) (by rw [eq]; exact inside j)
      exact ⟨ne, outside _ (mem_compl.mp (hf i)) _ ne⟩

theorem main : H1 → H2 → OMA.R_arxiv_2507_10266_R2.H1 := by
  intro triangle free n Δ D loopless hΔ lower nb obs degree
  by_cases sparse : ∀ (S : Finset (Fin n)) (p : Fin n → Fin n), Set.InjOn p (S : Set _) →
      (∀ x ∈ S, p x ∉ S ∧ ¬ (D x (p x) ∧ D (p x) x)) → Δ - 1 < Sᶜ.card
  · by_cases large : Δ + 2 ≤ n
    · by_cases has : (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          ¬ (D a b ∧ D b a) ∧ ¬ (D a c ∧ D c a) ∧ ¬ (D b c ∧ D c b))
      · exact triangle n Δ D loopless hΔ large nb obs degree sparse has
      · exact free n Δ D loopless hΔ large nb obs degree sparse has
    have order : n = Δ + 1 := by omega
    -- At this order two disjoint weak pairs would already suffice.
    have meet : ∀ x y z w, x ≠ y → ¬ (D x y ∧ D y x) → z ≠ w → ¬ (D z w ∧ D w z) →
        x = z ∨ x = w ∨ y = z ∨ y = w := by
      intro x y z w xy hxy zw hzw
      by_contra! h
      obtain ⟨xz, xw, yz, yw⟩ := h
      let S : Finset (Fin n) := {x, z}
      let p (v) := if v = x then y else w
      have inj : Set.InjOn p (S : Set _) := by
        intro i hi j hj eq
        change i ∈ S at hi
        change j ∈ S at hj
        simp only [S, mem_insert, mem_singleton] at hi hj
        rcases hi with hi | hi <;> rcases hj with hj | hj <;> subst i <;> subst j
        · rfl
        · simp [p, xz.symm, yw] at eq
        · simp [p, xz.symm, yw.symm] at eq
        · rfl
      have good : ∀ i ∈ S, p i ∉ S ∧ ¬ (D i (p i) ∧ D (p i) i) := by
        intro i hi
        simp only [S, mem_insert, mem_singleton] at hi
        rcases hi with hi | hi <;> subst i
        · rw [show p x = y by simp [p]]
          exact ⟨by simp [S, xy.symm, yz], hxy⟩
        · rw [show p z = w by simp [p, xz.symm]]
          exact ⟨by simp [S, xw.symm, zw.symm], hzw⟩
      have bound := sparse S p inj good
      have size : S.card = 2 := by simp [S, xz]
      rw [card_compl, Fintype.card_fin, size] at bound
      omega
    -- No vertex meets every weak pair: deleting it would leave a Δ-biclique.
    have missing (v : Fin n) : ∃ x y, x ≠ v ∧ y ≠ v ∧ x ≠ y ∧ ¬ (D x y ∧ D y x) := by
      have size : (univ.erase v).card = Δ := by
        rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
        omega
      obtain ⟨e, he⟩ := enumerateVertices _ size
      have bad := nb e
      unfold IsBiclique at bad
      push Not at bad
      obtain ⟨i, j, ne, absent⟩ := bad
      exact ⟨e i, e j, (mem_erase.mp (he i)).1, (mem_erase.mp (he j)).1,
        e.injective.ne ne, fun h => absent h.1⟩
    have arm (u v) (uv : u ≠ v) (weak : ¬ (D u v ∧ D v u)) :
        ∃ t, t ≠ u ∧ t ≠ v ∧ ¬ (D v t ∧ D t v) := by
      obtain ⟨x, y, xu, yu, xy, w⟩ := missing u
      rcases meet u v x y uv weak xy w with h | h | h | h
      · exact False.elim (xu h.symm)
      · exact False.elim (yu h.symm)
      · subst x
        exact ⟨y, yu, xy.symm, w⟩
      · subst y
        exact ⟨x, xu, xy, fun p => w ⟨p.2, p.1⟩⟩
    obtain ⟨a, b, _, _, ab, wab⟩ := missing ⟨0, by omega⟩
    obtain ⟨c, ca, cb, wbc⟩ := arm a b ab wab
    obtain ⟨d, db, da, wad⟩ := arm b a ab.symm (fun p => wab ⟨p.2, p.1⟩)
    have cd : c = d := by
      rcases meet b c a d cb.symm wbc da.symm wad with h | h | h | h
      · exact False.elim (ab h.symm)
      · exact False.elim (db h.symm)
      · exact False.elim (ca h)
      · exact h
    subst d
    exact collapseTriangle hΔ order obs a b c ab ca.symm cb.symm wab wad wbc meet
  · push Not at sparse
    obtain ⟨S, p, inj, hp, size⟩ := sparse
    refine matching S p inj ?_ size
    intro i hi
    exact ⟨(hp i hi).1, fun h => (hp i hi).2 h.1 h.2⟩

end OMA.R_arxiv_2507_10266_R2_H1_R1
