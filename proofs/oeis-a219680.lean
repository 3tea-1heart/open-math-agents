import OMAStatements.S_oeis_a219680
import Mathlib

open OMA.S_oeis_a219680 PowerSeries Finset Matrix

abbrev P := Fin 2 → Fin 3

def o (p r s : P) : P := ![min (min (r 0) (r 1)) (min (min (p 0) (p 1)) (s 0)), min (min (r 0) (r 1)) (min (p 1) (min (s 0) (s 1)))]

abbrev R (r s : P) (c : Bool) : Prop := List.ofFn r ≤ List.ofFn s ∧ (c → s 1 ≤ s 0)

def V : ∀ {n}, P → Bool → (Fin n → P) → Prop
  | 0, _, _, _ => True
  | _ + 1, r, c, y => R r (y 0) c ∧ V (y 0) (c && y 0 0 = y 0 1) (vecTail y)

def I : ∀ {n}, P → P → (Fin n → P) → Fin (n + 1) → P
  | 0, p, r, _ => fun _ => o p r 2
  | _ + 1, p, r, y => vecCons (o p r (y 0)) (I r (y 0) (vecTail y))

theorem I1 : ∀ n p r (y : Fin n → P) i j x, x ≤ I p r y i j ↔ (∀ (i' : Fin (n + 1)) (j' : Fin 2), nb i j i' j' → x ≤ (vecCons r y : Fin (n + 1) → P) i' j') ∧ (i = 0 → ∀ j' ≥ j, x ≤ p j')
  | 0, p, r, y, i, j, x => by
    fin_cases j <;> simp [I, o, nb, Fin.forall_fin_succ, Fin.eq_zero i] <;> grind
  | n + 1, p, r, y, i, j, x => by
    refine Fin.cases ?_ (fun i => ?_) i
    · fin_cases j <;> simp [I, o, nb, Fin.forall_fin_succ] <;> grind
    · have := I1 n r (y 0) (vecTail y) i j x
      have e : (vecCons (y 0) (vecTail y) : Fin (n + 1) → P) = y := cons_head_tail y
      simp only [I, cons_val_succ, this, e]
      rw [Fin.forall_fin_succ (n := n + 1)]
      have k (i' : Fin (n + 1)) (j' : Fin 2) : nb i.succ j i'.succ j' ↔ nb i j i' j' := by simp [nb]
      simp only [k, cons_val_zero, cons_val_succ]
      grind [nb, Fin.succ_ne_zero]

theorem I2 {n} (r) (y : Fin n → P) : minNb (vecCons r y) = I 2 r y := by
  ext i j : 2
  refine eq_of_forall_le_iff fun x => ?_
  rw [I1]
  simp [minNb, Finset.le_inf_iff]
  grind

theorem L (a b : Fin 3) (s t : List (Fin 3)) : a :: s ≤ b :: t ↔ a < b ∨ a = b ∧ s ≤ t := by
  rw [← not_lt, ← not_lt, List.cons_lt_cons_iff]
  grind

theorem V1 : ∀ n r c (y : Fin n → P), V r c y ↔ Monotone (fun i => List.ofFn ((vecCons r y : Fin (n + 1) → P) i)) ∧ (c → List.ofFn (fun i => y i 1) ≤ List.ofFn fun i => y i 0)
  | 0, r, c, y => by
    simp [V, Subsingleton.monotone]
  | n + 1, r, c, y => by
    rw [V, V1 n, show (vecCons (y 0) (vecTail y) : Fin (n + 1) → P) = y from cons_head_tail y, Fin.monotone_iff_le_succ, Fin.monotone_iff_le_succ, Fin.forall_fin_succ (n := n)]
    simp [R, List.ofFn_succ, vecTail, L, ← le_iff_lt_or_eq]
    grind

def δ (S : Finset (P × P × Bool)) (l : P) : Finset (P × P × Bool) := ((S ×ˢ (univ : Finset P)).filter fun z => R z.1.2.1 z.2 z.1.2.2 ∧ o z.1.1 z.1.2.1 z.2 = l).image fun z => (z.1.2.1, z.2, z.1.2.2 && z.2 0 = z.2 1)

noncomputable def c (n : ℕ) (S : Finset (P × P × Bool)) : ℕ := {w : Fin (n + 1) → P | ∃ q ∈ S, ∃ y, V q.2.1 q.2.2 y ∧ I q.1 q.2.1 y = w}.ncard

theorem K (n : ℕ) (S) : c (n + 1) S = ∑ l, c n (δ S l) := by
  classical
  simp only [c, Set.ncard_eq_toFinset_card', Set.toFinset_setOf, card_filter]
  rw [← (Fin.consEquiv fun _ => P).sum_comp, Fintype.sum_prod_type]
  congr! 3 with l _ w
  constructor
  · rintro ⟨q, i, y, ⟨j, m⟩, e⟩
    exact ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨mk_mem_product i (mem_univ (y 0)), j, congrFun e 0⟩), _, m, funext fun i => congrFun e i.succ⟩
  · rintro ⟨_, h, y, m, f⟩
    obtain ⟨z, i, rfl⟩ := mem_image.1 h
    obtain ⟨i, j, e⟩ := mem_filter.1 i
    exact ⟨z.1, (mem_product.1 i).1, vecCons z.2 y, ⟨j, m⟩, congrArg₂ vecCons e f⟩

def D : Fin 14 → Finset (P × P × Bool) := fun i => ((![[], [0], [![1, 0]], [1], [2], [0, 0], [![1, 0], 0], [1, 1], [0, 0, ![1, 0]], [0, 0, 1], [0, 0, ![1, 2]], [0, 0, 2], [![1, 0], 0, 0], [![1, 0], 0, 0, 1]] : Fin 14 → List P) i).foldl δ (({r : P | r 1 ≤ r 0} : Finset P).image fun r => (2, r, r 0 = r 1))

def s : Fin 14 → List (Fin 14) := ![[1, 2, 3, 4], [5], [6], [2, 7], [4], [5, 8, 9, 10, 11], [12], [2, 7, 11], [6], [8, 9, 10, 11], [10], [11], [12, 13, 10], [13, 10]]

theorem D1 : ∀ i, ({l | δ (D i) l ≠ ∅} : Finset P).val.map (δ (D i)) = ((s i).map D : List _) := by decide +kernel

theorem D2 : ∀ i, #((D i).image fun q => o q.1 q.2.1 2) = ![3, 1, 1, 1, 1, 4, 1, 2, 1, 3, 1, 1, 3, 2] i := by decide +kernel


theorem c0 (n) : c n ∅ = 0 := by simp [c]

def F : ℕ → Fin 14 → ℕ
  | 0 => ![3, 1, 1, 1, 1, 4, 1, 2, 1, 3, 1, 1, 3, 2]
  | n + 1 => fun i => ((s i).map (F n)).sum

theorem F1 : ∀ n i, c n (D i) = F n i
  | 0, i => by
    rw [F, ← D2, c, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (f := fun (x : P) (_ : Fin 1) => x) fun _ _ h => congrFun h 0]
    congr
    ext
    simp [V, I]
  | n + 1, i => by
    have := congrArg (fun m => (m.map (c n)).sum) (D1 i)
    simp [Function.comp_def, F1 n] at this
    rw [K, F, ← sum_filter_of_ne (p := fun l => δ (D i) l ≠ ∅) fun l _ h e => h (by rw [e, c0])]
    exact this

theorem F2 : ∀ n i, F (n + 7) i + 10 * F (n + 5) i + 5 * F (n + 3) i = 5 * F (n + 6) i + 10 * F (n + 4) i + F (n + 2) i
  | 0 => by decide +kernel
  | n + 1 => by
    intro i
    have := congrArg List.sum (List.map_congr_left (l := s i) fun j _ => F2 n j)
    simp only [List.sum_map_add, List.sum_map_mul_left] at this
    exact this

theorem a1 (n) : a (n + 1) = F n 0 := by
  rw [← F1, a, c, ← Set.ncard_coe_finset]
  congr
  ext w
  have h (r) (y : Fin n → P) : IsSorted (vecCons r y) ↔ r 1 ≤ r 0 ∧ V r (r 0 = r 1) y := by
    rw [V1, IsSorted, Fin.antitone_iff_succ_le]
    simp [List.ofFn_succ, L]
    grind
  simp [D]
  constructor
  · rintro ⟨x, i, e⟩
    rw [← cons_head_tail x] at i e
    exact ⟨_, ((h _ _).1 i).1, _, ((h _ _).1 i).2, I2 _ _ ▸ e⟩
  · rintro ⟨r, i, y, j, e⟩
    exact ⟨vecCons r y, (h _ _).2 ⟨i, j⟩, I2 r y ▸ e⟩


theorem OMA.solution : type_of% @OMA.S_oeis_a219680.main := by
  have h (n) := F2 n 0
  have k : F 0 0 = 3 ∧ F 1 0 = 4 ∧ F 2 0 = 9 ∧ F 3 0 = 19 ∧ F 4 0 = 35 ∧ F 5 0 = 60 ∧ F 6 0 = 98 := by decide +kernel
  simp only [← a1] at h k
  constructor
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C, k] <;> try norm_num
    have := h n
    qify at this
    grind
  · intro n k
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k
    have := h n
    grind
