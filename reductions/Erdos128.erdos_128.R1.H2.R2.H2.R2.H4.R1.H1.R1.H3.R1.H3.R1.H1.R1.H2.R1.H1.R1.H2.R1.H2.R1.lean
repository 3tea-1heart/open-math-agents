import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

/-!
When the largest color class is smaller than the neighborhood of `z`, the
maximum-degree edge bound eliminates `z ∈ N(v)`. Splitting off `37 * n ≤ 125 * d z`
projects onto a 7-cell `Fin 4 × Bool` matrix LP, while the surviving regime
`125 * d z < 37 * n` splits into `z ∈ N(u)` and `z ∈ R` with `n ≤ 4 * a 0` and
`125 * a 0 < 37 * n`.
-/

open scoped BigOperators
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

private lemma sum_fibers_gen {V K M : Type} [Fintype V] [Fintype K] [DecidableEq K]
    [AddCommMonoid M] (g : V → K) (f : V → M) :
    ∑ x : V, f x = ∑ i : K, ∑ x ∈ univ.filter (g · = i), f x :=
  (Finset.sum_fiberwise_of_maps_to (g := g) (t := (Finset.univ : Finset K))
    (fun _ _ => Finset.mem_univ _) f).symm

private lemma part_row_eq {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → K) (i : K) :
    (∑ j : K, ∑ x ∈ univ.filter (g · = i), #((univ.filter (g · = j)).filter (G.Adj x))) =
      ∑ x ∈ univ.filter (g · = i), (G.neighborSet x).ncard := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ncard_neighborSet_eq_card_filter, Finset.card_filter]
  have hpart := (sum_fibers_gen g (fun y => if G.Adj x y then (1 : ℕ) else 0)).symm
  refine (Finset.sum_congr rfl fun j _ => ?_).trans hpart
  simp only [Finset.card_filter]

private lemma part_weight_mass {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]
    (g : V → K) (w : K → ℚ) :
    ∑ x : V, w (g x) = ∑ i : K, (#(univ.filter (g · = i)) : ℚ) * w i := by
  rw [sum_fibers_gen g (fun x => w (g x))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcon : ∑ x ∈ univ.filter (g · = i), w (g x) =
      ∑ _x ∈ univ.filter (g · = i), w i :=
    Finset.sum_congr rfl fun x hx => congrArg w (Finset.mem_filter.mp hx).2
  rw [hcon, Finset.sum_const, nsmul_eq_mul]

private lemma part_weight_quad {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → K) (w : K → ℚ) :
    (∑ x : V, ∑ y : V, if G.Adj x y then w (g x) * w (g y) else 0) =
      ∑ i : K, ∑ j : K,
        (((∑ x ∈ univ.filter (g · = i), #((univ.filter (g · = j)).filter (G.Adj x))) : ℕ) : ℚ) *
          w i * w j := by
  rw [sum_fibers_gen g (fun x => ∑ y : V, if G.Adj x y then w (g x) * w (g y) else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx1 : (∑ x ∈ univ.filter (g · = i), ∑ y : V, if G.Adj x y then w (g x) * w (g y) else 0) =
      ∑ x ∈ univ.filter (g · = i), ∑ j : K,
        ∑ y ∈ univ.filter (g · = j), if G.Adj x y then w i * w j else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [sum_fibers_gen g (fun y => if G.Adj x y then w (g x) * w (g y) else 0)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
  rw [hx1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]

def H1 : Prop :=
 ∀ (n e d m : ℕ) (s : Fin 4 × Bool → ℕ) (b : (Fin 4 × Bool) → (Fin 4 × Bool) → ℕ),
  let a := fun j => s (j, false) + s (j, true)
  let row := fun i => ∑ j, b i j
  12 ≤ n → 29 * n ^ 2 < 250 * e → 8 * e ≤ n ^ 2 →
  s (0, true) = 0 → (∑ i, s i) = n → (∑ j, s (j, true)) = d →
  37 * n ≤ 125 * d → 1000 * d < 312 * n →
  a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 2 * (a 1 + a 2) ≤ n → n ≤ 4 * a 0 → a 0 < d →
  29 * n < 200 * a 3 →
  (∀ j, j ≠ 0 → n ^ 2 * a j < 25 * (n - 2 * a 0) * (b (0, false) (j, false) + b (0, false) (j, true))) →
  n ^ 2 * d < 25 * (n - 2 * a 0) * m → n ^ 2 * a 0 < 25 * (n - 2 * d) * m →
  (∑ j, b (0, false) (j, true)) = m →
  (∀ i j, b i j = b j i ∧ b i j ≤ s i * s j) →
  (∀ i j, i.1 = j.1 ∨ (i.2 = true ∧ j.2 = true) → b i j = 0) →
  (∑ i, row i) = 2 * e → (∀ i, 1000 * row i ≤ 312 * n * s i) →
  2 * (∑ j, row (j, true)) ≤ d * (n - 2 * d) →
  (∀ w : Fin 4 × Bool → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (s i : ℚ) * w i →
    (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, (b i j : ℚ) * w i * w j) →
  False

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u v z : V) (p : V → Fin 2 ⊕ Fin 3) (c : G.Coloring (Fin 4)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d := fun x => (N x).ncard; let R := Set.univ \ (N u ∪ N v)
  let r := (G.induce R).edgeSet.ncard
  let C := fun i => univ.filter (c · = i); let a := fun i => #(C i)
  let b := fun i j => ∑ x ∈ C i, #((C j).filter (G.Adj x))
  let q x := ((p x, c x), decide (G.Adj z x))
  let s : ℚ := ((n : ℚ)/2-d z)/(n-(a 0 : ℚ)-d z)
  let m := ∑ x ∈ C 0, #(univ.filter fun y => G.Adj x y ∧ G.Adj z y)
  G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 3 → 29 * n^2 < 250 * e → 8 * e ≤ n^2 →
  2 * (∑ x, d x^2) ≤ n * e → 11240 * (∑ x, d x^2) + 931 * n^3 < 14163 * n * e →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 125 * R.ncard < 67 * n →
  n^2 < 50 * r → 1000 * r < 47 * n^2 → ¬ (G.induce R).Colorable 2 →
  (∀ x, (p x = .inl 0 ↔ G.Adj u x) ∧ (p x = .inl 1 ↔ G.Adj v x)) →
  (∀ x y, G.Adj x y → p x ≠ p y) →
  (∀ i j, i ≠ j → ∃ x y, p x = i ∧ p y = j ∧ G.Adj x y) →
  (∀ w : ((Fin 2 ⊕ Fin 3) × Fin 4) × Bool → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (q x) →
    (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (q x)*w (q y) else 0) →
  a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 2 * (a 1 + a 2) ≤ n → n ≤ 4 * a 0 →
  125 * d z < 37 * n → 125 * a 0 < 37 * n → 29 * n < 200 * a 3 →
  (∀ j, j ≠ 0 → n^2 * a j < 25 * (n - 2 * a 0) * b 0 j) →
  z ∈ C 0 → n^2*d z < 25*(n-2*a 0)*m → n^2*a 0 < 25*(n-2*d z)*m →
  (n : ℚ)^2 < 50*(s^2*((e : ℚ)-(n : ℚ)^2*(n-(a 0 : ℚ))/(25*(n-2*(a 0 : ℚ)))) +
    s*(1-s)*((d z : ℚ)*(d u+(d v : ℚ)-d z)-m)) →
  a 0 < d z → G.Adj u z → 4 * d u < n → d z ≤ d v → False

def H3 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u v z : V) (p : V → Fin 2 ⊕ Fin 3) (c : G.Coloring (Fin 4)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d := fun x => (N x).ncard; let R := Set.univ \ (N u ∪ N v)
  let r := (G.induce R).edgeSet.ncard
  let C := fun i => univ.filter (c · = i); let a := fun i => #(C i)
  let b := fun i j => ∑ x ∈ C i, #((C j).filter (G.Adj x))
  let q x := ((p x, c x), decide (G.Adj z x))
  let s : ℚ := ((n : ℚ)/2-d z)/(n-(a 0 : ℚ)-d z)
  let m := ∑ x ∈ C 0, #(univ.filter fun y => G.Adj x y ∧ G.Adj z y)
  G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 3 → 29 * n^2 < 250 * e → 8 * e ≤ n^2 →
  2 * (∑ x, d x^2) ≤ n * e → 11240 * (∑ x, d x^2) + 931 * n^3 < 14163 * n * e →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 125 * R.ncard < 67 * n →
  n^2 < 50 * r → 1000 * r < 47 * n^2 → ¬ (G.induce R).Colorable 2 →
  (∀ x, (p x = .inl 0 ↔ G.Adj u x) ∧ (p x = .inl 1 ↔ G.Adj v x)) →
  (∀ x y, G.Adj x y → p x ≠ p y) →
  (∀ i j, i ≠ j → ∃ x y, p x = i ∧ p y = j ∧ G.Adj x y) →
  (∀ w : ((Fin 2 ⊕ Fin 3) × Fin 4) × Bool → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (q x) →
    (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (q x)*w (q y) else 0) →
  a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 2 * (a 1 + a 2) ≤ n → n ≤ 4 * a 0 →
  125 * d z < 37 * n → 125 * a 0 < 37 * n → 29 * n < 200 * a 3 →
  (∀ j, j ≠ 0 → n^2 * a j < 25 * (n - 2 * a 0) * b 0 j) →
  z ∈ C 0 → n^2*d z < 25*(n-2*a 0)*m → n^2*a 0 < 25*(n-2*d z)*m →
  (n : ℚ)^2 < 50*(s^2*((e : ℚ)-(n : ℚ)^2*(n-(a 0 : ℚ))/(25*(n-2*(a 0 : ℚ)))) +
    s*(1-s)*((d z : ℚ)*(d u+(d v : ℚ)-d z)-m)) →
  a 0 < d z → ¬ G.Adj u z → ¬ G.Adj v z → False

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h7cell hnu hrem V _ _ G _ u v z p c n e N d R r C a b q s m
    hTF hn hnot3 he29 he8 hD hmom hI hdeg hmin hmax huv hduv h41 h4e
    hsumR hR2 hR67 hER50 hER47 hRnb hpal hp hfull hfloor
    h32 h21 h10 hmid _h2 _hquad _ha355 ha3 hpair hz _hzhalf hbz hba hcut hlt
  have hcard : a 0 + a 1 + a 2 + a 3 = n := by
    have hf := sum_fiberwise_of_maps_to (s := (univ : Finset V)) (g := fun x => c x)
      (fun _ _ => mem_univ _) (fun _ : V => (1 : ℕ))
    simpa [C, a, n, Fin.sum_univ_four] using hf
  have hquarter : n ≤ 4 * a 0 := by omega
  have hnotv : ¬ G.Adj v z := by
    intro hvz
    have hdvz : d v + d z ≤ d u + d v := hmax v z hvz
    have hdu2 : 2 * d u ≤ d u + d v := by omega
    have hduvR : 2 * (d u + d v) ≤ n := by omega
    omega
  by_cases hdz59 : 37 * n ≤ 125 * d z
  · let g : V → Fin 4 × Bool := fun x => (c x, decide (G.Adj z x))
    let sf : Fin 4 × Bool → ℕ := fun i => #(univ.filter (g · = i))
    let bf : Fin 4 × Bool → Fin 4 × Bool → ℕ := fun i j =>
      ∑ x ∈ univ.filter (g · = i), #((univ.filter (g · = j)).filter (G.Adj x))
    have hs0 : sf (0, true) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      have hx' : c x = 0 ∧ G.Adj z x := by simpa [g] using hx
      exact c.valid hx'.2 ((mem_filter.mp hz).2.trans hx'.1.symm)
    have hssum : ∑ i, sf i = n := by
      have h := sum_fibers_gen g (fun _ => (1 : ℕ))
      simpa [sf, n] using h.symm
    have hsplit_c (j : Fin 4) :
        (univ.filter (g · = (j, false))) ∪ (univ.filter (g · = (j, true))) = C j := by
      ext x
      simp only [g, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.mk.injEq]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hzx : G.Adj z x
        · right; exact ⟨h, by simp [hzx]⟩
        · left; exact ⟨h, by simp [hzx]⟩
    have hdis_c (j : Fin 4) :
        Disjoint (univ.filter (g · = (j, false))) (univ.filter (g · = (j, true))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      simp [g] at h1 h2
      exact absurd h2.2 h1.2
    have ha_eq (j : Fin 4) : sf (j, false) + sf (j, true) = a j := by
      dsimp only [sf, a]
      rw [← Finset.card_union_of_disjoint (hdis_c j), hsplit_c j]
    have hdz_eq : ∑ j : Fin 4, sf (j, true) = d z := by
      have hB : (∑ x ∈ univ.filter (G.Adj z), 1) = d z := by
        dsimp only [d, N]
        rw [ncard_neighborSet_eq_card_filter]
        simp
      rw [← hB]
      have hpart := (Finset.sum_fiberwise_of_maps_to (s := univ.filter (G.Adj z))
        (g := fun x => c x) (t := (univ : Finset (Fin 4))) (fun _ _ => mem_univ _)
        (fun _ => (1 : ℕ))).symm
      rw [hpart]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [sf]
      rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
      congr 1
      ext x
      simp [g, and_comm]
    have hC0_eq : univ.filter (g · = (0, false)) = C 0 := by
      ext x
      simp only [g, C, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
        decide_eq_false_iff_not]
      refine ⟨And.left, fun h => ⟨h, fun hzx => ?_⟩⟩
      exact c.valid hzx ((mem_filter.mp hz).2.trans h.symm)
    have hpair_eq (j : Fin 4) : bf (0, false) (j, false) + bf (0, false) (j, true) = b 0 j := by
      dsimp only [bf, b]
      rw [hC0_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        rw [← Finset.filter_union, hsplit_c j]
      · exact (hdis_c j).mono (Finset.filter_subset ..) (Finset.filter_subset ..)
    have hm_eq : ∑ j : Fin 4, bf (0, false) (j, true) = m := by
      dsimp only [bf, m]
      rw [hC0_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hpart := (Finset.sum_fiberwise_of_maps_to
        (s := univ.filter (fun y => G.Adj x y ∧ G.Adj z y))
        (g := fun y => c y) (t := (univ : Finset (Fin 4))) (fun _ _ => mem_univ _)
        (fun _ => (1 : ℕ))).symm
      rw [Finset.card_eq_sum_ones, hpart]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
      congr 1
      ext y
      simp [g, and_comm, and_left_comm, and_assoc]
    have hsymm_b (i j : Fin 4 × Bool) : bf i j = bf j i ∧ bf i j ≤ sf i * sf j := by
      constructor
      · simp only [bf, Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        exact if_congr (G.adj_comm x y) rfl rfl
      · dsimp only [bf, sf]
        calc
          _ ≤ ∑ _x ∈ univ.filter (g · = i), #(univ.filter (g · = j)) :=
            Finset.sum_le_sum fun x _ => Finset.card_filter_le _ _
          _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
    have hzero_b (i j : Fin 4 × Bool) (hij : i.1 = j.1 ∨ (i.2 = true ∧ j.2 = true)) :
        bf i j = 0 := by
      dsimp only [bf]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy hxy
      have hgx := (Finset.mem_filter.mp hx).2
      have hgy := (Finset.mem_filter.mp hy).2
      rcases hij with hc | ⟨hb1, hb2⟩
      · have hcx : c x = i.1 := by simpa [g] using congrArg Prod.fst hgx
        have hcy : c y = j.1 := by simpa [g] using congrArg Prod.fst hgy
        exact c.valid hxy (hcx.trans (hc.trans hcy.symm))
      · have hzx : G.Adj z x := by simpa [g, hb1] using congrArg Prod.snd hgx
        have hzy : G.Adj z y := by simpa [g, hb2] using congrArg Prod.snd hgy
        exact not_adj_of_cliqueFree_three hTF hzx hxy hzy
    have hrow_sum : (∑ i : Fin 4 × Bool, ∑ j : Fin 4 × Bool, bf i j) = 2 * e := by
      have h1 : ∀ i, ∑ j, bf i j = ∑ x ∈ univ.filter (g · = i), d x := fun i =>
        part_row_eq G g i
      simp_rw [h1]
      rw [← sum_fibers_gen g d]
      exact (two_mul_edgeSet_ncard G).symm
    have hrow_deg (i : Fin 4 × Bool) : 1000 * (∑ j, bf i j) ≤ 312 * n * sf i := by
      rw [part_row_eq G g i, Finset.mul_sum]
      calc
        ∑ x ∈ univ.filter (g · = i), 1000 * d x ≤ ∑ _x ∈ univ.filter (g · = i), 312 * n :=
          Finset.sum_le_sum fun x _ => (hdeg x).le
        _ = 312 * n * sf i := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul]
          exact mul_comm (sf i) (312 * n)
    have hrow_B : 2 * (∑ j : Fin 4, ∑ k : Fin 4 × Bool, bf (j, true) k) ≤ d z * (n - 2 * d z) := by
      have h1 (j : Fin 4) : ∑ k, bf (j, true) k = ∑ x ∈ univ.filter (g · = (j, true)), d x :=
        part_row_eq G g (j, true)
      simp_rw [h1]
      have hBsum : (∑ j : Fin 4, ∑ x ∈ univ.filter (g · = (j, true)), d x) =
          ∑ x ∈ univ.filter (G.Adj z), d x := by
        have hpart := (Finset.sum_fiberwise_of_maps_to (s := univ.filter (G.Adj z))
          (g := fun x => c x) (t := (univ : Finset (Fin 4))) (fun _ _ => mem_univ _) d).symm
        rw [hpart]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        ext x
        simp [g, and_comm]
      rw [hBsum, Finset.mul_sum]
      have hduvR : 2 * (d u + d v) ≤ n := by omega
      calc
        ∑ x ∈ univ.filter (G.Adj z), 2 * d x ≤ ∑ _x ∈ univ.filter (G.Adj z), (n - 2 * d z) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hzx := hmax z x (Finset.mem_filter.mp hx).2
          omega
        _ = d z * (n - 2 * d z) := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul]
          congr 1
          exact (ncard_neighborSet_eq_card_filter G z).symm
    have h7floor : ∀ w : Fin 4 × Bool → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
        ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (sf i : ℚ) * w i →
        (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, (bf i j : ℚ) * w i * w j := by
      intro w hw hmass
      let w' : ((Fin 2 ⊕ Fin 3) × Fin 4) × Bool → ℚ := fun ⟨⟨_, ci⟩, bz⟩ => w (ci, bz)
      have hw' : ∀ x, 0 ≤ w' x ∧ w' x ≤ 1 := fun ⟨⟨_, ci⟩, bz⟩ => hw (ci, bz)
      have hmass' : ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w' (q x) := by
        have heq : (∑ x : V, w' (q x)) = ∑ i, (sf i : ℚ) * w i := by
          exact part_weight_mass g w
        rwa [heq]
      have hquad_eq : (∑ x : V, ∑ y : V, if G.Adj x y then w' (q x) * w' (q y) else 0) =
          ∑ i, ∑ j, (bf i j : ℚ) * w i * w j := by
        exact part_weight_quad G g w
      rw [← hquad_eq]
      exact hfloor w' hw' hmass'
    refine h7cell n e (d z) m sf bf hn he29 he8 hs0 hssum hdz_eq hdz59 (hdeg z) ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ hm_eq hsymm_b hzero_b hrow_sum hrow_deg hrow_B h7floor <;> dsimp only
    · rw [ha_eq 3, ha_eq 2]; exact h32
    · rw [ha_eq 2, ha_eq 1]; exact h21
    · rw [ha_eq 1, ha_eq 0]; exact h10
    · rw [ha_eq 1, ha_eq 2]; exact hmid
    · rw [ha_eq 0]; exact hquarter
    · rw [ha_eq 0]; exact hlt
    · rw [ha_eq 3]; exact ha3
    · intro j hj
      rw [ha_eq 0, ha_eq j, hpair_eq j]
      exact hpair j hj
    · rw [ha_eq 0]; exact hbz
    · rw [ha_eq 0]; exact hba
  · have hdz_lt : 125 * d z < 37 * n := Nat.lt_of_not_ge hdz59
    have ha0_lt : 125 * a 0 < 37 * n := by omega
    by_cases huz : G.Adj u z
    · have hdzv : d z ≤ d v := by
        have h := hmax u z huz
        omega
      have hdu4 : 4 * d u < n := by
        have hduvR : 2 * (d u + d v) ≤ n := by omega
        omega
      exact hnu V G u v z p c hTF hn hnot3 he29 he8 hD hmom hI hdeg hmin hmax huv hduv
        h41 h4e hsumR hR2 hR67 hER50 hER47 hRnb hpal hp hfull hfloor h32 h21 h10 hmid
        hquarter hdz_lt ha0_lt ha3 hpair hz hbz hba hcut hlt huz hdu4 hdzv
    · exact hrem V G u v z p c hTF hn hnot3 he29 he8 hD hmom hI hdeg hmin hmax huv hduv
        h41 h4e hsumR hR2 hR67 hER50 hER47 hRnb hpal hp hfull hfloor h32 h21 h10 hmid
        hquarter hdz_lt ha0_lt ha3 hpair hz hbz hba hcut hlt huz hnotv

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
