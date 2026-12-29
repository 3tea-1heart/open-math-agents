import OMAReductions.R_Erdos78_erdos_78_R1
import Mathlib

/-!
An online approximate conditional-expectation criterion for Erdős 78.
The completion counts are specification data. Neither evaluation of those
counts in polynomial time nor an efficient selector is asserted here.
-/

-- Credit: @kumagi

namespace OMA.R_Erdos78_erdos_78_R1_H1_R2
open Filter ComplexityTheory Erdos78 Finset

/-- Forgetting the fixed coordinates is injective on a cylinder. -/
lemma cylinder {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) (b : Bool) :
    (univ.filter fun f : α → Bool => ∀ x ∈ s, f x = b).card ≤
      2 ^ (Fintype.card α - s.card) := by
  let r := fun (f : α → Bool) (x : ↥(sᶜ)) => f x
  have h : (univ.filter fun f : α → Bool => ∀ x ∈ s, f x = b).card ≤
      (univ : Finset (↥(sᶜ) → Bool)).card := by
    apply card_le_card_of_injOn r (by intro f _; exact mem_univ _)
    intro f hf g hg he
    funext x
    by_cases hx : x ∈ s
    · exact ((mem_filter.mp hf).2 x hx).trans ((mem_filter.mp hg).2 x hx).symm
    · exact congrFun he ⟨x, mem_compl.mpr hx⟩
  simpa only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    card_compl] using h

/-- For t = 3k the first moment starts at most 1/4. The two sides can overlap. -/
lemma initial (k : ℕ) (hk : 1 ≤ k) (ht : 3*k ≤ 2^k) :
    let n := 2^k
    let t := 3*k
    let F := (univ : Finset (Fin n)).powersetCard t
    let W := fun l : List Bool =>
      ∑ S ∈ F, ∑ T ∈ F, ∑ b : Bool,
        (univ.filter fun f : Fin n × Fin n → Bool =>
          ∀ z ∈ S ×ˢ T, l.getD (z.1.val * n + z.2.val) (f z) = b).card
    4 * W [] ≤ 2 ^ (n*n) := by
  intro n t F W
  let C := 2 ^ (n*n - t*t)
  have h : W [] ≤ ∑ _S ∈ F, ∑ _T ∈ F, ∑ _b : Bool, C := by
    apply sum_le_sum
    intro S hS
    apply sum_le_sum
    intro T hT
    apply sum_le_sum
    intro b _
    have h₁ : S.card = t := (mem_powersetCard.mp hS).2
    have h₂ : T.card = t := (mem_powersetCard.mp hT).2
    simpa [C, List.getD_eq_getElem?_getD, card_product, h₁, h₂] using
      cylinder (S ×ˢ T) b
  have hF : F.card ≤ n^t := by
    simpa [F] using Nat.choose_le_pow n t
  have h' : W [] ≤ F.card * (F.card * (2*C)) := by simpa using h
  have he : 3 + (k*t + (k*t + (n*n - t*t))) ≤ n*n := by
    have htn : t*t ≤ n*n := Nat.mul_le_mul ht ht
    have hx : 3 + (k*t + k*t) ≤ t*t := by unfold t; nlinarith
    omega
  calc
    _ ≤ 4 * (n^t * (n^t * (2*C))) := Nat.mul_le_mul_left _ (h'.trans
      (Nat.mul_le_mul hF (Nat.mul_le_mul_right _ hF)))
    _ = 2 ^ (3 + (k*t + (k*t + (n*n - t*t)))) := by
      rw [pow_add, pow_add, pow_add, pow_mul]
      unfold C n
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

/-- One fully fixed monochromatic rectangle contributes the whole sample space. -/
lemma exclude {n t : ℕ} (l : List Bool) (hl : l.length = n*n)
    (S T : Finset (Fin n)) (hS : S.card = t) (hT : T.card = t) (b : Bool)
    (hb : ∀ x ∈ S, ∀ y ∈ T, l.getD (x.val * n + y.val) false = b) :
    let F := (univ : Finset (Fin n)).powersetCard t
    let W := fun l : List Bool =>
      ∑ S ∈ F, ∑ T ∈ F, ∑ b : Bool,
        (univ.filter fun f : Fin n × Fin n → Bool =>
          ∀ z ∈ S ×ˢ T, l.getD (z.1.val * n + z.2.val) (f z) = b).card
    2 ^ (n*n) ≤ W l := by
  intro F W
  have hs : S ∈ F := mem_powersetCard.mpr ⟨subset_univ _, hS⟩
  have ht : T ∈ F := mem_powersetCard.mpr ⟨subset_univ _, hT⟩
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hs)
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) ht)
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b))
  rw [filter_true_of_mem]
  · simp
  intro f _ z hz
  obtain ⟨hx, hy⟩ := mem_product.mp hz
  have hz' : z.1.val * n + z.2.val < l.length := by
    rw [hl]
    calc
      _ < z.1.val * n + n := Nat.add_lt_add_left z.2.isLt _
      _ = (z.1.val + 1) * n := (Nat.succ_mul _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ z.1.isLt
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz',
    Option.getD_some] using hb z.1 hx z.2 hy

/-- Split a sorted monochromatic 2t-set into two ordered t-sets. -/
lemma splitSet {n t : ℕ} (U : Finset (Fin n)) (hu : U.card = 2*t) :
    ∃ S T : Finset (Fin n), S.card = t ∧ T.card = t ∧
      ∀ x ∈ S, ∀ y ∈ T, x ∈ U ∧ y ∈ U ∧ x < y := by
  let e := U.orderEmbOfFin hu
  let i : Fin t → Fin (2*t) := fun x => ⟨x.val, by omega⟩
  let j : Fin t → Fin (2*t) := fun x => ⟨t + x.val, by omega⟩
  have hi : Function.Injective i := fun x y h => Fin.ext (congrArg (@Fin.val (2*t)) h)
  have hj : Function.Injective j := by
    intro x y h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  refine ⟨univ.image (e ∘ i), univ.image (e ∘ j), ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ (e.injective.comp hi)]; simp
  · rw [card_image_of_injective _ (e.injective.comp hj)]; simp
  intro x hx y hy
  obtain ⟨u, _, rfl⟩ := mem_image.mp hx
  obtain ⟨v, _, rfl⟩ := mem_image.mp hy
  refine ⟨U.orderEmbOfFin_mem hu (i u), U.orderEmbOfFin_mem hu (j v), e.strictMono ?_⟩
  change u.val < t + v.val
  omega

/-- Swap an independent bit with the next free cell. This proves the local
choice problem always has a solution, without a runtime guarantee. -/
lemma fairSplit {n t : ℕ} (l : List Bool) (h : l.length < n*n) :
    let F := (univ : Finset (Fin n)).powersetCard t
    let W := fun l : List Bool =>
      ∑ S ∈ F, ∑ T ∈ F, ∑ b : Bool,
        (univ.filter fun f : Fin n × Fin n → Bool =>
          ∀ z ∈ S ×ˢ T, l.getD (z.1.val * n + z.2.val) (f z) = b).card
    W (l ++ [true]) + W (l ++ [false]) = W l + W l := by
  intro F W
  have hn : 0 < n := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at h
  let z : Fin n × Fin n :=
    (⟨l.length / n, (Nat.div_lt_iff_lt_mul hn).mpr h⟩, ⟨l.length % n, Nat.mod_lt _ hn⟩)
  let A := Fin n × Fin n
  let swap : Bool × (A → Bool) → Bool × (A → Bool) :=
    fun p => (p.2 z, Function.update p.2 z p.1)
  have invol : Function.Involutive swap := by
    rintro ⟨b, f⟩
    simp [swap, Function.update_idem]
  let e : Bool × (A → Bool) ≃ Bool × (A → Bool) := ⟨swap, swap, invol, invol⟩
  have coord (p : Bool × (A → Bool)) (x : Fin n × Fin n) :
      l.getD (x.1.val * n + x.2.val) ((e p).2 x) =
        (l ++ [p.1]).getD (x.1.val * n + x.2.val) (p.2 x) := by
    change l.getD _ (Function.update p.2 z p.1 x) = _
    by_cases hx : x = z
    · subst x
      have hz : z.1.val * n + z.2.val = l.length := by
        rw [mul_comm]; exact Nat.div_add_mod l.length n
      simp [List.getD_eq_getElem?_getD, hz]
    have hi : x.1.val * n + x.2.val ≠ l.length := by
      intro hh
      apply hx
      rw [mul_comm] at hh
      apply Prod.ext <;> apply Fin.ext
      · change x.1.val = l.length / n
        rw [← hh, Nat.mul_add_div hn, Nat.div_eq_of_lt x.2.isLt, add_zero]
      · change x.2.val = l.length % n
        rw [← hh, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.isLt]
    rw [Function.update_of_ne hx, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rcases hi.lt_or_gt with h₁ | h₂
    · rw [List.getElem?_append_left h₁]
    · rw [List.getElem?_eq_none h₂.le, List.getElem?_eq_none (by simp; omega)]
  unfold W
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  let g := fun p : Bool × (A → Bool) =>
    if ∀ x ∈ S ×ˢ T, l.getD (x.1.val * n + x.2.val) (p.2 x) = b then 1 else 0
  have he := e.sum_comp g
  simp only [g, coord, Fintype.sum_prod_type, Fintype.sum_bool] at he
  simpa only [card_filter] using he

lemma localChoice {n t : ℕ} (l : List Bool) (h : l.length < n*n) :
    let F := (univ : Finset (Fin n)).powersetCard t
    let W := fun l : List Bool =>
      ∑ S ∈ F, ∑ T ∈ F, ∑ b : Bool,
        (univ.filter fun f : Fin n × Fin n → Bool =>
          ∀ z ∈ S ×ˢ T, l.getD (z.1.val * n + z.2.val) (f z) = b).card
    ∃ b : Bool, W (l ++ [b]) ≤ W l := by
  intro F W
  have he : W (l ++ [true]) + W (l ++ [false]) = W l + W l := fairSplit (t := t) l h
  by_cases hb : W (l ++ [true]) ≤ W l
  · exact ⟨true, hb⟩
  · exact ⟨false, by omega⟩

/-- Propagate a budget along the deterministic run. The total permissible
increase over all n² choices is another quarter of the sample space. -/
lemma budget (m B : ℕ) (hB : 0 < B) (w : ℕ → ℕ)
    (h0 : 4 * w 0 ≤ B)
    (hs : ∀ i < m, 4 * w i ≤ B + 4*i*(B / (4*m)) →
      w (i+1) ≤ w i + B / (4*m)) : w m < B := by
  have inv (i : ℕ) (hi : i ≤ m) : 4 * w i ≤ B + 4*i*(B / (4*m)) := by
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      have hp := ih (by omega)
      have hn := hs i hi hp
      rw [Nat.mul_succ, add_mul]
      omega
  have hx := inv m le_rfl
  have hy := Nat.mul_div_le B (4*m)
  omega

lemma core (p : List Bool × List Bool → Bool) (a : List Bool × ℕ × ℕ → Bool)
    (hsel : ∀ᶠ k : ℕ in atTop,
      let n := 2^k
      let F := (univ : Finset (Fin n)).powersetCard (3*k)
      let W := fun l : List Bool =>
        ∑ S ∈ F, ∑ T ∈ F, ∑ b : Bool,
          (univ.filter fun f : Fin n × Fin n → Bool =>
            ∀ z ∈ S ×ˢ T, l.getD (z.1.val * n + z.2.val) (f z) = b).card
      ∀ l : List Bool, l.length < n*n →
        4 * W l ≤ 2 ^ (n*n) + 4 * l.length * (2 ^ (n*n) / (4*n*n)) →
        W (l ++ [p (List.replicate n true, l)]) ≤
          W (l ++ [!(p (List.replicate n true, l))]) + 2 * (2 ^ (n*n) / (4*n*n)))
    (hrun : ∀ n : ℕ, ∃ L : ℕ → List Bool, L 0 = [] ∧
      (∀ i < n*n, L (i+1) = L i ++ [p (List.replicate n true, L i)]) ∧
      ∀ x y : Fin n, a (List.replicate n true, x.val, y.val) =
        if x < y then (L (n*n)).getD (x.val*n + y.val) false else false) :
    ∀ᶠ k : ℕ in atTop, NoHomogeneousSet (explicitGraph a (2 ^ k)) (2 * (3*k)) := by
  filter_upwards [hsel, eventually_ge_atTop 1] with k hp hk
  let n := 2^k
  let t := 3*k
  let F := (univ : Finset (Fin n)).powersetCard t
  let W := fun l : List Bool =>
      ∑ S ∈ F, ∑ T ∈ F, ∑ b : Bool,
        (univ.filter fun f : Fin n × Fin n → Bool =>
          ∀ z ∈ S ×ˢ T, l.getD (z.1.val * n + z.2.val) (f z) = b).card
  obtain ⟨L, h0, hstep, ha⟩ := hrun n
  have len (i : ℕ) (hi : i ≤ n*n) : (L i).length = i := by
    induction i with
    | zero => simp [h0]
    | succ i ih => simp [hstep i hi, ih (by omega)]
  let G := explicitGraph a n
  have mono (U : Finset (Fin n)) (hu : U.card = 2*t) (b : Bool)
      (hcol : ∀ x ∈ U, ∀ y ∈ U, x < y → (G.Adj x y ↔ b = true)) : False := by
    have ht : t ≤ n := by
      have hu' : U.card ≤ n := by simpa using card_le_univ U
      omega
    have hw : W (L (n*n)) < 2 ^ (n*n) := by
      apply budget (n*n) (2 ^ (n*n)) (by positivity)
        (fun i => W (L i))
      · rw [h0]; exact initial k hk ht
      intro i hi hw
      have hlen := len i hi.le
      rw [hstep i hi]
      rw [← mul_assoc]
      have hlt : (L i).length < n*n := by rw [hlen]; exact hi
      let D := 2 ^ (n*n) / (4*n*n)
      let b := p (List.replicate n true, L i)
      have hdiff : W (L i ++ [b]) ≤ W (L i ++ [!b]) + 2 * D := by
        apply hp (L i) hlt
        rw [hlen, mul_assoc 4 n n]
        exact hw
      have he : W (L i ++ [true]) + W (L i ++ [false]) = W (L i) + W (L i) :=
        fairSplit (t := t) (L i) hlt
      change W (L i ++ [b]) ≤ W (L i) + D
      generalize b = q at hdiff ⊢
      cases q <;> simp only [Bool.not_true, Bool.not_false] at hdiff <;> omega
    obtain ⟨S, T, hs, ht', hst⟩ := splitSet U hu
    apply hw.not_ge
    apply exclude (L (n*n)) (len _ le_rfl) S T hs ht' b
    intro x hx y hy
    obtain ⟨hx', hy', hxy⟩ := hst x hx y hy
    have hc := hcol x hx' y hy' hxy
    simp only [G, explicitGraph, SimpleGraph.fromRel_adj, ha, hxy, if_true,
      not_lt_of_ge hxy.le, if_false, ne_eq, hxy.ne, not_false_eq_true, true_and,
      Bool.false_eq_true, or_false] at hc
    exact Bool.eq_iff_iff.mpr hc
  constructor
  · intro U hU
    exact mono U hU.2 true fun x hx y hy hxy => iff_of_true (hU.1 hx hy hxy.ne) rfl
  · intro U hU
    exact mono U hU.2 false fun x hx y hy hxy =>
      iff_of_false (hU.1 hx hy hxy.ne).2 (by decide)

/-- An online selector answering a comparison of the two children.
Either answer is allowed when the gap is at most 1/(2n²) in expectation
(up to integer rounding). Only prefixes within the indicated budget matter. -/
def H1 : Prop :=
  ∃ p : List Bool × List Bool → Bool, IsPolyTime p ∧
    ∀ᶠ k : ℕ in atTop,
      let n := 2^k
      let F := (univ : Finset (Fin n)).powersetCard (3*k)
      let W := fun l : List Bool =>
        ∑ S ∈ F, ∑ T ∈ F, ∑ b : Bool,
          (univ.filter fun f : Fin n × Fin n → Bool =>
            ∀ z ∈ S ×ˢ T, l.getD (z.1.val * n + z.2.val) (f z) = b).card
      ∀ l : List Bool, l.length < n*n →
        4 * W l ≤ 2 ^ (n*n) + 4 * l.length * (2 ^ (n*n) / (4*n*n)) →
        W (l ++ [p (List.replicate n true, l)]) ≤
          W (l ++ [!(p (List.replicate n true, l))]) + 2 * (2 ^ (n*n) / (4*n*n))

/-- Polynomial time closure for n² iterations on a unary-size input, then
upper triangle lookup and an arbitrary fixed four-block Boolean table. -/
def H2 : Prop :=
  ∀ p : List Bool × List Bool → Bool, IsPolyTime p →
    ∃ a : List Bool × ℕ × ℕ → Bool,
    (∀ n : ℕ, ∃ L : ℕ → List Bool, L 0 = [] ∧
      (∀ i < n*n, L (i+1) = L i ++ [p (List.replicate n true, L i)]) ∧
      ∀ x y : Fin n, a (List.replicate n true, x.val, y.val) =
        if x < y then (L (n*n)).getD (x.val*n + y.val) false else false) ∧
    ∀ (f : Fin 4 → Fin 4 → Bool → Bool → Bool),
    IsPolyTime (fun x : List Bool × ℕ × ℕ =>
      let s := List.replicate (x.1.length / 4) true
      let u := x.2.1 / 4
      let v := x.2.2 / 4
      f ⟨x.2.1 % 4, Nat.mod_lt _ (by decide)⟩
        ⟨x.2.2 % 4, Nat.mod_lt _ (by decide)⟩
        (a (s, u, v)) (a (s, v, u)))

/- The four-block realization below adapts the sibling reduction by @jwr404
   (note #837458), specializing its base graph to the matrix produced by core.
   The parent construction is due to @sanchan. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos78.erdos_78.R1.H1.R1.lean
-- uses note #837458
set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_R1.H1 := by
  classical
  rintro ⟨p, hpolyP, hp⟩ hcompile
  obtain ⟨a, ha, hpoly⟩ := hcompile p hpolyP
  let c := (6 : ℝ)
  have hc : 0 < c := by norm_num [c]
  have hev : ∀ᶠ j : ℕ in atTop,
      NoHomogeneousSet (explicitGraph a (2 ^ j)) ⌈c * (j : ℝ)⌉₊ := by
    filter_upwards [core p a hp ha] with j hj
    have hj' : c * (j : ℝ) = ((2 * (3 * j) : ℕ) : ℝ) := by
      unfold c
      push_cast
      ring
    rw [hj', Nat.ceil_natCast]
    exact hj
  let path : Fin 4 → Fin 4 → Bool := fun i j =>
    decide ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
      (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))
  let f : Fin 4 → Fin 4 → Bool → Bool → Bool := fun i j p q =>
    if i = j then
      if i = 0 ∨ i = 3 then p || q else !(p || q)
    else path i j
  let b : List Bool × ℕ × ℕ → Bool := fun x =>
    let s := List.replicate (x.1.length / 4) true
    let u := x.2.1 / 4
    let v := x.2.2 / 4
    f ⟨x.2.1 % 4, Nat.mod_lt _ (by decide)⟩
      ⟨x.2.2 % 4, Nat.mod_lt _ (by decide)⟩
      (a (s, u, v)) (a (s, v, u))
  refine ⟨2 * c + 1, by positivity, b, hpoly f, ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  refine eventually_atTop.2 ⟨K + 2, fun k hk₀ => ?_⟩
  let j := k - 2
  have hk : k = 2 + j := by dsimp [j]; omega
  have hj : K ≤ j := by dsimp [j]; omega
  let n := 2 ^ j
  let m := ⌈c * (j : ℝ)⌉₊
  let G := explicitGraph a n
  let F := explicitGraph b (4 * n)
  have hG : NoHomogeneousSet G m := hK j hj

  let e : (Fin 4 × Fin n) ≃ Fin (4 * n) :=
    { toFun := fun p => ⟨4 * (p.2 : ℕ) + (p.1 : ℕ), by
        have hi := p.1.isLt
        have hx := p.2.isLt
        omega⟩
      invFun := fun v => (⟨(v : ℕ) % 4, by omega⟩, ⟨(v : ℕ) / 4, by
        have hv := v.isLt
        omega⟩)
      left_inv := by
        rintro ⟨i, x⟩
        have hi := i.isLt
        apply Prod.ext
        · apply Fin.ext
          change (4 * (x : ℕ) + (i : ℕ)) % 4 = (i : ℕ)
          omega
        · apply Fin.ext
          change (4 * (x : ℕ) + (i : ℕ)) / 4 = (x : ℕ)
          omega
      right_inv := by
        intro v
        apply Fin.ext
        change 4 * ((v : ℕ) / 4) + (v : ℕ) % 4 = (v : ℕ)
        omega }
  have hcoord (p : Fin 4 × Fin n) :
      (e p : ℕ) % 4 = (p.1 : ℕ) ∧ (e p : ℕ) / 4 = (p.2 : ℕ) := by
    have hi := p.1.isLt
    change (4 * (p.2 : ℕ) + (p.1 : ℕ)) % 4 = (p.1 : ℕ) ∧
      (4 * (p.2 : ℕ) + (p.1 : ℕ)) / 4 = (p.2 : ℕ)
    constructor <;> omega
  have heval (i l : Fin 4) (x y : Fin n) :
      b (List.replicate (4 * n) true, (e (i, x) : ℕ), (e (l, y) : ℕ)) =
        f i l (a (List.replicate n true, (x : ℕ), (y : ℕ)))
          (a (List.replicate n true, (y : ℕ), (x : ℕ))) := by
    have hlen : 4 * n / 4 = n := by omega
    simp only [b, List.length_replicate, hlen, (hcoord (i, x)).1,
      (hcoord (i, x)).2, (hcoord (l, y)).1, (hcoord (l, y)).2]

  let L : SimpleGraph (Fin 4 × Fin n) := F.comap e
  let B : Fin 4 → SimpleGraph (Fin n) := fun i =>
    if i = 0 ∨ i = 3 then G else Gᶜ
  have hB (i : Fin 4) (x y : Fin n) :
      (B i).Adj x y ↔ (if i = 0 ∨ i = 3 then G.Adj x y else Gᶜ.Adj x y) := by
    by_cases hi : i = 0 ∨ i = 3 <;> simp [B, hi]
  have hL (i l : Fin 4) (x y : Fin n) :
      L.Adj (i, x) (l, y) ↔ (i = l ∧ (B i).Adj x y) ∨ path i l := by
    change F.Adj (e (i, x)) (e (l, y)) ↔ _
    simp only [F, hB, G, explicitGraph, SimpleGraph.fromRel_adj, heval,
      SimpleGraph.compl_adj, ne_eq, e.injective.eq_iff, Prod.mk.injEq]
    generalize a (List.replicate n true, (x : ℕ), (y : ℕ)) = p
    generalize a (List.replicate n true, (y : ℕ), (x : ℕ)) = q
    fin_cases i <;> fin_cases l <;> cases p <;> cases q <;>
      simp [f, path]

  let perm : Fin 4 ≃ Fin 4 :=
    { toFun := fun i => match i with
        | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 2
      invFun := fun i => match i with
        | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 1
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  let σ : L ≃g Lᶜ :=
    { toEquiv := Equiv.prodCongr perm (Equiv.refl (Fin n))
      map_rel_iff' := by
        rintro ⟨i, x⟩ ⟨l, y⟩
        change Lᶜ.Adj (perm i, x) (perm l, y) ↔ L.Adj (i, x) (l, y)
        have hne : G.Adj x y → x ≠ y := G.ne_of_adj
        simp only [SimpleGraph.compl_adj, ne_eq, Prod.mk.injEq, hL, hB]
        fin_cases i <;> fin_cases l <;>
          simp [perm, path] <;> tauto }

  have hdiag (i : Fin 4) : path i i = false := by fin_cases i <;> decide
  have hm : 0 < m := by
    by_contra! hm
    have hz : 0 = m := by omega
    apply hG.1 ∅
    refine ⟨?_, by simpa using hz⟩
    intro x hx
    simp at hx
  have hcl : L.CliqueFree (2 * m) := by
    intro S ⟨hScl, hScard⟩
    have bound (r s : Fin 4) (hrs : path r s = false) (hsr : path s r = false) :
        (S.filter fun p => p.1 = r ∨ p.1 = s).card < m := by
      let T := S.filter fun p => p.1 = r ∨ p.1 = s
      change T.card < m
      by_contra! hge
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
      have get (p : Fin 4 × Fin n) (hp : p ∈ T) :
          p ∈ S ∧ (p.1 = r ∨ p.1 = s) := Finset.mem_filter.mp hp
      have same (p : Fin 4 × Fin n) (hp : p ∈ T) : p.1 = u.1 := by
        by_contra hne
        have hpq : p ≠ u := fun h => hne (congrArg Prod.fst h)
        have h := (hL p.1 u.1 p.2 u.2).mp (hScl (get p hp).1 (get u hu).1 hpq)
        rcases h with ⟨heq, _⟩ | hpq'
        · exact hne heq
        · rcases (get p hp).2 with hpR | hpS <;>
            rcases (get u hu).2 with huR | huS
          · exact hne (hpR.trans huR.symm)
          · simp [hpR, huS, hrs] at hpq'
          · simp [hpS, huR, hsr] at hpq'
          · exact hne (hpS.trans huS.symm)
      let W := T.image Prod.snd
      have hinj : Set.InjOn Prod.snd (T : Set (Fin 4 × Fin n)) := by
        intro p hp q hq heq
        exact Prod.ext ((same p hp).trans (same q hq).symm) heq
      have hW : W.card = T.card := Finset.card_image_of_injOn hinj
      obtain ⟨Z, hZW, hZ⟩ := Finset.exists_subset_card_eq
        (show m ≤ W.card by rwa [hW])
      have hfree : (B u.1).CliqueFree m := by
        by_cases h : u.1 = 0 ∨ u.1 = 3
        · simpa [B, h] using hG.1
        · simpa [B, h] using hG.2
      apply hfree Z
      refine ⟨?_, hZ⟩
      intro x hx y hy hxy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hZW hx)
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (hZW hy)
      have hpq : p ≠ q := fun h => hxy (congrArg Prod.snd h)
      have h := (hL p.1 q.1 p.2 q.2).mp (hScl (get p hp).1 (get q hq).1 hpq)
      rw [same p hp, same q hq] at h
      simpa [hdiag] using h
    let U := S.filter fun p => p.1 = 0 ∨ p.1 = 2
    let V := S.filter fun p => p.1 = 1 ∨ p.1 = 3
    have hpart : S = U ∪ V := by
      ext ⟨i, x⟩
      fin_cases i <;> simp [U, V]
    have hd : Disjoint U V := by
      apply Finset.disjoint_left.2
      rintro ⟨i, x⟩ hu hv
      fin_cases i <;> simp [U, V] at hu hv
    have hcard : S.card = U.card + V.card := by
      rw [hpart, Finset.card_union_of_disjoint hd]
    have hU : U.card < m := bound 0 2 (by decide) (by decide)
    have hV : V.card < m := bound 1 3 (by decide) (by decide)
    omega

  let iso : L ≃g F :=
    { toEquiv := e
      map_rel_iff' := by intro p q; rfl }
  let isoC : Lᶜ ≃g Fᶜ :=
    { toEquiv := e
      map_rel_iff' := by
        intro p q
        simp only [SimpleGraph.compl_adj, ne_eq, e.injective.eq_iff]; rfl }
  let M := ⌈(2 * c + 1) * (k : ℝ)⌉₊
  have hkR : (k : ℝ) = 2 + (j : ℝ) := by exact_mod_cast hk
  have hjR : 0 ≤ (j : ℝ) := by positivity
  have hceil : (m : ℝ) < c * (j : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hc.le hjR)
  have hreal : (2 : ℝ) * (m : ℝ) ≤ (2 * c + 1) * (k : ℝ) := by
    calc
      _ ≤ 2 * (c * (j : ℝ) + 1) := by linarith
      _ ≤ _ := by rw [hkR]; nlinarith only [hc, hjR]
  have hcast : ((2 * m : ℕ) : ℝ) ≤ (M : ℝ) := by
    push_cast
    exact hreal.trans (Nat.le_ceil _)
  have hM : 2 * m ≤ M := by exact_mod_cast hcast
  have hpow : (2 : ℕ) ^ k = 4 * n := by rw [hk, pow_add]; rfl
  rw [hpow]
  change Nonempty (F ≃g Fᶜ) ∧ F.CliqueFree M
  exact ⟨⟨iso.symm.trans (σ.trans isoC)⟩,
    (hcl.comap ⟨iso.symm.toEmbedding.toCopy⟩).mono hM⟩

end OMA.R_Erdos78_erdos_78_R1_H1_R2
