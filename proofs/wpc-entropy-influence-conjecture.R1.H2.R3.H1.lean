import OMAReductions.R_wpc_entropy_influence_conjecture_R1_H2_R3

-- Credit: @ktalreja01
/- A degree-dependent Fourier power bound on the uniform Boolean cube.
   Adapted definitions and elementary Walsh lemmas from Left to Solve under Apache 2.0.
   The statement is by @mgv27. Restriction lemmas are based on @asystemoffields,
   and the derivative toolkit on work including @nikcron, @asystemoffields and @pRizz.
   The exponential moment argument starts in namespace PowerFEI.
-/
noncomputable section
namespace FKPower
open OMA
open OMA.S_wpc_entropy_influence_conjecture

lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> simp [sgn]

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

lemma sum_insertNth {n : ℕ} (i : Fin (n + 1)) (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x : Fin (n + 1) → Bool, F x =
      ∑ y : Fin n → Bool, (F (Fin.insertNth i false y) + F (Fin.insertNth i true y)) := by
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p => Fin.insertNth (α := fun _ => Bool) i p.1 p.2
      invFun := fun x => (x i, fun j => x (i.succAbove j))
      left_inv := fun ⟨b, y⟩ => by
        dsimp only
        refine Prod.ext (Fin.insertNth_apply_same (α := fun _ => Bool) i b y) ?_
        ext j
        exact Fin.insertNth_apply_succAbove (α := fun _ => Bool) i b y j
      right_inv := fun x => by
        dsimp only
        ext j
        refine Fin.succAboveCases i ?_ ?_ j
        · exact Fin.insertNth_apply_same (α := fun _ => Bool) i (x i) (fun k => x (i.succAbove k))
        · intro k
          exact Fin.insertNth_apply_succAbove (α := fun _ => Bool) i (x i)
            (fun k => x (i.succAbove k)) k }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  change F (Fin.insertNth i true y) + F (Fin.insertNth i false y) = _
  ring

lemma prod_map_succAbove {n : ℕ} (i : Fin (n + 1)) (T : Finset (Fin n))
    (b : Bool) (y : Fin n → Bool) :
    ∏ j ∈ T.map (Fin.succAboveEmb i), sgn ((Fin.insertNth i b y : Fin (n + 1) → Bool) j) =
      ∏ j ∈ T, sgn (y j) := by
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Fin.succAboveEmb]

lemma not_mem_map_succAbove {n : ℕ} (i : Fin (n + 1)) (T : Finset (Fin n)) :
    i ∉ T.map (Fin.succAboveEmb i) := by
  simp only [Finset.mem_map, Fin.succAboveEmb_apply, not_exists, not_and]
  intro j _
  exact Fin.succAbove_ne i j

lemma fourier_map_succAbove {n : ℕ} (i : Fin (n + 1))
    (f : (Fin (n + 1) → Bool) → Bool) (T : Finset (Fin n)) :
    fourier f (T.map (Fin.succAboveEmb i)) =
      (fourier (fun y => f (Fin.insertNth i false y)) T +
       fourier (fun y => f (Fin.insertNth i true y)) T) / 2 := by
  unfold S_wpc_entropy_influence_conjecture.fourier
  rw [sum_insertNth i, Finset.sum_add_distrib]
  simp_rw [prod_map_succAbove]
  rw [pow_succ]
  ring

lemma fourier_insert_map_succAbove {n : ℕ} (i : Fin (n + 1))
    (f : (Fin (n + 1) → Bool) → Bool) (T : Finset (Fin n)) :
    fourier f (insert i (T.map (Fin.succAboveEmb i))) =
      (fourier (fun y => f (Fin.insertNth i false y)) T -
       fourier (fun y => f (Fin.insertNth i true y)) T) / 2 := by
  unfold S_wpc_entropy_influence_conjecture.fourier
  rw [sum_insertNth i]
  have hni : i ∉ T.map (Fin.succAboveEmb i) := not_mem_map_succAbove i T
  have hterm : ∀ y : Fin n → Bool,
      sgn (f (Fin.insertNth i false y)) *
          ∏ j ∈ insert i (T.map (Fin.succAboveEmb i)),
            sgn ((Fin.insertNth (α := fun _ => Bool) i false y) j) +
        sgn (f (Fin.insertNth i true y)) *
          ∏ j ∈ insert i (T.map (Fin.succAboveEmb i)),
            sgn ((Fin.insertNth (α := fun _ => Bool) i true y) j) =
      sgn (f (Fin.insertNth i false y)) * (∏ j ∈ T, sgn (y j)) -
        sgn (f (Fin.insertNth i true y)) * (∏ j ∈ T, sgn (y j)) := by
    intro y
    rw [Finset.prod_insert hni, Finset.prod_insert hni, Fin.insertNth_apply_same,
      Fin.insertNth_apply_same, prod_map_succAbove, prod_map_succAbove]
    simp [sgn]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, pow_succ]
  ring

lemma sum_finset_split_coord {n : ℕ} (i : Fin (n + 1))
    (G : Finset (Fin (n + 1)) → ℝ) :
    ∑ S : Finset (Fin (n + 1)), G S =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S),
        (G S + G (insert i S)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin (n + 1)) => i ∉ S)]
  rw [Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      not_true_eq_false, false_and, not_false_eq_true]
  · intro S₁ h₁ S₂ h₂ heq
    have hm₁ : i ∈ S₁ := by simpa using (Finset.mem_filter.mp h₁).2
    have hm₂ : i ∈ S₂ := by simpa using (Finset.mem_filter.mp h₂).2
    rw [← Finset.insert_erase hm₁, ← Finset.insert_erase hm₂, heq]
  · intro T hT
    have hni : i ∉ T := (Finset.mem_filter.mp hT).2
    refine ⟨insert i T, ?_, Finset.erase_insert hni⟩
    simp
  · intro S hS
    have hm : i ∈ S := by simpa using (Finset.mem_filter.mp hS).2
    rw [Finset.insert_erase hm]

lemma sum_filter_not_mem_eq_map {n : ℕ} (i : Fin (n + 1))
    (G : Finset (Fin (n + 1)) → ℝ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S), G S =
      ∑ T : Finset (Fin n), G (T.map (Fin.succAboveEmb i)) := by
  symm
  refine Finset.sum_bij (fun T _ => T.map (Fin.succAboveEmb i)) ?_ ?_ ?_ ?_
  · intro T _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_mem_map_succAbove i T⟩
  · intro T₁ _ T₂ _ h
    exact Finset.map_injective (Fin.succAboveEmb i) h
  · intro S hS
    have hni : i ∉ S := (Finset.mem_filter.mp hS).2
    refine ⟨Finset.univ.filter (fun j : Fin n => i.succAbove j ∈ S), Finset.mem_univ _, ?_⟩
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.succAboveEmb_apply]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hx
      have hne : x ≠ i := fun h => hni (h ▸ hx)
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨j, hx, rfl⟩
  · intro T _
    rfl

lemma parseval : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  intro n
  induction n with
  | zero =>
    intro f
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty S
    rw [huniv, Finset.sum_singleton]
    unfold S_wpc_entropy_influence_conjecture.fourier
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    rw [hfun, Finset.sum_singleton]
    simp [sgn_sq]
  | succ n ih =>
    intro f
    let i : Fin (n + 1) := 0
    rw [sum_finset_split_coord i, sum_filter_not_mem_eq_map i]
    have hstep : ∀ T : Finset (Fin n),
        fourier f (T.map (Fin.succAboveEmb i)) ^ 2 +
          fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2 =
        (fourier (fun y => f (Fin.insertNth i false y)) T ^ 2 +
          fourier (fun y => f (Fin.insertNth i true y)) T ^ 2) / 2 := by
      intro T
      rw [fourier_map_succAbove, fourier_insert_map_succAbove]
      ring
    simp_rw [hstep]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ih, ih]
    norm_num

lemma totalInfluence_split {n : ℕ} (i : Fin (n + 1))
    (f : (Fin (n + 1) → Bool) → Bool) :
    totalInfluence f =
      (totalInfluence (fun y => f (Fin.insertNth i false y)) +
       totalInfluence (fun y => f (Fin.insertNth i true y))) / 2 +
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S),
        fourier f (insert i S) ^ 2 := by
  unfold totalInfluence
  rw [sum_finset_split_coord i]
  have hcard : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S),
      ((S.card : ℝ) * fourier f S ^ 2 +
        ((insert i S).card : ℝ) * fourier f (insert i S) ^ 2) =
      (S.card : ℝ) * (fourier f S ^ 2 + fourier f (insert i S) ^ 2) +
        fourier f (insert i S) ^ 2 := by
    intro S hS
    have hni : i ∉ S := (Finset.mem_filter.mp hS).2
    rw [Finset.card_insert_of_notMem hni]
    push_cast
    ring
  rw [Finset.sum_congr rfl hcard, Finset.sum_add_distrib]
  congr 1
  rw [sum_filter_not_mem_eq_map i]
  have hstep : ∀ T : Finset (Fin n),
      ((T.map (Fin.succAboveEmb i)).card : ℝ) *
        (fourier f (T.map (Fin.succAboveEmb i)) ^ 2 +
          fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2) =
      ((T.card : ℝ) * fourier (fun y => f (Fin.insertNth i false y)) T ^ 2 +
        (T.card : ℝ) * fourier (fun y => f (Fin.insertNth i true y)) T ^ 2) / 2 := by
    intro T
    rw [Finset.card_map, fourier_map_succAbove, fourier_insert_map_succAbove]
    ring
  simp_rw [hstep]
  rw [← Finset.sum_div, Finset.sum_add_distrib]

abbrev Cube (n : ℕ) := Fin n → Bool

def avg (n : ℕ) (g : Cube n → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ x, g x

def character {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ j ∈ S, sgn (x j)

def coefficient {n : ℕ} (g : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  avg n (fun x => g x * character S x)

lemma avg_split {n : ℕ} (i : Fin (n + 1)) (g : Cube (n + 1) → ℝ) :
    avg (n + 1) g =
      avg n (fun x => (g (Fin.insertNth i false x) + g (Fin.insertNth i true x)) / 2) := by
  unfold avg
  rw [sum_insertNth i, ← Finset.sum_div, pow_succ]
  ring

lemma character_map {n : ℕ} (i : Fin (n + 1)) (S : Finset (Fin n)) (b : Bool)
    (x : Cube n) :
    character (S.map (Fin.succAboveEmb i)) (Fin.insertNth i b x) = character S x :=
  prod_map_succAbove i S b x

lemma character_insert_map {n : ℕ} (i : Fin (n + 1)) (S : Finset (Fin n)) (b : Bool)
    (x : Cube n) :
    character (insert i (S.map (Fin.succAboveEmb i))) (Fin.insertNth i b x) =
      sgn b * character S x := by
  unfold character
  rw [Finset.prod_insert (not_mem_map_succAbove i S), Fin.insertNth_apply_same,
    prod_map_succAbove]

lemma coefficient_map {n : ℕ} (i : Fin (n + 1)) (g : Cube (n + 1) → ℝ)
    (S : Finset (Fin n)) :
    coefficient g (S.map (Fin.succAboveEmb i)) =
      (coefficient (fun x => g (Fin.insertNth i false x)) S +
       coefficient (fun x => g (Fin.insertNth i true x)) S) / 2 := by
  unfold coefficient
  rw [avg_split i]
  simp_rw [character_map]
  unfold avg
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  ring

lemma coefficient_insert_map {n : ℕ} (i : Fin (n + 1)) (g : Cube (n + 1) → ℝ)
    (S : Finset (Fin n)) :
    coefficient g (insert i (S.map (Fin.succAboveEmb i))) =
      (coefficient (fun x => g (Fin.insertNth i false x)) S -
       coefficient (fun x => g (Fin.insertNth i true x)) S) / 2 := by
  unfold coefficient
  rw [avg_split i]
  simp only [character_insert_map, sgn, Bool.false_eq_true, if_false, if_true, one_mul, neg_mul,
    mul_neg, ← sub_eq_add_neg]
  unfold avg
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  ring

lemma empty_subsets :
    (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
  ext S
  exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.mpr (Finset.eq_empty_of_isEmpty S))

lemma empty_cube :
    (Finset.univ : Finset (Cube 0)) = {Fin.elim0} := by
  ext x
  exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.mpr (Subsingleton.elim _ _))

lemma parseval_real (n : ℕ) (g : Cube n → ℝ) :
    ∑ S, coefficient g S ^ 2 = avg n (fun x => g x ^ 2) := by
  induction n with
  | zero =>
    simp only [coefficient, avg, empty_subsets, empty_cube, Finset.sum_singleton, character,
      Finset.prod_empty, pow_zero, div_one, one_mul, mul_one]
  | succ n ih =>
    let i : Fin (n + 1) := 0
    rw [sum_finset_split_coord i, sum_filter_not_mem_eq_map i, avg_split i]
    simp_rw [coefficient_map i, coefficient_insert_map i]
    have hstep (a b : ℝ) : ((a + b) / 2) ^ 2 + ((a - b) / 2) ^ 2 =
        (a ^ 2 + b ^ 2) / 2 := by ring
    simp_rw [hstep, ← Finset.sum_div, Finset.sum_add_distrib, ih]
    unfold avg
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    ring

def derivative {n : ℕ} (f : Cube (n + 1) → Bool)
    (i : Fin (n + 1)) (x : Cube n) : ℝ :=
  (sgn (f (Fin.insertNth i false x)) - sgn (f (Fin.insertNth i true x))) / 2

lemma derivative_coefficient {n : ℕ} (f : Cube (n + 1) → Bool)
    (i : Fin (n + 1)) (S : Finset (Fin n)) :
    coefficient (derivative f i) S = fourier f (insert i (S.map (Fin.succAboveEmb i))) := by
  change coefficient (derivative f i) S =
    coefficient (fun x => sgn (f x)) (insert i (S.map (Fin.succAboveEmb i)))
  rw [coefficient_insert_map]
  unfold coefficient derivative avg
  simp only [div_mul_eq_mul_div, sub_mul]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  ring

abbrev Sign (n : ℕ) := Cube n → Bool
abbrev Freq (n : ℕ) := Finset (Fin n)
variable {n : ℕ}

def bits (x : ℝ) := x * Real.logb 2 (1 / x)
def absent (i : Fin n) := Finset.univ.filter (fun S : Freq n => i ∉ S)
def infAt (f : Sign n) (i : Fin n) := ∑ S ∈ absent i, fourier f (insert i S) ^ 2

lemma ln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma bit_split {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    bits x = x * Real.logb 2 (1 / y) + x * Real.logb 2 (y / x) := by
  rcases hx.eq_or_lt with hx|hx
  · simp [← hx, bits]
  unfold bits
  rw [Real.logb_div one_ne_zero hx.ne', Real.logb_div one_ne_zero hy.ne',
    Real.logb_div hy.ne' hx.ne']
  ring

lemma log_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.logb 2 (y / x) ≤ (y - x) / Real.log 2 := by
  rcases hx.eq_or_lt with hx|hx
  · rw [← hx, zero_mul, sub_zero]
    exact div_nonneg hy.le ln2.le
  rw [Real.logb, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ ln2.le
  calc
    _ ≤ x * (y/x - 1) := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
    _ = _ := by field_simp

def liftS (T : Freq n) := T.map (Fin.succAboveEmb (0 : Fin (n+1)))

def up (i : Fin (n+1)) (S : Freq n) := S.map (Fin.succAboveEmb i)
def parent (f : Sign (n+1)) (i : Fin (n+1)) (S : Freq n) := fourier f (up i S)
def child (f : Sign (n+1)) (i : Fin (n+1)) (S : Freq n) := fourier f (insert i (up i S))

lemma mass_eq (f : Sign (n+1)) (i : Fin (n+1)) :
    (∑ T, child f i T ^ 2) = infAt f i := by
  unfold infAt absent
  rw [sum_filter_not_mem_eq_map]
  rfl

lemma energy_eq (f : Sign (n+1)) (i : Fin (n+1)) :
    ∑ S : Freq n, (parent f i S ^ 2 + child f i S ^ 2) = 1 := by
  have h := parseval _ f
  rw [sum_finset_split_coord i,sum_filter_not_mem_eq_map] at h
  exact h

lemma inf_bounds (f : Sign (n+1)) (i : Fin (n+1)) :
    0 ≤ infAt f i ∧ infAt f i ≤ 1 := by
  rw [← mass_eq f i]
  constructor
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rw [← energy_eq f i]
    exact Finset.sum_le_sum fun S _ => le_add_of_nonneg_left (sq_nonneg _)

lemma sum_influences (f : Sign (n+1)) :
    ∑ i, infAt f i = totalInfluence f := by
  have hi (i : Fin (n+1)) :
      infAt f i = ∑ S : Freq (n+1), if i ∈ S then fourier f S ^ 2 else 0 := by
    rw [sum_finset_split_coord i]
    apply Finset.sum_congr rfl
    intro S hs
    have h := (Finset.mem_filter.mp hs).2
    simp [h]
  simp_rw [hi]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,nsmul_eq_mul]

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num [sgn]
lemma abs_char (T : Freq n) (x : Cube n) : |character T x| = 1 := by
  simp [character,Finset.abs_prod,abs_sgn]

lemma tiny (f : Sign (n+1)) (i : Fin (n+1)) (T : Freq n) :
    |child f i T| ≤ infAt f i := by
  let g := derivative f i
  have he : coefficient g = child f i := funext (derivative_coefficient f i)
  have hd : avg n (fun x => g x ^ 2) = infAt f i := by
    rw [← parseval_real, he]
    exact mass_eq _ _
  rw [← he,← hd]
  unfold coefficient avg
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/2^n)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul,abs_char,mul_one]
  unfold g derivative
  cases f (Fin.insertNth i false x) <;> cases f (Fin.insertNth i true x) <;> norm_num [sgn]

def branch (f : Sign (n+1)) (i : Fin (n+1)) (b : Bool) : Sign n :=
  fun x => f (Fin.insertNth i b x)

namespace Joint
def e (x y : ℝ) := y * Real.logb 2 ((x+y)/y)

def H₂ (x y : ℝ) := bits x + bits y - bits (x+y)

lemma split2 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    H₂ x y = e x y + e y x := by
  by_cases h : x+y = 0
  · simp [show x=0 by linarith,show y=0 by linarith,H₂,bits,e]
  have hp : 0 < x+y := by positivity
  unfold H₂ e
  rw [bit_split hx hp,bit_split hy hp,add_comm y x]
  unfold bits
  ring

lemma esub {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    e x y + e z t ≤ e (x+z) (y+t) := by
  by_cases h : y+t = 0
  · simp [show y=0 by linarith,show t=0 by linarith,e]
  have hyt : 0 < y+t := by positivity
  let r := (x+z+(y+t))/(y+t)
  have hr : 0 < r := by unfold r; positivity
  have h1 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      e a b ≤ b * Real.logb 2 r + ((a+b)/r-b) / Real.log 2 := by
    rcases hb.eq_or_lt with h|h
    · simp only [e,← h,zero_mul,sub_zero,add_zero,zero_add]
      exact div_nonneg (div_nonneg ha hr.le) ln2.le
    have hp : 0 < a+b := by positivity
    have hh := log_tangent hb (div_pos hp hr)
    rw [show (a+b)/r/b = (a+b)/b/r by ring, Real.logb_div (div_pos hp h).ne' hr.ne'] at hh
    unfold e
    linarith
  have h2 : (x+y)/r + (z+t)/r = y+t := by
    rw [← add_div,div_eq_iff hr.ne']
    unfold r
    field_simp
    ring
  have h3 : ((x+y)/r-y)/Real.log 2 + ((z+t)/r-t)/Real.log 2 = 0 := by
    rw [← add_div,show (x+y)/r-y+((z+t)/r-t) = 0 by linarith,zero_div]
  change _ ≤ (y+t)*Real.logb 2 r
  linarith only [h1 x y hx hy,h1 z t hz ht,h3]

lemma sub2 {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    H₂ x y + H₂ z t ≤ H₂ (x+z) (y+t) := by
  rw [split2 hx hy, split2 hz ht, split2 (add_nonneg hx hz) (add_nonneg hy ht)]
  linarith only [esub hx hy hz ht,esub hy hx ht hz]

def work (p : Freq n → ℝ) := ∑ S : Freq n, ∑ i ∈ S, H₂ (p (S.erase i)) (p S)

lemma split (P : Freq (n+1) → ℝ) :
    ∑ S, P S = ∑ T : Freq n, (P (liftS T) + P (insert 0 (liftS T))) := by
  rw [sum_finset_split_coord 0, sum_filter_not_mem_eq_map]
  rfl

lemma work_split (p : Freq (n+1) → ℝ) :
    work p = work (fun S => p (liftS S)) + work (fun S => p (insert 0 (liftS S))) +
      ∑ T : Freq n, H₂ (p (liftS T)) (p (insert 0 (liftS T))) := by
  unfold work
  rw [split, ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  have h : (0 : Fin (n+1)) ∉ liftS T := not_mem_map_succAbove 0 T
  rw [Finset.sum_insert h,Finset.erase_insert h]
  unfold liftS
  rw [Finset.sum_map,Finset.sum_map]
  simp only [Finset.map_erase,Finset.erase_insert_of_ne (Ne.symm (Fin.succAbove_ne _ _)),
    Fin.succAboveEmb_apply]
  ring

/-- Sum of erasure entropies for a possibly unnormalised finite measure. -/
theorem han (p : Freq n → ℝ) (hp : ∀ S, 0 ≤ p S) :
    work p ≤ (∑ S, bits (p S)) - bits (∑ S, p S) := by
  induction n with
  | zero =>
    have hT (T : Freq 0) : T = ∅ := Finset.eq_empty_of_isEmpty T
    have h : (Finset.univ : Finset (Freq 0)) = {∅} := by
      ext T
      simp only [Finset.mem_univ,Finset.mem_singleton,hT T]
    simp only [work,h,Finset.sum_singleton,Finset.sum_empty,sub_self,le_refl]
  | succ n ih =>
    let q (T : Freq n) := p (liftS T) + p (insert 0 (liftS T))
    have hq := ih q (fun T => add_nonneg (hp _) (hp _))
    have hs : work (fun S => p (liftS S)) + work (fun S => p (insert 0 (liftS S))) ≤
        work q := by
      unfold work
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun T _ => ?_
      simp only
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => sub2 (hp _) (hp _) (hp _) (hp _)
    rw [work_split, split (fun S => bits (p S)),split p]
    have ha := hs.trans hq
    dsimp only [q,H₂] at ha ⊢
    rw [Finset.sum_sub_distrib]
    linarith only [ha]

end Joint
open Real
namespace ReadK
lemma log_bounds : 3/5 ≤ log 2 ∧ log 2 ≤ 7/10 := by
  have hl := log_le_log (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1:ℝ)/2 ≤ (4/5)^3)
  rw [one_div,log_inv,log_pow] at hl
  have hu := log_le_log (by norm_num : (0:ℝ) < 2)
    (by norm_num : (2:ℝ) ≤ (101/100)^70)
  rw [log_pow] at hu
  push_cast at hl hu
  constructor
  · linarith only [hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/5)]
  · linarith only [hu,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 101/100)]

end ReadK
namespace TwoPoint
def L (x : ℝ) := x * log x
def p (a x : ℝ) := (a^2 + x^2)/2
def gap (a x : ℝ) := (a-x)^2 + 2*L (p a x) - L (x^2) - L (a^2)

lemma above {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    L y - L x ≤ (y-x)*(log x+1) + (y-x)^2/x := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hy.le
  unfold L
  have e : y * (y/x-1) = y-x + (y-x)^2/x := by field_simp; ring
  rw [e] at h'
  linarith

lemma below {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x)*(log x+1) ≤ L y - L x := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hy.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hy.ne'] at h'
  unfold L
  linarith

lemma slope {x a : ℝ} (hx : 0 < x) (ha : x ≤ a) :
    x*(log (p a x)-log (x^2)) ≤ a-x := by
  have hp : 0 < p a x := by unfold p; positivity
  rw [← log_div hp.ne' (by positivity)]
  have hn : 0 ≤ (a-x)/x := div_nonneg (by linarith) hx.le
  have he : p a x / x^2 = 1 + (a-x)/x + ((a-x)/x)^2/2 := by
    unfold p; field_simp; ring
  have ht := log_le_log (div_pos hp (sq_pos_of_pos hx))
    (he.le.trans (quadratic_le_exp_of_nonneg hn))
  rw [log_exp] at ht
  rw [mul_comm]
  exact (le_div_iff₀ hx).mp ht

lemma step {a b x y : ℝ} (hb : 0 < b) (hx : b ≤ x) (hy : x ≤ y) (ha : y ≤ a) :
    gap a y - gap a x ≤ (5+a/b)*(y-x)^2 := by
  have hx' : 0 < x := hb.trans_le hx
  have hy' := hx'.trans_le hy
  have ha' := hy'.trans_le ha
  have hp : 0 < p a x := by unfold p; positivity
  have ht := above hp (show 0 < p a y by unfold p; positivity)
  have hu := below (sq_pos_of_pos hx') (sq_pos_of_pos hy')
  have h1 : 2*((p a y-p a x)^2/p a x) ≤ 4*(y-x)^2 := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    have h2 : (y+x)^2 ≤ 4*a^2 := by
      nlinarith [sq_le_sq' (show -(2*a) ≤ y+x by linarith) (show y+x ≤ 2*a by linarith)]
    unfold p
    linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg (y-x)),sq_nonneg ((y-x)*x)]
  have h2 := slope hx' (hy.trans ha)
  have h3 : log (p a x)-log (x^2) ≤ a/b := by
    apply le_of_mul_le_mul_left _ hx'
    apply h2.trans
    rw [← mul_div_assoc,le_div_iff₀ hb]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hy)
  have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (y-x))
  unfold gap
  rw [show p a y-p a x = (y^2-x^2)/2 by unfold p;ring] at ht h1
  linarith only [ht,hu,h1,h4,h5]

lemma ordered {a b : ℝ} (hb : 0 < b) (h : b ≤ a) : 0 ≤ gap a b := by
  let B := 5+a/b
  by_contra! he
  obtain ⟨m,hm⟩ := exists_nat_gt (B*(a-b)^2/(-gap a b)+1)
  have ha := hb.trans_le h
  have hB : 0 ≤ B := by unfold B; positivity
  have hm' : (0:ℝ) < m := by
    have := div_nonneg (mul_nonneg hB (sq_nonneg (a-b))) (neg_nonneg.mpr he.le)
    linarith
  let d := (a-b)/m
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr h) hm'.le
  have hd' : b+(m:ℝ)*d = a := by unfold d;field_simp;ring
  have bound (k : ℕ) (hk : k ≤ m) : gap a (b+k*d) - gap a b ≤ k*B*d^2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : ((k:ℝ)+1) ≤ m := by exact_mod_cast hk
      have h1 : b+((k:ℝ)+1)*d ≤ a := by
        linarith only [hd',mul_le_mul_of_nonneg_right hk' hd]
      have h2 : b ≤ b+(k:ℝ)*d := le_add_of_nonneg_right (by positivity)
      have h3 : b+(k:ℝ)*d ≤ b+((k:ℝ)+1)*d := by linarith
      have ht := step hb h2 h3 h1
      change _ ≤ B*_ at ht
      rw [Nat.cast_succ]
      linarith only [ih (by omega),ht]
  have hzero : gap a a = 0 := by
    rw [gap,show p a a = a^2 by unfold p;ring];ring
  have hu := bound m le_rfl
  rw [hd',hzero] at hu
  have hl : B*(a-b)^2 < ↑m * (-gap a b) :=
    (div_lt_iff₀ (neg_pos.mpr he)).mp (by linarith)
  have hh : (m:ℝ)*B*d^2 = B*(a-b)^2/m := by unfold d;field_simp
  rw [hh] at hu
  linarith only [hl,(le_div_iff₀ hm').mp hu]

lemma order0 {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) : 0 ≤ gap a b := by
  rcases hb.eq_or_lt with he|hp
  · subst b
    by_cases hz : a = 0
    · simp [hz,gap,p,L]
    simp only [gap,L,p,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,zero_mul]
    rw [log_div (pow_ne_zero _ hz) (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left ReadK.log_bounds.2 (sq_nonneg a),sq_nonneg a]
  exact ordered hp h

lemma symmetric (a b : ℝ) : 0 ≤ gap a b := by
  have hh : 0 ≤ gap |a| |b| := by
    rcases le_total |a| |b| with h|h
    · have eq : gap |a| |b| = gap |b| |a| := by
        unfold gap p;rw [add_comm (|a|^2)];ring
      rw [eq];exact order0 (abs_nonneg a) h
    exact order0 (abs_nonneg b) h
  unfold gap p at hh ⊢
  rw [sq_abs,sq_abs] at hh
  have ht := sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub a b)
  linarith only [hh,ht]

lemma convert_bits (x : ℝ) : bits x * log 2 = - L x := by
  rw [bits,Real.logb,mul_assoc,div_mul_cancel₀ _ ln2.ne',one_div,log_inv,L];ring

theorem mix (a b : ℝ) :
    (bits (((a+b)/2)^2 + ((a-b)/2)^2) - (bits (a^2) + bits (b^2))/2)*log 2 ≤
      2*((a-b)/2)^2 := by
  rw [show ((a+b)/2)^2 + ((a-b)/2)^2 = p a b by unfold p;ring,sub_mul,
    div_mul_eq_mul_div,add_mul,convert_bits,convert_bits,convert_bits]
  have h := symmetric a b
  unfold gap at h
  linarith only [h]

end TwoPoint
namespace Erasure
def level (f : Sign n) (v : ℕ → ℝ) := ∑ S, fourier f S ^ 2 * v S.card

end Erasure
namespace Profile
open Erasure
def positive (k : ℕ) : ℝ := if 0 < k then 1 else 0

lemma log_step {x : ℝ} (hx : 1 ≤ x) : 1 ≤ (x+1)*(log (x+1) - log x) := by
  have hp : 0 < x := by linarith
  have hh := log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [log_div hp.ne' (by positivity)] at hh
  have he := mul_le_mul_of_nonneg_right hh (show 0 ≤ x+1 by positivity)
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ (by positivity : x+1 ≠ 0)] at he
  linarith

def variance (f : Sign n) := level f positive

end Profile
namespace Iso
open Erasure
lemma mass (f : Sign n) : Profile.variance f = 1 - fourier f ∅ ^ 2 := by
  unfold Profile.variance level
  rw [← parseval n f]
  apply eq_sub_iff_add_eq.mpr
  rw [← Finset.sum_ite_eq' Finset.univ ∅ (fun S => fourier f S ^ 2) |>.trans (if_pos (Finset.mem_univ _))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases he : S = ∅
  · simp [he,Profile.positive]
  simp [Profile.positive,Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he),he]

end Iso
namespace Reference
lemma young {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    bits x * log 2 ≤ - x * log y + (y-x) := by
  rw [bit_split hx hy,add_mul,mul_assoc x _ (log 2)]
  have ht := mul_le_mul_of_nonneg_right (log_tangent hx hy) ln2.le
  rw [div_mul_cancel₀ _ ln2.ne'] at ht
  rw [Real.logb,div_mul_cancel₀ _ ln2.ne',one_div,Real.log_inv]
  linarith only [ht]

end Reference
namespace Mark
def h (x : ℝ) : ℝ := bits x * log 2

lemma h_log (x : ℝ) : h x = -(x * log x) := TwoPoint.convert_bits x

lemma h_mul (x y : ℝ) : h (x*y) = x*h y + y*h x := by
  simp only [h_log]
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [Real.log_mul hx hy]; ring

lemma h_nonneg {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 1) : 0 ≤ h x := by
  rw [h_log]
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hx (log_nonpos hx hb))

lemma h_tangent {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    h x ≤ -x * log t + (t-x) := Reference.young hx ht

end Mark
open Mark
open Classical
namespace PowerFEI
open Classical

/- A positive exponential moment of information per element.
   The weights r are arbitrary nonnegative reals. -/
def price (e : ℝ) (k : ℕ) := (2+e) * (k * log k) + 10*k - 14
def tiltWeight (e : ℝ) (k : ℕ) (x : ℝ) := exp ((-log x - price e k)/(4*k) - 1)
def q (e : ℝ) (k : ℕ) (x : ℝ) := x * tiltWeight e k x
def value (e : ℝ) (k : ℕ) (x : ℝ) := 4*k*q e k x
def score (e : ℝ) (k : ℕ) (x r : ℝ) := h (x*r) + (4*k-1)*x*h r - price e k*(x*r)
lemma weight_pos (e : ℝ) (k : ℕ) (x : ℝ) : 0 < tiltWeight e k x := exp_pos _
lemma q_nonneg (e : ℝ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ q e k x :=
  mul_nonneg hx (weight_pos _ _ _).le

lemma variational (e : ℝ) (k : ℕ) (hk : 0 < k) (x r : ℝ) :
    score e k x r = 4*k*x * (h r + r*log (tiltWeight e k x) + r) := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  rw [score,h_mul,h_log x,tiltWeight,log_exp]
  field_simp
  ring

lemma optimum (e : ℝ) (k : ℕ) (hk : 0 < k) (x : ℝ) :
    score e k x (tiltWeight e k x) = value e k x := by
  rw [variational e k hk,h_log,value,q];ring

lemma majorize (e : ℝ) (k : ℕ) (hk : 0 < k) {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) :
    score e k x r ≤ value e k x := by
  rw [variational e k hk,value,q,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [h_tangent hr (weight_pos e k x)]) (by positivity)

lemma tilt {L b : ℝ} (hl : 2 < L) (trade : 2*L ≤ (L-2)*b) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    L * h s + 2*t ≤ L * (-s*log t + (t-s)) + b*s := by
  have lp : 0 < L := by linarith
  let v := (L-2)/L
  have hu : 0 < L-2 := by linarith [hl]
  have hv : 0 < v := div_pos hu lp
  have hv' : L * v = L - 2 := by unfold v; rw [mul_div_cancel₀ _ lp.ne']
  have hvb : -L * log v ≤ b := by
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hv)
    rw [Real.log_inv,show v⁻¹ - 1 = 2/(L-2) by unfold v; field_simp [lp]; ring] at hh
    have hh' := mul_le_mul_of_nonneg_left hh lp.le
    rw [← mul_div_assoc] at hh'
    have he := (div_le_iff₀ hu).mpr (show L*2 ≤ b*(L-2) by linarith [trade])
    linarith only [hh',he]
  have hz := h_tangent hs (mul_pos hv ht)
  rw [Real.log_mul hv.ne' ht.ne'] at hz
  linarith only [mul_le_mul_of_nonneg_left hz lp.le,
    mul_le_mul_of_nonneg_right hvb hs,congrArg (fun z : ℝ => z*t) hv']

lemma mixing {L b : ℝ} (hl : 2 < L) (trade : 2*L ≤ (L-2)*b) {x y r s t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (he : (x+y)*t = x*r+y*s) :
    L * (x*h r + y*h s) + 2*y*t ≤ L * ((x+y)*h t) + b*(y*s) := by
  have lp : 0 < L := by linarith
  rcases ht.eq_or_lt with hz|hp
  · rw [← hz,mul_zero] at he
    have h1 : x*r = 0 := by linarith [mul_nonneg hx hr,mul_nonneg hy hs]
    have h2 : y*s = 0 := by linarith [mul_nonneg hx hr,mul_nonneg hy hs]
    rw [← hz,h_log,h_log,h_log]
    simp only [mul_neg, ← mul_assoc,h1,h2]
    ring_nf
    simp
  have h1 := mul_le_mul_of_nonneg_left (h_tangent hr hp) (mul_nonneg lp.le hx)
  have h2 := mul_le_mul_of_nonneg_left (tilt hl trade hs hp) hy
  rw [h_log t]
  linarith only [h1,h2,congrArg (fun z : ℝ => L*z) he,
    congrArg (fun z : ℝ => L*z*log t) he]

lemma merge (e : ℝ) (k : ℕ) (hk : 0 < k) {x y u v : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hm : x+y = (u+v)/2) (hg : h (x+y) - (h u+h v)/2 ≤ 2*y) :
    let r := tiltWeight e k x
    let s := tiltWeight e (k+1) y
    value e k x + value e (k+1) y - (value e k u + value e k v)/2 ≤
      Joint.H₂ (x*r) (y*s)*log 2 +
      (2+8/((k:ℝ)+1) - (price e (k+1)-price e k))*(y*s) + 4*y*h s := by
  intro r s
  have hr : 0 ≤ r := (weight_pos _ _ _).le
  have hs : 0 ≤ s := (weight_pos _ _ _).le
  let t := (x*r+y*s)/(x+y)
  have ht : 0 ≤ t := div_nonneg (add_nonneg (mul_nonneg hx hr) (mul_nonneg hy hs)) (add_nonneg hx hy)
  have he : (x+y)*t = x*r+y*s := by
    rcases (add_nonneg hx hy).eq_or_lt with hz|hp
    · simp [show x=0 by linarith,show y=0 by linarith]
    exact mul_div_cancel₀ _ hp.ne'
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hl : 2 < 4*(k:ℝ)-1 := by linarith
  have trade : 2*(4*(k:ℝ)-1) ≤ (4*k-1-2)*(2+8/((k:ℝ)+1)) := by
    field_simp
    linarith
  have h1 := mixing hl trade hx hy hr hs ht he
  have h2 : score e k (x+y) t - (score e k u t + score e k v t)/2 ≤ 2*y*t := by
    have h' := mul_le_mul_of_nonneg_right hg ht
    unfold score
    rw [hm,h_mul,h_mul,h_mul]
    rw [hm] at h'
    linarith only [h']
  have h3 : score e k x r = value e k x := optimum e k hk _
  have h4 : score e (k+1) y s = value e (k+1) y := optimum e _ (Nat.succ_pos _) _
  have h5 := majorize e k hk hu ht
  have h6 := majorize e k hk hv ht
  have h7 : score e k x r + score e (k+1) y s - score e k (x+y) t + 2*y*t ≤
      Joint.H₂ (x*r) (y*s)*log 2 +
      (2+8/((k:ℝ)+1) - (price e (k+1)-price e k))*(y*s) + 4*y*h s := by
    unfold score
    rw [he,Joint.H₂,Nat.cast_add,Nat.cast_one]
    unfold h at *
    linarith only [h1]
  linarith only [h2,h3,h4,h5,h6,h7]

end PowerFEI

namespace PowerFEI
open Classical

lemma price_step {e : ℝ} (he : 0 ≤ e) (hb : e ≤ 2) (k : ℕ) (hk : 0 < k) :
    price e (k+1) + ((k:ℝ)+1)*(2+8/((k:ℝ)+1)+e) + 1 ≤
      ((k:ℝ)+1)*(price e (k+1)-price e k) := by
  have hs := Profile.log_step (x:=k) (by exact_mod_cast hk)
  have hn := mul_le_mul_of_nonneg_left hs (mul_nonneg
    (show 0 ≤ 2+e by linarith) (Nat.cast_nonneg (α:=ℝ) k))
  unfold price
  rw [Nat.cast_add,Nat.cast_one,mul_add ((k:ℝ)+1) _ e,
    mul_add ((k:ℝ)+1) 2 _,mul_div_cancel₀ _ (by positivity)]
  linarith only [hn,hb]

def adjust (e : ℝ) (k : ℕ) (y : ℝ) :=
  (4-e) * q e k y + (q e k y * log y - q e k y)/k

lemma high {e : ℝ} (he : 0 ≤ e) (hb : e ≤ 2) (k : ℕ) (hk : 0 < k) {y : ℝ} (hy : 0 ≤ y) :
    let s := tiltWeight e (k+1) y
    (2+8/((k:ℝ)+1) - (price e (k+1)-price e k))*(y*s) + 4*y*h s ≤ adjust e (k+1) y := by
  intro s
  have hs : 0 < s := weight_pos _ _ _
  have hp : 0 < (k:ℝ)+1 := by positivity
  have h1 := mul_le_mul_of_nonneg_right (price_step he hb k hk) (mul_nonneg hy hs.le)
  have h2 : 4*((k:ℝ)+1)*log s = -log y - price e (k+1) - 4*((k:ℝ)+1) := by
    unfold s tiltWeight
    rw [log_exp,Nat.cast_add,Nat.cast_one,mul_sub,mul_div_cancel₀ _ (by positivity)]
    ring
  change _ ≤ (4-e)*(y*s) + ((y*s)*log y - y*s)/((k+1:ℕ):ℝ)
  rw [h_log,Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [add_mul ((4-e)*(y*s)),div_mul_cancel₀ _ hp.ne']
  linarith only [h1,congrArg (fun z : ℝ => z*(y*s)) h2]

lemma singleton {e : ℝ} (hb : e ≤ 2) (a : ℝ) (habs : |a| ≤ 1) :
    value e 1 (a^2) ≤ Joint.H₂ 1 (q e 1 (a^2))*log 2 + adjust e 1 (a^2) + 3*|a| := by
  let r := tiltWeight e 1 (a^2)
  let v := q e 1 (a^2)
  have hv : 0 ≤ v := q_nonneg _ _ (sq_nonneg _)
  have hr : 0 < r := weight_pos _ _ _
  have hv' : v = a^2 * r := rfl
  have hh : h v ≤ Joint.H₂ 1 v * log 2 := by
    have ht := h_tangent (add_nonneg zero_le_one hv) zero_lt_one
    rw [log_one,mul_zero] at ht
    have hh1 : h 1 = 0 := by simp [h_log]
    rw [Joint.H₂]
    unfold h at *
    linarith only [hv,ht,hh1]
  by_cases hz : a = 0
  · simp [hz,value,adjust,q,Joint.H₂,bits]
  have ha := abs_pos.mpr hz
  have hlog : log r = -log |a| / 2 := by
    unfold r tiltWeight
    rw [log_exp,price,Real.log_pow,Real.log_abs]
    norm_num
    ring
  have hprod : |a| *r^2 = 1 := by
    apply Real.log_injOn_pos (show 0 < |a| * r^2 from mul_pos ha (sq_pos_of_pos hr)) (show (0:ℝ) < 1 by norm_num)
    rw [Real.log_mul ha.ne' (by positivity),Real.log_pow,hlog,log_one];norm_num; ring
  have hv2 : v*r = |a| := by
    rw [hv',← sq_abs a]
    linear_combination |a| * hprod
  have hu := Real.log_le_sub_one_of_pos hr
  have h0 : 0 ≤ log r := by
    rw [hlog]; linarith [Real.log_nonpos ha.le habs]
  have h3 : v*(1+e+log r) ≤ 3*|a| := by
    rw [← hv2]
    linarith only [mul_le_mul_of_nonneg_left (show 1+e+log r ≤ 3*r by linarith) hv]
  have hx : h v = -(v * (log (a^2)+log r)) := by
    rw [h_log,show log v = _ from Real.log_mul (sq_pos_of_ne_zero hz).ne' hr.ne']
  change 4*((1:ℕ):ℝ)*v ≤ Joint.H₂ 1 v*log 2 + ((4-e)*v + (v*log (a^2)-v)/((1:ℕ):ℝ)) + 3*|a|
  rw [Nat.cast_one,div_one]
  linarith only [hh,hx,h3]

def Q (f : Sign n) (e : ℝ) (S : Freq n) :=
  if S = ∅ then 1 else q e S.card (fourier f S ^ 2)
def Phi (f : Sign n) (e : ℝ) := ∑ S, value e S.card (fourier f S ^ 2)
def U (f : Sign n) (e : ℝ) := ∑ S, S.card * q e S.card (fourier f S ^ 2)
lemma phi_eq (f : Sign n) (e : ℝ) : Phi f e = 4 * U f e := by
  simp only [Phi,value,U,Finset.mul_sum,mul_assoc]

def correction (f : Sign n) (e : ℝ) (S : Freq n) :=
  adjust e S.card (fourier f S^2) + if S.card = 1 then 3*|fourier f S| else 0

def bill (f : Sign n) (e : ℝ) (i : Fin n) :=
  ∑ S, if i ∈ S then
    Joint.H₂ (Q f e (S.erase i)) (Q f e S) * log 2 + correction f e S else 0

theorem step (f : Sign (n+1)) {e : ℝ} (he : 0 ≤ e) (hb : e ≤ 2) (i) :
    Phi f e - (Phi (branch f i false) e + Phi (branch f i true) e)/2 ≤ bill f e i := by
  unfold Phi bill
  rw [sum_finset_split_coord i, sum_filter_not_mem_eq_map,
    sum_finset_split_coord i (fun S => if i ∈ S then
      Joint.H₂ (Q f e (S.erase i)) (Q f e S) * log 2 + correction f e S else 0),
    sum_filter_not_mem_eq_map,← Finset.sum_add_distrib,Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun T _ => ?_
  have hne := not_mem_map_succAbove i T
  rw [if_neg hne,if_pos (Finset.mem_insert_self _ _),zero_add,Finset.erase_insert hne,
    correction,Q,Q,if_neg (Finset.insert_ne_empty _ _),
    Finset.card_insert_of_notMem hne,Finset.card_map]
  by_cases hz : T = ∅
  · subst T
    simp only [Finset.map_empty,Finset.card_empty,if_true,zero_add,show ∀ y, value e 0 y = 0 by
      intro y;simp [value],add_zero,zero_div,sub_zero]
    rw [← add_assoc]
    apply singleton hb
    exact (tiny f i ∅).trans (inf_bounds f i).2
  have hk := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
  have hv : T.map i.succAboveEmb ≠ ∅ := Finset.nonempty_iff_ne_empty.mp
    ((Finset.nonempty_iff_ne_empty.mpr hz).map)
  rw [if_neg hv,if_neg (show T.card+1 ≠ 1 by omega),add_zero]
  let x := fourier f (T.map i.succAboveEmb)^2
  let y := fourier f (insert i (T.map i.succAboveEmb))^2
  let u := fourier (branch f i false) T ^ 2
  let v := fourier (branch f i true) T ^ 2
  have hm : x+y = (u+v)/2 := by
    unfold x y u v branch
    rw [fourier_map_succAbove,fourier_insert_map_succAbove];ring
  have hg : h (x+y) - (h u+h v)/2 ≤ 2*y := by
    unfold x y u v branch
    rw [fourier_map_succAbove,fourier_insert_map_succAbove]
    simp only [h,← add_mul,← div_mul_eq_mul_div,← sub_mul]
    exact TwoPoint.mix _ _
  have ht := merge e _ hk (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) hm hg
  apply ht.trans
  rw [add_assoc]
  exact add_le_add le_rfl (high he hb _ hk (sq_nonneg _))

end PowerFEI

namespace PowerFEI
open Classical

def skip (f : Sign n) (e : ℝ) (S : Freq n) :=
  if S = ∅ then 0 else q e S.card (fourier f S^2)
def logCost (f : Sign n) (e : ℝ) (S : Freq n) :=
  skip f e S - skip f e S * log (fourier f S ^ 2)

lemma Qpos (f : Sign n) (e : ℝ) (S) : 0 ≤ Q f e S := by
  unfold Q; split
  · norm_num
  exact q_nonneg _ _ (sq_nonneg _)

lemma split_Q (f : Sign n) (e : ℝ) :
    ∑ S, Q f e S = 1 + ∑ S, skip f e S := by
  rw [show (1:ℝ) = ∑ S : Freq n, (if S = ∅ then (1:ℝ) else 0) by simp,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hs : S = ∅ <;> simp [hs,Q,skip]

lemma gibbs_point (f : Sign n) (e : ℝ) {z : ℝ} (hz : 0 < z) (S) :
    h (Q f e S) ≤ - Q f e S * log z + logCost f e S - skip f e S +
      z * (fourier f S ^ 2 * Profile.positive S.card) + (if S = ∅ then z else 0) - Q f e S := by
  by_cases he : S = ∅
  · simpa [he,Q,logCost,skip,Profile.positive,sub_eq_add_neg,add_assoc] using
      h_tangent zero_le_one hz
  have hk := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  simp only [Q,skip,logCost,if_neg he,Profile.positive,if_pos hk,mul_one,add_zero]
  rcases (sq_nonneg (fourier f S)).eq_or_lt with h0|hp
  · simp [← h0,q,h_log]
  have ht := h_tangent (q_nonneg e S.card hp.le) (mul_pos hz hp)
  rw [Real.log_mul hz.ne' hp.ne'] at ht
  linarith only [ht]

lemma gibbs (f : Sign n) (e : ℝ) :
    Joint.work (Q f e)*log 2 ≤ ∑ S, logCost f e S + Profile.variance f := by
  let z := ∑ S, Q f e S
  have hu := Finset.single_le_sum (s:=Finset.univ) (fun S _ => Qpos f e S)
    (Finset.mem_univ (∅ : Freq n))
  have hz : 0 < z := lt_of_lt_of_le (by simp [Q]) hu
  have h1 := mul_le_mul_of_nonneg_right (Joint.han (Q f e) (Qpos f e)) ln2.le
  rw [sub_mul,Finset.sum_mul] at h1
  change _ ≤ (∑ S, h (Q f e S)) - h z at h1
  rw [h_log z] at h1
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun S _ => gibbs_point f e hz S
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_neg_distrib,
      ← Finset.mul_sum,show ∑ S : Freq n, (if S = ∅ then z else 0) = z by simp] at hh
  change (∑ S, h (Q f e S)) ≤ -z * log z + (∑ S, logCost f e S) - (∑ S, skip f e S) +
    z * Profile.variance f + z - z at hh
  have he : z = 1 + ∑ S, skip f e S := split_Q f e
  have hv : Profile.variance f ≤ 1 := by rw [Iso.mass]; linarith [sq_nonneg (fourier f ∅)]
  have h2 : 1 ≤ z := by simpa [z, Q] using hu
  linarith only [hh,h1,he,mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hv)]

def small (f : Sign n) (S : Freq n) := if S.card = 1 then |fourier f S| else 0
lemma little (f : Sign (n+1)) : ∑ S, small f S ≤ totalInfluence f := by
  have he : ∑ S, small f S = ∑ i : Fin (n+1), |fourier f {i}| := by
    have hh (S : Freq (n+1)) :
        small f S = ∑ i : Fin (n+1), if S = {i} then |fourier f S| else 0 := by
      by_cases hz : S.card = 1
      · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hz
        simp [small]
      have hn (i : Fin (n+1)) : S ≠ {i} := by intro hx; simp [hx] at hz
      simp [small,hz,hn]
    simp_rw [hh]
    rw [Finset.sum_comm]
    simp
  rw [he,← sum_influences]
  exact Finset.sum_le_sum fun i _ => by simpa [child,up] using tiny f i ∅

lemma variance_le (f : Sign n) : Profile.variance f ≤ totalInfluence f := by
  unfold Profile.variance Erasure.level totalInfluence
  refine Finset.sum_le_sum fun S _ => ?_
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold Profile.positive; split
  · exact_mod_cast (by assumption : 0 < S.card)
  exact Nat.cast_nonneg _

lemma correction_eq (f : Sign n) (e : ℝ) (S : Freq n) :
    logCost f e S + S.card*correction f e S =
      (4-e)*(S.card*q e S.card (fourier f S ^ 2)) + 3*small f S := by
  by_cases he : S = ∅
  · simp [he,logCost,skip,small,correction]
  have hh := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  have hp : (S.card:ℝ) ≠ 0 := by positivity
  rw [logCost,skip,if_neg he,correction,adjust,small,mul_add,mul_add,mul_div_cancel₀ _ hp]
  split
  next ht => rw [ht,Nat.cast_one];ring
  ring

theorem aggregate (f : Sign (n+1)) (e : ℝ) :
    ∑ i, bill f e i ≤ (4-e)*U f e + 4 * totalInfluence f := by
  have he : ∑ i, bill f e i =
      Joint.work (Q f e) * log 2 + ∑ S, (S.card:ℝ) * correction f e S := by
    unfold bill Joint.work
    rw [Finset.sum_comm,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_mul,
      ← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
  rw [he]
  apply (add_le_add_left (gibbs f e) _).trans
  rw [add_right_comm,← Finset.sum_add_distrib]
  simp_rw [correction_eq]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  unfold U
  linarith only [little f,variance_le f]

theorem moment (f : Sign n) {e : ℝ} (he : 0 < e) (hb : e ≤ 2) :
    e * U f e ≤ 4 * totalInfluence f := by
  induction n with
  | zero =>
    simp [U,totalInfluence,Finset.eq_empty_of_isEmpty]
  | succ n ih =>
    by_contra! hc
    let b := e * U f e - 4 * totalInfluence f
    have hp : 0 < b := sub_pos.mpr hc
    have h1 (i : Fin (n+1)) : 4*b + 16*infAt f i ≤ e * bill f e i := by
      have h2 := mul_le_mul_of_nonneg_left (step f he.le hb i) he.le
      simp only [phi_eq] at h2
      have h3 : totalInfluence f =
          (totalInfluence (branch f i false) + totalInfluence (branch f i true))/2 + infAt f i :=
        totalInfluence_split i f
      unfold b
      linarith only [h2,h3,ih (branch f i false),ih (branch f i true)]
    have h4 := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h1 i
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_succ,←Finset.mul_sum,sum_influences,←Finset.mul_sum] at h4
    have h5 := mul_le_mul_of_nonneg_left (aggregate f e) he.le
    have h6 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hp.le
    have h7 := mul_pos he hp
    unfold b at h4 h6 h7
    linarith only [h4,h5,h6,h7]

end PowerFEI

namespace PowerFEI
open Classical

def information (x : ℝ) := log (1/x)

def weighted (e : ℝ) (k : ℕ) (x z : ℝ) :=
  (k:ℝ)*x * exp ((z - (2+e)*(k*log k))/(4*k))

lemma to_weight (e : ℝ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    weighted e k x (information x) ≤ exp (7/2) * (k*q e k x) := by
  by_cases hz : k = 0
  · simp [hz,weighted]
  have hp : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hz
  unfold weighted information q tiltWeight price
  rw [one_div,log_inv,←mul_assoc (k:ℝ),mul_left_comm (exp _),←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  field_simp
  linarith

theorem exponential (f : Sign n) {e : ℝ} (he : 0 < e) (hb : e ≤ 2) :
    e * ∑ S, weighted e S.card (fourier f S ^ 2) (information (fourier f S ^ 2)) ≤
      4 * exp (7/2) * totalInfluence f := by
  have h1 := Finset.sum_le_sum (s:=Finset.univ)
    (fun S _ => to_weight e S.card (sq_nonneg (fourier f S)))
  rw [←Finset.mul_sum] at h1
  have h2 := mul_le_mul_of_nonneg_left (moment f he hb) (exp_pos (7/2)).le
  unfold U at h2
  linarith only [h2,mul_le_mul_of_nonneg_left h1 he.le]

lemma power_id (k : ℕ) (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    weighted 2 k x (information x) = x ^ ((1:ℝ) - 1/(4*k)) := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hlo : (1:ℝ) ≤ k := by exact_mod_cast hk
  rcases hx.eq_or_lt with hz|hx
  · have he : (1:ℝ) - 1/(4*k) ≠ 0 := by
      have hh := (div_lt_iff₀ (by positivity : (0:ℝ) < 4*k)).mpr
        (show (1:ℝ) < 1*(4*k) by linarith)
      linarith
    rw [← hz, Real.zero_rpow he];simp [weighted]
  unfold weighted information
  rw [one_div x,Real.log_inv,Real.rpow_def_of_pos hx,
      ← Real.exp_log (mul_pos hp hx),← Real.exp_add,Real.log_mul hp.ne' hx.ne']
  congr 1
  field_simp
  ring

theorem powers (f : Sign n) :
    ∑ S ∈ Finset.univ.filter (fun S : Freq n => S ≠ ∅),
      (fourier f S ^ 2) ^ ((1:ℝ) - 1/(4*S.card)) ≤ 2 * exp (7/2) * totalInfluence f := by
  have h1 := exponential f (e:=2) (by norm_num) le_rfl
  have ht (S : Freq n) :
      (if S ≠ ∅ then (fourier f S ^ 2) ^ ((1:ℝ)-1/(4*S.card)) else 0) =
        weighted 2 S.card (fourier f S ^ 2) (information (fourier f S ^ 2)) := by
    by_cases hz : S = ∅
    · simp [hz,weighted]
    rw [if_pos hz]
    exact (power_id _ (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)) (sq_nonneg _)).symm
  rw [Finset.sum_filter]
  simp_rw [ht]
  linarith only [h1]

def levelMass (f : Sign n) (k : ℕ) :=
    ∑ T ∈ Finset.univ.filter (fun T : Freq n => T.card = k), fourier f T ^ 2

def conditional (f : Sign n) (S : Freq n) := log (levelMass f S.card / fourier f S^2)

lemma conditional_le (f : Sign n) (S : Freq n) :
    conditional f S ≤ information (fourier f S ^ 2) := by
  unfold conditional information
  rcases (sq_nonneg (fourier f S)).eq_or_lt with hz|hp
  · simp [← hz]
  have hu : levelMass f S.card ≤ 1 := by
    rw [← parseval _ f]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hl : fourier f S ^ 2 ≤ levelMass f S.card :=
    Finset.single_le_sum (f:=fun T => fourier f T ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
  exact log_le_log (div_pos (hp.trans_le hl) hp) (div_le_div_of_nonneg_right hu hp.le)

theorem within (f : Sign n) {e : ℝ} (he : 0 < e) (hb : e ≤ 2) :
    e * ∑ S, weighted e S.card (fourier f S ^ 2) (conditional f S) ≤
      4 * exp (7/2) * totalInfluence f := by
  apply le_trans _ (exponential f he hb)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => ?_) he.le
  unfold weighted
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (sub_le_sub (conditional_le f S) le_rfl) (by positivity))

end PowerFEI

end FKPower
end


noncomputable section
namespace FKPower.Edge
open OMA.S_wpc_entropy_influence_conjecture
open Real Mark Classical PowerFEI
variable {n : ℕ}

def w (a : ℝ) := if a = 0 then 0 else exp (log |a| / 4)
def tax (a : ℝ) := -(q 0 1 (a^2) * log (a^2))
def R (k : ℕ) := exp (-(log k/8))
def G (k : ℕ) := (k:ℝ)*R k
def change (k : ℕ) := G k - G (k-1)
def slack (k : ℕ) := G k - k * change k

lemma wn (a : ℝ) : 0 ≤ w a := by unfold w;split <;> positivity

lemma weight_pow (a : ℝ) : w a ^ 8 = a^2 := by
  by_cases hz : a = 0
  · simp [hz,w]
  rw [w,if_neg hz,← Real.exp_nat_mul,← Real.exp_log (sq_pos_of_ne_zero hz),Real.log_pow,log_abs]
  congr 1;push_cast;ring

lemma cost (a δ : ℝ) (ha : |a| ≤ δ) (hd : δ ≤ 1) :
    tax a ≤ 8*w a*(δ - a^2) := by
  by_cases hz : a = 0
  · simp [hz,tax,w,q]
  have hp := abs_pos.mpr hz
  have ht : 0 < w a := by rw [w,if_neg hz]; exact exp_pos _
  have hl : log (w a) = log |a| / 4 := by rw [w,if_neg hz,log_exp]
  have hw : |a| ≤ w a := by
    apply (log_le_log_iff hp ht).mp
    linarith [log_nonpos hp.le (ha.trans hd)]
  have hv : q 0 1 (a^2) = |a| * w a ^ 2 := by
    apply Real.log_injOn_pos (show 0 < q 0 1 (a^2) from mul_pos (sq_pos_of_ne_zero hz) (weight_pos _ _ _))
      (mul_pos hp (sq_pos_of_pos ht))
    rw [q,log_mul (sq_pos_of_ne_zero hz).ne' (weight_pos _ _ _).ne',
      log_mul hp.ne' (sq_pos_of_pos ht).ne',Real.log_pow,Real.log_pow,hl,
      tiltWeight,log_exp,price,Real.log_pow,log_abs]
    norm_num
    ring
  have h0 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [log_inv] at h0
  have h1 := mul_le_mul_of_nonneg_right h0 ht.le
  rw [sub_mul,inv_mul_cancel₀ ht.ne'] at h1
  have h2 : -(log (w a))*w a ≤ 1-|a| := by linarith
  have h3 : log (a^2) = 8*log (w a) := by
    rw [Real.log_pow,hl,log_abs];norm_num;ring
  rw [tax,hv,h3]
  have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hp.le ht.le)
  have h5 := mul_le_mul_of_nonneg_right ha ht.le
  rw [← sq_abs a]
  linarith only [h4,h5]

lemma weight_sum (f : Sign n) (S : Freq n) :
    ∑ i ∈ S, w (fourier f {i}) ≤ 2 * G S.card := by
  by_cases he : S = ∅
  · simp [he,G]
  have hk := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  have hp : (0:ℝ) < S.card := by exact_mod_cast hk
  let r := R S.card
  have hr : 0 < r := exp_pos _
  have hpow : (S.card:ℝ) * r^8 = 1 := by
    apply Real.log_injOn_pos (mul_pos hp (pow_pos hr 8)) (show (0:ℝ) < 1 from zero_lt_one)
    rw [log_mul hp.ne' (by positivity), Real.log_pow, log_one]
    unfold r R
    rw [log_exp];push_cast;ring
  have hpt (a : ℝ) : w a*r^7 ≤ r^8+a^2 := by
    rcases le_total (w a) r with h|h
    · have hh := mul_le_mul_of_nonneg_right h (pow_nonneg hr.le 7)
      linarith only [hh,sq_nonneg a]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h 7) (wn a)
    rw [← weight_pow a]
    linarith only [hh,pow_nonneg hr.le 8]
  have hsum := Finset.sum_le_sum (s:=S) fun i _ => hpt (fourier f {i})
  rw [←Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hpow] at hsum
  have h1 : ∑ i ∈ S, fourier f {i} ^ 2 ≤ 1 := by
    let σ : Fin n → Freq n := fun i => {i}
    have hinj : Function.Injective σ := by intro i j h; simpa [σ] using h
    have hi := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun T => fourier f T ^ 2)
      (Finset.subset_univ (S.image σ)) (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_image hinj.injOn,parseval] at hi
    exact hi
  change _ ≤ 2*((S.card:ℝ)*r)
  apply (mul_le_mul_iff_left₀ (pow_pos hr 7)).mp
  linarith only [h1,hpow,hsum]

lemma reserve (k : ℕ) (hk : 2 ≤ k) : G k ≤ 16 * slack k := by
  have hp : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp' : 0 < (k:ℝ) := by linarith
  have hm : 0 < (k:ℝ)-1 := by linarith
  have hm' : ((k-1:ℕ):ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  let t := (log k - log ((k:ℝ)-1))/8
  have hlog := Real.log_le_sub_one_of_pos (div_pos hm hp')
  rw [Real.log_div hm.ne' hp'.ne'] at hlog
  have h0 := mul_le_mul_of_nonneg_right hlog hp'.le
  rw [sub_mul ((k-1:ℝ)/k),div_mul_cancel₀ _ hp'.ne'] at h0
  have h1 : 1 ≤ 8*k*t := by unfold t;linarith only [h0]
  have h2 : 0 ≤ t := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ 8*k*t) (by positivity)
  have h3 : 1 ≤ 16*((k:ℝ)-1)*(exp t - 1) := by
    linarith only [h1,mul_le_mul_of_nonneg_right hp h2,
      mul_le_mul_of_nonneg_left (add_one_le_exp t) hm.le]
  have hid : R (k-1) = R k*exp t := by
    unfold R t
    rw [hm',← exp_add];congr 1;ring
  rw [slack,change,G,G,hm',hid]
  linarith only [mul_le_mul_of_nonneg_left h3 (mul_pos hp' (show 0 < R k from exp_pos _)).le]

end FKPower.Edge
end

noncomputable section
namespace FKPower.Edge
open OMA.S_wpc_entropy_influence_conjecture
open Real Mark Classical PowerFEI
variable {n : ℕ}

open Erasure

def charge (f : Sign n) (i : Fin n) (S : Freq n) :=
  if i ∈ S ∧ S.card ≠ 1 then 8*w (fourier f {i}) * fourier f S ^ 2 else 0

lemma charge_i (f : Sign (n+1)) (i : Fin (n+1)) :
    tax (fourier f {i}) ≤ ∑ S, charge f i S := by
  have hd : |fourier f {i}| ≤ infAt f i := by simpa [child,up] using tiny f i ∅
  apply (cost _ _ hd (inf_bounds f i).2).trans
  have hi : infAt f i = ∑ S, if i ∈ S then fourier f S ^ 2 else 0 := by
    rw [sum_finset_split_coord i]
    apply Finset.sum_congr rfl
    intro S hs
    have h := (Finset.mem_filter.mp hs).2
    simp [h]
  rw [hi,show fourier f {i}^2 = ∑ S : Freq (n+1),
      if S = {i} then fourier f S^2 else 0 by simp,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply le_of_eq
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : S.card = 1
  · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp h
    simp [charge,eq_comm]
  have ha : S ≠ {i} := by intro e; simp [e] at h
  by_cases h' : i ∈ S <;> simp [charge,ha,h,h']

lemma charge_S (f : Sign n) (S : Freq n) :
    ∑ i, charge f i S ≤ 256*(fourier f S ^ 2 * slack S.card) := by
  by_cases h1 : S.card = 1
  · simp [charge,h1,slack,change,G]
  by_cases h0 : S.card = 0
  · have hz := Finset.card_eq_zero.mp h0
    simp [hz,charge,slack,G]
  have hs := reserve S.card (by omega)
  simp only [charge,h1,ne_eq,not_false_eq_true,and_true,Finset.sum_ite_mem,Finset.univ_inter,
    ← Finset.sum_mul,← Finset.mul_sum]
  have hl : ∑ i ∈ S, w (fourier f {i}) ≤ 32 * slack S.card := by linarith only [hs,weight_sum f S]
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (fourier f S))]

lemma cover (f : Sign (n+1)) :
    ∑ i, tax (fourier f {i}) ≤ 256 * level f slack := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => charge_i f i
  rw [Finset.sum_comm] at hh
  unfold level; rw [Finset.mul_sum]
  exact hh.trans (Finset.sum_le_sum fun S _ => charge_S f S)


def inc (v : ℕ → ℝ) (k : ℕ) := v k - v (k-1)
def incident (f : Sign n) (i : Fin n) (v : ℕ → ℝ) :=
  ∑ S, if i ∈ S then fourier f S ^ 2 * v S.card else 0

lemma incident_sum (f : Sign n) (v : ℕ → ℝ) :
    ∑ i, incident f i v = level f (fun k => k * v k) := by
  unfold incident level
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]; ring

lemma children (f : Sign (n+1)) (i : Fin (n+1)) (v : ℕ → ℝ) :
    level f v - (level (branch f i false) v + level (branch f i true) v)/2 =
      incident f i (inc v) := by
  unfold level branch incident
  rw [sum_finset_split_coord i,sum_filter_not_mem_eq_map,
    sum_finset_split_coord i (fun S => if i ∈ S then fourier f S ^ 2 * inc v S.card else 0),
    sum_filter_not_mem_eq_map]
  rw [← Finset.sum_add_distrib, Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [if_neg (not_mem_map_succAbove i T),if_pos (Finset.mem_insert_self _ _),
    Finset.card_insert_of_notMem (not_mem_map_succAbove i T),Finset.card_map,
    fourier_map_succAbove,fourier_insert_map_succAbove,inc,Nat.add_sub_cancel]
  ring


end FKPower.Edge
end

noncomputable section
namespace FKPower.Edge
open OMA.S_wpc_entropy_influence_conjecture
open Real Mark Classical PowerFEI
variable {n : ℕ}

def fee (f : Sign n) (e : ℝ) (S : Freq n) :=
  if S.card = 1 then value e 1 (fourier f S^2) else adjust e S.card (fourier f S^2)

def chargeBill (f : Sign n) (e : ℝ) (i : Fin n) :=
  ∑ S, if i ∈ S then
    Joint.H₂ (skip f e (S.erase i)) (skip f e S) * log 2 + fee f e S else 0

theorem stepEdge (f : Sign (n+1)) {e : ℝ} (he : 0 ≤ e) (hb : e ≤ 2) (i) :
    Phi f e - (Phi (branch f i false) e + Phi (branch f i true) e)/2 ≤ chargeBill f e i := by
  unfold Phi chargeBill
  rw [sum_finset_split_coord i, sum_filter_not_mem_eq_map,
    sum_finset_split_coord i (fun S => if i ∈ S then
      Joint.H₂ (skip f e (S.erase i)) (skip f e S) * log 2 + fee f e S else 0),
    sum_filter_not_mem_eq_map,← Finset.sum_add_distrib,Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun T _ => ?_
  have hne := not_mem_map_succAbove i T
  rw [if_neg hne,if_pos (Finset.mem_insert_self _ _),zero_add,Finset.erase_insert hne,
    fee,skip,skip,if_neg (Finset.insert_ne_empty _ _),
    Finset.card_insert_of_notMem hne,Finset.card_map]
  by_cases hz : T = ∅
  · subst T
    simp only [Finset.map_empty,Finset.card_empty,if_true,zero_add,show ∀ y, value e 0 y = 0 by
      intro y;simp [value],add_zero,zero_div,sub_zero]
    simp [Joint.H₂,bits]
  have hk := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
  have hv : T.map i.succAboveEmb ≠ ∅ := Finset.nonempty_iff_ne_empty.mp
    ((Finset.nonempty_iff_ne_empty.mpr hz).map)
  rw [if_neg hv,if_neg (show T.card+1 ≠ 1 by omega)]
  let x := fourier f (T.map i.succAboveEmb)^2
  let y := fourier f (insert i (T.map i.succAboveEmb))^2
  let u := fourier (branch f i false) T ^ 2
  let v := fourier (branch f i true) T ^ 2
  have hm : x+y = (u+v)/2 := by
    unfold x y u v branch
    rw [fourier_map_succAbove,fourier_insert_map_succAbove];ring
  have hg : h (x+y) - (h u+h v)/2 ≤ 2*y := by
    unfold x y u v branch
    rw [fourier_map_succAbove,fourier_insert_map_succAbove]
    simp only [h,← add_mul,← div_mul_eq_mul_div,← sub_mul]
    exact TwoPoint.mix _ _
  have ht := merge e _ hk (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) hm hg
  apply ht.trans
  rw [add_assoc]
  exact add_le_add le_rfl (high he hb _ hk (sq_nonneg _))


lemma nonneg (f : Sign n) (S : Freq n) : 0 ≤ skip f 0 S := by
  unfold skip;split
  · exact le_rfl
  exact q_nonneg _ _ (sq_nonneg _)

lemma gibbsZero (f : Sign n) :
    Joint.work (skip f 0)*log 2 ≤ ∑ S, -(skip f 0 S * log (fourier f S ^ 2)) := by
  let z := ∑ S, skip f 0 S
  have hz : 0 ≤ z := Finset.sum_nonneg fun S _ => nonneg f S
  have h1 := mul_le_mul_of_nonneg_right (Joint.han (skip f 0) (nonneg f)) ln2.le
  rw [sub_mul,Finset.sum_mul] at h1
  change _ ≤ (∑ S, h (skip f 0 S)) - h z at h1
  have hp (S : Freq n) : h (skip f 0 S) ≤ -(skip f 0 S * log z) +
      -(skip f 0 S * log (fourier f S^2)) + z * (fourier f S^2) - skip f 0 S := by
    have hu : skip f 0 S ≤ z := Finset.single_le_sum (fun T _ => nonneg f T) (Finset.mem_univ _)
    rcases hz.eq_or_lt with he|he
    · simp [show skip f 0 S = 0 by linarith [nonneg f S],← he,h_log]
    by_cases hs : S = ∅
    · simp only [hs,skip,if_true,h_log,zero_mul,neg_zero,zero_add,sub_zero]
      exact mul_nonneg hz (sq_nonneg _)
    rcases (sq_nonneg (fourier f S)).eq_or_lt with h0|h0
    · simp [skip,hs,← h0,q,h_log]
    have ht := h_tangent (nonneg f S) (mul_pos he h0)
    rw [log_mul he.ne' h0.ne'] at ht
    linarith only [ht]
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun S _ => hp S
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      Finset.sum_neg_distrib,← Finset.sum_mul,← Finset.mul_sum,parseval] at hh
  rw [h_log z] at h1
  unfold z at h1 hh
  linarith only [h1,hh]

def singleTax (f : Sign n) (S : Freq n) := if S.card = 1 then tax (fourier f S) else 0

lemma fee_sum (f : Sign n) (S : Freq n) :
    -(skip f 0 S * log (fourier f S^2)) + S.card*fee f 0 S ≤
      value 0 S.card (fourier f S^2) + singleTax f S := by
  by_cases he : S = ∅
  · simp [he,skip,fee,singleTax,value]
  have hh := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  have hp : (S.card:ℝ) ≠ 0 := by positivity
  rw [skip,if_neg he,fee,singleTax]
  by_cases h1 : S.card = 1
  · rw [if_pos h1,if_pos h1,h1,Nat.cast_one,tax]
    exact le_of_eq (by ring)
  rw [if_neg h1,if_neg h1,adjust,value,mul_add,mul_div_cancel₀ _ hp]
  linarith only [q_nonneg 0 S.card (sq_nonneg (fourier f S))]

lemma aggregateEdge (f : Sign (n+1)) :
    ∑ i, chargeBill f 0 i ≤ Phi f 0 + ∑ i, tax (fourier f {i}) := by
  have he : ∑ i, chargeBill f 0 i =
      Joint.work (skip f 0) * log 2 + ∑ S, (S.card:ℝ) * fee f 0 S := by
    unfold chargeBill Joint.work
    rw [Finset.sum_comm,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_mul,
      ← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
  have ht : ∑ S, singleTax f S = ∑ i : Fin (n+1), tax (fourier f {i}) := by
    have hh (S : Freq (n+1)) :
        singleTax f S = ∑ i : Fin (n+1), if S = {i} then tax (fourier f S) else 0 := by
      by_cases hz : S.card = 1
      · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hz
        simp [singleTax]
      have hn (i : Fin (n+1)) : S ≠ {i} := by intro hx; simp [hx] at hz
      simp [singleTax,hz,hn]
    simp_rw [hh]
    rw [Finset.sum_comm]
    simp
  rw [he,← ht]
  apply (add_le_add_left (gibbsZero f) _).trans
  unfold Phi
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun S _ => fee_sum f S

end FKPower.Edge
end

noncomputable section
namespace FKPower.Edge
open OMA.S_wpc_entropy_influence_conjecture
open Real Mark Classical PowerFEI
variable {n : ℕ}

open Erasure

lemma oneAtom (a : ℝ) (ha : |a| ≤ 1) : q 0 1 (a^2) ≤ |a| := by
  by_cases hz : a = 0
  · simp [hz,q]
  have hp := abs_pos.mpr hz
  have hq : 0 < q 0 1 (a^2) := mul_pos (sq_pos_of_ne_zero hz) (weight_pos _ _ _)
  apply (log_le_log_iff hq hp).mp
  have hh := log_nonpos hp.le ha
  rw [log_abs] at hh
  rw [q,log_mul (sq_pos_of_ne_zero hz).ne' (weight_pos _ _ _).ne',
    tiltWeight,log_exp,price,Real.log_pow,log_abs]
  norm_num
  linarith

lemma one (f : Sign (0+1)) : Phi f 0 + 256 * level f G ≤ 260 * totalInfluence f := by
  have hh (S : Freq (0+1)) :
      value 0 S.card (fourier f S^2) + 256*(fourier f S^2 * G S.card) ≤
      4*small f S + 256*(S.card * fourier f S^2) := by
    have hs := Finset.card_le_univ S
    rw [Fintype.card_fin] at hs
    by_cases hz : S.card = 0
    · simp [hz,G,value,small]
    have h1 : S.card = 1 := by omega
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h1
    have hi : |fourier f {i}| ≤ 1 := by simpa [child,up] using (tiny f i ∅).trans (inf_bounds f i).2
    simp only [small,Finset.card_singleton,if_true,value,G,R,Nat.cast_one,log_one,
      zero_div,neg_zero,exp_zero,mul_one,one_mul]
    linarith only [oneAtom _ hi]
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun S _ => hh S
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    ←Finset.mul_sum] at hs
  change Phi f 0 + 256 * level f G ≤ 4 * (∑ S, small f S) + 256 * totalInfluence f at hs
  linarith only [hs,little f]

lemma slackSum (f : Sign n) :
    level f slack = level f G - ∑ i, incident f i (inc G) := by
  rw [incident_sum]
  unfold level slack change inc
  simp_rw [mul_sub,Finset.sum_sub_distrib]

/-- The reserve eliminates the extra epsilon in the information threshold. -/
theorem main (f : Sign n) : Phi f 0 + 256 * level f G ≤ 260 * totalInfluence f := by
  induction n with
  | zero =>
    simp [Phi,level,totalInfluence,Finset.eq_empty_of_isEmpty,value,G]
  | succ n ih =>
    by_cases hn : n = 0
    · subst n;exact one f
    by_contra! hc
    let d := Phi f 0 + 256 * level f G - 260*totalInfluence f
    have hd : 0 < d := sub_pos.mpr hc
    have h1 (i : Fin (n+1)) :
        d + 260*infAt f i ≤ chargeBill f 0 i + 256*incident f i (inc G) := by
      have h3 : totalInfluence f =
          (totalInfluence (branch f i false) + totalInfluence (branch f i true))/2 + infAt f i :=
        totalInfluence_split i f
      unfold d
      linarith only [h3,ih (branch f i false),ih (branch f i true),children f i G,
        stepEdge f (e:=0) le_rfl (by norm_num) i]
    have h2 := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h1 i
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,←Finset.mul_sum,sum_influences,←Finset.mul_sum] at h2
    have h3 := mul_pos (show (0:ℝ) < n by exact_mod_cast Nat.pos_of_ne_zero hn) hd
    unfold d at h2 h3
    linarith only [h2,h3,aggregateEdge f,cover f,slackSum f]

theorem noLoss (f : Sign n) :
    (∑ S, weighted 0 S.card (fourier f S ^ 2) (information (fourier f S ^ 2))) ≤
      65 * exp (7/2) * totalInfluence f := by
  have h1 := Finset.sum_le_sum (s:=Finset.univ)
    (fun S _ => to_weight 0 S.card (sq_nonneg (fourier f S)))
  rw [←Finset.mul_sum] at h1
  have h2 : 0 ≤ level f G := Finset.sum_nonneg fun S _ => by unfold G R; positivity
  have h3 := main f
  rw [phi_eq] at h3
  have hu : U f 0 ≤ 65*totalInfluence f := by linarith only [h2,h3]
  apply h1.trans
  unfold U at hu
  linarith only [mul_le_mul_of_nonneg_left hu (exp_pos (7/2)).le]

theorem withinZero (f : Sign n) :
    (∑ S, weighted 0 S.card (fourier f S ^ 2) (conditional f S)) ≤
      65 * exp (7/2) * totalInfluence f := by
  apply le_trans _ (noLoss f)
  refine Finset.sum_le_sum fun S _ => ?_
  unfold weighted
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (sub_le_sub (conditional_le f S) le_rfl) (by positivity))

end FKPower.Edge
end

noncomputable section
namespace FKPower.Edge
open OMA.S_wpc_entropy_influence_conjecture
open Real Mark Classical PowerFEI
variable {n : ℕ}

def limit (k : ℝ) := 2 * (k * log k) + 4 * (k * log (1 + log k))
def tailTerm (f : Sign n) (S : Freq n) :=
  fourier f S^2 * if limit S.card ≤ conditional f S then conditional f S else 0

lemma point (f : Sign n) (S : Freq n) :
    tailTerm f S ≤ 6 * weighted 0 S.card (fourier f S ^ 2) (conditional f S) := by
  by_cases hh : S = ∅
  · have ht : conditional f ∅ = 0 := by
      have h0 : Finset.univ.filter (fun T : Freq n => T.card = 0) = {∅} := by
        ext T; simp
      rw [conditional,levelMass,Finset.card_empty,h0,Finset.sum_singleton]
      by_cases h : fourier f ∅ = 0
      · simp [h]
      rw [div_self (pow_ne_zero 2 h),log_one]
    simp [hh,ht,tailTerm,weighted]
  let k : ℝ := S.card
  let z := conditional f S
  have hk : 1 ≤ k := by
    unfold k;exact_mod_cast (show 1 ≤ S.card from Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hh))
  have hp : 0 < k := by linarith
  unfold tailTerm weighted
  split
  next hz =>
    let t := (z - 2*(k*log k))/(4*k)
    have ht : log (1 + log k) ≤ t := by
      apply (le_div_iff₀ (by positivity : (0:ℝ) < 4*k)).mpr
      change limit k ≤ z at hz
      unfold limit at hz;linarith only [hz]
    have h1 : 1 + log k ≤ exp t := (Real.log_le_iff_le_exp
      (add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg hk))).mp ht
    have h2 : 2*log k + 4*t ≤ 6*exp t := by linarith only [h1,add_one_le_exp t]
    have h3 : z = k*(2*log k+4*t) := by unfold t;field_simp;ring
    have h4 : z ≤ 6*k*exp t := by
      linarith only [h3,mul_le_mul_of_nonneg_left h2 hp.le]
    rw [add_zero]
    apply (mul_le_mul_of_nonneg_left h4 (sq_nonneg (fourier f S))).trans
    unfold t k z
    exact le_of_eq (by ring)
  next => rw [mul_zero];positivity

theorem tailSharp (f : Sign n) :
    ∑ S, tailTerm f S ≤ 390*exp (7/2)*totalInfluence f := by
  have ht := Finset.sum_le_sum (s:=Finset.univ) fun S _ => point f S
  rw [← Finset.mul_sum] at ht
  linarith only [ht,withinZero f]

end FKPower.Edge
end

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R1_H2_R3.H1 := by
  intro n f
  exact FKPower.Edge.tailSharp f
