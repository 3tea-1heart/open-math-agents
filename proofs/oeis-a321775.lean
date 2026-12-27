import OMAStatements.S_oeis_a321775

namespace OMA.S_oeis_a321775

open PowerSeries Finset




section generic

variable {k n : ℕ}

/-- The multiplicity of the value at position i. -/
def mult (c : Fin k → Fin (n + 1)) (i : Fin k) : ℕ := (univ.filter (fun j => c j = c i)).card

/-- Distinct values occur with distinct multiplicities. -/
def DM (c : Fin k → Fin (n + 1)) : Prop := ∀ i j, c i ≠ c j → mult c i ≠ mult c j

instance (c : Fin k → Fin (n + 1)) : Decidable (DM c) := by unfold DM mult; infer_instance

lemma mult_pos (c : Fin k → Fin (n + 1)) (i : Fin k) : 0 < mult c i :=
  Finset.card_pos.mpr ⟨i, by simp⟩

lemma mult_le (c : Fin k → Fin (n + 1)) (i : Fin k) : mult c i ≤ k := by
  simpa [mult] using card_filter_le univ (fun j => c j = c i)

/-- The multiplicities of the distinct values sum to k. -/
lemma sum_mult_image (c : Fin k → Fin (n + 1)) (h : DM c) : ∑ s ∈ univ.image (mult c), s = k := by
  let f := fun v => (univ.filter (fun i => c i = v)).card
  change ∑ s ∈ univ.image (f ∘ c), s = k
  rw [← image_image, sum_image]
  · simpa [f] using (card_eq_sum_card_image (s := univ) (f := c)).symm
  · rintro _ ha _ hb e
    obtain ⟨i, -, rfl⟩ := mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := mem_image.mp hb
    exact by_contra fun hne => h i j hne e

lemma mult_comp {r : ℕ} (m : Fin r → ℕ) (β : Fin k → Fin r) (v : Fin r → Fin (n + 1))
    (hβ : ∀ j, (univ.filter (fun i => β i = j)).card = m j) (hv : Function.Injective v)
    (i : Fin k) : mult (v ∘ β) i = m (β i) := by
  simp [mult,hv.eq_iff,hβ]

lemma sum_comp {r : ℕ} (m : Fin r → ℕ) (β : Fin k → Fin r) (v : Fin r → Fin (n + 1))
    (hβ : ∀ j, (univ.filter (fun i => β i = j)).card = m j) :
    ∑ i, ((v ∘ β) i).val = ∑ j, m j * (v j).val := by
  rw [← sum_fiberwise univ β]
  refine sum_congr rfl fun j _ => ?_
  rw [← hβ j, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun i hi => by simp [(mem_filter.mp hi).2]

/-- Compositions with multiplicity set the image of m, counted by fibre maps and value maps. -/
lemma card_D {r : ℕ} (m : Fin r → ℕ) (hm : Function.Injective m) (hpos : ∀ j, 0 < m j) :
    ((univ : Finset (Fin k → Fin (n + 1))).filter (fun c => (∀ i, 0 < (c i).val) ∧
      ∑ i, (c i).val = n ∧ DM c ∧ univ.image (mult c) = univ.image m)).card =
    ((univ : Finset (Fin k → Fin r)).filter
      (fun β => ∀ j, (univ.filter (fun i => β i = j)).card = m j)).card *
    ((univ : Finset (Fin r → Fin (n + 1))).filter (fun v => Function.Injective v ∧
      (∀ j, 0 < (v j).val) ∧ ∑ j, m j * (v j).val = n)).card := by
  have surj (β : Fin k → Fin r) (h : ∀ j, (univ.filter (fun i => β i = j)).card = m j) :
      Function.Surjective β := by
    intro j
    have := hpos j
    rw [← h, card_pos] at this
    simpa [Finset.Nonempty] using this
  rw [← card_product,eq_comm]
  refine Finset.card_bij (fun p _ => p.2 ∘ p.1) ?_ ?_ ?_
  · rintro ⟨β, v⟩ hp
    simp only [mem_product, mem_filter, mem_univ, true_and] at hp ⊢
    obtain ⟨hβ, hvinj, hvpos, hvsum⟩ := hp
    have hmult := mult_comp m β v hβ hvinj
    refine ⟨fun i => hvpos _, by rw [sum_comp m β v hβ]; exact hvsum, ?_, ?_⟩
    · intro i j hne e
      rw [hmult,hmult] at e
      exact hne (congrArg v (hm e))
    · have hb : univ.image β = univ := by ext j; simp [surj β hβ j]
      rw [show mult (v ∘ β) = m ∘ β from funext hmult,← image_image,hb]
  · rintro ⟨β, v⟩ hp ⟨β', v'⟩ hp' heq
    simp only [mem_product, mem_filter, mem_univ, true_and] at hp hp'
    simp only at heq
    have hb : β = β' := by
      funext i
      apply hm
      rw [← mult_comp m β v hp.1 hp.2.1 i, ← mult_comp m β' v' hp'.1 hp'.2.1 i, heq]
    subst hb
    exact Prod.ext rfl ((surj β hp.1).injective_comp_right heq)
  · intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    obtain ⟨hpos', hsum, hdm, himg⟩ := hc
    simp only [Finset.ext_iff, mem_image, mem_univ, true_and] at himg
    choose β hβ using fun i => (himg _).mp ⟨i,rfl⟩
    choose rep hrep using fun j => (himg _).mpr ⟨j,rfl⟩
    let v := c ∘ rep
    have hcv : v ∘ β = c :=
      funext fun i => by_contra fun e => hdm (rep (β i)) i e (by rw [hrep,hβ])
    have hv : Function.Injective v := by
      intro i j e
      apply hm
      rw [← hrep,← hrep]
      change c (rep i) = c (rep j) at e
      unfold mult
      rw [e]
    have hb : ∀ j, (univ.filter (fun i => β i = j)).card = m j := by
      intro j
      have e (i) : β i = j ↔ c i = v j := by
        rw [← hv.eq_iff]
        exact iff_of_eq (congrArg (· = v j) (congrFun hcv i))
      simp_rw [e]
      exact hrep j
    refine ⟨(β,v), ?_, hcv⟩
    simp only [mem_product, mem_filter, mem_univ, true_and]
    exact ⟨hb, hv, fun j => hpos' _, by rw [← sum_comp m β v hb,hcv,hsum]⟩

end generic

/-- Sums of x^(m t) over t >= 1. -/
def P (m : ℕ) : ℚ⟦X⟧ := PowerSeries.mk (fun t => if 0 < t ∧ m ∣ t then 1 else 0)

lemma hP (m : ℕ) (hm : 0 < m) : (1 - X ^ m) * P m = X ^ m := by
  ext t
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_X_pow]
  simp only [P, coeff_mk]
  by_cases h : m ≤ t
  · rw [if_pos h]
    obtain ⟨u, rfl⟩ : ∃ u, t = u + m := ⟨t-m,by omega⟩
    cases u
    · simp [hm]
    · simp [Nat.dvd_add_self_right,show 0 < _ + m by omega]
  · rw [if_neg h,sub_zero,if_neg (by omega : ¬ (t = m)),if_neg]
    exact fun e => h (Nat.le_of_dvd e.1 e.2)

-- For coefficients of degree at most n, truncate each geometric series
-- to the finite alphabet of part sizes. Products still agree to degree n.
noncomputable def term {n : ℕ} (a : ℕ) (i : Fin (n+1)) : ℚ⟦X⟧ :=
  if 0 < i.val then X ^ (a*i.val) else 0

def initial (n : ℕ) (f g : ℚ⟦X⟧) := ∀ j ≤ n, coeff j f = coeff j g

lemma initial.mul {n : ℕ} {f g u v : ℚ⟦X⟧} (h : initial n f g) (k : initial n u v) :
    initial n (f*u) (g*v) := by
  intro j hj
  rw [coeff_mul,coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have := mem_antidiagonal.mp hp
  rw [h _ (by omega),k _ (by omega)]

lemma cut (n a : ℕ) (ha : 0 < a) :
    initial n (P a) (∑ i : Fin (n+1), term a i) := by
  intro j hj
  rw [P,coeff_mk,map_sum]
  split_ifs with h
  · obtain ⟨hp,i,rfl⟩ := h
    have hi : i ≤ n := le_trans (Nat.le_mul_of_pos_left _ ha) hj
    rw [sum_eq_single_of_mem (⟨i,by omega⟩ : Fin (n+1)) (mem_univ _)]
    · have : 0 < i := Nat.pos_of_mul_pos_left hp
      simp [term,this,coeff_X_pow]
    · intro k _ hk
      have hn : a*i ≠ a*k.val := fun e => hk (Fin.ext (Nat.eq_of_mul_eq_mul_left ha e.symm))
      unfold term
      split <;> simp [coeff_X_pow,hn]
  · symm
    apply sum_eq_zero
    intro i _
    unfold term
    split
    · rw [coeff_X_pow,if_neg]
      rintro rfl
      exact h ⟨by positivity,dvd_mul_right _ _⟩
    · simp

lemma tmul {n : ℕ} (a b : ℕ) (i : Fin (n+1)) : term a i * term b i = term (a+b) i := by
  unfold term
  split <;> simp [add_mul,pow_add]

-- Inclusion-exclusion on coincidences of two or three part sizes.
lemma pairs {α : Type} [Fintype α] [DecidableEq α] (u v : α → ℚ⟦X⟧) :
    (∑ i, ∑ j, if i ≠ j then u i * v j else 0) =
    (∑ i, u i)*(∑ j, v j) - ∑ i, u i * v i := by
  rw [sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,← sum_erase_eq_sub (mem_univ i)]
  rw [← sum_filter]
  congr 1
  ext k
  simp [ne_comm]

lemma sum2 {α : Type} [Fintype α] (f : (Fin 2 → α) → ℚ) :
    (∑ v, f v) = ∑ i, ∑ j, f ![i,j] := by
  let e : α × α ≃ (Fin 2 → α) := ⟨fun p => ![p.1,p.2],fun v => (v 0,v 1),
    fun p => by simp,fun v => by ext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp,Fintype.sum_prod_type]
  rfl

lemma card_V1 (n : ℕ) :
    ((((univ : Finset (Fin 1 → Fin (n + 1))).filter (fun v => Function.Injective v ∧
      (∀ j, 0 < (v j).val) ∧ ∑ j, ![5] j * (v j).val = n)).card : ℕ) : ℚ) = coeff n (P 5) := by
  rw [natCast_card_filter,cut n 5 (by decide) n le_rfl,map_sum]
  let e : Fin (n+1) ≃ (Fin 1 → Fin (n+1)) := ⟨fun i _ => i,fun f => f 0,
    fun _ => rfl,fun f => by ext i; fin_cases i; rfl⟩
  rw [← e.sum_comp]
  refine sum_congr rfl fun i _ => ?_
  simp [e,Function.Injective,term,coeff_X_pow,apply_ite (coeff n),eq_comm,ite_and]

lemma card_V2 (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ((((univ : Finset (Fin 2 → Fin (n + 1))).filter (fun v => Function.Injective v ∧
      (∀ j, 0 < (v j).val) ∧ ∑ j, ![a, b] j * (v j).val = n)).card : ℕ) : ℚ) =
    coeff n (P a * P b) - coeff n (P (a + b)) := by
  have h := (cut n a ha).mul (cut n b hb) n le_rfl
  rw [h,cut n (a+b) (by omega) n le_rfl, ← map_sub]
  simp_rw [← tmul]
  rw [← pairs,natCast_card_filter,sum2]
  simp only [map_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [Function.Injective,Fin.forall_fin_succ,Fin.sum_univ_two,term,apply_ite (coeff n),
    ite_mul,mul_ite,← pow_add,coeff_X_pow]
  grind

lemma types : ∀ T ∈ (range 6).powerset, 0 ∉ T → ∑ s ∈ T, s = 5 →
    T = {5} ∨ T = {4, 1} ∨ T = {3, 2} := by
  decide

lemma img5 : (univ.image ![5] : Finset ℕ) = {5} := by decide
lemma img41 : (univ.image ![4, 1] : Finset ℕ) = {4, 1} := by decide
lemma img32 : (univ.image ![3, 2] : Finset ℕ) = {3, 2} := by decide

lemma B5 : ((univ : Finset (Fin 5 → Fin 1)).filter
    (fun β => ∀ j, (univ.filter (fun i => β i = j)).card = ![5] j)).card = 1 := by decide
lemma B41 : ((univ : Finset (Fin 5 → Fin 2)).filter
    (fun β => ∀ j, (univ.filter (fun i => β i = j)).card = ![4, 1] j)).card = 5 := by decide
lemma B32 : ((univ : Finset (Fin 5 → Fin 2)).filter
    (fun β => ∀ j, (univ.filter (fun i => β i = j)).card = ![3, 2] j)).card = 10 := by decide

/-- The compositions with a given multiplicity set. -/
def D (n : ℕ) (T : Finset ℕ) : Finset (Fin 5 → Fin (n + 1)) :=
  (univ : Finset (Fin 5 → Fin (n + 1))).filter (fun c => (∀ i, 0 < (c i).val) ∧
    ∑ i, (c i).val = n ∧ DM c ∧ univ.image (mult c) = T)

lemma a_split (n : ℕ) : a n = (D n {5}).card + (D n {4, 1}).card + (D n {3, 2}).card := by
  let t : Finset (Finset ℕ) := {{5}, {4, 1}, {3, 2}}
  have h : Set.MapsTo (fun c : Fin 5 → Fin (n+1) => univ.image (mult c))
      (↑((univ : Finset (Fin 5 → Fin (n+1))).filter good)) ↑t := by
    intro c hc
    have hdm : DM c := (mem_filter.mp hc).2.2.2
    have ht := types (univ.image (mult c))
      (by
        rw [mem_powerset]
        intro z hz
        obtain ⟨i, -, rfl⟩ := mem_image.mp hz
        exact mem_range.mpr (by have := mult_le c i; omega))
      (by
        intro hz
        obtain ⟨i, -, hi⟩ := mem_image.mp hz
        exact (mult_pos c i).ne' hi)
      (sum_mult_image c hdm)
    simpa only [t,mem_coe,mem_insert,mem_singleton] using ht
  unfold a
  rw [card_eq_sum_card_fiberwise h]
  simp (disch := decide) only [t,sum_insert,sum_singleton,filter_filter,good,D,DM,mult,and_assoc,add_assoc]
  congr!

lemma gf_P : PowerSeries.mk (fun n => (a n : ℚ)) =
    C (-14 : ℚ) * P 5 + C (5 : ℚ) * (P 4 * P 1) + C (10 : ℚ) * (P 3 * P 2) := by
  ext n
  rw [coeff_mk,a_split]
  unfold D
  rw [← img5, ← img41, ← img32]
  rw [card_D ![5] (by decide) (by decide),
    card_D ![4, 1] (by decide) (by decide),
    card_D ![3, 2] (by decide) (by decide),
    B5, B41, B32]
  push_cast
  rw [card_V1, card_V2 4 1 n (by norm_num) (by norm_num), card_V2 3 2 n (by norm_num) (by norm_num)]
  simp only [map_add, coeff_C_mul]
  norm_num
  ring

lemma a_zero : a 0 = 0 := by decide

/-- Barker's g.f. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
    ((1 - X) ^ 2 * (1 + X) * (1 + X ^ 2) * (1 + X + X ^ 2) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) =
      X ^ 5 * (1 + 6 * X + 21 * X ^ 2 + 35 * X ^ 3 + 49 * X ^ 4 + 34 * X ^ 5 + 29 * X ^ 6) := by
  have hA : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) =
      PowerSeries.mk (fun n => (a n : ℚ)) := by
    ext (_|n) <;> simp [a_zero]
  rw [hA,gf_P]
  simp only [map_neg,map_ofNat]
  have mulcongr {a b c d : ℚ⟦X⟧} (h : a = b) (k : c = d) : a*c = b*d := congrArg₂ (· * ·) h k
  have h1 := hP 1 (by decide)
  have h2 := hP 2 (by decide)
  have h3 := hP 3 (by decide)
  have h4 := hP 4 (by decide)
  have h5 := hP 5 (by decide)
  linear_combination
    (-14*(1-X)*(1+X)*(1+X+X^2)*(1+X^2)) * h5 +
    (5*(1+X+X^2)*(1+X+X^2+X^3+X^4)) * (mulcongr h4 h1) +
    (10*(1+X^2)*(1+X+X^2+X^3+X^4)) * (mulcongr h3 h2)

end OMA.S_oeis_a321775

open PowerSeries OMA.S_oeis_a321775 in
theorem OMA.solution : type_of% @OMA.S_oeis_a321775.main := by
  refine ⟨gf, ?_⟩
  rintro (_|n) hn
  · omega
  have h := gf
  ring_nf at h
  apply_fun coeff (n + 1) at h
  simp (disch := omega) only [map_add, map_sub, ← map_ofNat C, coeff_mul_C,
    coeff_mul_X_pow', coeff_X_pow, coeff_mk, coeff_succ_mul_X, if_neg, if_pos] at h
  rw [Nat.add_sub_cancel]
  qify
  linear_combination h
