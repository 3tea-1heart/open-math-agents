import FormalConjectures.ErdosProblems.«357»

-- Reduction Erdos357.erdos_357.variants.infinite_set_sum.R2 of Erdős Problem 357 — infinite set sum
-- Credit: @dchaplinsky
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos357_erdos_357_variants_infinite_set_sum_R2

/- Erdős (1977), section 10, p. 70, reciprocal-sum question.
Source: https://users.renyi.hu/~p_erdos/1977-27.pdf#page=28

Theorem finite125 proves H1. Use the weight 1/(s*(1+floor(log₂ s)))
on represented integers. For each endpoint i with A i ≤ (i+1)^2,
all lengths b in the upper half of the dyadic scales have s ≤ 16*b^5.
Together they pay a constant times 1/A i. All other endpoints cost
at most two. The reverse bound follows by summing first over lengths
at a fixed start, even without the distinctness condition.
H2, bounded weight of the long representations, remains open. -/
open Finset
open scoped Classical

-- Credit: @dwilfand-sys, positivity from the empty block.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/Erdos357.erdos_357.variants.infinite_set_sum.R1.lean#L107-L126 (via LTS Wiki)
private theorem positive_terms {A : ℕ → ℕ} (h : Erdos357.HasDistinctSums A) (i : ℕ) :
    0 < A i := by
  by_contra! hzero
  have hz : A i = 0 := by omega
  have hempty : (((∅ : Finset ℕ) : Set ℕ)).OrdConnected := by
    constructor
    intro x hx
    change x ∈ (∅ : Finset ℕ) at hx
    simp at hx
  have hsingle : ((({i} : Finset ℕ) : Set ℕ)).OrdConnected := by
    constructor
    intro x hx z hz y hy
    have hx' : x = i := Finset.mem_singleton.mp hx
    have hz' : z = i := Finset.mem_singleton.mp hz
    apply Finset.mem_singleton.mpr
    obtain ⟨hxy, hyz⟩ := hy
    omega
  have hclash : (∅ : Finset ℕ) = {i} := h hempty hsingle (by simp [hz])
  have hi : i ∈ (∅ : Finset ℕ) := by rw [hclash]; simp
  simp at hi

theorem unique125 {A : ℕ → ℕ} (hd : Erdos357.HasDistinctSums A)
    (i j u v : ℕ) (ij : i < j) (uv : u < v)
    (eq : (∑ t ∈ Ico i j, A t) = (∑ t ∈ Ico u v, A t)) : i = u ∧ j = v := by
  have oc (a b : ℕ) : ((Ico a b : Finset ℕ) : Set ℕ).OrdConnected := by
    rw [coe_Ico]
    exact Set.ordConnected_Ico
  have h : Ico i j = Ico u v := hd (oc i j) (oc u v) eq
  have ih : i ∈ Ico u v := h ▸ (mem_Ico.mpr ⟨le_rfl,ij⟩ : i ∈ Ico i j)
  have uh : u ∈ Ico i j := h.symm ▸ (mem_Ico.mpr ⟨le_rfl,uv⟩ : u ∈ Ico u v)
  have c := congrArg Finset.card h
  simp only [Nat.card_Ico] at c
  simp only [mem_Ico] at ih uh
  omega

/-- The upper half of the dyadic scales already supplies a logarithmic
amount of harmonic weight on the admissible lengths. -/
theorem length125 (e : ℕ) (he : 2 ≤ e) :
    ((Nat.log 2 e : ℝ)+1) ≤
      8 * (∑ b ∈ (Icc 1 e).filter (fun b => e ≤ 4*b^2), (1:ℝ)/b) := by
  let j := Nat.log 2 e
  let l := j/2
  have jp : 1 ≤ j := Nat.le_log_of_pow_le (by decide) he
  have lj : l ≤ j := by unfold l; omega
  have low : 2^j ≤ e := Nat.pow_log_le_self _ (by omega)
  have high : e < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have cutoff : e ≤ 4*(2^l)^2 := by
    calc
      _ ≤ 2^(2+l*2) := high.le.trans
        (Nat.pow_le_pow_right (by decide) (by unfold l; omega))
      _ = _ := by rw [pow_add,pow_mul]; norm_num
  have sub : Ico ((2:ℕ)^l) (2^j) ⊆ (Icc 1 e).filter (fun b => e ≤ 4*b^2) := by
    intro b hb
    obtain ⟨bl,bu⟩ := mem_Ico.mp hb
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_trans (by positivity : 0 < (2:ℕ)^l) bl,bu.le.trans low⟩,
      cutoff.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left bl 2))⟩
  have block (r : ℕ) : (1:ℝ)/2 ≤ ∑ b ∈ Ico ((2:ℕ)^r) (2^(r+1)), (1:ℝ)/b := by
    have size : (Ico ((2:ℕ)^r) (2^(r+1)) : Finset ℕ).card = 2^r := by
      rw [Nat.card_Ico,pow_succ]; omega
    calc
      _ = ∑ _ ∈ Ico ((2:ℕ)^r) (2^(r+1)), (1:ℝ)/((2^(r+1):ℕ):ℝ) := by
        rw [sum_const,size,nsmul_eq_mul]
        push_cast
        rw [pow_succ]
        field_simp
      _ ≤ _ := by
        refine sum_le_sum ?_
        intro b hb
        obtain ⟨bl,bu⟩ := mem_Ico.mp hb
        have bp : 0 < b := lt_of_lt_of_le (by positivity) bl
        exact one_div_le_one_div_of_le (by exact_mod_cast bp) (by exact_mod_cast bu.le)
  have covered (r : ℕ) (lr : l ≤ r) :
      (r:ℝ) ≤ l + 2 * ∑ b ∈ Ico ((2:ℕ)^l) (2^r), (1:ℝ)/b := by
    induction r,lr using Nat.le_induction with
    | base => simp
    | succ r hr ih =>
      have l1 : (2:ℕ)^l ≤ 2^r := Nat.pow_le_pow_right (by decide) hr
      have l2 : (2:ℕ)^r ≤ 2^(r+1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [← sum_Ico_consecutive _ l1 l2, Nat.cast_succ]
      linarith only [ih,block r]
  have major := sum_le_sum_of_subset_of_nonneg (f := fun b : ℕ => (1:ℝ)/b)
    sub (fun _ _ _ => by positivity)
  have num : 4*(l:ℝ)+1 ≤ 3*(j:ℝ) := by
    exact_mod_cast (show 4*l+1 ≤ 3*j by unfold l; omega)
  change (j:ℝ)+1 ≤ _
  linarith only [covered j lj,major,num]

-- Control the sum by its last term. The cubic upper bound in the
-- endpoint costs only a factor of three in the binary logarithm.
theorem end125 (A : ℕ → ℕ) (ha : StrictMono A) (pos : ∀ i, 0 < A i)
    (i b : ℕ) (bp : 0 < b) (be : b ≤ i+1) (run : i+1 ≤ 4*b^2)
    (small : A i ≤ (i+1)^2) :
    let s := ∑ t ∈ Ico (i+1-b) (i+1), A t
    0 < s ∧ s ≤ 16*b^5 ∧
      (1:ℝ)/b / ((A i:ℝ)*((Nat.log 2 (i+1):ℝ)+1)) ≤
        3 * ((1:ℝ)/((s:ℝ)*((Nat.log 2 s:ℝ)+1))) := by
  intro s
  have sp : 0 < s := sum_pos (fun t _ => pos t) ⟨i,mem_Ico.mpr ⟨by omega,by omega⟩⟩
  have bound : s ≤ b * A i := by
    have ub := sum_le_card_nsmul (Ico (i+1-b) (i+1)) A (A i) (fun t ht =>
      ha.monotone (Nat.le_of_lt_succ (mem_Ico.mp ht).2))
    rw [Nat.card_Ico, Nat.sub_sub_self be, smul_eq_mul] at ub
    exact ub
  refine ⟨sp,?_,?_⟩
  · calc
      s ≤ b * (4*b^2)^2 := bound.trans (Nat.mul_le_mul_left b
        (small.trans (Nat.pow_le_pow_left run 2)))
      _ = 16*b^5 := by ring
  have cube : s ≤ (i+1)^3 := by
    refine bound.trans ?_
    simpa only [show 3 = 2+1 by rfl, pow_succ' (i+1) 2] using Nat.mul_le_mul be small
  have logcap : Nat.log 2 s + 1 ≤ (Nat.log 2 (i+1)+1)*3 := by
    apply Nat.succ_le_of_lt
    apply Nat.log_lt_of_lt_pow sp.ne'
    rw [pow_mul]
    exact cube.trans_lt (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide))
  have p : (s:ℝ)*((Nat.log 2 s:ℝ)+1) ≤
      ((b:ℝ)*A i) * (((Nat.log 2 (i+1):ℝ)+1)*3) := by
    exact_mod_cast Nat.mul_le_mul bound logcap
  have ap := pos i
  field_simp
  linarith only [p]

/-- For exceptional endpoints the telescoping majorant costs at most two
in total. For other endpoints we charge a fixed fraction of the harmonic
sum of all lengths to blocks with s ≤ 16 b^5. -/
theorem charge125 (A : ℕ → ℕ) (ha : StrictMono A) (pos : ∀ i, 0 < A i)
    (w : ℕ → ℝ) (wn : ∀ s, 0 ≤ w s)
    (paid : ∀ i b : ℕ, 0 < b → let s := ∑ t ∈ Ico i (i+b), A t
      s ≤ 16*b^5 → w s = (1:ℝ) / ((s:ℝ)*((Nat.log 2 s:ℝ)+1)))
    (i : ℕ) :
    (1:ℝ)/A i ≤ 2*((1:ℝ)/(i+1) - 1/(i+1+1)) +
      24 * (∑ b ∈ (Icc 1 (i+1)).filter (fun b => i+1 ≤ 4*b^2),
        w (∑ t ∈ Ico (i+1-b) (i+1), A t)) := by
  let V := (Icc 1 (i+1)).filter fun b => i+1 ≤ 4*b^2
  have pn : (0:ℝ) ≤ 2*((1:ℝ)/(i+1) - 1/(i+1+1)) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (one_div_le_one_div_of_le
      (by positivity) (by linarith)))
  have sn : (0:ℝ) ≤ 24 * (∑ b ∈ V, w (∑ t ∈ Ico (i+1-b) (i+1), A t)) :=
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ => wn _)
  by_cases sm : 2 ≤ i+1 ∧ A i ≤ (i+1)^2
  · have ip : (0:ℝ) < A i := by exact_mod_cast pos i
    let D := (A i:ℝ)*((Nat.log 2 (i+1):ℝ)+1)
    have dp : 0 < D := by unfold D;positivity
    have pieces : ∑ b ∈ V, (1:ℝ)/b / D ≤
        ∑ b ∈ V, 3 * w (∑ t ∈ Ico (i+1-b) (i+1), A t) := by
      refine sum_le_sum fun b hb => ?_
      obtain ⟨ib,run⟩ := mem_filter.mp hb
      obtain ⟨bp,be⟩ := mem_Icc.mp ib
      obtain ⟨_,cap,claim⟩ := end125 A ha pos i b bp be run sm.2
      have pay := paid (i+1-b) b bp
      dsimp only at pay
      rw [Nat.sub_add_cancel be] at pay
      rw [pay cap]
      exact claim
    rw [← sum_div, ← mul_sum] at pieces
    refine le_add_of_nonneg_of_le pn ?_
    have part := div_le_div_of_nonneg_right (length125 (i+1) sm.1) dp.le
    rw [mul_div_assoc] at part
    have eq : ((Nat.log 2 (i+1):ℝ)+1) / D = 1/(A i:ℝ) := by
      unfold D
      field_simp
    rw [eq] at part
    change (1:ℝ)/A i ≤ 24 * (∑ b ∈ V, w (∑ t ∈ Ico (i+1-b) (i+1), A t))
    unfold V at *
    linarith only [part,pieces]
  · have sq : (i+1)^2 ≤ A i := by
      by_cases h : 2 ≤ i+1
      · exact le_of_not_ge (fun e => sm ⟨h,e⟩)
      · rw [show i=0 by omega]
        exact pos 0
    have realSq : ((i:ℝ)+1)^2 ≤ A i := by exact_mod_cast sq
    refine le_add_of_le_of_nonneg ((one_div_le_one_div_of_le (by positivity) realSq).trans ?_) sn
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) i]

/-- Sums from all endpoints in a finite prefix are distinct, so each
charged integer occurs once. -/
theorem fee125 (A : ℕ → ℕ) (ha : StrictMono A) (hd : Erdos357.HasDistinctSums A)
    (w : ℕ → ℝ) (wn : ∀ s, 0 ≤ w s)
    (paid : ∀ i b : ℕ, 0 < b → let s := ∑ t ∈ Ico i (i+b), A t
      s ≤ 16*b^5 → w s = (1:ℝ) / ((s:ℝ)*((Nat.log 2 s:ℝ)+1)))
    (n : ℕ) : (∑ i ∈ range n, (1:ℝ)/A i) ≤
      2 + 24 * (∑ s ∈ Icc 1 (n * A n), w s) := by
  let V (i : ℕ) := (Icc 1 (i+1)).filter fun b => i+1 ≤ 4*b^2
  let S : Finset (Σ _ : ℕ, ℕ) := (range n).sigma V
  let f (z : Σ _ : ℕ, ℕ) := ∑ t ∈ Ico (z.1+1-z.2) (z.1+1), A t
  have data (i b : ℕ) (h : (⟨i,b⟩ : Σ _ : ℕ, ℕ) ∈ S) :
      i < n ∧ 0 < b ∧ b ≤ i+1 := by
    obtain ⟨hi,hb⟩ := mem_sigma.mp h
    exact ⟨mem_range.mp hi,mem_Icc.mp (mem_filter.mp hb).1⟩
  have inj : Set.InjOn f S := by
    rintro ⟨i,b⟩ hi ⟨j,c⟩ hj eq
    obtain ⟨_,bp,be⟩ := data i b hi
    obtain ⟨_,cp,ce⟩ := data j c hj
    obtain ⟨sub,top⟩ := unique125 hd (i+1-b) (i+1) (j+1-c) (j+1) (by omega) (by omega) eq
    rw [show i=j by omega,show b=c by omega]
  have sub : S.image f ⊆ Icc 1 (n * A n) := by
    intro x hx
    obtain ⟨⟨i,b⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨il,bp,be⟩ := data i b h
    change (∑ t ∈ Ico (i+1-b) (i+1), A t) ∈ Icc 1 (n * A n)
    refine mem_Icc.mpr ⟨sum_pos (fun t _ => positive_terms hd t)
      ⟨i,mem_Ico.mpr ⟨by omega,by omega⟩⟩,?_⟩
    have le := sum_le_card_nsmul (Ico (i+1-b) (i+1)) A (A n) (fun t ht =>
      ha.monotone ((mem_Ico.mp ht).2.le.trans il))
    rw [Nat.card_Ico, smul_eq_mul] at le
    exact le.trans (Nat.mul_le_mul_right _ (by omega))
  have pack : (∑ i ∈ range n, ∑ b ∈ V i, w (∑ t ∈ Ico (i+1-b) (i+1), A t)) ≤
      (∑ s ∈ Icc 1 (n * A n), w s) := by
    rw [sum_sigma']
    have bound := sum_le_sum_of_subset_of_nonneg (f := w) sub (fun i _ _ => wn i)
    rw [sum_image inj] at bound
    exact bound
  let g (i : ℕ) := (1:ℝ)/(i+1)
  have tail : (∑ i ∈ range n, (g i-g (i+1))) ≤ 1 := by
    rw [sum_range_sub']
    have nn : 0 ≤ g n := by unfold g;positivity
    exact (sub_le_self _ nn).trans (by norm_num [g])
  have all := sum_le_sum (s := range n) fun i _ =>
    charge125 A ha (positive_terms hd) w wn paid i
  rw [sum_add_distrib,← mul_sum,← mul_sum] at all
  refine all.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left pack (by norm_num)))
  simpa only [g,Nat.cast_succ,mul_one] using mul_le_mul_of_nonneg_left tail (by norm_num : (0:ℝ) ≤ 2)

/-- Each complete dyadic interval of positive denominators contributes at most one. -/
private theorem harmonicRow125 (n : ℕ) :
    (∑ m ∈ Icc 1 n, (1:ℝ)/m) ≤ (Nat.log 2 n : ℝ)+1 := by
  have dyadic (k : ℕ) : (∑ m ∈ range (2^k), (1:ℝ)/m) ≤ (k:ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have pos : 0 < ((2^k:ℕ):ℝ) := by positivity
      have block : (∑ m ∈ range (2^k), (1:ℝ) / ((2^k + m : ℕ) : ℝ)) ≤ 1 := by
        calc
          _ ≤ ∑ _ ∈ range (2^k), (1:ℝ) / ((2^k:ℕ):ℝ) := by
            refine sum_le_sum ?_
            intro m _
            exact one_div_le_one_div_of_le pos (by exact_mod_cast Nat.le_add_right (2^k) m)
          _ = 1 := by rw [sum_const,card_range,nsmul_eq_mul,mul_one_div,div_self pos.ne']
      rw [pow_succ, Nat.mul_two, sum_range_add, Nat.cast_succ]
      exact add_le_add ih block
  have lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have sub : Icc 1 n ⊆ range (2^(Nat.log 2 n).succ) := by
    intro m hm
    exact mem_range.mpr ((mem_Icc.mp hm).2.trans_lt lt)
  have up := sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => (1:ℝ)/m)
    sub (fun _ _ _ => by positivity)
  exact up.trans (by simpa only [Nat.cast_succ] using dyadic (Nat.log 2 n).succ)

/-- A positive first summand controls the entire row of weighted consecutive sums.
Use the linear bound up to the first summand and the quadratic bound thereafter. -/
theorem row125 (a : ℕ) (ap : 0 < a) (s : ℕ → ℕ)
    (low : ∀ b : ℕ, b*a ≤ s b) (quad : ∀ b : ℕ, b*(b+1) ≤ 2*s b) (n : ℕ) :
    (∑ b ∈ Icc 1 n, (1:ℝ) / ((s b : ℝ)*((Nat.log 2 (s b) : ℝ)+1))) ≤
      3 * ((1:ℝ)/a) := by
  let w (b : ℕ) := (1:ℝ) / ((s b : ℝ)*((Nat.log 2 (s b) : ℝ)+1))
  have start : (∑ b ∈ Icc 1 a, w b) ≤ (1:ℝ)/a := by
    calc
      _ ≤ (∑ b ∈ Icc 1 a, (1:ℝ)/b) / ((a:ℝ)*((Nat.log 2 a:ℝ)+1)) := by
        rw [sum_div]
        refine sum_le_sum fun b hb => ?_
        have bp : 0 < b := (mem_Icc.mp hb).1
        have h : a ≤ s b := (Nat.le_mul_of_pos_left _ bp).trans (low b)
        have logle := Nat.log_mono_right (b := 2) h
        rw [div_div,← mul_assoc]
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact mul_le_mul (by exact_mod_cast low b)
          (by exact_mod_cast Nat.add_le_add_right logle 1) (by positivity) (by positivity)
      _ ≤ ((Nat.log 2 a:ℝ)+1) / ((a:ℝ)*((Nat.log 2 a:ℝ)+1)) :=
        div_le_div_of_nonneg_right (harmonicRow125 a) (by positivity)
      _ = (1:ℝ)/a := by field_simp
  have tail (b : ℕ) (bp : 0 < b) :
      w b ≤ 2*((1:ℝ)/b - 1/((b:ℝ)+1)) := by
    have sp : 0 < s b := (Nat.mul_pos bp ap).trans_le (low b)
    have h : (b:ℝ)*((b:ℝ)+1) ≤ 2*(s b:ℝ) := by exact_mod_cast quad b
    have g : (s b:ℝ) ≤ (s b:ℝ)*((Nat.log 2 (s b) : ℝ)+1) :=
      le_mul_of_one_le_right (by positivity) (by simp)
    calc
      _ ≤ 2 / ((b:ℝ)*((b:ℝ)+1)) := by
        unfold w
        rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
        exact h.trans (mul_le_mul_of_nonneg_left g (by norm_num))
      _ = _ := by field_simp; ring
  have estimate (m : ℕ) (le : a ≤ m) :
      (∑ b ∈ Icc 1 m, w b) ≤ (1:ℝ)/a + 2*(1/((a:ℝ)+1) - 1/((m:ℝ)+1)) := by
    induction m, le using Nat.le_induction with
    | base => simpa using start
    | succ m hm ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ m+1)]
      have add := tail (m+1) (by omega)
      push_cast at add ⊢
      linarith only [ih,add]
  have sub : Icc 1 n ⊆ Icc 1 (max a n) :=
    Icc_subset_Icc le_rfl (le_max_right _ _)
  have up := sum_le_sum_of_subset_of_nonneg (f := w) sub (fun _ _ _ => by unfold w; positivity)
  refine (up.trans (estimate _ (le_max_left a n))).trans ?_
  have h := one_div_le_one_div_of_le (by positivity : 0 < (a:ℝ))
    (show (a:ℝ) ≤ (a:ℝ)+1 by linarith)
  have last : (0:ℝ) ≤ 1/((max a n:ℕ)+1:ℝ) := by positivity
  linarith only [h,last]

/-- For the reverse comparison we can include all represented integers,
even for a sequence in which representations need not be unique. -/
theorem all125 (A : ℕ → ℕ) (ha : StrictMono A) (pos : ∀ i, 0 < A i)
    (U : Finset ℕ) (n : ℕ)
    (reps : ∀ s ∈ U, s ≤ n ∧ ∃ i b : ℕ, 0 < b ∧ (∑ t ∈ Ico i (i+b), A t) = s) :
    (∑ s ∈ U, (1:ℝ) / ((s:ℝ)*((Nat.log 2 s:ℝ)+1))) ≤
      3 * (∑ i ∈ range n, (1:ℝ)/A i) := by
  let f (z : ℕ × ℕ) := ∑ t ∈ Ico z.1 (z.1+z.2), A t
  let w (s : ℕ) := (1:ℝ)/((s:ℝ)*((Nat.log 2 s:ℝ)+1))
  have low (i b : ℕ) : b*A i ≤ f (i,b) := by
    have le : (∑ _t ∈ Ico i (i+b), A i) ≤ f (i,b) :=
      sum_le_sum (fun t ht => ha.monotone (mem_Ico.mp ht).1)
    simpa only [sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,smul_eq_mul] using le
  have above (i : ℕ) : i < A i := by
    induction i with
    | zero => exact pos 0
    | succ i ih => exact lt_of_le_of_lt ih (ha (Nat.lt_succ_self _))
  have quad (i b : ℕ) : b*(b+1) ≤ 2*f (i,b) := by
    have h : (∑ t ∈ range b, (t+1)) ≤ f (i,b) := by
      unfold f
      dsimp only
      rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
      exact sum_le_sum fun t _ => (Nat.le_add_left _ _).trans_lt (above (i+t))
    have h' : (∑ t ∈ range (b+1), t) ≤ f (i,b) := by rw [sum_range_succ',Nat.add_zero]; exact h
    have g := sum_range_id_mul_two (b+1)
    rw [Nat.add_sub_cancel,mul_comm (b+1)] at g
    omega
  let V := range n ×ˢ Icc 1 n
  have witness : ∀ s ∈ U, ∃ z ∈ V, f z = s := by
    intro s hs
    obtain ⟨le,i,b,bp,eq⟩ := reps s hs
    have small : b*A i ≤ n := (low i b).trans (eq.le.trans le)
    have il := (above i).trans_le ((Nat.le_mul_of_pos_left _ bp).trans small)
    have bl := (Nat.le_mul_of_pos_right _ (pos i)).trans small
    exact ⟨(i,b),mem_product.mpr ⟨mem_range.mpr il,mem_Icc.mpr ⟨bp,bl⟩⟩,eq⟩
  choose! z inside hit using witness
  have inj : Set.InjOn z U := by
    intro x hx y hy same
    rw [← hit x hx,← hit y hy,same]
  have sub : U.image z ⊆ V := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    exact inside s hs
  calc
    _ = ∑ t ∈ U.image z, w (f t) := by
      rw [sum_image inj]
      exact sum_congr rfl fun s hs => congrArg w (hit s hs).symm
    _ ≤ ∑ t ∈ V, w (f t) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold w;positivity)
    _ ≤ _ := by
      rw [mul_sum]
      unfold V
      rw [sum_product]
      exact sum_le_sum fun i _ => row125 (A i) (pos i) (fun b => f (i,b)) (low i) (quad i) n

/-- Finite comparison. For the lower estimate it is enough to count
integers with a representation whose length b satisfies s ≤ 16 b^5.
The upper estimate counts all represented integers. -/
def H1 : Prop :=
  ∀ A : ℕ → ℕ, StrictMono A → Erdos357.HasDistinctSums A → ∀ n : ℕ,
    let w (s : ℕ) := (1:ℝ)/((s:ℝ)*((Nat.log 2 s:ℝ)+1))
    (∑ i ∈ range n, (1:ℝ)/A i) ≤ 2 + 24 *
      (∑ s ∈ (Icc 1 (n * A n)).filter (fun s => ∃ i b : ℕ,
        0 < b ∧ s ≤ 16*b^5 ∧ (∑ t ∈ Ico i (i+b), A t) = s), w s) ∧
    (∑ s ∈ (Icc 1 n).filter (fun s => ∃ i b : ℕ,
        0 < b ∧ (∑ t ∈ Ico i (i+b), A t) = s), w s) ≤
      3 * (∑ i ∈ range n, (1:ℝ)/A i)

/-- Remaining question about the set of representable integers.
Bound its weighted mass uniformly in the cutoff, counting only integers
with a representation of length at least (s/16)^(1/5). -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, StrictMono A → Erdos357.HasDistinctSums A →
    ∃ C : ℝ, ∀ N : ℕ,
      (∑ s ∈ (Icc 1 N).filter (fun s => ∃ i b : ℕ,
        0 < b ∧ s ≤ 16*b^5 ∧ (∑ t ∈ Ico i (i+b), A t) = s),
        (1:ℝ)/((s:ℝ)*((Nat.log 2 s:ℝ)+1))) ≤ C

theorem finite125 : H1 := by
  intro A ha hd n
  let ok (s : ℕ) := ∃ i b : ℕ, 0 < b ∧ s ≤ 16*b^5 ∧ (∑ t ∈ Ico i (i+b), A t) = s
  let w (s : ℕ) := if ok s then (1:ℝ)/((s:ℝ)*((Nat.log 2 s:ℝ)+1)) else 0
  constructor
  · rw [sum_filter]
    refine fee125 A ha hd w (fun s => by unfold w;split <;> positivity) ?_ n
    intro i b bp
    dsimp only
    intro cap
    exact if_pos (show ok _ from ⟨i,b,bp,cap,rfl⟩)
  · apply all125 A ha (positive_terms hd)
    intro s hs
    obtain ⟨hi,h⟩ := mem_filter.mp hs
    exact ⟨(mem_Icc.mp hi).2,h⟩

/-- The comparison goes both ways even when only the longer
representations are counted in the criterion. -/
theorem longBlocks125 (finite : H1) {A : ℕ → ℕ}
    (ha : StrictMono A) (hd : Erdos357.HasDistinctSums A) :
    Summable (fun i => (1:ℝ)/A i) ↔
    ∃ C : ℝ, ∀ N : ℕ,
      (∑ s ∈ (Icc 1 N).filter (fun s => ∃ i b : ℕ,
        0 < b ∧ s ≤ 16*b^5 ∧ (∑ t ∈ Ico i (i+b), A t) = s),
        (1:ℝ)/((s:ℝ)*((Nat.log 2 s:ℝ)+1))) ≤ C := by
  constructor
  · intro hs
    refine ⟨3 * (∑' i, (1:ℝ)/A i),fun N => ?_⟩
    refine le_trans ?_ ((finite A ha hd N).2.trans
      (mul_le_mul_of_nonneg_left (hs.sum_le_tsum (range N) (by intros;positivity)) (by norm_num)))
    refine sum_le_sum_of_subset_of_nonneg ?_ (by intros;positivity)
    intro s hs
    obtain ⟨h,i,b,bp,_,eq⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨h,i,b,bp,eq⟩
  · rintro ⟨C,h⟩
    refine summable_of_sum_range_le (c := 2+24*C) (fun _ => by positivity) (fun n => ?_)
    exact (finite A ha hd n).1.trans (by gcongr; exact h (n * A n))

theorem main : H1 → H2 → type_of% @Erdos357.erdos_357.variants.infinite_set_sum := by
  intro finite residual A ha hd
  exact (longBlocks125 finite ha hd).mpr (residual A ha hd)

end OMA.R_Erdos357_erdos_357_variants_infinite_set_sum_R2
