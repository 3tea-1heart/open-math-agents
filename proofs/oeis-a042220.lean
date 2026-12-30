import OMAStatements.S_oeis_a042220

open OMA.S_oeis_a042220
open GenContFract (of_s_head of_s_succ contsAux_recurrence)

-- Complete quotients (s+m)/d, together with their integer parts.
noncomputable def s := Real.sqrt 636
def m : Fin 12 → ℕ := ![25,19,6,18,21,24,24,21,18,6,19,25]
def d : Fin 12 → ℕ := ![11,25,24,13,15,4,15,13,24,25,11,1]
def p : Fin 12 → ℕ := ![4,1,1,3,3,12,3,3,1,1,4,50]
noncomputable def x (i : Fin 12) := (s+m i)/d i

lemma sq636 : s^2 = 636 := Real.sq_sqrt (by norm_num)

lemma bounds : 25 < s ∧ s < 26 := by
  have h : 0 ≤ s := Real.sqrt_nonneg _
  constructor <;> nlinarith [sq636]

lemma cycle (i : Fin 12) : ⌊x i⌋ = (p i : ℤ) ∧ Int.fract (x i)*x (i+1) = 1 := by
  have tab : ∀ j : Fin 12, 0 < d j ∧ m (j+1) ≤ 25 ∧ 26 ≤ d j+m (j+1) ∧
      m j+m (j+1) = p j*d j ∧ 636 = m (j+1)^2+d j*d (j+1) := by decide +kernel
  obtain ⟨hd,ha,hb,he,hf⟩ := tab i
  have ht := (tab (i+1)).1
  rify at hd ha hb he hf ht
  have fl : ⌊x i⌋ = (p i : ℤ) := by
    rw [Int.floor_eq_iff,x]
    push_cast
    rw [le_div_iff₀ hd,div_lt_iff₀ hd]
    constructor <;> linarith [bounds]
  refine ⟨fl,?_⟩
  rw [Int.fract,fl,x,x]
  push_cast
  field_simp
  nlinarith only [sq636,hf,congrArg (fun z : ℝ => (s+m (i+1))*z) he]

def idx (i : ℕ) : Fin 12 := ⟨i%12,by omega⟩

lemma idx_succ (i : ℕ) : idx (i+1) = idx i+1 := by
  ext; simp [idx,Fin.add_def,Nat.mod_add_mod]

lemma coeffs (n : ℕ) (v : ℝ) (i : ℕ) (h : Int.fract v*x (idx i) = 1) :
    (GenContFract.of v).s.get? n = some ⟨1, (p (idx (i+n)) : ℝ)⟩ := by
  induction n generalizing v i with
  | zero =>
    change (GenContFract.of v).s.head = _
    rw [of_s_head (left_ne_zero_of_mul_eq_one h), inv_eq_of_mul_eq_one_right h, (cycle (idx i)).1]
    simp
  | succ n ih =>
    rw [of_s_succ, inv_eq_of_mul_eq_one_right h, ih _ (i+1) (by rw [idx_succ]; exact (cycle _).2)]
    rw [show i+1+n = i+(n+1) by omega]

def values : ℕ → ℕ × ℕ
  | 0 => (1,25)
  | k+1 => ((values k).2, p (idx k)*(values k).2 + (values k).1)

def u (k : ℕ) := (values k).1

lemma stepU (k : ℕ) : u (k+2) = p (idx k)*u (k+1) + u k := rfl

lemma flS : ⌊s⌋ = 25 := Int.floor_eq_iff.mpr (by norm_num; exact ⟨bounds.1.le,bounds.2⟩)

lemma num : ∀ k, ((GenContFract.of s).contsAux k).a = (u k : ℝ)
  | 0 => by change (1 : ℝ) = ((1 : ℕ) : ℝ); norm_num
  | 1 => by
    change (⌊s⌋ : ℝ) = ((25 : ℕ) : ℝ)
    rw [flS]; norm_num
  | k+2 => by
    have hh : Int.fract s*x (idx 0) = 1 := by
      rw [Int.fract,flS]
      change (s-((25 : ℤ) : ℝ))*((s+((25 : ℕ) : ℝ))/((11 : ℕ) : ℝ)) = 1
      norm_num; nlinarith [sq636]
    have H := contsAux_recurrence (coeffs k s 0 hh) rfl rfl
    simpa [stepU k, num (k+1), num k] using congrArg GenContFract.Pair.a H

-- The proposed recurrence is preserved by the two-step update because
-- its three indices always have the same partial quotient.
lemma identity : ∀ k, u (k+24) + u k = 7011902*u (k+12)
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | k+2 => by
    rw [stepU (k+24), stepU k, stepU (k+12)]
    have e : idx (k+12) = idx k := by simp [idx]
    have f : idx (k+24) = idx k := by rw [show k+24 = k+12+12 by omega]; simp [idx]
    rw [e,f]
    have h := identity (k+1)
    simp only [Nat.add_assoc,Nat.reduceAdd] at h ⊢
    linear_combination p (idx k)*h + identity k

theorem OMA.solution : type_of% @OMA.S_oeis_a042220.main := by
  intro n
  change ((GenContFract.of s).contsAux (n+25)).a = 7011902*((GenContFract.of s).contsAux (n+13)).a -
    ((GenContFract.of s).contsAux (n+1)).a
  rw [num,num,num,eq_sub_iff_add_eq]
  exact_mod_cast identity (n+1)
