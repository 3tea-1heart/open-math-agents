import OMAStatements.S_oeis_a223499

namespace OMA.S_oeis_a223499

open PowerSeries Finset

abbrev R := Fin 6 × Fin 6 × Fin 6
def MASK : ℕ := 30782403918

/-- Fast adjacency. -/
def adjB (x y : Fin 6) : Bool := Nat.testBit MASK (6 * x.val + y.val)

set_option maxHeartbeats 4000000 in
lemma adj_iff : ∀ x y : Fin 6, adj x y ↔ adjB x y = true := by
  decide +kernel

/-- Fast row test. -/
def hrowB (r : R) : Bool := adjB r.1 r.2.1 && adjB r.2.1 r.2.2

/-- Fast compatibility test. -/
def okB (r s : R) : Bool := adjB r.1 s.2.1 && (adjB r.2.1 s.2.2 && (adjB r.2.1 s.1 && (adjB r.2.2 s.2.1)))

lemma hrow_iff (r : R) : hrow r ↔ hrowB r = true := by
  simp only [hrow, hrowB, adj_iff, Bool.and_eq_true]

lemma ok_iff (r s : R) : ok r s ↔ okB r s = true := by
  simp only [ok, okB, adj_iff, Bool.and_eq_true]

-- The final weight tests the last row. Each preceding row is tested along its outgoing edge.
abbrev Walk {n : ℕ} (x : Fin (n+1) → R) : Prop :=
  (x 0).1 = 0 ∧ ∀ i : Fin n, hrowB (x i.castSucc) ∧ okB (x i.castSucc) (x i.succ)

def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if Walk x then f (x (Fin.last n)) else 0

def push (f : R → ℕ) (r : R) :=
  if hrowB r then ∑ u, if okB r u then f u else 0 else 0

lemma count_succ (n : ℕ) (f : R → ℕ) : count (n+1) f = count n (push f) := by
  unfold count
  rw [← (Fin.snocEquiv (fun _ : Fin (n+2) => R)).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  simp only [Fin.snocEquiv_apply, Fin.snoc_last]
  have e (r : R) : Walk ((Fin.snocEquiv (fun _ : Fin (n+2) => R)) (r,x)) ↔
      Walk x ∧ hrowB (x (Fin.last n)) ∧ okB (x (Fin.last n)) r := by
    simp only [Walk, Fin.snocEquiv_apply, Fin.forall_fin_succ' (n := n), Fin.snoc_apply_zero, Fin.snoc_castSucc,
      Fin.succ_castSucc, Fin.succ_last, Fin.snoc_last, and_assoc]
  by_cases h : Walk x
  · cases g : hrowB (x (Fin.last n)) <;> simp [e,iff_true_intro h,push,g]
  · simp [e,h]

def d0 (r : R) : ℕ := (hrowB r).toNat

lemma start (n : ℕ) : a (n+1) = count n d0 := by
  rw [a,card_filter]
  refine sum_congr rfl (fun x _ => ?_)
  have eq : ((∀ i, hrow (x i)) ∧ (∀ i j : Fin (n+1), j.val = i.val+1 → ok (x i) (x j)) ∧
      ∀ i : Fin (n+1), i.val = 0 → (x i).1 = 0) ↔ Walk x ∧ hrowB (x (Fin.last n)) := by
    simp only [hrow_iff,ok_iff]
    constructor
    · rintro ⟨p,q,r⟩
      exact ⟨⟨r 0 rfl,fun i => ⟨p _,q _ _ rfl⟩⟩,p _⟩
    · rintro ⟨⟨p,q⟩,r⟩
      refine ⟨Fin.forall_fin_succ'.2 ⟨fun i => (q i).1,r⟩,?_,fun i hi => by rwa [show i=0 from Fin.ext hi]⟩
      intro i j hj
      let u : Fin n := ⟨i.val,by omega⟩
      rw [show i = u.castSucc from rfl,show j = u.succ from Fin.ext hj]
      exact (q u).2
  simp only [eq,d0]
  cases hrowB (x (Fin.last n)) <;> simp

-- There are four distinct pairs of one- and two-step extension counts.
def val (r : R) (a b c d : ℕ) :=
  if hrowB r then
    if r.1 = r.2.2 then (if r.1.val/3 = r.2.1.val/3 then a else b)
    else if adjB r.1 r.2.2 then c else d
  else 0

def d1 (r : R) := val r 14 17 9 13
def d2 (r : R) := val r 186 229 115 172

set_option maxHeartbeats 4000000 in
lemma rel : ∀ r, push d0 r = d1 r ∧ push d1 r = d2 r ∧ push d2 r + 24*d1 r = 15*d2 r + 10*d0 r := by
  decide +kernel

lemma two (n : ℕ) : a (n+2) = count n d1 := by
  rw [start, count_succ, funext (fun r => (rel r).1)]

lemma three (n : ℕ) : a (n+3) = count n d2 := by
  rw [two, count_succ, funext (fun r => (rel r).2.1)]

lemma a_rec (n : ℕ) : a (n+4) + 24*a (n+2) = 15*a (n+3) + 10*a (n+1) := by
  rw [three, count_succ, two, three, start]
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact (rel _).2.2
  · simp

lemma small (f : R → ℕ) : count 0 f = ∑ r, if r.1=0 then f r else 0 := by
  rw [count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp [Walk]

lemma a_one : a 1 = 9 := by rw [start 0,small]; decide +kernel
lemma a_two : a 2 = 115 := by rw [two 0,small]; decide +kernel
lemma a_three : a 3 = 1519 := by rw [three 0,small]; decide +kernel

lemma a_rec_int (n : ℕ) : (a (n + 4) : ℤ) = 15 * a (n + 3) - 24 * a (n + 2) + 10 * a (n + 1) := by
  have h := a_rec n
  have hz : ((a (n + 4) : ℕ) : ℤ) + 24 * a (n + 2) = 15 * a (n + 3) + 10 * a (n + 1) := by
    exact_mod_cast h
  linarith

/-- a(n + 2) - 14 a(n + 1) + 10 a(n) = -1 for n >= 1. -/
lemma a_rec2 (k : ℕ) : (a (k + 3) : ℤ) = 14 * a (k + 2) - 10 * a (k + 1) - 1 := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, a_one, a_two, a_three]
    norm_num
  | succ k ih =>
    rw [show k + 1 + 3 = k + 4 from rfl, show k + 1 + 2 = k + 3 from rfl,
      show k + 1 + 1 = k + 2 from rfl, a_rec_int k]
    linear_combination ih

/-- The conjugate part of Barker's closed form. -/
noncomputable def Gf (n : ℕ) : ℝ :=
  (13 - 2 * Real.sqrt 39) * (7 - Real.sqrt 39) ^ n + (7 + Real.sqrt 39) ^ n * (13 + 2 * Real.sqrt 39)

lemma Gf_rec (n : ℕ) : Gf (n + 2) = 14 * Gf (n + 1) - 10 * Gf n := by
  have s2 : Real.sqrt 39 ^ 2 = 39 := Real.sq_sqrt (by norm_num)
  unfold Gf
  have h1 : (7 - Real.sqrt 39) ^ 2 = 14 * (7 - Real.sqrt 39) - 10 := by linear_combination s2
  have h2 : (7 + Real.sqrt 39) ^ 2 = 14 * (7 + Real.sqrt 39) - 10 := by linear_combination s2
  simp only [pow_add,h1,h2]
  ring

lemma Gf_zero : Gf 0 = 26 := by
  unfold Gf
  ring

lemma Gf_one : Gf 1 = 338 := by
  have s2 : Real.sqrt 39 ^ 2 = 39 := Real.sq_sqrt (by norm_num)
  unfold Gf
  linear_combination 4 * s2

lemma Gf_two : Gf 2 = 4472 := by
  rw [show Gf 2 = Gf (0 + 2) from rfl, Gf_rec, show Gf (0 + 1) = Gf 1 from rfl, Gf_one, Gf_zero]
  norm_num

/-- Barker's closed form, for n >= 1. -/
theorem closed_form : ∀ n : ℕ, 1 ≤ n → (a n : ℝ) =
      (13 + (13 - 2 * Real.sqrt 39) * (7 - Real.sqrt 39) ^ n +
        (7 + Real.sqrt 39) ^ n * (13 + 2 * Real.sqrt 39)) / 39 := by
  have key : ∀ k, (a (k + 1) : ℝ) = (13 + Gf (k + 1)) / 39 ∧
      (a (k + 2) : ℝ) = (13 + Gf (k + 2)) / 39 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [a_one, Gf_one]; norm_num
      · rw [a_two, Gf_two]; norm_num
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hr : ((a (k + 3) : ℕ) : ℝ) = 14 * a (k + 2) - 10 * a (k + 1) - 1 := by
        exact_mod_cast a_rec2 k
      have hg := Gf_rec (k + 1)
      rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at hg
      show (a (k + 3) : ℝ) = (13 + Gf (k + 3)) / 39
      rw [hr, ih.1, ih.2, hg]
      ring
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [(key k).1]
  unfold Gf
  ring

end OMA.S_oeis_a223499

open PowerSeries OMA.S_oeis_a223499 in
theorem OMA.solution : type_of% @OMA.S_oeis_a223499.main := by
  refine ⟨?_, closed_form⟩
  ring_nf
  ext (_|_|_|_|m) <;>
    simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,a_one,a_two,a_three] <;> try norm_num
  have h := a_rec m
  qify at h
  linear_combination h
