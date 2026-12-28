import OMAStatements.S_oeis_a367408
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

open OMA.S_oeis_a367408 Finset

noncomputable def build (n : ℕ) : ℕ :=
  if _ : 2^Nat.log 2 n < n then
    let a := fun i => if _ : i<n then build i else 0
    sInf {m | Eligible a n (n-2^Nat.log 2 n) m} * a (n-2^Nat.log 2 n)
  else n
termination_by n
decreasing_by omega

theorem formula (n) (h : 2^Nat.log 2 n < n) :
    build n = sInf {m | Eligible build n (n-2^Nat.log 2 n) m} * build (n-2^Nat.log 2 n) := by
  have u : 0<2^Nat.log 2 n := Nat.two_pow_pos _
  let a := fun i => if i<n then build i else 0
  have eq : used a n = used build n := image_congr fun i l => if_pos (mem_Ioo.mp l).2
  conv_lhs => rw [build,dif_pos h]
  change sInf {m | Eligible a n _ m} * a (n-2^Nat.log 2 n) = _
  have t : a (n-2^Nat.log 2 n) = build (n-2^Nat.log 2 n) := if_pos (by omega)
  simp only [Eligible,eq,t]

theorem least {a : ℕ → ℕ} (n k) (h : 0<a k) :
    IsLeast {m | Eligible a n k m} (sInf {m | Eligible a n k m}) := by
  let u := (used a n).sup id
  have f {x} (l : u<x) : x ∉ used a n := fun t => l.not_ge (le_sup (f:=id) t)
  exact ⟨Nat.sInf_mem ⟨u+1,Nat.succ_pos _,f (by omega),
    f (Nat.lt_of_succ_le (Nat.le_mul_of_pos_right _ h))⟩,fun _ t => Nat.sInf_le t⟩

theorem existsRule : Rule build := by
  have p (n) (l : 0<n) : 0<build n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : 2^Nat.log 2 n < n
      · rw [formula n h]
        have := Nat.two_pow_pos (Nat.log 2 n)
        have r := ih (n-2^Nat.log 2 n) (by omega) (by omega)
        exact Nat.mul_pos (least n _ r).1.1 r
      rw [build,dif_neg h]
      exact l
  constructor
  · intro r
    rw [build]
    simp [Nat.log_pow (by decide : 1<2)]
  · intro r n l t
    have e := Nat.log_eq_of_pow_le_of_lt_pow l.le t
    exact ⟨_,least _ _ (p _ (by omega : 0<n-2^r)), by
      simpa only [e] using formula n (by rwa [e])⟩

variable {a : ℕ → ℕ}

theorem member {n i} (l : 0<i) (h : i<n) : a i ∈ used a n :=
  mem_image.mpr ⟨i,mem_Ioo.mpr ⟨l,h⟩,rfl⟩

-- Put L=2^r and k=n-L. If a k=k and all multipliers below 2L
-- fail, charge the n numbers 1, 2 and L-k+2 through 2L-1 to used
-- values. A blocked product of an unused multiplier is at least 2L.
theorem small (h : Rule a) {n k L m : ℕ} (hn : n=L+k) (l : 0<k) (t : k<L)
    (e : a k=k) (hm : IsLeast {x | Eligible a n k x} m) : m<2*L := by
  by_contra fail
  have one : 1 ∈ used a n := mem_image.mpr ⟨1,mem_Ioo.mpr ⟨by decide,by omega⟩,h.1 0⟩
  have two : 2 ∈ used a n := mem_image.mpr ⟨2,mem_Ioo.mpr ⟨by decide,by omega⟩,h.1 1⟩
  let x (i : ℕ) := if i<2 then i+1 else L-k+i
  let f (i : ℕ) := if x i ∈ used a n then x i else x i*k
  have low (i) (hi : i<n) : 0<x i ∧ x i<2*L := by unfold x; split <;> omega
  have co (i) (hi : i<n) : f i ∈ used a n := by
    unfold f
    split
    · assumption
    rename_i u
    by_contra v
    exact fail ((hm.2 ⟨(low i hi).1,u,by rwa [e]⟩).trans_lt (low i hi).2)
  have high (i) (hi : i<n) (u : x i ∉ used a n) : 2*L ≤ x i*k := by
    have b : 2 ≤ i := by
      by_contra q
      have : x i=1 ∨ x i=2 := by unfold x; split <;> omega
      rcases this with v|v <;> apply u <;> rwa [v]
    have c : 2≤k := by
      by_contra q
      have g := co i hi
      simp [f,u,show k=1 by omega] at g
    have d : L+2 ≤ x i+k := by unfold x; split <;> omega
    have : 2≤x i := by omega
    nlinarith
  have inj : Set.InjOn f (range n) := by
    intro i hi j hj w
    have r := low i (mem_range.mp hi)
    have s := low j (mem_range.mp hj)
    have ix : Function.Injective x := by intro u v; unfold x; split <;> split <;> omega
    unfold f at w
    split at w <;> split at w
    · exact ix w
    · rename_i _ u; have := high j (mem_range.mp hj) u; omega
    · rename_i u _; have := high i (mem_range.mp hi) u; omega
    exact ix (Nat.eq_of_mul_eq_mul_right l w)
  have c := card_le_card (show (range n).image f ⊆ used a n from image_subset_iff.mpr fun i h => co i (mem_range.mp h))
  rw [card_image_of_injOn inj,card_range] at c
  have d : (used a n).card ≤ (Ioo 0 n).card := card_image_le
  simp only [Nat.card_Ioo] at d
  omega

theorem gap (n : ℕ) (l : 0<n) : ∃ r, 2^r≤n ∧ n<2^(r+1) :=
  ⟨Nat.log 2 n,Nat.pow_log_le_self _ l.ne',Nat.lt_pow_succ_log_self (by decide) _⟩

theorem power (h : Rule a) {n} (hn : 0<n) {j : ℕ} (hj : a n=2^j) : a n=n := by
  induction n using Nat.strongRecOn generalizing j with
  | ind n ih =>
    obtain ⟨r,l,b⟩ := gap n hn
    rcases l.eq_or_lt with e|e
    · rw [← e,h.1]
    obtain ⟨m,t,w⟩ := h.2 r n e b
    rw [w] at hj
    have := Nat.two_pow_pos r
    rw [pow_succ'] at b
    obtain ⟨d,_,p⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hj ▸ dvd_mul_left (a (n-2^r)) m : a (n-2^r) ∣ 2^j)
    obtain ⟨u,_,q⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hj ▸ dvd_mul_right m (a (n-2^r)) : m ∣ 2^j)
    have v := ih (n-2^r) (by omega) (by omega) p
    have f := small h (L:=2^r) (by omega : n=2^r+(n-2^r)) (by omega) (by omega) v t
    have g : u<r+1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by rwa [← q,pow_succ'])
    have a₁ : 2^u ≤ 2^r := Nat.pow_le_pow_right (by decide) (by omega)
    have z := member (a:=a) (Nat.two_pow_pos u) (by omega : 2^u<n)
    rw [h.1,← q] at z
    exact (t.1.2.1 z).elim

theorem OMA.solution : type_of% @OMA.S_oeis_a367408.main := by
  refine ⟨⟨_,existsRule⟩,fun a h => ?_⟩
  have pos {n} (t : 0<n) : 0<a n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      obtain ⟨r,l,b⟩ := gap n t
      rcases l.eq_or_lt with e|e
      · rw [← e,h.1]; exact Nat.two_pow_pos _
      obtain ⟨m,q,w⟩ := h.2 r n e b
      rw [w]
      have := Nat.two_pow_pos r
      exact Nat.mul_pos q.1.1 (ih _ (by omega) (by omega))
  have diff {i j} (t : 0<i) (p : i<j) : a i ≠ a j := by
    intro e
    obtain ⟨r,l,b⟩ := gap j (by omega)
    rcases l.eq_or_lt with f|f
    · rw [← f,h.1] at e
      have := power h t e
      omega
    obtain ⟨m,q,w⟩ := h.2 r j f b
    exact q.1.2.2 (by rw [← w,← e]; exact member t p)
  have inj : Set.InjOn a (Set.Ici 1) := fun _ u _ v e => le_antisymm
    (le_of_not_gt fun l => diff v l e.symm) (le_of_not_gt fun l => diff u l e)
  refine ⟨fun _ u => pos u,inj,fun x l => ?_⟩
  by_contra skip
  -- At each index 2^(r+1)+1 the prior factor is 1, so a missing
  -- number bounds infinitely many distinct outputs.
  let f (r : ℕ) := 2^(r+1)+1
  have low (r) : a (f r) ≤ x := by
    have g := Nat.two_pow_pos r
    have b : f r<2^(r+1+1) := by unfold f; rw [pow_succ,pow_succ]; omega
    obtain ⟨m,t,w⟩ := h.2 (r+1) (f r) (Nat.lt_succ_self _) b
    have p : a (f r-2^(r+1))=1 := by simpa [f] using h.1 0
    have k : x ∉ used a (f r) := by
      intro u
      obtain ⟨i,v,e⟩ := mem_image.mp u
      exact skip ⟨i,(mem_Ioo.mp v).1,e⟩
    rw [w,p,mul_one]
    exact t.2 ⟨l,k,by rwa [p,mul_one]⟩
  have u : Function.Injective (a ∘ f) := by
    intro i j e
    have p : f i=f j := inj (Nat.succ_pos _) (Nat.succ_pos _) e
    exact Nat.succ.inj (Nat.pow_right_injective (by decide : 1<2) (Nat.succ.inj p))
  exact Set.infinite_range_of_injective u ((Set.finite_Iic x).subset (by rintro _ ⟨i,rfl⟩; exact low i))
