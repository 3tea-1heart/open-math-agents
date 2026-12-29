import OMAReductions.R_arxiv_2107_09838_R1_H1_R2

-- Reduction arxiv-2107.09838.R1.H1.R2.H2.R1 of step arxiv-2107.09838.R1.H1.R2.H2
-- Credit: @czm111111

namespace OMA.R_arxiv_2107_09838_R1_H1_R2_H2_R1

open Finset

/-!
# Three-event correlation on the Boolean cube
Source https://arxiv.org/abs/2107.09838, equation (2.1).

We prove the unrestricted three-event inequality whenever the complement
of one lower event is a principal upper set. The other two lower events
can use every bit. The argument controls two different averages of a
cross-covariance by the covariance of the original functions.
-/

variable {d : ℕ} {E : ((Fin d → Bool) → ℝ) → ℝ}

private theorem avg_sub (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (f g : (Fin d → Bool) → ℝ) :
    E (fun x => f x - g x) = E f - E g := by
  rw [ev,ev,ev,sum_sub_distrib,sub_div]

private theorem avg_add (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (f g : (Fin d → Bool) → ℝ) :
    E (fun x => f x + g x) = E f + E g := by
  rw [ev,ev,ev,sum_add_distrib,add_div]

private theorem avg_mul (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (c : ℝ) (f : (Fin d → Bool) → ℝ) :
    E (fun x => c * f x) = c * E f := by
  rw [ev,ev,← mul_sum]
  ring

private theorem avg_times (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (f : (Fin d → Bool) → ℝ) (c : ℝ) :
    E (fun x => f x * c) = E f * c := by
  rw [ev,ev,← sum_mul]
  ring

private theorem avg_const (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (c : ℝ) : E (fun _ => c) = c := by
  rw [ev]
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
  push_cast
  field_simp

private theorem avg_le (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) {f g : (Fin d → Bool) → ℝ} (h : ∀ x, f x ≤ g x) :
    E f ≤ E g := by
  rw [ev,ev]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

private theorem avg_nn (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) {f : (Fin d → Bool) → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ E f := by
  rw [ev]
  exact div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

private theorem avg_flip (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (f : (Fin d → Bool) → (Fin d → Bool) → ℝ) :
    E (fun x => E (f x)) = E (fun y => E (fun x => f x y)) := by
  simp_rw [ev,← sum_div]
  rw [sum_comm]

/-- Harris for nonnegative antitone functions. As in the parent file,
use the four functions theorem, here with real functions in place of sets. -/
private theorem harris (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (f g : (Fin d → Bool) → ℝ)
    (hn : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 ≤ g x) (hf : Antitone f) (hg : Antitone g) :
    E f * E g ≤ E (fun x => f x * g x) := by
  have h := four_functions_theorem_univ f g (fun x => f x * g x) (fun _ => (1:ℝ))
    hn hm (fun x => mul_nonneg (hn x) (hm x)) (fun _ => zero_le_one)
    (fun x y => by
      rw [mul_one]
      exact mul_le_mul (hf inf_le_left) (hg inf_le_right) (hm _) (hn _))
  simp at h
  rw [ev,ev,ev,div_mul_div_comm]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (mul_assoc ..)

variable {u : (Fin d → Bool)} {M : (Fin d → Bool) → (Fin d → Bool) → (Fin d → Bool)}

private theorem mix_left (row : ∀ (x y : Fin d → Bool) i, M x y i = if u i then x i else y i) (y) : Monotone (fun x => M x y) := by
  intro a b h i
  simp only [row]
  split
  · exact h i
  · exact le_rfl

private theorem mix_right (row : ∀ (x y : Fin d → Bool) i, M x y i = if u i then x i else y i) (x) : Monotone (M x) := by
  intro a b h i
  simp only [row]
  split
  · exact le_rfl
  · exact h i

private theorem mix_avg (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (row : ∀ (x y : Fin d → Bool) i, M x y i = if u i then x i else y i) (f : (Fin d → Bool) → ℝ) :
    E (fun x => E (fun y => f (M x y))) = E f := by
  let T := fun (a : (Fin d → Bool) × (Fin d → Bool)) => (M a.1 a.2,M a.2 a.1)
  have inv : Function.Involutive T := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> simp only [T,row] <;> cases u i <;> rfl
  have h := Equiv.sum_comp (inv.toPerm T) (fun a => f a.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  have hh : E (fun x => E (fun y => f (M x y))) = E (fun x => E (fun _ => f x)) := by
    simp_rw [ev,← sum_div]
    exact congrArg (fun z => z / (2:ℝ)^d / (2:ℝ)^d) h
  simpa only [avg_const ev] using hh

/-- Both the diagonal and independent averages of K are bounded by
the covariance on the full cube. -/
private theorem kernel_bounds (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (row : ∀ (x y : Fin d → Bool) i, M x y i = if u i then x i else y i)
    (f g : (Fin d → Bool) → ℝ)
    (hn : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 ≤ g x) (hf : Antitone f) (hg : Antitone g) :
    let k := fun x y => E (fun z => f (M x z) * g (M y z)) -
      E (fun z => f (M x z)) * E (fun z => g (M y z))
    let G := E (fun x => f x * g x) - E f * E g
    (∀ x y, 0 ≤ k x y) ∧ E (fun x => k x x) ≤ G ∧ E (fun x => E (k x)) ≤ G := by
  intro k G
  have nonneg (x y) : 0 ≤ k x y :=
    sub_nonneg.mpr (harris ev _ _ (fun _ => hn _) (fun _ => hm _)
      (hf.comp_monotone (mix_right row x)) (hg.comp_monotone (mix_right row y)))
  let B := fun x => E (fun z => f (M x z))
  let C := fun x => E (fun z => g (M x z))
  have b0 : E B = E f := mix_avg ev row f
  have c0 : E C = E g := mix_avg ev row g
  have fg := mix_avg ev row (fun x => f x * g x)
  refine ⟨nonneg,?_,?_⟩
  · have low : E B * E C ≤ E (fun x => B x * C x) := by
      refine harris ev B C (fun _ => avg_nn ev (fun _ => hn _))
        (fun _ => avg_nn ev (fun _ => hm _)) (fun _ _ h => ?_) (fun _ _ h => ?_)
      · exact avg_le ev fun z => hf (mix_left row z h)
      · exact avg_le ev fun z => hg (mix_left row z h)
    rw [b0,c0] at low
    unfold k G
    rw [avg_sub ev,fg]
    exact sub_le_sub_left low _
  · have e (x) : E (k x) =
        E (fun z => f (M x z) * E (fun y => g (M y z))) - B x * E C := by
      unfold k
      rw [avg_sub ev,avg_mul ev,avg_flip ev (fun y z => f (M x z) * g (M y z))]
      simp_rw [avg_mul ev]
      rfl
    have h (z) :
        E (fun x => f (M x z)) * E (fun y => g (M y z)) ≤
          E (fun x => f (M x z) * g (M x z)) :=
      harris ev _ _ (fun _ => hn _) (fun _ => hm _)
        (hf.comp_monotone (mix_left row z)) (hg.comp_monotone (mix_left row z))
    simp_rw [e]
    rw [avg_sub ev,avg_times ev,b0,c0]
    unfold G
    refine sub_le_sub ?_ le_rfl
    rw [avg_flip ev (fun x z => f (M x z) * E (fun y => g (M y z))),
      ← fg,avg_flip ev (fun x z => f (M x z) * g (M x z))]
    simp_rw [avg_times ev]
    exact avg_le ev h

/-- Retain a row and a column of a nonnegative array. The corner
counted a second time is paid for by the diagonal bound. -/
private theorem corner_bound (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (I : (Fin d → Bool) → ℝ) (K : (Fin d → Bool) → (Fin d → Bool) → ℝ)
    (G : ℝ) (Gd : E (fun x => K x x) ≤ G) (Gi : E (fun x => E (K x)) ≤ G)
    (kn : ∀ x y, 0 ≤ K x y) (flag : ∀ x, I x = 0 ∨ I x = 1)
    (corner : ∀ x y, I x = 1 → I y = 1 → K x y = K x x) :
    E (fun x => I x * E (K x)) +
      E (fun y => I y * E (fun x => K x y)) ≤ (1+E I) * G := by
  have cut (x y) : I x * K x y + I y * K x y ≤ K x y + I y * K x x := by
    rcases flag x with hx|hx <;> rcases flag y with hy|hy
    · simp [hx,hy,kn]
    · simp [hx,hy,kn]
    · simp [hx,hy]
    · simp [hx,hy,corner x y hx hy]
  have cmp (x) : I x * E (K x) + E (fun y => I y * K x y) ≤ E (K x) + E I * K x x := by
    have h := avg_le ev (f := fun y => I x * K x y + I y * K x y)
      (g := fun y => K x y + I y * K x x) (cut x)
    rw [avg_add ev,avg_mul ev,avg_add ev,avg_times ev] at h
    exact h
  have h := avg_le ev (f := fun x => I x * E (K x) + E (fun y => I y * K x y))
    (g := fun x => E (K x) + E I * K x x) cmp
  rw [avg_add ev,avg_add ev,avg_mul ev,avg_flip ev (fun x y => I y * K x y)] at h
  simp_rw [avg_mul ev] at h
  have pos : 0 ≤ E I := avg_nn ev fun x => by rcases flag x with e|e <;> norm_num [e]
  rw [add_mul,one_mul]
  exact h.trans (add_le_add Gi (mul_le_mul_of_nonneg_left Gd pos))

private theorem row_bound (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (row : ∀ (x y : Fin d → Bool) i, M x y i = if u i then x i else y i) (I : (Fin d → Bool) → ℝ)
    (flag : ∀ x, I x = 0 ∨ I x = 1)
    (fixed : ∀ x z, I (M x z) = I x)
    (top : ∀ x y z, I x = 1 → M y z ≤ M x z)
    (f g : (Fin d → Bool) → ℝ) (hn : ∀ x, 0 ≤ f x) (hg : Antitone g) :
    let k := fun x y => E (fun z => f (M x z) * g (M y z)) -
      E (fun z => f (M x z)) * E (fun z => g (M y z))
    E (fun x => I x * (f x * g x)) - E (fun x => I x * f x) * E g ≤
      E (fun x => I x * E (k x)) := by
  intro k
  have cmp (x) :
      I x * E (fun z => f (M x z) * g (M x z)) -
        I x * E (fun z => f (M x z)) * E g ≤ I x * E (k x) := by
    rcases flag x with hy | hy
    · simp [hy]
    rw [hy, one_mul, one_mul, one_mul]
    unfold k
    rw [avg_sub ev,avg_mul ev,mix_avg ev row g]
    refine sub_le_sub ?_ le_rfl
    have low (y) : E (fun z => f (M x z) * g (M x z)) ≤
        E (fun z => f (M x z) * g (M y z)) :=
      avg_le ev fun z => mul_le_mul_of_nonneg_left (hg (top x y z hy)) (hn _)
    have all := avg_le ev (f := fun _ => E (fun z => f (M x z) * g (M x z)))
      (g := fun y => E (fun z => f (M x z) * g (M y z))) low
    rwa [avg_const ev] at all
  have weight (v : (Fin d → Bool) → ℝ) :
      E (fun x => I x * E (fun z => v (M x z))) = E (fun x => I x * v x) := by
    have h := mix_avg ev row (fun x => I x * v x)
    simp_rw [fixed,avg_mul ev] at h
    exact h
  have h := avg_le ev
    (f := fun x => I x * E (fun z => f (M x z) * g (M x z)) -
        I x * E (fun z => f (M x z)) * E g)
    (g := fun x => I x * E (k x)) cmp
  rwa [avg_sub ev,avg_times ev,weight f,weight (fun z => f z * g z)] at h

/-- The two-function covariance estimate behind principal exclusions.
The functions need not be indicators. -/
theorem principal_bound (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (u : (Fin d → Bool))
    (I : (Fin d → Bool) → ℝ) (hI : ∀ x, (u ≤ x → I x = 1) ∧ (¬u ≤ x → I x = 0))
    (f g : (Fin d → Bool) → ℝ)
    (hn : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 ≤ g x) (hf : Antitone f) (hg : Antitone g) :
    2 * E (fun x => I x * (f x * g x)) -
      (E (fun x => I x * f x) * E g + E (fun x => I x * g x) * E f) ≤
      (1 + E I) * (E (fun x => f x * g x) - E f * E g) := by
  classical
  let M := fun (x y : (Fin d → Bool)) i => if u i then x i else y i
  have row : ∀ (x y : (Fin d → Bool)) i, M x y i = if u i then x i else y i :=
    fun _ _ _ => rfl
  have spec (x) : I x = if u ≤ x then 1 else 0 := by
    split
    · apply (hI x).1; assumption
    · apply (hI x).2; assumption
  have flag (x) : I x = 0 ∨ I x = 1 := by rw [spec]; split <;> simp
  have fixed (x z) : I (M x z) = I x := by
    have e : u ≤ M x z ↔ u ≤ x := by
      constructor
      · intro h i
        have hh := h i
        cases h' : u i <;> simp [M,h'] at hh ⊢
        exact hh
      · intro h i
        have hh := h i
        cases h' : u i <;> simp [M,h'] at hh ⊢
        exact hh
    simp only [spec,e]
  have top (x y z) (h : I x = 1) : M y z ≤ M x z := by
    have ux : u ≤ x := by simpa [spec] using h
    intro i
    have hi := ux i
    rw [row,row]
    split
    · rename_i e
      rw [e] at hi
      exact le_trans (show y i ≤ true from Bool.le_true _) hi
    · exact le_rfl
  let K := fun x y => E (fun z => f (M x z) * g (M y z)) -
    E (fun z => f (M x z)) * E (fun z => g (M y z))
  have corner (x y) (hx : I x = 1) (hy : I y = 1) : K x y = K x x := by
    have e : M y = M x := funext fun z => le_antisymm (top x y z hx) (top y x z hy)
    unfold K
    rw [e]
  obtain ⟨nn,diag,indep⟩ := kernel_bounds ev row f g hn hm hf hg
  have bound := corner_bound ev I K _ diag indep nn flag corner
  have l :
      E (fun x => I x * (f x * g x)) - E (fun x => I x * f x) * E g ≤ E (fun x => I x * E (K x)) :=
    row_bound ev row I flag fixed top f g hn hg
  have flip (y x) :
      E (fun z => g (M y z) * f (M x z)) -
        E (fun z => g (M y z)) * E (fun z => f (M x z)) = K x y := by
    unfold K
    simp only [mul_comm]
  have r := row_bound ev row I flag fixed top g f hm hf
  dsimp only at r
  simp_rw [flip,show ∀ x, g x * f x = f x * g x from fun x => mul_comm ..] at r
  linarith only [l,r,bound]

/-- A dimension-free case of the three-event inequality. There are
no boundary, covariance or influence assumptions in this result. -/
theorem principal_exclusion (A B C : Set (Fin d → Bool)) (u : (Fin d → Bool))
    (excl : ∀ x, x ∉ A ↔ u ≤ x) (hb : IsLowerSet B) (hc : IsLowerSet C) :
    let p := fun X : Set (Fin d → Bool) => (∑ x, X.indicator (fun _ => (1:ℝ)) x) / (2:ℝ)^d
    0 ≤ 2 * p (A ∩ (B ∩ C)) -
       (p (A ∩ B) * p C + p (A ∩ C) * p B + p (B ∩ C) * p A) + p A * p B * p C := by
  classical
  intro p
  let I := fun x => if u ≤ x then (1:ℝ) else 0
  let E := fun f : (Fin d → Bool) → ℝ => (∑ x, f x) / (2:ℝ)^d
  let L := fun X : Set (Fin d → Bool) => X.indicator (fun _ => (1:ℝ))
  have ev (f) : E f = (∑ x, f x) / (2:ℝ)^d := rfl
  have nn (X x) : 0 ≤ L X x := by
    by_cases h : x ∈ X <;> simp [L,h]
  have anti (X) (h : IsLowerSet X) : Antitone (L X) := by
    intro x y xy
    by_cases hy : y ∈ X
    · simp [L,hy,h xy hy]
    · simpa [L,hy] using nn X x
  have hit (X Y : Set (Fin d → Bool)) : (fun x => L X x * L Y x) = L (X ∩ Y) := by
    funext x
    by_cases hx : x ∈ X <;> by_cases hy : x ∈ Y <;> simp [L,hx,hy]
  have sub (X : Set (Fin d → Bool)) : E (fun x => I x * L X x) = p X - p (A ∩ X) := by
    have eq : (fun x => I x * L X x) = (fun x => L X x - L (A ∩ X) x) := by
      funext x
      by_cases h : x ∈ A
      · have h' : ¬u ≤ x := fun k => (excl x).mpr k h
        by_cases m : x ∈ X <;> simp [I,h',L,h,m]
      · by_cases m : x ∈ X <;> simp [I,(excl x).mp h,L,h,m]
    rw [eq,avg_sub ev]

  have all : E I = 1 - p A := by
    have eq : I = (fun x => 1 - L A x) := by
      funext x
      by_cases h : x ∈ A
      · have h' : ¬u ≤ x := fun k => (excl x).mpr k h
        simp [I,h',L,h]
      · simp [I,(excl x).mp h,L,h]
    rw [eq,avg_sub ev,avg_const ev]

  have res := principal_bound ev u I (fun _ => ⟨fun h => if_pos h,fun h => if_neg h⟩)
    (L B) (L C) (nn B) (nn C) (anti B hb) (anti C hc)
  have inter (x) : L B x * L C x = L (B ∩ C) x := congrFun (hit B C) x
  simp_rw [inter,sub,all] at res
  change 2 * (p (B ∩ C) - p (A ∩ (B ∩ C))) -
    ((p B - p (A ∩ B)) * p C + (p C - p (A ∩ C)) * p B) ≤
    (1 + (1 - p A)) * (p (B ∩ C) - p B * p C) at res
  linarith only [res]

/-- The canonical forbidden masks of a lower set. -/
private theorem minimal_masks (A : Set (Fin d → Bool)) (ha : IsLowerSet A) :
    ∃ S : Finset (Fin d → Bool),
      (∀ x, x ∉ A ↔ ∃ u ∈ S, u ≤ x) ∧
      (∀ u ∈ S, u ∉ A ∧ ∀ x ≤ u, x ∉ A → u ≤ x) := by
  classical
  let S := univ.filter fun u => u ∉ A ∧ ∀ x ≤ u, x ∉ A → u ≤ x
  have e (u) : u ∈ S ↔ u ∉ A ∧ ∀ x ≤ u, x ∉ A → u ≤ x := by simp [S]
  refine ⟨S, ?_, fun u hu => (e u).mp hu⟩
  intro x
  constructor
  · intro hx
    let T := univ.filter fun u => u ∉ A ∧ u ≤ x
    have m (u) : u ∈ T ↔ u ∉ A ∧ u ≤ x := by simp [T]
    obtain ⟨u,hu,h⟩ := exists_minimal (show T.Nonempty from ⟨x,(m x).mpr ⟨hx,le_rfl⟩⟩)
    obtain ⟨na,le⟩ := (m u).mp hu
    exact ⟨u,(e u).mpr ⟨na,fun v vu nv => h ((m v).mpr ⟨nv,vu.trans le⟩) vu⟩,le⟩
  · rintro ⟨u,hu,le⟩ hx
    exact ((e u).mp hu).1 (ha le hx)

private theorem other_colors (A B C : Set (Fin d → Bool))
    (S : Finset (Fin d → Bool))
    (minimal : ∀ u ∈ S, u ∉ A ∧ ∀ x ≤ u, x ∉ A → u ≤ x)
    (sat : ∀ x, x ∉ A → ∃ y ≤ x, y ∉ A ∧ y ∈ B ∧ y ∈ C) :
    ∀ u ∈ S, u ∈ B ∩ C := by
  intro u hu
  obtain ⟨a,m⟩ := minimal u hu
  obtain ⟨y,le,n,b,c⟩ := sat u a
  rw [le_antisymm (m _ le n) le]
  exact ⟨b,c⟩

/-- Sperner applied to all three colors together. -/
private theorem width (S : Finset (Fin d → Bool))
    (anti : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → x = y) :
    S.card ≤ d.choose (d / 2) := by
  classical
  let F := fun x : (Fin d → Bool) => univ.filter fun i => x i = true
  have back (x y) (h : F x ⊆ F y) : x ≤ y := by
    intro i
    cases e : x i
    · exact Bool.false_le _
    · have ey : y i = true := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ i,e⟩))).2
      rw [ey]
  have inj : Function.Injective F := fun _ _ h =>
    le_antisymm (back _ _ (le_of_eq h)) (back _ _ (le_of_eq h.symm))
  have a : IsAntichain (· ⊆ ·) (↑(S.image F) : Set (Finset (Fin d))) := by
    intro u hu v hv ne le
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact ne (congrArg F (anti _ hx _ hy (back _ _ le)))
  simpa only [card_image_of_injective S inj,Fintype.card_fin] using a.sperner

private theorem two_masks (A : Set (Fin d → Bool)) (u v : (Fin d → Bool))
    (ex : ∀ x, x ∉ A ↔ u ≤ x ∨ v ≤ x) (T : Set (Fin d → Bool)) :
    let p := fun X : Set (Fin d → Bool) => (∑ x, X.indicator (fun _ => (1:ℝ)) x) / (2:ℝ)^d
    let F := fun w : (Fin d → Bool) => {x | w ≤ x}
    p (A ∩ T) = p T - p (F u ∩ T) - p (F v ∩ T) + p (F (u ⊔ v) ∩ T) := by
  classical
  intro p F
  unfold p
  rw [← sub_div,← sub_div,← add_div,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  have e : x ∈ A ↔ ¬(u ≤ x ∨ v ≤ x) := by rw [← ex,not_not]
  by_cases h : u ≤ x <;> by_cases g : v ≤ x <;> by_cases t : x ∈ T <;>
    norm_num [e,F,h,g,t,sup_le_iff,Set.indicator]

private theorem three_masks (A B C : Set (Fin d → Bool))
    (hb : IsLowerSet B) (hc : IsLowerSet C)
    (S : Finset (Fin d → Bool))
    (reprA : ∀ x, x ∉ A ↔ ∃ u ∈ S, u ≤ x)
    (minimal : ∀ u ∈ S, u ∉ A ∧ ∀ x ≤ u, x ∉ A → u ≤ x)
    (inside : ∀ u ∈ S, u ∈ B ∩ C) :
    let p := fun X : Set (Fin d → Bool) => (∑ x, X.indicator (fun _ => (1:ℝ)) x) / (2:ℝ)^d
    let F := fun w : (Fin d → Bool) => {x | w ≤ x}
    let G := p (B ∩ C) - p B * p C
    let W := fun w => 2 * p (F w ∩ (B ∩ C)) - p (F w ∩ B) * p C - p (F w ∩ C) * p B - p (F w) * G
    (∀ u v, u ∈ B ∩ C → v ∈ B ∩ C → ¬u ≤ v → ¬v ≤ u → W u + W v ≤ G + W (u ⊔ v)) →
    p (B ∩ (C ∩ A)) * p B < p (B ∩ C) * p (B ∩ A) →
    2 * p (A ∩ (B ∩ C)) -
       (p (A ∩ B) * p C + p (A ∩ C) * p B + p (B ∩ C) * p A) + p A * p B * p C < 0 →
    3 ≤ S.card := by
  classical
  intro p F G W overlap cond neg
  by_contra! h
  have cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases cases with e|e|e
  · have univA : A = Set.univ := by
      ext x
      have ax := reprA x
      simp only [card_eq_zero.mp e,notMem_empty,false_and,exists_false] at ax
      exact iff_of_true (not_not.mp ax.mp) (Set.mem_univ x)
    rw [univA,Set.inter_univ,Set.inter_univ,mul_comm (p (B ∩ C))] at cond
    exact lt_irrefl _ cond
  · obtain ⟨u,rfl⟩ := card_eq_one.mp e
    exact (not_lt.mpr (principal_exclusion A B C u (fun x => by simpa using reprA x) hb hc)) neg
  · obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp e
    have hu : u ∈ ({u,v} : Finset (Fin d → Bool)) := by simp
    have hv : v ∈ ({u,v} : Finset (Fin d → Bool)) := by simp
    have uv : ¬u ≤ v := fun le =>
      ne (le_antisymm le ((minimal v hv).2 u le (minimal u hu).1))
    have vu : ¬v ≤ u := fun le =>
      ne (le_antisymm ((minimal u hu).2 v le (minimal v hv).1) le)
    have ov := overlap u v (inside u hu) (inside v hv) uv vu
    have ex : ∀ x, x ∉ A ↔ u ≤ x ∨ v ≤ x := fun x => by simpa using reprA x
    have tot : p Set.univ = 1 := by
      unfold p
      simp
    have a := two_masks A u v ex Set.univ
    change p (A ∩ Set.univ) = p Set.univ - p (F u ∩ Set.univ) - p (F v ∩ Set.univ) +
      p (F (u ⊔ v) ∩ Set.univ) at a
    simp only [Set.inter_univ,tot] at a
    have b := two_masks A u v ex B
    have c := two_masks A u v ex C
    have bc := two_masks A u v ex (B ∩ C)
    dsimp only [W,G] at ov
    rw [a] at neg
    dsimp only [p,F] at neg ov b c bc
    rw [b,c,bc] at neg
    linarith only [ov,neg]

private theorem intersection_masks (A B : Set (Fin d → Bool)) (S T : Finset (Fin d → Bool))
    (a : ∀ x, x ∉ A ↔ ∃ u ∈ S, u ≤ x)
    (b : ∀ x, x ∉ B ↔ ∃ u ∈ T, u ≤ x) :
    ∀ x, x ∉ A ∩ B ↔ ∃ u ∈ S ∪ T, u ≤ x := by
  classical
  intro x
  simp only [Set.mem_inter_iff,not_and_or,a,b,mem_union,or_and_right,exists_or]

private theorem inactive (A : Set (Fin d → Bool)) (S : Finset (Fin d → Bool))
    (a : ∀ x, x ∉ A ↔ ∃ u ∈ S, u ≤ x) (i : Fin d)
    (off : ∀ u ∈ S, u i = false) :
    let p := fun X : Set (Fin d → Bool) => (∑ x, X.indicator (fun _ => (1:ℝ)) x) / (2:ℝ)^d
    p (A ∩ {x | x i = false}) - p (A ∩ {x | x i = true}) = 0 := by
  classical
  intro p
  let f := fun x : (Fin d → Bool) => Function.update x i (!x i)
  have invol : Function.Involutive f := by
    intro x
    funext j
    by_cases h : j = i <;> simp [f,h]
  have up (x) (hx : x ∉ A) : f x ∉ A := by
    obtain ⟨u,hu,le⟩ := (a x).mp hx
    refine (a _).mpr ⟨u,hu,?_⟩
    intro j
    by_cases h : j = i
    · rw [h,off _ hu]
      exact Bool.false_le _
    · simpa [f,h] using le j
  have e (x) : f x ∈ A ↔ x ∈ A := by
    rw [← not_iff_not]
    exact ⟨fun h => by simpa [invol x] using up _ h,up x⟩
  let L := fun X : Set (Fin d → Bool) => X.indicator (fun _ => (1:ℝ))
  apply sub_eq_zero.mpr
  unfold p
  congr 1
  refine Fintype.sum_equiv (invol.toPerm f) _ _ ?_
  intro x
  change L _ x = L _ (f x)
  have eq : (f x) i = !x i := by simp [f]
  simp [L,Set.indicator,e,eq]

private theorem avoidance (A : Set (Fin d → Bool)) (S : Finset (Fin d → Bool))
    (a : ∀ x, x ∉ A ↔ ∃ u ∈ S, u ≤ x) :
    ∀ (D : Finset (Fin d → Bool)), (∀ x, x ∈ D ↔ ¬∃ u ∈ S, u ≤ x) →
    (∑ x, A.indicator (fun _ => (1:ℝ)) x) = D.card := by
  classical
  intro D ok
  have h : A = ↑D := by
    ext x
    rw [mem_coe,ok,← a,not_not]
  rw [h]
  simp [Set.indicator]

/-- A two-cylinder overlap estimate for a signed measure W on principal
upper sets. Each individual W is at most G by principal_exclusion. -/
def H1 : Prop := by
  classical
  exact ∀ (d : ℕ) (B C : Set (Fin d → Bool)),
    IsLowerSet B → IsLowerSet C →
    let p := fun X : Set (Fin d → Bool) => (∑ x, X.indicator (fun _ => (1:ℝ)) x) / (2:ℝ)^d
    let F := fun w : (Fin d → Bool) => {x | w ≤ x}
    let G := p (B ∩ C) - p B * p C
    let W := fun w => 2 * p (F w ∩ (B ∩ C)) - p (F w ∩ B) * p C - p (F w ∩ C) * p B - p (F w) * G
    ∀ u v, u ∈ B ∩ C → v ∈ B ∩ C → ¬u ≤ v → ¬v ≤ u → W u + W v ≤ G + W (u ⊔ v)

/-- An integer inequality for avoiding the edges of a three-colored
antichain. Each coordinate must occur in at least two of the colors. -/
def H2 : Prop := by
  classical
  exact ∀ (d : ℕ) (S T U : Finset (Fin d → Bool)),
    5 ≤ d → 3 ≤ S.card → 3 ≤ T.card → 3 ≤ U.card →
    S.card + T.card + U.card ≤ d.choose (d / 2) →
    Disjoint S T → Disjoint T U → Disjoint U S →
    IsAntichain (· ≤ ·) (↑(S ∪ T ∪ U) : Set (Fin d → Bool)) →
    (∀ i : Fin d, (∃ x ∈ S ∪ T, x i = true) ∧
      (∃ x ∈ T ∪ U, x i = true) ∧ (∃ x ∈ U ∪ S, x i = true)) →
    let n := fun V : Finset (Fin d → Bool) => (univ.filter fun x => ¬∃ u ∈ V, u ≤ x).card
    let N := 2 ^ d
    N * (n (S ∪ T) * n U + n (U ∪ S) * n T + n (T ∪ U) * n S) ≤
      2 * N^2 * n (S ∪ (T ∪ U)) + n S * n T * n U

theorem main : H1 → H2 → OMA.R_arxiv_2107_09838_R1_H1_R2.H2 := by
  set_option maxHeartbeats 1500000 in
  exact by
    classical
    intro pair count d A B C ha hb hc sat _ p Δ cond influence
    obtain ⟨sa,sb,sc⟩ := sat
    obtain ⟨ca,cb,cc⟩ := cond
    obtain ⟨S,a,ma⟩ := minimal_masks A ha
    obtain ⟨T,b,mb⟩ := minimal_masks B hb
    obtain ⟨U,c,mc⟩ := minimal_masks C hc
    have ia := other_colors A B C S ma sa
    have ib := other_colors B C A T mb sb
    have ic := other_colors C A B U mc sc
    by_contra! neg
    have nS := three_masks A B C hb hc S a ma ia (pair d B C hb hc) cb neg
    have nT : 3 ≤ T.card := by
      apply three_masks B C A hc ha T b mb ib (pair d C A hc ha) cc
      change 2 * p (B ∩ (C ∩ A)) - (p (B ∩ C) * p A + p (B ∩ A) * p C +
        p (C ∩ A) * p B) + p B * p C * p A < 0
      rw [show B ∩ (C ∩ A) = A ∩ (B ∩ C) by ac_rfl,Set.inter_comm B A,Set.inter_comm C A]
      linarith only [neg]
    have nU : 3 ≤ U.card := by
      apply three_masks C A B ha hb U c mc ic (pair d A B ha hb) ca
      change 2 * p (C ∩ (A ∩ B)) - (p (C ∩ A) * p B + p (C ∩ B) * p A +
        p (A ∩ B) * p C) + p C * p A * p B < 0
      rw [show C ∩ (A ∩ B) = A ∩ (B ∩ C) by ac_rfl,Set.inter_comm C A,Set.inter_comm C B]
      linarith only [neg]
    have st : Disjoint S T := disjoint_left.mpr fun x h k => (mb x k).1 (ia x h).1
    have tu : Disjoint T U := disjoint_left.mpr fun x h k => (mc x k).1 (ib x h).1
    have us : Disjoint U S := disjoint_left.mpr fun x h k => (ma x k).1 (ic x h).1
    have allmin (u) (hu : u ∈ S ∪ T ∪ U) :
        u ∉ A ∩ (B ∩ C) ∧ ∀ x ≤ u, x ∉ A ∩ (B ∩ C) → u ≤ x := by
      simp only [mem_union] at hu
      rcases hu with (h|h)|h
      · exact ⟨fun k => (ma u h).1 k.1,fun x le no =>
          (ma u h).2 x le fun k => no ⟨k,hb le (ia u h).1,hc le (ia u h).2⟩⟩
      · exact ⟨fun k => (mb u h).1 k.2.1,fun x le no =>
          (mb u h).2 x le fun k => no ⟨ha le (ib u h).2,k,hc le (ib u h).1⟩⟩
      · exact ⟨fun k => (mc u h).1 k.2.2,fun x le no =>
          (mc u h).2 x le fun k => no ⟨ha le (ic u h).1,hb le (ic u h).2,k⟩⟩
    have anti (x) (hx : x ∈ S ∪ T ∪ U) (y) (hy : y ∈ S ∪ T ∪ U) (le : x ≤ y) : x = y :=
      le_antisymm le ((allmin y hy).2 x le (allmin x hx).1)
    have w := width (S ∪ T ∪ U) anti
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨us.symm,tu⟩),card_union_of_disjoint st] at w
    have dim : 5 ≤ d := by
      by_contra! h
      interval_cases d <;> norm_num [Nat.choose] at w <;> omega
    have ab := intersection_masks A B S T a b
    have bc := intersection_masks B C T U b c
    have ca' := intersection_masks C A U S c a
    have occurs (i : Fin d) : (∃ x ∈ S ∪ T, x i = true) ∧
        (∃ x ∈ T ∪ U, x i = true) ∧ (∃ x ∈ U ∪ S, x i = true) := by
      have e (X Y : Set (Fin d → Bool)) (P Q : Finset (Fin d → Bool))
          (x : ∀ z, z ∉ X ↔ ∃ u ∈ P, u ≤ z)
          (y : ∀ z, z ∉ Y ↔ ∃ u ∈ Q, u ≤ z)
          (h : ¬∃ z ∈ P ∪ Q, z i = true) :
          Δ i X = 0 ∧ Δ i Y = 0 ∧ Δ i (X ∩ Y) = 0 := by
        have off (u) (hu : u ∈ P ∪ Q) : u i = false :=
          Bool.eq_false_iff.mpr (fun f => h ⟨u,hu,f⟩)
        exact ⟨inactive X P x i (fun u hu => off _ (mem_union_left _ hu)),
          inactive Y Q y i (fun u hu => off _ (mem_union_right _ hu)),
          inactive _ _ (intersection_masks X Y P Q x y) i off⟩
      have g := influence i
      refine ⟨?_,?_,?_⟩
      · by_contra h
        obtain ⟨h1,h2,h3⟩ := e A B S T a b h
        simp [h1,h2,h3] at g
      · by_contra h
        obtain ⟨h1,h2,h3⟩ := e B C T U b c h
        simp [h1,h2,h3] at g
      · by_contra h
        obtain ⟨h1,h2,h3⟩ := e C A U S c a h
        rw [Set.inter_comm] at h3
        simp [h1,h2,h3] at g
    have h := count d S T U dim nS nT nU w st tu us
      (fun x hx y hy ne le => ne (anti _ hx _ hy le)) occurs
    let D := fun V : Finset (Fin d → Bool) => univ.filter fun x => ¬∃ u ∈ V, u ≤ x
    have k (V : Finset (Fin d → Bool)) (x) : x ∈ D V ↔ ¬∃ u ∈ V, u ≤ x := by simp [D]
    have eq (X : Set (Fin d → Bool)) (V : Finset (Fin d → Bool))
        (rep : ∀ x, x ∉ X ↔ ∃ u ∈ V, u ≤ x) : p X = (D V).card / (2:ℝ)^d := by
      unfold p
      rw [avoidance _ _ rep _ (k V)]
    rw [Set.inter_comm A C,eq A S a,eq B T b,eq C U c,eq _ _ ab,eq _ _ bc,eq _ _ ca',
      eq _ _ (intersection_masks A (B ∩ C) S (T ∪ U) a bc)] at neg
    have real := Nat.cast_le (α := ℝ) |>.mpr h
    dsimp only at real
    push_cast at real
    unfold D at neg
    field_simp at neg
    linarith only [neg,real]

end OMA.R_arxiv_2107_09838_R1_H1_R2_H2_R1
