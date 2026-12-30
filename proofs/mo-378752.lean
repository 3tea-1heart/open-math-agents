import OMAStatements.S_mo_378752

open OMA.S_mo_378752

namespace WheelProof

theorem planarRays {n : ℕ} (pt : Fin n → Point) (c : Fin n) (T : Finset (Fin n))
    (h : ∀ j ∈ T, (pt j).1 ≠ (pt c).1) :
    SurroundsAt pt c T ↔ Surrounds (plusRays pt c T) (minusRays pt c T) := by
  classical
  have factor (j : Fin n) (hj : j ∈ T) (a b : ℝ) :
      evaluate pt c j a b = ((pt j).1 - (pt c).1) * (a + b * ordinate pt c j) := by
    have hx : (pt j).1 - (pt c).1 ≠ 0 := sub_ne_zero.mpr (h j hj)
    unfold evaluate ordinate
    field_simp
  constructor
  · intro hs a b hab
    obtain ⟨j, hj, hp⟩ := hs a b hab
    rw [factor j hj] at hp
    rcases lt_or_gt_of_ne (h j hj) with hx | hx
    · right
      refine ⟨ordinate pt c j, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hx⟩, rfl⟩, ?_⟩
      exact ((mul_pos_iff.mp hp).resolve_left (fun H => (not_lt_of_gt (sub_neg.mpr hx)) H.1)).2
    · left
      refine ⟨ordinate pt c j, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hx⟩, rfl⟩, ?_⟩
      exact ((mul_pos_iff.mp hp).resolve_right (fun H => (not_lt_of_gt (sub_pos.mpr hx)) H.1)).2
  · intro hs a b hab
    rcases hs a b hab with ⟨t, ht, hp⟩ | ⟨t, ht, hp⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hj, hx⟩ := Finset.mem_filter.mp hj
      exact ⟨j, hj, by rw [factor j hj]; exact mul_pos (sub_pos.mpr hx) hp⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hj, hx⟩ := Finset.mem_filter.mp hj
      exact ⟨j, hj, by rw [factor j hj]; exact mul_pos_of_neg_of_neg (sub_neg.mpr hx) hp⟩

theorem rayCriterion (P M : Finset ℝ) :
    Surrounds P M ↔
      (∃ p ∈ P, ∃ m ∈ M, p < m) ∧ (∃ m ∈ M, ∃ p ∈ P, m < p) := by
  classical
  constructor
  · intro h
    have hP : P.Nonempty := by
      simpa [Finset.Nonempty, show ¬ (1 : ℝ) < 0 by norm_num] using h 1 0 (Or.inl one_ne_zero)
    have hM : M.Nonempty := by
      simpa [Finset.Nonempty, show ¬ (1 : ℝ) < 0 by norm_num] using h (-1) 0 (Or.inl (neg_ne_zero.mpr one_ne_zero))
    constructor
    · let p := P.min' hP
      have hp : p ∈ P := Finset.min'_mem P hP
      rcases h p (-1) (Or.inr (neg_ne_zero.mpr one_ne_zero)) with ⟨x, hx, H⟩ | ⟨m, hm, H⟩
      · have hpx : p ≤ x := Finset.min'_le P x hx
        exfalso
        linarith
      · exact ⟨p, hp, m, hm, by linarith⟩
    · let m := M.min' hM
      have hm : m ∈ M := Finset.min'_mem M hM
      rcases h (-m) 1 (Or.inr one_ne_zero) with ⟨p, hp, H⟩ | ⟨x, hx, H⟩
      · exact ⟨m, hm, p, hp, by linarith⟩
      · have hmx : m ≤ x := Finset.min'_le M x hx
        exfalso
        linarith
  · rintro ⟨⟨p₁, hp₁, m₂, hm₂, h₁⟩, ⟨m₁, hm₁, p₂, hp₂, h₂⟩⟩ a b hab
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · by_cases H : 0 < a + b * p₁
      · exact Or.inl ⟨p₁, hp₁, H⟩
      · exact Or.inr ⟨m₂, hm₂, by linarith [mul_lt_mul_of_neg_left h₁ hb]⟩
    · have ha : a ≠ 0 := hab.resolve_right (not_not_intro rfl)
      rcases lt_or_gt_of_ne ha with ha | ha
      · exact Or.inr ⟨m₁, hm₁, by simpa using ha⟩
      · exact Or.inl ⟨p₁, hp₁, by simpa using ha⟩
    · by_cases H : 0 < a + b * p₂
      · exact Or.inl ⟨p₂, hp₂, H⟩
      · exact Or.inr ⟨m₁, hm₁, by linarith [mul_lt_mul_of_pos_left h₂ hb]⟩

theorem rayPatterns {X Y : Finset ℝ} (h : Surrounds X Y) :
    (∃ y ∈ Y, ∃ l ∈ X, ∃ r ∈ X, l < y ∧ y < r) ∨
    (∃ y ∈ X, ∃ l ∈ Y, ∃ r ∈ Y, l < y ∧ y < r) ∨
    (∃ l ∈ X ∩ Y, ∃ r ∈ X ∩ Y, l < r) := by
  classical
  obtain ⟨⟨p, hp, m', hm', h₁⟩, ⟨m, hm, p', hp', h₂⟩⟩ := (rayCriterion X Y).mp h
  rcases lt_trichotomy p m with hl | rfl | hl
  · exact Or.inl ⟨m, hm, p, hp, p', hp', hl, h₂⟩
  · rcases lt_trichotomy p' m' with hr | rfl | hr
    · exact Or.inr (Or.inl ⟨p', hp', p, hm, m', hm', h₂, hr⟩)
    · exact Or.inr (Or.inr ⟨p, Finset.mem_inter.mpr ⟨hp, hm⟩, p',
        Finset.mem_inter.mpr ⟨hp', hm'⟩, h₁⟩)
    · exact Or.inl ⟨m', hm', p, hp, p', hp', h₁, hr⟩
  · exact Or.inr (Or.inl ⟨p, hp, m, hm, m', hm', hl, h₁⟩)

theorem bestEnds {P : Finset ℝ} (w : ℝ → ℝ) {y l r : ℝ}
    (hl : l ∈ P) (hr : r ∈ P) (hly : l < y) (hyr : y < r) :
    ∃ a b, BestEnds P w y a b := by
  classical
  obtain ⟨a, ha, hm₁⟩ := Finset.exists_min_image (P.filter fun x => x < y) w
    ⟨l, Finset.mem_filter.mpr ⟨hl, hly⟩⟩
  obtain ⟨b, hb, hm₂⟩ := Finset.exists_min_image (P.filter fun x => y < x) w
    ⟨r, Finset.mem_filter.mpr ⟨hr, hyr⟩⟩
  exact ⟨a, b, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1,
    (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2,
    fun x hx hxy => hm₁ x (Finset.mem_filter.mpr ⟨hx, hxy⟩),
    fun x hx hyx => hm₂ x (Finset.mem_filter.mpr ⟨hx, hyx⟩)⟩

theorem bestLines {D : Finset ℝ} (w : ℝ → ℝ) {l r : ℝ}
    (hl : l ∈ D) (hr : r ∈ D) (h : l < r) :
    ∃ a b, BestLines D w a b := by
  classical
  let F := (D ×ˢ D).filter fun z => z.1 < z.2
  obtain ⟨⟨a,b⟩, hab, hmin⟩ := Finset.exists_min_image F (fun z => w z.1 + w z.2)
    ⟨(l,r), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hl, hr⟩, h⟩⟩
  obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp hab
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
  exact ⟨a, b, ha, hb, hlt, fun x hx z hz h => hmin (x,z)
    (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hz⟩, h⟩)⟩

theorem twoCost {S : Finset ℝ} (w : ℝ → ℝ) (hw : ∀ x, 0 ≤ w x)
    {l r : ℝ} (hl : l ∈ S) (hr : r ∈ S) (h : l < r) :
    w l + w r ≤ ∑ x ∈ S, w x := by
  classical
  have hs : ({l,r} : Finset ℝ) ⊆ S := by simpa [Finset.insert_subset_iff] using And.intro hl hr
  have H := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hs (fun x _ _ => hw x)
  simpa [Finset.sum_pair h.ne] using H

theorem oneCost {S : Finset ℝ} (w : ℝ → ℝ) (hw : ∀ x, 0 ≤ w x)
    {y : ℝ} (hy : y ∈ S) : w y ≤ ∑ x ∈ S, w x :=
  Finset.single_le_sum (fun x _ => hw x) hy

theorem tripleCandidate {P X Y : Finset ℝ} {wp wm : ℝ → ℝ}
    (hp : ∀ x, 0 ≤ wp x) (hm : ∀ x, 0 ≤ wm x)
    (hX : X ⊆ P) {y l r : ℝ} (hy : y ∈ Y) (hl : l ∈ X) (hr : r ∈ X)
    (hly : l < y) (hyr : y < r) :
    ∃ a b, BestEnds P wp y a b ∧ Surrounds {a,b} {y} ∧
      rayCost wp wm {a,b} {y} ≤ rayCost wp wm X Y := by
  classical
  obtain ⟨a,b,H⟩ := bestEnds wp (hX hl) (hX hr) hly hyr
  obtain ⟨ha,hb,hay,hyb,hmin₁,hmin₂⟩ := H
  refine ⟨a,b,⟨ha,hb,hay,hyb,hmin₁,hmin₂⟩, (rayCriterion _ _).mpr ⟨?_, ?_⟩, ?_⟩
  · exact ⟨a, by simp, y, by simp, hay⟩
  · exact ⟨y, by simp, b, by simp, hyb⟩
  · have ha' := hmin₁ l (hX hl) hly
    have hb' := hmin₂ r (hX hr) hyr
    have hxy := twoCost wp hp hl hr (hly.trans hyr)
    have hy' := oneCost wm hm hy
    simp only [rayCost, Finset.sum_pair (hay.trans hyb).ne, Finset.sum_singleton]
    linarith

theorem rayOptimum (P M : Finset ℝ) (wp wm : ℝ → ℝ)
    (hp : ∀ x, 0 ≤ wp x) (hm : ∀ x, 0 ≤ wm x)
    (X Y : Finset ℝ) (hX : X ⊆ P) (hY : Y ⊆ M) (h : Surrounds X Y) :
    ∃ A B, Candidate P M wp wm A B ∧ Surrounds A B ∧
      rayCost wp wm A B ≤ rayCost wp wm X Y := by
  classical
  rcases rayPatterns h with ⟨y,hy,l,hl,r,hr,hly,hyr⟩ |
    ⟨y,hy,l,hl,r,hr,hly,hyr⟩ | ⟨l,hl,r,hr,hlr⟩
  · obtain ⟨a,b,H,hs,hc⟩ := tripleCandidate hp hm hX hy hl hr hly hyr
    exact ⟨{a,b},{y},Or.inl ⟨y,hY hy,a,b,H,rfl,rfl⟩,hs,hc⟩
  · obtain ⟨a,b,H,hs,hc⟩ := tripleCandidate hm hp hY hy hl hr hly hyr
    refine ⟨{y},{a,b},Or.inr (Or.inl ⟨y,hX hy,a,b,H,rfl,rfl⟩),
      (rayCriterion _ _).mpr ((rayCriterion _ _).mp hs).symm, ?_⟩
    simpa only [rayCost, add_comm] using hc
  · obtain ⟨hlX,hlY⟩ := Finset.mem_inter.mp hl
    obtain ⟨hrX,hrY⟩ := Finset.mem_inter.mp hr
    obtain ⟨a,b,H⟩ := bestLines (fun x => wp x + wm x)
      (Finset.mem_inter.mpr ⟨hX hlX,hY hlY⟩) (Finset.mem_inter.mpr ⟨hX hrX,hY hrY⟩) hlr
    refine ⟨{a,b},{a,b},Or.inr (Or.inr ⟨a,b,H,rfl,rfl⟩), (rayCriterion _ _).mpr
      ⟨⟨a,by simp,b,by simp,H.2.2.1⟩,⟨a,by simp,b,by simp,H.2.2.1⟩⟩, ?_⟩
    have hc := H.2.2.2 l (Finset.mem_inter.mpr ⟨hX hlX,hY hlY⟩)
      r (Finset.mem_inter.mpr ⟨hX hrX,hY hrY⟩) hlr
    have hcx := twoCost wp hp hlX hrX hlr
    have hcy := twoCost wm hm hlY hrY hlr
    simp only [rayCost, Finset.sum_pair H.2.2.1.ne]
    linarith

def wheelPoint (i : Fin 8) : Point :=
  match i.val with
  | 0 => (-11,0)
  | 1 => (-12,0)
  | 2 => (-10,2)
  | 3 => (-10,-2)
  | 4 => (11,0)
  | 5 => (12,0)
  | 6 => (10,2)
  | _ => (10,-2)

def wheelSpokes (i : Fin 8) : Finset (Fin 8) :=
  match i.val with
  | 0 => {1,2,3}
  | 4 => {5,6,7}
  | _ => ∅

def wheelCut (i : Fin 8) : Bool := i.val < 4

theorem pointInj : Function.Injective wheelPoint := by
  intro i j h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  fin_cases i <;> fin_cases j <;> first
  | rfl
  | norm_num [wheelPoint] at hx <;> contradiction
  | norm_num [wheelPoint] at hy

theorem leftSurrounds : SurroundsAt wheelPoint 0 (wheelSpokes 0) := by
  intro a b h
  by_cases ha : a < 0
  · refine ⟨1, by norm_num [wheelSpokes, Fin.ext_iff], ?_⟩
    norm_num [wheelPoint, evaluate]
    linarith
  · by_cases hb : 0 ≤ b
    · refine ⟨2, by norm_num [wheelSpokes, Fin.ext_iff], ?_⟩
      norm_num [wheelPoint, evaluate]
      have ha' := le_of_not_gt ha
      rcases h with h | h
      · have : 0 < a := lt_of_le_of_ne ha' (Ne.symm h)
        linarith
      · have : 0 < b := lt_of_le_of_ne hb (Ne.symm h)
        linarith
    · refine ⟨3, by norm_num [wheelSpokes, Fin.ext_iff], ?_⟩
      norm_num [wheelPoint, evaluate]
      linarith [le_of_not_gt ha, lt_of_not_ge hb]

theorem rightSurrounds : SurroundsAt wheelPoint 4 (wheelSpokes 4) := by
  intro a b h
  by_cases ha : 0 < a
  · refine ⟨5, by norm_num [wheelSpokes, Fin.ext_iff], ?_⟩
    norm_num [wheelPoint, evaluate]
    linarith
  · by_cases hb : 0 ≤ b
    · refine ⟨6, by norm_num [wheelSpokes, Fin.ext_iff], ?_⟩
      norm_num [wheelPoint, evaluate]
      have ha' := le_of_not_gt ha
      rcases h with h | h
      · have : a < 0 := lt_of_le_of_ne ha' h
        linarith
      · have : 0 < b := lt_of_le_of_ne hb (Ne.symm h)
        linarith
    · refine ⟨7, by norm_num [wheelSpokes, Fin.ext_iff], ?_⟩
      norm_num [wheelPoint, evaluate]
      linarith [le_of_not_gt ha, lt_of_not_ge hb]

theorem excluded {c : Fin 8} (T : Finset (Fin 8)) (a b : ℝ)
    (hab : a ≠ 0 ∨ b ≠ 0) (H : ∀ j ∈ T, evaluate wheelPoint c j a b ≤ 0) :
    ¬ SurroundsAt wheelPoint c T := by
  intro hs
  obtain ⟨j,hj,hp⟩ := hs a b hab
  exact (not_lt_of_ge (H j hj)) hp

theorem noBoundaryHub (c : Fin 8) (h₀ : c ≠ 0) (h₄ : c ≠ 4) (T : Finset (Fin 8)) :
    ¬ SurroundsAt wheelPoint c T := by
  fin_cases c
  · exact (h₀ rfl).elim
  · apply excluded T (-1) 0 (by norm_num)
    intro j _
    fin_cases j <;> norm_num [wheelPoint, evaluate]
  · apply excluded T 0 1 (by norm_num)
    intro j _
    fin_cases j <;> norm_num [wheelPoint, evaluate]
  · apply excluded T 0 (-1) (by norm_num)
    intro j _
    fin_cases j <;> norm_num [wheelPoint, evaluate]
  · exact (h₄ rfl).elim
  · apply excluded T 1 0 (by norm_num)
    intro j _
    fin_cases j <;> norm_num [wheelPoint, evaluate]
  · apply excluded T 0 1 (by norm_num)
    intro j _
    fin_cases j <;> norm_num [wheelPoint, evaluate]
  · apply excluded T 0 (-1) (by norm_num)
    intro j _
    fin_cases j <;> norm_num [wheelPoint, evaluate]

def outwardNormal (i : Fin 8) : Point :=
  match i.val with
  | 1 => (-1,0)
  | 2 | 6 => (0,1)
  | 3 | 7 => (0,-1)
  | 5 => (1,0)
  | _ => (0,0)

theorem necessarySpokes {c : Fin 8} {T : Finset (Fin 8)} (hc : c = 0 ∨ c = 4)
    (hs : SurroundsAt wheelPoint c T) (hsub : T ⊆ wheelSpokes c) :
    wheelSpokes c ⊆ T := by
  intro i hi
  have hi' : (outwardNormal i).1 ≠ 0 ∨ (outwardNormal i).2 ≠ 0 := by
    rcases hc with rfl | rfl <;> fin_cases i <;> first
    | exact False.elim (by simpa [wheelSpokes, Fin.ext_iff] using hi)
    | norm_num [outwardNormal]
  obtain ⟨j,hj,hp⟩ := hs _ _ hi'
  have hj' := hsub hj
  have H : j = i := by
    rcases hc with rfl | rfl <;> fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact False.elim (by simpa [wheelSpokes, Fin.ext_iff] using hi)
    | exact False.elim (by simpa [wheelSpokes, Fin.ext_iff] using hj')
    | norm_num [wheelPoint, evaluate, outwardNormal] at hp
  simpa [H] using hj

theorem wheelCost {c : Fin 8} (hc : c = 0 ∨ c = 4) :
    cost wheelPoint c (wheelSpokes c) < 7 := by
  have hs : Real.sqrt 5 < 3 := by
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 3)).2
    norm_num
  have H₀ : wheelSpokes 0 = {1,2,3} := rfl
  have H₄ : wheelSpokes 4 = {5,6,7} := rfl
  rcases hc with rfl | rfl
  · rw [cost, H₀, Finset.sum_insert (by decide : (1 : Fin 8) ∉ ({2,3} : Finset (Fin 8))),
      Finset.sum_pair (by decide : (2 : Fin 8) ≠ 3)]
    norm_num [length, wheelPoint]
    linarith
  · rw [cost, H₄, Finset.sum_insert (by decide : (5 : Fin 8) ∉ ({6,7} : Finset (Fin 8))),
      Finset.sum_pair (by decide : (6 : Fin 8) ≠ 7)]
    norm_num [length, wheelPoint]
    linarith

theorem longSpoke {c j : Fin 8} (hc : c = 0 ∨ c = 4)
    (hne : c ≠ j) (hj : j ∉ wheelSpokes c) : 7 ≤ length wheelPoint c j := by
  unfold length
  apply (Real.le_sqrt' (by norm_num : (0:ℝ) < 7)).2
  rcases hc with rfl | rfl <;> fin_cases j <;> first
  | exact False.elim (hne rfl)
  | norm_num [wheelSpokes, Fin.ext_iff] at hj <;> contradiction
  | norm_num [wheelPoint]

theorem wheelOptimum {c : Fin 8} (hc : c = 0 ∨ c = 4) :
    UniqueOptimum wheelPoint c (wheelSpokes c) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases hc with rfl | rfl <;> norm_num [wheelSpokes, Fin.ext_iff]
  · rcases hc with rfl | rfl
    · exact leftSurrounds
    · exact rightSurrounds
  · intro T hn hs
    by_cases ht : T ⊆ wheelSpokes c
    · exact Or.inl (Finset.Subset.antisymm ht (necessarySpokes hc hs ht))
    · obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp ht
      have hlong := longSpoke hc (fun H => hn (H.symm ▸ hj)) hj'
      have hle : length wheelPoint c j ≤ cost wheelPoint c T :=
        Finset.single_le_sum (f := length wheelPoint c) (fun _ _ => Real.sqrt_nonneg _) hj
      exact Or.inr (lt_of_lt_of_le (wheelCost hc) (hlong.trans hle))

theorem eightPointCut :
    ∃ (pt : Fin 8 → Point) (S : Fin 8 → Finset (Fin 8)) (cut : Fin 8 → Bool),
      Function.Injective pt ∧
      (∀ c, UniqueOptimum pt c (S c) ∨ (S c = ∅ ∧ ∀ T, ¬SurroundsAt pt c T)) ∧
      (∀ c j, j ∈ S c → cut c = cut j) ∧
      (∃ c j, j ∈ S c ∧ cut c = true) ∧ (∃ c j, j ∈ S c ∧ cut c = false) := by
  refine ⟨wheelPoint, wheelSpokes, wheelCut, pointInj, ?_, ?_, ?_, ?_⟩
  · intro c
    by_cases hc : c = 0 ∨ c = 4
    · exact Or.inl (wheelOptimum hc)
    · push Not at hc
      refine Or.inr ⟨?_, noBoundaryHub c hc.1 hc.2⟩
      fin_cases c <;> first
      | exact False.elim (hc.1 rfl)
      | exact False.elim (hc.2 rfl)
      | rfl
  · intro c j
    fin_cases c <;> fin_cases j <;>
      norm_num [wheelSpokes, wheelCut, Fin.ext_iff]

  · exact ⟨0, 1, by norm_num [wheelSpokes, Fin.ext_iff], rfl⟩
  · exact ⟨4, 5, by norm_num [wheelSpokes, Fin.ext_iff], rfl⟩

end WheelProof

theorem OMA.solution : type_of% @OMA.S_mo_378752.main := by
  exact ⟨fun n => @WheelProof.planarRays n, WheelProof.rayOptimum, WheelProof.eightPointCut⟩
