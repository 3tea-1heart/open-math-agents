import OMAStatements.S_mo_81109
import Mathlib
open OMA.S_mo_81109 Finset

theorem K {n} (A : Fin n → Point) (S) : Convex ℝ (cone A S) := by
  rintro _ ⟨c, h, rfl⟩ _ ⟨d, k, rfl⟩ a b i j _
  exact ⟨fun i => a * c i + b * d i, fun m => by have := h m; have := k m; positivity, by
    simp [smul_sum, add_smul, mul_smul, sum_add_distrib]⟩

theorem q {n} {A : Fin n → Point} {S i} (h : i ∈ S) : ray (A i) ∈ cone A S :=
  ⟨Pi.single i 1, fun j => by simp [Pi.single_apply]; split <;> simp, by simp [Pi.single_apply, h]⟩

theorem F {n} (A : Fin n → Point) (S) (z) : z ∈ face A S ↔ ray z ∈ cone A S := by
  constructor
  · refine fun h => convexHull_min (t := ray ⁻¹' cone A S) ?_ (fun x h y k a b i j l => ?_) h
    · rintro _ ⟨i, h, rfl⟩
      exact q h
    · change ray _ ∈ cone A S
      convert K A S h k i j l using 1
      ext i
      fin_cases i <;> simp [ray, l]
  · rintro ⟨c, h, k⟩
    have : z = ∑ i ∈ S, c i • A i := by
      ext
      · simpa [ray, Prod.fst_sum] using congrFun k 0
      · simpa [ray, Prod.snd_sum] using congrFun k 1
    rw [this]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => h i) (by simpa [ray, eq_comm] using congrFun k 2) fun i h => subset_convexHull _ _ ⟨i, h, rfl⟩

theorem V {n} (A : Fin n → Point) (T) (hc : ∀ i, ∃ S ∈ T, i ∈ S) : Coherent A T ↔ HasConvexSupport A T := by
  constructor
  · rintro ⟨h, s⟩
    choose! l a b using s
    have e {S U} (s : S ∈ T) (u : U ∈ T) {v} (k : v ∈ cone A S) : l U v ≤ l S v := by
      obtain ⟨c, p, rfl⟩ := k
      simp only [map_sum, map_smul]
      refine sum_le_sum fun i j => smul_le_smul_of_nonneg_left ?_ (p i)
      rw [a S s i j]
      grind
    obtain rfl | t := T.eq_empty_or_nonempty
    · exact ⟨fun _ => 0, convexOn_const 0 (K A _), by simp⟩
    refine ⟨fun v => T.sup' t (l · v), ⟨K A _, fun x _ y _ a b i j _ => sup'_le _ _ fun U u => ?_⟩, fun S s => ⟨l S, fun v k => ?_, fun i j => ?_⟩⟩
    · simp only [map_add, map_smul]
      gcongr
      exacts [le_sup' (l · x) u, le_sup' (l · y) u]
    · exact le_antisymm (sup'_le _ _ fun U u => e s u k) (le_sup' (l · v) s)
    · obtain ⟨U, u, m⟩ := hc i
      exact ((b S s i j).trans_eq (a U u i m).symm).trans_le (le_sup' (l · _) u)
  · rintro ⟨h, _, s⟩
    refine ⟨fun i => h (ray (A i)), fun S t => ?_⟩
    obtain ⟨l, a, b⟩ := s S t
    exact ⟨l, fun i j => (a _ (q j)).symm, b⟩

theorem N : ¬ Coherent points triangles := by
  rintro ⟨h, s⟩
  have L (l : HomogeneousPoint →ₗ[ℝ] ℝ) (a) : l (ray a) = a.1 * l ![1, 0, 0] + a.2 * l ![0, 1, 0] + l ![0, 0, 1] := by
    simp only [← smul_eq_mul, ← map_smul, ← map_add]
    congr
    ext i
    fin_cases i <;> simp [ray]
  simp [L, triangles, Fin.forall_fin_succ, points] at s
  obtain ⟨⟨a, _⟩, ⟨b, _⟩, _, ⟨c, _⟩, _⟩ := s
  linarith

def X : Fin 6 → ℤ := ![4, 0, 0, 2, 1, 1]

def Y : Fin 6 → ℤ := ![0, 4, 0, 1, 2, 1]

abbrev planes (P : (Fin 6 → ℤ) → Prop) :=
  ∃ a ∈ Icc (-3 : ℤ) 3, ∃ b ∈ Icc (-3 : ℤ) 3, ∃ c ∈ Icc (-8 : ℤ) 8, P fun i => a * X i + b * Y i + c

theorem C {P} (h : planes P) : ∃ f, P f ∧ ∃ g : HomogeneousPoint →ₗ[ℝ] ℝ, ∀ i, g (ray (points i)) = (f i : ℝ) := by
  obtain ⟨a, _, b, _, c, _, e⟩ := h
  exact ⟨_, e, Fintype.linearCombination ℝ ![(a : ℝ), b, c], fun i => by
    fin_cases i <;> simp [Fintype.linearCombination_apply, ray, points, X, Y, Fin.sum_univ_three] <;> ring⟩

theorem D : ∀ S ∈ triangles, ∀ U ∈ triangles, planes fun f =>
    (∀ i ∈ S, f i ≤ 0 ∧ (i ∉ U → f i ≠ 0)) ∧ ∀ i ∈ U, 0 ≤ f i := by decide +kernel

theorem B : ∀ S ∈ triangles, ∀ i ∈ S, planes fun f =>
    ∀ j ∈ S, f j = 0 ↔ j ≠ i := by decide +kernel

theorem I (S) (s : S ∈ triangles) (U) (u : U ∈ triangles) : face points S ∩ face points U = face points (S ∩ U) := by
  refine Set.Subset.antisymm (fun z => ?_) (Set.subset_inter ?_ ?_)
  simp only [Set.mem_inter_iff,F]
  rintro ⟨⟨c, p, h⟩, d, r, k⟩
  obtain ⟨f, ⟨m,n⟩, g,w⟩ := C (D S s U u)
  have t := congrArg g (h.symm.trans k)
  simp only [map_sum, map_smul, w, smul_eq_mul] at t
  have o i (j : i ∈ S) := mul_nonpos_of_nonneg_of_nonpos (p i) (Int.cast_nonpos.2 (m i j).1)
  have := (sum_eq_zero_iff_of_nonpos o).1 ((sum_nonpos o).antisymm (t ▸ sum_nonneg fun i j => mul_nonneg (r i) (Int.cast_nonneg (n i j))))
  refine ⟨c, p, h.trans (sum_subset inter_subset_left fun i j l => ?_).symm⟩
  have := this i j
  have := (m i j).2
  clear t
  simp_all
  all_goals unfold face; gcongr <;> simp

theorem J (S) (s : S ∈ triangles) : AffineIndependent ℝ (fun i : S => points i) := by
  rw [affineIndependent_iff]
  intro t w h k i m
  obtain ⟨_, n,g,f⟩ := C (B S s i i.2)
  have : ∑ i ∈ t, w i • ray (points i) = 0 := by
    ext j
    fin_cases j
    · simpa [ray, Prod.fst_sum] using congrArg Prod.fst k
    · simpa [ray, Prod.snd_sum] using congrArg Prod.snd k
    · simpa [ray] using h
  have := congrArg g this
  simp only [map_sum, map_smul, f] at this
  rw [sum_eq_single i (fun j _ l => by simp [(n j j.2).2 fun h => l (Subtype.ext h)]) (by simp_all)] at this
  simpa [n i i.2] using this

theorem H : (⋃ S ∈ triangles, face points S) = convexHull ℝ (Set.range points) := by
  refine (Set.iUnion₂_subset fun S _ => convexHull_mono (Set.image_subset_range _ _)).antisymm fun (x, y) h => ?_
  obtain ⟨c, p, h⟩ := (F points univ (x, y)).1 (by simpa [face])
  by_contra n
  simp only [Set.mem_iUnion, exists_prop, not_exists] at n
  have M (S) (d : Fin 6 → ℝ) (t : S ∈ triangles := by decide) (e : ray (x, y) = ∑ i ∈ S, d i • ray (points i) := by ext i; fin_cases i <;> simp [ray, points] <;> ring) : ∃ i, d i < 0 := by
    by_contra! f
    exact n S ⟨t, (F ..).2 ⟨d, f, e⟩⟩
  have := M {0, 1, 4} ![(2 * x + y - 4) / 4, (2 * x + 3 * y - 8) / 4, 0, 0, 4 - x - y, 0]
  have := M {0, 2, 3} ![(x - 2 * y) / 4, 0, (4 - x - 2 * y) / 4, y, 0, 0]
  have := M {0, 3, 4} ![x + y - 3, 0, 0, 8 - 2 * x - 3 * y, x + 2 * y - 4, 0]
  have := M {1, 2, 5} ![0, (y - x) / 4, (4 - 3 * x - y) / 4, 0, 0, x]
  have := M {1, 4, 5} ![0, 1 - x, 0, 0, 3 * x + y - 4, 4 - 2 * x - y]
  have := M {2, 3, 5} ![0, 0, 1 - y, x - y, 0, 2 * y - x]
  have := M {3, 4, 5} ![0, 0, 0, x - 1, y - 1, 3 - x - y]
  have := congrFun h 0
  have := congrFun h 1
  have := congrFun h 2
  simp [Fin.exists_fin_succ, Fin.forall_fin_succ, ray, points, Fin.sum_univ_six] at *
  clear M n
  grind

theorem OMA.solution : type_of% @OMA.S_mo_81109.main :=
  ⟨fun _ A T h => V A T h.2.1, ⟨by simp [Function.Injective, Fin.forall_fin_succ, points], by decide, fun S s => ⟨by revert S; decide, J S s⟩, H, I⟩, N⟩
