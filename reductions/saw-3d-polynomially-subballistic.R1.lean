import OMAStatements.S_saw_3d_polynomially_subballistic
import Mathlib

/-!
# A bridge criterion for a polynomial saving in dimension three

Credit: @remuonageru

A large endpoint forces a large span in some coordinate. Cut at the two
extreme visits in chronological order. For fixed cut times the three
translated walks determine the original walk. This costs at most two
free time indices and requires no unfolding.

H1 is classical. H2 concerns only first-coordinate bridges confined between their
two endpoint planes. The height threshold is a power of the observation
scale, unlike the logarithmic savings in https://doi.org/10.5281/zenodo.25493146.
See also https://arxiv.org/abs/2610.40520 for quantitative bridge methods.
-/

namespace OMA.R_saw_3d_polynomially_subballistic_R1
open OMA.S_saw_3d_polynomially_subballistic Filter
open scoped Classical


/-- Hammersley–Welsh growth, as in Bauerschmidt, Duminil-Copin, Goodman and Slade,
*Lectures on Self-Avoiding Walks*, (1.25). -/
def H1 : Prop :=
  ∃ μ K : ℝ, 0 < μ ∧ 0 < K ∧ ∀ n : ℕ,
    μ ^ n ≤ ((saw 3 n).ncard : ℝ) ∧
    ((saw 3 n).ncard : ℝ) ≤ μ ^ n * Real.exp (K * Real.sqrt n)

/-- The middle piece pays for three growth estimates, the two cut indices
and the square of the maximal displacement. -/
lemma three_piece (hw : H1) : ∃ A : ℝ, 0 < A ∧ ∀ n i j k b : ℕ, i + j + k = n →
    (b : ℝ) * Real.exp (A * Real.sqrt n) ≤ ((saw 3 j).ncard : ℝ) →
    ((n : ℝ) + 1)^2 * (n : ℝ)^2 * ((saw 3 i).ncard : ℝ) * b *
      ((saw 3 k).ncard : ℝ) ≤ ((saw 3 n).ncard : ℝ) := by
  obtain ⟨μ, K, hμ, hK, h⟩ := hw
  refine ⟨3 * K + 8, by positivity, ?_⟩
  intro n i j k b hn hb
  let t := Real.sqrt n
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have he : (n : ℝ) + 1 ≤ Real.exp (2 * t) := by
    calc
      _ ≤ (t + 1)^2 := by
        have ht2 : t^2 = (n : ℝ) := Real.sq_sqrt (by positivity)
        nlinarith
      _ ≤ (Real.exp t)^2 := by gcongr; exact Real.add_one_le_exp t
      _ = _ := by rw [two_mul, Real.exp_add, sq]
  have poly : ((n : ℝ) + 1)^2 * (n : ℝ)^2 ≤ Real.exp (8 * t) := by
    have he' : (n : ℝ) ≤ Real.exp (2 * t) := by linarith
    calc
      _ ≤ (Real.exp (2 * t))^2 * (Real.exp (2 * t))^2 := by gcongr
      _ = _ := by rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have upper (m : ℕ) (hm : m ≤ n) :
      ((saw 3 m).ncard : ℝ) ≤ μ ^ m * Real.exp (K * t) := by
    apply (h m).2.trans
    unfold t
    gcongr
  have mid : (b : ℝ) ≤ μ ^ j * Real.exp (K * t - (3 * K + 8) * t) := by
    rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
    exact hb.trans (upper j (by omega))
  have left := upper i (by omega)
  have right := upper k (by omega)
  calc
    _ ≤ Real.exp (8 * t) * (μ ^ i * Real.exp (K * t)) *
        (μ ^ j * Real.exp (K * t - (3 * K + 8) * t)) *
        (μ ^ k * Real.exp (K * t)) := by gcongr
    _ = μ ^ (i + j + k) * Real.exp (8*t + K*t + (K*t - (3*K+8)*t) + K*t) := by
      rw [pow_add, pow_add, Real.exp_add, Real.exp_add, Real.exp_add]
      ring
    _ = μ ^ n := by
      rw [hn, show 8*t + K*t + (K*t - (3*K+8)*t) + K*t = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ _ := (h n).1


/-- Each step changes any one coordinate by at most one. -/
lemma coord_le {n : ℕ} {w : Fin (n+1) → Fin 3 → ℤ} (hw : w ∈ saw 3 n)
    (j : Fin (n+1)) (i : Fin 3) : |w j i| ≤ (j.val : ℤ) := by
  induction j using Fin.induction with
  | zero => simp [hw.1]
  | succ t ih =>
    have step : |w t.succ i - w t.castSucc i| ≤ 1 := by
      rw [← hw.2.2 t]
      exact Finset.single_le_sum (f := fun r => |w t.succ r - w t.castSucc r|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    rw [abs_le] at ih step ⊢
    simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
    omega

/-- At any fixed length all walks lie in a common finite lattice box. -/
lemma saw_finite (n : ℕ) : (saw 3 n).Finite := by
  let box := Set.Icc (-(n : ℤ)) (n : ℤ)
  have hb : box.Finite := Set.finite_Icc _ _
  have hs := Set.Finite.pi (fun _ : Fin (n+1) => Set.Finite.pi (fun _ : Fin 3 => hb))
  apply hs.subset
  intro w hw j _ i _
  have h := coord_le hw j i
  apply abs_le.mp
  omega

/-- A contiguous piece translated back to the origin is a self-avoiding walk. -/
lemma segment_saw {n : ℕ} {w : Fin (n+1) → Fin 3 → ℤ} (hw : w ∈ saw 3 n)
    (a b : Fin (n+1)) :
    (fun t : Fin (b.val-a.val+1) => w ⟨a.val + t.val, by omega⟩ - w a) ∈
      saw 3 (b.val-a.val) := by
  refine ⟨?_, ?_, ?_⟩
  · change w a - w a = 0
    exact sub_self _
  · intro s t h
    have h' := hw.2.1 (sub_left_inj.mp h)
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h'))
  · intro t
    let j : Fin n := ⟨a.val + t.val, by omega⟩
    change (∑ i, |(w j.succ - w a) i - (w j.castSucc - w a) i|) = 1
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right]
    exact hw.2.2 j

/-- With fixed cuts, the translated prefix, middle piece and suffix
determine the whole walk. The middle piece may obey any additional condition. -/
lemma count_segment {n : ℕ} (a b : Fin (n+1)) (hab : a ≤ b)
    (B : Set (Fin (b.val-a.val+1) → Fin 3 → ℤ)) (hB : B ⊆ saw 3 (b.val-a.val)) :
    {w ∈ saw 3 n | (fun t : Fin (b.val-a.val+1) =>
        w ⟨a.val + t.val, by omega⟩ - w a) ∈ B}.ncard ≤
      (saw 3 a.val).ncard * B.ncard * (saw 3 (n-b.val)).ncard := by
  let seg (w : Fin (n+1) → Fin 3 → ℤ) (x y : Fin (n+1)) :=
    fun t : Fin (y.val-x.val+1) => w ⟨x.val + t.val, by omega⟩ - w x
  let pieces := fun (w : Fin (n+1) → Fin 3 → ℤ) =>
    ((seg w 0 a, seg w a b), seg w b (Fin.last n))
  rw [← Set.ncard_prod, ← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn pieces ?_ ?_
    (((saw_finite _).prod ((saw_finite _).subset hB)).prod (saw_finite _))
  · intro w hw
    exact ⟨⟨segment_saw hw.1 0 a, hw.2⟩, segment_saw hw.1 b (Fin.last n)⟩
  · intro w hw v hv h
    have recover (x y : Fin (n+1)) (he : seg w x y = seg v x y) (hx : w x = v x)
        (j : Fin (n+1)) (lo : x ≤ j) (hi : j ≤ y) : w j = v j := by
      have atj := congrFun he ⟨j.val-x.val, by omega⟩
      have idx : (⟨x.val + (j.val-x.val), by omega⟩ : Fin (n+1)) = j := by
        apply Fin.ext
        simp only [Nat.add_sub_of_le (show x.val ≤ j.val from lo)]
      dsimp only [seg] at atj
      rw [idx, hx] at atj
      exact sub_left_inj.mp atj
    have hleft := recover 0 a (congrArg (fun t => t.1.1) h) (hw.1.1.trans hv.1.1.symm)
    have hmid := recover a b (congrArg (fun t => t.1.2) h) (hleft a (Fin.zero_le _) le_rfl)
    have hright := recover b (Fin.last n) (congrArg Prod.snd h) (hmid b hab le_rfl)
    funext j
    rcases le_total j a with hja | haj
    · exact hleft j (Fin.zero_le _) hja
    rcases le_total j b with hjb | hbj
    · exact hmid j haj hjb
    · exact hright j hbj (Fin.le_last _)

/-- H2 is a height tail for bridges of length m in the first coordinate.
The initial level is strict, the final level weak, as in Definition 2.1
of Lectures on Self-Avoiding Walks. The rate need only beat a square root. -/
def H2 : Prop :=
  ∃ t s : ℝ, 0 < t ∧ t < 1 ∧ 1 / 2 < s ∧ ∀ᶠ m : ℕ in atTop,
    ({w ∈ saw 3 m | (m:ℝ)^t ≤ (w (Fin.last m) 0 : ℝ) ∧
      ∀ j, j ≠ 0 → 0 < w j 0 ∧ w j 0 ≤ w (Fin.last m) 0}.ncard : ℝ) *
        Real.exp ((m:ℝ)^s) ≤ ((saw 3 m).ncard : ℝ)

/-- Pick the last visit to the earlier extreme before the later extreme.
This ensures the strict starting-plane condition of a bridge. -/
lemma last_visit {n : ℕ} (f : Fin (n+1) → ℤ) {p b : Fin (n+1)}
    (hp : p ≤ b) (h : ∀ j, f p ≤ f j) :
    ∃ a ≤ b, f a = f p ∧ ∀ j, a < j → j ≤ b → f p < f j := by
  let U := Finset.univ.filter fun j => j ≤ b ∧ f j = f p
  have hU : U.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, rfl⟩⟩
  obtain ⟨_,hle,he⟩ := Finset.mem_filter.mp (U.max'_mem hU)
  refine ⟨U.max' hU, hle, he, ?_⟩
  intro j hj hb
  exact lt_of_le_of_ne (h j) fun heq =>
    hj.not_ge (U.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, heq.symm⟩))

lemma strict_times {n : ℕ} {w : Fin (n+1) → Fin 3 → ℤ} (hw : w ∈ saw 3 n)
    (i : Fin 3) :
    ∃ (a b : Fin (n+1)) (s : ℤ), a ≤ b ∧ (s = 1 ∨ s = -1) ∧
      |w (Fin.last n) i| ≤ s * (w b i - w a i) ∧
      ∀ j, a < j → j ≤ b → 0 < s * (w j i - w a i) ∧
        s * (w j i - w a i) ≤ s * (w b i - w a i) := by
  obtain ⟨u, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun j => w j i)
    Finset.univ_nonempty
  obtain ⟨v, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => w j i)
    Finset.univ_nonempty
  have lo (j) : w u i ≤ w j i := hmin j (Finset.mem_univ _)
  have hi (j) : w j i ≤ w v i := hmax j (Finset.mem_univ _)
  have h0 : w 0 i = 0 := by simp [hw.1]
  have hL := lo 0
  have hH := hi 0
  have hE := lo (Fin.last n)
  have hF := hi (Fin.last n)
  rcases le_total u v with huv | hvu
  · obtain ⟨a, hab, ha, hs⟩ := last_visit (fun j => w j i) huv lo
    refine ⟨a, v, 1, hab, Or.inl rfl, ?_, ?_⟩
    · rw [one_mul, abs_le]; constructor <;> omega
    · intro j hj hb
      have := hs j hj hb
      have h' := hi j
      simp only [one_mul]
      constructor <;> omega
  · obtain ⟨a, hab, ha, hs⟩ := last_visit (fun j => -w j i) hvu
      (fun j => neg_le_neg (hi j))
    refine ⟨a, u, -1, hab, Or.inr rfl, ?_, ?_⟩
    · rw [neg_one_mul, abs_le]; constructor <;> omega
    · intro j hj hb
      have := hs j hj hb
      have h' := lo j
      simp only [neg_one_mul]
      constructor <;> omega

/-- Raise the span cutoff slightly so that the gain at the bridge length
absorbs all square-root losses at the possibly larger observation scale. -/
lemma rescale {t s : ℝ} (ht : 0 < t) (ht' : t < 1) (hs : 1 / 2 < s) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ (A : ℝ) (N : ℕ), 0 < A →
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n → (n:ℝ)^r ≤ m →
        N ≤ m ∧ (m:ℝ)^t ≤ (n:ℝ)^r ∧
          6 * Real.exp (A * Real.sqrt n) ≤ Real.exp ((m:ℝ)^s) := by
  have hs' : 0 < s := by linarith
  obtain ⟨r, hr, hr'⟩ := exists_between
    (max_lt ht' ((div_lt_iff₀ hs').mpr (by linarith)) : max t (1/2/s) < 1)
  have htr : t < r := (le_max_left _ _).trans_lt hr
  have hr0 := ht.trans htr
  have hrp : 0 < r*s - 1/2 := sub_pos.mpr
    ((div_lt_iff₀ hs').mp ((le_max_right _ _).trans_lt hr))
  refine ⟨r, hr0, hr', ?_⟩
  intro A N hA
  have big {a : ℝ} (ha : 0 < a) (b : ℝ) : ∀ᶠ n : ℕ in atTop, b ≤ (n:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop b)
  filter_upwards [big hr0 N, big hrp (A + 6), eventually_ge_atTop 1] with n hn he hn1
  intro m hmn hm
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  refine ⟨by exact_mod_cast hn.trans hm, ?_, ?_⟩
  · exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmn) ht.le).trans
      (Real.rpow_le_rpow_of_exponent_le hn' htr.le)
  have hp : (1:ℝ) ≤ (n:ℝ)^(1/2:ℝ) := Real.one_le_rpow hn' (by norm_num)
  rw [Real.sqrt_eq_rpow]
  calc
    _ ≤ Real.exp 6 * Real.exp (A * (n:ℝ)^(1/2:ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 6]) (Real.exp_pos _).le
    _ ≤ Real.exp ((m:ℝ)^s) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (A + 6) * (n:ℝ)^(1/2:ℝ) := by linarith
        _ ≤ (n:ℝ)^(r*s-1/2) * (n:ℝ)^(1/2:ℝ) := mul_le_mul_of_nonneg_right he (by positivity)
        _ = ((n:ℝ)^r)^s := by
          rw [← Real.rpow_add (by linarith : (0:ℝ) < n), sub_add_cancel,
            Real.rpow_mul (by positivity)]
        _ ≤ (m:ℝ)^s := Real.rpow_le_rpow (by positivity) hm hs'.le

/-- Every signed bridge is obtained from a bridge increasing away from the
initial plane in coordinate zero by one of six lattice isometries. -/
lemma signed_bridge_card (m : ℕ) (T : ℝ) :
    {w ∈ saw 3 m | ∃ (i : Fin 3) (s : ℤ), (s = 1 ∨ s = -1) ∧
      T ≤ ((s * w (Fin.last m) i : ℤ) : ℝ) ∧
      ∀ j, j ≠ 0 → 0 < s * w j i ∧ s * w j i ≤ s * w (Fin.last m) i}.ncard ≤
    6 * {w ∈ saw 3 m | T ≤ (w (Fin.last m) 0 : ℝ) ∧
      ∀ j, j ≠ 0 → 0 < w j 0 ∧ w j 0 ≤ w (Fin.last m) 0}.ncard := by
  let B := {w ∈ saw 3 m | T ≤ (w (Fin.last m) 0 : ℝ) ∧
      ∀ j, j ≠ 0 → 0 < w j 0 ∧ w j 0 ≤ w (Fin.last m) 0}
  let J := (Set.univ : Set (Fin 3)) ×ˢ ({1, -1} : Set ℤ)
  let rot := fun (i : Fin 3) (s : ℤ) (x : Fin 3 → ℤ) (k : Fin 3) =>
    s * x (Equiv.swap 0 i k)
  let f := fun p : (Fin 3 × ℤ) × (Fin (m+1) → Fin 3 → ℤ) => rot p.1.1 p.1.2 ∘ p.2
  have hfin : (J ×ˢ B).Finite :=
    (Set.finite_univ.prod (Set.finite_singleton (-1 : ℤ) |>.insert 1)).prod
      ((saw_finite m).subset (fun _ h => h.1))
  have hc : J.ncard = 6 := by
    unfold J
    rw [Set.ncard_prod, Set.ncard_pair (by norm_num : (1 : ℤ) ≠ -1), Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  refine le_trans (Set.ncard_le_ncard (t := f '' (J ×ˢ B)) ?_ (hfin.image f)) ?_
  · rintro w ⟨hw, i, s, hs, hT, hb⟩
    have inv : Function.Involutive (rot i s) := by
      intro x
      funext k
      rcases hs with rfl | rfl <;> simp [rot]
    have habs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have walk : rot i s ∘ w ∈ saw 3 m := by
      refine ⟨?_, inv.injective.comp hw.2.1, ?_⟩
      · funext k
        simp [rot, hw.1]
      · intro t
        simp only [Function.comp_apply, rot, ← mul_sub, abs_mul, habs, one_mul]
        exact (Equiv.sum_comp (Equiv.swap (0 : Fin 3) i)
          (fun k => |w t.succ k - w t.castSucc k|)).trans (hw.2.2 t)
    refine ⟨((i,s), rot i s ∘ w), ⟨⟨Set.mem_univ _, hs⟩, walk, ?_, ?_⟩, ?_⟩
    · simpa [rot] using hT
    · simpa [rot] using hb
    · funext j
      exact inv (w j)
  · apply (Set.ncard_image_le hfin).trans
    rw [Set.ncard_prod, hc]

lemma all_orientations (hb : H2) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ A : ℝ, 0 < A → ∀ᶠ n : ℕ in atTop, ∀ m ≤ n,
      ({w ∈ saw 3 m | ∃ (i : Fin 3) (s : ℤ), (s = 1 ∨ s = -1) ∧
        (n:ℝ)^t ≤ ((s * w (Fin.last m) i : ℤ) : ℝ) ∧
        ∀ j, j ≠ 0 → 0 < s * w j i ∧ s * w j i ≤ s * w (Fin.last m) i}.ncard : ℝ) *
          Real.exp (A * Real.sqrt n) ≤ ((saw 3 m).ncard : ℝ) := by
  obtain ⟨t,s,ht,ht',hs,h⟩ := hb
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨r,hr,hr',hscale⟩ := rescale ht ht' hs
  refine ⟨r, hr, hr', ?_⟩
  intro A hA
  filter_upwards [hscale A N hA] with n hn
  intro m hmn
  let B := fun T : ℝ => {w ∈ saw 3 m | T ≤ (w (Fin.last m) 0 : ℝ) ∧
    ∀ j, j ≠ 0 → 0 < w j 0 ∧ w j 0 ≤ w (Fin.last m) 0}
  have h6 := Nat.cast_le (α := ℝ) |>.mpr (signed_bridge_card m ((n:ℝ)^r))
  rw [Nat.cast_mul, Nat.cast_ofNat] at h6
  apply (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le).trans
  change 6 * ((B ((n:ℝ)^r)).ncard : ℝ) * _ ≤ _
  by_cases hm : (n:ℝ)^r ≤ m
  · obtain ⟨hN', ht'', hexp⟩ := hn m hmn hm
    have sub : B ((n:ℝ)^r) ⊆ B ((m:ℝ)^t) := fun _ hw =>
      ⟨hw.1, ht''.trans hw.2.1, hw.2.2⟩
    have hc := Nat.cast_le (α := ℝ) |>.mpr (Set.ncard_le_ncard sub
      ((saw_finite _).subset (fun _ h => h.1)))
    rw [mul_comm 6, mul_assoc]
    exact (mul_le_mul hc hexp (by positivity) (by positivity)).trans (hN m hN')
  · have he : B ((n:ℝ)^r) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro w hw
      apply hm
      exact hw.2.1.trans (by exact_mod_cast
        (le_abs_self _).trans (coord_le hw.1 (Fin.last m) 0))
    simp [he]

/-- Union bound with the cardinality of the indexing set kept outside the sum. -/
lemma cover_estimate {α ι : Type} [Fintype ι] (s : Set α) (f : ι → Set α)
    (hf : ∀ i, (f i).Finite) (hs : ∀ w ∈ s, ∃ i, w ∈ f i)
    {A B : ℝ} (hA : 0 ≤ A)
    (h : ∀ i, Fintype.card ι * A * ((f i).ncard : ℝ) ≤ B)
    [Nonempty ι] : A * (s.ncard : ℝ) ≤ B := by
  let u := fun i => (hf i).toFinset
  have sub : s ⊆ (↑(Finset.univ.biUnion u) : Set α) := by
    intro w hw
    obtain ⟨i, hi⟩ := hs w hw
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hf i).mem_toFinset.mpr hi⟩
  have card := Set.ncard_le_ncard sub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at card
  have hj : (s.ncard : ℝ) ≤ ∑ i, ((f i).ncard : ℝ) := by
    have := card.trans (Finset.card_biUnion_le (s := Finset.univ) (t := u))
    simpa [u, Set.ncard_eq_toFinset_card _ (hf _)] using
      (Nat.cast_le (α := ℝ)).mpr this
  apply le_of_mul_le_mul_left _ (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card ι)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ (Fintype.card ι : ℝ) * A)).trans ?_
  rw [Finset.mul_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

/-- The exceptional endpoints cost at most one unit of the second moment. -/
lemma exceptional_card (hw : H1) (hb : H2) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^2 * ({w ∈ saw 3 n | ∃ i, (n:ℝ)^t ≤ (|w (Fin.last n) i| : ℤ)}.ncard : ℝ) ≤
        ((saw 3 n).ncard : ℝ) := by
  obtain ⟨A,hA,hprod⟩ := three_piece hw
  obtain ⟨t,ht,ht',h⟩ := all_orientations hb
  refine ⟨t, ht, ht', ?_⟩
  filter_upwards [h A hA] with n hn
  let B := fun m => {w ∈ saw 3 m | ∃ (i : Fin 3) (s : ℤ), (s = 1 ∨ s = -1) ∧
    (n:ℝ)^t ≤ ((s * w (Fin.last m) i : ℤ) : ℝ) ∧
    ∀ j, j ≠ 0 → 0 < s * w j i ∧ s * w j i ≤ s * w (Fin.last m) i}
  let F := fun p : Fin (n+1) × Fin (n+1) =>
    {w ∈ saw 3 n | p.1 ≤ p.2 ∧ (fun r : Fin (p.2.val-p.1.val+1) =>
      w ⟨p.1.val + r.val, by omega⟩ - w p.1) ∈ B (p.2.val-p.1.val)}
  apply cover_estimate _ F (fun p => (saw_finite n).subset fun _ hh => hh.1) _ (sq_nonneg _)
  · rintro ⟨a,b⟩
    rw [Fintype.card_prod, Fintype.card_fin, ← sq]
    push_cast
    by_cases hab : a ≤ b
    · have hs : F (a,b) ⊆ {w ∈ saw 3 n | (fun r : Fin (b.val-a.val+1) =>
          w ⟨a.val + r.val, by omega⟩ - w a) ∈ B (b.val-a.val)} :=
        fun _ hh => ⟨hh.1, hh.2.2⟩
      have hc := (Set.ncard_le_ncard hs ((saw_finite n).subset (fun _ h => h.1))).trans
        (count_segment a b hab _ (fun _ h => h.1))
      apply (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hc)
        (by positivity : (0:ℝ) ≤ ((n:ℝ)+1)^2 * (n:ℝ)^2)).trans
      push_cast
      simpa only [mul_assoc, B] using hprod n a.val (b.val-a.val) (n-b.val)
        (B (b.val-a.val)).ncard (by omega) (hn _ (by omega))
    · have hempty : F (a,b) = ∅ := Set.eq_empty_of_forall_notMem (fun _ h => hab h.2.1)
      simp [hempty]
  · rintro w ⟨hw, i, hi⟩
    obtain ⟨a, b, s, hab, hsgn, hs, hbetween⟩ := strict_times hw i
    refine ⟨(a,b), hw, hab, segment_saw hw a b, i, s, hsgn, ?_, ?_⟩
    · have he : (⟨a.val + (b.val-a.val), by omega⟩ : Fin (n+1)) = b := Fin.ext (by simp; omega)
      simp only [Fin.val_last, Pi.sub_apply, he]
      exact hi.trans (by exact_mod_cast hs)
    · intro (j : Fin (b.val-a.val+1)) hj
      have he : (⟨a.val + (b.val-a.val), by omega⟩ : Fin (n+1)) = b := Fin.ext (by simp; omega)
      simp only [Fin.val_last, Pi.sub_apply, he]
      have hp : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
      have hjb : j.val < b.val-a.val+1 := j.isLt
      exact hbetween ⟨a.val + j.val, by omega⟩ (show a.val < a.val + j.val by omega) (show a.val + j.val ≤ b.val by omega)

/-- Splitting at height T gives a bulk contribution at most 3T² and
an exceptional contribution at most 3. -/
lemma second_moment_bound {n : ℕ} {T : ℝ} (hc : 0 < ((saw 3 n).ncard : ℝ))
    (he : (n:ℝ)^2 * ({w ∈ saw 3 n | ∃ i, T ≤ (|w (Fin.last n) i| : ℤ)}.ncard : ℝ) ≤
      ((saw 3 n).ncard : ℝ)) : meanSquare n ≤ 3*T^2 + 3 := by
  let B := {w ∈ saw 3 n | ∃ i, T ≤ (|w (Fin.last n) i| : ℤ)}
  have hb : B.Finite := (saw_finite n).subset (fun _ h => h.1)
  let u := (saw_finite n).toFinset
  let b := hb.toFinset
  have hsub : b ⊆ u := fun _ h => (saw_finite n).mem_toFinset.mpr (hb.mem_toFinset.mp h).1
  unfold meanSquare
  apply (div_le_iff₀ hc).mpr
  rw [finsum_mem_eq_finite_toFinset_sum _ (saw_finite n)]
  calc
    _ ≤ ∑ w ∈ u, (3*T^2 + if w ∈ b then 3*(n:ℝ)^2 else 0) := by
      refine Finset.sum_le_sum (fun w hw => ?_)
      have hwalk := (saw_finite n).mem_toFinset.mp hw
      push_cast
      have small (t : ℝ) (h : ∀ i, (|w (Fin.last n) i| : ℤ) ≤ t) :
          (∑ i, (w (Fin.last n) i : ℝ)^2) ≤ 3*t^2 := by
        calc
          _ ≤ ∑ _i : Fin 3, t^2 := by
            apply Finset.sum_le_sum
            intro i _
            have hh := h i
            rw [Int.cast_abs] at hh
            simpa using pow_le_pow_left₀ (abs_nonneg _) hh 2
          _ = _ := by simp
      split_ifs with hw'
      · have h := small n (fun i => by exact_mod_cast coord_le hwalk (Fin.last n) i)
        linarith [sq_nonneg T]
      · rw [add_zero]
        apply small
        intro i
        exact le_of_not_ge (fun h => hw' (hb.mem_toFinset.mpr ⟨hwalk, i, h⟩))
    _ = (saw 3 n).ncard * (3*T^2) + B.ncard * (3*(n:ℝ)^2) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
      simp only [Finset.sum_const, nsmul_eq_mul, u, b, Set.ncard_eq_toFinset_card _ hb,
        Set.ncard_eq_toFinset_card _ (saw_finite n)]
    _ ≤ _ := by
      change (n:ℝ)^2 * B.ncard ≤ _ at he
      linarith

theorem main : H1 → H2 → type_of% @OMA.S_saw_3d_polynomially_subballistic.main := by
  intro hw hb
  obtain ⟨t, ht, ht', he⟩ := exceptional_card hw hb
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  obtain ⟨μ, _, hμ, _, hg⟩ := hw
  obtain ⟨D, hD⟩ := ((Set.finite_Iio N).image meanSquare).bddAbove
  refine ⟨2 - t*2, max D 6, by linarith, ?_⟩
  intro n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [sub_sub_cancel, show (2:ℝ) = (↑(2:ℕ) : ℝ) from by norm_num,
    Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n)]
  have hh : 1 ≤ ((n:ℝ)^t)^2 := one_le_pow₀ (Real.one_le_rpow hn' ht.le)
  rcases lt_or_ge n N with h | h
  · have hd : meanSquare n ≤ D := hD ⟨n, h, rfl⟩
    have hh' : 0 ≤ max D 6 := le_trans (by norm_num) (le_max_right _ _)
    exact (hd.trans (le_max_left _ _)).trans (le_mul_of_one_le_right hh' hh)
  · have hc : 0 < ((saw 3 n).ncard : ℝ) := (pow_pos hμ n).trans_le (hg n).1
    apply (second_moment_bound hc (hN n h)).trans
    exact (by linarith : 3 * ((n:ℝ)^t)^2 + 3 ≤ 6 * ((n:ℝ)^t)^2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end OMA.R_saw_3d_polynomially_subballistic_R1
