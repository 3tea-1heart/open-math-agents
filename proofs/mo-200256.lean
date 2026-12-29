import OMAStatements.S_mo_200256

namespace OMA.S_mo_200256

open Finsupp

variable {A : Type} [CommRing A] [CharP A 2] [ExpChar A 2] [PerfectRing A 2]

lemma red_range (f : ℕ →₀ A) (m N : ℕ) (hm : 0 < m) (hN : f.support.sup id + 1 ≤ N) :
    red f m = ∑ k ∈ Finset.range N, (frobeniusEquiv A 2).symm^[k] (f (m * 2 ^ k)) := by
  refine Finset.sum_subset (Finset.range_mono hN) fun k _ hk => ?_
  rw [Finset.mem_range] at hk
  have : f (m * 2 ^ k) = 0 := by
    by_contra h
    have h1 := Finset.le_sup (f := id) (mem_support_iff.2 h)
    have h2 : k < 2 ^ k := Nat.lt_two_pow_self
    have h3 := Nat.le_mul_of_pos_left (2 ^ k) hm
    simp only [id_eq] at h1
    omega
  rw [this, iterate_map_zero]

lemma red_add (f g : ℕ →₀ A) (m : ℕ) (hm : 0 < m) : red (f + g) m = red f m + red g m := by
  set N := (f + g).support.sup id + f.support.sup id + g.support.sup id + 1
  rw [red_range (f + g) m N hm (by omega), red_range f m N hm (by omega),
    red_range g m N hm (by omega), ← Finset.sum_add_distrib]
  simp

lemma le_swan (f : ℕ →₀ A) (m : ℕ) (ho : Odd m) (h : red f m ≠ 0) : m ≤ swan f := by
  classical
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : m * 2 ^ k ≤ f.support.sup id :=
    Finset.le_sup (f := id) (mem_support_iff.2 fun h0 => hk (by rw [h0, iterate_map_zero]))
  exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_range_succ_iff.2
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans h1), ho, h⟩)

lemma swan_le (f : ℕ →₀ A) (n : ℕ) (h : ∀ m, Odd m → red f m ≠ 0 → m ≤ n) : swan f ≤ n := by
  classical
  refine Finset.sup_le fun m hm => ?_
  rw [Finset.mem_filter] at hm
  exact h m hm.2.1 hm.2.2

lemma wp_add (g h : ℕ →₀ A) : wp (g + h) = wp g + wp h := by
  unfold wp
  rw [mapRange_add fun x y => CharTwo.add_sq x y, mapDomain_add]
  abel

lemma wp_zero : wp (0 : ℕ →₀ A) = 0 := by
  simp [wp]

lemma wp_single (m : ℕ) (b : A) : wp (single m b) = single (2 * m) (b ^ 2) - single m b := by
  rw [wp, mapRange_single, mapDomain_single]

lemma single_reduce (o : ℕ) (ho : 0 < o) (j : ℕ) (a : A) :
    ∃ g : ℕ →₀ A, g 0 = 0 ∧ single (2 ^ j * o) a =
      single o ((frobeniusEquiv A 2).symm^[j] a) + wp g := by
  induction j generalizing a with
  | zero => exact ⟨0, rfl, by simp [wp_zero]⟩
  | succ j ih =>
    obtain ⟨g, hg0, hg⟩ := ih ((frobeniusEquiv A 2).symm a)
    refine ⟨single (2 ^ j * o) ((frobeniusEquiv A 2).symm a) + g,
      by simp [hg0, ho.ne'], ?_⟩
    rw [wp_add, wp_single, frobeniusEquiv_symm_pow_p, pow_succ', mul_assoc,
      Function.iterate_succ_apply, add_left_comm, ← hg, sub_add_cancel]

lemma red_single (o j m : ℕ) (ho : Odd o) (hm : Odd m) (a : A) :
    red (single (2 ^ j * o) a) m = if m = o then (frobeniusEquiv A 2).symm^[j] a else 0 := by
  have key : ∀ k, m * 2 ^ k = 2 ^ j * o → m = o ∧ k = j := fun k h => by
    obtain rfl : m = o := Nat.dvd_antisymm
      ((hm.coprime_two_right.pow_right j).dvd_of_dvd_mul_left ⟨_, h.symm⟩)
      ((ho.coprime_two_right.pow_right k).dvd_of_dvd_mul_right ⟨_, h.trans (mul_comm _ _)⟩)
    rw [mul_comm (2 ^ j)] at h
    exact ⟨rfl, Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_left hm.pos h)⟩
  rw [red_range _ m ((single (2 ^ j * o) a).support.sup id + j + 1) hm.pos (by omega),
    Finset.sum_eq_single_of_mem j (Finset.mem_range.2 (by omega)) fun k _ hk => by
      rw [single_eq_of_ne fun e => hk (key k e).2, iterate_map_zero]]
  split_ifs with h
  · rw [h, mul_comm, single_eq_same]
  · rw [single_eq_of_ne fun e => h (key j e).1, iterate_map_zero]

/-- f is, modulo wp, a principal part supported on odd exponents with coefficients red f. -/
def NF (f : ℕ →₀ A) : Prop :=
  ∃ g r : ℕ →₀ A, g 0 = 0 ∧ f = r + wp g ∧
    (∀ m, Odd m → r m = red f m) ∧ (∀ m, Even m → r m = 0)

lemma NF_add {f h : ℕ →₀ A} (hf : NF f) (hh : NF h) : NF (f + h) := by
  obtain ⟨g, r, g0, e, ro, re⟩ := hf
  obtain ⟨g', r', g0', e', ro', re'⟩ := hh
  refine ⟨g + g', r + r', by simp [g0, g0'], ?_, fun m hm => ?_, fun m hm => ?_⟩
  · rw [e, e', wp_add]
    abel
  · simp [red_add _ _ _ hm.pos, ro m hm, ro' m hm]
  · simp [re m hm, re' m hm]

lemma NF_all (f : ℕ →₀ A) (hf : f 0 = 0) : NF f := by
  rw [← sum_single f]
  refine Finset.sum_induction _ NF (fun _ _ => NF_add)
    ⟨0, 0, rfl, by simp [wp_zero], fun _ _ => by simp [red], fun _ _ => rfl⟩ fun n hn => ?_
  obtain ⟨j, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd
    (show n ≠ 0 from fun h => mem_support_iff.1 hn (h ▸ hf))
  obtain ⟨g, g0, e⟩ := single_reduce o ho.pos j (f (2 ^ j * o))
  refine ⟨g, _, g0, e, fun m hm => ?_, fun m hm => ?_⟩
  · rw [red_single o j m ho hm, single_apply]
    simp only [eq_comm]
  · exact single_eq_of_ne fun h => Nat.not_even_iff_odd.2 ho (h ▸ hm)

lemma unique [IsReduced A] (r g : ℕ →₀ A) (hr : ∀ m, Even m → r m = 0) (hg : g 0 = 0)
    (e : r = wp g) : r = 0 := by
  suffices g = 0 by rw [e, this, wp_zero]
  by_contra h
  obtain ⟨M, hM, hmax⟩ := g.support.exists_max_image id (support_nonempty_iff.2 h)
  have hMm := mem_support_iff.1 hM
  have h2 : g (2 * M) = 0 := by
    by_contra h2
    have := hmax _ (mem_support_iff.2 h2)
    have : M ≠ 0 := fun h0 => hMm (h0 ▸ hg)
    simp at *
    omega
  have h3 := hr _ (even_two_mul M)
  rw [e, wp, Finsupp.sub_apply, h2, sub_zero,
    mapDomain_apply (mul_right_injective₀ two_ne_zero)] at h3
  exact hMm (pow_eq_zero_iff two_ne_zero |>.1 h3)

lemma swan_map {B : Type} [CommRing B] [CharP B 2] [ExpChar B 2] [PerfectRing B 2]
    (φ : A →+* B) (f : ℕ →₀ A) : swan (mapRange φ (map_zero φ) f) ≤ swan f := by
  refine swan_le _ _ fun m ho h => le_swan f m ho fun h0 => h ?_
  rw [red_range _ m (f.support.sup id + 1) ho.pos
    (Nat.succ_le_succ (Finset.sup_mono support_mapRange))]
  simp_rw [mapRange_apply, ← φ.map_iterate_frobeniusEquiv_symm 2, ← map_sum]
  exact (congrArg φ h0).trans (map_zero φ)

lemma swan_eq (f : ℕ →₀ A) (n : ℕ) (h : f n ≠ 0) (hz : ∀ m, f m ≠ 0 → Odd m ∧ m ≤ n) :
    swan f = n := by
  have hr : ∀ m, Odd m → red f m = f m := fun m hm => by
    refine (Finset.sum_eq_single_of_mem 0 (by simp) fun k _ hk => ?_).trans (by simp)
    have : f (m * 2 ^ k) = 0 := by
      by_contra h0
      exact Nat.not_odd_iff_even.2 ((even_two.pow_of_ne_zero hk).mul_left m) (hz _ h0).1
    rw [this, iterate_map_zero]
  have hn := (hz n h).1
  exact le_antisymm (swan_le _ _ fun m ho h0 => (hz m (hr m ho ▸ h0)).2)
    (le_swan f n hn (by rwa [hr n hn]))

end OMA.S_mo_200256

open OMA.S_mo_200256 Polynomial Finsupp in
theorem OMA.solution : type_of% @OMA.S_mo_200256.main := by
  refine ⟨fun A _ _ _ _ _ => ⟨NF_all, unique⟩, fun A B _ _ _ _ _ _ _ _ φ f1 f2 => ?_, ?_⟩
  · have h3 := swan_map φ (f1 + f2)
    rw [mapRange_add'] at h3
    have h1 := swan_map φ f1
    have h2 := swan_map φ f2
    dsimp only
    omega
  · intro k _ _ _ _ ω hω0 hω1
    set φ := PerfectClosure.lift (Polynomial k) 2 k (evalRingHom 0)
    set ι := PerfectClosure.of (Polynomial k) 2
    refine ⟨φ, fun _ => rfl, fun a b c d ha hb hc hd hab hcd hca hdb => ?_⟩
    have inj : Function.Injective ι := fun x y h =>
      (PerfectClosure.eq_iff _ 2 (0, x) (0, y)).1 h
    have sw : ∀ (g : ℕ →₀ Polynomial k) (n j), (g n).coeff j = 1 →
        (∀ m, g m ≠ 0 → Odd m ∧ m ≤ n) → swan (mapRange ι (map_zero ι) g) = n :=
      fun g n j h hz => swan_eq _ n ((map_ne_zero_iff ι inj).2 fun h0 => by simp [h0] at h)
        fun m hm => hz m fun h0 => hm (by simp [h0])
    have sp : ∀ (x y : ℕ) p q, mapRange φ (map_zero φ)
        (mapRange ι (map_zero ι) (single x p + single y q)) =
        single x (p.eval 0) + single y (q.eval 0) := fun x y p q => by
      ext
      simp [mapRange_add', show ∀ p, φ (ι p) = p.eval 0 from fun _ => rfl]
    refine ⟨mapRange ι (map_zero ι) (single c 1 + single a X),
      mapRange ι (map_zero ι) (single d (C ω) + single b (X ^ 2)), sw _ _ 1 ?_ ?_,
      sw _ _ 2 ?_ ?_, ?_⟩
    rotate_right
    rw [← mapRange_add', sp, sp]
    refine ⟨sw _ _ 2 ?_ ?_, ?_, ?_, ?_⟩
    all_goals try refine swan_eq _ _ ?_ ?_
    all_goals simp [single_apply]
    all_goals grind [coeff_one, coeff_X, coeff_C, coeff_zero]
