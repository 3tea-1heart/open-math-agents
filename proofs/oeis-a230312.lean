import OMAStatements.S_oeis_a230312

private def z (n : ℕ) : GaussianInt := ⟨2 * n, 1⟩
private lemma zn (n : ℕ) : (z n).norm = 4 * (n : ℤ) ^ 2 + 1 := by simp [z, Zsqrtd.norm]; ring
private lemma znu {n : ℕ} (hn : 0 < n) : ¬ IsUnit (z n) := fun h => by
  have := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) _).mpr h
  rw [zn] at this; nlinarith only [hn, this]
private lemma zc (n : ℕ) : IsCoprime (z n) (star (z n)) :=
  ⟨⟨n, -1⟩, ⟨-n, 0⟩, by ext <;> (simp [z]; try ring)⟩

private lemma piff {n : ℕ} (hn : 0 < n) : (4 * n ^ 2 + 1).Prime ↔ Irreducible (z n) := by
  constructor
  · intro hp
    refine ⟨znu hn, fun a b hab => ?_⟩
    have he : 4 * n ^ 2 + 1 = a.norm.natAbs * b.norm.natAbs := by
      have := congrArg (fun w : GaussianInt => w.norm.natAbs) hab
      rw [zn, Zsqrtd.norm_mul, Int.natAbs_mul] at this; exact_mod_cast this
    rcases (Nat.dvd_prime hp).mp (he ▸ dvd_mul_right _ _) with ha | ha
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp (Nat.eq_of_mul_eq_mul_left (ha ▸ hp.pos) (by rw [mul_one, ← he, ha])))
  · intro hi
    refine Nat.prime_def_lt'.mpr ⟨by nlinarith only [hn], fun d hd hdn ⟨e, hef⟩ => ?_⟩
    have hm : z n * star (z n) = ((4 * n ^ 2 + 1 : ℕ) : GaussianInt) := by
      simpa [zn] using (Zsqrtd.norm_eq_mul_conj (n := z n)).symm
    have dn (t : ℕ) (ht : z n ∣ (t : GaussianInt)) : 4 * n ^ 2 + 1 ∣ t := by
      obtain ⟨c, hc⟩ := ht
      obtain ⟨q, hq⟩ := hm ▸ (zc n).mul_dvd ⟨c, hc⟩
        ⟨star c, by simpa [star_mul, mul_comm] using congrArg star hc⟩
      have hre : (t : ℤ) = (4 * n ^ 2 + 1 : ℕ) * q.re := by
        simpa [show ∀ k : ℕ, (k : GaussianInt) = ⟨k, 0⟩ from fun _ => by norm_cast, Zsqrtd.re_mul]
          using congrArg Zsqrtd.re hq
      exact Int.natCast_dvd_natCast.mp ⟨q.re, hre⟩
    have hw : z n ∣ (d : GaussianInt) * e := by rw [← Nat.cast_mul, ← hef, ← hm]; exact dvd_mul_right _ _
    rcases hi.prime.dvd_or_dvd hw with h | h
    · have := Nat.le_of_dvd (by omega) (dn d h); omega
    · have he0 : 0 < e := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hef; omega
      have := Nat.le_of_dvd he0 (dn e h); nlinarith only [hd, this, hef]

private lemma od_im {n : ℕ} {w : GaussianInt} (hn : w.norm = (z n).norm)
    (hi : w.im.natAbs = 1) : z n ∣ w ∨ z n ∣ star w := by
  have he : w.re ^ 2 + w.im ^ 2 = (2 * n : ℤ) ^ 2 + 1 := by
    rw [zn] at hn; simp [Zsqrtd.norm] at hn; linarith only [hn]
  have him := Int.natAbs_eq_iff.mp hi
  have hre := sq_eq_sq_iff_eq_or_eq_neg.mp
    (by rcases him with h | h <;> (rw [h] at he; norm_num at he; exact he) : w.re ^ 2 = (2 * n : ℤ) ^ 2)
  rcases hre with hr | hr <;> rcases him with hi' | hi'
  · exact Or.inl ⟨1, by ext <;> simp [z, hr, hi']⟩
  · exact Or.inr ⟨1, by ext <;> simp [z, hr, hi']⟩
  · exact Or.inr ⟨-1, by ext <;> simp [z, hr, hi']⟩
  · exact Or.inl ⟨-1, by ext <;> simp [z, hr, hi']⟩

private lemma od {n : ℕ} {w : GaussianInt} (hn : w.norm = (z n).norm)
    (ho : w.re.natAbs = 1 ∨ w.im.natAbs = 1) : z n ∣ w ∨ z n ∣ star w := by
  rcases ho with hr | hi
  · let u : GaussianInt := ⟨0, 1⟩
    have hu : IsUnit u := ⟨⟨u, -u, by ext <;> simp [u], by ext <;> simp [u]⟩, rfl⟩
    rcases od_im (n := n) (w := w * u) (by rw [Zsqrtd.norm_mul, hn]; simp [u, Zsqrtd.norm])
        (by simpa [u] using hr) with h | h
    · exact Or.inl (hu.dvd_mul_right.mp h)
    · rw [star_mul] at h; exact Or.inr (hu.star.dvd_mul_left.mp h)
  · exact od_im hn hi

private lemma unit_im {n : ℕ} {w : GaussianInt} (h : w.norm = (z n).norm)
    (hd : z n ∣ w) : w.re.natAbs = 1 ∨ w.im.natAbs = 1 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hd
  have hu : a ^ 2 + b ^ 2 = 1 := by
    have := mul_eq_left₀ (show (z n).norm ≠ 0 by rw [zn]; positivity) |>.mp
      (by rw [← Zsqrtd.norm_mul]; exact h)
    change a * a - (-1) * b * b = 1 at this; linarith only [this]
  have hab : a = 0 ∨ b = 0 := by
    by_contra! ⟨ha, hb⟩; have := sq_pos_of_ne_zero ha; have := sq_pos_of_ne_zero hb; omega
  rcases hab with rfl | rfl <;> norm_num at hu <;> rcases hu with rfl | rfl <;> simp [z]

private lemma rep_eo {n l r : ℕ} (hn : 0 < n) (h : l ^ 2 + r ^ 2 = 4 * n ^ 2 + 1)
    (hl : l % 2 = 0) (hr : r % 2 = 1) (hr1 : r ≠ 1) :
    ∃ x k : ℕ, 0 < x ∧ x < n ∧ n ^ 2 = x ^ 2 + k * (k + 1) := by
  have hl0 : l ≠ 0 := fun h0 => by
    subst h0; simp at h
    rcases le_or_gt r (2 * n) with hb | hb
    · nlinarith only [h, show r ^ 2 ≤ (2 * n) ^ 2 by gcongr]
    · nlinarith only [h, show (2 * n + 1) ^ 2 ≤ r ^ 2 by gcongr; omega, hn]
  have h' : (2 * (l / 2)) ^ 2 + (2 * (r / 2) + 1) ^ 2 = 4 * n ^ 2 + 1 := by
    rwa [show 2 * (l / 2) = l by omega, show 2 * (r / 2) + 1 = r by omega]
  exact ⟨l / 2, r / 2, by omega, by nlinarith only [h', show 1 ≤ r / 2 by omega], by nlinarith only [h']⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a230312.main := by
  intro n hn; constructor
  · intro h; by_contra hp
    obtain ⟨a, b, hz, hau, hbu⟩ : ∃ a b : GaussianInt, z n = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
      simpa [irreducible_iff, znu hn, not_forall, not_or] using mt (piff hn).mpr hp
    let w := a * star b
    have he : w.norm = (z n).norm := by simp [w, hz]
    have ho : ¬ (w.re.natAbs = 1 ∨ w.im.natAbs = 1) := fun ho => by
      have ca := zc n; rw [hz, star_mul] at ca
      have nz (x y : GaussianInt) (q : z n = x * y) : x ≠ 0 := fun h0 => by
        have := congrArg Zsqrtd.im q; simp [h0, z] at this
      rcases od he ho with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact hbu (ca.isUnit_of_dvd' (dvd_mul_left _ _) ((Dvd.intro c (mul_left_cancel₀ (nz a b hz)
          (by rw [hz, mul_assoc] at hc; exact hc)).symm).trans (dvd_mul_right _ _)))
      · exact hau (ca.isUnit_of_dvd' (dvd_mul_right _ _) ((Dvd.intro c (mul_left_cancel₀
          (nz b a (mul_comm a b ▸ hz)) (by rw [show star w = b * star a by simp [w, star_mul], hz,
            show a * b * c = b * (a * c) by ring] at hc; exact hc)).symm).trans (dvd_mul_left _ _)))
    have hsq : w.re.natAbs ^ 2 + w.im.natAbs ^ 2 = 4 * n ^ 2 + 1 := by
      have he' := GaussianInt.natAbs_norm_eq w; rw [he, zn] at he'
      have : (4 * (n : ℤ) ^ 2 + 1).natAbs = 4 * n ^ 2 + 1 := by
        rw [show 4 * (n : ℤ) ^ 2 + 1 = ((4 * n ^ 2 + 1 : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
      rw [this] at he'; simpa [pow_two] using he'.symm
    have hmod : (w.re.natAbs * w.re.natAbs + w.im.natAbs * w.im.natAbs) % 2 = 1 := by
      rw [← pow_two, ← pow_two]; omega
    have ⟨hl, hr⟩ := not_or.mp ho
    rcases Nat.mod_two_eq_zero_or_one w.re.natAbs with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one w.im.natAbs with hb | hb
    · simp [Nat.add_mod, Nat.mul_mod, ha, hb] at hmod
    · exact h (rep_eo hn hsq ha hb hr)
    · exact h (rep_eo hn (by rw [add_comm]; exact hsq) hb ha hl)
    · simp [Nat.add_mod, Nat.mul_mod, ha, hb] at hmod
  · rintro hp ⟨x, k, hx, hxn, he⟩
    let w : GaussianInt := ⟨2 * x, 2 * k + 1⟩
    have hn' : w.norm = (z n).norm := by
      have : (n : ℤ) ^ 2 = (x : ℤ) ^ 2 + (k : ℤ) * (k + 1) := by exact_mod_cast he
      rw [zn]; simp [w, Zsqrtd.norm]; linarith only [this]
    have hd : z n ∣ w * star w := by
      rw [← Zsqrtd.norm_eq_mul_conj, hn', Zsqrtd.norm_eq_mul_conj]; exact dvd_mul_right _ _
    have hobs : w.re.natAbs = 1 ∨ w.im.natAbs = 1 := by
      rcases ((piff hn).mp hp).prime.dvd_or_dvd hd with h | h
      · exact unit_im hn' h
      · simpa using unit_im (w := star w) (by simpa [Zsqrtd.norm] using hn') h
    have : k ≠ 0 := fun h0 => by rw [h0] at he; nlinarith only [hxn, he]
    simp [w] at hobs; omega
