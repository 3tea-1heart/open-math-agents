import OMAStatements.S_mo_429716

namespace OMA.P429716
open OMA.S_mo_429716 Prod.Lex Filter

theorem ev {a b a' b' : ℚ} (h : toLex (a, b) < toLex (a', b')) :
    ∀ᶠ m : ℕ in atTop, a * m + b < a' * m + b' := by
  rcases toLex_lt_toLex.1 h with h | ⟨rfl, h⟩
  · exact ((tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 h)).eventually_gt_atTop (b - b')).mono
      fun _ _ => by linarith
  · exact .of_forall fun _ => by simpa using h

theorem ev_le (a b a' b' : ℚ) :
    (∀ᶠ m : ℕ in atTop, a * m + b ≤ a' * m + b') ↔ toLex (a, b) ≤ toLex (a', b') :=
  ⟨fun h => not_lt.1 fun c => let ⟨_, h1, h2⟩ := (h.and (ev c)).exists; h2.not_ge h1,
    fun h => h.eq_or_lt.elim (by simp +contextual) fun c => (ev c).mono fun _ => le_of_lt⟩

theorem ev_lt (a b a' b' : ℚ) :
    (∀ᶠ m : ℕ in atTop, a * m + b < a' * m + b') ↔ toLex (a, b) < toLex (a', b') :=
  ⟨fun h => not_le.1 fun c => let ⟨_, h1, h2⟩ := (h.and ((ev_le ..).2 c)).exists; h1.not_ge h2, ev⟩

def v (F : Inv) : ℚ ×ₗ ℚ := toLex (F.d / F.r, F.χ / F.r)

theorem surf (h c : ℚ) (S : Set Inv) (E : Inv) (hS : Smaller S E) :
    (GiesekerSS (hilbSurface h c) S E ↔ ∀ F ∈ S, v F ≤ v E) ∧
      (GiesekerS (hilbSurface h c) S E ↔ ∀ F ∈ S, v F < v E) := by
  have red : ∀ G : Inv, 0 < G.r → ∀ m : ℕ, hilbSurface h c G m / G.r =
      h * m ^ 2 / 2 + c * m + (G.d / G.r * m + G.χ / G.r) := fun G hG m => by
    have : (G.r : ℚ) ≠ 0 := by positivity
    unfold hilbSurface; field_simp; ring
  constructor <;> refine forall₂_congr fun F hF => ?_ <;>
  · have h1 := (hS F hF).1
    simp only [red F h1, red E (h1.trans (hS F hF).2), add_le_add_iff_left, add_lt_add_iff_left,
      ← eventually_atTop, ev_le, ev_lt, v]

theorem key {r s : ℕ} {a b c d : ℤ} (h : 0 < r ∧ r < s) (hg : Int.gcd (Int.gcd s b) d = 1)
    (h1 : (a : ℚ) / r = b / s) (h2 : (c : ℚ) / r = d / s) : False := by
  have dv : ∀ a b : ℤ, (a : ℚ) / r = b / s → (s : ℤ) ∣ r * b := fun a b e => by
    rw [← Rat.mkRat_eq_div, ← Rat.mkRat_eq_div, Rat.mkRat_eq_iff (by omega) (by omega)] at e
    exact ⟨a, by linarith⟩
  have := Int.dvd_coe_gcd (Int.dvd_coe_gcd (dvd_mul_left (s : ℤ) r) (dv _ _ h1)) (dv _ _ h2)
  simp [Int.gcd_mul_left, hg, Int.natCast_dvd_natCast] at this
  exact (Nat.le_of_dvd h.1 this).not_gt h.2

end OMA.P429716

open OMA.P429716 OMA.S_mo_429716 Prod.Lex Filter in
theorem OMA.solution : type_of% @OMA.S_mo_429716.main :=
  by
  refine ⟨fun k g S E hS => ?_, fun h c S E hS => ?_, fun h c => ?_, fun h c S E hS => ?_,
    fun L _ _ _ r d h0 hd0 hr hd hlt ⟨N, hN⟩ => ?_⟩
  · constructor <;> refine forall₂_congr fun F hF => ?_ <;>
    · have h1 := (hS F hF).1
      simp [hilbCurve, add_div, h1.ne', (h1.trans (hS F hF).2).ne', ← eventually_atTop]
  · simp only [surf h c S E hS]
    exact ⟨fun H F hF => toLex_lt_toLex.2 (.inl (H F hF)), fun H F hF => (H F hF).le,
      fun H F hF => monotone_fst_ofLex (H F hF)⟩
  · have sm : ∀ x y : ℤ, Smaller {⟨1, 0, x⟩} ⟨2, 0, y⟩ := by simp [Smaller]
    refine ⟨⟨_, _, sm 0 1, ?_⟩, ⟨_, _, sm 0 0, ?_⟩, ⟨_, _, sm 1 1, ?_⟩⟩ <;>
      norm_num [SlopeS, SlopeSS, surf h c _ _ (sm _ _), v, toLex_lt_toLex, toLex_le_toLex]
  · simp only [surf h c S E hS]
    exact ⟨fun hg H F hF => (H F hF).lt_of_ne fun e => key (hS F hF) (by simp [hg]) e e,
      fun hg H F hF => (H F hF).lt_of_ne fun e => key (hS F hF) hg (congr_arg Prod.fst e) (congr_arg Prod.snd e)⟩
  · have hle : ∀ a, r a ≤ r ⊤ := fun a =>
      le_top.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => by have := hlt _ _ h; omega
    have hpos : ∀ a, a ≠ ⊥ → (0 : ℚ) < r a := fun a ha => mod_cast Nat.pos_of_ne_zero ((h0 a).not.2 ha)
    obtain ⟨_, ⟨M, ⟨hM, hM'⟩, rfl⟩, hmax⟩ := Set.exists_max_image
      ((fun a => (r a, d a)) '' {a | a ≠ ⊥ ∧ (d ⊤ : ℚ) / r ⊤ ≤ d a / r a})
      (fun p => toLex ((p.2 : ℚ) / p.1, p.1))
      (((Set.finite_Iic (r ⊤)).prod (Set.finite_Icc (min (d ⊤) 0) N)).subset <| by
        rintro _ ⟨a, ⟨ha, h⟩, rfl⟩
        refine ⟨hle a, ?_, hN a⟩
        rw [div_le_div_iff₀ (hpos _ top_ne_bot) (hpos a ha)] at h
        norm_cast at h
        have h1 : (r a : ℤ) ≤ r ⊤ := mod_cast hle a
        have h2 : (0 : ℤ) < r a := mod_cast hpos a ha
        by_contra! hc
        nlinarith [lt_min_iff.1 hc]) ⟨_, ⊤, ⟨top_ne_bot, le_rfl⟩, rfl⟩
    set s := (d M : ℚ) / r M
    have key : ∀ a, a ≠ ⊥ → toLex ((d a : ℚ) / r a, r a) ≤ toLex (s, r M) := fun a ha =>
      (le_or_gt ((d ⊤ : ℚ) / r ⊤) (d a / r a)).elim (fun h => hmax _ ⟨a, ⟨ha, h⟩, rfl⟩)
        fun h => toLex_le_toLex.2 (.inl (h.trans_le hM'))
    have hs : ∀ a, (d a : ℚ) ≤ s * r a := fun a => by
      by_cases ha : a = ⊥
      · simp [ha, hd0, (h0 ⊥).2]
      · exact (div_le_iff₀ (hpos a ha)).1 (monotone_fst_ofLex (key a ha))
    have eM : s * r M = d M := div_mul_cancel₀ _ (hpos M hM).ne'
    have main : ∀ a, a ≠ ⊥ → (d a : ℚ) / r a ≤ s ∧ ((d a : ℚ) / r a = s → a ≤ M) := fun a ha => by
      refine ⟨monotone_fst_ofLex (key a ha), fun h => ?_⟩
      rw [div_eq_iff (hpos a ha).ne'] at h
      have h2 : (r (a ⊔ M) : ℚ) + r (a ⊓ M) = r a + r M := mod_cast hr a M
      have h3 : (d (a ⊔ M) : ℚ) + d (a ⊓ M) = d a + d M := mod_cast hd a M
      have h4 : (d (a ⊔ M) : ℚ) = s * r (a ⊔ M) :=
        le_antisymm (hs _) (by linear_combination hs (a ⊓ M) + s * h2 - h3 - h + eM)
      have h5 : a ⊔ M ≠ ⊥ := ne_bot_of_le_ne_bot hM le_sup_right
      have h6 : r (a ⊔ M) ≤ r M := (toLex_le_toLex'.1 (key _ h5)).2 ((div_eq_iff (hpos _ h5).ne').2 h4)
      by_contra hc
      rcases hlt M (a ⊔ M) (right_lt_sup.2 hc) with h7 | ⟨h7, h8⟩
      · omega
      · have : (d M : ℚ) < d (a ⊔ M) := mod_cast h8
        rw [← h7] at h4
        linarith
    refine ⟨M, ⟨hM, main, ?_, fun h => ?_⟩, fun M' ⟨h1, h2, _⟩ => ?_⟩
    · rintro rfl a ha
      exact (main a ha).1
    · exact top_le_iff.1 ((main _ top_ne_bot).2 ((main _ top_ne_bot).1.antisymm (h M hM)))
    · have e := (main M' h1).1.antisymm (h2 M hM).1
      exact ((main M' h1).2 e).antisymm ((h2 M hM).2 e.symm)
