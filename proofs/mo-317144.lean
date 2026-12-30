import OMAStatements.S_mo_317144
import Mathlib

-- Credit: @pankajarm

namespace OMA.X317144

open OMA.S_mo_317144 Submodule

variable {K L : Type} [CommRing K] [AddCommGroup L] [Module K L] (br : L →ₗ[K] L →ₗ[K] L)

theorem br_iSup {ι κ : Sort*} {s : ι → Submodule K L} {t : κ → Submodule K L} {T : Submodule K L}
    (h : ∀ i k, ∀ u ∈ s i, ∀ v ∈ t k, br u v ∈ T) :
    ∀ u ∈ ⨆ i, s i, ∀ v ∈ ⨆ k, t k, br u v ∈ T := by
  simp only [← map₂_le, map₂_iSup_left, map₂_iSup_right, iSup_le_iff] at h ⊢
  intros; apply h

theorem br_F {G : ℤ → Submodule K L} (hG : ∀ i j, ∀ u ∈ G i, ∀ v ∈ G j, br u v ∈ G (i + j))
    (a b c : ℤ) (h : c ≤ a + b) :
    ∀ u ∈ ⨆ k : {k // a ≤ k}, G k, ∀ v ∈ ⨆ k : {k // b ≤ k}, G k,
      br u v ∈ ⨆ k : {k // c ≤ k}, G k :=
  br_iSup br fun i j u hu v hv =>
    mem_iSup_of_mem ⟨i + j, h.trans (add_le_add i.2 j.2)⟩ (hG _ _ u hu v hv)

theorem filt_top {G : ℤ → Submodule K L} (c : ℤ) (htop : (⨆ k, G k) = ⊤)
    (hz : ∀ k < c, G k = ⊥) : ⊤ ≤ ⨆ k : {k // c ≤ k}, G k := by
  rw [← htop]; refine iSup_le fun k => ?_
  by_cases hk : c ≤ k
  · exact le_iSup_of_le ⟨k, hk⟩ le_rfl
  · simp [hz k (not_le.1 hk)]

theorem gen {L : Type} [AddCommGroup L] [Module ℚ L] (br : L →ₗ[ℚ] L →ₗ[ℚ] L) (x y : L)
    (h : ∀ w, ∃ a b c d : ℚ, w = a • x + b • y + c • br x y + d • br x (br x y)) :
    lieSubgen ℚ L br x y = ⊤ :=
  eq_top_iff'.2 fun w => mem_sInf.2 fun S ⟨h0, h1, hb⟩ => by
    obtain ⟨a, b, c, d, rfl⟩ := h w
    have h2 := hb _ h0 _ h1
    exact add_mem (add_mem (add_mem (S.smul_mem a h0) (S.smul_mem b h1)) (S.smul_mem c h2))
      (S.smul_mem d (hb _ h0 _ h2))

theorem b2_eq (u v : Fin 2 → ℚ) : b2Br u v = ![0, u 0 * v 1 - u 1 * v 0] := by
  funext i; fin_cases i <;> rfl

theorem heis_eq (u v : Fin 3 → ℚ) : heisBr u v = ![0, 0, u 0 * v 1 - u 1 * v 0] := by
  funext i; fin_cases i <;> rfl

theorem engel_eq (u v : Fin 4 → ℚ) :
    engelBr u v = ![0, 0, u 0 * v 1 - u 1 * v 0, u 0 * v 2 - u 2 * v 0] := by
  funext i; fin_cases i <;> rfl

theorem sl2_eq (u v : Fin 3 → ℚ) : sl2Br u v =
    ![2 * (u 2 * v 0 - u 0 * v 2), -2 * (u 2 * v 1 - u 1 * v 2), u 0 * v 1 - u 1 * v 0] := by
  funext i; fin_cases i <;> rfl

theorem gl3_apply (A B : Fin 3 → Fin 3 → ℚ) (i j : Fin 3) : gl3Br A B i j =
    (A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j) -
        (B i 0 * A 0 j + B i 1 * A 1 j + B i 2 * A 2 j) := rfl

theorem sl2_ideal (I : Submodule ℚ (Fin 3 → ℚ)) (hI : ∀ u, ∀ v ∈ I, sl2Br u v ∈ I)
    (hE : ![1, 0, 0] ∈ I) : I = ⊤ :=
  eq_top_iff'.2 fun w => by
    have hH := hI ![0, 1, 0] _ hE
    convert add_mem (add_mem (I.smul_mem (w 0) hE) (I.smul_mem (-w 1 / 2) (hI ![0, 1, 0] _ hH)))
      (I.smul_mem (-w 2) hH)
    funext i; fin_cases i <;> simp [sl2_eq]

end OMA.X317144

open OMA.S_mo_317144 OMA.X317144 Submodule in
theorem OMA.solution : type_of% @OMA.S_mo_317144.main :=
  by
  refine ⟨fun br G hG => ⟨fun a b x y hx hy => ?_, fun M htop hz => ?_, fun M htop hz hab => ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [← iSup_eq_if]
    refine sInf_le ⟨mem_iSup_of_mem 1 (mem_iSup_of_mem 0 (mem_iSup_of_mem le_rfl (by simpa))),
      mem_iSup_of_mem 0 (mem_iSup_of_mem 1 (mem_iSup_of_mem le_rfl (by simpa))), ?_⟩
    apply br_iSup br; intro p p'
    apply br_iSup br; intro q q'
    apply br_iSup br; intro h h' u hu v hv
    refine mem_iSup_of_mem (p + p') (mem_iSup_of_mem (q + q') (mem_iSup_of_mem (by omega) ?_))
    convert hG _ _ u hu v hv using 2; push_cast; ring
  · have h0 := filt_top 1 htop fun k hk => hz k (.inl (by omega))
    have key : ∀ n : ℕ, lowerCentral _ _ br n ≤ ⨆ k : {k : ℤ // n + 1 ≤ k}, G k :=
      Nat.rec h0 fun n ih => span_le.2 fun z ⟨u, v, hv, e⟩ =>
        e ▸ br_F br hG 1 _ _ (by omega) u (h0 trivial) v (ih hv)
    exact le_bot_iff.1 ((key M).trans (iSup_le fun k => (hz k (.inr (by have := k.2; omega))).le))
  · have h0 := filt_top 0 htop fun k hk => hz k (.inl hk)
    have key : ∀ n : ℕ, derivedSeries _ _ br (n + 1) ≤ ⨆ k : {k : ℤ // n + 1 ≤ k}, G k := by
      refine Nat.rec (span_le.2 fun z ⟨u, _, v, _, e⟩ =>
          e ▸ br_iSup br (fun i j u hu v hv => ?_) u (h0 trivial) v (h0 trivial))
        fun n ih => span_le.2 fun z ⟨u, hu, v, hv, e⟩ =>
          e ▸ br_F br hG _ _ _ (by omega) u (ih hu) v (ih hv)
      by_cases hij : 1 ≤ i.1 + j.1
      · exact mem_iSup_of_mem ⟨_, hij⟩ (hG _ _ u hu v hv)
      · have := i.2; have := j.2
        rw [show i.1 = 0 by omega] at hu
        rw [show j.1 = 0 by omega] at hv
        simp [hab u hu v hv]
    exact le_bot_iff.1 ((key M).trans (iSup_le fun k => (hz k (.inr (by have := k.2; omega))).le))
  · exact fun u v w => by constructor <;> funext i <;> fin_cases i <;> simp [b2_eq] <;> ring
  · exact gen _ _ _ fun w => ⟨w 0, w 1, 0, 0, by funext i; fin_cases i <;> simp⟩
  · have h1 : derivedSeries ℚ (Fin 2 → ℚ) b2Br 1 ≤ LinearMap.ker (LinearMap.proj 0) :=
      span_le.2 fun z ⟨u, _, v, _, e⟩ => by simp [e, b2_eq]
    refine span_eq_bot.2 fun z ⟨u, hu, v, hv, e⟩ => ?_
    have a : u 0 = 0 := h1 hu
    have b : v 0 = 0 := h1 hv
    simp [e, b2_eq, a, b]
  · intro n h
    have : ∀ n, iterAd b2Br (fun | 0 => 1 | _ => 0) n (fun | 1 => 1 | _ => 0) =
        fun | 1 => 1 | _ => 0 :=
      Nat.rec rfl fun n ih => by rw [iterAd, ih, b2_eq]; funext i; fin_cases i <;> simp
    exact one_ne_zero (congrFun ((this n).symm.trans h) 1)
  · exact fun u v w => by constructor <;> funext i <;> fin_cases i <;> simp [heis_eq] <;> ring
  · exact gen _ _ _ fun w => ⟨w 0, w 1, w 2, 0, by funext i; fin_cases i <;> simp [heis_eq, Matrix.vecHead, Matrix.vecTail]⟩
  · intro h
    have hm : heisBr ![1, 0, 0] ![0, 1, 0] ∈ lowerCentral ℚ (Fin 3 → ℚ) heisBr 1 :=
      subset_span ⟨_, _, trivial, rfl⟩
    rw [h, mem_bot, heis_eq] at hm
    simpa using congrFun hm 2
  · have h1 : lowerCentral ℚ (Fin 3 → ℚ) heisBr 1 ≤
        LinearMap.ker (LinearMap.proj 0) ⊓ LinearMap.ker (LinearMap.proj 1) :=
      span_le.2 fun z ⟨u, v, _, e⟩ => by simp [e, heis_eq]
    refine span_eq_bot.2 fun z ⟨u, v, hv, e⟩ => ?_
    have b := h1 hv
    simp_all [heis_eq]
  · exact fun u v w => by constructor <;> funext i <;> fin_cases i <;> simp [engel_eq] <;> ring
  · exact gen _ _ _ fun w => ⟨w 0, w 1, w 2, w 3, by
      funext i; fin_cases i <;> simp [engel_eq, Matrix.vecHead, Matrix.vecTail]⟩
  · intro h
    have hm : engelBr ![1, 0, 0, 0] (engelBr ![1, 0, 0, 0] ![0, 1, 0, 0]) ∈
        lowerCentral ℚ (Fin 4 → ℚ) engelBr 2 :=
      subset_span ⟨_, _, subset_span ⟨_, _, trivial, rfl⟩, rfl⟩
    rw [h, mem_bot] at hm
    simpa [engel_eq] using congrFun hm 3
  · have h1 : lowerCentral ℚ (Fin 4 → ℚ) engelBr 1 ≤
        LinearMap.ker (LinearMap.proj 0) ⊓ LinearMap.ker (LinearMap.proj 1) :=
      span_le.2 fun z ⟨u, v, _, e⟩ => by simp [e, engel_eq]
    have h2 : lowerCentral ℚ (Fin 4 → ℚ) engelBr 2 ≤
        LinearMap.ker (LinearMap.proj 0) ⊓ LinearMap.ker (LinearMap.proj 1) ⊓
          LinearMap.ker (LinearMap.proj 2) :=
      span_le.2 fun z ⟨u, v, hv, e⟩ => by
        have b := h1 hv
        simp_all [engel_eq]
    refine span_eq_bot.2 fun z ⟨u, v, hv, e⟩ => ?_
    have b := h2 hv
    simp_all [engel_eq]
  · exact fun u v w => by
      constructor <;> funext i <;> fin_cases i <;>
        simp [sl2_eq, Matrix.vecHead, Matrix.vecTail] <;> ring
  · exact gen _ _ _ fun w => ⟨w 0, w 1, w 2, 0, by
      funext i; fin_cases i <;> simp [sl2_eq, Matrix.vecHead, Matrix.vecTail]⟩
  · refine Nat.rec rfl fun n ih => ?_
    show commSubmod _ _ _ _ = _
    rw [ih]
    refine sl2_ideal _ (fun u v _ => subset_span ⟨u, trivial, v, trivial, rfl⟩)
      ((smul_mem_iff _ (two_ne_zero' ℚ)).1
        (subset_span ⟨![0, 0, 1], trivial, ![1, 0, 0], trivial, ?_⟩))
    funext i; fin_cases i <;> simp [sl2_eq]
  · intro I hI
    refine or_iff_not_imp_left.2 fun hb => ?_
    obtain ⟨v, hv, hv0⟩ := exists_mem_ne_zero_of_ne_bot hb
    have key : ∀ (c : ℚ) x, x ∈ I → c ≠ 0 → x = c • ![1, 0, 0] → I = ⊤ :=
      fun c x hx hc e => sl2_ideal I hI ((I.smul_mem_iff hc).1 (e ▸ hx))
    by_cases h1 : v 1 = 0
    · by_cases h2 : v 2 = 0
      · have e : v = v 0 • ![1, 0, 0] := by funext i; fin_cases i <;> simp [h1, h2]
        exact key _ v hv (fun h0 => hv0 (by rw [e, h0, zero_smul])) e
      · refine key (-2 * v 2) _ (hI ![1, 0, 0] _ hv) (by simpa) ?_
        funext i; fin_cases i <;> simp [sl2_eq, h1]
    · refine key (-2 * v 1) _ (hI ![1, 0, 0] _ (hI ![1, 0, 0] _ hv)) (by simpa) ?_
      funext i; fin_cases i <;> simp [sl2_eq]
  · exact fun A B C => ⟨by funext i j; simp [gl3_apply], by funext i j; simp [gl3_apply]; ring⟩
  · refine fun A hA => mem_sInf.2 fun S ⟨hE, hF, hb⟩ => ?_
    have hh := hb _ hE _ hF
    have h4 := hb _ hh _ hE
    have h5 := hb _ hh _ hF
    convert add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
      (S.smul_mem (A 0 1) hE) (S.smul_mem ((A 1 2 - A 0 1) / 3) h4)) (S.smul_mem (A 1 0) hF))
      (S.smul_mem ((2 * A 1 0 - A 2 1) / 6) h5)) (S.smul_mem (A 0 2 / 3) (hb _ hE _ h4)))
      (S.smul_mem (A 2 0 / 6) (hb _ hF _ h5))) (S.smul_mem (A 0 0) hh))
      (S.smul_mem ((A 1 1 - A 0 0) / 6) (hb _ h4 _ hF))
    have : A 2 2 = -A 0 0 - A 1 1 := by linarith
    funext a b; fin_cases a <;> fin_cases b <;> simp [gl3_apply, sl3E, sl3F, this] <;> norm_num <;> ring
