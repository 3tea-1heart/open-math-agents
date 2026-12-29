import OMAStatements.S_oeis_a309514

/-!
# A309514: `a(9) = 24816752` is false (`a(9) ≡ 2 (mod 4)`)

Original disproof and symmetry argument: @Cameron-Lyons (PR #174309).
This revision shortens the symmetry, center-column, and fixed-point parity lemmas.

Diagonal reflection swaps vertical and horizontal winning crossings (a winning
crossing cannot connect `(0, 0)` to `(8, 8)` because dropping `(0, 0)` gives a
shorter crossing). Reflecting horizontally across column `4` is an involution
on vertical winning crossings whose unique fixed point is the straight column-`4`
crossing `p0`, so the number of vertical winning crossings is odd and `a(9) ≡ 2 (mod 4)`.
-/

namespace OMA.P_oeis_a309514

open OMA.S_oeis_a309514 List Finset

instance {n : ℕ} : DecidableRel (@adjacent n) := fun _ _ => by unfold adjacent; infer_instance
instance {n : ℕ} (u v : Cell n) : Decidable (spans u v) := by unfold spans; infer_instance

def swapC (x : Cell 9) : Cell 9 := (x.2, x.1)
def flipC (x : Cell 9) : Cell 9 := (x.1, x.2.rev)

def isVert (p : List (Cell 9)) : Prop :=
  match p.head?, p.getLast? with
  | some u, some v => u.1.val = 0 ∧ v.1.val + 1 = 9
  | _, _ => False

def p0 : List (Cell 9) := (finRange 9).map (·, 4)

lemma swap_inv : Function.Involutive swapC := fun _ => rfl
lemma flip_inv : Function.Involutive flipC := fun x => Prod.ext rfl (Fin.rev_rev x.2)

lemma map_inv {f : Cell 9 → Cell 9} (hf : Function.Involutive f) :
    Function.Involutive (map f) := fun p => by
  simp only [List.map_map, show f ∘ f = id from funext hf, map_id]

lemma mem_map_inv {f : Cell 9 → Cell 9} (hf : Function.Involutive f) {p q : List (Cell 9)}
    (hsub : ∀ x ∈ q, x ∈ p.map f) : ∀ x ∈ q.map f, x ∈ p := by
  intro x hx
  rcases mem_map.mp hx with ⟨y, hy, rfl⟩
  rcases mem_map.mp (hsub y hy) with ⟨z, hz, e⟩
  rwa [← e, hf z]

lemma adj_flip {u v : Cell 9} : adjacent u v → adjacent (flipC u) (flipC v) := by
  unfold adjacent flipC; simp only [Fin.ext_iff, Fin.val_rev]; omega

lemma adj_symm {u v : Cell 9} : adjacent u v → adjacent v u := by unfold adjacent; omega

lemma crossing_swap {p : List (Cell 9)} (hc : crossing p) : crossing (p.map swapC) := by
  rcases hc with ⟨hn, hch, u, v, hh, hl, hs⟩
  exact ⟨hn.map swap_inv.injective, isChain_map_of_isChain swapC (fun _ _ => Or.symm) hch,
    swapC u, swapC v, by simp [hh], by simp [hl], hs.symm⟩

lemma winning_swap {p : List (Cell 9)} (hw : winning p) : winning (p.map swapC) :=
  ⟨crossing_swap hw.1, fun ⟨q, hcq, hl, hs⟩ =>
    hw.2 ⟨q.map swapC, crossing_swap hcq, by simpa using hl, mem_map_inv swap_inv hs⟩⟩

lemma isVert_swap {p : List (Cell 9)} (hw : winning p) : isVert (p.map swapC) ↔ ¬isVert p := by
  rcases hw.1 with ⟨hn, hch, u, v, hh, hl, hs⟩
  have hnc : ¬((u.1.val = 0 ∧ v.1.val + 1 = 9) ∧ (u.2.val = 0 ∧ v.2.val + 1 = 9)) := by
    rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have ⟨hu, hv⟩ : u = (0, 0) ∧ v = (8, 8) :=
      ⟨Prod.ext (Fin.ext h1) (Fin.ext h3),
       Prod.ext (Fin.ext (show v.1.val = 8 by omega)) (Fin.ext (show v.2.val = 8 by omega))⟩
    subst hu hv
    rcases p with _ | ⟨_, _ | ⟨x1, r⟩⟩
    · simp at hh
    · simp at hh hl; exact absurd (hh.symm.trans hl) (by decide)
    · simp only [head?_cons, Option.some.injEq] at hh; subst hh
      rw [isChain_cons_cons] at hch; rw [nodup_cons] at hn
      exact hw.2 ⟨x1 :: r, ⟨hn.2, hch.2, x1, (8, 8), rfl, by simpa using hl,
        (by decide : ∀ x : Cell 9, adjacent (0, 0) x → spans x (8, 8)) x1 hch.1⟩,
        by simp, fun _ hy => mem_cons_of_mem _ hy⟩
  simp only [isVert, head?_map, getLast?_map, hh, hl, Option.map_some, swapC]
  rcases hs with h | h
  · exact ⟨fun h' h0 => hnc ⟨h0, h'⟩, fun hn => absurd h hn⟩
  · exact ⟨fun _ h' => hnc ⟨h', h⟩, fun _ => h⟩

lemma crossing_flip {p : List (Cell 9)} (hc : crossing p) :
    ∃ r, crossing r ∧ r.length = p.length ∧ ∀ x ∈ r, x ∈ p.map flipC := by
  rcases hc with ⟨hn, hch, u, v, hh, hl, h1 | h2⟩
  · exact ⟨p.map flipC, ⟨hn.map flip_inv.injective, isChain_map_of_isChain flipC (fun _ _ => adj_flip) hch,
      flipC u, flipC v, by simp [hh], by simp [hl], Or.inl h1⟩, by simp, fun _ hx => hx⟩
  · exact ⟨(p.map flipC).reverse, ⟨nodup_reverse.mpr (hn.map flip_inv.injective),
      isChain_reverse.mpr ((isChain_map_of_isChain flipC (fun _ _ => adj_flip) hch).imp
        fun _ _ => adj_symm),
      flipC v, flipC u, by simp [hl], by simp [hh],
      Or.inr (by simp only [flipC, Fin.val_rev]; omega)⟩, by simp, fun _ hx => mem_reverse.mp hx⟩

lemma winning_flip_vert {p : List (Cell 9)} (hw : winning p) (hv : isVert p) :
    winning (p.map flipC) ∧ isVert (p.map flipC) := by
  rcases hw.1 with ⟨hn, hch, u, v, hh, hl, _⟩
  simp only [isVert, hh, hl] at hv
  refine ⟨⟨⟨hn.map flip_inv.injective, isChain_map_of_isChain flipC (fun _ _ => adj_flip) hch,
    flipC u, flipC v, by simp [hh], by simp [hl], Or.inl hv⟩, fun ⟨q, hcq, hlen, hsub⟩ => ?_⟩,
    by simpa [isVert, hh, hl, flipC] using hv⟩
  obtain ⟨r, hcr, hrlen, hrsub⟩ := crossing_flip hcq
  exact hw.2 ⟨r, hcr, by simpa [hrlen] using hlen, fun x hx => mem_map_inv flip_inv hsub x (hrsub x hx)⟩

lemma col4_eq_p0 {p : List (Cell 9)} (hc : crossing p) (h4 : ∀ x ∈ p, x.2 = 4) : p = p0 := by
  rcases hc with ⟨hn, hch, u, v, hh, hl, hs⟩
  have hpre : ∀ q : List (Cell 9), q.Nodup → q.IsChain adjacent →
      (∀ x ∈ q, x.2 = 4) → (∀ x ∈ q.head?, x = (0, 4)) → q ∈ p0.inits := by
    intro q
    induction q using reverseRecOn with
    | nil => decide
    | append_singleton s x ih =>
      intro qn qc q4 qh
      exact (by decide : ∀ t ∈ p0.inits, ∀ a : Cell 9, a.2 = 4 →
          (t ++ [a]).head? = some (0, 4) → (t ++ [a]).Nodup →
          (t ++ [a]).IsChain adjacent → t ++ [a] ∈ p0.inits) s
        (ih (nodup_append.mp qn).1 qc.left_of_append
          (fun y hy => q4 y (by simp [hy])) (by cases s <;> simp_all))
        x (q4 _ (by simp)) (by cases s <;> simp_all) qn qc
  have hu := h4 u (mem_of_head? hh)
  have hv := h4 v (mem_of_getLast? hl)
  have ⟨hu0, hv0⟩ : u = (0, 4) ∧ v = (8, 4) := by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨Prod.ext (Fin.ext h1) hu, Prod.ext (Fin.ext (show v.1.val = 8 by omega)) hv⟩
    · have := congrArg Fin.val hu; omega
  exact (by decide : ∀ s ∈ p0.inits, s.getLast? = some (8, 4) → s = p0) p
    (hpre p hn hch h4 (by simp [hh, hu0])) (by rw [hl, hv0])

lemma winning_p0 : winning p0 ∧ isVert p0 := by
  refine ⟨⟨⟨by decide, by decide, (0, 4), (8, 4), by decide, by decide, by decide⟩,
    fun ⟨q, hcq, hlen, hsub⟩ => ?_⟩, ?_⟩
  · have hq : q = p0 := col4_eq_p0 hcq fun x hx => (by decide : ∀ y ∈ p0, y.2 = 4) x (hsub x hx)
    subst hq; exact absurd hlen (Nat.lt_irrefl _)
  · simp [isVert, (by decide : p0.head? = some (0, 4)), (by decide : p0.getLast? = some (8, 4))]

lemma flip_eq_self_iff {p : List (Cell 9)} (hw : winning p) : p.map flipC = p ↔ p = p0 := by
  refine ⟨fun hfp => col4_eq_p0 hw.1 fun x hx => ?_, fun h => h ▸ by decide⟩
  obtain ⟨i, hi, rfl⟩ := getElem_of_mem hx
  have h := congrArg (·[i]?) hfp
  simp only [getElem?_map, getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at h
  exact (by decide : ∀ z : Cell 9, flipC z = z → z.2 = 4) _ h

end OMA.P_oeis_a309514

open OMA.S_oeis_a309514 OMA.P_oeis_a309514 List Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a309514.main) := by
  classical
  rintro ⟨_, _, _, h9, _⟩
  let W : Set (List (Cell 9)) := {p | winning p}
  have hW : W.Finite := by_contra fun h => by
    have : a 9 = 0 := Set.Infinite.ncard h
    omega
  let F := hW.toFinset
  have hF : ∀ p, p ∈ F ↔ winning p := fun _ => hW.mem_toFinset
  have hFc : F.card = 24816752 := Set.ncard_eq_toFinset_card W hW ▸ h9
  let FV := F.filter isVert
  have hFV : ∀ p, p ∈ FV ↔ winning p ∧ isVert p := fun _ => by simp [FV, hF]
  have hpart : FV.card + (F.filter fun p => ¬isVert p).card = F.card :=
    card_filter_add_card_filter_not isVert
  have hFH : F.filter (fun p => ¬isVert p) = FV.image (·.map swapC) := by
    ext p; simp only [mem_image, Finset.mem_filter, hF, hFV]
    exact ⟨fun ⟨hp, hn⟩ => ⟨p.map swapC, ⟨winning_swap hp, by rwa [isVert_swap hp]⟩, map_inv swap_inv p⟩,
      fun ⟨q, ⟨hq, hv⟩, e⟩ => e ▸ ⟨winning_swap hq, fun h => (isVert_swap hq).mp h hv⟩⟩
  have hcard : (F.filter fun p => ¬isVert p).card = FV.card :=
    hFH ▸ card_image_of_injective FV (map_inv swap_inv).injective
  let g : Function.End ↥FV := fun p =>
    ⟨p.1.map flipC, (hFV _).mpr (winning_flip_vert ((hFV _).mp p.2).1 ((hFV _).mp p.2).2)⟩
  have hg : g ^ 2 ^ 1 = 1 := funext fun p => Subtype.ext (map_inv flip_inv p.1)
  have h1 : Fintype.card g.fixedPoints = 1 :=
    Fintype.card_eq_one_iff.mpr
      ⟨⟨⟨p0, (hFV _).mpr winning_p0⟩, Subtype.ext ((flip_eq_self_iff winning_p0.1).mpr rfl)⟩,
       fun y => Subtype.ext (Subtype.ext ((flip_eq_self_iff ((hFV _).mp y.1.2).1).mp
         (congrArg Subtype.val y.2)))⟩
  have hodd : FV.card % 2 = 1 := by
    simpa [Nat.ModEq, h1] using Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hg
  omega
