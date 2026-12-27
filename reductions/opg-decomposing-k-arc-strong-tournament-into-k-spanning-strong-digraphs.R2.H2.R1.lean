import OMAReductions.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R2

/-!
For each direction, the vertices of degree k and their neighbors in
that direction cover at most (k+1)(k+2)/2 vertices. Indeed, among s
such vertices the internal arcs spend exactly s(s-1)/2 of the sk arcs.

If some vertex escapes both sets, its deletion preserves both degree
bounds. A deficient cut still exists by criticality. Each shore must
then have at least 2k+1 vertices. We choose the cut in score order.
-/

namespace OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R2_H2_R1

open OMA.S_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs
open OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R2

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
variable (G : Digraph V) [DecidableRel G.Adj]

theorem reverse_boundary (S : Finset V) :
    ((Sᶜ ×ˢ (Sᶜ : Finset V)ᶜ).filter (fun p => G.Adj p.2 p.1)).card =
      ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card := by
  have e : ((Sᶜ ×ˢ (Sᶜ : Finset V)ᶜ).filter (fun p => G.Adj p.2 p.1)).map
      (Equiv.prodComm V V).toEmbedding = (S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2) := by
    ext ⟨x,y⟩
    simp [and_comm, and_assoc]
  rw [← e, Finset.card_map]

theorem degree_lower (h : IsKArcStrong G k) (x y : V) (hxy : x ≠ y) :
    k ≤ (Finset.univ.filter (G.Adj x)).card := by
  have hne : ({x} : Finset V) ≠ Finset.univ := by
    intro e
    exact hxy (Finset.mem_singleton.mp (show y ∈ ({x} : Finset V) by rw [e]; simp)).symm
  have hb : k ≤ ((({x} : Finset V) ×ˢ ({x} : Finset V)ᶜ).filter (fun p => G.Adj p.1 p.2)).card :=
    strong_iff_cut.mp h {x} (Finset.singleton_nonempty _) hne
  refine hb.trans (Finset.card_le_card_of_injOn Prod.snd ?_ ?_)
  · rintro ⟨u,v⟩ hp
    obtain ⟨hm,ha⟩ := Finset.mem_filter.mp hp
    have e : u = x := Finset.mem_singleton.mp (Finset.mem_product.mp hm).1
    subst u
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
  · intro p hp q hq eq
    have first : ∀ r ∈ (({x} : Finset V) ×ˢ ({x} : Finset V)ᶜ).filter (fun p => G.Adj p.1 p.2), r.1 = x :=
      fun r hr => Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hr).1).1
    exact Prod.ext ((first p hp).trans (first q hq).symm) eq

theorem reverse_strong (h : IsKArcStrong G k) :
    IsKArcStrong (⟨fun x y => G.Adj y x⟩ : Digraph V) k := by
  let R : Digraph V := ⟨fun x y => G.Adj y x⟩
  let _ : DecidableRel R.Adj := fun x y => inferInstanceAs (Decidable (G.Adj y x))
  apply (strong_iff_cut (G := R)).mpr
  intro S hn hs
  have hc : (Sᶜ : Finset V).Nonempty := by
    by_contra! he
    exact hs ((Finset.compl_eq_empty_iff S).mp he)
  have hu : Sᶜ ≠ Finset.univ := by
    obtain ⟨x,hx⟩ := hn
    intro e
    exact Finset.mem_compl.mp (show x ∈ Sᶜ by rw [e]; simp) hx
  have m : k ≤ ((Sᶜ ×ˢ (Sᶜ : Finset V)ᶜ).filter (fun p => G.Adj p.1 p.2)).card := strong_iff_cut.mp h _ hc hu
  rw [← reverse_boundary G] at m
  simp only [compl_compl] at m
  exact m

theorem score_sum (ht : IsTournament G) (S : Finset V) :
    2 * (∑ x ∈ S, (Finset.univ.filter (G.Adj x)).card) + S.card =
      S.card * S.card + 2 * ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card := by
  let E := (S ×ˢ (Finset.univ : Finset V)).filter (fun p => G.Adj p.1 p.2)
  let I := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
  have he : E.card = ∑ x ∈ S, (Finset.univ.filter (G.Adj x)).card := by
    let T : Finset (Σ _ : V, V) := S.sigma (fun x => Finset.univ.filter (G.Adj x))
    have e : T.map (Equiv.sigmaEquivProd V V).toEmbedding = E := by
      ext ⟨x,y⟩
      simp [T,E,Equiv.sigmaEquivProd]
    rw [← e, Finset.card_map, Finset.card_sigma]
  have splitE : E = I ∪ (S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2) := by
    ext ⟨x,y⟩
    simp only [E, I, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_compl, Finset.mem_univ]
    tauto
  have dis : Disjoint I ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)) := by
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    exact Finset.mem_compl.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  let R := I.map (Equiv.prodComm V V).toEmbedding
  have hr (x y : V) : (x,y) ∈ R ↔ y ∈ S ∧ x ∈ S ∧ G.Adj y x := by
    simp [R,I,and_assoc]
  let D := S.map (⟨fun p => (p,p),fun _ _ h => congrArg Prod.fst h⟩ : V ↪ V × V)
  have hd (x y : V) : (x,y) ∈ D ↔ x ∈ S ∧ x = y := by
    constructor
    · intro h
      obtain ⟨w,hw,e⟩ := Finset.mem_map.mp h
      have ex : w = x := congrArg Prod.fst e
      have ey : w = y := congrArg Prod.snd e
      exact ⟨ex ▸ hw,ex.symm.trans ey⟩
    · rintro ⟨hx,rfl⟩
      exact Finset.mem_map.mpr ⟨x,hx,rfl⟩
  have union : (I ∪ R) ∪ D = S ×ˢ S := by
    ext ⟨x,y⟩
    rw [Finset.mem_union,Finset.mem_union,hr,hd,Finset.mem_product]
    simp only [I,Finset.mem_filter,Finset.mem_product]
    by_cases h : x = y
    · simp [h, ht.1]
    · have := ht.2 x y h
      tauto
  have disR : Disjoint I R := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ hi hj
    have a : G.Adj x y := (Finset.mem_filter.mp hi).2
    have ne : x ≠ y := by
      intro he
      subst y
      exact ht.1 x a
    exact (ht.2 x y ne).mp a ((hr x y).mp hj).2.2
  have disD : Disjoint (I ∪ R) D := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ h hD
    have hxy := ((hd x y).mp hD).2
    subst y
    rcases Finset.mem_union.mp h with h | h
    · exact ht.1 x (Finset.mem_filter.mp h).2
    · exact ht.1 x ((hr x x).mp h).2.2
  have size := congrArg Finset.card union
  rw [Finset.card_union_of_disjoint disD, Finset.card_union_of_disjoint disR,
    Finset.card_product] at size
  simp only [D,R,Finset.card_map] at size
  rw [splitE,Finset.card_union_of_disjoint dis] at he
  omega

theorem coverage (ht : IsTournament G) (k : ℕ) (P : V → Prop) [DecidablePred P]
    (hp : ∀ v, P v → ∃ u, (Finset.univ.filter (G.Adj u)).card = k ∧ (u = v ∨ G.Adj u v)) :
    2 * (Finset.univ.filter P).card ≤ (k+1)*(k+2) := by
  let A := Finset.univ.filter fun u => (Finset.univ.filter (G.Adj u)).card = k
  let B := Finset.univ.filter P
  let E := (A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)
  have sub : B ⊆ A ∪ E.image Prod.snd := by
    intro v hv
    obtain ⟨u,hu,he⟩ := hp v (Finset.mem_filter.mp hv).2
    have ha : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩
    by_cases h : v ∈ A
    · exact Finset.mem_union_left _ h
    have e := he.resolve_left (fun eq => h (eq ▸ ha))
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u,v),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_compl.mpr h⟩,e⟩, rfl⟩)
  change 2 * B.card ≤ _
  have hsum : (∑ x ∈ A, (Finset.univ.filter (G.Adj x)).card) = A.card * k := by
    calc
      _ = ∑ _x ∈ A, k := Finset.sum_congr rfl fun _ hx => (Finset.mem_filter.mp hx).2
      _ = _ := by simp
  have count := score_sum G ht A
  rw [hsum] at count
  have upper : B.card ≤ A.card + ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card :=
    (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add le_rfl Finset.card_image_le))
  rcases le_or_gt A.card (k+1) with h | h
  · zify at h count upper ⊢
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ k+1-A.card by omega)
      (show (0 : ℤ) ≤ k+2-A.card by omega)]
  · zify at h count upper ⊢
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ A.card-(k+1) by omega)
      (show (0 : ℤ) ≤ A.card-(k+2) by omega)]

theorem survives (hs : IsKArcStrong G k) (v : V)
    (hv : ¬ ∃ u, (Finset.univ.filter (G.Adj u)).card = k ∧ (u = v ∨ G.Adj u v))
    (u : {x : V // x ≠ v}) :
    k ≤ (Finset.univ.filter (fun w : {x : V // x ≠ v} => G.Adj u.val w.val)).card := by
  let W := {x : V // x ≠ v}
  let emb : W ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have e : ((Finset.univ.filter fun w : W => G.Adj u.val w.val).map emb) =
      (Finset.univ.filter (G.Adj u.val)).erase v := by
    ext w
    simp [emb,Finset.mem_map,W,and_comm]
  rw [← Finset.card_map emb, e]
  have lo := degree_lower G hs u.val v u.property
  by_cases a : G.Adj u.val v
  · have neq : (Finset.univ.filter (G.Adj u.val)).card ≠ k := by
      intro eq
      exact hv ⟨u.val,eq,Or.inr a⟩
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)]
    omega
  · rw [Finset.erase_eq_of_notMem (by simpa using a)]
    exact lo

theorem shore (ht : IsTournament G) (low : ∀ x, k ≤ (Finset.univ.filter (G.Adj x)).card)
    (S : Finset V) (hS : S.Nonempty) (bad : ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card < k) :
    2*k+1 ≤ S.card := by
  have b := Finset.sum_le_sum (s := S) fun v _ => low v
  simp only [Finset.sum_const, smul_eq_mul] at b
  have c := score_sum G ht S
  have p : 1 ≤ S.card := Finset.one_le_card.mpr hS
  by_contra! small
  zify at b c p small bad
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ S.card - 1 by omega)
    (show (0 : ℤ) ≤ 2 * k - S.card by omega)]

/-- A minimum cut separates the scores strictly at its shore size. -/
theorem gap (ht : IsTournament G) (S : Finset V)
    (hS : 2 ≤ S.card) (hC : 2 ≤ (Sᶜ : Finset V).card)
    (hmin : ∀ T : Finset V, T.Nonempty → T ≠ Finset.univ →
      ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ ((T ×ˢ Tᶜ).filter (fun p => G.Adj p.1 p.2)).card) :
    ∀ x, x ∈ S ↔ (Finset.univ.filter (G.Adj x)).card < S.card := by
  intro x
  have hc := Finset.card_add_card_compl S
  have hs := score_sum G ht S
  by_cases hx : x ∈ S
  · refine iff_of_true hx ?_
    have he := Finset.card_erase_add_one hx
    have hne : (S.erase x).Nonempty := Finset.card_pos.mp (by omega)
    have hu : S.erase x ≠ Finset.univ := by
      intro e
      exact Finset.notMem_erase x S (by rw [e]; simp)
    have hle := hmin (S.erase x) hne hu
    have ht' := score_sum G ht (S.erase x)
    have hx' := Finset.add_sum_erase S (fun u => (Finset.univ.filter (G.Adj u)).card) hx
    rw [← he] at hs ⊢
    nlinarith
  · refine iff_of_false hx ?_
    have he := Finset.card_insert_of_notMem hx
    have hu : insert x S ≠ Finset.univ := by
      intro e
      rw [e, Finset.card_univ] at he
      omega
    have hle := hmin _ (Finset.insert_nonempty x S) hu
    have ht' := score_sum G ht (insert x S)
    rw [Finset.sum_insert hx, he] at ht'
    nlinarith

theorem deficient (ht : IsTournament G)
    (lo : ∀ x, k ≤ (Finset.univ.filter (G.Adj x)).card ∧ k ≤ (Finset.univ.filter (fun y => G.Adj y x)).card)
    (bad : ¬ IsKArcStrong G k) :
    ∃ S : Finset V, 2*k+1 ≤ S.card ∧ 2*k+1 ≤ (Sᶜ : Finset V).card ∧
      ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card < k ∧ (∀ x, x ∈ S ↔ (Finset.univ.filter (G.Adj x)).card < S.card) ∧
      (∀ T : Finset V, T.Nonempty → T ≠ Finset.univ →
        ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ ((T ×ˢ Tᶜ).filter (fun p => G.Adj p.1 p.2)).card) := by
  rw [strong_iff_cut] at bad
  push Not at bad
  obtain ⟨U,hu,hne,hbad⟩ := bad
  let cuts := Finset.univ.filter (fun S : Finset V => S.Nonempty ∧ S ≠ Finset.univ)
  have mem (T : Finset V) : T ∈ cuts ↔ T.Nonempty ∧ T ≠ Finset.univ := by simp [cuts]
  have init := (mem U).mpr ⟨hu,hne⟩
  obtain ⟨S,hs,hm⟩ := Finset.exists_min_image cuts (fun T => ((T ×ˢ Tᶜ).filter (fun p => G.Adj p.1 p.2)).card) ⟨U,init⟩
  have below : ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card < k := lt_of_le_of_lt (hm U init) hbad
  have sn := (mem S).mp hs
  have sc : (Sᶜ : Finset V).Nonempty := by
    by_contra! e
    exact sn.2 ((Finset.compl_eq_empty_iff S).mp e)
  have left := shore G ht (k := k) (fun x => (lo x).1) S sn.1 below
  let R : Digraph V := ⟨fun x y => G.Adj y x⟩
  let _ : DecidableRel R.Adj := fun x y => inferInstanceAs (Decidable (G.Adj y x))
  have tr : IsTournament R := ⟨ht.1, fun x y h => ht.2 y x h.symm⟩
  have right := shore R tr (k := k) (fun x => (lo x).2) Sᶜ sc
    ((reverse_boundary G S).trans_lt below)
  have mincut : ∀ T : Finset V, T.Nonempty → T ≠ Finset.univ →
      ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ ((T ×ˢ Tᶜ).filter (fun p => G.Adj p.1 p.2)).card :=
    fun T ht₁ ht₂ => hm T ((mem T).mpr ⟨ht₁,ht₂⟩)
  exact ⟨S,left,right,below,gap G ht S (by omega) (by omega) mincut,mincut⟩

/-- In this range every vertex lies in one of two small closed neighborhoods. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (r : ℕ), 1 ≤ r → IsTournament D → IsKArcStrong D r →
    4*r+2 < Fintype.card W → Fintype.card W ≤ (r+1)*(r+2) →
    (∀ v : W, ¬ IsKArcStrong (⟨fun x y => D.Adj x.1 y.1⟩ : Digraph {x : W // x ≠ v}) r) →
    (∀ v : W, (∃ u, (Finset.univ.filter (D.Adj u)).card = r ∧ (u = v ∨ D.Adj u v)) ∨
      (∃ u, (Finset.univ.filter (fun x => D.Adj x u)).card = r ∧ (u = v ∨ D.Adj v u))) →
    ∃ col : W → W → Fin r, ∀ i : Fin r,
      IsStrong ({ Adj := fun u v => D.Adj u v ∧ col u v = i } : Digraph W)

/-- In the second case deletion preserves both semidegrees but exposes a
large deficient cut determined entirely by the scores after deletion. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (r : ℕ), 1 ≤ r → IsTournament D → IsKArcStrong D r →
    4*r+2 < Fintype.card W → (∀ v : W, ¬ IsKArcStrong (⟨fun x y => D.Adj x.1 y.1⟩ : Digraph {x : W // x ≠ v}) r) →
    (∃ v : W,
      let U := {x : W // x ≠ v}
      let out := fun x : U => (Finset.univ.filter (fun y : U => D.Adj x.val y.val)).card
      let cut := fun S : Finset U =>
        ((S ×ˢ Sᶜ).filter (fun p => D.Adj p.1.val p.2.val)).card
      (∀ x, r ≤ out x ∧ r ≤ (Finset.univ.filter (fun y : U => D.Adj y.val x.val)).card) ∧
      ∃ S : Finset U, 2*r+1 ≤ S.card ∧ 2*r+1 ≤ (Sᶜ : Finset U).card ∧
        cut S < r ∧ (∀ x, x ∈ S ↔ out x < S.card) ∧
        (∀ T : Finset U, T.Nonempty → T ≠ Finset.univ → cut S ≤ cut T)) →
    ∃ col : W → W → Fin r, ∀ i : Fin r,
      IsStrong ({ Adj := fun u v => D.Adj u v ∧ col u v = i } : Digraph W)

theorem main : H1 → H2 →
    OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R2.H2 := by
  classical
  intro h1 h2 W _ D r hr ht hs hn critical
  let _ : DecidableRel D.Adj := fun x y => Classical.propDecidable (D.Adj x y)
  let R : Digraph W := ⟨fun x y => D.Adj y x⟩
  let _ : DecidableRel R.Adj := fun x y => inferInstanceAs (Decidable (D.Adj y x))
  have tr : IsTournament R := ⟨ht.1, fun x y h => ht.2 y x h.symm⟩
  let P (v : W) := ∃ u, (Finset.univ.filter (D.Adj u)).card = r ∧ (u = v ∨ D.Adj u v)
  let Q (v : W) := ∃ u, (Finset.univ.filter (R.Adj u)).card = r ∧ (u = v ∨ R.Adj u v)
  by_cases ha : ∀ v : W, P v ∨ Q v
  · refine h1 W D r hr ht hs hn ?_ critical ha
    have sub : Finset.univ ⊆ Finset.univ.filter P ∪ Finset.univ.filter Q := by
      intro v hv
      exact Finset.mem_union.mpr ((ha v).imp (fun h => Finset.mem_filter.mpr ⟨hv,h⟩)
        (fun h => Finset.mem_filter.mpr ⟨hv,h⟩))
    have total := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_univ] at total
    have h : 2 * (Finset.univ.filter P).card ≤ (r+1)*(r+2) :=
      coverage D ht r P (fun _ h => h)
    have h' : 2 * (Finset.univ.filter Q).card ≤ (r+1)*(r+2) :=
      coverage R tr r Q (fun _ h => h)
    omega
  · obtain ⟨v,hv⟩ := not_forall.mp ha
    let U := {x : W // x ≠ v}
    let F : Digraph U := ⟨fun x y => D.Adj x.val y.val⟩
    let _ : DecidableRel F.Adj := fun x y => inferInstanceAs (Decidable (D.Adj x.val y.val))
    have tf : IsTournament F :=
      ⟨fun x => ht.1 x.val, fun x y e => ht.2 x.val y.val (fun he => e (Subtype.ext he))⟩
    have lo : ∀ x : U, r ≤ (Finset.univ.filter (F.Adj x)).card ∧
        r ≤ (Finset.univ.filter (fun y => F.Adj y x)).card :=
      fun x => ⟨survives D hs v (fun h => hv (Or.inl h)) x,
        survives R (reverse_strong D hs) v (fun h => hv (Or.inr h)) x⟩
    exact h2 W D r hr ht hs hn critical ⟨v,lo,deficient F tf lo (critical v)⟩

end OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R2_H2_R1
