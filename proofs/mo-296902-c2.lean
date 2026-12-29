import OMAStatements.S_mo_296902_c2

namespace OMA.P_mo_296902_c2

open OMA.S_mo_296902_c2 Filter Topology
open scoped Pointwise symmDiff

section Mean
open Classical

variable {G : Type} [Group G]

noncomputable def bf (f : G → ℝ) (h : ∀ x, |f x| ≤ 1) : lp (fun _ : G => ℝ) ⊤ :=
  ⟨f, memℓp_infty ⟨1, by rintro _ ⟨x, rfl⟩; exact h x⟩⟩

theorem bf_apply (f : G → ℝ) (h) (x : G) : bf f h x = f x := rfl

theorem lp_sum_apply {ι : Type} (T : Finset ι) (f : ι → lp (fun _ : G => ℝ) ⊤) (x : G) :
    (∑ i ∈ T, f i) x = ∑ i ∈ T, f i x := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

theorem no_paradox (m : lp (fun _ : G => ℝ) ⊤ →ₗ[ℝ] ℝ) (hm : IsInvariantMean m)
    (T : Finset G) (φ : G × Bool → G) (hinj : Function.Injective φ)
    (hφ : ∀ p : G × Bool, φ p * p.1⁻¹ ∈ T) : False := by
  obtain ⟨hpos, hone, hinv⟩ := hm
  let u : Bool × G → G → ℝ := fun q x => if φ (x, q.1) = q.2 * x then 1 else 0
  have hu : ∀ q x, |u q x| ≤ 1 := by
    intro q x; simp only [u]; split_ifs <;> simp
  let f : Bool × G → lp (fun _ : G => ℝ) ⊤ := fun q => bf (u q) (hu q)
  let f' : Bool × G → lp (fun _ : G => ℝ) ⊤ := fun q => bf (fun x => u q (q.2⁻¹ * x)) (fun x => hu q _)
  have hff : ∀ q, m (f' q) = m (f q) := fun q => hinv q.2⁻¹ (f q) (f' q) (fun x => rfl)
  let P : Finset (Bool × G) := Finset.univ ×ˢ T
  have h1 : ∑ q ∈ P, f q = (2 : ℝ) • (1 : lp (fun _ : G => ℝ) ⊤) := by
    ext x
    rw [lp_sum_apply]
    have : ((2 : ℝ) • (1 : lp (fun _ : G => ℝ) ⊤)) x = 2 := by
      rw [lp.coeFn_smul, lp.infty_coeFn_one]; simp
    rw [this]
    simp only [f, bf_apply, u, P, Finset.sum_product]
    have : ∀ i : Bool, ∑ t ∈ T, (if φ (x, i) = t * x then (1:ℝ) else 0) = 1 := by
      intro i
      rw [Finset.sum_eq_single_of_mem (φ (x,i) * x⁻¹) (hφ (x,i))]
      · simp
      · intro b _ hb
        rw [if_neg]
        intro h; apply hb; rw [h]; group
    simp [this]
  have h2 : ∀ x, 0 ≤ ((1 : lp (fun _ : G => ℝ) ⊤) - ∑ q ∈ P, f' q) x := by
    intro x
    rw [lp.coeFn_sub, Pi.sub_apply, lp_sum_apply, lp.infty_coeFn_one, Pi.one_apply, sub_nonneg]
    simp only [f', bf_apply, u, mul_inv_cancel_left]
    rw [Finset.sum_boole]
    have : (P.filter fun q => φ (q.2⁻¹ * x, q.1) = x).card ≤ 1 := by
      rw [Finset.card_le_one]
      rintro ⟨i, a⟩ ha ⟨j, b⟩ hb
      have h := hinj ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
      simp only [Prod.mk.injEq, mul_left_inj, inv_inj] at h
      simp [h.1, h.2]
    exact_mod_cast this
  have h3 := hpos _ h2
  rw [map_sub, hone, map_sum, Finset.sum_congr rfl (fun q _ => hff q), ← map_sum, h1, map_smul,
    hone] at h3
  norm_num at h3

theorem exists_folner (m : lp (fun _ : G => ℝ) ⊤ →ₗ[ℝ] ℝ) (hm : IsInvariantMean m)
    (S : Finset G) (N : ℕ) : ∃ F : Finset G, F.Nonempty ∧
      (N + 1) * (F.filter (fun x => ∃ s ∈ S, s * x ∉ F)).card ≤ F.card := by
  by_contra hcon
  push Not at hcon
  set T : Finset G := insert 1 S with hT
  set K : ℕ := (N + 1) * S.card with hK
  have step : ∀ F : Finset G, F.card + K * F.card ≤ K * (T * F).card := by
    intro F
    rcases F.eq_empty_or_nonempty with rfl | hF
    · simp
    have h1 := hcon F hF
    have hsub : F ⊆ T * F := by
      intro x hx
      exact Finset.mem_mul.2 ⟨1, by simp [hT], x, hx, by simp⟩
    have h2 : (F.filter (fun x => ∃ s ∈ S, s * x ∉ F)).card ≤ S.card * ((T * F) \ F).card := by
      have hcov : F.filter (fun x => ∃ s ∈ S, s * x ∉ F) ⊆
          S.biUnion fun s => ((T * F) \ F).image (s⁻¹ * ·) := by
        intro x hx
        obtain ⟨hx, s, hs, hsx⟩ := Finset.mem_filter.1 hx
        refine Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_image.2 ⟨s * x, ?_, by simp⟩⟩
        exact Finset.mem_sdiff.2 ⟨Finset.mul_mem_mul (by simp [hT, hs]) hx, hsx⟩
      refine (Finset.card_le_card hcov).trans (Finset.card_biUnion_le_card_mul _ _ _ ?_)
      intro s _
      exact Finset.card_image_le
    have h3 := Finset.card_sdiff_add_card_eq_card hsub
    have : F.card ≤ K * ((T * F) \ F).card := by
      rw [hK, mul_assoc]; exact h1.le.trans (Nat.mul_le_mul_left _ h2)
    rw [← h3, mul_add]; omega
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · have := step {1}; simp [h] at this
    · exact h
  have hKr : (0:ℝ) < K := by exact_mod_cast hKpos
  have iter : ∀ (k : ℕ) (F : Finset G), (1 + 1 / (K:ℝ)) ^ k * F.card ≤ ((T ^ k * F).card : ℝ) := by
    intro k
    induction k with
    | zero => intro F; simp
    | succ k ih =>
      intro F
      have h := ih (T * F)
      rw [← mul_assoc, ← pow_succ] at h
      refine le_trans ?_ h
      rw [pow_succ, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h' : (F.card : ℝ) + K * F.card ≤ K * (T * F).card := by exact_mod_cast step F
      have : (1 + 1 / (K:ℝ)) * F.card = (F.card + K * F.card) / K := by field_simp; ring
      rw [this, div_le_iff₀ hKr]; linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2:ℝ) (show (1:ℝ) < 1 + 1 / K by simp [hKpos])
  have dbl : ∀ F : Finset G, 2 * F.card ≤ (T ^ k * F).card := by
    intro F
    have : (2:ℝ) * F.card ≤ ((T ^ k * F).card : ℝ) :=
      (mul_le_mul_of_nonneg_right hk.le (by positivity)).trans (iter k F)
    exact_mod_cast this
  have hall := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun p : G × Bool => T ^ k * {p.1})).1 (by
      intro A
      have e : (A.biUnion fun p : G × Bool => T ^ k * {p.1}) = T ^ k * A.image Prod.fst := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_mul, Finset.mem_singleton, Finset.mem_image]
        constructor
        · rintro ⟨p, hp, y, hy, z, rfl, rfl⟩
          exact ⟨y, hy, p.1, ⟨p, hp, rfl⟩, rfl⟩
        · rintro ⟨y, hy, z, ⟨p, hp, rfl⟩, rfl⟩
          exact ⟨p, hp, y, hy, p.1, rfl, rfl⟩
      rw [e]
      refine le_trans ?_ (dbl _)
      have : A ⊆ (A.image Prod.fst) ×ˢ (Finset.univ : Finset Bool) := by
        intro p hp
        simp only [Finset.mem_product, Finset.mem_univ, and_true]
        exact Finset.mem_image_of_mem _ hp
      have := Finset.card_le_card this
      rw [Finset.card_product] at this
      simp at this
      omega)
  obtain ⟨φ, hinj, hφ⟩ := hall
  refine no_paradox m hm (T ^ k) φ hinj ?_
  intro p
  obtain ⟨y, hy, z, hz, h⟩ := Finset.mem_mul.1 (hφ p)
  rw [Finset.mem_singleton] at hz
  rw [← h, hz]; simpa using hy

end Mean

section Comp

theorem all_comp {β γ : Type} [Primcodable β] [Primcodable γ] {g : β → List γ}
    {f : β → γ → Bool} (hg : Computable g) (hf : Computable₂ f) :
    Computable fun b => (g b).all (f b) := by
  have key : Computable fun b => (Nat.rec true
      (fun i IH => IH && (Option.casesOn ((g b)[i]?) true (fun c => f b c) : Bool))
      (g b).length : Bool) := by
    refine Computable.nat_rec (h := fun b (q : ℕ × Bool) =>
      (q.2 && (Option.casesOn ((g b)[q.1]?) true (fun c => f b c) : Bool)))
      (Computable.list_length.comp hg) (Computable.const true) ?_
    apply Computable₂.comp (Primrec.and.to_comp) (Computable.snd.comp Computable.snd)
    apply Computable.option_casesOn
    · exact Computable.list_getElem?.comp (hg.comp Computable.fst)
        (Computable.fst.comp Computable.snd)
    · exact Computable.const true
    · exact hf.comp (Computable.fst.comp Computable.fst) Computable.snd
  refine key.of_eq fun b => ?_
  have : ∀ k, k ≤ (g b).length → (Nat.rec true
      (fun i IH => IH && (Option.casesOn ((g b)[i]?) true (fun c => f b c) : Bool)) k : Bool)
      = ((g b).take k).all (f b) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k < (g b).length := hk
      have := ih hk'.le
      simp only [this, List.take_add_one, List.all_append, List.getElem?_eq_getElem hk']
      simp
  rw [this _ le_rfl, List.take_length]

variable {G α : Type} [Group G] [Primcodable α]

abbrev W (α : Type) := List (α × Bool)

def winv (w : W α) : W α := (w.map fun p => (p.1, !p.2)).reverse

theorem winv_comp : Computable (winv : W α → W α) := by
  apply Primrec.to_comp
  apply Primrec.list_reverse.comp
  apply Primrec.list_map Primrec.id
  exact (Primrec.pair (Primrec.fst.comp Primrec.snd)
    (Primrec.not.comp (Primrec.snd.comp Primrec.snd)))

theorem val_append (s : α → G) (u v : W α) : wordVal s (u ++ v) = wordVal s u * wordVal s v := by
  simp [wordVal]

theorem val_cons (s : α → G) (a : α) (v : W α) :
    wordVal s ((a, true) :: v) = s a * wordVal s v := by
  simp [wordVal]

theorem val_inv (s : α → G) (u : W α) : wordVal s (winv u) = (wordVal s u)⁻¹ := by
  induction u with
  | nil => simp [wordVal, winv]
  | cons p u ih =>
    have : winv (p :: u) = winv u ++ [(p.1, !p.2)] := by simp [winv]
    rw [this, val_append, ih]
    rcases p with ⟨a, _ | _⟩ <;> simp [wordVal]

theorem val_surj (s : α → G) (hs : Subgroup.closure (Set.range s) = ⊤) (g : G) :
    ∃ w : W α, wordVal s w = g := by
  have : g ∈ Subgroup.closure (Set.range s) := by rw [hs]; trivial
  induction this using Subgroup.closure_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact ⟨[(a, true)], by simp [wordVal]⟩
  | one => exact ⟨[], by simp [wordVal]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy
    exact ⟨u ++ v, val_append s u v⟩
  | inv x _ hx => obtain ⟨u, rfl⟩ := hx; exact ⟨winv u, val_inv s u⟩

theorem exists_eqw (s : α → G) (h : ComputablePred fun w : W α => wordVal s w = 1) :
    ∃ e : W α → W α → Bool, Computable₂ e ∧ ∀ u v, e u v = true ↔ wordVal s u = wordVal s v := by
  obtain ⟨c, hc, hc'⟩ := ComputablePred.computable_iff.1 h
  refine ⟨fun u v => c (winv u ++ v), ?_, ?_⟩
  · exact hc.comp (Computable.list_append.comp (winv_comp.comp Computable.fst) Computable.snd)
  · intro u v
    have := congrFun hc' (winv u ++ v)
    simp only [val_append, val_inv, eq_iff_iff] at this
    rw [← this, inv_mul_eq_one]

def Ls (α : Type) [Primcodable α] (n : ℕ) : List α :=
  (List.range n).filterMap fun k => (Encodable.decode k : Option α)

theorem Ls_comp : Computable (Ls α) := by
  apply Primrec.to_comp
  exact Primrec.listFilterMap Primrec.list_range (Primrec.decode.comp Primrec.snd)

def chk (e : W α → W α → Bool) (n : ℕ) (p : List (W α) × List (W α)) : Bool :=
  (decide (0 < (p.1 ++ p.2).length) && decide ((n + 1) * p.2.length ≤ (p.1 ++ p.2).length)) &&
  ((List.range (p.1 ++ p.2).length).all (fun i => (List.range i).all fun j =>
      !(e ((p.1 ++ p.2).getD i []) ((p.1 ++ p.2).getD j []))) &&
    (Ls α n).all fun a => p.1.all fun b => !((p.1 ++ p.2).all fun f => !(e ((a, true) :: b) f)))

theorem chk_comp (e : W α → W α → Bool) (he : Computable₂ e) : Computable₂ (chk e) := by
  have hF : Computable fun q : ℕ × (List (W α) × List (W α)) => q.2.1 ++ q.2.2 :=
    Computable.list_append.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)
  have hlen := Computable.list_length.comp hF
  have hget : Computable₂ fun (l : List (W α)) (i : ℕ) => l.getD i [] :=
    (Primrec.list_getD ([] : W α)).to_comp
  have hand : Computable₂ (fun a b : Bool => a && b) := Primrec.and.to_comp
  have hnot : Computable (fun a : Bool => !a) := Primrec.not.to_comp
  unfold chk
  refine hand.comp (hand.comp ?_ ?_) (hand.comp ?_ ?_)
  · exact ((Primrec.nat_lt.decide).to_comp).comp (Computable.const 0) hlen
  · exact ((Primrec.nat_le.decide).to_comp).comp
      (Primrec.nat_mul.to_comp.comp (Computable.succ.comp Computable.fst)
        (Computable.list_length.comp (Computable.snd.comp Computable.snd))) hlen
  · apply all_comp (Primrec.list_range.to_comp.comp hlen)
    apply all_comp (Primrec.list_range.to_comp.comp Computable.snd)
    apply hnot.comp
    apply he.comp
    · exact hget.comp (hF.comp (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.fst)
    · exact hget.comp (hF.comp (Computable.fst.comp Computable.fst)) Computable.snd
  · apply all_comp (Ls_comp.comp Computable.fst)
    apply all_comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
    apply hnot.comp
    apply all_comp (hF.comp (Computable.fst.comp Computable.fst))
    apply hnot.comp
    apply he.comp _ Computable.snd
    exact Computable.list_cons.comp
      (Computable.pair (Computable.snd.comp (Computable.fst.comp Computable.fst))
        (Computable.const true)) (Computable.snd.comp Computable.fst)

def Good (s : α → G) (n : ℕ) (p : List (W α) × List (W α)) : Prop :=
  p.1 ++ p.2 ≠ [] ∧ (n + 1) * p.2.length ≤ (p.1 ++ p.2).length ∧
  ((p.1 ++ p.2).map (wordVal s)).Nodup ∧
  ∀ a ∈ Ls α n, ∀ b ∈ p.1, ∃ f ∈ p.1 ++ p.2, s a * wordVal s b = wordVal s f

theorem chk_iff (s : α → G) (e : W α → W α → Bool)
    (he : ∀ u v, e u v = true ↔ wordVal s u = wordVal s v) (n : ℕ)
    (p : List (W α) × List (W α)) : chk e n p = true ↔ Good s n p := by
  unfold chk Good
  generalize p.1 ++ p.2 = F
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, and_assoc]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · simp [List.length_pos_iff]
  · simp
  · rw [List.Nodup, List.pairwise_iff_getElem]
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', ← Bool.not_eq_true, he,
      List.length_map, List.getElem_map]
    constructor
    · intro h i j hi hj hij h'
      apply h j hj i hij
      simp [List.getD_eq_getElem?_getD, hi, hj, h']
    · intro h i hi j hj h'
      have hj' := hj.trans hi
      apply h j i hj' hi hj
      simpa [List.getD_eq_getElem?_getD, hi, hj'] using h'.symm
  · simp only [List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, he, val_cons]
    push Not
    rfl

theorem exists_good (s : α → G) (hs : Subgroup.closure (Set.range s) = ⊤)
    (m : lp (fun _ : G => ℝ) ⊤ →ₗ[ℝ] ℝ) (hm : IsInvariantMean m) (n : ℕ) :
    ∃ p, Good s n p := by
  classical
  obtain ⟨F, hF, hc⟩ := exists_folner m hm ((Ls α n).map s).toFinset n
  choose r hr using val_surj s hs
  set D := F.filter (fun x => ∃ t ∈ ((Ls α n).map s).toFinset, t * x ∉ F) with hD
  have hDF : D ⊆ F := Finset.filter_subset _ _
  have hmap : ∀ l : List G, (l.map r).map (wordVal s) = l := by
    intro l; simp [Function.comp_def, hr]
  have hmem : ∀ x, x ∈ (F \ D).toList ++ D.toList ↔ x ∈ F := by
    intro x
    simp only [List.mem_append, Finset.mem_toList, Finset.mem_sdiff]
    have := @hDF x
    tauto
  have hlen : ((F \ D).toList ++ D.toList).length = F.card := by
    simp [Finset.card_sdiff_add_card_eq_card hDF]
  refine ⟨((F \ D).toList.map r, D.toList.map r), ?_, ?_, ?_, ?_⟩
  · simp only [← List.map_append]
    intro h
    have h := congrArg List.length h
    rw [List.length_map, hlen] at h
    exact hF.card_pos.ne' h
  · simp only [← List.map_append, List.length_map, hlen, Finset.length_toList]
    exact hc
  · simp only [← List.map_append, hmap]
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    intro a ha b hb hab
    simp only [Finset.mem_toList, Finset.mem_sdiff] at ha hb
    exact ha.2 (hab ▸ hb)
  · intro a ha b hb
    simp only [List.mem_map, Finset.mem_toList] at hb
    obtain ⟨x, hx, rfl⟩ := hb
    rw [Finset.mem_sdiff] at hx
    have hx' : s a * x ∈ F := by
      by_contra h
      exact hx.2 (Finset.mem_filter.2 ⟨hx.1, s a, by simpa using ⟨a, ha, rfl⟩, h⟩)
    refine ⟨r (s a * x), ?_, by rw [hr, hr]⟩
    simp only [← List.map_append]
    exact List.mem_map_of_mem ((hmem _).2 hx')

theorem exists_comp (s : α → G) (h : SolvableWordProblem s)
    (m : lp (fun _ : G => ℝ) ⊤ →ₗ[ℝ] ℝ) (hm : IsInvariantMean m) :
    ∃ P : ℕ → List (W α) × List (W α), Computable P ∧ ∀ n, Good s n (P n) := by
  obtain ⟨e, he, he'⟩ := exists_eqw s h.2
  let f : ℕ → ℕ → Option (List (W α) × List (W α)) := fun n k =>
    (Encodable.decode k : Option (List (W α) × List (W α))).bind
      fun p => bif chk e n p then some p else none
  have hf : Computable₂ f := by
    apply Computable.option_bind (Computable.decode.comp Computable.snd)
    apply Computable.cond
    · exact (chk_comp e he).comp (Computable.fst.comp Computable.fst) Computable.snd
    · exact Computable.option_some.comp Computable.snd
    · exact Computable.const none
  have hsp : ∀ n k p, p ∈ f n k → Good s n p := by
    intro n k p hp
    simp only [f, Option.mem_def, Option.bind_eq_some_iff] at hp
    obtain ⟨q, _, hq⟩ := hp
    cases hh : chk e n q with
    | false => simp [hh] at hq
    | true => simp [hh] at hq; subst hq; exact (chk_iff s e he' n q).1 hh
  have hdom : ∀ n, (Nat.rfindOpt (f n)).Dom := by
    intro n
    rw [Nat.rfindOpt_dom]
    obtain ⟨p, hp⟩ := exists_good s h.1 m hm n
    refine ⟨Encodable.encode p, p, ?_⟩
    have hc := (chk_iff s e he' n p).2 hp
    change (Encodable.decode (Encodable.encode p)).bind _ = some p
    rw [Encodable.encodek, Option.bind_some, hc, cond_true]
  refine ⟨fun n => (Nat.rfindOpt (f n)).get (hdom n), ?_, ?_⟩
  · exact (Partrec.rfindOpt hf).of_eq_tot fun n => Part.get_mem _
  · intro n
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec (Part.get_mem (hdom n))
    exact hsp n k _ hk

end Comp

section Limit

variable {G : Type} [Group G]

theorem smul_symmDiff_ncard (g : G) (A B : Set G) :
    ((g • A) ∆ (g • B)).ncard = (A ∆ B).ncard := by
  rw [← Set.smul_set_symmDiff, Set.ncard_smul_set]

theorem tri (A B C : Set G) (hA : A.Finite) (hB : B.Finite) (hC : C.Finite) :
    (A ∆ C).ncard ≤ (A ∆ B).ncard + (B ∆ C).ncard := by
  refine (Set.ncard_le_ncard (symmDiff_triangle A B C) ?_).trans (Set.ncard_union_le _ _)
  exact (hA.symmDiff hB).union (hB.symmDiff hC)

theorem folner_of_gens (E : ℕ → Set G) (hE : ∀ n, (E n).Finite ∧ (E n).Nonempty) (S : Set G)
    (hS : Subgroup.closure S = ⊤)
    (h : ∀ g ∈ S, Tendsto (fun n => (((g • E n) ∆ E n).ncard : ℝ) / (E n).ncard) atTop (𝓝 0)) :
    IsFolnerSeq E := by
  refine ⟨hE, fun g => ?_⟩
  have : g ∈ Subgroup.closure S := by rw [hS]; trivial
  induction this using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => simp
  | mul x y _ _ hx hy =>
    have hxy := hy.add hx
    rw [add_zero] at hxy
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hxy
    rw [← add_div]
    gcongr
    have := tri ((x * y) • E n) (x • E n) (E n) ((hE n).1.smul_set) ((hE n).1.smul_set) (hE n).1
    rw [mul_smul, smul_symmDiff_ncard] at this
    rw [mul_smul]
    exact_mod_cast this
  | inv x _ hx =>
    refine hx.congr fun n => ?_
    congr 2
    rw [← smul_symmDiff_ncard x (x⁻¹ • E n) (E n), smul_inv_smul, symmDiff_comm]

theorem gen_bound {α : Type} [Primcodable α] (s : α → G) (n : ℕ) (p : List (W α) × List (W α))
    (hp : Good s n p) (a : α) (ha : a ∈ Ls α n) (E : Set G)
    (hE : E = {x : G | x ∈ (p.1 ++ p.2).map (wordVal s)}) :
    (((s a • E) ∆ E).ncard : ℝ) / E.ncard ≤ 2 * (1 / ((n : ℝ) + 1)) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hfin : E.Finite := by rw [hE]; exact List.finite_toSet _
  have hcard : E.ncard = (p.1 ++ p.2).length := by
    have : E = (((p.1 ++ p.2).map (wordVal s)).toFinset : Set G) := by rw [hE]; ext; simp
    rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup h3, List.length_map]
  have hd : ((s a • E) \ E).ncard ≤ p.2.length := by
    have hsub : (s a • E) \ E ⊆ (((p.2.map (wordVal s)).map (s a * ·)).toFinset : Set G) := by
      rintro x ⟨hx, hx'⟩
      obtain ⟨y, hy, rfl⟩ := hx
      rw [hE] at hy
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
      rcases List.mem_append.1 hw with hw | hw
      · exfalso
        apply hx'
        obtain ⟨f, hf, hf'⟩ := h4 a ha w hw
        rw [hE]
        exact List.mem_map.2 ⟨f, hf, by rw [← hf']; rfl⟩
      · simp only [List.coe_toFinset, Set.mem_setOf_eq, List.mem_map]
        exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (List.toFinset_card_le _).trans ?_
    simp
  have hd' : (E \ (s a • E)).ncard = ((s a • E) \ E).ncard := by
    have e1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard E (s a • E) hfin
    have e2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (s a • E) E hfin.smul_set
    rw [Set.inter_comm, Set.ncard_smul_set] at e2
    omega
  have hs : ((s a • E) ∆ E).ncard ≤ 2 * p.2.length := by
    rw [Set.symmDiff_def]
    refine (Set.ncard_union_le _ _).trans ?_
    omega
  have hpos : 0 < E.ncard := by rw [hcard]; exact List.length_pos_iff.2 h1
  rw [← hcard] at h2
  have hs' : (((s a • E) ∆ E).ncard : ℝ) ≤ 2 * p.2.length := by exact_mod_cast hs
  have h2' : ((n:ℝ) + 1) * p.2.length ≤ E.ncard := by exact_mod_cast h2
  have hpos' : (0:ℝ) < E.ncard := by exact_mod_cast hpos
  rw [div_le_iff₀ hpos', mul_assoc, one_div, inv_mul_eq_div]
  have : (p.2.length : ℝ) ≤ E.ncard / ((n:ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  linarith

end Limit

end OMA.P_mo_296902_c2

open OMA.S_mo_296902_c2 OMA.P_mo_296902_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_296902_c2.main := by
  intro G α _ _ s hs ⟨m, hm⟩
  obtain ⟨P, hP, hG⟩ := exists_comp s hs m hm
  refine ⟨fun n => (P n).1 ++ (P n).2, ?_, fun n => (hG n).2.2.1, ?_⟩
  · exact Computable.list_append.comp (Computable.fst.comp hP) (Computable.snd.comp hP)
  · refine folner_of_gens _ (fun n => ⟨List.finite_toSet _, ?_⟩) _ hs.1 ?_
    · obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (hG n).1
      exact ⟨_, List.mem_map_of_mem hw⟩
    · rintro _ ⟨a, rfl⟩
      have hlim : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
      refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
      filter_upwards [eventually_gt_atTop (Encodable.encode a)] with n hn
      refine gen_bound s n (P n) (hG n) a ?_ _ rfl
      simp only [Ls, List.mem_filterMap, List.mem_range]
      exact ⟨Encodable.encode a, hn, Encodable.encodek a⟩
