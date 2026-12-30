import OMAStatements.S_mo_311670
import Mathlib

namespace OMA_Helpers

noncomputable section

open OMA.S_mo_311670

def sp : Sym2 ℕ ⊕ ℕ ≃ ℕ :=
  Classical.choice inferInstance

def edge (a b : ℕ) : ℕ := sp (.inl s(a, b))

def clip (N a : ℕ) : Fin (N + 1) :=
  ⟨min a N, by omega⟩

def key (N n : ℕ) : Sym2 (Fin (N + 1)) ⊕ Fin (N + 1) :=
  (sp.symm n).map (Sym2.map (clip N)) (clip N)

def Good (S : Set ℕ) : Prop :=
  ∃ N, ∀ x y, key N x = key N y → x ∈ S → y ∈ S

theorem mono {N K x y : ℕ} (h : N ≤ K) (e : key K x = key K y) : key N x = key N y := by
  have c : (fun a => clip N (clip K a)) = clip N :=
    funext fun a => Fin.ext (by simp [clip]; omega)
  have t (z) : key N z = (key K z).map (Sym2.map (clip N ∘ Fin.val)) (clip N ∘ Fin.val) := by
    simp only [key, Sum.map_map, Sym2.map_map, Function.comp_def, c]
  rw [t, e, ← t]

theorem good_compl {S : Set ℕ} (h : Good S) : Good Sᶜ :=
  let ⟨N, h⟩ := h
  ⟨N, fun x y e a b => a (h y x e.symm b)⟩

theorem good_union {S T : Set ℕ} (hs : Good S) (ht : Good T) : Good (S ∪ T) :=
  let ⟨N, h⟩ := hs
  let ⟨M, k⟩ := ht
  ⟨max N M, fun x y e =>
    Or.imp (h x y (mono (le_max_left ..) e)) (k x y (mono (le_max_right ..) e))⟩

theorem good_singleton (n : ℕ) : Good {n} := by
  obtain ⟨p | i, rfl⟩ := sp.surjective n
  · induction p using Sym2.ind with | _ a b => ?_
    refine ⟨a + b + 1, ?_⟩
    rintro x y e rfl
    obtain ⟨q | j, rfl⟩ := sp.surjective y
    · induction q using Sym2.ind with | _ c d => ?_
      simp [key, clip] at e ⊢
      omega
    · simp [key] at e
  · refine ⟨i + 1, ?_⟩
    rintro x y e rfl
    obtain ⟨q | j, rfl⟩ := sp.surjective y <;> simp [key, clip] at e ⊢
    omega

theorem good_eventual {S : Set ℕ} (N : ℕ) (h : ∀ m ≥ N, ∀ n ≥ N, m ∈ S → n ∈ S) : Good S := by
  choose M hM using good_singleton
  obtain ⟨K, hK⟩ := ((Set.finite_lt_nat N).image M).bddAbove
  refine ⟨K, fun x y e hx => ?_⟩
  have H (x y) (e : key K x = key K y) (a : x < N) : y = x :=
    hM x x y (mono (hK ⟨x, a, rfl⟩) e) rfl
  by_cases a : x < N
  · rwa [H x y e a]
  by_cases b : y < N
  · rwa [← H y x e.symm b]
  exact h x (by omega) y (by omega) hx

theorem good_countable : {S | Good S}.Countable := by
  refine (Set.countable_iUnion fun N => Set.countable_range fun F => key N ⁻¹' F).mono ?_
  rintro S ⟨N, h⟩
  exact Set.mem_iUnion.2 ⟨N, key N '' S,
    Set.Subset.antisymm (fun x ⟨y, hy, e⟩ => h y x e hy) (Set.subset_preimage_image _ _)⟩

def Rest : Set (Set ℕ) := {S | Good S ∧ ∀ p : Sym2 ℕ, ↑p ≠ S}

def coatom (t : ℕ) : Rest :=
  ⟨{t}ᶜ, good_compl (good_singleton t), fun p h =>
    (Set.finite_singleton t).infinite_compl (h ▸ by induction p using Sym2.ind; simp)⟩

theorem coatom_injective : Function.Injective coatom := fun a b h => by
  simpa [coatom] using congrArg Subtype.val h

def restEquiv : ℕ ≃ Rest := by
  have : Countable Rest := (good_countable.mono fun _ h => h.1).to_subtype
  have : Infinite Rest := .of_injective _ coatom_injective
  exact Classical.choice inferInstance

def value (i : ℕ) : Set ℕ := (sp.symm i).elim (↑) fun k => restEquiv k

theorem value_good (i : ℕ) : Good (value i) := by
  unfold value
  rcases sp.symm i with p | k
  · induction p using Sym2.ind with
    | _ a b => simpa using good_union (good_singleton b) (good_singleton a)
  · exact (restEquiv k).2.1

theorem value_rep {S : Set ℕ} (h : Good S) : ∃ i, value i = S := by
  by_cases hp : ∃ p : Sym2 ℕ, ↑p = S
  · obtain ⟨p, hp⟩ := hp
    exact ⟨sp (.inl p), by simp [value, hp]⟩
  · exact ⟨sp (.inr (restEquiv.symm ⟨S, h, not_exists.1 hp⟩)), by simp [value]⟩

theorem value_injective : Function.Injective value :=
  (SetLike.coe_injective.sumElim (Subtype.val_injective.comp restEquiv.injective)
    fun p k => (restEquiv k).2.2 p).comp sp.symm.injective

def gather (S : Set ℕ) : Set ℕ := {z | ∃ k ∈ S, z ∈ value k}

theorem good_gather {S : Set ℕ} (h : Good S) : Good (gather S) := by
  obtain ⟨N, h⟩ := h
  by_cases hn : sp (.inr N) ∈ S
  · have H (z) : z ∈ gather S := by
      obtain ⟨t, ht⟩ := (((Set.finite_le_nat N).preimage
        (restEquiv.symm.injective.comp coatom_injective).injOn).insert z).exists_notMem
      simp at ht
      refine ⟨sp (.inr (restEquiv.symm (coatom t))), h _ _ ?_ hn,
        by simp [value, coatom, Ne.symm ht.1]⟩
      simp [key, clip]
      omega
    exact ⟨0, fun _ y _ _ => H y⟩
  · obtain ⟨E, hE⟩ : Good {z | ∃ b, edge z b ∈ S} :=
      good_eventual N fun m _ n _ ⟨b, hb⟩ =>
        ⟨b, h (edge m b) _ (by simp [key, edge, clip, *]) hb⟩
    choose M hM using value_good
    obtain ⟨K, hK⟩ := ((Set.finite_lt_nat N).image fun i => M (sp (.inr i))).bddAbove
    refine ⟨max E K, fun x y e ⟨k, hk, hx⟩ => ?_⟩
    obtain ⟨p | i, rfl⟩ := sp.surjective k
    · obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 (show x ∈ p by simpa [value] using hx)
      obtain ⟨c, hc⟩ := hE x y (mono (le_max_left ..) e) ⟨b, hk⟩
      exact ⟨_, hc, by simp [value, edge]⟩
    · have hi : i < N := by
        by_contra
        exact hn (h _ _ (by simp [key, clip]; omega) hk)
      exact ⟨_, hk, hM _ x y (mono ((hK ⟨i, hi, rfl⟩).trans (le_max_right ..)) e) hx⟩

def product (S T : Set ℕ) : Set ℕ :=
  {m | ∃ a b c, m = edge a b ∧ edge a c ∈ S ∧ edge c b ∈ T}

theorem good_product {S T : Set ℕ} (hs : Good S) (ht : Good T) : Good (product S T) := by
  obtain ⟨N, h⟩ := hs
  obtain ⟨M, k⟩ := ht
  refine ⟨max N M, fun x y e ⟨a, b, c, hx, ha, hb⟩ => ?_⟩
  have H (a' b') (e1 : clip (max N M) a = clip (max N M) a')
      (e2 : clip (max N M) b = clip (max N M) b') : edge a' b' ∈ product S T :=
    ⟨a', b', c, rfl, h (edge a c) _ (mono (le_max_left N M) (by simp [key, edge, e1])) ha,
      k (edge c b) _ (mono (le_max_right N M) (by simp [key, edge, e2])) hb⟩
  obtain ⟨p | i, rfl⟩ := sp.surjective y
  · induction p using Sym2.ind with | _ a' b' => ?_
    simp [hx, key, edge] at e
    obtain ⟨e1, e2⟩ | ⟨e1, e2⟩ := e
    · exact H _ _ e1 e2
    · rw [Sym2.eq_swap]
      exact H _ _ e1 e2
  · simp [hx, key, edge] at e

inductive Obj where
  | point : ℕ → Obj
  | val : Set ℕ → Obj
  | pair : Obj → Obj → Obj
  | graph : Obj
  | dom : Obj

def rel (x : Obj) : Obj → Prop
  | .point _ => False
  | .val S => x ∈ Obj.point '' S
  | .pair a b => x = a ∨ x = b
  | .graph => ∃ i, x = .pair (.pair (.point i) (.point i)) (.pair (.point i) (.val (value i)))
  | .dom => ∃ i, x = .point i

theorem is_entry (a b : Obj) : IsPair rel (.pair (.pair a a) (.pair a b)) a b :=
  ⟨_, _, fun _ => Iff.rfl, fun _ => or_self_iff, fun _ => Iff.rfl⟩

theorem app_iff {a b : Obj} : JApp rel .graph a b ↔ ∃ i, a = .point i ∧ b = .val (value i) := by
  constructor
  · rintro ⟨x, ⟨i, rfl⟩, u, v, hx, hu, hv⟩
    obtain rfl | rfl := (hx u).2 (.inl rfl)
    · obtain rfl := (hu (.point i)).1 (.inl rfl)
      obtain h | rfl := (hx (.pair (.point i) (.val (value i)))).1 (.inr rfl)
      · cases h
      obtain h | rfl := (hv (.val _)).1 (.inr rfl)
      · cases h
      exact ⟨i, rfl, rfl⟩
    · cases ((hu (.point i)).1 (.inl rfl)).trans ((hu (.val _)).1 (.inr rfl)).symm
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, is_entry _ _⟩

theorem point_app {i : ℕ} {b : Obj} : JApp rel .graph (.point i) b ↔ b = .val (value i) := by
  simp [app_iff]

theorem image_of_good {S : Set ℕ} (h : Good S) : ∃ k, rel k .dom ∧ JApp rel .graph k (.val S) := by
  obtain ⟨i, rfl⟩ := value_rep h
  exact ⟨_, ⟨i, rfl⟩, point_app.2 rfl⟩

theorem edge_members (a b : ℕ) (t : Obj) :
    rel t (.val (value (edge a b))) ↔ t = .point a ∨ t = .point b := by
  simp [rel, value, edge, or_and_right, exists_or, eq_comm]

theorem app_edge {k v a b : Obj} (hv : JApp rel .graph k v) (h : ∀ t, rel t v ↔ t = a ∨ t = b) :
    ∃ i j, a = .point i ∧ b = .point j ∧ k = .point (edge i j) := by
  obtain ⟨n, rfl, rfl⟩ := app_iff.1 hv
  obtain ⟨i, -, rfl⟩ := (h a).2 (.inl rfl)
  obtain ⟨j, -, rfl⟩ := (h b).2 (.inr rfl)
  refine ⟨i, j, rfl, rfl, congrArg _ (value_injective (Set.ext fun z => ?_))⟩
  simpa [rel, value, edge] using h (.point z)

theorem model_field : FieldProp rel .graph .dom := by
  rintro _ ⟨i, rfl⟩
  exact ⟨_, ⟨i, rfl⟩, .val (value i), fun _ ⟨n, _, h⟩ => ⟨n, h.symm⟩, is_entry _ _⟩

theorem model_ext : ExtProp rel .graph .dom := by
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ va vb hva hvb h
  obtain rfl := point_app.1 hva
  obtain rfl := point_app.1 hvb
  exact congrArg _ (Set.ext fun n => by simpa [rel] using h (.point n))

theorem model_func : FuncProp rel .graph .dom := by
  rintro _ ⟨i, rfl⟩
  exact ⟨_, point_app.2 rfl, fun _ => point_app.1⟩

theorem model_singletons : SingletonsProp rel .graph .dom := by
  rintro _ ⟨i, rfl⟩
  exact ⟨.val {i}, by simp [rel], image_of_good (good_singleton i)⟩

theorem model_compl : ComplementsProp rel .graph .dom := by
  rintro _ ⟨i, rfl⟩
  refine ⟨.val (value i)ᶜ, fun x => ?_, image_of_good (good_compl (value_good i))⟩
  simp [point_app, rel]
  aesop

theorem model_union : BinUnionProp rel .graph .dom := by
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  refine ⟨.val (value i ∪ value j), fun x => ?_,
    image_of_good (good_union (value_good i) (value_good j))⟩
  simp [point_app, rel, Set.image_union]

theorem model_gather : SetUnionProp rel .graph .dom := by
  rintro _ ⟨i, rfl⟩
  refine ⟨.val (gather (value i)), fun z => ?_, image_of_good (good_gather (value_good i))⟩
  simp [app_iff, rel, gather]
  aesop

theorem model_product : UnordRelProdProp rel .graph .dom := by
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  refine ⟨.val (product (value i) (value j)), fun m => ?_,
    image_of_good (good_product (value_good i) (value_good j))⟩
  constructor
  · rintro ⟨n, ⟨a, b, c, rfl, ha, hb⟩, rfl⟩
    exact ⟨.point (edge a c), .point (edge c b), .point a, .point b, .point c, _, _, _, _, _,
      point_app.2 rfl, point_app.2 rfl, ⟨_, ha, rfl⟩, ⟨_, hb, rfl⟩,
      point_app.2 rfl, edge_members a c, point_app.2 rfl, edge_members c b,
      point_app.2 rfl, edge_members a b⟩
  · rintro ⟨k, l, a, b, c, jx, jy, jk, jl, jm, hjx, hjy, hk, hl, hjk, hkp, hjl, hlp, hjm, hmp⟩
    obtain rfl := point_app.1 hjx
    obtain rfl := point_app.1 hjy
    obtain ⟨a', c', rfl, rfl, rfl⟩ := app_edge hjk hkp
    obtain ⟨_, b', h, rfl, rfl⟩ := app_edge hjl hlp
    cases h
    obtain ⟨_, _, h, h', rfl⟩ := app_edge hjm hmp
    cases h
    cases h'
    exact ⟨_, ⟨a', b', c', rfl, by simpa [rel] using hk, by simpa [rel] using hl⟩, rfl⟩

theorem model_injective : InjectiveOnA rel .graph .dom := by
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ a b ha hb h
  obtain rfl := point_app.1 ha
  obtain rfl := point_app.1 hb
  exact congrArg _ (value_injective (Obj.val.inj h))

theorem model : type_of% @main :=
  ⟨Obj, rel, .graph, .dom, ⟨.point 0, 0, rfl⟩, model_field, model_ext, model_func,
    model_singletons, model_compl, model_union, model_gather, model_product, model_injective⟩

end
end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_311670.main := by
  exact OMA_Helpers.model
