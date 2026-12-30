import OMAStatements.S_mo_392315

namespace OMA.P392315

open OMA.S_mo_392315 TensorProduct

universe u v

variable {k : Type v} [Field k]

/-- A comultiplication written with `t.card` tensors bounds the support. -/
theorem card_support_le {S ι : Type*} (x : S →₀ k) (t : Finset ι) (a b : ι → S →₀ k)
    (h : Coalgebra.comul (R := k) x = ∑ i ∈ t, a i ⊗ₜ[k] b i) : x.support.card ≤ t.card := by
  classical
  have := linearIndependent_le_span_aux' (fun s : x.support => Finsupp.single (s : S) (1 : k))
    ((Finsupp.linearIndependent_single_one k S).comp _ Subtype.val_injective) (t.image b : Set (S →₀ k)) (by
      rintro _ ⟨⟨s, hs⟩, rfl⟩
      -- contract the first tensor factor at `s`
      have e : TensorProduct.lift (LinearMap.lsmul k (S →₀ k) ∘ₗ Finsupp.lapply s) ∘ₗ Coalgebra.comul =
          Finsupp.lsingle s ∘ₗ Finsupp.lapply s := by
        refine Finsupp.lhom_ext fun u a => ?_
        obtain rfl | hu := eq_or_ne u s <;> simp [*]
      replace e := LinearMap.congr_fun e x
      simp [h] at e
      simp only [SetLike.mem_coe]
      rw [← Submodule.smul_mem_iff _ (Finsupp.mem_support_iff.1 hs), Finsupp.smul_single_one, ← e]
      exact sum_mem fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem b hi)))
  simp at this
  exact this.trans Finset.card_image_le

theorem separate {I : Type*} {S : ℕ → Type*} (π : ∀ n, I → S n) (hm : ∀ n a b, π (n + 1) a = π (n + 1) b → π n a = π n b)
    (hs : ∀ a b, (∀ n, π n a = π n b) → a = b) (y y' : I →₀ k)
    (h : ∀ n, Finsupp.mapDomain (π n) y = Finsupp.mapDomain (π n) y') : y = y' := by
  classical
  have key : ∀ a b, ∀ᶠ N in Filter.atTop, π N a = π N b → a = b := fun a b => by
    obtain rfl | hab := eq_or_ne a b
    · simp
    obtain ⟨n, hn⟩ := not_forall.1 (mt (hs a b) hab)
    filter_upwards [Filter.eventually_ge_atTop n] with m hm' e
    exact (hn (antitone_nat_of_succ_le (f := fun n => π n a = π n b) (fun n => hm n a b) hm' e)).elim
  let T := y.support ∪ y'.support
  obtain ⟨N, hN⟩ := (T.eventually_all.2 fun a _ => T.eventually_all.2 fun b _ => key a b).exists
  exact Finsupp.mapDomain_injOn (T : Set I) (fun a ha b hb => hN a ha b hb)
    (Finset.coe_subset.2 Finset.subset_union_left) (Finset.coe_subset.2 Finset.subset_union_right) (h N)

theorem map_nat {I J A B : Type*} (f : I → A) (g : J → B) (w : (I →₀ k) ⊗[k] (J →₀ k)) :
    finsuppTensorFinsupp' k A B (TensorProduct.map (Finsupp.lmapDomain k k f) (Finsupp.lmapDomain k k g) w) =
      Finsupp.mapDomain (Prod.map f g) (finsuppTensorFinsupp' k I J w) :=
  LinearMap.congr_fun (show (finsuppTensorFinsupp' k A B).toLinearMap ∘ₗ
    TensorProduct.map (Finsupp.lmapDomain k k f) (Finsupp.lmapDomain k k g) =
      Finsupp.lmapDomain k k (Prod.map f g) ∘ₗ (finsuppTensorFinsupp' k I J).toLinearMap by ext; simp) w

/-- the coalgebra map induced by a map of sets -/
noncomputable def push {A B : Type*} (f : A → B) : (A →₀ k) →ₗc[k] (B →₀ k) :=
  { Finsupp.lmapDomain k k f with
    counit_comp := by ext; simp
    map_comp_comul := by ext; simp }

section Threads

variable {S : ℕ → Type u} {p : ∀ n, S (n + 1) → S n}

theorem pr_comp (n : ℕ) : p n ∘ (Lim.pr (n + 1) : Lim p → S (n + 1)) = Lim.pr n := funext fun s => s.2 n

/-- extend a compatible sequence of lifts downwards from level `N` -/
def go (q : ∀ n, S (n + 1) → S n) (N : ℕ) (u : ∀ m, N ≤ m → S m) (m : ℕ) : S m :=
  if h : N ≤ m then u m h else q m (go q N u (m + 1))
termination_by N - m

theorem thread (N : ℕ) (u : ∀ m, N ≤ m → S m) (hu : ∀ m h, p m (u (m + 1) (Nat.le_succ_of_le h)) = u m h) :
    ∃ t : Lim p, ∀ m h, t.1 m = u m h := by
  refine ⟨⟨go p N u, fun n => ?_⟩, fun m h => (go.eq_1 ..).trans (dif_pos h)⟩
  conv_rhs => rw [go]
  split_ifs with h
  · rw [go, dif_pos (Nat.le_succ_of_le h), hu]
  · rfl

theorem bounded_lift (x : ∀ n, S n →₀ k) (hx : ∀ n, Finsupp.mapDomain (p n) (x (n + 1)) = x n) (m : ℕ)
    (hb : ∀ n, (x n).support.card ≤ m) : ∃ y : Lim p →₀ k, ∀ n, Finsupp.mapDomain (Lim.pr n) y = x n := by
  classical
  have hsub : ∀ n, (x n).support ⊆ (x (n + 1)).support.image (p n) := fun n => hx n ▸ Finsupp.mapDomain_support
  -- a level where the support is largest
  let N := Function.argmin fun n => m - (x n).support.card
  have hN : ∀ n, N ≤ n → (x n).support.card = (x N).support.card := fun n hn => by
    have : m - (x N).support.card ≤ m - (x n).support.card := Function.argmin_le (fun n => m - (x n).support.card) n
    have : (x N).support.card ≤ (x n).support.card := monotone_nat_of_le_succ (f := fun n => (x n).support.card)
      (fun n => (Finset.card_le_card (hsub n)).trans Finset.card_image_le) hn
    have := hb n
    omega
  -- every point of the support at level `N` lies on a thread staying in the supports
  have hL : x N ∈ Finsupp.supported k k (Lim.pr N '' {t : Lim p | ∀ n, N ≤ n → t.1 n ∈ (x n).support}) := by
    intro s hs
    have step : ∀ n (a : (x n).support), ∃ b : (x (n + 1)).support, p n b = a := fun n a => by
      obtain ⟨b, hb, e⟩ := Finset.mem_image.1 (hsub n a.2)
      exact ⟨⟨b, hb⟩, e⟩
    choose q hq using step
    let u : ∀ n, N ≤ n → (x n).support := fun n h => Nat.leRec ⟨s, hs⟩ (fun n _ a => q n a) h
    obtain ⟨t, ht⟩ := thread (p := p) N (fun n h => (u n h).1) fun n h => by simp only [u, Nat.leRec_succ _ _ h, hq]
    exact ⟨t, fun n h => ht n h ▸ (u n h).2, (ht N le_rfl).trans (by simp [u])⟩
  rw [← Finsupp.lmapDomain_supported] at hL
  obtain ⟨y, hy, e⟩ := hL
  have up : ∀ n, N ≤ n → Finsupp.mapDomain (Lim.pr n) y = x n := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => exact e
    | succ n hn ih =>
      have hinj : Set.InjOn (p n) (x (n + 1)).support := Finset.card_image_iff.1 <| Finset.card_image_le.antisymm <| by
        rw [hN _ (hn.trans n.le_succ), ← hN n hn]; exact Finset.card_le_card (hsub n)
      refine Finsupp.mapDomain_injOn _ hinj (fun a ha => ?_) Set.Subset.rfl
        (by rw [← Finsupp.mapDomain_comp, pr_comp, ih, hx])
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
      exact hy ht _ (hn.trans n.le_succ)
  exact ⟨y, fun n => antitone_nat_of_succ_le (f := fun n => Finsupp.mapDomain (Lim.pr n) y = x n)
    (fun n e => by rw [← pr_comp n, Finsupp.mapDomain_comp, e, hx]) (le_max_left n N) (up _ (le_max_right n N))⟩

theorem inj1 (y y' : Lim p →₀ k) (h : ∀ n, Finsupp.mapDomain (Lim.pr n) y = Finsupp.mapDomain (Lim.pr n) y') : y = y' :=
  separate (fun n => Lim.pr n) (fun n a b e => by rw [← pr_comp n]; exact congrArg (p n) e)
    (fun _ _ e => Subtype.ext (funext e)) y y' h

theorem inj2 (w w' : (Lim p →₀ k) ⊗[k] (Lim p →₀ k))
    (h : ∀ n, TensorProduct.map (Finsupp.lmapDomain k k (Lim.pr n)) (Finsupp.lmapDomain k k (Lim.pr n)) w =
      TensorProduct.map (Finsupp.lmapDomain k k (Lim.pr n)) (Finsupp.lmapDomain k k (Lim.pr n)) w') : w = w' := by
  apply (finsuppTensorFinsupp' k (Lim p) (Lim p)).injective
  refine separate (S := fun n => S n × S n) (fun n => Prod.map (Lim.pr n) (Lim.pr n))
    (fun n a b e => by rw [← pr_comp n]; exact congrArg (Prod.map (p n) (p n)) e) ?_ _ _ fun n => by
      rw [← map_nat, ← map_nat, h]
  rintro ⟨a, a'⟩ ⟨b, b'⟩ e
  simp only [Prod.map_apply, Prod.mk.injEq] at e ⊢
  exact ⟨Subtype.ext (funext fun n => (e n).1), Subtype.ext (funext fun n => (e n).2)⟩

theorem universal {C : Type*} [AddCommGroup C] [Module k C] [Coalgebra k C] (f : ∀ n, C →ₗc[k] (S n →₀ k))
    (hf : ∀ n c, Finsupp.mapDomain (p n) (f (n + 1) c) = f n c) :
    ∃! g : C →ₗc[k] (Lim p →₀ k), ∀ n c, Finsupp.mapDomain (Lim.pr n) (g c) = f n c := by
  have hex : ∀ c, ∃ y : Lim p →₀ k, ∀ n, Finsupp.mapDomain (Lim.pr n) y = f n c := fun c => by
    obtain ⟨t, ht⟩ := TensorProduct.exists_finset (Coalgebra.comul (R := k) c)
    refine bounded_lift (fun n => f n c) (fun n => hf n c) t.card fun n =>
      card_support_le _ t (fun i => f n i.1) (fun i => f n i.2) ?_
    rw [← CoalgHomClass.map_comp_comul_apply (f n) c, ht, map_sum]
    rfl
  choose g hg using hex
  let G : C →ₗ[k] (Lim p →₀ k) :=
    { toFun := g
      map_add' := fun a b => inj1 _ _ fun n => by simp [Finsupp.mapDomain_add, hg]
      map_smul' := fun r a => inj1 _ _ fun n => by simp [Finsupp.mapDomain_smul, hg] }
  have hG : ∀ n, Finsupp.lmapDomain k k (Lim.pr n) ∘ₗ G = f n := fun n => LinearMap.ext fun c => hg c n
  refine ⟨{ G with
    counit_comp := LinearMap.ext fun c => (CoalgHomClass.counit_comp_apply (push (Lim.pr 0)) (g c)).symm.trans <|
      (congrArg (Coalgebra.counit (R := k)) (hg c 0)).trans (CoalgHomClass.counit_comp_apply _ _)
    map_comp_comul := LinearMap.ext fun c => inj2 _ _ fun n => by
      simp only [LinearMap.comp_apply, TensorProduct.map_map, hG]
      exact (CoalgHomClass.map_comp_comul_apply (f n) c).trans ((congrArg (Coalgebra.comul (R := k)) (hg c n).symm).trans
        (CoalgHomClass.map_comp_comul_apply (push (Lim.pr n)) (g c)).symm) },
    fun n c => hg c n, fun h hh => DFunLike.ext _ _ fun c => inj1 _ _ fun n => (hh n c).trans (hg c n).symm⟩

theorem bounded_of_lift {x : ∀ n, S n →₀ k} (y : Lim p →₀ k) (h : ∀ n, Finsupp.mapDomain (Lim.pr n) y = x n) (n : ℕ) :
    (x n).support.card ≤ y.support.card := by
  classical
  exact h n ▸ (Finset.card_le_card Finsupp.mapDomain_support).trans Finset.card_image_le

end Threads

section Example

variable (k)

/-- mass 1 at each `i < n`, and mass `-n` at `n` -/
noncomputable def X (n : ℕ) : ℕ →₀ k := ∑ i ∈ Finset.range n, (Finsupp.single i 1 - Finsupp.single n 1)

theorem X_compat (n : ℕ) : Finsupp.mapDomain (fun i => min i n) (X k (n + 1)) = X k n := by
  simp only [X, Finset.sum_range_succ, Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_sub,
    Finsupp.mapDomain_single, min_eq_right n.le_succ, min_self, sub_self, add_zero]
  exact Finset.sum_congr rfl fun i hi => by rw [min_eq_left (Finset.mem_range.1 hi).le]

theorem X_card (n : ℕ) : n ≤ (X k n).support.card := by
  refine (Finset.card_range n).symm.trans_le (Finset.card_le_card fun i hi => ?_)
  have := Finset.mem_range.1 hi
  simp [X, Finsupp.single_apply, this, this.ne']

end Example

end OMA.P392315

open OMA.P392315 in
theorem OMA.solution : type_of% @OMA.S_mo_392315.main := by
  refine ⟨fun k _ S p => ⟨⟨fun n => ⟨push _, fun _ => rfl⟩, fun C _ _ _ f hf => universal f hf⟩, inj1, fun x hx =>
    ⟨fun ⟨y, hy⟩ => ⟨_, bounded_of_lift y hy⟩, fun ⟨m, hm⟩ => bounded_lift x hx m hm⟩⟩,
    fun k _ => ⟨fun _ => ℕ, fun n i => min i n, X k, X_compat k, fun ⟨y, hy⟩ =>
      Nat.not_succ_le_self y.support.card ((X_card k _).trans (bounded_of_lift y hy _))⟩⟩
