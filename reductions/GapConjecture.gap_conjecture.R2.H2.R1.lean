import OMAReductions.R_GapConjecture_gap_conjecture_R2

/-!
# Minimal quotients for the growth gap

A maximal kernel retaining a failure of polynomial upper bounds exists
provided polynomial quotients have finitely many defining relations.
Every proper quotient of the resulting group has polynomial growth.

Finite separation of polynomial quotients then leaves two possibilities.
Either every element survives in some finite image, or the finite residual
is the least nontrivial normal subgroup. In the latter case a count of
fibres shows that the residual itself violates all polynomial bounds in
the ambient word metric. The two growth tests use quadratic radii.
-/

open Filter GromovPolynomialGrowth Subgroup

namespace OMA.R_GapConjecture_gap_conjecture_R2_H2_R1
/-- Finite presentation input for polynomial quotients of finitely generated groups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] (N : Subgroup G) [N.Normal],
    HasPolynomialGrowth (G ⧸ N) → N.IsFinitelyNormallyGenerated

/-- Finite separation input for groups of polynomial growth. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], HasPolynomialGrowth G → ∀ x : G, x ≠ 1 →
    ∃ (F : Type) (_ : Group F) (_ : Finite F) (f : G →* F), f x ≠ 1


/-- In the separated case, seek large balls in finite images that may vary with the radius. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] (S T : Set G), S.Finite → closure S = ⊤ →
    T.Finite → closure T = ⊤ →
    (∀ N : Subgroup G, ∀ [N.Normal], N ≠ ⊥ →
      N.IsFinitelyNormallyGenerated ∧ HasPolynomialGrowth (G ⧸ N) ∧
      ∀ A d : ℕ, ∃ n, A*(n+1)^d < (CayleyBall T n ∩ (N : Set G)).ncard) →
    (∀ A d : ℕ, ∃ n, A*(n+1)^d < GrowthFunction T n) →
    (∀ x : G, x ≠ 1 → ∃ (F : Type) (_ : Group F) (_ : Finite F) (f : G →* F), f x ≠ 1) →
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ m : ℕ in atTop,
      ∃ (F : Type) (_ : Group F) (_ : Finite F) (f : G →* F),
        3^m ≤ GrowthFunction (f '' S) (D*m^2)

/-- In the remaining case, seek the growth inside the least nontrivial normal subgroup,
which every map into a finite group kills. Radii are measured in the ambient group. -/
def H4 : Prop :=
  ∀ (G : Type) [Group G] (S T : Set G), S.Finite → closure S = ⊤ →
    T.Finite → closure T = ⊤ →
    (∀ N : Subgroup G, ∀ [N.Normal], N ≠ ⊥ →
      N.IsFinitelyNormallyGenerated ∧ HasPolynomialGrowth (G ⧸ N) ∧
      ∀ A d : ℕ, ∃ n, A*(n+1)^d < (CayleyBall T n ∩ (N : Set G)).ncard) →
    ∀ (M : Subgroup G) [M.Normal], M ≠ ⊥ →
    (∀ N : Subgroup G, ∀ [N.Normal], N ≠ ⊥ → M ≤ N) →
    (∀ (F : Type) [Group F] [Finite F] (f : G →* F), M ≤ f.ker) →
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ m : ℕ in atTop,
      3^m ≤ (CayleyBall S (D*m^2) ∩ (M : Set G)).ncard
variable {G : Type} [Group G]

private theorem polynomial [Group.FG G] (h : (∀ U : Set G, U.Finite → closure U = ⊤ →
        ∃ A d : ℕ, ∀ n : ℕ, GrowthFunction U n ≤ A * (n+1)^d)) : HasPolynomialGrowth G := by
  obtain ⟨S, hg, hs⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  obtain ⟨A,d,ha⟩ := h S hs hg
  refine ⟨S, hs, hg, ((A+1 : ℕ) : ℝ) * 2^d, d, by positivity, ?_⟩
  intro n hn
  have hle : GrowthFunction S n ≤ (A+1)*2^d*n^d := by
    rw [mul_assoc, ← mul_pow]
    exact (ha n).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) d))
  exact_mod_cast hle

private theorem unbounded (h : HasSuperPolynomialGrowth G) : ¬ (∀ U : Set G, U.Finite → closure U = ⊤ →
        ∃ A d : ℕ, ∀ n : ℕ, GrowthFunction U n ≤ A * (n+1)^d) := by
  obtain ⟨T,ht,hg,hs⟩ := h
  intro hb
  obtain ⟨A,d,ha⟩ := hb T ht hg
  obtain ⟨C,_,hc⟩ := hs (d+1)
  obtain ⟨n, hn, hn'⟩ := (hc.and (eventually_gt_atTop (A*(C+1)^d))).exists
  have hnat : n^(d+1) ≤ GrowthFunction T (C*n) := by exact_mod_cast hn
  have hpos : 0 < n := by omega
  have hle := hnat.trans ((ha _).trans (Nat.mul_le_mul_left A
    (Nat.pow_le_pow_left (show C*n+1 ≤ (C+1)*n by rw [add_mul, one_mul]; omega) d)))
  rw [pow_succ', mul_pow, ← mul_assoc] at hle
  exact (Nat.mul_lt_mul_of_pos_right hn' (pow_pos hpos d)).not_ge hle

private theorem captures (c : Set (Subgroup G)) (hc : c.Nonempty)
    (hd : DirectedOn (· ≤ ·) c) (s : Set G) (hs : s.Finite) (h : s ⊆ (sSup c : Subgroup G)) :
    ∃ N ∈ c, s ⊆ (N : Set G) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => obtain ⟨N,hN⟩ := hc; exact ⟨N,hN,Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨M,hM,ha⟩ := (mem_sSup_of_directedOn hc hd).mp (h (Set.mem_insert a s))
    obtain ⟨N,hN,hsN⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) h)
    obtain ⟨L,hL,hm,hn⟩ := hd M hM N hN
    exact ⟨L,hL,Set.insert_subset (hm ha) (fun _ hx => hn (hsN hx))⟩

private theorem minimal_image [Group.FG G] (fp : H1) (h : ¬ (∀ U : Set G, U.Finite → closure U = ⊤ →
        ∃ A d : ℕ, ∀ n : ℕ, GrowthFunction U n ≤ A * (n+1)^d)) :
    ∃ (Q : Type) (_ : Group Q) (f : G →* Q), Function.Surjective f ∧ ¬ (∀ U : Set Q, U.Finite → closure U = ⊤ →
        ∃ A d : ℕ, ∀ n : ℕ, GrowthFunction U n ≤ A * (n+1)^d) ∧
      ∀ N : Subgroup Q, ∀ [N.Normal], N ≠ ⊥ → (∀ U : Set (Q ⧸ N), U.Finite → closure U = ⊤ →
        ∃ A d : ℕ, ∀ n : ℕ, GrowthFunction U n ≤ A * (n+1)^d) := by
  let D : Set (Subgroup G) := {N | ∃ (Q : Type) (_ : Group Q) (f : G →* Q),
    Function.Surjective f ∧ ¬ (∀ U : Set Q, U.Finite → closure U = ⊤ →
        ∃ A d : ℕ, ∀ n : ℕ, GrowthFunction U n ≤ A * (n+1)^d) ∧ f.ker = N}
  have start : (MonoidHom.id G).ker ∈ D := ⟨G, inferInstance, _, Function.surjective_id, h, rfl⟩
  have hn (M : Subgroup G) (hm : M ∈ D) : M.Normal := by
    obtain ⟨Q,_,f,_,_,rfl⟩ := hm
    infer_instance
  have closed (c : Set (Subgroup G)) (hd : c ⊆ D) (hc : IsChain (· ≤ ·) c)
      (M : Subgroup G) (hm : M ∈ c) : ∃ L ∈ D, ∀ N ∈ c, N ≤ L := by
    let L := sSup c
    let _ : L.Normal := sSup_normal c (fun N hN => hn N (hd hN))
    refine ⟨L, ?_, fun _ hN => le_sSup hN⟩
    by_cases hb : (∀ U : Set (G ⧸ L), U.Finite → closure U = ⊤ →
        ∃ A d : ℕ, ∀ n : ℕ, GrowthFunction U n ≤ A * (n+1)^d)
    · let _ : Group.FG (G ⧸ L) := Group.fg_of_surjective (QuotientGroup.mk'_surjective L)
      obtain ⟨s,hs,he⟩ := fp G L (polynomial hb)
      have hsub : s ⊆ (L : Set G) := he ▸ subset_normalClosure
      obtain ⟨N,hN,hsN⟩ := captures c ⟨M,hm⟩ hc.directedOn s hs hsub
      let _ : N.Normal := hn N (hd hN)
      have hLN : L ≤ N := he ▸ normalClosure_le_normal hsN
      exact (show N = L from le_antisymm (le_sSup hN) hLN) ▸ hd hN
    · exact ⟨G ⧸ L,inferInstance,QuotientGroup.mk' L,QuotientGroup.mk'_surjective L,
        hb,QuotientGroup.ker_mk' L⟩
  obtain ⟨M,_,hm,hmax⟩ := zorn_le_nonempty₀ D closed _ start
  obtain ⟨Q,r,f,hf,hQ,rfl⟩ := hm
  refine ⟨Q,r,f,hf,hQ,?_⟩
  intro N _ hN
  by_contra hb
  let g := (QuotientGroup.mk' N).comp f
  have hg : g.ker ∈ D :=
    ⟨Q ⧸ N,inferInstance,g,(QuotientGroup.mk'_surjective N).comp hf,hb,rfl⟩
  have hle : f.ker ≤ g.ker := by
    intro x hx
    change QuotientGroup.mk' N (f x) = 1
    rw [MonoidHom.mem_ker.mp hx, map_one]
  have back : g.ker ≤ f.ker := hmax hg hle
  apply hN
  apply bot_unique
  intro y hy
  obtain ⟨x,rfl⟩ := hf y
  exact MonoidHom.mem_ker.mp (back (show x ∈ g.ker from (QuotientGroup.eq_one_iff _).mpr hy))

private theorem image_ball {Q : Type} [Group Q] (f : G →* Q) (S : Set G) (n : ℕ) :
    f '' CayleyBall S n = CayleyBall (f '' S) n := by
  ext y
  constructor
  · rintro ⟨_,⟨l,hl,hw,rfl⟩,rfl⟩
    refine ⟨l.map f, by simpa using hl, ?_, (f.map_list_prod l).symm⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    rcases hw a ha with h|h
    · exact Or.inl ⟨a,h,rfl⟩
    · exact Or.inr ⟨a⁻¹,h,map_inv f a⟩
  · rintro ⟨l,hl,hw,rfl⟩
    suffices ∃ w : List G, w.length = l.length ∧
        (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ f w.prod = l.prod by
      obtain ⟨w,he,hs,hp⟩ := this
      exact ⟨w.prod,⟨w,he.le.trans hl,hs,rfl⟩,hp⟩
    clear hl
    induction l with
    | nil => exact ⟨[],rfl,by simp, map_one f⟩
    | cons x l ih =>
      obtain ⟨w,he,hs,hp⟩ := ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))
      have letter : ∃ a, (a ∈ S ∨ a⁻¹ ∈ S) ∧ f a = x := by
        rcases hw x List.mem_cons_self with ⟨a,ha,rfl⟩ | ⟨a,ha,hx⟩
        · exact ⟨a,Or.inl ha,rfl⟩
        · exact ⟨a⁻¹,Or.inr (by simpa),by rw [map_inv,hx,inv_inv]⟩
      obtain ⟨a,ha,hx⟩ := letter
      refine ⟨a::w, by simp [he], ?_, by rw [List.prod_cons,map_mul,hx,hp,List.prod_cons]⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ha
      · exact hs b hb

private theorem image_bound {Q : Type} [Group Q] (f : G →* Q) {S : Set G} (hs : S.Finite)
    (n : ℕ) : GrowthFunction (f '' S) n ≤ GrowthFunction S n := by
  unfold GrowthFunction
  rw [← image_ball]
  exact Set.ncard_image_le (cayleyBall_finite hs n)

private theorem difference {S : Set G} {n : ℕ} {a b : G}
    (ha : a ∈ CayleyBall S n) (hb : b ∈ CayleyBall S n) :
    a * b⁻¹ ∈ CayleyBall S (2*n) := by
  obtain ⟨l,hl,hw,rfl⟩ := ha
  obtain ⟨r,hr,hv,rfl⟩ := hb
  refine ⟨l ++ (r.map fun x => x⁻¹).reverse, ?_, ?_, ?_⟩
  · rw [List.length_append,List.length_reverse,List.length_map]; omega
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hw x hx
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
      simpa only [inv_inv,or_comm] using hv y hy
  · rw [List.prod_append, List.prod_inv_reverse]

/-- Record the image and the difference from one chosen lift of that image. -/
private theorem fibre_bound (N : Subgroup G) [N.Normal] {S : Set G} (hs : S.Finite)
    (n : ℕ) :
    GrowthFunction S n ≤ GrowthFunction (QuotientGroup.mk' N '' S) n *
      (CayleyBall S (2*n) ∩ (N : Set G)).ncard := by
  classical
  let f := QuotientGroup.mk' N
  let B := CayleyBall S n
  let lift (y : G ⧸ N) : G := if h : y ∈ f '' B then h.choose else 1
  have property (x : G) (hx : x ∈ B) : lift (f x) ∈ B ∧ f (lift (f x)) = f x := by
    have he : f x ∈ f '' B := ⟨x,hx,rfl⟩
    rw [show lift (f x) = he.choose from dif_pos he]
    exact he.choose_spec
  let code (x : G) := (f x, x * (lift (f x))⁻¹)
  have hinj : Function.Injective code := by
    intro a b he
    have e : f a = f b := congrArg Prod.fst he
    have d : a * (lift (f a))⁻¹ = b * (lift (f b))⁻¹ := congrArg Prod.snd he
    rw [e] at d
    exact mul_right_cancel d
  unfold GrowthFunction
  rw [← image_ball, ← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn code ?_ hinj.injOn
    (((cayleyBall_finite hs n).image f).prod ((cayleyBall_finite hs (2*n)).inter_of_left _))
  intro x hx
  obtain ⟨hb,he⟩ := property x hx
  refine ⟨⟨x,hx,rfl⟩,difference hx hb,(QuotientGroup.eq_one_iff _).mp ?_⟩
  change f (x * (lift (f x))⁻¹) = 1
  rw [map_mul,map_inv,he,mul_inv_cancel]

private theorem residual_growth {S : Set G} (hs : S.Finite) (hg : closure S = ⊤)
    (hu : ∀ A d : ℕ, ∃ n, A*(n+1)^d < GrowthFunction S n)
    (N : Subgroup G) [N.Normal] (hp : (∀ U : Set (G ⧸ N), U.Finite → closure U = ⊤ →
        ∃ A d : ℕ, ∀ n : ℕ, GrowthFunction U n ≤ A * (n+1)^d)) :
    ∀ A d : ℕ, ∃ n, A*(n+1)^d < (CayleyBall S n ∩ (N : Set G)).ncard := by
  let f := QuotientGroup.mk' N
  have gen : closure (f '' S) = ⊤ := by
    rw [← MonoidHom.map_closure,hg,map_top_of_surjective f (QuotientGroup.mk'_surjective N)]
  obtain ⟨B,e,hb⟩ := hp _ (hs.image f) gen
  intro A d
  obtain ⟨n,hn⟩ := hu (B*(A*2^d)) (e+d)
  refine ⟨2*n,?_⟩
  by_contra! h
  have hle := (fibre_bound N hs n).trans (Nat.mul_le_mul (hb n)
    (h.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (show 2*n+1 ≤ 2*(n+1) by omega) d))))
  apply hn.not_ge
  refine hle.trans (le_of_eq ?_)
  rw [pow_add,mul_pow]
  ring

private theorem minimal_growth (fp : H1) (sep : H2) (finiteTest : H3) (leastTest : H4)
    {S : Set G} (hs : S.Finite) (hg : closure S = ⊤) (hu : ¬ (∀ U : Set G, U.Finite → closure U = ⊤ →
        ∃ A d : ℕ, ∀ n : ℕ, GrowthFunction U n ≤ A * (n+1)^d))
    (hmin : ∀ N : Subgroup G, ∀ [N.Normal], N ≠ ⊥ → (∀ U : Set (G ⧸ N), U.Finite → closure U = ⊤ →
        ∃ A d : ℕ, ∀ n : ℕ, GrowthFunction U n ≤ A * (n+1)^d)) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ m : ℕ in atTop, 3^m ≤ GrowthFunction S (D*m^2) := by
  let _ : Group.FG G := Group.fg_iff.mpr ⟨S,hg,hs⟩
  push Not at hu
  obtain ⟨T,ht,hgen,hlarge⟩ := hu
  have info (N : Subgroup G) [N.Normal] (hne : N ≠ ⊥) :
      N.IsFinitelyNormallyGenerated ∧ HasPolynomialGrowth (G ⧸ N) ∧
      ∀ A d : ℕ, ∃ n, A*(n+1)^d < (CayleyBall T n ∩ (N : Set G)).ncard := by
    have bound := hmin N hne
    let _ : Group.FG (G ⧸ N) := Group.fg_of_surjective (QuotientGroup.mk'_surjective N)
    have hp := polynomial bound
    exact ⟨fp G N hp, hp, residual_growth ht hgen hlarge N bound⟩
  by_cases hsep : ∀ x : G, x ≠ 1 →
      ∃ (F : Type) (_ : Group F) (_ : Finite F) (f : G →* F), f x ≠ 1
  · obtain ⟨D,hd,hD⟩ := finiteTest G S T hs hg ht hgen info hlarge hsep
    refine ⟨D,hd,?_⟩
    filter_upwards [hD] with m hm
    obtain ⟨F,_,_,f,hf⟩ := hm
    exact hf.trans (image_bound f hs _)
  push Not at hsep
  obtain ⟨x,hx,hkill⟩ := hsep
  let M := normalClosure ({x} : Set G)
  have ne : M ≠ ⊥ := by
    intro he
    have hxM : x ∈ M := subset_normalClosure (Set.mem_singleton _)
    rw [he] at hxM
    exact hx (mem_bot.mp hxM)
  have least (N : Subgroup G) [N.Normal] (hne : N ≠ ⊥) : M ≤ N := by
    apply normalClosure_le_normal
    apply Set.singleton_subset_iff.mpr
    apply (QuotientGroup.eq_one_iff x).mp
    by_contra h
    obtain ⟨F,i,j,f,hf⟩ := sep _ (info N hne).2.1 _ h
    exact hf (hkill F i j (f.comp (QuotientGroup.mk' N)))
  have kills (F : Type) [i : Group F] [j : Finite F] (f : G →* F) : M ≤ f.ker :=
    normalClosure_le_normal (Set.singleton_subset_iff.mpr (MonoidHom.mem_ker.mpr (hkill F i j f)))
  obtain ⟨D,hd,hD⟩ := leastTest G S T hs hg ht hgen info M ne least kills
  refine ⟨D,hd,?_⟩
  filter_upwards [hD] with m hm
  exact hm.trans (Set.ncard_le_ncard Set.inter_subset_left (cayleyBall_finite hs _))

private theorem quadratic_radii {S : Set G} (hs : S.Finite) {D : ℕ} (hd : 0 < D)
    (hD : ∀ᶠ m : ℕ in atTop, 3^m ≤ GrowthFunction S (D*m^2)) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, n ≤ Nat.log 3 (GrowthFunction S (C*n)) ^ 2 := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 hD
  refine ⟨D*4,by omega,?_⟩
  filter_upwards [eventually_ge_atTop (k*k),eventually_ge_atTop 1] with n hn hn'
  let m := n.sqrt+1
  have km : k ≤ m := by
    have := Nat.le_sqrt.mpr hn
    dsimp [m]
    omega
  have lo : n ≤ m^2 := by
    rw [sq]
    exact (Nat.sqrt_lt.mp (Nat.lt_succ_self n.sqrt)).le
  have hi : m^2 ≤ 4*n := by
    have ha : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by simpa using hn')
    dsimp [m]
    nlinarith [Nat.sqrt_le n]
  have rad : D*m^2 ≤ D*4*n := by rw [mul_assoc]; exact Nat.mul_le_mul_left D hi
  have inc : CayleyBall S (D*m^2) ⊆ CayleyBall S (D*4*n) := by
    rintro _ ⟨l,hl,hw,rfl⟩
    exact ⟨l,hl.trans rad,hw,rfl⟩
  have hp : 3^m ≤ GrowthFunction S (D*4*n) :=
    (hk m km).trans (Set.ncard_le_ncard inc (cayleyBall_finite hs _))
  exact lo.trans (Nat.pow_le_pow_left (Nat.le_log_of_pow_le (by decide) hp) 2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_GapConjecture_gap_conjecture_R2.H2 := by
  intro fp sep finiteTest leastTest G _ S hs hg hu
  let _ : Group.FG G := Group.fg_iff.mpr ⟨S,hg,hs⟩
  obtain ⟨Q,_,f,hf,hQ,hmin⟩ := minimal_image fp (unbounded hu)
  have gen : closure (f '' S) = ⊤ := by
    rw [← MonoidHom.map_closure,hg,map_top_of_surjective f hf]
  obtain ⟨D,hd,hD⟩ := minimal_growth fp sep finiteTest leastTest (hs.image f) gen hQ hmin
  apply quadratic_radii hs hd
  filter_upwards [hD] with m hm
  exact hm.trans (image_bound f hs _)

end OMA.R_GapConjecture_gap_conjecture_R2_H2_R1

