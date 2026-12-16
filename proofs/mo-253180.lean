import OMAStatements.S_mo_253180
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

open scoped Pointwise
open SimpleGraph.TripartiteFromTriangles

namespace OMA

lemma product_unique_bound {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (A B C : Finset G) (ha : 1 ∈ A) (hb : 1 ∈ B) (hc : A * B ⊆ C)
    (hu : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1) : A.card + B.card ≤ C.card + 1 := by
  let N := Fintype.card G + 1
  let score := fun p : Finset G × Finset G => (p.1.card + p.2.card) * N + p.1.card
  let Q := fun p : Finset G × Finset G => 1 ∈ p.1 ∧ 1 ∈ p.2 ∧ p.1 * p.2 ⊆ C ∧
    ∀ a ∈ p.1, ∀ b ∈ p.2, a * b = 1 → a = 1
  let T := Finset.univ.filter Q
  have hT : ∀ p, p ∈ T ↔ Q p := by simp [T]
  obtain ⟨⟨X,Y⟩, hp, hmax⟩ := Finset.exists_max_image T score ⟨(A,B), (hT _).2 ⟨ha,hb,hc,hu⟩⟩
  obtain ⟨hx, hy, hsub, huniq⟩ := (hT _).1 hp
  change 1 ∈ X at hx
  change 1 ∈ Y at hy
  change X * Y ⊆ C at hsub
  change ∀ a ∈ X, ∀ b ∈ Y, a * b = 1 → a = 1 at huniq
  have hmax' : ∀ U V, Q (U,V) → score (U,V) ≤ score (X,Y) :=
    fun U V h => hmax _ ((hT _).2 h)
  have hpriority : ∀ U V, score (U,V) ≤ score (X,Y) → U.card + V.card ≤ X.card + Y.card := by
    intro U V h
    by_contra! hn
    have hcX := Finset.card_le_univ X
    have hle := Nat.mul_le_mul_right N (show X.card + Y.card + 1 ≤ U.card + V.card by omega)
    simp only [score, Nat.add_mul, one_mul] at hle h
    dsimp [N] at hle h
    omega
  have hab := hpriority A B (hmax' A B ⟨ha,hb,hc,hu⟩)
  have hXY : ∀ x ∈ X ∩ Y, x = 1 := by
    intro x hm
    obtain ⟨hxm,hym⟩ := Finset.mem_inter.mp hm
    by_contra hn
    have hnx : x⁻¹ ∉ X := fun h => inv_ne_one.mpr hn (huniq _ h _ hym (inv_mul_cancel x))
    have hny : x⁻¹ ∉ Y := fun h => hn (huniq _ hxm _ h (mul_inv_cancel x))
    let R (U : Finset G) := U.image (· * x)
    let L (U : Finset G) := U.image (x * ·)
    let Xi := X.filter (fun a => a * x ∈ X)
    let Yi := Y.filter (fun b => x * b ∈ Y)
    have hR : ∀ U a, a ∈ R U ↔ a * x⁻¹ ∈ U := by
      intro U a
      simp only [R, Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        simpa [mul_assoc] using hu
      · intro h
        exact ⟨_, h, by simp [mul_assoc]⟩
    have hL : ∀ U b, b ∈ L U ↔ x⁻¹ * b ∈ U := by
      intro U b
      simp only [L, Finset.mem_image]
      constructor
      · rintro ⟨u,hu,rfl⟩
        simpa [← mul_assoc] using hu
      · intro h
        exact ⟨_, h, by simp [← mul_assoc]⟩
    have h1R : (1 : G) ∉ R X := by simpa [hR] using hnx
    have hXi : R Xi = X ∩ R X := by
      ext a
      simp [hR, Xi, mul_assoc, and_comm]
    have hYi : L Yi = Y ∩ L Y := by
      ext b
      simp [hL, Yi, ← mul_assoc, and_comm]
    have hcardR (U : Finset G) : (R U).card = U.card :=
      Finset.card_image_of_injective _ (fun _ _ h => mul_right_cancel h)
    have hcardL (U : Finset G) : (L U).card = U.card :=
      Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel h)
    have hcx := Finset.card_union_add_card_inter X (R X)
    have hcy := Finset.card_union_add_card_inter Y (L Y)
    rw [← hXi, hcardR, hcardR] at hcx
    rw [← hYi, hcardL, hcardL] at hcy
    have hbigX : X.card < (X ∪ R X).card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
      intro heq
      have hrsub : R X ⊆ X := by
        conv_rhs => rw [heq]
        exact Finset.subset_union_right
      have he : R X = X := Finset.eq_of_subset_of_card_le hrsub (by rw [hcardR])
      exact h1R (he.symm ▸ hx)
    have hq1 : Q (X ∪ R X, Yi) := by
      dsimp [Q]
      refine ⟨Finset.mem_union_left _ hx, Finset.mem_filter.mpr ⟨hy, by simpa using hym⟩, ?_, ?_⟩
      · intro z hz
        obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp hz
        obtain ⟨hb,hxb⟩ := Finset.mem_filter.mp hb
        rcases Finset.mem_union.mp ha with ha | ha
        · exact hsub (Finset.mul_mem_mul ha hb)
        · have he : (a * x⁻¹) * (x * b) = a * b := by group
          exact hsub (he ▸ Finset.mul_mem_mul ((hR _ _).mp ha) hxb)
      · intro a ha b hb hab
        obtain ⟨hb,hxb⟩ := Finset.mem_filter.mp hb
        rcases Finset.mem_union.mp ha with ha | ha
        · exact huniq _ ha _ hb hab
        · have he : (a * x⁻¹) * (x * b) = a * b := by group
          have hh := huniq _ ((hR _ _).mp ha) _ hxb (he.trans hab)
          have heq : a = x := by simpa using (mul_inv_eq_one.mp hh)
          subst a
          have hh' : b = x⁻¹ := eq_inv_of_mul_eq_one_right hab
          exact (hny (hh' ▸ hb)).elim
    have hq2 : Q (Xi, Y ∪ L Y) := by
      dsimp [Q]
      refine ⟨Finset.mem_filter.mpr ⟨hx, by simpa using hxm⟩, Finset.mem_union_left _ hy, ?_, ?_⟩
      · intro z hz
        obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp hz
        obtain ⟨ha,hax⟩ := Finset.mem_filter.mp ha
        rcases Finset.mem_union.mp hb with hb | hb
        · exact hsub (Finset.mul_mem_mul ha hb)
        · have he : (a * x) * (x⁻¹ * b) = a * b := by group
          exact hsub (he ▸ Finset.mul_mem_mul hax ((hL _ _).mp hb))
      · intro a ha b hb hab
        obtain ⟨ha,hax⟩ := Finset.mem_filter.mp ha
        rcases Finset.mem_union.mp hb with hb | hb
        · exact huniq _ ha _ hb hab
        · have he : (a * x) * (x⁻¹ * b) = a * b := by group
          have hh := huniq _ hax _ ((hL _ _).mp hb) (he.trans hab)
          have heq : a = x⁻¹ := eq_inv_of_mul_eq_one_left hh
          exact (hnx (heq ▸ ha)).elim
    have hq1' := hmax' _ _ hq1
    have hq2' := hpriority _ _ (hmax' _ _ hq2)
    have hq1'' : (X ∪ R X).card + Yi.card < X.card + Y.card := by
      by_contra! hh
      have hm := Nat.mul_le_mul_right N hh
      change ((X ∪ R X).card + Yi.card) * N + (X ∪ R X).card ≤
        (X.card + Y.card) * N + X.card at hq1'
      omega
    omega
  have hcardi : (X ∩ Y).card ≤ 1 := by
    simpa using Finset.card_le_card (show X ∩ Y ⊆ {1} from fun x h => Finset.mem_singleton.mpr (hXY x h))
  have hun : X ∪ Y ⊆ C := by
    intro x hx'
    rcases Finset.mem_union.mp hx' with hx' | hy'
    · exact hsub (by simpa using Finset.mul_mem_mul hx' hy)
    · exact hsub (by simpa using Finset.mul_mem_mul hx hy')
  have hcard := Finset.card_le_card hun
  have hcu := Finset.card_union_add_card_inter X Y
  omega

lemma word_mem {G : Type} [Group G] [DecidableEq G] {k : ℕ} (s : Fin k → G)
    {a : G} {n : ℕ} : a ∈ (Finset.univ.image s) ^ n ↔
      ∃ b : Fin n → Fin k, (List.ofFn (s ∘ b)).prod = a := by
  rw [Finset.mem_pow]
  constructor
  · rintro ⟨f, hf⟩
    have hx (j : Fin n) : ∃ i, s i = (f j).val := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (f j).property
      exact ⟨i,hi⟩
    choose b hb using hx
    have hfun : s ∘ b = fun j => (f j).val := funext hb
    exact ⟨b, hfun.symm ▸ hf⟩
  · rintro ⟨b, hb⟩
    exact ⟨fun j => ⟨s (b j), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩, hb⟩

lemma pure_mem {G : Type} [Group G] [DecidableEq G] {k : ℕ} (s : Fin k → G) (i : Fin k)
    (n : ℕ) : s i ^ n ∈ (Finset.univ.image s) ^ n := by
  apply (word_mem s).mpr
  exact ⟨fun _ => i, by simp [Function.comp_def, List.ofFn_const]⟩

lemma pure_pair {G : Type} [Group G] [DecidableEq G] {k : ℕ} {s : Fin k → G}
    (hi : OMA.S_mo_253180.Indep s) (i : Fin k) {m n : ℕ} (ht : m + n ≤ k)
    {a b : G} (ha : a ∈ (Finset.univ.image s) ^ m) (hb : b ∈ (Finset.univ.image s) ^ n)
    (hp : a * b = s i ^ (m+n)) : a = s i ^ m := by
  obtain ⟨u, hu⟩ := (word_mem s).mp ha
  obtain ⟨v, hv⟩ := (word_mem s).mp hb
  by_cases hz : m = 0
  · subst m
    simpa using hu.symm
  have hword : (List.ofFn (s ∘ Fin.append u v)).prod = a * b := by
    rw [show s ∘ Fin.append u v = Fin.append (s ∘ u) (s ∘ v) by
      funext j
      refine Fin.addCases (fun l => ?_) (fun r => ?_) j <;> simp]
    rw [List.ofFn_fin_append, List.prod_append, hu, hv]
  have hall (j : Fin (m+n)) : Fin.append u v j = i := by
    by_contra hn
    exact hi.2 i (m+n) (by omega) ht (Fin.append u v) ⟨j, hn⟩ ((hword.trans hp).symm)
  have huu : u = fun _ => i := by
    funext j
    simpa using hall (Fin.castAdd n j)
  rw [huu] at hu
  simpa [Function.comp_def, List.ofFn_const] using hu.symm

lemma square_strict {G : Type} [Group G] {k : ℕ} {s : Fin k → G}
    (hi : OMA.S_mo_253180.Indep s) (hk : 2 ≤ k) {i j l : Fin k}
    (h : s j * s l = s i ^ 2) : j = i ∧ l = i := by
  let b : Fin 2 → Fin k := Fin.cons j (fun _ => l)
  have hb : (List.ofFn (fun x => s (b x))).prod = s i ^ 2 := by
    simpa [b, List.ofFn_succ] using h
  have hall (x : Fin 2) : b x = i := by
    by_contra hn
    exact hi.2 i 2 (by decide) hk b ⟨x,hn⟩ hb.symm
  exact ⟨hall 0, hall 1⟩

lemma pow_card_step {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {k : ℕ} {s : Fin k → G} (hi : OMA.S_mo_253180.Indep s)
    (i : Fin k) (m n : ℕ) (ht : m+n ≤ k) :
    ((Finset.univ.image s) ^ m).card + ((Finset.univ.image s) ^ n).card ≤
    ((Finset.univ.image s) ^ (m+n)).card + 1 := by
  let S := Finset.univ.image s
  let u := s i ^ m
  let v := s i ^ n
  let A := (S ^ m).image (u⁻¹ * ·)
  let B := (S ^ n).image (· * v⁻¹)
  let C := (S ^ (m+n)).image (fun x => u⁻¹ * x * v⁻¹)
  have ha : 1 ∈ A := Finset.mem_image.mpr ⟨u, pure_mem s i m, inv_mul_cancel _⟩
  have hb : 1 ∈ B := Finset.mem_image.mpr ⟨v, pure_mem s i n, mul_inv_cancel _⟩
  have hc : A * B ⊆ C := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp hx
    change a ∈ (S ^ m).image (u⁻¹ * ·) at ha
    change b ∈ (S ^ n).image (· * v⁻¹) at hb
    obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
    refine Finset.mem_image.mpr ⟨a'*b', ?_, by simp [mul_assoc]⟩
    rw [pow_add]
    exact Finset.mul_mem_mul ha' hb'
  have hu : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1 := by
    intro a ha b hb he
    change a ∈ (S ^ m).image (u⁻¹ * ·) at ha
    change b ∈ (S ^ n).image (· * v⁻¹) at hb
    obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
    have e : a' * b' = u * v := calc
      a' * b' = u * ((u⁻¹ * a') * (b' * v⁻¹)) * v := by group
      _ = _ := by simp [he]
    rw [show u * v = s i ^ (m+n) by exact (pow_add _ _ _).symm] at e
    have ea : a' = u := pure_pair hi i ht ha' hb' e
    rw [ea, inv_mul_cancel]
  have h := product_unique_bound A B C ha hb hc hu
  simpa only [A, B, C, Finset.card_image_of_injective _ (fun _ _ e => mul_left_cancel e),
    Finset.card_image_of_injective _ (fun _ _ e => mul_right_cancel e),
    Finset.card_image_of_injective _ (fun _ _ e => mul_left_cancel (mul_right_cancel e))] using h

lemma pow_card_growth {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) {k : ℕ} (hs : ∀ m n, m+n ≤ k → (S^m).card + (S^n).card ≤ (S^(m+n)).card + 1)
    (m : ℕ) (hm : 3*m ≤ k) : m * (S^3).card ≤ Fintype.card G + m := by
  suffices h : m * (S^3).card ≤ (S^(3*m)).card + m by
    exact h.trans (Nat.add_le_add_right (Finset.card_le_univ _) _)
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ := ih (by omega)
    have h₂ := hs (3*m) 3 (by omega)
    rw [Nat.succ_mul, Nat.mul_succ]
    omega

lemma numeric_bound (C : ℝ) {m k a b g : ℕ} (hm : 1 ≤ m) (hk : k = 3*m)
    (ha : a ≤ b) (hb : m*b ≤ g+m) (hg : (g : ℝ) ≤ C * (k : ℝ)^2) :
    (k : ℝ) + a + b ≤ (6 * max C 0 + 3) * k := by
  have hmr : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hkr : (k : ℝ) = 3*(m : ℝ) := by exact_mod_cast hk
  have har : (a : ℝ) ≤ b := by exact_mod_cast ha
  have hbr : (m : ℝ)*(b : ℝ) ≤ (g : ℝ) + (m : ℝ) := by exact_mod_cast hb
  have hgr := hg.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg (k : ℝ)))
  have hb' : (b : ℝ) ≤ 3 * max C 0 * k + 1 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by linarith)
    calc
      (m : ℝ) * b ≤ (g : ℝ) + m := hbr
      _ ≤ max C 0 * (k : ℝ)^2 + m := by linarith only [hgr]
      _ = (m : ℝ) * (3 * max C 0 * k + 1) := by rw [hkr]; ring
  have hk1 : 1 ≤ (k : ℝ) := by linarith
  linarith

lemma triangle_est {G : Type} [Group G] [DecidableEq G] {k : ℕ} (s : Fin k → G)
    (hs : Function.Injective s)
    (hq : ∀ i j l : Fin k, s j * s l = s i ^ 2 → j = i ∧ l = i)
    (A B : Finset G) (hA : ∀ a i, s a * s i ∈ A) (hB : ∀ a i, s a * s i ^ 2 ∈ B)
    {ε : ℝ} (hε : 0 < ε) (he : ε * ((k : ℝ) + A.card + B.card)^2 ≤ (k : ℝ)^2) :
    SimpleGraph.triangleRemovalBound ε * (k : ℝ)^3 ≤ (k : ℝ)^2 := by
  classical
  let f : Fin k × Fin k → Fin k × A × B :=
    fun p => (p.1, ⟨s p.1 * s p.2, hA _ _⟩, ⟨s p.1 * s p.2 ^ 2, hB _ _⟩)
  have hf : Function.Injective f := by
    rintro ⟨a,i⟩ ⟨b,j⟩ hh
    have h₁ : a = b := congrArg Prod.fst hh
    subst b
    have h₂ : s a * s i = s a * s j := congrArg (fun p : Fin k × A × B => p.2.1.val) hh
    have hij := hs (mul_left_cancel h₂)
    simp [hij]
  let T := Finset.univ.image f
  have ht (a : Fin k) (b : A) (c : B) (h : (a,b,c) ∈ T) :
      ∃ i, b.val = s a * s i ∧ c.val = s a * s i ^ 2 := by
    obtain ⟨⟨a',i⟩, _, hh⟩ := Finset.mem_image.mp h
    have h' : a' = a := congrArg Prod.fst hh
    subst a'
    exact ⟨i, (congrArg (fun p : Fin k × A × B => p.2.1.val) hh).symm,
             (congrArg (fun p : Fin k × A × B => p.2.2.val) hh).symm⟩
  have ht' (a : Fin k) (b : A) (c : B) (h : (a,b,c) ∈ T) :
      ∃ i, b.val = s a * s i ∧ c.val = b.val * s i ∧ c.val = s a * s i ^ 2 := by
    obtain ⟨i,hb,hc⟩ := ht a b c h
    exact ⟨i,hb,by rw [hb,hc,pow_two,mul_assoc],hc⟩
  letI : ExplicitDisjoint T := by
    constructor
    · intro a b c a' h h'
      obtain ⟨i, hb, hc, _⟩ := ht' a b c h
      obtain ⟨j, hb', hc', _⟩ := ht' a' b c h'
      have e := mul_left_cancel (hc.symm.trans hc')
      exact hs (mul_right_cancel (hb.symm.trans (by simpa only [e] using hb')))
    · intro a b c b' h h'
      obtain ⟨i, hb, hc⟩ := ht a b c h
      obtain ⟨j, hb', hc'⟩ := ht a b' c h'
      have e : s j ^ 2 = s i ^ 2 := mul_left_cancel (hc'.symm.trans hc)
      have ej := (hq i j j (by simpa only [pow_two] using e)).1
      exact Subtype.ext (hb.trans (by simpa only [ej] using hb'.symm))
    · intro a b c c' h h'
      obtain ⟨i, hb, hc⟩ := ht a b c h
      obtain ⟨j, hb', hc'⟩ := ht a b c' h'
      have e := mul_left_cancel (hb.symm.trans hb')
      exact Subtype.ext (hc.trans (by simpa only [e] using hc'.symm))
  letI : NoAccidental T := by
    constructor
    intro a a' b b' c c' h h' h''
    obtain ⟨i, _, hc, _⟩ := ht' a' b c h
    obtain ⟨j, hb', _, hsq⟩ := ht' a b' c h'
    obtain ⟨l, hb, _⟩ := ht a b c' h''
    have e : s l * s i = s j ^ 2 := by
      apply mul_left_cancel (a := s a)
      rw [← mul_assoc, ← hb, ← hc, hsq]
    have el := (hq j l i e).1
    exact Or.inr (Or.inl (Subtype.ext (hb.trans (by simpa only [el] using hb'.symm))))
  have hcard : T.card = k ^ 2 := by
    simp [T, Finset.card_image_of_injective _ hf, pow_two]
  have hfar : (graph T).FarFromTriangleFree ε := by
    apply farFromTriangleFree T
    simpa [hcard] using he
  have hbound := hfar.le_card_cliqueFinset
  rw [card_triangles, hcard] at hbound
  have hsizes : (k : ℝ) ≤ k + (A.card : ℝ) + (B.card : ℝ) := by
    have ha : (0 : ℝ) ≤ A.card := by positivity
    have hb : (0 : ℝ) ≤ B.card := by positivity
    linarith
  have hle : (k : ℝ) ^ 3 ≤ (k + (A.card : ℝ) + (B.card : ℝ)) ^ 3 := by
    gcongr
  have hn := (SimpleGraph.triangleRemovalBound_pos hε).le
  exact (mul_le_mul_of_nonneg_left hle hn).trans (by simpa [add_assoc] using hbound)

end OMA

-- Problem: Smallest group with large independent set
-- Upstream: formal-conjectures statements/mo-253180.lean:0 (declaration OMA.S_mo_253180.main)

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253180.main) := by
  classical
  rintro ⟨C, hC⟩
  let D : ℝ := 6 * max C 0 + 3
  have hD : 0 < D := by
    dsimp [D]
    have := le_max_right C 0
    linarith
  let ε : ℝ := (D^2)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  let δ := SimpleGraph.triangleRemovalBound ε
  have hδ : 0 < δ := SimpleGraph.triangleRemovalBound_pos hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ + 1)
  have hmp : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by exact_mod_cast (show (0 : ℕ) < m by exact_mod_cast hmp)
  have hmδ : 1 < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp (by linarith)
  let k := 3*m
  have hk : 2 ≤ k := by dsimp [k]; omega
  obtain ⟨G, hG, hF, s, hs, hg⟩ := hC k (by omega)
  letI : Group G := hG
  letI : Fintype G := hF
  let i : Fin k := ⟨0, by omega⟩
  let S := Finset.univ.image s
  let A := S ^ 2
  let B := S ^ 3
  have hA (a j : Fin k) : s a * s j ∈ A := by
    change s a * s j ∈ S ^ 2
    rw [pow_two]
    exact Finset.mul_mem_mul (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hB (a j : Fin k) : s a * s j ^ 2 ∈ B := by
    change s a * s j ^ 2 ∈ S ^ (1+2)
    rw [pow_add, pow_one]
    exact Finset.mul_mem_mul (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (pure_mem s j 2)
  have hab : A.card ≤ B.card := by
    have hsub : A.image (· * s i) ⊆ B := by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      change a * s i ∈ S ^ (2+1)
      rw [pow_add, pow_one]
      exact Finset.mul_mem_mul ha (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    simpa only [Finset.card_image_of_injective _ (fun _ _ e => mul_right_cancel e)] using
      Finset.card_le_card hsub
  have hgrowth : m * B.card ≤ Fintype.card G + m :=
    pow_card_growth S (pow_card_step hs i) m (le_refl k)
  have hn : (k : ℝ) + A.card + B.card ≤ D * k := numeric_bound C hm1 rfl hab hgrowth hg
  have he : ε * ((k : ℝ) + A.card + B.card)^2 ≤ (k : ℝ)^2 := by
    calc
      _ ≤ ε * (D * (k : ℝ))^2 := by gcongr
      _ = (k : ℝ)^2 := by
        dsimp [ε]
        rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hD)), one_mul]
  have htri := triangle_est s hs.1 (fun _ _ _ => square_strict hs hk) A B hA hB hε he
  have hkr : (k : ℝ) = 3*(m : ℝ) := by simp [k]
  have hkp : (0 : ℝ) < k := by rw [hkr]; positivity
  have hlt : 1 < δ * (k : ℝ) := by
    rw [hkr]
    nlinarith only [hmδ]
  have hc := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hkp)
  change δ * (k : ℝ)^3 ≤ (k : ℝ)^2 at htri
  nlinarith only [hc, htri]
