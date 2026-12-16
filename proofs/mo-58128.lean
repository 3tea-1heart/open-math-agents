import OMAStatements.S_mo_58128
open Finset SimpleGraph
open scoped Classical BigOperators
namespace Boxes
structure Certified {V Q : Type*} (p : V → Fin 4) (f : Q → Fin 4 → V) : Prop where
  labels : ∀ q i, p (f q i) = i
  rigid : ∀ a : Fin 4 → V, (∀ i, p (a i) = i) → (∀ i j, i ≠ j → ∃ q, f q i = a i ∧ f q j = a j) → ∃ q, f q = a
  paired : ∀ (i : Fin 3) q q', f q i.castSucc = f q' i.castSucc → f q ((i+1).castSucc) = f q' ((i+1).castSucc) → q=q'
def built {V Q : Type*} (p : V → Fin 4) (f : Q → Fin 4 → V) : SimpleGraph V where
  Adj u v := p u ≠ p v ∧ ∃ q, f q (p u) = u ∧ f q (p v) = v
  symm := ⟨by rintro u v ⟨hn,q,hu,hv⟩; exact ⟨hn.symm,q,hv,hu⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
section
variable {n : ℕ} {Q : Type*} [Fintype Q] {p : Fin n → Fin 4} {f : Q → Fin 4 → Fin n}
lemma certAdj (C : Certified p f) (q : Q) {i j : Fin 4} (h : i ≠ j) : (built p f).Adj (f q i) (f q j) := by
  change p _ ≠ p _ ∧ ∃ _, _
  simp only [C.labels]
  exact ⟨h,q,rfl,rfl⟩
lemma certClique (C : Certified p f) (q : Q) : univ.image (f q) ∈ (built p f).cliqueFinset 4 := by
  have inj : Function.Injective (f q) := Function.LeftInverse.injective (C.labels q)
  apply mem_cliqueFinset_iff.mpr
  constructor
  · rintro x hx y hy hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact certAdj C q (fun h ↦ hn (congrArg _ h))
  · simp [card_image_of_injective _ inj]
lemma certCover (C : Certified p f) (u v : Fin n) (h : (built p f).Adj u v) :
    ∃ s ∈ (built p f).cliqueFinset 4, u ∈ s ∧ v ∈ s := by
  obtain ⟨_,q,hu,hv⟩ := h
  exact ⟨_,certClique C q,mem_image.mpr ⟨_, mem_univ _, hu⟩,mem_image.mpr ⟨_,mem_univ _,hv⟩⟩
lemma certCount (C : Certified p f) : ((built p f).cliqueFinset 4).card ≤ Fintype.card Q := by
  let s' (q : Q) := univ.image (f q)
  have hsub : (built p f).cliqueFinset 4 ⊆ univ.image s' := by
    intro s hs
    obtain ⟨hc, hn⟩ := mem_cliqueFinset_iff.mp hs
    let g (v : s) := p v
    have hi : Function.Injective g := by
      intro u v h; by_contra ne
      exact (hc u.prop v.prop (Subtype.coe_injective.ne ne)).1 h
    have hb : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,by simpa using hn⟩
    let e := Equiv.ofBijective g hb
    let a (i : Fin 4) : Fin n := (e.symm i).val
    have hl (i) : p (a i) = i := e.apply_symm_apply i
    have hj (i j : Fin 4) (ne : i ≠ j) : ∃ q, f q i = a i ∧ f q j = a j := by
      have hh := hc (e.symm i).prop (e.symm j).prop (fun z ↦ ne (e.symm.injective (Subtype.ext z)))
      change (built p f).Adj (a i) (a j) at hh
      simpa [hl] using hh.2
    obtain ⟨q,hq⟩ := C.rigid a hl hj
    refine mem_image.mpr ⟨q,mem_univ _, ?_⟩
    ext v
    simp only [s',hq,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩; exact (e.symm i).prop
    · intro h; exact ⟨e ⟨v,h⟩,by simp [a]⟩
  exact (card_le_card hsub).trans (by simpa using (card_image_le (s := (univ : Finset Q)) (f := s')))
lemma certEdges (C : Certified p f) : 3 * Fintype.card Q ≤ (built p f).edgeFinset.card := by
  let g (v : Fin 3 × Q) : Sym2 (Fin n) := s(f v.2 v.1.castSucc, f v.2 ((v.1+1).castSucc))
  have hne (i : Fin 3) : i.castSucc ≠ (i+1).castSucc := by fin_cases i <;> decide
  have edges (v : Fin 3 × Q) : g v ∈ (built p f).edgeFinset := by exact mem_edgeFinset.mpr (certAdj C _ (hne _))
  have inj : Function.Injective g := by
    rintro ⟨i,q⟩ ⟨j,r⟩ he
    change s(f q i.castSucc, f q (i+1).castSucc) = s(f r j.castSucc, f r (j+1).castSucc) at he
    rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩ | ⟨h1,h2⟩
    all_goals
      have h3 := congrArg p h1
      have h4 := congrArg p h2
      simp only [C.labels] at h3 h4
    · have hij : i=j := Fin.castSucc_injective _ h3
      subst j; rw [C.paired i q r h1 h2]
    · exfalso; fin_cases i <;> fin_cases j <;> contradiction
  have hh : (univ.image g).card ≤ (built p f).edgeFinset.card := card_le_card (image_subset_iff.mpr (fun v _ ↦ edges v))
  simpa [card_image_of_injective _ inj] using hh
end
variable {V Q : Type*} [Fintype V] [Fintype Q] {p : V → Fin 4} {f : Q → Fin 4 → V}
lemma certifyFin (C : Certified p f) (e : V ≃ Fin (Fintype.card V)) : Certified (p ∘ e.symm) (fun q ↦ e ∘ f q) where
  labels q i := by simp [C.labels]
  paired i q r h1 h2 := C.paired i q r (e.injective h1) (e.injective h2)
  rigid a hl h := by
    obtain ⟨q,hq⟩ := C.rigid (e.symm ∘ a) hl (by
      intro i j hij
      obtain ⟨q,hi,hj⟩ := h i j hij
      exact ⟨q,e.eq_symm_apply.mpr hi,e.eq_symm_apply.mpr hj⟩)
    exact ⟨q, funext fun i ↦ e.eq_symm_apply.mp (congrFun hq i)⟩
lemma transfer {a b c : ℕ} (h : 3*c ≤ a) (h' : b ≤ c) : 2*(c:ℝ) ≤ (a:ℝ)-b := by
  rw [le_sub_iff_add_le]; exact_mod_cast (by omega : 2*c+b ≤ a)
lemma graphOfCert (C : Certified p f) : ∃ G : SimpleGraph (Fin (Fintype.card V)), (∀ u v, G.Adj u v → ∃ s ∈ G.cliqueFinset 4, u∈s ∧ v∈s) ∧ 2*(Fintype.card Q:ℝ) ≤ (G.edgeFinset.card:ℝ) - (G.cliqueFinset 4).card := by
  let e := Fintype.equivFin V
  have H := certifyFin C e
  exact ⟨built (p ∘ e.symm) (fun q ↦ e ∘ f q), certCover H, transfer (certEdges H) (certCount H)⟩
structure Schedule (X T I : Type*) where
  port : T → X ≃ X
  time : X → X → T
  unique : ∀ t x, time x (port t x) = t
  live : T → X → Prop
  tag : T → X → I
  isolated : ∀ t x y, live t x → live t y → tag t x = tag t y → live (time x (port t y)) x → x = y
namespace Schedule
variable {X T I : Type*} (S : Schedule X T I)
abbrev Vert (X T I : Type*) := (Fin 3 × X × X) ⊕ (T × (Fin 3 → I))
def part : Vert X T I → Fin 4 := Sum.elim (fun v ↦ v.1.castSucc) (fun _ ↦ 3)
abbrev Quads := Σ t, Fin 3 → {x : X // S.live t x}
def vertex (q : S.Quads) : Fin 4 → Vert X T I := Fin.lastCases (Sum.inr (q.1, fun j ↦ S.tag q.1 (q.2 j)))
  (fun i : Fin 3 ↦ Sum.inl (i,S.port q.1 (q.2 i), (q.2 (i+1)).val))
lemma vFirst (q : S.Quads) (i : Fin 3) : S.vertex q i.castSucc = Sum.inl (i,S.port q.1 (q.2 i),(q.2 (i+1)).val) := by simp [vertex]
lemma vLast (q : S.Quads) : S.vertex q 3 = Sum.inr (q.1, fun j ↦ S.tag q.1 (q.2 j)) := by change S.vertex q (Fin.last 3) = _; simp only [vertex,Fin.lastCases_last]
lemma equalPair (i : Fin 3) {q r : S.Quads} (ha : S.vertex q i.castSucc = S.vertex r i.castSucc)
    (hb : S.vertex q (i+1).castSucc = S.vertex r (i+1).castSucc) : q=r := by
  rcases q with ⟨t,q⟩; rcases r with ⟨u,r⟩
  simp only [vFirst,Sum.inl.injEq,Prod.mk.injEq,true_and] at ha hb
  have ht := congrArg (S.time (q (i+1))) hb.1
  rw [← ha.2,S.unique,S.unique] at ht
  subst u
  congr 1; funext j; apply Subtype.ext
  have hj : j=i ∨ j=i+1 ∨ j=i+1+1 := by fin_cases i <;> fin_cases j <;> decide
  rcases hj with rfl|rfl|rfl
  · exact (S.port t).injective ha.1
  · exact ha.2
  · exact hb.2
lemma cert : Certified part S.vertex where
  labels q := Fin.lastCases (by rw [show Fin.last 3 = 3 from rfl,vLast]; rfl) (fun j ↦ by rw [vFirst]; rfl)
  paired i _ _ := S.equalPair i
  rigid a hl h := by
    choose q hqi hqj using h
    let w := q 0 3 (by decide)
    let shell (i : Fin 3) := q i.castSucc 3 (by exact Fin.castSucc_ne_last _)
    have hw (i : Fin 3) : S.vertex (shell i) 3 = S.vertex w 3 := (hqj _ _ _).trans (hqj _ _ _).symm
    have hL (i : Fin 3) : S.vertex (shell i) i.castSucc = a i.castSucc := hqi _ _ _
    have hw' (i : Fin 3) : (shell i).1 = w.1 ∧ ∀ j, S.tag (shell i).1 ((shell i).2 j) = S.tag w.1 (w.2 j) := by
      have hh := hw i
      simp only [vLast,Sum.inr.injEq,Prod.mk.injEq] at hh
      exact ⟨hh.1, congrFun hh.2⟩
    let v (i : Fin 3) : {x : X // S.live w.1 x} := ⟨(shell i).2 i,(hw' i).1 ▸ ((shell i).2 i).prop⟩
    let b : S.Quads := ⟨w.1,v⟩
    have tags (i : Fin 3) : S.tag w.1 (v i) = S.tag w.1 (w.2 i) := by simpa [v, (hw' i).1] using (hw' i).2 i
    refine ⟨b,funext (Fin.lastCases ?_ ?_)⟩
    · change S.vertex b 3 = a 3
      rw [← hqj 0 3 (by decide),vLast,vLast]
      exact congrArg Sum.inr (Prod.ext rfl (funext tags))
    · intro i
      let j := i+1
      have hij : i.castSucc ≠ j.castSucc := by dsimp [j]; fin_cases i <;> decide
      let b' := q i.castSucc j.castSucc hij
      have A : S.vertex b' i.castSucc = S.vertex (shell i) i.castSucc := (hqi _ _ _).trans (hL _).symm
      have B : S.vertex b' j.castSucc = S.vertex (shell j) j.castSucc := (hqj _ _ _).trans (hL _).symm
      simp only [vFirst,Sum.inl.injEq,Prod.mk.injEq,true_and] at A B
      have H : S.live (S.time ((shell i).2 j) (S.port (shell j).1 ((shell j).2 j))) ((shell i).2 j) := by
        rw [← B.1, ← (show ((b'.2 j).val) = ((shell i).2 j).val from A.2), S.unique]
        exact (b'.2 j).prop
      have matchEq : ((shell i).2 j).val = (v j).val := by
        apply S.isolated w.1
        · rw [← (hw' i).1]; exact ((shell i).2 j).prop
        · exact (v j).prop
        · rw [tags]; simpa only [(hw' i).1] using (hw' i).2 j
        · simpa only [v,(hw' j).1] using H
      rw [← hL i,vFirst,vFirst]
      exact congrArg Sum.inl (Prod.ext rfl (Prod.ext (by simp [b,v,(hw' i).1]) matchEq.symm))
lemma counts {X I : Type*} [Fintype X] [Fintype I] (S : Schedule X X I) (m : ℕ) (hm : ∀ t, Fintype.card {x//S.live t x}=m) : Fintype.card S.Quads = Fintype.card X * m^3 := by simp [Quads,Fintype.card_sigma,hm]
lemma vCount {X I : Type*} [Fintype X] [Fintype I] : Fintype.card (Vert X X I) = 3*Fintype.card X^2 + Fintype.card X * Fintype.card I ^ 3 := by simp [Vert,pow_two]
end Schedule
abbrev D := ZMod 257
abbrev X (n : ℕ) := Fin n → D
def energy (a : D) : ℚ := (a.val : ℚ)^2
def mu : ℚ := 𝔼 a : D, energy a
def dx (a : D) : ℚ := energy a - mu
def ex (n : ℕ) (x : X n) : ℚ := ∑ i, dx (x i)
def good {d} (x : X d) := |ex d x| ≤ (d : ℚ)/800
lemma centered : (𝔼 a : D, dx a) = 0 := by simp [dx, expect_sub_distrib, expect_const univ_nonempty, mu]
lemma moments (n : ℕ) : (𝔼 x : X n, ex n x) = 0 ∧ (𝔼 x : X n, (ex n x)^2) = n * 𝔼 a : D, (dx a)^2 := by
  induction n with
  | zero => simp [ex]
  | succ n ih =>
    let e : X (n+1) ≃ D × X n := (Fin.consEquiv (fun _ : Fin (n+1) ↦ D)).symm
    have split (f : X (n+1) → ℚ) : (𝔼 x, f x) = 𝔼 a : D, 𝔼 x : X n, f (Fin.cons a x) := by
      rw [← expect_product' (univ : Finset D) (univ : Finset (X n))]
      apply expect_equiv e <;> simp [e]
    have h (a : D) (x : X n) : ex (n+1) (Fin.cons a x) = dx a + ex n x := by simp [ex, Fin.sum_univ_succ]
    constructor
    · rw [split]; simp [h,expect_add_distrib,expect_const univ_nonempty,ih.1,centered]
    · rw [split]; simp only [h,add_sq,expect_add_distrib, ← mul_expect,expect_const univ_nonempty,ih.1,ih.2,mul_zero, add_zero, Nat.cast_succ]; ring
lemma shellFraction (n : ℕ) (hn : 0 < n) (B : ℚ) (hb : (𝔼 a : D, (dx a)^2) ≤ B) (hbig : 64000000*B ≤ n) :
    99*(Fintype.card (X n)) ≤ 100*(univ.filter (fun x : X n ↦ good x)).card := by
  let goodS := univ.filter (fun x : X n ↦ good x)
  let bad := univ \ goodS
  have hs : (bad.card : ℚ) * (n/800 : ℚ)^2 ≤ ∑ x : X n, (ex n x)^2 := by
    calc
      _ = ∑ x ∈ bad, (n/800 : ℚ)^2 := by simp
      _ ≤ ∑ x ∈ bad, (ex n x)^2 := by
        apply sum_le_sum; intro x hx
        have hh : (n:ℚ)/800 < |ex n x| := lt_of_not_ge (fun hg ↦ (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,hg⟩))
        simpa using (sq_le_sq₀ (by positivity) (abs_nonneg (ex n x))).mpr hh.le
      _ ≤ _ := sum_le_univ_sum_of_nonneg (fun i ↦ sq_nonneg _)
  have he := Fintype.card_mul_expect (fun x : X n ↦ (ex n x)^2)
  rw [(moments n).2] at he
  rw [← he] at hs
  have hh : (bad.card : ℚ) * n ≤ (Fintype.card (X n) : ℚ) * (640000 * B) := by
    apply le_of_mul_le_mul_right (a := (n:ℚ)) _ (by exact_mod_cast hn)
    have ht := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (Fintype.card (X n):ℚ)*n)
    linarith
  have hh' : 100*(bad.card : ℚ) ≤ Fintype.card (X n) := by
    apply le_of_mul_le_mul_right (a := (n:ℚ)) _ (by exact_mod_cast hn)
    nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hbig) (by positivity : (0:ℚ) ≤ Fintype.card (X n))]
  have hcount : bad.card + goodS.card = Fintype.card (X n) := by
    rw [← card_univ]; exact card_sdiff_add_card_eq_card (subset_univ goodS)
  exact_mod_cast (by linarith [show (bad.card:ℚ)+goodS.card = Fintype.card (X n) by exact_mod_cast hcount] : 99*(Fintype.card (X n):ℚ) ≤ 100*(goodS.card : ℚ))
lemma digit {a b c : D} (h : c+c=a+b) (hp : a.val%2=b.val%2) : 2*(c.val:ℤ)=a.val+b.val := by
  have e := congrArg ZMod.val h
  simp only [ZMod.val_add] at e
  have := a.val_lt; have := b.val_lt; have := c.val_lt
  omega
lemma mid {s : ℕ} {a b c : X (100*s)} (ha : good a) (hb : good b) (hc : good c) (he : c+c=a+b) (hp : ∀ i, (a i).val%2=(b i).val%2) : hammingDist a b ≤ s := by
  have L (i) : 2*((c i).val:ℚ)=(a i).val+(b i).val := by exact_mod_cast digit (congrFun he i) (hp i)
  have l : ∑ i, ((((a i).val : ℚ) - (b i).val)^2 + 4*dx (c i)) = ∑ i, (2*dx (a i) + 2*dx (b i)) := by
    apply sum_congr rfl; intro i _; dsimp [dx,energy]; nlinarith [congrArg (·^2) (L i)]
  simp only [sum_add_distrib, ← mul_sum] at l
  have h' : (hammingDist a b : ℚ) ≤ ∑ i, (((a i).val : ℚ)-(b i).val)^2 := by
    simp only [hammingDist, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    apply sum_le_sum; intro i _; split_ifs with h
    · have hn : (a i).val ≠ (b i).val := fun q ↦ h (ZMod.val_injective _ q)
      rcases lt_or_gt_of_ne hn with h|h
      · have hh : ((a i).val : ℚ) + 1 ≤ (b i).val := by exact_mod_cast h
        nlinarith [mul_self_le_mul_self (by norm_num : (0:ℚ) ≤ 1) (show 1 ≤ ((b i).val : ℚ) - (a i).val by linarith)]
      · have hh : ((b i).val : ℚ) + 1 ≤ (a i).val := by exact_mod_cast h
        nlinarith [mul_self_le_mul_self (by norm_num : (0:ℚ) ≤ 1) (show 1 ≤ ((a i).val : ℚ) - (b i).val by linarith)]
    · exact sq_nonneg _
  have h1 := (abs_le.mp ha).2; have h2 := (abs_le.mp hb).2; have h3 := (abs_le.mp hc).1
  simp only [Nat.cast_mul,Nat.cast_ofNat,ex] at h1 h2 h3
  exact_mod_cast (by linarith : (hammingDist a b : ℚ) ≤ s)
lemma ball {n m : ℕ} (x : X n) : (univ.filter (fun y : X n ↦ hammingDist x y ≤ m)).card ≤ 2^n*257^m := by
  classical
  let f (y : X n) := univ.filter (fun i ↦ x i ≠ y i)
  let U := univ.filter (fun y : X n ↦ hammingDist x y ≤ m)
  have hb (s : Finset (Fin n)) : (U.filter (fun y ↦ f y = s)).card ≤ 257 ^ m := by
    by_cases hs : s.card ≤ m
    · let Y := U.filter (fun y ↦ f y = s)
      let g (y : Y) (i : s) := y.val i
      have inj : Function.Injective g := by
        intro y z he; apply Subtype.ext; funext i
        by_cases hi : i ∈ s
        · exact congrFun he ⟨i,hi⟩
        · have aux (v : Y) : x i = v.val i := by
            have hh := (mem_filter.mp v.prop).2
            by_contra h
            exact hi (hh ▸ (mem_filter.mpr ⟨mem_univ _,h⟩ : i ∈ f v.val))
          exact (aux y).symm.trans (aux z)
      have hh := Fintype.card_le_of_injective g inj
      simp only [Fintype.card_coe, Fintype.card_fun, ZMod.card] at hh
      exact hh.trans (Nat.pow_le_pow_right (by decide) hs)
    · have : U.filter (fun y ↦ f y = s) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro y hy
        obtain ⟨hu,hfs⟩ := mem_filter.mp hy
        exact hs (hfs ▸ (mem_filter.mp hu).2 : s.card ≤ m)
      simp [this]
  calc
    _ = ∑ s : Finset (Fin n), (U.filter (fun y ↦ f y = s)).card := card_eq_sum_card_fiberwise (by simp)
    _ ≤ ∑ _s : Finset (Fin n), 257^m := sum_le_sum (fun s _ ↦ hb s)
    _ = _ := by simp
lemma colorAux {A : Type*} [Fintype A] (R : A → A → Prop) [DecidableRel R] (hs : ∀ u v, R u v → R v u)
    (k : ℕ) (hk : ∀ v, (univ.filter (R v)).card ≤ k) :
    ∃ f : A → Fin (k+1), ∀ u v, u ≠ v → R u v → f u ≠ f v := by
  classical
  have step (s : Finset A) : ∃ f : A → Fin (k+1), ∀ u ∈ s, ∀ v ∈ s, u ≠ v → R u v → f u ≠ f v := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ 0, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨g,hg⟩ := ih
      let seen := (s.filter (R a)).image g
      have hh : seen.card ≤ k := (card_image_le.trans (card_le_card (filter_subset_filter _ (subset_univ s)))).trans (hk a)
      obtain ⟨c,hc⟩ : ∃ c : Fin (k+1), c ∉ seen := by
        by_contra! h
        have he : seen = univ := eq_univ_of_forall h
        simp [he] at hh
      let f := Function.update g a c
      have hc' {b} (hb : b ∈ s) (hab : R a b) : c ≠ g b := by
        intro he; exact hc (mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hab⟩,he.symm⟩)
      refine ⟨f, ?_⟩
      intro u hu v hv hd hr
      by_cases h1 : u=a
      · subst u; have hv' := (mem_insert.mp hv).resolve_left hd.symm
        simpa [f,hd.symm] using hc' hv' hr
      · have hu' := (mem_insert.mp hu).resolve_left h1
        by_cases h2 : v=a
        · subst v; simpa [f,h1] using (hc' hu' (hs _ _ hr)).symm
        · have hv' := (mem_insert.mp hv).resolve_left h2
          simpa [f,h1,h2] using hg u hu' v hv' hd hr
  obtain ⟨f,h⟩ := step univ
  exact ⟨f, fun u v ↦ h u (mem_univ _) v (mem_univ _)⟩
def pos {n : ℕ} (t : X n) : X n ≃ X n where
  toFun x := x+x-t
  invFun u i := 129 * (u i + t i)
  left_inv x := by funext i; change 129*(x i+x i-t i+t i) = x i; rw [sub_add_cancel,←two_mul,←mul_assoc,show (129: D)*2=1 by decide,one_mul]
  right_inv x := by funext i; change 129*(x i+t i) + 129*(x i+t i)-t i = x i; rw [←two_mul,←mul_assoc,show (2:D)*129=1 by decide,one_mul,add_sub_cancel_right]
def reflAt {n : ℕ} (t : X n) : X n ≃ X n where
  toFun x := t-x
  invFun x := t-x
  left_inv _ := sub_sub_cancel _ _
  right_inv _ := sub_sub_cancel _ _
abbrev Color (s : ℕ) := Fin (2^(100*s)*257^s+1)
abbrev Tag (s : ℕ) := (Fin (100*s) → Fin 2) × Color s
def init {s : ℕ} (t x : X (100*s)) (i : Fin (100*s)) : Fin 2 := ⟨((pos t x) i).val % 2,Nat.mod_lt _ (by decide)⟩
def design {s : ℕ} (col : X (100*s) → Color s) (sep : ∀ x y, x ≠ y → hammingDist x y ≤ s → col x ≠ col y) : Schedule (X (100*s)) (X (100*s)) (Tag s) where
  port := reflAt
  time := (· + ·)
  unique t x := by change x + (t-x) = t; abel
  live t x := good (pos t x)
  tag t x := (init t x, col (pos t x))
  isolated t x y ha hb ht hc := by
    apply (pos t).injective; by_contra ne
    apply sep _ _ ne _ (Prod.mk.inj ht).2
    apply mid ha hb hc
    · change (x+x-(x+(t-y)))+(x+x-(x+(t-y))) = (x+x-t)+(y+y-t); abel
    · exact fun i ↦ congrArg Fin.val (congrFun (Prod.mk.inj ht).1 i)
lemma liveCount {s} (col : X (100*s) → Color s) (sep) (t : X (100*s)) :
    Fintype.card {x // (design col sep).live t x} = (univ.filter (fun x : X (100*s) ↦ good x)).card := by
  let e := (pos t).subtypeEquiv (p := fun x ↦ (design col sep).live t x) (q := good) (fun _ ↦ Iff.rfl)
  exact (Fintype.card_congr e).trans (Fintype.card_subtype good)
lemma tagBound {s : ℕ} (hs : 0<s) : 10 * Fintype.card (Tag s)^3 ≤ Fintype.card (X (100*s)) := by
  simp only [Tag,Color,X,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  have ht : 2^(100*s)*257^s+1 ≤ (2:ℕ)*(2^(100*s)*257^s) := by
    have h : 0 < (2:ℕ)^(100*s)*257^s := by positivity
    omega
  let A : ℕ := 2^100*2^100*257
  calc
    _ ≤ 10 * (2^(100*s)*(2*(2^(100*s)*257^s)))^3 := by gcongr
    _ = 80 * ((A^3)^s) := by
      rw [show 2^(100*s)*(2*(2^(100*s)*257^s)) = 2*A^s by simp only [A,pow_mul,mul_pow]; ring, mul_pow, ← pow_mul, mul_comm s 3,pow_mul]; ring
    _ ≤ (80 * A^3)^s := by rw [mul_pow 80 (A^3) s]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow hs.ne' _)
    _ ≤ (257^100)^s := Nat.pow_le_pow_left (by norm_num [A]) _
    _ = _ := (pow_mul _ _ _).symm
lemma numerical {m k n q : ℕ} (hk : 0<k) (hm : 99*k ≤ 100*m) (hn : 10*n ≤ 31*k^2) (hq : q=k*m^3) :
     (3/16 + 1/100)*(n:ℝ)^2 < 2*q := by
  have h1 : (99/100:ℝ)*k ≤ m := by
    have : 99*(k:ℝ) ≤ 100*m := by exact_mod_cast hm
    linarith
  have h2 : (n:ℝ) ≤ 31/10*(k:ℝ)^2 := by
    have : 10*(n:ℝ) ≤ 31*(k:ℝ)^2 := by exact_mod_cast hn
    linarith
  have h3 : (3/16+1/100)*(n:ℝ)^2 ≤ (3/16+1/100)*(31/10*(k:ℝ)^2)^2 := by gcongr
  have h4 : 2*(k:ℝ)* (99/100*k)^3 ≤ 2*k*(m:ℝ)^3 := by gcongr
  have h5 : (0:ℝ)< (k:ℝ)^4 := by positivity
  rw [hq]; push_cast; linarith only [h3,h4,h5]
lemma sizes {k b n N s : ℕ} (hk : k = 257^(100*s)) (hs : N<s) (hn : n=3*k^2+k*b^3) (hb : 10*b^3 ≤ k) : N≤n ∧ 10*n ≤ 31*k^2 := by
  have hl : 100*s < k := by rw [hk]; exact Nat.lt_pow_self (by decide)
  constructor
  · have := Nat.le_self_pow (by decide : 2≠0) k; omega
  · nlinarith [Nat.mul_le_mul_left k hb]
end Boxes
open Boxes in
set_option maxHeartbeats 3000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_58128.main) := by
  intro H
  obtain ⟨N,hN⟩ := H (1/100) (by norm_num)
  let B : ℚ := 𝔼 a : D, (dx a)^2
  obtain ⟨L,hL⟩ := exists_nat_gt (64000000*B)
  let s := N+L+1
  have hs : N<s := by dsimp [s]; omega
  have hsp : 0<s := by omega
  have hbig : 64000000*B ≤ (100*s : ℕ) := hL.le.trans (by exact_mod_cast (by dsimp [s]; omega : L ≤ 100*s))
  obtain ⟨col,hcol⟩ := colorAux (fun x y : X (100*s) ↦ hammingDist x y ≤ s) (fun x y h ↦ by rwa [hammingDist_comm]) _ (fun x ↦ ball x)
  let S := design col hcol
  let M := (univ.filter (fun x : X (100*s) ↦ good x)).card
  let K := Fintype.card (X (100*s))
  let V := Schedule.Vert (X (100*s)) (X (100*s)) (Tag s)
  let n := Fintype.card V
  have hk : K=257^(100*s) := by simp [K]
  have hn : n=3*K^2 + K*Fintype.card (Tag s)^3 := Schedule.vCount
  have hq : Fintype.card S.Quads = K*M^3 := S.counts M (liveCount col hcol)
  have hM : 99*K ≤ 100*M := shellFraction _ (Nat.mul_pos (by decide) hsp) B le_rfl hbig
  obtain ⟨hnN,hnK⟩ := sizes hk hs hn (tagBound hsp)
  have hnum := numerical (show 0<K by rw [hk]; positivity) hM hnK hq
  obtain ⟨G,hcov,hlo⟩ := graphOfCert S.cert
  exact (hnum.trans_le hlo).not_ge (hN n hnN G hcov)
