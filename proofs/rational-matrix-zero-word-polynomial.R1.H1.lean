import OMAReductions.R_rational_matrix_zero_word_polynomial_R1
-- Credit: @nobody519

namespace OMA.ZeroWords

open OMA.S_rational_matrix_zero_word_polynomial

private lemma improve {X : Type} (cost score : X → ℕ) (n b : ℕ)
    (start : X) (hs : cost start = 0) (bound : ∀ x, score x ≤ n)
    (done : X → Prop)
    (step : ∀ x, ¬ done x → ∃ y, cost y ≤ cost x + b ∧ score x < score y) :
    ∃ x, cost x ≤ n * b ∧ done x := by
  have aux : ∀ k : ℕ, ∀ x, n ≤ score x + k →
      ∃ y, cost y ≤ cost x + k * b ∧ done y := by
    intro k
    induction k with
    | zero =>
      intro x hx
      refine ⟨x, by simp, ?_⟩
      by_contra hn
      obtain ⟨y, _, hy⟩ := step x hn
      have := bound y
      omega
    | succ k ih =>
      intro x hx
      by_cases h : done x
      · exact ⟨x, Nat.le_add_right _ _, h⟩
      obtain ⟨y, hy, hxy⟩ := step x h
      obtain ⟨z, hz, hd⟩ := ih y (by omega)
      refine ⟨z, ?_, hd⟩
      rw [Nat.succ_mul]
      omega
  simpa only [hs, zero_add] using aux n start (by omega)

private lemma plateau (f : ℕ → ℕ) (n : ℕ) (hf : ∀ i, f i ≤ n) :
    ∃ i ≤ n, f (i+1) ≤ f i := by
  apply improve id f n 1 0 rfl hf (fun i => f (i+1) ≤ f i) _ |>.imp
  · intro i hi
    simpa using hi
  · intro i h
    exact ⟨i+1, le_rfl, lt_of_not_ge h⟩

-- A labelled relation, with concatenation in reading order.
private structure Paths (α ι : Type) where
  edge : List α → ι → ι → Prop
  nil : ∀ i j, edge [] i j ↔ i = j
  app : ∀ u v i j, edge (u ++ v) i j ↔ ∃ k, edge u i k ∧ edge v k j

namespace Paths

variable {α ι : Type} (T : Paths α ι)

private def rev : Paths α ι where
  edge w i j := T.edge w.reverse j i
  nil i j := (T.nil j i).trans eq_comm
  app u v i j := by
    rw [List.reverse_append, T.app]
    exact exists_congr fun _ => and_comm

private def pair : Paths α (ι × ι) where
  edge w i j := T.edge w i.1 j.1 ∧ T.edge w i.2 j.2
  nil i j := by simp only [T.nil, Prod.ext_iff]
  app u v i j := by
    rw [T.app, T.app]
    constructor
    · rintro ⟨⟨k, a, b⟩, l, c, e⟩
      exact ⟨(k,l), ⟨a,c⟩, b,e⟩
    · rintro ⟨⟨k,l⟩, ⟨a,c⟩, b,e⟩
      exact ⟨⟨k,a,b⟩, l,c,e⟩

private def Conn := ∀ i j, ∃ w, T.edge w i j

private lemma rev_conn (h : T.Conn) : T.rev.Conn := by
  intro i j
  obtain ⟨w, hw⟩ := h j i
  exact ⟨w.reverse, by simpa [rev] using hw⟩

private def Fork (i j : ι) := ∃ k w, T.edge w k i ∧ T.edge w k j

private lemma fork_extend {i j q r : ι} {w : List α} (h : T.Fork i j)
    (a : T.edge w i q) (b : T.edge w j r) : T.Fork q r := by
  obtain ⟨k, u, hi, hj⟩ := h
  exact ⟨k, u ++ w, (T.app ..).mpr ⟨i, hi, a⟩, (T.app ..).mpr ⟨j, hj, b⟩⟩

variable [Fintype ι] {d : ℕ}

private lemma short (i j : ι) (h : ∃ w, T.edge w i j) :
    ∃ w, w.length ≤ Fintype.card ι ∧ T.edge w i j := by
  classical
  let S (n : ℕ) := Finset.univ.filter fun k => ∃ w, w.length ≤ n ∧ T.edge w k j
  have mem (n : ℕ) (k : ι) : k ∈ S n ↔ ∃ w, w.length ≤ n ∧ T.edge w k j := by simp [S]
  obtain ⟨n, hn, he⟩ := plateau (fun n => (S n).card) (Fintype.card ι)
    (fun _ => Finset.card_le_univ _)
  have eq : S n = S (n+1) := by
    apply Finset.eq_of_subset_of_card_le _ he
    intro k hk
    obtain ⟨w, hw, ha⟩ := (mem n k).mp hk
    exact (mem _ _).mpr ⟨w, by omega, ha⟩
  obtain ⟨w, hw⟩ := h
  have hi : i ∈ S n := by
    induction w generalizing i with
    | nil => exact (mem _ _).mpr ⟨[], Nat.zero_le _, hw⟩
    | cons a w ih =>
      obtain ⟨k, ha, hk⟩ := (T.app [a] w i j).mp hw
      obtain ⟨v, hv, hvk⟩ := (mem _ _).mp (ih k hk)
      rw [eq]
      exact (mem _ _).mpr ⟨[a] ++ v, by simp [hv], (T.app ..).mpr ⟨k, ha, hvk⟩⟩
  obtain ⟨u, hu, ht⟩ := (mem _ _).mp hi
  exact ⟨u, hu.trans hn, ht⟩

private lemma branch (hc : T.Conn) (hd : Fintype.card ι ≤ d) {q r : ι} (h : T.Fork q r) :
    ∃ w, w.length ≤ d^2 ∧ T.edge w q q ∧ T.edge w q r := by
  obtain ⟨k, u, a, b⟩ := h
  obtain ⟨v, hv⟩ := hc q k
  obtain ⟨w, hw, he⟩ := T.pair.short (q,q) (q,r)
    ⟨v ++ u, (T.app ..).mpr ⟨k,hv,a⟩, (T.app ..).mpr ⟨k,hv,b⟩⟩
  rw [Fintype.card_prod] at hw
  exact ⟨w, hw.trans (by rw [sq]; exact Nat.mul_le_mul hd hd), he⟩

-- Grow one row until it contains the images of all its fork partners.
private lemma grow (hc : T.Conn) (hd : Fintype.card ι ≤ d) (q : ι) :
    ∃ w, w.length ≤ d^3 ∧ ∀ r, T.Fork q r → ∀ j, T.edge w r j → T.edge w q j := by
  classical
  let S (w : List α) := Finset.univ.filter (T.edge w q)
  rw [show d^3 = d * d^2 by ring]
  apply improve List.length (fun w => (S w).card) d (d^2) [] rfl
    (fun _ => (Finset.card_le_univ _).trans hd)
  intro w hn
  push Not at hn
  obtain ⟨r, hr, j, hj, hnj⟩ := hn
  obtain ⟨u, hu, a, b⟩ := T.branch hc hd hr
  refine ⟨u ++ w, by rw [List.length_append]; omega, Finset.card_lt_card ⟨?_, ?_⟩⟩
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (T.app ..).mpr
      ⟨q, a, (Finset.mem_filter.mp hk).2⟩⟩
  · intro h
    exact hnj (Finset.mem_filter.mp (h (Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, (T.app ..).mpr ⟨r, b, hj⟩⟩))).2


private def Good (w : List α) (p : ι × ι) :=
  T.Fork p.1 p.2 → (∃ q, T.edge w p.1 q) → ∀ j, T.edge w p.2 j → T.edge w p.1 j

omit [Fintype ι] in
private lemma persist {w : List α} {p : ι × ι} (h : T.Good w p) (u : List α) :
    T.Good (w ++ u) p := by
  rintro hf ⟨q, hq⟩ j hj
  obtain ⟨k, hk, _⟩ := (T.app ..).mp hq
  obtain ⟨r, hr, ha⟩ := (T.app ..).mp hj
  exact (T.app ..).mpr ⟨r, h hf ⟨k,hk⟩ r hr, ha⟩

private lemma separate (hc : T.Conn) (hd : Fintype.card ι ≤ d) :
    ∃ w, w.length ≤ d^5 ∧ ∀ i j, T.Fork i j → (∃ q, T.edge w i q) →
      ∀ k, T.edge w j k → T.edge w i k := by
  classical
  let G (w : List α) := Finset.univ.filter (T.Good w)
  have bd (w : List α) : (G w).card ≤ d^2 := by
    apply (Finset.card_le_univ _).trans
    rw [Fintype.card_prod, sq]
    exact Nat.mul_le_mul hd hd
  rw [show d^5 = d^2 * d^3 by ring]
  apply improve List.length (fun w => (G w).card) (d^2) (d^3) [] rfl bd
  intro w hn
  push Not at hn
  obtain ⟨i, j, hf, ⟨q, hq⟩, k, hk, hnk⟩ := hn
  obtain ⟨u, hu, hg⟩ := T.grow hc hd q
  refine ⟨w ++ u, by simpa using Nat.add_le_add_left hu w.length,
    Finset.card_lt_card ⟨?_, ?_⟩⟩
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.persist (Finset.mem_filter.mp hp).2 u⟩
  · have h : T.Good (w ++ u) (i,j) := by
      intro _ _ l hl
      obtain ⟨r, hr, ha⟩ := (T.app ..).mp hl
      exact (T.app ..).mpr ⟨q, hq, hg r (T.fork_extend hf hq hr) l ha⟩
    intro sub
    have hb : T.Good w (i,j) :=
      (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).2
    exact hnk (hb hf ⟨q,hq⟩ k hk)

end Paths

variable {d m : ℕ}

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

private def P (A : Fin m → M d) (w : List (Fin m)) : Mat d :=
  (w.map (fun a => Matrix.of (A a))).prod

private lemma fold_sum : ∀ {n : ℕ} (f : Fin n → ℚ) (s : ℚ),
    Fin.foldl n (fun x k => x + f k) s = s + ∑ k, f k
  | 0, _, _ => by simp
  | n + 1, f, s => by
    rw [Fin.foldl_succ, fold_sum (fun k => f k.succ) (s + f 0), Fin.sum_univ_succ]
    ring

variable (A : Fin m → M d)

private lemma bridge (w : List (Fin m)) : Matrix.of (word A w) = P A w := by
  have h (u : List (Fin m)) (B : M d) :
      Matrix.of (u.foldl (fun C a => mul C (A a)) B) = Matrix.of B * P A u := by
    induction u generalizing B with
    | nil => simp [P]
    | cons a u ih =>
      have hm : Matrix.of (mul B (A a)) = Matrix.of B * Matrix.of (A a) := by
        ext i j
        simp only [Matrix.of_apply, mul, Matrix.mul_apply, fold_sum, zero_add]
      simp only [List.foldl_cons, ih, hm, P, List.map_cons, List.prod_cons, Matrix.mul_assoc]
  have ho : Matrix.of (one d) = (1 : Mat d) := by
    ext i j
    simp [one, Matrix.one_apply]
  unfold word
  rw [h, ho, one_mul]

private lemma prod_app (u v : List (Fin m)) : P A (u ++ v) = P A u * P A v := by
  simp [P]

private lemma prod_finite (hf : FiniteGen A) : (Set.range (P A)).Finite := by
  obtain ⟨N, hN⟩ := hf
  have fin : ∀ n : ℕ, {v : List (Fin m) | v.length ≤ n}.Finite := by
    intro n
    induction n with
    | zero =>
      have he : {v : List (Fin m) | v.length ≤ 0} = {[]} := by ext; simp
      rw [he]
      exact Set.finite_singleton _
    | succ n ih =>
      apply ((Set.finite_iUnion fun a : Fin m => ih.image (List.cons a)).insert []).subset
      rintro (_ | ⟨a, u⟩) hu
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr
          ⟨a, u, by simpa using hu, rfl⟩)
  apply ((fin N).image (P A)).subset
  rintro _ ⟨w, rfl⟩
  obtain ⟨v, hv, he⟩ := hN w
  refine ⟨v,hv,?_⟩
  rw [← bridge, ← bridge]
  ext i j
  exact (he i j).symm

private def Nonneg := ∀ a i j, 0 ≤ A a i j

variable {A}

private lemma nn (ha : Nonneg A) (w : List (Fin m)) (i j : Fin d) : 0 ≤ P A w i j := by
  induction w generalizing i with
  | nil => simp [P, Matrix.one_apply]; split <;> simp
  | cons a w ih =>
    change 0 ≤ (Matrix.of (A a) * P A w) i j
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ha a i k) (ih k)

private def graph (ha : Nonneg A) : Paths (Fin m) (Fin d) where
  edge w i j := 0 < P A w i j
  nil i j := by simp [P, Matrix.one_apply]; split <;> simp_all
  app u v i j := by
    rw [prod_app, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg
      (fun k _ => mul_nonneg (nn ha u i k) (nn ha v k j))]
    simp only [Finset.mem_univ, true_and]
    apply exists_congr
    intro k
    constructor
    · intro hp
      exact ⟨pos_of_mul_pos_left hp (nn ha v k j), pos_of_mul_pos_right hp (nn ha u i k)⟩
    · exact fun h => mul_pos h.1 h.2


namespace Paths

variable {α ι : Type} (T : Paths α ι)

private def Reach (i j : ι) := ∃ w, T.edge w i j

private lemma refl (i : ι) : T.Reach i i := ⟨[], (T.nil ..).mpr rfl⟩

private lemma trans {i j k : ι} (a : T.Reach i j) (b : T.Reach j k) : T.Reach i k := by
  obtain ⟨u, hu⟩ := a
  obtain ⟨v, hv⟩ := b
  exact ⟨u ++ v, (T.app ..).mpr ⟨j, hu, hv⟩⟩

private def C (s i : ι) := T.Reach s i ∧ T.Reach i s

private def restrict (s : ι) : Paths α {i // T.C s i} where
  edge w i j := T.edge w i.val j.val
  nil i j := (T.nil ..).trans Subtype.ext_iff.symm
  app u v i j := by
    rw [T.app]
    constructor
    · rintro ⟨k, a, b⟩
      exact ⟨⟨k, T.trans i.property.1 ⟨u,a⟩, T.trans ⟨v,b⟩ j.property.2⟩, a, b⟩
    · rintro ⟨k, a, b⟩
      exact ⟨k.val,a,b⟩

private lemma connected (s : ι) : (T.restrict s).Conn :=
  fun i j => T.trans i.property.2 j.property.1

private def Active (s : ι) (y z : List α) (q : ι) :=
  (∃ u, T.edge (u ++ y) s q) ∧ ∃ k, T.edge z q k ∧ T.Reach k s

private def Joins (s q r : ι) := ∃ k v, T.edge v q k ∧ T.edge v r k ∧ T.Reach k s

private lemma active_mem {s q : ι} {y z : List α} (h : T.Active s y z q) : T.C s q := by
  obtain ⟨⟨u,hu⟩,k,hk,ht⟩ := h
  exact ⟨⟨_,hu⟩,T.trans ⟨z,hk⟩ ht⟩

-- At the cut between y and z, simultaneous hits have a common continuation.
-- Conversely, active states with a common continuation have identical hit sets.
private lemma cut [Fintype ι] (s : ι) (hd : Fintype.card ι ≤ d) :
    ∃ y z : List α, y.length ≤ d^5 ∧ z.length ≤ d^5 ∧
      (∀ q r, T.Active s y z q → T.Active s y z r →
        ∀ w, T.edge (w ++ y) s q → T.edge (w ++ y) s r → T.Joins s q r) ∧
      (∀ q r, T.Active s y z q → T.Joins s q r →
        ∀ w, T.edge (w ++ y) s r → T.edge (w ++ y) s q) := by
  classical
  let U := T.restrict s
  have hb : Fintype.card {i // T.C s i} ≤ d := (Fintype.card_subtype_le _).trans hd
  obtain ⟨z,hz,hf⟩ := U.separate (T.connected s) hb
  obtain ⟨t,ht,hm⟩ := U.rev.separate (U.rev_conn (T.connected s)) hb
  let y := t.reverse
  let S : {i // T.C s i} := ⟨s, T.refl s, T.refl s⟩
  refine ⟨y,z,by simpa [y] using ht,hz,?_,?_⟩
  · intro q r hq hr w a b
    let Q : {i // T.C s i} := ⟨q,T.active_mem hq⟩
    let R : {i // T.C s i} := ⟨r,T.active_mem hr⟩
    obtain ⟨k,hk,ks⟩ := hq.2
    obtain ⟨l,hl,ls⟩ := hr.2
    let K : {i // T.C s i} := ⟨k,T.trans Q.property.1 ⟨z,hk⟩,ks⟩
    let L : {i // T.C s i} := ⟨l,T.trans R.property.1 ⟨z,hl⟩,ls⟩
    exact ⟨l,z,hf Q R ⟨S,w ++ y,a,b⟩ ⟨K,hk⟩ L hl,hl,ls⟩
  · rintro q r hq ⟨k,v,a,b,ks⟩ w hr
    let Q : {i // T.C s i} := ⟨q,T.active_mem hq⟩
    let R : {i // T.C s i} := ⟨r,⟨_,hr⟩,T.trans ⟨v,b⟩ ks⟩
    let K : {i // T.C s i} := ⟨k,T.trans Q.property.1 ⟨v,a⟩,ks⟩
    have hf' : U.rev.Fork Q R := by
      refine ⟨K,v.reverse,?_,?_⟩
      · change T.edge v.reverse.reverse q k
        simpa using a
      · change T.edge v.reverse.reverse r k
        simpa using b
    obtain ⟨u,hu⟩ := hq.1
    obtain ⟨i,hi,ai⟩ := (U.app u y S Q).mp hu
    obtain ⟨j,hj,aj⟩ := (U.app w y S R).mp hr
    exact (U.app w y S Q).mpr ⟨j,hj,hm Q R hf' ⟨i,ai⟩ j aj⟩

end Paths


-- Differences from the empty product span the same space at all lengths
-- once the dimension stops increasing. In a mortal monoid this includes -1.
private lemma short_test (A : Fin m → M d) (hz : ∃ w, P A w = 0)
    (L : Mat d →ₗ[ℚ] ℚ) {c : ℚ} (hc : 0 < c) :
    ∃ w, w.length ≤ d^2 ∧ L (P A w) ≠ c := by
  let S (n : ℕ) : Set (Mat d) := {B | ∃ w, w.length ≤ n ∧ B = P A w - 1}
  let V (n : ℕ) := Submodule.span ℚ (S n)
  have gen (n) (w : List (Fin m)) (hw : w.length ≤ n) : P A w - 1 ∈ V n :=
    Submodule.subset_span (show P A w - 1 ∈ S n from ⟨w,hw,rfl⟩)
  have bd (n : ℕ) : Module.finrank ℚ (V n) ≤ d^2 := by
    apply (V n).finrank_le.trans
    simp [Mat, Module.finrank_matrix, sq]
  obtain ⟨n,hn,he⟩ := plateau _ _ bd
  have eq : V n = V (n+1) := by
    have sub : V n ≤ V (n+1) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w,hw,rfl⟩
      exact gen _ _ (by omega)
    exact sub.eq_of_not_lt fun h => (not_lt_of_ge he)
      (Submodule.finrank_lt_finrank_of_lt h)
  have closed (a : Fin m) (B : Mat d) (hb : B ∈ V n) : P A [a] * B ∈ V n := by
    change B ∈ Submodule.span ℚ (S n) at hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w,hw,rfl⟩ := hx
      rw [eq, mul_sub, mul_one, ← prod_app]
      have h := (V (n+1)).sub_mem (gen (n+1) ([a] ++ w) (by simp [hw]))
        (gen (n+1) [a] (by simp))
      simpa only [sub_sub_sub_cancel_right] using h
    | zero => simp
    | add x y _ _ h k => rw [mul_add]; exact (V n).add_mem h k
    | smul r x _ h => rw [Matrix.mul_smul]; exact (V n).smul_mem r h
  have all (w : List (Fin m)) : P A w - 1 ∈ V n := by
    induction w with
    | nil => simp [P]
    | cons a w ih =>
      have h : P A [a] - 1 ∈ V n := eq.symm ▸ gen (n+1) [a] (by simp)
      have hh := (V n).add_mem (closed a _ ih) h
      rw [mul_sub, mul_one, sub_add_sub_cancel, ← prod_app] at hh
      exact hh
  by_contra! hnz
  have hl : V n ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    have h1 : L 1 = c := hnz [] (Nat.zero_le _)
    change L (P A w - 1) = 0
    rw [map_sub, hnz w (hw.trans hn), h1, sub_self]
  obtain ⟨z,hz⟩ := hz
  have h0 := LinearMap.mem_ker.mp (hl (all z))
  have h1 : L 1 = c := hnz [] (Nat.zero_le _)
  rw [hz, map_sub, map_zero, h1, zero_sub, neg_eq_zero] at h0
  exact hc.ne' h0

private def Realized (A : Fin m → M d) (f : List (Fin m) → ℚ) :=
  ∃ L : Mat d →ₗ[ℚ] ℚ, ∀ w, L (P A w) = f w

private lemma one_test (A : Fin m → M d) (hz : ∃ w, P A w = 0)
    (F : Finset (List (Fin m) → ℚ)) (hf : ∀ f ∈ F, Realized A f)
    {c : ℚ} (hc : 0 < c)
    (hd : ∀ f ∈ F, ∀ g ∈ F, ∀ w, f w ≠ 0 → g w ≠ 0 → f = g)
    (hb : ∀ f ∈ F, ∀ w, f w ≠ 0 → f w = c) :
    ∃ w, w.length ≤ d^2 ∧ ∀ f ∈ F, f w = 0 := by
  classical
  unfold Realized at hf
  choose! L hL using hf
  obtain ⟨w,hw,ht⟩ := short_test A hz (∑ f ∈ F, L f) hc
  refine ⟨w,hw,?_⟩
  intro f hfm
  by_contra hn
  apply ht
  rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem f hfm]
  · exact (hL f hfm w).trans (hb f hfm w hn)
  · intro g hg hne
    rw [hL g hg w]
    by_contra h
    exact hne (hd g hg f hfm w h hn)


-- Choose a loop at s with a smallest principal right ideal. Every loop
-- beginning with it acts by a permutation on this ideal and on its loops.
private lemma loops (ha : Nonneg A) (hf : FiniteGen A) (s : Fin d) :
    ∃ (e : List (Fin m)) (R : Finset (Mat d)), (graph ha).edge e s s ∧
      (0 < ∑ B ∈ R, B s s) ∧
      (∀ B ∈ R, ∃ v, B = P A v ∧ (graph ha).edge v s s) ∧
      ∀ w, (graph ha).edge (e ++ w) s s →
        (∑ B ∈ R, (P A (e ++ w) * B) s s) = ∑ B ∈ R, B s s := by
  classical
  let T := graph ha
  let S := (prod_finite A hf).toFinset
  have mem (B : Mat d) : B ∈ S ↔ ∃ w, P A w = B :=
    (prod_finite A hf).mem_toFinset
  let I (e : List (Fin m)) := S.image (fun B => P A e * B)
  have ideal (e : List (Fin m)) (B : Mat d) : B ∈ I e ↔ ∃ u, P A (e ++ u) = B := by
    constructor
    · intro h
      obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨u,rfl⟩ := (mem C).mp hC
      exact ⟨u,prod_app ..⟩
    · rintro ⟨u,rfl⟩
      exact Finset.mem_image.mpr ⟨P A u, (mem _).mpr ⟨u,rfl⟩, (prod_app ..).symm⟩
  have ex : ∃ k, ∃ e, T.edge e s s ∧ (I e).card = k :=
    ⟨_,[],(T.nil s s).mpr rfl,rfl⟩
  obtain ⟨e,he,heq⟩ := Nat.find_spec ex
  let R := (I e).filter (fun B => 0 < B s s)
  have sub : R ⊆ I e := Finset.filter_subset _ _
  have loop (B) (hb : B ∈ R) : ∃ v, B = P A v ∧ T.edge v s s := by
    obtain ⟨u,hu⟩ := (ideal _ _).mp (sub hb)
    exact ⟨e ++ u, hu.symm, show 0 < P A (e ++ u) s s by
      rw [hu]; exact (Finset.mem_filter.mp hb).2⟩
  refine ⟨e,R,he,?_,loop,?_⟩
  · have hm : P A e ∈ I e := (ideal _ _).mpr ⟨[],by simp⟩
    exact Finset.sum_pos' (fun B h => (Finset.mem_filter.mp h).2.le)
      ⟨P A e,Finset.mem_filter.mpr ⟨hm,he⟩,he⟩
  intro w hw
  let f (B : Mat d) := P A (e ++ w) * B
  have self (B) (hb : B ∈ I e) : f B ∈ I e := by
    obtain ⟨u,rfl⟩ := (ideal _ _).mp hb
    exact (ideal _ _).mpr ⟨w ++ (e ++ u), by
      rw [← List.append_assoc,prod_app]⟩
  have inj : Set.InjOn f ↑(I e) := by
    apply Finset.card_image_iff.mp
    apply le_antisymm Finset.card_image_le
    have hloop := (T.app (e ++ w) e s s).mpr ⟨s,hw,he⟩
    have hle : (I e).card ≤ (I (e ++ w ++ e)).card :=
      heq.le.trans (Nat.find_min' ex ⟨_,hloop,rfl⟩)
    apply hle.trans
    apply Finset.card_le_card
    intro B hb
    obtain ⟨u,rfl⟩ := (ideal _ _).mp hb
    exact Finset.mem_image.mpr ⟨P A (e ++ u), (ideal _ _).mpr ⟨u,rfl⟩, by
      rw [List.append_assoc (e ++ w),prod_app A (e ++ w) (e ++ u)]⟩
  have ir : Set.InjOn f ↑R := inj.mono (show (↑R : Set (Mat d)) ⊆ ↑(I e) from sub)
  have im : R.image f = R := by
    apply Finset.eq_of_subset_of_card_le _ (Finset.card_image_iff.mpr ir).ge
    intro B hb
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hb
    refine Finset.mem_filter.mpr ⟨self C (sub hC),?_⟩
    obtain ⟨u,rfl,hu⟩ := loop C hC
    have hp : 0 < P A (e ++ w ++ u) s s := (T.app ..).mpr ⟨s,hw,hu⟩
    rw [prod_app] at hp
    exact hp
  calc
    _ = ∑ B ∈ R.image f, B s s := (Finset.sum_image ir).symm
    _ = _ := by rw [im]

private lemma observe (A : Fin m → M d) (s : Fin d) (l r : List (Fin m))
    (R : Finset (Mat d)) :
    Realized A (fun w => ∑ B ∈ R, (P A (l ++ w ++ r) * B) s s) := by
  let L : Mat d →ₗ[ℚ] ℚ :=
    { toFun := fun X => ∑ B ∈ R, (P A l * X * P A r * B) s s
      map_add' := by
        intro X Y
        simp only [mul_add, add_mul, Matrix.add_apply, Finset.sum_add_distrib]
      map_smul' := by
        intro a X
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, RingHom.id_apply,
          Finset.smul_sum] }
  exact ⟨L, fun w => by simp only [prod_app]; rfl⟩


-- Only w, y and z will be appended to the running word. The possibly long
-- loop e and the return paths v are used solely in the linear observations.
private lemma avoid (ha : Nonneg A) (hf : FiniteGen A) (hz : ∃ w, P A w = 0)
    (hd : 2 ≤ d) (s : Fin d) (p : List (Fin m)) :
    ∃ u, u.length ≤ 3 * d^5 ∧
      ∀ j, (graph ha).edge (p ++ u) s j → ¬ (graph ha).Reach j s := by
  classical
  let T := graph ha
  obtain ⟨y,z,hy,hzlen,hjoin,hmove⟩ := T.cut s (d := d) (by simp)
  obtain ⟨e,R,he,hc,hR,hperm⟩ := loops ha hf s
  let c := ∑ B ∈ R, B s s
  let l := e ++ p
  let hit (q : Fin d) (w : List (Fin m)) := T.edge (l ++ w ++ y) s q
  let f (q : Fin d) (w : List (Fin m)) := if hit q w then c else (0 : ℚ)
  have real (q) (hq : T.Active s y z q) : Realized A (f q) := by
    obtain ⟨v,hv⟩ := (T.active_mem hq).2
    obtain ⟨L,hL⟩ := observe A s l (y ++ v) R
    refine ⟨L, fun w => ?_⟩
    simp only [hL, ← List.append_assoc (l ++ w)]
    by_cases h : hit q w
    · have a := (T.app (l ++ w ++ y) v s s).mpr ⟨q,h,hv⟩
      have eq : l ++ w ++ y ++ v = e ++ (p ++ w ++ y ++ v) := by
        simp only [l,List.append_assoc]
      rw [eq] at a ⊢
      change _ = if hit q w then c else 0
      rw [if_pos h]
      exact hperm _ a
    · change _ = if hit q w then c else 0
      rw [if_neg h]
      apply Finset.sum_eq_zero
      intro B hb
      obtain ⟨b,rfl,hb'⟩ := hR B hb
      rw [← prod_app]
      apply le_antisymm _ (nn ha _ _ _)
      apply le_of_not_gt
      intro hp
      have hp' : T.edge (l ++ w ++ y ++ (v ++ b)) s s := by
        rw [← List.append_assoc]
        exact hp
      obtain ⟨r,hr,ar⟩ := (T.app ..).mp hp'
      have aq := (T.app v b q s).mpr ⟨s,hv,hb'⟩
      exact h (hmove q r hq ⟨s,v ++ b,aq,ar,T.refl s⟩ (l ++ w) hr)
  let F := (Finset.univ.filter (T.Active s y z)).image f
  have mem (g) : g ∈ F ↔ ∃ q, T.Active s y z q ∧ f q = g := by simp [F]
  have hr (g) (hg : g ∈ F) : Realized A g := by
    obtain ⟨q,hq,rfl⟩ := (mem g).mp hg
    exact real q hq
  have hit_of_ne (q w) (h : f q w ≠ 0) : hit q w := by
    by_contra hn
    exact h (if_neg hn)
  have uniq : ∀ g ∈ F, ∀ k ∈ F, ∀ w, g w ≠ 0 → k w ≠ 0 → g = k := by
    intro g hg k hk w a b
    obtain ⟨q,hq,rfl⟩ := (mem g).mp hg
    obtain ⟨r,hr',rfl⟩ := (mem k).mp hk
    have aq := hit_of_ne _ _ a
    have ar := hit_of_ne _ _ b
    have qr := hjoin q r hq hr' (l ++ w) aq ar
    have rq := hjoin r q hr' hq (l ++ w) ar aq
    funext u
    have iff : hit q u ↔ hit r u :=
      ⟨hmove r q hr' rq (l ++ u),hmove q r hq qr (l ++ u)⟩
    simp only [f,iff]
  have binary : ∀ g ∈ F, ∀ w, g w ≠ 0 → g w = c := by
    intro g hg w a
    obtain ⟨q,hq,rfl⟩ := (mem g).mp hg
    exact if_pos (hit_of_ne _ _ a)
  obtain ⟨w,hw,kill⟩ := one_test A hz F hr hc uniq binary
  refine ⟨w ++ y ++ z,?_,?_⟩
  · have hpow : d^2 ≤ d^5 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [List.length_append,List.length_append]
    omega
  intro j hj hjs
  have hj' : T.edge (l ++ w ++ y ++ z) s j := by
    rw [show l ++ w ++ y ++ z = e ++ (p ++ (w ++ y ++ z)) by simp [l]]
    exact (T.app ..).mpr ⟨s,he,hj⟩
  obtain ⟨q,aq,bq⟩ := (T.app ..).mp hj'
  have hq : T.Active s y z q := ⟨⟨l ++ w,aq⟩,j,bq,hjs⟩
  have hh : hit q w := aq
  have h0 := kill (f q) ((mem _).mpr ⟨q,hq,rfl⟩)
  exact hc.ne' ((show f q w = c from if_pos hh).symm.trans h0)


-- Once a path cannot return, no further extension can restore a return.
private lemma escape (ha : Nonneg A) (hf : FiniteGen A) (hz : ∃ w, P A w = 0)
    (hd : 2 ≤ d) :
    ∃ v, v.length ≤ d * (3 * d^5) ∧
      ∀ i j, (graph ha).edge v i j → ¬ (graph ha).Reach j i := by
  classical
  let T := graph ha
  let safe (v : List (Fin m)) (i : Fin d) := ∀ j, T.edge v i j → ¬ T.Reach j i
  let G (v) := Finset.univ.filter (safe v)
  have bound (v) : (G v).card ≤ d := by simpa using Finset.card_le_univ (G v)
  apply improve List.length (fun v => (G v).card) d (3 * d^5) [] rfl bound
  intro p hp
  change ¬ ∀ i, safe p i at hp
  obtain ⟨i,hi⟩ := not_forall.mp hp
  obtain ⟨u,hu,hs⟩ := avoid ha hf hz hd i p
  refine ⟨p ++ u, by rw [List.length_append]; omega, Finset.card_lt_card ⟨?_,?_⟩⟩
  · intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro j hj hret
    obtain ⟨r,a,b⟩ := (T.app ..).mp hj
    exact (Finset.mem_filter.mp hk).2 r a (T.trans ⟨u,b⟩ hret)
  · intro sub
    exact hi (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hs⟩))).2

-- Each copy strictly reduces the number of states still reachable.
private lemma repeat_escape (ha : Nonneg A) (v : List (Fin m))
    (hv : ∀ i j, (graph ha).edge v i j → ¬ (graph ha).Reach j i) :
    ∃ w, w.length = d * v.length ∧ IsZero (word A w) := by
  classical
  let T := graph ha
  let R (i) := Finset.univ.filter (T.Reach i)
  have mem i j : j ∈ R i ↔ T.Reach i j := by simp [R]
  have drop (i j) (h : T.edge v i j) : (R j).card < (R i).card := by
    apply Finset.card_lt_card
    constructor
    · intro k hk
      exact (mem _ _).mpr (T.trans ⟨v,h⟩ ((mem _ _).mp hk))
    · intro sub
      exact hv i j h ((mem _ _).mp (sub ((mem _ _).mpr (T.refl i))))
  have aux : ∀ n : ℕ, ∃ w, w.length = n * v.length ∧
      ∀ i j, T.edge w i j → n + (R j).card ≤ (R i).card := by
    intro n
    induction n with
    | zero =>
      refine ⟨[],by simp,?_⟩
      intro i j h
      rw [(T.nil ..).mp h,zero_add]
    | succ n ih =>
      obtain ⟨w,hw,ih⟩ := ih
      refine ⟨w ++ v,by rw [List.length_append,hw,Nat.succ_mul],?_⟩
      intro i j h
      obtain ⟨k,a,b⟩ := (T.app ..).mp h
      have := ih i k a
      have := drop k j b
      omega
  obtain ⟨w,hw,h⟩ := aux d
  refine ⟨w,hw,?_⟩
  intro i j
  change Matrix.of (word A w) i j = 0
  rw [bridge]
  apply le_antisymm _ (nn ha _ _ _)
  apply le_of_not_gt
  intro hp
  have hle := h i j hp
  have hbd : (R i).card ≤ d := by simpa using Finset.card_le_univ (R i)
  have hpos : 0 < (R j).card := Finset.card_pos.mpr ⟨j,(mem _ _).mpr (T.refl j)⟩
  omega

end OMA.ZeroWords

open OMA.ZeroWords in
theorem OMA.solution : OMA.R_rational_matrix_zero_word_polynomial_R1.H1 := by
  refine ⟨3,7,?_⟩
  intro d m A hd hf ha hz
  obtain ⟨z,hz⟩ := hz
  have hzero : P A z = 0 := by
    rw [← bridge]
    ext i j
    exact hz i j
  obtain ⟨v,hlen,hv⟩ := escape (A := A) ha hf ⟨z,hzero⟩ hd
  obtain ⟨w,hw,h⟩ := repeat_escape (A := A) ha v hv
  refine ⟨w,?_,h⟩
  rw [hw]
  exact (Nat.mul_le_mul_left d hlen).trans_eq (by ring)
