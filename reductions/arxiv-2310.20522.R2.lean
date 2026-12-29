import OMAStatements.S_arxiv_2310_20522

-- Reduction arxiv-2310.20522.R2 of Tight bounds on adjacency labels for monotone graph classes
-- Credit: @winsid96

/-!
# A finite covering criterion for the Small Implicit Graph Conjecture

Instead of finding a decoder for an infinite hereditary class, H1 asks
to cover a fraction of a finite set of Boolean matrices. Only the number
of distinct rectangular traces is constrained. H2 relates these trace
counts to the original bound on labelled induced subgraphs.

For a family of n by n matrices, a decoder capturing a 1/p fraction of
every remaining subfamily yields a cover by at most (n*n+1)*p decoders.
A vertex label stores the chosen decoder and the row and column codes
for that vertex. A prefix identifies n, so one Boolean decoder works
across all orders, including zero and one.

Theorem pool proves the amplification and encoding without any hypothesis
on the growth of the family. The remaining finite capture question is open.

Reference: arXiv:2310.20522, Conjecture 1.7, in the logarithmic formulation
of arXiv:2409.04821, page 3.
-/

namespace OMA.R_arxiv_2310_20522_R2

open scoped Classical

section

variable {A D : Type} [DecidableEq A] [DecidableEq D]

/-- For t choices the residual R satisfies (p+t)|R| ≤ p|S|. In particular
p choices suffice to remove half of any current family. Compare the related
cover estimate for a family of sets of naturals by FactorialTrie.halve_cover. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/Erdos18.erdos_18b.R1.H2.R1.H2.lean#L742-L780 (via LTS Wiki)
lemma batch (S : Finset A) (p : ℕ) (_hp : 0 < p) (serves : D → A → Prop)
    (pick : ∀ T ⊆ S, T.Nonempty → ∃ d : D, ∃ U ⊆ T,
      T.card ≤ p * U.card ∧ ∀ a ∈ U, serves d a) (t : ℕ) :
    ∃ R ⊆ S, ∃ B : Finset D, B.card ≤ t ∧ (p+t) * R.card ≤ p * S.card ∧
      ∀ a ∈ S, a ∉ R → ∃ d ∈ B, serves d a := by
  induction t with
  | zero => exact ⟨S, Finset.Subset.refl _, ∅, by simp, by simp, fun a ha hn => (hn ha).elim⟩
  | succ t ih =>
    obtain ⟨R,hR,B,hB,hr,cover⟩ := ih
    by_cases hn : R.Nonempty
    · obtain ⟨d,U,hu,hsize,hit⟩ := pick R hR hn
      refine ⟨R \ U, (Finset.sdiff_subset).trans hR, insert d B,
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hB), ?_, ?_⟩
      · have hc := Finset.card_sdiff_add_card_eq_card hu
        have step : ((R \ U).card) ≤ p * U.card := by omega
        have he : (p+t) * (R \ U).card + (p+t) * U.card = (p+t)*R.card := by
          rw [← mul_add, hc]
        rw [← Nat.add_assoc, add_mul, one_mul]
        have hx : p * U.card ≤ (p+t) * U.card := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        omega
      · intro a ha h
        by_cases hm : a ∈ R
        · have haU : a ∈ U := Classical.byContradiction fun nh => h (Finset.mem_sdiff.mpr ⟨hm,nh⟩)
          exact ⟨d, Finset.mem_insert_self _ _, hit a haU⟩
        obtain ⟨b,hb,hba⟩ := cover a ha hm
        exact ⟨b, Finset.mem_insert_of_mem hb, hba⟩
    · refine ⟨R,hR,B,by omega,?_,cover⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simp

/-- A fraction of every subfamily suffices. With fewer than
2^h objects, at most h*p decoders cover them all. -/
theorem amplify (S : Finset A) (p : ℕ) (hp : 0 < p) (serves : D → A → Prop)
    (pick : ∀ T ⊆ S, T.Nonempty → ∃ d : D, ∃ U ⊆ T,
      T.card ≤ p * U.card ∧ ∀ a ∈ U, serves d a)
    (h : ℕ) (size : S.card < 2 ^ h) :
    ∃ B : Finset D, B.card ≤ h * p ∧ ∀ a ∈ S, ∃ d ∈ B, serves d a := by
  suffices ∀ i : ℕ, ∃ R ⊆ S, ∃ B : Finset D, B.card ≤ i*p ∧ 2^i * R.card ≤ S.card ∧
      ∀ a ∈ S, a ∉ R → ∃ d ∈ B, serves d a by
    obtain ⟨R,_,B,hB,hr,cover⟩ := this h
    refine ⟨B,hB,fun a ha => cover a ha ?_⟩
    intro hmem
    have hpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨a,hmem⟩
    exact (not_le_of_gt size) (le_trans (by simpa using Nat.mul_le_mul_left (2^h) hpos) hr)
  intro i
  induction i with
  | zero => exact ⟨S, Finset.Subset.refl _, ∅, by simp, by simp, fun a ha hn => (hn ha).elim⟩
  | succ i ih =>
    obtain ⟨R,hR,B,hB,hr,cover⟩ := ih
    obtain ⟨U,hU,E,hE,hhalf,hit⟩ := batch R p hp serves
      (fun T ht => pick T (ht.trans hR)) p
    refine ⟨U,hU.trans hR,B ∪ E,?_,?_,?_⟩
    · rw [Nat.succ_mul]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hB hE)
    · have small : 2 * U.card ≤ R.card := by
        apply Nat.le_of_mul_le_mul_left _ hp
        rw [← mul_assoc, mul_two]
        exact hhalf
      rw [pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ small).trans hr
    · intro a ha h
      by_cases hm : a ∈ R
      · obtain ⟨d,hd,hda⟩ := hit a hm h
        exact ⟨d,Finset.mem_union_right _ hd,hda⟩
      obtain ⟨d,hd,hda⟩ := cover a ha hm
      exact ⟨d,Finset.mem_union_left _ hd,hda⟩

end

section

/-- A polynomial alphabet for each order n can be encoded so that a single
decoder works across all orders. The prefix has width 1+log₂ n. -/
lemma binary_alphabet (X : ℕ → Type) [∀ n, Fintype (X n)] (k : ℕ)
    (small : ∀ n, Fintype.card (X n) ≤ 2^(k*(1+Nat.log 2 n)))
    (read : ∀ n, X n → X n → Bool) :
    ∃ enc : ∀ n, X n → List Bool, ∃ decode : List Bool → List Bool → Bool,
      (∀ n x, (enc n x).length = (k+1)*(1+Nat.log 2 n)) ∧
      ∀ n x y, decode (enc n x) (enc n y) = read n x y := by
  let w := fun n => 1 + Nat.log 2 n
  have hn (n : ℕ) : n < 2^(w n) := by
    simpa only [w, Nat.add_comm 1, Nat.succ_eq_add_one] using
      (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) n)
  let e := fun r : ℕ => Fintype.equivOfCardEq
    (show Fintype.card (Fin (2^r)) = Fintype.card (Fin r → Bool) by simp)
  let tag := fun n => List.ofFn (e (w n) ⟨n,hn n⟩)
  have htag (n) : (tag n).length = w n := by simp [tag]
  have first (n m : ℕ) (he : w n = w m) (heq : tag n = tag m) : n = m := by
    have aux (r s : ℕ) (hs : r = s) (a : Fin (2^r)) (b : Fin (2^s))
        (h : List.ofFn (e r a) = List.ofFn (e s b)) : a.val = b.val := by
      subst s
      exact congrArg Fin.val ((e r).injective (List.ofFn_injective h))
    exact aux _ _ he ⟨n,hn n⟩ ⟨m,hn m⟩ heq
  have fits (n) : Nonempty (X n ↪ (Fin (k*w n) → Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, w] using small n
  let code := fun n => Classical.choice (fits n)
  let enc := fun n x => tag n ++ List.ofFn (code n x)
  have len (n x) : (enc n x).length = (k+1)*w n := by
    simp [enc, htag, add_mul, Nat.add_comm]
  have separate (n m : ℕ) (x : X n) (y : X m) (h : enc n x = enc m y) : n = m := by
    have eq := congrArg List.length h
    rw [len, len] at eq
    have he := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) eq
    exact first n m he (List.append_inj_left h (by rw [htag, htag, he]))
  have inj (n) : Function.Injective (enc n) := by
    intro x y h
    exact (code n).injective (List.ofFn_injective (List.append_cancel_left h))
  let good := fun a b => ∃ n x y, enc n x = a ∧ enc n y = b ∧ read n x y = true
  refine ⟨enc, fun a b => decide (good a b), len, ?_⟩
  intro n x y
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨m,r,s,hr,hs,h⟩
    have eq := separate m n r x hr
    subst m
    rw [← inj n hr, ← inj n hs]
    exact h
  · exact fun h => ⟨n,x,y,rfl,rfl,h⟩

end

section

/-- A polynomial fraction suffices for a common decoder across all sizes.
A vertex gets its decoder index and both a row and a column index. -/
lemma pool (S : ∀ n, Finset (Fin n → Fin n → Bool)) (k : ℕ)
    (pick : ∀ n, ∀ T ⊆ S n, T.Nonempty →
      let p := 2^(k*(1+Nat.log 2 n))
      ∃ D : Fin p → Fin p → Bool, ∃ U ⊆ T, T.card ≤ p * U.card ∧
        ∀ M ∈ U, ∃ f g : Fin n → Fin p, ∀ i j, D (f i) (g j) = M i j) :
    ∃ decode : List Bool → List Bool → Bool, ∀ n, ∀ M ∈ S n,
      ∃ label : Fin n → List Bool,
        (∀ i, (label i).length ≤ (3+3*k)*(1+Nat.log 2 n)) ∧
        ∀ i j, decode (label i) (label j) = M i j := by
  let w := fun n => 1 + Nat.log 2 n
  let p := fun n => (2:ℕ)^(k*w n)
  let hit := fun n (D : Fin (p n) → Fin (p n) → Bool) (M : Fin n → Fin n → Bool) =>
    ∃ f g : Fin n → Fin (p n), ∀ i j, D (f i) (g j) = M i j
  have size (n : ℕ) : (S n).card < 2^(n*n+1) := by
    have h : (S n).card ≤ 2^(n*n) := by
      simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul] using
        (Finset.card_le_univ (S n))
    rw [pow_succ]
    have : 0 < (2:ℕ)^(n*n) := Nat.pow_pos (by decide)
    omega
  choose B hB cover using fun n => amplify (S n) (p n)
    (Nat.pow_pos (by decide)) (hit n) (pick n) _ (size n)
  let X := fun n => ↥(B n) × Fin (p n) × Fin (p n)
  have small (n : ℕ) : Fintype.card (X n) ≤ 2^((2+3*k)*(1+Nat.log 2 n)) := by
    have hn : n < 2^(w n) := by
      simpa only [w, Nat.add_comm 1, Nat.succ_eq_add_one] using
        (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) n)
    have hpow : n*n+1 ≤ 2^(2*w n) := by
      rw [two_mul, pow_add]
      exact Nat.mul_self_lt_mul_self_iff.mpr hn
    simp only [X, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    calc
      _ ≤ ((2^(2*w n)) * p n) * (p n * p n) :=
        Nat.mul_le_mul_right _ ((hB n).trans (Nat.mul_le_mul_right _ hpow))
      _ = _ := by
        unfold p w
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1
        ring
  let read := fun n (x y : X n) => x.1.val x.2.1 y.2.2
  obtain ⟨enc,decode,len,correct⟩ := binary_alphabet X (2+3*k) small read
  refine ⟨decode, fun n M hm => ?_⟩
  obtain ⟨D,hd,f,g,h⟩ := cover n M hm
  let tag : Fin n → X n := fun i => (⟨D,hd⟩, f i, g i)
  refine ⟨fun i => enc n (tag i), ?_, ?_⟩
  · intro i
    rw [len, show 2+3*k+1 = 3+3*k by omega]
  · intro i j
    exact (correct n (tag i) (tag j)).trans (h i j)

end

open OMA.S_arxiv_2310_20522

/-- Weak finite capture. The decoder may depend on the whole finite family,
and need only serve a polynomial fraction of its members. The constant k
must be uniform at fixed c, even when the order n changes. -/
def H1 : Prop :=
  ∀ c : ℕ, 1 ≤ c → ∃ k : ℕ, ∀ n : ℕ, ∀ T : Finset (Fin n → Fin n → Bool),
    T.Nonempty →
    (∀ i j : ℕ, Set.ncard {N : Fin i → Fin j → Bool |
      ∃ M ∈ T, ∃ f : Fin i ↪ Fin n, ∃ g : Fin j ↪ Fin n,
        N = fun a b => M (f a) (g b)} ≤ (i+j).factorial * c^(i+j)) →
    let p := 2^(k*(1+Nat.log 2 n))
    ∃ D : Fin p → Fin p → Bool, ∃ U ⊆ T, T.card ≤ p * U.card ∧
      ∀ M ∈ U, ∃ f g : Fin n → Fin p, ∀ i j, D (f i) (g j) = M i j

/-- Rectangular traces of a hereditary small class are small at the
combined order. The row and column embeddings may overlap. -/
def H2 : Prop :=
  ∀ C : GraphClass, IsHereditary C → IsSmall C →
    ∃ c : ℕ, 1 ≤ c ∧ ∀ i j : ℕ, Set.ncard {N : Fin i → Fin j → Bool |
      ∃ n : ℕ, ∃ G ∈ C n, ∃ f : Fin i ↪ Fin n, ∃ g : Fin j ↪ Fin n,
        N = fun a b => decide (G.Adj (f a) (g b))} ≤ (i+j).factorial * c^(i+j)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2310_20522.main := by
  intro weak traces C hered small
  obtain ⟨c,hc,bound⟩ := traces C hered small
  obtain ⟨k,pick⟩ := weak c hc
  let mat := fun {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) => decide (G.Adj a b)
  let S := fun n => ((mat (n := n)) '' (C n)).toFinset
  have capture (n : ℕ) (T : Finset (Fin n → Fin n → Bool)) (ht : T ⊆ S n)
      (hn : T.Nonempty) :
      let p := 2^(k*(1+Nat.log 2 n))
      ∃ D : Fin p → Fin p → Bool, ∃ U ⊆ T, T.card ≤ p * U.card ∧
        ∀ M ∈ U, ∃ f g : Fin n → Fin p, ∀ i j, D (f i) (g j) = M i j := by
    refine pick n T hn ?_
    intro i j
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (bound i j)
    rintro N ⟨M,hM,f,g,rfl⟩
    have hh : M ∈ (mat (n := n)) '' (C n) := Set.mem_toFinset.mp (ht hM)
    obtain ⟨G,hG,rfl⟩ := hh
    exact ⟨n,G,hG,f,g,rfl⟩
  obtain ⟨dec,correct⟩ := pool S k capture
  refine ⟨3+3*k,dec,?_⟩
  intro n G hG
  have hm : mat G ∈ S n := Set.mem_toFinset.mpr ⟨G,hG,rfl⟩
  obtain ⟨label,len,adj⟩ := correct n (mat G) hm
  refine ⟨label,len,?_⟩
  intro a b _
  rw [adj]
  exact (decide_eq_true_iff).symm

end OMA.R_arxiv_2310_20522_R2
