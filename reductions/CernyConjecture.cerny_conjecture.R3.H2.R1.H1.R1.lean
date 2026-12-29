import OMAReductions.R_CernyConjecture_cerny_conjecture_R3_H2_R1

-- Reduction CernyConjecture.cerny_conjecture.R3.H2.R1.H1.R1 of step CernyConjecture.cerny_conjecture.R3.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R1_H1_R1

open Finset
/-
Use only labels of proper subsets for the two remaining questions.
L is a set of letters containing the identity. P j consists of maps
obtainable in at most j steps. A cut K has no larger one-letter
preimage and at least one smaller one.

We prove the result in the absence of such a cut. Otherwise the
incoming counts of singular letters either agree or give at least
two independent constraints. In both cases a single family F of
fewer than n short products detects a change in every proper,
nonempty subset. The common length limit D is n-1 in the first
case and n-2 in the second.

Score a subset by the sum of its preimage sizes under the identity
and F. Extra copies of any short products may be added through w.
If the average reaches k, some preimage has size strictly greater
than k. Indeed equality everywhere would contradict detection.

For each layer k from 2 to n-1, let m be the least height at k.
The proposed prices c k are witnessed by a set S of size at most k.
We may score S directly, score a preimage under one letter, or
use a direct one-letter gain if its total increment above m is
at most D. The price pays for the operation and the difference
between h S and m. Only the sum of prices is constrained. No reset
of the full set is used in either price hypothesis.
-/

/-- Proper-set budget when all singular letters have the same incoming counts. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n →
    let Q := Fin n
    ∀ (L : Set (Q → Q)) (h : Finset Q → ℕ), id ∈ L →
    (∀ S : Finset Q, S.card < n → (h S = 0 ↔ S.card ≤ 1)) →
    (∀ S T : Finset Q, T.card < n → S ⊆ T → h S ≤ h T) →
    (∀ S : Finset Q, S.card < n → h S < 2^n) →
    (∀ a ∈ L, ∀ S : Finset Q, S.card < n → h S ≤ h (S.image a)+1) →
    (∀ S : Finset Q, 1 < S.card → S.card < n → ∃ a ∈ L, h (S.image a) < h S) →
    (∀ a ∈ L, let t := (univ.image a).card
      5 ≤ t ∧ (n-1)^2+n+1 < 2^(t-1)*(n-t+3)) →
    (¬ ∃ g : Equiv.Perm Q, g.IsCycle ∧ g.support=univ ∧ ⇑g ∈ L) →
    let pre := fun (f : Q → Q) (S : Finset Q) => univ.filter (fun i => f i ∈ S)
    ∀ (K : Finset Q) (b : Q → Q), 0<K.card → K.card<n → b ∈ L →
    (∀ a ∈ L, (pre a K).card ≤ K.card) → (pre b K).card < K.card →
    (∀ a ∈ L, (∀ S, (pre a S).card = S.card) ∨
      (∀ S, (pre a S).card = (pre b S).card)) →
    let D := n-1
    ∀ P : ℕ → Set (Q → Q), P 0 = {id} →
    (∀ j f, f ∈ P (j+1) ↔ ∃ g ∈ P j, ∃ a ∈ L, f=a ∘ g) →
    ∀ F : Finset (Q → Q), F.card<n → (↑F : Set (Q → Q)) ⊆ P D →
    (∀ S : Finset Q, 0<S.card → S.card<n → ∃ f ∈ F, (pre f S).card ≠ S.card) →
    ∃ (c : ℕ → ℕ) (w : (Q → Q) → ℕ),
      (∀ f, 0 < w f → f ∈ P D) ∧
      (∑ i ∈ range (n-2), c (i+2)) ≤ n*(n-2) ∧
      let r := F.card+1+(∑ f, w f)
      let score := fun S : Finset Q =>
        S.card + (∑ f ∈ F, (pre f S).card) + ∑ f, w f*(pre f S).card
      ∀ k, 2 ≤ k → k < n → ∀ X : Finset Q, X.card=k →
        ∃ S : Finset Q, S.card ≤ k ∧
          ((h S+D ≤ h X+c k ∧ r*k ≤ score S) ∨
           (∃ a ∈ L, h S+D+1 ≤ h X+c k ∧ r*k ≤ score (pre a S)) ∨
           (∃ a ∈ L, h S+1 ≤ h X+min D (c k) ∧ k < (pre a S).card))

/-- Proper-set budget with at least two different singular count vectors. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n →
    let Q := Fin n
    ∀ (L : Set (Q → Q)) (h : Finset Q → ℕ), id ∈ L →
    (∀ S : Finset Q, S.card < n → (h S = 0 ↔ S.card ≤ 1)) →
    (∀ S T : Finset Q, T.card < n → S ⊆ T → h S ≤ h T) →
    (∀ S : Finset Q, S.card < n → h S < 2^n) →
    (∀ a ∈ L, ∀ S : Finset Q, S.card < n → h S ≤ h (S.image a)+1) →
    (∀ S : Finset Q, 1 < S.card → S.card < n → ∃ a ∈ L, h (S.image a) < h S) →
    (∀ a ∈ L, let t := (univ.image a).card
      5 ≤ t ∧ (n-1)^2+n+1 < 2^(t-1)*(n-t+3)) →
    (¬ ∃ g : Equiv.Perm Q, g.IsCycle ∧ g.support=univ ∧ ⇑g ∈ L) →
    let pre := fun (f : Q → Q) (S : Finset Q) => univ.filter (fun i => f i ∈ S)
    ∀ (K : Finset Q) (b : Q → Q), 0<K.card → K.card<n → b ∈ L →
    (∀ a ∈ L, (pre a K).card ≤ K.card) → (pre b K).card < K.card →
    ¬ (∀ a ∈ L, (∀ S, (pre a S).card = S.card) ∨
      (∀ S, (pre a S).card = (pre b S).card)) →
    let D := n-2
    ∀ P : ℕ → Set (Q → Q), P 0 = {id} →
    (∀ j f, f ∈ P (j+1) ↔ ∃ g ∈ P j, ∃ a ∈ L, f=a ∘ g) →
    ∀ F : Finset (Q → Q), F.card<n → (↑F : Set (Q → Q)) ⊆ P D →
    (∀ S : Finset Q, 0<S.card → S.card<n → ∃ f ∈ F, (pre f S).card ≠ S.card) →
    ∃ (c : ℕ → ℕ) (w : (Q → Q) → ℕ),
      (∀ f, 0 < w f → f ∈ P D) ∧
      (∑ i ∈ range (n-2), c (i+2)) ≤ n*(n-2) ∧
      let r := F.card+1+(∑ f, w f)
      let score := fun S : Finset Q =>
        S.card + (∑ f ∈ F, (pre f S).card) + ∑ f, w f*(pre f S).card
      ∀ k, 2 ≤ k → k < n → ∀ X : Finset Q, X.card=k →
        ∃ S : Finset Q, S.card ≤ k ∧
          ((h S+D ≤ h X+c k ∧ r*k ≤ score S) ∨
           (∃ a ∈ L, h S+D+1 ≤ h X+c k ∧ r*k ≤ score (pre a S)) ∨
           (∃ a ∈ L, h S+1 ≤ h X+min D (c k) ∧ k < (pre a S).card))


/-- A descending chain has an equality by the dimension bound.
A large initial drop shortens the bound on the first equality. -/
lemma level_stop {E : Type} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    (W : ℕ → Submodule ℚ E) (anti : Antitone W) :
    ∃ d, d ≤ Module.finrank ℚ (W 0) ∧ d ≤ Module.finrank ℚ (W 1)+1 ∧ W d = W (d+1) := by
  by_contra! none
  let m := min (Module.finrank ℚ (W 0)) (Module.finrank ℚ (W 1)+1)
  have strict (j : ℕ) (hj : j ≤ m) : Module.finrank ℚ (W (j+1)) < Module.finrank ℚ (W j) := by
    obtain ⟨l,r⟩ := le_min_iff.mp hj
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (anti (Nat.le_succ _)) (Ne.symm (none j l r)))
  have bound (i k : ℕ) (ik : i+k ≤ m+1) :
      Module.finrank ℚ (W (i+k))+k ≤ Module.finrank ℚ (W i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have a := strict (i+k) (by omega)
      refine le_trans ?_ (ih (by omega))
      change Module.finrank ℚ (W (i+k+1)) + (k+1) ≤ Module.finrank ℚ (W (i+k))+k
      omega
  have a := bound 0 (m+1) (by omega)
  have b := bound 1 m (by omega)
  unfold m at *
  omega
section
variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable (h : Finset Q → ℕ)

omit [Fintype Q] in
lemma cost_comp {f g : Q → Q} {a b : ℕ}
    (hf : ∀ S, h S ≤ h (S.image f)+a) (hg : ∀ S, h S ≤ h (S.image g)+b)
    (S : Finset Q) : h S ≤ h (S.image (g ∘ f))+(a+b) := by
  have u := hf S
  have v := hg (S.image f)
  rw [image_image] at v
  omega

lemma backward (mono : Monotone h) {f : Q → Q} {d : ℕ}
    (hf : ∀ S, h S ≤ h (S.image f)+d) (S : Finset Q) :
    h (univ.filter (fun q => f q ∈ S)) ≤ h S+d := by
  refine (hf _).trans (Nat.add_le_add_right (mono ?_) _)
  intro a ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
  exact (mem_filter.mp hq).2

lemma first_pair (hz : ∀ S, h S = 0 ↔ S.card ≤ 1)
    (down : ∀ S : Finset Q, 1 < S.card → ∃ f : Q → Q,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) (hn : 2 ≤ Fintype.card Q) :
    ∃ S : Finset Q, S.card = 2 ∧ h S ≤ 1 := by
  classical
  have : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨a,b,ne⟩ := exists_pair_ne Q
  let S : Finset Q := {a,b}
  have hc : S.card = 2 := card_pair ne
  have ex : ∃ k : ℕ, ∃ A : Finset Q, A.card = 2 ∧ h A = k := ⟨_,S,hc,rfl⟩
  obtain ⟨A,hA,ha⟩ := Nat.find_spec ex
  obtain ⟨f,hf,lt⟩ := down A (by omega)
  refine ⟨A,hA,?_⟩
  by_cases he : (A.image f).card ≤ 1
  · exact (hf A).trans (by rw [(hz _).mpr he])
  have hx := card_image_le (s := A) (f := f)
  have cmp := Nat.find_min' ex ⟨A.image f,by omega,rfl⟩
  omega

omit [Fintype Q] in
/-- Path layers store maps as functions, keeping only the length bound. -/
lemma paths :
    ∃ A : ℕ → Set (Q → Q), A 0 = {id} ∧
      (∀ i f, f ∈ A (i+1) ↔ ∃ b ∈ A i, ∃ a : Q → Q,
        (∀ S, h S ≤ h (S.image a)+1) ∧ f=a ∘ b) ∧
      (∀ i, id ∈ A i) ∧ Monotone A ∧
      ∀ i, ∀ f ∈ A i, ∀ S, h S ≤ h (S.image f)+i := by
  let A : ℕ → Set (Q → Q) := Nat.rec {id} (fun _ U =>
    {f | ∃ b ∈ U, ∃ a : Q → Q, (∀ S, h S ≤ h (S.image a)+1) ∧ f=a ∘ b})
  have step (i) (f) : f ∈ A (i+1) ↔ ∃ b ∈ A i, ∃ a : Q → Q,
      (∀ S, h S ≤ h (S.image a)+1) ∧ f=a ∘ b := Iff.rfl
  have mono : Monotone A := monotone_nat_of_le_succ fun i f hf =>
    (step i f).mpr ⟨f,hf,id,by intro S;simp,rfl⟩
  refine ⟨A,rfl,step,fun i => mono (Nat.zero_le i) (show id ∈ A 0 from rfl),mono,?_⟩
  intro i
  induction i with
  | zero =>
    intro f hf S
    have : f=id := hf
    simp [this]
  | succ i ih =>
    intro f hf
    obtain ⟨b,hb,a,ha,rfl⟩ := (step _ _).mp hf
    exact cost_comp h (ih b hb) ha

lemma escape (down : ∀ S : Finset Q, 1 < S.card → ∃ f : Q → Q,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S)
    (P : ℕ → Set (Q → Q)) (d : ℕ) (ident : id ∈ P d)
    (extend : ∀ b ∈ P d, ∀ a : Q → Q, (∀ S, h S ≤ h (S.image a)+1) → a ∘ b ∈ P (d+1))
    (stable : ∀ v : Q → ℚ, (∀ f ∈ P d,
      ∑ i, v (f i) = 0) → ∀ f ∈ P (d+1),
      ∑ i, v (f i) = 0)
    (v : Q → ℚ) (nz : ∀ i, v i ≠ 0)
    (flat : ∀ f ∈ P d, ∑ i, v (f i) = 0)
    (hn : 0 < Fintype.card Q) : False := by
  classical
  have all (g : Q → Q) : (∀ t : Q → ℚ, (∀ f ∈ P d,
      ∑ i, t (f i) = 0) → ∑ i, t (g i) = 0) → False := by
    induction he : h (univ.image g) using Nat.strong_induction_on generalizing g with
    | h k ih =>
      intro vanish
      by_cases sm : (univ.image g).card ≤ 1
      · obtain ⟨a⟩ := Fintype.card_pos_iff.mp hn
        have e (i : Q) : g i = g a :=
          card_le_one.mp sm _ (mem_image_of_mem g (mem_univ _)) _ (mem_image_of_mem g (mem_univ _))
        have z := vanish v flat
        have u : (∑ i, v (g i)) = ∑ _i : Q, v (g a) := sum_congr rfl (fun i _ => by rw [e i])
        rw [u,sum_const,card_univ,nsmul_eq_mul] at z
        exact (mul_ne_zero (by exact_mod_cast hn.ne') (nz _)) z
      obtain ⟨a,ha,lt⟩ := down _ (by omega : 1 < (univ.image g).card)
      rw [image_image] at lt
      refine ih _ (lt.trans_eq he) (a ∘ g) rfl ?_
      intro t ht
      exact vanish (fun q => t (a q)) (fun b hb => stable t ht (a ∘ b) (extend b hb a ha))
  exact all id (fun t ht => ht id ident)

lemma finite_tests (G : Set (Q → Q) → Submodule ℚ (Q → ℚ))
    (mem : ∀ A v, v ∈ G A ↔ ∀ f ∈ A, ∑ i, v (f i) = 0)
    (A : Set (Q → Q)) (hid : id ∈ A) :
    ∃ F : Finset (Q → Q), (↑F : Set (Q → Q)) ⊆ A ∧
      F.card + Module.finrank ℚ (G A) ≤ Module.finrank ℚ (G {id}) ∧
      G (insert id (↑F : Set (Q → Q))) = G A := by
  classical
  have anti : Antitone G := by
    intro B D le v hv
    exact (mem _ _).mpr (fun f hf => (mem _ _).mp hv _ (le hf))
  have pick (B : Finset (Q → Q)) (hb : (↑B : Set (Q → Q)) ⊆ A) :
      ∃ F : Finset (Q → Q), (↑F : Set (Q → Q)) ⊆ A ∧
        F.card + Module.finrank ℚ (G A) ≤ B.card + Module.finrank ℚ (G (insert id (↑B : Set (Q → Q)))) ∧
        G (insert id (↑F : Set (Q → Q))) = G A := by
    induction ek : Module.finrank ℚ (G (insert id (↑B : Set (Q → Q)))) using Nat.strong_induction_on generalizing B with
    | h k ih =>
      let U : Set (Q → Q) := insert id ↑B
      have sub : U ⊆ A := Set.insert_subset hid hb
      by_cases eq : G U = G A
      · exact ⟨B,hb,by rw [←eq];exact le_of_eq (congrArg (B.card + ·) ek),eq⟩
      have bad : ¬ G U ≤ G A := fun le => eq (le_antisymm le (anti sub))
      obtain ⟨v,hv,ha⟩ := Set.not_subset.mp (show ¬(G U : Set (Q → ℚ)) ⊆ G A from bad)
      rw [SetLike.mem_coe,mem] at ha
      push Not at ha
      obtain ⟨f,hf,hn⟩ := ha
      have new : f ∉ B := fun hs => hn ((mem _ _).mp hv _ (Set.mem_insert_of_mem _ hs))
      let D := insert f B
      have hd : (↑D : Set (Q → Q)) ⊆ A := by
        simpa only [D,coe_insert] using Set.insert_subset hf hb
      have low : G (insert id (↑D : Set (Q → Q))) < G U := by
        apply lt_of_le_not_ge
        · apply anti
          simp only [U,D,coe_insert]
          exact Set.insert_subset_insert (Set.subset_insert _ _)
        · intro le
          exact hn ((mem _ _).mp (le hv) _ (by simp [D]))
      have e := Submodule.finrank_lt_finrank_of_lt low
      change Module.finrank ℚ (G U) = k at ek
      obtain ⟨F,hF,hc,he⟩ := ih _ (e.trans_eq ek) D hd rfl
      have card : D.card = B.card+1 := card_insert_of_notMem new
      exact ⟨F,hF,by omega,he⟩
  obtain ⟨F,hF,hc,he⟩ := pick ∅ (by simp)
  refine ⟨F,hF,?_,he⟩
  have e : insert id (↑(∅ : Finset (Q → Q)) : Set (Q → Q)) = {id} := by ext; simp
  rw [e,card_empty,zero_add] at hc
  exact hc


/-- A single list of fewer than n maps, each costing less than n,
detects a change on every nonempty proper subset. Two independent
first-step constraints shorten the common length bound by one. -/
lemma short_tests (down : ∀ S : Finset Q, 1 < S.card → ∃ f : Q → Q,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S)
    (A : ℕ → Set (Q → Q)) (ident : ∀ j, id ∈ A j) (incl : Monotone A)
    (extend : ∀ i, ∀ b ∈ A i, ∀ a : Q → Q, (∀ S, h S ≤ h (S.image a)+1) → a ∘ b ∈ A (i+1))
    (hn : 0 < Fintype.card Q) :
    ∃ (d : ℕ) (F : Finset (Q → Q)), d < Fintype.card Q ∧ F.card < Fintype.card Q ∧
      ((∃ (b a : Q → Q) (u v : Q → ℚ), (∀ T, h T ≤ h (T.image b)+1) ∧
        (∀ T, h T ≤ h (T.image a)+1) ∧
        ∑ i, u i = 0 ∧ ∑ i, u (b i) ≠ 0 ∧ ∑ i, v i = 0 ∧
        ∑ i, v (b i) = 0 ∧ ∑ i, v (a i) ≠ 0) → d+1 < Fintype.card Q) ∧
      (↑F : Set (Q → Q)) ⊆ A d ∧
      (∀ S : Finset Q, 0<S.card → S.card < Fintype.card Q →
        ∃ f ∈ F, (univ.filter (fun i => f i ∈ S)).card ≠ S.card) := by
  classical
  let G (A : Set (Q → Q)) : Submodule ℚ (Q → ℚ) := {
    carrier := {v | ∀ f ∈ A, ∑ i, v (f i) = 0}
    zero_mem' := by simp
    add_mem' := by
      intro u v hu hv f hf
      simp only [Pi.add_apply, sum_add_distrib,hu f hf,hv f hf,add_zero]
    smul_mem' := by
      intro r u hu f hf
      simp only [Pi.smul_apply,smul_eq_mul,←mul_sum,hu f hf,mul_zero] }
  have mem (A : Set (Q → Q)) (v : Q → ℚ) : v ∈ G A ↔ ∀ f ∈ A, ∑ i, v (f i) = 0 := Iff.rfl
  have anti : Antitone G := by
    intro B D le v hv
    exact (mem _ _).mpr (fun f hf => (mem _ _).mp hv _ (le hf))
  have proper : G {id} ≠ ⊤ := by
    intro e
    have u : (fun _ => (1:ℚ)) ∈ G {id} := e ▸ Submodule.mem_top
    have a := (mem _ _).mp u id rfl
    simp at a
    omega
  have gap : Module.finrank ℚ (G {id}) < Fintype.card Q := by
    have w := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
    simpa only [finrank_top,Module.finrank_pi] using w
  have short := Submodule.finrank_mono (anti (Set.singleton_subset_iff.mpr (ident 0)))
  obtain ⟨d,dim,nextD,eq⟩ := level_stop (fun i => G (A i)) (fun {a b} le => anti (incl le))
  obtain ⟨F,hF,hc,he⟩ := finite_tests G mem (A d) (ident d)
  have stable (v : Q → ℚ) (hf : ∀ f ∈ A d, ∑ i, v (f i)=0) :
      ∀ f ∈ A (d+1), ∑ i, v (f i)=0 :=
    (mem _ _).mp (eq ▸ (mem _ _).mpr hf)
  have shortened (s : ∃ (b a : Q → Q) (u v : Q → ℚ), (∀ T, h T ≤ h (T.image b)+1) ∧
        (∀ T, h T ≤ h (T.image a)+1) ∧
        ∑ i, u i = 0 ∧ ∑ i, u (b i) ≠ 0 ∧ ∑ i, v i = 0 ∧
        ∑ i, v (b i) = 0 ∧ ∑ i, v (a i) ≠ 0) : d+1 < Fintype.card Q := by
    obtain ⟨b,a,u,v,hb,ha,hu,ub,hv,vb,va⟩ := s
    let X : Set (Q → Q) := {id,b}
    have le : X ⊆ A 1 := by
      intro f hf
      rcases hf with rfl|e
      · exact ident 1
      · have : f=b := e
        rw [this]
        exact extend 0 id (ident 0) b hb
    have l : G X < G {id} := by
      apply lt_of_le_not_ge (anti (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
      intro t
      have orig : u ∈ G {id} := (mem _ _).mpr (by simpa using hu)
      exact ub ((mem _ _).mp (t orig) b (by simp))
    have l' : G (A 1) < G X := by
      apply lt_of_le_not_ge (anti le)
      intro t
      have prev : v ∈ G X := (mem _ _).mpr (by simp [X,hv,vb])
      have hA : a ∈ A 1 := extend 0 id (ident 0) a ha
      exact va ((mem _ _).mp (t prev) _ hA)
    have c := Submodule.finrank_lt_finrank_of_lt l
    have c' := Submodule.finrank_lt_finrank_of_lt l'
    omega
  refine ⟨d,F,dim.trans_lt (short.trans_lt gap),by omega,shortened,hF,?_⟩
  intro S hS lt
  by_contra! bad
  let v := fun i => (if i ∈ S then (Fintype.card Q : ℚ) else 0) - S.card
  have nz (i) : v i ≠ 0 := by
    unfold v
    split
    · exact sub_ne_zero.mpr (by exact_mod_cast ne_of_gt lt)
    · exact sub_ne_zero.mpr (by exact_mod_cast hS.ne)
  apply escape h down A d (ident d) (extend d) stable v nz _ hn
  apply (mem _ _).mp
  rw [←he,mem]
  intro f hf
  have e : (univ.filter (fun i => f i ∈ S)).card = S.card := by
    rcases hf with rfl|hf
    · simp
    · exact bad f hf
  unfold v
  rw [sum_sub_distrib,←sum_filter,sum_const,sum_const,e,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,mul_comm,sub_self]

/-- Preimage discrepancies become zero-sum rational tests by centering. -/
lemma centered (hn : 0 < Fintype.card Q) (S : Finset Q) :
    ∃ u : Q → ℚ, ∑ i, u i = 0 ∧
      ∀ a : Q → Q, ∑ i, u (a i) =
        ((univ.filter (fun i => a i ∈ S)).card : ℚ) - S.card := by
  let u := fun i => (if i ∈ S then (1:ℚ) else 0) - S.card/(Fintype.card Q : ℚ)
  have eq (a : Q → Q) : ∑ i, u (a i) =
      ((univ.filter (fun i => a i ∈ S)).card : ℚ) - S.card := by
    have hq : (Fintype.card Q : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold u
    rw [sum_sub_distrib,sum_boole,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hq]
  refine ⟨u,?_,eq⟩
  simpa using eq id

lemma profile_dichotomy (hn : 0 < Fintype.card Q)
    (K : Finset Q)
    (sinks : ∀ a : Q → Q, (∀ T, h T ≤ h (T.image a)+1) →
      (univ.filter (fun i => a i ∈ K)).card ≤ K.card)
    (b : Q → Q) (loss : (univ.filter (fun i => b i ∈ K)).card < K.card) :
    (∀ a : Q → Q, (∀ T, h T ≤ h (T.image a)+1) →
      (∀ S : Finset Q, (univ.filter (fun i => a i ∈ S)).card = S.card) ∨
      (∀ S : Finset Q, (univ.filter (fun i => a i ∈ S)).card =
        (univ.filter (fun i => b i ∈ S)).card)) ∨
    (∃ (a : Q → Q) (v : Q → ℚ), (∀ T, h T ≤ h (T.image a)+1) ∧
      ∑ i, v i = 0 ∧ ∑ i, v (b i) = 0 ∧ ∑ i, v (a i) ≠ 0) := by
  classical
  have missing : ¬ Function.Surjective b := by
    intro sur
    have sub : K ⊆ (univ.filter (fun i => b i ∈ K)).image b := by
      intro p hp
      obtain ⟨x,rfl⟩ := sur p
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hp⟩)
    exact loss.not_ge ((card_le_card sub).trans card_image_le)
  unfold Function.Surjective at missing
  push Not at missing
  obtain ⟨q,hq⟩ := missing
  obtain ⟨v,sumv,ev⟩ := centered hn {q}
  have vb : ∑ i, v (b i) = -1 := by simp [ev,hq]
  by_cases ex : ∃ (a : Q → Q) (w : Q → ℚ), (∀ T, h T ≤ h (T.image a)+1) ∧
      ∑ i, w i = 0 ∧ ∑ i, w (b i) = 0 ∧ ∑ i, w (a i) ≠ 0
  · exact Or.inr ex
  left
  intro a ha
  let j := (univ.filter (fun i => a i ∈ ({q} : Finset Q))).card
  have va : ∑ i, v (a i) = j-1 := by rw [ev,card_singleton];simp [j]
  have P (S : Finset Q) : ((univ.filter (fun i => a i ∈ S)).card : ℚ) - S.card =
      (((univ.filter (fun i => b i ∈ S)).card : ℚ) - S.card)*(1-j) := by
    obtain ⟨u,su,eu⟩ := centered hn S
    let d := ∑ i, u (b i)
    let w := fun i => u i + d*v i
    have sw : ∑ i, w i = 0 := by simp [w,sum_add_distrib,←mul_sum,su,sumv]
    have wb : ∑ i, w (b i) = 0 := by
      unfold w
      rw [sum_add_distrib,←mul_sum,vb]
      unfold d
      ring
    have wa : ∑ i, w (a i) = 0 := by
      by_contra ne
      exact ex ⟨a,w,ha,sw,wb,ne⟩
    unfold w at wa
    rw [sum_add_distrib,←mul_sum,va] at wa
    rw [←eu,←eu b]
    unfold d at wa
    linarith
  have cap : j ≤ 1 := by
    by_contra! high
    have jQ : (1:ℚ) < j := by exact_mod_cast high
    have y : ((univ.filter (fun i => b i ∈ K)).card : ℚ) < K.card := by exact_mod_cast loss
    have z : ((univ.filter (fun i => a i ∈ K)).card : ℚ) ≤ K.card := by exact_mod_cast sinks a ha
    have u := mul_pos_of_neg_of_neg (sub_neg.mpr y) (sub_neg.mpr jQ)
    linarith [P K]
  rcases (show j=0 ∨ j=1 by omega) with e|e
  · right
    intro S
    have eq := P S
    simp only [e,Nat.cast_zero,sub_zero,mul_one,sub_left_inj] at eq
    exact_mod_cast eq
  · left
    intro S
    have eq := P S
    simp only [e,Nat.cast_one,sub_self,mul_zero,sub_eq_zero] at eq
    exact_mod_cast eq

/-- Without a one-sided cut, every first change can be made an increase.
This applies in particular when the one-letter preimage counts average
to the original cardinality with all letters given positive weights. -/
lemma two_sided (mono : Monotone h)
    (A : ℕ → Set (Q → Q)) (base : A 0 = {id})
    (step : ∀ i f, f ∈ A (i+1) ↔ ∃ b ∈ A i, ∃ a : Q → Q,
      (∀ S, h S ≤ h (S.image a)+1) ∧ f=a ∘ b)
    (bal : ¬ ∃ K : Finset Q, 0<K.card ∧ K.card < Fintype.card Q ∧
      (∀ a : Q → Q, (∀ T, h T ≤ h (T.image a)+1) →
        (univ.filter (fun i => a i ∈ K)).card ≤ K.card) ∧
      ∃ b : Q → Q, (∀ T, h T ≤ h (T.image b)+1) ∧
        (univ.filter (fun i => b i ∈ K)).card < K.card)
    (d : ℕ) (S : Finset Q) (hs : 0 < S.card) (lt : S.card < Fintype.card Q)
    (change : ∃ f ∈ A d, (univ.filter (fun i => f i ∈ S)).card ≠ S.card) :
    ∃ U : Finset Q, S.card < U.card ∧ h U ≤ h S+d := by
  induction d generalizing S with
  | zero =>
    rw [base] at change
    simp at change
  | succ d ih =>
    by_cases now : ∃ a : Q → Q, (∀ T, h T ≤ h (T.image a)+1) ∧
        S.card < (univ.filter (fun i => a i ∈ S)).card
    · obtain ⟨a,ha,grow⟩ := now
      exact ⟨_, grow, (backward h mono ha S).trans (by omega)⟩
    push Not at now
    obtain ⟨f,hf,ne⟩ := change
    obtain ⟨b,hb,a,ha,rfl⟩ := (step _ _).mp hf
    let K := univ.filter (fun i => a i ∈ S)
    have eq : K.card = S.card := (now a ha).eq_of_not_lt
      (fun less => bal ⟨S,hs,lt,now,a,ha,less⟩)
    have ch : (univ.filter (fun i => b i ∈ K)).card ≠ K.card := by
      rw [eq]
      simpa [Function.comp_def,K] using ne
    obtain ⟨U,big,ht⟩ := ih K (eq.symm ▸ hs) (eq.symm ▸ lt) ⟨b,hb,ch⟩
    have z : h K ≤ h S+1 := backward h mono ha S
    exact ⟨U,eq ▸ big,by omega⟩

/-- Include the identity among the tests. If not all inverse images
stay below the budget, one has more than k elements. Equality at k
suffices because the tests detect a change on every proper k-set. -/
lemma weighted_jump (mono : Monotone h) {d : ℕ} (F : Finset (Q → Q))
    (cost : ∀ f ∈ F, ∀ A, h A ≤ h (A.image f)+d)
    (detect : ∀ S : Finset Q, 0<S.card → S.card < Fintype.card Q →
      ∃ f ∈ F, (univ.filter (fun i => f i ∈ S)).card ≠ S.card)
    (w : (Q → Q) → ℕ) (wcost : ∀ f, 0 < w f → ∀ A, h A ≤ h (A.image f)+d)
    (k : ℕ) (hk : 0 < k) (kn : k < Fintype.card Q) (A : Finset Q)
    (enough : (F.card+1+(∑ f, w f))*k ≤
      A.card + (∑ f ∈ F, (univ.filter (fun i => f i ∈ A)).card) +
        ∑ f, w f * (univ.filter (fun i => f i ∈ A)).card) :
    ∃ U : Finset Q, k < U.card ∧ h U ≤ h A+d := by
  by_cases big : k < A.card
  · exact ⟨A,big,Nat.le_add_right _ _⟩
  by_cases high : ∃ f, 0 < w f ∧ k < (univ.filter (fun i => f i ∈ A)).card
  · obtain ⟨f,hf,gt⟩ := high
    exact ⟨_,gt,backward h mono (wcost f hf) A⟩
  push Not at high
  have upper : (∑ f, w f * (univ.filter (fun i => f i ∈ A)).card) ≤ (∑ f, w f)*k := by
    rw [sum_mul]
    apply sum_le_sum
    intro f _
    rcases Nat.eq_zero_or_pos (w f) with e|p
    · simp [e]
    · exact Nat.mul_le_mul_left _ (high _ p)
  rw [add_mul,add_mul,one_mul] at enough
  have grow : ∃ f ∈ F, k < (univ.filter (fun i => f i ∈ A)).card := by
    by_contra! small
    have u := sum_le_sum small
    rw [sum_const,smul_eq_mul] at u
    have eq : A.card = k := by omega
    obtain ⟨f,hf,ne⟩ := detect A (by omega) (by omega)
    have v := sum_lt_sum small ⟨f,hf,lt_of_le_of_ne (small f hf) (by omega)⟩
    rw [sum_const,smul_eq_mul] at v
    omega
  obtain ⟨f,hf,e⟩ := grow
  exact ⟨_,e,backward h mono (cost f hf) A⟩

omit [DecidableEq Q] in
lemma minima (mono : Monotone h) :
    ∃ m : ℕ → ℕ, ∀ k ≤ Fintype.card Q,
      (∃ S : Finset Q, S.card=k ∧ h S=m k) ∧
      ∀ Y : Finset Q, k ≤ Y.card → m k ≤ h Y := by
  classical
  let m := fun k => sInf {t | ∃ S : Finset Q, S.card=k ∧ h S=t}
  refine ⟨m,?_⟩
  intro k hk
  have ex : ∃ t, ∃ S : Finset Q, S.card=k ∧ h S=t := by
    obtain ⟨S,hs⟩ := powersetCard_nonempty.mpr (show k ≤ (univ : Finset Q).card by simpa)
    exact ⟨h S,S,(mem_powersetCard.mp hs).2,rfl⟩
  refine ⟨Nat.sInf_mem ex,?_⟩
  intro Y hy
  obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr hy
  obtain ⟨sub,c⟩ := mem_powersetCard.mp hA
  exact (Nat.sInf_le (s := {t | ∃ S : Finset Q, S.card=k ∧ h S=t}) ⟨A,c,rfl⟩).trans (mono sub)

lemma telescope {n : ℕ} (hn : 2 ≤ n) (m c : ℕ → ℕ) (start : m 2 ≤ 1)
    (step : ∀ k, 2 ≤ k → k<n → m (k+1) ≤ m k+c k)
    (budget : (∑ i ∈ range (n-2), c (i+2)) ≤ n*(n-2)) : m n ≤ (n-1)^2 := by
  have run (j : ℕ) (hj : j+2 ≤ n) :
      m (j+2) ≤ 1+∑ i ∈ range j, c (i+2) := by
    induction j with
    | zero => simpa
    | succ j ih =>
      have b := step (j+2) (by omega) (by omega)
      specialize ih (by omega)
      rw [sum_range_succ,show j+1+2=j+2+1 by omega]
      omega
  have z := run (n-2) (by omega)
  rw [Nat.sub_add_cancel hn] at z
  have e : (n-1)^2 = 1+n*(n-2) := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hn
    rw [ha,show 2+a-1=a+1 by omega,show 2+a-2=a by omega]
    ring
  omega

lemma from_prices (mono : Monotone h) (hz : ∀ S, h S = 0 ↔ S.card ≤ 1)
    (down : ∀ S : Finset Q, 1 < S.card → ∃ f : Q → Q,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) (n : ℕ) (card : Fintype.card Q = n) (hn : 2 ≤ n)
    (c : ℕ → ℕ) (budget : (∑ i ∈ range (n-2), c (i+2)) ≤ n*(n-2))
    (inc : ∀ k, 2 ≤ k → k < n → ∀ X : Finset Q, X.card=k →
      ∃ U : Finset Q, k < U.card ∧ h U ≤ h X+c k) :
    h univ ≤ (n-1)^2 := by
  obtain ⟨m,opt⟩ := minima h mono
  obtain ⟨A,ha,small⟩ := first_pair h hz down (by omega)
  have start : m 2 ≤ 1 := ((opt 2 (by omega)).2 A ha.ge).trans small
  have eq : m n = h univ := by
    obtain ⟨S,hs,v⟩ := (opt n card.ge).1
    have same : S = univ := eq_univ_of_card S (hs.trans (card_univ.trans card).symm)
    exact v.symm.trans (congrArg h same)
  rw [←eq]
  apply telescope hn m c start _ budget
  intro k hk kn
  obtain ⟨X,hX,valX⟩ := (opt k (by omega)).1
  obtain ⟨U,hu,valU⟩ := inc k hk kn X hX
  rw [←valX]
  exact ((opt (k+1) (by omega)).2 U hu).trans valU

lemma payable (mono : Monotone h) (hz : ∀ S, h S = 0 ↔ S.card ≤ 1)
    (down : ∀ S : Finset Q, 1 < S.card → ∃ f : Q → Q,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) (n : ℕ) (card : Fintype.card Q = n) (hn : 2 ≤ n)
    (D : ℕ) (L : Set (Q → Q)) (one : ∀ a ∈ L, ∀ T, h T ≤ h (T.image a)+1)
    (P : ℕ → Set (Q → Q)) (cost : ∀ f ∈ P D, ∀ A, h A ≤ h (A.image f)+D)
    (F : Finset (Q → Q)) (sub : (↑F : Set (Q → Q)) ⊆ P D)
    (detect : ∀ S : Finset Q, 0<S.card → S.card<n →
      ∃ f ∈ F, (univ.filter (fun i => f i ∈ S)).card ≠ S.card)
    (prices : let pre := fun (f : Q → Q) (S : Finset Q) => univ.filter (fun i => f i ∈ S)
    ∃ (c : ℕ → ℕ) (w : (Q → Q) → ℕ),
      (∀ f, 0 < w f → f ∈ P D) ∧
      (∑ i ∈ range (n-2), c (i+2)) ≤ n*(n-2) ∧
      let r := F.card+1+(∑ f, w f)
      let score := fun S : Finset Q =>
        S.card + (∑ f ∈ F, (pre f S).card) + ∑ f, w f*(pre f S).card
      ∀ k, 2 ≤ k → k < n → ∀ X : Finset Q, X.card=k →
        ∃ S : Finset Q, S.card ≤ k ∧
          ((h S+D ≤ h X+c k ∧ r*k ≤ score S) ∨
           (∃ a ∈ L, h S+D+1 ≤ h X+c k ∧ r*k ≤ score (pre a S)) ∨
           (∃ a ∈ L, h S+1 ≤ h X+min D (c k) ∧ k < (pre a S).card))) :
    h univ ≤ (n-1)^2 := by
  obtain ⟨c,w,wP,budget,good⟩ := prices
  apply from_prices h mono hz down n card hn c budget
  intro k hk kn X hx
  have jump := weighted_jump h mono F (fun f hf => cost f (sub hf))
    (fun S hs lt => detect S hs (lt.trans_eq card)) w (fun f hf => cost f (wP f hf))
    k (by omega) (by omega)
  obtain ⟨S,_,ok⟩ := good k hk kn X hx
  rcases ok with ⟨e,hit⟩ | ⟨a,ha,e,hit⟩ | ⟨a,ha,e,hit⟩
  · obtain ⟨U,hu,m⟩ := jump S hit
    exact ⟨U,hu,m.trans e⟩
  · obtain ⟨U,hu,m⟩ := jump _ hit
    have b := backward h mono (one a ha) S
    exact ⟨U,hu,m.trans ((Nat.add_le_add_right b D).trans (by omega))⟩
  · exact ⟨_,hit,(backward h mono (one a ha) S).trans (by omega)⟩

lemma no_cut_bound (mono : Monotone h) (hz : ∀ S, h S = 0 ↔ S.card ≤ 1)
    (down : ∀ S : Finset Q, 1 < S.card → ∃ f : Q → Q,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) (n : ℕ) (card : Fintype.card Q = n) (hn : 2 ≤ n)
    (bal : ¬ ∃ K : Finset Q, 0<K.card ∧ K.card < Fintype.card Q ∧
      (∀ a : Q → Q, (∀ T, h T ≤ h (T.image a)+1) →
        (univ.filter (fun i => a i ∈ K)).card ≤ K.card) ∧
      ∃ b : Q → Q, (∀ T, h T ≤ h (T.image b)+1) ∧
        (univ.filter (fun i => b i ∈ K)).card < K.card)
    (A : ℕ → Set (Q → Q)) (base : A 0 = {id})
    (step : ∀ i f, f ∈ A (i+1) ↔ ∃ b ∈ A i, ∃ a : Q → Q,
      (∀ S, h S ≤ h (S.image a)+1) ∧ f=a ∘ b)
    (d : ℕ) (hd : d<n)
    (hit : ∀ S : Finset Q, 0<S.card → S.card<n →
      ∃ f ∈ A d, (univ.filter (fun i => f i ∈ S)).card ≠ S.card) :
    h univ ≤ (n-1)^2 := by
  apply from_prices h mono hz down n card hn (fun _ => d)
  · rw [sum_const,card_range,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_right _ hd.le
  intro k hk kn X hx
  have p : 0 < X.card := by omega
  rw [←hx]
  exact two_sided h mono A base step bal d X p (by omega) (hit X p (by omega))
end


theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R1.H1 := by
  intro h₁ h₂ n hn h hz mono hb down rank nc
  let Q := Fin n
  let L := {a : Q → Q | ∀ T, h T ≤ h (T.image a)+1}
  let pre := fun (f : Q → Q) (S : Finset Q) => univ.filter (fun i => f i ∈ S)
  have idL : id ∈ L := by intro S; simp
  have card : Fintype.card Q = n := Fintype.card_fin n
  have pos : 0 < Fintype.card Q := by omega
  obtain ⟨P,p0,step,ident,incl,cost⟩ := paths h
  have grow (i) (b) (hb : b ∈ P i) (a : Q → Q) (ha : a ∈ L) : a ∘ b ∈ P (i+1) :=
    (step _ _).mpr ⟨b,hb,a,ha,rfl⟩
  obtain ⟨d,F,hd,hF,save,sub,hit⟩ := short_tests h down P ident incl grow pos
  rw [card] at hd hF
  have det (S : Finset Q) (hs : 0<S.card) (lt : S.card<n) :
      ∃ f ∈ F, (pre f S).card ≠ S.card := hit S hs (lt.trans_eq card.symm)
  by_cases cut : ∃ K : Finset Q, 0<K.card ∧ K.card < Fintype.card Q ∧
      (∀ a ∈ L, (pre a K).card ≤ K.card) ∧ ∃ b ∈ L, (pre b K).card < K.card
  case neg =>
    refine no_cut_bound h mono hz down n card (by omega) cut P p0 step d hd ?_
    intro S hs lt
    obtain ⟨f,hf,hne⟩ := det S hs lt
    exact ⟨f,sub hf,hne⟩
  obtain ⟨K,hk,kn,sinks,b,hbL,loss⟩ := cut
  rw [card] at kn
  have down' (S : Finset Q) (hs : 1<S.card) (_ : S.card<n) :
      ∃ a ∈ L, h (S.image a)<h S := down S hs
  have price (a : Q → Q) (ha : a ∈ L) : ∀ T, h T ≤ h (T.image a)+1 := ha
  by_cases common : (∀ a ∈ L, (∀ S, (pre a S).card = S.card) ∨
      (∀ S, (pre a S).card = (pre b S).card))
  · have bound : (↑F : Set (Q → Q)) ⊆ P (n-1) := sub.trans (incl (by omega))
    apply payable h mono hz down n card (by omega) (n-1) L price P (cost _) F bound det
    exact h₁ n hn L h idL (fun S _ => hz S) (fun _ _ _ he => mono he)
      (fun S _ => hb S) (fun a ha S _ => price a ha S) down' rank nc K b hk kn hbL
      sinks loss common P p0 step F hF bound det
  · obtain ⟨a,v,ha,sv,vb,va⟩ := (profile_dichotomy h pos K sinks b loss).resolve_left common
    obtain ⟨u,su,eu⟩ := centered pos K
    have neq : ∑ i, u (b i) ≠ 0 := by
      rw [eu]
      exact sub_ne_zero.mpr (by exact_mod_cast ne_of_lt loss)
    have shorter := save ⟨b,a,u,v,hbL,ha,su,neq,sv,vb,va⟩
    rw [Fintype.card_fin] at shorter
    have bound : (↑F : Set (Q → Q)) ⊆ P (n-2) := sub.trans (incl (by omega))
    apply payable h mono hz down n card (by omega) (n-2) L price P (cost _) F bound det
    exact h₂ n hn L h idL (fun S _ => hz S) (fun _ _ _ he => mono he)
      (fun S _ => hb S) (fun a ha S _ => price a ha S) down' rank nc K b hk kn hbL
      sinks loss common P p0 step F hF bound det

end OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R1_H1_R1
