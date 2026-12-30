import OMAReductions.R_CernyConjecture_cerny_conjecture_R2_H2_R1

/-!
# Černý and small fibres of quotients

A reduction to strongly connected binary machines. If a smaller quotient has
a short reset, steer it into any chosen fibre. For a quotient with k states,
two states in the same fibre merge in at most d(d+1)/2 steps, where d = n-k.
We count both orientations of the pairs on a shortest merging path, coding
all fibre representatives by a single extra symbol.

In particular a minimal counterexample has no proper quotient with a fibre
of size at most three. We exclude even a short word mapping a fibre into
three states. The sink reduction is classical, cf. M. Volkov, Synchronizing
Finite Automata, lecture VI, and the closed-set reduction in this project.
-/

-- Reduction CernyConjecture.cerny_conjecture.R2.H2.R1.H1.R2
-- Credit: @GTXFerrari

namespace OMA.R_CernyConjecture_cerny_conjecture_R2_H2_R1_H1_R2

open Finset
open scoped Classical

/-- At least one of the two letters permutes the states. -/
def H1 : Prop :=
  ∀ {σ : Type} [Fintype σ] (M : DFA Bool σ), M.IsSynchronizing →
    (∀ x y, ∃ w, M.evalFrom x w = y) →
    (¬ ∀ y : σ, Nat.card {p : σ × Bool // M.step p.1 p.2 = y} = 2) →
    (∃ b : Bool, Function.Bijective (fun x => M.step x b)) →
    (∀ {τ : Type} [Fintype τ] (A : DFA Bool τ) (f : σ → τ), Function.Surjective f →
      (∀ x b, f (M.step x b) = A.step (f x) b) →
      2 ≤ Fintype.card τ → Fintype.card τ < Fintype.card σ →
      ∀ (t : τ) (w : List Bool),
        w.length + (Fintype.card τ - 1) ≤
          (Fintype.card σ - Fintype.card τ) * (2 * Fintype.card τ - 3) →
        ∀ x y z : σ, f x = f y → f y = f z → ∃ q, f q = t ∧
          M.evalFrom q w ≠ x ∧ M.evalFrom q w ≠ y ∧ M.evalFrom q w ≠ z) →
    ∃ w, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

/-- Both letters are singular. -/
def H2 : Prop :=
  ∀ {σ : Type} [Fintype σ] (M : DFA Bool σ), M.IsSynchronizing →
    (∀ x y, ∃ w, M.evalFrom x w = y) →
    (¬ ∀ y : σ, Nat.card {p : σ × Bool // M.step p.1 p.2 = y} = 2) →
    (¬ ∃ b : Bool, Function.Bijective (fun x => M.step x b)) →
    (∀ {τ : Type} [Fintype τ] (A : DFA Bool τ) (f : σ → τ), Function.Surjective f →
      (∀ x b, f (M.step x b) = A.step (f x) b) →
      2 ≤ Fintype.card τ → Fintype.card τ < Fintype.card σ →
      ∀ (t : τ) (w : List Bool),
        w.length + (Fintype.card τ - 1) ≤
          (Fintype.card σ - Fintype.card τ) * (2 * Fintype.card τ - 3) →
        ∀ x y z : σ, f x = f y → f y = f z → ∃ q, f q = t ∧
          M.evalFrom q w ≠ x ∧ M.evalFrom q w ≠ y ∧ M.evalFrom q w ≠ z) →
    ∃ w, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

lemma shortest {α : Type} {P : List α → Prop} (existsWord : ∃ w, P w) :
    ∃ w, P w ∧ ∀ u, P u → w.length ≤ u.length := by
  classical
  have h : ∃ n : ℕ, ∃ w, P w ∧ w.length = n :=
    existsWord.elim fun w hw => ⟨_,w,hw,rfl⟩
  obtain ⟨w,hw,len⟩ := Nat.find_spec h
  exact ⟨w,hw,fun u hu => len.le.trans (Nat.find_min' h ⟨u,hu,rfl⟩)⟩

/-- Before entering a target set, a shortest trajectory visits distinct
states outside the set. -/
lemma reach {α σ : Type} [Fintype σ] (M : DFA α σ) (x : σ) (S : Finset σ)
    (ex : ∃ w, M.evalFrom x w ∈ S) :
    ∃ w, M.evalFrom x w ∈ S ∧ w.length ≤ Fintype.card σ - S.card := by
  classical
  obtain ⟨w,hw,least⟩ := shortest ex
  let X (i : Fin w.length) := M.evalFrom x (w.take i)
  have out (i : Fin w.length) : X i ∈ Sᶜ := by
    apply mem_compl.mpr
    intro h
    have hlen := least (w.take i) h
    rw [List.length_take] at hlen
    omega
  have le (i j) (h : X i = X j) : j.val ≤ i.val := by
    have hp : M.evalFrom x (w.take i ++ w.drop j) ∈ S := by
      unfold X at h
      rw [DFA.evalFrom_of_append,h,← DFA.evalFrom_of_append,List.take_append_drop]
      exact hw
    have hlen := least _ hp
    rw [List.length_append,List.length_take,List.length_drop] at hlen
    omega
  have hi : Function.Injective (fun i => (⟨X i,out i⟩ : ↥Sᶜ)) := by
    intro i j eq
    have e : X i = X j := congrArg Subtype.val eq
    exact Fin.ext (le_antisymm (le j i e.symm) (le i j e))
  have bound := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fin, Fintype.card_coe,card_compl] at bound
  exact ⟨w,hw,bound⟩

/-- For a proper closed set S, drive the entire machine into S at a cost
of at most the square of the number of outside states. -/
lemma enter {α σ : Type} [Fintype σ] (M : DFA α σ) (S : Finset σ)
    (stay : ∀ x ∈ S, ∀ w, M.evalFrom x w ∈ S)
    (all : ∀ x, ∃ w, M.evalFrom x w ∈ S) :
    ∃ w, (∀ x, M.evalFrom x w ∈ S) ∧
      w.length ≤ (Fintype.card σ - S.card)^2 := by
  classical
  have drive (T : Finset σ) : ∃ w, (∀ x ∈ T, M.evalFrom x w ∈ S) ∧
      w.length ≤ T.card * (Fintype.card σ - S.card) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨[],by simp,by simp⟩
    | @insert x T hx ih =>
      obtain ⟨u,hu,lu⟩ := ih
      obtain ⟨v,hv,lv⟩ := reach M (M.evalFrom x u) S (all _)
      refine ⟨u ++ v,?_,?_⟩
      · intro y hy
        rw [DFA.evalFrom_of_append]
        rcases mem_insert.mp hy with rfl | h
        · exact hv
        · exact stay _ (hu y h) _
      · rw [List.length_append,card_insert_of_notMem hx,add_mul,one_mul]
        exact Nat.add_le_add lu lv
  obtain ⟨w,hw,lw⟩ := drive Sᶜ
  rw [card_compl,← sq] at lw
  refine ⟨w,fun x => ?_,lw⟩
  by_cases h : x ∈ S
  · exact stay _ h _
  · exact hw _ (mem_compl.mpr h)

lemma connected_or_reset {α σ : Type} [Fintype σ] (M : DFA α σ) (sync : M.IsSynchronizing)
    (smaller : ∀ {τ : Type} [Fintype τ] (B : DFA α τ), Fintype.card τ < Fintype.card σ →
      B.IsSynchronizing → ∃ w, B.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card τ - 1)^2) :
    (∀ x y, ∃ w, M.evalFrom x w = y) ∨
      ∃ w, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2 := by
  classical
  by_cases con : ∀ x y, ∃ w, M.evalFrom x w = y
  · exact Or.inl con
  right
  push Not at con
  obtain ⟨x,y,miss⟩ := con
  let S := univ.filter (fun z => ∃ w, M.evalFrom x w = z)
  have hx : x ∈ S := mem_filter.mpr ⟨mem_univ _,[],rfl⟩
  have stay : ∀ z ∈ S, ∀ w, M.evalFrom z w ∈ S := by
    intro z hz w
    obtain ⟨_,u,rfl⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_univ _,u ++ w,M.evalFrom_of_append x u w⟩
  have lt : S.card < Fintype.card σ := by
    apply (card_lt_iff_ne_univ _).mpr
    intro eq
    obtain ⟨_,w,hw⟩ := mem_filter.mp (show y ∈ S from eq.symm ▸ mem_univ y)
    exact miss w hw
  let B : DFA α S := ⟨fun z a => ⟨M.step z a,stay _ z.property [a]⟩,⟨x,hx⟩,∅⟩
  have ev (q : S) (w) : (B.evalFrom q w).val = M.evalFrom q.val w := by
    induction w generalizing q with
    | nil => rfl
    | cons a w ih => exact ih (B.step q a)
  obtain ⟨u,p,hu⟩ := sync
  have hp : p ∈ S := hu x ▸ stay x hx u
  have hs : B.IsSynchronizing := by
    refine ⟨u,⟨p,hp⟩,fun q => Subtype.ext ?_⟩
    exact (ev q u).trans (hu _)
  obtain ⟨v,⟨r,hv⟩,lv⟩ := smaller B (by rwa [Fintype.card_coe]) hs
  obtain ⟨w,hw,lw⟩ := enter M S stay (fun q => ⟨u,by rw [hu]; exact hp⟩)
  refine ⟨w ++ v,⟨r.val,fun q => ?_⟩,?_⟩
  · rw [DFA.evalFrom_of_append]
    exact (ev ⟨_,hw q⟩ v).symm.trans (congrArg Subtype.val (hv _))
  · rw [Fintype.card_coe] at lv
    have hpos := card_pos.mpr (show S.Nonempty from ⟨_,hx⟩)
    have eq : Fintype.card σ - 1 = (Fintype.card σ - S.card) + (S.card - 1) := by omega
    rw [List.length_append,eq]
    exact (Nat.add_le_add lw lv).trans (by nlinarith)

/-- Each representative receives the same code. In a pair of distinct
states in one fibre, at least one coordinate then reveals the fibre. -/
lemma labels {σ τ : Type} [Fintype σ] [Fintype τ] (f : σ → τ)
    (surj : Function.Surjective f) :
    ∃ (U : Type) (_ : Fintype U) (c : σ → U),
      Fintype.card U = Fintype.card σ - Fintype.card τ + 1 ∧
      (∀ x y, f x = f y → c x = c y → x = y) ∧
      ∀ x y z t, f x = f y → f z = f t → x ≠ y →
        c x = c z → c y = c t → x = z ∧ y = t := by
  classical
  obtain ⟨g,hg⟩ := surj.hasRightInverse
  let R := univ.image g
  let U := Option ↥Rᶜ
  let c (x : σ) : U := if h : x ∈ R then none else some ⟨x,mem_compl.mpr h⟩
  have rep {x} (h : x ∈ R) : g (f x) = x := by
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact congrArg g (hg t)
  have same {x y} (h : c x = c y) : x = y ∨ (g (f x) = x ∧ g (f y) = y) := by
    unfold c at h
    split at h <;> rename_i a <;> split at h <;> rename_i b
    · exact Or.inr ⟨rep a,rep b⟩
    · contradiction
    · contradiction
    · exact Or.inl (congrArg Subtype.val (Option.some.inj h))
  have recover (x y) (h : f x = f y) (e : c x = c y) : x = y := by
    rcases same e with he | ⟨hx,hy⟩
    · exact he
    · exact hx.symm.trans ((congrArg g h).trans hy)
  refine ⟨U,inferInstance,c,?_,recover,?_⟩
  · unfold U R
    rw [Fintype.card_option,Fintype.card_coe,card_compl,
      card_image_of_injective _ hg.injective,card_univ]
  · intro x y z t h k ne a b
    rcases same a with rfl | ⟨hx,_⟩
    · exact ⟨rfl,recover _ _ (h.symm.trans k) b⟩
    rcases same b with rfl | ⟨hy,_⟩
    · exact ⟨recover _ _ (h.trans k.symm) a,rfl⟩
    · exact (ne (hx.symm.trans ((congrArg g h).trans hy))).elim

lemma project {α σ τ : Type} {M : DFA α σ} {A : DFA α τ} {f : σ → τ}
    (step : ∀ x a, f (M.step x a) = A.step (f x) a) (x : σ) (w : List α) :
    f (M.evalFrom x w) = A.evalFrom (f x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [DFA.evalFrom_cons,ih,step,DFA.evalFrom_cons]

/-- A merging path never needs to revisit an unordered pair. Measure its
length using only pairs within the same quotient fibre. -/
lemma merge {α σ τ : Type} [Fintype σ] [Fintype τ] (M : DFA α σ)
    (sync : M.IsSynchronizing) (A : DFA α τ) (f : σ → τ) (surj : Function.Surjective f)
    (step : ∀ x a, f (M.step x a) = A.step (f x) a) {x y : σ} (eq : f x = f y) :
    ∃ w, M.evalFrom x w = M.evalFrom y w ∧
      2 * w.length ≤ (Fintype.card σ - Fintype.card τ) *
        (Fintype.card σ - Fintype.card τ + 1) := by
  classical
  obtain ⟨v,p,hv⟩ := sync
  have ex : ∃ w, M.evalFrom x w = M.evalFrom y w := ⟨v,(hv x).trans (hv y).symm⟩
  obtain ⟨w,hw,least⟩ := shortest ex
  obtain ⟨U,inst,c,card,single,both⟩ := labels f surj
  let V (i : Fin w.length) (b : Bool) := M.evalFrom (if b then y else x) (w.take i)
  have fibre (i b) : f (V i b) = f (V i (!b)) := by
    unfold V
    rw [project step,project step]
    cases b <;> simp [eq]
  have ne (i b) : V i b ≠ V i (!b) := by
    intro h
    have h' : M.evalFrom x (w.take i) = M.evalFrom y (w.take i) := by
      cases b
      · exact h
      · exact h.symm
    have len := least _ h'
    rw [List.length_take] at len
    omega
  have bound (i j : Fin w.length) (b a : Bool)
      (e : V i b = V j a) (e' : V i (!b) = V j (!a)) : j.val ≤ i.val := by
    have finish : M.evalFrom (V j a) (w.drop j) = M.evalFrom (V j (!a)) (w.drop j) := by
      unfold V
      rw [← DFA.evalFrom_of_append,← DFA.evalFrom_of_append,List.take_append_drop]
      cases a
      · exact hw
      · exact hw.symm
    rw [← e,← e'] at finish
    unfold V at finish
    rw [← DFA.evalFrom_of_append,← DFA.evalFrom_of_append] at finish
    have h : M.evalFrom x (w.take i ++ w.drop j) = M.evalFrom y (w.take i ++ w.drop j) := by
      cases b
      · exact finish
      · exact finish.symm
    have l := least _ h
    rw [List.length_append,List.length_take,List.length_drop] at l
    omega
  let P := (univ : Finset U).offDiag
  let label : Fin w.length × Bool → ↥P := fun ⟨i,b⟩ =>
    ⟨(c (V i b),c (V i (!b))),mem_offDiag.mpr
      ⟨mem_univ _,mem_univ _,fun h => ne i b (single _ _ (fibre i b) h)⟩⟩
  have hi : Function.Injective label := by
    rintro ⟨i,b⟩ ⟨j,a⟩ e
    have h := congrArg Subtype.val e
    obtain ⟨h₁,h₂⟩ := both _ _ _ _ (fibre i b) (fibre j a) (ne i b)
      (congrArg Prod.fst h) (congrArg Prod.snd h)
    have he := Fin.ext (le_antisymm (bound j i a b h₁.symm h₂.symm) (bound i j b a h₁ h₂))
    subst j
    have hb : b = a := by
      by_contra ha
      have : a = (!b) := by cases a <;> cases b <;> first | rfl | contradiction
      exact ne i b (this ▸ h₁)
    exact Prod.ext rfl hb
  refine ⟨w,hw,?_⟩
  have hl := Fintype.card_le_of_injective _ hi
  unfold P at hl
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe,
    offDiag_card,card_univ,card, mul_comm w.length] at hl
  exact hl.trans (by rw [Nat.succ_mul,Nat.add_sub_cancel])

lemma budget {k n l a b : ℕ} (hk : 2 ≤ k) (kn : k < n)
    (word : l + (k - 1) ≤ (n - k) * (2*k - 3))
    (first : 2*a ≤ (n - k) * (n - k + 1)) (second : 2*b ≤ (n - k) * (n - k + 1)) :
    (k - 1)^2 + (k - 1) + l + a + b ≤ (n - 1)^2 := by
  have h : a + b ≤ (n - k) * (n - k + 1) := by omega
  have h₁ : n - 1 = (k - 1) + (n - k) := by omega
  have h₂ : 2*k - 3 + 1 = 2 * (k - 1) := by omega
  rw [h₁]
  nlinarith [congrArg (fun i => (n - k) * i) h₂]

/-- First reset the quotient. Then steer to any specified block, apply
the compressing word, and merge at most twice. -/
lemma lift_reset {α σ τ : Type} [Fintype σ] [Fintype τ] (M : DFA α σ)
    (sync : M.IsSynchronizing) (con : ∀ x y, ∃ w, M.evalFrom x w = y)
    (A : DFA α τ) (f : σ → τ) (surj : Function.Surjective f)
    (step : ∀ x a, f (M.step x a) = A.step (f x) a)
    (hk : 2 ≤ Fintype.card τ) (kn : Fintype.card τ < Fintype.card σ)
    (small : A.IsSynchronizing → ∃ w, A.IsSynchronizingWord w ∧
        w.length ≤ (Fintype.card τ - 1)^2)
    (t : τ) (w : List α)
    (cost : w.length + (Fintype.card τ - 1) ≤
      (Fintype.card σ - Fintype.card τ) * (2 * Fintype.card τ - 3))
    (x y z : σ) (hxy : f x = f y) (hyz : f y = f z)
    (few : ∀ q, f q = t → M.evalFrom q w = x ∨ M.evalFrom q w = y ∨ M.evalFrom q w = z) :
    ∃ u, M.IsSynchronizingWord u ∧ u.length ≤ (Fintype.card σ - 1)^2 := by
  classical
  have sa : A.IsSynchronizing := by
    obtain ⟨v,p,hv⟩ := sync
    refine ⟨v,f p,fun q => ?_⟩
    obtain ⟨r,rfl⟩ := surj q
    rw [← project step,hv]
  obtain ⟨p,⟨s,hp⟩,lp⟩ := small sa
  have path : ∃ v, A.evalFrom s v ∈ ({t} : Finset τ) := by
    obtain ⟨r,hr⟩ := surj s
    obtain ⟨q,hq⟩ := surj t
    obtain ⟨v,hv⟩ := con r q
    exact ⟨v,mem_singleton.mpr (by rw [← hr,← project step,hv,hq])⟩
  obtain ⟨v,hv,lv⟩ := reach A s {t} path
  rw [mem_singleton] at hv
  rw [card_singleton] at lv
  have into (q) : f (M.evalFrom q (p ++ v)) = t := by
    rw [project step,DFA.evalFrom_of_append,hp,hv]
  obtain ⟨a,ha,la⟩ := merge M sync A f surj step hxy
  have yz : f (M.evalFrom y a) = f (M.evalFrom z a) := by
    rw [project step,project step,hyz]
  obtain ⟨b,hb,lb⟩ := merge M sync A f surj step yz
  refine ⟨p ++ v ++ w ++ a ++ b,⟨M.evalFrom (M.evalFrom z a) b,fun q => ?_⟩,?_⟩
  · rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,DFA.evalFrom_of_append]
    rcases few _ (into q) with h | h | h
    · rw [h,ha,hb]
    · rw [h,hb]
    · rw [h]
  · simp only [List.length_append]
    have h := budget hk kn cost la lb
    omega

lemma binary (h₁ : H1) (h₂ : H2) {σ : Type} [Fintype σ] (M : DFA Bool σ)
    (sync : M.IsSynchronizing) :
    ∃ w, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2 := by
  classical
  have result (n : ℕ) : ∀ {Q : Type} [Fintype Q] (B : DFA Bool Q), Fintype.card Q = n →
      B.IsSynchronizing → ∃ w, B.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q - 1)^2 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro Q iQ B card hs
      have smaller {T : Type} [Fintype T] (A : DFA Bool T) (lt : Fintype.card T < Fintype.card Q)
          (sa : A.IsSynchronizing) :
          ∃ w, A.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card T - 1)^2 :=
        ih (Fintype.card T) (lt.trans_eq card) A rfl sa
      rcases connected_or_reset B hs @smaller with con | done
      · by_cases eul : ∀ y : Q, Nat.card {p : Q × Bool // B.step p.1 p.2 = y} = 2
        · exact OMA.R_CernyConjecture_cerny_conjecture_R2_H2_R1.kari B hs
            (by simpa only [Fintype.card_bool] using eul)
        have large {T : Type} [Fintype T] (A : DFA Bool T) (f : Q → T)
            (surj : Function.Surjective f) (step : ∀ x b, f (B.step x b) = A.step (f x) b)
            (hk : 2 ≤ Fintype.card T) (lt : Fintype.card T < Fintype.card Q)
            (t : T) (w : List Bool)
            (lw : w.length + (Fintype.card T - 1) ≤
              (Fintype.card Q - Fintype.card T) * (2 * Fintype.card T - 3))
            (x y z : Q) (hx : f x = f y) (hy : f y = f z) :
            (∃ q, f q = t ∧ B.evalFrom q w ≠ x ∧ B.evalFrom q w ≠ y ∧ B.evalFrom q w ≠ z) ∨
            ∃ u, B.IsSynchronizingWord u ∧ u.length ≤ (Fintype.card Q - 1)^2 := by
          by_cases few : ∀ q, f q = t →
              B.evalFrom q w = x ∨ B.evalFrom q w = y ∨ B.evalFrom q w = z
          · exact Or.inr (lift_reset B hs con A f surj step hk lt (smaller A lt) t w lw x y z hx hy few)
          · push Not at few
            exact Or.inl few
        by_contra bad
        apply bad
        by_cases perm : ∃ b : Bool, Function.Bijective (fun x => B.step x b)
        · exact h₁ B hs con eul perm fun A f s h m l t w c x y z a b =>
            (large A f s h m l t w c x y z a b).resolve_right bad
        · exact h₂ B hs con eul perm fun A f s h m l t w c x y z a b =>
            (large A f s h m l t w c x y z a b).resolve_right bad
      · exact done
  exact result _ M rfl sync

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R2_H2_R1.H1 := by
  classical
  intro h₁ h₂ α σ _ _ M _ _ _ pair
  obtain ⟨a,b,v,letters,⟨p,hv⟩⟩ := pair
  let decode (c : Bool) := if c then b else a
  let B : DFA Bool σ := ⟨fun q c => M.step q (decode c),M.start,M.accept⟩
  have ev (q) (w) : B.evalFrom q w = M.evalFrom q (w.map decode) := by
    induction w generalizing q with
    | nil => rfl
    | cons c w ih => exact ih (B.step q c)
  have back : (v.map (fun x => decide (x = b))).map decode = v := by
    rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id v)
    intro x hx
    by_cases h : x = b
    · simp [decode,h]
    · simpa [decode,h] using ((letters x hx).resolve_right h).symm
  have hs : B.IsSynchronizing := by
    refine ⟨v.map (fun x => decide (x = b)),p,fun q => ?_⟩
    rw [ev,back,hv]
  obtain ⟨w,⟨r,hw⟩,lw⟩ := binary h₁ h₂ B hs
  exact ⟨w.map decode,⟨r,fun q => (ev q w).symm.trans (hw q)⟩,by rwa [List.length_map]⟩

end OMA.R_CernyConjecture_cerny_conjecture_R2_H2_R1_H1_R2
