import OMAReductions.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Small quotient strategy inspired by Rodaro and Venturi, arXiv 2612.02285,
-- Proposition 7.1. In a smallest counterexample, first reset a quotient,
-- then combine rank bounds with internal pair counting to exclude all
-- fibers of size at most six. Excluding sparse invariant graphs also
-- constrains simple systems, where the only smaller quotient has one state.
namespace OMA.P_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H3

open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R3
open OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R2

def cost (m : ℕ) := if m ≤ 6 then (m+1).choose 3 else (m-1)^2

section
variable {Q : Type} [Fintype Q] [DecidableEq Q] (g : Finset Q → ℕ)

def Good (f : Q → Q) : Prop := ∀ S, g S ≤ g (S.image f) + 1

def Factor {I : Type} [Fintype I] (p : Q → I) : Prop :=
  Function.Surjective p ∧ Fintype.card I < Fintype.card Q ∧
  ∀ f, Good g f → ∀ x y, p x = p y → p (f x) = p (f y)

def fiber {I : Type} [DecidableEq I] (p : Q → I) (i : I) : Finset Q :=
  univ.filter fun x => p x = i

def Stable (E : Finset (Finset Q)) : Prop :=
  (∀ P ∈ E, P.card = 2) ∧
  ∀ f, Good g f → ∀ P ∈ E, 1 < (P.image f).card → P.image f ∈ E

def Links (E : Finset (Finset Q)) (S : Finset Q) : Prop :=
  ∀ U : Finset Q, ∀ x ∈ S, ∀ y ∈ S, x ∈ U → y ∉ U →
    ∃ a ∈ S, ∃ b ∈ S, a ∈ U ∧ b ∉ U ∧ ({a,b} : Finset Q) ∈ E

abbrev Letter := {f : Q → Q // Good g f}

def machine (x : Q) : DFA (Letter g) Q := ⟨fun q a => a.val q,x,∅⟩

def inside {I : Type} [Fintype I] [DecidableEq I] (p : Q → I) :=
  univ.biUnion fun i => (fiber p i).powersetCard 2

variable (zero : ∀ S, g S = 0 ↔ S.card ≤ 1)
variable (down : ∀ S, 1 < S.card → ∃ f : Q → Q, Good g f ∧ g (S.image f) < g S)
variable {E : Finset (Finset Q)}

lemma links_image {S : Finset Q} (st : Stable g E) (link : Links E S)
    {f : Q → Q} (hf : Good g f) : Links E (S.image f) := by
  intro U x hx y hy hxu hyu
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨a,ha,b,hb,au,bu,edge⟩ := link (univ.filter fun z => f z ∈ U) u hu v hv
    (by simpa) (by simpa)
  simp only [mem_filter, mem_univ, true_and] at au bu
  have ne : f a ≠ f b := fun e => bu (e ▸ au)
  refine ⟨_,mem_image_of_mem f ha,_,mem_image_of_mem f hb,au,bu,?_⟩
  simpa using st.2 f hf _ edge (by simp [ne])

omit [Fintype Q] in
include zero down in
lemma edge_levels (st : Stable g E) (T : Finset Q) (ht : T ∈ E) (k : ℕ) (hk : 0 < k) (le : k ≤ g T) :
      k ∈ E.image g := by
    induction h : g T using Nat.strong_induction_on generalizing T with
    | h d ih =>
      by_cases eq : g T = k
      · exact mem_image.mpr ⟨T,ht,eq⟩
      obtain ⟨f,hf,drop⟩ := down T (by rw [st.1 T ht]; decide)
      have := hf T
      have big : 1 < (T.image f).card := by
        by_contra! small
        have := (zero _).2 small
        omega
      exact ih _ (h ▸ drop) _ (st.2 f hf _ ht big) (by omega) rfl

omit [Fintype Q] in
include zero down in
lemma edge_cost (st : Stable g E) (P : Finset Q) (hp : P ∈ E) : g P ≤ E.card := by
  have sub : Icc 1 (g P) ⊆ E.image g := by
    intro k hk
    exact edge_levels g zero down st P hp k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
  simpa using (card_le_card sub).trans card_image_le

include down in
lemma compress (st : Stable g E) (S P : Finset Q) (link : Links E S)
    (sub : P ⊆ S) (hp : 1 < P.card) :
    ∃ T, Links E T ∧ T.card < S.card ∧ g S ≤ g T + g P := by
  obtain ⟨f,hf,drop⟩ := down P hp
  have hl := links_image g st link hf
  have hs := hf S
  by_cases lt : (S.image f).card < S.card
  · have pos : 0 < g P := by omega
    exact ⟨_,hl,lt,by omega⟩
  have inj : Set.InjOn f S := card_image_iff.mp (le_antisymm card_image_le (by omega))
  have eq := card_image_iff.mpr (inj.mono (show (P : Set Q) ⊆ S from sub))
  obtain ⟨T,hT,ht,le⟩ := compress st (S.image f) (P.image f) hl
    (image_subset_image sub) (by rwa [eq])
  exact ⟨T,hT,lt_of_lt_of_le ht card_image_le,by omega⟩
termination_by g P

include zero down in
lemma linked_limit (st : Stable g E) (d : ℕ) (bound : ∀ P ∈ E, g P ≤ d)
    (S : Finset Q) (link : Links E S) :
    g S ≤ (S.card - 1) * d := by
  by_cases h : S.card ≤ 1
  · rw [(zero S).2 h]; exact Nat.zero_le _
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨a,ha,b,hb,_,_,e⟩ := link {x} x hx y hy (by simp) (by simp [Ne.symm ne])
  obtain ⟨T,hT,lt,le⟩ := compress g down st S {a,b} link
    (insert_subset ha (singleton_subset_iff.mpr hb)) (by rw [st.1 _ e]; decide)
  have ih := linked_limit st d bound T hT
  have ec := bound _ e
  have mul := Nat.mul_le_mul_right d (show T.card - 1 + 1 ≤ S.card - 1 by omega)
  rw [Nat.add_mul, one_mul] at mul
  omega
termination_by S.card

include zero down in
lemma linked_cost (st : Stable g E) (S : Finset Q) (link : Links E S) :
    g S ≤ (S.card - 1) * E.card :=
  linked_limit g zero down st _ (edge_cost g zero down st) S link

end

lemma cost_sq (m : ℕ) : cost m ≤ m^2 := by
  by_cases h : m ≤ 6
  · interval_cases m <;> decide
  · rw [cost, if_neg h]
    exact Nat.pow_le_pow_left (Nat.sub_le m 1) _

lemma singleton_cost (m n : ℕ) (hn : 7 ≤ n) (hm : m < n) :
    cost m + (n-m) ≤ (n-1)^2 := by
  by_cases h : m ≤ 6
  · have hs : cost m ≤ 29 + m := by interval_cases m <;> decide
    have h1 : n-1+1 = n := by omega
    have h3 : n-m+m = n := by omega
    nlinarith [show 6 ≤ n-1 by omega]
  · rw [cost, if_neg h]
    have h1 : n-1+1 = n := by omega
    have h2 : m-1+1 = m := by omega
    have h3 : n-m+m = n := by omega
    nlinarith

section
variable {Q : Type} [Fintype Q] [DecidableEq Q] (g : Finset Q → ℕ)

def SimpleReach : Prop :=
  ∀ L : Finset Q, L.Nonempty → (∀ f, Good g f → ∀ x ∈ L, f x ∈ L) → L = univ

-- A quotient reset followed by a shortest exit from a forbidden set D.
def Fast : Prop :=
  ∀ (I : Type) [Fintype I] (p : Q → I), Factor g p →
    ∀ D : Finset I, D ≠ univ → ∃ (w : List (Letter g)) (i : I), i ∉ D ∧
      w.length ≤ cost (Fintype.card I) + D.card ∧
      ∀ x, p ((machine g x).evalFrom x w) = i

lemma reachable (strong : SimpleReach g) (x y : Q) :
    ∃ w, (machine g x).evalFrom x w = y := by
  classical
  let L := univ.filter (fun z => ∃ w, (machine g x).evalFrom x w = z)
  have full : L = univ := by
    apply strong
    · exact ⟨x,mem_filter.mpr ⟨mem_univ _,[],rfl⟩⟩
    · intro f hf z hz
      obtain ⟨w,rfl⟩ := (mem_filter.mp hz).2
      refine mem_filter.mpr ⟨mem_univ _,w ++ [⟨f,hf⟩],?_⟩
      rw [DFA.evalFrom_of_append]
      rfl
  exact (mem_filter.mp (show y ∈ L by rw [full]; simp)).2

variable (zero : ∀ S, g S = 0 ↔ S.card ≤ 1)
variable (mono : Monotone g)
variable (down : ∀ S, 1 < S.card → ∃ f : Q → Q, Good g f ∧ g (S.image f) < g S)
variable (fast : Fast g) (bad : (Fintype.card Q-1)^2 < g univ)
variable {I : Type} [Fintype I] {p : Q → I}

include mono fast in
lemma reach_fiber [DecidableEq I] (hp : Factor g p) (D : Finset I) (hd : D ≠ univ) :
    ∃ i ∉ D, g univ ≤ g (fiber p i) + (cost (Fintype.card I) + D.card) := by
  obtain ⟨w,i,hi,hl,hw⟩ := fast I p hp D hd
  obtain ⟨x,hx⟩ := hp.1 i
  refine ⟨i,hi, (canonical_bound g (machine g x) (fun _ _ => rfl) univ w).trans
    (Nat.add_le_add (mono ?_) hl)⟩
  intro y hy
  obtain ⟨z,_,rfl⟩ := mem_image.mp hy
  exact mem_filter.mpr ⟨mem_univ _,hw z⟩

include zero down bad in
lemma dense_limit (E : Finset (Finset Q)) (st : Stable g E) (link : Links E univ)
    (hn : 7 ≤ Fintype.card Q)
    (d : ℕ) (bound : ∀ P ∈ E, g P ≤ d) : Fintype.card Q < d := by
  by_contra! le
  obtain ⟨f,hf,lt⟩ := down univ (by rw [card_univ]; omega)
  have less : (univ.image f).card < Fintype.card Q := by
    apply (card_lt_iff_ne_univ _).mpr
    intro he
    rw [he] at lt
    exact lt_irrefl _ lt
  have h := linked_limit g zero down st d bound _ (links_image g st link hf)
  have h' := Nat.mul_le_mul (show (univ.image f).card - 1 ≤ Fintype.card Q - 2 by omega) le
  have one := hf univ
  have ar : (Fintype.card Q - 2) * Fintype.card Q + 1 = (Fintype.card Q - 1)^2 := by
    have h1 : Fintype.card Q - 2 + 2 = Fintype.card Q := by omega
    have h2 : Fintype.card Q - 1 + 1 = Fintype.card Q := by omega
    nlinarith
  omega

include zero mono down fast bad in
lemma fiber_dense [DecidableEq I] (hp : Factor g p) (i : I) (E : Finset (Finset Q))
    (st : Stable g E) (link : Links E (fiber p i)) :
    (Fintype.card Q-1)^2 < cost (Fintype.card I) + (Fintype.card I - 1) +
      ((fiber p i).card - 1) * E.card := by
  obtain ⟨j,hj,h⟩ := reach_fiber g mono fast hp (univ.erase i)
    (fun he => notMem_erase i univ (he.symm ▸ mem_univ i))
  have eq : j = i := by simpa using hj
  subst j
  rw [card_erase_of_mem (mem_univ _),card_univ] at h
  have := linked_cost g zero down st _ link
  omega

lemma inside_stable [DecidableEq I] (hp : Factor g p) : Stable g (inside p) := by
  constructor
  · intro P hP
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hP
    exact (mem_powersetCard.mp hi).2
  · intro f hf P hP big
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hP
    obtain ⟨sub,size⟩ := mem_powersetCard.mp hi
    obtain ⟨x,hx⟩ := hp.1 i
    refine mem_biUnion.mpr ⟨p (f x),mem_univ _,mem_powersetCard.mpr ⟨?_,?_⟩⟩
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_univ _,hp.2.2 f hf _ _ ((mem_filter.mp (sub hz)).2.trans hx.symm)⟩
    · have h : (P.image f).card ≤ P.card := card_image_le
      omega

lemma inside_links [DecidableEq I] (p : Q → I) (i : I) :
    Links (inside p) (fiber p i) := by
  intro U x hx y hy hu hv
  have ne : x ≠ y := fun e => hv (e ▸ hu)
  exact ⟨x,hx,y,hy,hu,hv,mem_biUnion.mpr ⟨i,mem_univ _,
    mem_powersetCard.mpr ⟨insert_subset hx (singleton_subset_iff.mpr hy),by simp [ne]⟩⟩⟩

omit [DecidableEq Q] in
lemma sum_fiber [DecidableEq I] (p : Q → I) :
    ∑ i, (fiber p i).card = Fintype.card Q := by
  rw [← card_univ]
  exact (card_eq_sum_card_fiberwise (f := p) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)).symm

lemma fiber_positive [DecidableEq I] (hp : Factor g p) (i : I) :
    1 ≤ (fiber p i).card := by
  obtain ⟨x,hx⟩ := hp.1 i
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩

omit [DecidableEq Q] in
lemma excess [DecidableEq I] (p : Q → I) (b : ℕ) (hb : ∀ i, b ≤ (fiber p i).card) :
    Fintype.card I * b + (univ.filter fun i => b < (fiber p i).card).card ≤ Fintype.card Q := by
  rw [← sum_fiber p, ← card_univ, ← smul_eq_mul, ← sum_const, card_eq_sum_ones (univ.filter fun i => b < (fiber p i).card), sum_filter,
    ← sum_add_distrib]
  exact sum_le_sum fun i _ => by have := hb i; split <;> omega

-- Bound the total number of pairs within fibers by bounding each fiber
-- separately, using the lower bound b for every other fiber.
lemma many_bound [DecidableEq I] (p : Q → I) (b : ℕ) (hb : 1 ≤ b) (two : ∀ i, b ≤ (fiber p i).card) :
    2 * (inside p).card + (b*(Fintype.card I-1)+1) * Fintype.card Q ≤
      Fintype.card Q ^ 2 := by
  let m := Fintype.card I
  let n := Fintype.card Q
  have cap (i : I) : (fiber p i).card + b * (m - 1) ≤ n := by
    have h := sum_le_sum (s := univ.erase i)
      (f := fun _ => b) (g := fun j => (fiber p j).card) (fun j _ => two j)
    rw [sum_const, smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ] at h
    have hs := sum_erase_add _ (fun j => (fiber p j).card) (mem_univ i)
    rw [sum_fiber] at hs
    rw [mul_comm] at h
    unfold m n
    omega
  have term (i : I) :
      2 * ((fiber p i).powersetCard 2).card + (b*(m-1)+1)*(fiber p i).card ≤
        n * (fiber p i).card := by
    rw [card_powersetCard,Nat.choose_two_right]
    have h := cap i
    have t := two i
    have h' : (fiber p i).card - 1 + (b*(m-1)+1) ≤ n := by omega
    have l := Nat.mul_le_mul_left (fiber p i).card h'
    rw [Nat.mul_add] at l
    rw [Nat.mul_comm (b*(m-1)+1),Nat.mul_comm n]
    omega
  have h := sum_le_sum (s := univ) (fun i _ => term i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_fiber] at h
  have le : (inside p).card ≤ ∑ i, ((fiber p i).powersetCard 2).card := card_biUnion_le
  unfold n m at h
  rw [pow_two]
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) _) h

lemma triple_arith (m n d e : ℕ) (mm : 2 ≤ m) (lt : m < n)
    (bounds : 2 * e + (2*m-1)*n ≤ n^2) (space : m*2 + d ≤ n) :
    m^2 + d + 2*e ≤ (n-1)^2 := by
  have he : (2*m-1)*n + n = 2*m*n := by
    rw [← Nat.succ_mul]; congr 1; omega
  have he' : (n-1)^2 + 2*n = n^2 + 1 := by
    have h : n-1+1 = n := by omega
    conv => rhs; rw [← h]
    conv => lhs; rhs; rw [← h]
    ring
  have slack : 2 * (2*n) + m*m ≤ m*(2*n) + 2*m := by
    have h := Nat.mul_le_mul_right (2*n-m) mm
    have eq : 2*n-m+m = 2*n := by omega
    calc
      _ = 2 * (2*n-m+m) + m*m := by rw [eq]
      _ ≤ m*(2*n-m+m) + 2*m := by simp only [mul_add]; omega
      _ = _ := by rw [eq]
  linarith

include zero mono down fast bad in
lemma big_fibers [DecidableEq I] (hp : Factor g p) (hn : 7 ≤ Fintype.card Q)
    (i : I) : 4 ≤ (fiber p i).card := by
  by_contra! small
  let m := Fintype.card I
  let n := Fintype.card Q
  have lt : m < n := hp.2.1
  have pos := fiber_positive g hp
  obtain ⟨j,_,minj⟩ := exists_min_image (univ : Finset I) (fun j => (fiber p j).card)
    ⟨i,mem_univ _⟩
  let b := (fiber p j).card
  have minb (k : I) : b ≤ (fiber p k).card := minj k (mem_univ _)
  have low : b ≤ 3 := by have := minb i; omega
  let D := univ.filter fun k => b < (fiber p k).card
  have ne : D ≠ univ := by
    intro e
    have hj : j ∈ D := e.symm ▸ mem_univ _
    exact lt_irrefl b (mem_filter.mp hj).2
  obtain ⟨k,hk,le⟩ := reach_fiber g mono fast hp D ne
  have size : (fiber p k).card ≤ b := by simpa [D] using hk
  have room : m*b + D.card ≤ n := excess p b minb
  change n ≥ 7 at hn
  change (n-1)^2 < g univ at bad
  change g univ ≤ g (fiber p k) + (cost m + D.card) at le
  by_cases one : b ≤ 1
  · rw [(zero _).2 (size.trans one)] at le
    have eq : b = 1 := le_antisymm one (pos j)
    rw [eq,mul_one] at room
    have := singleton_cost m n hn lt
    omega
  have two (a : I) : 2 ≤ (fiber p a).card := by have := minb a; omega
  have mm : 2 ≤ m := by
    by_contra! h
    have : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have eq : fiber p i = univ := by ext x; simp [fiber,Subsingleton.elim (p x) i]
    rw [eq,card_univ] at small
    unfold n at hn
    omega
  have h := linked_cost g zero down (inside_stable g hp) _ (inside_links p k)
  have h' := h.trans (Nat.mul_le_mul_right _ (show (fiber p k).card - 1 ≤ 2 by omega))
  have bounds : 2 * (inside p).card + (2*m-1)*n ≤ n^2 := by
    rw [show 2*m-1 = 2*(m-1)+1 by omega]
    exact many_bound p 2 (by decide) two
  have space : m*2 + D.card ≤ n := le_trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left m (by omega : 2 ≤ b)) _) room
  have ar := triple_arith m n D.card (inside p).card mm lt bounds space
  have := cost_sq m
  omega
end

section
variable {Q : Type} [Fintype Q] [DecidableEq Q] (g : Finset Q → ℕ)
variable (zero : ∀ S, g S = 0 ↔ S.card ≤ 1)
variable (down : ∀ S, 1 < S.card → ∃ f : Q → Q, Good g f ∧ g (S.image f) < g S)
variable (fast : Fast g) (bad : (Fintype.card Q-1)^2 < g univ)
variable (hn : 7 ≤ Fintype.card Q)
variable {I J : Type} [Fintype I] [Fintype J] {p : Q → I} {q : Q → J}

lemma factor_word (hp : Factor g p) (w : List (Letter g)) (x y : Q) (he : p x = p y) :
    p ((machine g x).evalFrom x w) = p ((machine g y).evalFrom y w) := by
  induction w generalizing x y with
  | nil => exact he
  | cons a w ih => exact ih _ _ (hp.2.2 a.val a.property x y he)

include down in
lemma fast_of_smaller (x : Q) (strong : SimpleReach g)
    (smaller : ∀ (K : Type) [Fintype K], Fintype.card K < Fintype.card Q →
      ∀ M : DFA (Letter g) K, M.IsSynchronizing →
        (∀ a b, ∃ w, M.evalFrom a w = b) →
        ∃ w, M.IsSynchronizingWord w ∧ w.length ≤ cost (Fintype.card K)) :
    Fast g := by
  classical
  intro K inst r hr D ne
  let A := machine g x
  let e := Function.surjInv hr.1
  have section_eq (i : K) : r (e i) = i := Function.surjInv_eq hr.1 i
  let B : DFA (Letter g) K := ⟨fun i a => r (a.val (e i)),r x,∅⟩
  have transport (y : Q) (w : List (Letter g)) :
      B.evalFrom (r y) w = r (A.evalFrom y w) := by
    induction w generalizing y with
    | nil => rfl
    | cons a w ih =>
      have he : B.step (r y) a = r (A.step y a) :=
        hr.2.2 _ a.property _ _ (section_eq _)
      rw [DFA.evalFrom_cons,he,ih,DFA.evalFrom_cons]
  have trans (i j : K) : ∃ w, B.evalFrom i w = j := by
    obtain ⟨w,hw⟩ := reachable g strong (e i) (e j)
    refine ⟨w,?_⟩
    have h := transport (e i) w
    change A.evalFrom (e i) w = e j at hw
    rwa [section_eq,hw,section_eq] at h
  obtain ⟨u,hu⟩ := canonical_word g A (fun _ _ => rfl) down univ
  obtain ⟨z,hz⟩ := sync_of_one A hu
  have sync : B.IsSynchronizing := by
    refine ⟨u,r z,fun i => ?_⟩
    obtain ⟨y,rfl⟩ := hr.1 i
    exact (transport y u).trans (congrArg r (hz y))
  obtain ⟨w,⟨i,hi⟩,hl⟩ := smaller K hr.2.1 B sync trans
  obtain ⟨j,hj⟩ : ∃ j, j ∉ D := by
    by_contra! h
    exact ne (eq_univ_of_forall h)
  obtain ⟨v,hv⟩ := trans i j
  obtain ⟨t,ht,len⟩ := short_exit B i D ⟨v,by rwa [hv]⟩
  refine ⟨w ++ t,_,ht,by rw [List.length_append]; exact Nat.add_le_add hl len,?_⟩
  intro y
  change r (A.evalFrom y (w ++ t)) = _
  rw [← transport,DFA.evalFrom_of_append,hi]

-- If two quotient maps separated all pairs between them, concatenating
-- their reset words would synchronize the original system.
include zero fast bad hn in
lemma joint (hp : Factor g p) (hq : Factor g q)
    (big : ∀ (K : Type) [Fintype K] [DecidableEq K] (r : Q → K), Factor g r →
      ∀ i, 4 ≤ (fiber r i).card) : ∃ x y, x ≠ y ∧ p x = p y ∧ q x = q y := by
  classical
  have room {K : Type} [Fintype K] (r : Q → K) (hr : Factor g r) :
      Fintype.card K * 4 ≤ Fintype.card Q :=
    le_trans (Nat.le_add_right _ _) (excess r 4 (big K r hr))
  have : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  let z : Q := Classical.arbitrary Q
  obtain ⟨u,i,_,lu,hu⟩ := fast I p hp ∅ (by exact fun e => notMem_empty (p z) (e.symm ▸ mem_univ _))
  obtain ⟨v,j,_,lv,hv⟩ := fast J q hq ∅ (by exact fun e => notMem_empty (q z) (e.symm ▸ mem_univ _))
  let M := machine g z
  let S := univ.image (fun x => M.evalFrom x (u ++ v))
  have large : 1 < S.card := by
    by_contra! small
    have h := canonical_bound g M (fun _ _ => rfl) univ (u ++ v)
    change g univ ≤ g S + (u ++ v).length at h
    rw [(zero S).2 small,zero_add,List.length_append] at h
    simp only [card_empty,add_zero] at lu lv
    have ai : Fintype.card I * 2 ≤ Fintype.card Q - 1 := by have := room p hp; omega
    have aj : Fintype.card J * 2 ≤ Fintype.card Q - 1 := by have := room q hq; omega
    have ar : (Fintype.card I)^2 + (Fintype.card J)^2 ≤ (Fintype.card Q-1)^2 := by
      nlinarith only [Nat.pow_le_pow_left ai 2, Nat.pow_le_pow_left aj 2]
    have := cost_sq (Fintype.card I)
    have := cost_sq (Fintype.card J)
    omega
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp large
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  refine ⟨_,_,ne,?_,?_⟩
  · rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
    exact factor_word g hp v (M.evalFrom x u) (M.evalFrom y u) ((hu x).trans (hu y).symm)
  · rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
    exact (hv (M.evalFrom x u)).trans (hv (M.evalFrom y u)).symm

-- Combine factors by taking the image of the product map. The preceding
-- lemma guarantees this still identifies at least one pair.
include zero fast bad hn in
lemma common
    (big : ∀ (K : Type) [Fintype K] [DecidableEq K] (r : Q → K), Factor g r →
      ∀ i, 4 ≤ (fiber r i).card) :
    ∃ x y : Q, x ≠ y ∧ ∀ (K : Type) [Fintype K] (r : Q → K), Factor g r → r x = r y := by
  classical
  by_contra! sep
  have all (S : Finset (Q × Q)) : ∃ (K : Type) (_ : Fintype K) (r : Q → K),
      Factor g r ∧ ∀ a ∈ S, r a.1 = r a.2 → a.1 = a.2 := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Q by omega)
      exact ⟨Unit,inferInstance,fun _ => (),⟨fun _ => ⟨x,rfl⟩,by simp; omega,
        fun _ _ _ _ _ => rfl⟩,by simp⟩
    | @insert a S _ ih =>
      obtain ⟨K,inst,r,hr,old⟩ := ih
      by_cases eq : a.1 = a.2
      · refine ⟨K,inst,r,hr,?_⟩
        intro b hb he
        rcases mem_insert.mp hb with rfl | h
        · exact eq
        · exact old _ h he
      obtain ⟨L,instL,s,hs,ne⟩ := sep a.1 a.2 eq
      obtain ⟨x,y,xy,hx,hy⟩ := joint g zero fast bad hn hr hs big
      let t : Q → K × L := fun z => (r z,s z)
      let u := Set.rangeFactorization t
      have hu : Function.Surjective u := Set.rangeFactorization_surjective
      have hnu : ¬Function.Injective u := fun hi => xy (hi (Subtype.ext (Prod.ext hx hy)))
      refine ⟨Set.range t,inferInstance,u,
        ⟨hu,Fintype.card_lt_of_surjective_not_injective u hu hnu,?_⟩,?_⟩
      · intro f hf b c e
        have h : (r b,s b) = (r c,s c) := congrArg Subtype.val e
        exact Subtype.ext (Prod.ext (hr.2.2 f hf b c (congrArg Prod.fst h))
          (hs.2.2 f hf b c (congrArg Prod.snd h)))
      · intro b hb e
        have h : (r b.1,s b.1) = (r b.2,s b.2) := congrArg Subtype.val e
        rcases mem_insert.mp hb with rfl | hold
        · exact (ne (congrArg Prod.snd h)).elim
        · exact old _ hold (congrArg Prod.fst h)
  obtain ⟨K,inst,r,hr,h⟩ := all univ
  have hi : Function.Injective r := fun x y he => h (x,y) (mem_univ _) he
  exact (not_lt_of_ge (Fintype.card_le_of_injective r hi)) hr.2.1

end

-- A union of components is exactly a cut that no edge crosses. Use the
-- signatures of vertices on all such cuts to construct the component map.
section
variable {Q : Type} [Fintype Q] [DecidableEq Q] (g : Finset Q → ℕ)
variable {E : Finset (Finset Q)}

lemma components (st : Stable g E) (ne : E.Nonempty) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (p : Q → I),
      Factor g p ∧ ∀ i, Links E (fiber p i) := by
  classical
  let cut (U : Finset Q) := ∀ a b : Q, ({a,b} : Finset Q) ∈ E → a ∈ U → b ∈ U
  let c (x : Q) := univ.filter (fun U : Finset Q => cut U ∧ x ∈ U)
  let p := Set.rangeFactorization c
  have same (x y : Q) : p x = p y ↔ ∀ U, cut U → (x ∈ U ↔ y ∈ U) := by
    constructor
    · intro he U hU
      have eq : c x = c y := congrArg Subtype.val he
      have h : U ∈ c x ↔ U ∈ c y := by rw [eq]
      simpa [c,hU] using h
    · intro h
      apply Subtype.ext
      change c x = c y
      ext U
      by_cases ok : cut U
      · simp [c,ok,h U ok]
      · simp [c,ok]
  have edge (x y : Q) (h : ({x,y} : Finset Q) ∈ E) : p x = p y := by
    apply (same _ _).mpr
    intro U hU
    exact ⟨hU x y h,hU y x (by rwa [pair_comm])⟩
  have nInj : ¬ Function.Injective p := by
    obtain ⟨P,hP⟩ := ne
    obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp (st.1 P hP)
    exact fun inj => xy (inj (edge _ _ hP))
  have sur : Function.Surjective p := Set.rangeFactorization_surjective
  refine ⟨Set.range c,inferInstance,inferInstance,p,
    ⟨sur,Fintype.card_lt_of_surjective_not_injective p sur nInj,?_⟩,?_⟩
  · intro f hf x y e
    apply (same _ _).mpr
    intro U hU
    let V := univ.filter (fun z => f z ∈ U)
    have hv : cut V := by
      intro a b hab ha
      simp only [V,mem_filter,mem_univ,true_and] at ha ⊢
      by_cases eq : f a = f b
      · exact eq ▸ ha
      · apply hU _ _ _ ha
        simpa using st.2 f hf _ hab (by simp [eq])
    simpa [V] using (same _ _).mp e V hv
  · intro i U x hx y hy hu hv
    by_contra! no
    have closed : cut (U ∩ fiber p i) := by
      intro a b hab ha
      obtain ⟨hau,haf⟩ := mem_inter.mp ha
      have hbf : b ∈ fiber p i :=
        mem_filter.mpr ⟨mem_univ _,(edge a b hab).symm.trans (mem_filter.mp haf).2⟩
      exact mem_inter.mpr ⟨by by_contra h; exact no a haf b hbf hau h hab,hbf⟩
    have he : p x = p y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    exact hv (mem_inter.mp (((same x y).mp he _ closed).mp (mem_inter.mpr ⟨hu,hx⟩))).1

variable (zero : ∀ S, g S = 0 ↔ S.card ≤ 1) (mono : Monotone g)
variable (down : ∀ S, 1 < S.card → ∃ f : Q → Q, Good g f ∧ g (S.image f) < g S)
variable (fast : Fast g) (bad : (Fintype.card Q-1)^2 < g univ)
variable (hn : 7 ≤ Fintype.card Q)

lemma component_arith (n m b : ℕ) (m2 : 2 ≤ m) (b1 : 1 ≤ b)
    (room : b + 2*(m-1) ≤ n) : (b-1)*n + cost m ≤ (n-1)^2 := by
  have h : b-1 + 2*m ≤ n+1 := by omega
  have h' : m+1 ≤ n := by omega
  have he : (n-1)^2 + 2*n = n^2 + 1 := by
    have eq : n-1+1 = n := by omega
    conv => rhs; rw [← eq]
    conv => lhs; rhs; rw [← eq]
    ring
  have gain : m^2 + 3*n ≤ 2*m*n + 1 := by
    have l := Nat.mul_le_mul (show 3 ≤ 2*m by omega) h'
    nlinarith [show m*m + 3*(m+1) ≤ 2*m*(m+1)+1 by nlinarith]
  linarith [Nat.mul_le_mul_right n h,cost_sq m]

-- If all edges have height at most n, compress a component after resetting
-- the component quotient. With a single component the first letter costs one.
include zero mono down fast bad hn in
lemma high_edge (st : Stable g E) (ne : E.Nonempty) :
    ∃ P ∈ E, Fintype.card Q < g P := by
  classical
  by_contra! low
  obtain ⟨I,inst,dec,p,hp,links⟩ := components g st ne
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Q by omega)
  by_cases h : Fintype.card I ≤ 1
  · have : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp h
    have full : fiber p (p x) = univ := by ext z; simp [fiber,Subsingleton.elim (p z) (p x)]
    have link := links (p x)
    rw [full] at link
    exact lt_irrefl _ (dense_limit g zero down bad E st link hn _ low)
  obtain ⟨i,_,hi⟩ := reach_fiber g mono fast hp ∅
    (fun he => notMem_empty (p x) (he.symm ▸ mem_univ _))
  simp only [card_empty,add_zero] at hi
  have big := big_fibers g zero mono down fast bad hp hn
  have hsum := sum_le_sum (s := univ.erase i) (f := fun _ => 2)
    (g := fun j => (fiber p j).card) (fun j _ => (by have := big j; omega))
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ] at hsum
  have hs := sum_erase_add _ (fun j => (fiber p j).card) (mem_univ i)
  rw [sum_fiber] at hs
  have room : (fiber p i).card + 2*(Fintype.card I-1) ≤ Fintype.card Q := by omega
  have hcost := component_arith _ _ _ (by omega) (fiber_positive g hp i) room
  have hl := linked_limit g zero down st _ low _ (links i)
  omega

include zero mono down fast bad hn in
lemma high_pair (x y : Q) (ne : x ≠ y) :
    ∃ w, Fintype.card Q < g {(machine g x).evalFrom x w,(machine g x).evalFrom y w} := by
  classical
  let M := machine g x
  let E := univ.filter (fun P : Finset Q => P.card = 2 ∧
    ∃ w, P = ({x,y} : Finset Q).image (fun z => M.evalFrom z w))
  have init : E.Nonempty :=
    ⟨{x,y},mem_filter.mpr ⟨mem_univ _,by simp [ne],[],by simp⟩⟩
  have st : Stable g E := by
    constructor
    · exact fun _ h => (mem_filter.mp h).2.1
    · intro f hf P hp h
      obtain ⟨size,w,rfl⟩ := (mem_filter.mp hp).2
      have l := card_image_le (s := ({x,y} : Finset Q).image (fun z => M.evalFrom z w)) (f := f)
      refine mem_filter.mpr ⟨mem_univ _,by omega,w ++ [⟨f,hf⟩],?_⟩
      rw [image_image]
      simp only [DFA.evalFrom_of_append]
      rfl
  obtain ⟨P,hp,lt⟩ := high_edge g zero mono down fast bad hn st init
  obtain ⟨_,w,rfl⟩ := (mem_filter.mp hp).2
  exact ⟨w,by simpa [M] using lt⟩

-- Once the pair height exceeds n, the first endpoint can follow a shortest
-- path to any state. One further prescribed letter still cannot merge it.
include zero mono down fast bad hn in
lemma separate (strong : SimpleReach g) (x y z : Q) (ne : x ≠ y)
    (f : Q → Q) (hf : Good g f) :
    ∃ w, (machine g x).evalFrom x w = z ∧ f ((machine g x).evalFrom y w) ≠ f z := by
  classical
  let M := machine g x
  obtain ⟨u,high⟩ := high_pair g zero mono down fast bad hn x y ne
  let a := M.evalFrom x u
  let b := M.evalFrom y u
  obtain ⟨v,hv⟩ := reachable g strong a z
  change M.evalFrom a v = z at hv
  obtain ⟨t,ht,le⟩ := short_exit M a (univ.erase z) ⟨v,by simp [hv]⟩
  have hit : M.evalFrom a t = z := by simpa using ht
  rw [card_erase_of_mem (mem_univ _),card_univ] at le
  refine ⟨u ++ t,by rw [DFA.evalFrom_of_append]; exact hit,?_⟩
  rw [DFA.evalFrom_of_append]
  intro eq
  change f (M.evalFrom b t) = f z at eq
  have h := canonical_bound g M (fun _ _ => rfl) {a,b} t
  rw [image_insert,image_singleton] at h
  change g {a,b} ≤ g {M.evalFrom a t,M.evalFrom b t} + t.length at h
  rw [hit] at h
  have step := hf {z,M.evalFrom b t}
  have small : g (({z,M.evalFrom b t} : Finset Q).image f) = 0 := (zero _).2 (by simp [eq])
  change Fintype.card Q < g {a,b} at high
  omega

end

-- Keep the final image inside the original fiber in the parent Pin argument.
theorem pin_inside {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hsync : M.IsSynchronizing) (u : List α)
    (hu : 2 ≤ (Finset.univ.image (fun q => M.evalFrom q u)).card) :
    ∃ w : List α, (Finset.univ.image (fun q => M.evalFrom q w)) ⊆ (Finset.univ.image (fun q => M.evalFrom q u)) ∧
      (Finset.univ.image (fun q => M.evalFrom q w)).card < (Finset.univ.image (fun q => M.evalFrom q u)).card ∧
      w.length ≤ 2 * u.length + (Fintype.card Q - (Finset.univ.image (fun q => M.evalFrom q u)).card) + 1 := by
  classical
  let R := Finset.univ.image (fun q => M.evalFrom q u)
  let f (q : Q) : R := ⟨M.evalFrom q u, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨t, ht⟩
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp ht
    exact ⟨q, Subtype.ext hq⟩
  obtain ⟨v, hv, hcoll⟩ := short_fiber_collision M hsync f hsurj Subtype.val (by simpa only [Fintype.card_coe, R] using hu)
  let step (q : Q) := M.evalFrom (M.evalFrom q v) u
  have hnot : ¬ Set.InjOn step R := by
    intro hinj
    apply hcoll
    intro i j h
    exact Subtype.ext (hinj i.property j.property (congrArg Subtype.val h))
  have heq : Finset.univ.image (fun q => M.evalFrom q (u ++ v ++ u)) = R.image step := by
    ext q
    simp [R, step, DFA.evalFrom_of_append, Finset.image_image, Function.comp_def]
  refine ⟨u ++ v ++ u, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    rw [DFA.evalFrom_of_append]
    exact mem_image_of_mem _ (mem_univ _)
  · rw [heq]
    exact lt_of_le_of_ne Finset.card_image_le (fun h => hnot (Finset.injOn_of_card_image_eq h))
  · simp only [Fintype.card_coe] at hv
    simp only [List.length_append]
    change v.length ≤ Fintype.card Q - (Finset.univ.image (fun q => M.evalFrom q u)).card + 1 at hv
    omega

section
variable {Q : Type} [Fintype Q] [DecidableEq Q] (g : Finset Q → ℕ)
variable (zero : ∀ S, g S = 0 ↔ S.card ≤ 1) (mono : Monotone g)
variable (down : ∀ S, 1 < S.card → ∃ f : Q → Q, Good g f ∧ g (S.image f) < g S)
variable (fast : Fast g) (bad : (Fintype.card Q-1)^2 < g univ)
variable (hn : 7 ≤ Fintype.card Q)
variable {I : Type} [Fintype I] [DecidableEq I] {p : Q → I}

-- After reaching rank j, use only pairs inside fibers. This avoids further
-- doublings of the word length in the Pin recurrence.
include zero down in
lemma switch (hp : Factor g p) (i : I) (j : ℕ) (hj : 1 ≤ j)
    (x : Q) (k : ℕ) (lo : j ≤ k) (hi : k ≤ Fintype.card Q)
    (u : List (Letter g))
    (sub : (univ.image (fun q => (machine g x).evalFrom q u)) ⊆ fiber p i)
    (rank : (univ.image (fun q => (machine g x).evalFrom q u)).card ≤ k) :
    g univ + Fintype.card Q + 2 ≤
      2^(k-j) * (u.length + (Fintype.card Q-k) + 2) + (j-1)*(inside p).card + j := by
  let M := machine g x
  induction k,lo using Nat.le_induction generalizing u with
  | base =>
    let S := univ.image (fun q => M.evalFrom q u)
    have link : Links (inside p) S := by
      intro U a ha b hb au bu
      have ne : a ≠ b := fun e => bu (e ▸ au)
      exact ⟨a,ha,b,hb,au,bu,mem_biUnion.mpr ⟨i,mem_univ _,
        mem_powersetCard.mpr ⟨insert_subset (sub ha) (singleton_subset_iff.mpr (sub hb)),
          by simp [ne]⟩⟩⟩
    have h := linked_cost g zero down (inside_stable g hp) S link
    have h' := h.trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right rank 1))
    have le : g univ ≤ g S + u.length := canonical_bound g M (fun _ _ => rfl) univ u
    rw [Nat.sub_self,pow_zero,one_mul]
    omega
  | succ k hk ih =>
    obtain ⟨w,hw,hr,hl⟩ : ∃ w : List (Letter g),
        (univ.image (fun q => M.evalFrom q w)) ⊆ fiber p i ∧
        (univ.image (fun q => M.evalFrom q w)).card ≤ k ∧
        w.length ≤ 2*u.length + (Fintype.card Q-(k+1)) + 1 := by
      by_cases lt : (univ.image (fun q => M.evalFrom q u)).card ≤ k
      · exact ⟨u,sub,lt,by omega⟩
      obtain ⟨v,hv⟩ := canonical_word g M (fun _ _ => rfl) down univ
      have sync : M.IsSynchronizing := ⟨v,sync_of_one M hv⟩
      change (univ.image (fun q => M.evalFrom q u)).card ≤ k+1 at rank
      obtain ⟨w,hsub,hr,hl⟩ := pin_inside M sync u (by omega)
      exact ⟨w,Subset.trans hsub sub,by omega,by omega⟩
    have h := ih (by omega) w hw hr
    have cap : w.length + (Fintype.card Q-k) + 2 ≤
        2 * (u.length + (Fintype.card Q-(k+1)) + 2) := by omega
    rw [show k+1-j = k-j+1 by omega,pow_succ,mul_assoc]
    exact h.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ cap) _) _)

include zero down fast bad in
lemma switch_limit (hp : Factor g p) (i : I) (j : ℕ) (hj : 1 ≤ j)
    (lo : j ≤ (fiber p i).card) :
    (Fintype.card Q-1)^2 + Fintype.card Q + 2 <
      2^((fiber p i).card-j) *
        (cost (Fintype.card I) + (Fintype.card I-1) + (Fintype.card Q-(fiber p i).card) + 2)
        + (j-1)*(inside p).card + j := by
  obtain ⟨u,k,hk,hl,hu⟩ := fast I p hp (univ.erase i)
    (fun he => notMem_erase i univ (he.symm ▸ mem_univ i))
  have eq : k = i := by simpa using hk
  subst k
  rw [card_erase_of_mem (mem_univ _),card_univ] at hl
  obtain ⟨x,_⟩ := hp.1 i
  have sub : (univ.image (fun q => (machine g x).evalFrom q u)) ⊆ fiber p i := by
    intro y hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _,hu z⟩
  have h := switch g zero down hp i j hj x _ lo (card_le_univ _) u sub (card_le_card sub)
  have cap := Nat.mul_le_mul_left (2^((fiber p i).card-j))
    (Nat.add_le_add_right (Nat.add_le_add_right hl (Fintype.card Q-(fiber p i).card)) 2)
  omega

lemma split_bound (p : Q → I) (i : I) :
    2*(inside p).card + 2*(fiber p i).card*(Fintype.card Q-(fiber p i).card) +
      Fintype.card Q ≤ (Fintype.card Q)^2 := by
  let F := fiber p i
  have sub : inside p ⊆ F.powersetCard 2 ∪ Fᶜ.powersetCard 2 := by
    intro P hP
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hP
    by_cases e : j = i
    · subst j; exact mem_union_left _ hj
    · obtain ⟨hs,sz⟩ := mem_powersetCard.mp hj
      refine mem_union_right _ (mem_powersetCard.mpr ⟨?_,sz⟩)
      intro x hx
      exact mem_compl.mpr fun he => e ((mem_filter.mp (hs hx)).2.symm.trans (mem_filter.mp he).2)
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_powersetCard,card_powersetCard,card_compl,Nat.choose_two_right,Nat.choose_two_right] at le
  have ar (k : ℕ) : 2*(k*(k-1)/2) + k ≤ k^2 := by
    cases k with
    | zero => decide
    | succ k =>
      rw [Nat.succ_sub_one]
      have eq : (k+1)^2 = (k+1)*k+(k+1) := by ring
      omega
  have size : F.card + (Fintype.card Q-F.card) = Fintype.card Q :=
    Nat.add_sub_of_le (card_le_univ _)
  have sq := congrArg (fun a : ℕ => a^2) size
  change 2*(inside p).card + 2*F.card*(Fintype.card Q-F.card) + Fintype.card Q ≤ _
  linarith only [le,ar F.card,ar (Fintype.card Q-F.card),size,sq]

-- Use rank three for at least three classes. For two classes the exact
-- cross-pair count suffices at rank three, except at n = 12 or 13 with
-- two fibers of minimum size six. In those cases switch at rank four.
lemma numeric_switch (b m n e : ℕ) (lo : 4 ≤ b) (hi : b ≤ 6)
    (mm : 2 ≤ m) (space : m*b ≤ n)
    (count : 2*e + (b*(m-1)+1)*n ≤ n^2)
    (split : 2*e + 2*b*(n-b) + n ≤ n^2)
    (three : (n-1)^2+n+2 < 2^(b-3)*(cost m+(m-1)+(n-b)+2)+ (3-1)*e+3)
    (four : (n-1)^2+n+2 < 2^(b-4)*(cost m+(m-1)+(n-b)+2)+ (4-1)*e+4) : False := by
  have nb : b ≤ n := le_trans (by simpa using Nat.mul_le_mul_right b (show 1 ≤ m by omega)) space
  have he : (n-1)^2 + 2*n = n^2+1 := by
    have eq : n-1+1 = n := by omega
    conv => rhs; rw [← eq]
    conv => lhs; rhs; rw [← eq]
    ring
  by_cases two : m = 2
  · subst m
    have c : cost 2 = 1 := by decide
    rw [c] at three four
    interval_cases b
    · norm_num at three; omega
    · norm_num at three; omega
    · by_cases big : 14 ≤ n
      · norm_num at three; omega
      have low : 12 ≤ n := by omega
      interval_cases n <;> norm_num at split four <;> omega
  have ge : 3 ≤ m := by omega
  have c : cost m + (m-1) ≤ m^2 + 4 := by
    by_cases small : m ≤ 6
    · interval_cases m <;> decide
    rw [cost,if_neg small]
    have h := Nat.pow_le_pow_left (show m-1+1 ≤ m by omega) 2
    linarith
  have cross : b*(m-1)*n < 2^(b-3)*(m^2+4+(n-b)+2) := by
    have l := Nat.mul_le_mul_left (2^(b-3)) (Nat.add_le_add_right (Nat.add_le_add_right c (n-b)) 2)
    rw [add_mul,one_mul] at count
    omega
  have h1 : (m-1)*n+n = m*n := by rw [← Nat.succ_mul]; congr 1; omega
  have h3 := Nat.mul_le_mul_left m ge
  have sub : n-b+b = n := by omega
  have gain : 3*n + b*m*m ≤ m*n + 3*(m*b) := by
    have v := Nat.mul_le_mul_right (n-m*b) ge
    have v' : n-m*b + m*b = n := by omega
    have h := congrArg (fun t : ℕ => m*t) v'
    linarith only [h,v,v']
  interval_cases b <;> norm_num only [Nat.reduceSub,Nat.reducePow] at cross <;>
    linarith only [ge,space,h1,h3,sub,gain,cross]

include zero mono down fast bad hn in
lemma seven (hp : Factor g p) (i : I) : 7 ≤ (fiber p i).card := by
  have old := big_fibers g zero mono down fast bad hp hn
  obtain ⟨j,_,h⟩ := exists_min_image (univ : Finset I) (fun j => (fiber p j).card)
    ⟨i,mem_univ _⟩
  apply le_trans _ (h i (mem_univ _))
  by_contra! small
  have low := old j
  have minb (k : I) := h k (mem_univ _)
  have m2 : 2 ≤ Fintype.card I := by
    by_contra! h1
    have : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have eq : fiber p j = univ := by ext z; simp [fiber,Subsingleton.elim (p z) j]
    rw [eq,card_univ] at small
    omega
  have space := excess p _ minb
  exact numeric_switch _ _ _ _ low (by omega) m2 (by omega : Fintype.card I * (fiber p j).card ≤ Fintype.card Q)
    (many_bound p _ (by omega) minb) (split_bound p j)
    (switch_limit g zero down fast bad hp j 3 (by decide) (by omega))
    (switch_limit g zero down fast bad hp j 4 (by decide) low)
end

section
variable {Q : Type} [Fintype Q] [DecidableEq Q] (g : Finset Q → ℕ)
variable (zero : ∀ S, g S = 0 ↔ S.card ≤ 1) (mono : Monotone g)
variable (down : ∀ S, 1 < S.card → ∃ f : Q → Q, Good g f ∧ g (S.image f) < g S)
variable (fast : Fast g) (bad : (Fintype.card Q-1)^2 < g univ)
variable (hn : 7 ≤ Fintype.card Q)
variable {E : Finset (Finset Q)}

def edgesIn (E : Finset (Finset Q)) (S : Finset Q) := E.filter fun P => P ⊆ S

-- Grow a connected set one vertex at a time. The crossing edge is new.
omit [Fintype Q] in
lemma span_count (S : Finset Q) (link : Links E S) (ne : S.Nonempty) :
    S.card ≤ (edgesIn E S).card + 1 := by
  obtain ⟨x,hx⟩ := ne
  let A := S.powerset.filter fun U => U.card ≤ (edgesIn E U).card + 1
  have base : {x} ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),by simp⟩
  obtain ⟨U,hU,maxU⟩ := exists_max_image A Finset.card ⟨_,base⟩
  obtain ⟨hs,bound⟩ := mem_filter.mp hU
  have sub := mem_powerset.mp hs
  suffices eq : S = U by rwa [eq]
  have pos := maxU _ base
  rw [card_singleton] at pos
  obtain ⟨u,hu⟩ := card_pos.mp pos
  apply Subset.antisymm _ sub
  intro y hy
  by_contra out
  obtain ⟨a,ha,b,hb,ain,bout,edge⟩ := link U u (sub hu) y hy hu out
  have lt : edgesIn E U ⊂ edgesIn E (insert b U) := by
    refine ⟨?_,?_⟩
    · intro P hp
      obtain ⟨he,hp⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨he,Subset.trans hp (subset_insert _ _)⟩
    · intro rev
      have h : ({a,b} : Finset Q) ∈ edgesIn E (insert b U) :=
        mem_filter.mpr ⟨edge,insert_subset (mem_insert_of_mem ain)
          (singleton_subset_iff.mpr (mem_insert_self _ _))⟩
      exact bout ((mem_filter.mp (rev h)).2 (by simp))
  have h := card_lt_card lt
  have ins : insert b U ∈ A := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hb sub),by rw [card_insert_of_notMem bout]; omega⟩
  have := maxU _ ins
  rw [card_insert_of_notMem bout] at this
  omega

-- Every positive level below the cheapest internal edge must occur outside.
include zero down in
omit [Fintype Q] in
lemma cheap_edge (st : Stable g E) (S : Finset Q) (link : Links E S) (big : 1 < S.card) :
    ∃ P ∈ E, P ⊆ S ∧ g P + S.card ≤ E.card + 2 := by
  have count := span_count S link (card_pos.mp (by omega))
  let D := edgesIn E S
  have pos : 0 < D.card := by unfold D; omega
  obtain ⟨P,hp,minP⟩ := exists_min_image D g (card_pos.mp pos)
  obtain ⟨he,hs⟩ := mem_filter.mp hp
  refine ⟨P,he,hs,?_⟩
  have sub : Icc 1 (g P - 1) ⊆ (E \ D).image g := by
    intro k hk
    obtain ⟨lo,hi⟩ := mem_Icc.mp hk
    obtain ⟨T,ht,rfl⟩ := mem_image.mp (edge_levels g zero down st P he k lo (by omega))
    exact mem_image.mpr ⟨T,mem_sdiff.mpr ⟨ht,fun h => by have := minP T h; omega⟩,rfl⟩
  have h : g P - 1 ≤ (E \ D).card := by
    simpa using (card_le_card sub).trans card_image_le
  have sd : D ⊆ E := filter_subset _ _
  have sum := card_sdiff_add_card_eq_card sd
  change S.card ≤ D.card + 1 at count
  omega

include zero down in
lemma weighted (st : Stable g E) (s : ℕ) (room : s ≤ E.card) (S : Finset Q)
    (link : Links E S) (le : S.card ≤ s+1) :
    2*g S + s*s ≤ s*(2*E.card+1) := by
  induction s generalizing S with
  | zero => simp [(zero S).2 le]
  | succ s ih =>
    have step : ∃ T, Links E T ∧ T.card ≤ s+1 ∧ g S + s ≤ g T + E.card := by
      by_cases small : S.card ≤ s+1
      · exact ⟨S,link,small,by omega⟩
      obtain ⟨P,hp,sub,costP⟩ := cheap_edge g zero down st S link (by omega)
      obtain ⟨T,ht,lt,h⟩ := compress g down st S P link sub (by rw [st.1 P hp]; decide)
      exact ⟨T,ht,by omega,by omega⟩
    obtain ⟨T,ht,size,h⟩ := step
    linarith only [h, ih (by omega) T ht size]

include zero down bad hn in
lemma connected_density (st : Stable g E) (link : Links E univ) :
    3*(Fintype.card Q-1) < 2*E.card := by
  by_contra! le
  let n := Fintype.card Q
  have h := dense_limit g zero down bad E st link hn _ (edge_cost g zero down st)
  obtain ⟨f,hf,drop⟩ := down univ (by rw [card_univ]; omega)
  have lt : (univ.image f).card < n := by
    apply (card_lt_iff_ne_univ _).mpr
    intro eq
    rw [eq] at drop
    exact lt_irrefl _ drop
  change 7 ≤ n at hn
  change n < E.card at h
  change 3*(n-1) ≥ 2*E.card at le
  change (n-1)^2 < g univ at bad
  have w := weighted g zero down st (n-2) (by omega) _ (links_image g st link hf) (by omega)
  have c := Nat.mul_le_mul_left (n-2) (show 2*E.card+1 ≤ 2*n+(n-2) by omega)
  have ar : (n-2)*n+1 = (n-1)^2 := by
    nlinarith [show n-2+2 = n by omega,show n-1+1 = n by omega]
  linarith only [w,c,ar,bad,hf univ]

lemma disconnected_arith (n m e b : ℕ) (low : 2 ≤ m) (b7 : 7 ≤ b)
    (space : m*b ≤ n) (h : (n-1)^2 < cost m + (m-1) + (b-1)*e) :
    3*(n-1) < 2*e := by
  by_contra! small
  have mn : 7*m ≤ n := by nlinarith
  have bn : 2*b ≤ n := (Nat.mul_le_mul_right b low).trans space
  have w := Nat.mul_le_mul (show 2*(b-1) ≤ n-2 by omega) small
  have ar : (n-1)^2 + 2*n = n^2 + 1 := by
    have eq : n-1+1 = n := by omega
    conv => rhs; rw [← eq]
    conv => lhs; rhs; rw [← eq]
    ring
  have v : (n-2)*3*(n-1) + 9*n = 3*n^2 + 6 := by
    have e1 : n-2+2 = n := by omega
    have e2 : n-1 = n-2+1 := by omega
    rw [e2]
    conv => lhs; rhs; rw [← e1]
    conv => rhs; rw [← e1]
    ring
  linarith only [h,w,ar,v,cost_sq m,Nat.pow_le_pow_left mn 2, mn, low,Nat.sub_le m 1]

include zero mono down fast bad hn in
lemma density (st : Stable g E) (ne : E.Nonempty) :
    3*(Fintype.card Q-1) < 2*E.card := by
  classical
  obtain ⟨I,inst,dec,p,hp,links⟩ := components g st ne
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Q by omega)
  by_cases h : Fintype.card I ≤ 1
  · have : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp h
    have full : fiber p (p x) = univ := by ext z; simp [fiber,Subsingleton.elim (p z) (p x)]
    have link := links (p x)
    rw [full] at link
    exact connected_density g zero down bad hn st link
  obtain ⟨i,_,hi⟩ := exists_min_image (univ : Finset I) (fun i => (fiber p i).card)
    ⟨p x,mem_univ _⟩
  have space := excess p _ (fun j => hi j (mem_univ _))
  exact disconnected_arith _ _ _ _ (by omega) (seven g zero mono down fast bad hn hp i)
    (le_trans (Nat.le_add_right _ _) space)
    (fiber_dense g zero mono down fast bad hp i E st (links i))

end


end OMA.P_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H3

open OMA.P_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H3

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1.H3 := by
  classical
  intro Q inst dec hn g zero mono
  dsimp only
  intro down strong bad smaller q
  have fast : Fast g := fast_of_smaller g down q strong smaller
  have big : ∀ (K : Type) [Fintype K] [DecidableEq K] (r : Q → K), Factor g r →
      ∀ i, 4 ≤ (fiber r i).card := by
    intro K inst dec r hr
    exact big_fibers g zero mono down fast bad hr hn
  obtain ⟨x,y,ne,commonPair⟩ := common g zero fast bad hn big
  refine ⟨high_pair g zero mono down fast bad hn,separate g zero mono down fast bad hn strong,
    ?_,x,y,ne,?_⟩
  · exact fun _ nonempty pairs stable => density g zero mono down fast bad hn ⟨pairs,stable⟩ nonempty
  · intro I instI decI p sur lt compat
    have hp : Factor g p := ⟨sur,lt,compat⟩
    exact ⟨commonPair I p hp,fun i => ⟨seven g zero mono down fast bad hn hp i,
      switch_limit g zero down fast bad hp i⟩⟩
