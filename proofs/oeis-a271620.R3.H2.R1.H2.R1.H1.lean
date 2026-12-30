import OMAReductions.R_oeis_a271620_R3_H2_R1_H2_R1

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.ByContra
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Credit: @PeteZahut068
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/293006
/-!
The incidence model follows @dzako, @TheBeems and @seionwon.
The geometry adapts @dzako's six-row reduction to the unrestricted
game, with the geometry and low-color arguments of @PeteZahut068.
The covering and width arguments use Ho's low colors and count
the labels unavailable to the internal blocking pairs.
-/

namespace Ray
open OMA.S_oeis_a271620

private theorem sortedPiles (p : Position) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ p i ≤ p j ∧ p j ≤ p k := by
  by_cases h : p 0 ≤ p 1
  · by_cases g : p 1 ≤ p 2
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h, g⟩
    by_cases f : p 0 ≤ p 2
    · exact ⟨0, 2, 1, by decide, by decide, by decide, f, by omega⟩
    exact ⟨2, 0, 1, by decide, by decide, by decide, by omega, h⟩
  by_cases g : p 0 ≤ p 2
  · exact ⟨1, 0, 2, by decide, by decide, by decide, by omega, g⟩
  by_cases f : p 1 ≤ p 2
  · exact ⟨1, 2, 0, by decide, by decide, by decide, f, by omega⟩
  exact ⟨2, 1, 0, by decide, by decide, by decide, by omega, by omega⟩

private theorem third : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  decide

private theorem orders : ∀ i j k u v w : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    u ≠ v → u ≠ w → v ≠ w →
    (u = i ∧ v = j ∧ w = k) ∨ (u = i ∧ v = k ∧ w = j) ∨
    (u = j ∧ v = i ∧ w = k) ∨ (u = j ∧ v = k ∧ w = i) ∨
    (u = k ∧ v = i ∧ w = j) ∨ (u = k ∧ v = j ∧ w = i) := by
  decide

private theorem geometry :
    ∃ T : Position → ℕ → ℕ → Prop,
      (∀ p, ∃ a r : ℕ, ∀ t d, T p t d ↔
        (t = a ∧ d = a+2*r) ∨ (t = a+3*r ∧ d = a+r) ∨ (t = 2*a+3*r ∧ d = r)) ∧
      (∀ n r t d : ℕ, T ![0,r,n+2*r] t d ↔
        (t = n ∧ d = n+2*r) ∨ (t = n+3*r ∧ d = n+r) ∨ (t = 2*n+3*r ∧ d = r)) ∧
      (∀ p q, IsMove p q → ∃ t d e, T p t d ∧ T q t e ∧ e < d) ∧
      (∀ p t d e, T p t d → e < d → d % 2 = e % 2 → ∃ q, IsMove p q ∧ T q t e) := by
  let F := fun (x y z t d : ℕ) =>
    (2*x + t = y+z ∨ 2*x = y+z+t) ∧ (y+d=z ∨ y=z+d)
  let T := fun (p : Position) (t d : ℕ) =>
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ F (p i) (p j) (p k) t d
  have rot (p : Position) (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (t d : ℕ) : T p t d ↔ F (p i) (p j) (p k) t d ∨
        F (p j) (p i) (p k) t d ∨ F (p k) (p i) (p j) t d := by
    constructor
    · rintro ⟨u,v,w,uv,uw,vw,h⟩
      rcases orders i j k u v w ij ik jk uv uw vw with
        ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
        ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact .inl h
      · left; dsimp only [F] at *; omega
      · exact .inr (.inl h)
      · right; left; dsimp only [F] at *; omega
      · exact .inr (.inr h)
      · right; right; dsimp only [F] at *; omega
    · rintro (h|h|h)
      · exact ⟨i,j,k,ij,ik,jk,h⟩
      · exact ⟨j,i,k,ij.symm,jk,ik,h⟩
      · exact ⟨k,i,j,ik.symm,jk.symm,ij,h⟩
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨i,j,k,ij,ik,jk,h,g⟩ := sortedPiles p
    by_cases u : 2*p j ≤ p i + p k
    · refine ⟨p i + p k - 2*p j, p j - p i, fun t d => ?_⟩
      rw [rot p i j k ij ik jk]
      dsimp only [F]
      omega
    refine ⟨2*p j - (p i + p k), p k - p j, fun t d => ?_⟩
    rw [rot p i j k ij ik jk]
    dsimp only [F]
    omega
  · intro n r t d
    rw [rot _ 0 1 2 (by decide) (by decide) (by decide)]
    change F 0 r (n+2*r) t d ∨ F r 0 (n+2*r) t d ∨ F (n+2*r) 0 r t d ↔ _
    dsimp only [F]
    omega
  · rintro p q ⟨i,j,hij,k,hk,hb,hi,hj,fix⟩
    obtain ⟨l,li,lj⟩ := third i j hij
    have hl := fix l li lj
    refine ⟨(2*p l - (p i+p j)) + (p i+p j - 2*p l), p i-p j, q i-q j,
      ⟨l,i,j,li,lj,hij,?_⟩, ⟨l,i,j,li,lj,hij,?_⟩, ?_⟩
    · dsimp only [F]; omega
    · dsimp only [F]; omega
    · omega
  · rintro p t d e ⟨l,i,j,li,lj,hij,f⟩ lt par
    have go (a b : Fin 3) (la : l ≠ a) (lb : l ≠ b) (ab : a ≠ b)
        (hs : 2*p l+t = p a+p b ∨ 2*p l = p a+p b+t)
        (hd : p a = p b+d) : ∃ q, IsMove p q ∧ T q t e := by
      let k := (d-e)/2
      let q := fun x => if x = a then p a-k else if x = b then p b+k else p x
      have ha : q a = p a-k := by simp [q]
      have hb : q b = p b+k := by simp [q,ab.symm]
      have hl : q l = p l := by simp [q,la,lb]
      have hk : d = e + 2*k := by dsimp [k]; omega
      refine ⟨q, ⟨a,b,ab,k,by omega,by omega,ha,hb,?_⟩, l,a,b,la,lb,ab,?_⟩
      · intro x xa xb
        simp [q,xa,xb]
      · dsimp only [F]; omega
    rcases f with ⟨s,h|h⟩
    · exact go j i lj li hij.symm (by omega) (by omega)
    exact go i j li lj hij s h

/-- Moves are exactly the earlier triples with at least one label in common.
The parameters a,r describe the triple a, a+3r, 2a+3r. -/
private theorem graph :
    ∃ C : Position → ℕ → ℕ → Prop,
      (∀ n r, C ![0,r,n+2*r] n r) ∧
      ∀ p a r, C p a r →
      (∀ q, IsMove p q → ∃ b s, C q b s ∧
        (2*b+3*s < 2*a+3*r ∨ (2*b+3*s = 2*a+3*r ∧ s < r)) ∧
        ∃ t, (t = a ∨ t = a+3*r ∨ t = 2*a+3*r) ∧
          (t = b ∨ t = b+3*s ∨ t = 2*b+3*s)) ∧
      (∀ b s, (2*b+3*s < 2*a+3*r ∨ (2*b+3*s = 2*a+3*r ∧ s < r)) →
        (∃ t, (t = a ∨ t = a+3*r ∨ t = 2*a+3*r) ∧
          (t = b ∨ t = b+3*s ∨ t = 2*b+3*s)) →
        ∃ q, IsMove p q ∧ C q b s) := by
  obtain ⟨T,allT,row,fwd,rev⟩ := geometry
  let W := fun (a r t d : ℕ) =>
    (t = a ∧ d = a+2*r) ∨ (t = a+3*r ∧ d = a+r) ∨ (t = 2*a+3*r ∧ d = r)
  let C := fun (p : Position) (a r : ℕ) => ∀ t d, T p t d ↔ W a r t d
  have inv (a r t : ℕ) (h : t = a ∨ t = a+3*r ∨ t = 2*a+3*r) :
      ∃ d, W a r t d := by
    rcases h with h|h|h
    · exact ⟨_, .inl ⟨h,rfl⟩⟩
    · exact ⟨_, .inr (.inl ⟨h,rfl⟩)⟩
    exact ⟨_, .inr (.inr ⟨h,rfl⟩)⟩
  refine ⟨C, ?_, ?_⟩
  · intro n r t d
    exact row n r t d
  intro p a r hp
  constructor
  · intro q hq
    obtain ⟨b,s,hb⟩ := allT q
    obtain ⟨t,d,e,hd,he,lt⟩ := fwd p q hq
    have pd := (hp t d).mp hd
    have qe := (hb t e).mp he
    dsimp only [W] at pd
    exact ⟨b,s,hb,by omega,t,by omega,by omega⟩
  · rintro b s smaller ⟨t,ta,tb⟩
    obtain ⟨d,hd⟩ := inv a r t ta
    obtain ⟨e,he⟩ := inv b s t tb
    have pd := (hp t d).mpr hd
    dsimp only [W] at hd he
    have lt : e < d := by omega
    have par : d % 2 = e % 2 := by omega
    obtain ⟨q,hq,qe⟩ := rev p t d e pd lt par
    obtain ⟨y,z,hy⟩ := allT q
    have h := (hy t e).mp qe
    have uy : y = b := by omega
    have uz : z = s := by omega
    subst y z
    exact ⟨q,hq,hy⟩

def color (g : Position → ℕ) (a r : ℕ) := g ![0,r,a+2*r]

def label (a r t : ℕ) := t = a ∨ t = a+3*r ∨ t = 2*a+3*r

def prev (b s a r : ℕ) :=
  (2*b+3*s < 2*a+3*r ∨ (2*b+3*s = 2*a+3*r ∧ s < r)) ∧
  ∃ t, label a r t ∧ label b s t

def Greedy (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ a r, (∀ b s, prev b s a r → f b s ≠ f a r) ∧
    ∀ c, c < f a r → ∃ b s, prev b s a r ∧ f b s = c

theorem greedy {g : Position → ℕ} (hg : IsGrundy g) : Greedy (color g) := by
  obtain ⟨C,canonical,both⟩ := graph
  have eq (m : ℕ) : ∀ a r, 2*a+3*r = m → ∀ p q, C p a r → C q a r → g p = g q := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a r
      induction r using Nat.strong_induction_on generalizing a with
      | h r jt =>
        intro ar p q hp hq
        have le (p q : Position) (hp : C p a r) (hq : C q a r) : g p ≤ g q := by
          apply (hg p).2
          intro y hy ey
          obtain ⟨b,s,cy,lt,touch⟩ := (both _ _ _ hp).1 y hy
          obtain ⟨z,hz,cz⟩ := (both _ _ _ hq).2 b s lt touch
          apply (hg q).1 z hz
          refine Eq.trans ?_ ey
          rcases lt with l | ⟨l,rs⟩
          · exact ih _ (by omega) b s rfl z y cz cy
          exact jt s rs b (by omega) z y cz cy
        exact le_antisymm (le p q hp hq) (le q p hq hp)
  intro a r
  have go := both _ _ _ (canonical a r)
  constructor
  · rintro b s ⟨lt,touch⟩ e
    obtain ⟨q,mv,cq⟩ := go.2 b s lt touch
    exact (hg _).1 q mv ((eq _ b s rfl _ _ cq (canonical b s)).trans e)
  · intro c hc
    by_contra no
    apply hc.not_ge
    apply (hg _).2
    intro q mv ce
    obtain ⟨b,s,cq,lt,touch⟩ := go.1 q mv
    exact no ⟨b,s,⟨lt,touch⟩,(eq _ b s rfl _ _ (canonical b s) cq).trans ce⟩
end Ray

namespace Ray

variable {f : ℕ → ℕ → ℕ}

/-- At a given label a color can occur on at most one pair. -/
theorem unique (hf : Greedy f) {a r b s t : ℕ}
    (ha : label a r t) (hb : label b s t)
    (e : f a r = f b s) : a = b ∧ r = s := by
  have h1 : ¬(2*a+3*r < 2*b+3*s ∨ (2*a+3*r = 2*b+3*s ∧ r < s)) :=
    fun lt => (hf b s).1 a r ⟨lt,t,hb,ha⟩ e
  have h2 : ¬(2*b+3*s < 2*a+3*r ∨ (2*b+3*s = 2*a+3*r ∧ s < r)) :=
    fun lt => (hf a r).1 b s ⟨lt,t,ha,hb⟩ e.symm
  omega

private theorem inject (hf : Greedy f) (a : ℕ) : Function.Injective (f a) :=
  fun _ _ e => (unique hf (a := a) (b := a) (t := a) (.inl rfl) (.inl rfl) e).2

private theorem first (hf : Greedy f) (n r : ℕ) : f n 0 ≤ f n r := by
  by_contra! h
  obtain ⟨b,s,⟨lt,t,ht,ht'⟩,e⟩ := (hf n 0).2 _ h
  have htn : label b s n := by
    unfold label at *
    omega
  have := unique hf htn (show label n r n from .inl rfl) e
  omega

theorem strict (hf : Greedy f) (n r : ℕ) (hr : 0 < r) : f n 0 < f n r :=
  lt_of_le_of_ne (first hf n r) (fun h => hr.ne (inject hf _ h))

/-- Relational pigeonhole bound. -/
private theorem charge {s t : Finset ℕ} (R : ℕ → ℕ → Prop)
    (ex : ∀ x ∈ s, ∃ y ∈ t, R x y)
    (inj : ∀ x z y : ℕ, R x y → R z y → x = z) :
    s.card ≤ t.card := by
  classical
  let w (x : s) : t :=
    ⟨(ex x.val x.property).choose, (ex x.val x.property).choose_spec.1⟩
  have hw (x : s) : R x.val (w x).val := (ex x.val x.property).choose_spec.2
  apply Finset.card_le_card_of_injective (f := w)
  intro a b h
  apply Subtype.ext
  exact inj a.val b.val (w b).val (by rw [← h]; exact hw a) (hw b)

/-- An index t encodes the label n+3t. It is a sum if it occurs as
the largest label of a triple of color c. -/
private def SumAt (f : ℕ → ℕ → ℕ) (n c t : ℕ) :=
  ∃ a r : ℕ, 2*a+3*r = n+3*t ∧ f a r = c

open scoped Classical in
private noncomputable def free (f : ℕ → ℕ → ℕ) (n c L : ℕ) :=
  ((Finset.range (L+1)).filter fun t => 0 < t ∧ ¬SumAt f n c t)

private theorem mem_free {n c L t : ℕ} :
    t ∈ free f n c L ↔ t ≤ L ∧ 0 < t ∧ ¬SumAt f n c t := by
  simp [free, Nat.lt_succ_iff]

private theorem size_free (f : ℕ → ℕ → ℕ) (n c L : ℕ) : (free f n c L).card ≤ L := by
  apply le_trans _ (Finset.card_range L).le
  apply charge (fun x y => x = y+1)
  · intro x hx
    rw [mem_free] at hx
    exact ⟨x-1,Finset.mem_range.mpr (by omega),by omega⟩
  · intros; omega

private theorem many_free (hf : Greedy f) (n c L : ℕ) :
    L ≤ (free f n c L).card + ((n + 3*L)/6 + 1) := by
  classical
  let t := (Finset.range (L+1)).filter (fun i => 0 < i ∧ SumAt f n c i)
  have bound : t.card ≤ (n + 3*L)/6 + 1 := by
    apply le_trans _ (Finset.card_range _).le
    apply charge (fun i y => ∃ a r, 2*a+3*r = n+3*i ∧ f a r = c ∧ y = a/3)
    · intro i hi
      obtain ⟨hi,_,a,r,ar,e⟩ := Finset.mem_filter.mp hi
      rw [Finset.mem_range] at hi
      exact ⟨a/3,Finset.mem_range.mpr (by omega),a,r,ar,e,rfl⟩
    · rintro i j y ⟨a,r,ar,e,ay⟩ ⟨b,s,bs,e',by'⟩
      have h : a = b := by omega
      subst b
      have := inject hf a (e.trans e'.symm)
      omega
  have sub : Finset.range (L+1) ⊆ insert 0 (free f n c L ∪ t) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_insert,Finset.mem_union,mem_free]
    by_cases h : SumAt f n c i
    · by_cases z : i = 0
      · exact .inl z
      exact .inr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,by omega,h⟩))
    exact or_iff_not_imp_left.mpr fun z => .inl ⟨by omega,by omega,h⟩
  have h1 := Finset.card_le_card sub
  rw [Finset.card_range] at h1
  have h2 := Finset.card_insert_le 0 (free f n c L ∪ t)
  have h3 := Finset.card_union_le (free f n c L) t
  omega

end Ray

namespace Ray

variable {f : ℕ → ℕ → ℕ}

private theorem zero_gap (hf : Greedy f) {a r} (e : f a r = 0) : r = 0 := by
  by_contra h
  have := strict hf a r (by omega)
  omega

theorem zero_half (hf : Greedy f) {a} (e : f a 0 ≠ 0) :
    a ≠ 0 ∧ a % 2 = 0 ∧ f (a/2) 0 = 0 := by
  obtain ⟨b,s,⟨lt,t,ht,hb⟩,z⟩ := (hf a 0).2 0 (by omega)
  obtain rfl := zero_gap hf z
  unfold label at *
  have : b = a/2 := by omega
  subst b
  exact ⟨by omega,by omega,z⟩

/-- The color-one triples consist of a diagonal family, a family of
gap two, and the single initial pair on labels 0 and 3. -/
private def OnePair (a r : ℕ) :=
  (a % 4 = 2 ∧ r = 0) ∨ (a = 0 ∧ r = 1) ∨ (a % 4 = 1 ∧ r = 2)

private theorem one_pos (hf : Greedy f) {a r} (h : OnePair a r) : 0 < f a r := by
  by_contra! hz
  obtain rfl := zero_gap hf (Nat.eq_zero_of_le_zero hz)
  have ha : a % 4 = 2 := by unfold OnePair at h; omega
  have hhalf : f (a/2) 0 = 0 := by
    by_contra no
    have := zero_half hf no
    omega
  have := unique hf (show label (a/2) 0 a from .inr (.inr (by omega)))
    (show label a 0 a from .inl rfl) (hhalf.trans (Nat.eq_zero_of_le_zero hz).symm)
  omega

private theorem one_disjoint {a r b s : ℕ} (h₁ : OnePair a r) (h₂ : OnePair b s)
    (h : prev b s a r) : False := by
  obtain ⟨lt,t,ha,hb⟩ := h
  unfold OnePair at h₁ h₂
  unfold label at ha hb
  rcases h₁ with h₁|h₁|h₁ <;> rcases h₂ with h₂|h₂|h₂ <;> omega

private theorem sum_four (x : ℕ) (hx : 0 < x) (mult : x % 4 = 0) :
    ∃ b s, OnePair b s ∧ 2*b+3*s = x := by
  by_cases h : x % 8 = 0
  · exact ⟨(x-6)/2,2,.inr (.inr ⟨by omega,rfl⟩),by omega⟩
  exact ⟨x/2,0,.inl ⟨by omega,rfl⟩,by omega⟩

private theorem one_block (hf : Greedy f) {a r} (pos : 0 < f a r) (h : ¬OnePair a r) :
    ∃ b s, OnePair b s ∧ prev b s a r := by
  have before (t) (ht : label a r t) (h₁ : 0 < t) (h₂ : t % 4 = 0)
      (h₃ : t < 2*a+3*r) : ∃ b s, OnePair b s ∧ prev b s a r := by
    obtain ⟨b,s,hb,e⟩ := sum_four t h₁ h₂
    exact ⟨b,s,hb,.inl (by omega),t,ht,.inr (.inr e.symm)⟩
  unfold OnePair at h
  by_cases hr : r = 0
  · subst r
    have := zero_half hf pos.ne'
    exact before a (.inl rfl) (by omega) (by omega) (by omega)
  by_cases ha : a = 0 ∨ a = 3
  · exact ⟨0,1,.inr (.inl ⟨rfl,rfl⟩),.inl (by omega),a,.inl rfl,by unfold label; omega⟩
  by_cases hm : a % 4 = 0
  · exact before a (.inl rfl) (by omega) hm (by omega)
  by_cases hm₂ : a % 4 = 2
  · exact ⟨a,0,.inl ⟨hm₂,rfl⟩,.inl (by omega),a,.inl rfl,.inl rfl⟩
  by_cases hm₃ : a % 4 = 3
  · exact ⟨a-6,2,.inr (.inr ⟨by omega,rfl⟩),.inl (by omega),a,.inl rfl,
      .inr (.inl (by omega))⟩
  by_cases small : r = 1
  · exact before (a+3*r) (.inr (.inl rfl)) (by omega) (by omega) (by omega)
  exact ⟨a,2,.inr (.inr ⟨by omega,rfl⟩),.inl (by omega),a,.inl rfl,.inl rfl⟩

private theorem one_iff (hf : Greedy f) (a r : ℕ) : f a r = 1 ↔ OnePair a r := by
  suffices H : ∀ m a r, 2*a+3*r = m → (f a r = 1 ↔ OnePair a r) from H _ a r rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a r
    induction r using Nat.strong_induction_on generalizing a with
    | h r jt =>
      intro ar
      have old (b s : ℕ) (p : prev b s a r) : f b s = 1 ↔ OnePair b s := by
        rcases p.1 with h | ⟨h,rs⟩
        · exact ih _ (by omega) b s rfl
        exact jt s rs b (by omega)
      constructor
      · intro e
        by_contra no
        obtain ⟨b,s,op,p⟩ := one_block hf (by omega : 0 < f a r) no
        exact (hf a r).1 b s p (((old _ _ p).mpr op).trans e.symm)
      · intro op
        have := one_pos hf op
        by_contra no
        obtain ⟨b,s,p,e⟩ := (hf a r).2 1 (by omega)
        exact one_disjoint op ((old _ _ p).mp e) p

theorem double_eight (hf : Greedy f) {a} (h : 2 ≤ f a 0) : a % 8 = 0 := by
  have ha := zero_half hf (by omega : f a 0 ≠ 0)
  have h₂ : a % 4 ≠ 2 := by
    intro hm
    have := (one_iff hf a 0).mpr (.inl ⟨hm,rfl⟩)
    omega
  by_contra no
  have h₃ : f (a/4) 0 = 0 := by
    by_contra h₄
    have := zero_half hf h₄
    omega
  have := unique hf (show label (a/4) 0 (a/2) from .inr (.inr (by omega)))
    (show label (a/2) 0 (a/2) from .inl rfl) (h₃.trans ha.2.2.symm)
  omega

end Ray

namespace Ray

variable {f : ℕ → ℕ → ℕ} {c a b u v x y p q : ℕ}

/-- An edge has two endpoints in the same residue class. -/
private def Edge (f : ℕ → ℕ → ℕ) (c a b : ℕ) :=
  ∃ r : ℕ, b = a+3*r ∧ f a r = c

private def touches (a b t : ℕ) := t = a ∨ t = b ∨ t = a+b

private theorem Edge.info (e : Edge f c a b) : a ≤ b ∧ a % 3 = b % 3 := by
  obtain ⟨r,h,_⟩ := e
  omega

private theorem same (hf : Greedy f) (e : Edge f c a b) (e' : Edge f c p q)
    {t : ℕ} (h : touches a b t) (h' : touches p q t) : a = p ∧ b = q := by
  obtain ⟨r,rfl,er⟩ := e
  obtain ⟨s,rfl,es⟩ := e'
  unfold touches at *
  have := unique hf (show label a r t by unfold label; omega)
    (show label p s t by unfold label; omega) (er.trans es.symm)
  omega

private theorem double (hf : Greedy f) (hc : 2 ≤ c) (e : Edge f c a a) : a % 8 = 0 := by
  obtain ⟨r,hr,er⟩ := e
  have : r = 0 := by omega
  subst r
  exact double_eight hf (by omega : 2 ≤ f a 0)

private def Later (f : ℕ → ℕ → ℕ) (c u v : ℕ) :=
  ∃ b, v < b ∧ Edge f c u b

private def Trial (f : ℕ → ℕ → ℕ) (c u v y : ℕ) :=
  u < y ∧ y ≤ v ∧ u % 3 = y % 3 ∧
  ∃ p q, u < p ∧ Edge f c p q ∧ (y = p ∨ y = q)

private def Hit (f : ℕ → ℕ → ℕ) (c u y p q : ℕ) :=
  Edge f c p q ∧ u < p ∧ q < y ∧ p+q = u+y

private def slot (f : ℕ → ℕ → ℕ) (u y : ℕ) := f u ((y-u)/3)

private theorem free_hit (hf : Greedy f) (hu : Later f c u v)
    (hy : Trial f c u v y) (high : c ≤ slot f u y) :
    ∃ p q, Hit f c u y p q := by
  obtain ⟨b,hb,eb⟩ := hu
  obtain ⟨uy,yv,md,a,d,ua,ed,hday⟩ := hy
  let r := (y-u)/3
  have ry : y = u+3*r := by unfold r; omega
  change c ≤ f u r at high
  have gt : c < f u r := by
    by_contra! h
    have e : Edge f c u y := ⟨r,ry,by omega⟩
    have := same hf eb e (t := u) (.inl rfl) (.inl rfl)
    omega
  obtain ⟨p,s,⟨lt,t,ht,hp⟩,es⟩ := (hf u r).2 c gt
  have ep : Edge f c p (p+3*s) := ⟨s,rfl,es⟩
  have no_u : ¬touches p (p+3*s) u := by
    intro tu
    have := same hf ep eb tu (.inl rfl)
    omega
  have no_y : ¬touches p (p+3*s) y := by
    intro ty
    have := same hf ep ed ty (by unfold touches; omega)
    have := ed.info
    omega
  unfold touches at no_u no_y
  unfold label at ht hp
  exact ⟨p, p+3*s, ep, by omega, by omega, by omega⟩

private theorem children (hy : Trial f c u v y) (hit : Hit f c u y p q) :
    Trial f c u v p ∧ Trial f c u v q := by
  obtain ⟨ep,up,qy,eq⟩ := hit
  obtain ⟨uy,yv,md,_⟩ := hy
  have := ep.info
  exact ⟨⟨up,by omega,by omega,p,q,up,ep,.inl rfl⟩,
    ⟨by omega,by omega,by omega,p,q,up,ep,.inr rfl⟩⟩

open scoped Classical in
private noncomputable def trials (f : ℕ → ℕ → ℕ) (c u v : ℕ) :=
  (Finset.range (v+1)).filter (Trial f c u v)

private theorem mem_trials : y ∈ trials f c u v ↔ Trial f c u v y := by
  classical
  rw [trials, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.2.1),h⟩⟩

private noncomputable def low (f : ℕ → ℕ → ℕ) (c u v : ℕ) :=
  (trials f c u v).filter (fun y => slot f u y < c)

private noncomputable def high (f : ℕ → ℕ → ℕ) (c u v : ℕ) :=
  (trials f c u v).filter (fun y => ¬ slot f u y < c)

private theorem split_count : (low f c u v).card + (high f c u v).card = (trials f c u v).card :=
  Finset.card_filter_add_card_filter_not _

private theorem low_bound (hf : Greedy f) (c u v : ℕ) :
    (low f c u v).card ≤ c-1 := by
  have H (y) (hy : y ∈ low f c u v) : 0 < slot f u y ∧ slot f u y < c ∧
      y = u+3*((y-u)/3) := by
    obtain ⟨ty,h⟩ := Finset.mem_filter.mp hy
    obtain ⟨uy,yv,md,_⟩ := mem_trials.mp ty
    have := strict hf u ((y-u)/3) (by omega)
    unfold slot at *
    exact ⟨by omega,h,by omega⟩
  apply le_trans _ (Finset.card_range _).le
  refine charge (fun y z => slot f u y = z+1 ∧ y = u+3*((y-u)/3)) ?_ ?_
  · intro y hy
    have := H y hy
    exact ⟨slot f u y - 1,Finset.mem_range.mpr (by omega),by omega,this.2.2⟩
  · rintro i j z ⟨hi,ei⟩ ⟨hj,ej⟩
    have := inject hf u (hi.trans hj.symm)
    omega

private theorem get_hit (hf : Greedy f) (hu : Later f c u v) (hy : y ∈ high f c u v) :
    ∃ p q, Hit f c u y p q ∧ p ∈ trials f c u v ∧ q ∈ trials f c u v := by
  obtain ⟨ty,ge⟩ := Finset.mem_filter.mp hy
  have t := mem_trials.mp ty
  obtain ⟨p,q,h⟩ := free_hit hf hu t (Nat.le_of_not_lt ge)
  have ch := children t h
  exact ⟨p,q,h,mem_trials.mpr ch.1,mem_trials.mpr ch.2⟩
end Ray

namespace Ray
variable {f : ℕ → ℕ → ℕ} {c a b u v x y p q : ℕ}

private def Protected (f : ℕ → ℕ → ℕ) (c u v x : ℕ) : Prop :=
  Trial f c u v x ∧ ∀ z w, Edge f c z w → (x = z ∨ x = w) → v < w ∨ u+v < z+w

private theorem protected_bound (hf : Greedy f) (hu : Later f c u v)
    {P : Finset ℕ} (hp : ∀ x ∈ P, Protected f c u v x) : P.card ≤ c - 1 := by
  have sub : P ⊆ trials f c u v := fun x hx => mem_trials.mpr (hp x hx).1
  have h : (high f c u v).card ≤ (trials f c u v \ P).card := by
    refine charge (fun y p => ∃ q, Hit f c u y p q) ?_ ?_
    · intro y hy
      obtain ⟨p,q,hit,pt,qt⟩ := get_hit hf hu hy
      obtain ⟨e,up,qy,sm⟩ := hit
      have no : p ∉ P := by
        intro h
        have := (hp p h).2 p q e (.inl rfl)
        have yv := (mem_trials.mp qt).2.1
        have yb := (mem_trials.mp (Finset.mem_filter.mp hy).1).2.1
        omega
      exact ⟨p,Finset.mem_sdiff.mpr ⟨pt,no⟩,q,e,up,qy,sm⟩
    · rintro i j p ⟨q,eq,_,_,is⟩ ⟨r,er,_,_,js⟩
      have := same hf eq er (t := p) (.inl rfl) (.inl rfl)
      omega
  have := Finset.card_sdiff_add_card_eq_card sub
  have := low_bound hf c u v
  have := split_count (f := f) (c := c) (u := u) (v := v)
  omega

open scoped Classical in
private noncomputable def cross (f : ℕ → ℕ → ℕ) (c v m : ℕ) :=
  (Finset.range (v+1)).filter fun x => m%3 = x%3 ∧ Later f c x v

private theorem mem_cross {m} : x ∈ cross f c v m ↔ x ≤ v ∧ m%3 = x%3 ∧ Later f c x v := by
  simp [cross, Nat.lt_succ_iff]

private theorem later_protected (hf : Greedy f) (ux : u < x) (xv : x ≤ v)
    (md : u%3 = x%3) (h : Later f c x v) : Protected f c u v x := by
  obtain ⟨b,hb,eb⟩ := h
  refine ⟨⟨ux,xv,md,x,b,ux,eb,.inl rfl⟩,?_⟩
  intro z w e hit
  have := same hf eb e (t := x) (.inl rfl) (by unfold touches; omega)
  omega

private theorem cross_bound (hf : Greedy f) {c} (hc : 0 < c) (v m : ℕ) :
    (cross f c v m).card ≤ c := by
  by_cases h : (cross f c v m).Nonempty
  · let u := (cross f c v m).min' h
    have hu : u ∈ cross f c v m := Finset.min'_mem _ _
    obtain ⟨uv,md,lu⟩ := mem_cross.mp hu
    have b : ((cross f c v m).erase u).card ≤ c-1 := by
      apply protected_bound hf lu
      intro x hx
      obtain ⟨ne,hx⟩ := Finset.mem_erase.mp hx
      have hmin : u ≤ x := Finset.min'_le _ x hx
      obtain ⟨xv,xm,lx⟩ := mem_cross.mp hx
      exact later_protected hf (by omega) xv (by omega) lx
    have := Finset.card_erase_add_one hu
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
  omega

end Ray

namespace Ray
variable {f : ℕ → ℕ → ℕ} {c a b u v x y p q : ℕ}

/-- Count both endpoints of each selected pair. The only overlap
in their two images occurs on doubles. -/
private theorem endpoint_bound (hf : Greedy f) {A T : Finset ℕ}
    (R : ℕ → ℕ → ℕ → Prop) (e : ∀ i ∈ A, ∃ p q, R i p q)
    (edges : ∀ i p q, R i p q → Edge f c p q)
    (src : ∀ i j p q, R i p q → R j p q → i = j)
    (dest : ∀ i ∈ A, ∀ p q, R i p q → p ∈ T ∧ q ∈ T)
    (D : ℕ) (bound : ∀ S : Finset ℕ, (∀ p ∈ S, ∃ i ∈ A, R i p p) → S.card ≤ D) :
    2 * A.card ≤ T.card + D := by
  classical
  have chosen : ∀ i, ∃ p q, i ∈ A → R i p q := by
    intro i
    by_cases hi : i ∈ A
    · obtain ⟨p,q,h⟩ := e i hi
      exact ⟨p,q,fun _ => h⟩
    exact ⟨0,0,fun h => (hi h).elim⟩
  let l := fun i => (chosen i).choose
  let r := fun i => (chosen i).choose_spec.choose
  have h (i) (hi : i ∈ A) : R i (l i) (r i) := (chosen i).choose_spec.choose_spec hi
  have same' (i j) (hi : i ∈ A) (hj : j ∈ A) (t)
      (it : touches (l i) (r i) t) (jt : touches (l j) (r j) t) : i = j := by
    obtain ⟨hl,hr⟩ := same hf (edges _ _ _ (h i hi)) (edges _ _ _ (h j hj)) it jt
    exact src i j _ _ (h i hi) (by rw [hl,hr]; exact h j hj)
  have il : Set.InjOn l A := fun i hi j hj x =>
    same' i j hi hj (l i) (.inl rfl) (.inl x)
  have ir : Set.InjOn r A := fun i hi j hj x =>
    same' i j hi hj (r i) (.inr (.inl rfl)) (.inr (.inl x))
  have big : A.image l ∪ A.image r ⊆ T := by
    intro x hx
    rcases Finset.mem_union.mp hx with hl|hr
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
      exact (dest _ hi _ _ (h i hi)).1
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    exact (dest _ hi _ _ (h i hi)).2
  have small : (A.image l ∩ A.image r).card ≤ D := by
    apply bound
    intro x hx
    obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hr
    have := same' i j hi hj (l i) (.inl rfl) (.inr (.inl eq.symm))
    subst j
    exact ⟨i,hi,by simpa only [eq] using h i hi⟩
  have comb := Finset.card_union_add_card_inter (A.image l) (A.image r)
  rw [Finset.card_image_of_injOn il,Finset.card_image_of_injOn ir] at comb
  have := Finset.card_le_card big
  omega

/-- Distinct integers in an interval whose separation is at least d. -/
private theorem spaced {S : Finset ℕ} {l d h : ℕ} (pos : 0 < d)
    (inside : ∀ i ∈ S, l < i ∧ i ≤ l+h)
    (gap : ∀ i ∈ S, ∀ j ∈ S, i < j → i+d ≤ j) :
    S.card ≤ (h+d-1)/d := by
  have eq : h ≤ (h+d-1)/d*d := by
    have hx := Nat.div_add_mod (h+d-1) d
    have hl := Nat.mod_lt (h+d-1) pos
    rw [Nat.mul_comm] at hx
    omega
  apply le_trans _ (Finset.card_range _).le
  apply Finset.card_le_card_of_injOn (fun i => (i-l-1)/d)
  · intro i hi
    have := inside _ hi
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr (by omega))
  · have strict (i j) (hi : i ∈ S) (hj : j ∈ S) (lt : i < j) :
        (i-l-1)/d < (j-l-1)/d := by
      have g := gap i hi j hj lt
      have a := inside i hi
      have step := Nat.div_le_div_right (show i-l-1 + d ≤ j-l-1 by omega) (c := d)
      rw [Nat.add_div_right _ pos] at step
      omega
    intro i hi j hj h
    dsimp only at h
    rcases lt_trichotomy i j with lt|ee|gt
    · have := strict i j hi hj lt
      omega
    · exact ee
    have := strict j i hj hi gt
    omega

private theorem high_bound (hf : Greedy f) (hc : 2 ≤ c) (hu : Later f c u v) :
    2*(high f c u v).card ≤ (trials f c u v).card + ((v-u)+47)/48 := by
  refine endpoint_bound (c := c) hf (Hit f c u) ?_ (fun _ _ _ h => h.1) ?_ ?_ _ ?_
  · intro y hy
    obtain ⟨p,q,h,_,_⟩ := get_hit hf hu hy
    exact ⟨p,q,h⟩
  · rintro i j p q ⟨_,_,_,hi⟩ ⟨_,_,_,hj⟩
    omega
  · intro y hy p q h
    have := children (mem_trials.mp (Finset.mem_filter.mp hy).1) h
    exact ⟨mem_trials.mpr this.1,mem_trials.mpr this.2⟩
  intro S hs
  have hx (p) (hp : p ∈ S) : u < p ∧ 2*p ≤ u+v ∧ p%8=0 ∧ p%3=u%3 := by
    obtain ⟨y,hy,e,up,lt,eq⟩ := hs p hp
    obtain ⟨uy,yv,md,_⟩ := mem_trials.mp (Finset.mem_filter.mp hy).1
    exact ⟨up,by omega,double hf hc e,by omega⟩
  have b : S.card ≤ ((v-u)/2 + 24 - 1)/24 := by
    apply spaced (l := u) (by decide)
    · intro i hi
      have := hx i hi
      omega
    · intro i hi j hj h
      have := hx i hi
      have := hx j hj
      omega
  omega
end Ray

namespace Ray

variable {f : ℕ → ℕ → ℕ} {c a b u v x y p q : ℕ}

open scoped Classical in
private noncomputable def sums (f : ℕ → ℕ → ℕ) (c u v : ℕ) :=
  (Finset.range (v+1)).filter fun y => u < y ∧ u%3 = y%3 ∧ ∃ p q, Edge f c p q ∧ p+q = y

private theorem mem_sums : y ∈ sums f c u v ↔
    u < y ∧ y ≤ v ∧ u%3 = y%3 ∧ ∃ p q, Edge f c p q ∧ p+q = y := by
  classical
  rw [sums,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

private theorem doubled_spacing {S : Finset ℕ} {l t d : ℕ} (pos : 0 < d)
    (inside : ∀ i ∈ S, l < 2*i ∧ 2*i ≤ t)
    (gap : ∀ i ∈ S, ∀ j ∈ S, i < j → 2*i+d ≤ 2*j) :
    S.card ≤ (t-l+d-1)/d := by
  have h : Set.InjOn (fun i : ℕ => 2*i) S := by
    intro i _ j _ e
    dsimp at e
    omega
  rw [← Finset.card_image_of_injOn h]
  apply spaced (l := l) pos
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have := inside i hi
    omega
  · intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact gap i hi j hj (by omega)

private theorem sums_bound (hf : Greedy f) (hc : 2 ≤ c) (u v : ℕ) :
    2*(sums f c u v).card ≤ (v-u+5)/6+2*c+(v-u+47)/48 := by
  classical
  let M := (Finset.range (v+1)).filter fun x => u < 2*x ∧ 2*x ≤ v ∧ x%3=(2*u)%3
  let rightPt := fun y =>
    ∃ p, p ∈ cross f c (v/2) (2*u) ∧ Edge f c p y
  let R := (Finset.range (v+1)).filter rightPt
  let L := cross f c (u/2) (2*u)
  let T := L ∪ M ∪ R
  have ml : M.card ≤ (v-u+6-1)/6 := by
    apply doubled_spacing (by decide)
    · intro x hx
      have := (Finset.mem_filter.mp hx).2
      omega
    intro i hi j hj h
    have := (Finset.mem_filter.mp hi).2
    have := (Finset.mem_filter.mp hj).2
    omega
  have cl : L.card ≤ c := cross_bound hf (by omega) _ _
  have cr : R.card ≤ c := by
    apply le_trans _ (cross_bound hf (by omega : 0<c) (v/2) (2*u))
    apply charge (fun y p => Edge f c p y)
    · intro y hy
      exact (Finset.mem_filter.mp hy).2
    · intro i j p ei ej
      exact (same hf ei ej (t := p) (.inl rfl) (.inl rfl)).2
  have t : T.card ≤ (v-u+5)/6+2*c := by
    have h : T.card ≤ (L ∪ M).card+R.card := Finset.card_union_le _ _
    have := Finset.card_union_le L M
    omega
  apply le_trans _ (Nat.add_le_add t (Nat.le_refl ((v-u+47)/48)))
  refine endpoint_bound (c := c) hf (fun y p q => Edge f c p q ∧ p+q=y)
    (fun y hy => (mem_sums.mp hy).2.2.2) (fun _ _ _ h => h.1) ?_ ?_ _ ?_
  · rintro i j p q ⟨_,hi⟩ ⟨_,hj⟩; omega
  · rintro y hy p q ⟨e,eq⟩
    obtain ⟨uy,yv,md,_⟩ := mem_sums.mp hy
    have := e.info
    constructor
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      by_cases ht : 2*p ≤ u
      · exact .inl (mem_cross.mpr ⟨by omega,by omega,q,by omega,e⟩)
      exact .inr (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),by omega,by omega,by omega⟩)
    apply Finset.mem_union.mpr
    by_cases ht : 2*q ≤ v
    · exact .inl (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),by omega,ht,by omega⟩)))
    exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),p,
      mem_cross.mpr ⟨by omega,by omega,q,by omega,e⟩,e⟩)
  intro S hs
  have H (p) (hp : p ∈ S) : u < 2*p ∧ 2*p ≤ v ∧ p%3=(2*u)%3 ∧ p%8=0 := by
    obtain ⟨y,hy,e,eq⟩ := hs p hp
    obtain ⟨uy,yv,md,_⟩ := mem_sums.mp hy
    exact ⟨by omega,by omega,by omega,double hf hc e⟩
  have b : S.card ≤ (v-u+48-1)/48 := by
    apply doubled_spacing (by decide)
    · intro p hp; have := H p hp; omega
    intro i hi j hj h
    have := H i hi
    have := H j hj
    omega
  omega
end Ray

namespace Ray

variable {f : ℕ → ℕ → ℕ} {c a b u v x y p q : ℕ}

private noncomputable def left (f : ℕ → ℕ → ℕ) (c a : ℕ) := (cross f c a a).erase a
private noncomputable def spent (f : ℕ → ℕ → ℕ) (c a : ℕ) :=
  (left f c a).filter fun x => slot f x a < c

private theorem mem_left : x ∈ left f c a ↔ x < a ∧ a%3 = x%3 ∧ Later f c x a := by
  rw [left,Finset.mem_erase,mem_cross]
  exact ⟨fun h => ⟨by omega,h.2.2⟩,fun h => ⟨h.1.ne,h.1.le,h.2⟩⟩

private theorem edge_slot (f : ℕ → ℕ → ℕ) {x y : ℕ} (xy : x ≤ y) (md : x%3 = y%3) :
    Edge f (slot f x y) x y := ⟨(y-x)/3,by omega,rfl⟩

private theorem spend (hf : Greedy f) (c a v : ℕ) :
    (low f c a v).card + (spent f c a).card ≤ c-1 := by
  have h (x) (hx : x ∈ low f c a v ∪ spent f c a) :
      min x a < max x a ∧ min x a%3 = max x a%3 ∧ slot f (min x a) (max x a) < c := by
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨t,lt⟩ := Finset.mem_filter.mp h
      obtain ⟨ax,_,md,_⟩ := mem_trials.mp t
      rw [min_eq_right ax.le, max_eq_left ax.le]
      exact ⟨ax,md,lt⟩
    obtain ⟨t,lt⟩ := Finset.mem_filter.mp h
    obtain ⟨xa,md,_⟩ := mem_left.mp t
    rw [min_eq_left xa.le,max_eq_right xa.le]
    exact ⟨xa,md.symm,lt⟩
  have dis : Disjoint (low f c a v) (spent f c a) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have := (mem_trials.mp (Finset.mem_filter.mp hx).1).1
    have := (mem_left.mp (Finset.mem_filter.mp hy).1).1
    omega
  rw [← Finset.card_union_of_disjoint dis]
  apply le_trans _ (Finset.card_range _).le
  apply charge (fun x j => Edge f (j+1) (min x a) (max x a))
  · intro x hx
    obtain ⟨lt,md,bound⟩ := h x hx
    have p : 0 < slot f (min x a) (max x a) := by
      have := strict hf (min x a) ((max x a - min x a)/3) (by omega)
      unfold slot
      omega
    refine ⟨slot f (min x a) (max x a)-1,Finset.mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel p]
    exact edge_slot f lt.le md
  intro x y j ex ey
  have := same hf ex ey (t := a) (by unfold touches; omega) (by unfold touches; omega)
  omega

private theorem left_hit (hf : Greedy f) (ha : Later f c a a) (hx : x ∈ left f c a)
    (hh : ¬slot f x a < c) : ∃ p q, Hit f c x a p q := by
  obtain ⟨b,hb,eb⟩ := ha
  obtain ⟨xa,md,lx⟩ := mem_left.mp hx
  exact free_hit hf lx ⟨xa,le_rfl,md.symm,a,b,xa,eb,.inl rfl⟩ (by omega)

private theorem left_bound (hf : Greedy f) (hc : 0 < c) (ha : Later f c a a) :
    2*(left f c a).card ≤ c + (spent f c a).card := by
  classical
  let C := cross f c a a
  have ac : a ∈ C := mem_cross.mpr ⟨le_rfl,rfl,ha⟩
  let u := C.min' ⟨a,ac⟩
  have uc : u ∈ C := Finset.min'_mem _ _
  obtain ⟨ua,md,lu⟩ := mem_cross.mp uc
  have pr (x) (hx : x ∈ C.erase u) : Protected f c u a x := by
    obtain ⟨ne,hx⟩ := Finset.mem_erase.mp hx
    have ux : u ≤ x := Finset.min'_le _ x hx
    obtain ⟨xa,xm,lx⟩ := mem_cross.mp hx
    exact later_protected hf (by omega) xa (by omega) lx
  let A := (left f c a).filter fun x => ¬slot f x a < c
  let P := (trials f c u a).filter fun x => Protected f c u a x ∧ x ∉ C
  have dis : Disjoint (C.erase u) P := by
    apply Finset.disjoint_left.mpr
    intro x hx hp
    exact (Finset.mem_filter.mp hp).2.2 (Finset.mem_erase.mp hx).2
  have total : (C.erase u).card + P.card ≤ c-1 := by
    rw [← Finset.card_union_of_disjoint dis]
    apply protected_bound hf lu
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact pr x h
    exact (Finset.mem_filter.mp h).2.1
  have pay : (A.erase u).card ≤ P.card := by
    apply charge (fun x p => ∃ q, Hit f c x a p q)
    · intro x hx
      obtain ⟨ne,xA⟩ := Finset.mem_erase.mp hx
      obtain ⟨xl,hx⟩ := Finset.mem_filter.mp xA
      have xc : x ∈ C := (Finset.mem_erase.mp xl).2
      have ux : u < x := lt_of_le_of_ne (Finset.min'_le _ x xc) ne.symm
      obtain ⟨xa,mx,lx⟩ := mem_left.mp xl
      obtain ⟨p,q,e,xp,qa,sm⟩ := left_hit hf ha xl hx
      have pi := e.info
      have tp : Trial f c u a p :=
        ⟨by omega,by omega,by omega,p,q,by omega,e,.inl rfl⟩
      have pp : Protected f c u a p := by
        refine ⟨tp,?_⟩
        intro z w zw hit
        have := same hf e zw (t := p) (.inl rfl) (by unfold touches; omega)
        omega
      have npc : p ∉ C := by
        intro pc
        obtain ⟨_,_,b,ab,eb⟩ := mem_cross.mp pc
        have := same hf e eb (t := p) (.inl rfl) (.inl rfl)
        omega
      exact ⟨p,Finset.mem_filter.mpr ⟨mem_trials.mpr tp,pp,npc⟩,q,e,xp,qa,sm⟩
    rintro i j p ⟨q,eq,_,_,hi⟩ ⟨r,er,_,_,hj⟩
    have := same hf eq er (t := p) (.inl rfl) (.inl rfl)
    omega
  have er : (left f c a).card + 1 = C.card := Finset.card_erase_add_one ac
  have := Finset.card_erase_add_one uc
  have := Finset.pred_card_le_card_erase (s := A) (a := u)
  have s : (spent f c a).card + A.card = (left f c a).card :=
    Finset.card_filter_add_card_filter_not _
  omega
end Ray

namespace Ray

variable {f : ℕ → ℕ → ℕ}

/-- The trials involving label n have not found color c by sum 2n+3L. -/
private def Miss (f : ℕ → ℕ → ℕ) (n c L : ℕ) :=
  ∀ a r, label a r n → 2*a+3*r ≤ 2*n+3*L → f a r ≠ c

/-- Charge each non-sum trial to its lower color, a smaller label,
or the smaller endpoint of a blocking pair in the first half. -/
private def Pay (f : ℕ → ℕ → ℕ) (n c t w : ℕ) :=
    (w < c ∧ f n t = w) ∨
    (c ≤ w ∧ w < c+n ∧ ∃ a r, w = c+a ∧ a+3*r = n+3*t ∧ f a r = c) ∨
    (c+n ≤ w ∧ ∃ i r, w = c+n+i ∧ 2*(n+3*i)+3*r = 2*n+3*t ∧ f (n+3*i) r = c)

private theorem pay_unique (hf : Greedy f) (n c i j w : ℕ)
    (hi : Pay f n c i w) (hj : Pay f n c j w) : i = j := by
  rcases hi with ⟨hi,fi⟩ | ⟨hi,wi,a,r,ir,ar,fi⟩ | ⟨hi,a,r,ir,ar,fi⟩ <;>
    rcases hj with ⟨hj,fj⟩ | ⟨hj,wj,b,s,js,bs,fj⟩ | ⟨hj,b,s,js,bs,fj⟩ <;>
    try omega
  · exact inject hf _ (fi.trans fj.symm)
  · have : a = b := by omega
    subst b
    have := inject hf _ (fi.trans fj.symm)
    omega
  · have : a = b := by omega
    subst b
    have := inject hf _ (fi.trans fj.symm)
    omega

private theorem few_free (hf : Greedy f) {n c L : ℕ} (hm : Miss f n c L) :
    (free f n c L).card ≤ c+n+(free f n c (L/2)).card := by
  let T := (free f n c (L/2)).image fun i => c+n+i
  let U := Finset.range (c+n) ∪ T
  have bound : U.card ≤ c+n+(free f n c (L/2)).card := by
    have h : T.card ≤ (free f n c (L/2)).card := Finset.card_image_le
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_range _).le h)
  apply le_trans _ bound
  refine charge (Pay f n c) ?_ (pay_unique hf n c)
  intro t ht
  obtain ⟨le,pos,no⟩ := mem_free.mp ht
  rcases lt_trichotomy (f n t) c with lt | eq | gt
  · exact ⟨f n t,Finset.mem_union.mpr (.inl (Finset.mem_range.mpr (by omega))),
           .inl ⟨lt,rfl⟩⟩
  · exact (hm n t (.inl rfl) (by omega) eq).elim
  obtain ⟨a,r,⟨sm,x,hx,ax⟩,e⟩ := (hf n t).2 c gt
  have old : ¬label a r n := fun h => hm _ _ h (by omega) e
  rcases hx with h|h|h <;> subst x
  · exact (old ax).elim
  · have pair : a+3*r = n+3*t := by
      have neq : 2*a+3*r ≠ n+3*t := fun z => no ⟨a,r,z,e⟩
      unfold label at ax
      omega
    have small : a < n := by omega
    exact ⟨c+a,Finset.mem_union.mpr (.inl (Finset.mem_range.mpr (by omega))),
      .inr (.inl ⟨by omega,by omega,a,r,rfl,pair,e⟩)⟩
  · have total : 2*a+3*r = 2*n+3*t := by
      unfold label at ax
      omega
    obtain ⟨i,hi,half,rfl⟩ : ∃ i, 0 < i ∧ i ≤ L/2 ∧ a = n+3*i :=
      ⟨(a-n)/3,by omega,by omega,by omega⟩
    have child : i ∈ free f n c (L/2) := by
      refine mem_free.mpr ⟨half,hi,?_⟩
      rintro ⟨b,s,bs,es⟩
      have := unique hf (show label (n+3*i) r (n+3*i) from .inl rfl)
        (show label b s (n+3*i) from .inr (.inr bs.symm)) (e.trans es.symm)
      omega
    exact ⟨c+n+i,Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨i,child,rfl⟩)),
      .inr (.inr ⟨by omega,i,r,rfl,total,e⟩)⟩

theorem coverage (hf : Greedy f) (n c : ℕ) :
    ∃ a r, label a r n ∧ 2*a+3*r ≤ 2*n+3*(9*n+8*c+5) ∧ f a r = c := by
  let L := 9*n+8*c+5
  by_contra no
  have miss : Miss f n c L := fun a r h l e => no ⟨a,r,h,l,e⟩
  have half : Miss f n c (L/2) := fun a r h l => miss a r h (by omega)
  have h₀ := many_free hf n c L
  have h₁ := few_free hf miss
  have h₂ := few_free hf half
  have h₃ := size_free f n c (L/2/2)
  unfold L at *
  omega

end Ray

namespace Ray

variable {f : ℕ → ℕ → ℕ} {c a b u v x y p q : ℕ}

/-- Every intermediate label is a sum, is a free trial, or uses
a different endpoint from the left of the interval. -/
private theorem cover_interval (hf : Greedy f) (hu : Later f c u v) {L : ℕ} (hs : v = u+3*L) :
    L ≤ (sums f c u v).card + (trials f c u v).card + (left f c u).card := by
  let w (i : ℕ) := u+3*(i+1)
  let I := (Finset.range L).image w
  have len : I.card = L := by
    have inj : Function.Injective w := by
      intro i j eq
      unfold w at eq
      omega
    exact (Finset.card_image_of_injOn inj.injOn).trans (Finset.card_range _)
  let T := sums f c u v ∪ trials f c u v
  have h : (I \ T).card ≤ (left f c u).card := by
    apply charge (fun y x => Edge f c x y)
    · intro y hy
      obtain ⟨yi,nt⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp yi
      rw [Finset.mem_range] at hi
      unfold w at eq
      have uy : u < y := by omega
      have yv : y ≤ v := by omega
      have md : u%3 = y%3 := by omega
      obtain ⟨p,r,lab,_,e⟩ := coverage hf y c
      have ed : Edge f c p (p+3*r) := ⟨r,rfl,e⟩
      by_cases sum : p+(p+3*r) = y
      · exact (nt (Finset.mem_union.mpr (.inl (mem_sums.mpr
          ⟨uy,yv,md,p,p+3*r,ed,sum⟩)))).elim
      have ends : y=p ∨ y=p+3*r := by unfold label at lab; omega
      by_cases lt : u < p
      · exact (nt (Finset.mem_union.mpr (.inr (mem_trials.mpr
          ⟨uy,yv,md,p,p+3*r,lt,ed,ends⟩)))).elim
      have ye : y=p+3*r := by omega
      have pu : p ≠ u := by
        intro h
        obtain ⟨b,hb,eb⟩ := hu
        have := same hf ed eb (t := p) (.inl rfl) (.inl h)
        omega
      have cross : Edge f c p y := ⟨r,ye,e⟩
      exact ⟨p,mem_left.mpr ⟨by omega,by omega,y,uy,cross⟩,cross⟩
    · intro i j x ex ey
      exact (same hf ex ey (t := x) (.inl rfl) (.inl rfl)).2
  have t : T.card ≤ (sums f c u v).card + (trials f c u v).card := Finset.card_union_le _ _
  have := Finset.card_le_card_sdiff_add_card (s := I) (t := T)
  omega

theorem linear (hf : Greedy f) (a r : ℕ) :
    3*r ≤ 16*f a r := by
  let c := f a r
  by_cases hr : r = 0
  · omega
  by_cases hc : c < 2
  · by_cases hz : c = 0
    · exact (hr (zero_gap hf hz)).elim
    have one := (one_iff hf a r).mp (by change c = 1; omega)
    unfold OnePair at one
    omega
  let L := r-1
  let v := a+3*L
  have ha : Later f c a a := ⟨a+3*r, by omega, r, rfl, rfl⟩
  have hv : Later f c a v := ⟨a+3*r, by unfold v L; omega, r, rfl, rfl⟩
  have i := cover_interval hf hv (L := L) rfl
  have s := sums_bound hf (by omega : 2 ≤ c) a v
  have d := high_bound hf (by omega : 2 ≤ c) hv
  have t := split_count (f := f) (c := c) (u := a) (v := v)
  have l := left_bound hf (by omega : 0 < c) ha
  have m := spend hf c a v
  have vs : v-a = 3*L := by unfold v; omega
  rw [vs] at s d
  change 3*r ≤ 16*c
  unfold L at *
  have weak : 21*r ≤ 112*c+10 := by omega
  by_contra! no
  have forced : 3*r = 16*c+1 := by omega
  have round : r = 16*(c/3)+11 := by omega
  have rounded : (3*(r-1)+47)/48 ≤ c/3+1 := by omega
  omega

end Ray

namespace Reserve.Reverse
open Ray
variable {f g : ℕ → ℕ → ℕ} {K c a r t b j s : ℕ}

/-- A reservation is one bit per color and operand. No pairing is recorded. -/
def reserved (f : ℕ → ℕ → ℕ) (c s t : ℕ) :=
  ∃ b j, s < 2*b+3*j ∧ (t=b ∨ t=b+3*j) ∧ f b j=c

def inner (f : ℕ → ℕ → ℕ) (c s r : ℕ) :=
  ∃ b j, 2*b+3*j=s ∧ j<r ∧ f b j=c

def complete (K : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∀ c<K, ∀ t, ∃ b j, label b j t ∧ f b j=c

def exclusive (K : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∀ a r, f a r<K → ∀ b j, prev b j a r → f b j≠f a r

def account (K : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∀ c<K, ∀ a r, c<f a r →
    reserved f c (2*a+3*r) a → reserved f c (2*a+3*r) (a+3*r) →
    inner f c (2*a+3*r) r

def reversed (K : ℕ) (f : ℕ → ℕ → ℕ) :=
  complete K f ∧ exclusive K f ∧ account K f

def forward (K : ℕ) (f : ℕ → ℕ → ℕ) :=
  exclusive K f ∧
    ∀ c<K, ∀ a r, c<f a r → ∃ b j, prev b j a r ∧ f b j=c

theorem true_reverse (hf : Greedy f) (K : ℕ) : reversed K f := by
  refine ⟨?_,fun a r _ => (hf a r).1,?_⟩
  · intro c _ t
    obtain ⟨b,j,l,_,d⟩ := coverage hf t c
    exact ⟨_,_,l,d⟩
  intro c _ a r high left right
  obtain ⟨b,j,⟨ord,t,h,l⟩,d⟩ := (hf a r).2 c high
  have no (u : ℕ) (e : reserved f c (2*a+3*r) u) : ¬label b j u := by
    obtain ⟨p,q,z,v,k⟩ := e
    intro l'
    exact (hf p q).1 b j ⟨.inl (by omega),u,by unfold label;omega,l'⟩ (d.trans k.symm)
  have na := no a left
  have nb := no (a+3*r) right
  unfold label at h l na nb
  exact ⟨b,j,by omega,by omega,d⟩

/-- A missing earlier witness leaves each operand reserved for a later sum.
Each sum has just one pair using a given operand. -/
theorem unspent (all : complete K f) (hc : c<K) (low : c<f a r)
    (miss : ∀ b j, prev b j a r → f b j≠c) (use : t=a ∨ t=a+3*r) :
    reserved f c (2*a+3*r) t := by
  obtain ⟨b,j,l,e⟩ := all _ hc t
  have ne : ¬(b=a ∧ j=r) := by rintro ⟨rfl,rfl⟩;omega
  have n : ¬(2*b+3*j<2*a+3*r ∨ (2*b+3*j=2*a+3*r ∧ j<r)) :=
    fun q => miss b j ⟨q,t,by unfold label;omega,l⟩ e
  unfold label at l
  exact ⟨b,j,by omega,by omega,e⟩

theorem recover (h : reversed K f) : forward K f := by
  refine ⟨h.2.1,?_⟩
  intro c hc a r low
  by_contra! miss
  obtain ⟨b,j,eq,sm,e⟩ := h.2.2 c hc a r low
    (unspent h.1 hc low miss (.inl rfl)) (unspent h.1 hc low miss (.inr rfl))
  exact miss b j ⟨.inr ⟨eq,sm⟩,2*a+3*r,.inr (.inr rfl),.inr (.inr eq.symm)⟩ e

theorem compare (h : forward K f) (w : forward K g)
    (prevEq : ∀ b j, prev b j a r → min K (f b j) = min K (g b j)) :
    min K (f a r) ≤ min K (g a r) := by
  by_contra! err
  obtain ⟨b,j,o,u⟩ := h.2 (g a r) (by omega) a r (by omega)
  have := prevEq b j o
  exact w.1 a r (by omega) b j o (by omega)

theorem same_low (h : reversed K f) (d : reversed K g) (a r : ℕ) :
    min K (f a r)= min K (g a r) := by
  suffices claim : ∀ s, ∀ a r, 2*a+3*r=s → min K (f a r)=min K (g a r) from
    claim (2*a+3*r) a r rfl
  intro s
  induction s using Nat.strong_induction_on with
  | h s outer =>
    intro a r
    induction r using Nat.strong_induction_on generalizing a with
    | h r smaller =>
      intro m
      have w : ∀ b j, prev b j a r → min K (f b j)=min K (g b j) := by
        rintro b j ⟨l|⟨q,t⟩,_⟩
        · exact outer _ (l.trans_eq m) b j rfl
        exact smaller _ t b (q.trans m)
      exact le_antisymm (compare (recover h) (recover d) w)
        (compare (recover d) (recover h) (fun b j p => (w b j p).symm))

theorem exact (hf : Greedy f) (w : reversed K g) (a r : ℕ) :
    min K (f a r)=min K (g a r) := same_low (true_reverse hf K) w a r

end Reserve.Reverse

namespace Reserve.Reverse
open Ray
variable {f : ℕ → ℕ → ℕ} {K c a r t b j s : ℕ}

def emits (f : ℕ → ℕ → ℕ) (c s : ℕ) := ∃ a r, 2*a+3*r=s ∧ f a r=c

def supply (K : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∀ c<K, ∀ s, emits f c s ↔ ¬reserved f c s s

def fresh (K : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∀ a r, f a r<K →
    ¬reserved f (f a r) (2*a+3*r) a ∧
    ¬reserved f (f a r) (2*a+3*r) (a+3*r) ∧
    ¬inner f (f a r) (2*a+3*r) r

def sweep (K : ℕ) (f : ℕ → ℕ → ℕ) := supply K f ∧ fresh K f ∧ account K f

theorem booked (h : exclusive K f) (small : f a r<K) (use : label a r t) :
    ¬reserved f (f a r) (2*a+3*r) t := by
  rintro ⟨p,q,lt,d,e⟩
  exact h p q (by omega) a r ⟨.inl lt,t,by unfold label;omega,use⟩ e.symm

theorem supply_of (h : reversed K f) : supply K f := by
  intro c small s
  constructor
  · rintro ⟨a,r,rfl,rfl⟩
    exact booked h.2.1 small (.inr (.inr rfl))
  intro n
  obtain ⟨a,r,l,e⟩ := h.1 c small s
  unfold label at l
  refine ⟨a,r,?_,e⟩
  by_contra! bad
  exact n ⟨_,_,by omega,by omega,e⟩

theorem sweeping : reversed K f ↔ sweep K f := by
  constructor
  · intro h
    refine ⟨supply_of h,?_,h.2.2⟩
    intro a r k
    refine ⟨booked h.2.1 k (.inl rfl),booked h.2.1 k (.inr (.inl rfl)),?_⟩
    rintro ⟨b,j,q,l,e⟩
    exact h.2.1 a r k b j
      ⟨.inr ⟨q,l⟩,2*a+3*r,.inr (.inr rfl),.inr (.inr q.symm)⟩ e
  rintro ⟨sup,ok,acc⟩
  refine ⟨?_,?_,acc⟩
  · intro c k t
    by_cases h : reserved f c t t
    · obtain ⟨a,r,_,i,e⟩ := h
      exact ⟨a,r,by unfold label;omega,e⟩
    obtain ⟨a,r,u,e⟩ := (sup c k t).mpr h
    exact ⟨a,r,.inr (.inr u.symm),e⟩
  rintro a r k b j ⟨l|⟨e,m⟩,t,p,q⟩ d
  · obtain ⟨x,y,_⟩ := ok b j (by omega)
    have z := (sup _ (by omega : f b j<K) (2*b+3*j)).mp ⟨b,j,rfl,rfl⟩
    have u : reserved f (f b j) (2*b+3*j) t :=
      ⟨a,r,l,by unfold label at p q;omega,d.symm⟩
    rcases q with rfl|rfl|rfl
    · exact x u
    · exact y u
    exact z u
  exact (ok a r k).2.2 ⟨b,j,e,m,d⟩

theorem step :
    reserved f c s t ↔ reserved f c (s+1) t ∨
      ∃ a r, 2*a+3*r=s+1 ∧ (t=a ∨ t=a+3*r) ∧ f a r=c := by
  constructor
  · rintro ⟨a,r,l,v,e⟩
    rcases eq_or_lt_of_le (show s+1≤2*a+3*r from l) with h|h
    · exact .inr ⟨a,r,h.symm,v,e⟩
    exact .inl ⟨a,r,h,v,e⟩
  rintro (⟨a,r,l,v,e⟩|⟨a,r,l,v,e⟩) <;> exact ⟨a,r,by omega,v,e⟩

theorem unique_low (hf : Greedy f) {g : ℕ → ℕ → ℕ} (u : sweep K g) (a r : ℕ) :
    min K (f a r)=min K (g a r) := exact hf (sweeping.mpr u) a r

end Reserve.Reverse

namespace Reserve.Reverse
open Ray Finset
open scoped Classical
noncomputable section
variable {f : ℕ → ℕ → ℕ} {s c a r t : ℕ}

def bit (f : ℕ → ℕ → ℕ) (c s t : ℕ) : ℤ := if reserved f c s t then 1 else 0
def count (f : ℕ → ℕ → ℕ) (c s : ℕ) : ℤ := ∑ t ∈ range (s+1), bit f c s t
def delta (f : ℕ → ℕ → ℕ) (c s : ℕ) : ℤ :=
    if s%2=0 ∧ f (s/2) 0=c then 1 else 0

theorem emptyStep (hf : Greedy f) (hc : c<14) (n : ¬emits f c (s+1)) :
    count f c (s+1)=count f c s+1 ∧ delta f c (s+1)=0 := by
  have h := supply_of (true_reverse hf 14) c hc (s+1)
  have yes : reserved f c (s+1) (s+1) := Classical.byContradiction fun p => n (h.mpr p)
  have eq (t : ℕ) : bit f c s t = bit f c (s+1) t := by
    have iff : reserved f c s t ↔ reserved f c (s+1) t :=
      step.trans (or_iff_left fun ⟨b,j,e,_,d⟩ => n ⟨b,j,e,d⟩)
    simp only [bit,iff]
  constructor
  · unfold count
    rw [sum_range_succ]
    simp only [eq]
    rw [show bit f c (s+1) (s+1)=1 from if_pos yes]
  unfold delta
  refine if_neg ?_
  rintro ⟨p,d⟩
  exact n ⟨(s+1)/2,0,by omega,d⟩

theorem pairStep (hf : Greedy f) (hc : c<14)
    (e : 2*a+3*r=s+1) (d : f a r=c) (t : ℕ) :
    bit f c s t = bit f c (s+1) t +
      (if t=a then 1 else 0) + (if t=a+3*r then 1 else 0) -
      (if r=0 ∧ t=a then 1 else 0) := by
  have eq : reserved f c s t ↔ reserved f c (s+1) t ∨ t=a ∨ t=a+3*r := by
    rw [step]
    refine or_congr Iff.rfl ⟨?_,fun p => ⟨a,r,e,p,d⟩⟩
    rintro ⟨x,y,q,u,k⟩
    have same := Ray.unique hf (a:=x) (r:=y) (b:=a) (s:=r) (t:=s+1)
      (.inr (.inr q.symm)) (.inr (.inr e.symm)) (k.trans d.symm)
    omega
  have n (use : t=a ∨ t=a+3*r) : ¬reserved f c (s+1) t := by
    rw [←e,←d]
    exact booked (true_reverse hf 14).2.1 (by omega) (by unfold label;omega)
  unfold bit
  rw [eq]
  by_cases h : t=a ∨ t=a+3*r
  · rw [if_pos (Or.inr h),if_neg (n h)]
    split_ifs <;> omega
  simp only [h,or_false]
  rw [if_neg (show t≠a by omega),if_neg (show t≠a+3*r by omega),
    if_neg (show ¬(r=0 ∧ t=a) by omega)]
  omega

theorem fullStep (hf : Greedy f) (hc : c<14) (l : 208≤s)
    (e : 2*a+3*r=s+1) (d : f a r=c) :
    count f c (s+1)+3=count f c s+1+delta f c (s+1) := by
  have := linear hf a r
  have aa : a<s+1 := by omega
  have bb : a+3*r<s+1 := by omega
  have no := (supply_of (true_reverse hf 14) c hc (s+1)).mp ⟨a,r,e,d⟩
  have diff : delta f c (s+1)=(if r=0 then 1 else 0) := by
    unfold delta
    split_ifs with q lr lr
    · rfl
    · have w := Ray.unique hf (a:=a) (r:=r) (b:=(s+1)/2) (s:=0) (t:=s+1)
        (.inr (.inr e.symm)) (.inr (.inr (by omega))) (d.trans q.2.symm)
      omega
    · subst r
      exact (q ⟨by omega,by rw [show (s+1)/2=a by omega];exact d⟩).elim
    · rfl
  unfold count
  rw [sum_range_succ,show bit f c (s+1) (s+1)=0 from if_neg no,diff]
  by_cases h : r=0
  · simp only [pairStep hf hc e d,h,true_and,if_true]
    simp [sum_add_distrib,aa]; omega
  simp only [pairStep hf hc e d,h,false_and,if_false,sub_zero]
  simp [sum_add_distrib,aa,bb]; omega

end
end Reserve.Reverse

namespace Reserve.Reverse
open Ray Finset
open scoped Classical
noncomputable section
variable {f : ℕ → ℕ → ℕ} {s c a r t : ℕ}

/-- A statistic of the strict future reservations over the operand prefix. -/
def weighted (w : ℕ → ℤ) (f : ℕ → ℕ → ℕ) (c s : ℕ) : ℤ :=
  ∑ t∈range (s+1), w t * bit f c s t

theorem weightedEmpty (hf : Greedy f) (hc : c<14) (n : ¬emits f c (s+1))
    (w : ℕ → ℤ) : weighted w f c (s+1)=weighted w f c s+w (s+1) := by
  have h := supply_of (true_reverse hf 14) c hc (s+1)
  have yes : reserved f c (s+1) (s+1) := Classical.byContradiction fun p => n (h.mpr p)
  have eq (t : ℕ) : bit f c s t = bit f c (s+1) t := by
    have iff : reserved f c s t ↔ reserved f c (s+1) t :=
      step.trans (or_iff_left fun ⟨b,j,e,_,d⟩ => n ⟨b,j,e,d⟩)
    simp only [bit,iff]
  unfold weighted
  rw [sum_range_succ]
  simp only [eq,show bit f c (s+1) (s+1)=1 from if_pos yes,mul_one]

theorem weightedFull (hf : Greedy f) (hc : c<14) (l : 208≤s)
    (e : 2*a+3*r=s+1) (d : f a r=c) (w : ℕ → ℤ) :
    weighted w f c s = weighted w f c (s+1)+w a+w (a+3*r)-delta f c (s+1)*w a := by
  have := linear hf a r
  have aa : a<s+1 := by omega
  have bb : a+3*r<s+1 := by omega
  have no := (supply_of (true_reverse hf 14) c hc (s+1)).mp ⟨a,r,e,d⟩
  have diff : delta f c (s+1)=(if r=0 then 1 else 0) := by
    unfold delta
    split_ifs with q lr lr
    · rfl
    · have z := Ray.unique hf (a:=a) (r:=r) (b:=(s+1)/2) (s:=0) (t:=s+1)
        (.inr (.inr e.symm)) (.inr (.inr (by omega))) (d.trans q.2.symm)
      omega
    · subst r
      exact (q ⟨by omega,by rw [show (s+1)/2=a by omega];exact d⟩).elim
    rfl
  unfold weighted
  rw [sum_range_succ _ (s+1),show bit f c (s+1) (s+1)=0 from if_neg no,diff]
  by_cases h : r=0
  · subst r
    simp [pairStep hf hc e d,mul_add,sum_add_distrib,aa]
  simp [pairStep hf hc e d,h,mul_add,sum_add_distrib,aa,bb]

end
end Reserve.Reverse

namespace Reserve.Reverse
open Ray Finset OMA.S_oeis_a271620
open scoped Classical
noncomputable section
variable {f : ℕ → ℕ → ℕ} {s c a r t x : ℕ}

def total (f : ℕ → ℕ → ℕ) (s : ℕ) := ∑ c ∈ range 14, count f c s
def emitted (f : ℕ → ℕ → ℕ) (s : ℕ) : ℤ :=
  ∑ c ∈ range 14, if emits f c s then (1 : ℤ) else 0

end
end Reserve.Reverse

namespace Reserve.Reverse
open Ray Finset OMA.S_oeis_a271620
open scoped Classical
noncomputable section
variable {f : ℕ → ℕ → ℕ} {x c t s : ℕ}

/-- This predicate only reads proper pairs of strictly larger sum. -/
def laterProper (f : ℕ → ℕ → ℕ) (c s t : ℕ) :=
  ∃ a r, 0<r ∧ s<2*a+3*r ∧ (t=a ∨ t=a+3*r) ∧ f a r=c

def properCount (f : ℕ → ℕ → ℕ) (s : ℕ) : ℤ :=
  ∑ c∈range 14, ∑ t∈range (s+1), if laterProper f c s t then (1:ℤ) else 0

def good (f : ℕ → ℕ → ℕ) (t : ℕ) : ℤ := if f t 0<14 then 1 else 0
def covered (f : ℕ → ℕ → ℕ) (s : ℕ) := ∑ t∈range (s+1),good f t

theorem splitBit (hf : Greedy f) (x c t : ℕ) : bit f c (2*x) t =
    (if laterProper f c (2*x) t then 1 else 0) +
    (if x<t ∧ f t 0=c then 1 else 0) := by
  by_cases h : laterProper f c (2*x) t
  · obtain ⟨a,r,p,l,d,e⟩ := h
    have b : reserved f c (2*x) t := ⟨a,r,l,d,e⟩
    have n : ¬(x<t ∧ f t 0=c) := by
      intro w
      have := Ray.unique hf (a:=a) (r:=r) (b:=t) (s:=0) (t:=t)
        (by unfold label;omega) (.inl rfl) (e.trans w.2.symm)
      omega
    unfold bit
    rw [if_pos b,if_pos (show laterProper f c (2*x) t from ⟨a,r,p,l,d,e⟩),if_neg n]
    omega
  have eq : reserved f c (2*x) t ↔ x<t ∧ f t 0=c := by
    constructor
    · rintro ⟨a,r,l,d,e⟩
      have : r=0 := by
        by_contra! m
        exact h ⟨a,r,by omega,l,d,e⟩
      subst r
      have eq : t=a := by omega
      subst t
      exact ⟨by omega,e⟩
    rintro ⟨u,e⟩
    exact ⟨t,0,by omega,.inl rfl,e⟩
  simp only [bit,eq,if_neg h,zero_add]

end
end Reserve.Reverse

namespace Reserve.Reverse
open Ray Finset
open scoped Classical
noncomputable section
variable {f : ℕ → ℕ → ℕ} {n s : ℕ}

/-- Proper future reservations with operand in the chosen class. -/
def B (f : ℕ → ℕ → ℕ) (C : ℕ → Prop) (s : ℕ) : ℤ :=
  ∑ c∈range 14, ∑ t∈range (s+1), if C t ∧ laterProper f c s t then (1:ℤ) else 0

private def classWeight (C : ℕ → Prop) (t : ℕ) : ℤ := if C t then 1 else 0
private def classTotal (f : ℕ → ℕ → ℕ) (C : ℕ → Prop) (s : ℕ) : ℤ :=
  ∑ c∈range 14, weighted (classWeight C) f c s
private def classCovered (f : ℕ → ℕ → ℕ) (C : ℕ → Prop) (s : ℕ) : ℤ :=
  ∑ t∈range (s+1), classWeight C t * good f t

private theorem classStep (hf : Greedy f) (hs : 208≤s) (C : ℕ → Prop)
    (lane : ∀ a r, C a ↔ C (a+3*r)) (dbl : ∀ a, C a ↔ C (2*a)) :
    classTotal f C (s+1) + 3*(classWeight C (s+1)*emitted f (s+1)) =
    classTotal f C s + classWeight C (s+1)*(14+∑ c∈range 14,delta f c (s+1)) := by
  have one (c) (hc : c∈range 14) :
      weighted (classWeight C) f c (s+1) +
        3*(classWeight C (s+1)*(if emits f c (s+1) then (1:ℤ) else 0)) =
      weighted (classWeight C) f c s +
        classWeight C (s+1)*(1+delta f c (s+1)) := by
    have low := mem_range.mp hc
    by_cases p : emits f c (s+1)
    · rw [if_pos p]
      obtain ⟨a,r,e,d⟩ := p
      have u : classWeight C a = classWeight C (s+1) := by
        unfold classWeight
        rw [(dbl a),lane (2*a) r,e]
      have v : classWeight C (a+3*r) = classWeight C (s+1) := by
        rw [←u]
        unfold classWeight
        rw [lane a r]
      rw [weightedFull hf low hs e d,u,v]
      ring
    rw [if_neg p,weightedEmpty hf low p,(emptyStep hf low p).2]
    ring
  have h := sum_congr (s₁:=range 14) rfl one
  simp only [sum_add_distrib,←mul_sum] at h
  simpa [classTotal,emitted] using h

private theorem classSplit (hf : Greedy f) (C : ℕ → Prop) (n : ℕ) :
    classTotal f C (2*n) = B f C (2*n) + (classCovered f C (2*n)-classCovered f C n) := by
  have eq (c t) : classWeight C t * bit f c (2*n) t =
      (if C t ∧ laterProper f c (2*n) t then (1:ℤ) else 0) +
      classWeight C t*(if n<t ∧ f t 0=c then (1:ℤ) else 0) := by
    rw [splitBit hf]
    by_cases h : C t <;> simp [classWeight,h]
  unfold classTotal weighted B classCovered
  simp only [eq,sum_add_distrib]
  congr 1
  rw [sum_comm]
  have z (t : ℕ) :
      (∑ c∈range 14,classWeight C t*(if n<t ∧ f t 0=c then (1:ℤ) else 0)) =
      classWeight C t*good f t - (if t∈range (n+1) then classWeight C t*good f t else 0) := by
    rw [←mul_sum]
    by_cases u : n<t
    · simp [u,good,show ¬t<n+1 by omega]
    simp [u,show t<n+1 by omega]
  simp only [z,sum_sub_distrib]
  rw [←sum_filter]
  have h : (range (2*n+1)).filter (fun t => t∈range (n+1))=range (n+1) := by
    ext t
    simp
    omega
  rw [h]

/-- Restricting the proper count to a doubling-invariant union of lanes
separates the ordinary odd step and the exceptional even one. -/
theorem lowerRule (hf : Greedy f) (hn : 104≤n) (C : ℕ → Prop)
    (lane : ∀ a r, C a ↔ C (a+3*r)) (dbl : ∀ a, C a ↔ C (2*a)) :
    B f C (2*(n+1)) % 3 =
      (B f C (2*n) + (if C (2*n+1) then 1 else 0) +
        (if C (n+1) ∧ (14≤f (n+1) 0 ∨ 14≤f (2*(n+1)) 0) then 1 else 0)) % 3 := by
  have first := classStep hf (s:=2*n) (by omega) C lane dbl
  have second := classStep hf (s:=2*n+1) (by omega) C lane dbl
  have odd : ∑ c∈range 14,delta f c (2*n+1) = 0 := by
    apply sum_eq_zero
    intro i _
    exact if_neg (by omega)
  have even : ∑ c∈range 14,delta f c (2*n+1+1) = good f (n+1) := by
    simp [good,delta,show (2*n+1+1)%2=0 by omega,show (2*n+1+1)/2=n+1 by omega]
  have inc (t) : classCovered f C (t+1)=classCovered f C t+classWeight C (t+1)*good f (t+1) :=
    sum_range_succ _ _
  have id : 2*n+1+1=2*(n+1) := by omega
  have cover : classCovered f C (2*(n+1))=classCovered f C (2*n)+
      classWeight C (2*n+1)*good f (2*n+1)+classWeight C (2*(n+1))*good f (2*(n+1)) := by
    rw [←id,inc (2*n+1),inc (2*n)]
  have small : f (2*n+1) 0<14 := by
    by_contra! bad
    have := zero_half hf (a:=2*n+1) (by omega)
    omega
  have dis : f (n+1) 0<14 ∨ f (2*(n+1)) 0<14 := by
    by_contra! bad
    have := (zero_half hf (a:=2*(n+1)) (by omega)).2.2
    rw [show 2*(n+1)/2=n+1 by omega] at this
    omega
  rw [odd,classSplit hf] at first
  rw [even,id,classSplit hf,cover,inc n] at second
  have w : classWeight C (2*(n+1))=classWeight C (n+1) := by
    unfold classWeight
    rw [dbl (n+1)]
  rw [w] at second
  have ob : good f (2*n+1)=1 := if_pos small
  rw [ob] at second
  unfold classWeight good at *
  by_cases a : C (2*n+1) <;> by_cases b : C (n+1) <;>
    simp only [a,b,true_and,false_and,if_true,if_false,one_mul,zero_mul] at first second ⊢ <;>
    split_ifs at * <;> omega

end
end Reserve.Reverse

namespace Reserve.Reverse
open Ray Finset
open scoped Classical
noncomputable section

private def ind (p : Prop) : ℤ := if p then 1 else 0

private def hit (f : ℕ → ℕ → ℕ) (C : ℕ → Prop) (x : ℕ) :=
  C x ∧ (14≤f x 0 ∨ 14≤f (2*x) 0)

private theorem singleHit {f : ℕ → ℕ → ℕ} (hf : Greedy f) (C : ℕ → Prop) (k : ℕ) :
    (if hit f C (3*k+1) then (1:ℤ) else 0) + (if hit f C (3*k+2) then 1 else 0) +
    (if hit f C (3*k+3) then 1 else 0) =
    if ∃ x, 3*k<x ∧ x≤3*k+3 ∧ hit f C x then 1 else 0 := by
  have multiple {x} (h : hit f C x) : x%4=0 := by
    rcases h.2 with h|h
    · have := double_eight hf (a:=x) (by omega)
      omega
    · have := double_eight hf (a:=2*x) (by omega)
      omega
  have rel : (∃ x, 3*k<x ∧ x≤3*k+3 ∧ hit f C x) ↔
      hit f C (3*k+1) ∨ hit f C (3*k+2) ∨ hit f C (3*k+3) := by
    constructor
    · rintro ⟨x,h,l,p⟩
      have e : x=3*k+1 ∨ x=3*k+2 ∨ x=3*k+3 := by omega
      rcases e with rfl | rfl | rfl <;> simp [p]
    · rintro (h|h|h)
      all_goals exact ⟨_,by omega,by omega,h⟩
  rw [rel]
  by_cases a : hit f C (3*k+1)
  · have u := multiple a
    have b : ¬hit f C (3*k+2) := fun h => by have := multiple h;omega
    have c : ¬hit f C (3*k+3) := fun h => by have := multiple h;omega
    simp [a,b,c]
  by_cases b : hit f C (3*k+2)
  · have u := multiple b
    have c : ¬hit f C (3*k+3) := fun h => by have := multiple h;omega
    simp [a,b,c]
  simp [a,b]

private theorem addThree (v w y z l m n p q r d t e : ℤ)
    (one : w%3 = (v+l+p)%3) (two : y%3 = (w+m+q)%3)
    (three : z%3 = (y+n+r)%3) (base : l+m+n=d) (hits : p+q+r=e) :
    (z-(t+d))%3 = ((v-t)%3+e)%3 := by omega

/-- Three two-label transitions give one jump at most. -/
theorem block {f : ℕ → ℕ → ℕ} (hf : Greedy f) (b : Bool) (k : ℕ) (hk : 35≤k) :
    let C := fun t : ℕ => if b then t%3=0 else t%3≠0
    let m := if b then (1:ℤ) else 2
    (B f C (6*(k+1))-m*((k+1:ℕ):ℤ))%3 =
      ((B f C (6*k)-m*(k:ℤ))%3+
        if ∃ x, 3*k<x ∧ x≤3*k+3 ∧ hit f C x then 1 else 0)%3 := by
  intro C m
  have lane : ∀ a r, C a ↔ C (a+3*r) := by
    intro a r
    unfold C
    cases b <;> simp
  have dbl : ∀ a, C a ↔ C (2*a) := by
    intro a
    unfold C
    cases b <;> simp <;> omega
  have base : ind (C (2*(3*k)+1)) +
      ind (C (2*(3*k+1)+1)) + ind (C (2*(3*k+2)+1)) = m := by
    unfold ind C m
    cases b <;> simp <;> split_ifs <;> omega
  have one := lowerRule hf (n:=3*k) (by omega) C lane dbl
  have two := lowerRule hf (n:=3*k+1) (by omega) C lane dbl
  have three := lowerRule hf (n:=3*k+2) (by omega) C lane dbl
  rw [show 2*(3*k)=6*k by omega] at one base
  rw [show 3*k+1+1=3*k+2 by omega] at two
  rw [show 3*k+2+1=3*k+3 by omega] at three
  conv_lhs at three => rw [show 2*(3*k+3)=6*(k+1) by omega]
  rw [show m*((k+1:ℕ):ℤ) = m*(k:ℤ)+m by push_cast;ring]
  refine addThree _ _ _ _ _ _ _ _ _ _ _ _ _ one two three base ?_
  rw [← singleHit hf C k]
  unfold hit
  split_ifs <;> rfl

end
end Reserve.Reverse

open Ray Reserve.Reverse in
theorem OMA.solution : OMA.R_oeis_a271620_R3_H2_R1_H2_R1.H1 := by
  classical
  intro g hg b
  dsimp only
  intro k hk
  have bf (s : ℕ) : B (color g) (fun t => if b then t%3=0 else t%3≠0) s =
      ∑ c ∈ Finset.range 14, ∑ t ∈ Finset.range (s+1),
        if (if b then t%3=0 else t%3≠0) ∧ laterProper (color g) c s t then (1:ℤ) else 0 := by
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> rfl
  have h := block (greedy hg) b k hk
  dsimp only at h
  rw [bf,bf] at h
  exact h
