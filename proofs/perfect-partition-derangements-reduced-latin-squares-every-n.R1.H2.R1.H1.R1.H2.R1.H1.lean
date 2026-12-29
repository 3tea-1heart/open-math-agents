import OMAReductions.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1_H1_R1_H2_R1

-- Step H1, partial marking for a regular bipartite graph, proposed by @qtyan0721
-- in PR #386056. The underlying problem statement is due to @cenyejinxi.
-- Credit for the contraction method goes to D. Karger. For related sampling
-- and graph decompositions see Goel, Kapralov and Khanna, arXiv:0811.2457.
-- Here we count all five-colour assignments with integer weights, bound both
-- surviving lists and keep enough unforced edges for every directed cut.
-- OpenAI Codex developed the argument and formalization with AI assistance.
-- This proof addresses the stated marking lemma only.

-- Vertices, edges, and the cut parameters.

namespace Marking
open Finset
abbrev Vertex (n : ℕ) := Fin n ⊕ Fin n
abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Paint (n : ℕ) := Edge n → Fin 5
variable {n : ℕ}

def leftV (e : Edge n) : Vertex n := Sum.inl e.1
def rightV (e : Edge n) : Vertex n := Sum.inr e.2
def across (G : Finset (Edge n)) (S : Finset (Vertex n)) :=
  G.filter (fun e => ¬ (leftV e ∈ S ↔ rightV e ∈ S))
def separate (G : Finset (Edge n)) (f : Vertex n → Vertex n) :=
  G.filter (fun e => f (leftV e) ≠ f (rightV e))
def Strong (G : Finset (Edge n)) (C : Finset (Vertex n)) (k : ℕ) : Prop :=
  (∀ e ∈ G, leftV e ∈ C ∧ rightV e ∈ C) ∧
  ∀ S : Finset (Vertex n), S ⊆ C → S.Nonempty → S ≠ C → k ≤ (across G S).card

def zone (c : Vertex n → Vertex n) (x : Vertex n) := univ.filter (fun v => c v = x)
def piece (G : Finset (Edge n)) (c : Vertex n → Vertex n) (x : Vertex n) :=
  G.filter (fun e => c (leftV e) = x ∧ c (rightV e) = x)

lemma sum_count {I J : Type} (s : Finset I) (t : Finset J)
    (P : I → J → Prop) [∀ i j, Decidable (P i j)] :
    (∑ i ∈ s, (t.filter (P i)).card) = ∑ j ∈ t, (s.filter (fun i => P i j)).card := by
  simp only [Finset.card_filter]
  exact sum_comm

lemma vertices (n : ℕ) : (univ : Finset (Vertex n)).card = 2*n := by
  simp [Vertex, two_mul]

lemma edges (n : ℕ) : (univ : Finset (Edge n)).card = n*n := by
  simp [Edge]

end Marking

-- Cut counting by contraction, with both orientations counted.

namespace Marking
open Equiv Equiv.Perm Function Finset

variable {n k : ℕ} {G : Finset (Edge n)} {C : Finset (Vertex n)}

lemma fiber_sep (h : Strong G C k) (f : Vertex n → Vertex n)
    (h2 : 2 ≤ (C.image f).card) :
    (C.image f).card * k ≤ 2*(separate G f).card := by
  let R := C.image f
  let P (x : Vertex n) := C.filter (fun v => f v = x)
  have nontriv (x) (hx : x ∈ R) : k ≤ (across G (P x)).card := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    apply h.2 (P (f y)) (filter_subset _ _) ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
    intro e
    have ss : C.image f ⊆ {f y} := by
      intro w hw
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
      exact mem_singleton.mpr (mem_filter.mp (show z ∈ P (f y) from e.symm ▸ hz)).2
    have t := card_le_card ss
    rw [card_singleton] at t
    omega
  let Q (x : Vertex n) (e : Edge n) := ¬ (leftV e ∈ P x ↔ rightV e ∈ P x)
  have cc (e) (he : e ∈ G) :
      (R.filter (fun x => Q x e)).card ≤ if f (leftV e) ≠ f (rightV e) then 2 else 0 := by
    obtain ⟨hl,hr⟩ := h.1 e he
    split
    · have sub : R.filter (fun x => Q x e) ⊆ {f (leftV e), f (rightV e)} := by
        intro x hx
        have u := (mem_filter.mp hx).2
        simp only [Q,P,mem_filter,hl,hr,true_and] at u
        simp only [mem_insert,mem_singleton]
        grind
      exact (card_le_card sub).trans (by have := card_insert_le (f (leftV e)) {f (rightV e)}
                                         simp only [card_singleton] at this;exact this)
    · rename_i ha
      have w := not_ne_iff.mp ha
      simp [Q,P,hl,hr,w]
  calc
    _ = ∑ _x ∈ R, k := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    _ ≤ ∑ x ∈ R, (across G (P x)).card := sum_le_sum nontriv
    _ = ∑ e ∈ G, (R.filter (fun x => Q x e)).card := sum_count R G Q
    _ ≤ ∑ e ∈ G, if f (leftV e) ≠ f (rightV e) then 2 else 0 := sum_le_sum cc
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm];rfl

def UniformOn (f : Vertex n → Vertex n) (C S : Finset (Vertex n)) :=
  ∀ x ∈ C, ∀ y ∈ C, f x = f y → (x ∈ S ↔ y ∈ S)

lemma small_cut_count (f : Vertex n → Vertex n) (A : Finset (Finset (Vertex n)))
    (ha : ∀ S ∈ A, S ⊆ C ∧ UniformOn f C S) : A.card ≤ 2^(C.image f).card := by
  have sub : A.image (fun S => S.image f) ⊆ (C.image f).powerset := by
    intro X h
    obtain ⟨S,hS,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (image_mono f (ha _ hS).1)
  have into {S T} (hs : S ∈ A) (ht : T ∈ A) (e : S.image f = T.image f) : S ⊆ T := by
    intro v hv
    obtain ⟨z,hz,h⟩ := mem_image.mp (e ▸ mem_image_of_mem f hv : f v ∈ T.image f)
    exact ((ha T ht).2 _ ((ha T ht).1 hz) _ ((ha S hs).1 hv) h).mp hz
  have inj : Set.InjOn (fun S : Finset (Vertex n) => S.image f) ↑A :=
    fun _ hs _ ht e => Subset.antisymm (into hs ht e) (into ht hs e.symm)
  simpa only [card_image_iff.mpr inj,card_powerset] using card_le_card sub

end Marking

namespace Marking
open Equiv Equiv.Perm Function Finset

variable {n k t : ℕ} {G : Finset (Edge n)} {C : Finset (Vertex n)}

lemma bernoulli_nat (a b : ℕ) : (a+b)*a^b ≤ a*(a+1)^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ,pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_right (a+1) ih |>.trans_eq (mul_assoc ..))
    have h : (a+(b+1))*a ≤ (a+b)*(a+1) := by
      rw [← add_assoc,add_mul,mul_add,one_mul,mul_one];omega
    calc
      _ = ((a+(b+1))*a)*a^b := by ac_rfl
      _ ≤ _ := (Nat.mul_le_mul_right _ h).trans_eq (by ac_rfl)

lemma next_cut (m : ℕ) (ht : 4*t < m) :
    m * (m+1)^(4*t) + 2*t*(m+2)^(4*t) ≤ m*(m+2)^(4*t) := by
  let b := (m+2)^(4*t)
  let a := (m+1)^(4*t)
  have h : (m+1+4*t)*a ≤ (m+1)*b := bernoulli_nat (m+1) (4*t)
  have c : m*(m+1) ≤ (m-2*t)*(m+1+4*t) := by
    have e : m-2*t+2*t=m := by omega
    have r : 2*t*(m+1) ≤ (m-2*t)*(4*t) := by
      rw [show 4*t=2*(2*t) by omega,← mul_assoc,mul_comm ((m-2*t)*2)]
      exact Nat.mul_le_mul_left _ (by omega)
    calc
      _ = (m-2*t)*(m+1)+2*t*(m+1) := by rw [← add_mul,e]
      _ ≤ _ := by rw [mul_add (m-2*t) (m+1) (4*t)];exact Nat.add_le_add_left r _
  have s : m*a ≤ (m-2*t)*b := by
    apply Nat.le_of_mul_le_mul_right _ (show 0< m+1 by omega)
    calc
      _ = m*(m+1)*a := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ c
      _ = (m-2*t)*((m+1+4*t)*a) := mul_assoc ..
      _ ≤ _ := Nat.mul_le_mul_left _ h
      _ = _ := by ac_rfl
  exact (Nat.add_le_add_right s _).trans_eq (by
    change (m-2*t)*b+2*t*b=m*b
    rw [← add_mul, Nat.sub_add_cancel (by omega)])

lemma close_edge (h : Strong G C k) (f : Vertex n → Vertex n)
    {e : Edge n} (he : e ∈ separate G f) :
    ∃ g : Vertex n → Vertex n, (C.image g).card < (C.image f).card ∧
      ∀ S, UniformOn f C S → e ∉ across G S → UniformOn g C S := by
  obtain ⟨ge,ne⟩ := mem_filter.mp he
  obtain ⟨hl,hr⟩ := h.1 e ge
  let a := f (leftV e)
  let b := f (rightV e)
  let g := fun v => if f v = a then b else f v
  have sub : C.image g ⊆ (C.image f).erase a := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    unfold g
    split
    · exact mem_erase.mpr ⟨ne.symm,mem_image_of_mem f hr⟩
    · rename_i hv'
      exact mem_erase.mpr ⟨hv',mem_image_of_mem f hv⟩
  refine ⟨g,(card_le_card sub).trans_lt (card_erase_lt_of_mem (mem_image_of_mem _ hl)),?_⟩
  intro S u no x hx y hy eq
  have same : leftV e ∈ S ↔ rightV e ∈ S := by
    by_contra hh;exact no (mem_filter.mpr ⟨ge,hh⟩)
  have key (v) (hv : v ∈ C) (hv' : g v = b) : v ∈ S ↔ rightV e ∈ S := by
    by_cases z : f v = a
    · exact (u _ hv _ hl z).trans same
    · rw [show g v = f v from if_neg z] at hv'
      exact u _ hv _ hr hv'
  by_cases hc : g y = b
  · exact (key x hx (eq.trans hc)).trans (key y hy hc).symm
  exact u x hx y hy (by unfold g at eq hc;split_ifs at * <;> grind)

end Marking

namespace Marking
open Equiv Equiv.Perm Function Finset

variable {n k t : ℕ} {G : Finset (Edge n)} {C : Finset (Vertex n)}

lemma contract_arith {m a y b : ℕ} (hm : 4*t < m) (hk : 0 < k) (hy : m*k ≤ 2*y)
    (hb : m*b + 2*t*(m+2)^(4*t) ≤ m*(m+2)^(4*t))
    (ha : a*y ≤ a*(k*t)+y*b) :
    a ≤ (m+2)^(4*t) := by
  let B := (m+2)^(4*t)
  by_contra! ht
  have le : m*b + 2*t*B ≤ m*B := hb
  have bl : b ≤ B := Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_right ..) le) (by omega)
  change B < a at ht
  have u : m*(a-b) ≤ 2*t*a := by
    apply Nat.le_of_mul_le_mul_right _ hk
    calc
      _ = m*k*(a-b) := by ac_rfl
      _ ≤ 2*y*(a-b) := Nat.mul_le_mul_right _ hy
      _ = 2*(y*a-y*b) := by rw [mul_assoc,Nat.mul_sub]
      _ ≤ 2*(a*(k*t)) := by rw [mul_comm a y] at ha;omega
      _ = _ := by ac_rfl
  have v := Nat.mul_lt_mul_of_pos_right (show 2*t < m by omega) (show 0 < a-B by omega)
  rw [Nat.mul_sub] at u
  rw [Nat.mul_sub,Nat.mul_sub] at v
  omega

theorem contracted_count (h : Strong G C k) (hk : 0 < k)
    (ht : 0 < t) (m : ℕ) (f : Vertex n → Vertex n) (hf : (C.image f).card = m)
    (A : Finset (Finset (Vertex n)))
    (ha : ∀ S ∈ A, S ⊆ C ∧ UniformOn f C S ∧ (across G S).card ≤ k*t) :
    A.card ≤ (m+2)^(4*t) := by
  induction m using Nat.strong_induction_on generalizing f A with
  | h m ih =>
    by_cases low : m ≤ 4*t
    · refine (small_cut_count f A (fun S hs => ⟨(ha _ hs).1,(ha _ hs).2.1⟩)).trans ?_
      rw [hf]
      exact (Nat.pow_le_pow_right (by omega : 0 < 2) low).trans (Nat.pow_le_pow_left (by omega) _)
    have sep := fiber_sep h f (by omega)
    rw [hf] at sep
    let Y := separate G f
    let B := (m+1)^(4*t)
    have w (e) (he : e ∈ Y) : (A.filter (fun S => e ∉ across G S)).card ≤ B := by
      obtain ⟨g,gc,gu⟩ := close_edge h f he
      rw [hf] at gc
      apply le_trans (ih _ gc g rfl _ ?_)
      · exact Nat.pow_le_pow_left (by omega) _
      intro S hs
      obtain ⟨sa,se⟩ := mem_filter.mp hs
      obtain ⟨sc,u,vs⟩ := ha S sa
      exact ⟨sc,gu S u se,vs⟩
    have z (S) (hs : S ∈ A) :
        Y.card ≤ k*t + (Y.filter (fun e => e ∉ across G S)).card := by
      have l : (Y.filter (fun e => e ∈ across G S)).card ≤ k*t :=
        (card_le_card (fun e he => (mem_filter.mp he).2)).trans (ha S hs).2.2
      have m0 := card_filter_add_card_filter_not (s:=Y) (fun e => e ∈ across G S)
      omega
    apply contract_arith (k:=k) (t:=t) (by omega) hk sep (next_cut _ (by omega))
    calc
      _ = ∑ _ ∈ A, Y.card := by simp [Y]
      _ ≤ ∑ S ∈ A, (k*t + (Y.filter (fun e => e ∉ across G S)).card) := sum_le_sum z
      _ = A.card*(k*t)+∑ e ∈ Y, (A.filter (fun S => e ∉ across G S)).card := by
        rw [sum_add_distrib,sum_count A Y (fun S e => e ∉ across G S)]
        simp
      _ ≤ _ := Nat.add_le_add_left (by simpa [B,Y] using sum_le_sum w) _

theorem cut_count (h : Strong G C k) (hk : 0 < k) (ht : 0 < t)
    (A : Finset (Finset (Vertex n))) (ha : ∀ S ∈ A, S ⊆ C ∧ (across G S).card ≤ k*t) :
    A.card ≤ (C.card+2)^(4*t) := by
  apply contracted_count h hk ht C.card id (by simp)
  intro S hs
  exact ⟨(ha _ hs).1,fun x _ y _ e => by rw [show x=y from e],(ha _ hs).2⟩

end Marking

-- Partitioning into pieces of high edge connectivity.

namespace Marking
open Equiv Equiv.Perm Function Finset

variable {n k : ℕ} {G : Finset (Edge n)}
def labels (f : Vertex n → Vertex n) := univ.image f
def Optimal (G : Finset (Edge n)) (k : ℕ) (c : Vertex n → Vertex n) :=
  ∀ f, k*(labels f).card + (separate G c).card ≤
    k*(labels c).card + (separate G f).card

lemma optimal_exists (G : Finset (Edge n)) (k : ℕ) :
    ∃ c, Optimal G k c ∧ (separate G c).card ≤ k*(labels c).card := by
  let value := fun c => k*(labels c).card + (G.card - (separate G c).card)
  obtain ⟨c,_,h⟩ := exists_max_image univ value ⟨id,mem_univ _⟩
  have hc : Optimal G k c := by
    intro f
    have w := h f (mem_univ _)
    have p (g) : (separate G g).card ≤ G.card := card_filter_le ..
    have := p c;have := p f
    unfold value at w;omega
  refine ⟨c,hc,?_⟩
  by_cases hn : Nonempty (Vertex n)
  · obtain ⟨x⟩ := hn
    have r := hc (fun _ => x)
    have e : separate G (fun _ => x) = ∅ := by simp [separate]
    rw [e,card_empty] at r;omega
  have z : G = ∅ := eq_empty_of_forall_notMem (fun e _ => hn ⟨leftV e⟩)
  simp [z,separate]

lemma split_zone {c : Vertex n → Vertex n} (h : Optimal G k c) (x : Vertex n) :
    Strong (piece G c x) (zone c x) k := by
  constructor
  · intro e he
    obtain ⟨_,l,r⟩ := mem_filter.mp he
    exact ⟨mem_filter.mpr ⟨mem_univ _,l⟩,mem_filter.mpr ⟨mem_univ _,r⟩⟩
  intro S sub hs ne
  obtain ⟨a,ha⟩ := hs
  have hns : ¬zone c x ⊆ S := fun e => ne (Subset.antisymm sub e)
  obtain ⟨b,hb,no⟩ := not_subset.mp hns
  have ca : c a=x := (mem_filter.mp (sub ha)).2
  have cb : c b=x := (mem_filter.mp hb).2
  have notfull : ¬ univ ⊆ labels c := by
    intro full
    have inj : Set.InjOn c ↑(univ : Finset (Vertex n)) :=
      card_image_iff.mp (show (univ.image c).card=univ.card from le_antisymm
        card_image_le (card_le_card full))
    exact no ((inj (mem_univ _) (mem_univ _) (ca.trans cb.symm)) ▸ ha)
  obtain ⟨y,_,hy⟩ := not_subset.mp notfull
  let f := fun v => if v ∈ S then y else c v
  have add : insert y (labels c) ⊆ labels f := by
    intro w hw
    rcases mem_insert.mp hw with rfl|u
    · exact mem_image.mpr ⟨a,mem_univ _,if_pos ha⟩
    obtain ⟨v,_,rfl⟩ := mem_image.mp u
    by_cases hv : v ∈ S
    · have cv : c v=x := (mem_filter.mp (sub hv)).2
      exact mem_image.mpr ⟨b,mem_univ _,(if_neg no).trans (cb.trans cv.symm)⟩
    exact mem_image.mpr ⟨v,mem_univ _,if_neg hv⟩
  have loss : separate G f ⊆ separate G c ∪ across (piece G c x) S := by
    intro e he
    obtain ⟨eg,hf⟩ := mem_filter.mp he
    by_cases q : c (leftV e)=c (rightV e)
    · have dif : ¬(leftV e ∈ S ↔ rightV e ∈ S) := by
        intro w
        exact hf (by simp [f,w,q])
      have left : c (leftV e)=x := by
        by_cases l : leftV e ∈ S
        · exact (mem_filter.mp (sub l)).2
        have r : rightV e ∈ S := by by_contra hh; simp [l,hh] at dif
        exact q.trans (mem_filter.mp (sub r)).2
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
        ⟨eg,left,q.symm.trans left⟩,dif⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨eg,q⟩)
  have r := h f
  have p := card_le_card add
  rw [card_insert_of_notMem hy] at p
  have a1 := Nat.mul_le_mul_left k p
  rw [Nat.mul_succ] at a1
  have q := (card_le_card loss).trans (card_union_le ..)
  omega

end Marking

namespace Marking
open Equiv Equiv.Perm Function Finset

variable {n d k : ℕ} {G : Finset (Edge n)}
def Degree (G : Finset (Edge n)) (d : ℕ) :=
  (∀ i, (G.filter (fun e => e.1=i)).card=d) ∧
  (∀ j, (G.filter (fun e => e.2=j)).card=d)

lemma per_zone (h : Degree G d) (c : Vertex n → Vertex n) {x} (hx : x ∈ labels c) :
    d ≤ (zone c x).card + ((separate G c).filter (fun e => c (leftV e)=x)).card
      + ((separate G c).filter (fun e => c (rightV e)=x)).card := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  cases v with
  | inl i =>
    let P := (G.filter (fun e => e.1=i)).filter (fun e => c (rightV e)=c (.inl i))
    have sub : P.image rightV ⊆ zone c (c (Sum.inl i)) := by
      intro w hw
      obtain ⟨e,he,rfl⟩ := mem_image.mp hw
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
    have inj : Set.InjOn (rightV (n:=n)) ↑P := by
      intro e he f hf eq
      exact Prod.ext ((mem_filter.mp (mem_filter.mp he).1).2.trans
        (mem_filter.mp (mem_filter.mp hf).1).2.symm) (Sum.inr.inj eq)
    have a := card_le_card sub
    rw [card_image_iff.mpr inj] at a
    have z : G.filter (fun e => e.1=i) ⊆ P ∪
        (separate G c).filter (fun e => c (leftV e)=c (.inl i)) := by
      intro e he
      have w : leftV e = .inl i := congrArg Sum.inl (mem_filter.mp he).2
      by_cases y : c (rightV e)=c (.inl i)
      · exact mem_union_left _ (mem_filter.mpr ⟨he,y⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
        ⟨(mem_filter.mp he).1,by rw [w];exact Ne.symm y⟩,congrArg c w⟩)
    have b := (card_le_card z).trans (card_union_le ..)
    rw [h.1] at b;omega
  | inr i =>
    let P := (G.filter (fun e => e.2=i)).filter (fun e => c (leftV e)=c (.inr i))
    have sub : P.image leftV ⊆ zone c (c (Sum.inr i)) := by
      intro w hw
      obtain ⟨e,he,rfl⟩ := mem_image.mp hw
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
    have inj : Set.InjOn (leftV (n:=n)) ↑P := by
      intro e he f hf eq
      exact Prod.ext (Sum.inl.inj eq) ((mem_filter.mp (mem_filter.mp he).1).2.trans
        (mem_filter.mp (mem_filter.mp hf).1).2.symm)
    have a := card_le_card sub
    rw [card_image_iff.mpr inj] at a
    have z : G.filter (fun e => e.2=i) ⊆ P ∪
        (separate G c).filter (fun e => c (rightV e)=c (.inr i)) := by
      intro e he
      have w : rightV e = .inr i := congrArg Sum.inr (mem_filter.mp he).2
      by_cases y : c (leftV e)=c (.inr i)
      · exact mem_union_left _ (mem_filter.mpr ⟨he,y⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
        ⟨(mem_filter.mp he).1,by rw [w];exact y⟩,congrArg c w⟩)
    have b := (card_le_card z).trans (card_union_le ..)
    rw [h.2] at b;omega

theorem zones (h : Degree G d) (hk : 402*k ≤ d) :
    ∃ c : Vertex n → Vertex n, 100*(separate G c).card ≤ n ∧
      ∀ x, Strong (piece G c x) (zone c x) k := by
  obtain ⟨c,hc,b⟩ := optimal_exists G k
  refine ⟨c,?_,split_zone hc⟩
  have w := sum_le_sum (fun x (hx : x ∈ labels c) => per_zone h c hx)
  have ff {X : Type} (A : Finset X) (f : X → Vertex n) :
      (∑ x ∈ labels c, (A.filter (fun e => c (f e)=x)).card)=A.card :=
    (card_eq_sum_card_fiberwise (s:=A) (t:=labels c) (f:=fun e => c (f e))
      (fun e _ => mem_image_of_mem c (mem_univ (f e)))).symm
  have u : (∑ x ∈ labels c, (zone c x).card)=2*n :=
    (ff _ id).trans (vertices n)
  rw [sum_add_distrib,sum_add_distrib,ff _ rightV,ff _ leftV,u,sum_const,
    nsmul_eq_mul,Nat.cast_id,mul_comm] at w
  have b1 := Nat.mul_le_mul_right (labels c).card hk
  rw [mul_assoc] at b1
  omega

end Marking

-- Integer estimates at the explicit order threshold.

namespace Marking
open Equiv Equiv.Perm Function Finset

def level (n : ℕ) := Nat.log 2 n + 1
def knife (n : ℕ) := 4000 * level n
lemma scale_ready {n d : ℕ} (hn : 2^64 ≤ n) (hd : n < d*d) :
    402 * knife n ≤ d ∧ 100 ≤ d := by
  have exp (m : ℕ) (h : 32 ≤ m) : 4000000 * (m+1) ≤ 2^m := by
    induction m, h using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ];omega
  let m := Nat.log 2 n / 2
  have hlog : 64 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have mm : 2^m ≤ d := by
    by_contra! lt
    have lo : d*d ≤ 2^m*2^m := Nat.mul_le_mul lt.le lt.le
    rw [← pow_add] at lo
    exact hd.not_ge (lo.trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (show m+m ≤ Nat.log 2 n by unfold m;omega)).trans (Nat.pow_log_le_self 2 (by omega))))
  have w := (exp m (by unfold m;omega)).trans mm
  unfold knife level
  unfold m at w
  omega

lemma power_growth {n a s : ℕ} (ha : knife n * a ≤ s) :
    n^(40*a) ≤ 2^(s/100) := by
  have w : n ≤ 2^level n := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  refine (Nat.pow_le_pow_left w (40*a)).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold knife at ha
  rw [mul_assoc] at ha
  rw [mul_left_comm]
  omega

lemma moment_ineq {s b : ℕ} (hb : b ≤ s) (h : 12*s ≤ 25*b) :
    2^(s/100)*12^s ≤ 5^s * (3^b * 2^(s-b)) := by
  have c : (2:ℕ) * 12^100 ≤ 5^100 * (3^48 * 2^52) := by decide
  suffices h1 : (2^(s/100)*12^s)^100 ≤ (5^s * (3^b * 2^(s-b)))^100 by
    by_contra! w;exact h1.not_gt (Nat.pow_lt_pow_left w (by decide))
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm s 100,pow_mul 12]
  calc
    _ ≤ (2*12^100)^s := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := Nat.pow_le_pow_left c _
    _ ≤ _ := by
      rw [mul_pow,mul_pow _ _ 100,← pow_mul 5,← pow_mul 5,mul_comm s 100]
      apply Nat.mul_le_mul_left
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
      let v := b*100-48*s
      have e1 : b*100=48*s+v := by unfold v;omega
      have e2 : 52*s=v+(s-b)*100 := by unfold v;omega
      rw [e1,e2,pow_add,pow_add,mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))

lemma survival_ineq {h m d r : ℕ} (hm : 80 ≤ m) (he : 236*m ≤ 80*h)
    (hd : 10*d ≤ 21*r) :
    4*3^h*(d*d)^m ≤ 5^h*(r*r)^m := by
  have c : 4 * (3:ℕ)^236 * 21^160 ≤ 5^236 * 10^160 := by decide
  have a : 4^80*3^(80*h)*21^(160*m) ≤ 5^(80*h)*10^(160*m) := by
    let l := 80*h-236*m
    have e : 80*h=236*m+l := by unfold l;omega
    have t := Nat.mul_le_mul (Nat.pow_le_pow_left c m) (Nat.pow_le_pow_left (by decide : 3≤5) l)
    rw [mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul] at t
    rw [e,pow_add,pow_add]
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hm)))
    exact le_trans (le_of_eq (by simp only [mul_assoc,mul_comm,mul_left_comm])) (le_trans t (le_of_eq (by simp only [mul_assoc,mul_comm])))
  have z := Nat.mul_le_mul_left (4^80*3^(80*h)) (Nat.pow_le_pow_left hd (160*m))
  rw [mul_pow,mul_pow] at z
  have b : (4*3^h*(d*d)^m)^80 ≤ (5^h*(r*r)^m)^80 := by
    rw [← sq,← sq,← pow_mul,← pow_mul,mul_pow,mul_pow,mul_pow,
      ← pow_mul,← pow_mul,← pow_mul,← pow_mul,show 2*m*80=160*m by omega,mul_comm h 80]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 10^(160*m) from Nat.pow_pos (by decide))
    refine le_trans (le_of_eq (by simp only [mul_assoc,mul_comm])) (le_trans z ?_)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ a).trans_eq (by simp only [mul_assoc,mul_comm,mul_left_comm])
  by_contra! w;exact b.not_gt (Nat.pow_lt_pow_left w (by decide))

end Marking

-- Products over the independent five-colour choices.

namespace Marking
open Equiv Equiv.Perm Function Finset

variable {n : ℕ}

def hit (side : Bool) (i : Fin 5) : Bool :=
  if side then decide (i.val < 2) else decide (2 ≤ i.val ∧ i.val < 4)
lemma disjoint_inks (i : Fin 5) : hit true i → hit false i → False := by
  simp [hit];omega

def population (n : ℕ) := (univ : Finset (Paint n)).card
lemma population_positive (n : ℕ) : 0 < population n :=
  card_pos.mpr ⟨fun _ => 0,mem_univ _⟩

def weight (C : Finset (Edge n)) (w : Edge n → Fin 5 → ℕ) (x : Paint n) :=
  ∏ e ∈ C, w e (x e)
lemma total_weight (C : Finset (Edge n)) (w : Edge n → Fin 5 → ℕ)
    (a : ℕ) (ha : ∀ e, ∑ i, w e i = a) :
    5^C.card * (∑ x : Paint n, weight C w x) = a^C.card * population n := by
  let v := fun e i => if e ∈ C then w e i else 1
  have e1 : (∑ x : Paint n, weight C w x) = ∏ e, ∑ i, v e i := by
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro x _
    exact (Fintype.prod_ite_mem C (fun e => w e (x e))).symm
  have e2 (e) : (if e ∈ C then 5 else 1) * (∑ i, v e i) =
      (if e ∈ C then a else 1) * 5 := by
    by_cases h : e ∈ C
    · simp [v,h,ha,mul_comm]
    simp [v,h]
  have pop : population n = ∏ _e : Edge n, (5:ℕ) := by
    rw [population,card_univ,Fintype.card_fun,Fintype.card_fin,prod_const,card_univ]
  have eq (m : ℕ) : m^C.card = ∏ e, if e ∈ C then m else 1 := by
    rw [Fintype.prod_ite_mem,prod_const]
  rw [e1,eq 5,eq a,pop,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl (fun e _ => e2 e)

lemma weighted_count (C : Finset (Edge n)) (w : Edge n → Fin 5 → ℕ)
    (a : ℕ) (ha : ∀ e, ∑ i, w e i = a) (A : Finset (Paint n))
    (s : ℕ) (hs : ∀ x ∈ A, s ≤ 5^C.card * weight C w x) :
    A.card * s ≤ a^C.card * population n := by
  rw [← total_weight C w a ha,mul_sum]
  calc
    _ = ∑ _x ∈ A, s := by simp
    _ ≤ ∑ x ∈ A, 5^C.card * weight C w x := sum_le_sum hs
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

lemma silent_count (C : Finset (Edge n)) (b : Bool) (A : Finset (Paint n))
    (h : ∀ x ∈ A, ∀ e ∈ C, hit b (x e) = false) :
    A.card * 5^C.card ≤ 3^C.card * population n := by
  let w := fun (_e : Edge n) (i : Fin 5) => if hit b i then 0 else (1:ℕ)
  have q : ∀ e, ∑ i, w e i = 3 := by
    intro e;unfold w;cases b <;> decide
  apply weighted_count C w _ q
  intro x hx
  have u : weight C w x = 1 := prod_eq_one (fun e he => by simp [w,h x hx e he])
  rw [u,mul_one]

def clashes (S : Finset (Vertex n)) (x : Paint n) (e : Edge n) :=
  hit (decide (leftV e ∈ S)) (x e)
def strikes (C : Finset (Edge n)) (S : Finset (Vertex n)) (x : Paint n) :=
  (C.filter (fun e => clashes S x e)).card
def overload (C : Finset (Edge n)) (S : Finset (Vertex n)) :=
  univ.filter (fun x : Paint n => 12*C.card < 25*strikes C S x)

theorem overload_count (C : Finset (Edge n)) (S : Finset (Vertex n)) :
    (overload C S).card * 2^(C.card/100) ≤ population n := by
  let w := fun (e : Edge n) (i : Fin 5) => if hit (decide (leftV e ∈ S)) i then 3 else (2:ℕ)
  have q : ∀ e, ∑ i, w e i = 12 := by
    intro e;unfold w;cases (decide (leftV e ∈ S)) <;> decide
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 12^C.card from Nat.pow_pos (by decide))
  rw [mul_assoc, mul_comm (population n)]
  apply weighted_count C w _ q
  intro x hx
  have h := (mem_filter.mp hx).2
  have u : weight C w x = 3^(strikes C S x) * 2^(C.card - strikes C S x) := by
    change (∏ e ∈ C, if clashes S x e then 3 else (2:ℕ)) = _
    rw [prod_ite,prod_const,prod_const]
    have v := card_filter_add_card_filter_not (s:=C) (fun e => clashes S x e)
    unfold strikes
    rw [show C.card - (C.filter (fun e => clashes S x e)).card =
      (C.filter (fun e => ¬clashes S x e)).card by omega]
  rw [u]
  exact moment_ineq (card_filter_le ..) h.le

end Marking

-- Union bound over sizes, cuts, and pieces.

namespace Marking
open Equiv Equiv.Perm Function Finset

variable {n : ℕ} {G : Finset (Edge n)} {C : Finset (Vertex n)}

lemma union_scale {I : Type} (A : Finset I) (B : I → Finset (Paint n))
    {a b : ℕ} (hb : 0 < b) (pay : A.card*a ≤ b)
    (cost : ∀ i ∈ A, (B i).card*b ≤ population n) :
    (A.biUnion B).card*a ≤ population n := by
  apply Nat.le_of_mul_le_mul_right _ hb
  calc
    _ = (A.biUnion B).card*b*a := by ac_rfl
    _ ≤ (∑ i ∈ A, (B i).card)*b*a :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_biUnion_le)
    _ = (∑ i ∈ A, (B i).card*b)*a := by rw [sum_mul]
    _ ≤ (∑ _i ∈ A, population n)*a := Nat.mul_le_mul_right _ (sum_le_sum cost)
    _ = population n*(A.card*a) := by rw [sum_const,nsmul_eq_mul,Nat.cast_id];ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ pay

def tier (G : Finset (Edge n)) (C : Finset (Vertex n)) (s : ℕ) :=
  C.powerset.filter (fun S => (across G S).card=s ∧ knife n ≤ s)
def alarms (G : Finset (Edge n)) (C : Finset (Vertex n)) (s : ℕ) :=
  (tier G C s).biUnion (fun S => overload (across G S) S)

lemma tier_price (hn : 2^64 ≤ n) (h : Strong G C (knife n))
    (s : ℕ) (hs : knife n ≤ s) :
    (tier G C s).card * n^8 ≤ 2^(s/100) := by
  let t := s / knife n
  have hk : 0 < knife n := by unfold knife level;omega
  have pt : 0 < t := Nat.div_pos hs hk
  have lc : knife n * t ≤ s := Nat.mul_div_le ..
  have uc : s ≤ knife n * (t+1) := by
    rw [Nat.mul_succ]
    have v := Nat.mod_add_div s (knife n)
    have := Nat.mod_lt s hk;unfold t;omega
  have cap : C.card+2 ≤ n^2 := by
    have w := card_le_card (subset_univ C)
    rw [vertices] at w
    exact le_trans (show C.card+2 ≤ 3*n by omega)
      ((Nat.mul_le_mul_right n (show 3≤n by omega)).trans_eq (sq n).symm)
  calc
    _ ≤ (C.card+2)^(4*(t+1))*n^8 := by
      apply Nat.mul_le_mul_right
      apply cut_count h hk (by omega)
      intro S hS
      obtain ⟨sc,eq,_⟩ := mem_filter.mp hS
      exact ⟨mem_powerset.mp sc,eq.trans_le uc⟩
    _ ≤ (n^2)^(4*(t+1))*n^8 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cap _)
    _ ≤ n^(40*t) := by
      rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := power_growth lc

lemma alarm_count (hn : 2^64 ≤ n) (h : Strong G C (knife n)) (s : ℕ) :
    (alarms G C s).card*n^8 ≤ population n := by
  by_cases hs : knife n ≤ s
  · apply union_scale _ _ (Nat.pow_pos (by decide)) (tier_price hn h s hs)
    intro S hS
    have w := overload_count (across G S) S
    rw [(mem_filter.mp hS).2.1] at w
    exact w
  simp [alarms,tier,hs]

def some_alarm (G : Finset (Edge n)) (c : Vertex n → Vertex n) :=
  univ.biUnion (fun x : Vertex n =>
    (range (n*n+1)).biUnion (alarms (piece G c x) (zone c x)))

lemma alarm_budget (hn : 2^64 ≤ n) (c : Vertex n → Vertex n)
    (h : ∀ x, Strong (piece G c x) (zone c x) (knife n)) :
    (some_alarm G c).card*4 ≤ population n := by
  have n0 : 0 < n := by omega
  have q : (univ : Finset (Vertex n)).card*4 ≤ n^4 := by
    rw [vertices]
    have v : 2*n*4 ≤ n^2 := by
      rw [sq]
      exact le_trans (show 2*n*4 ≤ 8*n by omega) (Nat.mul_le_mul_right n (by omega))
    exact v.trans (Nat.pow_le_pow_right n0 (by decide))
  have v : (range (n*n+1)).card * n^4 ≤ n^8 := by
    rw [card_range,show 8=4+4 by decide,pow_add]
    apply Nat.mul_le_mul_right
    have x := Nat.mul_le_mul_right (n*n) (show 2 ≤ n by omega)
    have pos := Nat.mul_pos n0 n0
    apply le_trans _ (Nat.pow_le_pow_right n0 (show 3 ≤ 4 by decide))
    rw [pow_succ',sq];omega
  apply union_scale _ _ (Nat.pow_pos n0) q
  intro x _
  exact union_scale _ _ (Nat.pow_pos n0) v (fun s _ => alarm_count hn (h x) s)

lemma calm {c : Vertex n → Vertex n}
    (h : ∀ x, Strong (piece G c x) (zone c x) (knife n))
    {p : Paint n} (hp : p ∉ some_alarm G c) (x : Vertex n)
    (S : Finset (Vertex n)) (hs : S ⊆ zone c x) :
    25*strikes (across (piece G c x) S) S p ≤ 12*(across (piece G c x) S).card := by
  by_contra! bad
  let E := across (piece G c x) S
  have pos : E.Nonempty := by
    by_contra z
    have eq : E = ∅ := not_nonempty_iff_eq_empty.mp z
    change 12*E.card < 25*strikes E S p at bad
    simp [eq,strikes] at bad
  obtain ⟨e,he⟩ := pos
  obtain ⟨eg,cross⟩ := mem_filter.mp he
  have nz : S.Nonempty := by
    by_contra t
    simp [not_nonempty_iff_eq_empty.mp t] at cross
  have ne : S ≠ zone c x := by
    intro eq
    obtain ⟨l,r⟩ := (h x).1 _ eg
    simp [eq,l,r] at cross
  have rank := (h x).2 S hs nz ne
  have len := card_le_card (subset_univ E)
  rw [edges] at len
  apply hp
  exact mem_biUnion.mpr ⟨x,mem_univ _,mem_biUnion.mpr
    ⟨E.card,mem_range.mpr (by omega),mem_biUnion.mpr ⟨S,
      mem_filter.mpr ⟨mem_powerset.mpr hs,rfl,rank⟩,mem_filter.mpr ⟨mem_univ _,bad⟩⟩⟩⟩

end Marking

-- Permutations that survive all exposures.

namespace Marking
open Equiv Equiv.Perm Function Finset

variable {n d r : ℕ}

def exposed (R : Finset (Edge n)) (f : Perm (Fin n)) :=
  (univ.image (fun i => (i,f i))) \ R
def quiet (R : Finset (Edge n)) (b : Bool) (f : Perm (Fin n)) (p : Paint n) :=
  ∀ e ∈ exposed R f, hit b (p e) = false
instance quietDec (R : Finset (Edge n)) (b : Bool) (f : Perm (Fin n)) (p : Paint n) :
    Decidable (quiet R b f p) := by unfold quiet;infer_instance

def remaining (R : Finset (Edge n)) (b : Bool) (F : Finset (Perm (Fin n))) (p : Paint n) :=
  F.filter (fun f => quiet R b f p)
def exceeds (R : Finset (Edge n)) (b : Bool) (F : Finset (Perm (Fin n))) (r : ℕ) :=
  univ.filter (fun p : Paint n => (r*r)^(n/3) ≤ (remaining R b F p).card*n^(n/3))

lemma quiet_count (hn : 2^64 ≤ n) (hd : 10*d ≤ 21*r) (R : Finset (Edge n))
    (hr : 100*R.card ≤ n) (b : Bool) (f : Perm (Fin n)) :
    (univ.filter (quiet R b f)).card * 4 * (d*d)^(n/3) ≤ population n * (r*r)^(n/3) := by
  let C := exposed R f
  have nb : n ≤ C.card+R.card := by
    let D := univ.image (fun i => (i,f i))
    have e : D.card=n := by
      unfold D
      rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),card_univ,Fintype.card_fin]
    have ss : D ⊆ C ∪ R := by
      intro x hx
      exact (em (x ∈ R)).elim (mem_union_right _) (fun w => mem_union_left _ (mem_sdiff.mpr ⟨hx,w⟩))
    exact e.symm.trans_le ((card_le_card ss).trans (card_union_le ..))
  have q := silent_count C b (univ.filter (quiet R b f))
    (fun p hp => (mem_filter.mp hp).2)
  have t := survival_ineq (h:=C.card) (m:=n/3) (by omega) (by omega) hd
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 5^C.card from Nat.pow_pos (by decide))
  refine le_trans (le_of_eq ?_) (le_trans (Nat.mul_le_mul_right (4*(d*d)^(n/3)) q) ?_)
  · simp only [mul_assoc,mul_comm,mul_left_comm]
  exact le_trans (le_of_eq (by simp only [mul_assoc,mul_comm,mul_left_comm]))
    ((Nat.mul_le_mul_left (population n) t).trans_eq (by simp only [mul_assoc,mul_comm]))

lemma list_cost (hn : 2^64 ≤ n) (hd : 10*d ≤ 21*r) (R : Finset (Edge n))
    (hr : 100*R.card ≤ n) (b : Bool) (F : Finset (Perm (Fin n)))
    (hf : F.card * n^(n/3) < (d*d)^(n/3)) :
    (∑ p, (remaining R b F p).card) * 4 * n^(n/3) ≤ population n * (r*r)^(n/3) := by
  have h := sum_le_sum (fun f (_ : f ∈ F) => quiet_count hn hd R hr b f)
  rw [← sum_mul,← sum_mul,sum_const,nsmul_eq_mul,Nat.cast_id] at h
  have eq : (∑ p, (remaining R b F p).card) =
      ∑ f ∈ F, (univ.filter (quiet R b f)).card :=
    sum_count univ F (fun p f => quiet R b f p)
  rw [eq]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (d*d)^(n/3) by omega)
  calc
    _ = ((∑ f ∈ F, (univ.filter (quiet R b f)).card)*4*(d*d)^(n/3))*n^(n/3) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ h
    _ = (population n*(r*r)^(n/3))*(F.card*n^(n/3)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hf.le

lemma exceeds_budget (hn : 2^64 ≤ n) (hd : 10*d ≤ 21*r) (pr : 0 < r) (R : Finset (Edge n))
    (hr : 100*R.card ≤ n) (b : Bool) (F : Finset (Perm (Fin n)))
    (hf : F.card * n^(n/3) < (d*d)^(n/3)) :
    (exceeds R b F r).card * 4 ≤ population n := by
  let A := exceeds R b F r
  have low : A.card * (r*r)^(n/3) ≤ (∑ p, (remaining R b F p).card) * n^(n/3) := by
    calc
      _ = ∑ _p ∈ A, (r*r)^(n/3) := by simp
      _ ≤ ∑ p ∈ A, (remaining R b F p).card*n^(n/3) := sum_le_sum (fun _ hp => (mem_filter.mp hp).2)
      _ ≤ _ := by rw [sum_mul]; exact sum_le_sum_of_subset (subset_univ _)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (r*r)^(n/3) from Nat.pow_pos (Nat.mul_pos pr pr))
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right 4 low).trans
    ((mul_right_comm _ _ _).trans_le (list_cost hn hd R hr b F hf))

end Marking

-- One choice valid for every cut and both lists.

namespace Marking
open Equiv Equiv.Perm Function Finset

variable {n d : ℕ} {G : Finset (Edge n)}

def loss (G : Finset (Edge n)) (c : Vertex n → Vertex n) (p : Paint n)
    (S : Finset (Vertex n)) :=
  (across G S).filter (fun e => c (leftV e)=c (rightV e) ∧ clashes S p e)

lemma localized (c : Vertex n → Vertex n) (p : Paint n) (S : Finset (Vertex n))
    (x : Vertex n) :
    (loss G c p S).filter (fun e => c (leftV e)=x) =
    (across (piece G c x) (S ∩ zone c x)).filter
      (fun e => clashes (S ∩ zone c x) p e) := by
  ext e
  rw [mem_filter,loss,mem_filter,across,mem_filter,mem_filter,across,mem_filter,piece,mem_filter]
  by_cases h : c (leftV e)=x
  · by_cases j : c (rightV e)=x
    · simp [zone,h,j,clashes]
    · simp [zone,h,j,Ne.symm j]
  · simp [h]

lemma safe_loss (c : Vertex n → Vertex n)
    (h : ∀ x, Strong (piece G c x) (zone c x) (knife n))
    {p : Paint n} (hp : p ∉ some_alarm G c) (S : Finset (Vertex n)) :
    25*(loss G c p S).card ≤ 12*(across G S).card := by
  have fiber (A : Finset (Edge n)) :
      A.card = ∑ x, (A.filter (fun e => c (leftV e)=x)).card :=
    card_eq_sum_card_fiberwise (f:=fun e => c (leftV e)) (fun _ _ => mem_univ _)
  rw [fiber (loss G c p S),fiber (across G S),mul_sum,mul_sum]
  apply sum_le_sum
  intro x _
  rw [localized]
  refine (calm h hp x _ inter_subset_right).trans (Nat.mul_le_mul_left 12 (card_le_card ?_))
  intro e he
  obtain ⟨he,q⟩ := mem_filter.mp he
  obtain ⟨eg,l,r⟩ := mem_filter.mp he
  simp only [mem_inter,zone,mem_filter,mem_univ,l,r,and_true] at q
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨eg,q⟩,l⟩

lemma good_paint (hn : 2^64 ≤ n) (hd : n < d*d) (g : Degree G d)
    (F : Finset (Perm (Fin n))) (hf : F.card*n^(n/3) < (d*d)^(n/3)) :
    ∃ c : Vertex n → Vertex n, ∃ p : Paint n,
      (∀ S, 25*(loss G c p S).card ≤ 12*(across G S).card) ∧
      (remaining (separate G c) true F p).card * n^(n/3) < (d/2*(d/2))^(n/3) ∧
      (remaining (separate G c) false F p).card * n^(n/3) < ((d-d/2)*(d-d/2))^(n/3) := by
  obtain ⟨sk,dd⟩ := scale_ready hn hd
  obtain ⟨c,hc,q⟩ := zones g sk
  let X := some_alarm G c
  let Y := exceeds (separate G c) true F (d/2)
  let Z := exceeds (separate G c) false F (d-d/2)
  have bx : X.card*4 ≤ population n := alarm_budget hn c q
  have by1 : Y.card*4 ≤ population n := exceeds_budget hn (by omega) (by omega) _ hc _ _ hf
  have bz : Z.card*4 ≤ population n := exceeds_budget hn (by omega) (by omega) _ hc _ _ hf
  have pos := population_positive n
  have hsub : ¬ univ ⊆ X ∪ Y ∪ Z := by
    intro bad
    have cnt : population n ≤ (X ∪ Y ∪ Z).card := card_le_card bad
    have := card_union_le X Y
    have := card_union_le (X ∪ Y) Z
    omega
  obtain ⟨p,_,no⟩ := not_subset.mp hsub
  obtain ⟨noxy,noz⟩ := not_or.mp (mt mem_union.mpr no)
  obtain ⟨nox,noy⟩ := not_or.mp (mt mem_union.mpr noxy)
  exact ⟨c,p,safe_loss c q nox,lt_of_not_ge (fun h => noy (mem_filter.mpr ⟨mem_univ _,h⟩)),
    lt_of_not_ge (fun h => noz (mem_filter.mpr ⟨mem_univ _,h⟩))⟩

end Marking

-- Translation between cuts and submatrices.

namespace Marking
open Equiv Equiv.Perm Function Finset

variable {n d : ℕ}

def board (M : Fin n → Fin n → ℕ) :=
  univ.filter (fun e : Edge n => M e.1 e.2 = 1)
def entry (G : Finset (Edge n)) (i j : Fin n) : ℕ := if (i,j) ∈ G then 1 else 0
def box (G : Finset (Edge n)) (S T : Finset (Fin n)) :=
  G.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)

lemma board_eq {M : Fin n → Fin n → ℕ} (h : ∀ i j, M i j ≤ 1) :
    entry (board M) = M := by
  funext i j
  simp only [entry,board,mem_filter,mem_univ,true_and]
  have := h i j;split <;> omega

lemma area (G : Finset (Edge n)) (S T : Finset (Fin n)) :
    ∑ i ∈ S, ∑ j ∈ T, entry G i j = (box G S T).card := by
  have eq : box G S T = (S ×ˢ T).filter (fun e => e ∈ G) := by ext e;simp [box,and_comm]
  rw [eq,card_filter,sum_product];rfl

lemma board_degree {M : Fin n → Fin n → ℕ} (h : ∀ i j, M i j ≤ 1)
    (row : ∀ i, ∑ j, M i j = d) (col : ∀ j, ∑ i, M i j = d) :
    Degree (board M) d := by
  constructor
  · intro i
    have q := area (board M) {i} univ
    rw [board_eq h,sum_singleton,row] at q
    simpa [box] using q.symm
  intro j
  have q := area (board M) univ {j}
  simp only [board_eq h,sum_singleton,col] at q
  simpa [box] using q.symm

lemma regular_cost {G : Finset (Edge n)} (h : Degree G d) (S T : Finset (Fin n)) :
    d*S.card + (box G Sᶜ T).card = d*T.card + (box G S Tᶜ).card := by
  have a : (box G S T).card + (box G S Tᶜ).card=d*S.card := by
    rw [← area,← area,← sum_add_distrib]
    have u (i) (_ : i ∈ S) : (∑ j ∈ T, entry G i j) + (∑ j ∈ Tᶜ, entry G i j) = d := by
      rw [sum_add_sum_compl]
      have v := area G {i} univ
      simpa [box,h.1] using v
    rw [sum_congr rfl u]
    simp [mul_comm]
  have b : (box G S T).card + (box G Sᶜ T).card=d*T.card := by
    rw [← area,← area,sum_add_sum_compl,sum_comm]
    have u (j) (_ : j ∈ T) : (∑ i, entry G i j) = d := by
      have v := area G univ {j}
      simpa [box,h.2] using v
    rw [sum_congr rfl u]
    simp [mul_comm]
  omega

end Marking

-- Directed cut inequalities and the odd-degree rounding.

namespace Marking
open Equiv Equiv.Perm Function Finset

variable {n d : ℕ} {G : Finset (Edge n)}
def bounded (G : Finset (Edge n)) (c : Vertex n → Vertex n) (p : Paint n)
    (b : Bool) :=
  G.filter (fun e => c (leftV e)=c (rightV e) ∧ hit b (p e))
def edgeSides (S T : Finset (Fin n)) : Finset (Vertex n) :=
  univ.filter (fun v => (match v with
    | Sum.inl i => decide (i ∈ S)
    | Sum.inr j => decide (j ∈ T) : Bool) = true)

lemma cross_boxes (G : Finset (Edge n)) (S T : Finset (Fin n)) :
    (across G (edgeSides S T)).card = (box G S Tᶜ).card + (box G Sᶜ T).card := by
  have e : across G (edgeSides S T) = box G S Tᶜ ∪ box G Sᶜ T := by
    ext e
    simp only [across,edgeSides,box,mem_filter,mem_univ,leftV,rightV,
      decide_eq_true_eq,mem_union,mem_compl]
    grind
  rw [e,card_union_of_disjoint]
  intro X hx hy i hi
  have a := mem_filter.mp (hx hi)
  have b := mem_filter.mp (hy hi)
  exact (mem_compl.mp b.2.1 a.2.1).elim

lemma cross_loss (G : Finset (Edge n)) (c : Vertex n → Vertex n) (p : Paint n)
    (S T : Finset (Fin n)) :
    (loss G c p (edgeSides S T)).card =
      (box (bounded G c p true) S Tᶜ).card + (box (bounded G c p false) Sᶜ T).card := by
  have e : loss G c p (edgeSides S T) =
      box (bounded G c p true) S Tᶜ ∪ box (bounded G c p false) Sᶜ T := by
    ext e
    rw [loss,mem_filter,across,mem_filter,mem_union,box,mem_filter,bounded,mem_filter,
      box,mem_filter,bounded,mem_filter]
    by_cases i : e.1 ∈ S <;> by_cases j : e.2 ∈ T <;>
      simp [clashes,edgeSides,leftV,rightV,i,j]
  rw [e,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro e l r
  exact (mem_compl.mp (mem_filter.mp r).2.1) (mem_filter.mp l).2.1

lemma cut_algebra {s t x y u v b : ℕ} (hd : 2 ≤ d) (eq : d*s+y=d*t+x)
    (hv : u+v=x) (cap : d*(v+b) ≤ (d-d/2)*x+d/2*y) :
    d/2*s+b ≤ d/2*t+u := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
  have a := congrArg (fun w => d/2*w) eq
  change d/2*(d*s+y)=d/2*(d*t+x) at a
  have l : d/2 ≤ d := by omega
  rw [mul_add,mul_add,mul_left_comm (d/2) d s,mul_left_comm (d/2) d t] at a
  rw [mul_add,mul_add]
  have c1 : (d-d/2)*x+d/2*x=d*x := by rw [← add_mul,Nat.sub_add_cancel l]
  have c2 := congrArg (fun w => d*w) hv
  change d*(u+v)=d*x at c2
  rw [mul_add] at c2 cap
  omega

lemma cap_loss {x y v b : ℕ} (hd : 100 ≤ d) (cnt : 25*(v+b) ≤ 12*(x+y)) :
    d*(v+b) ≤ (d-d/2)*x+d/2*y := by
  have a : 12*d ≤ 25*(d-d/2) := by omega
  have h : 12*d ≤ 25*(d/2) := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 25 by decide)
  calc
    _ = d*(25*(v+b)) := by ac_rfl
    _ ≤ d*(12*(x+y)) := Nat.mul_le_mul_left _ cnt
    _ = 12*d*x+12*d*y := by ring
    _ ≤ 25*(d-d/2)*x+25*(d/2)*y := Nat.add_le_add (Nat.mul_le_mul_right _ a) (Nat.mul_le_mul_right _ h)
    _ = _ := by rw [mul_add (25:ℕ),mul_assoc,mul_assoc 25 (d/2)]

theorem cut_valid (hd : 100 ≤ d) (g : Degree G d) (c : Vertex n → Vertex n) (p : Paint n)
    (h : ∀ S, 25*(loss G c p S).card ≤ 12*(across G S).card)
    (S T : Finset (Fin n)) :
    (d/2)*S.card + (∑ i ∈ Sᶜ, ∑ j ∈ T, entry (bounded G c p false) i j) ≤
      (d/2)*T.card + (∑ i ∈ S, ∑ j ∈ Tᶜ, entry (G \ bounded G c p true) i j) := by
  rw [area,area]
  have l := h (edgeSides S T)
  rw [cross_boxes,cross_loss] at l
  apply cut_algebra (by omega) (regular_cost g S T) _ (cap_loss hd l)
  rw [show box (G \ bounded G c p true) S Tᶜ = box G S Tᶜ \ box (bounded G c p true) S Tᶜ by
    ext e;simp only [box,mem_filter,mem_sdiff];grind]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ (filter_subset _ _))

end Marking

-- Both coverage conditions for the surviving lists.

namespace Marking
open Equiv Equiv.Perm Function Finset

variable {n : ℕ} {G : Finset (Edge n)}

lemma between (G : Finset (Edge n)) (c : Vertex n → Vertex n) (p : Paint n)
    (i j : Fin n) :
    entry (bounded G c p false) i j ≤ entry (G \ bounded G c p true) i j ∧
    entry (G \ bounded G c p true) i j ≤ entry G i j := by
  have e := disjoint_inks (p (i,j))
  simp only [entry,mem_sdiff,bounded,mem_filter]
  split_ifs <;> grind

lemma stays {F : Finset (Perm (Fin n))} {f} (hf : f ∈ F)
    (c : Vertex n → Vertex n) (p : Paint n)
    (h : ∀ i, entry (G \ bounded G c p true) i (f i) ≠ 0) :
    f ∈ remaining (separate G c) true F p := by
  refine mem_filter.mpr ⟨hf,?_⟩
  intro e he
  obtain ⟨ei,no⟩ := mem_sdiff.mp he
  obtain ⟨i,_,rfl⟩ := mem_image.mp ei
  have mem : (i,f i) ∈ G \ bounded G c p true := by
    by_contra t;exact h i (if_neg t)
  obtain ⟨g,a⟩ := mem_sdiff.mp mem
  have eq : c (leftV (i,f i))=c (rightV (i,f i)) := by
    by_contra s;exact no (mem_filter.mpr ⟨g,s⟩)
  exact Bool.eq_false_iff.mpr (fun q => a (mem_filter.mpr ⟨g,eq,q⟩))

lemma stays_other {F : Finset (Perm (Fin n))} {f} (hf : f ∈ F)
    (c : Vertex n → Vertex n) (p : Paint n)
    (h : ∀ i, entry (bounded G c p false) i (f i) < entry G i (f i)) :
    f ∈ remaining (separate G c) false F p := by
  refine mem_filter.mpr ⟨hf,?_⟩
  intro e he
  obtain ⟨ei,no⟩ := mem_sdiff.mp he
  obtain ⟨i,_,rfl⟩ := mem_image.mp ei
  have g : (i,f i) ∈ G := by
    by_contra t;have := h i;rw [show entry G i (f i) = 0 from if_neg t] at this;omega
  have a : (i,f i) ∉ bounded G c p false := by
    intro t;have w := h i
    simp only [entry,if_pos t,if_pos g] at w;omega
  have eq : c (leftV (i,f i))=c (rightV (i,f i)) := by
    by_contra s;exact no (mem_filter.mpr ⟨g,s⟩)
  exact Bool.eq_false_iff.mpr (fun q => a (mem_filter.mpr ⟨g,eq,q⟩))

end Marking

open Marking Finset

theorem OMA.solution : OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn d hd M hm row col F hf
  let G := board M
  have g : Degree G d := board_degree hm row col
  have e : entry G=M := board_eq hm
  by_cases high : n < d*d
  · obtain ⟨c,p,q,a,b⟩ := good_paint hn high g F hf
    refine ⟨entry (bounded G c p false),entry (G \ bounded G c p true),
      remaining (separate G c) true F p,remaining (separate G c) false F p,
      fun i j => (between G c p i j).1,?_,cut_valid (scale_ready hn high).2 g c p q,
      a,b,fun _ h w => stays h c p w,?_⟩
    · rw [← e];exact fun i j => (between G c p i j).2
    intro f h w
    rw [← e] at w
    exact stays_other h c p w
  have empty : F=∅ := by
    by_contra ne
    have one : 1 ≤ F.card := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    exact hf.not_ge ((Nat.pow_le_pow_left (Nat.le_of_not_gt high) _).trans
      ((one_mul _).symm.trans_le (Nat.mul_le_mul_right _ one)))
  have big : 0 < d/2 := by omega
  have rem : 0 < d-d/2 := by omega
  refine ⟨fun _ _ => 0,entry G,∅,∅,fun _ _ => Nat.zero_le _,?_,?_,?_,?_,?_,?_⟩
  · rw [e];exact fun _ _ => le_rfl
  · intro S T
    simp only [sum_const_zero,area]
    exact cut_algebra (v:=0) hd (regular_cost g S T) (Nat.add_zero _)
      (by rw [zero_add,mul_zero];exact Nat.zero_le _)
  · simpa only [card_empty,zero_mul] using
      (Nat.pow_pos (n:=n/3) (Nat.mul_pos big big))
  · simpa only [card_empty,zero_mul] using
      (Nat.pow_pos (n:=n/3) (Nat.mul_pos rem rem))
  · simp [empty]
  · simp [empty]
