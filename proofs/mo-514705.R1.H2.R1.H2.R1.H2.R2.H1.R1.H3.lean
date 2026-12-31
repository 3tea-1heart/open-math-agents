import OMAReductions.R_mo_514705_R1_H2_R1_H2_R1_H2_R2_H1_R1

-- Step mo-514705.R1.H2.R1.H2.R1.H2.R2.H1.R1.H3: hypothesis H3 of reduction mo-514705.R1.H2.R1.H2.R1.H2.R2.H1.R1
-- Credit: @Aranduil
-- H3 := ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),     0 < m →     (∃ U ∈ F, U.card = m + 5 ∧ (∀ A ∈ F, A ⊆ U) ∧ (U.filter (fun i => U.erase i ∉ F)).card = 3) →     (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →     (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) → (∀ i, 0 ≤ x i) →     ∃ k : Fin n,       (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤         ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

/-
In the intersection-closed family of complements, each missing singleton
forces some other point. Choose an ordinary point when possible. A point
without an ordinary target forces another such exceptional point. With
just three exceptions this gives a mutually forcing pair.

For three ordinary targets we separate the equality patterns of the
targets. Shared targets require additional tests for pairs and triples
in the family. This leaves nine choices of global weights, independent
of the five-element set T.

For each choice, order the named points of T first. There are 215 possible
patterns in total. Each certificate gives an integer linear combination
of the intersection inequalities on the 32 subsets of T. The checker
recomputes every coefficient and proves nonnegativity in the Lean kernel.
-/

namespace OMA.FiveThree
open Finset

/- A cell of a certificate prices the intersection inequality with the indicated
two masks. Repeating the same mask prices its upper bound one. -/
abbrev Charge := ℕ × ℕ × ℕ
abbrev Certificate := ℕ × List Charge

def delta (p : Charge) (s : ℕ) : ℤ :=
  (if s = p.2.1 then (p.1 : ℤ) else 0) +
  (if s = p.2.2 then (p.1 : ℤ) else 0) -
  (if s = (p.2.1 &&& p.2.2) then (p.1 : ℤ) else 0)

def changeBy (ps : List Charge) (s : ℕ) : ℤ :=
  (ps.map (fun p => delta p s)).sum

def budget (ps : List Charge) : ℤ := (ps.map (fun p => (p.1 : ℤ))).sum

def validPrices (ps : List Charge) : Bool :=
  ps.all (fun p => decide (p.2.1 < 32 ∧ p.2.2 < 32))

lemma priced (v : ℕ → ℤ)
    (meet : ∀ s t : ℕ, v s + v t ≤ 1 + v (s &&& t))
    (ps : List Charge) (h : validPrices ps = true) :
    (∑ s ∈ range 32, changeBy ps s * v s) ≤ budget ps := by
  induction ps with
  | nil => simp [changeBy,budget]
  | cons p ps ih =>
    simp [validPrices] at h
    have old := ih (by simpa [validPrices] using h.2)
    have z : (∑ s ∈ range 32, delta p s * v s) ≤ (p.1 : ℤ) := by
      have ha := h.1.1
      have hb := h.1.2
      have hc : p.2.1 &&& p.2.2 < 32 := lt_of_le_of_lt Nat.and_le_left ha
      simp only [delta,add_mul,sub_mul,sum_sub_distrib,sum_add_distrib,ite_mul,zero_mul,
        sum_ite_eq',mem_range,ha,hb,hc,if_true]
      have hmul := mul_le_mul_of_nonneg_left (meet p.2.1 p.2.2) (Int.natCast_nonneg p.1)
      simpa only [mul_add,mul_one,sub_le_iff_le_add] using hmul
    simpa only [changeBy,budget,List.map_cons,List.sum_cons,add_mul,sum_add_distrib]
      using add_le_add z old

def residual (c : ℕ → ℤ) (p : Certificate) (s : ℕ) : ℤ :=
  (p.1 : ℤ) * c s + changeBy p.2 s

def contribution (yes : ℕ → Bool) (c : ℕ → ℤ) (p : Certificate) (s : ℕ) : ℤ :=
  if yes s then residual c p s else 0

def checkLocal (yes no : ℕ → Bool) (c : ℕ → ℤ) (p : Certificate) : Bool :=
  decide (0 < p.1) && validPrices p.2 &&
  (List.range 32).all (fun s => decide (0 ≤ residual c p s) || yes s || no s) &&
  decide (budget p.2 ≤ ((List.range 32).map (contribution yes c p)).sum)

lemma certified (yes no : ℕ → Bool) (c : ℕ → ℤ) (p : Certificate)
    (hc : checkLocal yes no c p = true)
    (v : ℕ → ℤ) (pos : ∀ s, 0 ≤ v s)
    (meet : ∀ s t : ℕ, v s + v t ≤ 1 + v (s &&& t))
    (hyes : ∀ s, yes s = true → v s = 1)
    (hno : ∀ s, no s = true → v s = 0) :
    0 ≤ ∑ s ∈ range 32, c s * v s := by
  simp only [checkLocal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Bool.or_eq_true] at hc
  obtain ⟨⟨⟨hp,hvalid⟩,hcases⟩,hcost⟩ := hc
  have hbase : budget p.2 ≤ ∑ s ∈ range 32, contribution yes c p s := by
    rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    exact hcost
  have htotal : budget p.2 ≤ ∑ s ∈ range 32, residual c p s * v s := by
    apply hbase.trans
    refine sum_le_sum fun s hs => ?_
    unfold contribution
    by_cases h : yes s = true
    · simp [h,hyes s h]
    rw [if_neg h]
    rcases hcases s (mem_range.mp hs) with (hn|hy)|hn
    · exact mul_nonneg hn (pos s)
    · contradiction
    · simp [hno s hn]
  simp only [residual,add_mul,mul_assoc,sum_add_distrib,← mul_sum] at htotal
  have hpriced := priced v meet p.2 hvalid
  have hscale : 0 < (p.1 : ℤ) := by exact_mod_cast hp
  apply nonneg_of_mul_nonneg_right _ hscale
  omega

/- Labels below weights.length name individual points. The other points all
have label weights.length, hence a common weight. -/
structure Scheme where
  weights : List ℕ
  other : ℕ
  special : ℕ
  implications : List (ℕ × ℕ)
  present : List (List ℕ)
  absent : List (List ℕ)

def wt (p : Scheme) (i : ℕ) : ℕ := p.weights[i]?.getD p.other
def piece (y : Fin 5 → ℕ) (s : ℕ) (i : Fin 5) : List ℕ :=
  if s.testBit i.val then [y i] else []
def pick (y : Fin 5 → ℕ) (s : ℕ) : List ℕ :=
  piece y s 0 ++ piece y s 1 ++ piece y s 2 ++ piece y s 3 ++ piece y s 4
def unitMask (s : ℕ) : Bool := s == 1 || s == 2 || s == 4 || s == 8 || s == 16

def yesAt (p : Scheme) (y : Fin 5 → ℕ) (s : ℕ) : Bool :=
  s == 0 || (unitMask s && (pick y s).all (fun i => decide (p.special ≤ i))) ||
    ((pick y s).all (fun i => decide (i < p.weights.length)) && p.present.contains (pick y s))

def noAt (p : Scheme) (y : Fin 5 → ℕ) (s : ℕ) : Bool :=
  p.implications.any (fun ij => (pick y s).contains ij.1 && !(pick y s).contains ij.2) ||
    ((pick y s).all (fun i => decide (i < p.weights.length)) && p.absent.contains (pick y s))

def signWeight (p : Scheme) (y : Fin 5 → ℕ) (s : ℕ) (i : Fin 5) : ℤ :=
  (wt p (y i) : ℤ) * (if s.testBit i.val then -1 else 1)

def price (p : Scheme) (y : Fin 5 → ℕ) (s : ℕ) : ℤ :=
  signWeight p y s 0 + (signWeight p y s 1 + (signWeight p y s 2 +
    (signWeight p y s 3 + signWeight p y s 4)))

def numbering (p : Scheme) (q : List ℕ) (i : Fin 5) : ℕ :=
  q[i.val]?.getD p.weights.length

def verify (p : Scheme) (q : List ℕ) (z : Certificate) : Bool :=
  let y := numbering p q
  checkLocal (yesAt p y) (noAt p y) (price p y) z

def tableOK (p : Scheme) (zs : List (List ℕ × Certificate)) : Bool :=
  (List.range p.weights.length).sublists.all (fun q =>
    decide (5 < q.length) || zs.any (fun t => t.1 == q && verify p q t.2))

lemma table_sound (p : Scheme) (zs : List (List ℕ × Certificate)) (ok : tableOK p zs = true)
    {q : List ℕ} (h : q.Sublist (List.range p.weights.length)) (len : q.length ≤ 5) :
    ∃ z, verify p q z = true := by
  have e := List.all_eq_true.mp ok q (List.mem_sublists.mpr h)
  simp [not_lt.mpr len,List.any_eq_true] at e
  obtain ⟨_,_,_,hz⟩ := e
  exact ⟨_,hz⟩

def mask (s : ℕ) : Finset (Fin 5) := univ.filter (fun i => s.testBit i.val)
lemma mask_meet (s t : ℕ) : mask (s &&& t) = mask s ∩ mask t := by
  ext i
  simp [mask,Nat.testBit_and]

lemma mem_pick (y : Fin 5 → ℕ) (s k : ℕ) :
    k ∈ pick y s ↔ ∃ i ∈ mask s, y i = k := by
  have pm (i : Fin 5) : k ∈ piece y s i ↔ s.testBit i.val = true ∧ y i = k := by
    unfold piece
    split
    next h => rw [List.mem_singleton, and_iff_right h, eq_comm]
    next h => simp [h]
  simp only [pick,List.mem_append,pm,mask,mem_filter,mem_univ,true_and,Fin.exists_fin_succ,
    Fin.exists_fin_zero,or_false]
  simp only [or_assoc]
  rfl

lemma price_eq (p : Scheme) (y : Fin 5 → ℕ) (s : ℕ) :
    price p y s = ∑ i : Fin 5, (wt p (y i) : ℤ) * (if i ∈ mask s then -1 else 1) := by
  simp only [price,signWeight,mask,mem_filter,mem_univ,true_and,Fin.sum_univ_succ,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

variable {α : Type} [DecidableEq α]

def tag (names : List α) (x : α) := names.idxOf x
def actual (names : List α) (js : List ℕ) :=
  (js.filterMap (fun j => names[j]?)).toFinset

lemma tag_recover {names : List α} {x : α} (h : tag names x < names.length) :
    names[tag names x]? = some x :=
  List.getElem?_idxOf (List.idxOf_lt_length_iff.mp h)

lemma tag_eq {names : List α} (hn : names.Nodup) {x : α} {j : ℕ}
    (h : names[j]? = some x) : tag names x = j := by
  obtain ⟨le,rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact hn.idxOf_getElem _ le

def hit (D : Finset (Finset α)) (f : Fin 5 ↪ α) (s : ℕ) : ℤ :=
  if (mask s).map f ∈ D then 1 else 0

lemma hit_meet {D : Finset (Finset α)}
    (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D) (f : Fin 5 ↪ α) (s t : ℕ) :
    hit D f s + hit D f t ≤ 1 + hit D f (s &&& t) := by
  simp only [hit,mask_meet,map_inter]
  split_ifs with a b c <;> first | omega | exact (c (meet _ a _ b)).elim

lemma realize (names : List α) (f : Fin 5 ↪ α) (y : Fin 5 → ℕ)
    (hy : ∀ i, y i = tag names (f i)) {s : ℕ}
    (hn : ∀ j ∈ pick y s, j < names.length) :
    (mask s).map f = actual names (pick y s) := by
  ext x
  simp only [actual,List.mem_toFinset,List.mem_filterMap,mem_map,mem_pick]
  constructor
  · rintro ⟨i,hi,rfl⟩
    refine ⟨y i,⟨i,hi,rfl⟩,?_⟩
    have le := hn (y i) ((mem_pick ..).mpr ⟨i,hi,rfl⟩)
    rw [hy] at le ⊢
    exact tag_recover le
  · rintro ⟨j,⟨i,hi,rfl⟩,he⟩
    have le := hn (y i) ((mem_pick ..).mpr ⟨i,hi,rfl⟩)
    rw [hy] at le he
    exact ⟨i,hi,Option.some.inj ((tag_recover le).symm.trans he)⟩

lemma unit_case {s : ℕ} (u : unitMask s = true) :
    ∃ i ∈ mask s, mask s = {i} := by
  have small : s < 32 := by
    simp [unitMask] at u
    omega
  have tab : ∀ i : Fin 32, unitMask i.val = true → ∃ j ∈ mask i.val, mask i.val = {j} := by
    decide +kernel
  exact tab ⟨s,small⟩ u

lemma hit_yes {p : Scheme} {D : Finset (Finset α)} {names : List α}
    (bot : ∅ ∈ D) (hlen : names.length = p.weights.length)
    (yes : ∀ l ∈ p.present, actual names l ∈ D)
    (f : Fin 5 ↪ α) (y : Fin 5 → ℕ) (hy : ∀ i, y i = tag names (f i))
    (hs : ∀ i, p.special ≤ y i → {f i} ∈ D)
    (s : ℕ) (h : yesAt p y s = true) : hit D f s = 1 := by
  apply if_pos
  simp only [yesAt,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,List.contains_iff_mem] at h
  rcases h with (rfl|⟨hu,hl⟩)|⟨limit,hp⟩
  · simpa [mask] using bot
  · obtain ⟨i,hi,eq⟩ := unit_case hu
    rw [eq,map_singleton]
    exact hs i (hl (y i) ((mem_pick ..).mpr ⟨i,hi,rfl⟩))
  · rw [realize names f y hy (fun j hj => hlen.symm ▸ limit j hj)]
    exact yes _ hp

lemma hit_no {p : Scheme} {D : Finset (Finset α)} {names : List α}
    (hn : names.Nodup) (hlen : names.length = p.weights.length)
    (arrows : ∀ ij ∈ p.implications, ∃ a b : α,
      names[ij.1]? = some a ∧ names[ij.2]? = some b ∧ (∀ X ∈ D, a ∈ X → b ∈ X))
    (no : ∀ l ∈ p.absent, actual names l ∉ D)
    (f : Fin 5 ↪ α) (y : Fin 5 → ℕ) (hy : ∀ i, y i = tag names (f i))
    (s : ℕ) (h : noAt p y s = true) : hit D f s = 0 := by
  apply if_neg
  intro hd
  simp only [noAt,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    List.all_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  rcases h with ⟨ij,he,ha,hb⟩ | ⟨limit,hp⟩
  · obtain ⟨a,b,ea,eb,force⟩ := arrows ij he
    obtain ⟨i,hi,e⟩ := (mem_pick ..).mp ha
    rw [hy] at e
    have same : f i = a := by
      have le : tag names (f i) < names.length :=
        e.symm ▸ (List.getElem?_eq_some_iff.mp ea).choose
      exact Option.some.inj ((tag_recover le).symm.trans (e.symm ▸ ea))
    obtain ⟨j,hj,hje⟩ := mem_map.mp (force _ hd (mem_map.mpr ⟨i,hi,same⟩))
    have got : (pick y s).contains ij.2 = true := List.contains_iff_mem.mpr
      ((mem_pick ..).mpr ⟨j,hj,by rw [hy,hje]; exact tag_eq hn eb⟩)
    rw [got] at hb
    contradiction
  · apply no _ hp
    rwa [← realize names f y hy (fun j hj => hlen.symm ▸ limit j hj)]

lemma tags_nodup (names : List α) (hn : names.Nodup) :
    names.map (tag names) = List.range names.length := by
  apply List.ext_getElem
  · simp
  intro i hi _
  rw [List.getElem_map,List.getElem_range]
  exact hn.idxOf_getElem _ _

lemma arrange (p : Scheme) (names : List α) (hn : names.Nodup)
    (hlen : names.length = p.weights.length) (T : Finset α) (ht : T.card = 5) :
    ∃ (q : List ℕ) (f : Fin 5 ↪ α), q.Sublist (List.range p.weights.length) ∧
      q.length ≤ 5 ∧ univ.map f = T ∧ ∀ i, numbering p q i = tag names (f i) := by
  let A := names.filter (fun x => decide (x ∈ T))
  let B := (T.filter (· ∉ names)).toList
  have ha (x) : x ∈ A ↔ x ∈ names ∧ x ∈ T := by simp [A]
  have hb (x) : x ∈ B ↔ x ∈ T ∧ x ∉ names := by simp [B]
  have nd : (A ++ B).Nodup := by
    refine List.nodup_append.mpr ⟨hn.filter _,Finset.nodup_toList _,?_⟩
    rintro a h b g rfl
    exact (hb _ |>.mp g).2 ((ha _ |>.mp h).1)
  have he : (A ++ B).toFinset = T := by
    ext x
    simp only [List.mem_toFinset,List.mem_append,ha,hb]
    tauto
  have sz : (A ++ B).length = 5 := by rw [← List.toFinset_card_of_nodup nd,he,ht]
  let q := A.map (tag names)
  have hs : q.Sublist (List.range p.weights.length) := by
    rw [← hlen,← tags_nodup names hn]
    exact List.Sublist.map _ List.filter_sublist
  have small : q.length ≤ 5 := by
    simp only [q,List.length_map]
    rw [List.length_append] at sz
    omega
  let j : Fin 5 → Fin (A ++ B).length := fun i => ⟨i.val,by rw [sz]; exact i.isLt⟩
  let f : Fin 5 ↪ α := ⟨fun i => (A ++ B).get (j i),by
    intro x y heq
    have e := List.nodup_iff_injective_get.mp nd heq
    exact Fin.ext (congrArg (fun z : Fin (A ++ B).length => z.val) e)⟩
  refine ⟨q,f,hs,small,?_,?_⟩
  · rw [← he]
    ext x
    simp only [mem_map,List.mem_toFinset,List.mem_iff_get]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact ⟨j i,rfl⟩
    · rintro ⟨i,rfl⟩
      let k : Fin 5 := ⟨i.val, by rw [← sz]; exact i.isLt⟩
      exact ⟨k,mem_univ _,rfl⟩
  · intro i
    have bconst : B.map (tag names) = List.replicate B.length p.weights.length := by
      apply List.map_eq_replicate_iff.mpr
      exact fun x hx => (List.idxOf_eq_length ((hb _).mp hx).2).trans hlen
    have mapped : (A ++ B).map (tag names) = q ++ List.replicate B.length p.weights.length := by
      rw [List.map_append,bconst]
    have m : ((A ++ B).map (tag names))[i.val]? = some (tag names (f i)) := by
      rw [List.getElem?_map,List.getElem?_eq_getElem (j i).isLt]
      rfl
    rw [mapped] at m
    unfold numbering
    by_cases h : i.val < q.length
    · rw [List.getElem?_append_left h] at m
      rw [m]; rfl
    · rw [List.getElem?_append_right (le_of_not_gt h)] at m
      have l : i.val - q.length < B.length := by
        rw [List.length_append] at sz
        have eq : q.length + B.length = 5 := by simpa only [q,List.length_map] using sz
        omega
      rw [List.getElem?_replicate,if_pos l] at m
      rw [List.getElem?_eq_none (le_of_not_gt h)]
      exact Option.some.inj m

/- The local coefficient calculation enumerates all masks, including exactly
one copy of each set in D contained in the window T. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma reindex (D : Finset (Finset α)) (p : Scheme) (names : List α)
    (T : Finset α) (f : Fin 5 ↪ α) (hf : univ.map f = T)
    (y : Fin 5 → ℕ) (hy : ∀ i, y i = tag names (f i)) :
    (∑ s ∈ range 32, price p y s * hit D f s) =
      ∑ i ∈ T, (wt p (tag names i) : ℤ) * (((D.filter (· ⊆ T)).card : ℤ) -
        2 * (((D.filter (· ⊆ T)).filter (i ∈ ·)).card : ℤ)) := by
  let L := (univ : Finset (Finset (Fin 5))).filter fun X => X.map f ∈ D
  have lm (X : Finset (Fin 5)) : X ∈ L ↔ X.map f ∈ D := by simp [L]
  have es : L.map (mapEmbedding f).toEmbedding = D.filter (· ⊆ T) := by
    ext A
    constructor
    · intro h
      obtain ⟨X,hX,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨(lm _).mp hX,(map_subset_map.mpr (subset_univ X)).trans_eq hf⟩
    · intro h
      obtain ⟨hD,hT⟩ := mem_filter.mp h
      rw [← hf] at hT
      obtain ⟨X,_,rfl⟩ := subset_map_iff.mp hT
      exact mem_map.mpr ⟨X,(lm _).mpr hD,rfl⟩
  have bij : ∀ s ∈ range 32, ∀ t ∈ range 32, mask s = mask t → s = t := by decide +kernel
  have total : (range 32).image mask = (univ : Finset (Finset (Fin 5))) := by decide +kernel
  let g (X : Finset (Fin 5)) :=
    ∑ i : Fin 5, (wt p (y i) : ℤ) * (if i ∈ X then -1 else 1)
  calc
    _ = ∑ s ∈ range 32, if (mask s).map f ∈ D then g (mask s) else 0 := by
      simp only [hit,price_eq,mul_ite,mul_zero,mul_one,g]
    _ = ∑ X : Finset (Fin 5), if X.map f ∈ D then g X else 0 := by
      rw [← total,sum_image (fun s hs t ht he => bij s hs t ht he)]
    _ = ∑ X ∈ L, g X := by rw [← sum_filter]
    _ = _ := by
      unfold g
      rw [sum_comm,← es,← hf,sum_map]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum,hy]
      exact congrArg (fun z : ℤ => (wt p (tag names (f i)) : ℤ) * z)
        ((OMA.FiveTransport.score_map f L i).trans (OMA.FiveTransport.score_as_sum L i)).symm

def HasScores (D : Finset (Finset α)) (U : Finset α) : Prop :=
  ∃ w : α → ℕ, (∀ i ∈ U, 0 < w i) ∧
    ∀ T ⊆ U, T.card = 5 → 0 ≤ ∑ i ∈ T, (w i : ℤ) * (((D.filter (· ⊆ T)).card : ℤ) -
      2 * (((D.filter (· ⊆ T)).filter (i ∈ ·)).card : ℤ))

theorem generic (p : Scheme) (zs : List (List ℕ × Certificate)) (ok : tableOK p zs = true)
    (pos : 0 < p.other ∧ ∀ w ∈ p.weights, 0 < w)
    (D : Finset (Finset α)) (U : Finset α) (bot : ∅ ∈ D)
    (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (names : List α) (hn : names.Nodup) (hlen : names.length = p.weights.length)
    (sing : ∀ x ∈ U, x ∉ names.take p.special → {x} ∈ D)
    (arrows : ∀ ij ∈ p.implications, ∃ a b : α,
      names[ij.1]? = some a ∧ names[ij.2]? = some b ∧ (∀ X ∈ D, a ∈ X → b ∈ X))
    (yes : ∀ l ∈ p.present, actual names l ∈ D)
    (no : ∀ l ∈ p.absent, actual names l ∉ D) : HasScores D U := by
  refine ⟨fun i => wt p (tag names i),?_,?_⟩
  · intro i _
    change 0 < (p.weights[tag names i]?).getD p.other
    cases h : p.weights[tag names i]? with
    | none => exact pos.1
    | some w => exact pos.2 w (List.mem_iff_getElem?.mpr ⟨_,h⟩)
  intro T hT ht
  obtain ⟨q,f,hq,hl,hf,hy⟩ := arrange p names hn hlen T ht
  obtain ⟨z,hz⟩ := table_sound p zs ok hq hl
  let y := numbering p q
  have hs : ∀ i, p.special ≤ y i → {f i} ∈ D := by
    intro i hi
    apply sing _ (hT (hf ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩))
    intro hm
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
    rw [List.getElem?_take] at hj
    split at hj
    next h =>
      have he : y i = j := (hy i).trans (tag_eq hn hj)
      exact (not_lt.mpr hi) (he.symm ▸ h)
    next => contradiction
  rw [← reindex D p names T f hf y hy]
  exact certified (yesAt p y) (noAt p y) (price p y) z hz (hit D f)
    (fun s => by unfold hit; split <;> decide)
    (hit_meet meet f) (hit_yes bot hlen yes f y hy hs) (hit_no hn hlen arrows no f y hy)

def p_all_distinct : Scheme :=
  ⟨[13,13,13,9,9,9],10,3,[(0,3),(1,4),(2,5)],[],[]⟩
def z_all_distinct : List (List ℕ × Certificate) :=
  [([],1,[(10,6,6),(30,15,23),(10,13,27),(10,21,28),(20,7,30),(10,19,29),(10,11,30),(10,22,27),(10,7,27),(10,25,26),(10,14,29),(10,7,29),(50,31,31)]),
   ([0],1,[(7,22,26),(7,14,28),(27,30,30)]),
   ([1],1,[(7,22,26),(7,14,28),(27,30,30)]),
   ([0,1],1,[(4,28,28)]),
   ([2],1,[(7,22,26),(7,14,28),(27,30,30)]),
   ([0,2],1,[(4,28,28)]),
   ([1,2],1,[(4,28,28)]),
   ([0,1,2],1,[]),
   ([3],1,[(9,22,26),(2,6,6),(11,7,30),(9,11,29),(9,19,29),(16,7,27),(7,13,30),(2,21,27),(2,14,28),(7,25,28),(2,25,26),(5,3,3),(29,15,23),(7,21,30),(9,14,27),(11,7,29),(2,22,28),(2,13,27),(6,30,30),(49,31,31)]),
   ([0,3],1,[(4,19,30),(2,14,27),(8,7,27),(4,19,22),(6,15,23),(12,11,30),(18,15,15),(4,19,26),(4,14,23),(2,22,26),(22,23,23),(22,27,27),(8,15,28),(10,7,30),(52,31,31)]),
   ([1,3],1,[(5,22,26),(1,26,28),(1,22,28),(6,14,28),(26,30,30)]),
   ([0,1,3],2,[(3,21,28),(15,13,21),(3,13,28),(58,29,29)]),
   ([2,3],1,[(5,22,26),(1,26,28),(1,22,28),(6,14,28),(26,30,30)]),
   ([0,2,3],2,[(3,21,28),(15,13,21),(3,13,28),(58,29,29)]),
   ([1,2,3],1,[(3,28,28)]),
   ([0,1,2,3],1,[(6,25,25)]),
   ([4],1,[(9,22,26),(2,6,6),(11,7,30),(9,11,29),(9,19,29),(16,7,27),(7,13,30),(2,21,27),(2,14,28),(7,25,28),(2,25,26),(5,3,3),(29,15,23),(7,21,30),(9,14,27),(11,7,29),(2,22,28),(2,13,27),(6,30,30),(49,31,31)]),
   ([0,4],1,[(5,22,26),(1,26,28),(1,22,28),(6,14,28),(26,30,30)]),
   ([1,4],1,[(4,19,30),(2,14,27),(8,7,27),(4,19,22),(6,15,23),(12,11,30),(18,15,15),(4,19,26),(4,14,23),(2,22,26),(22,23,23),(22,27,27),(8,15,28),(10,7,30),(52,31,31)]),
   ([0,1,4],2,[(3,22,28),(15,14,22),(3,14,28),(58,30,30)]),
   ([2,4],1,[(5,22,26),(1,26,28),(1,22,28),(6,14,28),(26,30,30)]),
   ([0,2,4],1,[(3,28,28)]),
   ([1,2,4],2,[(3,21,28),(15,13,21),(3,13,28),(58,29,29)]),
   ([0,1,2,4],1,[(6,26,26)]),
   ([3,4],1,[(4,19,30),(2,21,25),(6,7,30),(4,21,27),(4,15,15),(20,15,23),(8,23,28),(10,7,29),(2,14,27),(8,29,29),(4,15,22),(4,25,28),(4,19,29),(4,25,26),(4,21,21),(8,14,29),(6,22,26),(8,11,30),(12,30,30),(10,13,27),(12,7,27),(48,31,31)]),
   ([0,3,4],1,[(1,19,30),(7,7,27),(5,19,22),(7,15,23),(13,11,30),(17,15,15),(7,19,26),(5,14,23),(19,23,23),(1,6,6),(26,27,27),(7,15,28),(11,7,30),(51,31,31)]),
   ([1,3,4],1,[(1,21,30),(7,7,29),(5,21,22),(7,15,23),(13,13,30),(17,15,15),(7,21,28),(5,14,23),(19,23,23),(7,15,26),(1,6,6),(26,29,29),(11,7,30),(51,31,31)]),
   ([0,1,3,4],1,[(8,14,29),(10,15,21),(12,15,15),(2,15,28),(10,15,26),(20,30,30),(20,29,29),(8,13,30),(54,31,31)]),
   ([2,3,4],1,[(5,22,26),(2,26,28),(5,14,28),(25,30,30)]),
   ([0,2,3,4],1,[(2,21,28),(8,13,21),(28,29,29)]),
   ([1,2,3,4],1,[(2,25,28),(8,13,25),(28,29,29)]),
   ([0,1,2,3,4],1,[(5,25,26),(31,27,27)]),
   ([5],1,[(9,22,26),(2,6,6),(11,7,30),(9,11,29),(9,19,29),(16,7,27),(7,13,30),(2,21,27),(2,14,28),(7,25,28),(2,25,26),(5,3,3),(29,15,23),(7,21,30),(9,14,27),(11,7,29),(2,22,28),(2,13,27),(6,30,30),(49,31,31)]),
   ([0,5],1,[(5,22,26),(1,26,28),(1,22,28),(6,14,28),(26,30,30)]),
   ([1,5],1,[(5,22,26),(1,26,28),(1,22,28),(6,14,28),(26,30,30)]),
   ([0,1,5],1,[(3,28,28)]),
   ([2,5],1,[(4,19,30),(2,14,27),(8,7,27),(4,19,22),(6,15,23),(12,11,30),(18,15,15),(4,19,26),(4,14,23),(2,22,26),(22,23,23),(22,27,27),(8,15,28),(10,7,30),(52,31,31)]),
   ([0,2,5],2,[(3,22,28),(15,14,22),(3,14,28),(58,30,30)]),
   ([1,2,5],2,[(3,22,28),(15,14,22),(3,14,28),(58,30,30)]),
   ([0,1,2,5],1,[(6,28,28)]),
   ([3,5],1,[(4,19,30),(2,21,25),(6,7,30),(4,21,27),(4,15,15),(20,15,23),(8,23,28),(10,7,29),(2,14,27),(8,29,29),(4,15,22),(4,25,28),(4,19,29),(4,25,26),(4,21,21),(8,14,29),(6,22,26),(8,11,30),(12,30,30),(10,13,27),(12,7,27),(48,31,31)]),
   ([0,3,5],1,[(1,19,30),(7,7,27),(5,19,22),(7,15,23),(13,11,30),(17,15,15),(7,19,26),(5,14,23),(19,23,23),(1,6,6),(26,27,27),(7,15,28),(11,7,30),(51,31,31)]),
   ([1,3,5],1,[(5,22,26),(2,26,28),(5,14,28),(25,30,30)]),
   ([0,1,3,5],1,[(2,21,28),(8,13,21),(28,29,29)]),
   ([2,3,5],1,[(1,21,30),(7,7,29),(5,21,22),(7,15,23),(13,13,30),(17,15,15),(7,21,28),(5,14,23),(19,23,23),(7,15,26),(1,6,6),(26,29,29),(11,7,30),(51,31,31)]),
   ([0,2,3,5],1,[(8,14,29),(10,15,21),(12,15,15),(2,15,28),(10,15,26),(20,30,30),(20,29,29),(8,13,30),(54,31,31)]),
   ([1,2,3,5],1,[(2,26,28),(8,14,26),(28,30,30)]),
   ([0,1,2,3,5],1,[(5,25,28),(31,29,29)]),
   ([4,5],1,[(4,19,30),(2,21,25),(6,7,30),(4,21,27),(4,15,15),(20,15,23),(8,23,28),(10,7,29),(2,14,27),(8,29,29),(4,15,22),(4,25,28),(4,19,29),(4,25,26),(4,21,21),(8,14,29),(6,22,26),(8,11,30),(12,30,30),(10,13,27),(12,7,27),(48,31,31)]),
   ([0,4,5],1,[(5,22,26),(2,26,28),(5,14,28),(25,30,30)]),
   ([1,4,5],1,[(1,19,30),(7,7,27),(5,19,22),(7,15,23),(13,11,30),(17,15,15),(7,19,26),(5,14,23),(19,23,23),(1,6,6),(26,27,27),(7,15,28),(11,7,30),(51,31,31)]),
   ([0,1,4,5],1,[(2,22,28),(8,14,22),(28,30,30)]),
   ([2,4,5],1,[(1,21,30),(7,7,29),(5,21,22),(7,15,23),(13,13,30),(17,15,15),(7,21,28),(5,14,23),(19,23,23),(7,15,26),(1,6,6),(26,29,29),(11,7,30),(51,31,31)]),
   ([0,2,4,5],1,[(2,26,28),(8,14,26),(28,30,30)]),
   ([1,2,4,5],1,[(8,14,29),(10,15,21),(12,15,15),(2,15,28),(10,15,26),(20,30,30),(20,29,29),(8,13,30),(54,31,31)]),
   ([0,1,2,4,5],1,[(5,26,28),(31,30,30)]),
   ([3,4,5],1,[(1,7,14),(11,7,27),(17,15,23),(4,19,30),(1,19,22),(1,13,23),(9,23,28),(1,11,29),(11,29,29),(10,7,29),(7,14,29),(8,11,30),(7,25,26),(8,15,22),(5,21,27),(15,30,30),(4,21,25),(4,27,27),(8,13,27),(4,19,26),(2,15,28),(2,7,30),(1,14,27),(47,31,31)]),
   ([0,3,4,5],1,[(2,14,27),(12,11,30),(6,19,22),(2,14,23),(6,19,26),(18,15,15),(4,15,23),(4,7,27),(2,15,19),(26,23,23),(26,27,27),(6,15,28),(12,7,30),(50,31,31)]),
   ([1,3,4,5],1,[(2,14,29),(12,13,30),(6,21,22),(2,14,23),(6,21,28),(18,15,15),(4,15,23),(4,7,29),(2,15,21),(26,23,23),(6,15,26),(26,29,29),(12,7,30),(50,31,31)]),
   ([0,1,3,4,5],1,[(17,15,15),(1,14,28),(1,14,14),(9,15,21),(18,30,30),(9,15,26),(7,14,29),(20,29,29),(9,13,30),(53,31,31)]),
   ([2,3,4,5],1,[(2,14,29),(12,13,30),(6,25,26),(2,14,27),(6,25,28),(18,15,15),(6,15,22),(4,15,27),(4,11,29),(2,15,25),(26,27,27),(26,29,29),(12,11,30),(50,31,31)]),
   ([0,2,3,4,5],1,[(8,23,26),(1,22,28),(7,22,29),(9,21,30),(27,23,23),(1,30,30),(1,22,26),(20,29,29),(17,13,30),(53,31,31)]),
   ([1,2,3,4,5],1,[(9,22,27),(7,25,30),(19,29,29),(1,25,26),(1,25,28),(11,30,30),(8,26,29),(26,27,27),(9,13,30),(53,31,31)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cert_all_distinct : tableOK p_all_distinct z_all_distinct = true := by decide +kernel

def p_pair_and_other : Scheme :=
  ⟨[6,6,7,6],9,3,[(0,1),(1,0),(2,3)],[],[]⟩
def z_pair_and_other : List (List ℕ × Certificate) :=
  [([],1,[(9,6,6),(27,15,23),(9,13,27),(9,21,28),(18,7,30),(9,19,29),(9,11,30),(9,22,27),(9,7,27),(9,25,26),(9,14,29),(9,7,29),(45,31,31)]),
   ([0],1,[(6,22,26),(6,22,28),(6,14,26),(6,14,28),(30,30,30)]),
   ([1],1,[(6,22,26),(6,22,28),(6,14,26),(6,14,28),(30,30,30)]),
   ([0,1],1,[(6,15,23),(3,11,23),(3,15,19),(3,23,28),(9,15,15),(6,24,24),(9,27,28),(9,23,23),(3,27,27),(9,7,27),(3,15,28),(39,31,31)]),
   ([2],1,[(7,22,26),(4,22,28),(4,14,26),(7,14,28),(29,30,30)]),
   ([0,2],1,[(14,28,28)]),
   ([1,2],1,[(14,28,28)]),
   ([0,1,2],1,[(5,11,19),(23,27,27)]),
   ([3],1,[(12,7,29),(6,7,30),(6,21,27),(6,22,26),(6,22,28),(6,11,29),(6,13,27),(6,25,30),(18,30,30),(12,7,27),(24,15,23),(6,19,29),(6,14,26),(6,14,28),(42,31,31)]),
   ([0,3],1,[(3,22,28),(6,28,28),(3,26,28),(3,14,22),(3,22,26),(3,14,26),(3,14,28),(27,30,30)]),
   ([1,3],1,[(3,22,28),(6,28,28),(3,26,28),(3,14,22),(3,22,26),(3,14,26),(3,14,28),(27,30,30)]),
   ([0,1,3],1,[(6,15,23),(6,7,19),(6,23,28),(6,15,15),(6,11,23),(24,27,27),(6,15,28),(36,31,31)]),
   ([2,3],1,[(2,22,26),(2,22,27),(2,15,27),(2,28,28),(10,7,30),(4,22,28),(20,15,23),(6,11,30),(4,26,28),(2,23,26),(4,19,30),(6,30,30),(14,7,27),(4,14,28),(4,14,27),(40,31,31)]),
   ([0,2,3],2,[(11,22,28),(3,14,22),(11,14,28),(50,30,30)]),
   ([1,2,3],2,[(11,22,28),(3,14,22),(11,14,28),(50,30,30)]),
   ([0,1,2,3],1,[(6,15,19),(2,27,28),(2,15,15),(2,11,19),(18,27,27),(8,15,28),(34,31,31)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cert_pair_and_other : tableOK p_pair_and_other z_pair_and_other = true := by decide +kernel

def p_tail : Scheme :=
  ⟨[1,1,2],2,3,[(0,1),(1,0),(2,0)],[],[]⟩
def z_tail : List (List ℕ × Certificate) :=
  [([],1,[(2,6,6),(6,15,23),(2,13,27),(2,21,28),(4,7,30),(2,19,29),(2,11,30),(2,22,27),(2,7,27),(2,25,26),(2,14,29),(2,7,29),(10,31,31)]),
   ([0],1,[(1,22,26),(1,22,28),(1,26,28),(1,14,22),(1,14,26),(1,14,28),(7,30,30)]),
   ([1],1,[(1,22,26),(1,22,28),(1,26,28),(1,14,22),(1,14,26),(1,14,28),(7,30,30)]),
   ([0,1],1,[(4,28,28),(4,15,23),(4,7,27),(8,31,31)]),
   ([2],1,[(2,22,26),(2,14,28),(6,30,30)]),
   ([0,2],1,[(3,28,28)]),
   ([1,2],1,[(3,28,28)]),
   ([0,1,2],1,[(4,15,23),(4,7,27),(8,31,31)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cert_tail : tableOK p_tail z_tail = true := by decide +kernel

def p_two_same_absent : Scheme :=
  ⟨[78,59,59,42,42],46,3,[(0,3),(1,3),(2,4)],[],[[0,3]]⟩
def z_two_same_absent : List (List ℕ × Certificate) :=
  [([],1,[(46,6,6),(138,15,23),(46,13,27),(46,21,28),(92,7,30),(46,19,29),(46,11,30),(46,22,27),(46,7,27),(46,25,26),(46,14,29),(46,7,29),(230,31,31)]),
   ([0],1,[(14,22,26),(14,14,28),(106,30,30)]),
   ([1],1,[(33,22,26),(33,14,28),(125,30,30)]),
   ([0,1],1,[(1,28,28)]),
   ([2],1,[(33,22,26),(33,14,28),(125,30,30)]),
   ([0,2],1,[(1,28,28)]),
   ([1,2],1,[(20,28,28)]),
   ([0,1,2],1,[]),
   ([3],1,[(42,22,26),(24,30,30),(8,6,6),(34,13,30),(42,11,29),(42,19,29),(76,7,27),(50,7,30),(8,21,27),(8,14,28),(34,25,28),(8,25,26),(26,3,3),(134,15,23),(34,21,30),(42,14,27),(50,7,29),(8,22,28),(8,13,27),(226,31,31)]),
   ([0,3],1,[(18,11,23),(10,15,22),(110,15,23),(18,7,30),(56,11,30),(10,14,23),(46,15,19),(18,23,28),(166,7,27),(28,19,30),(10,23,26),(258,31,31)]),
   ([1,3],1,[(13,19,30),(8,14,27),(37,7,27),(21,19,22),(35,15,23),(55,11,30),(75,15,15),(21,19,26),(21,14,23),(8,22,26),(91,23,23),(11,6,6),(102,27,27),(37,15,28),(53,7,30),(239,31,31)]),
   ([0,1,3],1,[(61,15,21),(67,13,23),(89,15,23),(92,13,30),(6,15,15),(23,15,22),(23,14,23),(153,7,29),(23,7,30),(271,31,31)]),
   ([2,3],1,[(25,22,26),(4,26,28),(4,22,28),(29,14,28),(121,30,30)]),
   ([0,2,3],1,[(61,13,21),(153,29,29)]),
   ([1,2,3],1,[(8,21,28),(34,13,21),(8,13,28),(134,29,29)]),
   ([0,1,2,3],1,[(16,11,11),(48,11,25),(10,11,26),(166,27,27)]),
   ([4],1,[(42,22,26),(24,30,30),(8,6,6),(34,13,30),(42,11,29),(42,19,29),(76,7,27),(50,7,30),(8,21,27),(8,14,28),(34,25,28),(8,25,26),(26,3,3),(134,15,23),(34,21,30),(42,14,27),(50,7,29),(8,22,28),(8,13,27),(226,31,31)]),
   ([0,4],1,[(6,22,26),(4,26,28),(4,22,28),(10,14,28),(102,30,30)]),
   ([1,4],1,[(25,22,26),(4,26,28),(4,22,28),(29,14,28),(121,30,30)]),
   ([0,1,4],1,[]),
   ([2,4],1,[(13,19,30),(8,14,27),(37,7,27),(21,19,22),(35,15,23),(55,11,30),(75,15,15),(21,19,26),(21,14,23),(8,22,26),(91,23,23),(11,6,6),(102,27,27),(37,15,28),(53,7,30),(239,31,31)]),
   ([0,2,4],1,[(23,14,22),(115,30,30)]),
   ([1,2,4],1,[(8,22,28),(34,14,22),(8,14,28),(134,30,30)]),
   ([0,1,2,4],1,[(10,28,28)]),
   ([3,4],1,[(22,19,30),(8,21,25),(24,7,30),(54,30,30),(22,21,27),(16,25,28),(92,15,23),(38,23,28),(52,7,29),(8,14,27),(6,5,5),(22,15,22),(16,15,15),(16,19,29),(22,25,26),(16,21,21),(38,14,29),(24,22,26),(38,11,30),(46,13,27),(54,7,27),(32,29,29),(222,31,31)]),
   ([0,3,4],3,[(62,7,30),(158,19,30),(160,11,23),(18,14,27),(326,15,23),(18,22,27),(76,15,19),(42,15,26),(474,7,27),(42,15,28),(74,11,30),(762,31,31)]),
   ([1,3,4],1,[(1,19,30),(33,7,27),(25,19,22),(39,15,23),(59,11,30),(71,15,15),(33,19,26),(25,14,23),(79,23,23),(15,6,6),(118,27,27),(33,15,28),(57,7,30),(235,31,31)]),
   ([0,1,3,4],1,[(65,15,21),(87,13,23),(77,15,23),(92,13,30),(6,15,15),(27,15,22),(19,14,23),(149,7,29),(19,7,30),(267,31,31)]),
   ([2,3,4],1,[(1,21,30),(33,7,29),(25,21,22),(39,15,23),(59,13,30),(71,15,15),(33,21,28),(25,14,23),(79,23,23),(33,15,26),(15,6,6),(118,29,29),(57,7,30),(235,31,31)]),
   ([0,2,3,4],1,[(54,29,30),(5,12,12),(65,15,21),(55,15,15),(28,15,28),(27,15,26),(19,14,28),(95,29,29),(57,13,30),(267,31,31)]),
   ([1,2,3,4],1,[(8,14,28),(30,14,29),(46,15,21),(60,15,15),(4,15,28),(46,15,26),(92,30,30),(100,29,29),(38,13,30),(248,31,31)]),
   ([0,1,2,3,4],1,[(56,27,29),(100,25,30),(6,26,29),(100,27,27),(6,27,28),(100,11,29),(24,11,30),(280,31,31)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cert_two_same_absent : tableOK p_two_same_absent z_two_same_absent = true := by decide +kernel

def p_two_same_present : Scheme :=
  ⟨[64,64,54,36,39],45,3,[(0,3),(1,3),(2,4)],[[0,3],[1,3]],[]⟩
def z_two_same_present : List (List ℕ × Certificate) :=
  [([],1,[(45,6,6),(135,15,23),(45,13,27),(45,21,28),(90,7,30),(45,19,29),(45,11,30),(45,22,27),(45,7,27),(45,25,26),(45,14,29),(45,7,29),(225,31,31)]),
   ([0],1,[(26,22,26),(26,14,28),(116,30,30)]),
   ([1],1,[(26,22,26),(26,14,28),(116,30,30)]),
   ([0,1],1,[(7,28,28)]),
   ([2],1,[(36,22,26),(36,14,28),(126,30,30)]),
   ([0,2],1,[(17,28,28)]),
   ([1,2],1,[(17,28,28)]),
   ([0,1,2],1,[]),
   ([3],1,[(18,22,26),(18,19,29),(18,19,30),(18,15,26),(18,23,23),(36,22,28),(54,7,29),(54,7,27),(36,13,27),(36,21,27),(18,25,28),(18,25,26),(108,15,23),(18,11,29),(36,14,29),(90,30,30),(18,11,14),(36,7,30),(216,31,31)]),
   ([0,3],1,[(14,15,23),(13,14,27),(55,19,22),(4,14,23),(96,15,15),(38,11,30),(127,23,23),(17,11,26),(132,27,27),(35,15,28),(69,7,30),(235,31,31)]),
   ([1,3],1,[(14,15,23),(13,14,27),(55,19,22),(4,14,23),(96,15,15),(38,11,30),(127,23,23),(17,11,26),(132,27,27),(35,15,28),(69,7,30),(235,31,31)]),
   ([0,1,3],1,[(74,7,7),(36,21,30),(36,14,29),(20,15,28),(144,15,15),(54,29,30),(12,22,28),(20,23,28),(144,23,23),(24,22,29),(12,29,29),(36,13,30),(254,31,31)]),
   ([2,3],1,[(18,22,26),(9,26,28),(9,22,28),(27,14,28),(117,30,30)]),
   ([0,2,3],1,[(38,13,13),(46,21,21),(8,13,28),(136,29,29)]),
   ([1,2,3],1,[(38,13,13),(46,21,21),(8,13,28),(136,29,29)]),
   ([0,1,2,3],1,[(65,11,11),(27,25,26),(155,27,27)]),
   ([4],1,[(39,22,26),(12,14,28),(51,7,30),(39,19,29),(27,13,30),(66,7,27),(12,21,27),(15,3,3),(27,25,28),(12,6,6),(12,25,26),(39,11,29),(129,15,23),(27,21,30),(39,14,27),(51,7,29),(12,22,28),(12,13,27),(36,30,30),(219,31,31)]),
   ([0,4],1,[(14,22,26),(6,26,28),(6,22,28),(20,14,28),(110,30,30)]),
   ([1,4],1,[(14,22,26),(6,26,28),(6,22,28),(20,14,28),(110,30,30)]),
   ([0,1,4],1,[(1,28,28)]),
   ([2,4],1,[(42,7,30),(12,22,26),(42,7,27),(18,19,22),(84,23,23),(48,11,30),(60,15,15),(36,15,23),(18,14,23),(12,14,27),(18,19,26),(18,30,30),(84,27,27),(42,15,28),(12,19,30),(228,31,31)]),
   ([0,2,4],2,[(11,22,28),(47,14,22),(11,14,28),(238,30,30)]),
   ([1,2,4],2,[(11,22,28),(47,14,22),(11,14,28),(238,30,30)]),
   ([0,1,2,4],1,[(10,28,28)]),
   ([3,4],1,[(12,21,25),(6,21,27),(6,22,28),(42,22,26),(30,19,29),(6,11,29),(60,7,27),(48,7,29),(6,14,26),(30,14,29),(24,21,28),(72,30,30),(12,14,27),(42,7,30),(18,29,29),(24,11,30),(30,25,28),(120,15,23),(42,13,27),(210,31,31)]),
   ([0,3,4],1,[(11,15,22),(6,14,27),(5,14,23),(38,11,30),(85,15,15),(61,19,19),(14,15,23),(120,23,23),(23,11,26),(145,27,27),(29,15,28),(63,7,30),(229,31,31)]),
   ([1,3,4],1,[(11,15,22),(6,14,27),(5,14,23),(38,11,30),(85,15,15),(61,19,19),(14,15,23),(120,23,23),(23,11,26),(145,27,27),(29,15,28),(63,7,30),(229,31,31)]),
   ([0,1,3,4],1,[(80,7,7),(42,21,30),(42,22,29),(2,23,28),(120,15,15),(48,29,30),(38,15,28),(168,23,23),(30,14,29),(30,13,30),(248,31,31)]),
   ([2,3,4],1,[(42,15,23),(9,28,28),(30,21,28),(21,21,22),(60,23,23),(51,13,30),(48,15,15),(21,7,29),(21,14,23),(6,15,21),(6,13,23),(33,15,26),(12,6,6),(126,29,29),(60,7,30),(219,31,31)]),
   ([0,2,3,4],1,[(10,21,28),(42,21,30),(82,15,15),(20,14,29),(38,15,26),(28,15,29),(82,29,29),(68,13,30),(238,31,31)]),
   ([1,2,3,4],1,[(10,21,28),(42,21,30),(82,15,15),(20,14,29),(38,15,26),(28,15,29),(82,29,29),(68,13,30),(238,31,31)]),
   ([0,1,2,3,4],1,[(71,11,11),(64,27,29),(21,26,29),(1,27,28),(84,27,27),(44,30,30),(44,29,29),(85,25,30),(257,31,31)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cert_two_same_present : tableOK p_two_same_present z_two_same_present = true := by decide +kernel

def p_all_same_two : Scheme :=
  ⟨[16,16,17,7],10,3,[(0,3),(1,3),(2,3)],[[0,3],[1,3]],[]⟩
def z_all_same_two : List (List ℕ × Certificate) :=
  [([],1,[(10,6,6),(30,15,23),(10,13,27),(10,21,28),(20,7,30),(10,19,29),(10,11,30),(10,22,27),(10,7,27),(10,25,26),(10,14,29),(10,7,29),(50,31,31)]),
   ([0],1,[(4,22,26),(4,14,28),(24,30,30)]),
   ([1],1,[(4,22,26),(4,14,28),(24,30,30)]),
   ([0,1],1,[]),
   ([2],1,[(3,22,26),(3,14,28),(23,30,30)]),
   ([0,2],1,[]),
   ([1,2],1,[]),
   ([0,1,2],1,[]),
   ([3],1,[(7,11,29),(1,15,26),(13,7,29),(6,13,27),(19,30,30),(7,7,30),(1,29,29),(7,21,27),(13,7,27),(1,19,26),(1,14,27),(1,13,14),(26,15,23),(7,25,30),(1,23,23),(5,14,26),(6,19,29),(6,14,28),(7,22,28),(6,22,26),(47,31,31)]),
   ([0,3],1,[(1,11,14),(2,11,11),(9,11,30),(26,15,15),(13,19,19),(1,7,22),(33,23,23),(1,11,26),(33,27,27),(7,15,28),(12,7,30),(53,31,31)]),
   ([1,3],1,[(1,11,14),(2,11,11),(9,11,30),(26,15,15),(13,19,19),(1,7,22),(33,23,23),(1,11,26),(33,27,27),(7,15,28),(12,7,30),(53,31,31)]),
   ([0,1,3],1,[(19,7,7),(9,21,30),(7,22,29),(2,23,29),(28,15,15),(7,14,29),(11,15,29),(37,23,23),(18,13,30),(59,31,31)]),
   ([2,3],1,[(6,11,19),(2,11,11),(6,11,30),(28,15,15),(8,19,19),(34,23,23),(34,27,27),(6,15,28),(14,7,30),(54,31,31)]),
   ([0,2,3],1,[(12,15,29),(8,7,7),(6,21,22),(18,13,30),(28,15,15),(8,14,29),(2,7,22),(40,23,23),(6,29,29),(10,7,30),(60,31,31)]),
   ([1,2,3],1,[(12,15,29),(8,7,7),(6,21,22),(18,13,30),(28,15,15),(8,14,29),(2,7,22),(40,23,23),(6,29,29),(10,7,30),(60,31,31)]),
   ([0,1,2,3],1,[(12,11,11),(32,25,30),(12,13,14),(44,15,15),(2,14,29),(2,15,28),(32,27,29),(2,13,30),(66,31,31)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cert_all_same_two : tableOK p_all_same_two z_all_same_two = true := by decide +kernel

def p_all_same_one : Scheme :=
  ⟨[96,159,159,82],100,3,[(0,3),(1,3),(2,3)],[[0,3]],[[1,3],[2,3]]⟩
def z_all_same_one : List (List ℕ × Certificate) :=
  [([],1,[(100,6,6),(300,15,23),(100,13,27),(100,21,28),(200,7,30),(100,19,29),(100,11,30),(100,22,27),(100,7,27),(100,25,26),(100,14,29),(100,7,29),(500,31,31)]),
   ([0],1,[(96,22,26),(8,22,28),(8,14,26),(96,14,28),(304,30,30)]),
   ([1],1,[(41,22,26),(41,14,28),(241,30,30)]),
   ([0,1],1,[(45,28,28)]),
   ([2],1,[(41,22,26),(41,14,28),(241,30,30)]),
   ([0,2],1,[(45,28,28)]),
   ([1,2],1,[]),
   ([0,1,2],1,[]),
   ([3],1,[(82,22,26),(36,13,27),(36,14,28),(82,19,29),(82,14,27),(128,7,27),(144,30,30),(36,21,27),(36,7,7),(46,25,28),(36,25,26),(10,3,3),(282,15,23),(46,21,30),(46,13,30),(118,7,29),(82,7,30),(36,22,28),(82,11,29),(482,31,31)]),
   ([0,3],1,[(28,19,26),(22,14,26),(50,19,22),(78,11,30),(44,23,28),(14,14,27),(200,15,15),(14,6,6),(36,22,26),(50,14,23),(184,23,23),(130,30,30),(264,27,27),(78,15,28),(78,7,30),(478,31,31)]),
   ([1,3],3,[(341,19,30),(695,15,23),(190,11,23),(69,15,22),(95,7,30),(82,15,19),(69,14,23),(233,11,30),(1023,7,27),(177,15,28),(69,23,26),(1623,31,31)]),
   ([0,1,3],1,[(208,15,23),(129,14,23),(121,15,22),(8,15,28),(5,22,29),(19,21,22),(16,14,29),(19,13,28),(198,29,29),(345,7,30),(537,31,31)]),
   ([2,3],3,[(341,19,30),(695,15,23),(190,11,23),(69,15,22),(95,7,30),(82,15,19),(69,14,23),(233,11,30),(1023,7,27),(177,15,28),(69,23,26),(1623,31,31)]),
   ([0,2,3],1,[(208,15,23),(129,14,23),(121,15,22),(8,15,28),(5,22,29),(19,21,22),(16,14,29),(19,13,28),(198,29,29),(345,7,30),(537,31,31)]),
   ([1,2,3],3,[(190,13,23),(56,21,30),(108,29,30),(246,14,23),(246,15,22),(764,15,23),(190,15,21),(56,13,30),(738,7,29),(626,7,30),(1800,31,31)]),
   ([0,1,2,3],1,[(24,25,30),(86,15,28),(88,13,30),(204,14,29),(10,15,29),(86,15,26),(214,15,27),(64,27,29),(292,11,30),(596,31,31)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cert_all_same_one : tableOK p_all_same_one z_all_same_one = true := by decide +kernel

def p_all_same_triple : Scheme :=
  ⟨[7,7,10,4],6,3,[(0,3),(1,3),(2,3)],[[0,1,3]],[[0,2,3],[1,2,3]]⟩
def z_all_same_triple : List (List ℕ × Certificate) :=
  [([],1,[(6,6,6),(18,15,23),(6,13,27),(6,21,28),(12,7,30),(6,19,29),(6,11,30),(6,22,27),(6,7,27),(6,25,26),(6,14,29),(6,7,29),(30,31,31)]),
   ([0],1,[(5,22,26),(5,14,28),(17,30,30)]),
   ([1],1,[(5,22,26),(5,14,28),(17,30,30)]),
   ([0,1],1,[(4,28,28)]),
   ([2],1,[(2,22,26),(2,14,28),(14,30,30)]),
   ([0,2],1,[(1,28,28)]),
   ([1,2],1,[(1,28,28)]),
   ([0,1,2],1,[]),
   ([3],1,[(8,7,29),(4,7,30),(4,21,27),(4,22,26),(4,22,28),(4,11,29),(4,13,27),(4,25,30),(12,30,30),(8,7,27),(16,15,23),(4,19,29),(4,14,26),(4,14,28),(28,31,31)]),
   ([0,3],1,[(8,7,27),(6,11,30),(2,19,22),(1,22,27),(5,23,28),(3,14,27),(2,15,15),(1,15,27),(3,19,26),(1,3,3),(12,15,23),(9,7,30),(2,15,28),(4,27,27),(29,31,31)]),
   ([1,3],1,[(8,7,27),(6,11,30),(2,19,22),(1,22,27),(5,23,28),(3,14,27),(2,15,15),(1,15,27),(3,19,26),(1,3,3),(12,15,23),(9,7,30),(2,15,28),(4,27,27),(29,31,31)]),
   ([0,1,3],1,[(8,13,23),(8,14,23),(4,22,29),(4,15,30),(2,23,23),(4,21,30),(12,15,29),(2,15,28),(8,13,30),(30,31,31)]),
   ([2,3],1,[(4,11,19),(4,11,30),(16,15,15),(4,19,19),(20,23,23),(20,27,27),(4,15,28),(8,7,30),(32,31,31)]),
   ([0,2,3],1,[(21,15,23),(7,29,30),(1,14,22),(5,21,30),(6,14,28),(6,22,29),(7,13,30),(33,31,31)]),
   ([1,2,3],1,[(21,15,23),(7,29,30),(1,14,22),(5,21,30),(6,14,28),(6,22,29),(7,13,30),(33,31,31)]),
   ([0,1,2,3],1,[(6,27,28),(8,27,29),(8,25,30),(12,15,29),(12,15,30),(34,31,31)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cert_all_same_triple : tableOK p_all_same_triple z_all_same_triple = true := by decide +kernel

def p_all_same_none : Scheme :=
  ⟨[49,49,49,30],33,3,[(0,3),(1,3),(2,3)],[],[[0,1,3],[0,2,3],[1,2,3]]⟩
def z_all_same_none : List (List ℕ × Certificate) :=
  [([],1,[(33,6,6),(99,15,23),(33,13,27),(33,21,28),(66,7,30),(33,19,29),(33,11,30),(33,22,27),(33,7,27),(33,25,26),(33,14,29),(33,7,29),(165,31,31)]),
   ([0],1,[(17,22,26),(17,14,28),(83,30,30)]),
   ([1],1,[(17,22,26),(17,14,28),(83,30,30)]),
   ([0,1],1,[(1,28,28)]),
   ([2],1,[(17,22,26),(17,14,28),(83,30,30)]),
   ([0,2],1,[(1,28,28)]),
   ([1,2],1,[(1,28,28)]),
   ([0,1,2],1,[]),
   ([3],1,[(30,22,26),(6,6,6),(36,7,30),(30,11,29),(30,19,29),(54,7,27),(24,13,30),(6,21,27),(6,14,28),(24,25,28),(6,25,26),(18,3,3),(96,15,23),(24,21,30),(30,14,27),(36,7,29),(6,22,28),(6,13,27),(18,30,30),(162,31,31)]),
   ([0,3],1,[(14,19,26),(8,15,19),(46,11,30),(24,19,22),(14,14,23),(84,15,15),(12,7,27),(98,23,23),(100,27,27),(20,15,28),(34,7,30),(178,31,31)]),
   ([1,3],1,[(14,19,26),(8,15,19),(46,11,30),(24,19,22),(14,14,23),(84,15,15),(12,7,27),(98,23,23),(100,27,27),(20,15,28),(34,7,30),(178,31,31)]),
   ([0,1,3],1,[(120,15,23),(54,29,30),(12,22,29),(18,21,28),(30,14,29),(18,22,28),(8,23,28),(8,15,28),(12,21,30),(30,13,30),(194,31,31)]),
   ([2,3],1,[(14,19,26),(8,15,19),(46,11,30),(24,19,22),(14,14,23),(84,15,15),(12,7,27),(98,23,23),(100,27,27),(20,15,28),(34,7,30),(178,31,31)]),
   ([0,2,3],1,[(120,15,23),(54,29,30),(12,22,29),(18,21,28),(30,14,29),(18,22,28),(8,23,28),(8,15,28),(12,21,30),(30,13,30),(194,31,31)]),
   ([1,2,3],1,[(120,15,23),(54,29,30),(12,22,29),(18,21,28),(30,14,29),(18,22,28),(8,23,28),(8,15,28),(12,21,30),(30,13,30),(194,31,31)]),
   ([0,1,2,3],1,[(14,27,28),(32,15,30),(42,27,29),(24,30,30),(56,15,27),(56,25,30),(56,15,29),(14,26,29),(210,31,31)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cert_all_same_none : tableOK p_all_same_none z_all_same_none = true := by decide +kernel

theorem scheme_all_distinct (D : Finset (Finset α)) (U : Finset α)
    (bot : ∅ ∈ D) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (a b c d e f : α) (hnd : [a,b,c,d,e,f].Nodup)
    (hs : ∀ i ∈ U, i ∉ [a,b,c] → {i} ∈ D)
    (fa : ∀ X ∈ D, a ∈ X → d ∈ X)
    (fb : ∀ X ∈ D, b ∈ X → e ∈ X)
    (fc : ∀ X ∈ D, c ∈ X → f ∈ X)
    : HasScores D U := by
  refine generic p_all_distinct z_all_distinct cert_all_distinct (by decide +kernel)
    D U bot meet [a,b,c,d,e,f] hnd rfl hs ?_ ?_ ?_
  · intro ij hij
    simp only [p_all_distinct,List.mem_cons,List.not_mem_nil,or_false] at hij
    rcases hij with rfl | rfl | rfl
    · exact ⟨a,d,rfl,rfl,fa⟩
    · exact ⟨b,e,rfl,rfl,fb⟩
    · exact ⟨c,f,rfl,rfl,fc⟩
  · simp [p_all_distinct]
  · simp [p_all_distinct]

theorem scheme_pair_and_other (D : Finset (Finset α)) (U : Finset α)
    (bot : ∅ ∈ D) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (a b c d : α) (hnd : [a,b,c,d].Nodup)
    (hs : ∀ i ∈ U, i ∉ [a,b,c] → {i} ∈ D)
    (fa : ∀ X ∈ D, a ∈ X → b ∈ X)
    (fb : ∀ X ∈ D, b ∈ X → a ∈ X)
    (fc : ∀ X ∈ D, c ∈ X → d ∈ X)
    : HasScores D U := by
  refine generic p_pair_and_other z_pair_and_other cert_pair_and_other (by decide +kernel)
    D U bot meet [a,b,c,d] hnd rfl hs ?_ ?_ ?_
  · intro ij hij
    simp only [p_pair_and_other,List.mem_cons,List.not_mem_nil,or_false] at hij
    rcases hij with rfl | rfl | rfl
    · exact ⟨a,b,rfl,rfl,fa⟩
    · exact ⟨b,a,rfl,rfl,fb⟩
    · exact ⟨c,d,rfl,rfl,fc⟩
  · simp [p_pair_and_other]
  · simp [p_pair_and_other]

theorem scheme_tail (D : Finset (Finset α)) (U : Finset α)
    (bot : ∅ ∈ D) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (a b c : α) (hnd : [a,b,c].Nodup)
    (hs : ∀ i ∈ U, i ∉ [a,b,c] → {i} ∈ D)
    (fa : ∀ X ∈ D, a ∈ X → b ∈ X)
    (fb : ∀ X ∈ D, b ∈ X → a ∈ X)
    (fc : ∀ X ∈ D, c ∈ X → a ∈ X)
    : HasScores D U := by
  refine generic p_tail z_tail cert_tail (by decide +kernel)
    D U bot meet [a,b,c] hnd rfl hs ?_ ?_ ?_
  · intro ij hij
    simp only [p_tail,List.mem_cons,List.not_mem_nil,or_false] at hij
    rcases hij with rfl | rfl | rfl
    · exact ⟨a,b,rfl,rfl,fa⟩
    · exact ⟨b,a,rfl,rfl,fb⟩
    · exact ⟨c,a,rfl,rfl,fc⟩
  · simp [p_tail]
  · simp [p_tail]

theorem scheme_two_same_absent (D : Finset (Finset α)) (U : Finset α)
    (bot : ∅ ∈ D) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (a b c d e : α) (hnd : [a,b,c,d,e].Nodup)
    (hs : ∀ i ∈ U, i ∉ [a,b,c] → {i} ∈ D)
    (fa : ∀ X ∈ D, a ∈ X → d ∈ X)
    (fb : ∀ X ∈ D, b ∈ X → d ∈ X)
    (fc : ∀ X ∈ D, c ∈ X → e ∈ X)
    (had : {a,d} ∉ D)
    : HasScores D U := by
  refine generic p_two_same_absent z_two_same_absent cert_two_same_absent (by decide +kernel)
    D U bot meet [a,b,c,d,e] hnd rfl hs ?_ ?_ ?_
  · intro ij hij
    simp only [p_two_same_absent,List.mem_cons,List.not_mem_nil,or_false] at hij
    rcases hij with rfl | rfl | rfl
    · exact ⟨a,d,rfl,rfl,fa⟩
    · exact ⟨b,d,rfl,rfl,fb⟩
    · exact ⟨c,e,rfl,rfl,fc⟩
  · simp [p_two_same_absent]
  · intro l hl
    simp only [p_two_same_absent,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl
    · simpa [actual,List.filterMap] using had

theorem scheme_two_same_present (D : Finset (Finset α)) (U : Finset α)
    (bot : ∅ ∈ D) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (a b c d e : α) (hnd : [a,b,c,d,e].Nodup)
    (hs : ∀ i ∈ U, i ∉ [a,b,c] → {i} ∈ D)
    (fa : ∀ X ∈ D, a ∈ X → d ∈ X)
    (fb : ∀ X ∈ D, b ∈ X → d ∈ X)
    (fc : ∀ X ∈ D, c ∈ X → e ∈ X)
    (had : {a,d} ∈ D)
    (hbd : {b,d} ∈ D)
    : HasScores D U := by
  refine generic p_two_same_present z_two_same_present cert_two_same_present (by decide +kernel)
    D U bot meet [a,b,c,d,e] hnd rfl hs ?_ ?_ ?_
  · intro ij hij
    simp only [p_two_same_present,List.mem_cons,List.not_mem_nil,or_false] at hij
    rcases hij with rfl | rfl | rfl
    · exact ⟨a,d,rfl,rfl,fa⟩
    · exact ⟨b,d,rfl,rfl,fb⟩
    · exact ⟨c,e,rfl,rfl,fc⟩
  · intro l hl
    simp only [p_two_same_present,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · simpa [actual,List.filterMap] using had
    · simpa [actual,List.filterMap] using hbd
  · simp [p_two_same_present]

theorem scheme_all_same_two (D : Finset (Finset α)) (U : Finset α)
    (bot : ∅ ∈ D) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (a b c d : α) (hnd : [a,b,c,d].Nodup)
    (hs : ∀ i ∈ U, i ∉ [a,b,c] → {i} ∈ D)
    (fa : ∀ X ∈ D, a ∈ X → d ∈ X)
    (fb : ∀ X ∈ D, b ∈ X → d ∈ X)
    (fc : ∀ X ∈ D, c ∈ X → d ∈ X)
    (had : {a,d} ∈ D)
    (hbd : {b,d} ∈ D)
    : HasScores D U := by
  refine generic p_all_same_two z_all_same_two cert_all_same_two (by decide +kernel)
    D U bot meet [a,b,c,d] hnd rfl hs ?_ ?_ ?_
  · intro ij hij
    simp only [p_all_same_two,List.mem_cons,List.not_mem_nil,or_false] at hij
    rcases hij with rfl | rfl | rfl
    · exact ⟨a,d,rfl,rfl,fa⟩
    · exact ⟨b,d,rfl,rfl,fb⟩
    · exact ⟨c,d,rfl,rfl,fc⟩
  · intro l hl
    simp only [p_all_same_two,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · simpa [actual,List.filterMap] using had
    · simpa [actual,List.filterMap] using hbd
  · simp [p_all_same_two]

theorem scheme_all_same_one (D : Finset (Finset α)) (U : Finset α)
    (bot : ∅ ∈ D) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (a b c d : α) (hnd : [a,b,c,d].Nodup)
    (hs : ∀ i ∈ U, i ∉ [a,b,c] → {i} ∈ D)
    (fa : ∀ X ∈ D, a ∈ X → d ∈ X)
    (fb : ∀ X ∈ D, b ∈ X → d ∈ X)
    (fc : ∀ X ∈ D, c ∈ X → d ∈ X)
    (had : {a,d} ∈ D)
    (hbd : {b,d} ∉ D)
    (hcd : {c,d} ∉ D)
    : HasScores D U := by
  refine generic p_all_same_one z_all_same_one cert_all_same_one (by decide +kernel)
    D U bot meet [a,b,c,d] hnd rfl hs ?_ ?_ ?_
  · intro ij hij
    simp only [p_all_same_one,List.mem_cons,List.not_mem_nil,or_false] at hij
    rcases hij with rfl | rfl | rfl
    · exact ⟨a,d,rfl,rfl,fa⟩
    · exact ⟨b,d,rfl,rfl,fb⟩
    · exact ⟨c,d,rfl,rfl,fc⟩
  · intro l hl
    simp only [p_all_same_one,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl
    · simpa [actual,List.filterMap] using had
  · intro l hl
    simp only [p_all_same_one,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · simpa [actual,List.filterMap] using hbd
    · simpa [actual,List.filterMap] using hcd

theorem scheme_all_same_triple (D : Finset (Finset α)) (U : Finset α)
    (bot : ∅ ∈ D) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (a b c d : α) (hnd : [a,b,c,d].Nodup)
    (hs : ∀ i ∈ U, i ∉ [a,b,c] → {i} ∈ D)
    (fa : ∀ X ∈ D, a ∈ X → d ∈ X)
    (fb : ∀ X ∈ D, b ∈ X → d ∈ X)
    (fc : ∀ X ∈ D, c ∈ X → d ∈ X)
    (habd : {a,b,d} ∈ D)
    (hacd : {a,c,d} ∉ D)
    (hbcd : {b,c,d} ∉ D)
    : HasScores D U := by
  refine generic p_all_same_triple z_all_same_triple cert_all_same_triple (by decide +kernel)
    D U bot meet [a,b,c,d] hnd rfl hs ?_ ?_ ?_
  · intro ij hij
    simp only [p_all_same_triple,List.mem_cons,List.not_mem_nil,or_false] at hij
    rcases hij with rfl | rfl | rfl
    · exact ⟨a,d,rfl,rfl,fa⟩
    · exact ⟨b,d,rfl,rfl,fb⟩
    · exact ⟨c,d,rfl,rfl,fc⟩
  · intro l hl
    simp only [p_all_same_triple,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl
    · simpa [actual,List.filterMap] using habd
  · intro l hl
    simp only [p_all_same_triple,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · simpa [actual,List.filterMap] using hacd
    · simpa [actual,List.filterMap] using hbcd

theorem scheme_all_same_none (D : Finset (Finset α)) (U : Finset α)
    (bot : ∅ ∈ D) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (a b c d : α) (hnd : [a,b,c,d].Nodup)
    (hs : ∀ i ∈ U, i ∉ [a,b,c] → {i} ∈ D)
    (fa : ∀ X ∈ D, a ∈ X → d ∈ X)
    (fb : ∀ X ∈ D, b ∈ X → d ∈ X)
    (fc : ∀ X ∈ D, c ∈ X → d ∈ X)
    (habd : {a,b,d} ∉ D)
    (hacd : {a,c,d} ∉ D)
    (hbcd : {b,c,d} ∉ D)
    : HasScores D U := by
  refine generic p_all_same_none z_all_same_none cert_all_same_none (by decide +kernel)
    D U bot meet [a,b,c,d] hnd rfl hs ?_ ?_ ?_
  · intro ij hij
    simp only [p_all_same_none,List.mem_cons,List.not_mem_nil,or_false] at hij
    rcases hij with rfl | rfl | rfl
    · exact ⟨a,d,rfl,rfl,fa⟩
    · exact ⟨b,d,rfl,rfl,fb⟩
    · exact ⟨c,d,rfl,rfl,fc⟩
  · simp [p_all_same_none]
  · intro l hl
    simp only [p_all_same_none,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl
    · simpa [actual,List.filterMap] using habd
    · simpa [actual,List.filterMap] using hacd
    · simpa [actual,List.filterMap] using hbcd

end OMA.FiveThree

namespace OMA.FiveThree
open Finset
variable {α : Type}
variable {D : Finset (Finset α)} {U : Finset α}
variable {a b c d e f : α}

/- Three exceptional elements, ordered so that we may exchange their
roles when choosing a row of the table. -/
structure Triple (D : Finset (Finset α)) (U : Finset α) (a b c : α) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  exactly : ∀ i, i ∈ U ∧ {i} ∉ D ↔ i = a ∨ i = b ∨ i = c

lemma Triple.flip (t : Triple D U a b c) : Triple D U b a c := by
  refine ⟨t.ab.symm,t.bc,t.ac,fun i => ?_⟩
  rw [t.exactly,or_left_comm]

lemma Triple.swap (t : Triple D U a b c) : Triple D U a c b := by
  refine ⟨t.ac,t.ab,t.bc.symm,fun i => ?_⟩
  rw [t.exactly,@or_comm (i = b) (i = c)]

lemma Triple.cycle (t : Triple D U a b c) : Triple D U b c a := t.flip.swap

lemma Triple.missing (t : Triple D U a b c) : {a} ∉ D :=
  ((t.exactly a).mpr (.inl rfl)).2

lemma Triple.sing (t : Triple D U a b c) : ∀ i ∈ U, i ∉ [a,b,c] → {i} ∈ D := by
  intro i hi h
  by_contra hm
  exact h (by simpa using (t.exactly i).mp ⟨hi,hm⟩)

lemma Triple.sep (t : Triple D U a b c) (hd : {d} ∈ D) : a ≠ d :=
  fun h => t.missing (h.symm ▸ hd)

lemma Triple.nd (t : Triple D U a b c) : [a,b,c].Nodup := by
  simp [t.ab,t.ac,t.bc]

lemma Triple.nd1 (t : Triple D U a b c) (hd : {d} ∈ D) : [a,b,c,d].Nodup := by
  simp [t.ab,t.ac,t.bc,t.sep hd,t.cycle.sep hd,t.cycle.cycle.sep hd]

lemma Triple.nd2 (t : Triple D U a b c) (hd : {d} ∈ D) (he : {e} ∈ D)
    (de : d ≠ e) : [a,b,c,d,e].Nodup := by
  simp [t.ab,t.ac,t.bc,t.sep hd,t.cycle.sep hd,t.cycle.cycle.sep hd,
    t.sep he,t.cycle.sep he,t.cycle.cycle.sep he,de]

lemma Triple.nd3 (t : Triple D U a b c) (hd : {d} ∈ D) (he : {e} ∈ D)
    (hf : {f} ∈ D) (de : d ≠ e) (df : d ≠ f) (ef : e ≠ f) : [a,b,c,d,e,f].Nodup := by
  simp [t.ab,t.ac,t.bc,t.sep hd,t.cycle.sep hd,t.cycle.cycle.sep hd,
    t.sep he,t.cycle.sep he,t.cycle.cycle.sep he,t.sep hf,t.cycle.sep hf,t.cycle.cycle.sep hf,
    de,df,ef]

def Forces (D : Finset (Finset α)) (a b : α) : Prop :=
  ∀ X ∈ D, a ∈ X → b ∈ X

lemma Forces.trans (ab : Forces D a b) (bc : Forces D b c) : Forces D a c :=
  fun X hX ha => bc X hX (ab X hX ha)

def OrdinaryTarget (D : Finset (Finset α)) (U : Finset α) (a : α) : Prop :=
  ∃ d ∈ U, {d} ∈ D ∧ Forces D a d

/- If no ordinary target exists, an exceptional point forces another
exceptional point, which cannot have an ordinary target either. -/
variable [DecidableEq α]

lemma forced_special (size : 5 < U.card) (sub : ∀ X ∈ D, X ⊆ U)
    (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (t : Triple D U a b c) (bad : ¬ OrdinaryTarget D U a) :
    (Forces D a b ∧ ¬ OrdinaryTarget D U b) ∨ (Forces D a c ∧ ¬ OrdinaryTarget D U c) := by
  obtain ⟨x,hx,ax,fa⟩ := OMA.FiveTransport.missing_singleton_forces
    D U a (by omega) t.missing sub meet
  have farrow : Forces D a x := fa
  have no : ¬ OrdinaryTarget D U x := by
    rintro ⟨y,hy,sy,fy⟩
    exact bad ⟨y,hy,sy,farrow.trans fy⟩
  have mx : {x} ∉ D := fun h => bad ⟨x,hx,h,fa⟩
  rcases (t.exactly x).mp ⟨hx,mx⟩ with rfl|rfl|rfl
  · exact (ax rfl).elim
  · exact .inl ⟨farrow,no⟩
  · exact .inr ⟨farrow,no⟩

lemma paired (size : 5 < U.card) (bot : ∅ ∈ D)
    (sub : ∀ X ∈ D, X ⊆ U) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (t : Triple D U a b c) (ab : Forces D a b) (ba : Forces D b a) :
    HasScores D U := by
  by_cases hc : OrdinaryTarget D U c
  · obtain ⟨d,_,hd,cd⟩ := hc
    exact scheme_pair_and_other D U bot meet a b c d (t.nd1 hd) t.sing ab ba cd
  apply scheme_tail D U bot meet a b c t.nd t.sing ab ba
  rcases forced_special size sub meet t.cycle.cycle hc with ⟨ca,_⟩|⟨cb,_⟩
  · exact ca
  · exact cb.trans ba

lemma exceptional_arrow (size : 5 < U.card) (bot : ∅ ∈ D)
    (sub : ∀ X ∈ D, X ⊆ U) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (t : Triple D U a b c) (ab : Forces D a b) (bad : ¬ OrdinaryTarget D U b) :
    HasScores D U := by
  rcases forced_special size sub meet t.flip bad with ⟨ba,_⟩|⟨bc,hc⟩
  · exact paired size bot sub meet t ab ba
  rcases forced_special size sub meet t.cycle.cycle hc with ⟨ca,_⟩|⟨cb,_⟩
  · exact paired size bot sub meet t ab (bc.trans ca)
  · exact scheme_tail D U bot meet b c a t.cycle.nd t.cycle.sing bc cb ab

lemma exceptional (size : 5 < U.card) (bot : ∅ ∈ D)
    (sub : ∀ X ∈ D, X ⊆ U) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (t : Triple D U a b c) (bad : ¬ OrdinaryTarget D U a) : HasScores D U := by
  rcases forced_special size sub meet t bad with ⟨ab,hb⟩|⟨ac,hc⟩
  · exact exceptional_arrow size bot sub meet t ab hb
  · exact exceptional_arrow size bot sub meet t.swap ac hc

/- If {a,d} is missing, two distinct triples containing a and d
cannot both belong to the intersection-closed family. -/
lemma unique_triple (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D) (bc : b ≠ c)
    (had : {a,d} ∉ D) (habd : {a,b,d} ∈ D) : {a,c,d} ∉ D := by
  intro hacd
  have eq : ({a,b,d} : Finset α) ∩ {a,c,d} = {a,d} := by
    ext x
    simp only [mem_inter,mem_insert,mem_singleton]
    grind
  exact had (eq ▸ meet _ habd _ hacd)

lemma shared_triple (bot : ∅ ∈ D) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (t : Triple D U a b c) (hd : {d} ∈ D)
    (ad : Forces D a d) (bd : Forces D b d) (cd : Forces D c d)
    (ha : {a,d} ∉ D) (hb : {b,d} ∉ D) (hab : {a,b,d} ∈ D) : HasScores D U := by
  have hba : {b,a,d} ∈ D := by rw [Finset.insert_comm]; exact hab
  exact scheme_all_same_triple D U bot meet a b c d (t.nd1 hd) t.sing ad bd cd hab
    (unique_triple meet t.bc ha hab) (unique_triple meet t.ac hb hba)

lemma shared_pair (bot : ∅ ∈ D) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (t : Triple D U a b c) (hd : {d} ∈ D)
    (ad : Forces D a d) (bd : Forces D b d) (cd : Forces D c d)
    (ha : {a,d} ∈ D) : HasScores D U := by
  by_cases hb : {b,d} ∈ D
  · exact scheme_all_same_two D U bot meet a b c d (t.nd1 hd) t.sing ad bd cd ha hb
  by_cases hc : {c,d} ∈ D
  · exact scheme_all_same_two D U bot meet a c b d (t.swap.nd1 hd) t.swap.sing ad cd bd ha hc
  exact scheme_all_same_one D U bot meet a b c d (t.nd1 hd) t.sing ad bd cd ha hb hc

lemma all_same (bot : ∅ ∈ D) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (t : Triple D U a b c) (hd : {d} ∈ D)
    (ad : Forces D a d) (bd : Forces D b d) (cd : Forces D c d) : HasScores D U := by
  by_cases ha : {a,d} ∈ D
  · exact shared_pair bot meet t hd ad bd cd ha
  by_cases hb : {b,d} ∈ D
  · exact shared_pair bot meet t.flip hd bd ad cd hb
  by_cases hc : {c,d} ∈ D
  · exact shared_pair bot meet t.cycle.cycle hd cd ad bd hc
  by_cases hab : {a,b,d} ∈ D
  · exact shared_triple bot meet t hd ad bd cd ha hb hab
  by_cases hac : {a,c,d} ∈ D
  · exact shared_triple bot meet t.swap hd ad cd bd ha hc hac
  by_cases hbc : {b,c,d} ∈ D
  · exact shared_triple bot meet t.cycle hd bd cd ad hb hc hbc
  exact scheme_all_same_none D U bot meet a b c d (t.nd1 hd) t.sing ad bd cd hab hac hbc

lemma two_same (bot : ∅ ∈ D) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (t : Triple D U a b c) (hd : {d} ∈ D) (he : {e} ∈ D) (de : d ≠ e)
    (ad : Forces D a d) (bd : Forces D b d) (ce : Forces D c e) : HasScores D U := by
  by_cases ha : {a,d} ∈ D
  · by_cases hb : {b,d} ∈ D
    · exact scheme_two_same_present D U bot meet a b c d e
        (t.nd2 hd he de) t.sing ad bd ce ha hb
    · exact scheme_two_same_absent D U bot meet b a c d e
        (t.flip.nd2 hd he de) t.flip.sing bd ad ce hb
  exact scheme_two_same_absent D U bot meet a b c d e
    (t.nd2 hd he de) t.sing ad bd ce ha

lemma all_ordinary (bot : ∅ ∈ D) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (t : Triple D U a b c) (ha : OrdinaryTarget D U a)
    (hb : OrdinaryTarget D U b) (hc : OrdinaryTarget D U c) : HasScores D U := by
  obtain ⟨d,_,hd,ad⟩ := ha
  obtain ⟨e,_,he,be⟩ := hb
  obtain ⟨f,_,hf,cf⟩ := hc
  by_cases de : d = e
  · subst e
    by_cases df : d = f
    · subst f
      exact all_same bot meet t hd ad be cf
    · exact two_same bot meet t hd hf df ad be cf
  by_cases df : d = f
  · subst f
    exact two_same bot meet t.swap hd he de ad cf be
  by_cases ef : e = f
  · subst f
    exact two_same bot meet t.cycle he hd (Ne.symm de) be cf ad
  exact scheme_all_distinct D U bot meet a b c d e f
    (t.nd3 hd he hf de df ef) t.sing ad be cf

theorem scores (α : Type) [DecidableEq α] (D : Finset (Finset α)) (U : Finset α)
    (size : 5 < U.card) (bot : ∅ ∈ D) (sub : ∀ X ∈ D, X ⊆ U)
    (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (num : (U.filter fun i => {i} ∉ D).card = 3) :
    ∃ w : α → ℕ, (∀ i ∈ U, 0 < w i) ∧
      ∀ T ⊆ U, T.card = 5 → 0 ≤ ∑ i ∈ T, (w i : ℤ) * (((D.filter (· ⊆ T)).card : ℤ) -
        2 * (((D.filter (· ⊆ T)).filter (i ∈ ·)).card : ℤ)) := by
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp num
  have t : Triple D U a b c := by
    refine ⟨ab,ac,bc,fun i => ?_⟩
    have hi : i ∈ U.filter (fun j => {j} ∉ D) ↔ i ∈ ({a,b,c} : Finset α) := by rw [eq]
    simpa using hi
  by_cases ha : OrdinaryTarget D U a
  · by_cases hb : OrdinaryTarget D U b
    · by_cases hc : OrdinaryTarget D U c
      · exact all_ordinary bot meet t ha hb hc
      · exact exceptional size bot sub meet t.cycle.cycle hc
    · exact exceptional size bot sub meet t.cycle hb
  · exact exceptional size bot sub meet t ha

end OMA.FiveThree

open Finset OMA.FiveTransport

/-- Missing coatoms of F are missing singletons of the complement family.
    A five-element complement of a rank-m set is exactly a local window. -/
theorem OMA.FiveThree.transport
    (r : ℕ)
    (bound : ∀ (α : Type) [DecidableEq α] (D : Finset (Finset α)) (U : Finset α),
      5 < U.card → ∅ ∈ D → (∀ X ∈ D, X ⊆ U) →
      (∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D) →
      (U.filter fun i => {i} ∉ D).card = r →
      ∃ w : α → ℕ, (∀ i ∈ U, 0 < w i) ∧ ∀ T ⊆ U, T.card = 5 →
        0 ≤ ∑ i ∈ T, (w i : ℤ) * (((D.filter (· ⊆ T)).card : ℤ) -
          2 * (((D.filter (· ⊆ T)).filter (i ∈ ·)).card : ℤ)))
    (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ)
    (pos : 0 < m)
    (top : ∃ U ∈ F, U.card = m + 5 ∧ (∀ A ∈ F, A ⊆ U) ∧
      (U.filter (fun i => U.erase i ∉ F)).card = r)
    (unions : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (nn : ∀ i, 0 ≤ x i) :
    ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
  obtain ⟨U,hU,size,hsub,miss⟩ := top
  let D := F.image fun A => U \ A
  have sub : ∀ X ∈ D, X ⊆ U := by
    intro X hX
    obtain ⟨A,_,rfl⟩ := mem_image.mp hX
    exact sdiff_subset
  have single (i : Fin n) (hi : i ∈ U) : {i} ∈ D ↔ U.erase i ∈ F := by
    constructor
    · intro hiD
      obtain ⟨A,hA,h⟩ := mem_image.mp hiD
      have e : U.erase i = A := by
        ext j
        have eq : j ∈ U ∧ j ∉ A ↔ j = i := by
          simpa only [mem_sdiff,mem_singleton] using
            (show j ∈ U \ A ↔ j ∈ ({i} : Finset (Fin n)) by rw [h])
        simp only [mem_erase]
        exact ⟨fun p => Classical.byContradiction fun m => p.1 (eq.mp ⟨p.2,m⟩),
          fun hj => ⟨fun same => (eq.mpr same).2 hj, hsub _ hA hj⟩⟩
      exact e.symm ▸ hA
    · intro h
      refine mem_image.mpr ⟨_,h,?_⟩
      ext j
      simp only [mem_sdiff,mem_erase,mem_singleton]
      by_cases ji : j = i
      · subst j
        simp [hi]
      · simp [ji]
  have num : (U.filter fun i => {i} ∉ D).card = r := by
    rw [filter_congr (s := U) (fun i hi => not_congr (single i hi))]
    exact miss
  obtain ⟨w,hw,hs⟩ := bound (Fin n) D U (by omega) (complement_empty hU) sub
    (complement_closed unions) num
  have ne : U.Nonempty := card_pos.mp (by omega)
  have hc : ∀ B : Finset (Fin n), 0 ≤ ∏ i ∈ B, x i :=
    fun B => prod_nonneg fun i _ => nn i
  suffices ∃ k ∈ U, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i by
    obtain ⟨k,_,hk⟩ := this
    exact ⟨k,hk⟩
  apply weighted_transfer ne F hsub m w hw _ (fun B => ∏ i ∈ B, x i) hc
  intro B hB
  obtain ⟨subB,cardB⟩ := mem_powersetCard.mp hB
  have sizeB : (U \ B).card = 5 := by rw [card_sdiff_of_subset subB]; omega
  refine (hs (U \ B) sdiff_subset sizeB).trans_eq ?_
  refine sum_congr rfl fun i hi => ?_
  exact congrArg (fun z : ℤ => (w i : ℤ)*z) (complement_score hsub subB (mem_sdiff.mp hi).1)
theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H2_R1_H2_R2_H1_R1.H3 := by
  intro n m F x pos top unions _ nn
  exact OMA.FiveThree.transport 3 OMA.FiveThree.scores n m F x pos top unions nn

