import OMAReductions.R_mo_514705_R1_H2_R1_H2_R1_H2_R2_H1_R1

-- Step mo-514705.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction mo-514705.R1.H2.R1.H2.R1.H2.R2.H1.R1
-- Credit: @Aranduil
-- H1 := ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),     0 < m →     (∃ U ∈ F, U.card = m + 5 ∧ (∀ A ∈ F, A ⊆ U) ∧ (U.filter (fun i => U.erase i ∉ F)).card = 2) →     (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →     (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) → (∀ i, 0 ≤ x i) →     ∃ k : Fin n,       (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤         ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

/-!
# Two missing coatoms in a union-closed family at codimension five

We use the complement and weighted transfer results of @KishanBagaria's
parent reduction, with a different set of local weights. Each missing
singleton forces a partner. There are three patterns up to transitivity:
a mutual pair, one ordinary partner or two ordinary partners. For each
pattern we certify nonnegative weighted scores for every intersection
with a five-point window. The tables store only integer multipliers of
intersection inequalities and box constraints. The Boolean tests are
evaluated in the kernel. The lower bound on member size is unnecessary.

Source: https://mathoverflow.net/questions/514705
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

def p_same : Scheme :=
  ⟨[8,8,4],6,2,[(0,2),(1,2)],[],[]⟩
def z_same : List (List ℕ × Certificate) :=
  [([],1,[(6,6,6),(18,15,23),(6,13,27),(6,21,28),(12,7,30),(6,19,29),(6,11,30),(6,22,27),(6,7,27),(6,25,26),(6,14,29),(6,7,29),(30,31,31)]),
   ([0],1,[(4,22,26),(4,14,28),(16,30,30)]),
   ([1],1,[(4,22,26),(4,14,28),(16,30,30)]),
   ([0,1],1,[(2,28,28)]),
   ([2],1,[(8,7,29),(4,7,30),(4,21,27),(4,22,26),(4,22,28),(4,11,29),(4,13,27),(4,25,30),(12,30,30),(8,7,27),(16,15,23),(4,19,29),(4,14,26),(4,14,28),(28,31,31)]),
   ([0,2],1,[(6,15,19),(6,11,30),(8,7,30),(2,15,26),(2,15,22),(2,15,23),(16,23,23),(16,27,27),(6,15,28),(2,14,27),(30,31,31)]),
   ([1,2],1,[(6,15,19),(6,11,30),(8,7,30),(2,15,26),(2,15,22),(2,15,23),(16,23,23),(16,27,27),(6,15,28),(2,14,27),(30,31,31)]),
   ([0,1,2],1,[(8,7,30),(8,13,30),(4,21,22),(8,15,23),(8,15,15),(4,14,29),(4,15,29),(12,23,23),(8,7,29),(32,31,31)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cert_same : tableOK p_same z_same = true := by decide +kernel

def p_distinct : Scheme :=
  ⟨[8,8,5,5],6,2,[(0,2),(1,3)],[],[]⟩
def z_distinct : List (List ℕ × Certificate) :=
  [([],1,[(6,6,6),(18,15,23),(6,13,27),(6,21,28),(12,7,30),(6,19,29),(6,11,30),(6,22,27),(6,7,27),(6,25,26),(6,14,29),(6,7,29),(30,31,31)]),
   ([0],1,[(4,22,26),(4,14,28),(16,30,30)]),
   ([1],1,[(4,22,26),(4,14,28),(16,30,30)]),
   ([0,1],1,[(2,28,28)]),
   ([2],1,[(5,22,26),(2,13,27),(2,14,28),(5,19,29),(5,14,27),(8,7,27),(8,30,30),(2,21,27),(2,7,7),(3,25,28),(2,25,26),(1,3,3),(17,15,23),(3,21,30),(3,13,30),(7,7,29),(5,7,30),(2,22,28),(5,11,29),(29,31,31)]),
   ([0,2],1,[(6,15,23),(7,11,30),(4,19,22),(1,14,23),(3,19,26),(8,15,15),(5,7,27),(2,14,27),(12,23,23),(12,27,27),(5,15,28),(8,7,30),(31,31,31)]),
   ([1,2],1,[(2,22,26),(1,26,28),(1,22,28),(3,14,28),(15,30,30)]),
   ([0,1,2],2,[(1,21,28),(9,13,21),(1,13,28),(34,29,29)]),
   ([3],1,[(5,22,26),(2,13,27),(2,14,28),(5,19,29),(5,14,27),(8,7,27),(8,30,30),(2,21,27),(2,7,7),(3,25,28),(2,25,26),(1,3,3),(17,15,23),(3,21,30),(3,13,30),(7,7,29),(5,7,30),(2,22,28),(5,11,29),(29,31,31)]),
   ([0,3],1,[(2,22,26),(1,26,28),(1,22,28),(3,14,28),(15,30,30)]),
   ([1,3],1,[(6,15,23),(7,11,30),(4,19,22),(1,14,23),(3,19,26),(8,15,15),(5,7,27),(2,14,27),(12,23,23),(12,27,27),(5,15,28),(8,7,30),(31,31,31)]),
   ([0,1,3],2,[(1,22,28),(9,14,22),(1,14,28),(34,30,30)]),
   ([2,3],1,[(2,21,25),(6,22,26),(4,21,28),(4,19,29),(16,15,23),(4,25,28),(8,30,30),(4,13,30),(4,11,29),(2,13,27),(6,14,27),(6,7,29),(8,7,27),(4,29,29),(6,7,30),(28,31,31)]),
   ([0,2,3],1,[(2,15,22),(8,11,30),(2,14,23),(4,19,26),(8,15,15),(4,15,19),(16,23,23),(20,27,27),(4,15,28),(6,7,30),(30,31,31)]),
   ([1,2,3],1,[(2,15,22),(8,13,30),(2,14,23),(4,21,28),(8,15,15),(4,15,21),(16,23,23),(4,15,26),(20,29,29),(6,7,30),(30,31,31)]),
   ([0,1,2,3],1,[(12,29,30),(4,12,12),(6,15,21),(8,15,28),(6,15,26),(4,14,28),(4,29,29),(4,13,30),(32,31,31)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cert_distinct : tableOK p_distinct z_distinct = true := by decide +kernel

def p_pair : Scheme :=
  ⟨[1,1],2,2,[(0,1),(1,0)],[],[]⟩
def z_pair : List (List ℕ × Certificate) :=
  [([],1,[(2,6,6),(6,15,23),(2,13,27),(2,21,28),(4,7,30),(2,19,29),(2,11,30),(2,22,27),(2,7,27),(2,25,26),(2,14,29),(2,7,29),(10,31,31)]),
   ([0],1,[(1,22,26),(1,22,28),(1,26,28),(1,14,22),(1,14,26),(1,14,28),(7,30,30)]),
   ([1],1,[(1,22,26),(1,22,28),(1,26,28),(1,14,22),(1,14,26),(1,14,28),(7,30,30)]),
   ([0,1],1,[(4,28,28),(4,15,23),(4,7,27),(8,31,31)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cert_pair : tableOK p_pair z_pair = true := by decide +kernel

theorem scheme_same (D : Finset (Finset α)) (U : Finset α)
    (bot : ∅ ∈ D) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (a b c : α) (hnd : [a,b,c].Nodup)
    (hs : ∀ i ∈ U, i ∉ [a,b] → {i} ∈ D)
    (fa : ∀ X ∈ D, a ∈ X → c ∈ X)
    (fb : ∀ X ∈ D, b ∈ X → c ∈ X)
    : HasScores D U := by
  refine generic p_same z_same cert_same (by decide +kernel)
    D U bot meet [a,b,c] hnd rfl hs ?_ ?_ ?_
  · intro ij hij
    simp only [p_same,List.mem_cons,List.not_mem_nil,or_false] at hij
    rcases hij with rfl | rfl
    · exact ⟨a,c,rfl,rfl,fa⟩
    · exact ⟨b,c,rfl,rfl,fb⟩
  · simp [p_same]
  · simp [p_same]

theorem scheme_distinct (D : Finset (Finset α)) (U : Finset α)
    (bot : ∅ ∈ D) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (a b c d : α) (hnd : [a,b,c,d].Nodup)
    (hs : ∀ i ∈ U, i ∉ [a,b] → {i} ∈ D)
    (fa : ∀ X ∈ D, a ∈ X → c ∈ X)
    (fb : ∀ X ∈ D, b ∈ X → d ∈ X)
    : HasScores D U := by
  refine generic p_distinct z_distinct cert_distinct (by decide +kernel)
    D U bot meet [a,b,c,d] hnd rfl hs ?_ ?_ ?_
  · intro ij hij
    simp only [p_distinct,List.mem_cons,List.not_mem_nil,or_false] at hij
    rcases hij with rfl | rfl
    · exact ⟨a,c,rfl,rfl,fa⟩
    · exact ⟨b,d,rfl,rfl,fb⟩
  · simp [p_distinct]
  · simp [p_distinct]

theorem scheme_pair (D : Finset (Finset α)) (U : Finset α)
    (bot : ∅ ∈ D) (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (a b : α) (hnd : [a,b].Nodup)
    (hs : ∀ i ∈ U, i ∉ [a,b] → {i} ∈ D)
    (fa : ∀ X ∈ D, a ∈ X → b ∈ X)
    (fb : ∀ X ∈ D, b ∈ X → a ∈ X)
    : HasScores D U := by
  refine generic p_pair z_pair cert_pair (by decide +kernel)
    D U bot meet [a,b] hnd rfl hs ?_ ?_ ?_
  · intro ij hij
    simp only [p_pair,List.mem_cons,List.not_mem_nil,or_false] at hij
    rcases hij with rfl | rfl
    · exact ⟨a,b,rfl,rfl,fa⟩
    · exact ⟨b,a,rfl,rfl,fb⟩
  · simp [p_pair]
  · simp [p_pair]

end OMA.FiveThree

namespace OMA.FiveThree
open Finset

/-- Follows the two implications out of the missing singletons. If an
exceptional point leads to the other, we may use the latter's partner
for both unless the two points always occur together. -/
theorem scores (α : Type) [DecidableEq α] (D : Finset (Finset α)) (U : Finset α)
    (size : 5 < U.card) (bot : ∅ ∈ D) (sub : ∀ X ∈ D, X ⊆ U)
    (meet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (num : (U.filter fun i => {i} ∉ D).card = 2) : HasScores D U := by
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp num
  have special (i : α) : i ∈ U ∧ {i} ∉ D ↔ i = a ∨ i = b := by
    have hi : i ∈ U.filter (fun j => {j} ∉ D) ↔ i ∈ ({a,b} : Finset α) := by rw [eq]
    simpa using hi
  have hs (i : α) (hi : i ∈ U) (hne : i ∉ [a,b]) : {i} ∈ D := by
    by_contra absent
    have h := (special i).mp ⟨hi,absent⟩
    exact hne (by simpa using h)
  obtain ⟨c,_,ac,fa⟩ := OMA.FiveTransport.missing_singleton_forces D U a (by omega)
    ((special a).mpr (Or.inl rfl)).2 sub meet
  obtain ⟨d,_,bd,fb⟩ := OMA.FiveTransport.missing_singleton_forces D U b (by omega)
    ((special b).mpr (Or.inr rfl)).2 sub meet
  by_cases bc : b = c
  · subst c
    by_cases ad : a = d
    · subst d
      exact scheme_pair D U bot meet a b (by simp [ab]) hs fa fb
    exact scheme_same D U bot meet a b d (by simp [ab,ad,bd]) hs
      (fun X h u => fb X h (fa X h u)) fb
  by_cases ad : a = d
  · subst d
    exact scheme_same D U bot meet a b c (by simp [ab,ac,bc]) hs fa
      (fun X h u => fa X h (fb X h u))
  by_cases cd : c = d
  · subst d
    exact scheme_same D U bot meet a b c (by simp [ab,ac,bc]) hs fa fb
  exact scheme_distinct D U bot meet a b c d (by simp [ab,ac,ad,bc,bd,cd]) hs fa fb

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
theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro n m F x pos top unions _ nn
  exact OMA.FiveThree.transport 2 OMA.FiveThree.scores n m F x pos top unions nn

