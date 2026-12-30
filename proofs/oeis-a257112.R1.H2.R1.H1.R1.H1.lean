import OMAReductions.R_oeis_a257112_R1_H2_R1_H1_R1

-- Credit: @longvvy
-- Credit: @GTXFerrari

open OMA.S_oeis_a257112 OMA.R_oeis_a257112_R1

/-!
# Certified initial segment of A257112

The table is a proposed trace only. Each block checks all prior cells
and all prefilled cells, verifies the proposed term and excludes every
smaller value by kernel reduction. A common list of moves suffices for
all positions within the block range. Compare Peter J. C. Moses's
table at https://oeis.org/A257112/b257112.txt.
-/

namespace SpiralAudit

def one (d : ℤ × ℤ) : Prop := d.1.natAbs + d.2.natAbs = 1
def two (d : ℤ × ℤ) : Prop :=
  (d.1.natAbs = 2 ∧ d.2 = 0) ∨ (d.1 = 0 ∧ d.2.natAbs = 2)
def jump (d : ℤ × ℤ) : Prop :=
  (d.1.natAbs = 1 ∧ d.2.natAbs = 2) ∨ (d.1.natAbs = 2 ∧ d.2.natAbs = 1)

instance (d) : Decidable (one d) := by unfold one; infer_instance
instance (d) : Decidable (two d) := by unfold two; infer_instance
instance (d) : Decidable (jump d) := by unfold jump; infer_instance
instance (m v) : Decidable (StrictConn m v) := by unfold StrictConn; infer_instance

private lemma moves_long (k : ℕ) : k ≤ (moves k).length := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold moves at *
    rw [List.range_succ, List.flatMap_append, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_replicate]
    omega

private def xy (r k : ℕ) := ((moves r).take k).sum

private lemma extend (k r s : ℕ) (hr : k ≤ (moves r).length) (h : r ≤ s) :
    xy s k = xy r k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold moves at hr
  unfold xy moves
  rw [List.range_add,List.flatMap_append,List.take_append_of_le_length hr]

private lemma xy_pos (r k : ℕ) (hr : k ≤ (moves r).length) : xy r k = pos k := by
  change _ = xy (2*k+2) k
  rcases le_total r (2*k+2) with h|h
  · exact (extend k _ _ hr h).symm
  · exact extend k _ _ (by have := moves_long (2*k+2); omega) h

def active (L : List ℕ) (j : ℕ) := j ≠ L.length ∧ (j < L.length ∨ initVal j ≠ 0)
instance (L j) : Decidable (active L j) := by unfold active; infer_instance

private def values (r : ℕ) (L : List ℕ) (P : ℤ × ℤ → Prop) [DecidablePred P] :=
  (((List.range (max 23 L.length)).filter (fun j =>
    decide (active L j ∧ P (xy r j - xy r L.length)))).map (val L))

private lemma all_values (r : ℕ) (L : List ℕ) (h : max 23 L.length ≤ (moves r).length)
    (P : ℤ × ℤ → Prop) [DecidablePred P] (Q : ℕ → Prop) [DecidablePred Q] :
    (values r L P).all (fun v => decide (Q v)) = true ↔
      ∀ j, active L j → P (pos j - pos L.length) → Q (val L j) := by
  simp only [values,List.all_eq_true,List.mem_map,List.mem_filter,List.mem_range,
    decide_eq_true_eq]
  constructor
  · intro ok j act a
    have jl : j < max 23 L.length := by
      rcases act.2 with m|m
      · omega
      · have := lt_of_initVal m
        omega
    refine ok (val L j) ⟨j,⟨jl,act,?_⟩,rfl⟩
    rwa [xy_pos _ _ (by omega),xy_pos _ _ (by omega)]
  · rintro ok _ ⟨j,⟨jl,act,a⟩,rfl⟩
    rw [xy_pos _ _ (by omega),xy_pos _ _ (by omega)] at a
    exact ok j act a

private lemma seed_iff (m : ℕ) : (0 < m ∧ ∀ j, initVal j ≠ m) ↔ 10 ≤ m := by
  constructor
  · rintro ⟨posm,h⟩
    have f : ∀ a < 10, 0 < a → ∃ j < 23, initVal j = a := by decide
    by_contra! hm
    obtain ⟨j,_,e⟩ := f m hm posm
    exact h j e
  · intro h
    refine ⟨by omega,?_⟩
    intro j
    simp only [initVal]
    split_ifs <;> omega

def allowed (L : List ℕ) :=
  {m : ℕ | 0 < m ∧ m ∉ L ∧ (∀ j, initVal j ≠ m) ∧ Ok L m}

private def test (L near far knights : List ℕ) (m : ℕ) : Bool :=
  decide (10 ≤ m) && far.all (fun v => decide (¬m.Coprime v)) &&
  near.all (fun v => decide (m.Coprime v)) && decide (m ∉ L) &&
  knights.all (fun v => decide (¬StrictConn m v))

private lemma test_iff (r : ℕ) (L : List ℕ) (h : max 23 L.length ≤ (moves r).length)
    (m : ℕ) :
    test L (values r L one) (values r L two) (values r L jump) m = true ↔
      m ∈ allowed L := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,← seed_iff,
    all_values r L h two (fun v => ¬m.Coprime v),
    all_values r L h one (fun v => m.Coprime v),
    all_values r L h jump (fun v => ¬StrictConn m v)]
  constructor
  · rintro ⟨⟨⟨⟨⟨posm,s⟩,f⟩,n⟩,fresh⟩,k⟩
    refine ⟨posm,fresh,s,?_⟩
    intro j ne occ
    exact ⟨n j ⟨ne,occ⟩, f j ⟨ne,occ⟩, k j ⟨ne,occ⟩⟩
  · rintro ⟨posm,fresh,s,ok⟩
    exact ⟨⟨⟨⟨⟨posm,s⟩,fun j a => (ok j a.1 a.2).2.1⟩,
      fun j a => (ok j a.1 a.2).1⟩,fresh⟩,fun j a => (ok j a.1 a.2).2.2⟩

private def step (r : ℕ) (L : List ℕ) (b : ℕ) : Bool :=
  if initVal L.length ≠ 0 then decide (b = initVal L.length) else
  let f := test L (values r L one) (values r L two) (values r L jump)
  f b && (List.range b).all (fun x => !f x)

private lemma step_sound (r : ℕ) (L : List ℕ) (b : ℕ) (h : max 23 L.length ≤ (moves r).length)
    (ok : step r L b = true) : next L = b := by
  unfold step at ok
  unfold next
  split_ifs at * with q
  · exact (of_decide_eq_true ok).symm
  obtain ⟨v,minimal⟩ := Bool.and_eq_true_iff.mp ok
  have hb := (test_iff r L h b).mp v
  change sInf (allowed L) = b
  refine le_antisymm (Nat.sInf_le hb) ?_
  by_contra! small
  have e := List.all_eq_true.mp minimal _ (List.mem_range.mpr small)
  have u := (test_iff r L h _).mpr (Nat.sInf_mem ⟨b,hb⟩)
  simp only [u, Bool.not_true, Bool.false_eq_true] at e

private def block (r : ℕ) (L : List ℕ) : List ℕ → Bool
  | [] => true
  | b :: tail => step r L b && block r (L ++ [b]) tail

private lemma block_sound (r : ℕ) (L B : List ℕ)
    (h : max 23 (L.length + B.length) ≤ (moves r).length)
    (ok : block r L B = true) (hl : tab L.length = L) :
    tab (L.length + B.length) = L ++ B := by
  induction B generalizing L with
  | nil => simpa
  | cons b tail ih =>
    rw [block, Bool.and_eq_true] at ok
    simp only [List.length_cons] at h
    have hl' : tab (L ++ [b]).length = L ++ [b] := by
      rw [List.length_append,List.length_singleton,tab,hl,step_sound r L b (by omega) ok.1]
    have ans := ih (L ++ [b]) (by simp only [List.length_append,List.length_singleton]; omega)
      ok.2 hl'
    rw [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] at ans
    rw [List.length_cons,show L.length + (tail.length + 1) = L.length + 1 + tail.length by omega]
    exact ans

private def chunk14 : List ℕ := [1,2,11,4,55,6,25,8,165,14,3,16,15,26]
private def vals14 : List ℕ := [] ++ chunk14
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage14 : tab 14 = vals14 := by
  exact block_sound 34 [] chunk14 (by decide +kernel) (by decide +kernel) rfl

private def chunk28 : List ℕ := [5,12,35,18,7,22,21,32,9,28,27,10,33,20]
private def vals28 : List ℕ := vals14 ++ chunk28
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage28 : tab 28 = vals28 := by
  exact block_sound 34 vals14 chunk28 (by decide +kernel) (by decide +kernel) stage14

private def chunk42 : List ℕ := [77,34,49,38,231,46,121,24,143,36,65,44,45,52]
private def vals42 : List ℕ := vals28 ++ chunk42
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage42 : tab 42 = vals42 := by
  exact block_sound 34 vals28 chunk42 (by decide +kernel) (by decide +kernel) stage28

private def chunk56 : List ℕ := [51,58,75,56,39,40,57,50,63,62,69,64,81,68]
private def vals56 : List ℕ := vals42 ++ chunk56
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage56 : tab 56 = vals56 := by
  exact block_sound 34 vals42 chunk56 (by decide +kernel) (by decide +kernel) stage42

private def chunk70 : List ℕ := [87,17,93,136,105,74,85,42,95,48,115,54,161,76]
private def vals70 : List ℕ := vals56 ++ chunk70
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage70 : tab 70 = vals70 := by
  exact block_sound 34 vals56 chunk70 (by decide +kernel) (by decide +kernel) stage56

private def chunk84 : List ℕ := [119,80,91,82,117,86,99,70,111,88,123,92,19,94]
private def vals84 : List ℕ := vals70 ++ chunk84
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage84 : tab 84 = vals84 := by
  exact block_sound 34 vals70 chunk84 (by decide +kernel) (by decide +kernel) stage70

private def chunk98 : List ℕ := [171,98,209,100,133,170,147,104,175,106,135,116,275,72]
private def vals98 : List ℕ := vals84 ++ chunk98
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage98 : tab 98 = vals98 := by
  exact block_sound 34 vals84 chunk98 (by decide +kernel) (by decide +kernel) stage84

private def chunk112 : List ℕ := [187,78,253,84,299,66,13,96,325,108,221,30,169,60]
private def vals112 : List ℕ := vals98 ++ chunk112
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage112 : tab 112 = vals112 := by
  exact block_sound 34 vals98 chunk112 (by decide +kernel) (by decide +kernel) stage98

private def chunk126 : List ℕ := [1547,110,153,112,129,118,141,122,285,61,41,244,287,124]
private def vals126 : List ℕ := vals112 ++ chunk126
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage126 : tab 126 = vals126 := by
  exact block_sound 34 vals112 chunk126 (by decide +kernel) (by decide +kernel) stage112

private def chunk140 : List ℕ := [369,128,159,130,177,134,59,142,531,272,183,146,189,148]
private def vals140 : List ℕ := vals126 ++ chunk140
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage140 : tab 140 = vals140 := by
  exact block_sound 34 vals126 chunk140 (by decide +kernel) (by decide +kernel) stage126

private def chunk154 : List ℕ := [245,114,125,102,145,126,155,132,185,138,259,144,203,90]
private def vals154 : List ℕ := vals140 ++ chunk154
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage154 : tab 154 = vals154 := by
  exact block_sound 34 vals140 chunk154 (by decide +kernel) (by decide +kernel) stage140

private def chunk168 : List ℕ := [217,120,31,140,403,150,247,154,195,152,201,158,207,166]
private def vals168 : List ℕ := vals154 ++ chunk168
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage168 : tab 168 = vals168 := by
  exact block_sound 34 vals154 chunk168 (by decide +kernel) (by decide +kernel) stage154

private def chunk182 : List ℕ := [615,83,156,1909,399,184,213,160,297,164,357,172,219,176]
private def vals182 : List ℕ := vals168 ++ chunk182
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage182 : tab 182 = vals182 := by
  exact block_sound 34 vals168 chunk182 (by decide +kernel) (by decide +kernel) stage168

private def chunk196 : List ℕ := [73,67,511,268,273,178,225,188,205,162,385,174,341,168]
private def vals196 : List ℕ := vals182 ++ chunk196
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage196 : tab 196 = vals196 := by
  exact block_sound 34 vals182 chunk196 (by decide +kernel) (by decide +kernel) stage182

private def chunk210 : List ℕ := [319,182,407,192,481,186,377,180,533,190,559,194,611,196]
private def vals210 : List ℕ := vals196 ++ chunk210
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage210 : tab 210 = vals210 := by
  exact block_sound 34 vals196 chunk210 (by decide +kernel) (by decide +kernel) stage196

private def chunk224 : List ℕ := [47,198,7943,200,329,202,423,206,237,208,243,212,255,488]
private def vals224 : List ℕ := vals210 ++ chunk224
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage224 : tab 224 = vals224 := by
  exact block_sound 34 vals210 chunk224 (by decide +kernel) (by decide +kernel) stage210

private def chunk238 : List ℕ := [261,214,215,6527,410,671,315,242,249,218,267,220,279,224]
private def vals238 : List ℕ := vals224 ++ chunk238
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage238 : tab 238 = vals238 := by
  exact block_sound 34 vals224 chunk238 (by decide +kernel) (by decide +kernel) stage224

private def chunk252 : List ℕ := [885,469,204,451,236,781,295,284,305,226,345,232,235,216]
private def vals252 : List ℕ := vals238 ++ chunk252
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage252 : tab 252 = vals252 := by
  exact block_sound 34 vals238 chunk252 (by decide +kernel) (by decide +kernel) stage238

private def chunk266 : List ℕ := [265,222,335,228,355,234,365,238,395,246,415,248,581,230]
private def vals266 : List ℕ := vals252 ++ chunk266
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage266 : tab 266 = vals266 := by
  exact block_sound 34 vals252 chunk266 (by decide +kernel) (by decide +kernel) stage252

private def chunk280 : List ℕ := [301,240,371,250,1643,210,53,252,8215,254,527,256,323,260]
private def vals280 : List ℕ := vals266 ++ chunk280
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage280 : tab 280 = vals280 := by
  exact block_sound 34 vals266 chunk280 (by decide +kernel) (by decide +kernel) stage266

private def chunk294 : List ℕ := [459,262,291,266,303,274,309,332,375,278,29,498,1885,483]
private def vals294 : List ℕ := vals280 ++ chunk294
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage294 : tab 294 = vals294 := by
  exact block_sound 34 vals280 chunk294 (by decide +kernel) (by decide +kernel) stage280

private def chunk296 : List ℕ := [380,23]
private def vals296 : List ℕ := vals294 ++ chunk296
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem stage296 : tab 296 = vals296 := by
  exact block_sound 34 vals294 chunk296 (by decide +kernel) (by decide +kernel) stage294


set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem seen (h : tab 296 = vals296) :
    ∀ p : ℕ, p.Prime → 10 ≤ p → p ≤ 31 → ∃ n : ℕ, 1 ≤ n ∧ n ≤ 296 ∧ a n = p := by
  have finiteCheck : ∀ p < 32, p.Prime → 10 ≤ p → p ∈ vals296 := by decide +kernel
  intro p hp lo hi
  have mem : p ∈ tab 296 := h.symm ▸ finiteCheck p (by omega) hp lo
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
  have lt : j < 296 := by simpa [tab_length] using hj
  refine ⟨j+1,by omega,by omega,?_⟩
  rw [a_succ,← tab_getD_self,← tab_getD_of_le (Nat.succ_le_of_lt lt) (Nat.lt_succ_self j),
    List.getD_eq_getElem _ _ hj,eq]
end SpiralAudit

theorem OMA.solution : OMA.R_oeis_a257112_R1_H2_R1_H1_R1.H1 :=
  SpiralAudit.seen SpiralAudit.stage296
