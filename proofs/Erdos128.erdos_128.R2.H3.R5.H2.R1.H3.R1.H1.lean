import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1

/-!
# Bounded triangle-free graphs with at most four negative eigenvalues

This proves the catalogue step H1 of damred's reduction in PR #384102.
It uses the spectral compression results of the imported R5, and does not
require the two further steps proposed for H1 in PR #398265.

First fold a vertex onto any other vertex with a larger open neighbourhood.
Small induced graphs can be completed on twelve sites. In the remaining
case the open neighbourhoods are an antichain and there are at least 13
vertices. We build an induced pivot submatrix A of increasing order.

Each entry in the table has integer data C,d with AC=dI and d positive.
For a neighbourhood column m, the residual vector d e_x - C m is
orthogonal to the current pivot space. The pairing of two residuals is
d (d e - m^t C l), where e indicates the edge between the vertices.
First use a one-vertex extension if a diagonal pairing is nonzero, then
a two-vertex extension if an off-diagonal pairing is nonzero. Four
explicit mutually orthogonal negative vectors on a pivot rule out all
further negative residual directions. The transition tests cover every
remaining extension by direct comparison of adjacency matrices.

When all residual pairings vanish the columns determine adjacency, so
they are distinct by the antichain property. The final search branches
on the presence of individual columns and checks each leaf by size,
domination, triangle, degree or a homomorphism into one of 32 graphs.
Their maps to the targets in the statement are checked separately.
All packed integers below are data for the proved verifier.
-/

/- Terminal maps. Sources of order 13 are padded with an isolated vertex. -/
namespace E128H1
def hosts : Array (Array Nat) := #[
  #[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63],
  #[7680,7424,6784,5168,2632,2376,4272,1348,674,277,139,55,79],
  #[7168,6656,5504,3392,4992,2880,4264,2132,60,1074,525,171,87],
  #[5632,5376,224,6784,6528,6660,6404,1052,594,297,2179,1144,123],
  #[5376,3200,4864,2688,7232,6720,432,4170,2117,1068,531,314,181],
  #[6656,6400,5632,5376,2240,1216,4656,4400,650,325,2092,1043,207],
  #[1344,672,7680,4880,3208,7170,6657,4370,2185,78,53,372,236],
  #[3328,2816,5136,4624,140,7296,6784,368,4227,1098,549,99,364],
  #[3584,388,98,2880,1696,6164,5132,6162,5130,4121,337,169,992],
  #[6528,6432,1856,1808,4296,1218,2100,561,15,6284,6188,1603,1555],
  #[5632,448,5280,4688,3336,2820,3082,2566,4146,169,85,4336,2317],
  #[4416,2208,2832,5264,108,5138,2577,778,1157,5316,2856,5190,2601],
  #[4360,2180,1090,545,480,3096,4628,4626,3089,3272,4900,4898,3265],
  #[14848,14592,13824,13568,10432,9408,4656,4400,650,325,2092,1043,207,63],
  #[12608,10432,12576,10400,1920,1100,547,4122,2069,14416,14384,1802,1669,1551],
  #[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279],
  #[300,312,593,579,1158,3587,3340,2832,4291,4268,4208,4320,3840],
  #[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193],
  #[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85]]
def sources : Array (Array Nat) := #[
  #[938,7169,1448,6149,2720,4117,5504,85,2117,5137,582,282,618],
  #[938,3073,1448,6149,2720,4117,5504,85,2117,1041,582,282,104],
  #[938,7169,1448,6149,2720,4117,4480,85,2117,5137,518,282,618],
  #[938,3073,1448,6149,2720,4117,4480,85,2117,1041,518,282,104],
  #[938,7169,1448,6149,2720,4117,4992,85,2117,1105,518,282,106],
  #[426,3585,936,7173,5280,2069,2432,85,5189,4102,282,106,792],
  #[426,1537,936,7173,3232,4117,4480,85,3141,2054,282,792,104],
  #[426,3585,936,7173,1696,6165,6528,85,1093,4118,282,106,616],
  #[426,3585,1704,6149,2464,4117,4736,85,1553,326,4358,26,1128],
  #[426,3585,1704,6149,2464,4117,6784,85,1553,326,4358,90,1128],
  #[426,3585,680,5125,1440,4117,4736,2133,2577,326,26,4482,2152],
  #[938,7169,1192,6149,2464,4117,4992,85,1105,3137,774,538,106],
  #[426,1537,680,6149,6816,1045,2432,85,577,278,4130,88,1048],
  #[426,1537,680,6149,6816,1045,3456,85,577,278,4194,88,1048],
  #[426,3585,680,5125,5280,2069,2432,85,1601,4358,282,98,536],
  #[426,1537,680,6149,6304,1045,3456,85,577,262,4194,88,1048],
  #[426,1537,680,6149,6304,1045,3456,85,577,6406,4194,600,1560],
  #[938,7169,1192,6149,2336,21,4736,69,1041,1089,774,26,74],
  #[938,3073,1192,2053,6432,21,2688,4165,1041,5185,774,90,656],
  #[170,1793,424,2565,4384,1045,2688,4165,2070,74,4130,328,1168],
  #[426,1537,6696,1029,3232,21,1792,529,6209,198,4186,276,1284],
  #[426,1537,6696,1029,2208,21,1792,529,6209,198,4170,276,1284],
  #[426,1537,6184,517,2208,21,1792,1041,6209,4170,194,276,772],
  #[170,769,1320,517,2720,21,6400,273,198,4122,6148,1104,1600],
  #[170,769,3112,261,5280,21,7168,529,2058,4226,84,324,592],
  #[170,1793,808,3077,3232,4117,5504,593,2118,4230,90,4376,2656],
  #[938,7169,3496,12293,4768,8213,9600,85,4165,3089,582,8710,282,2152],
  #[938,7169,1448,10245,2720,8213,9600,4181,6213,5137,582,282,9090,4200],
  #[426,1537,6696,1029,11424,21,1792,529,14401,8390,4186,276,1284,784],
  #[426,1537,6696,1029,10400,21,1792,529,14401,8390,4170,276,1284,784],
  #[426,1537,6184,517,10400,21,1792,1041,14401,4170,8386,276,772,1296],
  #[170,769,3112,261,5280,21,15360,529,10250,12418,84,324,592,832]]
def completions : Array (Array Nat) := #[
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[170,833,296,3077,3360,597,3234,833,150,3234,600,600],
  #[],
  #[],
  #[],
  #[],
  #[490,3585,616,3077,3552,21,21,529,529,390,26,26],
  #[],
  #[74,897,200,1813,2216,1872,2085,1046,2090,2090,2216,1872],
  #[],
  #[202,785,3336,533,3178,912,785,3105,102,3178,660,660],
  #[210,781,3186,3186,781,908,781,3105,3186,3186,908,908],
  #[],
  #[3670,425,425,3670,425,3670,425,3670,3670,425,425,425],
  #[],
  #[],
  #[],
  #[],
  #[74,401,1672,277,3626,464,3617,2086,3626,340,340,464],
  #[106,389,3642,389,452,389,3601,3642,3642,452,452,452],
  #[3882,213,3882,213,3882,213,3882,3882,213,213,213,213]]
def images : Array (Array Nat) := #[
  #[12,2,10,0,8,1,6,5,3,4,7,9,11],
  #[12,2,10,0,8,1,6,5,3,4,7,9,11],
  #[12,2,10,0,8,1,6,5,3,4,7,9,11],
  #[12,2,10,0,8,1,6,5,3,4,7,9,11],
  #[0,8,1,7,4,9,6,13,11,14,2,3,5],
  #[9,7,10,12,8,3,6,2,11,5,0,4,1],
  #[9,7,10,11,8,2,4,3,12,5,0,1,6],
  #[9,7,10,12,6,11,8,2,3,5,4,0,1],
  #[11,5,12,1,9,0,7,2,4,6,3,8,10],
  #[11,5,12,1,9,0,7,2,4,6,3,8,10],
  #[13,2,11,3,6,1,4,9,0,8,5,12,7],
  #[0,7,2,8,4,10,6,14,13,11,1,3,5],
  #[0,1,2,3,4,5,6,5,7,8,9,10,11],
  #[11,1,4,8,12,9,5,10,3,7,6,2,0],
  #[13,0,11,9,7,1,5,3,2,8,12,6,4],
  #[10,0,6,7,12,3,8,5,1,11,9,4,2],
  #[10,0,6,7,12,3,8,5,1,11,9,4,2],
  #[0,1,2,3,4,5,4,6,7,8,9,10,11],
  #[12,2,8,4,6,5,10,1,3,0,9,7,11],
  #[0,1,2,3,4,3,5,6,7,8,9,10,11],
  #[1,7,4,9,6,13,8,11,2,3,5,14,10],
  #[0,1,2,3,4,3,5,6,7,8,9,10,11],
  #[0,1,2,1,3,4,5,6,7,8,9,10,11],
  #[12,2,6,3,8,5,10,4,7,9,11,1,0],
  #[0,1,0,2,3,4,5,6,7,8,9,10,11],
  #[0,1,7,8,4,12,10,5,2,6,9,3,11],
  #[12,6,13,0,8,1,10,3,2,7,5,4,9,11],
  #[13,2,11,3,6,1,4,9,10,0,8,5,12,7],
  #[1,7,4,9,6,13,8,11,2,3,5,14,10,12],
  #[0,1,2,3,4,3,5,1,6,7,8,9,10,11],
  #[0,1,2,1,2,3,4,5,6,7,8,9,10,11],
  #[0,1,0,1,2,3,4,5,6,7,8,9,10,11]]
def indexes : Array Nat := #[0,0,0,0,18,9,9,9,1,1,14,18,19,14,14,0,0,19,0,19,18,19,19,0,19,17,13,14,18,19,19,19]
def atRow (A : Array (Array Nat)) (k : Nat) (i j : Nat) : Bool :=
  (((A[k]?).getD #[])[i]?).getD 0 |>.testBit j

def S (k : Fin 32) (i j : Fin 14) : Bool := atRow sources k.val i.val j.val
def T (k : Fin 32) (i j : Fin 12) : Bool := atRow completions k.val i.val j.val
def idx (k : Fin 32) : Nat := (indexes[k.val]?).getD 19
def img (k : Fin 32) (i : Fin 14) : Nat := (((images[k.val]?).getD #[])[i.val]?).getD 0
def smallMap (k : Fin 32) (i : Fin 14) : Fin 12 :=
  ⟨img k i % 12, Nat.mod_lt _ (by decide)⟩
def bigMap (k : Fin 32) (i : Fin 14) : Fin 16 :=
  ⟨img k i % 16, Nat.mod_lt _ (by decide)⟩

def Cert (k : Fin 32) : Prop :=
  if idx k < 19 then
    ∀ i j : Fin 14, S k i j = true →
      atRow hosts (idx k) (bigMap k i).val (bigMap k j).val = true
  else
    ((∀ i, T k i i = false) ∧ (∀ i j, T k i j = T k j i) ∧
      (∀ i j, i ≠ j → (T k i j = false ↔ ∃ z, T k i z = true ∧ T k j z = true))) ∧
    (∀ i j, S k i j = true → T k (smallMap k i) (smallMap k j) = true)

instance certDecidable (k : Fin 32) : Decidable (Cert k) := by
  unfold Cert
  split <;> infer_instance

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 6000 in
theorem checked : ∀ k : Fin 32, Cert k := by decide +kernel

end E128H1

/- Lifting the checked terminal certificates and completing smaller triangle-free targets. -/
namespace E128H1
abbrev Rel12 := Fin 12 → Fin 12 → Prop
def Safe (R : Rel12) : Prop :=
  (∀ i, ¬ R i i) ∧ (∀ i j, R i j → R j i) ∧
  ∀ i j z, R i j → R i z → R j z → False

def Enlarged (R : Rel12) (a b i j : Fin 12) : Prop :=
  R i j ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a)

set_option maxHeartbeats 800000 in
theorem enlarged_safe (R : Rel12) (a b : Fin 12) (h : Safe R) (hab : a ≠ b)
    (hn : ¬ ∃ z, R a z ∧ R b z) : Safe (Enlarged R a b) := by
  rcases h with ⟨irr, sym, tf⟩
  unfold Safe Enlarged
  refine ⟨?_, ?_, ?_⟩
  · intro i
    grind
  · intro i j
    grind
  · intro i j z
    grind

def Saturated (R : Rel12) (i j : Fin 12) : Prop :=
  i = j ∨ R i j ∨ ∃ z, R i z ∧ R j z

theorem fill_aux (L : List (Fin 12 × Fin 12)) (R : Rel12) (hr : Safe R) :
    ∃ Q : Rel12, Safe Q ∧ (∀ i j, R i j → Q i j) ∧
    ∀ p ∈ L, Saturated Q p.1 p.2 := by
  classical
  induction L with
  | nil => exact ⟨R, hr, fun _ _ x => x, by simp⟩
  | cons p L ih =>
    obtain ⟨Q, hq, hrq, hl⟩ := ih
    by_cases hp : Saturated Q p.1 p.2
    · refine ⟨Q, hq, hrq, ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with eq | ht
      · subst t
        exact hp
      · exact hl t ht
    · have ne : p.1 ≠ p.2 := fun e => hp (Or.inl e)
      have hn : ¬ ∃ z, Q p.1 z ∧ Q p.2 z := fun c => hp (Or.inr (Or.inr c))
      refine ⟨Enlarged Q p.1 p.2, enlarged_safe Q _ _ hq ne hn,
        fun i j hij => Or.inl (hrq i j hij), ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with eq | ht
      · subst t
        exact Or.inr (Or.inl (Or.inr (Or.inl ⟨rfl,rfl⟩)))
      · rcases hl t ht with same | edge | ⟨z,hz,hz'⟩
        · exact Or.inl same
        · exact Or.inr (Or.inl (Or.inl edge))
        · exact Or.inr (Or.inr ⟨z, Or.inl hz, Or.inl hz'⟩)

def pairs := (List.finRange 12).flatMap fun i => (List.finRange 12).map fun j => (i,j)
theorem all_pairs : ∀ i j : Fin 12, (i,j) ∈ pairs := by decide +kernel

def Goal {U : Type} (E : U → U → Prop) : Prop :=
 (∃ A : (Fin 12→Fin 12→Bool),((∀i,A i i=false) ∧ (∀i j,A i j=A j i) ∧ (∀i j,i ≠ j → (A i j=false ↔ ∃ z,A i z=true ∧ A j z=true))) ∧ ∃ f : U→ Fin 12,∀x y,E x y → A (f x) (f y)=true) ∨
 ∃ k : Fin 19,∃ f : U→ Fin 16,∀ u v,E u v → (((((#[#[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63],#[7680,7424,6784,5168,2632,2376,4272,1348,674,277,139,55,79],#[7168,6656,5504,3392,4992,2880,4264,2132,60,1074,525,171,87],#[5632,5376,224,6784,6528,6660,6404,1052,594,297,2179,1144,123],#[5376,3200,4864,2688,7232,6720,432,4170,2117,1068,531,314,181],#[6656,6400,5632,5376,2240,1216,4656,4400,650,325,2092,1043,207],#[1344,672,7680,4880,3208,7170,6657,4370,2185,78,53,372,236],#[3328,2816,5136,4624,140,7296,6784,368,4227,1098,549,99,364],#[3584,388,98,2880,1696,6164,5132,6162,5130,4121,337,169,992],#[6528,6432,1856,1808,4296,1218,2100,561,15,6284,6188,1603,1555],#[5632,448,5280,4688,3336,2820,3082,2566,4146,169,85,4336,2317],#[4416,2208,2832,5264,108,5138,2577,778,1157,5316,2856,5190,2601],#[4360,2180,1090,545,480,3096,4628,4626,3089,3272,4900,4898,3265],#[14848,14592,13824,13568,10432,9408,4656,4400,650,325,2092,1043,207,63],#[12608,10432,12576,10400,1920,1100,547,4122,2069,14416,14384,1802,1669,1551],#[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279],#[300,312,593,579,1158,3587,3340,2832,4291,4268,4208,4320,3840],#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193],#[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85]] : Array (Array Nat))[k.val]?).getD #[])[(f u).val]?).getD 0).testBit (f v).val=true

def Reduced {U : Type} (E : U → U → Prop) : Prop :=
  (∃ R : Rel12, Safe R ∧ ∃ f : U → Fin 12, ∀ x y, E x y → R (f x) (f y)) ∨
  ∃ k : Fin 32, ∃ f : U → Fin 14, ∀ x y, E x y → S k (f x) (f y) = true

theorem lift {U : Type} (E : U → U → Prop) (hr : Reduced E) : Goal E := by
  classical
  rcases hr with ⟨R, hR, f, hf⟩ | ⟨k, f, hf⟩
  · obtain ⟨Q, ⟨irr,sym,tf⟩, hRQ, hs⟩ := fill_aux pairs R hR
    left
    refine ⟨fun i j => decide (Q i j), ⟨?_, ?_, ?_⟩, f, ?_⟩
    · intro i
      exact decide_eq_false (irr i)
    · intro i j
      have eq : Q i j = Q j i := propext ⟨sym i j,sym j i⟩
      simp only [eq]
    · intro i j ne
      simp only [decide_eq_false_iff_not, decide_eq_true_eq]
      constructor
      · intro h
        exact ((hs (i,j) (all_pairs i j)).resolve_left ne).resolve_left h
      · rintro ⟨z,hi,hj⟩ e
        exact tf i j z e hi hj
    · intro x y e
      exact decide_eq_true (hRQ _ _ (hf x y e))
  · have hc := checked k
    unfold Cert at hc
    by_cases hk : idx k < 19
    · rw [if_pos hk] at hc
      exact Or.inr ⟨⟨idx k, hk⟩, fun x => bigMap k (f x), fun x y e => hc _ _ (hf x y e)⟩
    · rw [if_neg hk] at hc
      exact Or.inl ⟨T k, hc.1, fun x => smallMap k (f x), fun x y e => hc.2 _ _ (hf x y e)⟩

end E128H1

/- Reduction to induced subgraphs whose open neighborhoods form an antichain. -/
namespace E128H1

variable {U : Type} [Fintype U] [DecidableEq U] (G : SimpleGraph U)

def AntichainRows (s : Finset U) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, (∀ z ∈ s, G.Adj a z → G.Adj b z) → a = b

def InducedRows (s : Finset U) (x y : ↥s) : Prop := G.Adj x.val y.val

theorem fold_to_antichain :
    ∃ (s : Finset U) (f : U → ↥s),
      (∀ x y, G.Adj x y → G.Adj (f x).val (f y).val) ∧ AntichainRows G s := by
  classical
  let P := fun s : Finset U => ∃ f : U → U, (∀ x, f x ∈ s) ∧
    (∀ x y, G.Adj x y → G.Adj (f x) (f y))
  let F := Finset.univ.filter P
  have hF : F.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, id, fun x => Finset.mem_univ x, fun _ _ h => h⟩⟩
  obtain ⟨s, hmem, hmin⟩ := F.exists_min_image (fun s => s.card) hF
  have hp : P s := (Finset.mem_filter.mp hmem).2
  obtain ⟨f,hf,he⟩ := hp
  refine ⟨s, fun x => ⟨f x, hf x⟩, he, ?_⟩
  intro a ha b hb hsub
  by_contra hne
  let g := fun x => if x = a then b else x
  have gm : ∀ x ∈ s, g x ∈ s.erase a := by
    intro x hx
    by_cases h : x = a
    · exact Finset.mem_erase.mpr (by simpa only [g, if_pos h] using And.intro (Ne.symm hne) hb)
    · exact Finset.mem_erase.mpr (by simpa only [g, if_neg h] using And.intro h hx)
  have ge : ∀ x y, y ∈ s → G.Adj x y → G.Adj (g x) y := by
    intro x y hy h
    by_cases e : x = a
    · subst x
      simpa only [g, if_pos rfl] using hsub y hy h
    · simpa only [g, if_neg e] using h
  have small : s.erase a ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => g (f x),
      fun x => gm _ (hf x), ?_⟩
    intro x y h
    have hx := ge _ _ (hf y) (he x y h)
    exact (ge _ _ (Finset.mem_of_mem_erase (gm _ (hf x))) hx.symm).symm
  exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem ha)) (hmin _ small)

omit [Fintype U] in
theorem small_induced (ht : G.CliqueFree 3) (s : Finset U) (hs : s.card ≤ 12) :
    Reduced (InducedRows G s) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥s) (β := Fin 12)
    (by simpa using hs)
  let R : Rel12 := fun i j => ∃ x y : ↥s, e x = i ∧ e y = j ∧ G.Adj x.val y.val
  left
  refine ⟨R, ⟨?_,?_,?_⟩, e, fun x y h => ⟨x, y, rfl, rfl, h⟩⟩
  · rintro i ⟨x,y,hx,hy,h⟩
    exact h.ne (congrArg Subtype.val (e.injective (hx.trans hy.symm)))
  · rintro i j ⟨x,y,hx,hy,h⟩
    exact ⟨y,x,hy,hx,h.symm⟩
  · rintro i j z ⟨a,b,ha,hb,hab⟩ ⟨a',c,ha',hc,hac⟩ ⟨b',c',hb',hc',hbc⟩
    have ea : a' = a := e.injective (ha'.trans ha.symm)
    have eb : b' = b := e.injective (hb'.trans hb.symm)
    have ec : c' = c := e.injective (hc'.trans hc.symm)
    subst a'
    subst b'
    subst c'
    exact ht {a.val,b.val,c.val} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩)

theorem reduce_to_large_antichains (ht : G.CliqueFree 3)
    (large : ∀ s : Finset U, 13 ≤ s.card → AntichainRows G s → Reduced (InducedRows G s)) :
    Reduced G.Adj := by
  obtain ⟨s,f,hf,ha⟩ := fold_to_antichain G
  have r : Reduced (InducedRows G s) := by
    by_cases h : s.card ≤ 12
    · exact small_induced G ht s h
    · exact large s (Nat.lt_of_not_ge h) ha
  rcases r with ⟨R,hR,g,hg⟩ | ⟨k,g,hg⟩
  · exact Or.inl ⟨R,hR,fun x => g (f x), fun x y h => hg (f x) (f y) (hf _ _ h)⟩
  · exact Or.inr ⟨k,fun x => g (f x),fun x y h => hg (f x) (f y) (hf _ _ h)⟩

end E128H1

/- A compact, finite verifier for invertible pivots and the final compatible-label test. -/
namespace Pivot
def allN : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k+1, p => allN k p && p k
def sumZ : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k+1, f => sumZ k f + f k
def z (v : Bool) : Int := if v then 1 else 0
def field (x w i : Nat) := (x >>> (w*i)) % 2^w
structure Shape where
  n : Nat
  g : Nat
def sh (tab k : Nat) : Shape := ⟨field (tab >>> (173*k)) 4 0, (tab >>> (173*k+4)) % (2^169)⟩
def row (a : Shape) (i : Nat) := field a.g 13 i
def edge (a : Shape) (i j : Nat) := (row a i).testBit j
structure Data where
  d : Nat
  c : Nat
  q : Nat
  m : Nat
  xs : Nat
  w : Nat
  t : Nat

def inv (a : Shape) (p : Data) (i j : Nat) : Int :=
  Int.ofNat (field p.c 6 (a.n*i+j)) - 32
def neg (a : Shape) (p : Data) (i j : Nat) : Int :=
  Int.ofNat (field p.q 8 (a.n*i+j)) - 128
def ax (a : Shape) (v : Nat → Int) (i : Nat) : Int :=
  sumZ a.n fun j => if edge a i j then v j else 0
def negGram (a : Shape) (p : Data) (i j : Nat) :=
  sumZ a.n fun k => neg a p i k * ax a (neg a p j) k
def inverseOK (a : Shape) (p : Data) : Bool :=
  decide (0 < p.d) && allN a.n fun i => allN a.n fun j =>
    decide (ax a (fun k => inv a p k j) i = if i = j then (p.d : Int) else 0)
def negativeOK (a : Shape) (p : Data) : Bool :=
  allN 4 fun i => allN 4 fun j =>
    let v := negGram a p i j
    if i = j then decide (v < 0) else decide (v = 0)
def front (a : Shape) (p : Data) := inverseOK a p && (p.q == 0 || negativeOK a p)

def masks (a : Shape) : Nat → List Nat
  | 0 => [0]
  | k+1 =>
    let L := masks a k
    L ++ (L.filter fun x => (x &&& row a k) == 0).map (fun x => 2^k+x)
def dot (a : Shape) (m : Nat) (v : Nat → Int) :=
  sumZ a.n (fun i => if m.testBit i then v i else 0)
def b (a : Shape) (p : Data) (m l : Nat) : Int :=
  dot a m (fun i => dot a l (inv a p i))
def labels (p : Data) (i : Nat) := field p.xs 13 i
def mark (a : Shape) (p : Data) (m : Nat) :=
  if b a p m m = 0 then m == 0 || (List.range p.m).any (fun i => labels p i == m) else true
def roots (a : Shape) (p : Data) :=
  (masks a a.n).filter (fun m => decide (b a p m m = 0))
def task1 (a : Shape) (p : Data) (m : Nat) :=
  let v := b a p m m
  decide (v ≠ 0) && (p.q == 0 || decide (v < 0))
def singles (a : Shape) (p : Data) :=
  ((masks a a.n).filter (task1 a p)).map fun m => (m,m,false)
def task2 (a : Shape) (p : Data) (m l : Nat) (e : Bool) : Bool :=
  decide (l ≤ m) && (!e || (m &&& l) == 0) && decide (b a p m l ≠ z e * p.d)
def pairs (a : Shape) (p : Data) :=
  if p.q = 0 then
    let R := roots a p
    R.flatMap fun m => R.flatMap fun l =>
      ([false,true].filter (task2 a p m l)).map (fun e => (m,l,e))
  else []
def aug (a : Shape) (m l : Nat) (e : Bool) (i j : Nat) : Bool :=
  if i < a.n then
    if j < a.n then edge a i j else if j = a.n then m.testBit i else l.testBit i
  else if j < a.n then
    if i = a.n then m.testBit j else l.testBit j
  else (decide (i = a.n) != decide (j = a.n)) && e
def dst (w : Nat) := w % 512
def idx (w i : Nat) := field (w >>> 9) 4 i
def move (tab : Nat) (a : Shape) (u : Nat × Nat × Bool) (w : Nat) :=
  let h := sh tab (dst w)
  decide (dst w < 405) && decide (a.n < h.n) &&
  allN h.n fun i => allN h.n fun j =>
    edge h i j == aug a u.1 u.2.1 u.2.2 (idx w i) (idx w j)
def motions (tab : Nat) (a : Shape) : List (Nat × Nat × Bool) → Nat → Bool
  | [], _ => true
  | u :: us,w => move tab a u w && motions tab a us (w >>> 61)
def transOK (tab : Nat) (a : Shape) (p : Data) :=
  (masks a a.n).all (mark a p) && motions tab a (singles a p ++ pairs a p) p.w

def bits (p : Data) (i : Nat) := field p.xs 13 i
def link (a : Shape) (p : Data) (i j : Nat) :=
  b a p (bits p i) (bits p j)
def maskOf : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k+1, P => maskOf k P + if P k then 2^k else 0
def edgeSet (a : Shape) (p : Data) (i : Nat) : Nat :=
  maskOf p.m fun j => decide (link a p i j = (p.d : Int))
def coexist (a : Shape) (p : Data) (i : Nat) : Nat :=
  maskOf p.m fun j => decide (link a p i j = 0) ||
    (decide (link a p i j = (p.d : Int)) && ((bits p i &&& bits p j) == 0))
def sel (n v : Nat) := (List.range n).filter (fun i => v.testBit i)
def host (t : Nat) : Fin 32 := ⟨t % 32,Nat.mod_lt _ (by decide)⟩
def image (t i : Nat) : Fin 14 := ⟨field (t >>> 5) 4 i % 14,Nat.mod_lt _ (by decide)⟩
def maps (a : Shape) (p : Data) (H t : Nat) :=
  let V := sel p.m H
  V.all fun i => V.all fun j =>
    !(edgeSet a p i).testBit j || E128H1.S (host t) (image t i) (image t j)
def close (a : Shape) (p : Data) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_ => false
  | fuel+1,L,H,t =>
    let i := (t >>> 3) % 128
    let j := (t >>> 10) % 128
    let k := (t >>> 17) % 128
    let E := edgeSet a p
    match t % 8 with
    | 0 => decide ((sel p.m H).length < 13)
    | 1 => L.testBit i && L.testBit j && (i != j) && (((H &&& E i) ||| E j) == E j)
    | 2 => maps a p H (t >>> 3)
    | 3 => L.testBit i && L.testBit j && L.testBit k &&
           (E i).testBit j && (E j).testBit k && (E i).testBit k
    | 4 => close a p fuel L (H ^^^ (1 <<< i)) (t >>> 26) &&
           close a p fuel (L ||| (1 <<< i)) (H &&& coexist a p i) (t >>> (26 + ((t >>> 10) % 65536)))
    | 5 => L.testBit i && decide (6 < (sel p.m (L &&& E i)).length)
    | _ => false
def headed (a : Shape) (p : Data) : Bool :=
  decide (a.n ≤ p.m) && allN a.n (fun i => labels p i == row a i) &&
    allN p.m (fun i => allN p.m (fun j => (labels p i != labels p j) || i == j))
def tailOK (a : Shape) (p : Data) :=
  headed a p && close a p 80 (2^a.n - 1) (2^p.m - 1) p.t
def checks (tab k : Nat) (p : Data) :=
  let a := sh tab k
  front a p && transOK tab a p && tailOK a p
end Pivot

/- Completeness for enumeration of the independent masks and all valid moves. -/
namespace Pivot
variable {a : Shape} {p : Data} {tab k : Nat}

theorem allN_spec {P : Nat → Bool} (h : allN k P = true) (i : Nat) (hi : i < k) :
    P i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [allN,Bool.and_eq_true] at h
    by_cases e : i = k
    · exact e.symm ▸ h.2
    · exact ih h.1 (by omega)

theorem mask_lt (P : Nat → Bool) : maskOf k P < 2^k := by
  induction k with
  | zero => simp [maskOf]
  | succ k ih =>
    rw [maskOf,Nat.pow_succ]
    split <;> omega

theorem mask_at (P : Nat → Bool) (i : Nat) (hi : i < k) :
    (maskOf k P).testBit i = P i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [maskOf]
    have h := mask_lt (k := k) P
    by_cases e : i = k
    · subst i
      cases hp : P k
      · simp [Nat.testBit_lt_two_pow h]
      · rw [if_pos rfl,Nat.add_comm,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow h]
        rfl
    · have lt : i < k := by omega
      split
      · rw [Nat.add_comm,Nat.testBit_two_pow_add_gt lt,ih lt]
      · simpa only [Nat.add_zero] using ih lt

theorem mask_beyond (P : Nat → Bool) (i : Nat) (hi : k ≤ i) :
    (maskOf k P).testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mask_lt P) (Nat.pow_le_pow_right (by decide) hi))

theorem disjoint (x y : Nat) (h : ∀ i, x.testBit i = true → y.testBit i = false) :
    x &&& y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  cases hx : x.testBit i
  · rfl
  · exact h i hx

theorem in_masks (P : Nat → Bool)
    (h : ∀ i, i < k → P i = true → ∀ j, j < i → P j = true → edge a i j = false) :
    maskOf k P ∈ masks a k := by
  induction k with
  | zero => simp [masks,maskOf]
  | succ k ih =>
    have mem := ih (fun i hi => h i (by omega))
    rw [masks,maskOf]
    split
    next e =>
      apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨maskOf k P,List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr ?_⟩,Nat.add_comm _ _⟩
      apply disjoint
      intro j hj
      by_cases hjk : j < k
      · rw [mask_at P j hjk] at hj
        exact h k (by omega) e j hjk hj
      · rw [mask_beyond P j (by omega)] at hj
        contradiction
    next => exact List.mem_append_left _ mem

theorem motion {L : List (Nat × Nat × Bool)} {w : Nat}
    (h : motions tab a L w = true) {u : Nat × Nat × Bool} (hu : u ∈ L) :
    ∃ v, move tab a u v = true := by
  induction L generalizing w with
  | nil => contradiction
  | cons v L ih =>
    rw [motions,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hu with rfl | hr
    · exact ⟨_,h.1⟩
    · exact ih h.2 hr

theorem marked {m : Nat} (h : transOK tab a p = true) (mem : m ∈ masks a a.n)
    (hb : b a p m m = 0) (ne : m ≠ 0) : ∃ i, i < p.m ∧ labels p i = m := by
  have e := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp h).1 m mem
  simpa [mark,hb,ne,List.any_eq_true] using e

theorem single_move {m : Nat} (h : transOK tab a p = true) (mem : m ∈ masks a a.n)
    (nz : b a p m m ≠ 0) (good : p.q = 0 ∨ b a p m m < 0) :
    ∃ w, move tab a (m,m,false) w = true := by
  apply motion ((Bool.and_eq_true _ _).mp h).2
  apply List.mem_append.mpr
  left
  apply List.mem_map.mpr
  exact ⟨m,List.mem_filter.mpr ⟨mem,by simp [task1,nz,good]⟩,rfl⟩

theorem pair_move {m l : Nat} {e : Bool} (h : transOK tab a p = true)
    (mem : m ∈ masks a a.n) (mem' : l ∈ masks a a.n)
    (z1 : b a p m m = 0) (z2 : b a p l l = 0) (hp : p.q = 0)
    (le : l ≤ m) (ind : e = true → m &&& l = 0) (ne : b a p m l ≠ z e * p.d) :
    ∃ w, move tab a (m,l,e) w = true := by
  apply motion ((Bool.and_eq_true _ _).mp h).2
  apply List.mem_append.mpr
  right
  rw [pairs,if_pos hp]
  apply List.mem_flatMap.mpr
  refine ⟨m,List.mem_filter.mpr ⟨mem,decide_eq_true z1⟩,List.mem_flatMap.mpr ?_⟩
  refine ⟨l,List.mem_filter.mpr ⟨mem',decide_eq_true z2⟩,List.mem_map.mpr ?_⟩
  refine ⟨e,List.mem_filter.mpr ⟨by cases e <;> simp,?_⟩,rfl⟩
  cases e <;> simp_all [task2]

end Pivot

/- A successful decision tree suffices on every antichain input. -/
namespace Pivot
variable {U : Type} {R : U → U → Bool} {a : Shape} {p : Data}

def Goal (R : U → U → Bool) : Prop :=
  ∃ k : Fin 32, ∃ f : U → Fin 14, ∀ x y, R x y = true → E128H1.S k (f x) (f y) = true

structure Law (R : U → U → Bool) : Prop where
  symm : ∀ x y, R x y = R y x
  loop : ∀ x, R x x = false
  tri : ∀ x y w, R x y = true → R y w = true → R x w = false
  anti : ∀ x y, (∀ w, R x w = true → R y w = true) → x = y
  other : ∀ x : U, ∃ y, x ≠ y
  large : ∀ (tag : U → Nat) (n H : Nat), Function.Injective tag →
    (∀ x, tag x ∈ sel n H) → 13 ≤ (sel n H).length
  deg : ∀ (x : U) (tag : U → Nat) (n H : Nat),
    (∀ i ∈ sel n H, ∃ y, tag y = i ∧ R x y = true) → (sel n H).length ≤ 6

structure Realized (R : U → U → Bool) (a : Shape) (p : Data) (tag : U → Nat) : Prop where
  bound : ∀ x, tag x < p.m
  inj : Function.Injective tag
  links : ∀ x y, (edgeSet a p (tag x)).testBit (tag y) = R x y
  ok : ∀ x y, (coexist a p (tag x)).testBit (tag y) = true

variable {tag : U → Nat}

theorem trans_subset {H A B i : Nat} (h : ((H &&& A) ||| B) = B)
    (hi : H.testBit i = true) (ha : A.testBit i = true) : B.testBit i = true := by
  have eq := congrArg (fun t => Nat.testBit t i) h
  simpa [Nat.testBit_or,Nat.testBit_and,hi,ha] using eq.symm

theorem dom_absurd (hr : Law R) (r : Realized R a p tag) (x y : U) {H : Nat}
    (upper : ∀ v, H.testBit (tag v) = true)
    (ne : tag x ≠ tag y)
    (sub : ((H &&& edgeSet a p (tag x)) ||| edgeSet a p (tag y)) = edgeSet a p (tag y)) :
    False := by
  apply ne
  apply congrArg tag
  apply hr.anti
  intro w hw
  rw [← r.links] at hw ⊢
  exact trans_subset sub (upper w) hw

theorem tag_in (r : Realized R a p tag) {H : Nat} (upper : ∀ x, H.testBit (tag x) = true)
    (x : U) : tag x ∈ sel p.m H :=
  List.mem_filter.mpr ⟨List.mem_range.mpr (r.bound x),upper x⟩

theorem maps_goal (r : Realized R a p tag) {H t : Nat} (upper : ∀ x, H.testBit (tag x) = true)
    (h : maps a p H t = true) : Goal R := by
  refine ⟨host t,fun x => image t (tag x),?_⟩
  intro x y hxy
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h _ (tag_in r upper x)) _ (tag_in r upper y)
  simpa [r.links,hxy] using hh

theorem close_sound (hr : Law R) (r : Realized R a p tag) {fuel L H t : Nat}
    (lower : ∀ i, L.testBit i = true → ∃ x, tag x = i)
    (upper : ∀ x, H.testBit (tag x) = true)
    (h : close a p fuel L H t = true) : Goal R := by
  induction fuel generalizing L H t with
  | zero => simp [close] at h
  | succ fuel ih =>
    rw [close] at h
    split at h
    · exact ((Nat.not_lt.mpr (hr.large tag p.m H r.inj (tag_in r upper))) (of_decide_eq_true h)).elim
    · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
      obtain ⟨⟨⟨li,lj⟩,ne⟩,sub⟩ := h
      obtain ⟨x,hx⟩ := lower _ li
      obtain ⟨y,hy⟩ := lower _ lj
      rw [← hx,← hy] at ne sub
      exact (dom_absurd hr r x y upper ne sub).elim
    · exact maps_goal r upper h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨li,lj⟩,lk⟩,ij⟩,jk⟩,ik⟩ := h
      obtain ⟨x,hx⟩ := lower _ li
      obtain ⟨y,hy⟩ := lower _ lj
      obtain ⟨w,hw⟩ := lower _ lk
      rw [← hx,← hy,r.links] at ij
      rw [← hy,← hw,r.links] at jk
      rw [← hx,← hw,r.links,hr.tri x y w ij jk] at ik
      contradiction
    · rw [Bool.and_eq_true] at h
      by_cases used : ∃ x, tag x = (t >>> 3) % 128
      · refine ih ?_ ?_ h.2
        · intro j hj
          rw [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true] at hj
          rcases hj with hj | hj
          · exact lower j hj
          · exact (of_decide_eq_true hj) ▸ used
        · obtain ⟨x,hx⟩ := used
          intro y
          rw [Nat.testBit_and,upper,← hx,r.ok]
          rfl
      · refine ih lower ?_ h.1
        intro y
        have e : (t >>> 3) % 128 ≠ tag y := fun h => used ⟨y,h.symm⟩
        simp [Nat.testBit_xor,Nat.one_shiftLeft,upper,e]
    · rw [Bool.and_eq_true] at h
      obtain ⟨x,hx⟩ := lower _ h.1
      apply False.elim
      apply Nat.not_lt_of_le (hr.deg x tag p.m _ ?_) (of_decide_eq_true h.2)
      intro j hj
      have hj' := (List.mem_filter.mp hj).2
      rw [Nat.testBit_and,Bool.and_eq_true] at hj'
      obtain ⟨y,hy⟩ := lower _ hj'.1
      refine ⟨y,hy,?_⟩
      rw [← r.links,hx,hy]
      exact hj'.2
    · contradiction

end Pivot

/- Induction on the remaining order budget of the finite catalogue. -/
namespace Pivot
variable {U : Type} {R : U → U → Bool} {a : Shape} {p : Data} {tab : Nat}

def Fits (R : U → U → Bool) (a : Shape) (f : Fin a.n → U) : Prop :=
  ∀ i j, edge a i.val j.val = R (f i) (f j)

def col (R : U → U → Bool) (a : Shape) (f : Fin a.n → U) (x : U) : Nat :=
  maskOf a.n fun i => if h : i < a.n then R x (f ⟨i,h⟩) else false

variable {f : Fin a.n → U}

theorem col_at (x : U) (i : Fin a.n) :
    (col R a f x).testBit i.val = R x (f i) := by
  unfold col
  rw [mask_at _ _ i.isLt,dif_pos i.isLt]

theorem col_in (hr : Law R) (hf : Fits R a f) (x : U) :
    col R a f x ∈ masks a a.n := by
  apply in_masks
  intro i hi hi' j hj hj'
  have hjn := Nat.lt_trans hj hi
  rw [dif_pos hi] at hi'
  rw [dif_pos hjn] at hj'
  rw [hr.symm] at hi'
  rw [hf ⟨i,hi⟩ ⟨j,hjn⟩]
  exact hr.tri _ x _ hi' hj'

theorem col_old (hf : Fits R a f) {i : Nat} (hi : i < a.n)
    (bound : row a i < 2 ^ a.n) : col R a f (f ⟨i,hi⟩) = row a i := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < a.n
  · exact (col_at _ ⟨j,hj⟩).trans (hf _ _).symm
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj)))]
    exact mask_beyond _ _ (Nat.le_of_not_gt hj)

theorem col_disj (hr : Law R) {x y : U} (e : R x y = true) :
    col R a f x &&& col R a f y = 0 := by
  apply disjoint
  intro i h
  by_cases hi : i < a.n
  · rw [col_at _ (⟨i,hi⟩ : Fin a.n)] at h ⊢
    exact hr.tri y x _ ((hr.symm _ _).trans e) h
  · exact mask_beyond _ i (Nat.le_of_not_gt hi)

def reach (R : U → U → Bool) (g : Shape) := ∀ f, Fits R g f → Goal R

def addSite (a : Shape) (f : Fin a.n → U) (x y : U) (i : Nat) :=
  if hi : i < a.n then f ⟨i,hi⟩ else if i = a.n then x else y

theorem augmented (hr : Law R) (hf : Fits R a f) (x y : U) (i j : Nat) :
    aug a (col R a f x) (col R a f y) (R x y) i j =
      R (addSite a f x y i) (addSite a f x y j) := by
  unfold aug addSite
  by_cases hi : i < a.n <;> by_cases hj : j < a.n
  · rw [if_pos hi,if_pos hj,dif_pos hi,dif_pos hj]
    exact hf ⟨i,hi⟩ ⟨j,hj⟩
  · rw [if_pos hi,if_neg hj,dif_pos hi,dif_neg hj]
    split <;> exact (col_at _ (⟨i,hi⟩ : Fin a.n)).trans (hr.symm _ _)
  · rw [if_neg hi,if_pos hj,dif_neg hi,dif_pos hj]
    split <;> exact col_at _ (⟨j,hj⟩ : Fin a.n)
  · rw [if_neg hi,if_neg hj,dif_neg hi,dif_neg hj]
    by_cases ei : i = a.n <;> by_cases ej : j = a.n <;>
      simp only [ei,ej,decide_true,decide_false,Bool.false_bne,Bool.true_bne,
        Bool.not_true,Bool.not_false,Bool.false_and,Bool.true_and,if_true,if_false,hr.loop]
    exact hr.symm _ _

theorem lift_move (hr : Law R) (hf : Fits R a f)
    (later : ∀ k, k < 405 → a.n < (sh tab k).n → reach R (sh tab k))
    (x y : U) (h : ∃ w, move tab a (col R a f x,col R a f y,R x y) w = true) :
    Goal R := by
  obtain ⟨w,hw⟩ := h
  simp only [move,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨ok,lt⟩,ent⟩ := hw
  apply later _ ok lt (fun i => addSite a f x y (idx w i.val))
  intro i j
  exact (beq_iff_eq.mp (allN_spec (allN_spec ent _ i.isLt) _ j.isLt)).trans
    (augmented hr hf _ _ _ _)

def form (R : U → U → Bool) (a : Shape) (p : Data) (f : Fin a.n → U) (x y : U) :=
  b a p (col R a f x) (col R a f y)
def exactOn (R : U → U → Bool) (a : Shape) (p : Data) (f : Fin a.n → U) :=
  ∀ x y, form R a p f x y = z (R x y) * p.d
def Spectrum (R : U → U → Bool) : Prop :=
  ∀ (a : Shape) (p : Data) (f : Fin a.n → U), Fits R a f → front a p = true →
    (∀ x y, form R a p f x y = form R a p f y x) ∧
    (p.q ≠ 0 → (∀ x, form R a p f x x ≤ 0) ∧
       ((∀ x, form R a p f x x = 0) → exactOn R a p f))

theorem all_exact (hr : Law R) (hf : Fits R a f) (spec : Spectrum R)
    (frontOK : front a p = true) (trans : transOK tab a p = true)
    (later : ∀ k, k < 405 → a.n < (sh tab k).n → reach R (sh tab k))
    (bad : ¬Goal R) : exactOn R a p f := by
  obtain ⟨sym,lim⟩ := spec a p f hf frontOK
  have scores : ∀ x, form R a p f x x = 0 := by
    intro x
    apply Classical.byContradiction
    intro ne
    have ok : p.q = 0 ∨ form R a p f x x < 0 := by
      by_cases h : p.q = 0
      · exact Or.inl h
      · have hx := (lim h).1 x
        right
        omega
    apply bad
    apply lift_move hr hf later x x
    rw [hr.loop]
    exact single_move trans (col_in hr hf x) ne ok
  by_cases hp : p.q = 0
  · have one : ∀ x y, col R a f y ≤ col R a f x → form R a p f x y = z (R x y) * p.d := by
      intro x y le
      apply Classical.byContradiction
      intro ne
      exact bad (lift_move hr hf later x y (pair_move trans (col_in hr hf x) (col_in hr hf y)
        (scores x) (scores y) hp le (fun e => col_disj hr e) ne))
    intro x y
    rcases Nat.le_total (col R a f y) (col R a f x) with h | h
    · exact one x y h
    · rw [sym,hr.symm]
      exact one y x h
  · exact (lim hp).2 scores

end Pivot

/- Exact label reconstruction and the finite induction producing a terminal homomorphism. -/
namespace Pivot
variable {U : Type} {R : U → U → Bool} {a : Shape} {p : Data} {tab : Nat} {f : Fin a.n → U}

theorem form_injective (hr : Law R) (he : exactOn R a p f) (d : 0 < p.d) :
    Function.Injective (col R a f) := by
  intro x y eq
  apply hr.anti
  intro v h
  have e : z (R x v) * (p.d : Int) = z (R y v) * (p.d : Int) := by
    rw [← he,← he]
    unfold form
    rw [eq]
  cases hy : R y v
  · simp [z,h,hy] at e
    omega
  · rfl

theorem zero_absent (hr : Law R) (he : exactOn R a p f) (d : 0 < p.d) (x : U) :
    col R a f x ≠ 0 := by
  intro eq
  obtain ⟨y,ne⟩ := hr.other x
  apply ne
  apply hr.anti
  intro v hv
  have e := he x v
  unfold form b dot at e
  rw [eq,hv] at e
  have az (k : Nat) (t : Nat → Int) :
      sumZ k (fun i => if (0:Nat).testBit i then t i else 0) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [sumZ,ih,Nat.zero_testBit]
      rfl
  rw [az] at e
  simp [z] at e
  omega

theorem realized_of (hr : Law R) (he : exactOn R a p f) (d : 0 < p.d)
    {tag : U → Nat} (hh : ∀ x, tag x < p.m ∧ labels p (tag x) = col R a f x) :
    Realized R a p tag := by
  have el : ∀ x y, link a p (tag x) (tag y) = z (R x y) * p.d := by
    intro x y
    unfold link
    change b a p (labels p (tag x)) (labels p (tag y)) = _
    rw [(hh x).2,(hh y).2]
    exact he _ _
  refine ⟨fun x => (hh x).1,?_,?_,?_⟩
  · intro x y e
    apply form_injective hr he d
    rw [← (hh x).2,← (hh y).2,e]
  · intro x y
    unfold edgeSet
    rw [mask_at _ _ (hh y).1,el]
    cases r : R x y
    · simp [z]
      omega
    · simp [z]
  · intro x y
    unfold coexist
    rw [mask_at _ _ (hh y).1,el]
    cases r : R x y
    · simp [z]
    · have dis : (bits p (tag x) &&& bits p (tag y)) = 0 := by
        change (labels p (tag x) &&& labels p (tag y)) = 0
        rw [(hh x).2,(hh y).2]
        exact col_disj hr r
      simp [z,dis]

def padded (a : Shape) : Bool := allN a.n (fun i => decide (row a i < 2^a.n))

theorem terminal (hr : Law R) (hf : Fits R a f) (he : exactOn R a p f)
    (pad : padded a = true) (d : 0 < p.d)
    (trans : transOK tab a p = true) (tail : tailOK a p = true) : Goal R := by
  have got : ∀ x : U, ∃ i, i < p.m ∧ labels p i = col R a f x := by
    intro x
    have h := he x x
    rw [hr.loop] at h
    simp only [z,Bool.false_eq_true,if_false,Int.zero_mul] at h
    exact marked trans (col_in hr hf x) h (zero_absent hr he d x)
  let tag := fun x => Classical.choose (got x)
  have hh : ∀ x, tag x < p.m ∧ labels p (tag x) = col R a f x :=
    fun x => Classical.choose_spec (got x)
  simp only [tailOK,headed,Bool.and_eq_true,decide_eq_true_eq] at tail
  obtain ⟨⟨⟨le,old⟩,uniq⟩,cover⟩ := tail
  apply close_sound hr (realized_of hr he d hh) _ _ cover
  · intro i hi
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hi
    let x := f ⟨i,hi⟩
    have eq : labels p (tag x) = labels p i :=
      (hh x).2.trans ((col_old hf hi (of_decide_eq_true (allN_spec pad i hi))).trans
        (beq_iff_eq.mp (allN_spec old i hi)).symm)
    refine ⟨x,?_⟩
    have u := allN_spec (allN_spec uniq _ (hh x).1) i (Nat.lt_of_lt_of_le hi le)
    simpa [eq] using u
  · intro x
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact (hh x).1

theorem step (hr : Law R) (spec : Spectrum R) (pad : padded a = true)
    (frontOK : front a p = true) (trans : transOK tab a p = true) (tail : tailOK a p = true)
    (later : ∀ k, k < 405 → a.n < (sh tab k).n → reach R (sh tab k)) : reach R a := by
  intro f hf
  apply Classical.byContradiction
  intro bad
  have d : 0 < p.d := by
    simp only [front,inverseOK,Bool.and_eq_true,decide_eq_true_eq] at frontOK
    exact frontOK.1.1
  exact bad (terminal hr hf (all_exact hr hf spec frontOK trans later bad) pad d trans tail)

theorem via_catalogue (hr : Law R) (spec : Spectrum R)
    (empty : (sh tab 0).n = 0)
    (pads : allN 405 (fun k => padded (sh tab k)) = true)
    (data : ∀ k, k < 405 → ∃ p, checks tab k p = true) : Goal R := by
  have aux : ∀ d : Nat, ∀ k, k < 405 → (sh tab k).n + d ≥ 16 → reach R (sh tab k) := by
    intro d
    induction d with
    | zero =>
      intro k hk ha
      have lt : (sh tab k).n < 16 := Nat.mod_lt _ (by decide : 0 < 2^4)
      omega
    | succ d ih =>
      intro k hk ha
      obtain ⟨p,h⟩ := data k hk
      simp only [checks,Bool.and_eq_true] at h
      apply step hr spec (allN_spec pads _ hk) h.1.1 h.1.2 h.2
      intro j hj hlt
      exact ih j hj (by omega)
  let f : Fin (sh tab 0).n → U := fun i => False.elim (by have := i.isLt; omega)
  apply aux 16 0 (by decide) (by omega) f
  intro i
  have := i.isLt
  omega

end Pivot

/- Residual vectors over the integers. The embedding need not be injective. -/
namespace Pivot
open Finset
variable {U : Type} [Fintype U] [DecidableEq U]
variable {R : U → U → Bool} {a : Shape} {p : Data} {f : Fin a.n → U}

theorem sumZ_eq (n : Nat) (g : Nat → Int) : sumZ n g = ∑ i : Fin n, g i.val := by
  induction n with
  | zero => simp [sumZ]
  | succ k ih =>
    rw [sumZ,ih,Fin.sum_univ_castSucc]
    rfl

def evalZ (R : U → U → Bool) (v : U → ℤ) (x : U) :=
  ∑ y, z (R x y) * v y
def innerZ (R : U → U → Bool) (u v : U → ℤ) :=
  ∑ x, u x * evalZ R v x
def pushZ {n : Nat} (f : Fin n → U) (u : Fin n → ℤ) (x : U) :=
  ∑ i, if f i = x then u i else 0
def coord (R : U → U → Bool) (a : Shape) (p : Data) (f : Fin a.n → U)
    (y : U) (i : Fin a.n) :=
  ∑ j : Fin a.n, inv a p i.val j.val * z (R y (f j))
def resid (R : U → U → Bool) (a : Shape) (p : Data) (f : Fin a.n → U) (x w : U) :=
  (if x = w then (p.d : Int) else 0) - pushZ f (coord R a p f x) w

omit [DecidableEq U] in
theorem inner_sym (hr : Law R) (u v : U → ℤ) : innerZ R u v = innerZ R v u := by
  simp only [innerZ,evalZ,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [hr.symm j i]
  ring

theorem eval_push (f : Fin a.n → U) (u : Fin a.n → ℤ) (x : U) :
    evalZ R (pushZ f u) x = ∑ i, z (R x (f i)) * u i := by
  simp only [evalZ,pushZ,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

theorem inner_push (f : Fin a.n → U) (u : Fin a.n → ℤ) (v : U → ℤ) :
    innerZ R (pushZ f u) v = ∑ i, u i * evalZ R v (f i) := by
  simp only [innerZ,pushZ,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem eval_resid (x y : U) :
    evalZ R (resid R a p f y) x = z (R x y) * p.d - form R a p f x y := by
  have e : form R a p f x y = ∑ i, z (R x (f i)) * coord R a p f y i := by
    simp only [form,b,dot,sumZ_eq,col_at,coord,z,ite_mul,mul_ite,one_mul,zero_mul,
      mul_one,mul_zero]
  rw [e,← eval_push (a := a)]
  simp only [evalZ,resid,mul_sub,Finset.sum_sub_distrib]
  simp [mul_ite]

omit [Fintype U] [DecidableEq U] in
theorem ac_id (hf : Fits R a f) (hi : inverseOK a p = true) (i j : Fin a.n) :
    (∑ k : Fin a.n, z (R (f i) (f k)) * inv a p k.val j.val) =
      if i = j then (p.d : Int) else 0 := by
  unfold Fits at hf
  rw [inverseOK,Bool.and_eq_true] at hi
  have e := of_decide_eq_true (allN_spec (allN_spec hi.2 _ i.isLt) _ j.isLt)
  simpa only [ax,sumZ_eq,hf,z,ite_mul,one_mul,zero_mul,Fin.val_inj] using e

theorem annihilate (hr : Law R) (hf : Fits R a f) (hi : inverseOK a p = true)
    (y : U) (i : Fin a.n) : evalZ R (resid R a p f y) (f i) = 0 := by
  have h : evalZ R (pushZ f (coord R a p f y)) (f i) = z (R (f i) y) * p.d := by
    rw [eval_push (a := a)]
    simp only [coord,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,ac_id hf hi]
    simp [ite_mul,hr.symm y (f i),mul_comm]
  simp only [evalZ,resid,mul_sub,Finset.sum_sub_distrib]
  rw [show (∑ x, z (R (f i) x) * pushZ f (coord R a p f y) x) = _ from h]
  simp [mul_ite]

theorem resid_inner (hr : Law R) (hf : Fits R a f) (hi : inverseOK a p = true)
    (x y : U) : innerZ R (resid R a p f x) (resid R a p f y) =
      (p.d : Int) * (z (R x y) * p.d - form R a p f x y) := by
  have e : innerZ R (pushZ f (coord R a p f x)) (resid R a p f y) = 0 := by
    rw [inner_push (a := a)]
    simp [annihilate hr hf hi]
  let w := resid R a p f y
  change innerZ R (resid R a p f x) w = _
  unfold innerZ
  simp only [show ∀ j, resid R a p f x j = (if x = j then (p.d : Int) else 0) -
    pushZ f (coord R a p f x) j from fun _ => rfl,sub_mul,Finset.sum_sub_distrib]
  rw [show (∑ j, pushZ f (coord R a p f x) j * evalZ R w j) = 0 from e]
  simp [ite_mul,w,eval_resid]

def vector (a : Shape) (p : Data) (f : Fin a.n → U) (i : Fin 4) : U → ℤ :=
  pushZ f (fun j => neg a p i.val j.val)

theorem vector_inner (hf : Fits R a f) (i j : Fin 4) :
    innerZ R (vector a p f i) (vector a p f j) = negGram a p i.val j.val := by
  unfold Fits at hf
  unfold vector
  rw [inner_push (a := a)]
  simp only [eval_push (a := a),negGram,ax,sumZ_eq,hf,z,ite_mul,one_mul,zero_mul]

end Pivot

/- Four negative directions force nonnegativity on their orthogonal complement. -/
namespace Pivot
variable {U : Type} [Fintype U] [DecidableEq U]
variable {R : U → U → Bool} {a : Shape} {p : Data} {f : Fin a.n → U}

def Limit (R : U → U → Bool) : Prop :=
  ∀ w : Fin 5 → U → ℤ, (∀ i, innerZ R (w i) (w i) < 0) →
    (∀ i j, i ≠ j → innerZ R (w i) (w j) = 0) → False

omit [DecidableEq U] in
theorem orth_nonneg (hr : Law R) (hl : Limit R) (v : Fin 4 → U → ℤ)
    (neg4 : ∀ i, innerZ R (v i) (v i) < 0)
    (orth4 : ∀ i j, i ≠ j → innerZ R (v i) (v j) = 0)
    (w : U → ℤ) (hw : ∀ i, innerZ R (v i) w = 0) : 0 ≤ innerZ R w w := by
  by_contra! bad
  let u : Fin (4+1) → U → ℤ := Fin.snoc (α := fun _ => U → ℤ) v w
  apply hl u
  · intro i
    induction i using Fin.lastCases
    · simpa only [u,Fin.snoc_last] using bad
    · rename_i j
      simpa only [u,Fin.snoc_castSucc] using neg4 j
  · intro i j hij
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · contradiction
    · rename_i k
      rw [inner_sym hr]
      simpa only [u,Fin.snoc_last,Fin.snoc_castSucc] using hw k
    · rename_i k
      simpa only [u,Fin.snoc_last,Fin.snoc_castSucc] using hw k
    · rename_i k l
      simpa only [u,Fin.snoc_castSucc] using orth4 k l (fun eq => hij (congrArg Fin.castSucc eq))

omit [DecidableEq U] in
theorem inner_add (u v w : U → ℤ) :
    innerZ R u (v+w) = innerZ R u v + innerZ R u w := by
  simp only [innerZ,evalZ,Pi.add_apply,mul_add,Finset.sum_add_distrib]

omit [DecidableEq U] in
theorem inner_sub (u v w : U → ℤ) :
    innerZ R u (v-w) = innerZ R u v - innerZ R u w := by
  simp only [innerZ,evalZ,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

omit [DecidableEq U] in
theorem polar (hr : Law R) (v : Fin 4 → U → ℤ)
    (nn : ∀ w, (∀ i, innerZ R (v i) w = 0) → 0 ≤ innerZ R w w)
    (x y : U → ℤ) (hx : ∀ i, innerZ R (v i) x = 0)
    (hy : ∀ i, innerZ R (v i) y = 0)
    (xx : innerZ R x x = 0) (yy : innerZ R y y = 0) : innerZ R x y = 0 := by
  have plus := nn (x+y) (by intro i; rw [inner_add,hx,hy,add_zero])
  have minus := nn (x-y) (by intro i; rw [inner_sub,hx,hy,sub_zero])
  rw [inner_add,inner_sym hr (x+y) x,inner_sym hr (x+y) y,inner_add,inner_add,
      inner_sym hr y x,xx,yy] at plus
  rw [inner_sub,inner_sym hr (x-y) x,inner_sym hr (x-y) y,inner_sub,inner_sub,
      inner_sym hr y x,xx,yy] at minus
  omega

theorem forces (hr : Law R) (hl : Limit R) (hf : Fits R a f)
    (hi : inverseOK a p = true) (hn : negativeOK a p = true) :
    (∀ x, form R a p f x x ≤ 0) ∧
       ((∀ x, form R a p f x x = 0) → exactOn R a p f) := by
  have hd := hi
  rw [inverseOK,Bool.and_eq_true,decide_eq_true_eq] at hd
  have d : 0 < (p.d : Int) := by omega
  let v := vector a p f
  have V : ∀ i j : Fin 4, if i = j then innerZ R (v i) (v j) < 0
      else innerZ R (v i) (v j) = 0 := by
    intro i j
    have h := allN_spec (allN_spec hn _ i.isLt) _ j.isLt
    simp only [v,vector_inner hf]
    by_cases eq : i=j
    · subst j
      simpa using h
    · simpa [eq,Fin.val_inj] using h
  have nn := orth_nonneg hr hl v (fun i => by simpa using V i i)
    (fun i j ne => by simpa [ne] using V i j)
  have ho : ∀ x i, innerZ R (v i) (resid R a p f x) = 0 := by
    intro x i
    unfold v vector
    rw [inner_push (a := a)]
    simp [annihilate hr hf hi]
  have zero (x : U) : innerZ R (resid R a p f x) (resid R a p f x) =
      (p.d : Int) * (- form R a p f x x) := by
    rw [resid_inner hr hf hi]
    simp [hr.loop,z]
  constructor
  · intro x
    have h := nn _ (ho x)
    rw [zero] at h
    by_contra! bad
    exact (not_lt_of_ge h) (Int.mul_neg_of_pos_of_neg d (by omega))
  · intro all0 x y
    have eq (u : U) : innerZ R (resid R a p f u) (resid R a p f u) = 0 := by
      rw [zero,all0,neg_zero,mul_zero]
    have hh := polar hr v nn _ _ (ho x) (ho y) (eq x) (eq y)
    rw [resid_inner hr hf hi] at hh
    have h0 := (mul_eq_zero.mp hh).resolve_left (ne_of_gt d)
    omega

omit [DecidableEq U] in
theorem spectrum_of_limit (hr : Law R) (hl : Limit R) : Spectrum R := by
  classical
  intro a p f hf h
  rw [front,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  constructor
  · intro x y
    have hd := h.1
    rw [inverseOK,Bool.and_eq_true,decide_eq_true_eq] at hd
    have hd' : (p.d : Int) ≠ 0 := by omega
    have e := inner_sym hr (resid R a p f x) (resid R a p f y)
    rw [resid_inner hr hf h.1,resid_inner hr hf h.1,hr.symm x y] at e
    have e' := mul_left_cancel₀ hd' e
    omega
  · intro ne
    exact forces hr hl hf h.1 (h.2.resolve_left ne)

end Pivot

/- Every large induced antichain satisfies the combinatorial assumptions. -/
namespace Pivot
open Finset E128H1
variable {U : Type} (J : SimpleGraph U) [DecidableRel J.Adj]
def view (s : Finset U) (x y : ↥s) : Bool := decide (J.Adj x.val y.val)

variable [Fintype U] [DecidableEq U]
theorem induced_law (ht : J.CliqueFree 3)
    (hd : ∀ x, (univ.filter (J.Adj x)).card ≤ 6)
    (s : Finset U) (hs : 13 ≤ s.card) (ha : AntichainRows J s) : Law (view J s) := by
  constructor
  · intro x y
    simp only [view,J.adj_comm x.val y.val]
  · intro x
    simp [view]
  · intro x y w xy yw
    simp only [view,decide_eq_true_eq] at xy yw
    simp only [view,decide_eq_false_iff_not]
    intro xw
    exact ht {x.val,y.val,w.val} (SimpleGraph.is3Clique_triple_iff.mpr ⟨xy,xw,yw⟩)
  · intro x y h
    apply Subtype.ext
    apply ha _ x.property _ y.property
    intro w hw e
    exact of_decide_eq_true (h ⟨w,hw⟩ (decide_eq_true e))
  · intro x
    by_contra! h
    have sub : s ⊆ {x.val} := by
      intro y hy
      exact Finset.mem_singleton.mpr (congrArg Subtype.val (h ⟨y,hy⟩).symm)
    have small := Finset.card_le_card sub
    rw [Finset.card_singleton] at small
    omega
  · intro tag n H inj inside
    have sub : (univ.image tag) ⊆ (sel n H).toFinset := by
      intro i hi
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
      exact List.mem_toFinset.mpr (inside x)
    have le := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe] at le
    exact hs.trans (le.trans (List.toFinset_card_le _))
  · intro x tag n H inside
    let W := univ.filter fun y : ↥s => J.Adj x.val y.val
    have sub : (sel n H).toFinset ⊆ W.image tag := by
      intro i hi
      obtain ⟨y,ey,e⟩ := inside i (List.mem_toFinset.mp hi)
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,of_decide_eq_true e⟩,ey⟩
    have sub' : W.image Subtype.val ⊆ univ.filter (J.Adj x.val) := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩
    have le := Finset.card_le_card sub'
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at le
    have nd : (sel n H).Nodup := List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup nd]
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (le.trans (hd _)))

end Pivot

/- Application of the public spectral compression theorem to the induced subgraph. -/
namespace Pivot
open Matrix Finset
open OMA.R_Erdos128_erdos_128_R2_H3_R5
theorem diag_negative (d : Fin 5 → ℤ) (hd : ∀ i, d i < 0)
    (x : Fin 5 → ℝ) (hx : x ≠ 0) :
    x ⬝ᵥ diagonal (fun i => (d i : ℝ)) *ᵥ x < 0 := by
  have neg : ∀ i, (d i : ℝ) < 0 := fun i => by exact_mod_cast hd i
  simp only [dotProduct, Matrix.mulVec_diagonal]
  apply Finset.sum_neg'
  · intro i _
    rw [mul_left_comm]
    exact mul_nonpos_of_nonpos_of_nonneg (neg i).le (mul_self_nonneg _)
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    change x i ≠ 0 at hi
    refine ⟨i, mem_univ i, ?_⟩
    rw [mul_left_comm]
    exact mul_neg_of_neg_of_pos (neg i) (mul_self_pos.mpr hi)

variable {U : Type} [Fintype U] [DecidableEq U] (J : SimpleGraph U) [DecidableRel J.Adj]

theorem induced_limit (s : Finset U)
    (hq : {i | (J.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 4) :
    Limit (view J s) := by
  intro w neg off
  let A := (J.adjMatrix ℝ).submatrix (fun x : ↥s => x.val) (fun x : ↥s => x.val)
  have ha : A.IsHermitian := (J.isHermitian_adjMatrix ℝ).submatrix _
  let B : Matrix (↥s) (Fin 5) ℝ := Matrix.of fun x i => (w i x : ℝ)
  let d := fun i => innerZ (view J s) (w i) (w i)
  have formEq : ∀ i j, (Bᵀ * A * B) i j = (innerZ (view J s) (w i) (w j) : ℝ) := by
    intro i j
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply, A, B, SimpleGraph.adjMatrix_apply, innerZ, evalZ, z, view]
  have gram : Bᵀ * A * B = diagonal (fun i => (d i : ℝ)) := by
    ext i j
    rw [formEq, Matrix.diagonal_apply]
    by_cases e : i = j
    · subst j
      simp [d]
    · simp [e,off i j e]
  have count : 5 ≤ {i | ha.eigenvalues i < 0}.ncard := by
    apply countMatrix A ha B
    intro x hx
    rw [gram]
    exact diag_negative d neg x hx
  rw [← negative_eigenvalue_count A ha] at count
  have cmp := compression (J.adjMatrix ℝ) (J.isHermitian_adjMatrix ℝ) (fun x : ↥s => x.val)
  exact (by decide : ¬ 5 ≤ 4) (count.trans (cmp.trans hq))

theorem h1_of_catalogue {tab : Nat} (empty : (sh tab 0).n = 0)
    (pad : allN 405 (fun k => padded (sh tab k)) = true)
    (valid : ∀ k, k < 405 → ∃ p, checks tab k p = true) :
    OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1.H1 := by
  intro V _ _ G _ ht _ _ hd hq
  apply E128H1.lift G.Adj
  apply E128H1.reduce_to_large_antichains G ht
  intro s hs ha
  have law := induced_law G ht hd s hs ha
  have spec := spectrum_of_limit law (induced_limit G s hq)
  obtain ⟨k,g,hg⟩ := via_catalogue law spec empty pad valid
  exact Or.inr ⟨k,g,fun x y e => hg x y (decide_eq_true e)⟩

end Pivot

/- Packed pivot data, local certificate checks, and assembly. -/
namespace Pivot
def table : Nat := 0x3050ac04a6055c8008b2098ca08a17024320583412d000056025202a640045904c650450b8101902c12096000024a099035206880c2155081580e088c81c0b10b0000099035009403480620a98412c0d041641605485800009282a40d481a2030845c201603822220702c42c00002a40d402500d2018822e100b034105105815216000044a12a40d105408c0896080c80c88988340a50b000012a012806902a046044b040640a442c42a04a85800000002a81340663028464a222643220660e020e2b000000029209a20b089484c0d019098103903412495800000012904d105844a0262680c84c081c81a0924ac0000001e0106882c42521303406422040e40d04125600000004a403441601280989a03213020720682492b00000002b0129340045884c25025098101900c11095800000012508d1a0022c0262280a844084c8160904ac0000000ac00a890011621309409426040640b04025600000004a405448008b0098ca00a13020320582412b00000001b002a00b10948442d0290981031034104958000000149052905843442212806849083080e0984ac000000094829482c21a01119403424841840704c25600000004a410a41610d00888a01a12420c20382612b000000025202520b00680446500d092106101c130958000000109012905803402212806849083080e0984ac0000000950494d00116011194014240414413044256000000049423468008b00888a02a11021220582412b0000000254105340045804445005090105104c1109580000001290829a0022c0222280284808288060984ac00000005501a403241510b18403c07040641104705600000002a413206a3030454a202603820320302642b0000000152099015181802a5101301c1019018132158000000125035106800c21530805806084c81c0910ac00000005481a803440610a98402c07040640e04885600000002640d401a20308544205603820320702442b000000015202500d101802a6100b0141059018132158000000099012806880c0151081580a082c80c0990ac000000035009403400620a98402c05041641604485600000002a414c09a3a00254c201602820920602442b000000015409904b1d0012a4101b01810290501121580000000a604c8258e800952080d80408548280890ac000000052826412c74004a90406c02042a40404c85600000004940d441a0030844c201601821220702442b000000015206a00d10184226100b01c101103812215800000006a012806800c4113080580a082882c0890ac000000095006882a04604490406406440c41a042856000000009403401502302248203201221620502542b000000013406902c901460c2102901c101904411c1580000000aa04d0124c0a1062080880e080c8320860ac00000005501a4032405103184024070406411047056000000026805201920280184205203820320882382b000000011402900c901400c2100901c101904411c1580000000aa034806080a2063080480e080c82208a0ac000000055026812c74004290406406040a41c04085600000002981340963a002148203201021520e02042b000000015409904b1d0010a4101901810290501121580000000a604c8258e800852080c80408548280890ac000000055026412474004290406406040241404485600000002a41320923a002148203203020120202642b00000001500990491d0010a4101901810090101121580000000aa04c8218e800852080880c08148280890ac000000054826410c74004290404406040a40404c85600000002a41300863a002148202203020520202442b00000001500980431d0010a4101101810290101021580000000a604d0258e800812080c80408508380810ac000000055026810c74004090404406040841c040856000000000004c0860a802a84a00a50220c60682012a000000000002506804a424c2d009282104b00411495000000000000d00a80520260e808947080581a0824a800000000002680cc20508c84444c82440cc0c041c540000000000154059102841842212418203604821a2a00000000000a604c8d0010a21109204104b02010b150000000000054819442c11a18803844881880608c4a800000000002a404c21600d0c401c22440c407044254000000000014c02a12482586200610c20920682092a000000000002a012812412c3100308a102902410c950000000000055026860a01610805846080c81a0824a800000000002a80d220508b0c400c230406409043254000000000015402610280586200611020720682092a0000000000069013001442c310030881039014114950000000000055006840a01610805846080c81a0824a8000000000029413434004b08402c210412405044254000000000014c06a10484506200610c20920602092a000000000006602b001461221009081107103010695000000000005502586800851080484408148180814a8000000000026812c34004280406422040a40c040a54000000000012c06a12006142202210820920602052a00000000000a9013090010a31001088102901011295000000000005500584820a612804844081481a0824a80000000000524500126113034004220406403044254000000000038021611288981a01210020720282092a00000000000d800b089444c0d019088103901410495000000000004d005844a0260680c844081c81a0824a800000000000a802c0250130b402422040e40d041254000000000003401601280981a03211020720682092a00000000001c010b088444c0d0090801029014104950000000000082882802c02602802842082c80e0884a80000000000124014016113014014230406407044254000000000004a00a00b00984a00a10820b20382212a0000000000158140045844c05015088101900c1009500000000000a48a0022c22602802844080c8060884a800000000004a4500116013094014220406403044254000000000024a28008b00984a00a10020b20182212a000000000011a140045804c05015088101902c100950000000000015020022c02612802844080c8160804a8000000000032010831211301401422040a403040254000000000029228008908980a00a11020120182212a0000000000125140044804c25005080104900c1109500000000000828a002240260280284008248060884a8000000000009818212a0930b400420841240b042254000000000022424801504981a02210c20120582012a000000000000900d00980440d00908c101101c110950000000000004826824a02206804846080880a08a4a8000000000002403402501103402423040440504525400000000001b001611288881a03211020620282092a000000000009800b08940440d0190881031014104950000000000015005804a02216804844081881a0824a8000000000002802c02501103402422040c40d041254000000000014a01610d00884a01a10420c20382212a000000000008500b08680440500d082106101c110950000000000012805803402212806841083080e0884a8000000000008402c01a011094034208408407044254000000000025428008b00884a00a11020220582012a0000000000129140045804425005088101100c1109500000000000940a0022c0221280284408088060804a80000000000494500116011094014200414403044254000000000023428008b00880a02a11020220582012a000000000010a140045804405005088101102c1009500000000000828a0022c0220280284008288060884a80000000000468500104011014044220404409040254000000000021028008200880a00211020220082012a000000000002a012805803231007009103102810a15000000000005501a442a11618803806080c8120860a800000000002a805221500b0c401c030406409043054000000000015401910a80584201e01820320482182a000000000006900c805442c2100f00c101900411c150000000000013006402a01610807802082c8120860a800000000002a413230600a88402c030406402046854000000000013206a10304542202601820320302242a0000000000099015081802a1101300c101901811215000000000004c809440c01508809804081c80408d0a800000000002a403420600a88402c030406406044854000000000013201a10300540203601820320302242a000000000006a00d001842a2100b00c1019038102150000000000014806800c01510805806080c80c0890a8000000000009403400600a88402c01041640604485400000000000d401900308544201601820320502142a00000000000a604d0d0012a2100b004104903010215000000000005482586800951080580408148080890a8000000000026412c34004a80406c02040a404044854000000000015206a10304446200601820220302242a000000000006a01480184223100300c101102810a150000000000092886800c01110805802082880c0890a800000000002a403420600888402c03040440604485400000000000d401a00308444201601820220702042a000000000002500d00180222100b0041051018112150000000000095085408c0891080480488188140850a800000000000a802a04604488402402440c40a042854000000000004a01502302244201200220e20102342a000000000001a00a811811201019009103102810a150000000000055016440a10610804806080c8120860a800000000002680b220508300406403040640904305400000000000d20590028c184201201820320082382a000000000009a024881420c0101100c101902410c150000000000045012440a10600800806080c8120860a800000000002a8032205003084024030406409043054000000000013401910280180203201820320482182a000000000008a00c881400c0100900c101902410c150000000000034806400a20610804806080c80208e0a800000000000a8032005003084024030406409043054000000000005201900280184201201820320082382a000000000006900c001440c2100900c1019004114150000000000014806000a00610804806080c80208a0a800000000000a0030005003084024030406401041054000000000015409a1a002144201201820120602042a00000000000aa04b0d0010a21009008102903010215000000000005482586800851080480408148080890a8000000000029812c34004288402400041a40c04085400000000001340961a002140203201020520602042a000000000009904b0d0010a01019008102901011215000000000005482486800851080480408048080890a800000000002a012434004288402402040240404085400000000001320921a002140203201020120202242a00000000000960450d0010a01011004104903010215000000000004c82186800850080880408148080890a8000000000026010c34004280404402040a40404085400000000001120861a002140200201020520202242a00000000000aa04b0d0010221009008102103010215000000000004d02586800810080c80408108180810a8000000000026810c34004080404402040840c04085400000000001140861a002040200201020420602042a000000000000000000a803208502303100700910314000000000000002a828a09a08801942880980a0824a4000000000000015410500d04400ca14404c0504125200000000000000690028418220025082036008219290000000000000035010030a11001284100b01010294800000000000002182a00aa02802940881180a0804a4000000000000004a050053054014a0040ac01042252000000000000001a02482980a01250c2016028209290000000000000040049404c0d001280101b00410494800000000000000000520260680094108058020824a0000000000000015414504d04440c814404c05041452000000000000002a02302642220640a20260302062900000000000000550414032111032051013010107148000000000000026820a0190088590288098080838a400000000000000cc00508c84440c80440cc04041c5200000000000000a60a00264222064022046020206290000000000000035012432011103206100301010514800000000000002a820a00608880902080d80a0828a400000000000000b2005083004424810406c01043452000000000000002a002801822202408203602820a29000000000000004c850010a01109204100b00010b14800000000000000980b40a50a802841081480c0814a4000000000000004c01a01285401420840a406040a52000000000000002a00b00942a00a1082032030205290000000000000032805823411007081103100c108948000000000000009802c01a08803840881880e0804a400000000000000cc01608c04401c20440c406040252000000000000002a00b00602200e10a2022030201290000000000000053052412c11003082102901410494800000000000000a809209608801843080480a0824a4000000000000004c04904b04400c20840a40504125200000000000000250248258220061042052008219290000000000000053042402c11003082102901410494800000000000002a820a01608801842080c80a0824a4000000000000013410500b00402c21040640504125200000000000000690028458220061082032008219290000000000000015001402c110030841019014104948000000000000009800a01608801840081c80a0824a4000000000000003400500b00402c21040640504125200000000000000a90a00258220061082012008211290000000000000052850012c110030801029004108948000000000000026828009600805842080480a0804a400000000000000d400908a04400c218402404041252000000000000001a00480500201610c20120202092900000000000000350114320110030841011010104948000000000000019000c10a0880084088188060804a400000000000000cc00508484400420440c404041a520000000000000056002842402012102206202020d290000000000000068041420c010090801019004104948000000000000006800a00600804842080c80a0824a40000000000000154140042844004210402404040a52000000000000009a0a0021402012108201202020529000000000000004b050010a01009080102901010294800000000000001a80801850880084208048080814a4000000000000004c04004284400420040a404040a5200000000000000980a08210020121082012000209290000000000000035010430811001084100901010494800000000000000980820840880084008148080824a4000000000000015414004204400421040240404025200000000000000a20a402982a0021042012028201290000000000000049052014c05009082100901410094800000000000002002900a60280084108048020804a4000000000000004c04105305400420040a405041252000000000000001602082980a0121002052028209290000000000000009010414c05009080100901410494800000000000002102820a60280084008148020824a40000000000000014028013034004218402405040252000000000000008009300981a002100203201820129000000000000000b009404c0d0090801039014104948000000000000002804402606800842080480e0804a4000000000000010812201303400420040a403040252000000000000001601080981a0121002052028209290000000000000045048404c0d0010841009014104948000000000000002802c02602802842080c80e0804a40000000000000100116013014014200406403040252000000000000008408900980a00a1002052018201290000000000000040044804c05005080100900c100948000000000000020020802602800840080c8020804a4000000000000000002a013034004208402403040250000000000000001a01300881a012108202203820129000000000000004d04940440d0090841011014104948000000000000006804a02206804842080880a0824a4000000000000002c02501103402420040c405041252000000000000001601080881a012100204202820929000000000000000b00680440500d082102101c100948000000000000020022c0220280284008088060804a40000000000000108112011014014200408403040252000000000000008008200880a0021002022008201290000000000000012805803211007001103100810a14800000000000001a402a11608803802080c8020860a4000000000000005201500b04401c010406401043052000000000000001900a80580201e0082032008218290000000000000052852812a11003002102900810a14800000000000002942140150880180108148040850a4000000000000004a00a00a84400c00840a40204285200000000000000a9083005422006008203201021429000000000000004c841802a0100b004101900810a14800000000000001a800c11508801802080c80c0810a4000000000000005400600a84400c01040640604085200000000000000290030054220060082032010214290000000000000012801802a11003000103900810a148000000000000006800c01500805802080c80c0810a4000000000000003200600a80402c01040640204285200000000000000aa0a0025422006008201202020429000000000000004d050012a0100b004100901010214800000000000002582800950080580008148080810a400000000000000d400608884400c010404406040852000000000000002900300442200600820220102142900000000000000140018022110030041011008102148000000000000006800c01100805802080880c0810a4000000000000002a04604480402400440c40204285200000000000000150030024020120022062010214290000000000000068041420c010090001019004104148000000000000016400a10600804802080c8020860a400000000000000920050830040040104064010430520000000000000019002801802012008203200821829000000000000000c001400c01009004101900410414800000000000002682800850080480208048080810a4000000000000012c14004280402400040a40404085200000000000000920a00214020120002012020204290000000000000045050010a01001004100901010214800000000000002182800850080080008148080810a400000000000000a40410c200402400040240404105200000000000000960a00204020120002042020204290000000000000043050010201001000102101010214800000000000002082800810080080008008080810a4000000000000000004404880440c800404c80040cd00000000000000000023024002c06900a02a014201280000000000000000015815204604481501500a102940000000000000000002c02902302240a80a8050814a000000000000000000420420018012014034028402500000000000000000000006400a04602200e002206270000000000000000001803401003281101300c100940000000000000000008a09a0080194088098020824a0000000000000000000500d00400ca04404c01041250000000000000000002002680200650220060082012800000000000000000114120010032801013000104940000000000000000000a00600800940080d8020824a00000000000000000040042804004a00402c00040a50000000000000000000000a80a0025022006008201270000000000000000000004c05001280100b00410093800000000000000000340260288290108058060808a00000000000000000059053014414808402c01041450000000000000000000c80980a20a404201600820a280000000000000000006804805105202100b00810114000000000000000000b00a20288290108018020808a0000000000000000005a050014414808400c02040450000000000000000000300680220640220260182022800000000000000000114134011032011013004105140000000000000000000a01a0088190088098020828a0000000000000000004604c80440c804404c02040c500000000000000000002806402206402202600020e280000000000000000010013201103201100300010314000000000000000000820980088190088018000828a0000000000000000004604880440c800404c02040c50000000000000000002202440220640020260002062800000000000000000124120011032021003000105140000000000000000000a00600880900080d8020828a00000000000000000040042804404800402c00040c500000000000000000020821002202400201600020a280000000000000000000001401101201100300410113800000000000000000b40a50280284108048040814a0000000000000000001a012814014208402402040a50000000000000000000b00940a00a10020320102052800000000000000000128148050010821009008100940000000000000000002c01a0080384088088060804a0000000000000000001600c00401c20440440204025000000000000000000050058020061042012018201280000000000000000012412c01003082100900410494000000000000000000120160080184108048020824a0000000000000000000500b00400c20040640104125000000000000000000200258020061002012008201280000000000000000002802801003082100900810094000000000000000000120140080184108048000824a0000000000000000004404900400c200404401040250000000000000000002282400200610020220002092800000000000000000104120010030801001000104940000000000000000000c00a0080084088088060804a00000000000000000046044804004204404402040a500000000000000000002802402002102202200020d280000000000000000001400c01001080101900410494000000000000000000800850080084008048000814a0000000000000000004104200400420040240004125000000000000000000200210020021002012000201280000000000000000000004c050010801009004100938000000000000000000002202800840080080208049c000000000000000005a052814014008402402040850000000000000000000d00940a00a00420120102042800000000000000000058032010070011011008102140000000000000000002a01600803800080c8020820a0000000000000000004a04a80400c00840240204085000000000000000000050054020060042012010204280000000000000000001802a01003000101900810214000000000000000000800950080180008048000810a0000000000000000000600880400c000404402040850000000000000000002282400200600020220002082800000000000000000118112010010011011008102140000000000000000000c0090080080088088040810a0000000000000000000500300400400040640104105000000000000000000200214020020002012000204280000000000000000010410801001000100900010414000000000000000000800810080080008008000810a00000000000000000040040004004000400400040050000000000000000000000000220240020064002026600000000000000000000000000005005001201100328000000000000000000000000b00a402802801080498000000000000000000000000180120140140084024c0000000000000000000000000a00600200e00220226000000000000000000000000100128010030001009300000000000000000000000008809000801800080898000000000000000000000000400420040040004024c000000000000000000000000200200020020002002600000000000000000000000000000001001200100320000000000000000000000000000000080080008009000000000000000000000000000000000000000400440000000000000000000000000000000000000000000

def Certified (t : Nat) : Prop := ∀ k, k < 405 → ∃ p, checks t k p = true
abbrev Cell (k : Nat) := {p : Data // checks table k p = true}
def Okay (l r : Nat) : Prop := ∀ k, l ≤ k → k < r → ∃ p, checks table k p = true
theorem cell (l : Nat) (h : Cell l) : Okay l (l+1) := by
  intro k lo hi
  have e : k = l := by omega
  subst k
  exact ⟨h.val,h.property⟩
theorem linkRange (l m r : Nat) (left : Okay l m) (right : Okay m r) : Okay l r := by
  intro k lo hi
  by_cases e : k < m
  · exact left k lo e
  · exact right k (by omega) hi
def p0 : Data := ⟨1,0,0,0,0,0x2001,0⟩
def h0 : Cell 0 := ⟨p0,by decide +kernel⟩
def p1 : Data := ⟨1,0x821860,0,2,0x2002,0x213001800000000190080c000000000c84006000000000642002,0⟩
def h1 : Cell 1 := ⟨p1,by decide +kernel⟩
def p2 : Data := ⟨1,0x821820860820820821820860,0,8,0x5002400c0050020020002002,0x2a118802000000015004c8100000000a864020a000000045231004800000021a9008180000000508d400c0000000a846020700000005432100500000002a190802400000015040c810000000086a4200600000004051230300000002a118801c0000001490c040c0000000a486200600000004310520280000002a11808180000001508c400c0000000a820460500000005432100400000000a1928018000000150c8040e000000080a2640600000005432100380000002a1900818000000150c8400c0000000a820640500000004132500280000002a1900814000000150c8400a0000000a8642004,0⟩
def h2 : Cell 2 := ⟨p2,by decide +kernel⟩
def p3 : Data := ⟨1,0x8217e08608207e0821820860,0,6,0x100020020024002006,0x20435105000000021a9080300000001008d4414000000046a8200c000000052341005000000029218801c000000148d04012000000040a28606000000052103404000000011aa08018000000050c9401800000002064a80c00000004032150400000002a19080300000000c950400e0000000a06482070000000103254030000000082a1901c0000000c950400a00000000864200b,0⟩
def h3 : Cell 3 := ⟨p3,by decide +kernel⟩
def p4 : Data := ⟨1,0x821820820860820820820821820820860820820820821820820860,0,26,0x54029014009804a024011008403401900c005802a014009004401400900300140200200020020002002,0x1d9148c403400000ec8a02641a00000764532010d800003b00a29185c00001d88d14042e00000ec4602a81a00000762354010d800003b0091a285c00001d805508c3600000eca846021d00000765423010e000003b00a29186400001d805148c3000000ec46028a1700000762345010c800003b11a2808600000195d08c042800000ec8a46021700000764501230b800003b22918086400001d9148c043000000c6e48a021400000617045230a000003b22918085800001d914c8403600000ec8a20641a00000761045230b800003b11a28805c00001d88d50403600000ec4620a81a00000761023450b800003b2a118807400001d9508c403800000ec20a8461b00000761045230c800003b08229186000001d88d14403200000ec468a201800000762310450b8000032ba118805000001d9148c402e00000ec8a46201900000764523100c000003b22881185c000018dc914402800000c0e28a461400000764523100b000003380a29905c000019c4114c82e00000ec208a641100000670123540b80000338811aa05c00001d8408d502200000ce02a8641900000670154320c0000033882a19064000019c4150c83000000ec20a84613000006710453209000003b1180a285400001d88c41142a00000ca20e8460f00000764501230a800003b22881185400000d84115c81e00000ce028a461400000671045230a000003b08229184000001d914c8403400000ec648a021700000760154320d800003b2a190087400001d950c8043800000ec028a641900000760145320c000003b1900aa06800001d8c950043600000ec02648a1700000763201450b800003b19228086400001d8c914043000000cae864021400000764501320b800003b22990086400001d914c8043000000c4e68a021400000764532010b8000030b8229905000001d914c8042c00000ec648a201700000765432100e800003b2a190807000001d84150c83600000ec208a641900000761045320c000003b192a0806c00001d8c841503400000ec20648a1700000763245100c800003b19228806000001d8c841142e00000cae864201400000764532100c800003b22990806000001d91440c82e00000c4e68a201400000764532100b800003038a29905000001d914c8402c00000ce02a8461900000670154230c0000033882a11864000019c41508c3000000ec20a86413000007610543209000003380992a05c000019c40c9502e00000ec2064a81100000763201450a800003b190822854000019441d0c81e00000ec8a02641500000764510320a80000310839a283c000019c0514c82800000ce208a6414000007610453208000003b192288044000019c8c05502e00000ce46a8201900000672354100c00000339180aa054000019cc805502e00000ce64a8201900000673254100c00000339900aa05400001d8c805502200000ec64a802130000067324510090000032993a0083c000019c8d14402a00000ce468a021400000673245100a80000339922808500000058c915c01e00000ec648a021000000672354010c800003391aa00860000019c8c41502e00000ce4620a81500000673254010c8000033992a00860000019cc841502e00000ce6420a815000007632541009800003b192a0804800001d8c841502200000ca64e8200f00000764523100a800003391a28805000001d914c8402a00000ce648a2014000006032714507800003b19228804000001d1948c042800000e8ca462014000007410652307800003a32990085000001d194c8402800000e820ca640f000007432650107800003a19328803c0000194c841d01c00000ec8a46021400000764523100a000003b08229183c00001d914c8042800000ec8a642014000007610453207800003b19228083c00001d8c914401e00000ec64208a0e00000765423100d000003b2a009906800001d950c8043600000ec02a8461700000762354010b800003b2a118085c00001d950048c2e00000eca846021900000765423010c0000031b92a008500000185c1508c2800000eca846021600000765432100d800003b2a081906800001d841508c2e00000ec46a8201700000765423100b800003b2a118806400001d9508c403000000eca820461700000637254100a000003038aa1185000001d9508c402c00000ce02a8641700000671054320b800003b082a1904400001d950048c2a00000eca8204615000003610547207800003380aa11850000019c41508c2800000ec20a8461000000765432100d000003b192a0085c00001d95004c82e00000eca864021900000765432010c000003139aa0085000001d950c8042e00000c2e0a8641400000765432010b000003b192a0805c00001d950c8403200000eca864201800000765410320b800003139aa0805000001d950c8402e00000c0e2a8641400000765432100b000003b2a009905400001d95040c82a00000c420e6a80f00000670154320a0000033882a1905000001d84150c82000000ec64a8201100000672354100a800003391aa00850000019cc950402a00000ce64a80214000001632547007800003b192a0084000001d9508c402a00000ce46a8201400000765432100a8000033992a080500000180c9c5501e00000ec64a8201000000765423010a000003b2a118805000001d841508c1e00000eca864021400000765432100a000003b082a1903c00001d8c950041e00000ec64a8200f000007632105407000003b2a118804400001d95004c82200000eca86402130000067542310090000031aa390083c0000059508dc01e00000eca8460210000007654321009800003b2a190804800001d95040c82200000c6a8e4200f000006054712307800003b2a118804000001c9518c041e00000e4a8c6200f000006354107207000003b2a118083c00001d9508c401e00000eca820460e000007654321008800000b2a193803c00001d950c8042000000c0a8e2640f000007654321008000003b2a190083c00001d950c8401e00000eca820640e000006154327007000003b2a190083800001d950c8401c00000eca864200d,0x180914048c06438020000031f000805c003d0f001a064009315002f83400e93300418c401232d00500ac015d23005e88401971d006d06c⟩
def h4 : Cell 4 := ⟨p4,by decide +kernel⟩
def p5 : Data := ⟨1,0x8218207e08608208208208218208208608207e0820821820820860,0,20,0x1480a004a024010006803001600a002801200600280080200210020020002012,0x3b08192a0c800001d8408d506000000eca8462034000007610235416800003b2a11880d800001d9508c406a00000ec2046a82f0000076102354170000020118bab0940000195d08c405000000c02ea86433000006710235418800001b08392a0a400000188d145c3200000ec2046a82c000006710325418000003b08192a09800001d8408d504600000e8ac204633000006710235412800001a083293860000011c8c41584a00000ac2046e821000004723015615800003b2a11880cc00000d041949c560000086e420ac1500000062345170c00000303891aa05400001d08c41584600000a84620ec2100000765432101b000003b2a19080d400001d840c9505e00000ec2064a82e00000765432101a000003b08192a0b40000100c85d584a00000cae8642028000006017542319800003388192a0c4000009841cd5052000000c648a2e19000007610325416000003a2b08190cc000019c40c9504a000004820ca6e18000007610325411800002399082b094000015840c9d04200000eca8642033000006710235415800002139882b054000011cc8055856000000c648a2e1800000607132540a800003a19082b08c0000150c841d842000000846ac2e250000074102356148000002192b0b89400001d040c95852000008064cae213000006574321013800000311aa0b89400001d8408d5052000000c64a82e2500000761032541480000301922b884c0000115d8c8404e000008e46ac021900000472365100a0000023992b00864000011cc994402800000e864ac2013000007432651008000002391ab0086000001d1948c402a000008e4620ac1700000472310560a8000023992b0086000001d194c8402a000008e6420ac1700000473210560a800003a192b080480000100c9c5941e00000e86420ac11000004532761007800003b2a19080c8000019d508c406200000eca846202d000007654231018000003b2a11880bc00001d9508c405c000006ca8e42029000006170235414000003b2a11880b000001d950c8406200000ec2064a824000007654231015800003b2a11880a8000018c41c95042000000c46a82e17000006710235414000002a11883b08800001d950c8406000000eca864202f00000765432101700000132a39880a400001d950c8405a00000c2e064a828000007654321016000003b2a19080ac00001d950c8405400000c420e6a82100000063254170b800003388192a0a00000150c841d84400000e0a8462c2900000765423101480000382a190b0a400001d950c84052000002ca864e027000001054327613800003011aa0b88c00001d9508c405000000ce2046a821000006032541711800003b2a19080a0000019c40c9504200000c064a82e11000007654321013800002a193b0804000001d9508c404600000eca864202600000675423101280000182a13b086000000c151c9842a000002ca846e021000001023547610800003b2a1908094000008150d9c43000000eca8642024000006354721010800000311aa3885000001d9508c40440000040a8c6e2150000072546310108000031aa39080800000181508dc42a00000eca8462021000007654231010000003b2a190808c000005950c9c042000002064a8ec2100000063254710a000003b2a1908088000018150c9c42a00000eca86420210000076543210100000038192a308400000040c951d81e000002064eca81000000547632100700000032a118807c000001950c8403e000000ca864201e,0x201900112500a044004484001484024004434003c150021044⟩
def h5 : Cell 5 := ⟨p5,by decide +kernel⟩
def p6 : Data := ⟨1,0x8217e08208608207e07e082186082086082081f860821820820860,0,17,0x2a0130080034019008002401000600280080220240020060002022,0x3a9b00a110c0000191d48c4062000008c2e46a04a0000067451032250000033a2881911c000019d1440c88a00000ec8a206444000007536014221000003b22881910c00001d91440c884000006c8a20e43e000004671235018000001ab812308c0000014dd890046200000eca864204a000007654321024800003b2a1908120000009950dc408c00000cae864203d000005632017417800003b228819104000008058dd146a00000ace620842500000764510322000000228b19380f000001d91440c87e00000eca864204700000746510321e80000120839b28940000195d0c8407800000ac6420e82800000764510321e80000130839a28940000018c85d5060000008aec64203c000005432107614000002a38309191800001d950c8408c000000a64c2e825000006532017412800002839b0a10cc00001950841cc66000008ae0c2643e00000764510321f0000022b819308a40000115d8c8045200000eca8642045000004710236517800003a0811b2894000011c40c9945000000ca6420e822000004710236517000003a3299080a800000d441d89030000008420e6ca2100000764510321d80000238819328b4000011c40c9944600000c0642ea826000004510326714800002a193b0805000001d0588d408600000cae8026431000007416235021000002b3980a10c000001d950c8408800000eca8642043000007654321021000000a3902b18c00000150588dc07c0000082ec0a463100000765432102080000102a389b0d400001d950c84080000006ca8e4203c000004671325012800003b2a19080fc0000109c58d406600000a8e4c6203e00000547210631480000233891a80cc00001d950c8407c00000a8ec204629000002610374518000003b2a19080f400001d950c84078000000c64e2a825000004510327614000003b2a19080ec000018840dd144c00000ae6402c82e000007564103215000002b9908320b40000150c8419c52000002864ec0a18000005032716410800002b99083208c000011441d8c82800000402e8a6c3500000205436710e000003b2288190e800001518dc8407000000c0a8e2643300000207145360c0000029bb21080a800001c9158c40660000004c6a82e180000075631042118000022b188390840000081c58d142a000006a2048ce2b00000537610420a800003b2a19080e8000015058c9c0700000082eca0642a000006471325011800003b2a19080e40000050c815d85600000eca8642038000004576103210800002a3099380840000105d8c9402a00000a8ec6420210000054763210078000002b1882107c000001184c9403e000000ca8642037,0x5024004434002e110012c6c⟩
def h6 : Cell 6 := ⟨p6,by decide +kernel⟩
def p7 : Data := ⟨1,0x8217e07e08608208207e08218208208608207e0820821820820860,0,16,0x12008404001a005002401000600280080200250020060002012,0x4820ac6e410000024103756178000002190bab0bc0000195d0c8409e000004c20a86e410000026103754178000003190baa0bc0000115d8c8409e00000e8ac20643600000241065370c800003a19082b0bc00001d0c841585800000e8ac206435000004237560119800003a2b08190d0000018840dd504a000008e6420ac3100000743210561700000021938ab0a400001d0c841585a000008aec20642800000745632101b000003a08192b0bc0000010c9945c3200000e82064ac2c00000745632101a80000200bab118cc000011c40c9586200000e82064ac2e000002410735614800003a2b19080d000001d040c9585a00000c0642ea825000004576321014000003a2b190807400001d194c8403200000e820ca641900000743265100c800003a32990805800001d158c8403800000e8ca64201800000741056320d800003a32881905c00001d04194c8300000084e6ca201400000743256100d800003a32990805c00001d0c841583400000e82064ca1700000743265100c000002038b29905000001d0c841942e000008aec642014000007654103229800003b2a190814c00001d950c840a400000eca864205100000543601721f800002a0b11b80fc00001d950c840a00000040a82e6c3100000547263101f800002a3908318b00000181505cc86200000a8ec46203f00000547610231600000012a1b8b0c4000018950dc406200000a8e0c2643f00000547601321f800002a3819308b00000151d8c8045800000c420a86e3a0000062105437270000031081baa0900000180c9505c9c00000eca864204f0000054321067160000030190baa090000015040c99c5800000a8ec64201600000072316541d8000013809b2a0ec000009c4150d87a0000024a8c6e02e00000305461721500000092a31b80a8000008c05d9507000000402ea86c3400000205463710d800003b2a081913800001518dc840720000040e2a86c1700000103254761c800000131aa0b85c000009c418d505000000a8c620e42200000725463101580000392a31880a8000008c41d9504200000eca864204e00000541632701c8000019082a3b0e40000018c9c5505000000eca864204d000006054713215000002a3b19080e40000151d840c84400000a8c264e022000000132765410800002a3b19080880000151d8c84020000000ca864204c00000065410322580000022b081187c000001950c840960000008ac64021f,0x2900111f000b86c⟩
def h7 : Cell 7 := ⟨p7,by decide +kernel⟩
def p8 : Data := ⟨1,0x81f8608217e08608608617a17df8208608208217e08208607e0820,0,12,0x140080030010001000400a00600200e0022022,0x840a6ce243000005214367021800002a3908318c8000011814c9c48600000ac2864e04300000547610231900000103a8a1b0c4000011949cc408e000008ace20464a0000072053641220000039029b2090c000009c14d9048a00000a8e420c6310000046053271210000021029b388f8000009c14d9048e000008aec2046300000026143750250000022b099380d00000151d8c80468000008ae0c264400000045760132200000022b819308b40000115d8c8045a00000c4286ea04400000456732101a000002a193b0086c00000c84195d072000000e64ca2853000007465321027000002a1908338c40000141059cc87600000ca2864e03900000457632100b8000010ba029b0c4000009c50d9408a00000e4286ca04300000457201631880000138a1b2811c000015850c9c08400000a4286ce03e000005476012318000002a38b0191000000151d840c88000000a8e264c02d000005476321016800003ab21900938000005cc99014a6000008a6402ce3100000645071321c8000020a833990ec0000151d8c8042e00000ac82e0644000000457632012700000232838991000000151d8c8409c000008aec64023a00000547632101d000002a3b08190900000105419cc87c000008aec640223000005476321011800002a3b1908044000001194c84096000000c8a64025400000065432102a0000001209b28130000000940d90498000000482c6a01f,0⟩
def h8 : Cell 8 := ⟨p8,by decide +kernel⟩
def p9 : Data := ⟨2,0x81f8218607e08608218218217e086086081f8607e082182181f860,0,14,0x5202000b0040010004001000400c00900a00a0042012,0x3b2a190815c00001d950c840ac000008ac6e42048000004560712324000001b083a1290400000d841d0947a0000026cae48048000005643721020800002b21b9080f4000015901c48c8200000ac80e2463d000004576231028800002a3931809200000151c8418c6a00000a8ec46024800000547610231a8000018b920328d40000115c8058c5c0000062ec804a350000045762310210000022bb00918b80000151c580c890000008ace64204800000547123601a800002a3b11880d40000115d8408c840000040ca68e23500000201534761a8000022b899300b80000115d8c8405c000002e64ca084100000173265041e800002a1908338d400001159cc8046a00000a8ec46201c00000320165741c0000009b3a012908000019c810d44aa0000062ca80e42e0000052346710198000018b2a0390a800000548dd810660000040e268ca2a00000761325042a8000022bb190086000000c591c14890000008ca4e6024100000465273011e800002328b819104000011945c0c87a00000a8ec64025100000207351641a800002a3988310b80000151d8c804840000040eca268350000054761032170000018b212b80d4000004dd948106a00000a8ec026442000005470236117000002a3b11808b8000004d9149c05c00000864ace02330000020645173150000018b3a902108000019cc54900aa00000ec04682a550000040156732198000009b229380a80000151d88c40300000026cea4804800000204351761a8000018bb12a00d4000004dd949005c0000062a480ce35000003251674019800002a3188390a800000c5d895003800000a408c6e23800000764523012a8000009bb29020600000081d8d1446a0000062ec80a42e00000765432102a80000103b1a28870000010c5589c0700000004ec862a180000010436752198000022b099380a800000c5d89500300000040ec68a2180000054763210090000002b21188130000000d849500980000004c068a24c,0x3130008034⟩
def h9 : Cell 9 := ⟨p9,by decide +kernel⟩
def p10 : Data := ⟨1,0x81f8218607e08608218218207e086082081f8607e082082181f820,0,14,0x40010004802000c004001000402c02900a00a0042012,0x547632102b8000022b1b908124000011581c48c9200000cae846205200000654723012b8000032a1b908124000019501c48c92000008aec462052000005472630124800002a3908318d80000151d88c049200000a8ec2046360000045726301208000022b900b18bc0000115d88c0482000008aec46204300000457601231780000228b993012400001159cc8409200000a8e246c03600000547623101b0000022bb081190c0000115c580c882000008aec2064410000045713260178000022bb19080bc00001d194c804a400000a86420ce3600000456732011b000002a3b11880740000195d08c40a000000ec8a460258000005234106722800000a99338210400001d194c804a200000ca6820e43f00000650423711f80000288211b39140000115d8c8043200000c8ae64205700000645273012480000230a99381240000151d8c804a400000a8e6c42041000005473106217800002a3b190090c0000151d8c8408200000a8ec20642f000005470612320800002a3b00919040000151d804c88600000a8e046c22f000005476230117800001a08339290400001d5908c40a200000c84a02e63f00000765432102c00000219280b3914000010054c99c8a00000c82a64e03f00000547623100c800002b3a190815800000c55181c89000000ca86e4204800000546372101e8000032a03891920000015181c48c7a000006820ec4a3d0000074526301240000022b931808f400000950dd8408c00000264aec083500000250463711e00000188212b391c0000151d8048c4a00000c8a2e0644800000456170321e800000a993b020f4000004c9411d88e00000402ace683500000341562701e0000022bb08190940000055019c8c8c000008aec460225000005476321012800002a3b190804c0000015908c04a80000008ca642054,0x30d000805c⟩
def h10 : Cell 10 := ⟨p10,by decide +kernel⟩
def p11 : Data := ⟨2,0x2185f85f86185f7df8617e185f7e185f7e1861,0,5,0xa00a0024022006,0x40352612a000000109aa301500000010c9944096000000248c6a05400000013062542a000000208329912c000000d05948096000000480c2a654000000320654125800000100b29a12c0000010c994403c000000026a84008000000024531004000000018290a020000000101448c10000000042a08608,0⟩
def h11 : Cell 11 := ⟨p11,by decide +kernel⟩
def p12 : Data := ⟨1,0x8217e08208608207e07e082182082086082081f820821820820860,0,15,0x88040018008002801200800300080220240020064002026,0x40a86e2c490000026543710248000028193a0b1480000158c9d040a400000402c6e8a3600000624573101b00000228b1938164000011440c9d8b2000008420ca6e520000042107365178000032ba19081640000158c9d0409e00000c4208a6e4300000621045372900000310839a28bc0000180c85d5064000008aec64205900000543276102780000382a190b124000009950dc409000000a840c2e646000005032617417800002288193b0f400000984114dc8e00000e08a2c644100000624573101a8000028398b2109400001c11458c88000000e08a2c643f00000451032761e00000238832991480000150c8419c7a000008e20ca644f000006532741026800001a88213390800000c195c49060000008e20ca645100000104273651f800001a883b210b8000009195cc405000000c0642ea85300000471032652700000301938aa0c0000004115d8c87e00000a864ec202800000205471361b000001b2a3908164000018151c4c86c0000064a8ec205900000350264712380000392a1b0810400001c950d8407e00000c0a8e2643500000427136501280000392a1b0810000000c951d8407800000c064a82e430000062103745190000030192a0b94800001d950c840b200000c064e2a82f000004510763227800000a192833908000004991cc146000000c4206e8a53000006210734518000002b99320814400000c941c5907e0000064a8ec203f0000014327650170000002b238990a0000015cc841909c000008a20ec6428000000732541622800001388229b114000000dc98550620000042e0c68a3100000321045761f00000100ba29b0d8000008150d9c43a00000e4208a6c5000000207145360c8000008192a3b0fc00000098d505c3200000e420c68a2c00000201745361980000138831a28c400000c841d914520000064e08ac25000000321045761f80000031938aa0c400000c8419d14a0000006420ec8a2c0000070326154160000008193b2a0a40000040c9d9505800000a864ec202700000053042162a0000002a1083192c000000850d940a80000008a064c24b,0x21001119000b85c⟩
def h12 : Cell 12 := ⟨p12,by decide +kernel⟩
def p13 : Data := ⟨1,0x821820820820860820820820820821820820820860820820820820821820820820860820820820820821820820820860,0x817f8080808080808080817f8080808080808080817f8080808080808080817f,80,0x5502a41500a605282901440a1050026813209804b02541280920488240114089044021810a08404102040d406903401980ca06403101840c005a02c81600ac05502a01480a20500250124090046022811008404101500a4050026012809004402100d006403001600a8050024011005002400c00502002000200200020020002002,0,0x280254802ac095800b10259002d0096a00c2026180314098c00cb026600338099e008f024f81294094e0c900050002980154089202510124c014600ae02580325c095e00b3044c00268093600b9025f81304197400c00062022f0097a00c8026503324019a08880246012381938049e065205224011a0091044e80284115a108a024a01258196c04b8065f0522c012a00800032b000b85c00597d00211c400af6d00368b4010529004c054015b5b006190c01b13b007708c02071b008c84c025d4900a20f402b33900b787403091900cd044035f9b00e2a4c03b59500f8244040b7b010d9e4046189012320404b7750138a0c050d7f014e1cc05633701638d405b931017919c060f5f018e8bc06656101a417406bb4701b989c07114501cf09407675501e493407bd4101fa08408134f020f92c08693f022507c08bf9f023aa74091599025025c096b8d0265a2c09c187027b2140a176b02909a40a6d6502a618c0ac35902bb95c0b195302d1144⟩
def h13 : Cell 13 := ⟨p13,by decide +kernel⟩
def p14 : Data := ⟨1,0x8218208207e08608208208208208218208208208608208208208208218208208208608207e0820820821820820820860,0x817f8080808081808080817f8080808080808080817f8080808080808080817f,62,0x1520a805282901420a004c826012a0940488240112088042821010006a03401980c806203001680b005602a01480a004a024011808802a01480a004c025012008804201a00c806002c01500a004802200a004801800a00202002040200200020020002042,0x10ec8a46205c00008764532102e000043b19228816c00021d9508c40b800010eca864205c00008763254102d800043b2a118816c00021d950c840b600010eca864205a,0x2214a4004783278014400b1025c8120000dcc002e63001651400843d002bc7c00da49088520022e211064004584015b6d0a05298012408a00051002bc0972048000373000b97c005945002110400af25003693428148008b88501100115d0056da43210aa004b83278015000b102598120000d9c002e63001654400843d002bcbc00da550c8420022ca19064004584015b790e042b0013408a00054002bc0966048000367000b97c005951002110400af35003696438108008b28701100115d0056dd43c00a80049022c41166148000367000b98c005925002114400af3d1b05200225a1e005100268116208b90840001b98005cc6002c9a801088a00579e8f02100111d12002a8016e04bd0251002a00166148f065c84248111a0497064f00284292a049a04400019a8005c56002ca1801087a005797801b43600829280260e600ad8f8030cce00d8a8803b88a0103bd80464de012eaa80510920a06400458402de7900ff5b47808a000510025c195e0cb90840001b98005cbe002c97801088a0057a08e8190011191200298017604bd024f00280015e0c8f06588224811120497064e832880116049a04400019a8005c2e002ca28010876005797801b42600829280260c600ad8f8030cbe00d8a0803b87a0103bd80464ee012ea680510920e0a40045c402de7500ff5e47410a000540023c195e0cb30a40001b38005cbe002c8f80108a20057a08d02900112d13002b0016a04bb0251002a00166148f065c84248111a0497065000284292a049a04400019a8005c56002ca18010882005797801b43600829280260e600ad8f8030cce00d8a8803b88a0103bb80464d6012eac805109a0c04400457402de6900ff5d4680cb60455002b0016a04b7024f00280015e0c8f06588224811120497064e832a00116049a04400019a8005c2e002ca88010876005797801b42600829280260c600ad8f8030cbe00d8a0803b87a0103b780464d6012eac80510aa1608400459402de6d00c25a4001c86024004444003c2d00e286407cc1d030385411443904b90cc148429058908c⟩
def h14 : Cell 14 := ⟨p14,by decide +kernel⟩
def p15 : Data := ⟨1,0x8218207e08208608208207e08208218208208208608208207e082082186082082086082081f820860821820820820860,0x7f8180807f8081808080817f8080808080808080817f8080808080808080817f,53,0xaa05302901440a004d0258128092048022810c08003501a40d006103001680b2058028814009404902000a4050026012809004402100c806002c01500a0048022009004001800a00202082100200200020120002082,0x219d1440c8ba00010cea820645d00007835410622d800043b22990817400021d950c840ba0000d02a864e05b,0x110229c110c0c86064e822b80112048f064b03270094804a504548020000d4c002e4b0016524008439002bcb400da1f004144c01305d0705200228e0606400445c0c0cb300448123c192c0c9c024f812801152008000353000b90400593f00210e400af2d003687c010513004c19c2a1080089e818190011171081224091a0494024e01280115200b10040001b18005ca6002ca08010872005794801b4360082898026086120a40045844c0489024681250093804a50454802b00100006b2001729800b29600421c8015e52006d0d8020a26009826864210011571081298095c00b300480125c093e14a0045204294115800ad0a4481234091e0c94024e012581952008000353000b8b400593900210a400af1f003686c010513004c16c015b59006192c01b149007710402073f008c8bc025d2100a219c02b35d00b79340309430303200222e01af99809fe4a0702400444406ca2b022545408c01d02a2cec0ab63102b848c0b0c4f02cdd14⟩
def h15 : Cell 15 := ⟨p15,by decide +kernel⟩
def p16 : Data := ⟨1,0x8218207e07e08608208208208208218208208208608208207e08208218208208208608207e0820820821820820820860,0x817f8080818081808080817f8080808080808080817f8080808080808080817f,50,0x14a0a4050828012a094048824010808104001a80d006203001680b00520280128054029014009804a024011008403401900c005802a0140090044014009004001800a00202002140200200020120002042,0x43b22990818800021d91440c8c200010ec8a206460000087645321030800043b22990818000021d950c840c400010eca8206461000087654103230000043b2a190818400021d950c840c000010eca864205f00008765410322f000033c2a081196c00021d950c840bc0000cf0a864025b,0x6065681224094800a50453002ac0900006ae001726800b2960042248015e26006d2d818190011370301200225e00ad9a818090c0cb1024481280014208a200578120000d7c002e45001650c008441002bc4c00da630303200224e0602400447c015b250303213002b4090000069000000000000350a0007000000000000000d84c2b01fa00d05b1681200000400000000000001814000e000000000000000708ad7238401a0b6007d9e8b409000006400000000000031000007000000000000000a29c8b05c200d05b168120000d6c002e3d0050cdc5a0480000140000000000003e0500000000000000000001835a2c8e100682d8b40900006b600171e8b40900006b6000033d0012cdc01a82f014bd344c00ad02400001080000000000004030002c00000000000000141aa5e0f0803416c00fb4d0303200226e2b0240044f40c048008978034e76038d9a8083900115701d8d440c0c84400b10241a40000000000000000c00000001428001c00000036310ac07e803418c62048100000000000000000000000000605000380000001c2a35c8e1006831801f67a310241900000000000000000c00000000400001c00000028b262c170803418c62048000363000b8f4014327188120500000000000000000e0000000181400000000000616c8b238401a0c6310240001b18005c7a310240001b180000cf4004b27006a07c052f4511002c409042000000000000000010000000000c000b000000050a69783c200d063003ed140c0c8008938bc0900113d0301200223e00d39580e364a020e400457c076351030120039001153000f18407e45903e3174112c4f0455d54⟩
def h16 : Cell 16 := ⟨p16,by decide +kernel⟩
def p17 : Data := ⟨1,0x81f8208608217e08208608608208218208208208608208208618207a17df8208208608208218207e08208608207e0820,0x818180807e807f7f8080817f8080808080808080817f8080808080808080817f,38,0x1d00d80540288140098049024011008003401840c005802881400900400130094048022010805802a014009004400400100280180200200020320082082,0x21d914c840ce00010eca864206700006875432102f0000433a29900998000219d50c804cc00010cea8640265000087645321033000043b2a190819800021d950c840ca00010ce8a640264000087645321032000043b22990818c000219d50c804c800010eca86420640000876543210318000130aa1c3817c00009c150e184be00004c2a906e05b,0x19f800406a070640044dc000001a2800405e070640044c40e0c860640044ec003c47002f904⟩
def h17 : Cell 17 := ⟨p17,by decide +kernel⟩
def p18 : Data := ⟨2,0x81f8208218607e08208608218208228208208208a08208208218208217e086082086081f8608207e082182182081f860,0x818180807f7f7f7f8080817f8080808080808080817f8080808080808080817f,44,0x5482a01420a004c826012209004482000cc06403101800ac054029014008c04001480a004c024011008403201800b0050024011004001000400100300240200200220220102042,0x10268a4e0c6800008135427063400003c32a118817c000219d148c04d000010ec8a642068000086754230134000043b2a19081a00000e05509d80be0000500a86ce25f,0x1d00508029c0956048c0a48052902924109608540420441042c8144518123c29221495084b8426c01380ca5025302234291c149a0a54812a8110024831449842502100608000331000b8a4005927002105400af130036954010553004c0d4015b1d006186c01b14d007712c020739008c8dc025d2f00a20ac02b32300b787c03094700cd114035f1700e284403b55100f80b4040b25010d924046121012306404b757013893c050d43014e0ec⟩
def h18 : Cell 18 := ⟨p18,by decide +kernel⟩
def p19 : Data := ⟨1,0x81f8208218607e08208608218208218208208208608208208218208207e086082082081f8608207e082082182081f820,0x818180807f7f7f7f8080817f8080808080808080817f8080808080808080817f,44,0x5482a01420a004c826012209004001980c806203001580a80520280100052028013009004402100c806002c0140090044012008003001000400102302240200200220220102042,0x219d148c04d200010ec8a642069000086754230134800043b2a19081a40001e19508c04ca0000d0ea8642065,0x88014e048000000068000000000003482d000380000041e215887d005c2789c090000000000000000000006905a000700000083c42b10c200b84f0038d1c4e0480000000500000000000032008000380000011e4c5a861005c2789c09000069e001723802564a2702400000001c000000000000242cc00000000012860971b0802e13c4e04800034f000b91c4e04800034f00001a3800964a00c80e8099e8a060440044b40c048008958780156048000000068000000002d000380034800000041a615887d005c2b8ac090000000000000000005a0007000690000000834c2b10c200b8570038d1c560480000000500000000008000380032000000011ce45a861005c2b8ac0900006ae00172380256622b02400000001c000000002cc00000002400000012a04971b0802e15c56048000357000b91c5604800035700001a3800966200c8148099e7a060440044840c0480088f818094400a70240000000000000000340169c0180024000000e132c807e802e13c4e04800000000000000000002d380300048000001c265900e1005c27801c66a270240000000000000000280041c0180010000000ca72e0170802e13c4e04800034f000b8d4012b2d13812000000000000000006019400040010000000e0d6a9238401709e270240001a78005c6a270240001a780000cd4004b2d00640ac04cf450383200224a1a3039a32c3d8000347000d4d40e0c80089881c194400a70240000000000000000140032c010000800000041a9e60f0802e13c00e345110029c0900000000500000000000004001000c0000002b7983a6c200b84f138120000d3c002e47004ad140156350383200224a060240044ac02d41300bfc7c0c08800896807ac5e1e005581200000000000000001a0c001200b4e000000071896403f40170ae2b0240000000000000000001800240169c0000000e312c8070802e15c00e335158120000000000000000140c00080020e00000006593700b840170ae2b0240001ab8005c6a0095908ac0900000000000000000302000800ca0000000070b65491c200b857158120000d5c002e35158120000d5c000066a002590803203e02679e81c190011310d1424d19520c0001a38006a6a070640044940e0c9e005581200000000000000000a080004001960000000214cf307840170ae00719e87801560480000000280000000000800600002000000015cbc1d361005c2b8ac0900006ae001723802567a00ab1a81c190011310301200223e016a09805fe560604400448403d623030221c01001111000f0a4096b1d04a686c12c533060bc9c⟩
def h19 : Cell 19 := ⟨p19,by decide +kernel⟩
theorem part0 : Okay 0 20 := (linkRange 0 10 20 (linkRange 0 5 10 (linkRange 0 2 5 (linkRange 0 1 2 (cell 0 h0) (cell 1 h1)) (linkRange 2 3 5 (cell 2 h2) (linkRange 3 4 5 (cell 3 h3) (cell 4 h4)))) (linkRange 5 7 10 (linkRange 5 6 7 (cell 5 h5) (cell 6 h6)) (linkRange 7 8 10 (cell 7 h7) (linkRange 8 9 10 (cell 8 h8) (cell 9 h9))))) (linkRange 10 15 20 (linkRange 10 12 15 (linkRange 10 11 12 (cell 10 h10) (cell 11 h11)) (linkRange 12 13 15 (cell 12 h12) (linkRange 13 14 15 (cell 13 h13) (cell 14 h14)))) (linkRange 15 17 20 (linkRange 15 16 17 (cell 15 h15) (cell 16 h16)) (linkRange 17 18 20 (cell 17 h17) (linkRange 18 19 20 (cell 18 h18) (cell 19 h19))))))
def p20 : Data := ⟨1,0x8217e08208208608207e07e07e082186086082086082082081f86082182082082086082081f860820821820820820860,0x817f81807f807f808080817f8080808080808080817f8080808080808080817f,44,0x540288134098049022810006a03481a00cc06503201880c2044020810004a024010808003401900c005802a0140090044014009004001800a00202282400200600020220002082,0x1e14c84190b80000c24a8700e680000678541032338000313aa084197400019e150c840ce0000f0c64a8025d,0xe04aa00558221c090e0c8a0646012440940048e024803224093a049f06530029c01000069e001726800b27e00421d8015e26006d108020a3a009820802b6460706400445c01b1190381200222201038a8182900112d00974c402882f00acd5c02de5500c24cc⟩
def h20 : Cell 20 := ⟨p20,by decide +kernel⟩
def p21 : Data := ⟨1,0x81f8608208607e08208608218608217e081f8208608208208217e08217e08208208608208608207e08208217e0820820,0x81817f807f807f7f8080817f8080808080808080817f8080808080808080817f,42,0x1d00e006402a014209904c024412008904001a00cc064031012808c0440200098048022010006403001600a8050024009004001400400100300440200600020220102042,0x1e18c95040c000010ce64a8026d0000876543210368000433992a009b000021d950c840d800010eca864206b00008673254013500003b419082a18c00021d950c840d40000cf0a8026463,0x3a00a4024000000000f4002400001801680000000021f10ac43e802c124480480000000003800200000000598000000004d2940e361005824801b68224024000000000c0002400001801680000000021f10ac430802c12448048000349000b90401233f1201200000000074000800000c00200000000004f9316a184016092240240001a48005c82240240001a480000d04004b3f006208c04af3b0906200226e060a40044ac000001a9800403a1a00400452c3e546b000067e060a40044ac3c1080088d818291e0ca4024885264013a009c06500120000d04002e3900164ec008433002bc8c00da49004147c042c8008978182900112b128125c88a60000cbc4c0880088a8740148048000000004000038006ad00030000000001ca65900fd005824890090000000000000000003ca0002000000000786b5491c200b0490036cdc480480000000040000380002d00030000000001ca65900e100582489009000069200171b802465e2402400000000100000c0028400018000000001ca2f24170802c12448048000349000b8dc48048000349000019b800965e00c4158095e76160e40045043a00a402400000000000002c001430001000000000049a9e60f0802c12400db3b0e8029009000000000b5000400000000010000000002c7983a6c200b049120120000d24002e3f0048cec014e2f1001200226e1506400450420149d004c8026c014404a30440001a38005c8a002c9b801086600579d801b442042640044fc0c14800893802b656021c96812b09a04e92581c19001123028a05c0bc81902fccf40c98350346894⟩
def h21 : Cell 21 := ⟨p21,by decide +kernel⟩
def p22 : Data := ⟨1,0x8217e07e07e08608208208207e08218208208208608208207e08208218208208208608207e0820820821820820820860,0x817f8180818081808080817f8080808080808080817f8080808080808080817f,42,0x128091048021410808104001a80d006202500a80520280130094048022010808003401900c005802a0140090044014009004001800a00202002540200600020120002042,0x43b2a19081c000021d84150c8de0000cf0208a4662000087632541037800043b19082a1b800019e040c914c20000cf0648a0262000067832104530800033c19082297000021d950c840de00010eca820646e000067810542330800043b2a19081b800019e0c95004c20000cf0a8460262000067854102330800033c2a081197000019e150c804c20000cf0a864025c,0x18090c048602430120039001153000f13c00674b002491c⟩
def h22 : Cell 22 := ⟨p22,by decide +kernel⟩
def p23 : Data := ⟨1,0x81f8608608607e08208608218608217e081f8208608208208617e07a17df8208208608208608207e08208217e07e0820,0x81817f807e807f7f8080817f8080808080808080817f8080808080808080817f,31,0x3a01c00a8050826012209004402000c404802000980480220100058028012008801400400100300540200600020320102042,0x1a1d50c804c200010eca864207800008765432103b800033c2a19081a400021d950c840ec0000cf08a02466d000067854013233000043b2a19081d400021d950c840e80000d0e028a646c00008765432103980003439922809a800021d950c840e400010eca8642071000067854012335000033c2a009919000019e150c840d00000ce4a906025d,0xc0c870640044a4⟩
def h23 : Cell 23 := ⟨p23,by decide +kernel⟩
def p24 : Data := ⟨2,0x81f8608608607e082082182186082281f81f8208a082082086082082181f8217e08607e086082081f8218217e07e0860,0x81817f807f7f7f7f8080817f8080808080808080817f8080808080808080817f,36,0x70029014209504a024412008504001a80d00620250100054028011008003401800a0048022008002801000400100500540200600420120102042,0x343aa118098800021d950c840f40000cf08a46207400006784501323a000043b2a19081e4000085214dc18d80000cf08a46206c000067854231038800033c2a00991c40001a1d508c40c80000d0ea8026464,0x1081288192a1c842448052044140049a0040000000f4000001a400281c000021712c843e800000001c00000010000c28000026d48631b080260e400000003000000069000a070000085c4b210c20000672005a9b804326a1a0040000000e80000019000001c000008726e1430800019c80000cdc00d235003f47c1a14800894868010000000a700000009000300000004b1852c6c20000672000033700348d40c3c80089486801000066a013640044a400000ca43e0c8012410c200b12e00980040001988005c5e002c96800b12e00800032f000b8b4005929003dc6401221300534fc017839006c8dc02251f00d9c6c07074101cc844075d2107052600100248218401625c01068010628861a478520cd9000066e00170f800b23600420a8015e6a006d19801ee5e0091168029a3200bc09803466200e70e81829001129008909c09c625027c4ac0a1c450291d0c⟩
def h24 : Cell 24 := ⟨p24,by decide +kernel⟩
def p25 : Data := ⟨1,0x81f8608608607e082082182186082181f81f82086082082086082082081f8217e08207e086082081f8208217e07e0820,0x81817f807f7f7f7f8080817f8080808080808080817f8080808080808080817f,35,0x290142094048824010a08003501a00c404001500a004402000d006002a0140090044014008002801000400102502540200600420120102042,0x21d950c840f60000cf08a46207800006784501323c000033c2299081e80001a1c05148cda0000d0e468a026d00006785423103b800033c2a00991dc0001a1d508c40cc0000d0ea8026466,0x18090c048606430321c0100111d000f044006723002485c⟩
def h25 : Cell 25 := ⟨p25,by decide +kernel⟩
def p26 : Data := ⟨1,0x81f8608608217e08608608608617a17a07df8208608208208617a07a17df8208208608208217e07e08208607e07e0820,0x7f7f8280828081818080817f8080808080808080817f8080808080808080817f,21,0xa004402000c00480200050024011003001400400100a80580200e00020320082082,0xd0e20a8647b0000687543210370000433aa19009f80001e180550c8f40000f0c6402a87700007865401323b800043b2a19081f80001a1c4150c8f40000d0e6420a87700006875410323b8000433aa19009f400021d950c840fa0000d0e20a8647900008673254013e000043b192a081f00001a1c40c950e60000f0c6402a871000068732105438800023b42990819c000219d50c804f800010eca864207c00006871054323980003c32a00991c40001a1d5040c8e200004ed06a82067,0xe0c8606400449c⟩
def h26 : Cell 26 := ⟨p26,by decide +kernel⟩
def p27 : Data := ⟨2,0x81f8608218607e08608608218617a27df7df8208a08208208217e08217e08607e086081f8607e07e08218217e081f860,0x7f7f8280818181818080817f8080808080808080817f8080808080808080817f,24,0x50022410006002301000300140090044012008003001000400100b00640200e00220220102042,0x7865423103780003b411882a1f80001e18408d50f00000f0c4620a87800006783201543f000034380992a1e00001a1cc80550f000010cea846027f00007682310543e800018a4293831d000019e0c80550fa00010eca864207f00006870132543a00003439900aa1d00001e188c4150e800008270a4e0c6800007865423013e0000343aa19081f00001e19508c40e40000d0ea8640272,0xe14860a40044bc⟩
def h27 : Cell 27 := ⟨p27,by decide +kernel⟩
def p28 : Data := ⟨3,0x81f8218608607e08608218218218227e07e08608a081f81f8607e082281f82181f8a07e08607e081f82282181f7e08a0,0x7f7f8181818181818080817f8080808080808080817f8080808080808080817f,30,0x14a0a4050821410005a02c014809404001200840400180090040014008002801000400100d00940a00a00420120102042,0xf0c8a64207000006872301453e80003c32288119f40001e184114c8ea0000f0c8a64027d00007863245103a8000343aa11881f40001a1d5004c8fa0000f0c6420a87d00007861032453a800034391aa009d40001a1d508c04ea0000f0c8a642075,0x441062886164211218910c4c81324000009208610e34851c438f21c8100508000329000b88400591f002107400af1b0036864010513004c0ec014d39005a8dc01873500690cc01cf27007e894022523009405c027b1500a9844⟩
def h28 : Cell 28 := ⟨p28,by decide +kernel⟩
def p29 : Data := ⟨2,0x81f8218608607e08608218218218217e07e086086081f81f8607e082181f82181f8607e08607e081f82182181f7e0860,0x7f7f8181818181818080817f8080808080808080817f8080808080808080817f,30,0x1480a104282000b0052025010004a02401080800340180090040014008002801000400102d02940a00a00420120102042,0x6872301453f00003c32288119f80001e184114c8ec0000f0c8a64027e00007863245103b0000343aa11881f80001a1d5004c8fc0000f0c6420a87e00007861032453b000034391aa009d80001a1d508c04ec0000f0c8a642076,0x180902208608430321c01001127000f05c00671100248ac⟩
def h29 : Cell 29 := ⟨p29,by decide +kernel⟩
def p30 : Data := ⟨2,0x2185f82085f86186081f7df8618207e18208208a08208208a082085f7e082185f7e1820861,0,17,0x5802a012408a02a014809804a01a00b00880a00210020020082012,0x87104326541800043aa011b0a2000021c1148c590a00010e2ca460885000087045231643800043822918b21800021c5948c110e00010e2ca46088600007801623454200003c08211b2a1000021d5848d011000006e20904ca81000087104236541000043aa01930a2000021c114c8590e00010e08a642c860000871653204438000438b2990221800021c114c8590a00010e2ca64088500007801632454200003c0821932a1000021d584c9011000004e20906ca81000087104326541000043822918b21000021c5948c110800010e08a642c840000871653204420000302993a409940001054c9da00ca00010e20846ca81000087104326540800032a19438817800021d158c805060000f08ac46028500007845632014380003c22b1900a180001e1158c805100000f08ac460284000087561234042800043ab091a021c00021d5848d010c0000f0a8046c284000037456820140800043a2b1180a080001e11588c050e0000f08ac46028600007845623014400003c22b1900a140001e1158c8050800010eac2648087000087561324043000043ab099202140001e1500c9850800004e8ad060281000087456320141000043a0091ab21000021d004c95908000028c650ae065000087561234042000043ab099202100000540ca11d8ca00010e8ac46028100008745632014080003081943aa17800021d004c9590600010ec2046a88800008765423104400001ba00c12b20400021d0048d59040000f0c2064a888000087165320441800043b2a118821400021d9508c410e00010eca846208600007861023544200001b8b2c10220400021c5948c110400010eca8642088000027401835640800043a00992b20800021d950c8410e00010eca864208600008765432104280003c308192a21000009c5960c110200010e2ca640882000087401235640800043a00992b2040001584ca1d00bc00010eca846208400008765432104200002301940ba99400021c5948c110200010e2ca64088100005403287612f000043b2a190820c0000dd95208410200010eca8462082000027654831040800043b2a190820800021d9508c410200010eca864208100004013287562f000039b2a410820000021d9508c410000010eca864208000006548732102d000000a91a0338980000054c9019c4c000002a64ec8011000004623105713000002319082b8980000118c9d4402200000a0462c8e260000050321647130000028193a0b04400001808d145c4c000008246ca0e2600000603245171300000209932838980000180c9c51422000008264e0ca11,0xc7c00201b000f44c005a15001dc3c⟩
def h30 : Cell 30 := ⟨p30,by decide +kernel⟩
def p31 : Data := ⟨2,0x2185f7e085f86185f81f7df8618607e17df86189f8608208a082085f7df82185f7e1860861,0,12,0x14009404401600500980a00210020120082012,0x4ea8070c29200008761032544c800043b08192a2600001814c9d204cc00010ec2064a897000027104386547000043b08192a2580001950ca1c40c2000104ca86e209c00008261037544d800043b2a190827000021d840c95136000104ca86e209b00008765432104d80004132a1b8826800021d950c8413400004ea8070c28e00008765432104c800032099384299800021d950c8413000010eca8642097000027104386549000043b2a19082580001840ca1d50c20000f0c2064a88e0000786103254490000142a01bb0a3c0001e1840c9511e00010eca86420950000643821057350000289c3a0311a800021d950c8412800010eca86420930000786103254480000138821c32a3c00021d840c9511a00010eca8642092000087654321048800030a9943a019c00021d950c841200000c8064eb0269000087654321047800043b08192a23000021d840c9511600010eca864208e000087654321046800043b2a190823000021d950c841160000c0704a82e6a000015387046235000043b2a190822800019521cc840b600000ca8e462045000006107235422800000a99203b09000001d950c84112000002a6e80c4440000046320157180000023193a8085c0000144dc1188880000020a6e8c45500000657410321d8000028193a0b08c00001144c981caa000002ae680c4260000006324517180000030b82a190ec0000018c9c5142e000002864e0ac23,0⟩
def h31 : Cell 31 := ⟨p31,by decide +kernel⟩
def p32 : Data := ⟨1,0x8218207e08208608208208208208218207e08208608208207e08208218208208208608208207e0820821820820820860,0x817f8080818080808080817f8080818080808080817f8080808080808080817f,48,0x5282901420a004b0250124090043021410408104001a40d006103001680b0052028012809204202080a4050025012008003401800b0050014009004001800a00202002100200210020120002012,0x43b2a19082740000421d914c934000086e20b0c46300003285467104d000030a993c2018c0001521d804c9340000210eca8648a00000375418623180002a43b08192280001521d840c9000000ed0a846209a000032854761045000010abb1c2018c0001da150c841140000ed0a8642080,0x3c00910a4d0726c292804a60240001a68005c52002c9b801086a005791801b47a020e400452400148008938ac011c0c99025001288114e0c800034f000b91400594100210cc00af1d003695c001480089f818190011190107278015e0485280000000380000000048000005840000000002611eb087d00642f8bc090010000000070000000004000000b020000000009c83a650c200c85f003cd745e0481d8000000000000000004800000282000000000409538636100642f8bc0900006be00172e802769201aa9e878015e0480800000000600000000020000001810000000004bc5a8536100642f801e67a110a400457422008008a4802e8b60606400448c05391701608400454c041c9e00578120d2000000000000000000602000000b400000001b188560ff40190be2f0240a0000000000000000003000000001d400000002d8c12a470803217c00f3311781204000000000000000000180e0000001600000000a870d523840190be2f0240001af8005c62009d91806aa7a100a400456c3c00af0242cc0000000140000000010000000024000000000aa0719c30803217c5e04800035f000b96c013b3d0f002bc09090000000000000000000a05000000b00000000074186c23c200c85f178120000d7c002e31004ecf422008008ad80322920606400448c033c2101c045c072c2d0d0220022ba03cf93818194404ab00400000242000002830000000014000000000c0003591cac43e803215c56008000002010000000600000000080000000018000534bc5a86100642b801e6862b00400000102400000c1400000002c00000000000001c0aa071b0803215c56008000357000b90c013b1900d55144404ab0040000010080000041c000000000000000002c000142720e9b0803215c00f345138320022862900400446401742d010720022a6029ca38088020022b622025580200000120800001600000000006000000000a00018d0254e1840190ae2b0040001ab8005c5a009da28300900115301072880956008000003e28000030000000000400000000000180256cd900fd00642b8ac010000000cb00000400000000000000000000003006a795281c200c857003cd4c56008000003ae000001000000000040000000000000025185b48e100642b8ac0100006ae001729802762a01aaa28880956008000005850000048000000000000000000000280360c3a11e100642b8ac0100006ae00170a802768a1608400454c0191510303200225a02ab0b80b02320396118002900114301e7cfc44048f004b81284392c04aa0640001aa8005c5a002ca1801085e00578f801b48a020e4004544041ca202558020000017400000080000000000000000000000200d8a4f307840190ae2b0040001ab8005ca2009da2858090011530303200225a00de0b8281900114300848ac5e0489024e00274113c00ad0240001ad8005c7a002c9d8010872005789801b4be060640044840c0c9e00578120800000000000000000000020000017400000000f2a4d907840190be2f0240001af8005c42009d9e8b409001123010720022b600de238002900115d0084964001484024004444003c3100ec85407284f0517cd421964b08c2c6c⟩
def h32 : Cell 32 := ⟨p32,by decide +kernel⟩
def p33 : Data := ⟨1,0x8218207e08208608208207e08208218207e08208608208207e082082186082082086082081f7e0860821820820820860,0x7f8180807f8081808080817f8080818080808080817f8080808080808080817f,43,0x29014009a04b025012008a043020810006903401840c005a02c014009404902000a8052028012809004001800b0050024009004001800a00202082100200210020120002092,0x31704268549000039a0831429a800019e150c8412c0000ce8b064028100008765432105000002a3c1883122800021d950c8413e0000c2864e0b0640000546703281458000338192a4098000021d950c8413c0000c8264e10a63,0x1a580040660000069203208a0044008258a10000652001708800b2820042198015e9200661a8020c4a032088008aa818190011290381280094e0080000602800300000000004000000080180256cd903fd005a2789c01000000070006000000000020000003005009cb8a401c200b44f0037d2c4e008000018000010000000000200000038060045a85348e1005a2789c01000069e0017258024e8e2700400000c1c00080000000001800000000300016e292470802d13c4e00800034f000b92c4e00800034f00001a5800968e00c60d8097e820a0640044fc0c0c800894824094e008d0a4c01280112a04a30c40001a38005c56002ca0801086200578d801b49e00828980041001117000520022520606500129c0100000009000a5000000000b00000080d00074236c10fa00b44f1380200000008000020000000016000000414000f306d8a18401689e006f9f89c0100000009000a5000000000b00000080000074236c10c200b44f138020000d3c002e3f0049c5c031941100129c0100000004000100000000003000000205000c98b07a6c200b44f0037d044004a70040000142c001000000000024000000400000a9c31a0f0802d13c4e00800034f000b92c012741005485c1a1480089f805427a20025380200000008001660000000000000001218000a502d4e18401689e270040001a78005c7a0093a088c1900113f0303200222e00d41481c0900111b01fb07c001484024004514003c47021b4440a0d1503d9d240f923304014b4⟩
def h33 : Cell 33 := ⟨p33,by decide +kernel⟩
def p34 : Data := ⟨1,0x8218207e07e08608208208208208218207e08208608208207e08208218208208208608207e07e0820821820820820860,0x817f8080818081808080817f8080818080808080817f8080808080808080817f,40,0x5282901420a004a024010808104001a00c005a02c014009404201480a004a024010006803001600a0048014009004001800a00202002140200210020120002052,0x43b2a19082940002040c951d9440000ca84620f09e000081032547652000030a993c2019000021d950c841480000ca84620f0a100008765432105180002a33c1900a2c00001cd506098c800002064ca90e8200005467810234500001900c2a33a2c0001840c951e0ba00010eca86420a2000076458320141000001922bb0c27800021d950c8414200006408aec308a,0x7200390014860240072002286000a40044a40014840240044c4003c33002f44400e81b0044c54⟩
def h34 : Cell 34 := ⟨p34,by decide +kernel⟩
def p35 : Data := ⟨1,0x81f7e08608217e08208608607e08218608208208608208208618607a17df8208208608208218207e08208608207e0820,0x818181807e807f7f8080817f8080818080808080817f8080808080808080817f,34,0x1d00d8054026012008804102000d206103001600a004802000a004c025012008804001600a004800400100280180200210020320082092,0x64732105838800043b2a190829c0000c805951e1160000ae2c481068e00006178532044880003a31942809a800000e05951c932000006c4ea8308400003107254864b8000398c2930225400000e05915c93e00010eca86420a600000381654724f0000031aa394099000001c9520c58c400004e106a8c260,0x33d000809c00000ccc180c8000319000018a830193a148014411420000ca4002e1500164ec008419002bc9c01143d005387401c190011330c81230190000632000031501142002236070640044a400a133038321819001139000f0fc01223d005a894⟩
def h35 : Cell 35 := ⟨p35,by decide +kernel⟩
def p36 : Data := ⟨1,0x81f8208218607e08208608608208218207e08208608208208218208207e08608208207e08617e07df7a1820820820860,0x818180807f7f7e808080817f8080818080808080817f8080808080808080817f,32,0x6102a0140098049024010408003201800a80520280108080029014009404802000c0050010004002802402002102202200020d2,0xec8b0640283000064732105839800008431aa39250000040c9d51a10400010cea84620a90000617853204490000433aa11882a000008418d51e12e00010eca86420a9000071685230449000043b2a19082a00000c41c951a12e00000c68ae430a50000072456318528000031a2b90c274000018d51c8614800000e4a8c630a400005406381724d0000031aa390c18800001c9518c60c400000c6a902e45c,0x702438121809001137000f0cc⟩
def h36 : Cell 36 := ⟨p36,by decide +kernel⟩
def p37 : Data := ⟨1,0x81f8208218607e07e086082181f8218218208208608208208218208207e086086082081f8608207e082082182081f820,0x7f7f7f80818181818080817f8080818080808080817f8080808080808080817f,37,0xa9054028414009804802000cc06402b01500a004202000a4050025011008003001600a0048012008003001000400102302240200210220220102052,0x5da148c11380000c8e650a026d00000683245174780000141b2a0ba4000000a0d9505d08000062104a8ce97,0xc510038802e40001978005c3a002c8a8402900112d000520022561e2629a00440001a08005c7a1e2629800033d000d4940e0c800891818110011150d802900900000000000c00060080001003b0054d9a207fa009c4912012000000000000000c008000e00b4007193640384013892006399890090000000000030002006000000ca0070b85491c2009c49120120000d24002e330043c744804800000000005000300400018008003a596482e1004e2489009000069200171989009000069200003330012c740174150117cdc0e2c80089281c1900112b0d8029009000000d00000005a00c000900060083472b10fa009c4912012000000a00000000200e00080000005739074d8401389200639689009000000c00000003b000000900060045812a70c2009c49120120000d24002e2d0043c9402d1370d8029009000000000000005a00c000900060083472b10c2009c490031cdc3600a40240000000000140010018002c0030004289e60f0802712448048000349000b8cc010f37004e8b40628800892804e27a060440044540c089b005201200000140000000200180008000c00472f16a184013892240240001a48005c7a00879b818110011150005200224a00c82381c1900112d00798ac0e0c8602400444c003c1d020205c0d02270388484⟩
def h37 : Cell 37 := ⟨p37,by decide +kernel⟩
def p38 : Data := ⟨1,0x81f7e08218217e07e08608217df7a18617e282086082082082186082081f86086082081f8207e08208218618a07df85e,0x7f7f7e80818180828080817f8080818080808080817f8080808080808080817f,31,0x2a4142098048020410006503081500a004102000a4050025012006803001600a002000800200300280200210220220182012,0x210c68ae49c00006473258013c800000c31aa39244000004c9d51a10200010cea84620aa00007462385013600000131c2a0ba1000021d950c841540000c8e650a026c000003728541642000003419228ba4800001e08d14592400002c70ae4089d00004768501323180000312a41b899000001cd520984c80000a82c700e48a,0x19b80040520000066a01c009b0a410a204a1000065200170a800b26e00420e8015e6a0066158020c460000063201800950a418920499000064e001709800b25600420c8015e6e00661480029001123004c47c⟩
def h38 : Cell 38 := ⟨p38,by decide +kernel⟩
def p39 : Data := ⟨1,0x8217e08208208608208207e07e082182082082086082082082082082182082082086082081f820820821820820820860,0x7f817f80808081808080817f8080818080808080817f8080808080808080817f,47,0x26813009604a0228110086042020810006903401940c8060024812008a04402000a80520280130094048022010808003401800b005002400a004801800a00202082400200610020020002092,0x6185423704b80000842a11bb22c000186150c9c12e0000210a864ec8b00007503264183280003b21908429780001d60408d912e0000eb02064c89700004163258703280002a40811b3a2c000152040c99d160000ce064a9025e,0x81c8008a7818294404ae0040001680000001800000000002000000004c00013364ac1fe80311745c008000580000000480000000000200000002d000040b83611e100622e801dea62e0040002e800000010000000000024000000040000095c1b20f080311745c00800035d000b94c01371900d25140c14800895888095c008000480000000500006000000581800000400003a12eb087d00622e8b8010000900000000b00000000000a05000000400001823c670c200c45d003bce45c008000200000000580005000000000800000480002941e3386100622e8b80100006ba00171c8026e5601a4a2888095c008000200000000180002800000080000000480005145b8636100622e801de8a2202570020000ea0000000400000000000c000000018000007709523840188ba2e0040001ae8005ca6009ba2802c472060a40044ac02c12703812002232033d0d814664613024207288095c008000060000000200000000000100000001d80004ba83540e100622e8b80100006ba00170d8026e8a1506400454c0c14800895803704a00f19381009001119008e5540cb1350040e400454c0c14a40256002000000b4000c00000000010000000000020060099b3640ff40188b22c004000002c0002400000000010000000000140280205c3188f0803116400ef4f160020000017400080000000001200000000002000004ae18d07840188b22c0040001ac8005c9e009b8a8069292060a40044c44804ac0040000024000280003000002c0000c00000002001d095b443e803116458008000004800058000000000500002800000002000c11b6386100622c801de7a2c00400000100002c0002800000000004000000024014a0db1c30803116458008000359000b8f401373100d25244804ac00400000100000c0001400000400000000000024028a2c1f1b0803116400ef4912012b001000000750002000000000060000000000000c0003b8a491c200c459160020000d64002e4f004dd2401623d0305200226201609381c09001115019e86c0a331f0981210394804ac004000000300010000000000080000000000c02c025d429a070803116458008000359000b86c0137490c02200229e060a40044c401b8250078c9c080480088a80472a20658978020720022a2040e4305200224a180451012b801000040000000000000c000000b03000000200007981a650c200c45d170020000d74002e27004dd142a0c8008aa810390014800892800785600f19881c09001119008e48c028f350040e4004554081c860a40044942a0ca40256002000000800000000180000160000600000000400f302d4a1840188b22c0040001ac8005c4e009ba486011001151020720029001125000f0c401e32b0381200222a011c8f8051e5e0702420120031001141000f0dc00673d00d60e406494704d710c⟩
def h39 : Cell 39 := ⟨p39,by decide +kernel⟩
theorem part20 : Okay 20 40 := (linkRange 20 30 40 (linkRange 20 25 30 (linkRange 20 22 25 (linkRange 20 21 22 (cell 20 h20) (cell 21 h21)) (linkRange 22 23 25 (cell 22 h22) (linkRange 23 24 25 (cell 23 h23) (cell 24 h24)))) (linkRange 25 27 30 (linkRange 25 26 27 (cell 25 h25) (cell 26 h26)) (linkRange 27 28 30 (cell 27 h27) (linkRange 28 29 30 (cell 28 h28) (cell 29 h29))))) (linkRange 30 35 40 (linkRange 30 32 35 (linkRange 30 31 32 (cell 30 h30) (cell 31 h31)) (linkRange 32 33 35 (cell 32 h32) (linkRange 33 34 35 (cell 33 h33) (cell 34 h34)))) (linkRange 35 37 40 (linkRange 35 36 37 (cell 35 h35) (cell 36 h36)) (linkRange 37 38 40 (cell 37 h37) (linkRange 38 39 40 (cell 38 h38) (cell 39 h39))))))
def p40 : Data := ⟨1,0x8217e08208208608207e07e07e082186082082086082082081f86082182082082086082081f820820821820820820860,0x817f81807f807f808080817f8080818080808080817f8080808080808080817f,40,0x5502a0134098045020810006903401940c806002201040800260128090044021010006803001600a0048014009004001800a00202282400200610020220002092,0x1d40c99060cc0000ec864210a6100008765432105580003ac0819322600001d4618c81108000006ca8304e7100001068354724a00003392a418828000019e150c8414e0000ec064a83067,0x313030520022560025a781c090e049e02528020000a00000c00000000100000261600099b2540ff4015096250040000000000800000000100001f0280020d41ae470802a12c00d347128020000e000004000000000c0000181400007708b2384015096250040001a58005c8e008d8e89401000070000060000000008000031000004ab29c05c200a84b128020000d2c002e47128020000d2c000068e00258e803002e02479e818290011270305278094a008000080000200000000030000580600002d14bc1e1005425801a67a060a400449c0e0c80088b81c0900111d005fc9408048008a3803aa36036a2781c090804800c40044e4003c370019cec07803301eacfc⟩
def h40 : Cell 40 := ⟨p40,by decide +kernel⟩
def p41 : Data := ⟨1,0x82182082081f8608207e08208208218207e082086082082081f8208218218208208608208207e08208217e0820860860,0x7f8180808180807f8080817f8080818080808080817f8080808080808080817f,40,0x5482a014009a04c024011408904102000d2065032018009204502000a004a024010808003401800b0050014008003001400400102202480200610020220082012,0xcf0a846209b00007054632814200003a0190b2c1a4000151e00c985160000c6820e50a6d00005468301724d0000328b90241aa80001da150c841180000ed0a8642081,0x1c0252002000018a000000000000d0000007600008fb25403f401509224004000002800000000000240000015c0001ac61308f0802a12400d34512002000014000000000000080000002e0000d6a5390784015092240040001a48005c8a008da18900100000a7000000000000680000010000045b29c03c200a849120020000d24002e45120020000d24000068a0025a1803003202479c800290011290300200224e0c16218f00400018f8005c32060040044440c008c16218f00400018f8180100112700164440e0c80088c8016c760b064004534010c2d030027009480080000048000050000005980000040000e212eb387d005424890010000004000000000000b300000020005c981a670c200a8490034cdc4800800000200000180000008000000480062945b8536100542489001000069200171b802364e017a9c87009480080000048000028000001d800000400003a15086361005424801a6721c025200200000b800000000000050000001600008e60d52384015092240040001a48005c8a008d9c8028c6e0600400449c0289110383200223202f71181c193804a4004000001000002c000000040000024001e8a0f19430802a12448008000349000b844011b3903832002232060a400449c019c2b1082200226e00f9148182900148402400444c003c3f0019d0c08a617029c46c⟩
def h41 : Cell 41 := ⟨p41,by decide +kernel⟩
def p42 : Data := ⟨1,0x81f8608608207e082082186086082181f7a08208608208208608208207e08217e08208208217a07e0821820820820860,0x81817f807f7f7f808080817f8080818080808080817f8080808080808080817f,36,0x70030814809604a024010c08204001a40d0060025012408204001480a004202000c0058024008003001400800200480500200610420120002092,0xeca8065028800007543210865080004338811aa2b40001d40c861195400010eca86420ad0000614235807550000209b12c039d40000940dd9204ea00010ce2046a8ac00004375810624f0000218ac31381b000021d950c84158000004c30a8e69e,0xb82200290014860a400521009001139030520022460702400446c00921d002f44400e8170044cbc⟩
def h42 : Cell 42 := ⟨p42,by decide +kernel⟩
def p43 : Data := ⟨1,0x81f8608608207e07e082182185f8a185f7df82086082082086086082081f8217e08208208207e08208218217e07e0860,0x7f7f8080818180818080817f8080818080808080817f8080808080808080817f,36,0x7083801820a504a024010a08003501a40c004a0248108080029012008804201a00c0058010006002801000400100500500200610420120102012,0xc2046a90e9e00006082354175500003040ba291a5400001a05d508d54000004c2ea9069e,0x60a4000006720010178000019b87090d67c19000067e000033b0012ce438486b0000672001a9985c1136088110421920000ccc002e1100164dc00842f002bc6c0195430073c9c00000d04384c6b20008000321000b86c2000980e410d21089000064600170d800b2620042108015e72009497818290c14800a40044cc003c370019c9c01e4250109114⟩
def h43 : Cell 43 := ⟨p43,by decide +kernel⟩
def p44 : Data := ⟨1,0x8218207e081f8608208208208208218207e08208608208207e08208218208208208608208207e08208217e0820820860,0x817f8080818080818080817f8080818080808080817f8080808080808080817f,38,0x1480a004a0248120086042020810006903401800920290140094048021010006803001600a0028012008003001400400102002580200610020120082012,0xca24608f0a9000087654321058000032a11883c27c0001944c811e15000010eca86420af000065132780433000028b3c192025c00021d950c8415c0000ca84620f0a200000162354784b000033c2a11882900001519e0048d340000cf0a86420a300006103254783080000a93b41822b00001da150c8411a0000ed0a8642082,0x20e430321859041c8008a180439041c86064004464003c310583200226e0049178182900148402400444c003c410019c5c01693d0065074⟩
def h44 : Cell 44 := ⟨p44,by decide +kernel⟩
def p45 : Data := ⟨1,0x81f8208608217e08208608608208218207e08208608208208618207a17df8208208608208217e07e08208608207e0820,0x818180807e807f7f8080817f8080818080808080817f8080808080808080817f,29,0xe80540280130090044020810006803001200800250120084040014009001800400100280580200610020320082092,0x191cc84160ee0000d0ea86420a300008765432105b000033ac0992021400021d950c8416a000006c4ea8309000008765432105a000033c2a19082a000021d950c8416600000682d0ae4ad000047658102355000043b2a19082c80001c1914c8612200010eca86420b1000067854231056000001b2a39409c400001c9520c59480000a84e106c28b,0x30521009001115030321c19001125000f0a4⟩
def h45 : Cell 45 := ⟨p45,by decide +kernel⟩
def p46 : Data := ⟨2,0x81f8208608217e08208218608208228207a08208a08208208608208217e082182086081f8217a07e082186082081f860,0x818180807f7f7f7f8080817f8080818080808080817f8080808080808080817f,34,0x1480a004b025012008604102000d20680300124080029014009004202000c0050024008003001000400100480580200610420120082092,0x32391882c1e00001a1d508c414800010eca86420b7000067581234043000018a13382c1f4000081518de050c0000084e62cb07800004315826703c800033c2a11882c400019e1508c414c0000104a8e62ca4,0x520c5100348034400019a8005c36002c8a8182900112900052002262060a400521009001137000f05c0067390056c4c⟩
def h46 : Cell 46 := ⟨p46,by decide +kernel⟩
def p47 : Data := ⟨1,0x81f8208608217e08208218608208218207e08208608208208608208207e082182082081f8217e07e082086082081f820,0x818180807f7f7f7f8080817f8080818080808080817f8080808080808080817f,34,0x1480a004a024010c08204001a40d006002000a4050024010808003001600a0048012008003001000400102482580200610420120082092,0x10eca86420bb000067581234043800043b2a19082e800021d950c8417200010eca86420b800000764532184e000033c2a11882d400000986151cd320000d0ea86420a8,0xe048702400521009001139038221801001111000f09c00921b002f4b4⟩
def h47 : Cell 47 := ⟨p47,by decide +kernel⟩
def p48 : Data := ⟨1,0x81f8208608217e07e082182181f8218607e182086082082086086082081f82182082081f8207e08208218618607df85e,0x7f7f7f80818180828080817f8080818080808080817f8080808080808080817f,32,0x7082941480a004a024010208003481a008204001500a40480210100068030014004001800800200500580200610420120182012,0x32391ac009e800000588d521d2c000006c50a82e9000006748523103680000130baa41a640001da150c8411c00002050ae6c88f0000706453218490000343aa118829800000d95209c4e20000c2ea84700a0,0x149e06470020000c74000062e042040044c4001480089183801000063a00003170099200223e000000c7400202d0305200223e003411818010011330048c8401de3d0082494⟩
def h48 : Cell 48 := ⟨p48,by decide +kernel⟩
def p49 : Data := ⟨1,0x81f8608218207e08208608218608217e07df8208608208208217e082082086082082081f8207e08208218217e081f860,0x81817f807f7f807f8080817f8080818080808080817f8080808080808080817f,32,0x7003041500a104482000c8061030011808a042020009004001a00a0028012008003001000400100b00600200e10220220102012,0xea846210ca200007681023545a000043b2a19082f40001da040c951700000ecb0246808800008765432105e00002102c38b1ab4000109d60058d3e000084e02c6b0ab00004026358173c00003038c1922a480001081618dc4da0000f0ca84620ac,0x30520a832002276060a430521c01001111000f0c400672b002bc6c⟩
def h49 : Cell 49 := ⟨p49,by decide +kernel⟩
def p50 : Data := ⟨1,0x81f8208218217e08208608218208218207e082086082082082182082081f86082082081f8207e08208218618207df85e,0x818180807f7f807e8080817f8080818080808080817f8080808080808080817f,28,0x54028414008104001900c20600208100050024010006002800a004001800800200b00680200e10220220182012,0x323992c009ec0001a1d50c8415c00010cea84620bf00007865423105a800043b2a19082fc0001a1d50c8416a00010cea84620be00003042785615d000043b2a19082f80000810da15c5740000ed0a864208300001046385724e00003c32a11882c40001a1d50c841620000a82c700e494,0x700438021801001135000f0c4⟩
def h50 : Cell 50 := ⟨p50,by decide +kernel⟩
def p51 : Data := ⟨1,0x82181f7e086086086081f81f8218207e08207e08208218217e07e082282181f8218a07e086082081f82081f821860820,0x7f817f7f7f8181818080817f8080818080808080817f8080808080808080817f,35,0x2941420a004a021410005a02c014809204202000a404a024011008003401800b0040014008002801000400102502900a00210420120102012,0x1d5840ca113e0000c2ea847009f00001756204834780003c30811aa2a80001585cd02091e0000d0ea86420aa,0x7802181902208628409d20000cec002e2900164442a1080089a8181900111b0e002880905000000000000b000008900d014a23c670fa00944511012000000000000006000004800a152316e18d8401288a005fa188809030000000000000000009400c072b81a650c2009445110120000d14002e430041ca44404850000000000003800004c0008012a6185b61004a2288809000068a00172188809000068a00003430012ca4016c11010fce4062880088e8181900111b038d214710a5c800032f000b87400591b088020022861c005101200000000e00000c00001a760010a9925403f401288a2202400000000000000800000dd400031ae12a470802511400bf351101200000000600000c000000f80012a57094038401288a220240001a28005c6a00838e888090000000030000040000070c0009b2506a81c2009445110120000d14002e35110120000d14000066a00258e802d836021f9c808610011110e0028809000000005000009000001b00008a4706c23c2009445002fce43800a202414000000000002c000022400005288f19c30802511444048000345000b90c010739004c8d4022080088e81c6900111103032002236015b8c80ecc46070440044a4085a15034d0ac0e28170394c7c⟩
def h51 : Cell 51 := ⟨p51,by decide +kernel⟩
def p52 : Data := ⟨1,0x81f8218608207e08208608218208218207e08608607e081f86181f7a181f8208208608208207e082082182181f7e0860,0x8181807f7e80807f8080817f8080818080808080817f8080808080808080817f,26,0x1500a0044020009404802101000480210100050024010003001400400100b00940a00a10020320102052,0x343aa19082bc0001da040c9517e0000d0ea86420b800006785432105f80003c308192a2e000021d950c84180000048070e2caba00005427183604780003b42a190824c0001da150c8410a000040870cae2ba00004028356173c000008132c1ba23c000010a0c5d58f00000481062eac69,0x70643832181900112f000f0cc⟩
def h52 : Cell 52 := ⟨p52,by decide +kernel⟩
def p53 : Data := ⟨2,0x81f8218608207e08208218218208228207a08608a081f81f86082082181f82181f8608208207a082082282181f7e08a0,0x8181807f7f7f807f8080817f8080818080808080817f8080808080808080817f,32,0x52829014008504001680b004a021010005002401080800300120080028010006002801000400100d00940a00a10420120102052,0x6875423105800004338811aa3040000d0099c6157400010eca86420c100007685432104300001021bb2c0ae800010c159c6095a00000482ecb06ad,0xa4005208690040802c40001968005c42002c8d81c710011170005200227a000a418a21099066c8000337000b89c005915031420022460110418a210990010d2147900408000321000b87c00591b00210fc00a137002f89c00e9150045044300880089e802d452040240044c4025e1300a2474037d2f00ea064⟩
def h53 : Cell 53 := ⟨p53,by decide +kernel⟩
def p54 : Data := ⟨1,0x81f8218608207e08208218218208218207e086086081f81f86082082081f82181f8208208207e082082182181f7e0860,0x8181807f7f7f807f8080817f8080818080808080817f8080808080808080817f,32,0x52028010a08002c0128084040014009404802101000680300120080028010006002801000400102d02940a00a10420120102052,0x4338811aa3080001e18408d517e00010eca86420c20000768543210438000343aa19082fc0001e1840c951680000d0ea84620b4,0xc10860643852181900111d030321c01001129000f04400922d002f45c⟩
def h54 : Cell 54 := ⟨p54,by decide +kernel⟩
def p55 : Data := ⟨2,0x1f7df8618617df85f86185f85f8617e185f85f8617e186185f7df8617e17df8618617df85f,0x8181817f7f7f7f807f817f808180808080817f80808080808080817f,7,0x280220240220060082022,0xc8ae64204700000107245632a8000032a3881911c00000c9c15184aa00000420e6c8a47000005376420115800002b1b80a111c0000109c58d40aa00000284e0ac64700000647532101580000230b91a811c00000d41c91848e00000a0e6c28455000001274630515800000b3a11829540000159cc05085600000c6ea84205500000547632012a800000a3902b18ac0000119c48d4056000006ae048c22b,0⟩
def h55 : Cell 55 := ⟨p55,by decide +kernel⟩
def p56 : Data := ⟨1,0x8218207e08208608208207e08208217e08208208608207e07e07e08218a082082086082081f81f8a0821820820820860,0x7f8180807f80818080807f817f80818080808080817f8080808080808080817f,37,0xaa053029014009a048021810408003501800b40590288140092048020009804402000c8060020009004001800a002020821002202400201600020a2,0x158c410a1d4c0000a8ec421068c00006745032814600003a2c188312780001d9508420d1800008ace065028c000065132708453000032a409938278000159e0c41093c00008ed0264a09e,0x320887024203224093004a30040280001c00000002400c02000000530af5817e802711c460080000003800000002001801000002ce45d300e1004e238018e8a2300400c0000000000001801c0100000322c168a470802711c46008000347000b914010f3b118020060000e00000000800000c0000180b1745238401388e230040001a38005c8a230040001a380000d14004b3b005d08c045f31012284c0c0c80088e8101900112902032181912049802518020000001200000a01801001601a000e864d421f401388e230040000001000000001c00800c01400326e0069b0802711c00c72f118020000001200000600000801401800030a4d6e18401388e230040001a38005c5e00879488c010000000400000300a00900000c00052186b70c2009c47118020000d1c002e2f118020000d1c000065e002594802e83a022f98809142609024c0128c010000000900000500c00800b00000074326a10c2009c470031cc43004a30040140002c000000018004024000000a81f120f0802711c46008000347000b914010f31004e8bc0246130303200223a040640044a402c7170381200224603e0928140900113b0205cf40842110359c540d9241036f4cc⟩
def h56 : Cell 56 := ⟨p56,by decide +kernel⟩
def p57 : Data := ⟨1,0x8218207e07e08608208208208208217e08208208608207e07e07e08218608208208608207e081f860821820820820860,0x817f80808180818080807f817f80818080808080817f8080808080808080817f,34,0x1480a0048824010808104001a80c005a028012008402a013008804001a00c8060020009004001800a00202002140220240020160002062,0xca6f04802bc000063510782439000043b22881930c0001159e0c805180000c82f00a46bc00008765432106180002a33c0811a300001850c9e014e4000026c490e0a95000063510247856000031a883c121a80001850c815e1580000c2864f00a6a00007654210834680003b2281940a3400015da0c41094200008ed0264a0a1,0x406420321019001c820e4203200222e050240044ac00671100248c400bd15003a084⟩
def h57 : Cell 57 := ⟨p57,by decide +kernel⟩
def p58 : Data := ⟨1,0x81f81f8a08217e08208608608208217e08207e08608608208a17e17217df8208208608208218207e08208608207e0820,0x818180817d807f7f80807f817f80818080808080817f8080808080808080817f,26,0x1900a004c022010408003001600a205002000980440200090040004001002801802202400203600820a2,0x15d908420d7c0000c8e20650ab2000065732108458800038a1902c32b000021d950c8418c000040e70c28aab00001746250835f0000233a81940ac80001d58c8061158000040e708ac2ab00005674201835e000043b2a190831400009c0e1145960000042c8a70e09f0000876543210620000122b09c38294000051d88160d7800004e070c2a8b000002546138704f8000130a29c3829400009c114e184e000004e1068ac262,0x80c87064004494⟩
def h58 : Cell 58 := ⟨p58,by decide +kernel⟩
def p59 : Data := ⟨1,0x8217e082086086086081f7a07e17a17e18e08208608207e08207e082186081f8608607e085e8df85f721820820820860,0x7f817e808081838080807f817f80818080808080817f8080808080808080817f,24,0x5302000c004802081000540260120088032010004802000a004024824002206404200600020a2,0xa6ec821049800007641032855200003ac1908322a40001d60c805915a0000ea06502c89f00008765432106380003a923081c2140001d60c805917400008ae0246d08f00004172350685980000312a0c1b9f40001d60c84191640000a8e6420d08c00004172350863a000039288321c1c80001e14c84191420000f0ac80264bc00004678123505280002939c2300a54000098204dd14ea00000c502a86e64,0x1409⟩
def h59 : Cell 59 := ⟨p59,by decide +kernel⟩
theorem part40 : Okay 40 60 := (linkRange 40 50 60 (linkRange 40 45 50 (linkRange 40 42 45 (linkRange 40 41 42 (cell 40 h40) (cell 41 h41)) (linkRange 42 43 45 (cell 42 h42) (linkRange 43 44 45 (cell 43 h43) (cell 44 h44)))) (linkRange 45 47 50 (linkRange 45 46 47 (cell 45 h45) (cell 46 h46)) (linkRange 47 48 50 (cell 47 h47) (linkRange 48 49 50 (cell 48 h48) (cell 49 h49))))) (linkRange 50 55 60 (linkRange 50 52 55 (linkRange 50 51 52 (cell 50 h50) (cell 51 h51)) (linkRange 52 53 55 (cell 52 h52) (linkRange 53 54 55 (cell 53 h53) (cell 54 h54)))) (linkRange 55 57 60 (linkRange 55 56 57 (cell 55 h55) (cell 56 h56)) (linkRange 57 58 60 (cell 57 h57) (linkRange 58 59 60 (cell 58 h58) (cell 59 h59))))))
def p60 : Data := ⟨1,0x8217e08208208608207e08207e08218208208208608207e081f82082186082082086082082081f860821820820820860,0x7f817f808180808080807f817f80818080808080817f8080808080808080817f,38,0x15409a04c8240112088041020410006a03301800940460210100050026012008804001a00c8060020009004001800a00202202440220640020260002062,0x31ac38821240000105e14c9812000008ca64210ea700007548132604c80002bb418821264000151a0c41c92c0000ec90264a096,0x50240044fc0e0c8902400018980000c44081c80089f8103912049b005181200001200000000e0016600000100038855ac0bf401408e230240000100000000140002c0000018029c207248f0802811c00cb271181200001200000000200156000000c000e04b89078401408e230240001a38005c4e008988805ba6e01840981039001141048126c014604800006038000000000040005806804a29935087d00502388c0900000001000000000004000a00c00983526b70c200a0470032d044604800005028000000000048000006002118c35b86100502388c09000068e001720802263a016e9b806102609024d8028c090000010000000000000400050070098ba203c6c200a0470032cdc3600a30240000180000000000015c0000010032e00e8a470802811c46048000347000b89c011337004f874024e130207200228201521e8140900111101870bc0994310281224093600a30240000301c000000000020002c00002514c9a8430802811c46048000347000b8f4011337004f84c0a0480088881019001141006fd0c0e0c80088e8042a2e0502448126c014604800001000000001800600000003005a84bd240e100502388c09000068e001717802266e009f0981c19001117030120022221306400450401ea43020721829001123000f09c026b25039ccac0f032903cb92c⟩
def h60 : Cell 60 := ⟨p60,by decide +kernel⟩
def p61 : Data := ⟨1,0x8217e08208208608217a081f7e08208608218218208207e081e86082186082082086082082081f86082181f860820860,0x7f817f7f8280808180807f817f80818080808080817f8080808080808080817f,34,0x150099048022411008003501980c0044021010004c024011008003401900c0040012008003001400400102302440220640020260102062,0x82f0a64c09800002063817455c80001031c2a38ae4000180a0d505cf40000ea90264c098,0x1019080c87124212210c10000662001712800b2260706400447c080c80089d810190e0c8a064d00280090000c0000000000800b00d009145326a70fa009041100120000000000000008014018012f06a4d62184012082005d9d880090000a0000000000900000c004723186b50c2009041100120000d04002e3b0040c7c400480001800000000048038008040156202db6100482088009000068200171d880090000682000033b0012c7c016811010bcd4045a150305200224a060a450326801400480006000000000040058000048a299353861004820801766a071240044440111150305200224a0706400447c0192210203200227600f40c80d64860602400444c07081701ccc9c08272b021488c⟩
def h61 : Cell 61 := ⟨p61,by decide +kernel⟩
def p62 : Data := ⟨1,0x82182081f8208608208207e08208217e08208208608207e08207e08218607e082086086081f81f861821820820820860,0x7f818080807f818080807f817f80818080808080817f8080808080808080817f,34,0x1540a605002681200880430208100066030011808a040015009004402000d00640200090040014008002020826002206402200600020a2,0x72546108348000029bb208412400001d9140ca05360000a8f0420c68c00005467023814d800032a40993827c0001d960c41091800008ed0246a09f,0x702500021c091c048b1221950240001958005c2600300e81019001117038120022220e02458910ca8120000cac000064600258b800fa3a0b12218406400445c0043390f02238092a04800032b000b874080c80088b81409001135002bcf40e048008918020a220604400444c024f2500d285403754100e80dc⟩
def h62 : Cell 62 := ⟨p62,by decide +kernel⟩
def p63 : Data := ⟨1,0x82182081f7e08608208208208208217e08208208608207e08207e08218607e08208608207e081f860821820820820860,0x817f80808081818080807f817f80818080808080817f8080808080808080817f,35,0x280130091048022811208804082000cc0600230108054026012008804001a00c8040012008003001400800202002640220640220060002062,0xca6f04802bd00006351078243b800043b2a190832000014d9e04109300000a8cf046029b00004162350785a000030a193c029d80001850c815e15a0000cf0a86420c300005467810324b000030a193c029b40001d960c41091a00008ed0246a0a2,0x1404830e400721039061c8604400444c003c270019ca4009217002f454⟩
def h63 : Cell 63 := ⟨p63,by decide +kernel⟩
def p64 : Data := ⟨1,0x81f8208218607e08208608608208217e08208208608207e08217e08208208608208207e086181f81f7a1820820820860,0x818180807f7f7e8080807f817f80818080808080817f8080808080808080817f,27,0x3081440a0048022811008204001880c004202000900400180080024010004002806402206402202600020e2,0xc8e20650ab5000068754321061800043b2a190832c00019d60c41092600010eca86420ca00004765032815e800043b2a190832400019e150c8418a00000a6e430c8b60000576831042590000138228c1b3200001141ca058d3600008cf02a046c6000047681325054800001b2a0c392ac00009c0da05516000006a0e502c897,0x180900112d030121c09001125000f084⟩
def h64 : Cell 64 := ⟨p64,by decide +kernel⟩
def p65 : Data := ⟨1,0x81f8208218607e081f8a08218208217e082081f8608218208227e081f7e08608217e081f8608207e082082182081f820,0x7f7f807f8281818180807f817f80818080808080817f8080808080808080817f,32,0x50024412008904402000cc060021010004c02401100800320180090040012008003001000400102302640220640220260102062,0x15d908420d8400010eca86420cc00005768310425c80000a3392841b08000051a0d41c9720000d0ea86420c5,0x80c8706420321829080c80089b818110011150019ca4009217002f4ac⟩
def h65 : Cell 65 := ⟨p65,by decide +kernel⟩
def p66 : Data := ⟨2,0x81f81f8618217e08208608608208227a08207e08a08607e08617a17a185f8608208607e082181f85f8218608207e0860,0x818180817e7f7f7f80807f817f80818080808080817f8080808080808080817f,25,0xa004d0220104080030011408002401100800300100050010004001002806802206402202600820a2,0x191c40ca156c0000e830c0a46bc00004786150236600002b3c18821304000119d40ca056e00008250ec6a0ad0000521837046608000021b90b429f40000905c0da156c000090ec2a046c6000047681235056800033c22881931000019d60c41094c000028f040ac6bc,0x61641162101900112d000f05c⟩
def h66 : Cell 66 := ⟨p66,by decide +kernel⟩
def p67 : Data := ⟨1,0x81f81f8618217e08208608608208217e08207e08608608208617e17a081f8608208207e082182081f8208608207e0820,0x818180817e7f7f7f80807f817f80818080808080817f8080808080808080817f,26,0x14008a0440208100060020009004402000d00600240100028010004001022826802206402202600820a2,0x8765432106680002b3c18821308000119d40ca05760000cae642108b400005768342016600002bb4180a12e800019e11440c9960000cf0a86420ca00000365481725c800033c2288193180000859160dc13200002e904a0c6be,0x706438321019001131000f0bc⟩
def h67 : Cell 67 := ⟨p67,by decide +kernel⟩
def p68 : Data := ⟨1,0x81f81f8618217e081f8a08218208217e08207df85e8e17e28627e371f85d8608217e081f82081f86082186182275f85e,0x7f7f807e8381808280807f817f80818080808080817f8080808080808080817f,21,0xa00488204100060020810004c024010006000800200300680220640220260182022,0x19e11440c98e0000830e4a0c68800005678301426000000a4392831b080001085421cd8f00000290e4a0c6c100004217850634780000c2392831af80000611c8158d6c0000aed060284b300001847205635d000023b281940aa400019d61040c958000028d060ae4ab00000625483713e800010341b8aa1c40000521c8158d780000a82e500c68c,0x1019⟩
def h68 : Cell 68 := ⟨p68,by decide +kernel⟩
def p69 : Data := ⟨1,0x82181f8608208608217df81f8208217e08207e185e8a17e185f7e27a085f81f82182082082081f86082181f8217e0860,0x7f81807e8281808180807f817f80818080808080817f8080808080808080817f,26,0x10a08002c0140084040013009004001a00c8044014006002801000400102d02800a20a40420060102022,0x3a40811b2aec0001d0158c8610e0000a6e0248d0b900007481023655b800039a8843121e80001e191440c98e0000e902064cab600001468205734700002a38811b426c0001e11948c417a0000f082046caa900007043265183b00003c2081932a880001e1194c8415a000048e2106ca96,0x704420620022560406400446c⟩
def h69 : Cell 69 := ⟨p69,by decide +kernel⟩
def p70 : Data := ⟨1,0x82182082081f86082081f8208208217e08208208608207e08207e082186081f82086082182081f8608217e0820821860,0x7f8180808081807f80807f817f80818080808080817f8080808080808080817f,34,0x14c0a0043021410408002c8140092048022810005402601200800340190088040012008003001000400102c02880a20a40420060082022,0x5478023614d800022b4100b9a6c0001d960c4109360000ce90264a09b,0xe088510438c214d1000066a00170c800b2220704400449c0a0480089d81c112a0085024d812840100007000000000b00000090d18452ac603fa0090431080200000000000000a000000c1565220f890784012086005d9d884010000a0000000001000000600b84507c923c2009043108020000d0c002e3b0040c5402ad370d81284010000c000000000300000060b084705a291c2009043002ecdc0a2080088a8140900113b004f04c080c80088c808b26602421584411080c9b02508020000a0000000000000000818f247174c0384012086210040001a18005c2600819b810190011190d8128401000000000c00000000300d0891a4526b70fa00904310802000000000000000000a018092f7064d42184012086005d98884010000000005000000000007094c32b801a6c2009043108020000d0c002e310040c7c02ad370d8128401000000000c0000000030000891a4526b70c2009043108020000d0c002e1f0040cdc080c800898802b2320502400444c04763b017a4fc0614230382200222a033513818490828844040001a08005c2a002c89810190011310882210193604a1004000000000c00000003000426014a901edb0802410c42008000343000b8c4010337030920022320502400444c01843f006bc8c0e0880088a8040a2e0600400447c02f91103918840e711b03d94f4⟩
def h70 : Cell 70 := ⟨p70,by decide +kernel⟩
def p71 : Data := ⟨1,0x81f8218208207e081f8618218208217e082085f8627df7df8217df82186082181f86082082081f86082182181f820860,0x7f7f80808181808180807f817f80818080808080817f8080808080808080817f,30,0x1820a004282000b4059028010808002a01300800300120088024010006002801000400100d00900a20a40420160102022,0x754321086558000092029bc32e400015d188060d5600000482ecb06b9,0x40c41400400447c07409001121098025468a66c09000066e00170a85468a60000c540035130a8d14c00018a80000c4c0052110046c9c0818800895802e2760406400446c01e429008b074⟩
def h71 : Cell 71 := ⟨p71,by decide +kernel⟩
def p72 : Data := ⟨2,0x81f8208608217e08208218608208227a08208208a08207a08607a082186082182086081f82181e86082186082081f860,0x818180807f7f7f7f80807f817f80818080808080817f8080808080808080817f,30,0x14c0a00430208100059028012409004001200880400180088040012008003001000400100c80980a20a404201600820a2,0x1a1d50c8419000006cae10248cc00005678310425b80000ba314182b3000011da04c9416e00005008a2c6ec8,0x80c83144012200c90000666001712800b22a0612400446c0024800895804410440812840001948005c42002c88808610011350088208810250800c510048803240001998005c4a002c8a80108620050978017c5200749080228220406400446c016a19038c204410a3c82204006288024421320000c9c002e25001645400843100284a400be21003a47c0114110203200225600b50c81409001135007005c040d1301404dc⟩
def h72 : Cell 72 := ⟨p72,by decide +kernel⟩
def p73 : Data := ⟨1,0x81f8208608217e08208218608208217e08208208608207e08607e082082082182082081f82181f82082086082081f820,0x818180807f7f7f7f80807f817f80818080808080817f8080808080808080817f,31,0x28010c0820400140092048020009804802201000640300110080028012008003001000400102c82980a20a404201600820a2,0xacf068402cd00005678310425d800033a0c11a833400011da04c941760000d0ea86420c9,0x7024382218190e0480089481409001139038221801001111000f08400bd1b003a094⟩
def h73 : Cell 73 := ⟨p73,by decide +kernel⟩
def p74 : Data := ⟨1,0x81f8208608217e081f8618218208217e082081f8608607e18617e17a085e82182082081f82081f86082186182179f85e,0x7f7f807f8281808280807f817f80818080808080817f8080808080808080817f,23,0x28010208002401040800240100060022010005001800800200d00980a20a40420160182022,0xc830e0a46bd00007864510326580003420b91a83340001d58c80611700000f0c8a2064cc00005678342016580002b3c180a12d8000061189cc159800008cf0264a0bd00001356280746080001038b41a2a40000090600dd956c0000a62e900c490,0x80c8080c80088b8180100112b001646c⟩
def h74 : Cell 74 := ⟨p74,by decide +kernel⟩
def p75 : Data := ⟨2,0x2185f82085f86185e81f7df8618207e181e8208a08208208a082085f7e082185f7e1820861,0,12,0x24808804201a00400980a00250020160082012,0x4260137585d8000312081bac2ec00011d804c961760000ce82064b0bb000065482107357000032a438811ab800021d158c805a200010eca86420d1000060532817454000020a99403b2a00001c8410e195060000ca86420f0ae00006548732103700000130c1ba2b0800011d960c805840000c8e2064b0bd00008765432106800003012a1b8c2f40001950dc4209860000c2064a90ec300006143270585a800030a1938429dc000104958e01d7a00008ad0264e0af000072540836144000032a43881930c00019521cc841460000e408b062c870000874563201678000092039c32b080001018ca055d6a0000e42cb060887000087654321067800023400992baf40001c81160c590c00004e02d068a8400004860132575900002b2439900a9c0001a115cc84184000080c6502ea7700007216583044300001388241b2a100001a1040c95d640000a8d0e6420a70000456370182618000200992b43b0c0001c95860d011000008ad0e0264c300004568732015180004108239b2a080000c84121d95020000642090eca8200006548732102f0000032a139881140000144c9d8109c00000e8ac6402ce000007654321067000002930b9a02240000118c8415c64000008cea64201a0000045627301228000028193a0b1380000018c9505c88000002864ac0e44000000632541729800000a192b0394c0000018c9c5505a000002864e0ac2d,0⟩
def h75 : Cell 75 := ⟨p75,by decide +kernel⟩
def p76 : Data := ⟨4,0x2189f85f85f8a489e79e79f8a17e17e185e7e18e17df7a18e17e185e7e17e18df7a17e18e1,0,9,0x900300a80a00250220060082012,0xca420e870c6000045123760863000043a2b1180b4800021d950c841a40000ca90e64206f00004360127585d000032a390841ac0000115a1cc805900000862ac104ebc000065487103252000020b1183ac2e80001951e08c419000008ad0246e0b000004135628075e000032a43990829000004961c118d620000c482070aeba00006043218575d000010ac39b202c400018815060dd7800008ad0e0246a400006025438175e000022b439180a9000018806150dd8000004c102e6a87f0000350872461390000128c39b201c800019521cc840be000008aec64025800000512376041d00000232b9188338000009459cd008800000c8ae6402ce00000350472612200000029b38a1110000005491c18c8800000c8ea46201b00000657423102c0000029083a1b0e8000008559cc108400000ca4820e63b00000125470362100000229b00b90ec000019410c9c476000008a2c46e03b,0⟩
def h76 : Cell 76 := ⟨p76,by decide +kernel⟩
def p77 : Data := ⟨1,0x8218207e07e08608208208208208217e07e08208608208207e07e08218208208208608207e07e0820821820820820860,0x817f8080818081808080817f8180818080808080817f8080808080808080817f,34,0x14a0a4050828012008404082000c005a0280128090042012008404001a00c0048014009004001800a00202002140200250020160002052,0x42ace7080c40000810327654698000329883c1229800020c841d951a60000ca264f008a600008547632106980002a33c0811a340001519e0c8051a000042ea870c0a60000102385467468000133aa1c082800000c8061519d1a0000c0264f0a8a000008765432106980003b22c0811a340001d9160c8051a000042aec7080a60000102387645468000122bb1c082800000c8061d9151a000080264b0eca0,0x140c800a4005200290014840240044a4003c110019cb400921b002f454⟩
def h77 : Cell 77 := ⟨p77,by decide +kernel⟩
def p78 : Data := ⟨1,0x81f7e08608217e08208608607e08218208208208608208208618207a17df8208208608208218207e08208608207e0820,0x818181807e807f7f8080817f8180818080808080817f8080808080808080817f,29,0xc804c024011008204001a00c206002c01400900400130090044021010004800400100280180200250020360082092,0x4765810235f000023b192c081f0000151a1cc8419e00006402ca8f08d000007832541669000033a2c0811a38000119d60c805640000ec90a642073000003278546168800001930aa3c26000021d950c841a800004e070a82caf00001436285075e000001a0b2c392a40000dd00614992400004a8c270e0d30000254613870510000130aa1c3829000009c150e184de00004e106a8c261,0x706438321819001137000f0cc⟩
def h78 : Cell 78 := ⟨p78,by decide +kernel⟩
def p79 : Data := ⟨1,0x8217e08208208608207e07e07e082182082082086082082081f82082182082082086082081f820820821820820820860,0x817f81807f807f808080817f8180818080808080817f8080808080808080817f,37,0x9a045022010408003201840c00440208100054029014009804a024011008404001a00c0048014009004001800a00202282400200650020260002092,0x1d484190e18a0000ea42070c8a800007503218645400003b21908429b800011848d601d8c0000eb0c82064d100007542310684c80003ac3219083440001d5004c9a132000042ca870e0b100005486710326780002a3b40811a5000015219cc8419e0000a8ed0640294,0x1c090804870242012003100113f000f0e400673b00248d4⟩
def h79 : Cell 79 := ⟨p79,by decide +kernel⟩
theorem part60 : Okay 60 80 := (linkRange 60 70 80 (linkRange 60 65 70 (linkRange 60 62 65 (linkRange 60 61 62 (cell 60 h60) (cell 61 h61)) (linkRange 62 63 65 (cell 62 h62) (linkRange 63 64 65 (cell 63 h63) (cell 64 h64)))) (linkRange 65 67 70 (linkRange 65 66 67 (cell 65 h65) (cell 66 h66)) (linkRange 67 68 70 (cell 67 h67) (linkRange 68 69 70 (cell 68 h68) (cell 69 h69))))) (linkRange 70 75 80 (linkRange 70 72 75 (linkRange 70 71 72 (cell 70 h70) (cell 71 h71)) (linkRange 72 73 75 (cell 72 h72) (linkRange 73 74 75 (cell 73 h73) (cell 74 h74)))) (linkRange 75 77 80 (linkRange 75 76 77 (cell 75 h75) (cell 76 h76)) (linkRange 77 78 80 (cell 77 h77) (linkRange 78 79 80 (cell 78 h78) (cell 79 h79))))))
def p80 : Data := ⟨1,0x82186081f81f8608208208208608217e07e08208608208208207e08218207e08208608208207e08208217e0820820860,0x817f7f80808180818080817f8180818080808080817f8080808080808080817f,36,0x5402901440a104c024812008a0440208100064030818008a025012008404001a0050024010006002801000400102002680200650220060082012,0x19448de0118a0000ca620f048d400006513278046a0000239082c1b31400018408de151860000c6402f0a8c3000065478321069800032a3c08192880001951e0c8414400008ecb04602d3000042310587661800023b2c0091a880001004c961d98600008ecb04602a2,0x1019001147010520439081c810e420321801001125000f044006729002485c00bd1d003a104⟩
def h80 : Cell 80 := ⟨p80,by decide +kernel⟩
def p81 : Data := ⟨2,0x81f7e08218217e08208608607e08227e07e08208a08208208217e082181f8608208607e08217e081f8218608207e0860,0x818181807f7f7f7f8080817f8180818080808080817f8080808080808080817f,30,0x134090045022010408003201840c00450200094048021010006002400a004001000400100280680200650220260082092,0xce86420b07e000065487321069800043b2a1908354000119d60408d6e00008ceb06402b700004675832103d0000210ac3831adc00000d1c85960fc0000806b0e42c7a00002143670583f0000210ac1b381e800001520dc859a600004a9026ce0d3,0x290024860a400521009001133000f06400671300248dc⟩
def h81 : Cell 81 := ⟨p81,by decide +kernel⟩
def p82 : Data := ⟨1,0x81f7e08218217e08208608607e082182082082086082082082182082081f8608208207e082182081f8208608207e0820,0x818181807f7f7f7f8080817f8180818080808080817f8080808080808080817f,33,0x90045022010408003201840c004001500a004a024011008404001a00c0048014008002801000400102282680200650220260082092,0x8765432106b0000233ac0811aec000119d60c805760000ec90a64207b00000341658275f800010a1b2c03afc0000841d9520da20000064eca902d1,0xe04800a420120022760706420321801001125000f04400672b002f45c⟩
def h82 : Cell 82 := ⟨p82,by decide +kernel⟩
def p83 : Data := ⟨1,0x81f7e08218217e07e08608217df7a18217e282086082082082182082081f86086082081f8207e08208218618a07df85e,0x7f7f7e80818180828080817f8180818080808080817f8080808080808080817f,24,0x50824011008104001840820400128090042018005002000800200300680200650220260182012,0x23b2c19082fc00011d96004c8fc0000c64030ea8c30000678541032680000233ac0091ad8000119d6004c8f0000040c2ea8709300004765801325a000033a4299081d800000ca1951c5a200006c802b04ed200004360127586380002b138c1a023800011d96004c9a800008ecb06402a900004768501323300001302a38c19f00000951c4da01a60000a82e500c68d,0x20e2002252000a4004474⟩
def h83 : Cell 83 := ⟨p83,by decide +kernel⟩
def p84 : Data := ⟨2,0x217df89f8217e17e086085f7e182189f8a082081e81f86182181f82089e82082185f81f821,0,11,0x180060008001006400a04602200e0022062,0x1180945e0d9a00008ad0064e2bf0000276418350610000322c0389932800019161cc8056a00008e4210a6cd400000261475385f800022b08193c2fc000180a0dd450ee0000d08ea6420d40000650417832638000322c399081dc000091941c4e19a00004086d0a2ebf00002465038716b000022b0b994032400009d9420d057600002648d0ea0d100006547210835f800032a190843afc000115a0dc8419200008ad0e6420c90000654831072540000023a940b1af800019521c40c95000008cb04e620ca0000074638152610000232c38811ad400011498de0418e000090cea2064d400004208175363b8000232c388191dc00001d14a058d760000620c90ea4d100002675083415f000022b4099382a0000115a1cc8415000004d0a0e682bd000013524870643000023140b9a829c0000c541a1c9108000008ea502c6bd000025036871457800009a92438321000019521cc840ca000008ca0e26443000005476102329800003b2a190835c000015909cc049400000a8c0e2464a00000201475361a000003229398810c0000159d0c804a60000060c8e2a4ce00000256073412c0000002a11b0b9600000150d841c88000000ac2864e040,0⟩
def h84 : Cell 84 := ⟨p84,by decide +kernel⟩
def p85 : Data := ⟨2,0x8227e07e08218a07e086081f7df85f8218608207e08608217e18217e17e182086086081f8208607e082185f82185f85f,0x817f80808180807f808081817f7f7f7f80808080817f8080808080808080817f,22,0x12809004482000a4050024810005002100b0040008002021021000c00900a01a0142012,0x8ca02650eb300002086743515c800018b3c2012a180000594121c8d5400006c2810e4a75000020867345155800023a9900c32cc00004e1d9014972000040e2a68d086000027534861055000009c3b02292ac00009c0d145a0ea000060a2e904c95000018376045252800010233c1a8a780000944d19e014a0000268ed00a49e,0xf0849842046100208312400a22c01000062e00170a800b226004208854310434801041892005116008000317000b854005913002104400af1b00368ac010529007386401f927008907c⟩
def h85 : Cell 85 := ⟨p85,by decide +kernel⟩
def p86 : Data := ⟨3,0x81e8218218607a086086082182181e8218608607a08608218218218217a086086086081e8608607a082182182181e860,0x7e7e818181818181808081817f7f7f7f80808080817f8080808080808080817f,30,0x1520a00440204100056028011008404001400840400140090040012008003001000400100b00a408c08902a02a0142052,0x7458623106a80002b3c211883540000d9e049501aa00004ed0068a2d5,0x4410430841a409120491044c8132400000920c510a2c801c400f20c8100508000329000b88400591f002107400af170036854010513004c0ec014d39005a8dc01873500690cc01cf27007e894022523009406c027b1900a9844⟩
def h86 : Cell 86 := ⟨p86,by decide +kernel⟩
def p87 : Data := ⟨1,0x81e8218218607a086086082182181f8208208607e08208208218208207e086082082081f8608207e082082182081f820,0x7e7e818181818181808081817f7f7f7f80808080817f8080808080808080817f,30,0x14008804082000a00440210100052028010808002c0140090040012008003001000400102b02a408c08902a02a0142052,0x2b3c211883580000d9e049501ac00004ed0068a2d6,0x18090c048604430221c01001111000f09c00671b00248ac⟩
def h87 : Cell 87 := ⟨p87,by decide +kernel⟩
def p88 : Data := ⟨1,0x8218607e081f8607a086082185e71f8e18638207e08608217e18e17a07de82086082081f8208607e08207e18e179f81e,0x7f8183807e80807e808081817f7f7f7f80808080817f8080808080808080817f,21,0x80024011008404102000a40500210080018008002023024002c06900a02a0142012,0xf0ac84620d600005613287046280003c2b21188354000119d4a0c05900000ec82a6500c800007452301686100003a288193430800011d4c80618fc0000e68024ad0d00000734106825660000382190ab434000012159cc805a600004a802ce70d200004316780525b800010233c1a8a600000550c99c21a40000268cf00a498,0x84085004004484⟩
def h88 : Cell 88 := ⟨p88,by decide +kernel⟩
def p89 : Data := ⟨1,0x8217e08208208608207e08207e08218208208208608207e081f82082182082082086082082081f820821820820820860,0x7f817f808180808080807f817f80818080808080817f8180808080808080817f,35,0x26012008a044822010408104001880c00460210100054028013009004402000c806002000a004802000c00202202440220640020264002066,0x27510463865000013a881c232d4000015cc861916a000064a8c210ecf00004126738506480003a832190c34400018c11461c9920000ae48c2070d100000365418725a00003390841a2ab80000851d8e1416800008a06502ceae,0xe410120022460502400444c0c04820242812002100111b000f1140067430024874⟩
def h89 : Cell 89 := ⟨p89,by decide +kernel⟩
def p90 : Data := ⟨2,0x2185f82082085f86186082081f7df8618208207e18208208a08208208208a08208208208208208a08208208208a082085f7e082082185f7e1820820861,0x80817f808080808180808080817f808080808080808080817f808080808080808080817f,53,0x1680b205802b01540a805202881290928484232115088842420a0aa054829814a0a2050826813209604a824812208a044821810a06a03301880b4056029012808c02801200600280820a002040200200020020202042,0,0x80027019360ca8025803244013c089d0454812c4112600a20650832ac09660c9400520228c115804b404468023c012c0c9a0a4a83264294a04a70256832bc29120c8a044700248013008a008458325c113e108c04530120000d34002e1900164fc00842f002bc5c00da4100414c40130250056c74018615006c44c01dc5f0081d6c02324f009752c02883300accac02de3500c24b403341f00d7c6c038a6900ed56403e0470102d24043629011859c048c57012dd0c04e245014349c0538630158d4c058e3b016e4f405e4230183d84063a5101994dc06903901aec84⟩
def h90 : Cell 90 := ⟨p90,by decide +kernel⟩
def p91 : Data := ⟨2,0x2185f8207e085f86186081f81f7df8618208607e18208208a08208208208a08208207df86082189f8608208208a082085f7e081f82185f7e1820860861,0x80817f808080808180808080817f808080808080808080817f808080808080808080817f,38,0x2c01500940484230111054029814a0a2050826012c095049024411008504101980c4056029011805402400d00500140860a002040200200020420202042,0x4c3b22990836400261d950c841b200130eca86420d8,0x18f8501936108000337000b8a4161480089c801087e0e00478020000c7c002e1d0f84200225e0000064614064b0520000cb4002e290684200225e00421a8380122008000323000b874341480089c8601932149d064f0423c014814a002508225829140c9100460326c21280ca20240001a28005c52002c9b8010832005791801b42a008296802608600ada08030c9200d88f803b87a01039d8046466012e9884001321492004f0423c014814a002508225829140c9100460326c211c00a20240001a28005c3a002c9b8010832005791801b42a008296802608600ada08030c9200d88f803b87a0103928046466012e908201900112b00acc4c055535017cc6c06cb3f01da45c⟩
def h91 : Cell 91 := ⟨p91,by decide +kernel⟩
def p92 : Data := ⟨2,0x2185f7e07e085f86185f81f81f7df8618608607e17df8618a181f8608208a08208207df86182189f8608208208a082085f7df81f82185f7e1860860861,0x80817f808080808180808080817f808080808080808080817f808080808080808080817f,27,0x29014009804a82481220880430214104056029011804c02200d00500140960a002040201200020420202042,0x130eca86420db00098763254106d00044bb19228836400261d950c841b400112eca84620d9,0xf00490320000c94002e1f058520022660d06470020000c74002e1b0c0520022320f00400018f82819240c950a40001958005c4a002c8a82029001119002bcd41c00800031d0503238011e00800031f000b8740059150405200226600578d82019001129004884c02333100b445c⟩
def h92 : Cell 92 := ⟨p92,by decide +kernel⟩
def p93 : Data := ⟨2,0x217e17e07e085f7e186181f81f8618617e07e07df7e17e18a181f8608208a08208207df7e18218a18608208208a082085f7df82182185f85f860860861,0x807f8180807f808180808080817f808080808080808080817f808080808080808080817f,27,0x6a03001240840414130096049022010c06a03001600a2042013008802805202086100201200020120202082,0x21e4d504189b2000c32a64e108d9,0x80a448324c012c04800032d000b89c0059130483238111a14960240001968005c36002c8e8010826080a400445400da1f0483234291c08800031d000b86c00591304832440126008000327000b88c0059130405200223e00578a8181900112f005e094030a2b00cd4d4⟩
def h93 : Cell 93 := ⟨p93,by decide +kernel⟩
def p94 : Data := ⟨2,0x2185f82082085f86186081e81f7df8618208207e18208208a08208208208a082082081e8208208a08208208208a082085f7e082082185f7e1820820861,0x80817f808081808180808080817f808080808080808080817f808080808080808080817f,38,0x2d01600ac054025212108c84442120a6052828814209604a824812208204081a80c405a029012805002400c00500100860a002140200200020520202042,0x12cf08a6402de00098764532106f0004c3b22990837400259e150c805bc00130eca86420de00098765432106e8004b3c2a1900b7000261d950c841b8000e502a926c0d8,0x20193e0480089487c29001133040328409001129108420022562002480028c11360c9c08400019c8005c6e1b064e0320000ce4002e370d8320000cdc002e350028474011447004fc84016a41080028c1122009b084e0320000ce4002e37001648c008447002bc84161480089a8020a661e024900294112e0c980a40001988005c5e17064c0320000cc4002e2f0b8320000cbc002e2d002847401144b004fc94016a3d0900294111e00970a4c0320000cc4002e2f001647c00844b002bc941a108008968020a56020e44032181900113b000f04c00671b00cd45c06034301a10fc⟩
def h94 : Cell 94 := ⟨p94,by decide +kernel⟩
def p95 : Data := ⟨4,0x2189f82085f85f8a48a081e79e79f8a18207e17e182082092082082082092082082085e7e08218e17df7a18208e17e185e7e08217e18df7a18207e18e1,0x80817f808081808180808080817f808080808080808080817f808080808080808080817f,29,0x1600a8049024211408882a814a09a04a81a00c405802900a404c01900b002400c08a0a002140200200820120202042,0x259e1148c05be00130ec8a6420df00096785423016f8004c3b2a190837c001a1e5508c41b80010cf2a86402dc,0x58524c2928148c0a4780240112e0498064d85234211c1095084b04244012408990240001998005c4a002c918440124089902400019980000c54004b25001d88c00a113004fcb4016a2b006547401c01b007acdc02163100904bc026c2100a5c7c02c21900bb4a403182700d0c5c⟩
def h95 : Cell 95 := ⟨p95,by decide +kernel⟩
def p96 : Data := ⟨2,0x2185f7e086085f86185f81f81f7df8618607e07e17df86189f81f8608208a082082085f7df8218a17e08208208a082085f7df82182185f7e18607e0861,0x80817f808081808180808080817f808080808080808080817f808080808080808080817f,32,0xb404a4248105052028013009604a824411008604102040d405802900a004c02200c80500120920a002140201200020120202042,0x4b3c192a00b8800261d950c841c400130eca86420e100096783254017000034bc1900aa37400261d950c841c000112eca82064dd,0x6420b0a40044d410149e02400449c00000ccc1e009c02400019c8005c3e080a40044dc00841b088023c0120088000321000b87c1e00970a4e0120000ce4002e2f0b8520000cbc002e19002847c040112e14800032f000b88400591b0c85200223200508e8030e6a00fd1183c0100c0320000cc4000062600259c800d0461c02488027c112e14980640001988005c5e170a4c0320000cc4002e2f0b8520000cbc002e2900284642e0c980640001988005c5e170640001978005c5a17064c0320000cc4002e2f0b8320000cbc002e2d0b8320000cbc000065a0025948020c3200e089805de7e018d118068a7201b81b8081e3e1806478020000c7c002e3100028192e14800032f000b85400593f001d8ec00932104052002232006d9b81819001113005e47405cd3302030ac08e43d024e85c⟩
def h96 : Cell 96 := ⟨p96,by decide +kernel⟩
def p97 : Data := ⟨2,0x2185f7e082085f86185f81e81f7df8618608207e17df8618a081f8608208a082082081e8208208a08208208208a082085f7df82082185f7e1860820861,0x80817f808081808180808080817f808080808080808080817f808080808080808080817f,28,0x9404241480a004a824812208604102040b405202500a804c02200c00500100960a002140201200020520202042,0x4c3b2a190839c00261d950c841cc00112ec8a2064e2000987654321072800433c992280b8000261d950c841c800130eca86420e300089765410327000044bb2a190837c00225d95040c9bc0010cf2a82046d9,0x17066c00002800000d41c0021a534b007c80000008000005c140023252e980ec801e0dc010a2f0b832a000012000001618000034468f0d640000cdc00952f003007c2e0ca80000500000658000000ca391c359000033700254bc2e0c800032f000b87c010819010720022561000488020000c8c002e21058520022621a02440320022261b084b832e00000400000c0160000728b43196400f05e080a40044641e008008958201900111f004904c041c8606400444c003c3700694d401fb1700a6474⟩
def h97 : Cell 97 := ⟨p97,by decide +kernel⟩
def p98 : Data := ⟨4,0x2189f7e085f85f8a489e81e79e79f8a18607e17e17de86191f85f86082092082082085e7df8218e17df7a18608e17e185e7df8217e18df7a18607e18e1,0x80817f808081808180808080817f808080808080808080817f808080808080808080817f,22,0x1480a104a82280d405802900a004401900b002400c09a0a002140201200820120202042,0x130eca86420e8000897645103273800433c882291b8800225d914c841ce0010cf2648a02e200089765410327200044bb2a190839000219e550408dbc0010cf2a86402de,0x19584401001129080220000c8400006261004498520000c9c000063a130a400019380000c74000062a0034098019a42007c148000018f8078020000c7c000062a002593800d0260000062e000000c84002017000f44c0000018c800402e080a40044ac006829003e47401b51b00cb08c⟩
def h98 : Cell 98 := ⟨p98,by decide +kernel⟩
def p99 : Data := ⟨2,0x217df7e089f8617e17e182085f85f7e186082185f7e186189e85f7e08208a08208208a081e82082081f8618608217df85f85f8207e186185f7e081f861,0x80818180807e807f7f808080817f808080808080808080817f808080808080808080817f,32,0xf006883001610a0049824a0d8068030015009a04902280d0059028812404402100b005401001800280180201200820320082082,0x21a5d50c841ba00130cea86402eb0009876543210758004c33aa1900ba800261d950c841d400130eca86420e9,0x26008321083c008a0a480120000c84000063600258a800ec7a00509c8017c660074948020c4e0f0241a0841c02458525001000065200003190012c5c00763900284f400be35003a48401061f080122c2906011340c8000335000018d8009662003b1c86821380499064a002601100006620017148500130088000331000b8a400592d0a002601100006620017148500100006520017128500130088000331000b8a428008000329000b89400a12d005706c024233009b4e402983500b0cec03701700e6c842800990840000066200100a82829200498044d0327801000067a00171a86819000066a00170e868193c00800033d000019d800966a1a06400019a8005c3a005f16802f26200d2108039e2a00fd1b804a266013e148202900111b00b486406b22b01ff48c⟩
def h99 : Cell 99 := ⟨p99,by decide +kernel⟩
theorem part80 : Okay 80 100 := (linkRange 80 90 100 (linkRange 80 85 90 (linkRange 80 82 85 (linkRange 80 81 82 (cell 80 h80) (cell 81 h81)) (linkRange 82 83 85 (cell 82 h82) (linkRange 83 84 85 (cell 83 h83) (cell 84 h84)))) (linkRange 85 87 90 (linkRange 85 86 87 (cell 85 h85) (cell 86 h86)) (linkRange 87 88 90 (cell 87 h87) (linkRange 88 89 90 (cell 88 h88) (cell 89 h89))))) (linkRange 90 95 100 (linkRange 90 92 95 (linkRange 90 91 92 (cell 90 h90) (cell 91 h91)) (linkRange 92 93 95 (cell 92 h92) (linkRange 93 94 95 (cell 93 h93) (cell 94 h94)))) (linkRange 95 97 100 (linkRange 95 96 97 (cell 95 h95) (cell 96 h96)) (linkRange 97 98 100 (cell 97 h97) (linkRange 98 99 100 (cell 98 h98) (cell 99 h99))))))
def p100 : Data := ⟨4,0x2179f7e08df8617a47a281e89e89f7a18608618df7e286191d85f7e08209208208208de85d82185f7df8a18608617df85e8df81f7e186189f7e07df861,0x80818180807e807f7f808080817f808080808080808080817f808080808080808080817f,21,0x1400930360150051011008403401600a802801201900280180201200820320082182,0x86975432106f0004c3b2a19083c400261d950c841e000130eca86420ef0009876543210770004c3b2a19083b400261d950c841d800112ec8a6420ea,0x302900006320017138009642018149204400019280000c7c24088000325000018f800963600580c801b64e016148000063600100b800964e080a400447c00931d006948c⟩
def h100 : Cell 100 := ⟨p100,by decide +kernel⟩
def p101 : Data := ⟨2,0x217df82089f8217e17e082086085f7e182082189f8208208a08208208208a08208208a082082081e81f86182082181f8208a081e82082185f82081f821,0x80818180807e807f7f808080817f808080808080808080817f808080808080808080817f,35,0x6883401920c8060024c12408b04501d00e006c034018006903081640a20280128088030015009002000404900284180200200820320082182,0x261d914c841e600130eca86420f300098765432107900044b3a29900bbc002259d50c805de000610ca922e4dc,0x18148f084a0126411360ca00040001a08005c6e1b06500020000d04000067a00259b800ec560074998022852009f8f802d4320606400448418148f08490125c113a0ca20040001a28005c761d06510020000d14000067a00259d800ec56007497802284a009f8f802d4320606400446c0c0c8802400444c003c1d008585c⟩
def h101 : Cell 101 := ⟨p101,by decide +kernel⟩
def p102 : Data := ⟨2,0x217df7e089f8217e17e182086085f7e186082189f7e186189e8607e08208a08208208a081e82081e81f86186082181f8208a081e82082185f7e081f821,0x80818180807e807f7f808080817f808080808080808080817f808080808080808080817f,24,0xc004881b00d006002a00d00510248084030015009002000405900284180201200820320082182,0x130eca86420f600098765432107a80044b3aa1900bcc00261d950c841e800112ce8a6402f100089764532107700044bb2299083ac002259d50c805e000102c4a9260edf,0x1819001125030322009001113000f05c⟩
def h102 : Cell 102 := ⟨p102,by decide +kernel⟩
def p103 : Data := ⟨2,0x218617e07a07df8617df82081f8617e17e082085f7df7e18a28218608208a08208207a08228208a08208208208a08207df86182082185f85f860820861,0x80818180807e807f7f808080817f808080808080808080817f808080808080808080817f,26,0x25012408104041b00c0050026812408a03001640a204900c00500100d008284180201200020320082082,0x82615439706f80041382a1cb0b7c0020985524dc1b2000cf2a642108da,0xa064800244010000646001710800b22a0706400444c140c8c02468120000c6c002e1900164540c0c80088982029001127003687c⟩
def h103 : Cell 103 := ⟨p103,by decide +kernel⟩
def p104 : Data := ⟨4,0x2479e7207a27a27a17e28218637de7e18a08df8617228a49227a27a08209208208207a18e282185f7e285f7a08617df7a386281f7e18627e17a07df861,0x80818180807f7f7f7f808080817f808080808080808080817f808080808080808080817f,20,0xf004a81a00c0048815003401900b002800a01500300240201200220620102142,0x434baa1900b7c002064d51c819be000412a6ce308db,0x2029⟩
def h104 : Cell 104 := ⟨p104,by decide +kernel⟩
def p105 : Data := ⟨2,0x217df7e08218217e17e18208627df7e186089f8217e18618a07e07e08208a08208208208a082081e82185f7e082181f82282081e8208217e17e081f821,0x80818180807f7f7f7f808080817f808080808080808080817f808080808080808080817f,26,0x300140094048813209102b01500520260120084030012004001400401502302240201200220620102142,0x261d950c841f40010f2ca84602f300098765432107c8004c3b2a19083e000261d950c841ee000f0d2a84620ef,0x15024182c000015c2800020e53440b3c8003000000d4100002068adc25ac801c0c40c0000000750200008194b30a6b20000662004696803425615024041400002c02800003251da08ec800019880000cb400aa2b003547c0e0c80088d86070d60000cc42a0481838000005810000034a2e450d9000033100234ac101480088f801c63a0706400446c0e0c9306582c00001401c2800224d34b043c803000000c01410002284ae59c2c801c0ccc00000007005020008914ba630b20000666004697803424e1306441400002c000280002711c8da2c800019980000cbc00aa270035474323c63000066613064c1c00000002c08000259168722c80001998011a4e080a400447400e31f0383200225e00ae9181809001119011744c04882d017fc84⟩
def h105 : Cell 105 := ⟨p105,by decide +kernel⟩
def p106 : Data := ⟨2,0x217df82085f8607e17e281f86181f7e18208617e282282089e8207a08208a082082085f85e82185f81f8618208617e08617e081f7e18208227a0820820,0x8081817f807f807f7f808080817f808080808080808080817f808080808080808080817f,26,0x3421800a0049020a0c00540264130089034018804c02000b002800201a00300440201600820220302042,0x21a5d50c805c000130eca86420fe0008769321054758004c3b2a19083f400261d950c841f800029060ce4b2e20003165278490768001a40ca93b038400261d950c841f600026cae50920ea,0x902200d60000120ea00010749b8403e4001800000802600010b52d640f6400e05e006000000100b800042cd35a01d9000032f00234b401a12509022002a00001201600001948e650d640000cbc000065a005512801aa3a0d0e400448404c1100112b04052640900111500000064600100b8070024411000064600170e800b22e041840044c400a12901204400dc00000818000002e6855232c80001978011a4a0e004004484101480088e8021c3e060a40044b4015619009a0cc02be2700c186c⟩
def h106 : Cell 106 := ⟨p106,by decide +kernel⟩
def p107 : Data := ⟨2,0x217df85f85f8617e17e185f8617df7e17e18617e18617e185f7e17df8618617e17df85f85f7e185f85f8617e18617df8617e17df7e18617e17df85f861,0x8081817f807f807f7f808080817f808080808080808080817f808080808080808080817f,27,0x6443001460a0045822a0e806002a413206a0330090042018009002800a02800300442200600820220102042,0x43cb192a083840014a420d19c5c200069230a4ec0e1,0x3c21200094044901244113000826385b2a0c800032b000b89c00602f0b0320000cb42c0c800032d000018d80096261506400019586468b60000c6c0035130a8325819000065a001715854190000656001713854192c0c800032d000b8ac2a0c800032b000b89c2a0c800032b000019380096360083098038266012c178060a3a171a29960a400019680000c64004b150160a400019680000c9c004b330c8d14c00018a854192c14800032d000b8ac2a0c800032b000b89c2a0c800032b0000193800962a008319802aa3200eb97858292e284b2e304b0000632001a8a86809000066a000031d0d0120000cd4000063a0000319001a05400cd13098c12cd0120000cd4000066600259384c70c60000c7434048000335000019980000c74006827002dc4c2a0c9a02400019a8005c56150640001958005c2a15064d0120000cd4000066600259585419000065600170a8017c4e15064d0120000cd4002e2b0a8320000cac002e1d0a8320000cac000063a00258a854193404800033500001998009656150640001958005c3a1506400019580000c74004b150048c9c02431300f5864053e2f01a98b406d11b025645c0d0f31034e88c0d652503640a40dbb21037987c⟩
def h107 : Cell 107 := ⟨p107,by decide +kernel⟩
def p108 : Data := ⟨4,0x217de89f85f8617e17a285f8637de7a47228a27a28a272489e7a279f8628a17e17df85f89e7e18dd85f8627a18e17df8637a27dd7e18617e279f85f861,0x8081817f807f807f7f808080817f808080808080808080817f808080808080808080817f,19,0x60022c0e804c819809402a00c004800a02900300442200600820220102142,0x10f2c64a820e200098765432107f800014a8bb21c388000c5949e5201da0010d2ea80246ea,0xf0441004400019080000c54000062600340e8080220000c8400006260025918401122148e08400018e80000c5c1c10800031d000018d80000c5c006813003348c00f8210048c5401a519009107c⟩
def h108 : Cell 108 := ⟨p108,by decide +kernel⟩
def p109 : Data := ⟨2,0x217df85f85f8607e17e185f86181f7e17e18617e28617e185f7e179f8618617e17e085f85f7e185f81f8617e18617e08617e17df7e18208227a0820820,0x8081817f807f807f7f808080817f808080808080808080817f808080808080808080817f,23,0x60020a0e806002841120660140090032018009002800206a00304442200600820220302042,0x130eca864210000089765432107f80044b3992a00bf40021e58c84115d600112eca86420fc,0x400160000300a5700089bd401c2f200000500a3100084c6907b2b200642d0400000026f0000294ca19d2c8000196801024600be908400110000c00ab0000095748632b2000065a0000323002788400c9190305200223a161c2d800032d0882200223a060a44002002226001e118080026000160120c00004e3518a9640000cb40081210882200223a060a44002002226001e118025a4a08084004464017517009146c⟩
def h109 : Cell 109 := ⟨p109,by decide +kernel⟩
def p110 : Data := ⟨2,0x2185f82082085f86185e81e81f7df8618208207e181e8208a08208208208a082082081e8208208a08208208208a082085f7e082082185f7e1820820861,0x80817f818081808180808080817f808080808080808080817f808080808080808080817f,28,0xb404a4242109049024410c08504102040d406202500a004802000c00500100960a002540201600020520202042,0x4b3c2a1900c0800261d950c842040010cf2208a46e80009678325401808004c3b192a0840400219e440c915ca000d0f264028ae4000867932104572000433c990822b6800259e150c8060200130eca8642101000867910542372800343caa0091b9000219e550408dc80010cf2a82046da,0x1819100c860644032083900112f000f0b40067270024894⟩
def h110 : Cell 110 := ⟨p110,by decide +kernel⟩
def p111 : Data := ⟨4,0x2189f82085f85f8a489c81e79e79f8a18207e17e181c82092082082082092082082085e7e08218e17df7a18208e17e185e7e08217e18df7a18207e18e1,0x80817f818081808180808080817f808080808080808080817f808080808080808080817f,22,0x24812104502140d0062014809804001900b002400c09a0a002540201600820120202042,0xd2f04602a902000967854230181800343c8091a2b9c00261d950c8420600112ec6420a902000867910324573800343c9180a2b9c00219e4c84115ce0010cf264208adb000687954231080800433caa1900c04001a1e5508c41c60010cf2a86402e3,0x60a440521039001127000f094⟩
def h111 : Cell 111 := ⟨p111,by decide +kernel⟩
def p112 : Data := ⟨6,0x218df85f85f85f8e98dd75d75d75f8e17e17e17e185d7e19617e17df7619617e17e185d7e17e19617df7617e19617e185d7e17e17e195f7617e17e1961,0x80817f818081808180808080817f808080808080808080817f808080808080808080817f,15,0x90042018009002400c0aa0a002542200600820120202042,0x687945231081000343ca2809940800219e4c84116040010cf220648ae6000687923451073000343c9180aa40800219e550408e040010cf220a846e6000867954320181000433c992a00b98001a1e5148c41cc0010cf2a86402e6,0x31900000319000805c00000c6400000c64002017001684c⟩
def h112 : Cell 112 := ⟨p112,by decide +kernel⟩
def p113 : Data := ⟨4,0x217de8608df8617e17a38218637de7a47a07a27a28637a191f7e17608209208208208e179f82185f7df8627e08617df8637a181f7e18617e27607df861,0x8081817f807e807f7f808080817f808080808080808080817f808080808080808080817f,20,0xc002a41220620140090034016005002400a01900300540201600820320102142,0x434baa1900b9000261d950c84208000c6292a4e10ff00068975401237800001428bb249bc40008191c4e255ce00004c82f2a70e2,0x642022048000323000018e80000c5c0068190000031b00000064200100d8007a2e060a400447400a21f0050494⟩
def h113 : Cell 113 := ⟨p113,by decide +kernel⟩
def p114 : Data := ⟨4,0x2179f8208df8617a47a481e8a279f7a18208617e382482091c8207208209208208208de85c82185f7df8a18208617df8627e081f7e18617a37207df861,0x8081817f807e807f7f808080817f808080808080808080817f808080808080808080817f,21,0x1a10a004901d00620130080032016005002400a01a00300540201600820320302042,0x10d2ea86402e3000967854012383800434b992280bf400261d950c8421200130eca864210800086795432107b8004c3b2a190841c001a25c0514c9fa0012cf0a802470500098765432108300021b82cc0b13b400261d950c8420a00080e6b2c502ed,0x78722029280480088b8107100000c6c101480089081829001125001d87400a129003dc7c⟩
def h114 : Cell 114 := ⟨p114,by decide +kernel⟩
def p115 : Data := ⟨2,0x217df85f8608217e17e18618227df7e17e18608218617e185f8207df8618617e081f86185f7dd89e7e08208208a082082282081e8208217e17df7e0821,0x8081817f807e807f7f808080817f808080808080808080817f808080808080808080817f,22,0x3301800a004482100e806002200c4048010804400402500300542200600020720102142,0x869754320172800433caa00993d000219e550048e0e0010cf2a80246fc0008679540132770004b3c22990842800261d950c842140010cf2a86420f8000687945012383800343ca28091bf0001a1e51404c9dc000d2f08a64210500020857139647380012c01cb8a338800225d950c8420a00040c8e2730ae7000246039715871000433caa00993b00008214e5c591b6000410b26e2c8d9,0x1c19001123000b864⟩
def h115 : Cell 115 := ⟨p115,by decide +kernel⟩
def p116 : Data := ⟨8,0x2179e89f91f8627a47248a08a671e7247228227a48a47249a07a271f8a29a17217de92082072091c81f8a27a19217de8667a27dc7e18a272471e81e8a4,0x8081817f807e807f7f808080817f808080808080808080817f808080808080808080817f,16,0x8b0300112068010804801002900300542200600820320102142,0x10d2ea86402e7000025917648382000343ca28091c10001a25d14048de2000412ae270c8e7000897654321083000014a8bb241bc40008165c590e1da0010cf2a80264ed,0x8491e0c831dbd02cc2696087900240f83c19001c5403a82b9670b200481f001cc741e0c8082e485d011a3b45900240f83c19000063e00170e80176360f0643041481e612e98c2c801207c1e0c800031f000b8741e0c800031f000018e800963600900c83c1901c50a0b90472368b200481f078320000c7c002e1d078320000c7c000063a00258d83c19000063e000031d000018d800d03200d10b8205918108000319000b85c005915014f84c⟩
def h116 : Cell 116 := ⟨p116,by decide +kernel⟩
def p117 : Data := ⟨6,0x2175f85f91f8627697638da8e369f7617e18a17e48637e195e7e171f8e19617217de91a89e72489e89f8e17e18a17de8637e17de7e18a26a471e89e8a4,0x8081817f807e807f7f808080817f808080808080808080817f808080808080808080817f,14,0x2800a104c009002402a00300542200600820320302042,0x8697543201730004b3c228091c2c00261d950c842160010cf2a86420f9000687945321082800343ca299083ec00219e550048e0a0010cf2a80246fb,0x313000805c⟩
def h117 : Cell 117 := ⟨p117,by decide +kernel⟩
def p118 : Data := ⟨4,0x2179f85f8df8617a47a289e8a279f7a17e18617e38627e18df7e175f8a18e17617df8de85f76185f7df8a17e18617df8627e17df7e18617a375f7df861,0x8081817f807e807f7f808080817f808080808080808080817f808080808080808080817f,18,0x1420980140090024011005002400a06a00304542200600820320302042,0x12cf08a02470c000987654321086000433caa19083e8001a5e114048e08000d2f08a02470700068794532107f00044bb2a190841c00225d950c842080010cf2a80246fe,0xc4c0c0c800006260808400446c004b19001d884⟩
def h118 : Cell 118 := ⟨p118,by decide +kernel⟩
def p119 : Data := ⟨2,0x217df82089f8217e17e28208627df7e182082182182282089e8207a08208a08208208a081e82081e81f86182082181f82282081e8208217e17a081f821,0x8081817f807e807f7f808080817f808080808080808080817f808080808080808080817f,25,0x1620a004982480e806002841220890110080030012004001400409908300540201600820320102142,0x4c3b2a190843400225d950c842180010cf28a02470000086795401327a80044bb2a190842c00009605d924e080010d2e028a64ff000897654321085000434b992280bf000225d950c842100010cf2a80264f0,0x802440121c1900111b000f05c⟩
def h119 : Cell 119 := ⟨p119,by decide +kernel⟩
theorem part100 : Okay 100 120 := (linkRange 100 110 120 (linkRange 100 105 110 (linkRange 100 102 105 (linkRange 100 101 102 (cell 100 h100) (cell 101 h101)) (linkRange 102 103 105 (cell 102 h102) (linkRange 103 104 105 (cell 103 h103) (cell 104 h104)))) (linkRange 105 107 110 (linkRange 105 106 107 (cell 105 h105) (cell 106 h106)) (linkRange 107 108 110 (cell 107 h107) (linkRange 108 109 110 (cell 108 h108) (cell 109 h109))))) (linkRange 110 115 120 (linkRange 110 112 115 (linkRange 110 111 112 (cell 110 h110) (cell 111 h111)) (linkRange 112 113 115 (cell 112 h112) (linkRange 113 114 115 (cell 113 h113) (cell 114 h114)))) (linkRange 115 117 120 (linkRange 115 116 117 (cell 115 h115) (cell 116 h116)) (linkRange 117 118 120 (cell 117 h117) (linkRange 118 119 120 (cell 118 h118) (cell 119 h119))))))
def p120 : Data := ⟨4,0x2179f85f8df8227a47a289e8a471f7a17e18618228627e18df7e079f8a18e176181e8de85f76185c89f8a17e186181e82482081c82082272279e89e824,0x8081817f807e807f7f808080817f808080808080808080817f808080808080808080817f,18,0x28011204c018805002601200640040a908300542200600820320102142,0x897654321086800433ca28091c3000219e55004c9ec0010cf28a02470b00086794532108500044bb2a190842400219e550048dfa0010cf2a80264f1,0x31d040121c1900111b000f054⟩
def h120 : Cell 120 := ⟨p120,by decide +kernel⟩
def p121 : Data := ⟨8,0x2479c91c8228227a17a28a47e47dc7a47248228229227249207a079c8a492481e81e8248208209207227e279e9217218248208207209227e279e721921,0x8081817f807f7f7f7f808080817f808080808080808080817f808080808080808080817f,19,0x52828011a08c04480d4068031002000402500500542200600420520102142,0x434baa1180ba00000e105e5589e200043086f2ac0f100003651794827880010b29bca403c40021a5d508c41d80010d2ea80264ec,0x1a108b0846042004904288e0a478520000c7c002e1d0016454008413002bc6400da17004146c⟩
def h121 : Cell 121 := ⟨p121,by decide +kernel⟩
def p122 : Data := ⟨4,0x2479e89c7a27a27a17e18a37e37de7e17e28618618a17e189f7df7dc8a28a489e89e7a385f8a18617627e17de8617617a385f8a17618627e17de761861,0x8081817f807f7f7f7f808080817f808080808080808080817f808080808080808080817f,16,0x6000a0048022010806402c0a508500542200600420520102142,0x3481795628200010a41bcab04100021a5d508c41dc0010d2ea80264ee,0x31d00000063a00100a82009001119001a04c⟩
def h122 : Cell 122 := ⟨p122,by decide +kernel⟩
def p123 : Data := ⟨2,0x217df85f8218217e17e18627e27df7e17e18218218617e18607e07df86186181f81f8228208208207a17e17df8217a18228208207a08217e17df7a1821,0x8081817f807f7f7f7f808080817f808080808080808080817f808080808080808080817f,23,0x50023411808901a80d0062012008402801100500200040a50a502542200600420520102142,0x1a1e5148c421a000d0f28a02650d000867954231086800433caa00994340021a5d508c41e80010d2ea80264f4,0x606440321c0100111d000f064⟩
def h123 : Cell 123 := ⟨p123,by decide +kernel⟩
def p124 : Data := ⟨4,0x2179f8a08df8617a47a081e89e89f7a18a08618df8a089c91e79e7a08209208208208de85e82185f7df8a17a08617df85e8de81f7e186189f7a07df861,0x807f7f828082808181808080817f808080808080808080817f808080808080808080817f,18,0x28012205001a003400a004801800a01900a80580201e00820320082182,0x86975432108080043cb1900aa43400259e15040ca1e0010d2e2064a90a0006798102354868004c3b2a19084400010c5d66018a08000826eb2c501040007698542310840004c3b2a190843c001a25cc841521400082e6b2c4110900096785410328700021b8acc0313c400261d950c8421c00084e0b270c30300024709538617380020b9acb1403c400011ca545a0dce00084e12a70c2df,0x18e818290011210012c7c⟩
def h124 : Cell 124 := ⟨p124,by decide +kernel⟩
def p125 : Data := ⟨12,0x2175e95f95f8a276969d8dd8da99e6a48a28a2a1c95d8a19e16de79f8e29e16e179e95d8a16e19de79f8e26e19e179e89aa1e79e7a492299c79e79e924,0x807f7f828082808181808080817f808080808080808080817f808080808080808080817f,10,0x5402900a80582200e00820320082182,0x21a5d50c8420400130eca86421110007896320154858003c4b2a009942c0009580e2451e120010cf26420a90e00068971032548280021b02c4893c2400219e55040ca1c000d12e20a86505,0⟩
def h125 : Cell 125 := ⟨p125,by decide +kernel⟩
def p126 : Data := ⟨8,0x2179e91f91f8627a47208a089e91e72482282299c92082092071c81f8a29217217de92082072091c81f8a27219217de85e99c7dc7e18a291c81e81e8a4,0x807f7f828082808181808080817f808080808080808080817f808080808080808080817f,18,0x1d00c00308124050020009002000c06900a84582200e00820320082182,0x9876543210890003c4b1900aa430001e2595004ca1800112cea864031100089673254018800044bb192a0843c0019e6041148e0e0010f2c6402a90400089675432018800044bb2a190843c0019e60408d160e0010f2ca8026504,0x60a430322009001117000f04c⟩
def h126 : Cell 126 := ⟨p126,by decide +kernel⟩
def p127 : Data := ⟨4,0x217df89f8218217e17e08608627df7e182189f8218a082089e81e81f8618a181f81f82089e82089e82185f81f8a181f82281e81e8208a17e181f81f8a1,0x807f7f828081818181808080817f808080808080808080817f808080808080808080817f,24,0xc0050023011206002841120640230080028011004001400402500b00642200e00220620102142,0x434baa1900c0c0021e59508c06200010f2ca84621090007698104523880003b4c0822994240019e60c9140620000cf30648a210900098765432108980002490bb1ac424001da604114ca0c00049206ce2b10900067983245108300021482c389b4240010a4160d9c6060010f2ca8462106,0x12438d2001028841c40008590c308000319000b85c005927001d894009321002c07400db1500418b4012329005007c015d1b006204c⟩
def h127 : Cell 127 := ⟨p127,by decide +kernel⟩
def p128 : Data := ⟨2,0x208a08207a08208a082082082082082185f82085f82086186081f7e081f8618207e17a08208208a08208208208a082082085f7e082186081f7e1820861,0x817f80808081808080808080817f808081808080808080817f808080808080808080817f,41,0x1540a80514282126092848824211608904001b00d006483041540a9051028413409202c015009204501500a404c02500d005801008008200880a00210020220082012,0x4c38821932c5400261d158c8062a00106a2e52c08e900098740132568a8004c38b299024540020d19ca5441d200130eca864211500083507294167480041b03948a2ba40020d05ca4195d200130eca8642114,0xc82290312a009d04518329809000069a00172388c194c04800034d00001a5800968e003b13801d276008a158027e9200b519874112a00990451842980950148000351000b9344c04800034d000b87c00a14700330cc00f72b00488ec16008008a5802f08623084a80260113208a602540320000d44000069e0025a6800ec660050988019856007ba38540130089904500029809500c8000351000b9344c04800034d000b87400a14100330cc00f73100488ac1e188008a7802f09626024c82260113604a000540320000d44002e41100020000d04002e3f00284dc00cc31003dccc01224d0c82260113604a40c50002a02900006a2001720880010000682001711801429200661b801ee620091198382100113f005e13c501498044d81274114000a40640001a480000d14004b41001d8ec00a13700330c400f7510c0226c093a08a000518429019000069200172388c21000068e001713801428200661d801ee6e00911884409001145005e0fc4c0495004d8127411460ca40640001a48005c8e230640001a38005c8a00509d801986e007b95802449a15004d812100028c19000068e001720800b276003b1b8014256130a400451400f743010821c19001113000f09c02b4230160874087b1f02d245c⟩
def h128 : Cell 128 := ⟨p128,by decide +kernel⟩
def p129 : Data := ⟨2,0x208a082082081e8a082081e82082082185f82085f82086186081f7e081f8618207e181e8208208a08a08208208a082082085f7e082185e81f7e18a0861,0x7f818080808180807f808080817f808081808080808080817f808080808080808080817f,33,0x1580a8052425412909104682000c906282a414a08002c015008a041015009804a02100d005801008408900880a00a10020420182012,0x6014c9d1a5de000900c64e2b2ef00084713290566e80039a8c14b023ac001cd920a5405d6000f26ca9042115,0x1c044f0222019100c9d044d002801114008e064903254192e04800032f000b8ac0059250903254192e04800032f000b8ac005925002108401221d00534540178410068cd401ce3b0403200222620044d002741114008e064903254192e04800032f000b8ac005925002107400af1500368ec010535004c104100c80088981c01001121006c46403ef23010686c04453d011c0e4⟩
def h129 : Cell 129 := ⟨p129,by decide +kernel⟩
def p130 : Data := ⟨2,0x208a08207a081e8a082082082082082185f82085f82086186081f7e081f8618207e17a08208208a08208208208a082082085f7e082185e81f7e1820861,0x817f80808081808081808080817f808081808080808080817f808080808080808080817f,31,0x5502a0126091044820810006482a40b0054024811408202a014809804a02100d005801008008b00880a00a10020220182012,0x130eac264811c00098756132408d8004c3ab0992046800261d584c90232000ec206512a8de00098765432108e0004c3b2a190846c00261d950c8423400130eca864211900075403289616f0004c3b2a190846000261d584c9022e00130eca86421170004183560927760003c4b2a118845400261d950c8422c000e08a65122cd9,0x700420821c0100111903832002242070042082044100113d000f0cc00673b003a0c4⟩
def h130 : Cell 130 := ⟨p130,by decide +kernel⟩
def p131 : Data := ⟨2,0x207a08208228227a08208228208a082185f82085f82086186081f7e081f8618207e18228208208207a282082082081e82085f7e082186289f7e179e85d,0x81818080807f7f807e808080817f808081808080808080817f808080808080808080817f,21,0x14109084001820a104001600a802a013002000801600d00880a01a10420420382012,0x1e144ca5811e8000f0c8652a02f400079865432108c0004bc2b091a04800025e19508c42400012f0ca846211f0009875613240900004c3b2a190848000261d950c8423e0012f0ac246811e00098756132408f0004c3ab099204740025e19508c423c00130eca864211e00098765432108e80020b9ab4104ba0001060959cc25d000082e720ad04da,0x800440021c01001129000f09c⟩
def h131 : Cell 131 := ⟨p131,by decide +kernel⟩
def p132 : Data := ⟨2,0x207a08228208207a08208228208a082185f82085f82086186081f7e281f8617a07df8228207a08a08208208208a082082085f7e082186089f7df820861,0x818180807f7f80807f808080817f808081808080808080817f808080808080808080817f,30,0x31014909484001b00d404d025810808002a014009204502080a8052026012804801001601080881a01210020420282092,0x10e2a652c80f300085403297616f000209a83c14b3fc001e25950c8423a00084c12702eaeb,0x7411100c85244706200224a0c064583240192c0098064d8227009000067200171b86c1138048000339000b8dc36088000337000b89c00a11f00450c4013f2d005a8840195170070064100c8008898042c3a040e40044a402972b00b08ec⟩
def h132 : Cell 132 := ⟨p132,by decide +kernel⟩
def p133 : Data := ⟨2,0x207a08228a08207a08208228208a082185f82085f82086186081f7e281f8617a07df8a282079c8a07a08208208a082082085f7e082186089f7df7a0861,0x818180807f7e80807f808080817f808081808080808080817f808080808080808080817f,20,0x84040011008002a014008a041013008402401601280881a01210020620282092,0x438a994b203d4001e61950c842320012f0c2064a9240008796103254900004bc308192a48c00261d950c84248000f12ca864212000098765432109180021031cc0bac2c0000918e5d606160004c8072eb02f900098765432109100043cb08192a4780025e1840c95242000f12ca864211e0004206938157788004c3b2a1908484000091a4dd461e2000840d2702aeef,0x100c8706400449c⟩
def h133 : Cell 133 := ⟨p133,by decide +kernel⟩
def p134 : Data := ⟨2,0x207e08218608207e082082086086082185f82085f82086186081f7e181f86181f7e08608208208607e086081f86082082085f7e082186085f7e07e0861,0x818180807f7f7f807f808080817f808081808080808080817f808080808080808080817f,25,0x14509284001b009a04001600a004502080a804c021009002000801a01280881a01210820220282092,0x87153296407b0003cc32a118846c0010944e259c216000062a4f2d090b00089761023548f0003cc32a19084780025e18408d524a00130eca8642125,0x1a188e0c408f20c490830832c4b832010a20059004c8000327000b85c005915010a200590a448026400019380000c94004b23001d85c00a1150033084016a310061cbc01b22d0077464020813008cc7c025e1d00a246c⟩
def h134 : Cell 134 := ⟨p134,by decide +kernel⟩
def p135 : Data := ⟨2,0x207a08228a08207a08208208a08a082185f82085f82086186081f7e281f86181e7df8a08208208207a08a081e82082082085f7e082186089f7df7a0861,0x818180807f7f7f807f808080817f808081808080808080817f808080808080808080817f,25,0x1450800360100058028011408202a013009404201a009002000809a09280881a01210820220282092,0x225c410c99648000f30a8046c3240008976102354900003cc32a19084800025e18408d524c00130eca8642126,0x7084383220110e1080088b81c1900112103832200100111b000f08c00bd1d003a094⟩
def h135 : Cell 135 := ⟨p135,by decide +kernel⟩
def p136 : Data := ⟨2,0x207a28208a08207a08208208a08a282185f81e85d82086186081f7e081f8618207e18a08208208207a089e82082082082085f7e082186089d7e17a0861,0x81817f80807f7f807f808080817f808081808080808080817f808080808080808080817f,23,0x50424a10006c030410005802800a804a02100b002000801a01300881a01210820220382012,0x1e619508c42380010f280264ad2400078956123409200043c822990b4880004c149e125a1600024c870eb210b0009780452316938000a1304c1babfc001e259508c424400130eca8642127,0xe18870c428f210610011230386200223e08004004464009225002f46c⟩
def h136 : Cell 136 := ⟨p136,by decide +kernel⟩
def p137 : Data := ⟨3,0x89f85f85e85f7e285f7a185f8618a17df7de7df8628617a285e7e18a27e17a17e18a27e18617de7df8a17df7a2861862,0,8,0x1500981a00210420120182012,0x1122ac408e72900089157304629480020a993483c47c001d950ca6041ca00130cea84621290009876543210948000289934a3c47c001d840ca6151ca000a264810f2cf800036740182598f800448ab10239ca0002619d508c425000046e80330ad1600027640183598f800448ab982314a000261d950c8425000064c80330af1600051734098627280028b1204c39b94001d900ca1645f000008a64d30e31600040132698758b0003b2a4c1908360000054c9901e1060000ecb082064c700003510426784700003b0c02a1931c0000c550099e11c0000a62810e4c730000675841023638000128821bb423800019c601508d8e000042a806ed08e000052140863739800028bc1b12031c00011d88c05611c0000a2d04e680c7000046732015847000033a00992c20c0001d18ca1404e600002af06c408c700004270183565980000ab41398231c00010d806095d66000002ae708c49100000762345184700001a093403aacc000099d520c412200000ce648a308e00002413780655980001bb2a41082440001c18ca0514e600008a2e700c491,0⟩
def h137 : Cell 137 := ⟨p137,by decide +kernel⟩
def p138 : Data := ⟨2,0x208a08207a08208a082082082082082185f7e085f82086185f81f7e081f8618607e17a07df86189f8608208208a082082085f7df82186081f7e1860861,0x817f80808081808080808080817f808081808080808080817f808080808080808080817f,33,0x1500a0849824a122090846022c11208484001a00c105402881420920450120050025011005801408008200980a00210020320082012,0x22b43900c9c5c0008e5501e1862e000ca8f1220471500051374062897600011c8b2bc0246800190e04165c9d4000472ac2f0811a00015370462897500028b9a0314c3a40008e50061d5a2c0004ac30e7280dd,0x6560010188007a4e002d1a800ee4a000000032900080dc003d1f0016894180c8f10400018f8005c32021040044fc1400931040001938005c2a02104004504042087064004474003c1b003684c01783500824bc⟩
def h138 : Cell 138 := ⟨p138,by decide +kernel⟩
def p139 : Data := ⟨2,0x208a082082081e8a082082082082082185f7e085f82086185f81f7e081f8618607e18207df86189f8608208208a082082085f7df82185e81f7e1860861,0x817f80808080808081808080817f808081808080808080817f808080808080808080817f,30,0x2a01480940498244116085042420810006402a014a08402080a004a022010805801408008900980a00a10020120182012,0x130eca864212c00067103254896f0000a9b82314c3f0000d461d09a424200130eca864212b0004608325971778004c3b2a19084a80019c40c95225ba00080264d0f2b16,0x197800403604104110676c000140000000024000d1e1a8b007c82c000140000000024000d1e1a8b006c80200ec011a23088326a0001600000000140000580328f0d640000cec009d23003204c220cd80000380000000048000a2c615301d90040118441900006460017098044100113b00478e4220cab80000000000000480032581950c659000033b002748c1a0c80089c8181900111300478bc049737008821c0100111f000f06c050a17014d4b4⟩
def h139 : Cell 139 := ⟨p139,by decide +kernel⟩
theorem part120 : Okay 120 140 := (linkRange 120 130 140 (linkRange 120 125 130 (linkRange 120 122 125 (linkRange 120 121 122 (cell 120 h120) (cell 121 h121)) (linkRange 122 123 125 (cell 122 h122) (linkRange 123 124 125 (cell 123 h123) (cell 124 h124)))) (linkRange 125 127 130 (linkRange 125 126 127 (cell 125 h125) (cell 126 h126)) (linkRange 127 128 130 (cell 127 h127) (linkRange 128 129 130 (cell 128 h128) (cell 129 h129))))) (linkRange 130 135 140 (linkRange 130 132 135 (linkRange 130 131 132 (cell 130 h130) (cell 131 h131)) (linkRange 132 133 135 (cell 132 h132) (linkRange 133 134 135 (cell 133 h133) (cell 134 h134)))) (linkRange 135 137 140 (linkRange 135 136 137 (cell 135 h135) (cell 136 h136)) (linkRange 137 138 140 (cell 137 h137) (linkRange 138 139 140 (cell 138 h138) (cell 139 h139))))))
def p140 : Data := ⟨2,0x208a082082081e8a082081e82082082185f7e085f82086185f81f7e081f8618607e181e7df86189f8e08208208a082082085f7df82185e81f7e18e0861,0x7f818080808180807f808080817f808081808080808080817f808080808080808080817f,24,0xa804a024410a080029410004802080a004a022010805801408408900980a00a10020520182012,0x6548903271958003c34aa11884a00021900ca55c5ee000ca912064e32a0009876543210968003b21c1082cbf4000a1d584e502340006ce08a503327,0x100c8a00400018a8201900111d09033a00a001800012068f0d45603e4000a001800012068f0d456036400d05e080000028000105d301ca3c659000032f00214a401892509033800a0000000140e470d29603640000cbc00006520051128019a420a00400018a84819300b00070000a002c0194586b2000065e004292818190011290036cb4100c8008908029c260700400445c042e1f012846c⟩
def h140 : Cell 140 := ⟨p140,by decide +kernel⟩
def p141 : Data := ⟨2,0x208a08207a081e8a082082082082082185f7e085f82086185f81f7e081f8618607e17a07df86189f8608208208a082082085f7df82185e81f7e1860861,0x817f80808081808081808080817f808081808080808080817f808080808080808080817f,25,0x1500930488230112082040015004802080a004a022010805801408008b00980a00a10020320182012,0x9876543210998004c3b2a19084c8000a1d950e4425a000ec206512a8e30001537046298838004c3b2a19084c4001d44e250189fa00130eca86421300007896103254958004c3b2a19084bc001c54e241189fc001004ac3268f25000735189260475800219084ab3c4b8001d840ca2551c000130eca864212e,0x6832104102208700400447c003c170019c6c⟩
def h141 : Cell 141 := ⟨p141,by decide +kernel⟩
def p142 : Data := ⟨2,0x207a08208a08227a081e8208a08a082185f7e085f81e86186181f86081f8618607e18a07e186181f7e08a082082081e82085f7df82186289f8617de85d,0x7f7f807f8081818082808080817f808081808080808080817f808080808080808080817f,22,0x3421500a084942000c10540224100048011008400800a00b00980a00a10820320382012,0x5713894026930000a9b823144c10001c54e601189fc00130eca86421360002019658374948003b424a91883f000261d950c8426a00024a106e92cee00098765432109a0004102a39cb0c9400085d0e24195ce00028e52106ace0,0x82880089180903200223a0000063e0700400449c004b250024c54⟩
def h142 : Cell 142 := ⟨p142,by decide +kernel⟩
def p143 : Data := ⟨2,0x208a081e8208208a08228207a07a082185f7e085f8228617df81f7de81f7e18627e38207df86189f8607a08228a082082085f7df82186079f7e3860861,0x7f81807f7f80818081808080817f808081808080808080817f808080808080808080817f,22,0x24a100064025810005002080a004a022009002800808a09080981a00210820120282092,0xa632804d0f340003159402687908000339c0a294c8c001d80e495061fa000e12c468a3136,0x541900b0060000139548da2c07f200602b0a83200001800006a4f50d296036400c0560045938541900c00000007543986a2b01b200602b0a8320000cac002e270034c842a0c80280080003055901ca3c65900301585419000065600171385419000065600003270012c84013815000b200222602a0c801803800005a6480d12c35900301585419000065600171381849001115003f8740a4080088981c21001121005c45c⟩
def h143 : Cell 143 := ⟨p143,by decide +kernel⟩
def p144 : Data := ⟨2,0x207a08228208207a08208228208a082185f7e085f82086185f81f7e281f8617e07df8227df7e189f8608208208a082082085f7df82186089f7df860861,0x818180807f7f80807f808080817f808081808080808080817f808080808080808080817f,24,0xe404a020009604202000a004802080a004a02200c004801401601080981a01210020520282092,0x130eca864213700089761032549580032102bc9c0c0000101a4c9d4626c0000c8722ea5123,0x2e0888064000031b068324878960000c7c00351b0a0020e00120d82000008700b5b65e4000012026c00000981174ea56400d05a0075148500101000400b70000095803a6c2b2000065a0042948016042140040c00281804000009e01672d2c80001968010a520524400448400db1f0a0020c00080ea0000013611942656400d052140040001948005c3e080640044840c0c800896802623a020f89809322e040e400449404fe27014a4bc⟩
def h144 : Cell 144 := ⟨p144,by decide +kernel⟩
def p145 : Data := ⟨2,0x2089e8208a08208a082081e82081e82185f86085f82086185f81f7e081f8618607e189e85f85d89f8608208208a082082085f7df82186081f7e1860861,0x7f817f808082808080808080817f808081808080808080817f808080808080808080817f,23,0x4a02421120850400100050024010404a02200c005801208409100981a00210020520182012,0x685032941778000340a19482bbc0002259004c95e2c0010d280264af1f000869045231793000434a0091abc98000c5609901e63a0010d208a462f2500086940123579280028c1a0314bbb0001458901e24dd00010d280246af27000526193408771000434822918bc9c00049964c121dc40004ac3270e80dd,0x325000805c00000c940c0c8806400447c003c17001d84c⟩
def h145 : Cell 145 := ⟨p145,by decide +kernel⟩
def p146 : Data := ⟨2,0x2089e8208a08208a08228207a079e8217df7e28618227e186181f7e081f8618607e18a07e186181f7e07a282082082082085f7df8218607a17e17e0861,0x7f817f7f8081818081808080817f808081808080808080817f808080808080808080817f,23,0x74030814109284842000c806082000a002500b002400800a01100981a00210820120382012,0x10d280264af230006805239471770002b891c2034c5c00225915cc8064c0010d208a642f21000896457320192800093a41b284bc400049960c125dc4000248f06cb20eb,0x2a0c80088a8401124108000325000b8840a388008918183900111d002bcac⟩
def h146 : Cell 146 := ⟨p146,by decide +kernel⟩
def p147 : Data := ⟨2,0x207a08228a08207a08208228208a082185f7e085f82086185f81f7e281f8617e07df8a27df7dd89f7e08208208a082082085f7df82186089f7df7e0861,0x818180807f7e80807f808080817f808081808080808080817f808080808080808080817f,22,0x290128084840019009804502000a0041011008402401601280981a01210020720282092,0x130eca864213c0007986543210980004bc308192a4ec0025e1840c9527400130eca864213b00098765432109d00021031cc0bac300000918e5d606180004c8072eb02fa00098765432109c8004bc308192a4e000225d840c9526800130eca864213800024603981757b0003cc32a19084d00008190e5d605ec00048c12702eaf3,0xc8400201f0080640044840c0c870640044ac003c29002109c⟩
def h147 : Cell 147 := ⟨p147,by decide +kernel⟩
def p148 : Data := ⟨2,0x2089e8208208208a082082082081e82185f7e085f82086185f81f7e081f8618607e18207df86189f8608208208a082082085f7df82186081f7e1860861,0x817f81808080808080808080817f808081808080808080817f808080808080808080817f,26,0x250125091048422c11208504102000500240104050025011005801408009300981a00210020320182012,0x98761032549e8003b2a19448839000261d950c8427a00062b12c80e51d0007610328954720003b2a19448836800144dd018a25e8000a2c4810f26e5,0x108204410a20870c4004484003c1d0019c7c⟩
def h148 : Cell 148 := ⟨p148,by decide +kernel⟩
def p149 : Data := ⟨2,0x208a081e81e8a08a08228207a07a082185f7e085f8228617df7a17de81f7e18627e38207df86189f85e7a07a28a47a28a08617df7a17e079f7e38627e1,0x7f81807f7f80808181808080817f808081808080808080817f808080808080808080817f,21,0x1d00e084942421040800258124084040014008200a01400981a00210c20120282012,0xa14124dc5a4a0008d0e6402b32100085209473617d800138a049c2b49400019e0c91466420002e850720acfb,0x4c0900111d070020a05200224a0063080088a80089200224200000636000031700514418b20000c5c002e15001648c00761f003344c01151900574a401a51d007409c⟩
def h149 : Cell 149 := ⟨p149,by decide +kernel⟩
def p150 : Data := ⟨2,0x208a08208207a08a082081e82082082185f7e085f82086185f81f7e081f8618607e181e7df8618a18608208208a08207a085f7e182186081f7e1860861,0x7f8180808081807f80808080817f808081808080808080817f808080808080808080817f,26,0x2a012809084282000a204c025811408002400a004c02501100580240840a082980a00210020520082092,0x410aa01cb3cd8001a050c9c165e0000ca90e065232b0006870325491700001b3a00942cc98001d90e084165fc00050ea8072c317,0xc20800895818410e0480088b8030824801075000000061000094b803adc2f200b000000016000094508ca732b2007031003e8942400809800000003800024e402d359590000331002349400b81f090020c0000000078000054e11722a96400e04a120040001928005c3e061040044c4010e2f0381200222601a50b806ea5a120041b00000001c0000124c22e854ac80001978011a4a0702400444c0c0c8008988201900111f004e47404e523014ec9c⟩
def h150 : Cell 150 := ⟨p150,by decide +kernel⟩
def p151 : Data := ⟨2,0x207a08208208a07a08208208208a082185f7e085f82086185f81f7e081f8618607e18207df86189f8608208208a08208a085f7df8217e089f7e18607e1,0x7f7f80808080808181808080817f808081808080808080817f808080808080808080817f,27,0x52025012508204001500a204b0228108080014009804a022010805801401202082980a01210020120282092,0x82754039619a0002b24c099384dc00191e0c96441e60004f0a8072c3210006549703281958003408192a4bb78000144c9a125e3e0002a410926cefc,0x1040044bc002082600eb800000048080018026402d3597903800000048080018026402d35959003a1a802044e13004580000001000002c02542329ccac800019a801224e005e0f84c013c0000000a060000002708b9154b2000066a0048938188900111f0039c5c03041309802e0000000120c0018008611742a56400e84e130040001938005c2e0606400447c220c80089a8027a66010e400448c04a32101338ac⟩
def h151 : Cell 151 := ⟨p151,by decide +kernel⟩
def p152 : Data := ⟨2,0x207a08208208a07a08208228208a082185f7e085f82086185f81f7e081f8618607e18227df86189d8608208208a08208a085f7dd8217e089f7e18607e1,0x81818080807f807f7f808080817f808081808080808080817f808080808080808080817f,24,0xd404a02000a204b022810808002400a004c025011008402401602082980a01210020520282092,0x1a1d0c84165ea0010c20652ea8e300098765432109f0003218b82c9441000195064dc20a7a00024a12708ecee,0x87200225e130041c00002584000c132016b6cbc80000002458003010c22e9d4ac801a0b400ea2709802020000080e000a1370074d85640000cb4008527002c07c2600860000050b0000013845c9aa59000032d002149c26008000327000b87c00f815008720022421300418000011c0002c25423284cac801a09c0c4080088a804390011210303200225a0806400447c013f1d011d494⟩
def h152 : Cell 152 := ⟨p152,by decide +kernel⟩
def p153 : Data := ⟨2,0x207a08208208a07a08a08208208208a185f7e07df82086185f81f7e081f8618607e18207df86189f8608208208a08208a07df7df82186081f7e1860861,0x7f7f81808080808180808080817f808081808080808080817f808080808080808080817f,25,0x19808002a0144096045021010005002400a004a02200b004801402602082982a00210020520282092,0xac912e6421370002784563901918004308194baa3900021e5950c8425200082c6500f2b26,0xcb400202700872184100112f000f0c4⟩
def h153 : Cell 153 := ⟨p153,by decide +kernel⟩
def p154 : Data := ⟨2,0x208a082081e8208a082082082082082185f7e085f82086185f81f7e081f8618607e18207df86189f85e8208208a082082085f7df82186081f7e1860861,0x817f80808080818080808080817f808081808080808080817f808080808080808080817f,29,0x1500a084a024412108904282000a5051028412c092014009804a02200b00280080800a402980a00210420120082012,0x144dd022499f000062b0ec81251d0005169874023968003241082c9bbac000a25950dc425a0008ad12402e71a00060825419377580000b44922b9c6800195261c408e2a00064c8030eb316,0x880216e0a0000000020012009b0074d85e40020e0000000060004014d00b39696400f86e0280580000000300048023846509959000033700264d401c5230880206c18000000000000801221174ea5640000cdc0099230303200226a00778f805f25a110041d8000000000300008028422e4d52c801f08c22008000323000b87c0c2080089a82c0100113700514c406208280ce80003a800000004801825c351600f9000003a800000004801825c351600d9003e1c8a00016000000001200c08e0654319640000ce400992d00714a4280c980006580000000500001280ca3c359000033900264a40c0c800896801de2a017c9a85019700000b00000000900c04501a2386b2007c290a0320000ca4002e150308200225a0d0840044e401452f030821c1100111d000f06c04cb13013d85c⟩
def h154 : Cell 154 := ⟨p154,by decide +kernel⟩
def p155 : Data := ⟨2,0x208a082081e8208a08208208207a082185f7e085f82086185f81f7e081f8618607e18207df86189f85e8208208a082282085f7df82186079f7e1862861,0x7f81808080807f8081808080817f808081808080808080817f808080808080808080817f,24,0x9404942000a50510258100041014009804402100b00280080920a402980a01210420120282012,0x10c84e620b3000007986543210968003b20194ac0be8001951e408e06580010f2ca8642128,0xe08901425800032109002e000001820060129b00b4d65e400000006c0180128e11742a56400d05e0075128480130000000100700a2c80596b4b2000065e00429280160421200580000014002c012442329ccac801a09424008000325000b8840c0c8008978020c3e017f8a81c110011130120070000001d80000288c22e4552c80001978010a4a0612400447c00db150382200222608004004484014e1901384a4⟩
def h155 : Cell 155 := ⟨p155,by decide +kernel⟩
def p156 : Data := ⟨2,0x208a082081e8208a07a08228208207a185f7e285f82086185f81f7e081f8618607e18227df86181f85e82282082082082085f7df82186081f7e1860861,0x817f7f808081818080808080817f808081808080808080817f808080808080808080817f,24,0x80029414209604902000a0041014009804a02200b00280080a20a402982a00210420120282012,0x7960183245918003cb22c1900c8c000c56499021e3a000f2c80246b11f,0xe08861040044bc⟩
def h156 : Cell 156 := ⟨p156,by decide +kernel⟩
def p157 : Data := ⟨4,0x2185f85f85f85f8618e17dd7e17df8e17e17e17e18617e18e17dd7df7e18e17e17e185d7e17e18e17df7e17e18e17e18617dd7e17e18df7e17e17e18e1,0x7f82807f8180817f81808080817f808081808080808080817f808080808080808080817f,21,0xa504b0240102069030016808402400c002400c0aa0a002102200210820120202012,0x10dc4258a163a000c2a652810f1d00003754962818e80039a8314a0c3b0001cc518a4161d80010a8c4620f31500021576940838e80028b9204b1c3b000144d90249e1d80010ec80264b315,0x70024c01000064e00003150980250210000652000031b0a0420000ca400006360000315001a04c00cd27003e07c00000c8404011000064200003130012ca40068150a042080220000c84002e2701300400019380000c7c00006320034108401100000c8c00000c8c00201f0016884008515004904c018929006d06c02701700f9c74⟩
def h157 : Cell 157 := ⟨p157,by decide +kernel⟩
def p158 : Data := ⟨2,0x2182185f7a085f8208a081e8208218a185f7a07df86086185e81f7df81f8618a07e179e79e8a48a08a08208208a08208607df7e082185f81f7e18a0861,0x7f7e807f8181808181808080817f808081808080808080817f808080808080808080817f,25,0x1980c8029814409604402000d00500250108054025011005802402602082102200210020520202092,0x30cf28a471a0003874012659928003c21b1082cbec001058ca01e564e0010a8ce065232a,0x197800403e0100c80089380000006320010108007a3a0606400449c008531003346c⟩
def h158 : Cell 158 := ⟨p158,by decide +kernel⟩
def p159 : Data := ⟨2,0x2182185f7df85f8208a081e8208218a185f7df7df86086185f7df7df81f8618617e17de7df8618e185f81f7e18e17e18607df7e17e185f81f7e1861861,0x7f7e807f8180818181808080817f808081808080808080817f808080808080808080817f,25,0x190052028813008a04302000d205a0280108050024011004800c06a02086102200210820120202092,0xde11649806460010e6820c52afd00062154038979b00000c4bb22994680021519c0ca465800082c6520f0b27,0x10088100880088c8000018a84411d00005000009001384b6ac207f2000005000009001384b6ac207b2006c310400000000008032c29ce5521ac8000198801124e00ca918441110000c000004000b0937a5286b200006620000327002988c00d115011044c0002c000028018009465d232c80001988011246081a400445400df1f0402200224e009389807d85e0606400446c04512901264ac⟩
def h159 : Cell 159 := ⟨p159,by decide +kernel⟩
theorem part140 : Okay 140 160 := (linkRange 140 150 160 (linkRange 140 145 150 (linkRange 140 142 145 (linkRange 140 141 142 (cell 140 h140) (cell 141 h141)) (linkRange 142 143 145 (cell 142 h142) (linkRange 143 144 145 (cell 143 h143) (cell 144 h144)))) (linkRange 145 147 150 (linkRange 145 146 147 (cell 145 h145) (cell 146 h146)) (linkRange 147 148 150 (cell 147 h147) (linkRange 148 149 150 (cell 148 h148) (cell 149 h149))))) (linkRange 150 155 160 (linkRange 150 152 155 (linkRange 150 151 152 (cell 150 h150) (cell 151 h151)) (linkRange 152 153 155 (cell 152 h152) (linkRange 153 154 155 (cell 153 h153) (cell 154 h154)))) (linkRange 155 157 160 (linkRange 155 156 157 (cell 155 h155) (cell 156 h156)) (linkRange 157 158 160 (cell 157 h157) (linkRange 158 159 160 (cell 158 h158) (cell 159 h159))))))
def p160 : Data := ⟨2,0x2185f7e085f7e086185f81f7df81f8618607e17e07df86189f85f8208208a082082085f7df82186181f7e18608618607df7df8218618a08208208208a0,0x807f8180807f808180808080817f808081808080808080817f808080808080808080817f,27,0x50024c120082840814c0a004a022010406a02c014809204201480a00440980a082100201210820120002092,0x21850c9c165dc00100eca86432e000086143270597580039a831420cbb8001d20c418965c0000e6a0c50832eb,0x40110641900112500d02478224c292e04800032f000b89c26148000327000b86426148000327000018c800962a00830f802623600ae1582c091a04800031b000b85c001480088a810091c1480089883c11000063e0b02498520000c9c002e170005200222a00421481c09001119003dc74014d2d007ac4c037e3300f1884⟩
def h160 : Cell 160 := ⟨p160,by decide +kernel⟩
def p161 : Data := ⟨2,0x2186085f7e085f8618a17dd81f7e08a082082082086182185f81f7df7e08618607e17dd81f86189f8608208208a082085f81f7df82185f7e07e1860861,0x818082817f7d807f7f808080817f808081808080808080817f808080808080808080817f,25,0x150084025012008604102040d006202500a004a02200b004801402602002142200210020520202052,0x432a11883ccfc002040c99525e38000030ec48b271a0005631407928828004c3b2a19084fc001944de50209f600084e2b072c10500042715839607d8002190832c4bcb80019e6150c8425400100e6a8324ced00081032654978d000318abc94203a80015d8609024e5c00047208aec312a,0x1c80000646020e40044ac041c860640044bc003c1d002844c⟩
def h161 : Cell 161 := ⟨p161,by decide +kernel⟩
def p162 : Data := ⟨2,0x2186085f81f85f8618a17de7df7e08a08208208208618218607df7df7e08618217e181e8208208a081f7e07e18a17e185f81f7e07e185f7e07e1821861,0x818082817f7e7f7f7f808080817f808081808080808080817f808080808080808080817f,26,0x3280a8052824010808204081880b402a014809004401a009002000c06a02006142200210820120202052,0x67985423109e80033cc0811aa4cc001948501e4e214000cf30a846213200064230179589f8004c3b2a19085000019e61508c425800100e6a8324cee00081023954678e0001932a04bc0c5c0018549e4120df8000aec32481072e,0x1c860243012003900112b000f0b40c048001c8008988201100112f00164ac00841d004144c⟩
def h162 : Cell 162 := ⟨p162,by decide +kernel⟩
def p163 : Data := ⟨2,0x2185f82082085f86186081e81f7df8618208207e18208208a081e8208208a082082081e8208208a08208208208a082085f7de82082185f7e1820820861,0x80817f808081808180808080817f808081808080808080817f808080808080808080817f,28,0xb40580252109052828412408604102040b404a02100a004802000c00500100960a002140201210020520202052,0x4c3b2a19085080022440c951da800006e820d2b05270009810325476a0800430a993ca03c000261d950c842820004a8ec073032e0008073541926780004081932a4bc64000060e5d509a2c00112eca864214000067859132408c8002893b049c249c0010c8419661e5c000cf12a8642116,0x80641072181900111300052002236000a440521009001129000f07c006721003a09c⟩
def h163 : Cell 163 := ⟨p163,by decide +kernel⟩
def p164 : Data := ⟨4,0x2189f82085f85f8a48a081e79e79f8a18207e17e182082092081c82082092082082085e7e08218e17df7a18208e17e185e7dc8217e18df7a18207e18e1,0x80817f808081808180808080817f808081808080808080817f808080808080808080817f,21,0x160092029411406802c010805202000b002400c09a0a002140201210820120202052,0x7354826918f00001a3930c2cc28000905ce165821c0010c2a64f280f10008976543210a080040811caa33c640020c8065519e56000cf12a846213200067859123408d800381ac8b12449400109c564e1820a00082e4b20c70ec,0xc5c00148008908002910148402400448c003c1d0019c4c⟩
def h164 : Cell 164 := ⟨p164,by decide +kernel⟩
def p165 : Data := ⟨6,0x2189f85f85f89f8a492279c79e79f9217e17e17a18627e19617dc7df7a19617e17a185c7e17e19627df7a17e19617a189e79c7a27a491f7a17e17e1921,0x7f82807f8180817f81808080817f808081808080808080817f808080808080808080817f,15,0x2500c002400c00580120aa0a002142200210820120202052,0x312648aed3d00061532940878f000039aa49340c78000c15c9861260a00112eca864214200037054926819080040811caa33c6c00006099d14e634000a2c652810f2100067895423109e80043b22c9900c6c00158c501e0a60a000cf080246b31a,0xc6c002019000f454⟩
def h165 : Cell 165 := ⟨p165,by decide +kernel⟩
def p166 : Data := ⟨4,0x217de7a08df8617e179e82185f8de7a49207a289e79e92491e89e7a08209208208208e179e82185f7df8628a08617df85f89e81f7e18618de7a07df861,0x80818181807e807f7f808080817f808081808080808080817f808080808080808080817f,18,0x3c018006c02a010406900b002801201a00280180201210820320282092,0x41900b2a3ccac0021d18ca5405fa000ed12a846213500067854023919280003940b2a1ccac0018c15209e464a000068ce52b02fd,0x31d00000062e0010098002900111d001a08c⟩
def h166 : Cell 166 := ⟨p166,by decide +kernel⟩
def p167 : Data := ⟨2,0x218618207a07df8617de82081f8617e182082085f81e8208a28208208208a08208207a08228208a08208208208a08207df86082082185f85f820820861,0x80818181807e807f7f808080817f808081808080808080817f808080808080808080817f,30,0x254129093049424410208083a01b00c00550268114082030812404802000c00500100d008284180201210020320082092,0x2018d51ca45e000010e4a82d26e400080725493167000033c219084ab90001d814ca1245e0000ed08652a20e0,0x405200224e1c084405218191c04800898800291e0480089082819240095044d0326c31000066e00171a86819360c8000337000b8d4340c8000335000b8cc00a12300450ac013f25005a854101480088c803803e0706400444c02411d00a5c5c02c23900bb4ec⟩
def h167 : Cell 167 := ⟨p167,by decide +kernel⟩
def p168 : Data := ⟨2,0x217df82082189f7e17e082086085f7e182089f8218208208a081e8208208a08208208208a082081e82185f82082181f8a081e81e82081f86182081f821,0x80818180807f7f7e80808080817f808081808080808080817f808080808080808080817f,27,0x6a034018009483801a00c206001900a804601400940400180090020004056002842402012102206202020d2,0x876540329190000209b942c834e00019e1500ca46460003300c6a8e53c00018907254639b8004c3b2a190850c001e196448d024c000628e50b20d1e00027084536199e8001a0b944a83474000218d51c8668200010c6a8e432e4,0x806440321809001117000f04c⟩
def h168 : Cell 168 := ⟨p168,by decide +kernel⟩
def p169 : Data := ⟨4,0x217df85f8218df7e175f8608e185f7617e191f86185f7e18e085f7df8618e181f76182092082081c8218df85f8217df8e185f75c7e185f8617e181f861,0x818280817f7d807f7f808080817f808081808080808080817f808080808080808080817f,19,0x6002300a8050018005202200a002000c066002842422002102206202020d2,0x87645932019000033a4194a80c1c002040c9d51a638000ace32681053900041263958079c000120b1cac03cd000225d950c8428600010c68ae4334200042615870938700013842a1b0ccc80005601ca518e5a00010c68ae432e7,0x18f82019001121040321809001119000f04c⟩
def h169 : Cell 169 := ⟨p169,by decide +kernel⟩
def p170 : Data := ⟨2,0x2186189f79f85e8617e07de8618217e181f81f8608a082081e82081f7df8218a17e279e81e8a489e89f85f8218a17e08618607de7e181e8208228a0820,0x807f7f7e8081818082808080817f808081808080808080817f808080808080808080817f,22,0x3121810708380180090032814008a028013008000206400304282200210220620182012,0x9871645238d00004c193a2b0c9c00144c9021a5df2000130e468a2d21,0x189800404208064004464⟩
def h170 : Cell 170 := ⟨p170,by decide +kernel⟩
def p171 : Data := ⟨2,0x218227df81f85f82089e8208208228a479e79e81e7de7a18e285f85f81e8e18217e18207a28208a081f81e8618a17e186081f7e07e185f81e861821861,0x818180817f7f7f807f808080817f808081808080808080817f808080808080808080817f,22,0x15409a04001a40c8062024011804401a009002000c06a02286402200610820220202092,0x87503264197b0003c3211ca883980021d6440c9927c001020ce4a9273d,0x103480088a8000018e8182900112b0012c6c⟩
def h171 : Cell 171 := ⟨p171,by decide +kernel⟩
def p172 : Data := ⟨2,0x217df86086085f7e17e182181f85f7e17e07e28618617e18a179d7e08208a08208208617e182181f7e08227a082082085f85d81f82185f8617e07e0861,0x8081817f807f7f7f80808080817f808081808080808080817f808080808080808080817f,24,0xf00600280124082830014809604302080d2060010802800801a00480500201610c20120202092,0x35497026819700022c9b83140cbc001a1d6448d02440008b2702c4e13100068759123409080021acb81340d00001e19644c9024e0008702c4b2e0e600002587364918280021acc0b1384fc000991ce25406340008702c4b2e0e2,0x522029001484024004474003c150019c7c⟩
def h172 : Cell 172 := ⟨p172,by decide +kernel⟩
def p173 : Data := ⟨4,0x217df89f86089f7e176286381e85f7617a17e48a18a27a48a271c79f8618a17e07a18637e27e181e7e082472082082089e89c79e82489f8617a17e08a1,0x818280817f807d7f7f808080817f808081808080808080817f808080808080808080817f,17,0x1800828380184096011006000806a00484502200610c20120202092,0x33c22c9180c900021d50c8425a7e00130eca864214400080527319468580000c14ab9b24c400050e4981d624a00086b0e04d2340,0x1008860a400445c⟩
def h173 : Cell 173 := ⟨p173,by decide +kernel⟩
def p174 : Data := ⟨2,0x2185f82085f82086186081f7e079f8618207e18208208208a081e8208208a082082085f7e082186081f7e182086182082081e8208208a07a08208208a0,0x80817f808081808081808080817f808081808080808080817f808080808080808080817f,28,0xb004942481050540290130094045022010c08403481a0092021010000800209a0a002580201610820120282012,0x6851230479a18004b3c2a11885140021944c811e68600130eca864214500086513279047a00003a1932cc0c7c001a1e5508c42820010cf2a864214100086103254797280033c4aa11884bc0021da550c8425e0010ed2a8642118,0x52182910148402400449c003c230019c54⟩
def h174 : Cell 174 := ⟨p174,by decide +kernel⟩
def p175 : Data := ⟨2,0x2185f81f8208218618607de8207df86182182081f8208208a081e81f7e18a182081f81e8208208a08208208208a082082081e8208208a17df81f8208a1,0x80817f808081808081808080817f808081808080808080817f808080808080808080817f,26,0x234118050825012409004282040d2049014009004000a00400180040a50a002582200610020520082112,0x4a2ec87301390006978103254a280020391c8b42cd8001da2550c84278000d02a64f280f50008976543210a280021039cac0b42800011c8e561866c000048e722cb10a00072409316587c000128bb21cc04880021da550c842600010ed2a8642119,0x40e208390011250005200223a0614410720022520a06400447c00148402400444c003c15002f464⟩
def h175 : Cell 175 := ⟨p175,by decide +kernel⟩
def p176 : Data := ⟨4,0x2189f81f85f8218a48a079e7a079f8a18217e181f82082092081c81f7a19217e181f85e7e07e18e085f7a18218e181f82081c82082092179f81f85f921,0x80817f808081808081808080817f808081808080808080817f808080808080808080817f,19,0x418128089034009404001a00c00140040a90a002582200610820120082112,0xdd04209a56700004e0a8c7123380006879103254a2800340a91bca03d800219e5508c428a0010ca84620f3400006810325479a000033c48811aa4c40021da550c842620010ed2a864211b,0x481900111f000521009001113000f094⟩
def h176 : Cell 176 := ⟨p176,by decide +kernel⟩
def p177 : Data := ⟨4,0x217de8208df8617e17a082185f8de7a48207a289e82082092081c8208209208208208e17a082185f7df8628208617df85f89c81f7e18618de8207df861,0x80818180807e807f7f808080817f808081808080808080817f808080808080808080817f,20,0xd006002480e804100a404a020005002400c01a00280580201610820320282092,0x10c8e6420b30d0008697543210a08004c3b2a1908518001da1644c9023c0000c86e430b30d0000693547218a08001b02c8b9244780009184e1c1660400082c4b3060ee8,0x3052202900148402400447c003c170019c4c⟩
def h177 : Cell 177 := ⟨p177,by decide +kernel⟩
def p178 : Data := ⟨2,0x2181f85f8208608207a082282089f7a17e18a08608607e186081f81f8218618207e08228a081c89e7a08208208a082086085f7de8218208a08207a0820,0x818280817f7d807f7f808080817f808081808080808080817f808080808080808080817f,22,0x3301900a405001d00a204402000d0060011004800202600280582200610020720282092,0x8610325497a0800433caa190850c0010961c0e586800004e10a8722d3200085427093619600033a4194a80c200010c841d61a65c00130eca86421480002461395807a28003cb42a19084d800261d950c8428e0004e0c8a72313d0002164397085a10001382c09ca34c4000e11c06549a4200048c272e0b10200042619358707300010b21cb842b9c0009c1604e51a3600048c326e0b0de,0xe0c80e0c80088d8181900112b001647c⟩
def h178 : Cell 178 := ⟨p178,by decide +kernel⟩
def p179 : Data := ⟨6,0x217de85f8df8a17e171f86385e95e7247a282289e85f7a19637dc85f86296176179f8e382375d8e075f8627e18e179f89e89c7a07a48a195e85f75f8a1,0x818180817f7f7f807f808080817f808081808080808080817f808080808080808080817f,12,0xc0028004802a00280582200610820320282092,0x10d2ea86421420006847321059858002894b841b249c0004814e191e6160008602c4b12f3e00003461872959f00018a3932c04c780008590e1c25684000ed12a846212700036058172498f00001ab394a40c140010dc562409a0a0010a84e126c32a,0⟩
def h179 : Cell 179 := ⟨p179,by decide +kernel⟩
theorem part160 : Okay 160 180 := (linkRange 160 170 180 (linkRange 160 165 170 (linkRange 160 162 165 (linkRange 160 161 162 (cell 160 h160) (cell 161 h161)) (linkRange 162 163 165 (cell 162 h162) (linkRange 163 164 165 (cell 163 h163) (cell 164 h164)))) (linkRange 165 167 170 (linkRange 165 166 167 (cell 165 h165) (cell 166 h166)) (linkRange 167 168 170 (cell 167 h167) (linkRange 168 169 170 (cell 168 h168) (cell 169 h169))))) (linkRange 170 175 180 (linkRange 170 172 175 (linkRange 170 171 172 (cell 170 h170) (cell 171 h171)) (linkRange 172 173 175 (cell 172 h172) (linkRange 173 174 175 (cell 173 h173) (cell 174 h174)))) (linkRange 175 177 180 (linkRange 175 176 177 (cell 175 h175) (cell 176 h176)) (linkRange 177 178 180 (cell 177 h177) (linkRange 178 179 180 (cell 178 h178) (cell 179 h179))))))
def p180 : Data := ⟨2,0x217df81f89f8617e17e086085f85f7e182182185f8208208a081e81f8618a17a17df8a08207a082081f8618218217df85f85e7e07e186185f81f81f861,0x80818180807e807f7f808080817f808081808080808080817f808080808080808080817f,23,0x6001d00e0060026011408202480a004a020009002000c06900284582200610820320082192,0x9876543210a480043b2a01948c900010c1865609e76000068c32e50b3e0008976543210a38003b44aa1188498000190dc865621a0008b04e126c32f,0xc84002013030322021001117000f094⟩
def h180 : Cell 180 := ⟨p180,by decide +kernel⟩
def p181 : Data := ⟨2,0x217df82089f8607e17e082085f89f7e18208218608208208a081e8208208a08208208a082082082079f8618208217e085f85e8207e18208a08207a0820,0x80818180807e807f7f808080817f808081808080808080817f808080808080808080817f,25,0x1600a004942480e807003001140820140084040018004001800209a08280580201610820320282092,0x130eca864214a00076859132409000021830c2c93cec00061824d51ca780008602c4b30f3e00043061859279200012309c2c83d14001da2550c8423e00010e4a9262d41,0x521009001121038322001001113000f074⟩
def h181 : Cell 181 := ⟨p181,by decide +kernel⟩
def p182 : Data := ⟨4,0x217df85f89f8a07e175f86285e91f7617e18a18a085f7e18e27de81f8618e17a17a08a28a279c8a071f8617e18a17a089e89e7a07a4820920820720820,0x818280817f7e7f7f7f808080817f808081808080808080817f808080808080808080817f,17,0x14005002600c002501200280020aa08280582200610820320282092,0x684732105986000344baa190850000219d644c9024800112eca864214a0008976543210a4800209b932c04ce000200d05a55ca8800112eca86421480008976543210a300022c130c9b84c40010dc562418a1c0010a84e126c32b,0x63607064004454⟩
def h182 : Cell 182 := ⟨p182,by decide +kernel⟩
def p183 : Data := ⟨8,0x2481e91c7a091e82072082482091e7217a28648a19207a491e81c79c8229248a07227a485e8a191a86082482092081c92089c71a82489e9217a285c8a1,0x818280817f7f7e7f7f808080817f808081808080808080817f808080808080808080817f,18,0x14409604001a005202601100480080a608480582200610420520282092,0x33a4194a80c30001e5a150c8426400106284ce0b311000024837956186000433caa1188518001e5a150c8426a0005210a86e2d32,0x312400a20079000063e00170a800b2260312400a20079000063e00170a800b22600420e80c4900288818400018c8005c2a002c898201900111d002bc6c⟩
def h183 : Cell 183 := ⟨p183,by decide +kernel⟩
def p184 : Data := ⟨2,0x217df81f8218617e17e08627df85f7e182182185f8208208a081e81f8618a181f7df82282082081e8217e181f82185f85f85e7de86186185f81f81f861,0x80818180807f7f7f7f808080817f808081808080808080817f808080808080808080817f,23,0x60028011808502901040690140098040014009002000a02502482582200610420520082192,0x21048b2c1bcec001e1a440c95276000f0d22064a9240009876543210a58003c3488192a48c00108245960de4800084122cb06f23,0x329000809c00000c9400148402400448c003c27001d874⟩
def h184 : Cell 184 := ⟨p184,by decide +kernel⟩
def p185 : Data := ⟨2,0x2181e85f8608618207a082282089e7a47a27a281e8607a186181f85f8228617e07df8627a17e181f86082282082081e86081f7df82186189e85f85e861,0x818180817f7f7f807f808080817f808081808080808080817f808080808080808080817f,21,0x19005302881000680128088030016009002800802602482582200610420520282092,0x108064d619e7c000520c8a6e313d,0x18d800402a0600400447c⟩
def h185 : Cell 185 := ⟨p185,by decide +kernel⟩
def p186 : Data := ⟨4,0x217df85f8608a07e175f86381e91f7617e17e48a085f7e18e181e81f8618e17e07a08637e17e181e82082482082081c89e89e79e82482092082081c820,0x818280817f807d7f7f808080817f808081808080808080817f808080808080808080817f,18,0x30014008a029014006000c001000202a02482582200610c20120282092,0x104e499601e7000130eca864214c00068740123599200044bb2a190852c000d24499601e8a00062924cb00f1e,0xe088600400444c⟩
def h186 : Cell 186 := ⟨p186,by decide +kernel⟩
def p187 : Data := ⟨2,0x2181f85f8208608207a082282089f7a17e18228608607e186081f81f8218618207e082282082081e82082282082081e86085f7de8218208a082081e820,0x818280817f7f7e7f7f808080817f808081808080808080817f808080808080808080817f,24,0xa0046014408003481a00c0026011005802400900400100020a60a482582200610420520282092,0x112eca864214c00079681032549d800433caa1188528000805e164d92520010d2ea8642143,0x702438221801001113000f064⟩
def h187 : Cell 187 := ⟨p187,by decide +kernel⟩
def p188 : Data := ⟨4,0x217df89f8608607e176285f91f81f7617a18e07e48a27a489e81e71f8618a17e07e085f8de7e182182092082082081c85f7de7e182192082472081c920,0x818280817f7e7f817d808080817f808081808080808080817f808080808080808080817f,19,0x60028a14008a0380112046021001000202a00b00602200e10a20220302012,0x22c39180cb4c80011609c58e4262000f12c2046a93f0007869102354a38000abb4182495200021da440c95296000f0c08a463322000364185270998800240131ac8bc2400120098d645dfa00006af24c90305,0x441900000c64022480089081c01001113001d88c⟩
def h188 : Cell 188 := ⟨p188,by decide +kernel⟩
def p189 : Data := ⟨2,0x217e085f8208607e17a186089f8207a08208a082286182185e81f79f8608618207e082089e8208208208a082082081e85f81f7e08218a08227a081e8a0,0x8180827f7f7f7e817f808080817f808081808080808080817f808080808080808080817f,24,0xc486001c00a8050818808a0400130088034009004001000206600b04602200e10220620302012,0xd2f0a86421330008769102354a480033cc2a19084ec00055da4c120a900010840b2e2c74400071659304829b00021041b38cac300021081658dc60000084b1206ce340,0x30520883200225208064305200223a0700400444c006723002bc64⟩
def h189 : Cell 189 := ⟨p189,by decide +kernel⟩
def p190 : Data := ⟨2,0x217e085f8208607e179f86089f8a07a08208a082285f82186081f81f8608618207e08208a08208207a08a082082081e85f81f7e08218a08a282079e89c,0x818082817f7f7e817d808080817f808081808080808080817f808080808080808080817f,21,0x1810c004601500a1050010408002a011002000802600b00682200e10220620382012,0x6751320498a180043cb2a11885280021e59508c428c0010a82c720e53d00067483295018680034bc2a19084bc00261d950c8429a0008402c6b0f33e00067985432109d00012389b2c04d14000d5c640a19296000cf30a86421380000843619527918001302c0c9a3c7800091c4da41620400082e520b0c6e4,0xc0087004004474⟩
def h190 : Cell 190 := ⟨p190,by decide +kernel⟩
def p191 : Data := ⟨2,0x217df81f8218227e17e086086081f7e182189f8208208208a081e81f8618a181f81e8208a08208207a185f81f82182082081e8208208a282081e7a08a0,0x80818180807f7f807e808080817f808081808080808080817f808080808080808080817f,23,0x6002300e0060019008a028010808002800a004000800206500b04682200e10220620182112,0x4c3b2a190853800108185d60e67600112cea846214d0006240397185a600033c4aa19084e80021da550c842400000c85262eb10d,0x3052201900111904032180100111f000f04c⟩
def h191 : Cell 191 := ⟨p191,by decide +kernel⟩
def p192 : Data := ⟨4,0x217df86089f8607e175f92285f81f7617e08a17e485f7e19227dd82092092072081c8a28a271c8a271f8617e08a17e085f7dd8227e192082481c720920,0x818280817f7e7f817d808080817f808081808080808080817f808080808080808080817f,19,0x6002801140828280084024008001800202a00b00942a00a10820320302052,0x4a32e870c1390002519743860910003c4b0811aa5340021a5d50c84296000d12ea846214d0008796103254a580010caba1c3052c0021da550c842720010ed2a86421220002591603874a5800240149ab0bc2400009224d95c612000508126cae2f7,0x1a48032000019181c510011130000032500112430c20000c64002e13001648c007617002c054011521005006c⟩
def h192 : Cell 192 := ⟨p192,by decide +kernel⟩
def p193 : Data := ⟨8,0x2481e91e7a091c82072092482081e7217a18647a69207a499e81c71e9219a185c79e7a485e86191e7a082481c92082092079c79e82491c82671e7a0924,0x818280817f7f7e817d808080817f808081808080808080817f808080808080808080817f,17,0x118080829410004a011008400802600d00942a00a10420520302052,0x14a0831bc2ce000200905d964e88000f2d02064a9310001576824093a200018b2ba144852c001e5a150c8427000052830a6e0d31,0x816408f20c490828831a400018d80000c64004b15001d84c00a11f003305c⟩
def h193 : Cell 193 := ⟨p193,by decide +kernel⟩
def p194 : Data := ⟨2,0x2181f86082085f8207a08a282081f7a17e08227e38607e18a081f7e08a08a081e81e8228208208207a082281e8208208607df82082185f8237de7a0861,0x818280817f7f7e817d808080817f808081808080808080817f808080808080808080817f,23,0x560280101040012808402a0128088042018008002000802602d02942a00a10420520302052,0x10d2ea84621490007869103254a68003cb42a19084e8001e25840c9528e000048e3126cb3e,0x380218190e0080088d818210011170019c64⟩
def h194 : Cell 194 := ⟨p194,by decide +kernel⟩
def p195 : Data := ⟨2,0x2185f82085f82086186081f7de81f8618207e182082082089e8208208208a08207a085f7de82186281f7e182086182081e8207a28208a08208208208a0,0x80817f8080818081808080807f817f8081808080808080817f808080808080808080817f,26,0x2c014209304181480980450224110084035016809002201000400040990a002140221240820160002162,0x753621984a4000431a883c9242000261d950c8429e000a8d0f24603280004618235079a3800430a193c82c1c00080e065519e800010c2864f20afc00067859310429800043b2281948ccc000c4109a561e5c0008a064d230f1c,0x502400449c0c048406400722029001119000f05c00672b002487c⟩
def h195 : Cell 195 := ⟨p195,by decide +kernel⟩
def p196 : Data := ⟨8,0x2179e85e99f8617a471e72489e99e7247a472299e85e7a199e7e185e7249a472279e9a471e72489e79f8a27e28a17df85e9a179e7e186199e85e79f861,0x80818180817d807f7f8080807f817f8081808080808080817f808080808080808080817f,13,0xc0048012003002a002801822202408203602820a2,0x8657321094a300011c03ca28b4c40008e01e5855262000af0c840327460002451693807988000bc23102c9d18000985524e01e6200048a2d2e107310000653721894a300013841ca28b4c4000985525c20e620004e1072c2a931,0x10920000c4c⟩
def h196 : Cell 196 := ⟨p196,by decide +kernel⟩
def p197 : Data := ⟨2,0x217df81f8df8217e17e07e186085f7e18217e189f82082089e82081f7e18a17e181f8e17de7e17de85f8618217e181f8208a081e82082185f81f85f821,0x80818180817d807f7f8080807f817f8081808080808080817f808080808080808080817f,24,0xd00608300126070030015009204802280900220100060004059002841802212408203600821a2,0x67854210939d0004c3b2a19085400011e0589424e74000caf1262085470000653721984a300003941c8b22cf400105e24d418a8e0000e5072a8c33d,0x327000808c00000c8410148406400446c003c23001d874⟩
def h197 : Cell 197 := ⟨p197,by decide +kernel⟩
def p198 : Data := ⟨4,0x2179f85f91f8607a479e7a089e91f7a17e18218e085e7e18e07e181f7a18e18217e092082082082071f8a17e18217e085e8e17e07e1820920820720820,0x80818180817d807f7f8080807f817f8081808080808080817f808080808080808080817f,18,0x28011006801a00c001a00900200020aa082801822202408203602820a2,0x5786420193a5000432388194ad1c0005e1188164e9400108cea06523470008976543210a80002bb1c82140ce00005d0e418a167000040f08ac32702,0xe0c8800400444c⟩
def h198 : Cell 198 := ⟨p198,by decide +kernel⟩
def p199 : Data := ⟨2,0x217e17e082089f7e185f82082086186186081e79f7df85d89e8a48608208a08207a082081e8208a282081e8a08a07a08a07a47a279c81f85f860820821,0x807f817e80808183808080807f817f8081808080808080817f808080808080808080817f,20,0xc0041414c0a40310180082010005002000806a02486402220640c200602020a2,0xa60c492e310a00039568124709c8003c4ab20819510000058c925e166c000af048c2073200008759320164a60001acb381240cf80018a011645ce220010eb26420c948000457832016994000301448b9a2c100021c944190e60e00072ace049032e0003695702481a40002433c891a8508002098244dd161600100c522a86ef0,0x40b20022420502400445c⟩
def h199 : Cell 199 := ⟨p199,by decide +kernel⟩
theorem part180 : Okay 180 200 := (linkRange 180 190 200 (linkRange 180 185 190 (linkRange 180 182 185 (linkRange 180 181 182 (cell 180 h180) (cell 181 h181)) (linkRange 182 183 185 (cell 182 h182) (linkRange 183 184 185 (cell 183 h183) (cell 184 h184)))) (linkRange 185 187 190 (linkRange 185 186 187 (cell 185 h185) (cell 186 h186)) (linkRange 187 188 190 (cell 187 h187) (linkRange 188 189 190 (cell 188 h188) (cell 189 h189))))) (linkRange 190 195 200 (linkRange 190 192 195 (linkRange 190 191 192 (cell 190 h190) (cell 191 h191)) (linkRange 192 193 195 (cell 192 h192) (linkRange 193 194 195 (cell 193 h193) (cell 194 h194)))) (linkRange 195 197 200 (linkRange 195 196 197 (cell 195 h195) (cell 196 h196)) (linkRange 197 198 200 (cell 197 h197) (linkRange 198 199 200 (cell 198 h198) (cell 199 h199))))))
def p200 : Data := ⟨4,0x2189f8207e185f8a48a081e79e79f8a182085f7e182082091c8208208209208207207de85c8218e386179f8208e185f85e7e07238618df7a182085f8e1,0x80817f8080808181808080807f817f8081808080808080817f808080808080808080817f,18,0x210089043010805402000d004000a0a60a002642220640220460202062,0x329c00a13cd24001a0d441e49218001082c46a0f349000861432790586000433caa190853c0021d964c410a64000cf092264a132,0x1019080c8000064605024004474004b1f001d85c⟩
def h200 : Cell 200 := ⟨p200,by decide +kernel⟩
def p201 : Data := ⟨2,0x217df82082189f7e17e082086085f7e182089f82182082089e8208208208a08207a082089e82082082185f82082181f8a08207a082081f86182081f821,0x80818180807f7f7e808080807f817f8081808080808080817f808080808080808080817f,24,0xc80620300109070030818004601100800300100050020004066002846422206402206602020e2,0x9678451032a880043b2a10849cec00261d950c842a2000cf08a065233b0000853721964a50002b3c49882150c0009905c0e6169400090ed2264a143,0x50243012202100111b000f064⟩
def h201 : Cell 201 := ⟨p201,by decide +kernel⟩
def p202 : Data := ⟨2,0x217df82182089f7e17e07e08a085f7e181f8a082182082089e8208217df8a182081f82089e8208208208a08208207a08a08208207a081f86181f820821,0x80818180807f7f7e808080807f817f8081808080808080817f808080808080808080817f,23,0x5802800e00610300124090012008804000a004001000409a08280640221640a202602020e2,0x4967182350a8800433ac988214e800225d950c842a20008ec324a1073a0000853721964a480001b20c4a93d1400010498d65e29200004f0a9226d45,0x702438122011001115000f07c⟩
def h202 : Cell 202 := ⟨p202,by decide +kernel⟩
def p203 : Data := ⟨2,0x217df86086085f7e17df81f8a185f7e17e086086185f7e189f8217e08208a08207a085f85f8218217e08a08208207a08618617a179d85f8617e07e0861,0x80818180807f7f7e808080807f817f8081808080808080817f808080808080808080817f,22,0x2800c0050022010406002100a004401000500240080aa08280642220640a202602020e2,0x1abcb0c124ec00219d64c410a7600090ce3246a1510004768912350a4800433ca2881954400219e550c842a00004a61228cf1490004867915023a80000a931c4a03ce00005d0d824a1670000b080c722e537,0x329000808400000c740e048502400448c003c1f001d85c⟩
def h203 : Cell 203 := ⟨p203,by decide +kernel⟩
def p204 : Data := ⟨4,0x217de85f8a18607e179f85e8e381e7a479e91e7a485f7a18de86181f85e8e17a37e089e91e7a479e8218de8637a185c8637a17de86182082482081c820,0x807f7f807f828181818080807f817f8081808080808080817f808080808080808080817f,14,0x300110050004800202a02302642220640a20260302062,0x8697543210a80002b43a100c9d240005a11c8164e920000ea72430c946,0x1811⟩
def h204 : Cell 204 := ⟨p204,by decide +kernel⟩
def p205 : Data := ⟨2,0x217df85f8a08207e17df7e08a089f7e17e18208a085f7e186082081f7e18618208208a08208208207a08a08208207a08208a08207a08208a08207a0820,0x80818180817e7f7f7f8080807f817f8081808080808080817f808080808080808080817f,22,0x2801100540280124090030002801000500200080020aa0a282682220640a202602820a2,0x5697380142a8800244b8b11a8544000dd96409206940002f09240ac74a,0x702438322001001113000f064⟩
def h205 : Cell 205 := ⟨p205,by decide +kernel⟩
def p206 : Data := ⟨2,0x86085f85f82082185f82085f8618a07df7df7df8227e17e18607df8618207e07e18618208217df82086181f7e1820861,0,10,0x5401a01480981a00250420160082092,0x38a9021cb453400015c85a4d22940004ac06f22914a0009876543210a98003b2a4c19084040019d5240ca068a000a4e0c272914c0007406328159a50003a2b4c1900d04001d95208424e8a000cea93064214f0007436018259a40001022c38b49d1400094c1861d269000046e2cb3009190004726013859a600032138841acd28001915e60408e82000c82e4700b3480000245863791a2800028939c324d20001840c9261d63200130eca864215200051439862078400002a14c0b39d04000950260dd8682000428eca72114d00020459837168080021a8cc1338420001d95260c841b800008af0c6402d200002503716485f0000303990c2a3400001c18ca05516c000006a2d0e84b200000521637485f0000393081c2a340000189c420d516c000042a6f0c80b200005247061836380003a319082c2f8000141189ce058e0000c8e2064b0be00007468532103e000023a9300c1b1c00011941c8e058e00004a1086e2c7c00003607581246000000390b41a2ad80001c85960c110a00004c06f028ab6000054280376169000031a08412bac8000180dd604910a0000e286500acb2,0⟩
def h206 : Cell 206 := ⟨p206,by decide +kernel⟩
def p207 : Data := ⟨2,0x208a081e8208208a082082082082082185f82085f82086185e81f7de81f8618207e182081e8208a08208208208a082082085f7e082186081f7e1820861,0x817f80808180808080808080817f818081808080808080817f808080808080808080817f,27,0x52428212609104842101040800268110058028012404402100d004801008009280981a00250020360082092,0x6482103957a18003b2a194488404001c4d412258a8e0000a6e2d12854300035710498629300010c2329c83d1c0021085964c1e4c000e8026512ad4100074568932017280012b0c39ca050400081161ce45a02000a481270ec2e5,0x80c820a400446404208010428821c2100111f000f054006721002485c⟩
def h207 : Cell 207 := ⟨p207,by decide +kernel⟩
def p208 : Data := ⟨2,0x207a07a08228a07a081e8208a08a082185f82085f79e85d85e92186081f8618207e182081e8208a08228a092089c79e8a08617e07a17e089f86181e7e1,0x7f7f807e8080828181808080817f818081808080808080817f808080808080808080817f,20,0x820400108080020809804a022010804801001a02482980a01250c20160282092,0x6478591032a70003c324a9900c48001a0408e5d529e000c8f0b246214900068749510328600020939c2b04ce80011a1d648c06920008f0d2a02650c00060283754199d000413ab09ca0548001ca1500e586a4000b0e4c326813900064789523107a8001403489baa43c00105c95a0e421e0008ac70324e130,0x20b200224600c3080089380829001119001645c⟩
def h208 : Cell 208 := ⟨p208,by decide +kernel⟩
def p209 : Data := ⟨2,0x207a08a08208207a08208a082082082185f82085f8a08617de81f7e089f7e18207e182081e8208a08208208208a082082085f7e082186081f7e1820861,0x7f7f80818180808080808080817f818081808080808080817f808080808080808080817f,25,0x11a08404001440a10440210100058024809804402100d004801002502802982a00a50020560082112,0x9e0410e596740010e420872cb2000058647932019e000432a194b884040009504e6019e940010f2ca864215300078256139409480012a09cc03b4340009450e5da0286000a4292700ecf4,0x20e42872104100112d000f0bc⟩
def h209 : Cell 209 := ⟨p209,by decide +kernel⟩
def p210 : Data := ⟨4,0x2092072082082092082481c82072082189f85f85f72489c8a279e8a081f8a17e17e181c8627e18e17e081f7a18e17e182085e7e17e18e071f8a17e18e1,0x7f81807e8081808081808080817f818081808080808080817f808080808080808080817f,18,0x212100040010405402500c002400c0860a802a80a00a50220460282012,0x2b8944b1a0548000549e24118e720004a2f126c813900086749532108180020b9849432d340021591e4c806a6000c40e72a90347000627054391888000390349c0a2c1c00104dc255a0a8e000e2692104cb070009876543210aa00011b200cabc4c80004118ca55e264000c8f12a6402e3,0x106101c2900111b000b864⟩
def h210 : Cell 210 := ⟨p210,by decide +kernel⟩
def p211 : Data := ⟨4,0x2186089f85f85f8619227dd7dd7e09208208208208a282489e79e79f7e08a17e17e185d81e7e18e17df7e07a18e17e185d81e7e17e18df7e07a17e18e1,0x818084827f7d7f7d7f808080817f818081808080808080817f808080808080808080817f,19,0x2a01440900420204054018009002400c06a02006142200250820160202052,0xc24af2090746000635079241887800128b1c203cc3c0008064e1d916a80010a8cf2204732000854679320199000128b3ca041cd40018d41e492060e000c6a0f24830ee00061527904838380030a93c821c3b80020408e5d9166000047008aec3330,0xc94001c800e400721809001117000f06c006713002488c⟩
def h211 : Cell 211 := ⟨p211,by decide +kernel⟩
def p212 : Data := ⟨2,0x2181f81f89f82182079e82282089f7a182182189f81e8208a082081f8218a17a181f8a28207a081e81f82182182181f8208a081e82082189f81f81f821,0x818280817f7f7f7e80808080817f818081808080808080817f808080808080808080817f,24,0xc804481a00a8045020810006102c0124050022010002000406900284182200250820360082192,0x33c22c8811ce800211d8c964421e00106402ca8f3330007365802491a90004233ac9900d200021d9254c84214000860c32b04f3a0000643197285a400021b02c48b943c0011609c24d8666000068d22e4b10a,0xa40044a40c0c8606400522009001125000f04c006719002489c⟩
def h212 : Cell 212 := ⟨p212,by decide +kernel⟩
def p213 : Data := ⟨12,0x2489e99c89e89e8a165d7a196195e66176296196199d76999d75d75c7a29a47a27a28a195d7a196165e9617629616618a195d7a166195e961762661961,0x818480827f7d7f7d7f808080817f818081808080808080817f808080808080808080817f,9,0xaa08280682200650a20260282092,0x219d0c8416624000402c712e8b5400034802761958900014209b384ac48001c58c924216a8000c0e471228b54,0⟩
def h213 : Cell 213 := ⟨p213,by decide +kernel⟩
def p214 : Data := ⟨2,0x2185f85f82082086175f7e08a089f7617e18a08a085f7e186082081f7e18618208208208a08208207a08a08208207a08208a08207a08208a08207a0820,0x818480827f7d7f7d7f808080817f818081808080808080817f808080808080808080817f,23,0x5001500a205002400c8061030002801000500200080020aa0a282682200650a20260282092,0x3480279516a700014209b4a83d380008601d9524ea60006082ceb12553,0x702438321801001113000f064⟩
def h214 : Cell 214 := ⟨p214,by decide +kernel⟩
def p215 : Data := ⟨3,0x89f7df89f89f7e27df89f7e27df89f7e27e27df7e27e289f8a27df89f7df7df8a27e27df89f7e27df89f7e289f7df7e2,0,8,0x15006410a04606200e0122062,0x8acf2621054e0006547938201a88003a2b49c108544000dd8906614278000ca8f2265014e0007654918032a880022b3c8c011d440005d018e614a78000ce8b012265510004765829310a880018904ab243d38001481c5260da78000a8ed2102475100006517398429e0002b3a414980d4400084c2195e529c000824c6f300b3c00024537198609e000389a924c034f00018c105e609678000eca9306420f2000045786231068000032bc200993400001d50d84209960000eac286500cb00001352487064980003a34288193400001914dc0609960000c8e0a6502cb00003041786254980003b242990834000015d890060d960000ae80c4702cb0000207148536498000233928841b2c00011945c8e0196000024c6f080a930000201835746680000091c0233ab400001d89060d4126000060304c8ead00000132807546680000229b8c13024c0001d018e0549260000ca2e7008493,0⟩
def h215 : Cell 215 := ⟨p215,by decide +kernel⟩
def p216 : Data := ⟨3,0x89f85f82085e85f7e285f8207a185f8618a18207df7de7df8628208617a28208208238208208208208e082082085e7e18208a27e17a17e18208a27e18617de8207df8a17df7a2820861862,0x8080817f80808080818080808080817f80808080808080808080817f80808080808080808080817f,26,0x6c03501908c4444821409404601540a6050826812c09103101481140861a002040200201020420602042,0,0x34291c14900848842580930148a00490223029280c8b00478424c112a0c800032b000b89c00591f002105c00af290036864010525004c054015b3100618b401b123007708402071d008c86c⟩
def h216 : Cell 216 := ⟨p216,by decide +kernel⟩
def p217 : Data := ⟨3,0x89f85f7a085e85f7e285f8607a185f8618a17e07df7de7df8628608617a27a17e18a37e27e18208208e082082085e7e17e08a27e17a17e18a08a27e18617de7e07df8a17df7a2860861862,0x8080817f80808080818080808080817f80808080808080808080817f80808080808080808080817f,18,0x2300a8051025812208a02900a81340861a002040202201020420602042,0x1530eca8642155,0x90a4004484002e1f0012c54⟩
def h217 : Cell 217 := ⟨p217,by decide +kernel⟩
def p218 : Data := ⟨3,0x89f85f7e085e85f7e285f7e07a185f8618a17a07df7de7df8628a08617a27df7a28a38617a28208208e082082085e7e18608a27e17a17e18608a27e18617de7a07df8a17df7a28a0861862,0x8080817f80808080818080808080817f80808080808080808080817f80808080808080808080817f,16,0x50024411408602900881340961a002040203201020420602042,0x544bb2a118855802a61d950c842ac01314ec648a2155,0x202900111f000b854⟩
def h218 : Cell 218 := ⟨p218,by decide +kernel⟩
def p219 : Data := ⟨2,0x86085f81f81f85f82185f7e07e085f8618a07df7df81e7df8228618617a281f7e18628607e17e07e18a18217e181f7e18608627e17e07e18218a17e186181e7df7df8a07df7a2861861822,0x8080817f80808080818080808080817f80808080808080808080817f80808080808080808080817f,14,0x14809801300681540961a002044201201020420602042,0x2269d914c842ac01314eca8462156,0x31b0008054⟩
def h219 : Cell 219 := ⟨p219,by decide +kernel⟩
theorem part200 : Okay 200 220 := (linkRange 200 210 220 (linkRange 200 205 210 (linkRange 200 202 205 (linkRange 200 201 202 (cell 200 h200) (cell 201 h201)) (linkRange 202 203 205 (cell 202 h202) (linkRange 203 204 205 (cell 203 h203) (cell 204 h204)))) (linkRange 205 207 210 (linkRange 205 206 207 (cell 205 h205) (cell 206 h206)) (linkRange 207 208 210 (cell 207 h207) (linkRange 208 209 210 (cell 208 h208) (cell 209 h209))))) (linkRange 210 215 220 (linkRange 210 212 215 (linkRange 210 211 212 (cell 210 h210) (cell 211 h211)) (linkRange 212 213 215 (cell 212 h212) (linkRange 213 214 215 (cell 213 h213) (cell 214 h214)))) (linkRange 215 217 220 (linkRange 215 216 217 (cell 215 h215) (cell 216 h216)) (linkRange 217 218 220 (cell 217 h217) (linkRange 218 219 220 (cell 218 h218) (cell 219 h219))))))
def p220 : Data := ⟨2,0x86085f82085f82082185f82082085f8618a08207df7df7df8228207e17e18208208228208208208208a08208208607df8208618207e07e18208618208217df82082086181f7e1820820861,0x8080817f80808180818080808080817f80808080808080808080817f80808080808080808080817f,32,0x1b00d404c425211208502d015809084441540a9053029413409904b025411406a02d01281120861a002140200201020520202242,0,0x161480089585421241093084a0420604200224619044e8027c212e049b064885238291e14900a4b0126011340c9c00400019c8005c6a002c98801085a16024c022681938008000339000b8d4340c8000335000b86c00a13100330b400f715007008401eb1f0085874024123009b0dc02972f00b08fc02ed3b00c60cc03431900e2ca403b62700f8494040c2b010dc5c⟩
def h220 : Cell 220 := ⟨p220,by decide +kernel⟩
def p221 : Data := ⟨3,0x89f85f7a089e8617e285f8607e185e8618a17e079f7df7df8628607e17a17a17e18a37a27df8208208e082082089f79f7a08a18617a17e18a08627df8617de7e085f8a285e7e17e085f8a2,0x8080817f80808180818080808080817f80808080808080808080817f80808080808080808080817f,23,0xc844c415809484441440a104b025411006a02900a01300861a002140202201020520202042,0x54b3c2a1900d6002a61d950c842b001530eca8642157,0x60020022420280880003290000191800965a000000ca40020270981200b00478523829000063a00170f800b22e0042168014256090a400445400e927004508c016b21007b464⟩
def h221 : Cell 221 := ⟨p221,by decide +kernel⟩
def p222 : Data := ⟨2,0x86085f7e085f82082185f82082085f8618a07e07df7df7df8228607e17e17e07e18627e18208208208a08208208607df7e08618207e07e18608618208217df82082086181f7e1820820861,0x8080817f80808180818080808080817f80808080808080808080817f80808080808080808080817f,23,0x560252111051028413409604a822811205a02500a01320861a002140202201020520202242,0x54c3b2a190856802a61d950c842b201350ec8a642158,0xc9c00201d0b0220018a00000001368f430c64c400c85a160440001968005c4a160440025c40000000e015b2d28a280190b42c08800032d000b8942c08800032d00001928009646009e0c85811000065a0c0a4b0220000cb4002e19060520000c64002e17002848c1e14900a40001908005c3e100a478525009000065200170f83c29000063e00170b801424200661182429001115005a894026d27012d0ac⟩
def h222 : Cell 222 := ⟨p222,by decide +kernel⟩
def p223 : Data := ⟨2,0x89f81f7a07e185f7e186086085f8208218a18207df7df7e08618608207e17a18218a285f7e18208208a08208207e17e086086182085f7e07e08618208607df7e08208617e07e1860820861,0x8080817f80808180818080808080817f80808080808080808080817f80808080808080808080817f,19,0x82422809a04c8254112086029009812c08a1a002140202200820920602042,0x42f4a700d2956,0x90a4004454⟩
def h223 : Cell 223 := ⟨p223,by decide +kernel⟩
def p224 : Data := ⟨3,0x89f85f7e085e7e17e285f7e086189e8618a17a07df79f7df8628a07a17e17df7a28a37a17e18208208e08208208617de7a08a285f7a17e18608a285f7e279f7e08618a185e7e18607df862,0x8080817f80808180818080808080817f80808080808080808080817f80808080808080808080817f,19,0x8882520a6050025411208202c00a01320921a002140203201020120202242,0xa9876543210ae8054c3b2a190857002a61d950c842b6012d4f06402a958,0x70520000c74002e23048522029001125000f05400a121002f87c⟩
def h224 : Cell 224 := ⟨p224,by decide +kernel⟩
def p225 : Data := ⟨3,0x89f85f85e85e8617e285f7a186185e8618a17df7df7df7df8628617a17a185e7e18a27df7e27a17e18a27e27df8617de7df8a289f7a17e17e28a27df8617de7df89f8a285e7e189f7df8a2,0x8080817f80808180818080808080817f80808080808080808080817f80808080808080808080817f,21,0x30512905a01480a204c024411208601300641500921a002144201201020120202042,0x2699e0c95006b601350eca864215b,0x32100080640000018e8004036024088000325000018e800964e0000064a1204498020000c9c00006461402400019480000c7c00000c9c00000c9c00201f001688400bf1b0049094014f1d0062464020b170098854⟩
def h225 : Cell 225 := ⟨p225,by decide +kernel⟩
def p226 : Data := ⟨2,0x86085f81f85f82082185f7e086085f8618a07df81f7df7df8228617a17e181f7e18627e07e17e07e18a17e182086181e7df8a185f7e07e18218618208217df7e086086181f7e18607e0861,0x8080817f80808180818080808080817f80808080808080808080817f80808080808080808080817f,18,0x2d00aa052024410c06a01100641520921a002144201201020120202242,0x4d33c192a00d74025a1e8c80516b001350eca864215c,0x18d80602244110000646000031d0012c6422088002d8004e238d43193100281184411000064600170e8301100111b08822020f0000720b8d69451400a046110440001918005c421104400019180000c84004b1d088220000c8c0000642000031d001a06c01aa1900ac85c03421f00d7c54⟩
def h226 : Cell 226 := ⟨p226,by decide +kernel⟩
def p227 : Data := ⟨2,0x86085f7e085f82082185f7e082085f8618a07a07df7df7df8228a07e17e17df7a28a27e17e18208208a08208208607df7e08618207e07e18608618208217df7e082086181f7e1860820861,0x8080817f80808180818080808080817f80808080808080808080817f80808080808080808080817f,21,0x2220940280134095045022410c05a02500a81320961a002140203201020520202242,0x1530eca864215f00a8976541032af0044b3d082291d7402a61d950c842bc0130cf4648a035d,0x8052f600000006b30d49a5803d40a00000019720348e470d5400b8522800000000b946525cb01d50000329001e49c016521080523800000000c04a947172f540000ca4000064e004b10801822e100a5ec00000018008e9163246a80170842014e0810000000203b52cc1db10000323001e48400a4170485200224e080a40044a4019b150108094⟩
def h227 : Cell 227 := ⟨p227,by decide +kernel⟩
def p228 : Data := ⟨2,0x85f86082085f8207e281f7e07e185f8608a17e07df7df81f8618608207e181f7e18628207e18208208a082082085f7e08208618207e17e08208618208217df7e082086181f7e1860820861,0x8080817f80808180818080808080817f80808080808080808080817f80808080808080808080817f,21,0x12808482a014809904a822811208602900881340961a002140203201020520602042,0x54c3b2a190858402a61d950c842c00130cf4648a035c,0x2c010097000800013056ca2b48a0000646000031b002585c1600800031705803301800000004076cf42a9140000ca4000064e004b0b80182360f0a480520000c84002e1f078522000800001840ed4b3076c400b83e100a40044a41e14b9800000006504234928dc5000032900001938012c3e0060908031a36080a4004454022b2300d3894⟩
def h228 : Cell 228 := ⟨p228,by decide +kernel⟩
def p229 : Data := ⟨3,0x89f85f85e82085f7e285f7a182085f8618a17df7607de7df8628618207a285e7e18a28207e17a17e18a28207e18207608208238208208208208e08208617de7df8208a17df7a2861820862,0x8080817f80808180818080808080817f80808080808080808080817f80808080808080808080817f,18,0x6122180940288124081025002014c0961a002144201200020d20602042,0x1152ec8a642160008a976453210af0044d3b228819570026a1d950c842c001350eca864215e0098a76541032ae0010bca9d034255802629d95040cab20130cf4a8204755,0x20e40b004004464120c88064004484003c170021054⟩
def h229 : Cell 229 := ⟨p229,by decide +kernel⟩
def p230 : Data := ⟨3,0x8a18dd7de89e85f8628dd79f85f89e8e399d75d81d81d75d7668e37637637de7638a47e17a279f7639227a27e18a181d7de8a185f79f7638628627e186281d79f85f8a17de7638a17e1862,0x8080817f80808180818080808080817f80808080808080808080817f80808080808080808080817f,17,0xa4051026012204a01100601520961a002144201201020520202242,0x2269d914c842bc01314eca820655e,0x2cd03c11e235884d0000319000018b80000ed72461948b03740000c64000062a28004854391a60835cd0000321000018c80000c5400a3170050c6c01e31f0080074⟩
def h230 : Cell 230 := ⟨p230,by decide +kernel⟩
def p231 : Data := ⟨7,0x89f8df85e89e85f7e489d7217e18dd8e2a2279d71d79b7dd8a48e17e172485c7a392685f7637a17619a27a27e189f71f85e8a585f7a17617e29627e186379c75f85f9237dd6e48e17e18e4,0x8080817f80808180818080808080817f80808080808080808080817f80808080808080808080817f,15,0x42412205a01300601540961a002144201201020520602042,0x1134ec8a642160009a876543210b0804d43b2a190857c02629d95040caba01314eca820655a,0xc6400201b000f45c⟩
def h231 : Cell 231 := ⟨p231,by decide +kernel⟩
def p232 : Data := ⟨7,0x91d89f8dc85f85f76489f72385f85f8a2a2379e75c75c7df8e28617a27a28dc7a19247e17e17237a19247e17e186175e7df8a589e7df7228619627a286175e7df89e8a57df7228617a2962,0x8080817f80808180818080808080817f80808080808080808080817f80808080808080808080817f,12,0x4801815409a1a002144201201820120602042,0x2269d91440cac201134ec8a6421610098a76541032b0804c53b2a190858402619e950408eb20130cf4a8640359,0⟩
def h232 : Cell 232 := ⟨p232,by decide +kernel⟩
def p233 : Data := ⟨3,0x89f7df85e89f8617e27df7a189f8617df89f8617e27a17df7e28617e285e85e8618a27a17df7a18618a27a17df8a27df79e89f8617df8a28617e279e8617a17df85e8a286185e7df85e8a2,0x8080818180807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,26,0x7003401600a484a221610a8700344161093049415409a034816405001800280184201201820320082082,0x130f4ca8640357,0x14048b02470423c211a008c00480120000032b000808c2200826148000327000b8b4261495024a0520000ca428148000329000b89400762b002849c00cc31004c48c015c2f006cc8401de19008246c02341f0097c74028a1700ad454⟩
def h233 : Cell 233 := ⟨p233,by decide +kernel⟩
def p234 : Data := ⟨2,0x85f7e085f8608207e281f7a185f8617e089f8217e17e181f7e186082185f85e8218a17e17df7e18608617e08208617e07df86082081f8618608217df8217e17e081f86182185f7e081f861,0x8080818180807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,19,0xd005802160b0849824a08a02c80a805201800280184201201820320082282,0x261a9d50c842b0006a34f0920c558,0x68423821000063a00170d838211a108f02400018f8005c360d08400018d8005c320d08478120000c7c002e1b068420000c6c002e19002848c015c1d0061c5401fa210085c5c⟩
def h234 : Cell 234 := ⟨p234,by decide +kernel⟩
def p235 : Data := ⟨3,0x89f7df85e89f7e17e27df7a189f8a17df89f8617e27e17df7e28617e289e85e8618a27a179f7a18618a27a185f8a27df79e89f7e17df8a28617e27de7e27e27a17df8a186185e7df85e862,0x8080818180807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,18,0x7001c00b0849411405901400880d201800288184201201820320082282,0x2a61d950c842c4006a12d0942e558,0xe08400018e800c02400018c8005c4200258e824090011150024c6c⟩
def h235 : Cell 235 := ⟨p235,by decide +kernel⟩
def p236 : Data := ⟨7,0x91d79f8dc8df86176479f7238df86179ea1d8a26e47237df76286186295e8dc8a19247617df7238a19247617df8e36e175d9217df7df92286186279e8617257df7de8a28618de7df7de8a2,0x8080818180807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,15,0xd0042c126015006805201900280184201201820320082382,0x986a7543210ac80544bb22990859002a61d950c842c801530eca8642163,0xc5c002019000f474⟩
def h236 : Cell 236 := ⟨p236,by decide +kernel⟩
def p237 : Data := ⟨7,0x91d89b8dc8df8617646e27238df86189ba1a95e7a37646e26a87a57a391d8dc95e9247617df7237a59247617df8e379e75d9217df7df8e386186279e8617647df7de8a286191d7df7de8a2,0x8080818180807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,14,0x42a126014806805401900280184201201820320482182,0x4c353aa1908568004de918a5422ba0006d4ae508335d,0x3170008064⟩
def h237 : Cell 237 := ⟨p237,by decide +kernel⟩
def p238 : Data := ⟨2,0x89f81f85e85f7e17e17e07e186086081f89f8607e17e17e07e182182189f85f8608617e07e07a18218627e185f8617e07df8607e07e086182182181f7e17e27e17e086086085f81f81f821,0x8080818180807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,15,0x70013402801100280d201900288184201201820320082382,0x54c3b2a190859400c1486125a9ec40006d2ae508355d,0xc5c00201b000f454⟩
def h238 : Cell 238 := ⟨p238,by decide +kernel⟩
def p239 : Data := ⟨2,0x89f81f86085f85f7e17e07e086082181f89f8607e17e17e07e182082186085f8608627e081f8208208a08208208617e07e086081f7e08618208217e08607e182081f8607e18607e07e0821,0x8080818180807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,21,0x340128885438012606c026805002100b002411401910280180201201820320482182,0xc1486129a5ec401350eca8642163,0x585238291e08800031f000b8741c148f04400018f8005c3a002c91801982e007b90805852482926048000327000b8942414930240001938005c4a002c91801982e007b908202900111b004fc64⟩
def h239 : Cell 239 := ⟨p239,by decide +kernel⟩
theorem part220 : Okay 220 240 := (linkRange 220 230 240 (linkRange 220 225 230 (linkRange 220 222 225 (linkRange 220 221 222 (cell 220 h220) (cell 221 h221)) (linkRange 222 223 225 (cell 222 h222) (linkRange 223 224 225 (cell 223 h223) (cell 224 h224)))) (linkRange 225 227 230 (linkRange 225 226 227 (cell 225 h225) (cell 226 h226)) (linkRange 227 228 230 (cell 227 h227) (linkRange 228 229 230 (cell 228 h228) (cell 229 h229))))) (linkRange 230 235 240 (linkRange 230 232 235 (linkRange 230 231 232 (cell 230 h230) (cell 231 h231)) (linkRange 232 233 235 (cell 232 h232) (linkRange 233 234 235 (cell 233 h233) (cell 234 h234)))) (linkRange 235 237 240 (linkRange 235 236 237 (cell 235 h235) (cell 236 h236)) (linkRange 237 238 240 (cell 237 h237) (linkRange 238 239 240 (cell 238 h238) (cell 239 h239))))))
def p240 : Data := ⟨2,0x89f81f7e085f85f7e17e082086082181f89f8607e17e17e07e18608218607e08618627a17e08208208a08208208617e07a086081f7e08618608217e08607e17e081f8607e18608207e0821,0x8080818180807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,20,0x1a008843800d805402280d202200b002413401910280180203201820320482182,0x173946208a5b08009bca315284574026a1d950c842c8006832f4b00c558,0xb0a61c0300000028d1a46d4a2800019380000c94009217080220a8000180012f7430c64c40000c94007521080222e0000180014b6d30865140000c9c000064a0049108017a46090a400446401a21f009e46c⟩
def h240 : Cell 240 := ⟨p240,by decide +kernel⟩
def p241 : Data := ⟨7,0x91f79d85c95d8df7e275f7a191f86279da1e8e26a56e475f7a48637a48df85e8e18a67217de7218a39a46e376196469e71ba1e89d75f9648637a471f8e16e37dd89c9217e291f7a175f862,0x8080818180807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,13,0x340093008415401910280184201201820320482182,0xb9d231044ad84026a1d950c842ca01314ec8a642164,0xc5c⟩
def h241 : Cell 241 := ⟨p241,by decide +kernel⟩
def p242 : Data := ⟨3,0x89f7df82089f89f7e27df82089f7e27df89f8207e27e27df7e28207e289f8208208238208208208208e08208208a27df82089f7df7df8a28207e27df89f7e28207df89f7e289f8207df7e2,0x8080818180807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,26,0x648314130894444a2150d1064824c116074036015409a034816411404910284180200201820320482182,0,0x282918148e044900240292814802c211a108f044980244212a10800032b000b88c005927002107c00af1b003685c01053100488b4013f29005a884019525007007401eb190085854⟩
def h242 : Cell 242 := ⟨p242,by decide +kernel⟩
def p243 : Data := ⟨3,0x89f7df7a089f89f7e27df86089f7e27df89f8607e27e27df7e28607e289f7a18618a37a17a18208208e08208208a27df7a089f7df7df8a28607e27df89f7e27a07df89f7e289f8607df7e2,0x8080818180807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,17,0x19208b0360114059014008813404910284180202201820320482182,0x2a61d950c842cc00628414b2f0d62,0x302900006320f0a400018f824290011170016454⟩
def h243 : Cell 243 := ⟨p243,by decide +kernel⟩
def p244 : Data := ⟨3,0x89f7df85e89f8217e27df7a189f8217df89f8617e28217df7e28617e28de85e8618a27a181f7a18618a27a181f8a27df79e89f7617df8a28617e281e82082382076082086185e7df85e822,0x8080818180807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,16,0x1c0084824402800c00080d20590028c184201201820320082382,0x2a25d914c842ce01530eca86421670098a67543201b300031cab90d425840018e11c86a56c20060d2b42e50956,0x60644812200900111d000f054⟩
def h244 : Cell 244 := ⟨p244,by decide +kernel⟩
def p245 : Data := ⟨3,0x89f7df7e089f89f7e27df7e089f7e27df89f8a07e27e27df7e28a07e289f7df8a28a37227df8208208e08208208a27df72089f7df7df8a28a07e27df89f7e27e07df89f7e289f7e07df7e2,0x8080818180807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,17,0x221091036015008a034012413405910284180203201820320482182,0x1152cea8640367009a876543210b38044d33a29900d9402629d914c842ca01314ec8a642162,0x1c08800031d0485200223e080a400448400841b002845c⟩
def h245 : Cell 245 := ⟨p245,by decide +kernel⟩
def p246 : Data := ⟨2,0x8607df81f89f8608217df7e089f8217df8a08617a27e17df8228617a285f81f8618627a181f7e08618a17a17e08a279e79e91e8207df8a28617a27df8607e181f81f86082185f7e081f821,0x8080818180807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,14,0x5202100d004815405910284184201201820320482182,0x22699d50c806ce01314ec8a642167,0x319000805c⟩
def h246 : Cell 246 := ⟨p246,by decide +kernel⟩
def p247 : Data := ⟨2,0x8607df7e08608608217df7e08218217df8a08a07e185f7df8228a085f7e17df8a28a27df7df8208208a08208208607e17e08607e082185f7e082181f86085f7e07e08608217e17e081f821,0x8080818180807f7f7f7f80808080817f80808080808080808080817f80808080808080808080817f,22,0x700340112088425012204c8158052026005001403401502302240203201220620502142,0xa8967542301b48054c3b2a19085a402a259d508c06d001530eca8642168,0x3c2906b007000500893a4dc201ea00c0010003008954a6b207aa0060290300014001c0208692da40ea8000194800fa4e00a80000058004e52399435500003290000193801344201128f838296007b000500098a34d2c10ea0001c00030009845a62b70aa00602b040014002c00242b11c8da2a8000195800fa4a6002800038001450a5cb1855000032b0000192801344601128e8070526016e0000000414c8b2391540000cac007d1d0485200224600699080785207600e00000040d48b9123540000ca4007d1f04852002242006991820290011270046c9402251b0123c64⟩
def h247 : Cell 247 := ⟨p247,by decide +kernel⟩
def p248 : Data := ⟨3,0x89f7df85e8218217e27df7a18218217df89f8618218de7df7e28618de82185e8618a281f81f7a18618a281f81f82082382082076086185e7df82281f8208e08207608208617a17df81f822,0x8080818180807f7f7f7f80808080817f80808080808080808080817f80808080808080808080817f,18,0x70034010c0848250122004000804a01502302244201200220e20102342,0x987a6542301b3004c533aa1180da400814c61269dac401134ce8a4603690020431958a76b100454bb2299085a0026a1d950c842d000f30d4a8462163,0x706400447c0e0c8000063606024004474004b15001d864⟩
def h248 : Cell 248 := ⟨p248,by decide +kernel⟩
def p249 : Data := ⟨3,0x8a175d7de8a18a186275d79f86286275d9a38e376081d75d8e68e381d7607de8e38a47de7de79f8e392279f79f8a17607de8a17e186281d79f86285f8a181d7de7e18a186276079f85f862,0x8080818180807f7f7f7f80808080817f80808080808080808080817f80808080808080808080817f,16,0x1c00d0004802100c004805401502302244201201220620502142,0x2269d914c842d001314cea8460368,0x8142a1e4d32d84268802815e0e711ac066800018f800ca3a03d00624185b2948dd000031b078d14c00018f80000c6c00521d00344641c305b000062e0805584c02e323995d000031f000018b801043a0150283c49e200b5cd000031b000018b840a1410e7298216d340000c7c000063600003170027c74013b190089854⟩
def h249 : Cell 249 := ⟨p249,by decide +kernel⟩
def p250 : Data := ⟨2,0x8607df81f8608608217df7e08218217df8a08617e185f7df82286185f7e181f86186281f81f7e08618a17e07e08607e181f8607e082185f7e082181f86085f81f7e08608217e17e081f821,0x8080818180807f7f7f7f80808080817f80808080808080808080817f80808080808080808080817f,16,0x120084030012005001425421502302244201201220620502142,0x22a59d148c06d201350eca8642169,0xc7c00201d00000063e00100e8242100111b001a064⟩
def h250 : Cell 250 := ⟨p250,by decide +kernel⟩
def p251 : Data := ⟨3,0x8a175d89e85f86286275d85f89e8a175d9a382376381d75d8e67638237608a181d8a179f85f79f8e38627e17de86276079f8a17e17de8e37e186279f86281d85f7de8a18a17607de85f862,0x808081817f807f807f7f80808080817f80808080808080808080817f80808080808080808080817f,18,0x7803801a002a011206803100a004a01a00300444201600820a20302242,0x2a259cc95006d401530eca864216a,0x63e00802d8044853623995d0000321000018d800f4006109804b6d23740000c7c000062e001018503c4ae25b084d000031b000018b8040120a10e7498d603340000c84000063600003170029c7c014b1d007bc6402931500b348c⟩
def h251 : Cell 251 := ⟨p251,by decide +kernel⟩
def p252 : Data := ⟨3,0x89f7df89e85f8607e27df7e185f8607df89f8a17a28607df7e27e18627a389f89f8a179f85d7a18618627e17e08617a179f8a17e07df8a27e18627a086185e85f7de8a0820823760820820,0x808081817f807f807f7f80808080817f80808080808080808080817f80808080808080808080817f,18,0x7003050e0068424808901400040d401a00308444201601820220702042,0x2a61d950c842d80130ed46420a96200a9876543210b58018acb13c250568026a1d950c842d40026b2ce5094158,0xc04400446c0c1489004004454003c190021074⟩
def h252 : Cell 252 := ⟨p252,by decide +kernel⟩
def p253 : Data := ⟨2,0x8607df85f85f8218217df82085f8607df8a08617a285f7df8227e18227e186085f8617df81f7e08618617e181f8617a07df8a07e17df8a27e18227df82185f8207df8608607e17df85f821,0x808081817f807f807f7f80808080817f80808080808080808080817f80808080808080808080817f,18,0x68012408282640c402a013008415201a10300444201601820220302242,0x44d33992a00db0026a1d950c842d601314ce64a8036a,0xc641c08b58018284c3d166a00f5060028184c0a15b503d50028119800020e050b52d6807540000c8c006d2100504741c08ae000030010a459d4bd500003230000190801143a005a8d838115800020040ba91763c62000064600368e838113b006000027a8c5491aa000064600368e83811000063a00170d801c0320904400448401bd17010487c⟩
def h253 : Cell 253 := ⟨p253,by decide +kernel⟩
def p254 : Data := ⟨2,0x8607df85f8208218217df82085f8607df8a08617e185f7df8227e18617e186085f8617a081f7e086186182081f8217e17a08617e081f8618208617e082185f8207df8608607e17df820821,0x808081817f807f807f7f80808080817f80808080808080808080817f80808080808080808080817f,16,0x5402240d0062010802824a21a00300444201600820a20302242,0x1152ce64a8036c009a876543210b6000c9c2390352d740021649905e8eba00729034a4ec15b,0x31f0008074003d1b0016854⟩
def h254 : Cell 254 := ⟨p254,by decide +kernel⟩
def p255 : Data := ⟨2,0x89f7e081f85f85f7e181f8608208217e085f8617e186081f7e27a18617e182185e8a17df85f7e08618617e17e08607e17df8617e07e08617e18617e086085f85f7df8607e18217e0820821,0x808081817f807f807f7f80808080817f80808080808080808080817f80808080808080808080817f,19,0xe0040a1c0074019804a01800900280d402900308446200601820220502142,0x62b2c4f49015a,0x4868b60000c941e0883a00006004da8d4319310000323001c47c1e088a8000060055bcb421945000032500001918011c3e005c90802de36112031800032307042a000010008556ed2386c40000c9400711d07043060001800148f2c36a5140000c94000064600470e801723600b79082421001119007a45c⟩
def h255 : Cell 255 := ⟨p255,by decide +kernel⟩
def p256 : Data := ⟨3,0x89f7df85f85f7e27e27df85f85f89f7df89f8627a289f7df7e27a28627e286185e8a17de85e7df8a28627a27df8617a17de8a17a17df8a27a28627df7e289f85f79f89f89f7e279f85f7e2,0x808081817f807f807f7f80808080817f80808080808080808080817f80808080808080808080817f,17,0x21208283a004802100c002815206a10304446200601820220302242,0x22699cc95006d601314eca864216b,0x190800402e01c08800031d04042002242002c8b8241100111f002846c⟩
def h256 : Cell 256 := ⟨p256,by decide +kernel⟩
def p257 : Data := ⟨2,0x86085f82085f82082185f82082085f8618a07a07df7df7df8228207e17e18207a08228208208208208a08208208607df8208618207e07e18208618208217df82082086181f7e1820820861,0x8080817f81808180818080808080817f80808080808080808080817f80808080808080808080817f,22,0x4c42240b4048413408a044821810a06a02500801320961a002540203601020520202242,0x1530eca864216f00a8976541032b700434bd0811a2d8402a61d950c842dc01530eca864216d008967a103245b0004b43d1900a2d8402619e8c84116c00130cf464208b56,0x20724429010c060000000472a589b36200602309012002242080a40044a41214860a40044a4003c25004dc54⟩
def h257 : Cell 257 := ⟨p257,by decide +kernel⟩
def p258 : Data := ⟨4,0x86089f85f85f82082289e82082089e8a29a079e79e79e7de8237e17e17a286079f86385f8207e07a18e17e182086079f85f8638207e07a17e18e182082279e8208208a281e7a28208208a2,0x8080817f81808180818080808080817f80808080808080808080817f80808080808080808080817f,15,0x2a80c404a01200601520961a002544201601020520202242,0x2699e0c95006de01314ec6420a96e008967a103245af004d33c2a1900dbc02629d95040cadc0112cf420a8475e,0x18a80ea197420d29047240000c6c000063202be05d08243491c9000031b000018c80000c5c009b15004cc74⟩
def h258 : Cell 258 := ⟨p258,by decide +kernel⟩
def p259 : Data := ⟨6,0x89f89f89e7e185f7e289f7e189e85f8a2a2271e71e79c7df8a27e17e17a289f71f8a47e185f7a17a192285f7e17e271f7e18a485f85e7a185f9227e186179e85f85f8a47df7227e17e1922,0x8080817f81808180818080808080817f80808080808080808080817f80808080808080808080817f,15,0x824242068014805814c09a1a002544201600820920602042,0x6897a014523b78054c3b2a19085c001a25e805148ebe010d2f4648a216f008697a324510af804b43d2a11885bc010869d64e01ada012d0f4a846215f,0x37b50a9684d2c10e205cb0901a238674a200441d1432c0246a188dd28800018e800c2360a838516425cb1851000031d000018d800fc325bb00101d48c62a51000031d000018d80000c64009b17009a854⟩
def h259 : Cell 259 := ⟨p259,by decide +kernel⟩
theorem part240 : Okay 240 260 := (linkRange 240 250 260 (linkRange 240 245 250 (linkRange 240 242 245 (linkRange 240 241 242 (cell 240 h240) (cell 241 h241)) (linkRange 242 243 245 (cell 242 h242) (linkRange 243 244 245 (cell 243 h243) (cell 244 h244)))) (linkRange 245 247 250 (linkRange 245 246 247 (cell 245 h245) (cell 246 h246)) (linkRange 247 248 250 (cell 247 h247) (linkRange 248 249 250 (cell 248 h248) (cell 249 h249))))) (linkRange 250 255 260 (linkRange 250 252 255 (linkRange 250 251 252 (cell 250 h250) (cell 251 h251)) (linkRange 252 253 255 (cell 252 h252) (linkRange 253 254 255 (cell 253 h253) (cell 254 h254)))) (linkRange 255 257 260 (linkRange 255 256 257 (cell 255 h255) (cell 256 h256)) (linkRange 257 258 260 (cell 257 h257) (linkRange 258 259 260 (cell 258 h258) (cell 259 h259))))))
def p260 : Data := ⟨7,0x91d6e285c8df86176489b8638df8616e2a1a9257a391d89b6a875e7a376486191d8a67de89b72395e9a47617df8e379e7dd9217df7df8e37a186279e86191d89f7de8a28617646df7de8a2,0x808081817f807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,14,0x15202400d00140d401900308544201601820320502142,0x1b0d213cac059400a4191c4e296be00128c54a2f075d,0x319000806c⟩
def h260 : Cell 260 := ⟨p260,by decide +kernel⟩
def p261 : Data := ⟨4,0x8a079e89e8a082282179f8208df86179e9a08a272289c79f8237a27e17e18a089e8a27a081e7a08a28a27a081e8a371f79e8e17e181f8a18208617df82189f8207df8618a172179e85f863,0x808081817f807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,14,0x6800e803100a804a01a00300544201600820b20302242,0x261a9d50c806bc01530eca864217300a9876543210b9004c33d2a19085a002a61d950c842e200d12f48a02476a,0x7300578142ce8b240000c6c000063200003170025c54⟩
def h261 : Cell 261 := ⟨p261,by decide +kernel⟩
def p262 : Data := ⟨4,0x85f81f89f8608217e27a07a189f86081e91e9207a289e7e07a27a18217e289e91e9227a081e7e18218a17e081f8627a079f8a17e081f8a18208617df82189f8207df8618607a279f81f862,0x808081817f807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,15,0x85838012104481a005201a00300544201601820320302242,0x986a7543201af8014052b89cb257c010c29d66058abe0026d4ae508135f,0xe0a419ced66a134b043a80110741c14800ae1ca45315b85500220e800de360e0a404316e6811c8da2a80110741c14800031d000b86c00b719070520b802c481472f715400883a0e0a400018e8005c360e0a400018e80000c6c004b19004705c1c1486288395425cb185500220e83829000063a00170d83829000063a000031b0012c641c14800031d000018d80000c640068170067854⟩
def h262 : Cell 262 := ⟨p262,by decide +kernel⟩
def p263 : Data := ⟨7,0x91d79f91c8df86176479f7638df86179ea1d9626e48dc7df7627e18627a591d95f92371f85a7238a18e47617df8e36e171d9217df7df9227e186279e8618de85f7de8a286172569f7de8a2,0x808081817f807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,15,0x68424802800c80140d401a00308544201601820320702042,0xa9876543210bb00344bd2299085b002a61d950c842ea01530eca8642174009867a543210b48009b4ab9420557c026a1d950c842e2002c72ae415095d,0xc74002017000f454⟩
def h263 : Cell 263 := ⟨p263,by decide +kernel⟩
def p264 : Data := ⟨2,0x89f81f82085f7e17e17e082086086081f89f8a07e185f7e07e18208218218208a08227a081e8208208a08208208617e07a08607e07e086182082181f7e18608207e08608607e17a081f821,0x808081817f807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,21,0x340192098844c1c00d083a0112020005001413201a10300540203601820320302242,0x2699e150048ee80112d4e648a036b00430975a8162b7804d43b2a19085d001a629c0514cad60134cf0a802477200430975a8162af801a3c852c093568026a1d950c842e4008072eb4c5035a,0x18291c0880088a820291e0480088b8020c2002242090a400446400591f002bc74⟩
def h264 : Cell 264 := ⟨p264,by decide +kernel⟩
def p265 : Data := ⟨6,0x89f79f89e8df7e37e279f7e18df8a079ea1e9226a491a7df7a27e18227e389f91f8a475f7dd7a18a192276185d8e36a075d9a07637df9227e18227dd7e291f7e175f8a08e06a375d8dd826,0x808081817f807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,14,0x680124031009815201a10300544201601820320302242,0x134cf0a802477500430a7598162b7804d43b2a19085d402699e150048ee601350eca8642173,0x1add6a0e537080788170e5060adc29a8801006cc057a8124b6903a20000636002e8c82a1741928e650d440000c6c0000632003d0b876c004f518a923440000c6c000063200003170025c54⟩
def h265 : Cell 265 := ⟨p265,by decide +kernel⟩
def p266 : Data := ⟨2,0x8607df82089f8218217df85f8608217df8a08617e189e7df8227e17e182082185f8617e081f81f8618617e081f8a17df7df8607a17e086182082181f8208a08207a08208617a07df85f822,0x808081817f807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,19,0xd004c411208503a015202800c000813202510300542202601020720102342,0x9867a540132b3804c33d2a0091dd0025a1e914048eea012d0f48a02476b009687a450132b2804b53c2299085cc02629d950c842e40130cf4a8026564,0x70646812e02000c00818513674ac40000c9400711b038320022320902400448400f215004747c⟩
def h266 : Cell 266 := ⟨p266,by decide +kernel⟩
def p267 : Data := ⟨4,0x8df81e7e189e7e17e17a085f8a086181e99e8a272289c7a07a28208228227e18a08637a085d85f8a08e17a07df8a272079e9207a27a08a282082281e7e18a085f7a086186172275f89e863,0x808081817f807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,14,0x680224050804813202a10300542202601820320302242,0xa9876543210bb804b43d2299085cc0261a9cc91406d40130cf4a8024772,0xb8605ad34992449000031b000018c8718017248a34cf240000c6c000063200003170025c54⟩
def h267 : Cell 267 := ⟨p267,by decide +kernel⟩
def p268 : Data := ⟨7,0x91f79d7e195d7e37e275f89e91f8a179da1e9236a591b75f7a47e17a47e37e291f8a575f89a85e8e196272179f96469e75ca1e76275f9647e17a47dc7e291f89e75f8a18e16e369f89c864,0x808081817f807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,15,0x890142029009001413206a10304542202601820320302242,0xa9876543210bc004b53c228091dd40225a9cc91406d801314eca8642174,0xc7400201b000f464⟩
def h268 : Cell 268 := ⟨p268,by decide +kernel⟩
def p269 : Data := ⟨2,0x85f7e085f8608217e281f7e185f8207e089f8617e189e81f7e182082182185f8608617e081f7e18608617e081f8617e07df8607a181f86182082181f8208a08207a08208607a17df85f822,0x808081817f807e807f7f80808080817f80808080808080808080817f80808080808080808080817f,19,0xd00424162093049005002500c000815209918300544201601820320102342,0x1314eca864217800698a7540123b3804c53b2a19085dc010c21d66858ade006e109424d2b61,0x38322409001115038322009001115000f08c⟩
def h269 : Cell 269 := ⟨p269,by decide +kernel⟩
def p270 : Data := ⟨6,0x89f81d91e8618617e276086191e86181d99d8207637637607667638208dd92181d8a27df7df7a18238a27df7df8647607df8a27df85e8e07df8a27df8617637df7df8a28618dd7df7df8a2,0x80807f7f82808280818180808080817f80808080808080808080817f80808080808080808080817f,14,0x54029012806804c01900a80584201e00820b20482182,0x261a9d50c842dc00cf3502046a977001739408a526ba803cc532a00995c80019608668d1eea00d134e6420a972,0x184f71d6e924a03881d5ac4f12a4a028801006c607c1b539280a4a20000636002e8c82e06cb79241149440000c6c0000632003d0b8c2618eb7492501440000c6c000063200003170025c54⟩
def h270 : Cell 270 := ⟨p270,by decide +kernel⟩
def p271 : Data := ⟨7,0x91b89d99c8617e36e86a272591d8de89aa1b8de7647257626e47e386199c99c8df8a179e6e17257a38647df85d86476179f8a279f85d92179f8a279f7e37266e179e8a18de95c85d7df864,0x80807f7f82808280818180808080817f80808080808080808080817f80808080808080808080817f,16,0x91028805002400500180d201900a88584201e01820320082382,0x786a9234510bc004c3b51900aa5e40219ea441148ee801530eca864217900798a6540132ba00248b9ad31045d400196086a4d1eea00922e6b4c50165,0x31d000807c003d170016854⟩
def h271 : Cell 271 := ⟨p271,by decide +kernel⟩
def p272 : Data := ⟨4,0x85f81f89f8608607e27a082189f82181e91e8207a27a27e07a282182189f8a082082281e81e7e18218a17e07e08627a081f8a181f81f8a17a08617df8607a281f81f8a182189f7a07df861,0x80807f7f82808280818180808080817f80808080808080808080817f80808080808080808080817f,16,0xe006881d008a010001415401910a80584201e01820320482182,0x134cf0a820657900876a9014523ba804d43b2a19085e4019e2a48d1406ea006e3484d2a117500173a4089526ba804a1382d1c30dc000a51c294e186be00092e54b062d5f,0x82c870a400445c⟩
def h272 : Cell 272 := ⟨p272,by decide +kernel⟩
def p273 : Data := ⟨15,0xb178da8dd8dd99a5e86a29219217a78dab177637636a66a25e88648649de8e47618a88997dc7618e4a2266271f8e47618998a87dc7618e4662a2271f99e6a77dc7dca226a799e71f71f8a8,0x80807f7f82808280818180808080817f80808080808080808080817f80808080808080808080817f,10,0x15402910a80586200e01820320482182,0xa4194e1d06aea00ae3048d26157500968a7103254b88024831ac390d5d400dc6109a542aea012d14e20a86571,0⟩
def h273 : Cell 273 := ⟨p273,by decide +kernel⟩
def p274 : Data := ⟨15,0xa1979e91f91fa5a66879e91f91f6a979ea197e47e46a979e6687e47e4a5a9247df8a789875d7df9249e262275d9247df8988a775d7df9246229e275da5a6a975d75db1d6a9a5a75d75d76c,0x80807f7f82808280818180808080817f80808080808080808080817f80808080808080808080817f,10,0x15406910a84586200e01820320482182,0x1daa61148c06f200cf5128a46217900967a8104523bb0044d33aa1900de402629d950c842f200d314e20a86576,0⟩
def h274 : Cell 274 := ⟨p274,by decide +kernel⟩
def p275 : Data := ⟨6,0x89f7df89f89f89f7e27df89f7e27e27df89f7e27e289f7df7e27e289f7e28a27df8a27df7df7df8a28a27df7df89f7e27df8a27df7e289f7df8a27df89f89f7df7df8a27e27e27df7df8a2,0x80807f7f82808181818180808080817f80808080808080808080817f80808080808080808080817f,30,0x70034016008504222050e0046022410a0540284112064031011805202600d005405402500b00646200e01220620502142,0x112f4ca846217000942a0583671b800421d0ac93b05c001d4e8118a246e000ca5428e730170,0x73558ede924a0388000000000000000007159cee4a02928802006c000000000000000050c1b7634a2980a20000636004e8c80000000000000000380ac76f492501440000c6c0000632005d0b80000000000000000b82076ce521149440000c6c0000632000c160000e0000006000112b5a98403c4000a0001800000020000907364e14d4401007206000000080000028000453934da01d1000033900274d4010500000000000c000009ba743286a200006720000335002e8ac01050000c000000000000ab9327486a200006720000335000000006003b0007000005a894d2c01e200000000015000c0000039482b07a6a200802f000000040014003000002e4288d1e1a880001978013a52000000600080002800003d4125cb01d1000032f0000194801744e000000080628000000005d04a391c351000032f0000194800030018000038580000052cc26e108710000028000008600000021cc5359385100401b800200000000a18000001361446d0e9440000cdc009d310004014000000300000002e6a18c9d28800019b80000cc400ba250030004000014000000029ca12da4c28800019b80000cc4018001c02c0000c0000002629750b0438800004030000140000002610da8adc2880200ec1000000c0000500000009a0b682374a20000676004e999800020000000a0000001504ed29661440000cec0000666005d1682000a0180000000000001536650ce9440000cec0000666000032d0035c8c03963700eccc403d025012908407632f01e00a4079d27021c47c0b303902d34d40b6a2b030f8740efd1b03c68640f37170402c54⟩
def h275 : Cell 275 := ⟨p275,by decide +kernel⟩
def p276 : Data := ⟨2,0x8617e082085f8208618608207df8207e18608207e182082082185f82085f8208218618207df82081f8618207e185f7e08208618207df8608208618208208217df82086182081f7e1820861,0x80817f8080808180808080808080817f80808180808080808080817f80808080808080808080817f,35,0xb405822a21508a484a8245113089442c1580aa052428a12a094849824a11a08b03601920aa054826821028008200880a00211020220082012,0,0x14008c0448002503116089308490623c01221096024c05234091c0895024b8526401360c9e005006268193e109c024e8320000cec002e3900164fc008435002bd0400da3d00414dc0130330056cbc01862b006c47401dc1b0081cc402322d009748c02881f00acc9402de2700c245c03342900d7c84038a1900ed454⟩
def h276 : Cell 276 := ⟨p276,by decide +kernel⟩
def p277 : Data := ⟨2,0x8617e082085f81f8618608207df81f7e18608207e182182082185f82085f8208218618207df82081f8618207e185f7e082086181f7df8608208618218208217df8208617df85f7e17e1862,0x80817f8080808180808080808080817f80808180808080808080817f80808080808080808080817f,23,0x5602a81410950498242116084036015409a02480a423428008200880a02211020220482012,0xc182b94a3558c0120c19ca456ac60106922e540ad57,0x241890004a8520000cac002e210800254290000656001710800b22e006612801ee3602a149000490620000c94002e2100164ac00841d00d04460023811000063a00170c830011c08800031d000b864005929003306c00f72500e04460023411000063600170c800b23a00421582401001129003308c01fa1700ad454⟩
def h277 : Cell 277 := ⟨p277,by decide +kernel⟩
def p278 : Data := ⟨3,0x8a27a185f8207e18a286185f7607de7a189f7e182085f8617e289e82085f8617e28a182079f7df85e8628207e181d8208208238208208208208e08207df86179f8208a185e7df7e1820862,0x82808081817f7e807f7f80808080817f80808180808080808080817f80808080808080808080817f,22,0x43414809404482020c905481600a802a013002020a28008b00880a00a10020a20182212,0x1530eac264817b00a9875613240bd0054c3b2a19085ec02a61d950c842f400824f0ac127559004127856093aac000a13c32849d560021064d59ca82c601048e34720ad57,0x31d00906438320841001125000f08c006729002109c⟩
def h278 : Cell 278 := ⟨p278,by decide +kernel⟩
def p279 : Data := ⟨3,0x8a279f86189e7e18a285f8617de7de7a18a17df7a285f7df86285e7e189e8617e18a285f79f8617de8a285f7a289f79f8618a17e179e8a17df86285f7df86279e7e18a185e7de7e285f862,0x7e8080817f7f8082818180808080817f80808180808080808080817f80808080808080808080817f,20,0x12a09142a814809304102020c9020809421428008b00880a00a11020220582012,0xf314a8046c37a001280539746ab2003cb0811c52a560005028e61949ef400284f0ca147358,0x15800006498422b38d4d00003210083000002d685da5200e6800019280441001121002808c02208240c80089081c01001125001645c008415007346c⟩
def h279 : Cell 279 := ⟨p279,by decide +kernel⟩
theorem part260 : Okay 260 280 := (linkRange 260 270 280 (linkRange 260 265 270 (linkRange 260 262 265 (linkRange 260 261 262 (cell 260 h260) (cell 261 h261)) (linkRange 262 263 265 (cell 262 h262) (linkRange 263 264 265 (cell 263 h263) (cell 264 h264)))) (linkRange 265 267 270 (linkRange 265 266 267 (cell 265 h265) (cell 266 h266)) (linkRange 267 268 270 (cell 267 h267) (linkRange 268 269 270 (cell 268 h268) (cell 269 h269))))) (linkRange 270 275 280 (linkRange 270 272 275 (linkRange 270 271 272 (cell 270 h270) (cell 271 h271)) (linkRange 272 273 275 (cell 272 h272) (linkRange 273 274 275 (cell 273 h273) (cell 274 h274)))) (linkRange 275 277 280 (linkRange 275 276 277 (cell 275 h275) (cell 276 h276)) (linkRange 277 278 280 (cell 277 h277) (linkRange 278 279 280 (cell 278 h278) (cell 279 h279))))))
def p280 : Data := ⟨2,0x8617e082085f8208618608207df81e7e18608207e182082082185f82085f8208218618207df82081f8618207e185f7e08208618207df8608208618208208217df82086181e81f7e1820861,0x80817f8080808180808180808080817f80808180808080808080817f80808080808080808080817f,22,0x48a2250ac055025412608404101920a9020808423428008b00880a02a11020220582012,0x14f12ac246817c00a9875613240be004bb0819452a564029e259508c42f801530eca864217c0097540328a61ac80209cc2b0513d6401049e15828e6b20083126ac14e555,0x104102208900448021c0100112b000f0a40067170024854⟩
def h280 : Cell 280 := ⟨p280,by decide +kernel⟩
def p281 : Data := ⟨2,0x8617e081f82082186186081f7a081f7e186082182081f82082185f82085f8208218618207df7df85f8628207e081e8208208228208208208208a08208208217df82086185f7df7e0820862,0x80817f8080808180808180808080817f80808180808080808080817f80808080808080808080817f,23,0x9604341540a80514282121089032415202a013002024a28008b00884a00a10020a20182212,0x213041d2c8bdc80009920e85d66e4004d080742eb36800a9876543210be803d44b08192a5f001411cea184a6f401350eca864217c00428063a7159b2000a049d43293de8024520d94289ec8009040d46e2b363,0x120c960a4004484120c920641c0028000200130c649ac1588019094120c80088c85401001123003948404209206400019285019000a000007b00910c456832620064290a0320000ca4002e1b0606200224e00811181c19001119005d45401a02b00b28b4⟩
def h281 : Cell 281 := ⟨p281,by decide +kernel⟩
def p282 : Data := ⟨3,0x8a279f7df89e8638a285f7df7de8607a18a18617a27dd7df86289f7e185d7df8628a27e179d7df85f8a27e17a089f79f7df8a186379e8a18618627dd8617e179e85f8a38e075d7608dd8e6,0x8280807f7f7f807e818180808080817f80808180808080808080817f80808080808080808080817f,20,0x10b054029012608c0414208058022809425028008b00884a00a11020220182012,0x3cc500b11a2dec0096040e51daad000a08e730c2557a,0xc6400000a00121890ce54367340000c5c0060000075ac9823b410ba00006460000317002487c012125000015000302285c0e39ccd0000321000018f80124460700400445c00da15008c874⟩
def h282 : Cell 282 := ⟨p282,by decide +kernel⟩
def p283 : Data := ⟨4,0x8627e081f85f8218a48a081e79e81e7e28608217e181f82082289e82089e8208228a282079e7de85e8a37e17a185e7e081f8638217de8608218e181f82082279e8208a285e7de7a185f8a3,0x80817f8080808180808180808080817f80808180808080808080817f80808080808080808080817f,16,0xaa05240b0045012806825228008b00884a00a11020220182212,0x10c5609c25aae40004a30728ed57200798a6103254be004bc532a11885f001ea258408d52f401350eca864217a,0x242141dae88f10424800018e80000c5c00000c74120200698f5016c4b240000c7c000063600003150027c7400bc17003d864⟩
def h283 : Cell 283 := ⟨p283,by decide +kernel⟩
def p284 : Data := ⟨2,0x8617df82085f82186185f8207df81f7e18618207e181f7df86285f7e185e8208218618207df82081f8618207e185f7df8208618217df86182086181f8208217df82086185f7de7e185f862,0x80817f8080808180808180808080817f80808180808080808080817f80808080808080808080817f,21,0x2450a8049824211a0840410192058020809425428008b00884a00a11020220582012,0x3d44822918b5f4004d1a09c2966e400f51208a462d7b0012508396a47b9004bb0819452a568026a1d950c842fa01350eca864217b,0x193800403200220890c400445c003c2704862501900111f008821c01001117000f0a4009215004148c⟩
def h284 : Cell 284 := ⟨p284,by decide +kernel⟩
def p285 : Data := ⟨2,0x85f7e081f8618227e17e08217e18207df86082185f82082082185f82085f8208218618207df7e185f8627df7df85f86081f8618208617e081f8618208208217df8208618a081f7df820861,0x8081818080807f7f807e80808080817f80808180808080808080817f80808080808080808080817f,20,0x1800a00300149094831414a05802a010404201600d00884a01a10420420382212,0x1e2454ca9902cc00f0a806552c359,0x3c1120088000321000b87c1e0886000000c0329d485a13c5002c0f83c11000063e00170b83c110c04000080a73910b625620000642003a8f83c11000063e00170b801d03200e68a834191c0c800031d000b86c1a0ce00000040831ad482593c5002c0d83419000063600170c83419c000040800a379106b2562000063a003a8d83419000063600170c801d02e00e68a81049001127009ac94⟩
def h285 : Cell 285 := ⟨p285,by decide +kernel⟩
def p286 : Data := ⟨4,0x85e7e081f8618237a47a08227a281e7de8608218df82182082289e82089e8208228a282079e7e285e8a37df79f85e8e081f86181f8627e081f86181f82082279e8208a28de85e79f7df8a3,0x8081818080807f7f807e80808080817f80808180808080808080817f80808080808080808080817f,16,0x14001600a804902280a404a01600d00884a01a10420c20382212,0x12f0a2654c09670097a86543210be004018a94d33a5dc02a61d950c842fe01530eca864217e,0x6a318c55368e1240000c5c000062a0000062a00c003629d485a13c9000031d000018d8d300016af4218847240000c7c000063a000031b0027c54013b17005d464⟩
def h286 : Cell 286 := ⟨p286,by decide +kernel⟩
def p287 : Data := ⟨3,0x89e7a185f8227e37a27df7e182186079f89f7e18de86085f7e289e82186085f7e28a18217a07e185e86281f7e08208e082082081d8a17a185f8227e07e186179f81f8a08e0820820760820,0x82808081817f7e807f7f80808080817f80808180808080808080817f80808080808080808080817f,17,0x3000e006800b002a004000410a01610d00880a01a10420c20382212,0x2a61d584c9030001530eca8642180004130256798ab3004d3c2b091a05f80269e19508c42fc00826f2ad054159,0x120c87004004454⟩
def h287 : Cell 287 := ⟨p287,by decide +kernel⟩
def p288 : Data := ⟨2,0x85f7e081f8218227e17e08218218207df86082189f82082082185f82085f8208218618207df7e185f86281f7df8208a082082081e8617e081f8218208208217df8208618a081f7df7a0861,0x8081818080807f7f807e80808080817f80808180808080808080817f80808080808080808080817f,19,0xc004b0180062815008202a010802014a01610d00884a01a10420c20382212,0x2a61d950c8430401530eca8642181009a786542310c000381231d4ac0ddc0269e19508c42fe00292e6cb041561,0xf06700002a0010dc649ac158801507c023480089282419001119048321c01001117000f06c⟩
def h288 : Cell 288 := ⟨p288,by decide +kernel⟩
def p289 : Data := ⟨3,0x89e79f86391e7e17a27e17e07e285f79f8a17dd7e28627e186285d7a189e85f7e18a389f79f8e075d8e68dd76091f7de8a389f79f7a28a17dd7e285f7e186279d7a18a185f89e7e07df862,0x7e8080817f7f8082818180808080817f80808180808080808080817f80808080808080808080817f,18,0x7803001400914212054024010401401601280881a01211020620682092,0xa039cd32945e801081a4e95c62fc0004d28eb46316a,0x114400447c00140b601842d2690e1340000c7c000063200450e814040180a36ed29007340000c84000062e006002d033c9185a40dd0000319000018b80600056121908ace35340000c84000063200003170029c7c014b1d007bc6c02b01500be08c⟩
def h289 : Cell 289 := ⟨p289,by decide +kernel⟩
def p290 : Data := ⟨2,0x85f7df82189f8217e17e182182181f7df86181f8218217e186285e7a185e8208218618207df8617de86281f7e08a081e8208208207e186181f82181f8208217df82086185f85e7e081f862,0x80818180807f7e80807f80808080817f80808180808080808080817f80808080808080808080817f,20,0x1800a004a82450c004a4134050020802005401601280885a01211020620682092,0x25ea1950c842fa0152f0c2064a98300a9876543210c18023104d1c0badcc0050d9e0a5682e600c528146eb0368,0x200c800060385041a0c93582b1002c1084019000064200170d8045900111f003d894044190000170a00b09c45683262005823088320000c8c002e1d028c200223e007b1382431001119004f85c⟩
def h290 : Cell 290 := ⟨p290,by decide +kernel⟩
def p291 : Data := ⟨3,0x89e7a17e191e8617a27df8627e27df79f89f85f7e27e285f7e285f89f89f7e18618a17a179e8627df8627df7df91f7e279f89f89f7a289f85f7e27df85f7e279f89f8a285f89f79f7df8a2,0x828080817f7f807e817f80808080817f80808180808080808080817f80808080808080808080817f,18,0x6002260e004240a8045014008413001611280881a03211020620282092,0x2269d8408d53000130f4c2064a97e,0x80001380b00ce54367340000c8c22345b0000646000031b001486400d91f00200c8000321000018f800963600340c81c1900111d002c05c⟩
def h291 : Cell 291 := ⟨p291,by decide +kernel⟩
def p292 : Data := ⟨2,0x85f7e07e189f8217e17e086182181f7df86085f82182182082185f82085f7e18618a07a17de8617df82281f7e08a08207a08208207e186085f82181f8208217df82086185f85f7a081f862,0x80818180807f7e80807f80808080817f80808180808080808080817f80808080808080808080817f,18,0x6001800a482680a804501080201b001611288881a03211020620282092,0x89a71652304c1004d43b2a190860c01d0d44a25a82ee00048d47230af7e,0xe0c890a400445c⟩
def h292 : Cell 292 := ⟨p292,by decide +kernel⟩
def p293 : Data := ⟨2,0x91e7a28a089e7a07a181f7e18218607a085f7e07e286189f7e289f85f81f89f7e28a185f79f82181f86181f7e08a07e18608607df7a189f7df8218607a186079f7e18a182085f7e07e0861,0x82808081817f807e7f7f80808080817f80808180808080808080817f80808080808080808080817f,15,0xf004281c0022805001201a01280881a01211820220282292,0x3cd432a11885e8025ea1950c842fc008432b4d060f6a,0xc6400201b000f45c⟩
def h293 : Cell 293 := ⟨p293,by decide +kernel⟩
def p294 : Data := ⟨3,0x89e7a18618a07e17a27df7e286085f79f89f7df7a386285f7e289f86085f85f7e28a286079f8627df8a285d79f8a17a18618a07de8208e081d8208207e186179e7e08a185f89f7df7a0862,0x82808081817f807e7f7f80808080817f80808180808080808080817f80808080808080808080817f,17,0x300140085028a026009001001209a09280881a01211820220282292,0x798a6542310c0002920c9c3503df80051e0d968826c2008e70344ad215c,0x40221c21001117000f074⟩
def h294 : Cell 294 := ⟨p294,by decide +kernel⟩
def p295 : Data := ⟨3,0x89e7a385f8a07e17a27e07e186085f79f89d7e17a38628e07668dd8dd81d85f7e38a186079f7e185d8627e07e18a17a385f8a07de8208dd8208208207e186079f7e08a185f89d7e17a0862,0x82808081817f807e7f7f80808080817f80808180808080808080817f80808080808080808080817f,16,0x1800a0042c125022001001201a01300881a01211820220382212,0x79a86542310bd80310a49c2b855f8000a15a4e91c6d0002492ceb06156a,0x63a070c400445c⟩
def h295 : Cell 295 := ⟨p295,by decide +kernel⟩
def p296 : Data := ⟨3,0x82382082081d8208e082082082081d82089f85f85e85f8207e285f7a185f8208618a17df7de8207df8628617a282085e7e18a27e17607a17e18a27e48208617de7df8a181d7df7a2864862,0x7f8180808080807f808180808080817f80808180808080808080817f80808080808080808080817f,16,0x1000400182084013008422424801504981a02210c20120582012,0x564c811a1ead2012ce850620b56b009386045a217bd8040a984a313d5ac019e1008c656ad201092246f40cb7b,0x4022000018c824010011150012c6c⟩
def h296 : Cell 296 := ⟨p296,by decide +kernel⟩
def p297 : Data := ⟨3,0x81d8208208208e076082382082082082089f85f85e85f8237e285f7a179f8208618a17df7de8207df8628617a282085e7e18a27e18207a17e18a27e18e085e7de7df8a18207df7a2861862,0x7f7f808180808080818080808080817f80808180808080808080817f80808080808080808080817f,17,0x31810004001a0048015004804c0c109504985a00210420920582112,0x482c1935238e000209e50068d5b0000b02c48152e760,0x3092044100111d000f084⟩
def h297 : Cell 297 := ⟨p297,by decide +kernel⟩
def p298 : Data := ⟨3,0x8a27a185f7607e18a286185f7607de7a189f7e18e085f8617e289e76085f8617e28a176079f7df85e8628e07e175d8dd7639a38208208208208e08207df86179f8208a185e7df7e1820862,0x82808081817f7d807f7f80808080817f80808180808080808080817f80808080808080808080817f,19,0x8a029012808b04242020a5015008820a28008900980a00a10020920182212,0x940132687a5bd803388194aa545ec00654dc118aa2d4000d0682f254b6a,0xc7402a60000010549380f6d740000c9400006460120c80089181819001125001648401011d004785c⟩
def h298 : Cell 298 := ⟨p298,by decide +kernel⟩
def p299 : Data := ⟨2,0x8617e081f7e082186186081f7e081f7e186082186081f82082185f7e085f8208218617e07df7df85f8628a07e07df85f7e28a27e08208208208a08208208217df7e086185f7df7e0820862,0x80817f8080808080808180808080817f80808180808080808080817f80808080808080808080817f,20,0x1050540290141094048422c10a052808824a28008900984a00a10020920182212,0x6082417a395b58048a9b8231545b0011820ca5c696fc01280264d0f4b7a,0x160cb8010004002489e53582b10000327001d45c160cbe58000280491c352680f501a800058049600d23c355002c13860c000020052f169580b540000c9c00752515800001c00a463292c0ea800019380000c94009223008145c02302105832f96000000010c4748b23540000c94007517048320022460606400449c00f61900fe87c⟩
def h299 : Cell 299 := ⟨p299,by decide +kernel⟩
theorem part280 : Okay 280 300 := (linkRange 280 290 300 (linkRange 280 285 290 (linkRange 280 282 285 (linkRange 280 281 282 (cell 280 h280) (cell 281 h281)) (linkRange 282 283 285 (cell 282 h282) (linkRange 283 284 285 (cell 283 h283) (cell 284 h284)))) (linkRange 285 287 290 (linkRange 285 286 287 (cell 285 h285) (cell 286 h286)) (linkRange 287 288 290 (cell 287 h287) (linkRange 288 289 290 (cell 288 h288) (cell 289 h289))))) (linkRange 290 295 300 (linkRange 290 292 295 (linkRange 290 291 292 (cell 290 h290) (cell 291 h291)) (linkRange 292 293 295 (cell 292 h292) (linkRange 293 294 295 (cell 293 h293) (cell 294 h294)))) (linkRange 295 297 300 (linkRange 295 296 297 (cell 295 h295) (cell 296 h296)) (linkRange 297 298 300 (cell 297 h297) (linkRange 298 299 300 (cell 298 h298) (cell 299 h299))))))
def p300 : Data := ⟨3,0x8a27a185f7de7e18a286185f7de7de7a189f7e186285f8617e289e79f85f8617e28a179f79f7df85e8628a17e17df85e7a28a47e179e89f7e192285f7df86179f7e18a185e7df7e185f862,0x82808081817f7f7e7f7f80808080817f80808180808080808080817f80808080808080808080817f,18,0x2521260850410202028012808829228008908980a00a11020120182212,0x915370462a8b580304120bc9d2dac019c40ca95262f60128024750ecb7b,0x191800403e0006050013b40caa59cd000031900810300062c1da94e66800019081819001119002608c0000018f80040320904400448400681d006845c⟩
def h300 : Cell 300 := ⟨p300,by decide +kernel⟩
def p301 : Data := ⟨2,0x85f86082085f81f7e18608207e181f8618608207df81f82082185f7e085f8208218617e07df82081f8618607e185f7df7e18a17e27e17e08208618218208217df7e08617df7df7e18a1862,0x807f818080808180807f80808080817f80808180808080808080817f80808080808080808080817f,20,0x1910c004422160a084a024210a054008819008418908980a00a11020520182012,0x9864032a571b480300b9942a4d5ec0055cc811a6a2d200e72c08b04357b,0x63a00100c8080020001a2e06192500b4d69d400b04210004000032c0c060249699d2a801608400831f08002000020c160b241188e755400b042100040001908005c3e00658e8400100003bc000729086451aaa005821080020000c84002e1f0303200223a007b0b8062a32100040001d80300e4822e8552a801608420008000321000b85c200090004000602ca01dd0bb310000327001d4840c0c80088b801963a0700400447c01db1b0149c8c⟩
def h301 : Cell 301 := ⟨p301,by decide +kernel⟩
def p302 : Data := ⟨3,0x8a281f85f85e85f8a28df85f79e85c8238208208208207df82285f7a185f8618218a17df7de7df81f8628617a285e81e7e18a27e179e8217e18a27e18618217de7df8a17dc81f7a2861862,0x8280837f817f7e7e817c80808080817f80808180808080808080817f80808080808080808080817f,18,0x6022410a80468210104024008405408008b00984a00a11020320582012,0x97610328a54af003ac50b12049e1402a61d950c8430a00c8702b24f41710073260458a19bd803b00cc511a2d7402a61d950c843080042cb0e873417d0070453268a91bd0009a434a85395a8009586280e5d2f600e122d148a6558,0x441082087004004454003c210019c8c⟩
def h302 : Cell 302 := ⟨p302,by decide +kernel⟩
def p303 : Data := ⟨3,0x8a27a185f85e85f8a286185f79e85c7a189f7e17e27e18617e289e7df89e8617e28a17df7de7df85e8628617a285e7df7e18a27e179e89f7e18a27e18617e27de7df8a17dc85e7a2861862,0x82808081817f7f7e817d80808080817f80808180808080808080817f80808080808080808080817f,18,0x44a1580840410150041015008423428008b00980a02a11020320582012,0xa4012395678c3004b388192a4557801cd462509a830601530eca8642186000648327a591bf0041482b0d1a3df801085e158e42abc00824f0ac14735c,0x110420822401001115000f064⟩
def h303 : Cell 303 := ⟨p303,by decide +kernel⟩
def p304 : Data := ⟨2,0x8617e081f82082186186081f7a081f7e186082182081f82082185f7e085f8208218617e07df7df85f8628607e081e81f7e18627e18208208208a08208208217df7e086185f7df7e0860862,0x80817f8080808180808180808080817f80808180808080808080817f80808080808080808080817f,20,0xa805042421180890424090028011002824a28008b00984a00a10020b20182212,0x10a018e9c656e8000508c752ae37400286403a9571b4802bc98a045135d801ea25840c9530c00af26281144d6c009a876543210c3000cb9a8245135b001e4c56289902c40042cb0e875217d,0x19280000193818190011190012c540085210028874⟩
def h304 : Cell 304 := ⟨p304,by decide +kernel⟩
def p305 : Data := ⟨7,0x8a47a185d85e8619288e289a6dc89b7a389f7e37e27df8627e491b75f91d8627e492275f75d75a8db8a88a36e285b7dd76292676479c89f7e39a27df8627e475b75f92485b7dd76291f924,0x7e80807f7f8381827f8180808080817f80808180808080808080817f80808080808080808080817f,14,0x29212a054009425228008b00984a00a11020320182212,0x1530eca864218700798a6103254c30039a8c52134860c0084e51e1942b0801350eca8642184,0x319000805c⟩
def h305 : Cell 305 := ⟨p305,by decide +kernel⟩
def p306 : Data := ⟨7,0x8a47a185f85e7e19288e289e6dc79b7a389f7e17e285f8627e491c75f8dd8627e492375f71d7de85c8e48e176385b7dd76392672479c89f7e19a285f7de86371d72192385b7dd76391f8e4,0x82808081817f7f7e7f7f80808080817f80808180808080808080817f80808080808080808080817f,15,0x4a4150025011002829228008b08980a00a11020320182212,0x2454dc118aa2ea000508c734ae37400940123a5678c3003c8a9c502315b0019c40ca95262fa00c8702b44f2171,0xc7400201b000f454⟩
def h306 : Cell 306 := ⟨p306,by decide +kernel⟩
def p307 : Data := ⟨3,0x8a27a17df85e8618a28617df79e85e7a189f8617e27df8617e285e7df89f7df8618a27a179e7df85e8a28617a185e7df7a18a27e279e89f8618a27df8617e279e7df8a285e7df7a189f8a2,0x828080817f7f7f7e817f80808080817f80808180808080808080817f80808080808080808080817f,19,0x89424c11a084041020202801100842b028008b08980a02a11020320182012,0x48a9b8231545d0026a1d950c8430e00f2a271480c56b00428063971a5ba00324102d49b8dac012959e24048f0a01350eca8642185,0xc7c0820890a4903200223e07004004494006715002486c⟩
def h307 : Cell 307 := ⟨p307,by decide +kernel⟩
def p308 : Data := ⟨2,0x85f7e07df8218227e17e086189f8207df8607e182182082082185f7e085f7e17e18a285f7df7e185f8a285f7df82281f8618607df85f8607df8218208208217df7e08618a081f7df7e0861,0x807f7f807f808181808280808080817f80808180808080808080817f80808080808080808080817f,16,0x1800a00300048020802404a00a00b00984a00a10820b20382212,0x157938a0426c0000cb9a8254135b00091820ea545f000040d092b462f6c,0x31b000003190000031d0000031d000805c005a1b0025054⟩
def h308 : Cell 308 := ⟨p308,by decide +kernel⟩
def p309 : Data := ⟨7,0x89c7a175f8627e572875e9a295c89d79d89f7217e586285e7e489c7618df766722a2589d79c7e285c9648df7618657dd8a392171f89c96175f8627de7e286379d71f92195d89f7217de862,0x82808081817f7f7e7f7f80808080817f80808180808080808080817f80808080808080808080817f,14,0x740280092801409200a00b08980a00a11820320382212,0x79153a80462b6004bb425291885b0000854ea1d1a6d80040d094b262f6c,0x31b0008054⟩
def h309 : Cell 309 := ⟨p309,by decide +kernel⟩
def p310 : Data := ⟨3,0x89e7a17df7e27e37a27df86191e86079f89f7a186186085f7e285e7a18607e17a18a289f7e07e185e8a289f7e07e485e8a289f7dd89e8617df7e27e07e18617df7df8a08e0820820760820,0x82808081817f7d807f7f80808080817f80808180808080808080817f80808080808080808080817f,17,0x2801110700140089024000420a20a00b00980a00a10820b20382212,0x97684a52310b58001892a3cc35600000854e61d1aad8001124a8f46c37a,0x63e00100d82419001117001a064⟩
def h310 : Cell 310 := ⟨p310,by decide +kernel⟩
def p311 : Data := ⟨3,0x8a289f7df7e07df8a27df7e27e07df89f89f7df8a07e27df7e289f7e089f7df7e28a27e07df7e27df8a27e07df7df89f7df8a37e28208208208e08207df7e27df7e08a27df89f7df8a08a2,0x8280807f7f8181807f8180808080817f80808180808080808080817f80808080808080808080817f,21,0x228112888843021210504a012c058015006838021611088981a01210020520282092,0x21c54c9902a70000c128650af4380,0x1306400019380000c64004b1d068020000c6c100c8008948000018c818190011290012c7400be15005008c015d17005e87c⟩
def h311 : Cell 311 := ⟨p311,by decide +kernel⟩
def p312 : Data := ⟨7,0x89c7a186195e86172875e7a576479e79d89f7df8a27e685e7e491d7df91d85e7e49247df75d8657dd9247df75d95d89f7df8a27df7a489f7df8a27df85e7e475d7df92485e99d75d7df924,0x82808081817f7f7e817d80808080817f80808180808080808080817f80808080808080808080817f,15,0xa000b004901500a403401601280981a03211020720682092,0xa9876543210c4803cd432a1908618009180e45d6a30401530eca8642188,0xc5c00000c5c0020150016864⟩
def h312 : Cell 312 := ⟨p312,by decide +kernel⟩
def p313 : Data := ⟨7,0x89e79f86195e8617a26e17e68a27df79b8a17df8a27e67e18648dc6a18dc85f7e39247df75d8667dc9247df75d96289a7df8a27df7a28a17df8a27df85f7e375d7df92485f99c75d7df924,0x8283807f817f7e7e817c80808080817f80808180808080808080817f80808080808080808080817f,16,0x1800a000a0041014806805401601280985a01211020720682092,0x8715326409ac0802c398a054935d8008596a10e5c2fa0026c8e152a518800536084a9127c4002348151ab8c5d4001a50a8c615eea00d24814630af69,0x18b80000031d0000031d0008064005a17001dc54⟩
def h313 : Cell 313 := ⟨p313,by decide +kernel⟩
def p314 : Data := ⟨3,0x89e7a18618de85f7a27df7e28227e179f89f7df8227e485f7e289f81f89e85f7e28a281f7de8627df8a281f7de8e082082082081d7a289f7df8227e185f7e27df81f8a17e191e79e761862,0x82808081817f7f7e817d80808080817f80808180808080808080817f80808080808080808080817f,17,0x3000e004241b0041010802013401611280981a03211020720682092,0x1530eca864218b00a9876543210c500481231d3ac0de00269e1840c9531000412c946eb0367,0x48021c19001115000f074⟩
def h314 : Cell 314 := ⟨p314,by decide +kernel⟩
def p315 : Data := ⟨3,0x89e7a17e18de8617a27df8628227df79f89f85f8227e285f7e285f81f89f7e18618a176179e8627df86281f7df8e08207608208207a289f85f8227df85f7e279f81f8a285f89f79f81f8a2,0x828080817f7f7f7e817f80808080817f80808180808080808080817f80808080808080808080817f,18,0x6001c00a484a013402201080201b001611288981a03211020720282092,0x9a786103254c58029b0424d093e20008190e96065f040040c947302af80,0x24290e0c8606400446c003c150019c74⟩
def h315 : Cell 315 := ⟨p315,by decide +kernel⟩
def p316 : Data := ⟨3,0x8a289f7df7607df8a27df7e28207df89f89f7df8207e27df7e289f82089f7df7e28a28207df7e27df8a28207df7608208208238208208208208e08207df7e27df8208a27df89f7df8208a2,0x8280807f7f8181807f8180808080817f80808180808080808080817f80808080808080808080817f,18,0x44422110905242520d804d002038021611288981a01210020720282092,0x871532640a9c0804d3c308192a6240145e0ea5009b0001350eca864218900429063a8157b3800ac39d48213600000a518e9d462ce01248c14702eb66,0x1c19160080089080849100c8606400446c003c150019c5c⟩
def h316 : Cell 316 := ⟨p316,by decide +kernel⟩
def p317 : Data := ⟨3,0x8a27a385f7de7df8a286085f7de7df7a189d7e18628618e07668dd75d81d8617e38a179f79e7df85d8628a17e27df85d7a28a47e279e89d7e19228617df86079f7e18a27df85d7a28a18a2,0x82808081817f7f7e7f7f80808080817f80808180808080808080817f80808080808080808080817f,17,0x1580928448214104014008829228009308981a00211020320182212,0x2544dd018a2ace00b22c4810f475e,0x582600c103b529ccd000031d000018c81819001117002c46c⟩
def h317 : Cell 317 := ⟨p317,by decide +kernel⟩
def p318 : Data := ⟨3,0x8a079f85f85e8df8207608208208e079d8a17e18a27647e086285f7a181f8607e18a17df81e7e085f86286176286089e7e18a27617a08a17e18a27618e376081d75d99d7e091f7a2861762,0x8283807f817f7e7e817c80808080817f80808180808080808080817f80808080808080808080817f,15,0x6a0200048010806815401612082984a01211020520682092,0x22591cc84296ce0130c20654ea95e,0x10e4004474⟩
def h318 : Cell 318 := ⟨p318,by decide +kernel⟩
def p319 : Data := ⟨2,0x86085f81f85f86082186085f7e085f8618a185e79f81f7e08618217e17e08218608617e07df7df7a18628217a185f79f7e08a18217e07e18218617e086181f7de81f8a181f7e07e1860861,0x80818082817f7d807f7f80808080817f80808180808080808080817f80808080808080808080817f,17,0x2160c48240110068031004815202612002146200211020520202252,0x20c41e909a570801284e2b074c17300924173a5806b500109ca53c2836100021cd0698a56d400d0f342046a985,0x317000722421001115000f074⟩
def h319 : Cell 319 := ⟨p319,by decide +kernel⟩
theorem part300 : Okay 300 320 := (linkRange 300 310 320 (linkRange 300 305 310 (linkRange 300 302 305 (linkRange 300 301 302 (cell 300 h300) (cell 301 h301)) (linkRange 302 303 305 (cell 302 h302) (linkRange 303 304 305 (cell 303 h303) (cell 304 h304)))) (linkRange 305 307 310 (linkRange 305 306 307 (cell 305 h305) (cell 306 h306)) (linkRange 307 308 310 (cell 307 h307) (linkRange 308 309 310 (cell 308 h308) (cell 309 h309))))) (linkRange 310 315 320 (linkRange 310 312 315 (linkRange 310 311 312 (cell 310 h310) (cell 311 h311)) (linkRange 312 313 315 (cell 312 h312) (linkRange 313 314 315 (cell 313 h313) (cell 314 h314)))) (linkRange 315 317 320 (linkRange 315 316 317 (cell 315 h315) (cell 316 h316)) (linkRange 317 318 320 (cell 317 h317) (linkRange 318 319 320 (cell 318 h318) (cell 319 h319))))))
def p320 : Data := ⟨2,0x86085f82082085f82186085f81f85f8618a185f79f81e7e08618208207e182186086181f7df81f7e08618217e18207a082082282081f7e07e18a17e186181f7df81f8a07df7a17e1821822,0x80818082817f7e7f7f7f80808080817f80808180808080808080817f80808080808080808080817f,19,0x8a414c0a504502040c405a012002012c06a12006142202210820920602052,0x1a5ea0408d530e00c802652b14f86004758291a360c200321b8ac14d05c80200668c951daf4012aec344810785,0x3032083900111d000f07c⟩
def h320 : Cell 320 := ⟨p320,by decide +kernel⟩
def p321 : Data := ⟨2,0x85f86082085f8207e281f8207e185f8608a18207df7df81f8618208207e18208208228207a08208208a082082085f7e08208618207e17e08208618208217df7a082086181f7e1820820861,0x8080817f80808180818080808080817f80808180808080808080817f80808080808080808080817f,22,0x6c02240b404a42120a9052822811208602100801340961a002140203211020520602052,0x73805a16249bf80123c09cad305b80105e09681a4ec200c802650b52f860069785a13240be0039c02d0b124df8010861d68e41abc008250eb40c7359,0x48520029101484024004464003c170019c74⟩
def h321 : Cell 321 := ⟨p321,by decide +kernel⟩
def p322 : Data := ⟨4,0x85f86085f85f8607e385e7e17e185e8618e285f75f7de81e8a28208207a285f86086385f7607e17e08e17e17e085f76085f8638607e17e07e18e17e08617de75f85f8e281e7a28208208a2,0x7f8082807f8180817f8180808080817f80808180808080808080817f80808080808080808080817f,14,0x2c010901200601540961a002144201211020520602052,0x861532a4097bf8039c02c8b1255fc020c15c98652ae200e86c2b3405172009018a325476bd80092839cd3245c802158c501e4aae2012cf14a864217b,0x4a86580d33a41949000031b000018c90f8160348ad265240000c6c000063200003170025c54⟩
def h322 : Cell 322 := ⟨p322,by decide +kernel⟩
def p323 : Data := ⟨2,0x85f82085f8208607e27df7e182185f81f85f82082182181f7e182089f82185f8208618207e07e18208618207e08208228208207a082185f82082181f8618207df7a086081f86182081f821,0x81808280817f7d807f7f80808080817f80808180808080808080817f80808080808080808080817f,20,0x1c008603501a0094838818002200900200cc0560028c244201210220e206020d2,0x2504dca1681b10010824c74b20f890003125487a96c000498a3942d035fc010861965c28edc0024d0946e12b60,0x906440321809001117000f064⟩
def h323 : Cell 323 := ⟨p323,by decide +kernel⟩
def p324 : Data := ⟨7,0x91d7df89f76489f7647df89f91d89f7df89b8e299f7227df6e27227e68e28a28dca2389b69c7df8a28e27df72276499f89f91d6df91d7e66df76489f8a272369c6e2a237df8a27227df8e2,0x80818280817f807d7f7f80808080817f80808180808080808080817f80808080808080808080817f,14,0x430105070030814c06a10484506200610c20920602092,0x6789401235ac10032d38c1a04961001428a06518df0e0108b2742c4e187,0x3170008054⟩
def h324 : Cell 324 := ⟨p324,by decide +kernel⟩
def p325 : Data := ⟨2,0x86085f81f82082182185f82085f8208618a081f7df81f7df8228217e181f8208208228207a07e07e18a182081f8217df82086182081f7e18208618208208207a08208228607df81f8208a1,0x8080817f80808180808180808080817f80808180808080808080817f80808080808080808080817f,20,0x9202a413009404482140d2049010000814a09a1a002584201610820920282212,0x18dc1520a6871000f0d34a86421890098651327a04b3804128bb21d4860c0261da950c8430c0130ed4a864217c,0x1484024004454⟩
def h325 : Cell 325 := ⟨p325,by decide +kernel⟩
def p326 : Data := ⟨7,0x91d7e291c7df95d7647db76399f7a47df89c7e18a276689b72889e72399b91d7e29237df79d72385e8e48616e37e689c7e18a275f7df8a37e18a275f95e76679b75da1e76499b7637df7a4,0x81808280817f7e7f7f7f80808080817f80808180808080808080817f80808080808080808080817f,14,0x340124014809415401a10280584201611820320682092,0x6874923a501bc003a009932cc56180180d249e9606f0006902e4cb21586,0x315000805c⟩
def h326 : Cell 326 := ⟨p326,by decide +kernel⟩
def p327 : Data := ⟨2,0x8607df81f89f86182181f85f8208607e085f8218217e17df7e27e282181f82181f8618207e07df8628627a179f8a082081e8208207e08618218217df8617e07de81f8a186085f81f81f861,0x80818280817f7d807f7f80808080817f80808180808080808080817f80808080808080808080817f,20,0x140070033014907403801540a200900200d202600288586200611020720282292,0x80163a47295c3000ab39d2414862000a4591c0ea16de00852c346e0b15e,0x30322421001117000f08c⟩
def h327 : Cell 327 := ⟨p327,by decide +kernel⟩
def p328 : Data := ⟨2,0x85f7e082089f8607e285f85f7a18207e185e8208217e281f7a17e18a086082181f8618207e081f8218618207e089e82282082081e7e18608208217e08607e17df81f8a08208a08207a0820,0x80818280817f7d807f7f80808080817f80808180808080808080817f80808080808080808080817f,19,0xd0038019805102680d2060004000415402610280586200611020720682092,0x8413726590ac400422c930d1b861c00854c1922a5eea0042a60c9152f6b006984732105aba0032d38c12049e14004a141e5928f0e002690f40c4b372,0xd0840044841c00a800000d021584c61bb310000325001c474122c80088c81c19001117003c86c⟩
def h328 : Cell 328 := ⟨p328,by decide +kernel⟩
def p329 : Data := ⟨2,0x85f82086082085f7e27df7df89f82281f85f8218217e181f7e182182185f85f8208628207df81f8618a17a17df82282081e82082081f8618218217df8607e17df81f8a07e285f7df81f822,0x81808280817f7e7f7f7f80808080817f80808180808080808080817f80808080808080808080817f,16,0x600288130026012802015406910284586200611820320482192,0x3b544aa118862c0180d249e1686f00128b04e146c386,0x808400446c⟩
def h329 : Cell 329 := ⟨p329,by decide +kernel⟩
def p330 : Data := ⟨2,0x85f82085f8208607e27df7e189f82081f85f8208217e281f7e182082186085f8208618207e07e18208618207e082282082082081e81f8618208217e08607e17df81f8a08208a08207a0820,0x81808280817f7e7f7f7f80808080817f80808180808080808080817f80808080808080808080817f,19,0xd002c01250920300144026004000415409a18280584201611820320682092,0x768a9542310c5804209b932c8562400d24098695e304008630eb340c56e,0xe0c88004004454⟩
def h330 : Cell 330 := ⟨p330,by decide +kernel⟩
def p331 : Data := ⟨7,0x89f7df89f89f8df7e475d7dd7e48a47dd91d7e499d6e47dd7647e47e489d89f7df8a689f71f7dd9249a47dd6dd89f99f89f89f71f7e47647dd7e489d8e26e271b722a227e491d7dd7dd8a4,0x81808280817f807d7f7f80808080817f80808180808080808080817f80808080808080808080817f,16,0x1c00d0042820508c029005402502482586200611420520482192,0x15a72649380c40009d2403ca9362001e61a840c9530600924142cb06f83,0x18a8000018e8000003170008074003d15001dc64⟩
def h331 : Cell 331 := ⟨p331,by decide +kernel⟩
def p332 : Data := ⟨2,0x89f85f85f7e08207e17e082086086085f85e8208607e27e07a17e182286086081f8618207e07e08218618207e07e18608208607e082082282082081e8217e17df7e08a08208a082081e820,0x80818280817f807d7f7f80808080817f80808180808080808080817f80808080808080808080817f,18,0x6802180c002880c001a002000414c02a12482586200610c20920682092,0x4a09d132c03e20004e5281e149b1001262944cb00f7f,0xe0886004004454⟩
def h332 : Cell 332 := ⟨p332,by decide +kernel⟩
def p333 : Data := ⟨2,0x8607df81f8608228217e085f8208607df89f7e27e27e07e07e18218608208217e08618207e07df8a18627e07de8607e181f8608208208a082082081e8217e07df8208628a082081e81e8a0,0x80818082817f7f7e817d80808080817f80808180808080808080817f80808080808080808080817f,19,0x90038018908c0380150022002000415202610b00686200e11220620382212,0x967a8543210c5000abd1b241486200259ea150c8431000522e9406d0b6f,0x2008e000000852439c95b02b1002a1082451001119008a200224a07004004454⟩
def h333 : Cell 333 := ⟨p333,by decide +kernel⟩
def p334 : Data := ⟨3,0x89f7df81f89f8227e27df81f7e28227df89f8227e281f7df7e282289f81f8208208238207607df8a28e27df81c89f7e281f89f81f7e289f81f7e281f8208207608208238a27df81c7df8e2,0x8080818180807f7f807e80808080817f80808180808080808080817f80808080808080808080817f,16,0x10a0460112045010000815206510b04686200e11220620182312,0x43b4d2a11886280259e2950c843140130ed4a8642181,0x1484024004454⟩
def h334 : Cell 334 := ⟨p334,by decide +kernel⟩
def p335 : Data := ⟨2,0x86085f82082085f82185f82085f8208618a08207df7df7df8228207e17e18208208227a08208208208a08207a08217df7a08618a081f7e18208618208607df81e8a08617e07e1820820861,0x8080817f808081808180808080807f817f808180808080808080817f80808080808080808080817f,20,0x124050815409a04482180d405a010004014c0991a002144221240820960402162,0x2258d441e892e80130c2864f40b740020735196a84ba000138a1c354add001492065e8c1afa0092a064d430f7d,0x2032002246040642032000018d814090011210012c9400761d0028464⟩
def h335 : Cell 335 := ⟨p335,by decide +kernel⟩
def p336 : Data := ⟨2,0x85f7e086086085f7e281f7df89f7e27e089f7df8217e281f7e18217e189f85f7e08627e085f81f7e18a17e181f86281f7df89f7e081f8618217e181f85f7e28607e085f7e289f7df81f7e2,0x8080818180817d807f7f808080807f817f808180808080808080817f80808080808080808080817f,14,0x1c00920340068154059102841842212418203604821a2,0x259e1508428f160128f02c4a1478b,0x31b0008054⟩
def h336 : Cell 336 := ⟨p336,by decide +kernel⟩
def p337 : Data := ⟨3,0x89f7df82281f89f7e27df81f82289f7df89f81f8227e27df7e281f8df7e282082082376082089f7df8e281f7df8208237608208207e289f81f8227df8a27df81f81f89f7df8a281f81f7e2,0x8080818180807f7f7e80808080807f817f808180808080808080817f80808080808080808080817f,16,0xc803081240460100020134066102846422226412206606020e2,0xa9876543210c60044b3ad1882162c014e241ca859316008ad24e1470389,0xc1484064004454⟩
def h337 : Cell 337 := ⟨p337,by decide +kernel⟩
def p338 : Data := ⟨2,0x82279e8228208208a08208a081e81e7a08607df8618227a08217df8228618227df8a27df7df8a07df8a27df7df8208607df86182081e8627df8618208208217df82086181e8a17df820861,0x7f817f7f7f818081808180808080817f81808180808080808080817f80808080808080808080817f,18,0x5082411000610282100068009403402a01480983a02251c20160682092,0x7159238046ac5000942385329ce2801e494698e012f200b20c74e8431740059271a64038ba00143a0d01cb2de4012180e895c66e80090e4340ac7374,0x414428b2008c200223e011e400003230000031d000806c005a1f002146400cd17003e054⟩
def h338 : Cell 338 := ⟨p338,by decide +kernel⟩
def p339 : Data := ⟨2,0x81e8208a08208207a082082282082082086085f85f82082082185f82085f8a086189e7df7df8227df7a27e17e18208607df8618208207e07e18618208208217df82086182081f7e1820861,0x7f7f808081818080808080808080817f81808180808080808080817f80808080808080808080817f,20,0x10d08002541000490160054029013006804a0d009484985a01250420960082292,0x60893241a75c500413c8b2d182604025820c9285d702012eca95064216d,0x82485104004484⟩
def h339 : Cell 339 := ⟨p339,by decide +kernel⟩
theorem part320 : Okay 320 340 := (linkRange 320 330 340 (linkRange 320 325 330 (linkRange 320 322 325 (linkRange 320 321 322 (cell 320 h320) (cell 321 h321)) (linkRange 322 323 325 (cell 322 h322) (linkRange 323 324 325 (cell 323 h323) (cell 324 h324)))) (linkRange 325 327 330 (linkRange 325 326 327 (cell 325 h325) (cell 326 h326)) (linkRange 327 328 330 (cell 327 h327) (linkRange 328 329 330 (cell 328 h328) (cell 329 h329))))) (linkRange 330 335 340 (linkRange 330 332 335 (linkRange 330 331 332 (cell 330 h330) (cell 331 h331)) (linkRange 332 333 335 (cell 332 h332) (linkRange 333 334 335 (cell 333 h333) (cell 334 h334)))) (linkRange 335 337 340 (linkRange 335 336 337 (cell 335 h335) (cell 336 h336)) (linkRange 337 338 340 (cell 337 h337) (linkRange 338 339 340 (cell 338 h338) (cell 339 h339))))))
def p340 : Data := ⟨6,0x8a279f91f76185d8a291f79f76185d7a48a18a175f7dd7df86285f8de86091e8a18a175f7dd7df85f8628217a375d7637609a38238617de7e18e27e08617e17de81f8a375d7607638e08e6,0x827e807f7e7f8181818180808080817f81808180808080808080817f80808080808080808080817f,12,0x140048004c0860a802a84a00a50220c60682012,0x124dc558a02af200f2c0546a831760079431a05628bb00241a8bb14855e4016180a8dd066ec00b086340ec5376,0⟩
def h340 : Cell 340 := ⟨p340,by decide +kernel⟩
def p341 : Data := ⟨4,0x237df85f85d85e85f7e37e17dd8617a17df7e385f86176285f86186385f7df79f75f7df86386186276385d85f8638df89f85d8617e18e37e27e186175f85f7e389f85e7a27a28a28a47a286185f75f7df7a385f7df763861862863,0x808080817f8080808081808080808080817f8080808080808080808080817f8080808080808080808080817f,11,0x2a81340863a002048202203020420e02042,0,0⟩
def h341 : Cell 341 := ⟨p341,by decide +kernel⟩
def p342 : Data := ⟨4,0x2385e89e85d7df89e8637a279f7e176279e7a48207a27a28208a282481e79e7a071e7a08248a28a272485f79e8a38e185e89d7e27a28e38617a27e179e8a18638de89f7627a28618e37a28a282071e79e7a481e7a07248a28a2824,0x808080817f8080808081808080808080817f8080808080808080808080817f8080808080808080808080817f,12,0x5502981340963a002048203201021420e02042,0,0⟩
def h342 : Cell 342 := ⟨p342,by decide +kernel⟩
def p343 : Data := ⟨4,0x237df85f85d89e8617e37e17dd8627a185f7e385f8617a285d86186385f7de79f7df7df8638617a276185d85f8638de89f7dd8617e18e37a27df8a279e79e7a482289e7a27a28a282479e86185f75f7e27a38e185d7e17df89e8e3,0x808080817f8080818081808080808080817f8080808080808080808080817f8080808080808080808080817f,15,0x14448a432113102a01300863a002148202203020520202042,0,0xc6c002019000f45c⟩
def h343 : Cell 343 := ⟨p343,by decide +kernel⟩
def p344 : Data := ⟨4,0x237a189e89d85f7df7a47a081c8a27a28a17a389e89f7e185d8a08a482079e79e79e81e8248227a27a289c8a082489e89e79d89f7a28a37e18618627de79e7e386185f7a17a28a18637df7e285e79e8617e38df89d7a27a185f8e3,0x808080817f8080818081808080808080817f8080808080808080808080817f8080808080808080808080817f,14,0x6420aa03502a41300863a002148202203020520202442,0,0x319000805c⟩
def h344 : Cell 344 := ⟨p344,by decide +kernel⟩
def p345 : Data := ⟨6,0x247a089e89c89e8207a482279c8a27a08208238dd8208208dd8a28e77de79e71d75e79d7e78a272476389c81e8a491e8a081c8a07a29247a28208a281e71e7a48a081e7a07248a28a48208208dd7608208238e081d7638208208e3,0x808080817f8080818081808080808080817f8080808080808080808080817f8080808080808080808080817f,14,0x15409a02502a41320863a002148202203020520202642,0,0x38057109c62ab41a00006360000319001e85c⟩
def h345 : Cell 345 := ⟨p345,by decide +kernel⟩
def p346 : Data := ⟨6,0x2479c8a289c89e8207a48a271c8a27a081c8a785b7a47a28dd8a286785e79e71d76271b86791e7a276389c79e92491e8a081c8a479e9247a28208a279e79e7a48a081e7a27228a28a48208208dd7608208238e081d7638208208e3,0x808080817f8080818081808080808080817f8080808080808080808080817f8080808080808080808080817f,15,0x4a415209a02d02a81320863a002148202203020520a02242,0,0x1600dc42718aad06800018d80000c64007e1d0026c5c⟩
def h346 : Cell 346 := ⟨p346,by decide +kernel⟩
def p347 : Data := ⟨4,0x237df85f89d85e8a17e37e17de86179e85f7e385f7a186289d86186385e7df79e7df7df8638a17627a189e79e8a489e82089d8617e18a37e279f86185f75e7e38a27de7a27a28228a481e89e89e7a07a28248a185d7e189f7de8a3,0x808080817f8080818081808080808080817f8080808080808080808080817f8080808080808080808080817f,11,0x2a01320923a002148203203020120202242,0,0⟩
def h347 : Cell 347 := ⟨p347,by decide +kernel⟩
def p348 : Data := ⟨4,0x237a189e85d89f85f7a47a081e8a079e8a17a389e7df8a18dd8a08a481e7a079e79e81e8248a27227a285e7de8a38de85f85d89f7a28e37a17e18a08a071e7a48a279f7a17a28618a385f85e8de79f7e286385f89d7a286179f863,0x808080817f8080818081808080808080817f8080808080808080808080817f8080808080808080808080817f,13,0x22205102a41320923a002148203203020120202642,0,0xc5c⟩
def h348 : Cell 348 := ⟨p348,by decide +kernel⟩
def p349 : Data := ⟨6,0x2381d8e08dd81d8208247a279e82271e89d7a77de6e38a591c8e27e789f75e6dc7a079e8a49207227a28de6df9278dc7de89d8237608e382382082289e71c82492279d7256e27e392789e81e91c79e8228a48a089c7a28a079e8a4,0x808080817f8080818081808080808080817f8080808080808080808080817f8080808080808080808080817f,12,0x9482a81320923a002148203203020120a02242,0,0⟩
def h349 : Cell 349 := ⟨p349,by decide +kernel⟩
def p350 : Data := ⟨4,0x2489e91c81c89e89e8a37e471e7a37617de7e38207a27e185f92482871c72072071c72072892472472481e79c92491e89e89c7a27249247a27a28a37e071e7a38617de7617248a28637e18a186071e7a17e385e7df7248a27e1863,0x808080817f8080818081808080808080817f8080808080808080808080817f8080808080808080808080817f,14,0x2500a902502981320963a002148203201021520a02242,0,0xb82f0076c9524e40000c5c10c2607498a53b7a00006360000317001e864⟩
def h350 : Cell 350 := ⟨p350,by decide +kernel⟩
def p351 : Data := ⟨12,0x2479e92091c89e89e7a78646988a56df85e86791a6227e195b92493081871c61c62069a82cb206a66a6918618b30a1c91c91c8a2720a247a27a28a57dc69c7a79617de6e16269229677e189f95c69c7a17e795e85b6269227e1967,0x808080817f8080818081808080808080817f8080808080808080808080817f8080808080808080808080817f,12,0x2d02a81320963a002148203203020520a02242,0,0⟩
def h351 : Cell 351 := ⟨p351,by decide +kernel⟩
def p352 : Data := ⟨6,0x2481e89e89c82089e82376382082376081e7677de72276389e8a37e789e79d75e71e81e8a48a28207248a071e8a492081e89c8227a29248207a282375d8208238e08207637608208e38208a089e71e7a082489e81e7248a28208a4,0x808080817f8080818081808080808080817f8080808080808080808080817f8080808080808080808080817f,15,0x14242500aa04482981340963a002148203201021520e02042,0,0x3158709c6b42a1a000063250281bc14e3258099000031d1e400ac0f28516186800018e80000c6c007e19003e45c⟩
def h352 : Cell 352 := ⟨p352,by decide +kernel⟩
def p353 : Data := ⟨6,0x2472289e89c82089e7276e189e92375e8a26e785c79e76391c8a186789e79d75e71e89c8a48a282072489e79e8a492081e89c91e7a29248207a282375d8208238e08207637608208e382089e91e71e7a082489e89c7248a28208a4,0x808080817f8080818081808080808080817f8080808080808080808080817f8080808080808080808080817f,14,0x2120a604482a81340963a002148203203020520e02042,0,0xa270e138d6854340000c64a3057829c64b013200006360000319001e85c⟩
def h353 : Cell 353 := ⟨p353,by decide +kernel⟩
def p354 : Data := ⟨4,0x237df7df85e89f89e7e37df7e17a27de89f7e37df76289f8a27df7e37e189e8de89f7df7e38627a389e86176186389e85e79e7a28a28a47228208a289e79e7247a081f7df8e38627a379e89e89e89e8207a481e8a289e7a081e824,0x808080818180807e807f7f8080808080817f8080808080808080808080817f8080808080808080808080817f,11,0x2a80d20182028818c201203820320882282,0,0⟩
def h354 : Cell 354 := ⟨p354,by decide +kernel⟩
def p355 : Data := ⟨6,0x2779e85d8a289d8dc7a479e82272282089e7a47a07228a082285e7a776289c8dd89d8207638208238e08a272282491e8207a27228a09247a081e8a289c81e7a482079d8208e38208237608e081d8e082076381c8a28a079e7a0824,0x808080818180807e807f7f8080808080817f8080808080808080808080817f8080808080808080808080817f,15,0x1d00780216093022805201920280184201203820320882382,0,0xc6c002019000f45c⟩
def h355 : Cell 355 := ⟨p355,by decide +kernel⟩
def p356 : Data := ⟨6,0x2789b7dc79e95c91d8a471e7a27247a281b7277e27a47e27a37de7e77a289b91c8dc7a27a48a27a48a07a27a28a491c89e81e7248a29247227a09647db79c7277a275c7a29248a27a472092279c89e7a272481d8238e0820760823,0x808080818180807e807f7f8080808080817f8080808080808080808080817f8080808080808080808080817f,14,0xe80216055026805201920280184205203820320882382,0,0x3020ba7c9186543200006360000317001e864⟩
def h356 : Cell 356 := ⟨p356,by decide +kernel⟩
def p357 : Data := ⟨6,0x247a079e81e91e91e7a77617a36e179b9207637607638e08e07a17677a385b91b91e7a07a48247a491e8237638238dd81d81e6e38648e76e485e9218db79d6e77a179e7a09248247a479e91b8db91d8617a779e92091e81e79e7a4,0x808080818180807e807f7f8080808080817f8080808080808080808080817f8080808080808080808080817f,11,0x2a80d20192028818c201203820320882382,0,0⟩
def h357 : Cell 357 := ⟨p357,by decide +kernel⟩
def p358 : Data := ⟨4,0x237df7df85d89f89f7e37df7dd8627e27df7e37df86189f7a37df7e37e185e8de8df7df7e38617a389f85d8618638de85e85d8618618e37a17a18a289e79e7a47a079f7df8e38617a379f8a279e89e7a07a479f7e38df86179f7a3,0x808080818180807e807f7f8080808080817f8080808080808080808080817f8080808080808080808080817f,11,0x2a813404930284188202203820320c82182,0,0⟩
def h358 : Cell 358 := ⟨p358,by decide +kernel⟩
def p359 : Data := ⟨4,0x2385e79e7df91e8df86379e7a17647a185e7a48207a28207a279e82482289c91e89e7a08248a272489e7e17a28a38dc89f7df7628a28e37227df92481c71c72872081e7a09248a272479e8e179e89f7e07a37df86289e7df81e7e3,0x808080818180807e807f7f8080808080817f8080808080808080808080817f8080808080808080808080817f,13,0x12205502680d20592028c184205203820320882382,0,0xc5c⟩
def h359 : Cell 359 := ⟨p359,by decide +kernel⟩
theorem part340 : Okay 340 360 := (linkRange 340 350 360 (linkRange 340 345 350 (linkRange 340 342 345 (linkRange 340 341 342 (cell 340 h340) (cell 341 h341)) (linkRange 342 343 345 (cell 342 h342) (linkRange 343 344 345 (cell 343 h343) (cell 344 h344)))) (linkRange 345 347 350 (linkRange 345 346 347 (cell 345 h345) (cell 346 h346)) (linkRange 347 348 350 (cell 347 h347) (linkRange 348 349 350 (cell 348 h348) (cell 349 h349))))) (linkRange 350 355 360 (linkRange 350 352 355 (linkRange 350 351 352 (cell 350 h350) (cell 351 h351)) (linkRange 352 353 355 (cell 352 h352) (linkRange 353 354 355 (cell 353 h353) (cell 354 h354)))) (linkRange 355 357 360 (linkRange 355 356 357 (cell 355 h355) (cell 356 h356)) (linkRange 357 358 360 (cell 357 h357) (linkRange 358 359 360 (cell 358 h358) (cell 359 h359))))))
def p360 : Data := ⟨4,0x2489e71c81c8a28a28a37dc71e7a386385e7e38207a27e17e171c82892491c82071c72092892481c72081e7a492491e79e79c7a292492479e79e8a37dc81e7a385f86286181c79e86385f8a37e071e79f86386286172079e85f863,0x808080818180807f7f7f7f8080808080817f8080808080808080808080817f8080808080808080808080817f,16,0x3c01d00250122015009403401502302248203201221620502542,0x17530eca864218d,0x3808130624c59d2bd000031d1c0400981326296cde800018f800002b0f876d4924e40000c5c000015873cb692a472000063e0000317002087401011b0060064⟩
def h360 : Cell 360 := ⟨p360,by decide +kernel⟩
def p361 : Data := ⟨6,0x247a079e89c8a08a07a481e79c8a282282082375d76082382379e76786589c8e275e79d86796289d72389c76596791e75e75c8a08a29247a07a08a281c89e7a481e8208238dd76082381d8a282271e79e82482082376376081d823,0x808080818180807f7f7f7f8080808080817f8080808080808080808080817f8080808080808080808080817f,14,0x44822100284a803441502302248203203220620d02142,0x2ea61d950c8431c15730eca864218d,0x31b0008064⟩
def h361 : Cell 361 := ⟨p361,by decide +kernel⟩
def p362 : Data := ⟨4,0x237de82089e85f85f7e389c7227a17e18de8a471c82089e8a281c72892091c92072071c9287248247208a282072481e7a279e7a09248247a279e86189c81e7a385f85f7de9247a286375f8618a072279f76385f8e272079e85f863,0x80808081817f807f807f7f8080808080817f8080808080808080808080817f8080808080808080808080817f,13,0x78004481a804a01a0031044c201602820a20b02242,0x17530eca864218f,0x16c2892064f1d9e800018c80000c5c⟩
def h362 : Cell 362 := ⟨p362,by decide +kernel⟩
def p363 : Data := ⟨4,0x237a179e85f89e7e37a47a08227a08227a17a379e7e189e8617a07a482289c92279e81e8247a28247a28627e27a385e7a175f7a18a28637a27df8a089c81e7a481e89e81e9247a282479e7e28627a17de7a37e37a17a275f89e7e3,0x80808081817f807f807f7f8080808080817f8080808080808080808080817f8080808080808080808080817f,14,0x60a12401082a40d401a2030844c201603820220702442,0x2ea61d950c8432015370eca864218f,0x31b0008064⟩
def h363 : Cell 363 := ⟨p363,by decide +kernel⟩
def p364 : Data := ⟨6,0x2382075d8dd82082382479e7a47227a28207a479e7a289e8a075e7a786195c92275d79e8676e58a47238e47a16e77dc7a275d7229657e77a279d82289c89c7a489e82079e9247a28a47208228a272279e72482382076375d820823,0x80808081817f807f807f7f8080808080817f8080808080808080808080817f8080808080808080808080817f,13,0x8901484940d441a0030844c201601821220702442,0x15730eca8642190,0xc5c⟩
def h364 : Cell 364 := ⟨p364,by decide +kernel⟩
def p365 : Data := ⟨2,0x2182085f85f8208208218217e08217e082082185f82082085f8618637df7df7df7df7df7e37e17e17e186081f7e186082081f8207e186182082082181f7e08218608207e07e182086182082085f7e082082186081f7e1820820861,0x808080817f8180818081808080808080817f8080808080808080808080817f8080808080808080808080817f,19,0x11284c416805502a414c09a03502941320963a002548203601021520202642,0,0x350d40028940d401c000272c8c1a116848801509400782303507000009c2b3068a145220054251c0000024b2cc285a11488000192800e24600819081e87a00143a07a001200e030a0744d8964400a83a003c0d81e8004838040a81b6512591002a0e80012e0010a206d89744440000c7400711b0040c640f401800c416601f728ad36800002041e4c15b28ad04801508400c21d01800c0416241f72d28b6800020041ce415b2d2884801508c09500060bc28047d3a1da007000c0ba2306845912a00542301c000302ca8c1a24514a8000191800e24200a68e80452363000188042c83da6e516d000040801bc82da365109002a12920a00c0196501a68f43b400e01801564608ad1225400a84a3800060015d1848b422950000325001c484014d1d2540180030ae034e851f683001c0016040d29ae48a8015094c0007000851036b4a922a000064a00389181a840800002162859d4b389002a12900200000498a15366ce240000c94007123204000000b1142a59ecc4800019280000c8c008e21006ac7403121b015546408981f02a3c5c⟩
def h365 : Cell 365 := ⟨p365,by decide +kernel⟩
def p366 : Data := ⟨2,0x2181f86085f8208208218217e08217e081f82281f7e182085f86182381f7df7df7e07df8228207e17e18607df82186082081f8217e086182082082181f7e08218608207e07e182086182082085f7e082082186081f7e1820820861,0x808080817f8180818081808080808080817f8080808080808080808080817f8080808080808080808080817f,18,0x2d012105502a414a09a02502981320963a002548203601021520a02242,0,0x1c030ac83da6e516d00018030ac03d265c92900280d8a001812d6501a68f43b4000040f9746122d08a5400a0462d80004b614069a3d0e90480000e212833d9d4210028118a000012d6501868f42140000c8c006d21005046c02151d03d0f400287c0f400242005cc1689b2d08801407c00741b03d000830017905b46ca21200501f0004c0025601ed31a896800018f800da36007d8c81e804840038a81b651259100280c8c000a207300fb94569b40000e211260ad945682400a04638005006591822b448950000323001b46401411f018c020145c2772d0ab6800400c26141e8ad31848014084063000051708cba42952000064200368c8b2001816c1048fa635b40e0004178074d122a85400a04660000280b98449255b150000323001b4845900000b608247c31a0a00006460000321002286401e51f00d006c05291d01c505c⟩
def h366 : Cell 366 := ⟨p366,by decide +kernel⟩
def p367 : Data := ⟨2,0x217df86185f8208207e286079f8617e081f86281e7e182085f86082385f7df7df7e179e86385f7e17e185f7df86186082081f8617df86182082082181f7e08218608207e07e182086182082085f7e082082186081f7e1820820861,0x808080817f8180818081808080808080817f8080808080808080808080817f8080808080808080808080817f,17,0x22409082a414c0a504d02a81320963a002548203603020520a02242,0,0xf43d000a1d03d00009315807a2c6b422004c1d001c06c0f4001e024540db2892c88013074007080951036c4ba222000063a00348d801e62e07a0072002b00f698d44b400982e03028418b84ee5a156d0004818c283d15a630900260f80c0a0062e11974852a40000c7c006917004d47460500837109dc2ab4da00900315807a2c6b412004c211814000dc4232ca69148000190800d22e2c800059643239e8d6d0380005d11e340caa15002610980000630a0f25496c540000c8400691f0700001811ca9626cda800019080000c7c008617007547403241b013f464⟩
def h367 : Cell 367 := ⟨p367,by decide +kernel⟩
def p368 : Data := ⟨8,0x237df89f89e89e7a27e37e27e279e8a279f7e389f7a289e89e8a28ac89c71c71c71f7df8a37a27a27a28a279c7a492082081e7a272292482082089e89c7a082492081e89e7228209248207a289c7a082082492279e722820820924,0x808080817f8180818081808080808080817f8080808080808080808080817f8080808080808080808080817f,15,0x2a814a09904b02a414c09a3a00254c201602820920602442,0,0x3d0f40028740f401ce4601689b2d08801107400681b03d0703981056ca2b42200441d1c00e61405b12ca88800018e800c23600718c81e839844882b65a511100220e8e06112a02d85496440000c7400611b1cc0216404a9b12c8800018e80000c6c007e19005ec5c⟩
def h368 : Cell 368 := ⟨p368,by decide +kernel⟩
def p369 : Data := ⟨10,0x2871a82291c89e89e7278db6a376485f99a8e76dc76399f86481b6ef8259569655a269c8287247a27a29237657278dc7e169c7639648e76a17dc8a499679c6a889e89e85f9627e18a375e89f8657a17de76389e9a45a269c89e8a8,0x80808081817f807e807f7f8080808080817f8080808080808080808080817f8080808080808080808080817f,11,0x1a804a01a0031054c201602820b20b02242,0x5b44bd228091e442ea61d950c843221530cf6a864218d,0⟩
def h369 : Cell 369 := ⟨p369,by decide +kernel⟩
def p370 : Data := ⟨2,0x2281f81f82085f7e182181f7e17e182085f8217e082086086081f7e382185e86179f7e08227e17e18208218217e185f8207e07e08618617e081f86185e7df7e281f85f82086182082181f7e086182081f8218218607a07df85f822,0x80808081817f807e807f7f8080808080817f8080808080808080808080817f8080808080808080808080817f,16,0x3a011881d00a9015026404a01a20300544205602820b20302642,0x2ae61d950c8432214d12f68a02478f,0x40b9cb2da66d16d0002e38d945324983500240f800002e70cb497924a40000c7c0065192143001ae4b4c691f68142c01aa0b0c651d4801207c00080371c56ba4922a000063e00328e90b20058d608f43a7a40b00056d408f23868400903e284800620933c559a1000031f00194748500006b92c31a470a000063e000031d002086c01c51900c205c⟩
def h370 : Cell 370 := ⟨p370,by decide +kernel⟩
def p371 : Data := ⟨2,0x2279f82182085f7e17a385f7a17e086181f8617df82086086081f7e382185e8617a179f8227e18207e18218217e185f8207e07e08618617e081f86085e81f7e281f85f86086082082181f7e18617e081f8218218207a17df85f822,0x80808081817f807e807f7f8080808080817f8080808080808080808080817f8080808080808080808080817f,15,0x1d0013206201502a404a01a2030054c201602820b20302642,0x14d12f68a024791,0x70183965b4cda2da070c51b28a649306a00441d00021d458d2af2494800018e800c2364028635c9698d23ed00285b541618ca3a900220e8e02084d8131674ad40000c7400611b00c021c715ae9248a800018e80000c6c007e19006d45c⟩
def h371 : Cell 371 := ⟨p371,by decide +kernel⟩
def p372 : Data := ⟨6,0x2789b7dc89e95c7648a471e7a47247a089b7277e27247e28de7de7e77a489b92371c7a27a47a27a48228a47247a489e7a071e7248a28a472281e9647db79e72779d89c7a29247a27a481c7608e382081d82382489e72271e89c824,0x80808081817f807e807f7f8080808080817f8080808080808080808080817f8080808080808080808080817f,15,0x149034202100282640d401a20308544205603820320702442,0x5d4c3b2a19086481aa25ed14c8432015370eca8642191,0xb4000c51786e922940000c7400000c7400201b0026c64⟩
def h372 : Cell 372 := ⟨p372,by decide +kernel⟩
def p373 : Data := ⟨12,0x276a171e85f99e6e96ac6a08266a08266a16a771e6e599e863720730728914a2851e81e7247a28247a68666e87a795a7a15df6a59229676a27dd9a099481a6ac81a99e81ea247a282479a6e68687a17da7a77696a35265dd99a76f,0x80808081817f807e807f7f8080808080817f8080808080808080808080817f8080808080808080808080817f,12,0x9202a40d401a2030854c201603820320702442,0x1aa25ed14c8432414d16f28a024791,0⟩
def h373 : Cell 373 := ⟨p373,by decide +kernel⟩
def p374 : Data := ⟨12,0x277df75b99a8627a57e76dd7e66a57a285f6e775f6a695e8a175d76f7669979a65db7df7676a68627a59a66a66ac81a82069a6a69a682c6a081a86595785a6a789e7e279e9a28208a471e7a28a67a081e7248a58615e569a7de8a7,0x80808081817f807e807f7f8080808080817f8080808080808080808080817f8080808080808080808080817f,13,0x2900c84940d441a0030854c201601821320702442,0x35c4bd2299086482ae61d950c843241530cf6a864218e,0xc5c⟩
def h374 : Cell 374 := ⟨p374,by decide +kernel⟩
def p375 : Data := ⟨2,0x227df82085f8207e17e28207df8617e081f8217e08208608608207e37e185e8617a07e07e182082182185f82182185f8207df8608608617e081f82185e81f7e281f8607e086182082181f7e086182081f8218218207a17df85f822,0x80808081817f807e807f7f8080808080817f8080808080808080808080817f8080808080808080808080817f,16,0x3a0104844802500d02a413202a3030054a202603820320302642,0,0x1cc38b2da66d16d0000dabe145324983500240f900a0580d37a6e943b400a0560d1586e922a400903e180051063dc8c32295000031f001946c01291921408032e58f4691f68140802ea18f0651d4801207c00050381c7b6a4922a000063e00328e91720040cb942e9a7a41500040cb722e9868400903e404801032dd0ba6185000031f00194748900002b561a3c470a000063e000031d002086c01c51900c205c⟩
def h375 : Cell 375 := ⟨p375,by decide +kernel⟩
def p376 : Data := ⟨6,0x276dc7e28dd7e27256e789f71d8e57227dc8a479e82091e91e7df7a77a38db9246e271e7a48207a47a48dd8238238dd82075d8e08e08e376081d7e591b79d76779e86271e9248207a479e7229247a081e7a47a57de6e475d85e7a7,0x80808081817f807e807f7f8080808080817f8080808080808080808080817f8080808080808080808080817f,13,0x41211202a413206a3030454a202603820320302642,0,0x2a08196e45d30d2800018c80000c5c⟩
def h376 : Cell 376 := ⟨p376,by decide +kernel⟩
def p377 : Data := ⟨12,0x2762371f8a195ea5a63052872861c914b2352f5236a9a5aa5a728530624718a14b1f7236277a5862a5a8a86a47a489e71a8216297258a77de8da95ca5885e7e78a369e91aa2271e8a46a0a54a54a5a8e36af69ab1ab1a81a6a06ac,0x8080807f7f8280828081818080808080817f8080808080808080808080817f8080808080808080808080817f,13,0x12601202a80d201920a8858c201e03820320882382,0x2a19ee441148f240826f73014a4d92,0xc5c⟩
def h377 : Cell 377 := ⟨p377,by decide +kernel⟩
def p378 : Data := ⟨4,0x2372285e79f8dd8a172881c92481c91c8228248a081e79e81e85c8a379e8617e27de9207a491e7a281e7a481e92489e89c79f81e85e8a37e17a18dc7a179e7e386285d91e7e28a186379f89c82281c7a27a48a181e7de7a185f8a3,0x8082808081817f7e807f7f8080808080817f8080818080808080808080817f8080808080808080808080817f,15,0x86829211802c04a420a68008b00888a00a12020a20182612,0x9026b2e56d418f,0x38045261c883592bd000031d29401cca6da13041c800018e80000c6c007e17003e464⟩
def h378 : Cell 378 := ⟨p378,by decide +kernel⟩
def p379 : Data := ⟨4,0x237a17dc7e18dd8627a489e92279e89e8218a386085f75f7de7de86381f85f86179c92082891c72481c7e285f92385f85d7a179f85c86385f7e28de75f71f86386189d89f86485f8637de85e7e181d7e17e38a281e79c7a289e8a4,0x8082808081817f7e807f7f8080808080817f8080818080808080808080817f8080808080808080808080817f,15,0x5202100c902c04a820a68008b00888a00a12020a20982212,0x1cc2194a52c6b1a03086d2e54b618f,0xf75220986d0a4f40000c6400000c640020170026c74⟩
def h379 : Cell 379 := ⟨p379,by decide +kernel⟩
theorem part360 : Okay 360 380 := (linkRange 360 370 380 (linkRange 360 365 370 (linkRange 360 362 365 (linkRange 360 361 362 (cell 360 h360) (cell 361 h361)) (linkRange 362 363 365 (cell 362 h362) (linkRange 363 364 365 (cell 363 h363) (cell 364 h364)))) (linkRange 365 367 370 (linkRange 365 366 367 (cell 365 h365) (cell 366 h366)) (linkRange 367 368 370 (cell 367 h367) (linkRange 368 369 370 (cell 368 h368) (cell 369 h369))))) (linkRange 370 375 380 (linkRange 370 372 375 (linkRange 370 371 372 (cell 370 h370) (cell 371 h371)) (linkRange 372 373 375 (cell 372 h372) (linkRange 373 374 375 (cell 373 h373) (cell 374 h374)))) (linkRange 375 377 380 (linkRange 375 376 377 (cell 375 h375) (cell 376 h376)) (linkRange 377 378 380 (cell 377 h377) (linkRange 378 379 380 (cell 378 h378) (cell 379 h379))))))
def p380 : Data := ⟨2,0x218217e081f82082182185f8208217e082186282081f7df81f7df82282085f8607e082082185f82085f82082086186081f7df81f85f8628207e08217df8208218608207df86082086182082082085f7e082186181f7df7e0820862,0x8080817f808080818080818080808080817f8080818080808080808080817f8080808080808080808080817f,18,0x2b01540a485142520c9054849423468008b00888a02a11021220582412,0,0x1c2803d95624eb086900182803d14da463082100280e800ea0007254962d900840000c74006d1b0000421e76cb115a8c34800201c072892cda5410801405c0c00057ab10d684932da0000057ab10c6849320a00502102c000c2520319e854948000190800da2e00a08e8000200f194568ad260840006e00b255690d820840000c6c006d170600000b671ecc29917682000009068d9c272d4a801408c1000002c8b7a3096455200006460036908ae016014650921ad83a406012014e4b620d8908400a04618005004a93d886324210000323001b4845700000a328490c6b10a00006460000321002286c01e51700d0074043119019807c⟩
def h380 : Cell 380 := ⟨p380,by decide +kernel⟩
def p381 : Data := ⟨6,0x247a279c82291c8227a489e8a071e8a08a28a489e81e71e81e79e8a48a089e8a071c89e8a78db7248db8208208e38e081d76271e89b8e789e76191e71e7208a48a089c89e8a481e8a481e8208208dd7608238e289e71b76189e8e7,0x8080817f808080818080818080808080817f8080818080808080808080817f8080808080808080808080817f,16,0x12c054028210806484a824a68008b0088ca00a12020a20982212,0x2513041dac8be44064d1a09c2d6b2210c5481672ae38d,0x60002b4c0259d0b941000031f0000031f000805c009f1d002f06c⟩
def h381 : Cell 381 := ⟨p381,by decide +kernel⟩
def p382 : Data := ⟨4,0x2872072492091c7207237a179e7df8e28e07a47a08227a281e7217a379e8618628647a07a491e89e81e91e81e9248a279c7a07e285e8a37df79f91f7a18a27e37de7dc8e285e79f7e389f72282281c79e8a48a08de85e79f7df8a3,0x8280808081817f807e7f7f8080808080817f8080818080808080808080817f8080808080808080808080817f,15,0x1a00780054022842404a41600d00884a01a12420c20382612,0,0x10029bd4db4620839000031d3020129ce442d895e800018e80000c64007e17003e46c⟩
def h382 : Cell 382 := ⟨p382,by decide +kernel⟩
def p383 : Data := ⟨2,0x227e07e081f85f8217e17e08208208608607e27e08217e181f7e07e182086182082082082185f82085f82082086186081f7df82185f8627e07df8607e18207e182081f86182082082181f82082085f7e082186185f81f7df81f862,0x808081818080807f7f807e8080808080817f8080818080808080808080817f8080808080808080808080817f,17,0x68022a0e0029205802284a404a41600d0088ca01a12420c20382612,0,0x2e005e4b7115a8c348028005e0b2d15a4c10801306cc00801792db456a30da000801792cb456a300a004c21080000dd6e6921b04148000190800d236009a8e81180205af36614c8bb401602058f14612c8aa400983e5b804816c0a285361e90380481640a28535985002610940002058f16612c8a840000c8400691f004d4740c15007a0bd684932da0015007a0bc6849320a004c1f022800090c59c272d4a800018f800d23649860002456a90db3ed0502801c8326458b91500261094010006248d6b92e0540000c8400691f24c0000122b1486d9c2800019080000c7c00861b0075474032419014fc5c⟩
def h383 : Cell 383 := ⟨p383,by decide +kernel⟩
def p384 : Data := ⟨4,0x2379f7df7de8de8637a479e8a281e91e89f7a37df7e27e285f7de7e37df8a37a17df89f7e38de7e285f7e27df8e389f89d7de82289e8a47a079e8de7e37df7a37a17de9227a28a07a479e85e86185d7a17a386389f7df7de7de863,0x8082808081817f7e807f7f8080808080817f8080818080808080808080817f8080808080808080808080817f,13,0x14902c04a410a41610d00888a01a12420c20382612,0,0xc5c⟩
def h384 : Cell 384 := ⟨p384,by decide +kernel⟩
def p385 : Data := ⟨6,0x2479e7a081e91e8247a479e82079e92091e7a47a08247a481e79e7a48209247a07a08208238dd8208dd8208208e38e081d75e7a491d8e779e75b91e7a48207a47a079e9247a081e7a481e8208208dd7608238e491e79d75b79e8e7,0x808081818080807f7f807e8080808080817f8080818080808080808080817f8080808080808080808080817f,15,0x11504b014906284a414a41610d0088ca01a12420c20382612,0,0x625f0ad1698c008301c5689ace5200e800018d800c23260382895359a4c01d000031d1e400b2051429acc0800018e80000c6c007e19003e45c⟩
def h385 : Cell 385 := ⟨p385,by decide +kernel⟩
def p386 : Data := ⟨6,0x2479e7a082291e7247a479e82071e92291e7a47a08227a489e79e7a48208a47a27a08208238dd8208dd8208208e38e081d76272289d8e789c6df91e7a48208a479c79e9247a081c7a489e7228a28dd6dc8a77e491e79d75f79e7e7,0x808081818080807f7f807e8080808080817f8080818080808080808080817f8080808080808080808080817f,15,0x4a418a054015052414a41610d10884a01a12420c20382612,0,0x24531ce28ad8152814305e8ada250c0e800018d800c23228603895359a4c01d000031d260005f0ad1698c00800018e80000c6c007e19003e45c⟩
def h386 : Cell 386 := ⟨p386,by decide +kernel⟩
def p387 : Data := ⟨6,0x2479e7a272291e8227a479e7228a47a089e7a47a28a27a481c79e7a48a271e9208a27228a785b7228db7228a286785c89d6e28a271b86789c76192479e71c8a47a089e7a492289c7a481c8208208dd7608238e289c89b6e189c8e7,0x8080818180807f7e80807f8080808080817f8080818080808080808080817f8080808080808080808080817f,17,0x7001c0095048a149094836005401621290885a05213020620682092,0,0x80050c6094b3a17282000063208058004d3992c36241000031b000041f250e895ae012800c0026e13148699ce800018e800d2360001b84e2095435a8250000319000c241f050941aea12800018e80000c6400861b004245c01f221009d47c⟩
def h387 : Cell 387 := ⟨p387,by decide +kernel⟩
def p388 : Data := ⟨6,0x2376376381d8208237678636e28627226e38678e189b71c89b7638e37608e08207636e176789b7228a18228a08a489e79e71d85b8db8a78a272182272071e8a491e8a071c8227a29247a28228a089e71e7a48a36db7617218a28a7,0x808280837f817f7e7e817c8080808080817f8080818080808080808080817f8080808080808080808080817f,13,0x12508d04a405448008b0098ca00a13020320582412,0x2dda2a4408d532617530eca8642193,0x1f1452e00e9a4a0800018c80000c5c⟩
def h388 : Cell 388 := ⟨p388,by decide +kernel⟩
def p389 : Data := ⟨4,0x237e276279f85e8627e38a17a27e17a17a28a48a081e79c89c7618a37a285f89f7a27a07a481e7a08a07a282282489e81e71f7de85e8a386276286179f79e86389f89e79c8a08228a47a086189f89e75f7a38a279c7a07228a08a4,0x808280837f817f7e7e817c8080808080817f8080818080808080808080817f8080808080808080808080817f,14,0x208101010856005448008b10984a04a13020320582012,0xc90b24e34761930ab9876543210c98214c031d38dae4419260816e8dc71e0ce60b05632958f,0x319000805c⟩
def h389 : Cell 389 := ⟨p389,by decide +kernel⟩
def p390 : Data := ⟨6,0x2382376081d82082382491c8a27a27227a39277e289b71c89b75c7e779e95e91e7e08a27a491c79e91c82289e92489e79e71d79b95c8a78a272182271e79e8a491e8a071c91e7a29247a282289e91e71e7a48a379b7dc7218a28a7,0x8082808081817f7f7e817d8080808080817f8080818080808080808080817f8080808080808080808080817f,15,0x560292129015049423468008b00988a02a11021320582412,0,0x517c4b803a69282000063201a83d14da463082500003190c282549ec4319212800018e80000c64007e1b003e45c⟩
def h390 : Cell 390 := ⟨p390,by decide +kernel⟩
def p391 : Data := ⟨6,0x277617226e189c8a27638e08237608208218e78a285b71c89c7208a47a289e91e7a28227a489c79e91e6e38628a785c89c72175b89c8678a27228a071e79c8a491e91c81c91e8a292479e8a089e91c71e7a492281c79e72291e924,0x807e80807f7f8381827f818080808080817f8080818080808080808080817f8080808080808080808080817f,15,0x109425412508d056025268008b10984a04a13020320182212,0x2884e51e1942f2615370eca8642193,0x953a27b10c6484a000062e00029b64d4158a39d000031d14400a258c1eb2d12800018e80000c6c007e17003e464⟩
def h391 : Cell 391 := ⟨p391,by decide +kernel⟩
def p392 : Data := ⟨6,0x2775f72289b8dc8a27637608208e382081f76779e7a576479e7207a479e8a091e92281e7a491c81e91e8a079e9248a079e79b8e589c8a776271c8e376082076382081c82491e7a282479e8a079e91e7207a492281e91e79c81e924,0x8082808081817f7f7e817d8080808080817f8080818080808080808080817f8080808080808080808080817f,15,0x1a0078014902c04a403441601280989a03213020720682492,0,0xa001287cb3096454a000063a00a83d8563424990100003192c140d8852a325c0e800018e80000c64007e1b003e45c⟩
def h392 : Cell 392 := ⟨p392,by decide +kernel⟩
def p393 : Data := ⟨6,0x278e191e79e75d79e8e376082082376082176779e7a476379e9207a479e7a081e91e81e7a491e82091e7a079e92492081e79e82479e92482079e7637608208238e081d7638208208e38207a079e91e7a082491e81e91e79e820924,0x8082808081817f7f7e817d8080808080817f8080818080808080808080817f8080808080808080808080817f,15,0x10a88521490948f0083441621290981a03211020720682092,0,0x571b0ac6849320200006323858141caa536009d000031d0e000065d4aad3180800018e80000c6c007e19003e45c⟩
def h393 : Cell 393 := ⟨p393,by decide +kernel⟩
def p394 : Data := ⟨4,0x237de7a185e8de8627e379e8618a37a179e7a481e7a47a47a079e82479e81e91e92185e7a38de85e8de86179e8e38a179f79e8a481e8a47a079c8e379e8617a37a179e7a491e7a07a47a086179e8df7a17a38a27a091e79c7a08a4,0x8082808081817f7f7e817d8080808080817f8080818080808080808080817f8080808080808080808080817f,13,0x14906c04a413441611280989a03213020720682492,0,0xc5c⟩
def h394 : Cell 394 := ⟨p394,by decide +kernel⟩
def p395 : Data := ⟨4,0x237de7a18618de7a27e379e8618637a279e7a481e7a27a482079e82479e79e92092185e7a38df85e89e86179e8e38e179e7a186279f8e385e79e8e379e86186379e79e7a491e79e7a48207a282089e79e8248227a091e79e7a0824,0x8082808081817f7f7e817d8080808080817f8080818080808080808080817f8080808080808080808080817f,12,0x94852413441611290981a03213020720682492,0,0⟩
def h395 : Cell 395 := ⟨p395,by decide +kernel⟩
def p396 : Data := ⟨4,0x237df7df8df8df7df7e37df7df8df7e37df7e37df7df7e38df7df7e37df7df8df8df7df7e37df8df7e38df7df7e38df7df7df8df7df8e37df7df8df7df8df7e37df7df7e38df7df7e37df7e38df7df7df7e37df7df8e37df7df7e3,0x808080818180807f7f7e8080808080807f817f80818080808080808080817f8080808080808080808080817f,11,0x2a81340663028464a222643220660e020e2,0,0⟩
def h396 : Cell 396 := ⟨p396,by decide +kernel⟩
def p397 : Data := ⟨5,0x91e76182089e85f85f7a691d6db7dc8a38a376499e6db71f8e28e285d7a48207a27e17e181b6e0aa59656e081b81b6e096a96581b6e089f71e9659a479d79d79c7e296592675e75e8628df6e079d9217e17e38a181b75e86485f8628df81b79d7e19217e38a16e075e85f864,0x80808080818180807f7f7f7f808080808080817f808080808080808080808080817f808080808080808080808080817f,12,0x95009403481502302258203205221621502542,0,0⟩
def h397 : Cell 397 := ⟨p397,by decide +kernel⟩
def p398 : Data := ⟨3,0x8a081f7df85e8218218227e07df85e86086081f8a07df7a18608607e08227df7a18218217df7df9218a27a185e7df7df8648a285e7a186179e8a29217df7df79e8618a28647df7df8218607a17df8a07e086082185e7df82281f82186085e7df7e08a08608217a17df81f822,0x80808080818180807f7f7f7f808080808080817f808080808080808080808080817f808080808080808080808080817f,12,0x11284a903441502302258203203222620d02942,0,0⟩
def h398 : Cell 398 := ⟨p398,by decide +kernel⟩
def p399 : Data := ⟨2,0x89f7e082082085f7e17e281f82085f82085f7e08a179e85f82086181f86279e82085f86182079e9228227a281e82079e8a47a28227a082186081e8a07df85f81f7e08a28227e17df8608217a07df8a07e17e081f8a27e18227df7e186181e85f7df8a085f8617a07df85f822,0x8080808081817f807f807f7f808080808080817f808080808080808080808080817f808080808080808080808080817f,12,0x5481a804a01a4031045c201606820a20b02a42,0,0⟩
def h399 : Cell 399 := ⟨p399,by decide +kernel⟩
theorem part380 : Okay 380 400 := (linkRange 380 390 400 (linkRange 380 385 390 (linkRange 380 382 385 (linkRange 380 381 382 (cell 380 h380) (cell 381 h381)) (linkRange 382 383 385 (cell 382 h382) (linkRange 383 384 385 (cell 383 h383) (cell 384 h384)))) (linkRange 385 387 390 (linkRange 385 386 387 (cell 385 h385) (cell 386 h386)) (linkRange 387 388 390 (cell 387 h387) (linkRange 388 389 390 (cell 388 h388) (cell 389 h389))))) (linkRange 390 395 400 (linkRange 390 392 395 (linkRange 390 391 392 (cell 390 h390) (cell 391 h391)) (linkRange 392 393 395 (cell 392 h392) (linkRange 393 394 395 (cell 393 h393) (cell 394 h394)))) (linkRange 395 397 400 (linkRange 395 396 397 (cell 395 h395) (cell 396 h396)) (linkRange 397 398 400 (cell 397 h397) (linkRange 398 399 400 (cell 398 h398) (cell 399 h399))))))
def p400 : Data := ⟨5,0x91d89f79e8dd7a28617667227df7e191c7a389c99d7df91c7e18de7e276479e7a28dd86179f7de9a186472489d79f7de8667248647628df91e85c99f71f89d7617229247e67e179e7a47e372171f99f76289c85d9247e17e679e85e8e189d89e75e91f8637a176275e89e7e4,0x8080808081817f807f807f7f808080808080817f808080808080808080808080817f808080808080808080808080817f,12,0x9282a40d481a2030845c201603822220702c42,0,0⟩
def h400 : Cell 400 := ⟨p400,by decide +kernel⟩
def p401 : Data := ⟨4,0x9627dc81e85f8dd7a28a479c82089e89e8207de8e279e85f86182271c8a67a07a28228a082079e9a08a272289c7a07a08247a27a282086285e89e8e17df81e7de7e28a286376181e8e286071e7dd95f7a275e8628a27e17e381e7a08228a08207a08a08a08a072079e89e824,0x8080808081817f807e807f7f808080808080817f808080808080808080808080817f808080808080808080808080817f,12,0x4c81a804a01a4031054c209606820b20b02a42,0,0⟩
def h401 : Cell 401 := ⟨p401,by decide +kernel⟩
def p402 : Data := ⟨3,0x8a181f7de89e8607e286485d7dd89e8de7a382189e7df89e89f8217dd7a48227637e189e7df7e092086276289d79d7e28247637a285f8a289d85d91f81f7e079e7a38a37e476185d86389f75e81d91f7a281e7e18a27e17e281e7de8228a17e17a089f8a385e75f81d89e7e4,0x8080808081817f807e807f7f808080808080817f808080808080808080808080817f808080808080808080808080817f,12,0x9282640d481a20308554205603822320702c42,0,0⟩
def h402 : Cell 402 := ⟨p402,by decide +kernel⟩
def p403 : Data := ⟨5,0x99d86176172189c8a17647627e289d7e27e285d9a189c86189c89c8628668a185c75c89c75f8a291d8a27e27dd86272176685c7618a17228618a19a176175c85d85c89c8668a176189f89d7dd7629227e272271c8a18618a676189f8a27e275d7dd92286271c7617218a18a6,0x80808280837f817f7e7e817c808080808080817f808081808080808080808080817f808080808080808080808080817f,12,0xac04a4054c8008b2098ca08a17020320582412,0x197530eca8642194,0⟩
def h403 : Cell 403 := ⟨p403,by decide +kernel⟩
def p404 : Data := ⟨4,0x2585d86176186176176186576185d85d86176185d76576186185d86186186176586176186176176186186586185d75d85d75d86186576186186176186176176585d76186185d86186186585d85d76185d85d85d86586176176186176175d86586186176175d86186186576176186186185d76176586186175d761761861865,0x8080808280837f817f7e7e817c80808080808080817f80808180808080808080808080817f80808080808080808080808080817f,13,0x3050ac04a6055c8008b2098ca08a17024320583412,0,0x7b594a823c610ca⟩
def h404 : Cell 404 := ⟨p404,by decide +kernel⟩
theorem part400 : Okay 400 405 := (linkRange 400 402 405 (linkRange 400 401 402 (cell 400 h400) (cell 401 h401)) (linkRange 402 403 405 (cell 402 h402) (linkRange 403 404 405 (cell 403 h403) (cell 404 h404))))
theorem full : Okay 0 405 := (linkRange 0 200 405 (linkRange 0 100 200 (linkRange 0 40 100 (linkRange 0 20 40 part0 part20) (linkRange 40 60 100 part40 (linkRange 60 80 100 part60 part80))) (linkRange 100 140 200 (linkRange 100 120 140 part100 part120) (linkRange 140 160 200 part140 (linkRange 160 180 200 part160 part180)))) (linkRange 200 300 405 (linkRange 200 240 300 (linkRange 200 220 240 part200 part220) (linkRange 240 260 300 part240 (linkRange 260 280 300 part260 part280))) (linkRange 300 360 405 (linkRange 300 320 360 part300 (linkRange 320 340 360 part320 part340)) (linkRange 360 380 405 part360 (linkRange 380 400 405 part380 part400)))))
theorem catalogue : Certified table := fun k hi => full k (Nat.zero_le k) hi
theorem pads : allN 405 (fun k => padded (sh table k)) = true := by decide +kernel
theorem empty : (sh table 0).n = 0 := by decide +kernel
end Pivot

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1.H1 := by
  exact Pivot.h1_of_catalogue (tab := Pivot.table) Pivot.empty Pivot.pads Pivot.catalogue
