import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1
/-!
# Optimal internal homomorphism targets at negative adjacency index four

A finite simple graph is a core when every endomorphism is injective. For
triangle-free graphs with at most four strictly negative adjacency eigenvalues,
the exact finite census found 216 nonisomorphic nonempty core types and eleven
incomparable maximal types, all of order at most fifteen. This reduction
separates the universal fifteen-vertex order bound from the fixed finite
classification. Its proof constructs a minimal induced core, transfers inertia
by principal compression, and kernel-checks an explicit map from each of the
eleven candidate upper targets into the existing structural catalogue.

The eleven natural numbers in H2 are adjacency bit matrices padded with
isolated sites to order fifteen. Bit 15*i+j records edge i,j. Their actual
orders are 11,12,12,12,13,13,13,13,14,14,15. The target order is sharp,
and the eleven-target minimum is relative to targets belonging to the same
spectral class; there is no restriction on the size of a homomorphic preimage.

This is the structural part of Erdős 128, not the unrestricted conjecture.
It uses the merged inertia infrastructure and the parent target list.
Compare Javier Núñez Gallego-Albertos, Spectral inertia, linear balance,
and structural restrictions on minimal counterexamples, for the earlier
low-index sparse-half results. The bounded census is not a new proof of
the unrestricted sparse-half conjecture.
-/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H1_R1
open Finset SimpleGraph
/-- Uniform order bound for finite triangle-free graph cores at negative index at most four. -/
def H1 : Prop :=
 ∀ (U : Type) [Fintype U] [DecidableEq U] (J : SimpleGraph U) [DecidableRel J.Adj],
 J.CliqueFree 3 → {i | (J.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 4 →
 (∀ f : U → U, (∀ x y, J.Adj x y → J.Adj (f x) (f y)) → Function.Injective f) → Fintype.card U ≤ 15
/-- A fixed fifteen-site finite-target verification, with no search over larger cores. -/
def H2 : Prop :=
 ∀ (U : Type) [Fintype U] [DecidableEq U] (J : SimpleGraph U) [DecidableRel J.Adj],
 J.CliqueFree 3 → {i | (J.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 4 →
 (∀ f : U → U, (∀ x y, J.Adj x y → J.Adj (f x) (f y)) → Function.Injective f) → Fintype.card U ≤ 15 →
 let C : Array ℕ := #[151292175594015734627297152172515870531368550570,4957816041423046923950095114333933919221008595714474,60988603200015332135982781849170713937463047473889450,85308136110881600386088150144446830097843628240044138,947095433676776496408655831700332833866535865277537616810,944022210989604578164104151913876228128317319081453715882,1728659185441397791408094445672028373192652009172293943722,4070512813665716066440822621546638730540031535783585284266,108067016047510187360431885853852693191527600374500370388386730,210924548706648366251792389875652614578949943506788476726051754,1017038827103089665203486605717633288068961518337872787663187120042]
 ∃ k : Fin 11, ∃ f : U → Fin 15, ∀ x y, J.Adj x y →
   (C[k.val]?.getD 0).testBit (15*(f x).val+(f y).val)=true
namespace MinimalInducedCore28
open Finset SimpleGraph
theorem pick {V : Type} [Fintype V] (G : SimpleGraph V) :
 ∃ s : Finset V, Nonempty (G →g G.induce (s : Set V)) ∧
  ∀ p : ↥(s : Set V) → ↥(s : Set V),
    (∀ x y, (G.induce (s : Set V)).Adj x y → (G.induce (s : Set V)).Adj (p x) (p y)) →
      Function.Injective p := by
 classical
 let ok (s : Finset V) : Prop := ∃ f : V → V, (∀ x, f x ∈ s) ∧ ∀ x y, G.Adj x y → G.Adj (f x) (f y)
 let ss := univ.filter ok
 have mem (s : Finset V) : s ∈ ss ↔ ok s := by simp [ss]
 have ne : ss.Nonempty := ⟨univ, (mem _).mpr ⟨id, fun _ => mem_univ _, fun _ _ h => h⟩⟩
 obtain ⟨s, hs, minimal⟩ := ss.exists_min_image (fun z => z.card) ne
 obtain ⟨f, hf, hom⟩ := (mem s).mp hs
 let F (v : V) : (s : Set V) := ⟨f v,hf v⟩
 refine ⟨s, ⟨⟨F, fun h => hom _ _ h⟩⟩, ?_⟩
 intro p hp
 apply Finite.injective_iff_surjective.mpr
 by_contra ng
 change ¬∀y,∃x,p x=y at ng
 push Not at ng
 obtain ⟨a, ha⟩ := ng
 have im (v : V) : (p (F v)).val ∈ s.erase a.val := by
  apply mem_erase.mpr
  exact ⟨fun eq => ha (F v) (Subtype.ext eq), (p (F v)).property⟩
 have eh (x y : V) (ed : G.Adj x y) : G.Adj (p (F x)).val (p (F y)).val := hp (F x) (F y) (hom _ _ ed)
 have lb := minimal (s.erase a.val) ((mem _).mpr ⟨fun x => (p (F x)).val, im, eh⟩)
 exact (not_lt_of_ge lb) (card_erase_lt_of_mem a.property)
end MinimalInducedCore28

/- The eleven internal hosts already map into the precise on-main target catalogue. -/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
theorem tableRoute (k:Fin 11) :
 let C : Array ℕ := #[151292175594015734627297152172515870531368550570,4957816041423046923950095114333933919221008595714474,60988603200015332135982781849170713937463047473889450,85308136110881600386088150144446830097843628240044138,947095433676776496408655831700332833866535865277537616810,944022210989604578164104151913876228128317319081453715882,1728659185441397791408094445672028373192652009172293943722,4070512813665716066440822621546638730540031535783585284266,108067016047510187360431885853852693191527600374500370388386730,210924548706648366251792389875652614578949943506788476726051754,1017038827103089665203486605717633288068961518337872787663187120042]
 let B : Array (Array ℕ) := #[#[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63],#[7680,7424,6784,5168,2632,2376,4272,1348,674,277,139,55,79],#[7168,6656,5504,3392,4992,2880,4264,2132,60,1074,525,171,87],#[5632,5376,224,6784,6528,6660,6404,1052,594,297,2179,1144,123],#[5376,3200,4864,2688,7232,6720,432,4170,2117,1068,531,314,181],#[6656,6400,5632,5376,2240,1216,4656,4400,650,325,2092,1043,207],#[1344,672,7680,4880,3208,7170,6657,4370,2185,78,53,372,236],#[3328,2816,5136,4624,140,7296,6784,368,4227,1098,549,99,364],#[3584,388,98,2880,1696,6164,5132,6162,5130,4121,337,169,992],#[6528,6432,1856,1808,4296,1218,2100,561,15,6284,6188,1603,1555],#[5632,448,5280,4688,3336,2820,3082,2566,4146,169,85,4336,2317],#[4416,2208,2832,5264,108,5138,2577,778,1157,5316,2856,5190,2601],#[4360,2180,1090,545,480,3096,4628,4626,3089,3272,4900,4898,3265],#[14848,14592,13824,13568,10432,9408,4656,4400,650,325,2092,1043,207,63],#[12608,10432,12576,10400,1920,1100,547,4122,2069,14416,14384,1802,1669,1551],#[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279],#[300,312,593,579,1158,3587,3340,2832,4291,4268,4208,4320,3840],#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193],#[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85]]
 (∃ A : Fin 12 → Fin 12 → Bool, ((∀ i, A i i = false) ∧ (∀ i j, A i j=A j i) ∧ (∀ i j,i ≠ j → (A i j=false ↔ ∃ z, A i z=true ∧ A j z=true))) ∧ ∃ f : Fin 15 → Fin 12, ∀ i j : Fin 15, ((C[k.val]?.getD 0).testBit (15 * i.val + j.val) = true) → A (f i) (f j)=true) ∨
 ∃ kk : Fin 19, ∃ f : Fin 15 → Fin 16, ∀ i j : Fin 15, ((C[k.val]?.getD 0).testBit (15 * i.val + j.val) = true) → ((B[kk.val]?.getD #[])[(f i).val]?.getD 0).testBit (f j).val=true := by
  fin_cases k
  · left
    refine ⟨fun i j => ((#[3840,3840,3712,3392,2720,1360,680,340,171,87,47,31] : Array ℕ)[i.val]?.getD 0).testBit j.val, ?_, fun u => Fin.ofNat 12 ((#[0,8,2,10,4,11,6,9,7,5,3,0,0,0,0] : Array ℕ)[u.val]?.getD 0), ?_⟩ <;> decide +kernel
  · left
    refine ⟨fun i j => ((#[3840,3712,3392,3264,2848,1232,556,298,149,83,47,31] : Array ℕ)[i.val]?.getD 0).testBit j.val, ?_, fun u => Fin.ofNat 12 ((#[10,5,11,3,8,2,9,0,1,4,7,6,0,0,0] : Array ℕ)[u.val]?.getD 0), ?_⟩ <;> decide +kernel
  · left
    refine ⟨fun i j => ((#[3840,3232,3168,2704,1352,774,660,330,177,105,23,15] : Array ℕ)[i.val]?.getD 0).testBit j.val, ?_, fun u => Fin.ofNat 12 ((#[1,7,2,5,0,11,4,10,6,8,3,9,0,0,0] : Array ℕ)[u.val]?.getD 0), ?_⟩ <;> decide +kernel
  · right
    refine ⟨15, fun u => Fin.ofNat 16 ((#[0,7,4,11,1,15,14,10,9,12,5,2,0,0,0] : Array ℕ)[u.val]?.getD 0), ?_⟩
    decide +kernel
  · right
    refine ⟨0, fun u => Fin.ofNat 16 ((#[12,2,10,0,8,1,6,5,3,4,7,9,11,0,0] : Array ℕ)[u.val]?.getD 0), ?_⟩
    decide +kernel
  · right
    refine ⟨9, fun u => Fin.ofNat 16 ((#[9,7,10,12,6,11,8,2,3,5,4,0,1,0,0] : Array ℕ)[u.val]?.getD 0), ?_⟩
    decide +kernel
  · right
    refine ⟨1, fun u => Fin.ofNat 16 ((#[11,5,12,1,9,0,7,2,4,6,3,8,10,0,0] : Array ℕ)[u.val]?.getD 0), ?_⟩
    decide +kernel
  · right
    refine ⟨17, fun u => Fin.ofNat 16 ((#[0,1,7,8,4,12,10,5,2,6,9,3,11,0,0] : Array ℕ)[u.val]?.getD 0), ?_⟩
    decide +kernel
  · right
    refine ⟨13, fun u => Fin.ofNat 16 ((#[12,6,13,0,8,1,10,3,2,7,5,4,9,11,0] : Array ℕ)[u.val]?.getD 0), ?_⟩
    decide +kernel
  · right
    refine ⟨14, fun u => Fin.ofNat 16 ((#[13,3,12,2,6,0,4,9,10,1,7,5,11,8,0] : Array ℕ)[u.val]?.getD 0), ?_⟩
    decide +kernel
  · right
    refine ⟨18, fun u => Fin.ofNat 16 ((#[0,14,1,13,3,11,5,7,9,12,8,10,2,4,6] : Array ℕ)[u.val]?.getD 0), ?_⟩
    decide +kernel

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1.H1 := by
 intro small catalogue V _ _ G _ tri _ _ _ cap
 classical
 obtain ⟨S, ⟨hom⟩, core⟩ := MinimalInducedCore28.pick G
 let J := G.induce (S : Set V)
 have tj : J.CliqueFree 3 := tri.comap ((Embedding.induce (S : Set V)).isContained)
 have cj : {i | (J.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 4 :=
  (OMA.R_Erdos128_erdos_128_R2_H3_R5.pullback_count G (fun v : (S : Set V) => v.val)).trans cap
 have size := small (S : Set V) J tj cj core
 obtain ⟨k, f, hf⟩ := catalogue (S : Set V) J tj cj core size
 rcases tableRoute k with ⟨A, hA, t, ht⟩ | ⟨j, t, ht⟩
 · exact Or.inl ⟨A,hA,fun u => t (f (hom u)), fun x y h => ht _ _ (hf _ _ (hom.map_rel' h))⟩
 · exact Or.inr ⟨j,fun u => t (f (hom u)), fun x y h => ht _ _ (hf _ _ (hom.map_rel' h))⟩
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H1_R1
