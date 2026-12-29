import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5

/-! # Isolating a finite near-zero spectral obstruction

A higher-inertia sparse-half obstruction with at most four eigenvalues below −1/10
has a structural classification target in three bounded blow-up families. Each
table lists adjacency rows, upper bounds on twin multiplicities, and masks of
independent-template sets (including the optional isolated label). Every site
has positive multiplicity. The independent-mask tests are necessary under the
parent independence bound and contain no sparse-half data. The connecting proof
checks actual floor-half sets in every surviving model, and transports them to
the original graph by relabelling. The 20 boxes have 644 entries after the
displayed tests, counted with multiplicity. H1 is the structural classification,
not proved here; H2 is the case with five eigenvalues below the threshold.
This is not a solution to unrestricted Erdős #128.

The proposed models arose by integer Schur-complement checks on minimal
five-negative anchors and bounds on twins. Credit @iskamag for the induced-edge
identity, @damred for the merged spectral reduction, and D. P. Sumner's theorem
on deleting vertices of point-determining graphs for census context. -/
-- Reduction of Erdos128.erdos_128.R2.H3.R5.H3
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R4
def H1 : Prop :=
 let T : List (List ℕ × List (List ℕ) × List ℕ) := [([426,3585,2216,5125,1440,533,1920,4181,2129,4194,90,4358,2696],[[1,1,1,1,2,1,2,1,1,4,3,4,3],[1,1,2,1,2,3,2,1,1,1,2,3,3],[1,1,2,1,5,2,1,1,1,2,5,2,1],[2,1,1,1,2,2,1,1,1,3,2,1,1],[2,1,1,1,3,3,2,1,1,1,4,2,1],[3,1,1,1,1,3,1,1,1,2,2,3,2]],[12373,11777,11424,8618,10769,13600,10344,9733,10321]),
  ([426,3585,2216,517,2720,1045,1920,85,2113,90,98,278],[[1,1,1,1,3,1,4,1,1,4,4,1],[1,1,1,1,4,1,1,1,1,4,1,4],[1,1,3,1,3,1,3,1,1,3,2,3],[1,1,3,2,2,1,3,1,1,1,3,2],[1,1,3,3,1,1,3,1,1,4,3,1],[1,1,4,3,1,1,2,1,1,3,1,3],[2,1,1,2,2,1,2,1,1,4,2,2],[2,1,2,3,1,1,3,1,1,2,3,2],[3,1,1,3,1,1,3,1,1,3,2,1],[3,1,4,3,3,1,1,1,1,2,1,4]],[5637,6248,4181,7681,4522,5400,5141,7304,4186]),
  ([618,385,2216,1029,1248,277,2065,534,3106,3201,792,836],[[1,1,1,1,3,1,2,1,5,1,5,5],[1,1,1,1,4,1,2,2,2,1,2,2],[1,1,2,2,2,1,1,2,3,1,2,2],[2,1,1,1,2,1,2,2,3,1,1,3]],[7297,4373,4552,6170,4714,5344,4888,5190,6312])]
 let models (U : List ℕ) (m : ℕ) (K : List ℕ) := ((((U : List ℕ).foldr (fun b rs => (List.range b).flatMap (fun x => rs.map (List.cons (x+1)))) ([[]] : List (List ℕ))).flatMap (fun w => let s := w.zipIdx.flatMap (fun q => List.replicate q.1 q.2); [s, s ++ [m]])).filter (fun L => (K : List ℕ).all (fun s => 5*L.countP s.testBit < 2*L.length)))
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
 G.CliqueFree 3 → {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < -(1/10:ℝ)}.ncard ≤ 4 →
 (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*Fintype.card V) →
 (∀ (W : Type) [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj],
 J.CliqueFree 3 → {i | (J.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 4 → IsEmpty (G →g J)) →
 ∃ t ∈ T, ∃ U ∈ t.2.1, ∃ L ∈ models U t.1.length t.2.2, ∃ e : Fin L.length ≃ V,
 ∀ i j, G.Adj (e i) (e j) ↔ ((t.1[L.get i]?).getD 0).testBit (L.get j) = true

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    5 ≤ {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < -(1/10 : ℝ)}.ncard →
    12 ≤ Fintype.card V →
    73 * Fintype.card V ^ 2 < 800 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →

    (∀ (W : Type) [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj],
      J.CliqueFree 3 → {i | (J.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 4 →
      IsEmpty (G →g J)) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3

open Finset SimpleGraph
theorem pickChecked {A : Type} (ok : A → ℕ → Bool) {L : List A} {w : A} (mem : w ∈ L)
    (out : List ℕ) (len : L.length ≤ out.length)
    (checked : (L.zip out).all (fun p => ok p.1 p.2) = true) : ∃ c, ok w c = true := by
  induction L generalizing out with
  | nil => simp at mem
  | cons a t ih =>
    cases out with
    | nil => simp at len
    | cons b s =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp mem with e | e
      · exact ⟨b, e ▸ checked.1⟩
      · exact ih e s (by simpa only [List.length_cons, Nat.succ_le_succ_iff] using len) checked.2
theorem realizeModel {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (row lab : List ℕ) (e : Fin lab.length ≃ V)
    (he : ∀ i j : Fin lab.length, G.Adj (e i) (e j) →
       ((row[lab.get i]?).getD 0).testBit (lab.get j) = true)
    (c : ℕ) (pass : (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => ((((row : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2)) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      50 * (G.induce (S : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2 := by
  let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => c.testBit i.val = true)
  let S := T.map e.toEmbedding
  have nc : Fintype.card V = lab.length := by simpa only [Fintype.card_fin] using Fintype.card_congr e.symm
  have sz : T.card = lab.length / 2 := pass.1
  have pay : 25 * (∑ i ∈ T, (T.filter (fun j => ((row[lab.get i]?).getD 0).testBit (lab.get j) = true)).card) ≤ lab.length ^ 2 := pass.2
  refine ⟨S, ?_, ?_⟩
  · simpa only [S, Finset.card_map, nc] using sz
  have edge := OMA.R_Erdos128_erdos_128_R2.two_mul_induce_edgeSet_ncard G S
  have le : 2 * (G.induce (S : Set V)).edgeSet.ncard ≤
      ∑ i ∈ T, (T.filter (fun j => ((row[lab.get i]?).getD 0).testBit (lab.get j) = true)).card := by
    rw [edge]
    simp only [S, Finset.sum_map, Finset.filter_map, Finset.card_map, Function.comp_apply,
      Equiv.toEmbedding_apply]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, he _ _ (Finset.mem_filter.mp hj).2⟩
  rw [nc]
  omega

theorem cell0 {lab : List ℕ} (hm : lab ∈ (((([1,1,1,1,2,1,2,1,1,4,3,4,3] : List ℕ).foldr (fun b rs => (List.range b).flatMap (fun x => rs.map (List.cons (x+1)))) ([[]] : List (List ℕ))).flatMap (fun w => let s := w.zipIdx.flatMap (fun q => List.replicate q.1 q.2); [s, s ++ [13]])).filter (fun L => ([12373,11777,11424,8618,10769,13600,10344,9733,10321] : List ℕ).all (fun s => 5*L.countP s.testBit < 2*L.length)))) :
    ∃ c : ℕ, (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,5125,1440,533,1920,4181,2129,4194,90,4358,2696] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2) := by
  let ok (lab : List ℕ) (c : ℕ) := decide (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,5125,1440,533,1920,4181,2129,4194,90,4358,2696] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2)
  obtain ⟨c,hc⟩ := pickChecked ok hm [4183,6741,49271,229495,7701,50263,230487,7701,49271,229495,51287,231511,49271,229495,233559,229495,41175,196855,32991,196855,41175,196855,32991,196855,196855,32991,196855,196855,196855,41143,204983,32959,198839,33975,197815,200887,197815,164279,164279,131519,131519] (by decide +kernel) (by decide +kernel)
  exact ⟨c, of_decide_eq_true hc⟩

theorem cell1 {lab : List ℕ} (hm : lab ∈ (((([1,1,2,1,2,3,2,1,1,1,2,3,3] : List ℕ).foldr (fun b rs => (List.range b).flatMap (fun x => rs.map (List.cons (x+1)))) ([[]] : List (List ℕ))).flatMap (fun w => let s := w.zipIdx.flatMap (fun q => List.replicate q.1 q.2); [s, s ++ [13]])).filter (fun L => ([12373,11777,11424,8618,10769,13600,10344,9733,10321] : List ℕ).all (fun s => 5*L.countP s.testBit < 2*L.length)))) :
    ∃ c : ℕ, (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,5125,1440,533,1920,4181,2129,4194,90,4358,2696] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2) := by
  let ok (lab : List ℕ) (c : ℕ) := decide (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,5125,1440,533,1920,4181,2129,4194,90,4358,2696] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2)
  obtain ⟨c,hc⟩ := pickChecked ok hm [4183,6741,49271,7701,50263,230487,41175,196855,49335,229559,33207,197047,41143,204983,41271,205111,33087,196983,164663,197239,132671,33455,34991,198831,147887,34095,197935,37167,201007,131951,199215,132719,133487,135791,135791,140399,140399] (by decide +kernel) (by decide +kernel)
  exact ⟨c, of_decide_eq_true hc⟩

theorem cell2 {lab : List ℕ} (hm : lab ∈ (((([1,1,2,1,5,2,1,1,1,2,5,2,1] : List ℕ).foldr (fun b rs => (List.range b).flatMap (fun x => rs.map (List.cons (x+1)))) ([[]] : List (List ℕ))).flatMap (fun w => let s := w.zipIdx.flatMap (fun q => List.replicate q.1 q.2); [s, s ++ [13]])).filter (fun L => ([12373,11777,11424,8618,10769,13600,10344,9733,10321] : List ℕ).all (fun s => 5*L.countP s.testBit < 2*L.length)))) :
    ∃ c : ℕ, (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,5125,1440,533,1920,4181,2129,4194,90,4358,2696] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2) := by
  let ok (lab : List ℕ) (c : ℕ) := decide (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,5125,1440,533,1920,4181,2129,4194,90,4358,2696] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2)
  obtain ⟨c,hc⟩ := pickChecked ok hm [4183,6741,7701,7701,31765,31765,41143,32959,33975,41271,33087,35127,67895,198967,112693,96309,164215,131455,133495,164471,131711,135799,266871,1058039,4213239,34991,33967,34095,37167,35119,67887,198959,63533,133487,133487,135791,135791,135791,135791,266863,1058031,4213231] (by decide +kernel) (by decide +kernel)
  exact ⟨c, of_decide_eq_true hc⟩

theorem cell3 {lab : List ℕ} (hm : lab ∈ (((([2,1,1,1,2,2,1,1,1,3,2,1,1] : List ℕ).foldr (fun b rs => (List.range b).flatMap (fun x => rs.map (List.cons (x+1)))) ([[]] : List (List ℕ))).flatMap (fun w => let s := w.zipIdx.flatMap (fun q => List.replicate q.1 q.2); [s, s ++ [13]])).filter (fun L => ([12373,11777,11424,8618,10769,13600,10344,9733,10321] : List ℕ).all (fun s => 5*L.countP s.testBit < 2*L.length)))) :
    ∃ c : ℕ, (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,5125,1440,533,1920,4181,2129,4194,90,4358,2696] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2) := by
  let ok (lab : List ℕ) (c : ℕ) := decide (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,5125,1440,533,1920,4181,2129,4194,90,4358,2696] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2)
  obtain ⟨c,hc⟩ := pickChecked ok hm [4183,7701,7701,31765,31765,33975,33087,35127,67895,198967,96309,45355,39211,143979] (by decide +kernel) (by decide +kernel)
  exact ⟨c, of_decide_eq_true hc⟩

theorem cell4 {lab : List ℕ} (hm : lab ∈ (((([2,1,1,1,3,3,2,1,1,1,4,2,1] : List ℕ).foldr (fun b rs => (List.range b).flatMap (fun x => rs.map (List.cons (x+1)))) ([[]] : List (List ℕ))).flatMap (fun w => let s := w.zipIdx.flatMap (fun q => List.replicate q.1 q.2); [s, s ++ [13]])).filter (fun L => ([12373,11777,11424,8618,10769,13600,10344,9733,10321] : List ℕ).all (fun s => 5*L.countP s.testBit < 2*L.length)))) :
    ∃ c : ℕ, (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,5125,1440,533,1920,4181,2129,4194,90,4358,2696] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2) := by
  let ok (lab : List ℕ) (c : ℕ) := decide (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,5125,1440,533,1920,4181,2129,4194,90,4358,2696] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2)
  obtain ⟨c,hc⟩ := pickChecked ok hm [4183,6741,7701,41175,32991,33207,41143,32959,164279,131519,41271,33087,164663,131903,132671,164215,131455,164471,131711,164983,132223,57643,45355,230187,197423,198191,229995,135791,230507,140399] (by decide +kernel) (by decide +kernel)
  exact ⟨c, of_decide_eq_true hc⟩

theorem cell5 {lab : List ℕ} (hm : lab ∈ (((([3,1,1,1,1,3,1,1,1,2,2,3,2] : List ℕ).foldr (fun b rs => (List.range b).flatMap (fun x => rs.map (List.cons (x+1)))) ([[]] : List (List ℕ))).flatMap (fun w => let s := w.zipIdx.flatMap (fun q => List.replicate q.1 q.2); [s, s ++ [13]])).filter (fun L => ([12373,11777,11424,8618,10769,13600,10344,9733,10321] : List ℕ).all (fun s => 5*L.countP s.testBit < 2*L.length)))) :
    ∃ c : ℕ, (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,5125,1440,533,1920,4181,2129,4194,90,4358,2696] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2) := by
  let ok (lab : List ℕ) (c : ℕ) := decide (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,5125,1440,533,1920,4181,2129,4194,90,4358,2696] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2)
  obtain ⟨c,hc⟩ := pickChecked ok hm [4183,6741,49271,7701,50263,7701,49271,51287,49335,49335,31765,98487,229559,64533,31765,64533,63517,57643,201007,45355,209195,39211,205103,221483,205359,213551,176683,410159,160299,230487,181335,156759] (by decide +kernel) (by decide +kernel)
  exact ⟨c, of_decide_eq_true hc⟩

theorem cell6 {lab : List ℕ} (hm : lab ∈ (((([1,1,1,1,3,1,4,1,1,4,4,1] : List ℕ).foldr (fun b rs => (List.range b).flatMap (fun x => rs.map (List.cons (x+1)))) ([[]] : List (List ℕ))).flatMap (fun w => let s := w.zipIdx.flatMap (fun q => List.replicate q.1 q.2); [s, s ++ [12]])).filter (fun L => ([5637,6248,4181,7681,4522,5400,5141,7304,4186] : List ℕ).all (fun s => 5*L.countP s.testBit < 2*L.length)))) :
    ∃ c : ℕ, (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,517,2720,1045,1920,85,2113,90,98,278] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2) := by
  let ok (lab : List ℕ) (c : ℕ) := decide (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,517,2720,1045,1920,85,2113,90,98,278] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2)
  obtain ⟨c,hc⟩ := pickChecked ok hm [3157,95,215,223,223,479,479,479,991,991,991,991,183,191,447,447,959,959,959,383,895,895] (by decide +kernel) (by decide +kernel)
  exact ⟨c, of_decide_eq_true hc⟩

theorem cell7 {lab : List ℕ} (hm : lab ∈ (((([1,1,1,1,4,1,1,1,1,4,1,4] : List ℕ).foldr (fun b rs => (List.range b).flatMap (fun x => rs.map (List.cons (x+1)))) ([[]] : List (List ℕ))).flatMap (fun w => let s := w.zipIdx.flatMap (fun q => List.replicate q.1 q.2); [s, s ++ [12]])).filter (fun L => ([5637,6248,4181,7681,4522,5400,5141,7304,4186] : List ℕ).all (fun s => 5*L.countP s.testBit < 2*L.length)))) :
    ∃ c : ℕ, (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,517,2720,1045,1920,85,2113,90,98,278] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2) := by
  let ok (lab : List ℕ) (c : ℕ) := decide (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,517,2720,1045,1920,85,2113,90,98,278] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2)
  obtain ⟨c,hc⟩ := pickChecked ok hm [95,95,183,191,191,383,383,383,767,767,767,767] (by decide +kernel) (by decide +kernel)
  exact ⟨c, of_decide_eq_true hc⟩

theorem cell8 {lab : List ℕ} (hm : lab ∈ (((([1,1,3,1,3,1,3,1,1,3,2,3] : List ℕ).foldr (fun b rs => (List.range b).flatMap (fun x => rs.map (List.cons (x+1)))) ([[]] : List (List ℕ))).flatMap (fun w => let s := w.zipIdx.flatMap (fun q => List.replicate q.1 q.2); [s, s ++ [12]])).filter (fun L => ([5637,6248,4181,7681,4522,5400,5141,7304,4186] : List ℕ).all (fun s => 5*L.countP s.testBit < 2*L.length)))) :
    ∃ c : ℕ, (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,517,2720,1045,1920,85,2113,90,98,278] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2) := by
  let ok (lab : List ℕ) (c : ℕ) := decide (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,517,2720,1045,1920,85,2113,90,98,278] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2)
  obtain ⟨c,hc⟩ := pickChecked ok hm [95,3157,95,215,223,223,479,479,183,191,191,447,447,447,447,959,959,959,383,383,383,895,895,895,895,895,175,687,4527,447,959,959,1391,1391,9071,895,17263,895,2799,2799,1375,9055,2911,2783] (by decide +kernel) (by decide +kernel)
  exact ⟨c, of_decide_eq_true hc⟩

theorem cell9 {lab : List ℕ} (hm : lab ∈ (((([1,1,3,2,2,1,3,1,1,1,3,2] : List ℕ).foldr (fun b rs => (List.range b).flatMap (fun x => rs.map (List.cons (x+1)))) ([[]] : List (List ℕ))).flatMap (fun w => let s := w.zipIdx.flatMap (fun q => List.replicate q.1 q.2); [s, s ++ [12]])).filter (fun L => ([5637,6248,4181,7681,4522,5400,5141,7304,4186] : List ℕ).all (fun s => 5*L.countP s.testBit < 2*L.length)))) :
    ∃ c : ℕ, (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,517,2720,1045,1920,85,2113,90,98,278] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2) := by
  let ok (lab : List ℕ) (c : ℕ) := decide (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,517,2720,1045,1920,85,2113,90,98,278] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2)
  obtain ⟨c,hc⟩ := pickChecked ok hm [95,3157,215,223,479,183,191,447,959,175,687,4527,959,863,1887,2767,1759,2719,18079] (by decide +kernel) (by decide +kernel)
  exact ⟨c, of_decide_eq_true hc⟩

theorem cell10 {lab : List ℕ} (hm : lab ∈ (((([1,1,3,3,1,1,3,1,1,4,3,1] : List ℕ).foldr (fun b rs => (List.range b).flatMap (fun x => rs.map (List.cons (x+1)))) ([[]] : List (List ℕ))).flatMap (fun w => let s := w.zipIdx.flatMap (fun q => List.replicate q.1 q.2); [s, s ++ [12]])).filter (fun L => ([5637,6248,4181,7681,4522,5400,5141,7304,4186] : List ℕ).all (fun s => 5*L.countP s.testBit < 2*L.length)))) :
    ∃ c : ℕ, (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,517,2720,1045,1920,85,2113,90,98,278] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2) := by
  let ok (lab : List ℕ) (c : ℕ) := decide (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,517,2720,1045,1920,85,2113,90,98,278] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2)
  obtain ⟨c,hc⟩ := pickChecked ok hm [3157,95,215,223,223,479,479,479,447,447,959,959,959,129093,129093,175,863,863,1887,1887,1887,127117,127117,36127,11551] (by decide +kernel) (by decide +kernel)
  exact ⟨c, of_decide_eq_true hc⟩

theorem cell11 {lab : List ℕ} (hm : lab ∈ (((([1,1,4,3,1,1,2,1,1,3,1,3] : List ℕ).foldr (fun b rs => (List.range b).flatMap (fun x => rs.map (List.cons (x+1)))) ([[]] : List (List ℕ))).flatMap (fun w => let s := w.zipIdx.flatMap (fun q => List.replicate q.1 q.2); [s, s ++ [12]])).filter (fun L => ([5637,6248,4181,7681,4522,5400,5141,7304,4186] : List ℕ).all (fun s => 5*L.countP s.testBit < 2*L.length)))) :
    ∃ c : ℕ, (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,517,2720,1045,1920,85,2113,90,98,278] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2) := by
  let ok (lab : List ℕ) (c : ℕ) := decide (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,517,2720,1045,1920,85,2113,90,98,278] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2)
  obtain ⟨c,hc⟩ := pickChecked ok hm [95,95,215,223,447,175,687,447,9551,863,63565,63629,127117,1375,2911,2719,19103,5791,38175,11551,5439,10815] (by decide +kernel) (by decide +kernel)
  exact ⟨c, of_decide_eq_true hc⟩

theorem cell12 {lab : List ℕ} (hm : lab ∈ (((([2,1,1,2,2,1,2,1,1,4,2,2] : List ℕ).foldr (fun b rs => (List.range b).flatMap (fun x => rs.map (List.cons (x+1)))) ([[]] : List (List ℕ))).flatMap (fun w => let s := w.zipIdx.flatMap (fun q => List.replicate q.1 q.2); [s, s ++ [12]])).filter (fun L => ([5637,6248,4181,7681,4522,5400,5141,7304,4186] : List ℕ).all (fun s => 5*L.countP s.testBit < 2*L.length)))) :
    ∃ c : ℕ, (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,517,2720,1045,1920,85,2113,90,98,278] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2) := by
  let ok (lab : List ℕ) (c : ℕ) := decide (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,517,2720,1045,1920,85,2113,90,98,278] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2)
  obtain ⟨c,hc⟩ := pickChecked ok hm [95,3157,95,215,223,223,183,191,191,447,447,447,447,447,447,383,383,895,895,895,895,2219,25419,863,8923,17115,50891,1759,100043,1759] (by decide +kernel) (by decide +kernel)
  exact ⟨c, of_decide_eq_true hc⟩

theorem cell13 {lab : List ℕ} (hm : lab ∈ (((([2,1,2,3,1,1,3,1,1,2,3,2] : List ℕ).foldr (fun b rs => (List.range b).flatMap (fun x => rs.map (List.cons (x+1)))) ([[]] : List (List ℕ))).flatMap (fun w => let s := w.zipIdx.flatMap (fun q => List.replicate q.1 q.2); [s, s ++ [12]])).filter (fun L => ([5637,6248,4181,7681,4522,5400,5141,7304,4186] : List ℕ).all (fun s => 5*L.countP s.testBit < 2*L.length)))) :
    ∃ c : ℕ, (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,517,2720,1045,1920,85,2113,90,98,278] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2) := by
  let ok (lab : List ℕ) (c : ℕ) := decide (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,517,2720,1045,1920,85,2113,90,98,278] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2)
  obtain ⟨c,hc⟩ := pickChecked ok hm [95,3157,95,215,223,223,479,479,447,959,175,687,4527,447,959,959,9551,863,863,63565,1887,1887,127117,2219,25419,863,1887,1887,231051,12955,50843,34463,58651,101659,68895] (by decide +kernel) (by decide +kernel)
  exact ⟨c, of_decide_eq_true hc⟩

theorem cell14 {lab : List ℕ} (hm : lab ∈ (((([3,1,1,3,1,1,3,1,1,3,2,1] : List ℕ).foldr (fun b rs => (List.range b).flatMap (fun x => rs.map (List.cons (x+1)))) ([[]] : List (List ℕ))).flatMap (fun w => let s := w.zipIdx.flatMap (fun q => List.replicate q.1 q.2); [s, s ++ [12]])).filter (fun L => ([5637,6248,4181,7681,4522,5400,5141,7304,4186] : List ℕ).all (fun s => 5*L.countP s.testBit < 2*L.length)))) :
    ∃ c : ℕ, (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,517,2720,1045,1920,85,2113,90,98,278] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2) := by
  let ok (lab : List ℕ) (c : ℕ) := decide (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,517,2720,1045,1920,85,2113,90,98,278] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2)
  obtain ⟨c,hc⟩ := pickChecked ok hm [3157,95,215,223,223,479,479,447,447,959,129093,2219,25419,863,1887,1887,231051,127115,101655,199959] (by decide +kernel) (by decide +kernel)
  exact ⟨c, of_decide_eq_true hc⟩

theorem cell15 {lab : List ℕ} (hm : lab ∈ (((([3,1,4,3,3,1,1,1,1,2,1,4] : List ℕ).foldr (fun b rs => (List.range b).flatMap (fun x => rs.map (List.cons (x+1)))) ([[]] : List (List ℕ))).flatMap (fun w => let s := w.zipIdx.flatMap (fun q => List.replicate q.1 q.2); [s, s ++ [12]])).filter (fun L => ([5637,6248,4181,7681,4522,5400,5141,7304,4186] : List ℕ).all (fun s => 5*L.countP s.testBit < 2*L.length)))) :
    ∃ c : ℕ, (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,517,2720,1045,1920,85,2113,90,98,278] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2) := by
  let ok (lab : List ℕ) (c : ℕ) := decide (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([426,3585,2216,517,2720,1045,1920,85,2113,90,98,278] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2)
  obtain ⟨c,hc⟩ := pickChecked ok hm [95,95,183,191,191,383,383,383,767,175,687,1391,1391,2799,2799,9551,2767,2767,2767,133839,19151,5583,5583,5583,38287,1375,2783,2783,2719,19103,5535,5535,5535,11167,38175,11039,11039,11039,22303,2751,5439,11071,10815,22079,44607,2219,8923,17115,17883,34267,254987,12955,17823,42395,58651,35615,84763,84763,136991,25915,51771,169531,273983,339067,101143,84759,51767] (by decide +kernel) (by decide +kernel)
  exact ⟨c, of_decide_eq_true hc⟩

theorem cell16 {lab : List ℕ} (hm : lab ∈ (((([1,1,1,1,3,1,2,1,5,1,5,5] : List ℕ).foldr (fun b rs => (List.range b).flatMap (fun x => rs.map (List.cons (x+1)))) ([[]] : List (List ℕ))).flatMap (fun w => let s := w.zipIdx.flatMap (fun q => List.replicate q.1 q.2); [s, s ++ [12]])).filter (fun L => ([7297,4373,4552,6170,4714,5344,4888,5190,6312] : List ℕ).all (fun s => 5*L.countP s.testBit < 2*L.length)))) :
    ∃ c : ℕ, (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([618,385,2216,1029,1248,277,2065,534,3106,3201,792,836] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2) := by
  let ok (lab : List ℕ) (c : ℕ) := decide (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([618,385,2216,1029,1248,277,2065,534,3106,3201,792,836] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2)
  obtain ⟨c,hc⟩ := pickChecked ok hm [791,791,1813,1821,1821,3869,3869,3869,7965,7965,7965,7965,3797,3797,7893,7893,7893,1589,1591,3645,3645,7741,7741,7741,3135,7229,7229,7229,138301,7357,7357,15421,15421,15421,15421,15421,31805,31805,31805,64573,64573,64573,64573,3191,7293,7293,6263,6271,14461,14461,14461,30845,30845,63613,63613,63613] (by decide +kernel) (by decide +kernel)
  exact ⟨c, of_decide_eq_true hc⟩

theorem cell17 {lab : List ℕ} (hm : lab ∈ (((([1,1,1,1,4,1,2,2,2,1,2,2] : List ℕ).foldr (fun b rs => (List.range b).flatMap (fun x => rs.map (List.cons (x+1)))) ([[]] : List (List ℕ))).flatMap (fun w => let s := w.zipIdx.flatMap (fun q => List.replicate q.1 q.2); [s, s ++ [12]])).filter (fun L => ([7297,4373,4552,6170,4714,5344,4888,5190,6312] : List ℕ).all (fun s => 5*L.countP s.testBit < 2*L.length)))) :
    ∃ c : ℕ, (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([618,385,2216,1029,1248,277,2065,534,3106,3201,792,836] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2) := by
  let ok (lab : List ℕ) (c : ℕ) := decide (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([618,385,2216,1029,1248,277,2065,534,3106,3201,792,836] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2)
  obtain ⟨c,hc⟩ := pickChecked ok hm [791,791,1813,1821,1821,1559,3797,1589,1591,3645,3127,7229,7229,3135,7229,7229,7229,138301,6207,14525,6263,14461,6263,14461,12407,12415,28797,28797,28797,24823] (by decide +kernel) (by decide +kernel)
  exact ⟨c, of_decide_eq_true hc⟩

theorem cell18 {lab : List ℕ} (hm : lab ∈ (((([1,1,2,2,2,1,1,2,3,1,2,2] : List ℕ).foldr (fun b rs => (List.range b).flatMap (fun x => rs.map (List.cons (x+1)))) ([[]] : List (List ℕ))).flatMap (fun w => let s := w.zipIdx.flatMap (fun q => List.replicate q.1 q.2); [s, s ++ [12]])).filter (fun L => ([7297,4373,4552,6170,4714,5344,4888,5190,6312] : List ℕ).all (fun s => 5*L.countP s.testBit < 2*L.length)))) :
    ∃ c : ℕ, (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([618,385,2216,1029,1248,277,2065,534,3106,3201,792,836] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2) := by
  let ok (lab : List ℕ) (c : ℕ) := decide (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([618,385,2216,1029,1248,277,2065,534,3106,3201,792,836] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2)
  obtain ⟨c,hc⟩ := pickChecked ok hm [791,791,1813,1821,1821,3869,1559,1589,1591,3645,3127,7229,7229,15421,3645,6269,14461,1581,1583,3757,3119,7341,7341,15533,3183,6255,6255,14447,3407,7501,7501,7501,138573,15693,6479,14685,6351,14557,12495,12495,143567,12511,28893,28893,28893] (by decide +kernel) (by decide +kernel)
  exact ⟨c, of_decide_eq_true hc⟩

theorem cell19 {lab : List ℕ} (hm : lab ∈ (((([2,1,1,1,2,1,2,2,3,1,1,3] : List ℕ).foldr (fun b rs => (List.range b).flatMap (fun x => rs.map (List.cons (x+1)))) ([[]] : List (List ℕ))).flatMap (fun w => let s := w.zipIdx.flatMap (fun q => List.replicate q.1 q.2); [s, s ++ [12]])).filter (fun L => ([7297,4373,4552,6170,4714,5344,4888,5190,6312] : List ℕ).all (fun s => 5*L.countP s.testBit < 2*L.length)))) :
    ∃ c : ℕ, (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([618,385,2216,1029,1248,277,2065,534,3106,3201,792,836] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2) := by
  let ok (lab : List ℕ) (c : ℕ) := decide (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => (((([618,385,2216,1029,1248,277,2065,534,3106,3201,792,836] : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2)
  obtain ⟨c,hc⟩ := pickChecked ok hm [791,1813,1821,3869,1559,3797,1589,3127,7229,15421,7229,15421,6207,14525,811,3755,7851,51307,14459,12399,28795] (by decide +kernel) (by decide +kernel)
  exact ⟨c, of_decide_eq_true hc⟩

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H3_R5.H3 := by
 intro classify deeper V _ G order lo hi indep square pent pair degree allhost bad tri
 classical
 by_cases large : 5 ≤ {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < -(1/10 : ℝ)}.ncard
 · exact deeper V G large order lo hi indep square pent pair degree allhost bad tri
 have sm : {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < -(1/10 : ℝ)}.ncard ≤ 4 := by omega
 obtain ⟨t,tm,U,um,lab,hm,e,he⟩ := classify V G tri sm indep allhost
 have policy : ∃ c : ℕ, (let T := (Finset.univ : Finset (Fin lab.length)).filter (fun i => (c:ℕ).testBit i.val = true)
      T.card = lab.length / 2 ∧
      25 * (∑ i ∈ T, (T.filter (fun j => ((((t.1 : List ℕ)[lab.get i]?).getD 0).testBit (lab.get j) = true))).card) ≤ lab.length ^ 2) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at tm
  rcases tm with rfl | rfl | rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at um
    rcases um with rfl | rfl | rfl | rfl | rfl | rfl
    · exact cell0 hm
    · exact cell1 hm
    · exact cell2 hm
    · exact cell3 hm
    · exact cell4 hm
    · exact cell5 hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at um
    rcases um with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cell6 hm
    · exact cell7 hm
    · exact cell8 hm
    · exact cell9 hm
    · exact cell10 hm
    · exact cell11 hm
    · exact cell12 hm
    · exact cell13 hm
    · exact cell14 hm
    · exact cell15 hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at um
    rcases um with rfl | rfl | rfl | rfl
    · exact cell16 hm
    · exact cell17 hm
    · exact cell18 hm
    · exact cell19 hm
 obtain ⟨c,ok⟩ := policy
 obtain ⟨S,sz,pay⟩ := realizeModel G t.1 lab e (fun i j h => (he i j).mp h) c ok
 have impossible := bad (S : Set V) (by rw [Set.ncard_coe_finset, sz]; omega)
 omega
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R4
