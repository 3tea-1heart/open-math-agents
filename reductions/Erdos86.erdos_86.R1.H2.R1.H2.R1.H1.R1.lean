import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! A balanced face tree obstruction for square-free cubes.

If the extremal density stays above one half, let p be its infimum.
Maximize the excess of average degree over (p-r) times dimension on
long finite prefixes. These records have no cheap coordinate deletion.
The face sum forces most deletions to cost almost exactly p, even
when we must retain both children and repeat to any fixed depth.
The remaining H3 only tests such trees rooted at exact maximizers.
-/
open SimpleGraph Finset
open scoped Classical

namespace OMA.R_Erdos86_erdos_86_R1_H2_R1_H2_R1_H1_R1

-- Count corners against present-missing wedges.
def H1 : Prop :=
  let valid {n : ℕ} (G : SimpleGraph (Fin n → Bool)) :=
    G ≤ hypercube n ∧ ¬cycleGraph 4 ⊑ G
  let mean {n : ℕ} (G : SimpleGraph (Fin n → Bool)) :=
    2 * (G.edgeSet.ncard : ℝ) / 2 ^ n
  ∀ n : ℕ, ∀ G : SimpleGraph (Fin n → Bool), valid G →
    3 * mean G ≤ 2 * (n : ℝ) + 1

-- Near maximizers have additive error e in average degree, independent of
-- dimension. At each of t levels all but an e fraction of the coordinates
-- must give two near maximizers and both drops must be within e of p.
def H2 : Prop :=
  let valid {n : ℕ} (G : SimpleGraph (Fin n → Bool)) :=
    G ≤ hypercube n ∧ ¬cycleGraph 4 ⊑ G
  let mean {n : ℕ} (G : SimpleGraph (Fin n → Bool)) :=
    2 * (G.edgeSet.ncard : ℝ) / 2 ^ n
  let layer {n : ℕ} (G : SimpleGraph (Fin (n+1) → Bool)) (i : Fin (n+1)) (b : Bool) :=
    G.comap (i.insertNth (α := fun _ => Bool) b)
  let near (p e : ℝ) {n : ℕ} (G : SimpleGraph (Fin n → Bool)) :=
    ∀ m ≤ n, ∀ J : SimpleGraph (Fin m → Bool), valid J →
      mean J + (p - e) * ((n : ℝ) - m) ≤ mean G + e
  let balanced (p e : ℝ) := Nat.rec
    (motive := fun _ => (n : ℕ) → SimpleGraph (Fin n → Bool) → Prop)
    (fun _ G => near p e G)
    (fun _ prev n => Nat.casesOn (motive := fun m => SimpleGraph (Fin m → Bool) → Prop) n
      (fun _ => False)
      (fun m G => near p e G ∧
        ∃ S : Finset (Fin (m+1)), ((m : ℝ) + 1) - S.card ≤ e * (m + 1 : ℝ) ∧
          ∀ i ∈ S, ∀ b : Bool, |mean G - mean (layer G i b) - p| ≤ e ∧
            prev m (layer G i b)))
  ∀ c : ℝ, 1/2 < c →
  (∀ n : ℕ, 0 < n → ∃ G : SimpleGraph (Fin n → Bool), valid G ∧ c * n < mean G) →
  ∃ p : ℝ, c ≤ p ∧
    (∀ n : ℕ, 0 < n → ∃ G : SimpleGraph (Fin n → Bool), valid G ∧ p * n ≤ mean G) ∧
    ∀ e : ℝ, 0 < e → ∀ t N : ℕ, ∃ n ≥ N, ∃ G : SimpleGraph (Fin n → Bool),
      valid G ∧ (∀ J : SimpleGraph (Fin n → Bool), valid J → mean J ≤ mean G) ∧
      balanced p e t n G

-- Only this obstruction remains. It suffices to break balance at ONE fixed
-- depth and tolerance per p. Arbitrary graphs and even maximizers with too
-- many unequal splits at some required level need no edge bound.
def H3 : Prop :=
  let valid {n : ℕ} (G : SimpleGraph (Fin n → Bool)) :=
    G ≤ hypercube n ∧ ¬cycleGraph 4 ⊑ G
  let mean {n : ℕ} (G : SimpleGraph (Fin n → Bool)) :=
    2 * (G.edgeSet.ncard : ℝ) / 2 ^ n
  let layer {n : ℕ} (G : SimpleGraph (Fin (n+1) → Bool)) (i : Fin (n+1)) (b : Bool) :=
    G.comap (i.insertNth (α := fun _ => Bool) b)
  let near (p e : ℝ) {n : ℕ} (G : SimpleGraph (Fin n → Bool)) :=
    ∀ m ≤ n, ∀ J : SimpleGraph (Fin m → Bool), valid J →
      mean J + (p - e) * ((n : ℝ) - m) ≤ mean G + e
  let balanced (p e : ℝ) := Nat.rec
    (motive := fun _ => (n : ℕ) → SimpleGraph (Fin n → Bool) → Prop)
    (fun _ G => near p e G)
    (fun _ prev n => Nat.casesOn (motive := fun m => SimpleGraph (Fin m → Bool) → Prop) n
      (fun _ => False)
      (fun m G => near p e G ∧
        ∃ S : Finset (Fin (m+1)), ((m : ℝ) + 1) - S.card ≤ e * (m + 1 : ℝ) ∧
          ∀ i ∈ S, ∀ b : Bool, |mean G - mean (layer G i b) - p| ≤ e ∧
            prev m (layer G i b)))
  ∀ p : ℝ, 1/2 < p → p ≤ 2/3 →
  ∃ e : ℝ, 0 < e ∧ ∃ t N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n → Bool),
    valid G → (∀ J : SimpleGraph (Fin n → Bool), valid J → mean J ≤ mean G) →
    ¬ balanced p e t n G

theorem main : H1 → H2 → H3 → OMA.R_Erdos86_erdos_86_R1_H2_R1_H2_R1.H1 := by
  intro path extract obstruction δ hd
  let valid {n : ℕ} (G : SimpleGraph (Fin n → Bool)) :=
    G ≤ hypercube n ∧ ¬cycleGraph 4 ⊑ G
  let mean {n : ℕ} (G : SimpleGraph (Fin n → Bool)) :=
    2 * (G.edgeSet.ncard : ℝ) / 2 ^ n
  by_contra h
  have high (n : ℕ) (hn : 0 < n) : ∃ G : SimpleGraph (Fin n → Bool),
      valid G ∧ (1/2 + δ) * n < mean G := by
    obtain _ | m := n
    · omega
    by_contra! none
    let x := (1/2 + δ) * ((m : ℝ) + 1) * 2^m
    refine h ⟨m, ⌊x⌋₊, Nat.floor_le (by unfold x; positivity), ?_⟩
    intro G sub fr
    apply Nat.le_floor
    have z := none G ⟨sub,fr⟩
    unfold mean at z
    rw [div_le_iff₀ (by positivity), pow_succ, Nat.cast_succ] at z
    unfold x
    linarith
  obtain ⟨p,hp,lower,tree⟩ := extract _ (by linarith : (1:ℝ)/2 < 1/2+δ) high
  have cap : p ≤ 2/3 := by
    by_contra! hbig
    obtain ⟨n,hn⟩ := exists_nat_gt (1 / (3*p-2))
    have pos : 0 < 3*p-2 := by linarith
    have hn' : 0 < n := by exact_mod_cast lt_trans (by positivity : (0:ℝ) < 1 / (3*p-2)) hn
    obtain ⟨G,v,z⟩ := lower n hn'
    linarith [path n G v, (div_lt_iff₀ pos).mp hn]
  obtain ⟨e,he,t,N,stop⟩ := obstruction p (by linarith) cap
  obtain ⟨n,hn,G,v,opt,bal⟩ := tree e he t N
  exact stop n hn G v opt bal

end OMA.R_Erdos86_erdos_86_R1_H2_R1_H2_R1_H1_R1
