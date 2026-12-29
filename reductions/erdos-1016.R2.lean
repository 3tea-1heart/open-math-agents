import OMAStatements.S_erdos_1016

namespace OMA.R_erdos_1016_R2
open Finset
open scoped Classical

/-- 大围长次三正则图中短圈的加权计数下界。 -/
def H1 : Prop :=
  ∀ (n m : ℕ) (a b : Fin m → Fin n) (A : (Fin m → ZMod 2) → SimpleGraph (Fin n)),
    (∀ e, a e ≠ b e) →
    (∀ i j, (a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j) → i = j) →
    (∀ x u v, (A x).Adj u v ↔ ∃ e, x e ≠ 0 ∧ (a e = u ∧ b e = v ∨ a e = v ∧ b e = u)) →
    let I (x : Fin m → ZMod 2) v := univ.filter fun e => x e ≠ 0 ∧ (a e = v ∨ b e = v)
    let U (x : Fin m → ZMod 2) := univ.filter fun v => ∃ e, x e ≠ 0 ∧ (a e = v ∨ b e = v)
    let C := {x : Fin m → ZMod 2 // x ≠ 0 ∧ (fun v => ∑ e, ((if a e = v then x e else 0) + (if b e = v then x e else 0))) = 0 ∧
      ((A x).induce (U x : Set (Fin n))).Connected ∧ ∀ v ∈ U x, (I x v).card = 2}
    ∀ s : ℕ, 26000 ≤ s → 7000*s ≤ 2^((s-1)/800) → (∀ v, (I 1 v).card ≤ 3) →
      (∀ u (p : (A 1).Walk u u), p.IsCycle → 2*s < p.length) →
      0 < n → n ≤ 2^(5*(s/2)+6) →
      (∑ v, (3 - ((I 1 v).card : ℝ))) * 2^(s/10) ≤ n →
      (1001/1000 : ℝ) < ∑ k ∈ Icc 1 (384*s),
        (Nat.card {x : C // (univ.filter fun e => x.val e ≠ 0).card = k} : ℝ) * (1/2)^k

/-- 由短圈计数得到三正则多重图删去标记顶点后的森林概率上界。 -/
def H2 : Prop :=
  (∀ (n m : ℕ) (a b : Fin m → Fin n) (A : (Fin m → ZMod 2) → SimpleGraph (Fin n)),
    (∀ e, a e ≠ b e) →
    (∀ i j, (a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j) → i = j) →
    (∀ x u v, (A x).Adj u v ↔ ∃ e, x e ≠ 0 ∧ (a e = u ∧ b e = v ∨ a e = v ∧ b e = u)) →
    let I (x : Fin m → ZMod 2) v := univ.filter fun e => x e ≠ 0 ∧ (a e = v ∨ b e = v)
    let U (x : Fin m → ZMod 2) := univ.filter fun v => ∃ e, x e ≠ 0 ∧ (a e = v ∨ b e = v)
    let C := {x : Fin m → ZMod 2 // x ≠ 0 ∧ (fun v => ∑ e, ((if a e = v then x e else 0) + (if b e = v then x e else 0))) = 0 ∧
      ((A x).induce (U x : Set (Fin n))).Connected ∧ ∀ v ∈ U x, (I x v).card = 2}
    ∀ s : ℕ, 26000 ≤ s → 7000*s ≤ 2^((s-1)/800) → (∀ v, (I 1 v).card ≤ 3) →
      (∀ u (p : (A 1).Walk u u), p.IsCycle → 2*s < p.length) →
      0 < n → n ≤ 2^(5*(s/2)+6) →
      (∑ v, (3 - ((I 1 v).card : ℝ))) * 2^(s/10) ≤ n →
      (1001/1000 : ℝ) < ∑ k ∈ Icc 1 (384*s),
        (Nat.card {x : C // (univ.filter fun e => x.val e ≠ 0).card = k} : ℝ) * (1/2)^k) →
  ∀ (n m : ℕ) (a b : Fin m → Fin n) (G : SimpleGraph (Fin n)),
    (∀ u v, G.Adj u v ↔ u ≠ v ∧ ∃ e, a e = u ∧ b e = v ∨ a e = v ∧ b e = u) →
    G.Connected → (∀ v, (univ.filter fun e => a e = v).card + (univ.filter fun e => b e = v).card = 3) →
    ∀ K : Submodule (ZMod 2) (Fin m → ZMod 2),
    (∀ x, x ∈ K ↔ (fun v => ∑ e, ((if a e = v then x e else 0) + (if b e = v then x e else 0))) = 0) →
    let r := Module.finrank (ZMod 2) K
    letI := Fintype.ofFinite K
    ∀ s : ℕ, 26000 ≤ s → 2^(5*(s/2)) ≤ r → r < 2^(5*(s/2)+5) →
    ∀ P : Finset (Fin n), P.card ≤ 2^(s/8+1) →
    ((univ.filter fun x : K => ∀ y : K,
      (∀ e, y.val e ≠ 0 → a e ∉ P ∧ b e ∉ P ∧ x.val e ≠ 0) → y.val = 0).card : ℝ) /
        2^r ≤ 1/2 + 1/2^(s/8+1)

/-- 将多重图上的界转移到一般简单图，允许删去指定的边。 -/
def H3 : Prop :=
  (∀ (n m : ℕ) (a b : Fin m → Fin n) (G : SimpleGraph (Fin n)),
    (∀ u v, G.Adj u v ↔ u ≠ v ∧ ∃ e, a e = u ∧ b e = v ∨ a e = v ∧ b e = u) →
    G.Connected → (∀ v, (univ.filter fun e => a e = v).card + (univ.filter fun e => b e = v).card = 3) →
    ∀ K : Submodule (ZMod 2) (Fin m → ZMod 2),
    (∀ x, x ∈ K ↔ (fun v => ∑ e, ((if a e = v then x e else 0) + (if b e = v then x e else 0))) = 0) →
    let r := Module.finrank (ZMod 2) K
    letI := Fintype.ofFinite K
    ∀ s : ℕ, 26000 ≤ s → 2^(5*(s/2)) ≤ r → r < 2^(5*(s/2)+5) →
    ∀ P : Finset (Fin n), P.card ≤ 2^(s/8+1) →
    ((univ.filter fun x : K => ∀ y : K,
      (∀ e, y.val e ≠ 0 → a e ∉ P ∧ b e ∉ P ∧ x.val e ≠ 0) → y.val = 0).card : ℝ) /
        2^r ≤ 1/2 + 1/2^(s/8+1)) →
  ∀ (n m : ℕ) (a b : Fin m → Fin n) (A : (Fin m → ZMod 2) → SimpleGraph (Fin n)),
    (∀ e, a e ≠ b e) →
    (∀ i j, (a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j) → i = j) →
    (∀ x u v, (A x).Adj u v ↔ ∃ e, x e ≠ 0 ∧ (a e = u ∧ b e = v ∨ a e = v ∧ b e = u)) →
    ∀ K : Submodule (ZMod 2) (Fin m → ZMod 2),
    (∀ x, x ∈ K ↔ (fun v => ∑ e, ((if a e = v then x e else 0) + (if b e = v then x e else 0))) = 0) →
    let r := Module.finrank (ZMod 2) K
    letI := Fintype.ofFinite K
    ∀ s : ℕ, 26000 ≤ s → 2^(5*(s/2)) ≤ r → r < 2^(5*(s/2)+5) →
    ∀ W : Finset (Fin m), W.card ≤ 2^(s/8+1) →
    ((univ.filter fun x : K => (A (fun e => if _h : e ∈ W then 0 else x.val e)).IsAcyclic).card : ℝ) /
      2^r ≤ 1/2 + 1/2^(s/8+1)

/-- 由森林概率上界递推得到常数为 7 的泛圈图边数下界。 -/
def H4 : Prop :=
  (∀ (n m : ℕ) (a b : Fin m → Fin n) (A : (Fin m → ZMod 2) → SimpleGraph (Fin n)),
    (∀ e, a e ≠ b e) →
    (∀ i j, (a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j) → i = j) →
    (∀ x u v, (A x).Adj u v ↔ ∃ e, x e ≠ 0 ∧ (a e = u ∧ b e = v ∨ a e = v ∧ b e = u)) →
    ∀ K : Submodule (ZMod 2) (Fin m → ZMod 2),
    (∀ x, x ∈ K ↔ (fun v => ∑ e, ((if a e = v then x e else 0) + (if b e = v then x e else 0))) = 0) →
    let r := Module.finrank (ZMod 2) K
    letI := Fintype.ofFinite K
    ∀ s : ℕ, 26000 ≤ s → 2^(5*(s/2)) ≤ r → r < 2^(5*(s/2)+5) →
    ∀ W : Finset (Fin m), W.card ≤ 2^(s/8+1) →
    ((univ.filter fun x : K => (A (fun e => if _h : e ∈ W then 0 else x.val e)).IsAcyclic).card : ℝ) /
      2^r ≤ 1/2 + 1/2^(s/8+1)) →
  ∀ n : ℕ, 3 ≤ n → ∀ G : SimpleGraph (Fin n), OMA.S_erdos_1016.IsPancyclic G →
      (n : ℝ) + Real.logb 2 n + OMA.S_erdos_1016.logStar n - 7 ≤ G.edgeSet.ncard

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_erdos_1016.main := by
  intro h₁ h₂ h₃ h₄
  exact ⟨7, h₄ (h₃ (h₂ h₁))⟩

end OMA.R_erdos_1016_R2
