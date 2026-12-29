import OMAReductions.R_opg_erdos_szekeres_conjecture_R3_H2_R2

-- Credit: @qixingyiguan
namespace OMA.R_opg_erdos_szekeres_conjecture_R3_H2_R2_H1_R1

/-- Realize lexicographic order by a single projection, without any
general position or lattice requirement. -/
def H1 : Prop :=
  let Pt := EuclideanSpace ℝ (Fin 2)
  ∀ Z : Finset Pt, Z.card = 33 →
    ∃ (p : Fin 33 → Pt) (M : ℝ), 0 < M ∧ (∀ i, p i ∈ Z) ∧
      (∀ i j, i < j → p i 0 < p j 0 ∨ (p i 0 = p j 0 ∧ p i 1 < p j 1)) ∧
      StrictMono (fun i => M * p i 0 + p i 1)

/-- A local pattern of nine determinant signs on two scalar arrays.
Only the pivot must precede the other six indices. -/
def H2 : Prop :=
  ∀ x y : Fin 33 → ℝ, StrictMono x →
    let T := fun i j k : Fin 33 =>
      (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)
    (∀ i j k, i < j → j < k → T i j k ≠ 0) →
    ∃ a b c d e f g : Fin 33,
      a < b ∧ a < c ∧ a < d ∧ a < e ∧ a < f ∧ a < g ∧
      0 < T a b c ∧ 0 < T a c d ∧ 0 < T a d e ∧ 0 < T a e f ∧ 0 < T a f g ∧
      0 < T b c d ∧ 0 < T c d e ∧ 0 < T d e f ∧ 0 < T e f g

theorem main : H1 → H2 → OMA.R_opg_erdos_szekeres_conjecture_R3_H2_R2.H1 := by
  intro label pattern Z grid size ranked
  obtain ⟨r,hr⟩ := ranked
  obtain ⟨p,M,hM,mem,lex,mono⟩ := label Z size
  let x := fun i => M * p i 0 + p i 1
  let y := fun i => p i 1
  let T := fun i j k : Fin 33 =>
    (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)
  let D := fun i j k : Fin 33 =>
    (p j 0 - p i 0) * (p k 1 - p i 1) - (p j 1 - p i 1) * (p k 0 - p i 0)
  have scale (i j k) : T i j k = D i j k * M := by
    dsimp [T, D, x, y]
    ring
  have diff {i j} (h : i < j) : p i ≠ p j := by
    intro eq
    exact (mono h).ne (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => M * z 0 + z 1) eq)
  have nz (i j k) (ij : i < j) (jk : j < k) : T i j k ≠ 0 := by
    rw [scale]
    refine mul_ne_zero ?_ hM.ne'
    intro zero
    exact grid.1 _ (mem i) _ (mem j) _ (mem k) (diff ij) (diff jk) (diff (ij.trans jk))
      (LatticeOrderType.collinear_of_orient_zero (diff ij) zero)
  have back {i j k} (h : 0 < T i j k) : 0 < D i j k := by
    rw [scale] at h
    exact pos_of_mul_pos_left h hM.le
  obtain ⟨a,b,c,d,e,f,g,ab,ac,ad,ae,af,ag,bc,cd,de,ef,fg,u,v,w,t⟩ :=
    pattern x y mono nz
  have state (i j : Fin 33) := hr (p a) (mem a) (p i) (mem i) (p j) (mem j)
  obtain ⟨lo,_,s₁⟩ := state b c (lex a b ab) (lex a c ac) (back bc)
  have h₁ := s₁ (p d) (mem d) (lex a d ad) (back cd) (back u)
  have h₂ := (state c d (lex a c ac) (lex a d ad) (back cd)).2.2
    (p e) (mem e) (lex a e ae) (back de) (back v)
  have h₃ := (state d e (lex a d ad) (lex a e ae) (back de)).2.2
    (p f) (mem f) (lex a f af) (back ef) (back w)
  have h₄ := (state e f (lex a e ae) (lex a f af) (back ef)).2.2
    (p g) (mem g) (lex a g ag) (back fg) (back t)
  have hi := (state f g (lex a f af) (lex a g ag) (back fg)).2.1
  omega

end OMA.R_opg_erdos_szekeres_conjecture_R3_H2_R2_H1_R1
