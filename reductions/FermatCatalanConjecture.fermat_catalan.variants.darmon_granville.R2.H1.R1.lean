import OMAReductions.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2

namespace OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1

open Filter Real NumberField
open scoped Kronecker Classical

/- 用矩阵及其系数直接描述证书，使构造与排除证书的两端可以分别使用自己的表示。 -/
lemma probeSet {R C : Type} (fee h : ℝ) :
    ∃ S : Set (Fin 3 → Matrix R C ℤ), ∀ M, M ∈ S ↔
      (∀ i r c, |(M i r c:ℝ)| ≤ exp (3*h)) ∧
      (∃ d:Fin 3 → ℕ,(∀ i,0 < d i) ∧
        (Pairwise fun i j => (d i).Coprime (d j)) ∧
        (∀ i r c,(d i:ℤ) ∣ M i r c) ∧
        ∀ r c, |(M 0 r c:ℝ)| ≤ exp ((∑ i,log (d i)) - fee)) ∧
      ∀ i ≠ 0, ∀ r c c',M 0 r c*M i r c' = 0 :=
  ⟨_,fun _ => Iff.rfl⟩

open MvPolynomial in
lemma jetSet {I X R C' : Type} [Fintype R] [DecidableEq C'] {p s : ℕ} [Fact p.Prime]
    (z : I → X → ℤ) (M : I → Fin 3 → Matrix R C' (ZMod p)) (D r : ℝ) :
    ∃ S : Set I, ∀ t, t ∈ S ↔
      let A := MvPolynomial (X × Fin s) (ZMod p)
      let w (u : X × Fin s) := (p:ℝ)^u.2.val
      let J (i:I) (f g:A) :=
        let y (x:X) : TruncatedWittVector p s A :=
          (z i x : TruncatedWittVector p s A) +
          TruncatedWittVector.mk p (fun j => MvPolynomial.X (x,j))
        ∀ m ∈ (aeval (fun u : X × Fin s => (y u.1).coeff u.2) (f-g)).support,
          r < Finsupp.weight w m
      ∃ G:Matrix C' R A,
        (∀ c a, ∀ m ∈ (G c a).support, Finsupp.weight w m ≤ D) ∧
        (∀ i l c c',J i ((G*(M i 0).map (C (σ := X × Fin s))) c c')
          ((G*(M i l).map (C (σ := X × Fin s))) c c')) ∧
        ∀ c c',J t ((G*(M t 0).map (C (σ := X × Fin s))) c c')
          ((1:Matrix C' C' A) c c') :=
  ⟨_,fun _ => Iff.rfl⟩

def H1 : Prop :=
  FermatCatalanConjecture.FermatCatalanSet.Infinite →
  ∃ (S:ℝ) (n:ℕ), 10^10 ≤ S ∧ 1 ≤ n ∧
    let N := ⌈exp (1000*n*S^200)⌉₊
    let gap : ℝ := 1+64*↑⌈exp (100*n*S^200)⌉₊/(1/S)
    ∃ (s:ℕ) (X:Type) (_:Fintype X) (_:DecidableEq X) (_:Nonempty X)
      (Q:ℕ) (k:ℝ) (z:Fin N → X → ℤ) (h:Fin N → ℝ),
      ↑s = S ∧ 10^6 ≤ s ∧ 2 ≤ Q ∧ (∃ l:ℕ,Q = 2^l) ∧
      Fintype.card X ≤ Q ∧ Q^2 ∣ n ∧ exp (S^225) ≤ k ∧
      (∀ i,k^2 ≤ h i) ∧ (∀ i,k*log (Fintype.card X) ≤ h i) ∧
      (∀ i j,i < j → gap*h i ≤ h j) ∧
      (∀ i x, |(z i x:ℝ)| ≤ exp (2*h i/k)) ∧
      ∃ u:ℕ, ∃ᶠ T:ℕ in atTop,
        ∃ (R C:Type) (_:Fintype R) (_:Fintype C) (_:DecidableEq C)
          (_:Nonempty R) (_:Nonempty C) (M:Fin N → Fin 3 → Matrix R C ℤ),
          Fintype.card R ≤ T^u ∧ Fintype.card C ≤ T^u ∧
          log (Fintype.card R) ≤ n+log (Fintype.card C) ∧
          (∀ i,M i ∈ (probeSet (1/S*(T*h i)) (T*h i)).choose) ∧
          ∃ᶠ p:ℕ in atTop, ∃ _:Fact p.Prime, ∀ t,
            t ∈ (jetSet (p:=p) (s:=s) z (fun i l => (M i l).map Int.cast)
              (S^2*(T*(p:ℝ)^(s-1))) (1/S^3*(T*(p:ℝ)^(s-1)))).choose


/- 剩余域中允许稀疏错误的解码器和低秩分解。 -/
lemma residueSet {R C D U W : Type} [Fintype R] [DecidableEq C] [Fintype D]
    {N n : ℕ} (S : ℝ) (a : D → U) (b : D → W)
    (L : Fin N → Fin n → Matrix D D ℤ) (M : Fin N → Fin 3 → Matrix R C ℤ) (e:ℕ) :
    ∃ A : Set ℕ, ∀ p, p ∈ A ↔
      ∃ (_:Fact p.Prime) (V B:Type) (_:Fintype V) (_:Fintype B)
        (_:DecidableEq V) (_:DecidableEq B) (_:Nonempty V) (_:Nonempty B)
        (prj:Matrix B V (ZMod p)) (x:U → Matrix V B (ZMod p))
        (y:Fin N → Fin n → W → Matrix V B (ZMod p)),
        Fintype.card V ≤ p^e ∧ log (Fintype.card V) ≤ S^5+log (Fintype.card B) ∧
        (∀ u,prj*x u = 1) ∧ (∀ i j w,prj*y i j w = 1) ∧
        (∀ j, ∃ E F : Fin N → Matrix (D × V) (D × B) (ZMod p),
          (∀ i, Matrix.of (fun (d,v) (f,t) => (L i j d f:ZMod p)*
            (x (a f) v t - y i j (b d) v t)) = E i + F i) ∧
          ((Matrix.of (fun z t => E z.1 z.2 t) :
            Matrix (Fin N × (D × V)) (D × B) (ZMod p)).rank:ℝ)
            ≤ exp (-(1/S^5)*S^200)*Fintype.card (D × B) ∧
          ∀ i, ((F i).rank:ℝ) ≤ exp (-(S^11)*S^200)*Fintype.card (D × B)) ∧
        ∀ (t:Fin N) (m:Fin n → W),
          ∃ g : Matrix ((Fin n → B) × C) ((Fin n → V) × R) (ZMod p),
            ∀ (i:Fin N) (P:Fin n → Matrix V B (ZMod p)) (J:Finset (Fin n)),
              (J.card:ℝ) ≤ 1/S^10*n → (∀ j ∉ J,P j = y i j (m j)) →
              let Q : Matrix (Fin n → V) (Fin n → B) (ZMod p) :=
                Matrix.of fun u v => ∏ j,P j (u j) (v j)
              let A (l:Fin 3) := (M i l).map (Int.cast : ℤ → ZMod p)
              (∀ l,g*(Q ⊗ₖ (A 0 - A l)) = 0) ∧
              (i = t → g*(Q ⊗ₖ A 0) =
                (Matrix.of (fun (u v : Fin n → B) => ∏ j,(prj*P j) (u j) (v j)))
                ⊗ₖ (1:Matrix C C (ZMod p))) :=
  ⟨_,fun _ => Iff.rfl⟩

lemma attainable (S:ℝ) (n:ℕ) :
    ∃ A:Set ℝ, ∀ h₀, h₀ ∈ A ↔
      let N := ⌈exp (1000*n*S^200)⌉₊
      let gap : ℝ := 1+64*↑⌈exp (100*n*S^200)⌉₊/(1/S)
      ∃ (R C D U W:Type) (_:Fintype R) (_:Fintype C) (_:Fintype D) (_:Fintype U) (_:Fintype W)
        (_:DecidableEq C) (_:DecidableEq D)
        (_:Nonempty R) (_:Nonempty C) (_:Nonempty D) (_:Nonempty U) (_:Nonempty W)
        (h:Fin N → ℝ) (M:Fin N → Fin 3 → Matrix R C ℤ)
        (a:D → U) (b:D → W) (L:Fin N → Fin n → Matrix D D ℤ),
        (∀ i,0 < h i) ∧ (∀ i j,i < j → gap*h i ≤ h j) ∧
        log (Fintype.card R) ≤ n+log (Fintype.card C) ∧
        (∀ i,M i ∈ (probeSet (1/S*h i) (h i)).choose) ∧
        (∀ u v,Nat.card {j // a j = u} = Nat.card {j // a j = v}) ∧
        (∀ u v,Nat.card {j // b j = u} = Nat.card {j // b j = v}) ∧
        log (Fintype.card U) ≤ S^200 ∧ log (Fintype.card W) ≤ S^20*S^200 ∧
        (∀ i j,(L i j).det ≠ 0) ∧
        (∀ i j y x, |(L i j y x:ℝ)| ≤ exp (1/S*h i/(4*n))) ∧
        (∀ i,h₀*(1+log (Fintype.card R)+log (Fintype.card C)+log (Fintype.card D)) ≤ h i) ∧
        ∃ e:ℕ, ∃ᶠ p:ℕ in atTop,p ∈ (residueSet S a b L M e).choose :=
  ⟨_,fun _ => Iff.rfl⟩

/- 张量坐标分解及其限制关系。用坐标等价关系表述，以便分别处理几何与算术估计。 -/
lemma layouts (S X : Type) :
    ∃ A : Set (S → X → X → Prop), ∀ r, r ∈ A ↔
      (∀ s,Equivalence (r s)) ∧
      (∀ x y,(∀ s,r s x y) → x = y) ∧
      ∀ (_:X) (f:S → X),∃ x,∀ s,r s x (f s) :=
  ⟨_,fun _ => Iff.rfl⟩

lemma restrictions {S X Y : Type} (L:S → X → X → Prop) (M:S → Y → Y → Prop)
    (T:X → ℂ) :
    ∃ A : Set (Y → ℂ), ∀ U, U ∈ A ↔
      ∃ f:X × Y → ℂ,
        (∃ (s:Finset S) (c:ℂ) (g:S → X × Y → ℂ),
          (∀ i,∀ x y:X × Y,L i x.1 y.1 ∧ M i x.2 y.2 → g i x = g i y) ∧
          ∀ x,f x = c * ∏ i ∈ s,g i x) ∧ ∀ y,U y = ∑ᶠ x,T x*f (x,y) :=
  ⟨_,fun _ => Iff.rfl⟩

lemma profiles (P : Type) :
    ∃ A:Set (∀ X:Type,(P → X → X → Prop) → (X → ℂ) → ℝ), ∀ v, v ∈ A ↔
    (∀ {X:Type} [Finite X] [Nonempty X] (L) (_:L ∈ (layouts P X).choose) (T),0 ≤ v X L T) ∧
    (∀ {X:Type} [Finite X] [Nonempty X] (L) (_:L ∈ (layouts P X).choose),v X L 0 = 0) ∧
    (∀ {X Y:Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      (L) (_:L ∈ (layouts P X).choose) (M) (_:M ∈ (layouts P Y).choose) (T U),
      U ∈ (restrictions L M T).choose → v Y M U ≤ v X L T) ∧
    (∀ {I:Type} [Fintype I] {X:I → Type} [∀ i,Finite (X i)] [∀ i,Nonempty (X i)]
      (L:∀ i,P → X i → X i → Prop) (_:∀ i,L i ∈ (layouts P (X i)).choose)
      (T:∀ i,X i → ℂ), v (∀ i,X i) (fun s x y => ∀ i,L i s (x i) (y i))
        (fun x => ∏ i,T i (x i)) = ∏ i,v (X i) (L i) (T i)) ∧
    ∀ s:Finset P, ∃ c:ℝ,0 ≤ c ∧
      ∀ {X:Type} [Finite X] [Nonempty X] (L) (_:L ∈ (layouts P X).choose),
        {a | ∃ x y, ¬ L a x y} ⊆ (s:Set P) →
        ∀ {I:Type} [Fintype I] [Nonempty I] (T:I → X → ℂ),∃ i,
          v X L (∑ i,T i) ≤ v X L (T i)*2^(c*Real.logb 2 (Nat.card I)) :=
  ⟨_,fun _ => Iff.rfl⟩

lemma planeProfiles :
    let P := EuclideanSpace ℝ (Fin 2)
    ∃ A:Set (∀ X:Type,(P → X → X → Prop) → (X → ℂ) → ℝ), ∀ v, v ∈ A ↔
      v ∈ (profiles P).choose ∧
      (∀ a b:P, let s : Finset P := {a,b}
        Real.logb 2 (v (↥s → Bool) (fun t x y => ∀ i:s,t = i.val → x i = y i)
          (fun x => if ∀ i j,x i = x j then 1 else 0)) = dist a b) ∧
      ∀ {S X:Type} [Finite X] [Nonempty X] (L) (_:L ∈ (layouts S X).choose) (T:X → ℂ)
        (p q:S → P) {a b:ℝ},0 ≤ a → 0 ≤ b →
        let f (g:S → P) := Real.logb 2 (v X (fun t x y => ∀ i,g i = t → L i x y) T)
        f (fun i => a • p i+b • q i) ≤ a*f p+b*f q :=
  ⟨_,fun _ => Iff.rfl⟩

lemma heightProfiles :
    let P := EuclideanSpace ℝ (Fin 2)
    ∃ A:Set (∀ X:Type,(P → X → X → Prop) → (X → ℂ) → ℝ), ∀ v, v ∈ A ↔
      v ∈ planeProfiles.choose ∧
      ∀ {X:Type} [Fintype X] [Nonempty X] (L) (_:L ∈ (layouts P X).choose) (T:X → ℚ),
        T ≠ 0 → (∀ i,IsIntegral ℤ (T i)) →
        ∀ (a:(ℚ →+* ℂ) → ℝ) (b δ:ℝ),0 < δ → ∑ σ,(a σ+b) < 0 →
          ¬ ∀ᶠ n:ℕ in atTop,
            let Cheap (E:(Fin n → X) → ℚ) :=
              v (Fin n → X) (fun s x y => ∀ i,L s (x i) (y i))
                ((Rat.castHom ℂ) ∘ ((fun x : Fin n → X => ∏ i,T (x i)) - E)) ≤
              Real.exp (n*(Real.log (v X L ((Rat.castHom ℂ) ∘ T)) - δ))
            (∀ σ:ℚ →+* ℂ, ∃ E,Cheap E ∧ ‖WithLp.toLp 2 (σ ∘ E)‖ ≤ exp (n*a σ)) ∧
            (∃ E,Cheap E ∧ ∃ (k:ℤ) (d:ℕ),Odd d ∧ (2:ℝ)^(-k) ≤ exp (n*b) ∧
              ∀ i,IsIntegral ℤ (E i*2^(-k)*d:ℚ)) :=
  ⟨_,fun _ => Iff.rfl⟩

def H2 : Prop :=
  (∃ (S:ℝ) (n:ℕ), 10^10 ≤ S ∧ 1 ≤ n ∧
    let N := ⌈exp (1000*n*S^200)⌉₊
    let gap : ℝ := 1+64*↑⌈exp (100*n*S^200)⌉₊/(1/S)
    ∃ (s:ℕ) (X:Type) (_:Fintype X) (_:DecidableEq X) (_:Nonempty X)
      (Q:ℕ) (k:ℝ) (z:Fin N → X → ℤ) (h:Fin N → ℝ),
      ↑s = S ∧ 10^6 ≤ s ∧ 2 ≤ Q ∧ (∃ l:ℕ,Q = 2^l) ∧
      Fintype.card X ≤ Q ∧ Q^2 ∣ n ∧ exp (S^225) ≤ k ∧
      (∀ i,k^2 ≤ h i) ∧ (∀ i,k*log (Fintype.card X) ≤ h i) ∧
      (∀ i j,i < j → gap*h i ≤ h j) ∧
      (∀ i x, |(z i x:ℝ)| ≤ exp (2*h i/k)) ∧
      ∃ u:ℕ, ∃ᶠ T:ℕ in atTop,
        ∃ (R C:Type) (_:Fintype R) (_:Fintype C) (_:DecidableEq C)
          (_:Nonempty R) (_:Nonempty C) (M:Fin N → Fin 3 → Matrix R C ℤ),
          Fintype.card R ≤ T^u ∧ Fintype.card C ≤ T^u ∧
          log (Fintype.card R) ≤ n+log (Fintype.card C) ∧
          (∀ i,M i ∈ (probeSet (1/S*(T*h i)) (T*h i)).choose) ∧
          ∃ᶠ p:ℕ in atTop, ∃ _:Fact p.Prime, ∀ t,
            t ∈ (jetSet (p:=p) (s:=s) z (fun i l => (M i l).map Int.cast)
              (S^2*(T*(p:ℝ)^(s-1))) (1/S^3*(T*(p:ℝ)^(s-1)))).choose) →
  ∃ (S:ℝ) (n:ℕ), 10^10 ≤ S ∧ 1 ≤ n ∧ ∀ x:ℝ,x ∈ (attainable S n).choose

def H3 : Prop :=
  heightProfiles.choose.Nonempty →
  ¬ (∃ (S:ℝ) (n:ℕ), 10^10 ≤ S ∧ 1 ≤ n ∧ ∀ x:ℝ,x ∈ (attainable S n).choose)

def H4 : Prop := heightProfiles.choose.Nonempty

theorem main : H1 → H2 → H3 → H4 → OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2.H1 := by
  intro h₁ h₂ h₃ h₄
  exact Set.not_infinite.mp fun h => h₃ h₄ (h₂ (h₁ h))

end OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1
