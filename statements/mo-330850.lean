import Mathlib

/-!
# Serre's Profinite-Equivalence Phenomenon and the Rigid-Analytic Non-Profinite Homotopy Gap

Source: https://mathoverflow.net/questions/330850
- Question: "Serre's examples in rigid analytic geometry"
  Over $\mathbb{C}$, there exist algebraic varieties whose étale homotopy types (profinite
  completions of their analytifications) are isomorphic while their topological homotopy types
  are not (Serre's phenomenon). Over a $p$-adic field, how does rigid/Berkovich analytification
  capture non-profinite homotopy information, and does the profinite-equivalence phenomenon occur?

Conventions & Scope:
This file formalizes four core algebraic-topological theorems governing Serre's profinite
phenomenon and the gap between profinite étale fundamental groups and discrete/Berkovich
fundamental groups:
1. **Non-Isomorphism of Discrete Fundamental Groups ($G_2 \not\cong G_8$)**:
   The finitely generated metacyclic groups $G_2 = (\mathbb{Z}/11\mathbb{Z}) \rtimes_{\times 2} \mathbb{Z}$
   and $G_8 = (\mathbb{Z}/11\mathbb{Z}) \rtimes_{\times 8} \mathbb{Z}$ are not isomorphic.
2. **Profinite-Continuous Isomorphism of Completions ($\widehat{G_2} \cong \widehat{G_8}$)**:
   Via an explicit compatible unit $\hat{u} \in \widehat{\mathbb{Z}}^\times$ with
   $\hat{u} \equiv 3 \pmod{10}$, the profinite completions $\widehat{G_2}$ and $\widehat{G_8}$
   are isomorphic by a level-preserving (profinite-continuous) group isomorphism.
3. **Universal Property of Profinite Completion & Identical Finite Quotients (Étale Equivalence)**:
   Both embeddings $G_a \hookrightarrow \widehat{G_a}$ ($a \in \{2, 8\}$) are injective (residual
   finiteness) and satisfy the universal property of profinite completion for all finite groups $F$.
   Consequently, for every finite group $F$, there is a bijection $(G_2 \to^* F) \simeq (G_8 \to^* F)$
   preserving surjectivity (identical finite quotients / finite étale covers), despite $G_2 \not\cong G_8$.
4. **Non-Profinite Homotopy Gap for Tate/Berkovich Skeletons & Abelian Rigidity Obstruction**:
   - The canonical embedding $\mathbb{Z} \hookrightarrow \widehat{\mathbb{Z}}$ is injective and
     satisfies the universal property of profinite completion for all finite groups $F$, yet
     $\widehat{\mathbb{Z}}$ is uncountable (admitting an explicit injection $(\mathbb{N} \to \mathrm{Bool}) \hookrightarrow \widehat{\mathbb{Z}}$),
     so $\mathbb{Z} \not\cong \widehat{\mathbb{Z}}$ as additive groups (the discrete $\pi_1^{\mathrm{top}}$
     of a Tate curve's Berkovich skeleton strictly refines its profinite étale $\pi_1$).
   - Conversely, Serre's phenomenon cannot occur for $\mathbb{Z}$ among finitely generated abelian
     groups: any finitely generated abelian group $(\mathbb{Z}^r \times T)$ with finite torsion $T$
     having the same homomorphisms into every $\mathbb{Z}/n\mathbb{Z}$ as $\mathbb{Z}$ is isomorphic
     to $\mathbb{Z}$.
-/

namespace OMA.S_mo_330850

/-- The profinite completion $\widehat{\mathbb{Z}} = \varprojlim_{n \in \mathbb{N}^+} \mathbb{Z}/n\mathbb{Z}$. -/
structure ZHat where
  val : (n : ℕ+) → ZMod n
  compat : ∀ (d n : ℕ+) (h : (d : ℕ) ∣ (n : ℕ)),
    ZMod.castHom h (ZMod d) (val n) = val d

instance : Zero ZHat where
  zero := ⟨fun _ => 0, fun _ _ _ => map_zero _⟩

instance : One ZHat where
  one := ⟨fun _ => 1, fun _ _ _ => map_one _⟩

instance : Add ZHat where
  add f g := ⟨fun n => f.val n + g.val n, fun d n h => by rw [map_add, f.compat d n h, g.compat d n h]⟩

instance : Neg ZHat where
  neg f := ⟨fun n => -f.val n, fun d n h => by rw [map_neg, f.compat d n h]⟩

instance : Sub ZHat where
  sub f g := ⟨fun n => f.val n - g.val n, fun d n h => by rw [map_sub, f.compat d n h, g.compat d n h]⟩

instance : Mul ZHat where
  mul f g := ⟨fun n => f.val n * g.val n, fun d n h => by rw [map_mul, f.compat d n h, g.compat d n h]⟩

instance : CommRing ZHat where
  add_assoc a b c := by
    change ZHat.mk _ _ = ZHat.mk _ _; congr 1; funext n; exact add_assoc (a.val n) (b.val n) (c.val n)
  zero_add a := by
    cases a; change ZHat.mk _ _ = ZHat.mk _ _; congr 1; funext n; exact zero_add _
  add_zero a := by
    cases a; change ZHat.mk _ _ = ZHat.mk _ _; congr 1; funext n; exact add_zero _
  add_comm a b := by
    change ZHat.mk _ _ = ZHat.mk _ _; congr 1; funext n; exact add_comm (a.val n) (b.val n)
  neg_add_cancel a := by
    change ZHat.mk _ _ = ZHat.mk _ _; congr 1; funext n; exact neg_add_cancel (a.val n)
  sub_eq_add_neg a b := by
    change ZHat.mk _ _ = ZHat.mk _ _; congr 1; funext n; exact sub_eq_add_neg (a.val n) (b.val n)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by
    change ZHat.mk _ _ = ZHat.mk _ _; congr 1; funext n; exact mul_assoc (a.val n) (b.val n) (c.val n)
  one_mul a := by
    cases a; change ZHat.mk _ _ = ZHat.mk _ _; congr 1; funext n; exact one_mul _
  mul_one a := by
    cases a; change ZHat.mk _ _ = ZHat.mk _ _; congr 1; funext n; exact mul_one _
  left_distrib a b c := by
    change ZHat.mk _ _ = ZHat.mk _ _; congr 1; funext n; exact left_distrib (a.val n) (b.val n) (c.val n)
  right_distrib a b c := by
    change ZHat.mk _ _ = ZHat.mk _ _; congr 1; funext n; exact right_distrib (a.val n) (b.val n) (c.val n)
  zero_mul a := by
    change ZHat.mk _ _ = ZHat.mk _ _; congr 1; funext n; exact zero_mul (a.val n)
  mul_zero a := by
    change ZHat.mk _ _ = ZHat.mk _ _; congr 1; funext n; exact mul_zero (a.val n)
  mul_comm a b := by
    change ZHat.mk _ _ = ZHat.mk _ _; congr 1; funext n; exact mul_comm (a.val n) (b.val n)

/-- The canonical ring homomorphism $\mathbb{Z} \to \widehat{\mathbb{Z}}$. -/
def intToZHat : ℤ →+* ZHat where
  toFun k := ⟨fun n => (k : ZMod n), fun _ _ _ => map_intCast _ k⟩
  map_one' := by change ZHat.mk _ _ = ZHat.mk _ _; congr 1; funext _; exact Int.cast_one
  map_mul' x y := by change ZHat.mk _ _ = ZHat.mk _ _; congr 1; funext _; exact Int.cast_mul x y
  map_zero' := by change ZHat.mk _ _ = ZHat.mk _ _; congr 1; funext _; exact Int.cast_zero
  map_add' x y := by change ZHat.mk _ _ = ZHat.mk _ _; congr 1; funext _; exact Int.cast_add x y

/-- A map from $\widehat{\mathbb{Z}}$ is profinite-continuous if it factors through $\mathbb{Z}/N\mathbb{Z}$ for some $N \in \mathbb{N}^+$. -/
def ZHatContinuous {α : Type*} (f : ZHat → α) : Prop :=
  ∃ N : ℕ+, ∀ z₁ z₂ : ZHat, z₁.val N = z₂.val N → f z₁ = f z₂

/-- The unit $2 \in (\mathbb{Z}/11\mathbb{Z})^\times$. -/
def unit2 : (ZMod 11)ˣ where
  val := 2
  inv := 6
  val_inv := by decide
  inv_val := by decide

/-- The unit $8 \in (\mathbb{Z}/11\mathbb{Z})^\times$. -/
def unit8 : (ZMod 11)ˣ where
  val := 8
  inv := 7
  val_inv := by decide
  inv_val := by decide

/-- The discrete metacyclic group $G_a = (\mathbb{Z}/11\mathbb{Z}) \rtimes_{\times a} \mathbb{Z}$. -/
structure SemiZ11 (a : (ZMod 11)ˣ) where
  x : ZMod 11
  k : ℤ

instance (a : (ZMod 11)ˣ) : Group (SemiZ11 a) where
  mul g h := ⟨g.x + ((a ^ g.k : (ZMod 11)ˣ) : ZMod 11) * h.x, g.k + h.k⟩
  one := ⟨0, 0⟩
  inv g := ⟨-(((a ^ (-g.k) : (ZMod 11)ˣ) : ZMod 11) * g.x), -g.k⟩
  mul_assoc g₁ g₂ g₃ := by
    change SemiZ11.mk _ _ = SemiZ11.mk _ _
    congr 1
    · change g₁.x + ((a ^ g₁.k : (ZMod 11)ˣ) : ZMod 11) * g₂.x +
          ((a ^ (g₁.k + g₂.k) : (ZMod 11)ˣ) : ZMod 11) * g₃.x =
          g₁.x + ((a ^ g₁.k : (ZMod 11)ˣ) : ZMod 11) *
            (g₂.x + ((a ^ g₂.k : (ZMod 11)ˣ) : ZMod 11) * g₃.x)
      rw [zpow_add, Units.val_mul]
      ring
    · exact add_assoc g₁.k g₂.k g₃.k
  one_mul g := by
    cases g with
    | mk x k =>
      change SemiZ11.mk ((0 : ZMod 11) + ((a ^ (0 : ℤ) : (ZMod 11)ˣ) : ZMod 11) * x) (0 + k) = SemiZ11.mk x k
      congr 1
      · simp
      · exact zero_add k
  mul_one g := by
    cases g with
    | mk x k =>
      change SemiZ11.mk (x + ((a ^ k : (ZMod 11)ˣ) : ZMod 11) * (0 : ZMod 11)) (k + 0) = SemiZ11.mk x k
      congr 1
      · simp
      · exact add_zero k
  inv_mul_cancel g := by
    change SemiZ11.mk (-(((a ^ (-g.k) : (ZMod 11)ˣ) : ZMod 11) * g.x) +
        ((a ^ (-g.k) : (ZMod 11)ˣ) : ZMod 11) * g.x) (-g.k + g.k) = SemiZ11.mk 0 0
    congr 1
    · exact neg_add_cancel _
    · exact neg_add_cancel g.k

/-- The action of $\mathbb{Z}/10\mathbb{Z}$ on $(\mathbb{Z}/11\mathbb{Z})^\times$ by $r \mapsto a^r$. -/
def powZMod10 (a : (ZMod 11)ˣ) (r : ZMod 10) : (ZMod 11)ˣ :=
  a ^ r.val

/-- The profinite metacyclic group $\widehat{G_a} = (\mathbb{Z}/11\mathbb{Z}) \rtimes_{\times a} \widehat{\mathbb{Z}}$. -/
structure SemiZ11Hat (a : (ZMod 11)ˣ) where
  x : ZMod 11
  z : ZHat

instance (a : (ZMod 11)ˣ) : Group (SemiZ11Hat a) where
  mul g h := ⟨g.x + (powZMod10 a (g.z.val 10) : ZMod 11) * h.x, g.z + h.z⟩
  one := ⟨0, 0⟩
  inv g := ⟨-((powZMod10 a ((-g.z).val 10) : ZMod 11) * g.x), -g.z⟩
  mul_assoc g₁ g₂ g₃ := by
    change SemiZ11Hat.mk _ _ = SemiZ11Hat.mk _ _
    congr 1
    · let r₁ : ZMod 10 := g₁.z.val 10
      let r₂ : ZMod 10 := g₂.z.val 10
      change g₁.x + (powZMod10 a r₁ : ZMod 11) * g₂.x +
          (powZMod10 a (r₁ + r₂) : ZMod 11) * g₃.x =
          g₁.x + (powZMod10 a r₁ : ZMod 11) *
            (g₂.x + (powZMod10 a r₂ : ZMod 11) * g₃.x)
      have h10 : a ^ 10 = 1 := (by decide : ∀ u : (ZMod 11)ˣ, u ^ 10 = 1) a
      have hadd : powZMod10 a (r₁ + r₂) = powZMod10 a r₁ * powZMod10 a r₂ := by
        unfold powZMod10
        rw [ZMod.val_add, ← pow_add]
        have hdiv := Nat.div_add_mod (r₁.val + r₂.val) 10
        conv_rhs => rw [← hdiv, pow_add, pow_mul, h10, one_pow, one_mul]
      rw [hadd, Units.val_mul]
      ring
    · exact add_assoc g₁.z g₂.z g₃.z
  one_mul g := by
    cases g with
    | mk x z =>
      change SemiZ11Hat.mk ((0 : ZMod 11) + (powZMod10 a 0 : ZMod 11) * x) (0 + z) = SemiZ11Hat.mk x z
      congr 1
      · simp [powZMod10]
      · exact zero_add z
  mul_one g := by
    cases g with
    | mk x z =>
      change SemiZ11Hat.mk (x + (powZMod10 a (z.val 10) : ZMod 11) * (0 : ZMod 11)) (z + 0) = SemiZ11Hat.mk x z
      congr 1
      · simp
      · exact add_zero z
  inv_mul_cancel g := by
    change SemiZ11Hat.mk (-((powZMod10 a ((-g.z).val 10) : ZMod 11) * g.x) +
        (powZMod10 a ((-g.z).val 10) : ZMod 11) * g.x) (-g.z + g.z) = SemiZ11Hat.mk 0 0
    congr 1
    · exact neg_add_cancel _
    · exact neg_add_cancel g.z

/-- The canonical embedding $G_a \hookrightarrow \widehat{G_a}$. -/
def semiToHat (a : (ZMod 11)ˣ) : SemiZ11 a →* SemiZ11Hat a where
  toFun g := ⟨g.x, intToZHat g.k⟩
  map_one' := by
    change SemiZ11Hat.mk 0 (intToZHat 0) = SemiZ11Hat.mk 0 0
    congr 1
    exact map_zero intToZHat
  map_mul' g h := by
    change SemiZ11Hat.mk _ _ = SemiZ11Hat.mk _ _
    congr 1
    · change g.x + ((a ^ g.k : (ZMod 11)ˣ) : ZMod 11) * h.x =
          g.x + (powZMod10 a (g.k : ZMod 10) : ZMod 11) * h.x
      have hcast : powZMod10 a (g.k : ZMod 10) = a ^ g.k := by
        unfold powZMod10
        have h10 : a ^ (10 : ℤ) = 1 := by
          have h' : a ^ (10 : ℕ) = 1 := (by decide : ∀ u : (ZMod 11)ˣ, u ^ 10 = 1) a
          exact_mod_cast h'
        have hmod : ((g.k : ZMod 10).val : ℤ) = g.k % 10 := by
          simpa using ZMod.val_intCast (n := 10) g.k
        have hdiv : 10 * (g.k / 10) + g.k % 10 = g.k := by omega
        conv_rhs => rw [← hdiv, zpow_add, zpow_mul, h10, one_zpow, one_mul, ← hmod, zpow_natCast]
      rw [hcast]
    · exact map_add intToZHat g.k h.k

/-- Profinite continuity for maps out of $\widehat{G_a}$: factoring through $(\mathbb{Z}/11\mathbb{Z}) \times (\mathbb{Z}/N\mathbb{Z})$ for some $N \in \mathbb{N}^+$. -/
def SemiHatContinuous {a : (ZMod 11)ˣ} {α : Type*} (f : SemiZ11Hat a → α) : Prop :=
  ∃ N : ℕ+, ∀ g₁ g₂ : SemiZ11Hat a, g₁.x = g₂.x → g₁.z.val N = g₂.z.val N → f g₁ = f g₂

/-- Level-preserving continuity of a homomorphism $\widehat{G_a} \to^* \widehat{G_b}$. -/
def PreservesProfiniteLevels {a b : (ZMod 11)ˣ} (φ : SemiZ11Hat a →* SemiZ11Hat b) : Prop :=
  ∀ N : ℕ+, ∀ g₁ g₂ : SemiZ11Hat a,
    g₁.x = g₂.x → g₁.z.val N = g₂.z.val N → (φ g₁).x = (φ g₂).x ∧ (φ g₁).z.val N = (φ g₂).z.val N

theorem main :
    -- Pillar 1: Discrete non-isomorphism G_2 ≇ G_8
    IsEmpty (SemiZ11 unit2 ≃* SemiZ11 unit8) ∧
    -- Pillar 2: Profinite-continuous (level-preserving) isomorphism G_2^ ≃* G_8^
    (∃ Φ : SemiZ11Hat unit2 ≃* SemiZ11Hat unit8,
      PreservesProfiniteLevels Φ.toMonoidHom ∧
      PreservesProfiniteLevels Φ.symm.toMonoidHom) ∧
    -- Pillar 3: Residual finiteness, universal property of profinite completion, and identical finite quotients
    (Function.Injective (semiToHat unit2) ∧
      Function.Injective (semiToHat unit8) ∧
      (∀ (a : (ZMod 11)ˣ) (F : Type) [Group F] [Finite F] (f : SemiZ11 a →* F),
        ∃! fHat : SemiZ11Hat a →* F,
          SemiHatContinuous fHat ∧ fHat.comp (semiToHat a) = f) ∧
      (∀ (F : Type) [Group F] [Finite F],
        ∃ e : (SemiZ11 unit2 →* F) ≃ (SemiZ11 unit8 →* F),
          ∀ f, Function.Surjective (e f) ↔ Function.Surjective f)) ∧
    -- Pillar 4: Non-profinite gap for Tate/Berkovich skeleton π_1 = ℤ, and abelian rigidity obstruction
    ((Function.Injective intToZHat ∧
      (∀ (F : Type) [Group F] [Finite F] (f : Multiplicative ℤ →* F),
        ∃! fHat : Multiplicative ZHat →* F,
          ZHatContinuous (fun z => fHat (Multiplicative.ofAdd z)) ∧
          ∀ k : ℤ, fHat (Multiplicative.ofAdd (intToZHat k)) = f (Multiplicative.ofAdd k)) ∧
      (∃ emb : (ℕ → Bool) → ZHat, Function.Injective emb) ∧
      IsEmpty (ℤ ≃+ ZHat)) ∧
      (∀ (r : ℕ) (T : Type) [AddCommGroup T] [Finite T],
        (∀ n : ℕ+, Nonempty ((((Fin r → ℤ) × T) →+ ZMod n) ≃ (ℤ →+ ZMod n))) →
        Nonempty (((Fin r → ℤ) × T) ≃+ ℤ))) := by
  sorry

end OMA.S_mo_330850
