import OMAStatements.S_lambda_74_bits

-- Reduction lambda-74-bits.R1: Exact reduction of the 74-bit non-normalizing lambda term A B
-- (bbchallenge / Tromp 2023) to the pure arithmetic Antihydra / Mahler-5/2 parity walk on ℕ × ℕ
-- via kernel-verified 9-step reduction A B ->* λc. c (B^6 I^5 K'^5), structural unwrapping of
-- λc. c Y, exact inductive head-reduction simulation of S(m, i) = B^m I^i K'^5, Church-Rosser &
-- Head-Normalization (H1), and the pure ℕ × ℕ parity-walk survival core (H2).
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHY THIS COMPLETELY ELIMINATES LAMBDA CALCULUS FROM THE OPEN CORE.
-- Let I = λ 1 and K' = λ B, and define left-associated applicative words
--   S(m, i) = B^m I^i K'^5  (m >= 1 copies of B, i copies of I, 5 copies of K').
-- 1. Unconditional glue (proved below with zero sorry):
--    * Exact 9-step beta reduction: A B ->* λc. c (S(6, 5)).
--    * Unconditional unwrapping: HasNormalForm (λc. c Y) -> HasNormalForm Y (because λ and
--      app (var 0) can never create a top-level redex).
--    * Closedness of B, I, K', and S(m, i), plus the exact 3-step head rule
--      B X Y Z ->_head^3 Z (X Y^5) and 1-step head rule I X ->_head X.
--    * Full inductive block-step head-reduction theorem: for every n >= 4 (setting m = n + 1):
--        - n odd,  i >= 2:  S(n + 1, i) ->_head^+ S(5 * (n / 2) + 1, i + 3),
--        - n even, i >= 1:  S(n + 1, i) ->_head^+ S(5 * (n / 2) + 1, i - 1).
--    * Chain-splicing lemma converting the block-step sequence into an infinite head-reduction
--      sequence f : ℕ -> Term starting from S(6, 5).
-- 2. H1 (PROVED CLASSIC THEOREM — Church-Rosser 1936 + Curry-Feys 1958 / Barendregt Thm 8.3.11):
--    reduction preserves HasNormalForm, and no term with an infinite head-reduction sequence has
--    a beta-normal form.
-- 3. H2 (EXACT PURE ARITHMETIC OPEN CORE — zero lambda calculus!): starting from (5, 5), the
--    Mahler-5/2 parity walk (n, i) |-> (5 * (n / 2), if n % 2 = 1 then i + 3 else i - 1) never
--    exhausts i (always satisfies 2 <= i, or n % 2 = 0 and 1 <= i).

namespace OMA.R_lambda_74_bits_R1

open OMA.S_lambda_74_bits

/- ### Part 1: Closed terms, applicative words `S(m, i)`, and head reduction -/

private def Iterm : Term := .lam (ix 1)

private def Kterm : Term := .lam B

private def repApp : ℕ → Term → Term → Term
  | 0, _, base => base
  | n + 1, arg, base => repApp n arg (.app base arg)

private def stateTerm (m i : ℕ) : Term :=
  repApp 5 Kterm (repApp i Iterm (repApp (m - 1) B B))

private def IsClosed (t : Term) : Prop :=
  ∀ d c : ℕ, lift d c t = t

private def HeadStep (t t' : Term) : Prop :=
  ∃ (body arg : Term) (args : List Term),
    t = args.foldl Term.app (Term.app (Term.lam body) arg) ∧
    t' = args.foldl Term.app (inst arg 0 body)

private lemma lift_var_zero_ge_one (d c : ℕ) (hc : 1 ≤ c) :
    lift d c (.var 0) = .var 0 := by
  simp [lift, show 0 < c by omega]

private lemma isClosed_B : IsClosed B := by
  intro d c
  unfold B ix
  simp only [lift, Nat.sub_self, Nat.reduceSub]
  have h0 : 0 < c + 1 + 1 + 1 := by omega
  have h1 : 1 < c + 1 + 1 + 1 := by omega
  have h2 : 2 < c + 1 + 1 + 1 := by omega
  simp [h0, h1, h2]

private lemma isClosed_I : IsClosed Iterm := by
  intro d c
  unfold Iterm ix
  simp only [lift, Nat.sub_self]
  have h0 : 0 < c + 1 := by omega
  simp [h0]

private lemma isClosed_K : IsClosed Kterm := by
  intro d c
  unfold Kterm
  simp only [lift, isClosed_B d (c + 1)]

private lemma isClosed_app {f a : Term} (hf : IsClosed f) (ha : IsClosed a) :
    IsClosed (.app f a) := by
  intro d c
  simp only [lift, hf d c, ha d c]

private lemma isClosed_repApp {arg base : Term} (ha : IsClosed arg) (hb : IsClosed base) :
    ∀ n : ℕ, IsClosed (repApp n arg base)
  | 0 => hb
  | n + 1 => isClosed_repApp ha (isClosed_app hb ha) n

private lemma inst_of_isClosed {t u : Term} (ht : IsClosed t) :
    ∀ c : ℕ, inst u c t = t := by
  have haux : ∀ (t : Term) (c : ℕ), (∀ d, lift d c t = t) → inst u c t = t := by
    intro t
    induction t with
    | var k =>
      intro c hlift
      have h1 := hlift 1
      simp only [lift] at h1
      split_ifs at h1 with hlt
      · simp [inst, hlt]
      · injection h1 with heq; omega
    | lam body ih =>
      intro c hlift
      simp only [inst]
      congr 1
      apply ih (c + 1)
      intro d
      have hd := hlift d
      simp only [lift] at hd
      injection hd
    | app f a ihf iha =>
      intro c hlift
      simp only [inst]
      have hf : ∀ d, lift d c f = f := fun d => by
        have hd := hlift d; simp only [lift] at hd; injection hd
      have ha : ∀ d, lift d c a = a := fun d => by
        have hd := hlift d; simp only [lift] at hd; injection hd
      rw [ihf c hf, iha c ha]
  intro c
  exact haux t c (fun d => ht d c)

private lemma headStep_foldl {t t' : Term} (args : List Term) (h : HeadStep t t') :
    HeadStep (args.foldl Term.app t) (args.foldl Term.app t') := by
  rcases h with ⟨body, arg, args₀, rfl, rfl⟩
  refine ⟨body, arg, args₀ ++ args, ?_, ?_⟩
  · rw [List.foldl_append]
  · rw [List.foldl_append]

private lemma headStep_trans_foldl {t t' : Term} (args : List Term)
    (h : Relation.TransGen HeadStep t t') :
    Relation.TransGen HeadStep (args.foldl Term.app t) (args.foldl Term.app t') := by
  induction h with
  | single hst => exact Relation.TransGen.single (headStep_foldl args hst)
  | tail _ hst ih => exact Relation.TransGen.tail ih (headStep_foldl args hst)

private lemma headStep_appL {t t' : Term} (a : Term) (h : HeadStep t t') :
    HeadStep (.app t a) (.app t' a) :=
  headStep_foldl [a] h

private lemma headStep_trans_appL {t t' : Term} (a : Term)
    (h : Relation.TransGen HeadStep t t') :
    Relation.TransGen HeadStep (.app t a) (.app t' a) :=
  headStep_trans_foldl [a] h

private lemma headStep_trans_repApp {t t' : Term} (arg : Term)
    (h : Relation.TransGen HeadStep t t') :
    ∀ n : ℕ, Relation.TransGen HeadStep (repApp n arg t) (repApp n arg t')
  | 0 => h
  | n + 1 => headStep_trans_repApp arg (headStep_trans_appL arg h) n

private lemma headStep_beta (body arg : Term) :
    HeadStep (.app (.lam body) arg) (inst arg 0 body) :=
  ⟨body, arg, [], rfl, rfl⟩

private lemma headStep_I (x : Term) : HeadStep (.app Iterm x) x := by
  have h := headStep_beta (ix 1) x
  have hinst : inst x 0 (ix 1) = x := by
    have hlift0 : ∀ t : Term, ∀ c : ℕ, lift 0 c t = t := by
      intro t
      induction t with
      | var k => intro c; simp [lift]
      | lam b ih => intro c; simp [lift, ih]
      | app f a ihf iha => intro c; simp [lift, ihf, iha]
    simp [ix, inst, hlift0]
  rwa [hinst] at h

private lemma headStep_B {x y z : Term} (hx : IsClosed x) (hy : IsClosed y) :
    Relation.TransGen HeadStep (.app (.app (.app B x) y) z)
      (.app z (repApp 5 y x)) := by
  have h1 : HeadStep (.app B x)
      (.lam (.lam (.app (.var 0) (repApp 5 (.var 1) x)))) := by
    have hb := headStep_beta
      (.lam (.lam (.app (ix 1) (.app (.app (.app (.app (.app (ix 3) (ix 2)) (ix 2)) (ix 2)) (ix 2)) (ix 2))))) x
    have heq : inst x 0
        (.lam (.lam (.app (ix 1) (.app (.app (.app (.app (.app (ix 3) (ix 2)) (ix 2)) (ix 2)) (ix 2)) (ix 2))))) =
        .lam (.lam (.app (.var 0) (repApp 5 (.var 1) x))) := by
      simp [ix, inst, repApp, hx 2 0]
    rwa [heq] at hb
  have h2 : HeadStep (.app (.lam (.lam (.app (.var 0) (repApp 5 (.var 1) x)))) y)
      (.lam (.app (.var 0) (repApp 5 y x))) := by
    have hb := headStep_beta (.lam (.app (.var 0) (repApp 5 (.var 1) x))) y
    have heq : inst y 0 (.lam (.app (.var 0) (repApp 5 (.var 1) x))) =
        .lam (.app (.var 0) (repApp 5 y x)) := by
      simp [inst, repApp, inst_of_isClosed hx, hy 1 0]
    rwa [heq] at hb
  have h3 : HeadStep (.app (.lam (.app (.var 0) (repApp 5 y x))) z)
      (.app z (repApp 5 y x)) := by
    have hb := headStep_beta (.app (.var 0) (repApp 5 y x)) z
    have hlift0 : ∀ t : Term, ∀ c : ℕ, lift 0 c t = t := by
      intro t
      induction t with
      | var k => intro c; simp [lift]
      | lam b ih => intro c; simp [lift, ih]
      | app f a ihf iha => intro c; simp [lift, ihf, iha]
    have hclosed : IsClosed (repApp 5 y x) := isClosed_repApp hy hx 5
    have heq : inst z 0 (.app (.var 0) (repApp 5 y x)) = .app z (repApp 5 y x) := by
      simp [inst, hlift0, inst_of_isClosed hclosed]
    rwa [heq] at hb
  have s1 := headStep_appL z (headStep_appL y h1)
  have s2 := headStep_appL z h2
  exact Relation.TransGen.head s1 (Relation.TransGen.head s2 (Relation.TransGen.single h3))

/- ### Part 2: Exact 9-step beta reduction `A B →* λc. c (S(6, 5))` and unwrapping -/

private lemma step_of_headStep {t t' : Term} (h : HeadStep t t') : Step t t' := by
  rcases h with ⟨body, arg, args, rfl, rfl⟩
  induction args using List.reverseRecOn with
  | nil => exact Step.beta body arg
  | append_singleton xs x ih =>
    rw [List.foldl_append, List.foldl_append]
    exact Step.appL x ih

private lemma reflTrans_step_of_trans_headStep {t t' : Term}
    (h : Relation.TransGen HeadStep t t') : Relation.ReflTransGen Step t t' := by
  induction h with
  | single hst => exact Relation.ReflTransGen.single (step_of_headStep hst)
  | tail _ hst ih => exact Relation.ReflTransGen.tail ih (step_of_headStep hst)

private lemma AB_reduces_to_wrap_S65 :
    Relation.ReflTransGen Step (.app A B) (.lam (.app (.var 0) (stateTerm 6 5))) := by
  have s1 : Step (.app A B)
      (.app (.app (.app (.app (.app (.app B B) B) B) Iterm) B) Kterm) := by
    have hb := Step.beta
      (.app (.app (.app (.app (.app (.app (ix 1) (ix 1)) (ix 1)) (ix 1)) (.lam (ix 1))) (ix 1))
        (.lam (ix 2))) B
    have heq : inst B 0
        (.app (.app (.app (.app (.app (.app (ix 1) (ix 1)) (ix 1)) (ix 1)) (.lam (ix 1))) (ix 1))
          (.lam (ix 2))) =
        .app (.app (.app (.app (.app (.app B B) B) B) Iterm) B) Kterm := by
      simp [ix, inst, Iterm, Kterm, isClosed_B 0 0, isClosed_B 1 0]
    rwa [heq] at hb
  have s2 : Relation.TransGen HeadStep
      (.app (.app (.app (.app (.app (.app B B) B) B) Iterm) B) Kterm)
      (.app (.app (.app (.app B (repApp 5 B B)) Iterm) B) Kterm) :=
    headStep_trans_appL Kterm (headStep_trans_appL B (headStep_trans_appL Iterm
      (headStep_B isClosed_B isClosed_B)))
  have s3 : Relation.TransGen HeadStep
      (.app (.app (.app (.app B (repApp 5 B B)) Iterm) B) Kterm)
      (.app (.app B (repApp 5 Iterm (repApp 5 B B))) Kterm) :=
    headStep_trans_appL Kterm (headStep_B (isClosed_repApp isClosed_B isClosed_B 5) isClosed_I)
  have s4 : Relation.TransGen HeadStep
      (.app (.app B (repApp 5 Iterm (repApp 5 B B))) Kterm)
      (.lam (.app (.var 0) (stateTerm 6 5))) := by
    have h1 : HeadStep (.app B (repApp 5 Iterm (repApp 5 B B)))
        (.lam (.lam (.app (.var 0) (repApp 5 (.var 1) (repApp 5 Iterm (repApp 5 B B)))))) := by
      have hb := headStep_beta
        (.lam (.lam (.app (ix 1) (.app (.app (.app (.app (.app (ix 3) (ix 2)) (ix 2)) (ix 2)) (ix 2)) (ix 2)))))
        (repApp 5 Iterm (repApp 5 B B))
      have heq : inst (repApp 5 Iterm (repApp 5 B B)) 0
          (.lam (.lam (.app (ix 1) (.app (.app (.app (.app (.app (ix 3) (ix 2)) (ix 2)) (ix 2)) (ix 2)) (ix 2))))) =
          .lam (.lam (.app (.var 0) (repApp 5 (.var 1) (repApp 5 Iterm (repApp 5 B B))))) := rfl
      rwa [heq] at hb
    have h2 : HeadStep (.app (.lam (.lam (.app (.var 0) (repApp 5 (.var 1) (repApp 5 Iterm (repApp 5 B B)))))) Kterm)
        (.lam (.app (.var 0) (stateTerm 6 5))) := by
      have hb := headStep_beta
        (.lam (.app (.var 0) (repApp 5 (.var 1) (repApp 5 Iterm (repApp 5 B B))))) Kterm
      have heq : inst Kterm 0
          (.lam (.app (.var 0) (repApp 5 (.var 1) (repApp 5 Iterm (repApp 5 B B))))) =
          .lam (.app (.var 0) (stateTerm 6 5)) := rfl
      rwa [heq] at hb
    exact Relation.TransGen.head (headStep_appL Kterm h1) (Relation.TransGen.single h2)
  exact Relation.ReflTransGen.head s1
    ((reflTrans_step_of_trans_headStep s2).trans
      ((reflTrans_step_of_trans_headStep s3).trans
        (reflTrans_step_of_trans_headStep s4)))

private lemma step_var_false (k : ℕ) (t : Term) : ¬ Step (.var k) t := by
  intro h; cases h

private lemma wrap_step_inv {y u : Term} (h : Step (.lam (.app (.var 0) y)) u) :
    ∃ y', u = .lam (.app (.var 0) y') ∧ Step y y' := by
  cases h with
  | lam h1 =>
    cases h1 with
    | appL _ h2 => exact False.elim (step_var_false 0 _ h2)
    | appR _ h2 => exact ⟨_, rfl, h2⟩

private lemma hasNormalForm_of_wrap {y : Term}
    (h : HasNormalForm (.lam (.app (.var 0) y))) : HasNormalForm y := by
  rcases h with ⟨n, hred, hnorm⟩
  have hinv : ∀ t u, Relation.ReflTransGen Step t u →
      ∀ y, t = .lam (.app (.var 0) y) →
      ∃ y', u = .lam (.app (.var 0) y') ∧ Relation.ReflTransGen Step y y' := by
    intro t u hru
    induction hru with
    | refl => intro y hy; exact ⟨y, hy, Relation.ReflTransGen.refl⟩
    | tail _ hst ih =>
      intro y hy
      obtain ⟨y₁, rfl, hry₁⟩ := ih y hy
      obtain ⟨y₂, rfl, hy₁₂⟩ := wrap_step_inv hst
      exact ⟨y₂, rfl, hry₁.tail hy₁₂⟩
  obtain ⟨y', rfl, hry'⟩ := hinv _ _ hred y rfl
  exact ⟨y', hry', hnorm.2⟩

/- ### Part 3: Exact inductive head-reduction block-step theorem for `S(m, i)` -/

private lemma repApp_add (a b : ℕ) (arg base : Term) :
    repApp (a + b) arg base = repApp b arg (repApp a arg base) := by
  induction a generalizing base with
  | zero => simp [repApp]
  | succ a ih =>
    rw [Nat.succ_add, repApp, repApp, ih]

private lemma headStep_consume_pairs :
    ∀ (q : ℕ) (x : Term), IsClosed x →
      Relation.ReflTransGen HeadStep (repApp (2 * q) B (.app B x))
        (.app B (repApp (5 * q) B x)) := by
  intro q
  induction q with
  | zero => intro x _; exact Relation.ReflTransGen.refl
  | succ q ih =>
    intro x hx
    have h2 : 2 * (q + 1) = 2 + 2 * q := by omega
    have h5 : 5 * (q + 1) = 5 + 5 * q := by omega
    rw [h2, h5, repApp_add 2 (2 * q), repApp_add 5 (5 * q)]
    have h1 : Relation.TransGen HeadStep (repApp 2 B (.app B x)) (.app B (repApp 5 B x)) :=
      headStep_B hx isClosed_B
    have h1' := headStep_trans_repApp B h1 (2 * q)
    have hrest := ih (repApp 5 B x) (isClosed_repApp isClosed_B hx 5)
    exact (Relation.TransGen.to_reflTransGen h1').trans hrest

private lemma headStep_reflTrans_repApp {t t' : Term} (arg : Term)
    (h : Relation.ReflTransGen HeadStep t t') (n : ℕ) :
    Relation.ReflTransGen HeadStep (repApp n arg t) (repApp n arg t') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    exact ih.trans (Relation.TransGen.to_reflTransGen
      (headStep_trans_repApp arg (Relation.TransGen.single hst) n))

private lemma reflTrans_trans_trans {α : Type} {R : α → α → Prop} {a b c : α}
    (h1 : Relation.ReflTransGen R a b) (h2 : Relation.TransGen R b c) :
    Relation.TransGen R a c := by
  induction h1 using Relation.ReflTransGen.head_induction_on with
  | refl => exact h2
  | head hab _ ih => exact Relation.TransGen.head hab ih

private lemma block_step_even {q i : ℕ} (hi : 2 ≤ i) :
    Relation.TransGen HeadStep (stateTerm (2 * q + 2) i) (stateTerm (5 * q + 1) (i + 3)) := by
  unfold stateTerm
  have hm1 : 2 * q + 2 - 1 = 1 + 2 * q := by omega
  have hm2 : 5 * q + 1 - 1 = 5 * q := by omega
  have hi2 : i = 2 + (i - 2) := by omega
  rw [hm1, hm2, repApp_add 1 (2 * q)]
  have hbase : repApp 1 B B = .app B B := rfl
  rw [hbase]
  have hpairs := headStep_consume_pairs q B isClosed_B
  have h1 : Relation.ReflTransGen HeadStep
      (repApp 5 Kterm (repApp i Iterm (repApp (2 * q) B (.app B B))))
      (repApp 5 Kterm (repApp i Iterm (.app B (repApp (5 * q) B B)))) :=
    headStep_reflTrans_repApp Kterm (headStep_reflTrans_repApp Iterm hpairs i) 5
  have hcl : IsClosed (repApp (5 * q) B B) := isClosed_repApp isClosed_B isClosed_B (5 * q)
  have hBII : Relation.TransGen HeadStep
      (repApp 2 Iterm (.app B (repApp (5 * q) B B)))
      (repApp 5 Iterm (repApp (5 * q) B B)) := by
    have sB : Relation.TransGen HeadStep
        (.app (.app (.app B (repApp (5 * q) B B)) Iterm) Iterm)
        (.app Iterm (repApp 5 Iterm (repApp (5 * q) B B))) :=
      headStep_B hcl isClosed_I
    have sI : HeadStep (.app Iterm (repApp 5 Iterm (repApp (5 * q) B B)))
        (repApp 5 Iterm (repApp (5 * q) B B)) :=
      headStep_I _
    exact sB.tail sI
  have h2 : Relation.TransGen HeadStep
      (repApp 5 Kterm (repApp i Iterm (.app B (repApp (5 * q) B B))))
      (repApp 5 Kterm (repApp (i + 3) Iterm (repApp (5 * q) B B))) := by
    conv_lhs => rw [hi2, repApp_add 2 (i - 2)]
    have hi3 : i + 3 = 5 + (i - 2) := by omega
    conv_rhs => rw [hi3, repApp_add 5 (i - 2)]
    exact headStep_trans_repApp Kterm (headStep_trans_repApp Iterm hBII (i - 2)) 5
  exact reflTrans_trans_trans h1 h2

private lemma block_step_odd {q i : ℕ} (hi : 1 ≤ i) :
    Relation.TransGen HeadStep (stateTerm (2 * q + 3) i) (stateTerm (5 * q + 6) (i - 1)) := by
  unfold stateTerm
  have hm1 : 2 * q + 3 - 1 = (1 + 2 * q) + 1 := by omega
  have hm2 : 5 * q + 6 - 1 = 5 * q + 5 := by omega
  have hi1 : i = 1 + (i - 1) := by omega
  rw [hm1, hm2, repApp_add (1 + 2 * q) 1, repApp_add 1 (2 * q)]
  have hbase : repApp 1 B B = .app B B := rfl
  rw [hbase]
  have hpairs := headStep_consume_pairs q B isClosed_B
  have h1 : Relation.ReflTransGen HeadStep
      (repApp 5 Kterm (repApp i Iterm (repApp 1 B (repApp (2 * q) B (.app B B)))))
      (repApp 5 Kterm (repApp i Iterm (repApp 1 B (.app B (repApp (5 * q) B B))))) :=
    headStep_reflTrans_repApp Kterm
      (headStep_reflTrans_repApp Iterm (headStep_reflTrans_repApp B hpairs 1) i) 5
  have hcl : IsClosed (repApp (5 * q) B B) := isClosed_repApp isClosed_B isClosed_B (5 * q)
  have hBBI : Relation.TransGen HeadStep
      (repApp 1 Iterm (repApp 1 B (.app B (repApp (5 * q) B B))))
      (repApp (5 * q + 5) B B) := by
    have sB : Relation.TransGen HeadStep
        (.app (.app (.app B (repApp (5 * q) B B)) B) Iterm)
        (.app Iterm (repApp 5 B (repApp (5 * q) B B))) :=
      headStep_B hcl isClosed_B
    have sI : HeadStep (.app Iterm (repApp 5 B (repApp (5 * q) B B)))
        (repApp 5 B (repApp (5 * q) B B)) :=
      headStep_I _
    rw [repApp_add (5 * q) 5]
    exact sB.tail sI
  have h2 : Relation.TransGen HeadStep
      (repApp 5 Kterm (repApp i Iterm (repApp 1 B (.app B (repApp (5 * q) B B)))))
      (repApp 5 Kterm (repApp (i - 1) Iterm (repApp (5 * q + 5) B B))) := by
    conv_lhs => rw [hi1, repApp_add 1 (i - 1)]
    exact headStep_trans_repApp Kterm (headStep_trans_repApp Iterm hBBI (i - 1)) 5
  exact reflTrans_trans_trans h1 h2

private lemma transGen_to_chain {α : Type} {R : α → α → Prop} {a b : α}
    (h : Relation.TransGen R a b) :
    ∃ (len : ℕ) (seq : ℕ → α), 1 ≤ len ∧ seq 0 = a ∧ seq len = b ∧
      ∀ j < len, R (seq j) (seq (j + 1)) := by
  induction h with
  | @single b' hab =>
    refine ⟨1, fun j => if j = 0 then a else b', le_rfl, rfl, by simp, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    simpa [hj0] using hab
  | @tail c d _ hcd ih =>
    obtain ⟨len, seq, hlen, h0, hlast, hstep⟩ := ih
    refine ⟨len + 1, fun j => if j ≤ len then seq j else d, by omega,
      by simp [h0], by simp, fun j hj => ?_⟩
    by_cases hlt : j < len
    · have h1 : j ≤ len := by omega
      have h2 : j + 1 ≤ len := by omega
      simp only [h1, h2, ↓reduceIte]
      exact hstep j hlt
    · have hjeq : j = len := by omega
      subst hjeq
      simp only [le_refl, Nat.not_succ_le_self, ↓reduceIte, hlast]
      exact hcd

private lemma infinite_seq_of_transGen_chain {α : Type} {R : α → α → Prop} (g : ℕ → α)
    (h : ∀ k : ℕ, Relation.TransGen R (g k) (g (k + 1))) :
    ∃ f : ℕ → α, f 0 = g 0 ∧ ∀ r : ℕ, R (f r) (f (r + 1)) := by
  classical
  have hch : ∀ k : ℕ, ∃ (len : ℕ) (seq : ℕ → α),
      1 ≤ len ∧ seq 0 = g k ∧ seq len = g (k + 1) ∧ ∀ j < len, R (seq j) (seq (j + 1)) :=
    fun k => transGen_to_chain (h k)
  choose lens seqs hlen1 hseq0 hseqlast hseqstep using hch
  let off : ℕ → ℕ := Nat.rec 0 (fun k acc => acc + lens k)
  have hoff0 : off 0 = 0 := rfl
  have hoff_succ : ∀ k, off (k + 1) = off k + lens k := fun _ => rfl
  have hoff_strict : StrictMono off := strictMono_nat_of_lt_succ (fun k => by
    rw [hoff_succ]; have := hlen1 k; omega)
  have hoff_ge : ∀ k, k ≤ off k := fun k => hoff_strict.id_le k
  have hex_block : ∀ r : ℕ, ∃ k : ℕ, off k ≤ r ∧ r < off (k + 1) := by
    intro r
    have hgt : ∃ k : ℕ, r < off k := ⟨r + 1, lt_of_lt_of_le (Nat.lt_succ_self r) (hoff_ge (r + 1))⟩
    let k1 : ℕ := @Nat.find (fun n => r < off n) (Classical.decPred _) hgt
    have hk1_gt : r < off k1 := @Nat.find_spec (fun n => r < off n) (Classical.decPred _) hgt
    have hk1_pos : 1 ≤ k1 := by
      by_contra h0; have : k1 = 0 := by omega
      rw [this, hoff0] at hk1_gt; omega
    have hk_le : off (k1 - 1) ≤ r := by
      have hnot := @Nat.find_min (fun n => r < off n) (Classical.decPred _) hgt (k1 - 1) (by omega)
      omega
    refine ⟨k1 - 1, hk_le, ?_⟩
    rwa [show k1 - 1 + 1 = k1 by omega]
  choose blk hblk_lo hblk_hi using hex_block
  let f : ℕ → α := fun r => seqs (blk r) (r - off (blk r))
  have hblk_uniq : ∀ r k, off k ≤ r → r < off (k + 1) → blk r = k := by
    intro r k hlo hhi
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hoff_strict.monotone (show blk r + 1 ≤ k by omega)
      have := hblk_hi r
      omega
    · have := hoff_strict.monotone (show k + 1 ≤ blk r by omega)
      have := hblk_lo r
      omega
  refine ⟨f, ?_, ?_⟩
  · have hb0 : blk 0 = 0 := hblk_uniq 0 0 (by rw [hoff0]) (by rw [hoff_succ, hoff0]; have := hlen1 0; omega)
    dsimp [f]; rw [hb0, hoff0, Nat.sub_zero, hseq0]
  · intro r
    set k := blk r
    have hlo : off k ≤ r := hblk_lo r
    have hhi : r < off (k + 1) := hblk_hi r
    have hlt_len : r - off k < lens k := by rw [hoff_succ] at hhi; omega
    have hstep_k : R (seqs k (r - off k)) (seqs k (r - off k + 1)) := hseqstep k (r - off k) hlt_len
    by_cases hlast : r + 1 < off (k + 1)
    · have hbr1 : blk (r + 1) = k := hblk_uniq (r + 1) k (by omega) hlast
      have hsub : r + 1 - off k = r - off k + 1 := by omega
      dsimp [f]
      rw [hbr1, hsub]
      exact hstep_k
    · have hr1_eq : r + 1 = off (k + 1) := by omega
      have hbr1 : blk (r + 1) = k + 1 :=
        hblk_uniq (r + 1) (k + 1) (by omega) (by rw [hr1_eq, hoff_succ (k + 1)]; have := hlen1 (k + 1); omega)
      have hsub_len : r - off k + 1 = lens k := by rw [hoff_succ] at hr1_eq; omega
      dsimp [f]
      rw [hbr1, hr1_eq, Nat.sub_self, hseq0]
      rw [hsub_len, hseqlast] at hstep_k
      exact hstep_k

/- ### Hypotheses H1 and H2 -/

/-- **Confluence and Head-Normalization for the untyped lambda calculus (PROVED: Church–Rosser
1936; Curry–Feys 1958; Barendregt, *The Lambda Calculus*, Theorem 8.3.11).**
1. Beta reduction preserves `HasNormalForm` (direct consequence of Church–Rosser confluence).
2. No term admitting an infinite head-reduction sequence `(λ body) arg a₁ ... aₖ ->
   (inst arg 0 body) a₁ ... aₖ` has a beta-normal form (every normalizable term is head-normalizable,
   and deterministic head reduction finds a head normal form whenever one exists). -/
def H1 : Prop :=
  (∀ t u : Term, Relation.ReflTransGen Step t u → HasNormalForm t → HasNormalForm u) ∧
  (∀ t : Term,
    (∃ f : ℕ → Term, f 0 = t ∧ ∀ r : ℕ,
      ∃ (body arg : Term) (args : List Term),
        f r = args.foldl Term.app (Term.app (Term.lam body) arg) ∧
        f (r + 1) = args.foldl Term.app (inst arg 0 body)) →
    ¬ HasNormalForm t)

/-- **Pure arithmetic 74-bit Antihydra / Mahler-`5/2` parity walk (EXACT OPEN CORE of
`lambda-74-bits` — zero lambda calculus).** Starting from `(n₀, i₀) = (5, 5)` and iterating
`(n, i) ↦ (5 * (n / 2), if n % 2 = 1 then i + 3 else i - 1)`, the counter `i` never runs out
before a required consumption: at every step `k`, either `2 ≤ i_k` or (`n_k` is even and
`1 ≤ i_k`). Empirically verified for `10^5` steps with positive drift `+1` per step. -/
def H2 : Prop :=
  ∀ k : ℕ,
    let st := (fun p : ℕ × ℕ =>
      (5 * (p.1 / 2), if p.1 % 2 = 1 then p.2 + 3 else p.2 - 1))^[k] (5, 5)
    2 ≤ st.2 ∨ (st.1 % 2 = 0 ∧ 1 ≤ st.2)

theorem main : H1 → H2 → type_of% @OMA.S_lambda_74_bits.main := by
  rintro ⟨hconf, hhead_nf⟩ hwalk hnf
  have hnf_wrap : HasNormalForm (.lam (.app (.var 0) (stateTerm 6 5))) :=
    hconf (.app A B) _ AB_reduces_to_wrap_S65 hnf
  have hnf_S65 : HasNormalForm (stateTerm 6 5) := hasNormalForm_of_wrap hnf_wrap
  let stepFn : ℕ × ℕ → ℕ × ℕ := fun p =>
    (5 * (p.1 / 2), if p.1 % 2 = 1 then p.2 + 3 else p.2 - 1)
  have hn_ge4 : ∀ k : ℕ, 4 ≤ (stepFn^[k] (5, 5)).1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change 4 ≤ 5 * ((stepFn^[k] (5, 5)).1 / 2)
      omega
  let g : ℕ → Term := fun k => stateTerm ((stepFn^[k] (5, 5)).1 + 1) (stepFn^[k] (5, 5)).2
  have hg_step : ∀ k : ℕ, Relation.TransGen HeadStep (g k) (g (k + 1)) := by
    intro k
    dsimp only [g]
    rw [Function.iterate_succ_apply']
    set p := stepFn^[k] (5, 5)
    have hp4 : 4 ≤ p.1 := hn_ge4 k
    have hinv_k : 2 ≤ p.2 ∨ (p.1 % 2 = 0 ∧ 1 ≤ p.2) := hwalk k
    by_cases hpar : p.1 % 2 = 1
    · have hi2 : 2 ≤ p.2 := by
        rcases hinv_k with h2 | ⟨he, _⟩
        · exact h2
        · omega
      have hq_eq : p.1 + 1 = 2 * (p.1 / 2) + 2 := by omega
      have hnext1 : (stepFn p).1 + 1 = 5 * (p.1 / 2) + 1 := rfl
      have hnext2 : (stepFn p).2 = p.2 + 3 := by simp [stepFn, hpar]
      rw [hq_eq, hnext1, hnext2]
      exact block_step_even hi2
    · have hpar0 : p.1 % 2 = 0 := by omega
      have hi1 : 1 ≤ p.2 := by
        rcases hinv_k with h2 | ⟨_, h1⟩
        · omega
        · exact h1
      have hq_eq : p.1 + 1 = 2 * (p.1 / 2 - 1) + 3 := by omega
      have hnext1 : (stepFn p).1 + 1 = 5 * (p.1 / 2 - 1) + 6 := by
        dsimp only [stepFn]; omega
      have hnext2 : (stepFn p).2 = p.2 - 1 := by simp [stepFn, hpar]
      rw [hq_eq, hnext1, hnext2]
      exact block_step_odd hi1
  obtain ⟨f, hf0, hfstep⟩ := infinite_seq_of_transGen_chain g hg_step
  have hg0 : g 0 = stateTerm 6 5 := rfl
  rw [hg0] at hf0
  exact hhead_nf (stateTerm 6 5) ⟨f, hf0, hfstep⟩ hnf_S65

end OMA.R_lambda_74_bits_R1
