import OMAStatements.S_planar_graph_maximum_queue_number

open OMA.S_planar_graph_maximum_queue_number

namespace LayeredQueues

variable {V W : Type}

/- 把字典序编码成自然数位置。 -/
private theorem sep {a b i j n : ℕ} (hab : a < b) (hi : i < n) :
    a * n + i < b * n + j := by
  have h := Nat.mul_le_mul_right n (show a + 1 ≤ b from hab)
  rw [Nat.succ_mul] at h
  omega

private theorem first_le {a b i j n : ℕ} (hj : j < n)
    (h : a * n + i ≤ b * n + j) : a ≤ b := by
  exact le_of_not_gt fun hba => (not_lt_of_ge h) (sep hba hj)

private theorem decode {a b i j n : ℕ} (hi : i < n) (hj : j < n)
    (h : a * n + i = b * n + j) : a = b ∧ i = j := by
  have hab := le_antisymm (first_le hj h.le) (first_le hi h.ge)
  exact ⟨hab, Nat.add_left_cancel (hab ▸ h : b * n + i = b * n + j)⟩

/- 每个层与分块的交集都能独立编号。 -/
private theorem indexCells [Fintype V] (layer : V → ℕ) (bag : V → W) (ℓ : ℕ)
    (hw : ∀ i w, Nat.card {v : V // layer v = i ∧ bag v = w} ≤ ℓ) :
    ∃ t : V → ℕ, (∀ a, t a < ℓ) ∧
      ∀ a b, layer a = layer b → bag a = bag b → t a = t b → a = b := by
  classical
  have emb (i : ℕ) (w : W) :
      Nonempty ({v : V // layer v = i ∧ bag v = w} ↪ Fin ℓ) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact hw i w
  let f := fun i w => Classical.choice (emb i w)
  let t := fun a => (f (layer a) (bag a) ⟨a, rfl, rfl⟩).val
  have rep (a : V) (i : ℕ) (w : W) (hi : layer a = i) (hb : bag a = w) :
      t a = (f i w ⟨a, hi, hb⟩).val := by
    subst i w
    rfl
  refine ⟨t, fun a => (f (layer a) (bag a) ⟨a, rfl, rfl⟩).isLt, ?_⟩
  intro a b h₁ h₂ h₃
  rw [rep a _ _ h₁ h₂, rep b _ _ rfl rfl] at h₃
  exact congrArg Subtype.val ((f (layer b) (bag b)).injective (Fin.ext h₃))

/- 同类边中，考察所有被 [a,b] 弱包含的边 [c,d]，以两端间距较小者的
最大值为编号。严格嵌套会使两个间距都至少增长一，故编号严格增长。 -/
private theorem refineClasses (P : V → V → Prop) (pos : V → ℕ)
    (cls : V → V → ℕ) (cap : ℕ → ℕ)
    (gap : ∀ a b c d, P a b → P c d → cls a b = cls c d →
      pos a ≤ pos c → pos d ≤ pos b →
      pos c < pos a + cap (cls a b) ∨ pos b < pos d + cap (cls a b)) :
    ∃ r : V → V → ℕ, (∀ a b, P a b → r a b < cap (cls a b)) ∧
      ∀ a b c d, P a b → P c d → cls a b = cls c d →
        pos a < pos c → pos d < pos b → r c d < r a b := by
  classical
  let upper (a b : V) (n : ℕ) := ∀ c d, P c d → cls a b = cls c d →
    pos a ≤ pos c → pos d ≤ pos b → pos c ≤ pos a + n ∨ pos b ≤ pos d + n
  have ex (a b : V) : ∃ n, upper a b n :=
    ⟨pos b, fun _ _ _ _ _ _ => Or.inr (Nat.le_add_left _ _)⟩
  let r (a b : V) := Nat.find (ex a b)
  have spec (a b : V) : upper a b (r a b) := Nat.find_spec (ex a b)
  refine ⟨r, ?_, ?_⟩
  · intro a b hab
    have hpos := gap a b a b hab hab rfl le_rfl le_rfl
    have h : upper a b (cap (cls a b) - 1) := by
      intro c d hcd he hac hdb
      have := gap a b c d hab hcd he hac hdb
      omega
    have hle : r a b ≤ cap (cls a b) - 1 := Nat.find_min' (ex a b) h
    omega
  · intro a b c d _ hcd he hac hdb
    have hpos := spec a b c d hcd he hac.le hdb.le
    have h : upper c d (r a b - 1) := by
      intro x y hxy hcls hcx hyd
      have := spec a b x y hxy (he.trans hcls) (hac.le.trans hcx) (hyd.trans hdb.le)
      omega
    have hle : r c d ≤ r a b - 1 := Nat.find_min' (ex c d) h
    omega

/- 位置 s 给出各块的次序，t 给出块内次序。跨块边的每个队列拆成
ℓ 个队列。所有块内边合起来再用 ⌊ℓ/2⌋ 个队列。 -/
private theorem expandBlocks (G : SimpleGraph V) (s t : V → ℕ) (ℓ K : ℕ)
    (ht : ∀ a, t a < ℓ)
    (hinj : ∀ a b, s a = s b → t a = t b → a = b)
    (col : V → V → ℕ)
    (hb : ∀ a b, G.Adj a b → s a < s b → col a b < K)
    (hn : ∀ a b c d, G.Adj a b → G.Adj c d →
      s a < s c → s c < s d → s d < s b → col a b ≠ col c d) :
    HasQueueLayout G (K * ℓ + ℓ / 2) := by
  let pos (a : V) := s a * ℓ + t a
  have pinj : Function.Injective pos := by
    intro a b h
    obtain ⟨hs, he⟩ := decode (ht a) (ht b) h
    exact hinj a b hs he
  have mono (a b : V) (h : pos a ≤ pos b) : s a ≤ s b :=
    first_le (ht b) h
  have close (a b : V) (h : s a = s b) : pos b < pos a + ℓ := by
    dsimp only [pos]
    rw [h]
    have := ht b
    omega
  let P (a b : V) := G.Adj a b ∧ pos a < pos b
  let cls (a b : V) := if s a = s b then K else col a b
  let cap (k : ℕ) := if k = K then ℓ / 2 else ℓ
  have classify (a b : V) (h : P a b) :
      (s a = s b ∧ cls a b = K) ∨
      (s a < s b ∧ cls a b = col a b ∧ cls a b < K) := by
    rcases (mono a b h.2.le).eq_or_lt with e | e
    · exact Or.inl ⟨e, if_pos e⟩
    · have he : cls a b = col a b := if_neg e.ne
      exact Or.inr ⟨e, he, he.symm ▸ hb a b h.1 e⟩
  have gap (a b c d : V) (hab : P a b) (hcd : P c d)
      (he : cls a b = cls c d) (hac : pos a ≤ pos c) (hdb : pos d ≤ pos b) :
      pos c < pos a + cap (cls a b) ∨ pos b < pos d + cap (cls a b) := by
    rcases classify a b hab with ⟨hs, hk⟩ | ⟨_, hcol, hk⟩
    · have hspan := close a b hs
      have hmid := hcd.2
      simp only [cap, hk, if_true]
      omega
    · simp only [cap, if_neg hk.ne]
      rcases classify c d hcd with ⟨_, hK⟩ | ⟨hmid, hcol', _⟩
      · exact False.elim (hk.ne (he.trans hK))
      rcases (mono a c hac).eq_or_lt with e₁ | h₁
      · exact Or.inl (close a c e₁)
      rcases (mono d b hdb).eq_or_lt with e₂ | h₂
      · exact Or.inr (close d b e₂)
      exact False.elim (hn a b c d hab.1 hcd.1 h₁ hmid h₂
        (hcol.symm.trans (he.trans hcol')))
  obtain ⟨r, hr, hrlt⟩ := refineClasses P pos cls cap gap
  have hrℓ (a b : V) (h : P a b) : r a b < ℓ := by
    have hlt := hr a b h
    unfold cap at hlt
    split at hlt <;> omega
  refine ⟨pos, pinj, fun a b => cls a b * ℓ + r a b, ?_, ?_⟩
  · intro a b hab hpos
    have h : P a b := ⟨hab, hpos⟩
    rcases classify a b h with ⟨_, hk⟩ | ⟨_, _, hk⟩
    · have hlt := hr a b h
      simp only [cap, hk, if_true] at hlt
      simp only [hk]
      exact Nat.add_lt_add_left hlt _
    · exact sep hk (hrℓ a b h)
  · intro a b c d hab hcd hac hmid hdb he
    have h₁ : P a b := ⟨hab, hac.trans (hmid.trans hdb)⟩
    have h₂ : P c d := ⟨hcd, hmid⟩
    obtain ⟨he₁, he₂⟩ := decode (hrℓ a b h₁) (hrℓ c d h₂) he
    exact (hrlt a b c d h₁ h₂ he₁ hac hdb).ne he₂.symm

/- 对于不同块之间的边，同层边、跨层正向边、跨层反向边各用 q 个队列，
跨层而分块相同的边共用一个队列。这里的正反方向由 H 的顶点次序 p 决定。 -/
private theorem layerQueues (G : SimpleGraph V) (layer p s : V → ℕ) (q : ℕ)
    (C : V → V → ℕ)
    (ord : ∀ a b, s a < s b → layer a < layer b ∨ (layer a = layer b ∧ p a < p b))
    (step : ∀ a b, G.Adj a b → layer a ≤ layer b + 1)
    (bound : ∀ a b, G.Adj a b → p a < p b → C a b < q)
    (avoid : ∀ a b c d, G.Adj a b → G.Adj c d →
      p a < p c → p c < p d → p d < p b → C a b ≠ C c d) :
    ∃ col : V → V → ℕ,
      (∀ a b, G.Adj a b → s a < s b → col a b < 3 * q + 1) ∧
      (∀ a b c d, G.Adj a b → G.Adj c d →
        s a < s c → s c < s d → s d < s b → col a b ≠ col c d) := by
  let col (a b : V) :=
    if layer a = layer b then C a b
    else if p a < p b then q + C a b
    else if p b < p a then 2 * q + C b a
    else 3 * q
  have classify (a b : V) (hab : G.Adj a b) (hs : s a < s b) :
      (layer a = layer b ∧ p a < p b ∧ col a b = C a b ∧ C a b < q) ∨
      (layer b = layer a + 1 ∧ p a < p b ∧ col a b = q + C a b ∧ C a b < q) ∨
      (layer b = layer a + 1 ∧ p b < p a ∧ col a b = 2 * q + C b a ∧ C b a < q) ∨
      (layer b = layer a + 1 ∧ p a = p b ∧ col a b = 3 * q) := by
    rcases ord a b hs with hl | ⟨hl, hp⟩
    · have hsucc := le_antisymm (step b a hab.symm) (show layer a + 1 ≤ layer b from hl)
      rcases lt_trichotomy (p a) (p b) with hp | hp | hp
      · exact Or.inr (Or.inl ⟨hsucc, hp, by simp [col, hl.ne, hp], bound a b hab hp⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hsucc, hp, by simp [col, hl.ne, hp]⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hsucc, hp, by simp [col, hl.ne, hp, hp.not_gt],
          bound b a hab.symm hp⟩))
    · exact Or.inl ⟨hl, hp, if_pos hl, bound a b hab hp⟩
  refine ⟨col, ?_, ?_⟩
  · intro a b hab hs
    have := classify a b hab hs
    omega
  · intro a b c d hab hcd hac hmid hdb he
    have h₁ := ord a c hac
    have h₂ := ord d b hdb
    have hab' := classify a b hab (hac.trans (hmid.trans hdb))
    have hcd' := classify c d hcd hmid
    -- 同类跨层边若嵌套，两条边的起始层必定相同。
    rcases hab' with h | h | h | h <;> rcases hcd' with k | k | k | k <;> try omega
    · exact avoid a b c d hab hcd (by omega) (by omega) (by omega) (by omega)
    · exact avoid a b c d hab hcd (by omega) (by omega) (by omega) (by omega)
    · exact avoid d c b a hcd.symm hab.symm (by omega) (by omega) (by omega) (by omega)

end LayeredQueues

open LayeredQueues

theorem OMA.solution : type_of% @OMA.S_planar_graph_maximum_queue_number.main := by
  intro V W _ _ G H q ℓ layer bag hH step proj width
  obtain ⟨rank, inj, color, bound, avoid⟩ := hH
  obtain ⟨t, ht, tinj⟩ := indexCells layer bag ℓ width
  let N := Finset.univ.sup rank + 1
  let p (a : V) := rank (bag a)
  have hp (a : V) : p a < N :=
    Nat.lt_succ_of_le (Finset.le_sup (f := rank) (Finset.mem_univ (bag a)))
  let s (a : V) := layer a * N + p a
  have hinj (a b : V) (hs : s a = s b) (he : t a = t b) : a = b := by
    obtain ⟨hl, h⟩ := decode (hp a) (hp b) hs
    exact tinj a b hl (inj h) he
  have ord (a b : V) (hs : s a < s b) :
      layer a < layer b ∨ (layer a = layer b ∧ p a < p b) := by
    rcases (first_le (hp b) hs.le).eq_or_lt with hl | hl
    · right
      refine ⟨hl, ?_⟩
      dsimp only [s] at hs
      rw [hl] at hs
      omega
    · exact Or.inl hl
  have adj (a b : V) (hab : G.Adj a b) (h : p a < p b) : H.Adj (bag a) (bag b) := by
    rcases proj a b hab with he | he
    · exact False.elim (h.ne (congrArg rank he))
    · exact he
  let C (a b : V) := color (bag a) (bag b)
  have cb (a b : V) (hab : G.Adj a b) (h : p a < p b) : C a b < q :=
    bound _ _ (adj a b hab h) h
  have cn (a b c d : V) (hab : G.Adj a b) (hcd : G.Adj c d)
      (hac : p a < p c) (hmid : p c < p d) (hdb : p d < p b) : C a b ≠ C c d :=
    avoid _ _ _ _ (adj a b hab (hac.trans (hmid.trans hdb))) (adj c d hcd hmid) hac hmid hdb
  obtain ⟨col, hb, hn⟩ := layerQueues G layer p s q C ord step cb cn
  have count : 3 * ℓ * q + 3 * ℓ / 2 = (3 * q + 1) * ℓ + ℓ / 2 := by
    rw [Nat.add_mul, one_mul, mul_right_comm 3 ℓ q]
    omega
  rw [count]
  exact expandBlocks G s t ℓ (3 * q + 1) ht hinj col hb hn
