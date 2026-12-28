import OMAStatements.S_reset_word_in_nc

/-!
本题的规模上界只计门数，未限制输出线列表的长度。对非空输入，电路只用一个 NOT 门，
输出列表有指数长度。这里证明的是给定的形式化命题。

对任意存在复位词的 n 状态自动机，逐对合并可得到长度至多 n³ 的复位词。
对每个所需的短串，都能在电路输出中找到从字母边界开始的副本，故解码后的词含有一个复位因子。
具体地，索引的高位保存整段数据，余数选出所需的一位，详见 hits。
均匀性证明从有限控制和二进制工作带出发，用寄存器实现有界迭代。
大索引只按位读取，family_L 同时检查自定界编码和索引范围。
-/

open OMA.S_reset_word_in_nc
namespace Reset
noncomputable section

/- 有限控制与带返回值的子程序。 -/
structure P (A : Type) where
  Q : Type
  [fin : Finite Q]
  start : Q
  step : Q → Option Bool → Bool → A ⊕ (Q × Bool × Move × Move)

local instance {A : Type} (p : P A) : Finite p.Q := p.fin
abbrev Tape := ℕ → Bool
structure Pos where
  i : ℕ
  t : Tape
  j : ℕ

def Pos.go (s : Pos) (b : Bool) (u v : Move) : Pos :=
  ⟨u.apply s.i, Function.update s.t s.j b, v.apply s.j⟩

variable {A B I : Type} {x : List Bool} {h : ℕ} {s t z : Pos}

inductive Path (p : P A) (x : List Bool) (h : ℕ) : p.Q → Pos → A → Pos → Prop
  | ret {q s a} (le : s.j ≤ h) (e : p.step q x[s.i]? (s.t s.j) = .inl a) :
      Path p x h q s a s
  | more {q s q' b u v a t} (le : s.j ≤ h)
      (e : p.step q x[s.i]? (s.t s.j) = .inr (q',b,u,v))
      (r : Path p x h q' (s.go b u v) a t) : Path p x h q s a t

def R (p : P A) (x : List Bool) (h : ℕ) := Path p x h p.start

def link [Finite I] {D : I → Type} (p : ∀ i, P (D i))
    (k : ∀ i, D i → A ⊕ I) (i : I) : P A where
  Q := Σ i, (p i).Q
  start := ⟨i, (p i).start⟩
  step q a b :=
    match (p q.1).step q.2 a b with
    | .inl d =>
      match k q.1 d with
      | .inl y => .inl y
      | .inr i' => .inr (⟨i', (p i').start⟩, b, .stay, .stay)
    | .inr (q',c,u,v) => .inr (⟨q.1,q'⟩,c,u,v)

@[simp] theorem stay (s : Pos) : s.go (s.t s.j) .stay .stay = s := by
  simp [Pos.go, Move.apply]

theorem relink [Finite I] {D : I → Type} {p : ∀ i, P (D i)}
    {k : ∀ i, D i → A ⊕ I} {i : I} {q : (link p k i).Q} {a : A}
    (r : Path (link p k i) x h q s a t) (l : I) :
    Path (link p k l) x h q s a t := by
  induction r with
  | ret le e => exact .ret le e
  | more le e _ ih => exact .more le e ih

theorem linking [Finite I] {D : I → Type} (p : ∀ i, P (D i))
    (k : ∀ i, D i → A ⊕ I) {i : I} {d : D i} {a : A} {q : (p i).Q}
    (r : Path (p i) x h q s d t)
    (f : match k i d with
       | .inl y => y = a ∧ t = z
       | .inr l => R (link p k l) x h t a z) :
    ∀ l, Path (link p k l) x h ⟨i,q⟩ s a z := by
  induction r with
  | @ret q s d le e =>
    cases g : k i d with
    | inl y =>
      simp only [g] at f
      obtain ⟨rfl,rfl⟩ := f
      intro l
      exact .ret le (by simp [link,e,g])
    | inr j =>
      simp only [g] at f
      intro l
      refine .more (p := link p k l) (q' := ⟨j,(p j).start⟩) (b := s.t s.j) (u := .stay) (v := .stay)
        le (by simp [link,e,g]) ?_
      rw [stay]
      exact relink f l
  | @more q s q' b u v d t le e r ih =>
    intro l
    exact .more (p := link p k l) (q' := ⟨i,q'⟩) (b := b) (u := u) (v := v)
      le (by simp [link,e]) (ih f l)

def br (A B : Type) (o : Option A) : Type := o.elim A (fun _ => B)
def branchP (p : P A) (k : A → P B) : ∀ i, P (br A B i)
  | none => p
  | some a => k a
def branchK (A B : Type) : ∀ i, br A B i → B ⊕ Option A
  | none,a => .inr (some a)
  | some _,b => .inl b

def seq [Finite A] (p : P A) (k : A → P B) : P B :=
  let ps := branchP p k
  let ks := branchK A B
  link ps ks none

theorem R.seq [Finite A] {p : P A} {k : A → P B} {a : A} {b : B}
    (r : R p x h s a t) (u : R (k a) x h t b z) :
    R (Reset.seq p k) x h s b z := by
  let ps := branchP p k
  let ks := branchK A B
  exact linking ps ks (i := none) (q := p.start) (d := a) r
    (linking ps ks (i := some a) (q := (k a).start) (d := b) u ⟨rfl,rfl⟩ (some a)) none

def loop [Finite I] (p : I → P (A ⊕ I)) (i : I) : P A :=
  link (D := fun _ => A ⊕ I) p (fun _ => id) i

theorem done [Finite I] {p : I → P (A ⊕ I)} {i : I} {a : A}
    (r : R (p i) x h s (.inl a) t) : R (loop p i) x h s a t :=
  linking (D := fun _ => A ⊕ I) p (fun _ => id) (i := i) (d := .inl a)
    (q := (p i).start) r ⟨rfl,rfl⟩ i

theorem again [Finite I] {p : I → P (A ⊕ I)} {i j : I} {a : A}
    (r : R (p i) x h s (.inr j) t) (u : R (loop p j) x h t a z) :
    R (loop p i) x h s a z :=
  linking (D := fun _ => A ⊕ I) p (fun _ => id) (i := i) (d := .inr j)
    (q := (p i).start) r u i

def peek (f : Option Bool → Bool → A) : P A where
  Q := Unit
  start := ()
  step _ a b := .inl (f a b)

def ret (a : A) := peek fun _ _ => a

theorem stop {a : A} (le : s.j ≤ h) : R (ret a) x h s a s := .ret le rfl

def act (f : Bool → Bool) (u v : Move) : P Unit where
  Q := Bool
  start := false
  step q _ b := if q then .inl () else .inr (true, f b, u,v)

theorem action {f : Bool → Bool} {u v : Move} (le : s.j ≤ h) (le' : v.apply s.j ≤ h) :
    R (act f u v) x h s () (s.go (f (s.t s.j)) u v) :=
  .more (q' := true) (b := f (s.t s.j)) (u := u) (v := v) le rfl (.ret le' rfl)

def shift (u v : Move) := act id u v

theorem shifting {u v : Move} {i j : ℕ} {w : Tape} (le : j ≤ h) (le' : v.apply j ≤ h) :
    R (shift u v) x h ⟨i,w,j⟩ () ⟨u.apply i,w,v.apply j⟩ := by
  simpa [Pos.go, shift] using
    (action (s := ⟨i,w,j⟩) (x := x) (f := id) (u := u) (v := v) le le')

def machine (p : P Bool) (e : p.Q ≃ Fin (Nat.card p.Q)) : Machine (Nat.card p.Q) where
  start := e p.start
  δ q a b := (p.step (e.symm q) a b).map id (fun r => (e r.1, r.2))

theorem machine_run {p : P Bool} {q : p.Q} {b : Bool} (e : p.Q ≃ Fin (Nat.card p.Q))
    (r : Path p x h q s b t) : ∃ n m, (machine p e).run x n ⟨e q,s.i,s.t,s.j⟩ = some (b,m) ∧
      m ≤ h := by
  induction r with
  | ret le eq => exact ⟨1,_, by simp [Machine.run,Machine.step,machine,eq],le⟩
  | @more q s q' c u v a t le eq r ih =>
    obtain ⟨n,m,he,hm⟩ := ih
    refine ⟨n+1,max s.j m, ?_, max_le le hm⟩
    have hx : (machine p e).step x ⟨e q,s.i,s.t,s.j⟩ =
        .inr ⟨e q',u.apply s.i,Function.update s.t s.j c,v.apply s.j⟩ := by
      simp [Machine.step,machine,eq]
    rw [Machine.run,hx]
    simp only [Pos.go] at he
    simp [he]


def walk (v : Move) : ℕ → P Unit
  | 0 => ret ()
  | n+1 => seq (shift .stay v) fun _ => walk v n

variable {i j d w : ℕ} {u : Tape}

theorem rightward (le : j + d ≤ h) :
    R (walk .right d) x h ⟨i,u,j⟩ () ⟨i,u,j+d⟩ := by
  induction d generalizing j with
  | zero => exact stop le
  | succ d ih =>
    rw [walk, show j + d.succ = (j+1)+d by omega]
    refine R.seq (a := ()) (shifting (j := j) (v := .right) (by omega) (by simp [Move.apply]; omega)) ?_
    exact ih (j := j+1) (by omega)

theorem leftward (le : j + d ≤ h) :
    R (walk .left d) x h ⟨i,u,j+d⟩ () ⟨i,u,j⟩ := by
  induction d with
  | zero => exact stop le
  | succ d ih =>
    rw [walk]
    refine R.seq (a := ()) (shifting le (by simp [Move.apply]; omega)) ?_
    exact ih (by omega)

def readAt (d : ℕ) : P Bool :=
  seq (walk .right d) fun _ => seq (peek fun _ b => b) fun b =>
    seq (walk .left d) fun _ => ret b

def writeAt (d : ℕ) (b : Bool) : P Unit :=
  seq (walk .right d) fun _ => seq (act (fun _ => b) .stay .stay) fun _ => walk .left d

theorem reading (le : j + d ≤ h) :
    R (readAt d) x h ⟨i,u,j⟩ (u (j+d)) ⟨i,u,j⟩ := by
  unfold readAt
  refine R.seq (rightward le) ?_
  refine R.seq (a := u (j+d)) (.ret le rfl) ?_
  exact R.seq (leftward le) (stop (by simp; omega))

theorem writing {b : Bool} (le : j + d ≤ h) :
    R (writeAt d b) x h ⟨i,u,j⟩ () ⟨i,Function.update u (j+d) b,j⟩ := by
  unfold writeAt
  refine R.seq (rightward le) ?_
  refine R.seq (a := ()) (action le le) ?_
  exact leftward le

/- 二进制寄存器。每行开头有一个标记，仅第零行置位。
   每个寄存器保存剩余商的非零标记及最低位。 -/
abbrev Dig := Bool × Bool
def digit (n : ℕ) : Dig := (decide (0 < n), decide (n % 2 = 1))
def off (r : ℕ) := 2*r+1
def cell (w : ℕ) (t : Tape) (r l : ℕ) : Dig :=
  (t (l*w+off r), t (l*w+(off r+1)))
def fits (w r : ℕ) := off r+1 < w
def mark (w : ℕ) (t : Tape) := ∀ l : ℕ, t (l*w) = decide (l=0)
def put (w : ℕ) (t : Tape) (r l : ℕ) (b : Dig) :=
  Function.update (Function.update t (l*w+off r) b.1) (l*w+(off r+1)) b.2

variable {r l a b : ℕ} {y : Dig}

theorem loc {c d : ℕ} (e : l*w+c = j*w+d) (hc : c < w) (hd : d < w) :
    l = j ∧ c = d := by
  have f : c = d := by simpa [Nat.add_mod, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd] using congrArg (· % w) e
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega : 0 < w) (by omega), f⟩

theorem mark_put (M : mark w u) (fr : fits w r) : mark w (put w u r l y) := by
  intro j
  have g : ∀ c, 0 < c → c < w → j*w ≠ l*w+c := by
    intro c hc hw e
    have := loc (c := 0) (by simpa using e : j*w+0=l*w+c) (by omega) hw
    omega
  unfold fits off at fr
  rw [put, Function.update_of_ne (g _ (by omega) (by unfold off; omega)),
    Function.update_of_ne (g _ (by unfold off; omega) (by unfold off; omega)), M]

theorem cell_put (fr : fits w r) (fa : fits w a) :
    cell w (put w u r l y) a j = if a = r ∧ j = l then y else cell w u a j := by
  unfold fits off at fr fa
  split
  · next e =>
      obtain ⟨rfl,rfl⟩ := e
      simp [cell,put,Function.update_of_ne]
  · next e =>
      have g : ∀ c d, (c = off a ∨ c = off a+1) → (d = off r ∨ d = off r+1) →
          j*w+c ≠ l*w+d := by
        unfold off
        intro c d hc hd he
        have := loc he (by omega) (by omega)
        omega
      simp only [cell,put,Function.update_of_ne (g _ _ (.inl rfl) (.inl rfl)),
        Function.update_of_ne (g _ _ (.inr rfl) (.inr rfl)),
        Function.update_of_ne (g _ _ (.inl rfl) (.inr rfl)),
        Function.update_of_ne (g _ _ (.inr rfl) (.inl rfl))]

inductive Op | clear | copy | inc | dec
instance : Finite Op := by
  let f : Bool × Bool → Op := fun
    | (false,false) => .clear
    | (false,true) => .copy
    | (true,false) => .inc
    | (true,true) => .dec
  exact Finite.of_surjective f (by
    intro o
    cases o
    · exact ⟨(false,false),rfl⟩
    · exact ⟨(false,true),rfl⟩
    · exact ⟨(true,false),rfl⟩
    · exact ⟨(true,true),rfl⟩)

def val : Op → ℕ → ℕ
  | .clear, _ => 0
  | .copy, n => n
  | .inc, n => n+1
  | .dec, n => n-1

def digitStep (o : Op) (nz bit hi : Bool) : Dig × Op :=
  match o with
  | .clear => ((false,false), .clear)
  | .copy => ((nz,bit), .copy)
  | .inc => ((true,!bit), if bit then .inc else .copy)
  | .dec => ((hi,nz && !bit), if bit then .copy else .dec)

def nextOp (o : Op) (n : ℕ) := digitStep o (digit n).1 (digit n).2 (digit (n/2)).1

theorem digitStep_ok (o : Op) (n : ℕ) :
    (nextOp o n).1 = digit (val o n) ∧ val (nextOp o n).2 (n/2) = val o n / 2 := by
  by_cases h₁ : n % 2 = 1 <;> by_cases h₂ : 0 < n <;> cases o <;>
    simp only [val] <;> simp [nextOp,digitStep,digit,h₁,h₂] <;> omega

def rewindBody (w : ℕ) (_ : Unit) : P (Unit ⊕ Unit) :=
  seq (peek fun _ c => c) fun c =>
    if c then ret (.inl ()) else seq (walk .left w) fun _ => ret (.inr ())

theorem rewinding (M : mark w u) (le : l*w ≤ h) :
    R (loop (rewindBody w) ()) x h ⟨i,u,l*w⟩ () ⟨i,u,0⟩ := by
  induction l with
  | zero =>
    apply done
    rw [Nat.zero_mul]
    unfold rewindBody
    refine R.seq (a := u 0) (.ret (by simp) rfl) ?_
    rw [show u 0 = true by simpa using M 0, if_pos rfl]
    exact stop (by simp)
  | succ l ih =>
    apply again (j := ()) (t := ⟨i,u,l*w⟩)
    · unfold rewindBody
      refine R.seq (a := u (l.succ*w)) (.ret le rfl) ?_
      rw [M, if_neg (by simp), Nat.succ_mul]
      rw [Nat.succ_mul] at le
      exact R.seq (leftward le) (stop (by simp; omega))
    · rw [Nat.succ_mul] at le
      exact ih (by omega)

def sweep (w a b : ℕ) (o : Op) : P (Unit ⊕ Op) :=
  seq (readAt (off a)) fun nz =>
  seq (readAt (off a+1)) fun bit =>
  seq (readAt (w + off a)) fun hi =>
  let ans := digitStep o nz bit hi
  seq (writeAt (off b) ans.1.1) fun _ =>
  seq (writeAt (off b+1) ans.1.2) fun _ =>
  if nz then seq (walk .right w) fun _ => ret (.inr ans.2)
  else seq (loop (rewindBody w) ()) fun _ => ret (.inl ())

abbrev Reg := ℕ → ℕ
def mixed (w : ℕ) (u : Tape) (f : Reg) (b y l : ℕ) :=
  mark w u ∧ ∀ r, fits w r → ∀ j, cell w u r j =
    digit ((if r=b ∧ j<l then y else f r) / 2^j)

def Rep (w : ℕ) (u : Tape) (f : Reg) :=
  mark w u ∧ ∀ r, fits w r → ∀ j, cell w u r j = digit (f r / 2^j)


variable {f g : Reg} {L Y : ℕ}

theorem shiftQuo (n j : ℕ) : n / 2^(j+1) = n / 2^j / 2 := by
  rw [pow_succ,Nat.div_div_eq_div_mul]

set_option maxHeartbeats 1500000 in
theorem sweep_ok {l : ℕ} {u : Tape} (ha : fits w a) (hb : fits w b) (small : f a < 2^L)
    (dest : f b ≤ f a) (o : Op) (ll : l ≤ L) (mix : mixed w u f b Y l)
    (eq : val o (f a / 2^l) = Y / 2^l) :
    ∃ v, R (loop (sweep w a b) o) x ((L+2)*w) ⟨i,u,l*w⟩ () ⟨i,v,0⟩ ∧
      Rep w v (Function.update f b Y) := by
  let n := f a / 2^l
  have bd : l*w+w+w ≤ (L+2)*w := by
    rw [show l*w+w+w = (l+2)*w by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have ea : off a + 1 < w := ha
  have eb : off b + 1 < w := hb
  have c₁ : cell w u a l = digit n := by rw [mix.2 a ha]; simp [n]
  have c₂ : cell w u a (l+1) = digit (n/2) := by rw [mix.2 a ha]; simp [n,shiftQuo]
  have t₁ : u (l*w+off a) = (digit n).1 := congrArg Prod.fst c₁
  have t₂ : u (l*w+(off a+1)) = (digit n).2 := congrArg Prod.snd c₁
  have t₃ : u (l*w+(w+off a)) = (digit (n/2)).1 := by
    rw [← add_assoc, ← Nat.succ_mul]; exact congrArg Prod.fst c₂
  let v := put w u b l (nextOp o n).1
  have e : val o n = Y / 2^l := eq
  have hm : mixed w v f b Y (l+1) := by
    refine ⟨mark_put mix.1 hb, fun r hr j => ?_⟩
    unfold v
    rw [cell_put hb hr,mix.2 r hr j,(digitStep_ok o n).1,e]
    by_cases hj : j = l
    · subst j
      by_cases hrb : r = b <;> simp [hrb]
    · split_ifs <;> first | rfl | omega
  have step : ∀ {a' : Unit ⊕ Op} {s' : Pos},
      R (if (digit n).1 then seq (walk .right w) fun _ => ret (Sum.inr (α := Unit) (nextOp o n).2)
        else seq (loop (rewindBody w) ()) fun _ => ret (.inl ()))
        x ((L+2)*w) ⟨i,v,l*w⟩ a' s' →
      R (sweep w a b o) x ((L+2)*w) ⟨i,u,l*w⟩ a' s' := by
    intro a' s' rest
    unfold sweep
    refine R.seq (reading (d := off a) (by omega)) ?_
    refine R.seq (reading (d := off a+1) (by omega)) ?_
    refine R.seq (reading (d := w+off a) (by omega)) ?_
    rw [t₁,t₂,t₃]
    refine R.seq (writing (d := off b) (by omega)) ?_
    refine R.seq (writing (d := off b+1) (by omega)) ?_
    exact rest
  by_cases hn : n = 0
  · refine ⟨v, done (step ?_),hm.1,?_⟩
    · rw [if_neg (by simp [digit,hn])]
      exact R.seq (rewinding hm.1 (by omega)) (stop (by simp))
    · intro r hr j
      rw [hm.2 r hr j]
      by_cases rb : r=b
      · subst r
        rw [Function.update_self]
        split
        · rfl
        · next hj =>
            have hle : l+1 ≤ j := by simp at hj; omega
            have hy : Y / 2^(l+1) = 0 := by
              rw [shiftQuo,← e,hn]
              cases o <;> rfl
            have h₁ := Nat.div_eq_zero_iff.mp hy
            have h₂ := Nat.div_eq_zero_iff.mp hn
            have h₃ : 2^(l+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) hle
            have h₄ : 2^l ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
            have : 0 < 2^l := by positivity
            rw [Nat.div_eq_of_lt (show f b < 2^j by omega),
              Nat.div_eq_of_lt (show Y < 2^j by omega)]
      · simp [rb]
  · have hl : l < L := lt_of_not_ge fun he =>
      hn (Nat.div_eq_of_lt (small.trans_le (Nat.pow_le_pow_right (by decide) he)))
    have e' : val (nextOp o n).2 (f a / 2^(l+1)) = Y / 2^(l+1) := by
      rw [shiftQuo,shiftQuo,← e]; exact (digitStep_ok o n).2
    obtain ⟨v',r,hv⟩ := sweep_ok (l := l+1) ha hb small dest _ hl hm e'
    refine ⟨v',again (step ?_) r,hv⟩
    rw [if_pos (by simp [digit, Nat.pos_of_ne_zero hn]),Nat.succ_mul l w]
    exact R.seq (rightward (d := w) (by omega)) (stop (by change l*w+w ≤ _; omega))
termination_by L-l


def Low (L : ℕ) (f : Reg) := ∀ r, f r < 2^L
def E (p : P A) (x : List Bool) (w L i : ℕ) (f : Reg) (a : A) (j : ℕ) (g : Reg) :=
  Low L f → Low L g ∧ ∀ u, Rep w u f →
    ∃ v, R p x ((L+2)*w) ⟨i,u,0⟩ a ⟨j,v,0⟩ ∧ Rep w v g

variable {p : P A} {v : A} {z' : B} {g' : Reg} {k : ℕ}

theorem E.seq [Finite A] {q : A → P B}
    (e : E p x w L i f v j g) (e' : E (q v) x w L j g z' k g') :
    E (Reset.seq p q) x w L i f z' k g' := by
  intro lo
  obtain ⟨lg,r⟩ := e lo
  obtain ⟨lg',r'⟩ := e' lg
  refine ⟨lg',fun t ht => ?_⟩
  obtain ⟨u,hu,ru⟩ := r t ht
  obtain ⟨s,hs,rs⟩ := r' u ru
  exact ⟨s,hu.seq hs,rs⟩

theorem E.done [Finite I] {q : I → P (A ⊕ I)} {c : I}
    (e : E (q c) x w L i f (.inl v) j g) : E (loop q c) x w L i f v j g := by
  intro lo
  refine ⟨(e lo).1,fun u hu => ?_⟩
  obtain ⟨s,hs,rs⟩ := (e lo).2 u hu
  exact ⟨s,Reset.done hs,rs⟩

theorem E.again [Finite I] {q : I → P (A ⊕ I)} {c c' : I}
    (e : E (q c) x w L i f (.inr c') j g) (e' : E (loop q c') x w L j g v k g') :
    E (loop q c) x w L i f v k g' := by
  intro lo
  obtain ⟨lg,r⟩ := e lo
  obtain ⟨lg',r'⟩ := e' lg
  refine ⟨lg',fun t ht => ?_⟩
  obtain ⟨u,hu,ru⟩ := r t ht
  obtain ⟨s,hs,rs⟩ := r' u ru
  exact ⟨s,Reset.again hu hs,rs⟩

theorem finish : E (ret v) x w L i f v i f :=
  fun lo => ⟨lo,fun t ht => ⟨t,stop (Nat.zero_le _),ht⟩⟩

def runOp (a b : ℕ) (o : Op) (w : ℕ) := loop (sweep w a b) o
abbrev upd := @Function.update ℕ (fun _ => ℕ) inferInstance

theorem run_ok {o : Op} (ha : fits w a) (hb : fits w b) (dest : f b ≤ f a)
    (small : Low L f → val o (f a) < 2^L) :
    E (runOp a b o w) x w L i f () i (upd f b (val o (f a))) := by
  intro lo
  constructor
  · intro r
    by_cases hr : r=b
    · subst r; simpa [upd] using small lo
    · simpa [upd,hr] using lo r
  · intro t ht
    have mix : mixed w t f b (val o (f a)) 0 :=
      ⟨ht.1,fun r hr j => by simp [ht.2 r hr]⟩
    simpa [runOp,upd] using sweep_ok (x := x) (i := i) ha hb (lo a) dest o (Nat.zero_le _) mix (by simp)

def clear (w a : ℕ) := runOp a a .clear w
def inc (w a : ℕ) := runOp a a .inc w
def dec (w a : ℕ) := runOp a a .dec w
def copy (w a b : ℕ) := seq (clear w b) fun _ => runOp a b .copy w

theorem clearing (ha : fits w a) : E (clear w a) x w L i f () i (upd f a 0) :=
  run_ok (o := .clear) ha ha le_rfl (fun _ => Nat.two_pow_pos _)

theorem incr (ha : fits w a) (sm : f a+1 < 2^L) :
    E (inc w a) x w L i f () i (upd f a (f a+1)) :=
  run_ok (o := .inc) ha ha le_rfl (fun _ => sm)

theorem decr (ha : fits w a) : E (dec w a) x w L i f () i (upd f a (f a-1)) :=
  run_ok (o := .dec) ha ha le_rfl (fun lo => lt_of_le_of_lt (Nat.sub_le _ _) (lo a))

theorem copying (ha : fits w a) (hb : fits w b) (hne : a ≠ b) :
    E (copy w a b) x w L i f () i (upd f b (f a)) := by
  unfold copy
  refine E.seq (clearing hb) ?_
  simpa [upd,val,hne] using (run_ok (o := .copy) (x := x) (i := i) (L := L) (f := upd f b 0)
    ha hb (by simp [upd]) (fun lo => lo a))

def nz (a : ℕ) := readAt (off a)

theorem nonzero (ha : fits w a) : E (nz a) x w L i f (decide (0 < f a)) i f := by
  intro lo
  refine ⟨lo, fun u hu => ⟨u,?_,hu⟩⟩
  have eq := congrArg Prod.fst (hu.2 a ha 0)
  simp [cell,digit] at eq
  have h : w ≤ (L+2)*w := Nat.le_mul_of_pos_left _ (by omega)
  unfold fits at ha
  simpa [nz,eq] using (reading (x := x) (i := i) (j := 0) (u := u) (d := off a)
    (h := (L+2)*w) (by omega))

def input := peek fun c _ => c
theorem input_ok : E input x w L i f x[i]? i f :=
  fun lo => ⟨lo, fun u hu => ⟨u,.ret (Nat.zero_le _) rfl,hu⟩⟩

theorem move_ok {m : Move} : E (shift m .stay) x w L i f () (m.apply i) f :=
  fun lo => ⟨lo, fun u hu => ⟨u,shifting (Nat.zero_le _) (Nat.zero_le _),hu⟩⟩

/- 输入磁头的移动与计数。 -/
def goBody (w r : ℕ) (m : Move) (_ : Unit) : P (Unit ⊕ Unit) :=
  seq (nz r) fun c => if c then
    seq (dec w r) fun _ => seq (shift m .stay) fun _ => ret (.inr ())
  else ret (.inl ())

def go (w r : ℕ) (m : Move) := loop (goBody w r m) ()

theorem go_ok (hr : fits w r) (m : Move) :
    E (go w r m) x w L i f () (m.apply^[f r] i) (upd f r 0) := by
  generalize eq : f r = n
  induction n generalizing i f with
  | zero =>
    apply E.done
    unfold goBody
    refine E.seq (nonzero hr) ?_
    rw [eq,if_neg (by simp), ← eq,show upd f r (f r) = f by simp [upd]]
    rw [eq]
    exact finish
  | succ n ih =>
    have recu := ih (i := m.apply i) (f := upd f r (f r-1)) (by simp [upd, eq])
    rw [Function.iterate_succ_apply]
    simp only [upd, Function.update_idem] at recu
    refine E.again ?_ recu
    unfold goBody
    refine E.seq (nonzero hr) ?_
    rw [if_pos (by simp [eq])]
    exact E.seq (decr hr) (E.seq move_ok finish)

def lenBody (w r : ℕ) (_ : Unit) : P (Unit ⊕ Unit) :=
  seq input fun c => if c.isSome then
    seq (inc w r) fun _ => seq (shift .right .stay) fun _ => ret (.inr ())
  else ret (.inl ())

theorem count_ok (hr : fits w r) (sm : x.length < 2^L) (hi : i ≤ x.length) (eq : f r = i) :
    E (loop (lenBody w r) ()) x w L i f () x.length (upd f r x.length) := by
  induction hi using Nat.decreasingInduction generalizing f with
  | self =>
    apply E.done
    unfold lenBody
    refine E.seq input_ok ?_
    rw [if_neg (by simp),← eq,show upd f r (f r) = f by simp [upd]]
    exact finish
  | of_succ i hi ih =>
    have recu := ih (f := upd f r (f r+1)) (by simp [upd, eq])
    simp only [upd,Function.update_idem] at recu
    refine E.again ?_ recu
    unfold lenBody
    refine E.seq input_ok ?_
    rw [if_pos (by simp [hi])]
    exact E.seq (incr hr (by omega)) (E.seq move_ok finish)

theorem go_right (hr : fits w r) :
    E (go w r .right) x w L 0 f () (f r) (upd f r 0) := by
  have g : ∀ n, Move.right.apply^[n] 0 = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih]; rfl
  rw [← g (f r)]
  exact go_ok hr _

theorem go_left (hr : fits w r) (eq : f r = i) :
    E (go w r .left) x w L i f () 0 (upd f r 0) := by
  have g : ∀ n, Move.left.apply^[n] n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply]; exact ih
  have he := go_ok (i := i) (x := x) (L := L) (f := f) hr .left
  rw [eq,g] at he
  exact he

/- 带参数的对数空间函数。取足够大的常数 w，同时用作行宽和对数空间界的系数。 -/
open Filter

def lg (x : List Bool) := Nat.clog 2 (x.length+2)+1

def Same (d : ℕ) (f g : Reg) := ∀ r, r < d → g r = f r

theorem Same.trans (h : Same d f g) (h' : Same d g g') : Same d f g' :=
  fun r hr => (h' r hr).trans (h r hr)

theorem Same.mono (h : Same d f g) (e : a ≤ d) : Same a f g :=
  fun r hr => h r (lt_of_lt_of_le hr e)

theorem same_up {n : ℕ} (e : d ≤ a) : Same d f (upd f a n) := by
  intro r hr
  simp [upd,show r ≠ a by omega]

structure Ctx (A : Type) where
  x : A → List Bool
  d : ℕ
  ok : A → Reg → Prop
  keep : ∀ {a f g}, ok a f → Same d f g → ok a g

variable {G : Ctx A} {H : Ctx B} {F J K : A → ℕ} {m : ℕ}

def Ext (H : Ctx B) (G : Ctx A) (p : B → A) :=
  G.d ≤ H.d ∧ (∀ b, H.x b = G.x (p b)) ∧ ∀ b f, H.ok b f → G.ok (p b) f

def Small (G : Ctx A) (F : A → ℕ) :=
  ∀ᶠ w : ℕ in atTop, ∀ a, F a < 2^(w*lg (G.x a))

theorem Small.mono (s : Small G F) (e : ∀ a, J a ≤ F a) : Small G J := by
  filter_upwards [s] with w h a using lt_of_le_of_lt (e a) (h a)

theorem Small.extn {p : B → A} (s : Small G F) (e : Ext H G p) :
    Small H (fun b => F (p b)) := by
  filter_upwards [s] with w h b
  rw [e.2.1]; exact h _

theorem sc (n : ℕ) : Small G (fun _ => n) := by
  filter_upwards [eventually_ge_atTop n] with w hw a
  exact (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide)
    (hw.trans (Nat.le_mul_of_pos_right _ (by unfold lg; omega))))

theorem slen : Small G (fun a => (G.x a).length) := by
  filter_upwards [eventually_ge_atTop 1] with w hw a
  have le : lg (G.x a) ≤ w*lg (G.x a) := Nat.le_mul_of_pos_left _ hw
  exact lt_of_lt_of_le (show (G.x a).length < (G.x a).length+2 by omega)
    ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (by unfold lg at *; omega)))

theorem Small.pair (s : Small G F) (t : Small G J) :
    Small G (fun a => F a + J a) ∧ Small G (fun a => F a * J a) := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (s.and t)
  suffices ∀ᶠ w : ℕ in atTop, (∀ a, F a + J a < 2^(w*lg (G.x a))) ∧
      ∀ a, F a * J a < 2^(w*lg (G.x a)) from eventually_and.1 this
  filter_upwards [eventually_ge_atTop (n+1+(n+1))] with w hw
  have both (a : A) : F a + J a < 2^(w*lg (G.x a)) ∧ F a * J a < 2^(w*lg (G.x a)) := by
    have h₁ := (hn (n+1) (by omega)).1 a
    have h₂ := (hn (n+1) (by omega)).2 a
    have h₃ := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right (lg (G.x a)) hw)
    rw [add_mul,pow_add] at h₃
    generalize 2^((n+1)*lg (G.x a)) = v at h₁ h₂ h₃
    constructor
    · by_cases h : v ≤ 1
      · have : v = 1 := by omega
        subst v; omega
      · nlinarith
    · exact (Nat.mul_lt_mul_of_lt_of_lt h₁ h₂).trans_le h₃
  exact ⟨fun a => (both a).1,fun a => (both a).2⟩

theorem Small.add (s : Small G F) (t : Small G J) : Small G (fun a => F a + J a) :=
  (s.pair t).1
theorem Small.mul (s : Small G F) (t : Small G J) : Small G (fun a => F a * J a) :=
  (s.pair t).2

def Runs (G : Ctx A) (F : A → ℕ) (m w : ℕ) (p : P Unit) :=
  ∀ a f, G.ok a f → ∃ g, E p (G.x a) w (w*lg (G.x a)) 0 f () 0 g ∧
    Same m f g ∧ g m = F a

structure C (G : Ctx A) (F : A → ℕ) : Prop where
  sm : Small G F
  run : ∀ m, G.d ≤ m → ∀ᶠ w in atTop, ∃ p, Runs G F m w p

theorem wide (m : ℕ) : ∀ᶠ w in atTop, fits w m :=
  eventually_gt_atTop (off m+1)

theorem C.lift {p : B → A} (s : C G F) (e : Ext H G p) : C H (fun b => F (p b)) := by
  refine ⟨s.sm.extn e,fun m hm => ?_⟩
  filter_upwards [s.run m (e.1.trans hm)] with w hw
  obtain ⟨q,hq⟩ := hw
  refine ⟨q,fun b f hb => ?_⟩
  rw [e.2.1]
  exact hq _ f (e.2.2 b f hb)

theorem C.reg (sm : Small G F) (hr : r < G.d)
    (e : ∀ a f, G.ok a f → f r = F a) : C G F := by
  refine ⟨sm,fun m hm => ?_⟩
  filter_upwards [wide r,wide m] with w h₁ h₂
  exact ⟨copy w r m,fun a f ha => ⟨_,copying h₁ h₂ (by omega),same_up le_rfl,
    by simp [upd,e a f ha]⟩⟩

theorem cz : C G (fun _ => 0) := by
  refine ⟨sc _,fun m _ => ?_⟩
  filter_upwards [wide m] with w hw
  exact ⟨clear w m,fun a f _ => ⟨_,clearing hw,same_up le_rfl,by simp [upd]⟩⟩

theorem C.succ (s : C G F) : C G (fun a => F a+1) := by
  have sm := s.sm.add (sc 1)
  refine ⟨sm,fun m hm => ?_⟩
  filter_upwards [s.run m hm,wide m,sm] with w hw h₁ h₂
  obtain ⟨p,hp⟩ := hw
  refine ⟨seq p (fun _ => inc w m),fun a f ha => ?_⟩
  obtain ⟨g,e,hg,eg⟩ := hp a f ha
  exact ⟨_,e.seq (incr h₁ (by rw [eg]; exact h₂ a)),hg.trans (same_up le_rfl),by simp [upd,eg]⟩

theorem C.pred (s : C G F) : C G (fun a => F a-1) := by
  refine ⟨s.sm.mono (fun a => Nat.sub_le _ _),fun m hm => ?_⟩
  filter_upwards [s.run m hm,wide m] with w hw h₁
  obtain ⟨p,hp⟩ := hw
  refine ⟨seq p (fun _ => dec w m),fun a f ha => ?_⟩
  obtain ⟨g,e,hg,eg⟩ := hp a f ha
  exact ⟨_,e.seq (decr h₁),hg.trans (same_up le_rfl),by simp [upd,eg]⟩

theorem cc (n : ℕ) : C G (fun _ => n) := by
  induction n with
  | zero => exact cz
  | succ _ ih => exact ih.succ

theorem C.cond (s : C G F) (t : C G J) (u : C G K) :
    C G (fun a => if 0 < F a then J a else K a) := by
  refine ⟨(t.sm.add u.sm).mono (by intro a; split <;> omega),fun m hm => ?_⟩
  filter_upwards [s.run m hm,t.run m hm,u.run m hm,wide m] with w h₁ h₂ h₃ hw
  obtain ⟨p,hp⟩ := h₁
  obtain ⟨q,hq⟩ := h₂
  obtain ⟨v,hv⟩ := h₃
  refine ⟨seq p (fun _ => seq (nz m) (fun b => if b then q else v)),fun a f ha => ?_⟩
  obtain ⟨g,e,hg,eg⟩ := hp a f ha
  have ok := G.keep ha (hg.mono hm)
  by_cases hx : 0 < F a
  · obtain ⟨l,r,hl,el⟩ := hq a g ok
    refine ⟨l,E.seq e (E.seq (nonzero hw) ?_),hg.trans hl,by simpa [hx] using el⟩
    simpa [eg,hx] using r
  · obtain ⟨l,r,hl,el⟩ := hv a g ok
    refine ⟨l,E.seq e (E.seq (nonzero hw) ?_),hg.trans hl,by simpa [hx] using el⟩
    simpa [eg,hx] using r


theorem clen : C G (fun a => (G.x a).length) := by
  refine ⟨slen,fun m hm => ?_⟩
  filter_upwards [wide m,wide (m+1),slen (G := G)] with w hw hw' sm
  refine ⟨seq (clear w m) fun _ => seq (loop (lenBody w m) ()) fun _ =>
    seq (copy w m (m+1)) fun _ => go w (m+1) .left,fun a f ha => ?_⟩
  let n := (G.x a).length
  let g := upd (upd f m 0) m n
  let l := upd g (m+1) (g m)
  refine ⟨upd l (m+1) 0,?_,?_,?_⟩
  · refine E.seq (clearing hw) ?_
    refine E.seq (count_ok hw (sm a) (Nat.zero_le _) (by simp [upd])) ?_
    refine E.seq (copying hw hw' (by omega)) ?_
    exact go_left hw' (by simp [upd])
  · exact (((same_up (d := m) le_rfl).trans (same_up le_rfl)).trans
      (same_up (by omega))).trans (same_up (by omega))
  · simp [l,g,n,upd]

theorem C.read (s : C G F) :
    C G (fun a => ((G.x a)[F a]?.getD false).toNat) := by
  refine ⟨(sc 1).mono (by intro a; exact Bool.toNat_le _),fun m hm => ?_⟩
  filter_upwards [s.run m hm,wide m,wide (m+1),sc (G := G) 1] with w h hw hw' sm
  obtain ⟨p,hp⟩ := h
  refine ⟨seq p fun _ => seq (copy w m (m+1)) fun _ => seq (go w (m+1) .right) fun _ =>
    seq input fun c => seq (go w m .left) fun _ =>
    if c.getD false then inc w m else ret (),fun a f ha => ?_⟩
  obtain ⟨g,e,hg,eg⟩ := hp a f ha
  let v := upd g (m+1) (g m)
  let l := upd v (m+1) 0
  let t := upd l m 0
  have tv : l m = v (m+1) := by simp [l,v,upd]
  have tv' : v (m+1) = F a := by simp [v,upd,eg]
  have he : E (if (G.x a)[v (m+1)]?.getD false then inc w m else ret ())
      (G.x a) w (w*lg (G.x a)) 0 t () 0
      (upd l m ((G.x a)[F a]?.getD false).toNat) := by
    rw [tv']
    split
    · next h₁ =>
      have hx := incr (f := t) (x := G.x a) (i := 0) (L := w*lg (G.x a)) hw
        (by simpa [t,upd] using sm a)
      simpa [t,upd,h₁] using hx
    · next h₁ =>
      simp only [Bool.not_eq_true] at h₁
      rw [h₁]
      exact finish
  refine ⟨_,E.seq e (E.seq (copying hw hw' (by omega)) (E.seq (go_right hw')
    (E.seq input_ok (E.seq (go_left hw tv) he)))),?_,by simp [upd]⟩
  exact ((hg.trans (same_up (by omega))).trans (same_up (by omega))).trans (same_up le_rfl)

def iterBody (w m : ℕ) (p : P Unit) (_ : Unit) : P (Unit ⊕ Unit) :=
  seq (nz m) fun b =>
    if b then
      seq p fun _ => seq (copy w (m+3) (m+1)) fun _ =>
      seq (inc w (m+2)) fun _ => seq (dec w m) fun _ => ret (.inr ())
    else seq (copy w (m+1) m) fun _ => ret (.inl ())

abbrev Stages (F : A → ℕ) := Σ a, Fin (F a)
def stage (G : Ctx A) (F : A → ℕ) (V : A → ℕ → ℕ) (m : ℕ) (hm : G.d ≤ m) :
    Ctx (Stages F) where
  x z := G.x z.1
  d := m+3
  ok z f := G.ok z.1 f ∧ f (m+1) = V z.1 z.2 ∧ f (m+2) = z.2
  keep := by
    intro a f g ha hg
    exact ⟨G.keep ha.1 (hg.mono (by omega)),(hg _ (by omega)).trans ha.2.1,
      (hg _ (by omega)).trans ha.2.2⟩

theorem iter_ok {V : A → ℕ → ℕ} {p : P Unit} {a : A} (hm : G.d ≤ m)
    (h₀ : fits w m) (h₁ : fits w (m+1)) (h₂ : fits w (m+2)) (h₃ : fits w (m+3))
    (run : Runs (stage G F V m hm) (fun z => V z.1 (z.2.val+1)) (m+3) w p)
    (sm : F a < 2^(w*lg (G.x a))) (hi : i ≤ F a)
    (ok : G.ok a f) (e₀ : f m = F a - i) (e₁ : f (m+1) = V a i) (e₂ : f (m+2) = i) :
    ∃ g, E (loop (iterBody w m p) ()) (G.x a) w (w*lg (G.x a)) 0 f () 0 g ∧
      Same m f g ∧ g m = V a (F a) := by
  induction hi using Nat.decreasingInduction generalizing f with
  | self =>
    refine ⟨upd f m (f (m+1)), E.done ?_,same_up le_rfl,by simp [upd,e₁]⟩
    unfold iterBody
    refine E.seq (nonzero h₀) ?_
    rw [if_neg (by simp [e₀])]
    exact E.seq (copying h₁ h₀ (by omega)) finish
  | of_succ i hi ih =>
    obtain ⟨g,eg,hg,og⟩ := run ⟨a,⟨i,hi⟩⟩ f ⟨ok,e₁,e₂⟩
    change g (m+3) = V a (i+1) at og
    let v := upd g (m+1) (g (m+3))
    let l := upd v (m+2) (v (m+2)+1)
    let t := upd l m (l m-1)
    have hsm : Same m f t := ((hg.mono (by omega)).trans (same_up (by omega))).trans
      ((same_up (by omega)).trans (same_up le_rfl))
    have hv : v (m+2) = i := by simp [v,upd,hg (m+2) (by omega),e₂]
    have hl : l m = F a-i := by simp [l,v,upd,hg m (by omega),e₀]
    obtain ⟨s,es,hs,os⟩ := ih (f := t) (G.keep ok (hsm.mono hm))
      (by simp [t,upd,hl];omega) (by simp [t,l,v,upd,og]) (by simp [t,l,upd,hv])
    refine ⟨s,E.again ?_ es,hsm.trans hs,os⟩
    unfold iterBody
    refine E.seq (nonzero h₀) ?_
    rw [if_pos (by simp [e₀]; omega)]
    refine E.seq eg (E.seq (copying h₃ h₁ (by omega)) ?_)
    exact E.seq (incr h₂ (by change v (m+2)+1 < 2^(w*lg (G.x a)); omega)) (E.seq (decr h₀) finish)


theorem C.iter {V : A → ℕ → ℕ} (s : C G F) (base : C G (fun a => V a 0))
    (bd : Small G J) (vb : ∀ a i, i ≤ F a → V a i ≤ J a)
    (step : ∀ (D : Ctx (Stages F)), Ext D G Sigma.fst →
      C D (fun z => z.2.val) → C D (fun z => V z.1 z.2) →
      C D (fun z => V z.1 (z.2.val+1))) :
    C G (fun a => V a (F a)) := by
  refine ⟨bd.mono (fun a => vb a _ le_rfl),fun m hm => ?_⟩
  let D := stage G F V m hm
  have e : Ext D G Sigma.fst := ⟨by change G.d ≤ m+3;omega,fun _ => rfl,fun _ _ h => h.1⟩
  have hi : C D (fun z => z.2.val) :=
    C.reg (r := m+2) ((s.sm.extn e).mono (fun z => z.2.isLt.le)) (by exact Nat.lt_succ_self _)
      (fun _ _ h => h.2.2)
  have hv : C D (fun z => V z.1 z.2) :=
    C.reg (r := m+1) ((bd.extn e).mono (fun z => vb _ _ z.2.isLt.le))
      (by change m+1 < m+3; omega) (fun _ _ h => h.2.1)
  filter_upwards [s.run m hm,base.run (m+1) (by omega),(step D e hi hv).run (m+3) le_rfl,
    wide m,wide (m+1),wide (m+2),wide (m+3),s.sm] with w hp hq hu h₀ h₁ h₂ h₃ sm
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  obtain ⟨u,hu⟩ := hu
  refine ⟨seq p fun _ => seq q fun _ => seq (clear w (m+2)) fun _ =>
    loop (iterBody w m u) (),fun a f ha => ?_⟩
  obtain ⟨g,eg,hg,og⟩ := hp a f ha
  obtain ⟨l,el,hl,ol⟩ := hq a g (G.keep ha (hg.mono hm))
  have ht : Same m f (upd l (m+2) 0) :=
    (hg.trans (hl.mono (by omega))).trans (same_up (by omega))
  obtain ⟨z,ez,hz,oz⟩ := iter_ok hm h₀ h₁ h₂ h₃ hu (sm a) (Nat.zero_le _)
    (G.keep ha (ht.mono hm)) (by simp [upd,hl m (by omega),og]) (by simp [upd,ol]) (by simp [upd])
  exact ⟨z,E.seq eg (E.seq el (E.seq (clearing h₂) ez)),ht.trans hz,oz⟩

theorem C.add (s : C G F) (t : C G J) : C G (fun a => F a + J a) :=
  C.iter (V := fun a i => F a + i) t s (s.sm.add t.sm) (fun _ _ h => Nat.add_le_add_left h _)
    (fun _ _ _ v => v.succ)

theorem C.sub (s : C G F) (t : C G J) : C G (fun a => F a - J a) := by
  refine C.iter (V := fun a i => F a - i) t s s.sm (fun _ _ _ => Nat.sub_le _ _) ?_
  intro D e u v
  simpa only [Nat.sub_sub] using v.pred

theorem C.mul (s : C G F) (t : C G J) : C G (fun a => F a * J a) := by
  refine C.iter (V := fun a i => F a * i) t (by simpa using (cz (G := G)))
    (s.sm.mul t.sm) (fun _ _ h => Nat.mul_le_mul_left _ h) ?_
  intro D e u v
  simpa only [Nat.mul_succ] using v.add (s.lift e)

theorem C.congr (s : C G F) (e : ∀ a, F a = J a) : C G J :=
  (funext e : F = J) ▸ s

def T (G : Ctx A) (p : A → Prop) : Prop :=
  ∃ F, C G F ∧ ∀ a, 0 < F a ↔ p a

variable {U V : A → Prop}

theorem C.pos (s : C G F) : T G (fun a => 0 < F a) := ⟨F,s,fun _ => Iff.rfl⟩
theorem C.lt (s : C G F) (t : C G J) : T G (fun a => F a < J a) :=
  ⟨_,t.sub s,fun _ => Nat.sub_pos_iff_lt⟩

theorem T.congr (s : T G U) (e : ∀ a, U a ↔ V a) : T G V :=
  (show U = V from funext fun a => propext (e a)) ▸ s

theorem T.lift {p : B → A} (s : T G U) (e : Ext H G p) : T H (fun b => U (p b)) := by
  obtain ⟨_,h,h'⟩ := s
  exact ⟨_,h.lift e,fun b => h' _⟩

theorem T.ite [DecidablePred U] (s : T G U) (t : C G J) (u : C G K) :
    C G (fun a => if U a then J a else K a) := by
  obtain ⟨f,h,h'⟩ := s
  exact (h.cond t u).congr (fun a => by simp only [h' a])

theorem T.not (s : T G U) : T G (fun a => ¬ U a) := by
  classical
  exact ⟨_,s.ite cz (cc 1),fun a => by by_cases h : U a <;> simp [h]⟩

theorem C.le (s : C G F) (t : C G J) : T G (fun a => F a ≤ J a) :=
  (t.lt s).not.congr (fun _ => not_lt)

theorem T.and (s : T G U) (t : T G V) : T G (fun a => U a ∧ V a) := by
  obtain ⟨_,h,h'⟩ := s
  obtain ⟨_,k,k'⟩ := t
  exact ⟨_,h.mul k,fun a => by dsimp only; rw [← h' a,← k' a]; simp [Nat.pos_iff_ne_zero]⟩

theorem T.or (s : T G U) (t : T G V) : T G (fun a => U a ∨ V a) :=
  (s.not.and t.not).not.congr (fun _ => by tauto)

theorem C.eq (s : C G F) (t : C G J) : T G (fun a => F a = J a) :=
  ((s.le t).and (t.le s)).congr (fun _ => le_antisymm_iff.symm)

theorem C.div (s : C G F) (t : C G J) : C G (fun a => F a / J a) := by
  refine C.iter (V := fun a i => i / J a) s (by simpa using (cz (G := G)))
    s.sm (fun _ _ h => (Nat.div_le_self _ _).trans h) ?_
  intro D e u v
  have j := t.lift e
  refine ((j.pos.and ((v.succ.mul j).le u.succ)).ite v.succ v).congr ?_
  intro z
  let n := z.2.val
  let b := J z.1
  suffices (if 0 < b ∧ (n/b+1)*b ≤ n+1 then n/b+1 else n/b) = (n+1)/b from this
  by_cases hb : 0 < b
  · have h₁ := Nat.div_mul_le_self n b
    have h₂ := Nat.lt_mul_div_succ n hb
    rw [mul_comm b] at h₂
    split
    · next h =>
      symm; apply Nat.div_eq_of_lt_le h.2
      rw [Nat.succ_mul];omega
    · next h => symm; exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · simp [show b=0 by omega]

theorem C.mod (s : C G F) (t : C G J) : C G (fun a => F a % J a) :=
  (s.sub (t.mul (s.div t))).congr fun _ => (Nat.mod_eq_sub _ _).symm

theorem C.shr (s : C G F) (t : C G J) : C G (fun a => F a / 2^J a) := by
  refine C.iter (V := fun a i => F a / 2^i) t (by simpa using s)
    s.sm (fun _ _ _ => Nat.div_le_self _ _) ?_
  intro D e u v
  exact (v.div (cc 2)).congr fun _ => (shiftQuo _ _).symm

theorem C.bit (s : C G F) (t : C G J) : T G (fun a => (F a).testBit (J a) = true) :=
  (((s.shr t).mod (cc 2)).eq (cc 1)).congr (fun a => by simp [Nat.testBit_eq_decide_div_mod_eq])


theorem C.size (s : C G F) : C G (fun a => (F a).size) := by
  have h : ∀ a, (F a).size ≤ F a := fun a => Nat.size_le.mpr Nat.lt_two_pow_self
  suffices C G (fun a => min (F a).size (F a)) from
    this.congr (fun a => min_eq_left (h a))
  refine C.iter (V := fun a i => min (F a).size i) s (by simpa using (cz (G := G)))
    s.sm (fun a _ _ => (min_le_left _ _).trans (h a)) ?_
  intro D e u v
  refine (((s.lift e).shr u).pos.ite v.succ v).congr ?_
  intro z
  simp only [Nat.div_pos_iff, Nat.two_pow_pos, true_and, ← Nat.lt_size]
  split <;> omega

theorem allLT {Q : A → ℕ → Prop} (s : C G F)
    (t : ∀ D : Ctx (Stages F), Ext D G Sigma.fst → C D (fun z => z.2.val) →
        T D (fun z => Q z.1 z.2)) : T G (fun a => ∀ i < F a, Q a i) := by
  classical
  let W (a : A) (i : ℕ) := if ∀ j < i, Q a j then 1 else 0
  have step : ∀ a i, W a (i+1) = if Q a i then W a i else 0 := by
    intro a i
    have h : (∀ j < i+1, Q a j) ↔ (∀ j < i, Q a j) ∧ Q a i := by
      constructor
      · exact fun e => ⟨fun j hj => e _ (by omega),e _ (by omega)⟩
      · rintro ⟨e,f⟩ j hj
        by_cases he : j = i
        · exact he.symm ▸ f
        · exact e _ (by omega)
    unfold W
    rw [if_congr h rfl rfl]
    by_cases e : Q a i <;> simp [e]
  have c : C G (fun a => W a (F a)) := by
    refine C.iter (V := W) s (by simpa [W] using (cc (G := G) 1)) (sc 1)
      (by intro a i _; unfold W; split <;> omega) ?_
    intro D e u v
    exact ((t D e u).ite v cz).congr (fun z => (step _ _).symm)
  exact c.pos.congr (fun a => by unfold W; split <;> simp_all)

theorem someLT {Q : A → ℕ → Prop} (s : C G F)
    (t : ∀ D : Ctx (Stages F), Ext D G Sigma.fst → C D (fun z => z.2.val) →
        T D (fun z => Q z.1 z.2)) : T G (fun a => ∃ i < F a, Q a i) :=
  (allLT (Q := fun a i => ¬ Q a i) s (fun D e u => (t D e u).not)).not.congr
    (fun a => by push Not; rfl)

theorem T.iff (s : T G U) (t : T G V) : T G (fun a => U a ↔ V a) :=
  ((s.and t).or (s.not.and t.not)).congr (fun _ => by tauto)

theorem C.get (s : C G F) : T G (fun a => (G.x a)[F a]?.getD false = true) :=
  s.read.pos.congr (fun a => by cases (G.x a)[F a]?.getD false <;> decide)

def root : Ctx (List Bool) := ⟨id,0,fun _ _ => True,fun _ _ => trivial⟩

theorem toL {Q : List Bool → Prop} (h : T root Q) : InL Q := by
  obtain ⟨f,c,iff⟩ := h
  obtain ⟨w,⟨p,hp⟩,hw⟩ := ((c.run 0 le_rfl).and (wide 0)).exists
  let q := seq (writeAt 0 true) (fun _ => seq p (fun _ => nz 0))
  let e := Finite.equivFin q.Q
  refine ⟨_,machine q e,(w+2)*w,fun x => ?_⟩
  let t : Tape := fun _ => false
  let u := Function.update t 0 true
  have hu : Rep w u (fun _ => 0) := by
    have hw' : w ≠ 0 := by unfold fits off at hw;omega
    constructor
    · intro l
      by_cases hl : l=0 <;> simp [u,t,hl,hw']
    · intro r _ j
      simp [cell,off,u,t,digit]
  obtain ⟨g,r,_,eg⟩ := hp x (fun _ => 0) trivial
  have run : E (seq p (fun _ => nz 0)) x w (w*lg x) 0 (fun _ => 0) (decide (0 < g 0)) 0 g :=
    E.seq r (nonzero hw)
  obtain ⟨v,hv,_⟩ := (run (fun _ => Nat.two_pow_pos _)).2 u hu
  have rq : R q x ((w*lg x+2)*w) ⟨0,t,0⟩ (decide (0 < g 0)) ⟨0,v,0⟩ :=
    R.seq (writing (by simp)) hv
  obtain ⟨n,m,hm,le⟩ := machine_run e rq
  refine ⟨n,_,m,hm,by simp [eg,iff x],le.trans ?_⟩
  change (w*lg x+2)*w ≤ (w+2)*w*lg x
  have hh : 1 ≤ lg x := by unfold lg;omega
  calc
    _ ≤ (w*lg x+2*lg x)*w := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/- 大数只需要支持逐位访问。 -/
structure Big (G : Ctx A) (F : A → ℕ) : Prop where
  bd : ∃ J, C G J ∧ ∀ a, F a < 2^J a
  get : ∀ {B : Type} {H : Ctx B} {p : B → A} {K : B → ℕ}, Ext H G p → C H K →
    T H (fun b => (F (p b)).testBit (K b) = true)

theorem Ext.trans {D : Ctx I} {p : B → A} {q : I → B} (e : Ext H G p)
    (h : Ext D H q) : Ext D G (fun i => p (q i)) :=
  ⟨e.1.trans h.1,fun i => (h.2.1 i).trans (e.2.1 _),fun _ _ g => e.2.2 _ _ (h.2.2 _ _ g)⟩
theorem reflE : Ext G G id := ⟨le_rfl,fun _ => rfl,fun _ _ h => h⟩

theorem Big.lift {p : B → A} (s : Big G F) (e : Ext H G p) : Big H (fun b => F (p b)) := by
  obtain ⟨_,h,b⟩ := s.bd
  exact ⟨⟨_,h.lift e,fun _ => b _⟩,fun he k => s.get (e.trans he) k⟩

theorem Big.bit (s : Big G F) (t : C G J) : T G (fun a => (F a).testBit (J a) = true) :=
  s.get reflE t

theorem C.big (s : C G F) : Big G F :=
  ⟨⟨_,s,fun _ => Nat.lt_two_pow_self⟩,fun e t => (s.lift e).bit t⟩

theorem Big.eq (s : Big G F) (t : Big G J) : T G (fun a => F a = J a) := by
  obtain ⟨n,hn,bn⟩ := s.bd
  obtain ⟨m,hm,bm⟩ := t.bd
  refine (allLT (Q := fun a i => (F a).testBit i = true ↔ (J a).testBit i = true)
    (hn.add hm) (fun _ e u => (s.get e u).iff (t.get e u))).congr ?_
  intro a
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases he : i < n a + m a
    · exact Bool.eq_iff_iff.mpr (h i he)
    · rw [Nat.testBit_lt_two_pow ((bn a).trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow ((bm a).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  · intro h i _; rw [h]

theorem Big.lt (s : Big G F) (t : C G J) : T G (fun a => F a < J a) := by
  refine (someLT (Q := fun a i => F a = i) t (fun _ e u => (s.lift e).eq u.big)).congr ?_
  intro a
  simp

theorem Big.shr (s : Big G F) (t : C G J) : Big G (fun a => F a / 2^J a) := by
  obtain ⟨n,h,b⟩ := s.bd
  refine ⟨⟨_,h,fun _ => (Nat.div_le_self _ _).trans_lt (b _)⟩,?_⟩
  intro B H p k e u
  simpa only [Nat.testBit_div_two_pow] using s.get e (u.add (t.lift e))

theorem Big.low (s : Big G F) (t : C G J) : Big G (fun a => F a % 2^J a) := by
  refine ⟨⟨_,t,fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)⟩,?_⟩
  intro B H p k e u
  simpa [Nat.testBit_mod_two_pow] using (u.lt (t.lift e)).and (s.get e u)

theorem Big.size (s : Big G F) : C G (fun a => (F a).size) := by
  obtain ⟨n,h,b⟩ := s.bd
  suffices C G (fun a => min (F a).size (n a)) from
    this.congr (fun a => min_eq_left (Nat.size_le.mpr (b a)))
  refine C.iter (V := fun a i => min (F a).size i) h (by simpa using (cz (G := G)))
    h.sm (fun _ i hi => (min_le_right _ i).trans hi) ?_
  intro D e u v
  refine (((s.lift e).shr u).eq cz.big).not.ite v.succ v |>.congr ?_
  intro z
  simp only [← Nat.pos_iff_ne_zero,Nat.div_pos_iff,Nat.two_pow_pos,true_and, ← Nat.lt_size]
  split <;> omega

theorem Big.mod (s : Big G F) (t : C G J) (pos : ∀ a, 0 < J a) :
    C G (fun a => F a % J a) := by
  obtain ⟨n,h,b⟩ := s.bd
  let V (a : A) (i : ℕ) := (F a / 2^(n a-i)) % J a
  suffices C G (fun a => V a (n a)) by simpa [V] using this
  have he : (fun a => V a 0) = fun _ => 0 := by
    funext a; simp [V,Nat.div_eq_of_lt (b a)]
  refine C.iter (V := V) h (by rw [he];exact cz) t.sm
    (fun a _ _ => (Nat.mod_lt _ (pos a)).le) ?_
  intro D e u v
  have k := (h.lift e).sub u.succ
  have bit := (s.get e k).ite (cc 1) cz
  refine ((((cc 2).mul v).add bit).mod (t.lift e)).congr ?_
  rintro ⟨a,i,hi⟩
  change (2 * V a i + (if (F a).testBit (n a-(i+1)) then 1 else 0)) % J a = V a (i+1)
  unfold V
  rw [show n a - i = n a - (i+1)+1 by omega, shiftQuo, Nat.testBit_eq_decide_div_mod_eq]
  generalize F a / 2^(n a-(i+1)) = d
  rw [show (if decide (d % 2 = 1) then 1 else 0) = d % 2 by split <;> simp_all,
    Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod, Nat.div_add_mod]

def pack (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^n * (b n).toNat + pack b n

theorem pack_lt (b : ℕ → Bool) (n : ℕ) : pack b n < 2^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pow_succ]
    cases b n <;> simp <;> omega

theorem pack_bit (b : ℕ → Bool) (n j : ℕ) :
    (pack b n).testBit j = if j < n then b j else false := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.testBit_two_pow_mul_add _ (pack_lt b n),ih]
    by_cases hj : j < n
    · simp [hj,show j < n+1 by omega]
    by_cases he : j=n
    · subst j; cases b n <;> simp
    · rw [Nat.testBit_lt_two_pow (show (b n).toNat < 2^(j-n) from
        lt_of_le_of_lt (Bool.toNat_le _) (one_lt_pow₀ (by decide) (by omega)))]
      simp [hj,show ¬ j < n+1 by omega]

/- 自定界编码与定宽块列表的随机访问。 -/
def atB (x : List Bool) (i : ℕ) := x.getD i false

theorem outB {x : List Bool} {i : ℕ} (e : x.length ≤ i) : atB x i = false := by
  simp [atB,List.getD,List.getElem?_eq_none e]
theorem leftB {x y : List Bool} {i : ℕ} (e : i < x.length) :
    atB (x++y) i = atB x i := by simp [atB,List.getD,List.getElem?_append_left e]
theorem rightB {x y : List Bool} {i : ℕ} (e : x.length ≤ i) :
    atB (x++y) i = atB y (i-x.length) := by simp [atB,List.getD,List.getElem?_append_right e]
theorem padB {x y : List Bool} (e : ∀ i, atB y i = false) (i : ℕ) :
    atB (x++y) i = atB x i := by
  by_cases hi : i < x.length
  · exact leftB hi
  · rw [rightB (by omega),e,outB (by omega)]
theorem block_len {α β : Type} (xs : List α) (f : α → List β)
    (eq : ∀ a, (f a).length = d) : (xs.flatMap f).length = xs.length*d := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [eq,ih, Nat.succ_mul,add_comm]

theorem block_at {α : Type} (xs : List α) (f : α → List Bool) (eq : ∀ a, (f a).length = d)
    (hj : j < xs.length) (hr : r < d) :
    atB (xs.flatMap f) (j*d+r) = atB (f xs[j]) r := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    cases j with
    | zero => simpa using (leftB (x := f a) (y := xs.flatMap f) (i := r) (by rw [eq]; exact hr))
    | succ j =>
      rw [List.flatMap_cons, rightB (by rw [eq,Nat.succ_mul];omega),eq,Nat.succ_mul,
        show j*d+d+r-d = j*d+r by omega,ih (by simpa using hj)]
      rfl

theorem cLen (i : ℕ) : (code i).length = i.size*2+2 := by
  rw [code,List.length_append,block_len (d := 2) _ _ (fun _ => rfl), Nat.size_eq_bits_len]
  rfl

theorem cBit (i j : ℕ) :
    atB (code i) j = true ↔ j/2 < i.size ∧ (j%2 = 0 ∨ i.testBit (j/2) = true) := by
  let g (b : Bool) := [true,b]
  rw [code,padB (by intro k; cases k with
    | zero => rfl
    | succ k => cases k <;> rfl)]
  by_cases h : j/2 < i.size
  · have hh : j/2 < i.bits.length := by rw [Nat.size_eq_bits_len]; exact h
    have he : i.testBit (j/2) = i.bits[j/2] := by
      rw [Nat.testBit_eq_inth,List.getI,List.getD,List.getElem?_eq_getElem hh]; rfl
    have e := block_at i.bits g (d := 2) (fun _ => rfl) hh (Nat.mod_lt j (by decide))
    rw [Nat.div_add_mod' j 2] at e
    rw [e,he]
    rcases Nat.mod_two_eq_zero_or_one j with h₀|h₁
    · rw [h₀]; exact iff_of_true rfl ⟨h,Or.inl rfl⟩
    · rw [h₁]; simp [h,g,atB,List.getD]
  · rw [outB (by rw [block_len (d := 2) _ _ (fun _ => rfl),Nat.size_eq_bits_len];omega)]
    simp [h]

def request (n i : ℕ) := List.replicate n true ++ [false] ++ code i
theorem reqLen (n i : ℕ) : (request n i).length = n+1+(i.size*2+2) := by
  simp [request,cLen];omega

theorem reqBit (n i j : ℕ) : atB (request n i) j = true ↔
    j < n ∨ n < j ∧ atB (code i) (j-(n+1)) = true := by
  unfold request
  by_cases h : j < n
  · rw [leftB (by simp;omega),leftB (by simp;omega)]
    simp [h,atB,List.getD]
  by_cases e : j=n
  · subst j
    rw [leftB (by simp),rightB (by simp)]
    simp [atB,List.getD]
  · rw [rightB (by simp;omega)]
    simp [h,show n<j by omega]

def parse (x : List Bool) (n : ℕ) : ℕ :=
  pack (fun j => atB x (n+1+(j*2+1))) x.length

theorem parse_ok (n i : ℕ) : parse (request n i) n = i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [parse,pack_bit]
  by_cases h : j < i.size
  · rw [if_pos (by rw [reqLen];omega)]
    apply Bool.eq_iff_iff.mpr
    rw [reqBit,cBit,show n+1+(j*2+1)-(n+1)=j*2+1 by omega,
      show (j*2+1)/2=j by omega, show (j*2+1)%2=1 by omega]
    simp [h,show n < n+1+(j*2+1) by omega,show ¬n+1+(j*2+1) < n by omega]
  · rw [Nat.testBit_lt_two_pow (Nat.size_le.mp (by omega : i.size ≤ j))]
    split
    · apply Bool.eq_false_iff.mpr
      intro he;rw [reqBit,cBit] at he;omega
    · rfl

theorem parsed (s : C G F) : Big G (fun a => parse (G.x a) (F a)) := by
  refine ⟨⟨_,clen,fun _ => pack_lt _ _⟩,?_⟩
  intro B H p k e u
  refine ((u.lt clen).and (((s.lift e).succ.add ((u.mul (cc 2)).succ)).get)).congr ?_
  intro a
  simp only [parse,pack_bit,atB,List.getD,e.2.1]
  split <;> simp_all

theorem Big.codeBit (s : Big G F) (t : C G J) : T G (fun a => atB (code (F a)) (J a) = true) :=
  (((t.div (cc 2)).lt s.size).and (((t.mod (cc 2)).eq cz).or (s.bit (t.div (cc 2))))).congr
    (fun _ => (cBit _ _).symm)

theorem req_ok (s : C G F) (t : Big G J) :
    T G (fun a => G.x a = request (F a) (J a)) := by
  have h₁ := (clen (G := G)).eq (s.succ.add ((t.size.mul (cc 2)).add (cc 2)))
  have h₂ : T G (fun a => ∀ j < (G.x a).length,
      atB (G.x a) j = true ↔ atB (request (F a) (J a)) j = true) := by
    apply allLT clen
    intro D e u
    have h := s.lift e
    refine (u.get.iff ((u.lt h).or ((h.lt u).and
      ((t.lift e).codeBit (u.sub h.succ))))).congr ?_
    intro z
    simp only [reqBit,e.2.1];rfl
  refine (h₁.and h₂).congr ?_
  intro a
  rw [← reqLen]
  constructor
  · rintro ⟨h,h'⟩
    apply List.ext_getElem h
    intro i hi hj
    have he := Bool.eq_iff_iff.mpr (h' i hi)
    simpa [atB,List.getD,hi,hj] using he
  · intro h;rw [h];simp

theorem uniform (fam : ℕ → Circuit)
    (alg : ∀ {A : Type} {G : Ctx A} {F J : A → ℕ}, C G F → Big G J →
      T G (fun a => atB (fam (F a)).encode (J a) = true)) :
    InL (fun x => ∃ n i, x = request n i ∧ (fam n).encode.getD i false = true) := by
  apply toL
  refine (someLT (Q := fun x n => x = request n (parse x n) ∧
    atB (fam n).encode (parse x n) = true) (clen (G := root)) ?_).congr ?_
  · intro D e u
    refine ((req_ok u (parsed u)).and (alg u (parsed u))).congr ?_
    intro a
    rw [e.2.1];rfl
  · intro x
    constructor
    · rintro ⟨n,_,h⟩; exact ⟨n,_,h⟩
    · rintro ⟨n,i,rfl,h⟩
      exact ⟨n,by change n < (request n i).length; rw [reqLen];omega,by rw [parse_ok];exact ⟨rfl,h⟩⟩

/- 候选线编号为 2B 和 2B+1。N 为奇数时借助第一个门交换真值。 -/
def base (n : ℕ) := (n+1)/2
def polarity (n : ℕ) (b : Bool) := if n%2=0 then b else !b
def wire (n : ℕ) (b : Bool) := Nat.bit (polarity n b) (base n)
def width (n : ℕ) := 3+((base n).size*2+2)
def spanN (n : ℕ) := 8+(n*n*n*n+1)*width n
def high (n : ℕ) := spanN n * width n * (n+1) + spanN n + 1
def power (n : ℕ) := high n + spanN n + 2
def probe (n i : ℕ) := i.testBit (high n + i % spanN n)
def stream (n j : ℕ) := probe n (7+j*width n)
def countN (n : ℕ) := 2^power n

def fam (n : ℕ) : Circuit :=
  if n=0 then ⟨[],[]⟩ else
    ⟨[.not 0],(List.range (countN n)).map (fun j => wire n (stream n j))⟩

def row (n : ℕ) (b : Bool) := [true,true,polarity n b] ++ code (base n)

theorem row_code {n : ℕ} (hn : n ≠ 0) (b : Bool) :
    true :: code (wire n b) = row n b := by
  unfold wire row code
  rw [Nat.bits_append_bit _ _ (by unfold base; omega)]
  rfl

theorem row_len (n : ℕ) (b : Bool) : (row n b).length = width n := by
  simp [row,width,cLen];omega

theorem enc {n : ℕ} (hn : n ≠ 0) :
    (fam n).encode = [true,true,false,false,false] ++
      (List.range (countN n)).flatMap (fun j => row n (stream n j)) ++ [false] := by
  simp only [fam,if_neg hn,Circuit.encode,List.flatMap_map,row_code hn]
  rfl

theorem encAt {n : ℕ} (hn : n ≠ 0) (i : ℕ) :
    atB (fam n).encode i = true ↔ i < 2 ∨
    5 ≤ i ∧ i < 5+countN n*width n ∧
      atB (row n (probe n i)) ((i-5)%width n) = true := by
  rw [enc hn,padB (by intro j; cases j <;> rfl)]
  by_cases h : i < 5
  · rw [leftB h]
    interval_cases i <;> simp [atB,List.getD]
  rw [rightB (by change 5 ≤ i;omega)]
  let xs := List.range (countN n)
  let g (j : ℕ) := row n (stream n j)
  have el : (xs.flatMap g).length = countN n*width n := by
    rw [block_len _ _ (d := width n) (fun _ => row_len _ _),List.length_range]
  change atB (xs.flatMap g) (i-5) = true ↔ _
  by_cases ht : i < 5+countN n*width n
  · have hw : 0 < width n := by unfold width; omega
    have hj : (i-5)/width n < xs.length := by
      rw [List.length_range,Nat.div_lt_iff_lt_mul hw];omega
    have he := block_at xs g (d := width n) (fun _ => row_len _ _) hj
      (Nat.mod_lt (i-5) hw)
    rw [mul_comm _ (width n), Nat.div_add_mod] at he
    rw [he,show xs[(i-5)/width n] = (i-5)/width n from List.getElem_range hj]
    have hx : atB (g ((i-5)/width n)) ((i-5)%width n) =
        atB (row n (probe n i)) ((i-5)%width n) := by
      by_cases heq : (i-5)%width n = 2
      · have eq := Nat.div_add_mod (i-5) (width n)
        rw [mul_comm] at eq
        unfold g stream
        rw [show 7+(i-5)/width n*width n=i by omega]
      · unfold g row
        generalize hy : (i-5)%width n = r at *
        match r with
        | 0 => rfl
        | 1 => rfl
        | 2 => contradiction
        | l+3 => rfl
    rw [hx];simp [ht,show 5 ≤ i by omega,show ¬ i<2 by omega]
  · rw [outB (by rw [el];omega)]
    simp [ht, show ¬ i<2 by omega]


theorem cutoff {n i : ℕ} :
    i < 5+countN n*width n ↔
      i / 2^power n < width n ∨
      i / 2^power n = width n ∧ i % 2^power n < 5 := by
  have hp : 5 ≤ countN n := by
    have h : 3 ≤ power n := by unfold power high;omega
    exact le_trans (by decide : 5 ≤ 2^3) (Nat.pow_le_pow_right (by decide) h)
  have hpos : 0 < countN n := by omega
  change _ ↔ i / countN n < width n ∨ i / countN n = width n ∧ i % countN n < 5
  have eq := Nat.div_add_mod i (countN n)
  have lt := Nat.mod_lt i hpos
  rcases lt_trichotomy (i/countN n) (width n) with h|h|h
  · have hh := (Nat.div_lt_iff_lt_mul hpos).mp h
    rw [mul_comm] at hh
    omega
  · rw [h] at eq;omega
  · have hh := Nat.mul_le_mul_left (countN n) h
    change countN n * (width n + 1) ≤ _ at hh
    rw [Nat.mul_succ] at hh;omega

theorem posIndex {i d : ℕ} (hi : 5 ≤ i) (hd : 5 ≤ d) :
    (i-5)%d = (i%d + (d-5))%d := by
  rw [Nat.mod_add_mod, show i+(d-5)= i-5+d by omega, Nat.add_mod_right]

theorem row_at (n r : ℕ) (b : Bool) : atB (row n b) r = true ↔
    r < 2 ∨ (r = 2 ∧ (n%2=0 ↔ b=true)) ∨ 3 ≤ r ∧ atB (code (base n)) (r-3) = true := by
  by_cases h : r < 3
  · interval_cases r <;> cases b <;> by_cases hn : n%2=0 <;> simp [row,polarity,atB,List.getD,hn]
  · rw [row,rightB (by simp;omega)]
    simp [show ¬ r<2 by omega,show r≠2 by omega,show 3 ≤ r by omega]

set_option maxHeartbeats 800000 in
theorem family_L : InL (fun x => ∃ n i, x = request n i ∧ (fam n).encode.getD i false = true) := by
  apply uniform
  intro A G N I s t
  have b : C G (fun a => base (N a)) := s.succ.div (cc 2)
  have d : C G (fun a => width (N a)) := (cc 3).add ((b.size.mul (cc 2)).add (cc 2))
  have m : C G (fun a => spanN (N a)) :=
    (cc 8).add ((((s.mul s).mul s).mul s).succ.mul d)
  have h : C G (fun a => high (N a)) := (((m.mul d).mul s.succ).add m).succ
  have p : C G (fun a => power (N a)) := (h.add m).add (cc 2)
  have pr : T G (fun a => probe (N a) (I a) = true) :=
    t.bit (h.add (t.mod m (by intro a;unfold spanN;omega)))
  have idx := ((t.mod d (by intro a;unfold width;omega)).add (d.sub (cc 5))).mod d
  have hrow := (idx.lt (cc 2)).or (((idx.eq (cc 2)).and (((s.mod (cc 2)).eq cz).iff pr)).or
    (((cc 3).le idx).and (b.big.codeBit (idx.sub (cc 3)))))
  have hcut := ((t.shr p).lt d).or (((t.shr p).eq d.big).and ((t.low p).lt (cc 5)))
  refine (s.pos.and ((t.lt (cc 2)).or (((t.lt (cc 5)).not).and (hcut.and hrow)))).congr ?_
  intro a
  by_cases hn : N a=0
  · simp [hn,fam,Circuit.encode,atB,List.getD]
    cases I a with
    | zero => rfl
    | succ j => cases j <;> rfl
  rw [encAt hn,cutoff,row_at]
  by_cases hi : 5 ≤ I a
  · rw [posIndex hi (by unfold width;omega)]
    simp [Nat.pos_of_ne_zero hn,hi,not_lt.mpr hi]
  · simp [hi,lt_of_not_ge hi,Nat.pos_of_ne_zero hn]

/- 在有序状态对的路径中消去环，随后每次将一个新状态加入已同步的集合。 -/
variable {n : ℕ} {δ : Fin n → Fin k → Fin n}

theorem short_pair (reset : ∃ w, IsReset δ w) (a b : Fin n) :
    ∃ v : List (Fin k), v.length ≤ n*n ∧ apply δ v a = apply δ v b := by
  classical
  let Q (m : ℕ) := ∃ v : List (Fin k), v.length = m ∧ apply δ v a = apply δ v b
  have ex : ∃ m, Q m := by
    obtain ⟨v,c,h⟩ := reset
    exact ⟨_,v,rfl,(h a).trans (h b).symm⟩
  obtain ⟨v,hv,he⟩ := Nat.find_spec ex
  refine ⟨v,?_,he⟩
  by_contra! hn
  let f (i : Fin (v.length+1)) := (apply δ (v.take i) a, apply δ (v.take i) b)
  have inj : Function.Injective f := by
    have no (i j : Fin (v.length+1)) (lt : i < j) (eq : f i = f j) : False := by
      have ea := congrArg Prod.fst eq
      have eb := congrArg Prod.snd eq
      change (v.take i.val).foldl δ a = (v.take j.val).foldl δ a at ea
      change (v.take i.val).foldl δ b = (v.take j.val).foldl δ b at eb
      have eq' : apply δ (v.take i ++ v.drop j) a = apply δ (v.take i ++ v.drop j) b := by
        unfold apply
        rw [List.foldl_append,List.foldl_append,ea,eb,← List.foldl_append,← List.foldl_append,
          List.take_append_drop]
        exact he
      have le := Nat.find_min' ex (m := (v.take i ++ v.drop j).length) ⟨_,rfl,eq'⟩
      simp only [List.length_append,List.length_take,List.length_drop] at le
      omega
    intro i j h
    rcases lt_trichotomy i j with h'|h'|h'
    · exact (no i j h' h).elim
    · exact h'
    · exact (no j i h' h.symm).elim
  have h := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin,Fintype.card_prod] at h
  omega

theorem short_word (hn : 1 ≤ n) (reset : ∃ w, IsReset δ w) :
    ∃ w : List (Fin k), w.length ≤ n*n*n ∧ IsReset δ w := by
  let a : Fin n := ⟨0,hn⟩
  have aux (l : List (Fin n)) :
      ∃ v : List (Fin k), v.length ≤ n*n*l.length ∧ ∀ b ∈ l, apply δ v b = apply δ v a := by
    induction l with
    | nil => exact ⟨[],by simp⟩
    | cons b l ih =>
      obtain ⟨v,hv,he⟩ := ih
      obtain ⟨u,hu,h⟩ := short_pair reset (apply δ v b) (apply δ v a)
      refine ⟨v++u,by rw [List.length_append,List.length_cons,Nat.mul_succ];omega,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · simpa [apply] using h
      · unfold apply
        rw [List.foldl_append,List.foldl_append,show v.foldl δ c = v.foldl δ a from he c hc]
  obtain ⟨v,hv,h⟩ := aux (List.finRange n)
  exact ⟨v,by simpa using hv,_,fun q => h q (by simp)⟩

theorem reset_factor {v : List (Fin k)} (h : IsReset δ v) (l r : List (Fin k)) :
    IsReset δ (l ++ (v ++ r)) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨apply δ r c,fun q => ?_⟩
  unfold apply at *
  rw [List.foldl_append,List.foldl_append,hc]

/- 解码器对齐的字母块。 -/
theorem chunks_acc (k : ℕ) (l : List Bool) (a : Array Bool) (r : Array (List Bool)) :
    List.toChunks.go k l a r = r.toList ++ List.toChunks.go k l a #[] := by
  induction l generalizing a r with
  | nil => simp [List.toChunks.go]
  | cons b l ih =>
    rw [List.toChunks.go.eq_2,List.toChunks.go.eq_2]
    split
    · rw [ih _ (r.push _),ih _ (#[].push _)]
      simp
    · exact ih _ _

theorem chunks_aux (hk : 0 < k) (ys zs : List Bool) (a : Array Bool) (r : Array (List Bool))
    (eq : a.size + ys.length = k) :
    List.toChunks.go k (ys ++ zs) a r =
      r.toList ++ ((a.toList ++ ys) :: zs.toChunks k) := by
  induction ys generalizing a with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at eq
    cases k with
    | zero => omega
    | succ k =>
      cases zs with
      | nil => simp [List.toChunks.go,List.toChunks]
      | cons z zs =>
        simp only [List.nil_append,List.toChunks.go.eq_2,eq,beq_self_eq_true,if_true,
          List.append_nil]
        have h : (Array.mkEmpty (k+1) : Array Bool).push z = #[z] := by
          apply Array.toList_inj.mp
          simp
        rw [h,chunks_acc]
        simp [List.toChunks]
  | cons b ys ih =>
    have lt : a.size ≠ k := by simp at eq;omega
    rw [List.cons_append,List.toChunks.go.eq_2,if_neg (by simp [lt]),
      ih (a.push b) (by simp at *;omega)]
    simp

theorem chunks_cons (hk : 0 < k) {ys : List Bool} (hy : ys.length = k) (zs : List Bool) :
    (ys ++ zs).toChunks k = ys :: zs.toChunks k := by
  cases k with
  | zero => omega
  | succ k =>
    cases ys with
    | nil => simp at hy
    | cons b ys =>
      rw [List.cons_append,List.toChunks] <;> try omega
      simpa using chunks_aux hk ys zs #[b] #[] (by simp at *;omega)

theorem dec_app (hk : 0 < k) (xs zs : List Bool) (e : k ∣ xs.length) :
    decodeWord k (xs++zs) = decodeWord k xs ++ decodeWord k zs := by
  obtain ⟨m,he⟩ := e
  induction m generalizing xs with
  | zero =>
    simp at he
    subst xs
    simp [decodeWord,List.toChunks]
  | succ m ih =>
    rw [Nat.mul_succ] at he
    have he' : (xs.take k).length=k := by rw [List.length_take];omega
    have hz := ih (xs.drop k) (by rw [List.length_drop];omega)
    have eq : xs.toChunks k = xs.take k :: (xs.drop k).toChunks k := by
      simpa using chunks_cons hk he' (xs.drop k)
    have eq' : (xs++zs).toChunks k = xs.take k :: (xs.drop k ++ zs).toChunks k := by
      rw [← chunks_cons hk he',← List.append_assoc,List.take_append_drop]
    unfold decodeWord at *
    rw [eq,eq',List.filterMap_cons,List.filterMap_cons,hz]
    split <;> rfl

theorem dec_hot (hk : 0 < k) (v : List (Fin k)) (zs : List Bool) :
    decodeWord k (v.flatMap oneHot ++ zs) = v ++ decodeWord k zs := by
  induction v with
  | nil => simp
  | cons a v ih =>
    have ha : (oneHot a).length = k := by simp [oneHot]
    have hf : (oneHot a).findIdx? id = some a.val := by
      apply List.findIdx?_eq_some_iff_getElem.mpr
      refine ⟨by rw [ha]; exact a.isLt,by simp [oneHot],?_⟩
      intro j hj
      simp [oneHot,Fin.ext_iff,ne_of_lt hj]
    unfold decodeWord at *
    rw [List.flatMap_cons,List.append_assoc,chunks_cons hk ha,List.filterMap_cons,hf]
    simp [a.isLt,ih]

theorem circuit_well (n : ℕ) : (fam n).Valid n ∧ (fam n).gates.length ≤ 1 ∧
    (fam n).depth n ≤ 1 := by
  by_cases hn : n=0
  · rw [fam,if_pos hn]
    exact ⟨⟨fun i => Fin.elim0 i,fun _ h => by contradiction⟩,by decide, by exact Nat.zero_le 1⟩
  have hw (b : Bool) : wire n b < n+2+1 := by
    rw [wire,Nat.bit_val]
    have := Bool.toNat_le (polarity n b)
    unfold base
    omega
  have gg : (fam n).gates = [.not 0] := by simp [fam,hn]
  refine ⟨⟨?_,?_⟩,by rw [gg];rfl,?_⟩
  · intro j
    have hj : (fam n).gates[j] ∈ (fam n).gates := List.getElem_mem _
    have onlyGate (g : Gate) (hg : g ∈ (fam n).gates) : g = .not 0 := by simpa [gg] using hg
    rw [onlyGate _ hj]
    simp [Gate.wires]
  · rw [gg]
    intro o ho
    rw [fam,if_neg hn] at ho
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ho
    exact hw _
  · have fold (l : List ℕ) (h : ∀ i ∈ l, i ≤ 1) : l.foldr max 0 ≤ 1 := by
      induction l with
      | nil => exact Nat.zero_le _
      | cons a l ih => exact max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
    apply fold
    intro i hi
    obtain ⟨o,_,rfl⟩ := List.mem_map.mp hi
    have d : (fam n).wireDepths n = List.replicate (n+2) 0 ++ [1] := by
      simp [Circuit.wireDepths,gg,Gate.wires,List.getD]
    rw [d,List.getD]
    by_cases ho : o < n+2
    · rw [List.getElem?_append_left (by simp;omega)]
      simp [ho]
    · rw [List.getElem?_append_right (by simp;omega)]
      simp only [List.length_replicate]
      cases o-(n+2) <;> simp


theorem wire_val {N : ℕ} (hx : x.length = N) (b : Bool) :
    atB (x ++ [false,true,false]) (wire N b) = b := by
  rw [wire,Nat.bit_val,rightB (by unfold base;omega),hx]
  unfold base polarity
  split <;> cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false]
  · rw [show 2*((N+1)/2)+0-N=0 by omega]; rfl
  · rw [show 2*((N+1)/2)+1-N=1 by omega]; rfl
  · rw [show 2*((N+1)/2)+1-N=2 by omega]; rfl
  · rw [show 2*((N+1)/2)+0-N=1 by omega]; rfl

theorem eval_ok {N : ℕ} (hx : x.length = N) (ht : atB x 0 = true) (hn : N ≠ 0) :
    (fam N).eval x = (List.range (countN N)).map (stream N) := by
  have eq : (fam N).wireValues x = x ++ [false,true,false] := by
    have q : (x ++ [false,true]).getD 0 false = true :=
      (leftB (by omega : 0 < x.length)).trans ht
    simpa [Circuit.wireValues,fam,hn,Gate.eval] using q
  rw [Circuit.eval,eq,show (fam N).outs =
    (List.range (countN N)).map (fun j => wire N (stream N j)) by simp [fam,hn], List.map_map]
  apply List.map_congr_left
  intro i _
  exact wire_val hx _

theorem aut_len (δ : Fin n → Fin k → Fin n) :
    n ≤ (encodeAut δ).length ∧ k ≤ (encodeAut δ).length := by
  simp only [encodeAut,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem aut_true (δ : Fin n → Fin k → Fin n) (hn : 1 ≤ n) :
    atB (encodeAut δ) 0 = true := by
  unfold encodeAut
  rw [leftB (by simp),leftB (by simp),leftB (by simp),leftB (by simp;omega)]
  simp [atB,List.getD,show 0 < n from hn]

/- 高位存表，余数作地址。向上取到 spanN * width * k 的下一个倍数，
   既保持高位不变，又使余数从指定位置开始，并使输出与字母边界对齐。 -/
theorem hits {N : ℕ} (hk : 1 ≤ k) (hk' : k ≤ N) (l : List Bool)
    (hl : l.length ≤ N*N*N*N) :
    ∃ j, k ∣ j ∧ j+l.length ≤ countN N ∧ ∀ t < l.length, stream N (j+t) = atB l t := by
  let d := width N
  let m := spanN N
  let s := m*d*k
  let h := high N
  have hd : 0 < d := by unfold d width;omega
  have hm : 0 < m := by unfold m spanN;omega
  have hs : 0 < s := by unfold s;positivity
  have small : s + m < 2^h := by
    have e : s ≤ m*d*(N+1) := Nat.mul_le_mul_left _ (by omega)
    have e' : h = m*d*(N+1)+m+1 := rfl
    exact lt_of_le_of_lt (by omega : s+m ≤ h) Nat.lt_two_pow_self
  have ml : l.length < m := by
    have hw := Nat.le_mul_of_pos_right (N*N*N*N+1) hd
    change _ < 8+(N*N*N*N+1)*d
    omega
  let tab (i : ℕ) := atB l ((i-7)/d)
  let a := pack tab m
  let y := 2^h * a
  let q := y / s + 1
  let j := m*k*q
  let pad := s - y%s
  have lp : pad ≤ s := Nat.sub_le _ _
  have align : j*d = y + pad := by
    have e : j*d = s*q := by unfold j s;ring
    rw [e,show s*q = s*(y/s) + s by unfold q; ring]
    have := Nat.div_add_mod y s
    have := Nat.mod_lt y hs
    unfold pad;omega
  refine ⟨j, dvd_mul_of_dvd_left (dvd_mul_left k m) q,?_,?_⟩
  · have e : j ≤ j*d := Nat.le_mul_of_pos_right _ hd
    calc
      j+l.length ≤ y+2^h := by omega
      _ = 2^h*(a+1) := by unfold y;ring
      _ ≤ 2^h*2^m := Nat.mul_le_mul_left _ (pack_lt tab m)
      _ = 2^(h+m) := (pow_add _ _ _).symm
      _ ≤ countN N := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ 2)
  · intro t ht
    let r := 7+t*d
    have hr : r < m := by
      have e := Nat.mul_le_mul_right d (show t ≤ N*N*N*N by omega)
      change 7+t*d < 8+(N*N*N*N+1)*d
      rw [Nat.succ_mul];omega
    have eq : 7+(j+t)*d = 2^h*a + (pad+r) := by
      rw [add_mul,align]
      unfold y r;omega
    have rem : (7+(j+t)*d)%m = r := by
      have e : j*d = m*(k*q*d) := by unfold j;ring
      rw [add_mul,e,show 7+(m*(k*q*d)+t*d) = r + m*(k*q*d) by unfold r;omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    change (7+(j+t)*d).testBit (h + (7+(j+t)*d)%m) = _
    rw [rem,eq,Nat.testBit_two_pow_mul_add _ (show pad+r < 2^h by omega),
      if_neg (by omega), Nat.add_sub_cancel_left,pack_bit,if_pos hr]
    unfold tab r
    rw [Nat.add_sub_cancel_left,Nat.mul_div_cancel _ hd]


theorem embedded {N : ℕ} (hk : 1 ≤ k) (hk' : k ≤ N) (l : List Bool)
    (hl : l.length ≤ N*N*N*N) :
    ∃ u v : List Bool, k ∣ u.length ∧ (List.range (countN N)).map (stream N) = u ++ (l ++ v) := by
  obtain ⟨j,d,h,e⟩ := hits hk hk' l hl
  have he : (List.range l.length).map (fun i => stream N (j+i)) = l := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simpa [atB,List.getD,hi'] using e i hi'
  let r := countN N - (j+l.length)
  have eq : countN N = j+(l.length+r) := by unfold r;omega
  refine ⟨(List.range j).map (stream N),
    (List.range r).map (fun i => stream N (j+(l.length+i))),by simpa using d,?_⟩
  rw [eq,List.range_add,List.range_add,List.map_append,List.map_map,List.map_append]
  rw [show (List.range l.length).map (stream N ∘ (j + ·)) = l from he,List.map_map]
  rfl

theorem found (δ : Fin n → Fin k → Fin n) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hr : ∃ w, IsReset δ w) :
    IsReset δ (decodeWord k ((fam (encodeAut δ).length).eval (encodeAut δ))) := by
  let N := (encodeAut δ).length
  obtain ⟨an,ak⟩ := aut_len δ
  obtain ⟨v,hv,rv⟩ := short_word hn hr
  have le : (v.flatMap oneHot).length ≤ N*N*N*N := by
    rw [block_len _ _ (d := k) (by intro a; simp [oneHot])]
    exact Nat.mul_le_mul (hv.trans (Nat.mul_le_mul (Nat.mul_le_mul an an) an)) ak
  obtain ⟨l,r,d,he⟩ := embedded hk ak _ le
  rw [eval_ok rfl (aut_true δ hn) (by omega),he,dec_app hk _ _ d,dec_hot hk]
  exact reset_factor rv _ _

end
end Reset

theorem OMA.solution : type_of% @OMA.S_reset_word_in_nc.main := by
  refine ⟨Reset.fam,1,0,?_,Reset.family_L,fun _ _ δ hn hk hr => Reset.found δ hn hk hr⟩
  intro N
  simpa only [pow_zero,mul_one] using Reset.circuit_well N
