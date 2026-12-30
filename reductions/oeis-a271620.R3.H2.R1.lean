import OMAReductions.R_oeis_a271620_R3
import Mathlib.Data.Fin.VecNotation

-- Reduction oeis-a271620.R3.H2.R1 of step oeis-a271620.R3.H2
-- Credit: @PeteZahut068

/-!
# Chains of exceptional diagonals in three-pile Sharing Nim

Write A(x) = G(0,0,x). On labels x > 830 draw x → y when
y = 2x − 24j, 1 ≤ j ≤ 6. These are the possible links from a
larger operand to a sum when both are high diagonals and the
operand gap is positive, divisible by eight and at most 156.
The proof below uses only that links strictly increase.

H1 rules out an infinite path already at threshold four. H2 says
that there are only finitely many terminal vertices at threshold
fourteen. This includes isolated vertices. Each terminal has only
finitely many finite paths ending there, since all labels are
strictly increasing positive integers. If an exception lies above
the final terminal, it starts an infinite path, contradicting H1.

To obtain the required weighted bound directly, use the ramp
w(n) = (2T−n)₊ − (T−n)₊ on each label. Up to bounded error per cell,
the three ramp weights add up to the contribution to U(4T)−U(T).
Once all diagonal values are below 14, a label has at most thirteen
proper colors, or twelve at an even label. Summing the ramp yields
4(U(4T)−U(T)) ≤ 75T² + O(T). A two-step induction on the exponent
gives the required coefficient 5. Only uniqueness of incidences
is needed, so no covering hypothesis is required.
-/

open Finset OMA.S_oeis_a271620
namespace OMA.R_oeis_a271620_R3_H2_R1

/-- No infinite chain survives even the first four colors. -/
def H1 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g →
    ¬ ∃ x : ℕ → ℕ, (∀ i, 830 < x i ∧ 4 ≤ g ![0,0,x i]) ∧
      (∀ i, ∃ j : ℕ, 1 ≤ j ∧ j ≤ 6 ∧ x (i+1) + 24*j = 2*x i)

/-- Only finitely many exceptional terminals. Equivalently, every
sufficiently late exceptional vertex has an exceptional successor. -/
def H2 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g → ∃ N : ℕ, ∀ x ≥ N,
    14 ≤ g ![0,0,x] → ∃ j : ℕ, 1 ≤ j ∧ j ≤ 6 ∧ 14 ≤ g ![0,0,2*x-24*j]

theorem eventuallySmall (h₁ : H1) (h₂ : H2) (g : Position → ℕ) (hg : IsGrundy g) :
    ∃ N : ℕ, ∀ x ≥ N, g ![0,0,x] < 14 := by
  obtain ⟨N,next⟩ := h₂ g hg
  refine ⟨N+831,fun x hx => ?_⟩
  by_contra! bad
  let V := {t : ℕ // N+831 ≤ t ∧ 14 ≤ g ![0,0,t]}
  have ex (u : V) : ∃ v : V, ∃ j : ℕ, 1 ≤ j ∧ j ≤ 6 ∧ v.val + 24*j = 2*u.val := by
    have := u.property.1
    obtain ⟨j,l,b,v⟩ := next u.val (by omega) u.property.2
    exact ⟨⟨2*u.val-24*j,by omega,v⟩,j,l,b,by dsimp;omega⟩
  let f : V → V := fun u => Classical.choose (ex u)
  let z : ℕ → V := Nat.rec (motive := fun _ => V) ⟨x,hx,bad⟩ (fun _ t => f t)
  apply h₁ g hg
  refine ⟨fun i => (z i).val,fun i => ?_,fun i => Classical.choose_spec (ex (z i))⟩
  have := (z i).property
  dsimp
  omega

-- The incidence argument follows the geometry in the merged R3.H1 proof
-- and the label representation of the three-pile game.

private theorem sortedPiles (p : Position) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ p i ≤ p j ∧ p j ≤ p k := by
  by_cases h : p 0 ≤ p 1
  · by_cases g : p 1 ≤ p 2
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h, g⟩
    by_cases f : p 0 ≤ p 2
    · exact ⟨0, 2, 1, by decide, by decide, by decide, f, by omega⟩
    exact ⟨2, 0, 1, by decide, by decide, by decide, by omega, h⟩
  by_cases g : p 0 ≤ p 2
  · exact ⟨1, 0, 2, by decide, by decide, by decide, by omega, g⟩
  by_cases f : p 1 ≤ p 2
  · exact ⟨1, 2, 0, by decide, by decide, by decide, f, by omega⟩
  exact ⟨2, 1, 0, by decide, by decide, by decide, by omega, by omega⟩

private theorem third : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  decide

private theorem orders : ∀ i j k u v w : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    u ≠ v → u ≠ w → v ≠ w →
    (u = i ∧ v = j ∧ w = k) ∨ (u = i ∧ v = k ∧ w = j) ∨
    (u = j ∧ v = i ∧ w = k) ∨ (u = j ∧ v = k ∧ w = i) ∨
    (u = k ∧ v = i ∧ w = j) ∨ (u = k ∧ v = j ∧ w = i) := by
  decide

private theorem geometry :
    ∃ T : Position → ℕ → ℕ → Prop,
      (∀ (p : Position) (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k →
      ∀ t d, ((2*p i + t = p j+p k ∨ 2*p i = p j+p k+t) ∧ (p j+d=p k ∨ p j=p k+d)) → T p t d) ∧
    (∀ p, ∃ a r : ℕ, ∀ t d, T p t d ↔
        (t = a ∧ d = a+2*r) ∨ (t = a+3*r ∧ d = a+r) ∨ (t = 2*a+3*r ∧ d = r)) ∧
      (∀ n r t d : ℕ, T ![0,r,n+2*r] t d ↔
        (t = n ∧ d = n+2*r) ∨ (t = n+3*r ∧ d = n+r) ∨ (t = 2*n+3*r ∧ d = r)) ∧
      (∀ p q, IsMove p q → ∃ t d e, T p t d ∧ T q t e ∧ e < d) ∧
      (∀ p t d e, T p t d → e < d → d % 2 = e % 2 → ∃ q, IsMove p q ∧ T q t e) := by
  let F := fun (x y z t d : ℕ) =>
    (2*x + t = y+z ∨ 2*x = y+z+t) ∧ (y+d=z ∨ y=z+d)
  let T := fun (p : Position) (t d : ℕ) =>
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ F (p i) (p j) (p k) t d
  have rot (p : Position) (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (t d : ℕ) : T p t d ↔ F (p i) (p j) (p k) t d ∨
        F (p j) (p i) (p k) t d ∨ F (p k) (p i) (p j) t d := by
    constructor
    · rintro ⟨u,v,w,uv,uw,vw,h⟩
      rcases orders i j k u v w ij ik jk uv uw vw with
        ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
        ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact .inl h
      · left; dsimp only [F] at *; omega
      · exact .inr (.inl h)
      · right; left; dsimp only [F] at *; omega
      · exact .inr (.inr h)
      · right; right; dsimp only [F] at *; omega
    · rintro (h|h|h)
      · exact ⟨i,j,k,ij,ik,jk,h⟩
      · exact ⟨j,i,k,ij.symm,jk,ik,h⟩
      · exact ⟨k,i,j,ik.symm,jk.symm,ij,h⟩
  refine ⟨T, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ i j k ij ik jk _ _ h => ⟨i,j,k,ij,ik,jk,h⟩
  · intro p
    obtain ⟨i,j,k,ij,ik,jk,h,g⟩ := sortedPiles p
    by_cases u : 2*p j ≤ p i + p k
    · refine ⟨p i + p k - 2*p j, p j - p i, fun t d => ?_⟩
      rw [rot p i j k ij ik jk]
      dsimp only [F]
      omega
    refine ⟨2*p j - (p i + p k), p k - p j, fun t d => ?_⟩
    rw [rot p i j k ij ik jk]
    dsimp only [F]
    omega
  · intro n r t d
    rw [rot _ 0 1 2 (by decide) (by decide) (by decide)]
    change F 0 r (n+2*r) t d ∨ F r 0 (n+2*r) t d ∨ F (n+2*r) 0 r t d ↔ _
    dsimp only [F]
    omega
  · rintro p q ⟨i,j,hij,k,hk,hb,hi,hj,fix⟩
    obtain ⟨l,li,lj⟩ := third i j hij
    have hl := fix l li lj
    refine ⟨(2*p l - (p i+p j)) + (p i+p j - 2*p l), p i-p j, q i-q j,
      ⟨l,i,j,li,lj,hij,?_⟩, ⟨l,i,j,li,lj,hij,?_⟩, ?_⟩
    · dsimp only [F]; omega
    · dsimp only [F]; omega
    · omega
  · rintro p t d e ⟨l,i,j,li,lj,hij,f⟩ lt par
    have go (a b : Fin 3) (la : l ≠ a) (lb : l ≠ b) (ab : a ≠ b)
        (hs : 2*p l+t = p a+p b ∨ 2*p l = p a+p b+t)
        (hd : p a = p b+d) : ∃ q, IsMove p q ∧ T q t e := by
      let k := (d-e)/2
      let q := fun x => if x = a then p a-k else if x = b then p b+k else p x
      have ha : q a = p a-k := by simp [q]
      have hb : q b = p b+k := by simp [q,ab.symm]
      have hl : q l = p l := by simp [q,la,lb]
      have hk : d = e + 2*k := by dsimp [k]; omega
      refine ⟨q, ⟨a,b,ab,k,by omega,by omega,ha,hb,?_⟩, l,a,b,la,lb,ab,?_⟩
      · intro x xa xb
        simp [q,xa,xb]
      · dsimp only [F]; omega
    rcases f with ⟨s,h|h⟩
    · exact go j i lj li hij.symm (by omega) (by omega)
    exact go i j li lj hij s h

/-- Moves are exactly the earlier triples with at least one label in common.
The parameters a,r describe the triple a, a+3r, 2a+3r. -/
private theorem graph :
    ∃ C : Position → ℕ → ℕ → Prop, (∀ p, ∃ a r, C p a r) ∧
     (∀ n r, C ![0,r,n+2*r] n r) ∧
      ∀ p a r, C p a r →
      (∀ q, IsMove p q → ∃ b s, C q b s ∧
        (2*b+3*s < 2*a+3*r ∨ (2*b+3*s = 2*a+3*r ∧ s < r)) ∧
        ∃ t, (t = a ∨ t = a+3*r ∨ t = 2*a+3*r) ∧
          (t = b ∨ t = b+3*s ∨ t = 2*b+3*s)) ∧
      (∀ b s, (2*b+3*s < 2*a+3*r ∨ (2*b+3*s = 2*a+3*r ∧ s < r)) →
        (∃ t, (t = a ∨ t = a+3*r ∨ t = 2*a+3*r) ∧
          (t = b ∨ t = b+3*s ∨ t = 2*b+3*s)) →
        ∃ q, IsMove p q ∧ C q b s) := by
  obtain ⟨T,_,allT,row,fwd,rev⟩ := geometry
  let W := fun (a r t d : ℕ) =>
    (t = a ∧ d = a+2*r) ∨ (t = a+3*r ∧ d = a+r) ∨ (t = 2*a+3*r ∧ d = r)
  let C := fun (p : Position) (a r : ℕ) => ∀ t d, T p t d ↔ W a r t d
  have inv (a r t : ℕ) (h : t = a ∨ t = a+3*r ∨ t = 2*a+3*r) :
      ∃ d, W a r t d := by
    rcases h with h|h|h
    · exact ⟨_, .inl ⟨h,rfl⟩⟩
    · exact ⟨_, .inr (.inl ⟨h,rfl⟩)⟩
    exact ⟨_, .inr (.inr ⟨h,rfl⟩)⟩
  refine ⟨C, allT, ?_, ?_⟩
  · intro n r t d
    exact row n r t d
  intro p a r hp
  constructor
  · intro q hq
    obtain ⟨b,s,hb⟩ := allT q
    obtain ⟨t,d,e,hd,he,lt⟩ := fwd p q hq
    have pd := (hp t d).mp hd
    have qe := (hb t e).mp he
    dsimp only [W] at pd
    exact ⟨b,s,hb,by omega,t,by omega,by omega⟩
  · rintro b s smaller ⟨t,ta,tb⟩
    obtain ⟨d,hd⟩ := inv a r t ta
    obtain ⟨e,he⟩ := inv b s t tb
    have pd := (hp t d).mpr hd
    dsimp only [W] at hd he
    have lt : e < d := by omega
    have par : d % 2 = e % 2 := by omega
    obtain ⟨q,hq,qe⟩ := rev p t d e pd lt par
    obtain ⟨y,z,hy⟩ := allT q
    have h := (hy t e).mp qe
    have uy : y = b := by omega
    have uz : z = s := by omega
    subst y z
    exact ⟨q,hq,hy⟩

theorem labelUnique {g : Position → ℕ} (hg : IsGrundy g) {a r b s n : ℕ}
    (l : n=a ∨ n=a+3*r ∨ n=2*a+3*r)
    (m : n=b ∨ n=b+3*s ∨ n=2*b+3*s)
    (e : g ![0,r,a+2*r] = g ![0,s,b+2*s]) : a=b ∧ r=s := by
  obtain ⟨C,_,canonical,both⟩ := graph
  have eq (m : ℕ) : ∀ a r, 2*a+3*r = m → ∀ p q, C p a r → C q a r → g p = g q := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a r
      induction r using Nat.strong_induction_on generalizing a with
      | h r jt =>
        intro ar p q hp hq
        have le (p q : Position) (hp : C p a r) (hq : C q a r) : g p ≤ g q := by
          apply (hg p).2
          intro y hy ey
          obtain ⟨b,s,cy,lt,touch⟩ := (both _ _ _ hp).1 y hy
          obtain ⟨z,hz,cz⟩ := (both _ _ _ hq).2 b s lt touch
          apply (hg q).1 z hz
          refine Eq.trans ?_ ey
          rcases lt with l | ⟨l,rs⟩
          · exact ih _ (by omega) b s rfl z y cz cy
          exact jt s rs b (by omega) z y cz cy
        exact le_antisymm (le p q hp hq) (le q p hq hp)
  have ne (a r b s : ℕ) (l : n=a ∨ n=a+3*r ∨ n=2*a+3*r)
      (m : n=b ∨ n=b+3*s ∨ n=2*b+3*s)
      (e : g ![0,r,a+2*r] = g ![0,s,b+2*s]) :
      ¬(2*b+3*s < 2*a+3*r ∨ (2*b+3*s = 2*a+3*r ∧ s < r)) := by
    intro h
    obtain ⟨q,mv,cq⟩ := (both _ _ _ (canonical a r)).2 b s h ⟨n,l,m⟩
    exact (hg _).1 q mv ((eq _ b s rfl _ _ cq (canonical b s)).trans e.symm)
  have left := ne _ _ _ _ l m e
  have right := ne _ _ _ _ m l e.symm
  omega

theorem rowBound (N B n : ℕ) (g : Position → ℕ)
    (hu : ∀ a r b s : ℕ, (n=a ∨ n=a+3*r ∨ n=2*a+3*r) →
      (n=b ∨ n=b+3*s ∨ n=2*b+3*s) →
      g ![0,r,a+2*r] = g ![0,s,b+2*s] → a=b ∧ r=s)
    (late : ∀ x≥N, g ![0,0,x]<14) :
    let S := ((range B) ×ˢ (range 70)).filter
      (fun p => 0<p.2 ∧ g ![0,p.2,p.1+2*p.2]<14)
    (∑ p ∈ S, ((if n=p.1 then 1 else 0) + (if n=p.1+3*p.2 then 1 else 0) +
      (if n=2*p.1+3*p.2 then 1 else 0) : ℕ)) +
      (if n%2=0 then 1 else 0) ≤ 13 + (if n<2*N+210 then 30 else 0) := by
  intro S
  let T := S.filter (fun p => n=p.1 ∨ n=p.1+3*p.2 ∨ n=2*p.1+3*p.2)
  let key := fun p : ℕ × ℕ => g ![0,p.2,p.1+2*p.2]
  let wt := fun p : ℕ × ℕ => ((if n=p.1 then 1 else 0) +
    (if n=p.1+3*p.2 then 1 else 0) + (if n=2*p.1+3*p.2 then 1 else 0) : ℕ)
  have sub : T ⊆ S := filter_subset _ _
  have eq : ∑ p ∈ T, wt p = ∑ p ∈ S, wt p := by
    apply sum_subset sub
    intro p hp hn
    have a : ¬(n=p.1 ∨ n=p.1+3*p.2 ∨ n=2*p.1+3*p.2) :=
      fun z => hn (mem_filter.mpr ⟨hp,z⟩)
    unfold wt
    split_ifs <;> omega
  have inj : Set.InjOn key (↑T) := by
    intro p hp q hq e
    exact Prod.ext (hu _ _ _ _ (mem_filter.mp hp).2 (mem_filter.mp hq).2 e).1
      (hu _ _ _ _ (mem_filter.mp hp).2 (mem_filter.mp hq).2 e).2
  have cover : T.image key ⊆ range 14 := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (mem_filter.mp (sub hp)).2.2
  have card : (T.image key).card = T.card := card_image_of_injOn inj
  change (∑ p ∈ S, wt p) + _ ≤ _
  rw [←eq]
  by_cases small : n<2*N+210
  · have t := card_le_card cover
    rw [card,card_range] at t
    have b : (∑ p ∈ T, wt p) ≤ ∑ _p ∈ T, (3 : ℕ) := by
      apply sum_le_sum
      intro p _
      unfold wt
      split_ifs <;> omega
    have z : (∑ _p ∈ T, (3 : ℕ)) = T.card + T.card + T.card := by
      change (∑ _p ∈ T, (1 + 1 + 1 : ℕ)) = _
      rw [sum_add_distrib,sum_add_distrib]
      simp
    rw [z] at b
    rw [if_pos small]
    split <;> omega
  rw [if_neg small]
  have count : (∑ p ∈ T, wt p) ≤ T.card := by
    have b : (∑ p ∈ T, wt p) ≤ ∑ _p ∈ T, (1 : ℕ) := by
      apply sum_le_sum
      intro p hp
      have z := mem_filter.mp (sub hp)
      have w := mem_range.mp (mem_product.mp z.1).2
      have := z.2.1
      unfold wt
      split_ifs <;> omega
    simpa using b
  have miss (a : ℕ) (ha : n=a ∨ n=2*a) : g ![0,0,a] ∉ T.image key := by
    intro m
    obtain ⟨p,hp,e⟩ := mem_image.mp m
    have t := hu p.1 p.2 a 0 (mem_filter.mp hp).2 (by omega) e
    have := (mem_filter.mp (sub hp)).2.1
    omega
  have mn := miss n (.inl rfl)
  have cn : insert (g ![0,0,n]) (T.image key) ⊆ range 14 :=
    insert_subset (mem_range.mpr (late n (by omega))) cover
  by_cases even : n%2=0
  · rw [if_pos even]
    have mb : g ![0,0,n/2] ∉ insert (g ![0,0,n]) (T.image key) := by
      intro m
      rcases mem_insert.mp m with e|p
      · have := hu (n/2) 0 n 0 (by omega) (.inl rfl) e
        omega
      exact miss (n/2) (.inr (by omega)) p
    have cb : insert (g ![0,0,n/2]) (insert (g ![0,0,n]) (T.image key)) ⊆ range 14 :=
      insert_subset (mem_range.mpr (late _ (by omega))) cn
    have t := card_le_card cb
    rw [card_insert_of_notMem mb,card_insert_of_notMem mn,card,card_range] at t
    omega
  rw [if_neg even]
  have t := card_le_card cn
  rw [card_insert_of_notMem mn,card,card_range] at t
  omega

private theorem triangleSum (N : ℕ) :
    2 * (∑ n ∈ range N, (N-n)) = N*(N+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [mul_add,ih]
    ring

private theorem ramp (T : ℕ) (w : ℕ → ℕ) (hw : ∀ n, w n = 2*T-n-(T-n)) :
    2 * (∑ n ∈ range (2*T), w n) = 3*T^2+T := by
  have e : ∑ n ∈ range (2*T), (T-n) = ∑ n ∈ range T, (T-n) := by
    symm
    refine sum_subset (range_mono (by omega)) ?_
    intro n _ out
    simp only [mem_range] at out
    omega
  have d : (∑ n ∈ range (2*T), w n) + (∑ n ∈ range T, (T-n)) =
      ∑ n ∈ range (2*T), (2*T-n) := by
    rw [←e,← sum_add_distrib]
    exact sum_congr rfl (fun n _ => by rw [hw];omega)
  have k := congrArg (2 * ·) d
  rw [mul_add,triangleSum,triangleSum] at k
  nlinarith

private theorem paritySum (w : ℕ → ℕ) (h : ∀ n, w (n+1) ≤ w n) (T : ℕ) :
    (∑ n ∈ range (2*T), w n) ≤
    2 * (∑ n ∈ range (2*T), w n * (if n%2=0 then 1 else 0 : ℕ)) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [show 2*(T+1)=2*T+1+1 by omega]
    simp only [sum_range_succ, if_pos (show 2*T%2=0 by omega),
      if_neg (show ¬ (2*T+1)%2=0 by omega), mul_one, mul_zero]
    have := h (2*T)
    omega

private theorem rowEstimate (T M : ℕ) (w R : ℕ → ℕ) (hw : ∀ n, w n = 2*T-n-(T-n))
    (hr : ∀ n, R n + (if n%2=0 then 1 else 0 : ℕ) ≤ 13+(if n<M then 30 else 0)) :
    4 * (∑ n ∈ range (2*T), w n * R n) ≤ 75*T^2 + (25+120*M)*T := by
  have ew := paritySum w (fun n => by rw [hw,hw];omega) T
  have tw := ramp T w hw
  have q := sum_le_sum (s:=range (2*T)) (fun n _ => Nat.mul_le_mul_left (w n) (hr n))
  simp only [mul_add,sum_add_distrib] at q
  rw [←sum_mul] at q
  have ex : (∑ n ∈ range (2*T), w n * (if n<M then 30 else 0)) ≤ M*(T*30) := by
    simp only [mul_ite,mul_zero,← sum_filter]
    have sub : ((range (2*T)).filter fun n => n<M) ⊆ range M :=
      fun n h => mem_range.mpr (mem_filter.mp h).2
    refine (sum_le_sum_of_subset sub).trans ?_
    calc
      _ ≤ ∑ _n ∈ range M, T*30 := sum_le_sum fun n _ => by rw [hw];omega
      _ = _ := by simp
  rw [show (25+120*M)*T = 25*T+4*(M*(T*30)) by ring]
  omega

private theorem evaluate (T : ℕ) (w : ℕ → ℕ) (hw : ∀ n, w n = 2*T-n-(T-n)) (x : ℕ) :
    (∑ n ∈ range (2*T), w n * (if n=x then 1 else 0 : ℕ)) = w x := by
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_range]
  split
  · rfl
  rw [hw]
  omega

private theorem growth (g : Position → ℕ) (hg : IsGrundy g) (N : ℕ)
    (late : ∀ x≥N, g ![0,0,x]<14) (T : ℕ) :
    let U := fun t : ℕ => ∑ p ∈ ((range t) ×ˢ (range 70)).filter
      (fun p => 0<p.2 ∧ g ![0,p.2,p.1+2*p.2]<14), (t-(2*p.1+3*p.2))
    4*U (4*T) ≤ 4*U T + 75*T^2 + (240000+120*(2*N+210))*T := by
  intro U
  let S := ((range (4*T)) ×ˢ (range 70)).filter
      (fun p => 0<p.2 ∧ g ![0,p.2,p.1+2*p.2]<14)
  let w := fun n : ℕ => 2*T-n-(T-n)
  let R := fun n : ℕ => ∑ p ∈ S, ((if n=p.1 then 1 else 0) +
      (if n=p.1+3*p.2 then 1 else 0) + (if n=2*p.1+3*p.2 then 1 else 0) : ℕ)
  have aux := rowEstimate T (2*N+210) w R (fun _ => rfl)
    (fun n => rowBound N (4*T) n g (fun _ _ _ _ l m e => labelUnique hg l m e) late)
  have wide : U T = ∑ p ∈ S, (T-(2*p.1+3*p.2)) := by
    apply sum_subset
    · apply filter_subset_filter
      exact product_subset_product (range_mono (by omega)) (by rfl)
    intro p h out
    simp only [S,mem_filter,mem_product,mem_range] at h out
    omega
  have mass : (∑ n ∈ range (2*T), w n * R n) =
      ∑ p ∈ S, (w p.1 + w (p.1+3*p.2) + w (2*p.1+3*p.2)) := by
    unfold R
    simp only [Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    simp only [mul_add,sum_add_distrib,evaluate T w (fun _ => rfl)]
  have lim : S.card ≤ 4*T*70 := (card_filter_le _ _).trans (by simp)
  have err : (∑ _p ∈ S, 207) ≤ 57960*T := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using Nat.mul_le_mul_right 207 lim
  have b : U (4*T) ≤ U T + (∑ n ∈ range (2*T), w n * R n) + (∑ _p ∈ S, 207) := by
    rw [wide,mass]
    simp only [←sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have r := mem_range.mp (mem_product.mp (mem_filter.mp hp).1).2
    unfold w
    omega
  rw [show (240000+120*(2*N+210))*T = (25+120*(2*N+210))*T+239975*T by ring]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a271620_R3.H2 := by
  intro h₁ h₂ g hg U
  obtain ⟨N,late⟩ := eventuallySmall h₁ h₂ g hg
  let C := 240000+120*(2*N+210) + 4*U 1 + 4*U 2
  refine ⟨C,0,fun j _ => ?_⟩
  induction j using Nat.twoStepInduction with
  | zero => rw [pow_zero,mul_one];unfold C;omega
  | one => rw [pow_one];unfold C;omega
  | more j ih _ =>
    let T : ℕ := 2^j
    have a : 4*U (4*T) ≤ 4*U T + 75*T^2 + (240000+120*(2*N+210))*T :=
      growth g hg N late T
    have b := Nat.mul_le_mul_right T (show 240000+120*(2*N+210) ≤ C by unfold C;omega)
    have d : 4*U T ≤ 5*T^2+C*T := ih (Nat.zero_le _)
    rw [show 2^(j+2)=4*T by unfold T;ring,
      show 5*(4*T)^2+C*(4*T)=80*T^2+4*(C*T) by ring]
    omega

end OMA.R_oeis_a271620_R3_H2_R1
