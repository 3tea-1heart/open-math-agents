import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Extract balanced trees by taking records of the average degree
minus a linear penalty. At each node the sum of the two child losses
over all coordinates equals twice the average degree. A uniform lower
bound on each loss then controls both children of most splits. -/
open SimpleGraph Finset
open scoped Classical

namespace OMA.P_86_balance
def valid {n : ℕ} (G : SimpleGraph (Fin n → Bool)) : Prop :=
  G ≤ hypercube n ∧ ¬cycleGraph 4 ⊑ G

noncomputable def mean {n : ℕ} (G : SimpleGraph (Fin n → Bool)) : ℝ :=
  2 * (G.edgeSet.ncard : ℝ) / 2 ^ n

def layer {n : ℕ} (G : SimpleGraph (Fin (n+1) → Bool)) (i : Fin (n+1)) (b : Bool) :=
  G.comap (i.insertNth (α := fun _ => Bool) b)

-- Compare average degrees with an additive tolerance, independent of dimension.
def closeToBest (p e : ℝ) {n : ℕ} (G : SimpleGraph (Fin n → Bool)) : Prop :=
  ∀ m ≤ n, ∀ J : SimpleGraph (Fin m → Bool), valid J →
    mean J + (p - e) * ((n : ℝ) - m) ≤ mean G + e

def balanced (p e : ℝ) := Nat.rec
    (motive := fun _ => (n : ℕ) → SimpleGraph (Fin n → Bool) → Prop)
    (fun _ G => closeToBest p e G)
    (fun _ prev n => Nat.casesOn (motive := fun m => SimpleGraph (Fin m → Bool) → Prop) n
      (fun _ => False)
      (fun m G => closeToBest p e G ∧
        ∃ S : Finset (Fin (m+1)), ((m : ℝ) + 1) - S.card ≤ e * (m + 1 : ℝ) ∧
          ∀ i ∈ S, ∀ b : Bool, |mean G - mean (layer G i b) - p| ≤ e ∧
            prev m (layer G i b)))

-- The face bijections and dart count follow the ancestor Erdos86.erdos_86.R1.
private lemma restore {n : ℕ} (i : Fin (n+1)) (v : Fin (n+1) → Bool) :
    i.insertNth (v i) (i.removeNth v) = v := by simp

private lemma count_face {n : ℕ} (G : SimpleGraph (Fin (n+1) → Bool)) (i : Fin (n+1)) (b : Bool) :
    Fintype.card (G.comap (i.insertNth (α := fun _ => Bool) b)).Dart =
      (univ.filter (fun d : G.Dart => d.fst i = b ∧ d.snd i = b)).card := by
  classical
  let ins := i.insertNth (α := fun _ => Bool) b
  let F := G.comap ins
  let T := univ.filter (fun d : G.Dart => d.fst i = b ∧ d.snd i = b)
  let send (d : F.Dart) : G.Dart := ⟨(ins d.fst,ins d.snd),d.adj⟩
  have inj : Function.Injective send := by
    intro d e h
    apply Dart.ext
    apply Prod.ext
    · exact Fin.insertNth_right_injective (α := fun _ => Bool) (p := i) b (congrArg (fun z : G.Dart => z.fst) h)
    · exact Fin.insertNth_right_injective (α := fun _ => Bool) (p := i) b (congrArg (fun z : G.Dart => z.snd) h)
  have onto (d : G.Dart) (hd : d ∈ T) : ∃ e : F.Dart, send e = d := by
    obtain ⟨hx,hy⟩ := (mem_filter.mp hd).2
    have rx : ins (i.removeNth d.fst) = d.fst := by simpa only [ins,← hx] using restore i d.fst
    have ry : ins (i.removeNth d.snd) = d.snd := by simpa only [ins,← hy] using restore i d.snd
    have ha : F.Adj (i.removeNth d.fst) (i.removeNth d.snd) := by
      change G.Adj (ins _) (ins _)
      rw [rx,ry]; exact d.adj
    exact ⟨⟨(i.removeNth d.fst,i.removeNth d.snd),ha⟩, Dart.ext _ _ (Prod.ext rx ry)⟩
  change Fintype.card F.Dart = T.card
  rw [← card_univ]
  apply card_bij (fun d _ => send d)
  · intro d _
    exact mem_filter.mpr ⟨mem_univ _, by simp [send,ins]⟩
  · exact fun _ _ _ _ h => inj h
  · intro d hd
    obtain ⟨e,he⟩ := onto d hd
    exact ⟨e,mem_univ _,he⟩
private lemma count_fixed {n : ℕ} (G : SimpleGraph (Fin (n+1) → Bool)) (i : Fin (n+1)) :
    (∑ b : Bool, Fintype.card (G.comap (i.insertNth (α := fun _ => Bool) b)).Dart) =
      ∑ d : G.Dart, if d.fst i = d.snd i then 1 else 0 := by
  classical
  rw [Fintype.sum_bool]
  simp only [count_face,card_eq_sum_ones,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  cases d.fst i <;> cases d.snd i <;> decide

private lemma face_edges {n : ℕ} (G : SimpleGraph (Fin (n+1) → Bool)) (hg : G ≤ hypercube (n+1)) :
    (∑ i : Fin (n+1), ∑ b : Bool, (G.comap (i.insertNth (α := fun _ => Bool) b)).edgeSet.ncard)
      = n * G.edgeSet.ncard := by
  classical
  have fixed (d : G.Dart) : (∑ i : Fin (n+1), if d.fst i = d.snd i then 1 else 0) = n := by
    have diff := (hypercube_adj.mp (hg d.adj))
    have partition := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n+1)))) (fun i => d.fst i = d.snd i)
    rw [card_univ,Fintype.card_fin] at partition
    rw [← card_filter]
    change (univ.filter (fun j => ¬ d.fst j = d.snd j)).card = 1 at diff
    omega
  have total : (∑ i : Fin (n+1), ∑ b : Bool, Fintype.card (G.comap (i.insertNth (α := fun _ => Bool) b)).Dart) =
      Fintype.card G.Dart * n := by
    simp_rw [count_fixed]
    rw [sum_comm]
    simp [fixed]
  have cv {V : Type} [Fintype V] (J : SimpleGraph V) : Fintype.card J.Dart = 2*J.edgeSet.ncard := by
    rw [dart_card_eq_twice_card_edges,edgeFinset_card,Set.ncard_eq_toFinset_card']
    simp
  have localCard (i : Fin (n+1)) (b : Bool) :
      Fintype.card (G.comap (i.insertNth (α := fun _ => Bool) b)).Dart =
      2 * (G.comap (i.insertNth (α := fun _ => Bool) b)).edgeSet.ncard := by
    exact cv _
  simp only [localCard,cv,← mul_sum] at total
  nlinarith only [total]


private lemma face_sub {n : ℕ} (G : SimpleGraph (Fin (n+1) → Bool)) (hg : G ≤ hypercube (n+1))
    (i : Fin (n+1)) (b : Bool) : G.comap (i.insertNth (α := fun _ => Bool) b) ≤ hypercube n := by
  classical
  intro x y h
  have h' := hypercube_adj.mp (hg h)
  rw [hypercube_adj,← h']
  apply card_bij (fun j _ => i.succAbove j)
  · intro j hj
    simpa using hj
  · intro a _ b _ h
    exact i.succAbove_right_injective h
  · intro k hk
    have ne : k ≠ i := by
      rintro rfl
      simp at hk
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ne
    exact ⟨j,by simpa using hk,rfl⟩

private lemma ok {n : ℕ} {G : SimpleGraph (Fin (n+1) → Bool)}
    (h : valid G) (i : Fin (n+1)) (b : Bool) : valid (layer G i b) :=
  ⟨face_sub G h.1 i b, fun cyc => h.2 (cyc.trans ((SimpleGraph.Embedding.comap
    ⟨_,Fin.insertNth_right_injective (p := i) (α := fun _ => Bool) b⟩ G).isContained))⟩

private lemma layers {n : ℕ} {G : SimpleGraph (Fin (n+1) → Bool)} (h : valid G) :
    (∑ i : Fin (n+1), ∑ b : Bool, mean (layer G i b)) = 2 * n * mean G := by
  have cnt : (∑ i : Fin (n+1), ∑ b : Bool, ((layer G i b).edgeSet.ncard : ℝ)) =
      (n:ℝ)*G.edgeSet.ncard := by unfold layer; exact_mod_cast face_edges G h.1
  simp only [mean, ← sum_div, ← mul_sum, cnt, pow_succ]
  ring

private def best (f : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, (∃ G : SimpleGraph (Fin n → Bool), valid G ∧ mean G = f n) ∧
    ∀ G : SimpleGraph (Fin n → Bool), valid G → mean G ≤ f n

private lemma getBest : ∃ f, best f := by
  have atN (n : ℕ) : ∃ x : ℝ, (∃ G : SimpleGraph (Fin n → Bool), valid G ∧ mean G = x) ∧
      ∀ G : SimpleGraph (Fin n → Bool), valid G → mean G ≤ x := by
    let F := univ.filter (fun G : SimpleGraph (Fin n → Bool) => valid G)
    have ne : F.Nonempty := by
      refine ⟨⊥,mem_filter.mpr ⟨mem_univ _,bot_le,?_⟩⟩
      rintro ⟨g⟩
      exact g.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide)
    obtain ⟨G,hG,opt⟩ := F.exists_max_image mean ne
    exact ⟨mean G,⟨G,(mem_filter.mp hG).2,rfl⟩,fun J v => opt J (mem_filter.mpr ⟨mem_univ _,v⟩)⟩
  choose f hf using atN
  exact ⟨f,hf⟩

private lemma propagate {f : ℕ → ℝ} (hf : best f) {x : ℝ} {m : ℕ}
    (hm : 0 < m) (hx : f m ≤ x * m) : ∀ n ≥ m, f n ≤ x * n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hx
  | succ n hn ih =>
    obtain ⟨G,v,e⟩ := (hf (n+1)).1
    have z := sum_le_sum (s := (univ : Finset (Fin (n+1)))) fun i _ =>
      sum_le_sum (s := (univ : Finset Bool)) fun b _ =>
        ((hf n).2 _ (ok v i b)).trans ih
    rw [layers v,e] at z
    simp only [sum_const,card_univ,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul] at z
    push_cast at z ⊢
    have pos : 0 < (n : ℝ) := by exact_mod_cast hm.trans_le hn
    apply le_of_mul_le_mul_left _ pos
    linarith only [z]

private lemma limitSlope {f : ℕ → ℝ} (hf : best f) {c : ℝ}
    (hc : ∀ n : ℕ, 0 < n → c * n < f n) :
    ∃ p : ℝ, c ≤ p ∧ (∀ n : ℕ, 0 < n → p * n ≤ f n) ∧
      ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n ≥ N, f n ≤ (p+r) * n := by
  let S : Set ℝ := {x | ∃ n : ℕ, 0 < n ∧ f n ≤ x * n}
  have ne : S.Nonempty := ⟨f 1,1,by decide,by simp⟩
  have lb : c ∈ lowerBounds S := by
    rintro x ⟨n,hn,hx⟩
    exact le_of_mul_le_mul_right ((hc n hn).le.trans hx) (by exact_mod_cast hn)
  refine ⟨sInf S,le_csInf ne lb,?_,?_⟩
  · intro n hn
    have pos : 0 < (n:ℝ) := by exact_mod_cast hn
    apply (le_div_iff₀ pos).mp
    exact csInf_le ⟨c,lb⟩ (show f n / n ∈ S from ⟨n,hn,by rw [div_mul_cancel₀ _ pos.ne']⟩)
  · intro r hr
    obtain ⟨x,⟨m,hm,hx⟩,lt⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right (sInf S) hr)
    exact ⟨m,propagate hf hm (hx.trans (mul_le_mul_of_nonneg_right lt.le (by positivity)))⟩

-- A record of f n - (p-r)n exists past any prescribed cutoff.
private lemma record {f : ℕ → ℝ} (hf : best f) {p : ℝ}
    (lo : ∀ n : ℕ, 0 < n → p * n ≤ f n) {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∃ n ≥ N, ∃ G : SimpleGraph (Fin n → Bool), valid G ∧
      (∀ J : SimpleGraph (Fin n → Bool), valid J → mean J ≤ mean G) ∧ closeToBest p r G := by
  let excess (n : ℕ) := f n - (p-r)*n
  obtain ⟨j,_,top⟩ := (range (N+1)).exists_max_image excess (nonempty_range_iff.mpr (by omega))
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (excess j / r))
  have hk0 : 0 < k := by exact_mod_cast (le_max_left (0:ℝ) (excess j / r)).trans_lt hk
  have big : excess j < excess k := by
    have z := (div_lt_iff₀ hr).mp ((le_max_right _ _).trans_lt hk)
    unfold excess at z ⊢
    linarith only [z,lo k hk0]
  obtain ⟨n,hnk,opt⟩ := (range (k+1)).exists_max_image excess (nonempty_range_iff.mpr (by omega))
  have nk := mem_range.mp hnk
  have kn := opt k (mem_range.mpr (by omega))
  have hn : N ≤ n := by
    by_contra! bad
    exact (big.trans_le kn).not_ge (top n (mem_range.mpr (by omega)))
  obtain ⟨G,v,hG⟩ := (hf n).1
  refine ⟨n,hn,G,v,fun J w => ((hf n).2 J w).trans_eq hG.symm,?_⟩
  intro m hm J w
  have mn := opt m (mem_range.mpr (by omega))
  unfold excess at mn
  linarith only [hr,mn,hG,(hf m).2 J w]

private lemma relax {p r e : ℝ} {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (h : closeToBest p r G) (he : r ≤ e) : closeToBest p e G := by
  intro m hm J w
  have nn : (0:ℝ) ≤ (n:ℝ) - m := sub_nonneg.mpr (by exact_mod_cast hm)
  linarith only [h m hm J w, he, mul_le_mul_of_nonneg_right he nn]

private lemma few {n : ℕ} (F : Fin n → ℝ) {a e : ℝ} (ha : 0 < a)
    (pos : ∀ i, 0 ≤ F i) (tot : ∑ i, F i ≤ a * (e * n)) :
    ∃ S : Finset (Fin n), (n:ℝ) - S.card ≤ e*n ∧ ∀ i ∈ S, F i ≤ a := by
  let S := univ.filter fun i => F i ≤ a
  refine ⟨S,?_,fun i h => (mem_filter.mp h).2⟩
  have bound := sum_le_sum (s := univ) (f := fun i => if F i ≤ a then (0:ℝ) else a)
    (g := F) fun i _ => by split <;> [exact pos i; linarith]
  have eq (i : Fin n) : (if F i ≤ a then (0:ℝ) else a) =
      a - (if F i ≤ a then a else 0) := by split <;> simp
  simp_rw [eq] at bound
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at bound
  apply le_of_mul_le_mul_left _ ha
  unfold S
  linarith only [bound,tot]

-- Control the total excess over the minimum allowed loss. At a good
-- coordinate the two nonnegative excesses are therefore both small.
private lemma splitGood {p r a e : ℝ} {n : ℕ} {G : SimpleGraph (Fin (n+1) → Bool)}
    (v : valid G) (h : closeToBest p r G) (ha : 0 < a) (small : 6*r ≤ a*e)
    (cap : mean G ≤ (p+r)*((n:ℝ)+1)) :
    ∃ S : Finset (Fin (n+1)), ((n:ℝ)+1) - S.card ≤ e*(n+1:ℝ) ∧
      ∀ i ∈ S, ∀ b : Bool, p-2*r ≤ mean G - mean (layer G i b) ∧
        mean G - mean (layer G i b) ≤ p-2*r+a := by
  let F (i : Fin (n+1)) := 2 * (mean G - (p-2*r)) - ∑ b : Bool, mean (layer G i b)
  have low (i : Fin (n+1)) (b : Bool) : p-2*r ≤ mean G - mean (layer G i b) := by
    have z := h n (by omega) _ (ok v i b)
    rw [Nat.cast_succ] at z
    linarith only [z]
  have pos (i : Fin (n+1)) : 0 ≤ F i := by
    unfold F
    rw [Fintype.sum_bool]
    linarith only [low i true,low i false]
  have tot : ∑ i, F i ≤ a * (e * ((n+1:ℕ):ℝ)) := by
    unfold F
    rw [sum_sub_distrib, layers v, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_succ]
    linarith only [cap,mul_le_mul_of_nonneg_right small (show 0 ≤ (n:ℝ)+1 by positivity)]
  obtain ⟨S,size,smallF⟩ := few F ha pos tot
  rw [Nat.cast_succ] at size
  refine ⟨S,size,?_⟩
  intro i hi b
  refine ⟨low i b,?_⟩
  have z := smallF i hi
  unfold F at z
  rw [Fintype.sum_bool] at z
  cases b <;> linarith only [low i true,low i false,z]

private lemma deepen {f : ℕ → ℝ} (hf : best f) {p : ℝ}
    (up : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n ≥ N, f n ≤ (p+r) * n)
    {e : ℝ} (he : 0 < e) (t : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n → Bool),
      valid G → closeToBest p r G → balanced p e t n G := by
  induction t with
  | zero =>
    refine ⟨e,he,0,?_⟩
    intro n _ G _ h
    exact h
  | succ t ih =>
    obtain ⟨u,hu,N,recurs⟩ := ih
    let a := min e u
    have ha : 0 < a := lt_min he hu
    have ae : a ≤ e := min_le_left _ _
    have au : a ≤ u := min_le_right _ _
    let r := min (a/2) (a*e/6)
    have hr : 0 < r := by unfold r; positivity
    have ra : r ≤ a/2 := min_le_left _ _
    have small : 6*r ≤ a*e := by linarith only [show r ≤ a*e/6 from min_le_right _ _]
    obtain ⟨M,upper⟩ := up r hr
    refine ⟨r,hr,max M N + 1,?_⟩
    rintro (_|n) hn G v h
    · omega
    have cap := ((hf (n+1)).2 G v).trans (upper (n+1) (by omega))
    rw [Nat.cast_succ] at cap
    obtain ⟨S,size,loss⟩ := splitGood v h ha small cap
    rw [balanced]
    refine ⟨relax h (by linarith),S,size,?_⟩
    intro i hi b
    obtain ⟨l,w⟩ := loss i hi b
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,recurs n (by omega) _ (ok v i b) ?_⟩
    apply relax (r := a) _ au
    intro m hm J hJ
    have z := h m (by omega) J hJ
    rw [Nat.cast_succ] at z
    have mul := mul_le_mul_of_nonneg_right (show r ≤ a by linarith)
      (show 0 ≤ (n:ℝ)-m from sub_nonneg.mpr (by exact_mod_cast hm))
    linarith only [z,mul,w]

theorem extraction : OMA.R_Erdos86_erdos_86_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro c _ high
  obtain ⟨f,hf⟩ := getBest
  have hc (n : ℕ) (hn : 0 < n) : c * n < f n := by
    obtain ⟨G,v,h⟩ := high n hn
    exact h.trans_le ((hf n).2 _ v)
  obtain ⟨p,cp,lo,up⟩ := limitSlope hf hc
  refine ⟨p,cp,?_,?_⟩
  · intro n hn
    obtain ⟨G,v,hG⟩ := (hf n).1
    exact ⟨G,v,(lo n hn).trans_eq hG.symm⟩
  · intro e he t N
    obtain ⟨r,hr,M,bal⟩ := deepen hf up he t
    obtain ⟨n,hn,G,v,opt,h⟩ := record hf lo hr (max N M)
    exact ⟨n,by omega,G,v,opt,bal n (by omega) G v h⟩

end OMA.P_86_balance

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R1_H2_R1_H2_R1_H1_R1.H2 := OMA.P_86_balance.extraction
