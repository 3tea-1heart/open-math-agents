import OMAStatements.S_arxiv_2309_00190

/-!
# Sprinkling with random regular graphs

Isaev, McKay, Southwell and Zhukovskii, arXiv:2309.00190, Conjecture 1.2.
The second moment approach is motivated by their Lemma 1.5.

* The reduction to StarEquiv is in finish. For m = 0, 1, 2, sample a host
  indicator at every edge and m conditionally independent marks on present
  edges. Divide the joint probability of the required degrees by the product
  of the single-vertex probabilities. The limit is a common constant to the
  power m+1, which cancels in the second moment ratio.
* Frame.exact_ratio expresses the normalized probability using a finite
  Fourier grid, disjoint majority votes to account for parity, and a real
  Gaussian integral. Large phases are fixed before decoupling the other
  sites. The omitted part is bounded in Frame.Ready.omitted_small.
* actual_limit evaluates the central contribution. The first two single-star
  moments are exact before truncation. The residual edge product is estimated
  by separating matchings from edge sets containing a collision.
* For uniform bounds, use a Bernoulli parameter shift on bounded fields.
  high_peak and Frame.peak_info control the signs of inserted coefficients.
  Frame.Ready.by_pin combines four field regions. Frame.Ready.screen_sum
  sums the resulting error over the fixed phases.
* integral_limit applies dominated convergence. target_integral evaluates
  the Gaussian product. scaled_seq and star_final remove the auxiliary
  choices and recover StarEquiv for the full range of degrees.
-/
namespace OMA.Sprinkle
open Finset Filter
open scoped Topology
noncomputable section

theorem variation_sq_bound {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hs : (s.card : ℝ) ≠ 0) (hf : ∑ i ∈ s, f i = 1) :
    (∑ i ∈ s, |f i - 1 / (s.card : ℝ)|) ^ 2 ≤
      (s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - 1 := by
  have cs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
    (fun i => |f i - 1 / (s.card : ℝ)|)
  simp only [one_mul, one_pow, sq_abs, sum_const, nsmul_eq_mul, mul_one] at cs
  refine cs.trans (le_of_eq ?_)
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    ← mul_sum, hf, sum_const, nsmul_eq_mul]
  field_simp
  ring

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
open scoped Classical

def graphs (n a : ℕ) : Finset (Graph n) :=
  univ.filter fun G => ∀ v, (G.neighborSet v).ncard = a

def pairs (n a b : ℕ) : Finset (Graph n × Graph n) :=
  ((graphs n a) ×ˢ (graphs n b)).filter fun p => Disjoint p.1 p.2

def count (a b : ℕ) {n : ℕ} (G : Graph n) : ℕ :=
  ((pairs n a b).filter fun p => p.1 ⊔ p.2 = G).card

def moment (m n a b : ℕ) : ℝ :=
  ∑ G ∈ graphs n (a+b), (count a b G : ℝ)^m

def dist (n a b : ℕ) : ℝ :=
  1/2 * ∑ G ∈ graphs n (a+b),
    |(count a b G : ℝ) / (pairs n a b).card - 1 / ((graphs n (a+b)).card : ℝ)|

lemma union_mem {n a b : ℕ} {p : Graph n × Graph n} (hp : p ∈ pairs n a b) :
    p.1 ⊔ p.2 ∈ graphs n (a+b) := by
  simp only [pairs, graphs, mem_filter, mem_product, mem_univ, true_and] at hp ⊢
  intro v
  have h : Disjoint (p.1.neighborSet v) (p.2.neighborSet v) := by
    rw [disjoint_iff_inf_le]
    change p.1.neighborSet v ∩ p.2.neighborSet v ⊆ (∅ : Set (Fin n))
    rw [← SimpleGraph.neighborSet_inf, hp.2.eq_bot, SimpleGraph.neighborSet_bot]
  rw [SimpleGraph.neighborSet_sup, Set.ncard_union_eq h, hp.1.1 v, hp.1.2 v]

@[simp] theorem moment_zero (n a b : ℕ) :
    moment 0 n a b = ((graphs n (a+b)).card : ℝ) := by
  simp [moment]

@[simp] theorem moment_one (n a b : ℕ) :
    moment 1 n a b = ((pairs n a b).card : ℝ) := by
  have h : Set.MapsTo (fun p : Graph n × Graph n => p.1 ⊔ p.2)
      (↑(pairs n a b)) (↑(graphs n (a+b))) := fun _ hp => union_mem hp
  simp only [moment, pow_one, count, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise h]

def ratio (n a b : ℕ) : ℝ :=
  moment 0 n a b * moment 2 n a b / (moment 1 n a b)^2

theorem dist_le {n a b : ℕ} (hp : moment 1 n a b ≠ 0) :
    dist n a b ≤ Real.sqrt (ratio n a b - 1) := by
  have hg : moment 0 n a b ≠ 0 := by
    rw [moment_zero]; rw [moment_one] at hp
    obtain ⟨p,hm⟩ := card_pos.mp (Nat.pos_of_ne_zero (by exact_mod_cast hp :
      (pairs n a b).card ≠ 0))
    exact_mod_cast (card_pos.mpr ⟨_,union_mem hm⟩).ne'
  have hsum : ∑ G ∈ graphs n (a+b),
      (count a b G : ℝ) / (pairs n a b).card = 1 := by
    rw [← sum_div, ← moment_one]
    simpa only [moment, pow_one] using div_self hp
  rw [moment_zero] at hg
  have hc := variation_sq_bound _ _ hg hsum
  simp only [div_pow, ← sum_div, ← mul_div_assoc] at hc
  rw [ratio, moment_zero, moment_one]
  refine le_trans ?_ (Real.le_sqrt_of_sq_le hc)
  · rw [dist, one_div, inv_mul_eq_div]
    exact half_le_self (sum_nonneg fun _ _ => abs_nonneg _)

theorem of_ratio {l : Filter ℕ} {a b : ℕ → ℕ}
    (h : Tendsto (fun n => ratio n (a n) (b n)) l (𝓝 1)) :
    Tendsto (fun n => dist n (a n) (b n)) l (𝓝 0) := by
  have hu : Tendsto (fun n => Real.sqrt (ratio n (a n) (b n) - 1)) l (𝓝 0) := by
    simpa using (h.sub (tendsto_const_nhds (x := (1:ℝ)))).sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => ?_) ?_
  · unfold dist; positivity
  · filter_upwards [h.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
    refine dist_le ?_
    intro he
    change 0 < ratio n (a n) (b n) at hn
    simp [ratio, he] at hn


def marks (a : ℕ) {n : ℕ} (G : Graph n) := (graphs n a).filter (· ≤ G)

lemma mark_comp {n a b : ℕ} {G : Graph n} (hG : G ∈ graphs n (a+b))
    {H : Graph n} (hH : H ∈ marks a G) : G \ H ∈ graphs n b := by
  simp only [marks, graphs, mem_filter, mem_univ, true_and] at *
  intro v
  have h : H.neighborSet v ⊆ G.neighborSet v := fun _ he => hH.2 he
  rw [SimpleGraph.neighborSet_sdiff, Set.ncard_sdiff h, hH.1 v, hG v, Nat.add_sub_cancel_left]

theorem count_eq {n a b : ℕ} {G : Graph n} (hG : G ∈ graphs n (a+b)) :
    count a b G = (marks a G).card := by
  unfold count
  apply card_bij (fun p _ => p.1)
  · intro p hp
    simp only [mem_filter, pairs, mem_product] at hp
    exact mem_filter.mpr ⟨hp.1.1.1, hp.2 ▸ le_sup_left⟩
  · rintro ⟨A,B⟩ hp ⟨C,D⟩ hq he
    simp only [mem_filter, pairs, mem_product] at hp hq
    change A = C at he
    subst C
    have H := congrArg (fun K => K \ A) (hp.2.trans hq.2.symm)
    change (A ⊔ B) \ A = (A ⊔ D) \ A at H
    rw [sup_sdiff_left_self, sup_sdiff_left_self, _root_.sdiff_eq_self_iff_disjoint.mpr hp.1.2,
      _root_.sdiff_eq_self_iff_disjoint.mpr hq.1.2] at H
    exact Prod.ext rfl H
  · intro H hH
    refine ⟨(H,G \ H),?_,rfl⟩
    simp only [mem_filter, pairs, mem_product]
    exact ⟨⟨⟨(mem_filter.mp hH).1,mark_comp hG hH⟩,disjoint_sdiff_self_right⟩,
      sup_sdiff_cancel_right (mem_filter.mp hH).2⟩

theorem count_comm {n : ℕ} (a b : ℕ) (G : Graph n) : count a b G = count b a G := by
  have aux (a b : ℕ) (p : Graph n × Graph n)
      (hp : p ∈ (pairs n a b).filter (fun t => t.1 ⊔ t.2 = G)) :
      p.swap ∈ (pairs n b a).filter (fun t => t.1 ⊔ t.2 = G) := by
    simp only [pairs, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at *
    exact ⟨⟨hp.1.1.symm, hp.1.2.symm⟩, (sup_comm ..).trans hp.2⟩
  exact card_bij (fun p _ => p.swap) (aux a b) (fun _ _ _ _ h => Prod.swap_injective h)
    (fun p hp => ⟨p.swap,aux b a p hp,Prod.swap_swap p⟩)

def experiment (m n d h : ℕ) : Finset (Graph n × (Fin m → Graph n)) :=
  (graphs n d).biUnion fun G =>
    (Fintype.piFinset fun _ : Fin m => marks h G).image fun t => (G,t)

theorem experiment_card (m n d h : ℕ) :
    (experiment m n d h).card = ∑ G ∈ graphs n d, (marks h G).card ^ m := by
  rw [experiment, card_biUnion]
  · refine sum_congr rfl fun G _ => ?_
    rw [card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).2)]
    simp
  · intro G _ H _ h
    rw [Function.onFun, Finset.disjoint_left]
    rintro p hp hq
    obtain ⟨t,_,rfl⟩ := mem_image.mp hp
    obtain ⟨u,_,he⟩ := mem_image.mp hq
    exact h (Prod.mk.inj he).1.symm

lemma moment_eq_card (m n a b : ℕ) :
    moment m n a b = ((experiment m n (a+b) (min a b)).card : ℝ) := by
  rw [experiment_card, Nat.cast_sum, moment]
  refine sum_congr rfl fun G hG => ?_
  rw [Nat.cast_pow]
  rcases le_total a b with h|h
  · rw [min_eq_left h, count_eq hG]
  · rw [min_eq_right h, count_comm, count_eq (show G ∈ graphs n (b+a) by rwa [add_comm])]

abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Color (m : ℕ) := Option (Fin m → Bool)
abbrev Ax (m : ℕ) := Option (Fin m)
abbrev Label (n m : ℕ) := Edge n → Color m

def flag {m : ℕ} : Color m → Ax m → ℕ
  | none, _ => 0
  | some _, none => 1
  | some f, some j => if f j then 1 else 0

def quota {m : ℕ} (D h : ℕ) : Ax m → ℕ
  | none => D
  | some _ => h

def localSum {n m : ℕ} (c : Label n m) (v : Fin n) (j : Ax m) :=
  ∑ e : Edge n, ((if v = e.val.1 then flag (c e) j else 0) +
                 (if v = e.val.2 then flag (c e) j else 0))

def valid (m n D h : ℕ) : Finset (Label n m) :=
  univ.filter fun c => ∀ v j, localSum c v j = quota D h j

lemma oriented {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → M) :
    (∑ e : Edge n, (f e.val.1 e.val.2 + f e.val.2 e.val.1)) =
      ∑ i, ∑ j, if i = j then 0 else f i j := by
  let S := (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  have H (g : Fin n → Fin n → M) :
      ∑ e : Edge n, g e.val.1 e.val.2 = ∑ i, ∑ j, if i < j then g i j else 0 := by
    have h : ∀ p : Fin n × Fin n, p ∈ S ↔ p.1 < p.2 := by simp [S]
    rw [← sum_subtype S h (fun p => g p.1 p.2)]
    simp only [S, sum_filter, Fintype.sum_prod_type]
  rw [sum_add_distrib, H f, H (fun i j => f j i)]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij|hij|hij
  · simp [hij,hij.not_gt,hij.ne]
  · subst j; simp
  · simp [hij,hij.not_gt,hij.ne']

def layer {n m : ℕ} (c : Label n m) (j : Ax m) : Graph n :=
  SimpleGraph.fromRel (fun v w => ∃ hv : v < w, flag (c ⟨(v,w),hv⟩) j = 1)

lemma adj_layer {n m : ℕ} (c : Label n m) (j : Ax m) (e : Edge n) :
    (layer c j).Adj e.val.1 e.val.2 ↔ flag (c e) j = 1 := by
  rcases e with ⟨⟨a,b⟩,h⟩
  change a < b at h
  simp [layer, SimpleGraph.fromRel_adj, h, h.ne, h.not_gt]

lemma graph_eq {n : ℕ} {G H : Graph n}
    (h : ∀ e : Edge n, G.Adj e.val.1 e.val.2 ↔ H.Adj e.val.1 e.val.2) :
    G = H := by
  apply SimpleGraph.ext
  funext v w; apply propext
  rcases lt_trichotomy v w with a|a|a
  · exact h ⟨(v,w),a⟩
  · subst w; simp
  · rw [SimpleGraph.adj_comm G, SimpleGraph.adj_comm H]
    exact h ⟨(w,v),a⟩

lemma layer_le {n m : ℕ} (c : Label n m) (j : Fin m) :
    layer c (some j) ≤ layer c none := by
  have H (e : Edge n) (he : (layer c (some j)).Adj e.val.1 e.val.2) :
      (layer c none).Adj e.val.1 e.val.2 := by
    rw [adj_layer] at he ⊢
    cases h : c e <;> simp [h,flag] at he ⊢
  rw [SimpleGraph.le_iff_adj]
  intro v w hv
  rcases lt_trichotomy v w with a|a|a
  · exact H ⟨(v,w),a⟩ hv
  · subst w; simp at hv
  · exact (H ⟨(w,v),a⟩ hv.symm).symm

lemma local_eq {n m : ℕ} (c : Label n m) (v : Fin n) (j : Ax m) :
    localSum c v j = ((layer c j).neighborSet v).ncard := by
  let G := layer c j
  let f := fun x y => if v = x then (if G.Adj x y then (1:ℕ) else 0) else 0
  have hk (e : Edge n) :
      (if G.Adj e.val.1 e.val.2 then 1 else 0) = flag (c e) j := by
    simp only [G,adj_layer]
    cases c e <;> cases j <;> simp [flag]
  calc
    _ = ∑ e : Edge n, (f e.val.1 e.val.2 + f e.val.2 e.val.1) := by
      refine sum_congr rfl fun e _ => ?_
      simp only [f, SimpleGraph.adj_comm G e.val.2 e.val.1, hk]
    _ = ∑ w, if G.Adj v w then 1 else 0 := by
      rw [oriented, sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_eq_single v]
      · by_cases h : v = w <;> simp [f,h]
      · intro x _ hx; simp [f,Ne.symm hx]
      · simp
    _ = _ := by
      rw [← SimpleGraph.degree_eq_sum_if_adj, Nat.cast_id,
        ← SimpleGraph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]

def encode {n m : ℕ} (p : Graph n × (Fin m → Graph n)) : Label n m := fun e =>
  if p.1.Adj e.val.1 e.val.2 then
    some fun j => decide ((p.2 j).Adj e.val.1 e.val.2)
  else none

def decode {n m : ℕ} (c : Label n m) : Graph n × (Fin m → Graph n) :=
  (layer c none, fun j => layer c (some j))

lemma encode_decode {n m : ℕ} (c : Label n m) : encode (decode c) = c := by
  funext e
  simp only [encode, decode, adj_layer]
  cases h : c e with
  | none => simp [flag]
  | some f =>
    simp only [flag, if_true, Option.some.injEq]
    funext j
    by_cases hj : f j = true
    · simp [hj]
    · simp [Bool.eq_false_iff.mpr hj]

lemma experiment_iff {n m D h : ℕ} (p : Graph n × (Fin m → Graph n)) :
    p ∈ experiment m n D h ↔ p.1 ∈ graphs n D ∧ ∀ j, p.2 j ∈ marks h p.1 := by
  rcases p with ⟨G,F⟩
  simp [experiment, Fintype.mem_piFinset]

lemma decode_encode {n m D h : ℕ} (p : Graph n × (Fin m → Graph n))
    (hp : p ∈ experiment m n D h) : decode (encode p) = p := by
  apply Prod.ext
  · apply graph_eq
    intro e
    simp only [decode, adj_layer, encode]
    split <;> simp_all [flag]
  · funext j
    apply graph_eq
    intro e
    simp only [decode, adj_layer, encode]
    have H := (mem_filter.mp (((experiment_iff p).mp hp).2 j)).2
    split
    · simp [flag]
    · rename_i hn
      have h' : ¬ (p.2 j).Adj e.val.1 e.val.2 := fun ha => hn (H ha)
      simp [flag,h']

lemma valid_iff {n m D h : ℕ} (c : Label n m) :
    c ∈ valid m n D h ↔ decode c ∈ experiment m n D h := by
  rw [experiment_iff]
  simp only [valid, mem_filter, mem_univ, true_and, decode, marks, graphs,
    local_eq]
  constructor
  · intro hc
    exact ⟨fun v => hc v none, fun j => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun v => hc v (some j)⟩,layer_le c j⟩⟩
  · rintro ⟨h0,hj⟩ v (_|j)
    · exact h0 v
    · exact (mem_filter.mp (mem_filter.mp (hj j)).1).2 v

theorem card_valid (m n D h : ℕ) :
    (valid m n D h).card = (experiment m n D h).card := by
  apply card_bij' (fun c _ => decode c) (fun p _ => encode p)
  · exact fun c => (valid_iff c).mp
  · intro p hp
    exact (valid_iff _).mpr ((decode_encode p hp).symm ▸ hp)
  · exact fun c _ => encode_decode c
  · exact fun p hp => decode_encode p hp

def mass {m : ℕ} (p b : ℝ) (c : Color m) : ℝ :=
  p ^ flag c none * (1-p) ^ (1-flag c none) *
  ∏ j : Fin m, b ^ flag c (some j) * (1-b) ^ (flag c none - flag c (some j))

def likelihood (m n D h : ℕ) (p b : ℝ) : ℝ :=
  ∑ c ∈ valid m n D h, ∏ e : Edge n, mass p b (c e)

def baseWeight (n D : ℕ) (p : ℝ) :=
  p ^ (n*D/2) * (1-p) ^ (Fintype.card (Edge n) - n*D/2)
def markWeight (n D h : ℕ) (b : ℝ) :=
  b ^ (n*h/2) * (1-b) ^ (n*D/2 - n*h/2)

lemma total_flags {n m D h : ℕ} {c : Label n m} (hc : c ∈ valid m n D h)
    (j : Ax m) : ∑ e, flag (c e) j = n * quota D h j / 2 := by
  have H := (mem_filter.mp hc).2
  have hs : ∑ v, localSum c v j = n * quota D h j := by simp [H]
  simp only [localSum] at hs
  rw [sum_comm] at hs
  simp only [sum_add_distrib,Fintype.sum_ite_eq'] at hs
  omega

lemma flag_le {m : ℕ} (c : Color m) (j : Fin m) : flag c (some j) ≤ flag c none := by
  cases c <;> simp [flag]; split <;> simp

lemma prod_mass {n m D h : ℕ} {c : Label n m} (hc : c ∈ valid m n D h)
    (p b : ℝ) :
    ∏ e, mass p b (c e) = baseWeight n D p * (markWeight n D h b)^m := by
  have h0 : ∑ e, flag (c e) none = n * D / 2 := total_flags hc none
  have h1 (j : Fin m) : ∑ e, flag (c e) (some j) = n * h / 2 := total_flags hc (some j)
  have hE : ∑ e, (1 - flag (c e) none) = Fintype.card (Edge n) - n*D/2 := by
    have ha : ∑ e, (1 - flag (c e) none) + ∑ e, flag (c e) none =
        Fintype.card (Edge n) := by
      rw [← sum_add_distrib]
      have he (e : Edge n) : 1 - flag (c e) none + flag (c e) none = 1 := by
        cases c e <;> simp [flag]
      simp [he]
    omega
  have hM (j : Fin m) : ∑ e, (flag (c e) none - flag (c e) (some j)) =
      n*D/2 - n*h/2 := by
    have ha : ∑ e, (flag (c e) none - flag (c e) (some j)) +
        ∑ e, flag (c e) (some j) = n*D/2 := by
      rw [← sum_add_distrib]
      simp only [Nat.sub_add_cancel (flag_le _ j),h0]
    rw [h1] at ha
    omega
  simp only [mass,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,h0,hE]
  congr 1
  rw [sum_comm (s := (univ : Finset (Edge n))),sum_comm (s := (univ : Finset (Edge n)))]
  simp [h1,hM,markWeight,mul_pow,← pow_mul,mul_comm m]

theorem likelihood_eq (m n a b : ℕ) (p t : ℝ) :
    likelihood m n (a+b) (min a b) p t =
      moment m n a b * (baseWeight n (a+b) p * markWeight n (a+b) (min a b) t ^ m) := by
  rw [likelihood, sum_congr rfl (fun c hc => prod_mass hc p t), sum_const,
    nsmul_eq_mul, card_valid, moment_eq_card]

def central (M a : ℕ) : ℝ :=
  (M.choose a : ℝ) * ((a:ℝ)/M)^a * (1-(a:ℝ)/M)^(M-a)

def scaled (m n D h : ℕ) : ℝ :=
  likelihood m n D h (D / ((n-1:ℕ):ℝ)) (h / (D:ℝ)) /
    (central (n-1) D * (central D h)^m)^n

theorem scaled_formula (m n a b : ℕ) :
    let D := a+b
    let h := min a b
    scaled m n D h = moment m n a b *
      (baseWeight n D (D/((n-1:ℕ):ℝ)) / (central (n-1) D)^n) *
      (markWeight n D h (h/(D:ℝ)) / (central D h)^n)^m := by
  dsimp only [scaled]
  rw [likelihood_eq]
  rw [div_pow, mul_pow, pow_right_comm (central _ _) m n]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem scaled_ratio (n a b : ℕ)
    (h : scaled 1 n (a+b) (min a b) ≠ 0) :
    scaled 0 n (a+b) (min a b) * scaled 2 n (a+b) (min a b) /
      (scaled 1 n (a+b) (min a b))^2 = ratio n a b := by
  rw [scaled_formula] at h
  rw [scaled_formula,scaled_formula,scaled_formula,ratio]
  generalize baseWeight n (a+b) _ / _ = s at *
  generalize markWeight n (a+b) (min a b) _ / _ = t at *
  simp only [pow_one,pow_zero,mul_one] at h ⊢
  obtain ⟨hu,ht⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hv,hs⟩ := mul_ne_zero_iff.mp hu
  field_simp

theorem variation_limit {l : Filter ℕ} {a b : ℕ → ℕ} {C : ℝ} (hc : C ≠ 0)
    (h : ∀ m : ℕ, m ≤ 2 → Tendsto
      (fun n => scaled m n (a n+b n) (min (a n) (b n))) l (𝓝 (C^(m+1)))) :
    Tendsto (fun n => dist n (a n) (b n)) l (𝓝 0) := by
  apply of_ratio
  have hu := h 1 (by decide)
  have hne : (C^(1+1))^2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hc)
  have hl := ((h 0 (by decide)).mul (h 2 (by decide))).div (hu.pow 2) hne
  have hlim : C^(0+1) * C^(2+1) / (C^(1+1))^2 = 1 := by
    apply (div_eq_iff hne).mpr
    ring
  rw [hlim] at hl
  apply hl.congr'
  filter_upwards [hu.eventually_ne (pow_ne_zero _ hc)] with n hn
  exact scaled_ratio n _ _ hn

lemma ncard_deg {n : ℕ} (G : Graph n) (v : Fin n) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, SimpleGraph.card_neighborSet_eq_degree]

lemma even_regular {n k : ℕ} (hk : k+k < n) : (graphs n (k+k)).Nonempty := by
  have : NeZero n := ⟨by omega⟩
  let s : Finset (Fin n) := Ioc 0 ⟨k,by omega⟩
  have hs : s.card = k := by simp [s, Fin.card_Ioc]
  have hd : Disjoint s (s.image Neg.neg) := by
    rw [disjoint_left]
    intro x hx ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨hy0,hy1⟩ := mem_Ioc.mp hy
    have he : (-y).val ≤ k := (mem_Ioc.mp hx).2
    rw [Fin.val_neg, if_neg hy0.ne'] at he
    change y.val ≤ k at hy1
    omega
  let u := s ∪ s.image Neg.neg
  have hu : #u = k+k := by
    rw [show u = s ∪ s.image Neg.neg from rfl,card_union_of_disjoint hd,card_image_of_injective _ neg_injective,hs]
  have hmem (x : Fin n) : x ∈ u ↔ x ∈ s ∨ -x ∈ s := by
    rw [show u = s ∪ s.image Neg.neg from rfl, mem_union,mem_image]
    simp [neg_eq_iff_eq_neg]
  let G : Graph n := SimpleGraph.fromRel fun a b : Fin n => b-a ∈ s
  have ha (v : Fin n) : G.neighborSet v = (fun z => z+v) '' (↑u : Set (Fin n)) := by
    ext w
    rw [SimpleGraph.mem_neighborSet]
    simp only [G,SimpleGraph.fromRel_adj,Set.mem_image,mem_coe,hmem]
    constructor
    · rintro ⟨_,h⟩
      exact ⟨w-v,by simpa [neg_sub] using h,sub_add_cancel _ _⟩
    · rintro ⟨z,h,rfl⟩
      have hz : z ≠ 0 := by
        rintro rfl
        simp [s] at h
      exact ⟨by simp [hz],by simpa [sub_add_eq_sub_sub,sub_neg_eq_add] using h⟩
  refine ⟨G,mem_filter.mpr ⟨mem_univ _,fun v => ?_⟩⟩
  rw [ha, Set.ncard_image_of_injective _ (add_left_injective v)]
  simpa using hu

lemma regular_exists {n d : ℕ} (hd : d < n) (hp : Even (n*d)) :
    (graphs n d).Nonempty := by
  by_cases he : Even d
  · obtain ⟨k,rfl⟩ := he
    exact even_regular hd
  have hn := (Nat.even_mul.mp hp).resolve_right he
  have he' : Even (n-1-d) := by
    rw [Nat.even_iff] at hn he ⊢
    omega
  obtain ⟨k,hk⟩ := he'
  obtain ⟨G,hG⟩ := even_regular (n:=n) (k:=k) (by omega)
  refine ⟨Gᶜ,mem_filter.mpr ⟨mem_univ _,fun v => ?_⟩⟩
  rw [ncard_deg, SimpleGraph.degree_compl, Fintype.card_fin, ← ncard_deg,
    (mem_filter.mp hG).2 v]
  omega

lemma complete_only {n : ℕ}  : graphs n (n-1) = {⊤} := by
  ext G
  simp only [graphs,mem_filter,mem_univ,true_and,mem_singleton]
  have htop (v : Fin n) : ((⊤ : Graph n).neighborSet v).ncard = n-1 := by
    rw [SimpleGraph.neighborSet_top,Set.ncard_compl]; simp
  constructor
  · intro h
    apply graph_eq
    intro e
    rw [← SimpleGraph.mem_neighborSet,← SimpleGraph.mem_neighborSet]
    have hs : G.neighborSet e.val.1 ⊆ (⊤ : Graph n).neighborSet e.val.1 :=
      fun _ he => (SimpleGraph.le_iff_adj.mp le_top _ _ he)
    rw [Set.eq_of_subset_of_ncard_le hs (by rw [htop,h])]
  · rintro rfl
    exact htop

theorem dist_of_constant {n a b c : ℕ} (hc : c ≠ 0)
    (h : ∀ G ∈ graphs n (a+b), count a b G = c) : dist n a b = 0 := by
  have hsum : ((pairs n a b).card : ℝ) = ((graphs n (a+b)).card : ℝ) * c := by
    rw [← moment_one, moment,sum_congr rfl (fun G hG => congrArg (fun k : ℕ => (k:ℝ)^1) (h G hG))]
    simp
  rw [dist, sum_eq_zero]
  · simp
  · intro G hG
    have hne : (c:ℝ) ≠ 0 := by exact_mod_cast hc
    have hn : ((graphs n (a+b)).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr ⟨G,hG⟩).ne'
    rw [h G hG, hsum, abs_eq_zero, sub_eq_zero]
    field_simp

theorem dist_boundary {n a b : ℕ} (hn : 0 < n) (ha : Even (n*a))
    (h : min a b = 0 ∨ a+b = n-1) : dist n a b = 0 := by
  rcases h with h|h
  · apply dist_of_constant (c := 1) (by decide)
    intro G hG
    have he : count a b G = (marks (min a b) G).card := by
      rcases le_total a b with hh|hh
      · rw [min_eq_left hh, count_eq hG]
      · rw [min_eq_right hh, count_comm, count_eq (show G ∈ graphs n (b+a) by rwa [add_comm])]
    have hz : marks 0 G = {⊥} := by
      ext H
      simp only [marks,graphs,mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · rintro ⟨hH,_⟩
        apply graph_eq
        intro e
        rw [← SimpleGraph.mem_neighborSet, ← SimpleGraph.mem_neighborSet,
          (Set.ncard_eq_zero (Set.toFinite _)).mp (hH e.val.1),SimpleGraph.neighborSet_bot]
      · rintro rfl
        exact ⟨by simp, bot_le⟩
    rw [he,h,hz,card_singleton]
  · obtain ⟨H,hH⟩ := regular_exists (d:=a) (n:=n) (by omega) ha
    have ht : graphs n (a+b) = {⊤} := by rw [h,complete_only]
    apply dist_of_constant (c := (marks a (⊤ : Graph n)).card)
    · exact (card_pos.mpr ⟨H,mem_filter.mpr ⟨hH,le_top⟩⟩).ne'
    · intro G hG
      rw [count_eq hG,mem_singleton.mp (show G ∈ ({⊤} : Finset (Graph n)) by rwa [← ht])]

def StarEquiv (C : ℝ) := ∀ (m : ℕ), m ≤ 2 → ∀ (D h : ℕ → ℕ) (l : Filter ℕ),
    l ≤ atTop → Tendsto D l atTop →
    (∀ᶠ n in l, 0 < h n ∧ h n + h n ≤ D n ∧ D n < n-1 ∧ Even (n*D n) ∧ Even (n*h n)) →
    Tendsto (fun n => scaled m n (D n) (h n)) l (𝓝 (C^(m+1)))

theorem finish {C : ℝ} (hc : C ≠ 0) (hC : StarEquiv C)
    (a b : ℕ → ℕ)
    (adm : ∀ᶠ n : ℕ in atTop, a n+b n ≤ n-1 ∧ Even (n*a n) ∧ Even (n*b n))
    (hd : Tendsto (fun n => a n+b n) atTop atTop) :
    Tendsto (fun n => dist n (a n) (b n)) atTop (𝓝 0) := by
  let s := {n : ℕ | 0 < min (a n) (b n) ∧ a n+b n < n-1}
  let l := (atTop : Filter ℕ) ⊓ principal s
  have hl : l ≤ atTop := inf_le_left
  have hi : Tendsto (fun n => dist n (a n) (b n)) l (𝓝 0) := by
    apply variation_limit hc
    intro m hm
    refine hC m hm (fun n => a n+b n) (fun n => min (a n) (b n)) l hl (hd.mono_left hl) ?_
    unfold l; rw [eventually_inf_principal]
    filter_upwards [adm] with n ha hs
    change 0 < min (a n) (b n) ∧ a n+b n < n-1 at hs
    refine ⟨hs.1, by omega, hs.2, ?_, ?_⟩
    · rw [mul_add]
      exact ha.2.1.add ha.2.2
    · rcases le_total (a n) (b n) with he|he
      · rw [min_eq_left he]; exact ha.2.1
      · rw [min_eq_right he]; exact ha.2.2
  intro t ht
  have he := eventually_inf_principal.mp (show ∀ᶠ n in (atTop : Filter ℕ) ⊓ principal s,
    dist n (a n) (b n) ∈ t from hi ht)
  change ∀ᶠ n in atTop, dist n (a n) (b n) ∈ t
  filter_upwards [he,adm,eventually_gt_atTop 0] with n hn ha hn0
  by_cases h : n ∈ s
  · exact hn h
  · change ¬ (0 < min (a n) (b n) ∧ a n+b n < n-1) at h
    rw [dist_boundary hn0 ha.2.1 (b:=b n) (by omega)]
    exact mem_of_mem_nhds ht

variable {Ω : Type} [Fintype Ω] {m n : ℕ}

def charMon (z : Ax m → ℂ) (k : Ax m → ℕ) : ℂ := ∏ j, z j ^ k j

def charLaw (p b : ℝ) (z : Ax m → ℂ) : ℂ :=
  ∑ c : Color m, (mass p b c : ℂ) * charMon z (flag c)

def fourier (n : ℕ) (p b : ℝ) (z : Ω → Ax m → ℂ) (w : Ω → ℂ) :=
  ∑ θ : Fin n → Ω, (∏ v, w (θ v)) *
    ∏ e : Edge n, charLaw p b (z (θ e.val.1) * z (θ e.val.2))

theorem charMon_mul (z y : Ax m → ℂ) (k : Ax m → ℕ) :
    charMon (z * y) k = charMon z k * charMon y k := by
  simp [charMon,mul_pow,prod_mul_distrib]

theorem factor_monomial (z : Fin n → Ax m → ℂ) (c : Label n m) :
    ∏ e, charMon (z e.val.1 * z e.val.2) (flag (c e)) =
      ∏ v, charMon (z v) (localSum c v) := by
  have hl (e : Edge n) (v : Fin n) : charMon (z v)
      (fun j => (if v = e.val.1 then flag (c e) j else 0) +
        (if v = e.val.2 then flag (c e) j else 0)) =
      (if v = e.val.1 then charMon (z v) (flag (c e)) else 1) *
      (if v = e.val.2 then charMon (z v) (flag (c e)) else 1) := by
    by_cases h1 : v = e.val.1 <;> by_cases h2 : v = e.val.2 <;>
      simp [h1,h2,charMon,pow_add,prod_mul_distrib]
  have hv (v : Fin n) :
      charMon (z v) (localSum c v) =
      ∏ e : Edge n, (if v = e.val.1 then charMon (z v) (flag (c e)) else 1) *
      (if v = e.val.2 then charMon (z v) (flag (c e)) else 1) := by
    simp_rw [← hl]
    simp only [charMon,localSum,← Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_comm]
  simp_rw [hv]
  rw [Finset.prod_comm (s := (univ : Finset (Fin n)))]
  refine prod_congr rfl fun e _ => ?_
  rw [prod_mul_distrib,Fintype.prod_ite_eq',Fintype.prod_ite_eq',charMon_mul]

lemma local_le (c : Label n m) (v : Fin n) (j : Ax m) : localSum c v j ≤ n := by
  rw [local_eq,ncard_deg]
  simpa using ((layer c j).degree_lt_card_verts v).le

theorem fourier_eq {D h : ℕ} (p b : ℝ)
    (z : Ω → Ax m → ℂ) (w : Ω → ℂ)
    (orth : ∀ k : Ax m → ℕ, (∀ j, k j ≤ n) →
      ∑ x, w x * charMon (z x) k = if k = quota D h then 1 else 0) :
    fourier n p b z w = (likelihood m n D h p b : ℂ) := by
  have hs (c : Label n m) :
      (∑ θ : Fin n → Ω, ∏ v, w (θ v) * charMon (z (θ v)) (localSum c v)) =
      if ∀ v j, localSum c v j = quota D h j then (1:ℂ) else 0 := by
    rw [← Fintype.prod_sum (fun v x => w x * charMon (z x) (localSum c v))]
    simp_rw [fun v => orth (localSum c v) (local_le c v)]
    split
    · rename_i he
      exact prod_eq_one fun v _ => if_pos (funext (he v))
    · rename_i he
      push Not at he
      obtain ⟨v,j,hj⟩ := he
      exact prod_eq_zero (mem_univ v) (if_neg fun h => hj (congrFun h j))
  unfold fourier
  simp only [charLaw,Fintype.prod_sum, mul_sum]
  rw [sum_comm]
  simp only [likelihood,valid,sum_filter,Complex.ofReal_sum,Complex.ofReal_prod,
    apply_ite (Complex.ofReal),Complex.ofReal_zero]
  refine sum_congr rfl fun c _ => ?_
  calc
    _ = (∏ e, (mass p b (c e) : ℂ)) *
        ∑ θ : Fin n → Ω, ∏ v, w (θ v) * charMon (z (θ v)) (localSum c v) := by
      rw [mul_sum]
      refine sum_congr rfl fun θ _ => ?_
      rw [prod_mul_distrib, prod_mul_distrib, factor_monomial (fun v => z (θ v)) c]
      ring
    _ = _ := by rw [hs]; split <;> simp

abbrev Node (N : ℕ) := Bool × Fin N
abbrev Grid (m N : ℕ) := Ax m → Node N

def unity (N : ℕ) : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑N)
def phase {N : ℕ} (x : Node N) : ℂ :=
  (if x.1 then -1 else 1) * unity N ^ (x.2.val)
def cube {N : ℕ} (x : Grid m N) : Ax m → ℂ := fun j => phase (x j)
def tilt {N : ℕ} (a : ℕ) (x : Node N) : ℂ := (phase x ^ a)⁻¹ / (2*N)
def weight {N : ℕ} (D h : ℕ) (x : Grid m N) : ℂ :=
  ∏ j, tilt (quota D h j) (x j)

lemma phase_norm {N : ℕ} (x : Node N) : ‖phase x‖ = 1 := by
  have hN : N ≠ 0 := Nat.ne_of_gt <| (Nat.zero_le _).trans_lt x.2.isLt
  have hu : ‖unity N‖ = 1 := (Complex.isPrimitiveRoot_exp N hN).norm'_eq_one hN
  rw [phase, norm_mul, norm_pow,hu]
  split <;> simp

lemma geom_ortho {N a k : ℕ} (ha : a < N) (hk : k < N) :
    (∑ x : Fin N, (unity N ^ k / unity N ^ a) ^ x.val) =
       if k = a then (N:ℂ) else 0 := by
  have hN : N ≠ 0 := by omega
  have hu : IsPrimitiveRoot (unity N) N := Complex.isPrimitiveRoot_exp N hN
  have h0 := pow_ne_zero a (hu.ne_zero hN)
  split
  · rename_i he
    simp [he,div_self h0]
  · rename_i he
    let z := unity N ^ k / unity N ^ a
    have hz : z ≠ 1 := fun h => he (hu.pow_inj hk ha ((div_eq_one_iff_eq h0).mp h))
    have hpow : z ^ N = 1 := by
      rw [show z = unity N ^ k / unity N ^ a from rfl, div_pow,
        pow_right_comm, pow_right_comm (unity N) a,hu.pow_eq_one]
      simp
    rw [Fin.sum_univ_eq_sum_range (fun i => z ^ i)]
    exact (mul_eq_zero.mp (show (∑ i ∈ range N, z ^ i) * (z-1) = 0 by
      rw [geom_sum_mul,hpow,sub_self])).resolve_right (sub_ne_zero.mpr hz)

lemma phase_ortho {N a k : ℕ} (ha : a < N) (hk : k < N) :
    (∑ x : Node N, tilt a x * phase x ^ k) = if k = a then 1 else 0 := by
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have aux (b : Bool) :
      (∑ i : Fin N, tilt a (b,i) * phase (b,i) ^ k) =
      ((if b then (-1:ℂ) else 1)^k / (if b then (-1:ℂ) else 1)^a) / (2*N) *
      (if k = a then (N:ℂ) else 0) := by
    rw [← geom_ortho ha hk,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [tilt,phase,mul_pow, pow_right_comm (unity N) i.val k,
      pow_right_comm (unity N) i.val a, div_eq_mul_inv,mul_inv_rev]
    ring
  rw [Fintype.sum_prod_type,Fintype.sum_bool,aux,aux]
  by_cases he : k = a
  · subst k
    simp only [if_true, Bool.false_eq_true,if_false,one_pow,div_one,
      div_self (pow_ne_zero a (show (-1:ℂ) ≠ 0 by norm_num))]
    field_simp
    ring
  · simp [he]

lemma grid_ortho {N D h : ℕ} (hD : D < N) (hh : h < N)
    (k : Ax m → ℕ) (hk : ∀ j, k j < N) :
    (∑ x : Grid m N, weight D h x * charMon (cube x) k) =
      if k = quota D h then 1 else 0 := by
  have ha (j : Ax m) : quota D h j < N := by cases j <;> assumption
  simp only [weight,charMon,cube,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (x : Node N) => tilt (quota D h j) x * phase x ^ k j)]
  simp_rw [fun j => phase_ortho (ha j) (hk j)]
  rw [Fintype.prod_ite_zero]
  simp [funext_iff]

lemma grid_fourier {N D h : ℕ} (hn : n < N) (hD : D < N) (hh : h < N)
    (p b : ℝ) :
    fourier n p b (@cube m N) (weight D h) = (likelihood m n D h p b : ℂ) :=
  fourier_eq p b _ _ fun k hk =>
    grid_ortho hD hh k fun j => (hk j).trans_lt hn

section
variable {ι : Type} [Fintype ι]
def signBit (s : Bool) : ℂ := if s then -1 else 1
def minusCount (s : ι → Bool) : ℕ := ∑ j, if s j then 1 else 0
def voteTerm (z : ι → ℂ) (s : ι → Bool) : ℂ :=
  ∏ j, (1 + signBit (s j) * z j) / 2

variable [DecidableEq ι]

def majority (z : ι → ℂ) : ℂ :=
  ∑ s : ι → Bool, if 2 * minusCount s < Fintype.card ι then voteTerm z s else 0

lemma vote_total (z : ι → ℂ) : ∑ s, voteTerm z s = 1 := by
  rw [show (∑ s, voteTerm z s) = _ from
    (Fintype.prod_sum (fun j (b : Bool) => (1 + signBit b * z j) / 2)).symm]
  refine prod_eq_one fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [signBit, if_true, Bool.false_eq_true, if_false]; ring

omit [DecidableEq ι] in
lemma minus_flip (s : ι → Bool) :
    minusCount s + minusCount (fun j => !(s j)) = Fintype.card ι := by
  unfold minusCount
  rw [← sum_add_distrib]
  have he (i : ι) : (if s i then (1:ℕ) else 0) + (if !(s i) then 1 else 0) = 1 := by
    cases s i <;> simp
  simp only [he]; simp

omit [DecidableEq ι] in
lemma vote_flip (z : ι → ℂ) (s : ι → Bool) :
    voteTerm (-z) (fun j => !(s j)) = voteTerm z s := by
  refine prod_congr rfl fun j _ => ?_
  cases h : s j <;> simp [signBit,h]

lemma majority_flip (z : ι → ℂ) (hk : Odd (Fintype.card ι)) :
    majority z + majority (-z) = 1 := by
  let e : (ι → Bool) ≃ (ι → Bool) :=
    ⟨fun s j => !(s j),fun s j => !(s j), by intro s; simp, by intro s; simp⟩
  unfold majority
  conv_lhs => rhs; rw [← Equiv.sum_comp e]
  rw [← sum_add_distrib,← vote_total z]
  refine sum_congr rfl fun s _ => ?_
  have hm : minusCount s + minusCount (e s) = Fintype.card ι := minus_flip s
  have hv : voteTerm (-z) (e s) = voteTerm z s := vote_flip z s
  rw [hv]
  obtain ⟨k,hk⟩ := hk
  split_ifs <;> first | omega | simp

lemma norm_majority_le (z : ι → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1) :
    ‖majority z‖ ≤ 2^(Fintype.card ι) := by
  refine (norm_sum_le _ _).trans ?_
  have hu (s : ι → Bool) : ‖voteTerm z s‖ ≤ 1 := by
    rw [voteTerm,norm_prod]
    refine prod_le_one (fun _ _ => norm_nonneg _) fun j _ => ?_
    have hb : ‖signBit (s j)‖ = 1 := by simp [signBit]; split <;> simp
    rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,hb,norm_one]
    linarith [hz j]
  calc
    _ ≤ ∑ _s : ι → Bool, (1:ℝ) := by
      refine sum_le_sum fun s _ => ?_
      split <;> simp [hu]
    _ = _ := by simp
end

variable {N k : ℕ}

def flipGrid (s : Ax m → Bool) (x : Grid m N) : Grid m N := fun j =>
  (if s j then !(x j).1 else (x j).1, (x j).2)

lemma flip_twice (s : Ax m → Bool) (x : Grid m N) :
    flipGrid s (flipGrid s x) = x := by
  funext j
  cases h : s j <;> simp [flipGrid,h]

lemma phase_flip (s : Ax m → Bool) (x : Grid m N) (j : Ax m) :
    phase (flipGrid s x j) = signBit (s j) * phase (x j) := by
  cases h : s j <;> cases h' : (x j).1 <;> simp [phase,flipGrid,h,h',signBit]

def kernel (D h : ℕ) (p b : ℝ) (θ : Fin n → Grid m N) : ℂ :=
  (∏ v, weight D h (θ v)) *
    ∏ e : Edge n, charLaw p b (cube (θ e.val.1) * cube (θ e.val.2))

lemma kernel_flip {D h : ℕ} (hD : Even (n*D)) (hh : Even (n*h))
    (p b : ℝ) (θ : Fin n → Grid m N) (s : Ax m → Bool) :
    kernel D h p b (fun v => flipGrid s (θ v)) = kernel D h p b θ := by
  unfold kernel
  congr 1
  · have hc (j : Ax m) : (signBit (s j) ^ (quota D h j)) ^ n = 1 := by
      rw [← pow_mul, Nat.mul_comm]
      have he : Even (n * quota D h j) := by cases j <;> assumption
      cases hsj : s j <;> simp [signBit, he.neg_one_pow]
    have he (x : Grid m N) : weight D h (flipGrid s x) =
        (∏ j, (signBit (s j) ^ (quota D h j))⁻¹) * weight D h x := by
      simp only [weight,tilt,phase_flip,mul_pow,mul_inv_rev,← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      ring
    simp only [he,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
      ← prod_pow,inv_pow,hc,one_pow,inv_one,one_mul]
  · refine prod_congr rfl fun e _ => congrArg (charLaw p b) ?_
    funext j
    simp only [Pi.mul_apply,cube,phase_flip]
    cases hsj : s j <;> simp [signBit]

def chosen (sample : Ax m → Fin k → Fin n) (θ : Fin n → Grid m N) : ℂ :=
  ∏ j, majority (fun t => phase (θ (sample j t) j))

lemma chosen_total (sample : Ax m → Fin k → Fin n) (hk : Odd k)
    (θ : Fin n → Grid m N) :
    ∑ s : Ax m → Bool, chosen sample (fun v => flipGrid s (θ v)) = 1 := by
  simp only [chosen,phase_flip]
  rw [← Fintype.prod_sum (fun j (a : Bool) =>
      majority (fun t => signBit a * phase (θ (sample j t) j)))]
  refine prod_eq_one fun j _ => ?_
  rw [Fintype.sum_bool,add_comm]
  simpa [signBit,Pi.neg_def] using majority_flip
    (fun t => phase (θ (sample j t) j)) (by simpa)

lemma filtered_eq {D h : ℕ} (hD : Even (n*D)) (hh : Even (n*h))
    (hn : n < N) (hd : D < N) (hs : h < N) (p b : ℝ)
    (sample : Ax m → Fin k → Fin n) (hk : Odd k) :
    (likelihood m n D h p b : ℂ) = (2:ℂ)^(m+1) *
       ∑ θ : Fin n → Grid m N, kernel D h p b θ * chosen sample θ := by
  let act (s : Ax m → Bool) : (Fin n → Grid m N) ≃ (Fin n → Grid m N) :=
    ⟨fun θ v => flipGrid s (θ v), fun θ v => flipGrid s (θ v),
      fun θ => funext fun v => flip_twice s (θ v), fun θ => funext fun v => flip_twice s (θ v)⟩
  have hsum (s : Ax m → Bool) :
      (∑ θ : Fin n → Grid m N, kernel D h p b θ *
          chosen sample (fun v => flipGrid s (θ v))) =
      ∑ θ : Fin n → Grid m N, kernel D h p b θ * chosen sample θ := by
    rw [← Equiv.sum_comp (act s) (fun θ => kernel D h p b θ * chosen sample θ)]
    exact sum_congr rfl fun θ _ => by
      change _ = kernel D h p b (fun v => flipGrid s (θ v)) * _
      rw [kernel_flip hD hh]
      rfl
  rw [← grid_fourier hn hd hs p b]
  change (∑ θ : Fin n → Grid m N, kernel D h p b θ) = _
  calc
    _ = ∑ θ : Fin n → Grid m N, ∑ s : Ax m → Bool, kernel D h p b θ *
        chosen sample (fun v => flipGrid s (θ v)) := by
      simp only [← mul_sum, chosen_total sample hk,mul_one]
    _ = _ := by rw [sum_comm]; simp [hsum,Ax]

def coin (b : ℝ) (z : ℂ) : ℂ := z * b + (1-b)

theorem charLaw_formula (p b : ℝ) (z : Ax m → ℂ) :
    charLaw p b z = (z none * ∏ j : Fin m, coin b (z (some j))) * p + (1-p) := by
  unfold charLaw Color
  rw [Fintype.sum_option]
  have ht (f : Fin m → Bool) :
      (mass p b (some f) : ℂ) * charMon z (flag (some f)) =
      z none * p * ∏ j, if f j then z (some j) * b else 1-b := by
    simp only [mass,flag, charMon, Fintype.prod_option,Complex.ofReal_mul, Complex.ofReal_prod,
      pow_one,Nat.sub_self,pow_zero,mul_one]
    rw [mul_mul_mul_comm,mul_comm (p:ℂ)]
    congr 1
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    cases hf : f j <;> simp; ring
  simp_rw [ht]
  rw [← mul_sum,← Fintype.prod_sum (fun j (x : Bool) =>
      if x then z (some j) * b else 1-b)]
  simp [mass,charMon,flag,coin]
  ring

def binMass (p : ℝ) (R a : ℕ) : ℂ :=
  p ^ a * ((1:ℂ)-p) ^ (R-a) * R.choose a

lemma one_coeff {R D u N : ℕ} (hN : R+u < N) (hD : D < N) (p : ℝ)
    (q : ℂ) :
    (∑ x : Node N, tilt D x * phase x ^ u * coin p (phase x * q)^R) =
      if u ≤ D then binMass p R (D-u) * q^(D-u) else 0 := by
  simp only [coin,add_pow,mul_sum]
  rw [sum_comm]
  have hh (i : ℕ) (hi : i ∈ range (R+1)) :
      (∑ x : Node N, tilt D x * phase x ^ u *
       ((phase x * q * (p:ℂ)) ^ i * (1-(p:ℂ)) ^ (R-i) * (R.choose i:ℂ))) =
        if u+i = D then binMass p R i * q^i else 0 := by
    have ho := phase_ortho hD (show u+i < N by rw [mem_range] at hi; omega)
    calc
      _ = (∑ x : Node N, tilt D x * phase x ^ (u+i)) * (binMass p R i * q^i) := by
        rw [sum_mul]
        refine sum_congr rfl fun x _ => ?_
        simp only [pow_add,mul_pow,binMass]
        ring
      _ = _ := by rw [ho]; split <;> simp
  rw [sum_congr rfl hh]
  by_cases hd : u ≤ D
  · rw [if_pos hd,sum_eq_single (D-u),if_pos (by omega)]
    · intro i _ hi
      rw [if_neg (by omega)]
    · intro hi
      rw [mem_range] at hi
      simp [binMass,Nat.choose_eq_zero_of_lt (show R < D-u by omega)]
  · rw [if_neg hd]
    refine sum_eq_zero fun i _ => ?_
    rw [if_neg (by omega)]

def binShift (p : ℝ) (R a u : ℕ) : ℂ :=
  if u ≤ a then binMass p R (a-u) else 0

lemma one_coeff' {R a u N : ℕ} (hN : R+u < N) (ha : a < N) (p : ℝ) :
    ∑ x : Node N, tilt a x * phase x ^ u * coin p (phase x)^R = binShift p R a u := by
  simpa [binShift] using one_coeff hN ha p 1

lemma grid_sum (f : Node N → (Fin m → Node N) → ℂ) :
    ∑ x : Grid m N, f (x none) (fun j => x (some j)) =
      ∑ y : Fin m → Node N, ∑ t : Node N, f t y := by
  let e : Grid m N ≃ Node N × (Fin m → Node N) := Equiv.piOptionEquivProd
  rw [← show (∑ p : Node N × (Fin m → Node N), f p.1 p.2) =
      ∑ y, ∑ t, f t y from (Fintype.sum_prod_type _).trans sum_comm]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

def mixedLaw (p : ℝ) (b : Fin m → ℝ) (z : Ax m → ℂ) :=
  coin p (z none * ∏ j, coin (b j) (z (some j)))

theorem shifted_grid {R D h : ℕ} (p : ℝ) (b : Fin m → ℝ) (k : Ax m → ℕ)
    (hN : ∀ j, R+k j < N) (hD : D < N) (hh : h < N) :
    (∑ x : Grid m N, weight D h x * charMon (cube x) k *
      mixedLaw p b (cube x)^R) =
    binShift p R D (k none) *
      ∏ j, binShift (b j) (D-k none) h (k (some j)) := by
  let A := fun (y : Fin m → Node N) =>
    ∏ j, tilt h (y j) * phase (y j) ^ k (some j)
  let B := fun (y : Fin m → Node N) => ∏ j, coin (b j) (phase (y j))
  let L := fun (t : Node N) (y : Fin m → Node N) =>
    tilt D t * phase t ^ k none * coin p (phase t * B y)^R
  have eqn (x : Grid m N) :
      weight D h x * charMon (cube x) k * mixedLaw p b (cube x)^R =
        A (fun j => x (some j)) * L (x none) (fun j => x (some j)) := by
    unfold mixedLaw
    simp only [weight,charMon,Fintype.prod_option,quota,A,L,B,cube,coin,prod_mul_distrib]
    ring
  have aux (y : Fin m → Node N) :
      (∑ t : Node N, L t y) = binShift p R D (k none) * (B y)^(D-k none) := by
    simpa [L,binShift,ite_mul] using one_coeff (hN none) hD p (B y)
  rw [sum_congr rfl (fun x _ => eqn x), grid_sum (fun t y => A y * L t y)]
  simp only [← mul_sum,aux]
  by_cases hs : D-k none ≤ R
  · have he (j : Fin m) :
        binShift (b j) (D-k none) h (k (some j)) =
          ∑ x : Node N, tilt h x * phase x ^ k (some j) * coin (b j) (phase x)^(D-k none) :=
      (one_coeff' (by have := hN (some j); omega) hh (b j)).symm
    simp_rw [he]
    rw [Fintype.prod_sum,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [prod_mul_distrib,A,B,prod_pow]
    ring
  · have hz : binShift p R D (k none) = 0 := by
      simp [binShift,binMass,Nat.choose_eq_zero_of_lt (not_le.mp hs)]
    simp [hz]

theorem star_shift {R D h : ℕ} (p b : ℝ) (k : Ax m → ℕ)
    (hN : ∀ j, R+k j < N) (hD : D < N) (hh : h < N) :
    (∑ x : Grid m N, weight D h x * charMon (cube x) k *
      charLaw p b (cube x)^R) =
    binShift p R D (k none) *
      ∏ j, binShift b (D-k none) h (k (some j)) := by
  simp_rw [charLaw_formula]
  exact shifted_grid p (fun _ => b) k hN hD hh

lemma binMass_central (M a : ℕ) :
    binMass (a / (M:ℝ)) M a = (central M a : ℂ) := by
  unfold binMass central
  push_cast
  ring

theorem star_mass {M D h : ℕ} (hM : M < N) (hD : D < N) (hh : h < N) :
    (∑ x : Grid m N, weight D h x * charLaw (D / (M:ℝ)) (h / (D:ℝ)) (cube x)^M) =
      ((central M D * (central D h)^m : ℝ):ℂ) := by
  simpa [binShift,binMass_central,charMon] using
    star_shift (D / (M:ℝ)) (h / (D:ℝ)) (fun _ : Ax m => 0)
      (R:=M) (N:=N) (fun _ => hM) hD hh

def bit (x : Bool) : ℕ := if x then 1 else 0
def bern (p : ℝ) (x : Bool) : ℂ := if x then p else 1-(p:ℂ)
def freq (a M : ℕ) : ℝ := (a:ℝ) / M

lemma bern_false (p : ℝ) {M a : ℕ} (ha : a ≤ M) :
    bern p false * binMass p M a =
      binMass p (M+1) a * bern (freq a (M+1)) false := by
  have hs : M+1-a = M-a+1 := by omega
  have hx : (M.choose a : ℂ) * ((M:ℂ)+1) =
      ((M+1).choose a : ℂ) * ((M:ℂ)+1-a) := by
    have ht := congrArg (fun i : ℕ => (i:ℂ)) (Nat.choose_mul_succ_eq M a)
    push_cast [Nat.cast_sub (show a ≤ M+1 by omega)] at ht
    exact ht
  simp only [bern,Bool.false_eq_true,if_false,binMass,freq,hs]
  push_cast
  have hn : (M:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero M)
  rw [pow_succ]
  field_simp
  linear_combination (p:ℂ)^a * (1-(p:ℂ))^(M-a+1) * hx

lemma bern_true (p : ℝ) (M a : ℕ) :
    bern p true * binMass p M a =
      binMass p (M+1) (a+1) * bern (freq (a+1) (M+1)) true := by
  have hx : ((M:ℂ)+1) * (M.choose a : ℂ) =
      ((M+1).choose (a+1) : ℂ) * ((a:ℂ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq M a
  simp only [bern,if_true,binMass,freq,Nat.add_sub_add_right]
  push_cast
  have hn : (M:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero M)
  field_simp
  linear_combination (p:ℂ)^(a+1) * (1-(p:ℂ))^(M-a) * hx

lemma bern_shift (p : ℝ) {M a : ℕ} (hM : 0<M) (ha : a ≤ M) (x : Bool) :
    bern p x * binShift p (M-1) a (bit x) = binMass p M a * bern (freq a M) x := by
  cases M with
  | zero => omega
  | succ M =>
    cases x with
    | false =>
      rcases Nat.eq_or_lt_of_le ha with he|he
      · subst a
        have hv : ((M.succ:ℕ) : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
        simp only [binShift,bit,Bool.false_eq_true,if_false,zero_le,if_true,
          Nat.sub_zero,Nat.succ_sub_one,freq,div_self hv]
        simp [bern,binMass]
      · simpa [bit,binShift] using bern_false p (M:=M) (a:=a) (by omega)
    | true =>
      cases a with
      | zero => simp [bit,binShift,freq,bern]
      | succ a => simpa [bit,binShift] using bern_true p M a

def joint (a M : ℕ) (x y : Bool) :=
  bern (freq a M) x * bern (freq (a-bit x) (M-1)) y

lemma bern_shift_two (p : ℝ) {M a : ℕ} (hM : 1<M) (ha : 0<a) (ha' : a<M) (x y : Bool) :
    bern p x * bern p y * binShift p (M-2) a (bit x+bit y) =
      binMass p M a * joint a M x y := by
  have hx : bit x ≤ a ∧ a-bit x ≤ M-1 := by unfold bit; split <;> omega
  have he : binShift p (M-2) a (bit x+bit y) =
      binShift p (M-1-1) (a-bit x) (bit y) := by
    unfold binShift; rw [Nat.sub_sub,Nat.sub_sub]
    split_ifs <;> first | rfl | omega
  rw [he,mul_assoc,bern_shift p (by omega) hx.2, ← mul_assoc]
  have hp := bern_shift p (show 0<M by omega) ha'.le x
  rw [binShift,if_pos hx.1] at hp
  rw [hp,joint,mul_assoc]

def starBase (m M D h : ℕ) (p b : ℝ) : ℂ :=
  binMass p M D * binMass b D h ^ m

def starProb (R D h : ℕ) (p b : ℝ) (k : Ax m → ℕ) : ℂ :=
  binShift p R D (k none) * ∏ j, binShift b (D - k none) h (k (some j))

def jointLaw (M D h : ℕ) : Color m → Color m → ℂ
  | none, none => joint D M false false
  | none, some s => joint D M false true * ∏ j, bern (freq h D) (s j)
  | some s, none => joint D M true false * ∏ j, bern (freq h D) (s j)
  | some s, some t => joint D M true true * ∏ j, joint h D (s j) (t j)

lemma mass_absent (p b : ℝ) : (mass p b (none : Color m) : ℂ) = bern p false := by
  simp [mass,flag,bern]

lemma mass_present (p b : ℝ) (s : Fin m → Bool) :
    (mass p b (some s) : ℂ) = bern p true * ∏ j, bern b (s j) := by
  simp only [mass,flag, pow_one, Nat.sub_self,pow_zero,mul_one,Complex.ofReal_mul,
    Complex.ofReal_prod]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  cases h : s j <;> simp [bern]

lemma local_one {M D h : ℕ} (p b : ℝ) (hD : 0<D) (hd : D≤M) (hh : h≤D)
    (c : Color m) :
    (mass p b c : ℂ) * starProb (M-1) D h p b (flag c) =
    starBase m M D h p b * (mass (freq D M) (freq h D) c : ℂ) := by
  have hM := lt_of_lt_of_le hD hd
  cases c with
  | none =>
    have ha := bern_shift p hM hd false
    simp only [bit,Bool.false_eq_true,if_false] at ha
    rw [mass_absent,mass_absent,starProb,starBase]
    simp only [flag,Nat.sub_zero,← mul_assoc,ha]
    simp [binShift]; ring
  | some s =>
    have ha := bern_shift p hM hd true
    simp only [bit,if_true] at ha
    rw [mass_present,mass_present,starProb,starBase,mul_mul_mul_comm]
    simp only [flag,ha,← prod_mul_distrib]
    have he (j : Fin m) :
        bern b (s j) * binShift b (D-1) h (if s j then 1 else 0) =
          binMass b D h * bern (freq h D) (s j) := bern_shift b hD hh (s j)
    simp only [he,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    ring

lemma local_two {M D h : ℕ} (p b : ℝ) (hD : 1<D) (hd : D<M) (hh : 0<h) (hh' : h<D)
    (c d : Color m) :
    (mass p b c : ℂ) * mass p b d * starProb (M-2) D h p b (flag c + flag d) =
    starBase m M D h p b * jointLaw M D h c d := by
  have ha (u v : Bool) := bern_shift_two p (lt_trans hD hd) (show 0<D by omega) hd u v
  have h1 (s : Fin m → Bool) :
      (∏ j, bern b (s j)) * ∏ j, binShift b (D-1) h (bit (s j)) =
        binMass b D h ^ m * ∏ j, bern (freq h D) (s j) := by
    rw [← prod_mul_distrib]
    simp_rw [fun j => bern_shift b (show 0<D by omega) hh'.le (s j)]
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  have h2 (s t : Fin m → Bool) :
      ((∏ j, bern b (s j)) * ∏ j, bern b (t j)) *
        ∏ j, binShift b (D-2) h (bit (s j)+bit (t j)) =
        binMass b D h ^ m * ∏ j, joint h D (s j) (t j) := by
    simp only [← prod_mul_distrib]
    simp_rw [fun j => bern_shift_two b hD hh hh' (s j) (t j)]
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  cases c <;> cases d
  · rw [mass_absent,starProb,starBase,jointLaw,← mul_assoc]
    have ht := ha false false
    simp only [bit,Bool.false_eq_true,if_false,zero_add] at ht
    simp only [Pi.add_apply,flag,zero_add,Nat.sub_zero,ht]
    simp [binShift]; ring
  · rename_i t
    have ht := ha false true
    simp only [bit,Bool.false_eq_true,if_false,if_true,zero_add] at ht
    rw [mass_absent,mass_present,starProb,starBase,jointLaw,← mul_assoc (bern p false) (bern p true),
      mul_mul_mul_comm]
    simp only [Pi.add_apply,flag,zero_add,ht]
    have he := h1 t
    simp only [bit] at he
    rw [he]
    ring
  · rename_i s
    have ht := ha true false
    simp only [bit,Bool.false_eq_true,if_false,if_true,add_zero] at ht
    rw [mass_present,mass_absent,starProb,starBase,jointLaw,mul_right_comm _ _ (bern p false),
      mul_mul_mul_comm]
    simp only [Pi.add_apply,flag,add_zero,ht]
    have he := h1 s
    simp only [bit] at he
    rw [he]
    ring
  · rename_i s t
    have ht := ha true true
    simp only [bit,if_true] at ht
    rw [mass_present,mass_present,starProb,starBase,jointLaw,mul_mul_mul_comm (bern p true),
      mul_mul_mul_comm]
    simp only [Pi.add_apply,flag,ht]
    have he := h2 s t
    simp only [bit] at he
    rw [he]
    ring

abbrev Modes (m : ℕ) := Fin m → Bool
def emptyMode (m : ℕ) : Modes m := fun _ => false

def stdev (b : ℝ) : ℂ := (Real.sqrt (b*(1-b)) : ℝ)

def osc (b : ℝ) (z : ℂ) (s : Bool) : ℂ :=
  if s then stdev b * (z-1) else coin b z

lemma dev_sq {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) :
    stdev b ^ 2 = b * (1 - (b:ℂ)) := by
  rw [stdev, ← Complex.ofReal_pow, Real.sq_sqrt (mul_nonneg hb.1 (sub_nonneg.mpr hb.2))]
  push_cast; rfl

lemma osc_prod {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) (x y : ℂ) :
    coin b (x*y) = ∑ s, osc b x s * osc b y s := by
  simp only [Fintype.sum_bool,osc,if_true,Bool.false_eq_true,if_false,
    mul_mul_mul_comm (stdev b) (x-1), ← sq,dev_sq hb,coin]
  ring

def markMode (b : ℝ) (z : Ax m → ℂ) (s : Modes m) :=
  z none * ∏ j : Fin m, osc b (z (some j)) (s j)

def field (p b : ℝ) (z : Ax m → ℂ) (s : Modes m) : ℂ :=
  if s = emptyMode m then stdev p * (markMode b z s - 1)
  else (Real.sqrt p : ℂ) * markMode b z s

lemma markMode_zero (b : ℝ) (z : Ax m → ℂ) :
    markMode b z (emptyMode m) = z none * ∏ j, coin b (z (some j)) := by
  simp [markMode, emptyMode,osc]

lemma char_eq_coin (p b : ℝ) (z : Ax m → ℂ) :
    charLaw p b z = coin p (markMode b z (emptyMode m)) := by
  rw [markMode_zero,charLaw_formula,coin]

lemma markMode_prod {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) (z w : Ax m → ℂ) :
    markMode b (z*w) (emptyMode m) =
      ∑ s, markMode b z s * markMode b w s := by
  rw [markMode_zero]
  simp only [Pi.mul_apply,osc_prod hb]
  rw [Fintype.prod_sum,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [markMode,prod_mul_distrib]
  ring

lemma field_parts {p b : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (z w : Ax m → ℂ) (s : Modes m) :
    field p b z s * field p b w s = (p:ℂ) * (markMode b z s * markMode b w s) +
      (if s = emptyMode m then (1-(p:ℂ)) -
        charLaw p b z * charLaw p b w else 0) := by
  by_cases h : s = emptyMode m
  · subst s
    simp only [field,if_true,mul_mul_mul_comm (stdev p) (_ - 1),← sq,
      dev_sq hp,char_eq_coin,coin]
    ring
  · simp only [field,h,if_false,add_zero]
    rw [mul_mul_mul_comm, ← sq, ← Complex.ofReal_pow,Real.sq_sqrt hp.1]

lemma spectral {p b : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (z w : Ax m → ℂ) :
    charLaw p b (z*w) = charLaw p b z * charLaw p b w +
      ∑ s, field p b z s * field p b w s := by
  simp only [field_parts (b:=b) hp,sum_add_distrib, ← mul_sum,
    Fintype.sum_ite_eq',← markMode_prod hb,char_eq_coin,coin]
  ring

def vertex (p b : ℝ) (g : Color m → ℂ) (z : Ax m → ℂ) :=
  ∑ c, (mass p b c : ℂ) * g c * charMon z (flag c)

def rho (b : ℝ) (s t : Bool) : ℂ :=
  if s then ((if t then 1 else 0) - (b:ℂ)) / stdev b else 1

def signal (p b : ℝ) (s : Modes m) : Color m → ℂ
  | none => if s = emptyMode m then rho p true false else 0
  | some f => if s = emptyMode m then rho p true true
      else (Real.sqrt p : ℂ)⁻¹ * ∏ j, rho b (s j) (f j)

lemma dev_ne {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) : stdev p ≠ 0 := by
  have h0 := hp.1
  have h1 := sub_pos.mpr hp.2
  unfold stdev
  exact_mod_cast (Real.sqrt_pos.2 (mul_pos h0 h1)).ne'

lemma bern_rho {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (t : Bool) :
    bern p t * rho p true t = if t then stdev p else -stdev p := by
  have ht := dev_sq (Set.Ioo_subset_Icc_self hp)
  have hn := dev_ne hp
  cases t <;> simp only [bern,rho,if_true,Bool.false_eq_true,if_false] <;>
    field_simp <;> first | linear_combination -ht | linear_combination ht

lemma rho_eval {b : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) 1) (s : Bool) (z : ℂ) :
    (∑ t, bern b t * rho b s t * z ^ bit t) = osc b z s := by
  cases s
  · simp [bern, rho, bit, osc, coin, mul_comm]
  · simp only [Fintype.sum_bool,bern_rho hb,bit,if_true,Bool.false_eq_true,if_false,
      pow_zero,pow_one,osc]
    ring

lemma rho_prod {b : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) 1) (s : Modes m) (z : Ax m → ℂ) :
    (∑ f : Fin m → Bool, ((∏ j, bern b (f j)) * ∏ j, rho b (s j) (f j)) *
        charMon z (flag (some f))) = markMode b z s := by
  unfold markMode
  simp_rw [← rho_eval hb]
  rw [Fintype.prod_sum,mul_sum]
  refine sum_congr rfl fun f _ => ?_
  simp only [prod_mul_distrib,charMon,Fintype.prod_option,flag,pow_one,bit]
  ring

lemma signal_eval {p b : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (s : Modes m) (z : Ax m → ℂ) :
    vertex p b (signal p b s) z = field p b z s := by
  unfold vertex Color
  rw [Fintype.sum_option,mass_absent]
  by_cases h : s = emptyMode m
  · subst s
    have he (f : Fin m → Bool) :
        (mass p b (some f) : ℂ) * signal p b (emptyMode m) (some f) =
          stdev p * ((∏ j, bern b (f j)) * ∏ j, rho b (emptyMode m j) (f j)) := by
      rw [mass_present,mul_right_comm,signal,if_pos rfl,bern_rho hp true]
      simp [emptyMode,rho]
    simp_rw [he]
    rw [signal,if_pos rfl,bern_rho hp false]
    simp only [if_true,Bool.false_eq_true,if_false,field]
    have hn : charMon z (flag none) = 1 := by simp [charMon,flag]
    rw [hn]
    simp only [mul_assoc (stdev p),← mul_sum]
    rw [rho_prod hb]
    ring
  · have h0 : (Real.sqrt p : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hp.1).ne'
    have h1 : bern p true * (Real.sqrt p : ℂ)⁻¹ = Real.sqrt p := by
      rw [bern,if_pos rfl,← div_eq_mul_inv,div_eq_iff h0,← sq,← Complex.ofReal_pow,
        Real.sq_sqrt hp.1.le]
    have he (f : Fin m → Bool) :
        (mass p b (some f) : ℂ) * signal p b s (some f) =
          (Real.sqrt p : ℂ) * ((∏ j, bern b (f j)) * ∏ j, rho b (s j) (f j)) := by
      rw [mass_present,signal,if_neg h,mul_mul_mul_comm,h1]
    simp_rw [he]
    rw [signal,if_neg h,field,if_neg h]
    simp only [mul_zero,zero_mul,zero_add,mul_assoc (Real.sqrt p : ℂ),← mul_sum]
    rw [rho_prod hb]

lemma flag_bound (c : Color m) (j : Ax m) : flag c j ≤ 1 := by
  cases c <;> cases j <;> simp [flag]; split <;> decide

lemma charMon_add (z : Ax m → ℂ) (u v : Ax m → ℕ) :
    charMon z (u+v) = charMon z u * charMon z v := by
  simp only [charMon,Pi.add_apply,pow_add,prod_mul_distrib]

def starSum (N R D h : ℕ) (p b : ℝ) (g : (Ax m → ℂ) → ℂ) : ℂ :=
  ∑ x : Grid m N, weight D h x * g (cube x) * charLaw p b (cube x)^R

lemma star_one {M D h : ℕ} (hM : M<N) (hD : 0<D) (hd : D≤M) (hh : h≤D)
    (p b : ℝ) (g : Color m → ℂ) :
    starSum N (M-1) D h p b (vertex p b g) =
      starBase m M D h p b * ∑ c, (mass (freq D M) (freq h D) c : ℂ) * g c := by
  simp only [starSum,vertex,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  have H := star_shift p b (flag c) (R:=M-1) (N:=N)
    (fun j => by have := flag_bound c j; omega)
    (show D < N by omega) (show h < N by omega)
  rw [← mul_assoc, ← local_one p b hD hd hh c, starProb, ← H]
  rw [mul_sum,sum_mul]
  exact sum_congr rfl fun x _ => by ring

lemma star_two {M D h : ℕ} (hM : M<N) (hD : 1<D) (hd : D<M) (hh : 0<h) (hh' : h<D)
    (p b : ℝ) (g k : Color m → ℂ) :
    starSum N (M-2) D h p b (fun z => vertex p b g z * vertex p b k z) =
      starBase m M D h p b * ∑ c, ∑ d, jointLaw M D h c d * g c * k d := by
  unfold starSum
  simp_rw [mul_comm (vertex p b g _) (vertex p b k _)]
  unfold vertex
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  have H := star_shift p b (flag c + flag d) (R:=M-2) (N:=N)
    (fun j => by rw [Pi.add_apply]; have := flag_bound c j; have := flag_bound d j; omega)
    (show D < N by omega) (show h < N by omega)
  rw [← mul_assoc,← mul_assoc,← local_two p b hD hd hh hh' c d,starProb,← H]
  simp only [mul_sum,sum_mul,charMon_add]
  exact sum_congr rfl fun x _ => by ring

lemma freq_open {a M : ℕ} (ha : 0 < a) (ha' : a < M) :
    freq a M ∈ Set.Ioo (0:ℝ) 1 := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast lt_trans ha ha'
  exact ⟨div_pos (by exact_mod_cast ha) hm,(div_lt_one hm).mpr (by exact_mod_cast ha')⟩

lemma rho_mean (u p : ℝ) (s : Bool) :
    (∑ y : Bool, bern u y * rho p s y) =
       if s then ((u:ℂ)-p) / stdev p else 1 := by
  cases s <;> simp [bern,rho,div_eq_mul_inv]; ring

lemma rho_same {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (s t : Bool) :
    (∑ y : Bool, bern p y * rho p s y * rho p t y) =
      if s=t then 1 else 0 := by
  have hn := dev_ne hp
  cases s <;> cases t
  · simpa [rho] using rho_mean p p false
  · simpa [rho] using rho_mean p p true
  · simpa [rho] using rho_mean p p true
  · simp only [Fintype.sum_bool,bern_rho hp,if_true,Bool.false_eq_true,if_false]
    simp only [rho,if_true,Bool.false_eq_true,if_false]
    field_simp
    ring

lemma freq_sub {a M : ℕ} (hM : 1 < M) (ha : 0 < a) (x : Bool) :
    ((freq (a-bit x) (M-1) : ℂ) - freq a M) =
    (-1/((M:ℂ)-1)) * ((if x then (1:ℂ) else 0)-freq a M) := by
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have h1 : (M:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show M ≠ 1 by omega))
  cases x <;> simp only [bit,if_true,Bool.false_eq_true,if_false, Nat.sub_zero,freq] <;>
    push_cast [Nat.cast_sub ha, Nat.cast_sub hM.le] <;> field_simp <;> ring

def eigen (M : ℕ) (t : Bool) : ℂ := if t then (-1/((M:ℂ)-1)) else 1

lemma rho_next {a M : ℕ} (hM : 1<M) (ha : 0<a) (x t : Bool) :
    (∑ y, bern (freq (a-bit x) (M-1)) y * rho (freq a M) t y) =
    eigen M t * rho (freq a M) t x := by
  rw [rho_mean,freq_sub hM ha]
  cases t <;> simp [rho,eigen,div_eq_mul_inv]; ring

lemma rho_joint {a M : ℕ} (hM : 1<M) (ha : 0<a) (ha' : a<M) (s t : Bool) :
    (∑ x, ∑ y, joint a M x y * rho (freq a M) s x * rho (freq a M) t y) =
       if s=t then eigen M t else 0 := by
  have H (x : Bool) :
      (∑ y, joint a M x y * rho (freq a M) s x * rho (freq a M) t y) =
      eigen M t * (bern (freq a M) x * rho (freq a M) s x * rho (freq a M) t x) := by
    calc
      _ = bern (freq a M) x * rho (freq a M) s x *
          ∑ y, bern (freq (a-bit x) (M-1)) y * rho (freq a M) t y := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by unfold joint; ring
      _ = _ := by rw [rho_next hM ha]; ring
  simp only [H,← mul_sum,rho_same (freq_open ha ha')]
  split <;> simp

def maskValue (p : ℝ) (s f : Modes m) := ∏ j, rho p (s j) (f j)

lemma mask_mean (p : ℝ) (s : Modes m) :
    (∑ f : Modes m, (∏ j, bern p (f j)) * maskValue p s f) =
      if s=emptyMode m then 1 else 0 := by
  simp only [maskValue,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j y => bern p y * rho p (s j) y)]
  simp only [rho_mean,sub_self,zero_div]
  split
  · rename_i he; subst s
    simp [emptyMode]
  · rename_i he
    obtain ⟨j,hj⟩ := Function.ne_iff.mp he
    have ht : s j = true := by simpa [emptyMode] using hj
    exact prod_eq_zero (mem_univ j) (by simp [ht])

lemma mask_joint {a M : ℕ} (hM : 1<M) (ha : 0<a) (ha' : a<M) (s t : Modes m) :
    (∑ f : Modes m, ∑ g : Modes m, (∏ j, joint a M (f j) (g j)) *
        maskValue (freq a M) s f * maskValue (freq a M) t g) =
    if s=t then (∏ j, eigen M (t j)) else 0 := by
  simp only [maskValue,← prod_mul_distrib]
  have H (f : Modes m) :
      (∑ g : Modes m, ∏ j, joint a M (f j) (g j) * rho (freq a M) (s j) (f j) *
          rho (freq a M) (t j) (g j)) =
      ∏ j, ∑ y, joint a M (f j) y * rho (freq a M) (s j) (f j) * rho (freq a M) (t j) y :=
    (Fintype.prod_sum (fun j y => joint a M (f j) y *
      rho (freq a M) (s j) (f j) * rho (freq a M) (t j) y)).symm
  simp_rw [H]
  rw [← Fintype.prod_sum (fun j x => ∑ y, joint a M x y * rho (freq a M) (s j) x *
    rho (freq a M) (t j) y)]
  simp only [rho_joint hM ha ha',Fintype.prod_ite_zero,funext_iff]
  split_ifs <;> rfl

def off (p : ℝ) (s : Modes m) := if s=emptyMode m then rho p true false else 0
def onCoeff (p : ℝ) (s : Modes m) :=
  if s=emptyMode m then rho p true true else (Real.sqrt p : ℂ)⁻¹
lemma sig_present (p b : ℝ) (s f : Modes m) :
    signal p b s (some f) = onCoeff p s * maskValue b s f := by
  by_cases hs : s=emptyMode m
  · subst s
    simp [signal, onCoeff, maskValue, rho, emptyMode]
  · simp [signal, onCoeff, hs,maskValue]

lemma signal_mean (p b : ℝ) (s : Modes m) :
    (∑ c : Color m, (mass p b c : ℂ) * signal p b s c) = 0 := by
  rw [Fintype.sum_option,mass_absent]
  have he (f : Modes m) :
      (mass p b (some f) : ℂ) * signal p b s (some f) =
      (bern p true * onCoeff p s) * ((∏ j, bern b (f j)) * maskValue b s f) := by
    rw [mass_present,sig_present,mul_mul_mul_comm]
  simp_rw [he]
  simp only [← mul_sum,mask_mean,signal,onCoeff]
  split
  · have ht := rho_mean p p true
    simp only [sub_self,zero_div,if_true,Fintype.sum_bool] at ht
    rw [mul_one,add_comm,ht]
  · ring

def covEig (M D : ℕ) (s : Modes m) : ℂ :=
  if s = emptyMode m then eigen M true
  else ((D:ℂ)-1)/((M:ℂ)-1) * ∏ j, eigen D (s j)

lemma signal_pair_formula {M D h : ℕ} (hD : 1<D) (hh : 0<h) (hh' : h<D)
    (s t : Modes m) :
    let p := freq D M
    let b := freq h D
    (∑ c : Color m, ∑ d : Color m, jointLaw M D h c d * signal p b s c * signal p b t d) =
      joint D M false false * off p s * off p t +
      joint D M true false * onCoeff p s * off p t * (if s=emptyMode m then 1 else 0) +
      (joint D M false true * off p s * onCoeff p t * (if t=emptyMode m then 1 else 0) +
      joint D M true true * onCoeff p s * onCoeff p t *
        (if s=t then (∏ j, eigen D (t j)) else 0)) := by
  intro p b
  have h0 (u : Modes m) : signal p b u none = off p u := rfl
  have hu (u : Modes m) := mask_mean b u
  have hj := mask_joint hD hh hh' s t
  simp only [Fintype.sum_option,jointLaw,h0,sig_present,sum_add_distrib]
  rw [← hu s,← hu t,← hj]
  simp only [mul_sum]
  congr 2
  · apply sum_congr rfl; intros; dsimp [b]; ring
  · apply sum_congr rfl; intros; dsimp [b]; ring
  · apply sum_congr rfl; intros; apply sum_congr rfl; intros; dsimp [b]; ring

lemma signal_pair {M D h : ℕ} (hD : 1<D) (hd : D<M) (hh : 0<h) (hh' : h<D)
    (s t : Modes m) :
    (∑ c : Color m, ∑ d : Color m, jointLaw M D h c d *
      signal (freq D M) (freq h D) s c * signal (freq D M) (freq h D) t d) =
      if s=t then covEig M D t else 0 := by
  rw [signal_pair_formula hD hh hh']
  by_cases hs : s=emptyMode m <;> by_cases ht : t=emptyMode m
  · subst s; subst t
    have he := rho_joint (lt_trans hD hd) (show 0<D by omega) hd true true
    simp only [Fintype.sum_bool,if_true] at he
    simp only [off,onCoeff,covEig,if_true,eigen,emptyMode,Bool.false_eq_true,if_false,
      prod_const_one,mul_one] at *
    linear_combination he
  · have hn : s ≠ t := fun h => ht (h.symm.trans hs)
    simp [off,onCoeff,hs,ht,Ne.symm ht]
  · have hn : s ≠ t := fun h => hs (h.trans ht)
    simp [off,onCoeff,hs,ht]
  · simp only [off,onCoeff,covEig,hs,ht,if_false,mul_zero,zero_mul,zero_add]
    split
    · have hp := (freq_open (show 0<D by omega) hd).1
      have he : joint D M true true * (Real.sqrt (freq D M) : ℂ)⁻¹ *
          (Real.sqrt (freq D M) : ℂ)⁻¹ = ((D:ℂ)-1)/((M:ℂ)-1) := by
        rw [mul_assoc,← sq,inv_pow, ← Complex.ofReal_pow,Real.sq_sqrt hp.le]
        have hn : (freq D M : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
        simp only [joint,bern,bit,if_true]
        rw [mul_right_comm, mul_inv_cancel₀ hn,one_mul]
        simp only [freq, Complex.ofReal_div, Complex.ofReal_natCast,Complex.ofReal_sub,Complex.ofReal_one,
          Nat.cast_sub hD.le, Nat.cast_sub (le_trans hD.le hd.le), Nat.cast_one]
      rw [he]
    · simp

theorem field_first {M D h : ℕ} (hM : M<N) (hD : 1<D) (hd : D<M) (hh : 0<h) (hh' : h<D)
    (s : Modes m) :
    starSum N (M-1) D h (freq D M) (freq h D)
      (fun z => field (freq D M) (freq h D) z s) = 0 := by
  have hp := freq_open (show 0<D by omega) hd
  have hb := freq_open hh hh'
  simp_rw [← signal_eval hp hb]
  rw [star_one hM (show 0<D by omega) hd.le hh'.le,signal_mean,mul_zero]

theorem field_second {M D h : ℕ} (hM : M<N) (hD : 1<D) (hd : D<M) (hh : 0<h) (hh' : h<D)
    (s t : Modes m) :
    starSum N (M-2) D h (freq D M) (freq h D)
      (fun z => field (freq D M) (freq h D) z s * field (freq D M) (freq h D) z t) =
    ((central M D * (central D h)^m : ℝ):ℂ) * (if s=t then covEig M D t else 0) := by
  have hp := freq_open (show 0<D by omega) hd
  have hb := freq_open hh hh'
  simp_rw [← signal_eval hp hb]
  rw [star_two hM hD hd hh hh',signal_pair hD hd hh hh']
  simp only [starBase,freq,binMass_central,Complex.ofReal_mul,Complex.ofReal_pow]

def unitVec (z : Ax m → ℂ) : Prop := ∀ j, ‖z j‖ = 1

lemma cube_unit {N : ℕ} (x : Grid m N) : unitVec (cube x) := fun _ => phase_norm _

lemma coin_variance (p : ℝ) (z : ℂ) :
    1 - ‖coin p z‖^2 = p*(1 - ‖z‖^2) + p*(1-p)*‖z-1‖^2 := by
  simp [Complex.sq_norm, Complex.normSq_apply,coin]
  ring

lemma coin_dist (p : ℝ) (z : ℂ) :
    ‖coin p z - 1‖^2 = p^2 * ‖z-1‖^2 := by
  rw [show coin p z - 1 = (p:ℂ) * (z-1) by unfold coin; ring,
    norm_mul, mul_pow, Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma coin_norm {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖coin p z‖ ≤ 1 := by
  have h0 := hp.1
  have h1 := sub_nonneg.mpr hp.2
  have h2 : 0 ≤ 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
  have h3 : 0 ≤ 1 - ‖coin p z‖^2 := by rw [coin_variance]; positivity
  nlinarith

lemma disk_product {ι : Type} (s : Finset ι) (f : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖∏ i ∈ s, f i‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hf i)

lemma disk_gap {ι : Type} (s : Finset ι) (f : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    1 - ‖∏ i ∈ s, f i‖^2 ≤ ∑ i ∈ s, (1 - ‖f i‖^2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,norm_mul,mul_pow]
    have hi' : 0 ≤ 1-‖f i‖^2 := by nlinarith [hf i,norm_nonneg (f i)]
    have hs : 0 ≤ 1-‖∏ j ∈ s, f j‖^2 := by
      nlinarith [disk_product s f hf, norm_nonneg (∏ j ∈ s, f j)]
    linarith [mul_nonneg hi' hs]

lemma disk_dev {ι : Type} (s : Finset ι) (f : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - 1‖ ≤ ∑ i ∈ s, ‖f i - 1‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,
      show f i * (∏ j ∈ s, f j) - 1 = f i - 1 + f i * ((∏ j ∈ s, f j) - 1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) (hf i)).trans ih)

lemma disk_dev_sq {ι : Type} (s : Finset ι) (f : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - 1‖^2 ≤ s.card * ∑ i ∈ s, ‖f i - 1‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (disk_dev s f hf) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖f i - 1‖)

lemma disk_gap_lower {ι : Type} (s : Finset ι) (f : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ∑ i ∈ s, (1 - ‖f i‖^2) ≤ s.card * (1 - ‖∏ i ∈ s, f i‖^2) := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => sub_le_sub_left ?_ _
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_prod]
  simpa using (prod_le_prod_of_subset_of_le_one (singleton_subset_iff.mpr hi)
    (f:=fun j => ‖f j‖) (fun _ _ => norm_nonneg _) (fun j _ _ => hf j))

def markDev (z : Ax m → ℂ) := ∑ j : Fin m, ‖z (some j)-1‖^2

def blur (b : ℝ) (z : Ax m → ℂ) := ∏ j : Fin m, coin b (z (some j))

lemma blur_bounds {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) (1/2)) (hm : m ≤ 2)
    {z : Ax m → ℂ} (hz : unitVec z) :
    ‖blur b z‖ ≤ 1 ∧ b * markDev z ≤ 4 * (1 - ‖blur b z‖^2) ∧
    1 - ‖blur b z‖^2 ≤ b * markDev z ∧ ‖blur b z - 1‖^2 ≤ b * markDev z := by
  have h0 := hb.1
  have h1 := hb.2
  let f := fun j => coin b (z (some j))
  have hf (j) : ‖f j‖ ≤ 1 := coin_norm ⟨h0, by linarith⟩ (hz _).le
  have hg : (∑ j, (1 - ‖f j‖^2)) = b*(1-b)*markDev z := by
    simp [f,coin_variance,hz _,markDev,mul_sum]
  have hd : (∑ j, ‖f j - 1‖^2) = b^2*markDev z := by
    simp only [f,coin_dist,markDev,mul_sum]
  have hm' : (m:ℝ) ≤ 2 := by exact_mod_cast hm
  have hp : ‖blur b z‖ ≤ 1 := disk_product univ f hf
  have hq : 0 ≤ 1 - ‖blur b z‖^2 := by nlinarith [norm_nonneg (blur b z)]
  have hu := disk_gap univ f hf
  have hl := disk_gap_lower univ f hf
  have he := disk_dev_sq univ f hf
  rw [hg] at hu
  rw [hg,card_univ,Fintype.card_fin] at hl
  rw [hd,card_univ,Fintype.card_fin] at he
  change 1 - ‖blur b z‖^2 ≤ _ at hu
  change _ ≤ (m:ℝ)*(1 - ‖blur b z‖^2) at hl
  change ‖blur b z - 1‖^2 ≤ _ at he
  have ht : 0 ≤ markDev z := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨hp, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hm' hq,
    mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg h0 ht)]
  · linarith [mul_nonneg (sq_nonneg b) ht]
  · linarith [mul_le_mul_of_nonneg_right hm' (mul_nonneg (sq_nonneg b) ht),
      mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg h0 ht)]

lemma sq_triangle (x y z : ℂ) : ‖x - z‖^2 ≤ 2 * ‖x-y‖^2 + 2 * ‖y-z‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub x y z) 2
  linarith [sq_nonneg (‖x-y‖-‖y-z‖)]

def energy (p b : ℝ) (z : Ax m → ℂ) :=
  p*(1-p)*‖z none-1‖^2 + p*b*markDev z

lemma variance_bounds {p b : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) (1/2)) (hm : m ≤ 2) {z : Ax m → ℂ} (hz : unitVec z) :
    energy p b z ≤ 12*(1 - ‖charLaw p b z‖^2) ∧
    1 - ‖charLaw p b z‖^2 ≤ 3 * energy p b z := by
  obtain ⟨_,hl,hu,hd⟩ := blur_bounds hb hm hz
  let w := z none * blur b z
  have he : 1-‖charLaw p b z‖^2 =
      p*(1-‖blur b z‖^2) + p*(1-p)*‖w-1‖^2 := by
    rw [char_eq_coin,coin_variance,markMode_zero,norm_mul,hz,one_mul]
    rfl
  have hdiff : ‖w - z none‖^2 ≤ b * markDev z := by
    rw [show w - z none = z none * (blur b z - 1) by dsimp [w]; ring,
      norm_mul,hz,one_mul]
    exact hd
  have hlow := sq_triangle (z none) w 1
  rw [norm_sub_rev (z none) w] at hlow
  have hhigh := sq_triangle w (z none) 1
  have hp' := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have hd' : 0 ≤ b * markDev z := le_trans (sq_nonneg _) hd
  rw [he,energy]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hp.1,
      mul_le_mul_of_nonneg_left hlow hp',mul_le_mul_of_nonneg_left hdiff hp',
      mul_nonneg (sq_nonneg p) hd',mul_nonneg hp' (sq_nonneg (‖w-1‖))]
  · linarith only [mul_le_mul_of_nonneg_left hu hp.1,
      mul_le_mul_of_nonneg_left hhigh hp',mul_le_mul_of_nonneg_left hdiff hp',
      mul_nonneg (sq_nonneg p) hd',mul_nonneg hp' (sq_nonneg (‖z none-1‖))]

lemma decay_bound {p b : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) (1/2)) (hm : m ≤ 2) {z : Ax m → ℂ} (hz : unitVec z) :
    ‖charLaw p b z‖ ≤ Real.exp (-(energy p b z) / 24) := by
  have h := (variance_bounds hp hb hm hz).1
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith [sq_nonneg (‖charLaw p b z‖-1)]

open scoped ComplexConjugate

def reflect (z : Ax m → ℂ) : Ax m → ℂ := fun j => conj (z j)

lemma unitVec.reflect {z : Ax m → ℂ} (hz : unitVec z) : unitVec (Sprinkle.reflect z) :=
  fun j => by simp [Sprinkle.reflect,hz j]

lemma unitVec.mul {z w : Ax m → ℂ} (hz : unitVec z) (hw : unitVec w) : unitVec (z*w) :=
  fun j => by simp [hz j,hw j]

lemma reflect_mul {z : Ax m → ℂ} (hz : unitVec z) :
    z * reflect z = 1 := by
  ext j : 1
  simp [reflect,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz j]

lemma field_reflect (p b : ℝ) (z : Ax m → ℂ) (s : Modes m) :
    field p b (reflect z) s = conj (field p b z s) := by
  simp [field,markMode,reflect,osc,stdev,coin,apply_ite (conj : ℂ → ℂ)]

lemma char_reflect (p b : ℝ) (z : Ax m → ℂ) :
    charLaw p b (reflect z) = conj (charLaw p b z) := by
  simp [charLaw_formula,reflect,coin]

lemma parseval {p b : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    {z : Ax m → ℂ} (hz : unitVec z) :
    ∑ s, ‖field p b z s‖^2 = 1 - ‖charLaw p b z‖^2 := by
  have h := spectral hp hb z (reflect z)
  have hone : charLaw p b (1 : Ax m → ℂ) = 1 := by simp [charLaw_formula,coin]
  simp only [reflect_mul hz,hone,field_reflect,char_reflect,
    Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_one]
  exact eq_sub_of_add_eq' h.symm

lemma covariance_sq {p b : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    {z w : Ax m → ℂ} (hz : unitVec z) (hw : unitVec w) :
    ‖charLaw p b (z*w) - charLaw p b z * charLaw p b w‖^2 ≤
      (1 - ‖charLaw p b z‖^2) * (1 - ‖charLaw p b w‖^2) := by
  rw [spectral hp hb,add_sub_cancel_left,← parseval hp hb hz,← parseval hp hb hw]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ (fun s => ‖field p b z s‖) (fun s => ‖field p b w s‖)

def sizeSq {ι : Type} [Fintype ι] (v : ι → ℂ) := ∑ i, ‖v i‖^2
def pairing {ι : Type} [Fintype ι] (v w : ι → ℂ) := ∑ i, v i * conj (w i)

section
variable {ι : Type} [Fintype ι]

lemma sizeSq_pos (v : ι → ℂ) : 0 ≤ sizeSq v := sum_nonneg fun _ _ => sq_nonneg _

lemma pairing_sq (v w : ι → ℂ) : ‖pairing v w‖^2 ≤ sizeSq v * sizeSq w := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  exact sum_mul_sq_le_sq_mul_sq _ (fun s => ‖v s‖) (fun s => ‖w s‖)

lemma sizeSq_sub (v w : ι → ℂ) :
    sizeSq (v-w) = sizeSq v + sizeSq w - 2 * (pairing v w).re := by
  simp only [sizeSq, Pi.sub_apply, Complex.sq_norm, Complex.normSq_sub,
    sum_sub_distrib,sum_add_distrib, ← mul_sum, pairing, Complex.re_sum]

lemma pairing_sub (v w : ι → ℂ) :
    pairing v (v-w) = ↑(sizeSq v) - pairing v w := by
  simp only [pairing,Pi.sub_apply,map_sub,mul_sub,sum_sub_distrib,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,sizeSq,Complex.ofReal_sum]

lemma wedge (v w : ι → ℂ) :
    sizeSq v * sizeSq w - ‖pairing v w‖^2 =
    sizeSq v * sizeSq (v-w) - ‖pairing v (v-w)‖^2 := by
  rw [sizeSq_sub,pairing_sub, Complex.sq_norm (↑(sizeSq v) - _),
    Complex.normSq_sub,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re]
  ring

lemma chord_eq (v w : ι → ℂ) :
    (1+sizeSq v)*(1+sizeSq w) - ‖1+pairing v w‖^2 =
    sizeSq (v-w) + (sizeSq v*sizeSq w - ‖pairing v w‖^2) := by
  rw [sizeSq_sub,Complex.sq_norm (1+_),Complex.normSq_add,Complex.normSq_one,
    one_mul,Complex.conj_re,Complex.normSq_eq_norm_sq]
  ring

lemma chord_bounds (v w : ι → ℂ) :
    sizeSq (v-w) ≤ (1+sizeSq v)*(1+sizeSq w) - ‖1+pairing v w‖^2 ∧
    (1+sizeSq v)*(1+sizeSq w) - ‖1+pairing v w‖^2 ≤
      (1+sizeSq v)*sizeSq (v-w) := by
  rw [chord_eq]
  constructor
  · linarith [pairing_sq v w]
  · rw [wedge]
    linarith [sq_nonneg ‖pairing v (v-w)‖]

end

def contrast (p b : ℝ) (z : Ax m → ℂ) (s : Modes m) := field p b z s / charLaw p b z

lemma contrast_size {p b : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    {z : Ax m → ℂ} (hz : unitVec z) (hz' : charLaw p b z ≠ 0) :
    ‖charLaw p b z‖^2 * (1+sizeSq (contrast p b z)) = 1 := by
  simp only [sizeSq, contrast,norm_div,div_pow,← sum_div,parseval hp hb hz]
  have h := norm_ne_zero_iff.mpr hz'
  field_simp
  ring

lemma contrast_pair {p b : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    {z w : Ax m → ℂ} (hz' : charLaw p b z ≠ 0) (hw' : charLaw p b w ≠ 0) :
    charLaw p b (z*reflect w) = (charLaw p b z * conj (charLaw p b w)) *
       (1 + pairing (contrast p b z) (contrast p b w)) := by
  rw [spectral hp hb, char_reflect, mul_add, mul_one, pairing, mul_sum]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [field_reflect,contrast,contrast,map_div₀]
  have h := (map_ne_zero_iff (conj : ℂ →+* ℂ) (RingHom.injective _)).mpr hw'
  field_simp

lemma phase_metric {p b : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    {z w : Ax m → ℂ} (hz : unitVec z) (hw : unitVec w)
    (hz' : charLaw p b z ≠ 0) (hw' : charLaw p b w ≠ 0) :
    let d := sizeSq (contrast p b z - contrast p b w)
    ‖charLaw p b z‖^2 * ‖charLaw p b w‖^2 * d ≤ 1 - ‖charLaw p b (z*reflect w)‖^2 ∧
    1 - ‖charLaw p b (z*reflect w)‖^2 ≤ d := by
  have a := contrast_size hp hb hz hz'
  have b' := contrast_size hp hb hw hw'
  have hw1 : ‖charLaw p b w‖^2 ≤ 1 := by
    linarith [mul_nonneg (sq_nonneg ‖charLaw p b w‖) (sizeSq_pos (contrast p b w))]
  dsimp only
  rw [contrast_pair hp hb hz' hw',norm_mul,norm_mul,Complex.norm_conj,mul_pow,mul_pow]
  obtain ⟨hl,hu⟩ := chord_bounds (contrast p b z) (contrast p b w)
  have nn := mul_nonneg (sq_nonneg ‖charLaw p b z‖) (sq_nonneg ‖charLaw p b w‖)
  have prod := congrArg₂ (· * ·) a b'
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl nn, prod]
  · have aux := congrArg (· * (‖charLaw p b w‖^2 *
        sizeSq (contrast p b z - contrast p b w))) a
    linarith only [mul_le_mul_of_nonneg_left hu nn, prod, aux,
      mul_le_mul_of_nonneg_right hw1 (sizeSq_pos (contrast p b z - contrast p b w))]

def rate (p b : ℝ) (j : Ax m) : ℝ := if j = none then p*(1-p) else p*b
def radiusSq (p b : ℝ) (z w : Ax m → ℂ) := ∑ j, rate p b j * ‖z j-w j‖^2

lemma rate_nn {p b : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b) (j : Ax m) :
    0 ≤ rate p b j := by
  unfold rate
  split
  · exact mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  · exact mul_nonneg hp.1 hb

lemma energy_eq (p b : ℝ) (z : Ax m → ℂ) : energy p b z = radiusSq p b z 1 := by
  simp [energy,radiusSq,Fintype.sum_option,rate,markDev,mul_sum]

lemma radius_mul (p b : ℝ) (z : Ax m → ℂ) {w : Ax m → ℂ} (hw : unitVec w) :
    energy p b (z * reflect w) = radiusSq p b z w := by
  rw [energy_eq]
  refine sum_congr rfl fun j _ => ?_
  have h : w j * conj (w j) = 1 := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq,hw j]
  simp only [Pi.mul_apply, Pi.one_apply, reflect,
    show z j * conj (w j) - 1 = (z j - w j) * conj (w j) by rw [sub_mul,h],
    norm_mul,Complex.norm_conj,hw j,mul_one]

lemma radius_symm (p b : ℝ) (z w : Ax m → ℂ) :
    radiusSq p b z w = radiusSq p b w z := by
  unfold radiusSq
  exact sum_congr rfl fun j _ => by rw [norm_sub_rev]

lemma radius_triangle {p b : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b)
    (z w u : Ax m → ℂ) :
    radiusSq p b z u ≤ 2 * radiusSq p b z w + 2 * radiusSq p b w u := by
  unfold radiusSq
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (sq_triangle (z j) (w j) (u j)) (rate_nn hp hb j)]

def side (z : ℂ) : ℂ := if 0 ≤ z.re then 1 else -1

def pole (z : Ax m → ℂ) : Ax m → ℂ := fun j => side (z j)

lemma pole_unit (z : Ax m → ℂ) : unitVec (pole z) := by
  intro j
  unfold pole side
  split <;> simp

lemma side_min (z : ℂ) : ‖z - side z‖^2 ≤ ‖z - 1‖^2 ∧
    ‖z - side z‖^2 ≤ ‖z - (-1)‖^2 := by
  simp only [side]
  split <;> simp [Complex.sq_norm,Complex.normSq_apply] <;> nlinarith

lemma side_sq (z : ℂ) : ‖z-side z‖^2 ≤ ‖z*z-1‖^2 := by
  have h : 1 ≤ ‖z + side z‖^2 := by
    unfold side
    split <;> simp [Complex.sq_norm, Complex.normSq_apply] <;> nlinarith [sq_nonneg z.im]
  have hs : side z*side z = 1 := by unfold side; split <;> simp
  rw [show z*z-1 = (z-side z)*(z+side z) by rw [mul_comm (z-side z),← mul_self_sub_mul_self,hs],norm_mul,mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) h

lemma radius_pole {p b : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b) (z : Ax m → ℂ) :
    radiusSq p b z (pole z) ≤ energy p b z ∧
    radiusSq p b z (pole z) ≤ energy p b (z*z) := by
  rw [energy_eq,energy_eq]
  exact ⟨sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (side_min (z j)).1 (rate_nn hp hb j),
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (side_sq (z j)) (rate_nn hp hb j)⟩

lemma energy_pole {p b : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b) (z : Ax m → ℂ) :
    energy p b (pole z) ≤ 4 * energy p b z := by
  have h := radius_triangle hp hb (pole z) z 1
  rw [radius_symm p b (pole z) z, ← energy_eq, ← energy_eq] at h
  linarith [(radius_pole hp hb z).1]

lemma metric_bounds {p b : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) (1/2)) (hm : m ≤ 2)
    {z w : Ax m → ℂ} (hz : unitVec z) (hw : unitVec w)
    (hz' : energy p b z ≤ 1/6) (hw' : energy p b w ≤ 1/6) :
    radiusSq p b z w ≤ 12 * sizeSq (contrast p b z - contrast p b w) ∧
    sizeSq (contrast p b z - contrast p b w) ≤ 12 * radiusSq p b z w := by
  have hh {v : Ax m → ℂ} (hv : unitVec v) (he : energy p b v ≤ 1/6) :
      1/2 ≤ ‖charLaw p b v‖^2 ∧ charLaw p b v ≠ 0 := by
    have h : 1/2 ≤ ‖charLaw p b v‖^2 := by linarith [(variance_bounds hp hb hm hv).2]
    refine ⟨h,fun h0 => ?_⟩
    rw [h0,norm_zero] at h
    norm_num at h
  obtain ⟨h1,h2⟩ := hh hz hz'
  obtain ⟨h3,h4⟩ := hh hw hw'
  obtain ⟨hl,hu⟩ := phase_metric hp ⟨hb.1,by linarith [hb.2]⟩ hz hw h2 h4
  have hv := variance_bounds hp hb hm (hz.mul hw.reflect)
  rw [radius_mul p b z hw] at hv
  constructor
  · linarith only [hu,hv.1]
  · have ht := mul_le_mul h1 h3 (by norm_num) (sq_nonneg _)
    linarith only [hl,hv.2,mul_le_mul_of_nonneg_right ht
      (sizeSq_pos (contrast p b z - contrast p b w))]

lemma vector_triangle {ι : Type} [Fintype ι] (x y z : ι → ℂ) :
    sizeSq (x-z) ≤ 2 * sizeSq (x-y) + 2 * sizeSq (y-z) := by
  unfold sizeSq
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sq_triangle (x i) (y i) (z i)

def embed {ι : Type} (g : ι → ℝ) : ι → ℂ := fun j => g j

lemma pole_gap {p b : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) (1/2)) (hm : m ≤ 2)
    {z : Ax m → ℂ} (hz : unitVec z) (hz' : energy p b z ≤ 1/24) (g : Modes m → ℝ) :
    radiusSq p b z (pole z) + sizeSq (contrast p b (pole z) - embed g) ≤
      1202 * sizeSq (contrast p b z - embed g) := by
  have h0 : energy p b z ≤ 1/6 := by linarith
  have h1 : energy p b (reflect z) ≤ 1/6 := by
    have h (j) : ‖reflect z j - 1‖ = ‖z j - 1‖ := by
      simpa [reflect] using Complex.norm_conj (z j - 1)
    simpa only [energy,markDev,h] using h0
  have h2 : energy p b (pole z) ≤ 1/6 := by linarith [energy_pole hp hb.1 z]
  have ht := (metric_bounds hp hb hm hz hz.reflect h0 h1).1
  rw [← radius_mul p b z hz.reflect,
    show reflect (reflect z) = z by ext j : 1; simp [reflect]] at ht
  have hu := vector_triangle (contrast p b z) (embed g) (contrast p b (reflect z))
  have he : sizeSq (embed g - contrast p b (reflect z)) = sizeSq (contrast p b z - embed g) := by
    refine sum_congr rfl fun j _ => ?_
    rw [Pi.sub_apply, Pi.sub_apply,norm_sub_rev (embed g j)]
    congr 1
    simpa [embed,contrast,field_reflect,char_reflect] using
      Complex.norm_conj (contrast p b z j - embed g j)
  rw [he] at hu
  have hpole := (metric_bounds hp hb hm (pole_unit z) hz h2 h0).2
  rw [radius_symm p b (pole z) z] at hpole
  linarith only [hpole,ht,hu,(radius_pole hp hb.1 z).2,
    vector_triangle (contrast p b (pole z)) (contrast p b z) (embed g)]

section
variable {N : ℕ}

lemma geom_mean (hN : 0 < N) (q : ℝ) :
    (∑ x : Node N, (∑ k ∈ range N, ((q:ℂ)*phase x)^k).re / (2*(N:ℝ))) = 1 := by
  have h (k : ℕ) (hk : k ∈ range N) :
      (∑ x : Node N, ((q:ℂ)*phase x)^k / ↑(2*(N:ℝ))) = if k = 0 then 1 else 0 := by
    have ht := congrArg (fun z : ℂ => (q:ℂ)^k * z) (phase_ortho hN (mem_range.mp hk))
    rw [mul_sum] at ht
    have hi : (q:ℂ)^k * (if k = 0 then (1:ℂ) else 0) = if k = 0 then 1 else 0 := by
      split
      · subst k; simp
      · simp
    rw [hi] at ht
    refine Eq.trans (sum_congr rfl fun x _ => ?_) ht
    simp [tilt, mul_pow, div_eq_mul_inv]
    ring
  simp only [← Complex.div_ofReal_re, ← Complex.re_sum, sum_div]
  rw [sum_comm, sum_congr rfl h]
  simp [hN]

lemma phase_pow_im (x : Node N) : (phase x ^ N).im = 0 := by
  have hN : N ≠ 0 := Nat.ne_of_gt <| (Nat.zero_le _).trans_lt x.2.isLt
  have hu : IsPrimitiveRoot (unity N) N := Complex.isPrimitiveRoot_exp N hN
  rw [phase,mul_pow,pow_right_comm,hu.pow_eq_one]
  split
  · rw [show (-1:ℂ) = ↑(-1:ℝ) by simp,← Complex.ofReal_pow,one_pow,mul_one,Complex.ofReal_im]
  · simp

lemma geom_pos (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) (hqN : q^N ≤ 1/2) (x : Node N) :
    (1-q) / ((1-q)^2+q*‖phase x - 1‖^2) ≤
      2*(∑ k ∈ range N, ((q:ℂ)*phase x)^k).re := by
  let z := (q:ℂ) * phase x
  have hn : ‖z‖ = q := by simp [z,phase_norm,hq]
  have hne : 1-z ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he, norm_one] at hn
    linarith
  have hr : 1-q ≤ (1-z).re := by
    simp only [Complex.sub_re,Complex.one_re]
    linarith [Complex.re_le_norm z]
  have hi : (z^N).im = 0 := by simp [z,mul_pow, ← Complex.ofReal_pow,phase_pow_im]
  have hb : (z^N).re ≤ 1/2 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_pow,hn]
    exact hqN
  have hden : (1-q)^2+q*‖phase x - 1‖^2 = Complex.normSq (1-z) := by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_sub,Complex.normSq_one,
      Complex.normSq_eq_norm_sq (phase x),phase_norm,Complex.normSq_eq_norm_sq,hn]
    simp [z]
    ring
  have hs : (∑ k ∈ range N, z^k) = (1-z^N)*(1-z)⁻¹ := by
    rw [← geom_sum_mul_neg z N, mul_assoc,mul_inv_cancel₀ hne,mul_one]
  change _ ≤ 2*(∑ k ∈ range N, z^k).re
  rw [hden, hs, Complex.mul_re, Complex.sub_im, hi, Complex.one_im,sub_self,
    zero_mul,sub_zero,Complex.inv_re, Complex.sub_re, Complex.one_re,← mul_div_assoc,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith) (Complex.normSq_nonneg _)

end

section
variable {N : ℕ}

lemma geom_cutoff {t : ℝ} (ht : 0 < t) (htN : t ≤ N) :
    (t/(1+t))^N ≤ 1/2 := by
  rw [show t/(1+t) = (1+1/t)⁻¹ by field_simp; ring,inv_pow,one_div (2:ℝ)]
  apply (inv_le_inv₀ (by positivity) (by norm_num)).mpr
  calc
    (2:ℝ) ≤ 1 + N * (1/t) := by field_simp; linarith
    _ ≤ _ := one_add_mul_le_pow (by linarith [show 0 < 1/t by positivity]) _

lemma geom_dom {t a : ℝ} (ht : 0 < t) (htN : t ≤ N) (ha : t*(1+t) ≤ a)
    (x : Node N) :
    (1+t) * Real.exp (-(a * ‖phase x - 1‖^2)) ≤
      2*(∑ k ∈ range N, ((↑(t/(1+t)):ℂ)*phase x)^k).re := by
  have hq : 0 < t/(1+t) := by positivity
  have hq' : t/(1+t) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine le_trans ?_ (geom_pos _ hq.le hq' (geom_cutoff ht htN) x)
  have h0 : 0 < (1-t/(1+t))^2 + t/(1+t)*‖phase x - 1‖^2 := by
    have : 0 < 1-t/(1+t) := by linarith
    positivity
  have h1 : 1 - t/(1+t) = 1/(1+t) := by field_simp; ring
  rw [Real.exp_neg, ← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) h0,h1]
  have h2 := Real.add_one_le_exp (a * ‖phase x - 1‖^2)
  rw [mul_comm a] at h2
  field_simp
  linarith only [h2, mul_le_mul_of_nonneg_right ha (sq_nonneg ‖phase x-1‖)]


theorem grid_1d {c L : ℝ} (hc : c ∈ Set.Ioc (0:ℝ) 1)
    (hl : 1/2 ≤ L) (hn : L ≤ N) :
    c * Real.sqrt L * (∑ x : Node N, Real.exp (-(c * L * ‖phase x - 1‖^2)) /
      (2*(N:ℝ))) ≤ 8 := by
  obtain ⟨hc,hc'⟩ := hc
  have h0 : 0 < L := by linarith
  have hN : 0 < N := by exact_mod_cast (show (0:ℝ) < N by linarith)
  have hs : 0 < Real.sqrt L := by positivity
  have hs2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt h0.le
  have hs' : Real.sqrt L ≤ 2*L := by nlinarith [sq_nonneg (Real.sqrt L - 1)]
  let t := c * Real.sqrt L / 4
  have ht : 0 < t := by unfold t; positivity
  have htN : t ≤ N := by unfold t; nlinarith
  have ha : t*(1+t) ≤ c*L := by
    unfold t
    have hh := mul_le_mul_of_nonneg_right hc' (mul_nonneg hc.le h0.le)
    linarith only [hh,congrArg (fun x => c^2*x) hs2,
      mul_le_mul_of_nonneg_left hs' hc.le, mul_pos hc h0]
  let q := t/(1+t)
  rw [show (8:ℝ) = 8*(∑ x : Node N, (∑ k ∈ range N, ((q:ℂ)*phase x)^k).re /
      (2*(N:ℝ))) by rw [geom_mean hN,mul_one],mul_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : c * Real.sqrt L = 4*t := by unfold t; ring
  change _ ≤ 8 * (∑ k ∈ range N, ((↑(t/(1+t)):ℂ)*phase x)^k).re
  rw [he]
  linarith only [geom_dom ht htN ha x, Real.exp_pos (-(c*L*‖phase x - 1‖^2))]

end

section
open Stirling

def spread (M a : ℕ) : ℝ := (a:ℝ) * ↑(M-a) / M

lemma spread_pos {M a : ℕ} (ha : 0 < a) (haM : a < M) : 0 < spread M a := by
  have : 0 < M-a := by omega
  have : 0 < M := by omega
  unfold spread
  positivity

lemma spread_bounds {M a : ℕ} (ha : 0 < a) (haM : a < M) :
    1/2 ≤ spread M a ∧ spread M a ≤ a := by
  have h : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (1:ℝ) ≤ ↑(M-a) := by exact_mod_cast (by omega : 1 ≤ M-a)
  rw [Nat.cast_sub haM.le] at h2
  rw [spread,Nat.cast_sub haM.le]
  constructor
  · apply (le_div_iff₀ h).mpr
    nlinarith
  · apply (div_le_iff₀ h).mpr
    nlinarith

lemma spread_eq {M a : ℕ} (h : a ≤ M) (hn : 0 < M) :
    spread M a = M * ((a:ℝ) / M * (1 - (a:ℝ) / M)) := by
  rw [spread,Nat.cast_sub h]
  field_simp

lemma central_stirling {M a : ℕ} (ha : 0 < a) (haM : a < M) :
    central M a * Real.sqrt (spread M a) * (Real.sqrt 2 *
      stirlingSeq a * stirlingSeq (M-a)) = stirlingSeq M := by
  have hm : 0 < M := by omega
  have hb : 0 < M-a := by omega
  have hf : (M.choose a : ℝ) * a.factorial * (M-a).factorial = M.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial haM.le
  have hs : Real.sqrt (spread M a) * Real.sqrt 2 * Real.sqrt (2*M) =
      Real.sqrt (2*a) * Real.sqrt (2*↑(M-a)) := by
    rw [← Real.sqrt_mul (spread_pos ha haM).le, ← Real.sqrt_mul (by
      have := spread_pos ha haM; positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    unfold spread
    field_simp
  have he : 1 - (a:ℝ)/M = (↑(M-a):ℝ)/M := by
    rw [Nat.cast_sub haM.le]
    field_simp
  have hpow (x : ℝ) : x ^ M = x^a * x^(M-a) := by rw [← pow_add,Nat.add_sub_of_le haM.le]
  rw [central,he,stirlingSeq,stirlingSeq,stirlingSeq]
  simp only [div_pow,hpow (M:ℝ),hpow (Real.exp 1)]
  field_simp
  rw [← hf]
  linear_combination ((M.choose a:ℝ) * a.factorial * (M-a).factorial) * hs

lemma stirling_le_three {a : ℕ} (ha : 0 < a) : stirlingSeq a ≤ 3 := by
  cases a with
  | zero => omega
  | succ k =>
    apply (show stirlingSeq (k+1) ≤ stirlingSeq 1 from stirlingSeq'_antitone (Nat.zero_le k)).trans
    rw [stirlingSeq_one,div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_one_lt_d9, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
      Real.sqrt_nonneg 2]

lemma central_pos {M a : ℕ} (ha : 0 < a) (haM : a < M) : 0 < central M a := by
  have hm : 0 < M := by omega
  have hf : 0 < M.choose a := Nat.choose_pos haM.le
  have hg : 0 < 1-(a:ℝ)/M := sub_pos.mpr ((div_lt_one (by positivity)).mpr
    (by exact_mod_cast haM))
  unfold central
  positivity

lemma central_lower {M a : ℕ} (ha : 0 < a) (haM : a < M) :
    1 ≤ 18 * (central M a * Real.sqrt (spread M a)) := by
  have hm : M ≠ 0 := by omega
  have hb : 0 < M-a := by omega
  have hl : 1 ≤ stirlingSeq M := by
    refine le_trans ?_ (sqrt_pi_le_stirlingSeq hm)
    nlinarith [Real.pi_gt_three,Real.sq_sqrt Real.pi_pos.le,Real.sqrt_nonneg Real.pi]
  have hr : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hp {k : ℕ} (hk : 0 < k) : 0 ≤ stirlingSeq k := by unfold stirlingSeq; positivity
  have hx := mul_le_mul (mul_le_mul hr (stirling_le_three ha) (hp ha) (by norm_num))
    (stirling_le_three hb) (hp hb) (by norm_num)
  refine le_trans hl ?_
  rw [← central_stirling ha haM, mul_comm (18:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hx])
    (mul_nonneg (central_pos ha haM).le (Real.sqrt_nonneg _))

end

section
variable {N M a D h : ℕ}

lemma mass_1d {c L : ℝ} (hc : c ∈ Set.Ioc (0:ℝ) 1) (ha : 0 < a) (haM : a < M)
    (hl : spread M a ≤ L) (hn : L ≤ N) :
    (∑ x : Node N, Real.exp (-(c * L * ‖phase x - 1‖^2)) /
      (2*(N:ℝ))) ≤ (144/c) * central M a := by
  have hx := grid_1d hc ((spread_bounds ha haM).1.trans hl) hn
  have hp := central_pos ha haM
  have h0 := hc.1
  have hL := (spread_pos ha haM).trans_le hl
  have hh := central_lower ha haM
  have hg : 1 ≤ 18 * (central M a * Real.sqrt L) :=
    hh.trans (by gcongr)
  apply le_of_mul_le_mul_left _ (show 0 < c * Real.sqrt L by positivity)
  apply hx.trans
  field_simp
  linarith only [hg]

def siteMass (m M D h : ℕ) := central M D * (central D h)^m
def axisMass (M D h : ℕ) (j : Ax m) := if j = none then central M D else central D h

lemma mark_rate (M : ℕ) (hD : 0 < D) (hM : 0 < M) (h : ℕ) :
    (M:ℝ) * ((D/(M:ℝ)) * (h/(D:ℝ))) = h := by field_simp

lemma mass_axis {c : ℝ} (hc : c ∈ Set.Ioc (0:ℝ) 1) (hh : 0 < h)
    (hD : h < D) (hM : D < M) (hN : M ≤ N) (j : Ax m) :
    (∑ x : Node N, Real.exp (-(c * (M * rate (D/(M:ℝ)) (h/(D:ℝ)) j) *
      ‖phase x-1‖^2)) / (2*(N:ℝ))) ≤ (144/c) * axisMass M D h j := by
  have hd : 0 < D := by omega
  have hm : 0 < M := by omega
  cases j with
  | none =>
    simp only [axisMass,rate,if_true,← spread_eq hM.le hm]
    exact mass_1d hc hd hM le_rfl ((spread_bounds hd hM).2.trans
      (by exact_mod_cast (show D ≤ N by omega)))
  | some j =>
    simp only [axisMass,rate,reduceCtorEq,if_false,mark_rate M hd hm]
    exact mass_1d hc hh hD (spread_bounds hh hD).2 (by exact_mod_cast (show h ≤ N by omega))

end

section
variable {N M D h : ℕ}

lemma tilt_norm (D : ℕ) (x : Node N) : ‖tilt D x‖ = 1 / (2*(N:ℝ)) := by
  rw [tilt,norm_div,norm_inv,norm_pow,phase_norm,one_pow,inv_one,norm_mul]
  simp

lemma weight_norm (D h : ℕ) (x : Grid m N) :
    ‖weight D h x‖ = (1 / (2*(N:ℝ)))^(m+1) := by
  simp [weight,norm_prod,tilt_norm,Ax,pow_succ']

lemma siteMass_pos (m : ℕ) (hh : 0 < h) (hD : h < D) (hM : D < M) :
    0 < siteMass m M D h :=
  mul_pos (central_pos (hh.trans hD) hM) (pow_pos (central_pos hh hD) _)

def stress (M D h : ℕ) (z : Ax m → ℂ) := (M:ℝ) * energy (D/(M:ℝ)) (h/(D:ℝ)) z

lemma envelope_prod (M D h : ℕ) (c : ℝ) (x : Grid m N) :
    ‖weight D h x‖ * Real.exp (-c * stress M D h (cube x)) =
      ∏ j, Real.exp (-(c * (M * rate (D/(M:ℝ)) (h/(D:ℝ)) j) * ‖phase (x j)-1‖^2)) /
         (2*(N:ℝ)) := by
  rw [weight,norm_prod,stress,energy_eq,radiusSq,mul_sum,mul_sum,Real.exp_sum,
    ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [tilt_norm,Pi.one_apply,cube]
  simp only [div_eq_mul_inv,one_mul]
  rw [mul_comm _ (Real.exp _)]
  congr 2
  ring

lemma envelope (m : ℕ) {c : ℝ} (hc : c ∈ Set.Ioc (0:ℝ) 1) (hh : 0 < h)
    (hD : h < D) (hM : D < M) (hN : M ≤ N) :
    (∑ x : Grid m N, ‖weight D h x‖ * Real.exp (-c * stress M D h (cube x))) ≤
       (144/c)^(m+1) * siteMass m M D h := by
  simp_rw [envelope_prod]
  rw [← Fintype.prod_sum (fun (j : Ax m) (x : Node N) =>
    Real.exp (-(c * (M * rate (D/(M:ℝ)) (h/(D:ℝ)) j) * ‖phase x-1‖^2)) / (2*(N:ℝ)))]
  refine le_trans (prod_le_prod (fun _ _ => sum_nonneg fun _ _ => by positivity)
    (fun j _ => mass_axis hc hh hD hM hN j)) ?_
  rw [prod_mul_distrib,prod_const,card_univ, Fintype.card_option, Fintype.card_fin,
    Fintype.prod_option]
  simp [axisMass,siteMass]

end

section
variable {N M D h R : ℕ}

lemma freq_range (hh : 0 < h) (hD : h+h ≤ D) (hM : D < M) :
    D/(M:ℝ) ∈ Set.Icc (0:ℝ) 1 ∧ h/(D:ℝ) ∈ Set.Icc (0:ℝ) (1/2) := by
  have hd : 0 < D := by omega
  have hm : 0 < M := by omega
  refine ⟨⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hM.le)⟩,
    by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith [show (h:ℝ)+h ≤ D by exact_mod_cast hD]

lemma energy_nn {p b : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b)
    (z : Ax m → ℂ) : 0 ≤ energy p b z := by
  rw [energy_eq]
  exact sum_nonneg fun j _ => mul_nonneg (rate_nn hp hb j) (sq_nonneg _)

lemma decay_pow (hm : m ≤ 2) (hh : 0 < h) (hD : h+h ≤ D) (hM : D < M)
    (hr : M ≤ 2*R) {z : Ax m → ℂ} (hz : unitVec z) :
    ‖charLaw (D/(M:ℝ)) (h/(D:ℝ)) z‖^R * Real.exp (stress M D h z / 96) ≤
    Real.exp (-(1/96) * stress M D h z) := by
  obtain ⟨hp,hb⟩ := freq_range hh hD hM
  have h0 := energy_nn hp hb.1 z
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (decay_bound hp hb hm hz) R)
    (Real.exp_pos _).le) ?_
  rw [← Real.exp_nsmul,nsmul_eq_mul,← Real.exp_add,Real.exp_le_exp,stress]
  linarith only [mul_le_mul_of_nonneg_right (show (M:ℝ) ≤ 2*R by exact_mod_cast hr) h0]

def starNorm (R D h M : ℕ) (x : Grid m N) :=
  ‖weight D h x‖ * ‖charLaw (D/(M:ℝ)) (h/(D:ℝ)) (cube x)‖^R

lemma exp_tail (hm : m ≤ 2) (hh : 0 < h) (hD : h+h ≤ D) (hM : D < M)
    (hr : M ≤ 2*R) (hN : M ≤ N) :
    (∑ x : Grid m N, starNorm R D h M x * Real.exp (stress M D h (cube x) / 96)) ≤
      (13824:ℝ)^(m+1) * siteMass m M D h := by
  have he := envelope m (c:=1/96) (by norm_num) hh (show h < D by omega) hM hN
  rw [show (144:ℝ)/(1/96) = 13824 by norm_num] at he
  refine le_trans (sum_le_sum fun x _ => ?_) he
  rw [starNorm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (decay_pow hm hh hD hM hr (cube_unit x)) (norm_nonneg _)

end

section
variable {ι : Type} [Fintype ι]

lemma unit_dist {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z*w-1‖^2 = 2 - 2*z.re*w.re + 2*z.im*w.im := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_mul,Complex.normSq_one,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,hz,hw,map_one,
    mul_one,Complex.mul_re]
  ring

lemma distances (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    (∑ i, ∑ j, ‖z i*z j-1‖^2) =
    2 * (Fintype.card ι:ℝ)^2 - 2 * (∑ i, (z i).re)^2 + 2 * (∑ i, (z i).im)^2 := by
  simp_rw [fun i j => unit_dist (hz i) (hz j)]
  simp only [sum_add_distrib,sum_sub_distrib, sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum, ← sum_mul]
  ring

lemma sign_distances (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    (Fintype.card ι:ℝ) * (∑ i, ‖z i - side (∑ j, z j)‖^2) ≤
      ∑ i, ∑ j, ‖z i*z j-1‖^2 := by
  have hr : |∑ i, (z i).re| ≤ (Fintype.card ι:ℝ) := by
    rw [← Complex.re_sum]
    refine le_trans (Complex.abs_re_le_norm _) ((norm_sum_le _ _).trans ?_)
    simp [hz]
  have hd (i) : ‖z i - 1‖^2 = 2 - 2*(z i).re := by
    simpa using unit_dist (hz i) (norm_one (α:=ℂ))
  have he (i) : ‖z i - (-1)‖^2 = 2 + 2*(z i).re := by
    rw [Complex.sq_norm,Complex.normSq_sub, Complex.normSq_eq_norm_sq,hz]
    simp; ring
  rw [distances z hz]
  simp only [side,Complex.re_sum]
  split
  · rename_i h
    rw [abs_of_nonneg h] at hr
    simp only [hd,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    nlinarith [sq_nonneg (∑ i, (z i).im)]
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h)] at hr
    simp only [he,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    nlinarith [sq_nonneg (∑ i, (z i).im)]

end

lemma diag_dist {z : ℂ} (hz : ‖z‖ = 1) (w : ℂ) :
    ‖z*z-1‖^2 ≤ 4*‖z-side w‖^2 := by
  have hs : side w*side w = 1 := by unfold side; split <;> simp
  have hq : ‖side w‖ = 1 := by unfold side; split <;> simp
  have ht : ‖z+side w‖ ≤ 2 := by linarith [norm_add_le z (side w)]
  rw [show z*z-1 = (z+side w)*(z-side w) by rw [← mul_self_sub_mul_self,hs],
    norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (z + side w)]) (sq_nonneg _)

lemma edges_double {A : Type*} [AddCommMonoid A] (f : Fin n → Fin n → A)
    (hs : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = ∑ i, f i i + ∑ e : Edge n, (f e.val.1 e.val.2 + f e.val.1 e.val.2) := by
  have he : ∑ e : Edge n, (f e.val.1 e.val.2 + f e.val.1 e.val.2) =
      ∑ i, ∑ j, if i=j then 0 else f i j := by
    rw [← oriented]
    exact sum_congr rfl fun e _ => by rw [hs e.val.2 e.val.1]
  rw [he,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => lhs; rw [← Fintype.sum_ite_eq i (fun j => f i j)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split <;> simp

lemma global_axis (hn : 8 ≤ n) (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    (n:ℝ) * (∑ i, ‖z i - side (∑ j, z j)‖^2) ≤
      4 * ∑ e : Edge n, ‖z e.val.1 * z e.val.2-1‖^2 := by
  have ht := sign_distances z hz
  rw [Fintype.card_fin, edges_double (fun i j => ‖z i*z j-1‖^2)
    (by intro i j; rw [mul_comm]),sum_add_distrib] at ht
  have hd := sum_le_sum (s:=univ) (fun i _ => diag_dist (hz i) (∑ j, z j))
  rw [← mul_sum] at hd
  have hq : 0 ≤ ∑ i, ‖z i - side (∑ j, z j)‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [ht,hd,mul_le_mul_of_nonneg_right (show (8:ℝ) ≤ n by exact_mod_cast hn) hq]

def bestSign (z : Fin n → Ax m → ℂ) : Ax m → ℂ := fun j => side (∑ v, z v j)

lemma global_energy {p b : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b)
    (hn : 8 ≤ n) (z : Fin n → Ax m → ℂ) (hz : ∀ i, unitVec (z i)) :
    (n:ℝ) * (∑ i, radiusSq p b (z i) (bestSign z)) ≤
      4 * ∑ e : Edge n, energy p b (z e.val.1*z e.val.2) := by
  simp only [energy_eq,radiusSq,Pi.one_apply,Pi.mul_apply,bestSign]
  rw [sum_comm, sum_comm (s:= (univ : Finset (Edge n))),mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sum, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (global_axis hn (fun i => z i j) (fun i => hz i j))
    (rate_nn hp hb j)]

lemma global_decay {p b : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) (1/2))
    (hn : 8 ≤ n) (hm : m ≤ 2) (z : Fin n → Ax m → ℂ) (hz : ∀ i, unitVec (z i)) :
    ‖∏ e : Edge n, charLaw p b (z e.val.1*z e.val.2)‖ ≤
      Real.exp (-(n * ∑ i, radiusSq p b (z i) (bestSign z))/96) := by
  rw [norm_prod]
  refine le_trans (prod_le_prod (fun _ _ => norm_nonneg _) (fun e _ =>
    decay_bound hp hb hm ((hz e.val.1).mul (hz e.val.2)))) ?_
  rw [← Real.exp_sum,← sum_div,sum_neg_distrib,Real.exp_le_exp]
  linarith only [global_energy hp hb.1 hn z hz]

section
variable {ι : Type} [Fintype ι]

lemma signBit_norm (b : Bool) : ‖signBit b‖ = 1 := by cases b <;> simp [signBit]

lemma bit_norm {z : ℂ} (hz : ‖z‖ ≤ 1) (b : Bool) :
    ‖(1 + signBit b * z) / 2‖ ≤ 1 := by
  rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,signBit_norm,norm_one]
  linarith

lemma costly_bit (r : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) (b : Bool) :
    ‖(1 + signBit b * z) / 2‖ ≤
      Real.exp (Real.exp (4*r) * ‖z - (-1)‖^2 - if b then 0 else 2*r) := by
  cases b
  · simp only [Bool.false_eq_true,if_false,signBit,one_mul, sub_neg_eq_add,
      norm_div, Complex.norm_ofNat, add_comm z, Real.exp_sub]
    rw [le_div_iff₀ (Real.exp_pos _)]
    apply le_trans _ (Real.add_one_le_exp _)
    rw [show 4*r = 2*r+2*r by ring, Real.exp_add]
    linarith [sq_nonneg (Real.exp (2*r) * ‖1+z‖ - 1/4)]
  · refine le_trans (bit_norm hz true) ?_
    rw [if_pos rfl,sub_zero]
    apply Real.one_le_exp
    positivity

lemma vote_cost {r : ℝ} (hr : 0 ≤ r) (z : ι → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1)
    (s : ι → Bool) (hs : 2 * minusCount s < Fintype.card ι) :
    ‖voteTerm z s‖ ≤ Real.exp (Real.exp (4*r) * (∑ i, ‖z i - (-1)‖^2) -
      r * (Fintype.card ι:ℝ)) := by
  rw [voteTerm,norm_prod]
  refine le_trans (prod_le_prod (fun _ _ => norm_nonneg _)
    (fun i _ => costly_bit r (hz i) (s i))) ?_
  rw [← Real.exp_sum,Real.exp_le_exp,sum_sub_distrib,← mul_sum]
  apply sub_le_sub_left
  have he : (∑ i, if s i then 0 else 2*r) = (Fintype.card ι:ℝ)*(2*r) -
      (minusCount s:ℝ)*(2*r) := by
    simp only [minusCount, Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul]
    rw [← card_univ, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases h : s i <;> simp
  rw [he]
  have h : (2:ℝ)*minusCount s < Fintype.card ι := by exact_mod_cast hs
  linarith [mul_le_mul_of_nonneg_right h.le hr]


variable [DecidableEq ι]
lemma majority_cost {r : ℝ} (hr : 0 ≤ r) (z : ι → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1) :
    ‖majority z‖ ≤ 2^(Fintype.card ι) *
      Real.exp (Real.exp (4*r) * (∑ i, ‖z i - (-1)‖^2) - r * (Fintype.card ι:ℝ)) := by
  refine (norm_sum_le _ _).trans ?_
  let y := Real.exp (Real.exp (4*r) * (∑ i, ‖z i - (-1)‖^2) - r * (Fintype.card ι:ℝ))
  refine le_trans (b:=∑ _ : ι → Bool, y) (sum_le_sum fun s _ => ?_) (by simp [y])
  split
  · exact vote_cost hr z hz s ‹_›
  · rw [norm_zero]; exact (Real.exp_pos _).le

end

lemma chosen_bound (sample : Ax m → Fin k → Fin n) (θ : Fin n → Grid m N) :
    ‖chosen sample θ‖ ≤ ((2:ℝ)^k)^(m+1) := by
  rw [chosen,norm_prod]
  refine le_trans (prod_le_prod (fun _ _ => norm_nonneg _)
    (fun j _ => norm_majority_le _ (fun t => (phase_norm (θ (sample j t) j)).le))) ?_
  rw [prod_const,card_univ,Fintype.card_option,Fintype.card_fin,Fintype.card_fin]

lemma chosen_cost {r : ℝ} (hr : 0 ≤ r)
    (sample : Ax m → Fin k → Fin n) (θ : Fin n → Grid m N) (j : Ax m) :
    ‖chosen sample θ‖ ≤ ((2:ℝ)^k)^(m+1) *
      Real.exp (Real.exp (4*r) * (∑ t, ‖phase (θ (sample j t) j) - (-1)‖^2) - r * k) := by
  rw [chosen,norm_prod]
  let y := Real.exp (Real.exp (4*r) * (∑ t, ‖phase (θ (sample j t) j) - (-1)‖^2) - r * k)
  have he : (∏ i : Ax m, ((2:ℝ)^k) * (if i = j then y else 1)) = (2^k)^(m+1) * y := by
    rw [prod_mul_distrib,Fintype.prod_ite_eq',prod_const,card_univ,
      Fintype.card_option,Fintype.card_fin]
  rw [← he]
  refine prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  by_cases hij : i=j
  · subst i
    rw [if_pos rfl]
    simpa only [Fintype.card_fin,y] using majority_cost hr _
      (fun t => (phase_norm (θ (sample j t) j)).le)
  · rw [if_neg hij,mul_one]
    simpa only [Fintype.card_fin] using norm_majority_le _
      (fun t => (phase_norm (θ (sample i t) i)).le)

def loadGap (M : ℕ) (p b : ℝ) (z : Fin n → Ax m → ℂ) (u : Ax m → ℂ) :=
  (M:ℝ) * ∑ v, radiusSq p b (z v) u

lemma gap_pos (M : ℕ) {p b : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b)
    (z : Fin n → Ax m → ℂ) (u : Ax m → ℂ) :
    0 ≤ loadGap M p b z u := by
  unfold loadGap
  exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (rate_nn hp hb _) (sq_nonneg _))

lemma gap_sample (M : ℕ) {p b : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b)
    (z : Fin n → Ax m → ℂ) (u : Ax m → ℂ) {f : Fin k → Fin n} (hf : Function.Injective f)
    (j : Ax m) :
    (M * rate p b j) * (∑ t, ‖z (f t) j - u j‖^2) ≤ loadGap M p b z u := by
  rw [mul_assoc,loadGap]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum,← sum_image (f:=fun v => rate p b j * ‖z v j - u j‖^2) hf.injOn]
  refine le_trans (b:=∑ v ∈ univ.image f, radiusSq p b (z v) u) (sum_le_sum fun v _ => ?_) (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.image f)) (fun _ _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (rate_nn hp hb _) (sq_nonneg _)))
  exact single_le_sum (f:=fun i => rate p b i * ‖z v i - u i‖^2)
     (fun i _ => mul_nonneg (rate_nn hp hb _) (sq_nonneg _)) (mem_univ j)

lemma gap_upper (M : ℕ) {p b L : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b)
    (z : Fin n → Ax m → ℂ) (hL : 0 ≤ L)
    (hle : ∀ j, bestSign z j = -1 → M * rate p b j ≤ L) :
    loadGap M p b z 1 ≤ 2 * loadGap M p b z (bestSign z) + 8*n*((m:ℝ)+1)*L := by
  have ht : (M:ℝ) * radiusSq p b (bestSign z) 1 ≤ ((m:ℝ)+1)*(4*L) := by
    have he : (∑ _ : Ax m, 4*L) = ((m:ℝ)+1)*(4*L) := by
      rw [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul]
      push_cast; rfl
    rw [← he, radiusSq,mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hu : bestSign z j = 1 ∨ bestSign z j = -1 := by
      unfold bestSign side; split <;> simp
    rw [Pi.one_apply]
    rcases hu with h|h
    · simp [h,hL]
    · have hd : ‖(-1:ℂ)-1‖^2 = 4 := by norm_num [Complex.sq_norm,Complex.normSq_apply]
      rw [h,hd]
      linarith only [hle j h]
  have he := sum_le_sum (s:=univ) (fun v _ => radius_triangle hp hb (z v) (bestSign z) 1)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  unfold loadGap
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) M)]

def farLimit (m n k : ℕ) (r : ℝ) := 384*r*k + 8*n*((m:ℝ)+1)*(192*Real.exp (4*r))

def angles (θ : Fin n → Grid m N) := fun i => cube (θ i)

lemma far_penalty {M : ℕ} {p b r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b)
    (hr : 0 ≤ r) {sample : Ax m → Fin k → Fin n} (hs : ∀ j, Function.Injective (sample j))
    (θ : Fin n → Grid m N)
    (hf : farLimit m n k r < loadGap M p b (angles θ) 1) :
    ‖chosen sample θ‖ ≤ ((2:ℝ)^k)^(m+1) *
      Real.exp (loadGap M p b (angles θ) (bestSign (angles θ))/192 - r*k) := by
  by_cases hu : ∀ j, bestSign (angles θ) j = -1 → M*rate p b j ≤ 192*Real.exp (4*r)
  · refine le_trans (chosen_bound sample θ)
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_))
    unfold farLimit at hf
    linarith only [gap_upper M hp hb (angles θ) (by positivity) hu,hf]
  push Not at hu
  obtain ⟨j,hj,hq⟩ := hu
  refine le_trans (chosen_cost hr sample θ j) (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (sub_le_sub ?_ le_rfl)) (by positivity))
  have he := gap_sample M hp hb (angles θ) (bestSign (angles θ)) (hs j) j
  rw [hj] at he
  simp only [angles,cube] at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_right hq.le (show
    0 ≤ ∑ t, ‖phase (θ (sample j t) j) - (-1)‖^2 from sum_nonneg fun _ _ => sq_nonneg _)]

section
variable {D h M : ℕ}

def signAxis (s : Ax m → Bool) : Ax m → ℂ := fun j => signBit (s j)

lemma represent_best (z : Fin n → Ax m → ℂ) : ∃ s, bestSign z = signAxis s := by
  refine ⟨fun j => decide (¬0 ≤ (∑ i, z i j).re), ?_⟩
  funext j
  unfold bestSign side signAxis signBit
  split <;> simp_all

lemma flip_distance (s : Ax m → Bool) (x : Grid m N) (j : Ax m) :
    ‖cube (flipGrid s x) j - 1‖ = ‖cube x j - signAxis s j‖ := by
  simp only [cube,phase_flip,signAxis]
  cases s j
  · simp [signBit]
  · rw [show signBit true = -1 by rfl, neg_one_mul, sub_neg_eq_add, show -phase (x j)-1 = -(phase (x j)+1) by ring,norm_neg]

lemma flip_radius (p b : ℝ) (s : Ax m → Bool) (x : Grid m N) :
    radiusSq p b (cube x) (signAxis s) = energy p b (cube (flipGrid s x)) := by
  simp only [energy_eq,radiusSq,Pi.one_apply,flip_distance]

def majorant (M D h : ℕ) (c : ℝ) (s : Ax m → Bool) (θ : Fin n → Grid m N) :=
  (∏ v, ‖weight D h (θ v)‖) *
  Real.exp (-c * loadGap M (D/(M:ℝ)) (h/(D:ℝ)) (angles θ) (signAxis s))

lemma majorant_prod (M D h : ℕ) (c : ℝ) (s : Ax m → Bool) (θ : Fin n → Grid m N) :
    majorant M D h c s θ = ∏ v, ‖weight D h (flipGrid s (θ v))‖ *
      Real.exp (-c * stress M D h (cube (flipGrid s (θ v)))) := by
  simp only [majorant,loadGap,angles,flip_radius,stress,mul_sum,Real.exp_sum,prod_mul_distrib,
    weight_norm]

lemma majorant_sum (n : ℕ) (s : Ax m → Bool) {c : ℝ} (hc : c ∈ Set.Ioc (0:ℝ) 1)
    (hh : 0 < h) (hD : h < D) (hM : D < M) (hN : M ≤ N) :
    (∑ θ : Fin n → Grid m N, majorant M D h c s θ) ≤
      ((144/c)^(m+1)*siteMass m M D h)^n := by
  let f (x : Grid m N) := ‖weight D h x‖ * Real.exp (-c * stress M D h (cube x))
  let e : Grid m N ≃ Grid m N :=
    ⟨flipGrid s,flipGrid s,flip_twice s,flip_twice s⟩
  have he : ∑ x, f (flipGrid s x) = ∑ x, f x := Equiv.sum_comp e f
  simp_rw [majorant_prod]
  change (∑ θ : Fin n → Grid m N, ∏ v, f (flipGrid s (θ v))) ≤ _
  rw [← Fintype.prod_sum (fun _ : Fin n => fun x => f (flipGrid s x)),
    prod_const,card_univ,Fintype.card_fin,he]
  exact pow_le_pow_left₀ (sum_nonneg (fun x _ => by positivity))
    (envelope m hc hh hD hM hN) _

end

section
variable {M D h : ℕ}

def upperSum (M D h : ℕ) (c : ℝ) (θ : Fin n → Grid m N) :=
  ∑ s : Ax m → Bool, majorant M D h c s θ

lemma upper_nn (M D h : ℕ) (c : ℝ) (θ : Fin n → Grid m N) :
    0 ≤ upperSum M D h c θ :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg (fun _ _ => norm_nonneg _)) (Real.exp_pos _).le

lemma upper_best (M D h : ℕ) (c : ℝ) (θ : Fin n → Grid m N) :
    (∏ v, ‖weight D h (θ v)‖) * Real.exp (-c *
      loadGap M (D/(M:ℝ)) (h/(D:ℝ)) (angles θ) (bestSign (angles θ))) ≤
        upperSum M D h c θ := by
  obtain ⟨s,hs⟩ := represent_best (angles θ)
  rw [hs]
  exact single_le_sum (f:=fun t => majorant M D h c t θ)
    (fun _ _ => mul_nonneg (prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le)
    (mem_univ s)

lemma upper_sum (m n : ℕ) {c : ℝ} (hc : c ∈ Set.Ioc (0:ℝ) 1)
    (hh : 0 < h) (hD : h < D) (hM : D < M) (hN : M ≤ N) :
    (∑ θ : Fin n → Grid m N, upperSum M D h c θ) ≤
      2^(m+1) * ((144/c)^(m+1)*siteMass m M D h)^n := by
  unfold upperSum
  rw [sum_comm]
  refine le_trans (sum_le_sum (fun s _ => majorant_sum n s hc hh hD hM hN)) ?_
  simp [Ax]

lemma plain_kernel (hn : 8 ≤ n) (hm : m ≤ 2) (hMn : M ≤ n)
    {p b : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) (1/2))
    (D h : ℕ) (θ : Fin n → Grid m N) :
    ‖kernel D h p b θ‖ ≤
      (∏ v, ‖weight D h (θ v)‖) * Real.exp (-loadGap M p b (angles θ) (bestSign (angles θ))/96) := by
  rw [kernel,norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun _ _ => norm_nonneg _))
  refine le_trans (global_decay hp hb hn hm (angles θ) (fun i => cube_unit _)) ?_
  apply Real.exp_le_exp.mpr
  have ht := gap_pos 1 hp hb.1 (angles θ) (bestSign (angles θ))
  rw [loadGap,Nat.cast_one,one_mul] at ht
  unfold loadGap
  linarith only [mul_le_mul_of_nonneg_right (show (M:ℝ) ≤ n by exact_mod_cast hMn) ht]

lemma far_kernel (hn : 8 ≤ n) (hm : m ≤ 2) (hMn : M ≤ n) (hh : 0 < h)
    (hD : h+h ≤ D) (hM : D < M) {r : ℝ} (hr : 0 ≤ r)
    {sample : Ax m → Fin k → Fin n} (hs : ∀ j, Function.Injective (sample j))
    (θ : Fin n → Grid m N)
    (hf : farLimit m n k r < loadGap M (D/(M:ℝ)) (h/(D:ℝ)) (angles θ) 1) :
    ‖kernel D h (D/(M:ℝ)) (h/(D:ℝ)) θ * chosen sample θ‖ ≤
      (((2:ℝ)^k)^(m+1) * Real.exp (-r*k)) * upperSum M D h (1/192) θ := by
  obtain ⟨hp,hb⟩ := freq_range hh hD hM
  rw [norm_mul]
  refine le_trans (mul_le_mul (plain_kernel hn hm hMn hp hb D h θ)
    (far_penalty hp hb.1 hr hs θ hf) (norm_nonneg _)
    (mul_nonneg (prod_nonneg (fun _ _ => norm_nonneg _)) (Real.exp_pos _).le)) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (upper_best M D h (1/192) θ) (by positivity))
  generalize loadGap M _ _ _ _ = B
  rw [mul_mul_mul_comm,mul_mul_mul_comm (((2:ℝ)^k)^(m+1)),← Real.exp_add,← Real.exp_add]
  rw [show -B/96 + (B/192 - r*k) = -r*k + -(1/192)*B by ring]
  exact le_of_eq (by ring)

end

section
variable {M D h : ℕ}

lemma far_sum (hn : 8 ≤ n) (hm : m ≤ 2) (hMn : M ≤ n) (hh : 0 < h)
    (hD : h+h ≤ D) (hM : D < M) (hN : M ≤ N) {r : ℝ} (hr : 0 ≤ r)
    {sample : Ax m → Fin k → Fin n} (hs : ∀ j, Function.Injective (sample j))
    (S : Finset (Fin n → Grid m N))
    (hf : ∀ θ ∈ S, farLimit m n k r < loadGap M (D/(M:ℝ)) (h/(D:ℝ)) (angles θ) 1) :
    ‖∑ θ ∈ S, kernel D h (D/(M:ℝ)) (h/(D:ℝ)) θ * chosen sample θ‖ ≤
      (((2:ℝ)^k)^(m+1) * Real.exp (-r*k)) *
        (2^(m+1) * (27648^(m+1) * siteMass m M D h)^n) := by
  have he := upper_sum m n (c:=1/192) (by norm_num) hh (by omega : h < D) hM hN
  rw [show (144:ℝ)/(1/192) = 27648 by norm_num] at he
  refine (norm_sum_le _ _).trans ((sum_le_sum fun θ hθ =>
    far_kernel hn hm hMn hh hD hM hr hs θ (hf θ hθ)).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => upper_nn _ _ _ _ _)).trans he)
    (by positivity)

end

section
variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]

def blend (w : ι → X → ℂ) (F : (ι → X) → ℂ) :=
  ∑ x, (∏ i, w i (x i)) * F x

omit [Nonempty X] in
lemma blend_coordinate (w : ι → X → ℂ) (F : (ι → X) → ℂ) (i : ι) (a : X) :
    blend w F =
    ∑ y : {j // j ≠ i} → X,
      let z := (Equiv.piSplitAt i (fun _ => X)).symm (a,y)
      (∏ j ∈ univ.erase i, w j (z j)) * ∑ t, w i t * F (Function.update z i t) := by
  let e := Equiv.piSplitAt i (fun _ => X)
  unfold blend
  rw [← e.symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun y _ => ?_
  let z := e.symm (a,y)
  dsimp only
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have hz : e.symm (t,y) = Function.update z i t := by
    funext j
    by_cases h : j=i
    · subst j
      simp [e]
    · simp [e,z,h]
  rw [hz,← prod_erase_mul _ _ (mem_univ i), Function.update_self,mul_assoc]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (mem_erase.mp hj).1]

lemma blend_ignore (w v : ι → X → ℂ) (F : (ι → X) → ℂ) (i : ι)
    (he : ∀ j, j ≠ i → ∀ t, w j t = v j t)
    (hi : ∑ t, w i t = ∑ t, v i t)
    (hf : ∀ x t, F (Function.update x i t) = F x) :
    blend w F = blend v F := by
  obtain ⟨a⟩ := ‹Nonempty X›
  rw [blend_coordinate w F i a, blend_coordinate v F i a]
  refine sum_congr rfl fun y _ => ?_
  simp only [hf,← sum_mul,hi]
  congr 1
  exact prod_congr rfl fun j hj => he j (mem_erase.mp hj).1 _

lemma blend_switch (w v : ι → X → ℂ) (F : (ι → X) → ℂ)
    (hi : ∀ i, ∑ t, w i t = ∑ t, v i t)
    (hf : ∀ i, w i ≠ v i → ∀ x t, F (Function.update x i t) = F x) :
    blend w F = blend v F := by
  have h (s : Finset ι) : blend w F = blend (fun j => if j ∈ s then v j else w j) F := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hs ih =>
      rw [ih]
      by_cases he : w i = v i
      · congr 1
        funext j
        by_cases hj : j=i
        · subst j; simp [he]
        · simp [hj]
      · refine blend_ignore _ _ _ i (fun j hj t => by simp [hj]) ?_ (hf i he)
        simpa [hs] using hi i
  simpa using h univ

lemma blend_factor (w : ι → X → ℂ) (F : (ι → X) → ℂ) (i : ι)
    (hi : ∑ t, w i t = 1) :
    blend w F = blend w (fun x => ∑ t, w i t * F (Function.update x i t)) := by
  obtain ⟨a⟩ := ‹Nonempty X›
  rw [blend_coordinate w F i a, blend_coordinate w (fun x => _) i a]
  simp only [Function.update_idem,← sum_mul,hi,one_mul]

end

section
variable {n : ℕ} {X : Type} [Fintype X] [Nonempty X]

def active (s : Finset (Edge n)) :=
  s.image (fun e => e.val.1) ∪ s.image (fun e => e.val.2)

lemma active_card (s : Finset (Edge n)) : (active s).card ≤ 2*s.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

def interact (Y : Edge n → X → X → ℂ) (s : Finset (Edge n)) (x : Fin n → X) :=
  ∏ e ∈ s, Y e (x e.val.1) (x e.val.2)

omit [Fintype X] [Nonempty X] in
lemma interact_skip (Y : Edge n → X → X → ℂ) (s : Finset (Edge n)) (i : Fin n)
    (hi : i ∉ active s) (x : Fin n → X) (t : X) :
    interact Y s (Function.update x i t) = interact Y s x := by
  refine prod_congr rfl fun e he => ?_
  have h1 : e.val.1 ≠ i := fun h => hi (mem_union_left _ (mem_image.mpr ⟨e,he,h⟩))
  have h2 : e.val.2 ≠ i := fun h => hi (mem_union_right _ (mem_image.mpr ⟨e,he,h⟩))
  rw [Function.update_of_ne h1,Function.update_of_ne h2]

def mixWeight (w : Fin n → X → ℂ) (ν : Fin n → X → ℝ)
    (s : Finset (Edge n)) (i : Fin n) (t : X) :=
  if i ∈ active s then w i t else (∑ x, w i x) * ν i t

lemma interact_mix (w : Fin n → X → ℂ) (ν : Fin n → X → ℝ)
    (hn : ∀ i, ∑ t, ν i t = 1)
    (Y : Edge n → X → X → ℂ) (s : Finset (Edge n)) :
    blend w (interact Y s) = blend (mixWeight w ν s) (interact Y s) := by
  apply blend_switch
  · intro i
    by_cases hi : i ∈ active s
    · simp [mixWeight,hi]
    · simp [mixWeight,hi,← mul_sum,← Complex.ofReal_sum,hn]
  · intro i hi
    apply interact_skip
    intro h
    exact hi (by funext t; simp [mixWeight,h])

omit [Nonempty X] in
lemma mix_bound (w : Fin n → X → ℂ) (ν : Fin n → X → ℝ) (b : Fin n → ℝ)
    {K : ℝ} (hk : 1 ≤ K) (hn : ∀ i t, 0 ≤ ν i t) (hb : ∀ i, ‖∑ t, w i t‖ ≤ b i)
    (hw : ∀ i t, ‖w i t‖ ≤ K * (b i * ν i t))
    (s : Finset (Edge n)) (x : Fin n → X) :
    ‖∏ i, mixWeight w ν s i (x i)‖ ≤
      (K^2)^s.card * ((∏ i, b i) * ∏ i, ν i (x i)) := by
  have hp (i) := (norm_nonneg _).trans (hb i)
  have ht (i) : ‖mixWeight w ν s i (x i)‖ ≤
      (if i ∈ active s then K else 1) * (b i * ν i (x i)) := by
    unfold mixWeight
    split
    · exact hw i _
    · rw [norm_mul,Complex.norm_of_nonneg (hn _ _),one_mul]
      exact mul_le_mul_of_nonneg_right (hb i) (hn _ _)
  rw [norm_prod]
  refine le_trans (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => ht i)) ?_
  rw [prod_mul_distrib,prod_mul_distrib, ← prod_filter,show
    univ.filter (fun i => i ∈ active s) = active s by ext; simp,prod_const,← pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk (active_card s))
    (mul_nonneg (prod_nonneg fun i _ => hp i) (prod_nonneg fun i _ => hn i _))

end

section
variable {n : ℕ} {X : Type} [Fintype X]

structure Charge (w : Fin n → X → ℂ) (ν : Fin n → X → ℝ) (b : Fin n → ℝ) (K : ℝ) : Prop where
  one : 1 ≤ K
  pos : ∀ i t, 0 ≤ ν i t
  mass : ∀ i, ∑ t, ν i t = 1
  total : ∀ i, ‖∑ t, w i t‖ ≤ b i
  dom : ∀ i t, ‖w i t‖ ≤ K * (b i * ν i t)

def price (K : ℝ) (Y : Edge n → X → X → ℂ) (x : Fin n → X) (e : Edge n) :=
  K^2 * ‖Y e (x e.val.1) (x e.val.2)‖

def positiveSum (ν : Fin n → X → ℝ) (f : (Fin n → X) → ℝ) :=
  ∑ x, (∏ i, ν i (x i)) * f x

def bill (ν : Fin n → X → ℝ) (K : ℝ) (Y : Edge n → X → X → ℂ) :=
  positiveSum ν (fun x => ∏ e, (1 + price K Y x e))

def corrected (w : Fin n → X → ℂ) (Y : Edge n → X → X → ℂ) :=
  blend w fun x => ∏ e, (1 + Y e (x e.val.1) (x e.val.2))

lemma expand_correction (w : Fin n → X → ℂ) (Y : Edge n → X → X → ℂ) :
    corrected w Y = ∑ s ∈ univ.powerset, blend w (interact Y s) := by
  simp only [corrected,blend,prod_one_add,mul_sum,interact]
  rw [sum_comm]

variable {w : Fin n → X → ℂ} {ν : Fin n → X → ℝ} {b : Fin n → ℝ} {K : ℝ}

lemma Charge.nonneg (h : Charge w ν b K) (i) : 0 ≤ b i :=
  le_trans (norm_nonneg _) (h.total i)

lemma Charge.term [Nonempty X] (h : Charge w ν b K) (Y : Edge n → X → X → ℂ)
    (s : Finset (Edge n)) :
    ‖blend w (interact Y s)‖ ≤ (∏ i, b i) *
      positiveSum ν (fun x => ∏ e ∈ s, price K Y x e) := by
  rw [interact_mix w ν h.mass,positiveSum,mul_sum,blend]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mix_bound w ν b h.one h.pos h.total h.dom s x) (norm_nonneg _)) ?_
  simp only [interact,price,norm_prod,prod_mul_distrib,prod_const]
  exact le_of_eq (by ring)

lemma correction_collect (ν : Fin n → X → ℝ) (Y : Edge n → X → X → ℂ) (K : ℝ)
    (S : Finset (Finset (Edge n))) :
    (∑ s ∈ S, positiveSum ν (fun x => ∏ e ∈ s, price K Y x e)) =
      positiveSum ν (fun x => ∑ s ∈ S, ∏ e ∈ s, price K Y x e) := by
  unfold positiveSum
  rw [sum_comm]
  simp only [mul_sum]

lemma Charge.correction [Nonempty X] (h : Charge w ν b K) (Y : Edge n → X → X → ℂ) :
    ‖corrected w Y‖ ≤ (∏ i, b i) * bill ν K Y := by
  rw [expand_correction]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun s _ => h.term Y s).trans ?_)
  rw [← mul_sum,correction_collect]
  simp only [bill,prod_one_add,le_refl]

end

section
variable {n : ℕ}

def fan (v : Fin n) := (univ : Finset (Edge n)).filter (fun e => e.val.1=v ∨ e.val.2=v)

def separated (s : Finset (Edge n)) : Prop :=
  ∀ v, ∀ e ∈ fan v, ∀ f ∈ fan v, e ∈ s → f ∈ s → e=f

lemma fan_size (v : Fin n) : (fan v).card ≤ n := by
  let f := fun i j : Fin n => if i=v then (1:ℕ) else 0
  have he : (fan v).card = ∑ e : Edge n, (f e.val.1 e.val.2 + f e.val.2 e.val.1) := by
    have h0 (s : Finset (Edge n)) : s.card = ∑ _ ∈ s, (1:ℕ) := by simp
    rw [h0,fan,sum_filter]
    refine sum_congr rfl fun e _ => ?_
    have h := e.property.ne
    by_cases h1 : e.val.1 = v
    · simp [f,h1,show e.val.2 ≠ v by exact h1 ▸ h.symm]
    · simp [f,h1]
  rw [he,oriented,sum_comm]
  calc
    _ ≤ ∑ _ : Fin n, 1 := by
      refine sum_le_sum fun j _ => ?_
      rw [sum_eq_single v]
      · split <;> simp [f]
      · intro i _ hi; simp [f,hi]
      · simp
    _ = _ := by simp

lemma separated_insert {s : Finset (Edge n)} {e : Edge n} (he : e ∉ s)
    (hs : separated (insert e s)) :
    separated s ∧ e.val.1 ∉ active s ∧ e.val.2 ∉ active s := by
  have aux (v) (hv : e ∈ fan v) : v ∉ active s := by
    intro h
    obtain ⟨f,hf,hv'⟩ : ∃ f ∈ s, f ∈ fan v := by
      rcases mem_union.mp h with h | h
      · obtain ⟨f,hf,heq⟩ := mem_image.mp h
        exact ⟨f,hf,mem_filter.mpr ⟨mem_univ _,Or.inl heq⟩⟩
      · obtain ⟨f,hf,heq⟩ := mem_image.mp h
        exact ⟨f,hf,mem_filter.mpr ⟨mem_univ _,Or.inr heq⟩⟩
    exact he ((hs v e hv f hv' (mem_insert_self ..) (mem_insert_of_mem hf)).symm ▸ hf)
  exact ⟨fun v a ha b hb h1 h2 => hs v a ha b hb (mem_insert_of_mem h1) (mem_insert_of_mem h2),
    aux _ (by simp [fan]), aux _ (by simp [fan])⟩

variable {X : Type} [Fintype X] [Nonempty X]

def pairAvg (w : Fin n → X → ℂ) (Y : Edge n → X → X → ℂ) (e : Edge n) :=
  ∑ a, w e.val.1 a * ∑ b, w e.val.2 b * Y e a b

lemma match_step (w : Fin n → X → ℂ) (hw : ∀ i, ∑ x, w i x = 1)
    (Y : Edge n → X → X → ℂ) {s : Finset (Edge n)} {e : Edge n}
    (he : e ∉ s) (h1 : e.val.1 ∉ active s) (h2 : e.val.2 ∉ active s) :
    blend w (interact Y (insert e s)) = pairAvg w Y e * blend w (interact Y s) := by
  have haux :
      (fun x => ∑ b, w e.val.2 b * interact Y (insert e s) (Function.update x e.val.2 b)) =
      (fun x => (∑ b, w e.val.2 b * Y e (x e.val.1) b) * interact Y s x) := by
    funext x
    rw [sum_mul]
    refine sum_congr rfl fun b _ => ?_
    simp only [interact,prod_insert he,Function.update_of_ne e.property.ne,Function.update_self]
    rw [mul_assoc]
    exact congrArg (fun z => w e.val.2 b * (Y e (x e.val.1) b * z)) (interact_skip Y s _ h2 x b)
  rw [blend_factor w _ e.val.2 (hw _),haux,blend_factor w _ e.val.1 (hw _)]
  simp only [Function.update_self,interact_skip Y s _ h1,← mul_assoc,← sum_mul,pairAvg]
  unfold blend
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  ring

lemma match_factor (w : Fin n → X → ℂ) (hw : ∀ i, ∑ x, w i x = 1)
    (Y : Edge n → X → X → ℂ) (s : Finset (Edge n)) (hs : separated s) :
    blend w (interact Y s) = ∏ e ∈ s, pairAvg w Y e := by
  induction s using Finset.induction_on with
  | empty => simp [blend,interact,← Fintype.prod_sum,hw]
  | @insert e s he ih =>
    obtain ⟨ht,h1,h2⟩ := separated_insert he hs
    rw [match_step w hw Y he h1 h2,prod_insert he,ih ht]

end

section
variable {n : ℕ}

lemma pair_charge {E : Type} [DecidableEq E] [Fintype E] {p : E → ℝ}
    (hp : ∀ e, 0 ≤ p e) {t : ℝ} (ht : ∀ e, p e ≤ t) (a b : E) :
    (∑ s ∈ univ.powerset, if a≠b ∧ a∈s ∧ b∈s then ∏ e ∈ s, p e else 0) ≤
      t^2 * ∏ e, (1+p e) := by
  rw [← sum_filter,prod_one_add, mul_sum]
  let S := univ.powerset.filter (fun s : Finset E => a≠b ∧ a∈s ∧ b∈s)
  let f (s : Finset E) := (s.erase a).erase b
  have hg (s) (hs : s ∈ S) : insert a (insert b (f s)) = s := by
    obtain ⟨_,hne,ha,hb⟩ := mem_filter.mp hs
    unfold f
    rw [insert_erase (mem_erase.mpr ⟨hne.symm,hb⟩),insert_erase ha]
  have hf : Set.InjOn f (S : Set (Finset E)) := by
    intro x hx y hy h
    rw [← hg x hx, ← hg y hy,h]
  have hsub : S.image f ⊆ univ.powerset := fun s _ => mem_powerset.mpr (subset_univ s)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun s _ _ => mul_nonneg (sq_nonneg t) (prod_nonneg fun e _ => hp e)))
  rw [sum_image hf]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨_,hne,ha,hb⟩ := mem_filter.mp hs
  rw [← mul_prod_erase s p ha,← mul_prod_erase (s.erase a) p (mem_erase.mpr ⟨hne.symm,hb⟩),
    ← mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (ht a) (ht b) (hp b) ((hp a).trans (ht a)))
    (prod_nonneg fun e _ => hp e)


open scoped Classical in
def colliding (n : ℕ) := (univ : Finset (Edge n)).powerset.filter (fun s => ¬ separated s)

lemma collision_sum {p : Edge n → ℝ} (hp : ∀ e, 0 ≤ p e)
    {t : ℝ} (ht : ∀ e, p e ≤ t) :
    (∑ s ∈ colliding n, ∏ e ∈ s, p e) ≤
      (n:ℝ)^3 * t^2 * ∏ e, (1+p e) := by
  classical
  let F (s : Finset (Edge n)) (a b : Edge n) :=
    if a≠b ∧ a∈s ∧ b∈s then ∏ e ∈ s, p e else 0
  have h0 (s a b) : 0 ≤ F s a b := by
    unfold F
    split
    · exact prod_nonneg fun e _ => hp e
    · exact le_rfl
  let B := t^2 * ∏ e, (1+p e)
  have hb : 0 ≤ B := mul_nonneg (sq_nonneg _) (prod_nonneg fun e _ => by linarith [hp e])
  let A (v : Fin n) (s : Finset (Edge n)) := ∑ a ∈ fan v, ∑ b ∈ fan v, F s a b
  have ha (v s) : 0 ≤ A v s := sum_nonneg fun a _ => sum_nonneg fun b _ => h0 s a b
  have h1 (v) : ∑ s ∈ univ.powerset, A v s ≤ (n:ℝ) * (n*B) := by
    have hsize : ((fan v).card : ℝ) ≤ n := by exact_mod_cast fan_size v
    unfold A
    rw [sum_comm]
    refine le_trans (b:=∑ _ ∈ fan v, (n:ℝ)*B) (sum_le_sum fun a _ => ?_) ?_
    · rw [sum_comm]
      refine le_trans (sum_le_sum fun b _ => pair_charge hp ht a b) ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hsize hb
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hsize (by positivity)
  refine le_trans (b:=∑ s ∈ univ.powerset, ∑ v, A v s) ?_ ?_
  · unfold colliding
    rw [sum_filter]
    refine sum_le_sum fun s _ => ?_
    split
    · rename_i h
      unfold separated at h
      push Not at h
      obtain ⟨v,a,hav,b,hbv,has,hbs,hab⟩ := h
      refine le_trans ?_ (single_le_sum (f:=fun v => A v s) (fun v _ => ha v s) (mem_univ v))
      refine le_trans ?_ (single_le_sum (f:=fun a => ∑ b ∈ fan v, F s a b)
        (fun a _ => sum_nonneg fun b _ => h0 s a b) hav)
      exact le_trans (le_of_eq (by simp [F,hab,has,hbs]))
        (single_le_sum (f:=F s a) (fun b _ => h0 s a b) hbv)
    · exact sum_nonneg fun v _ => ha v s
  · rw [sum_comm]
    refine le_trans (sum_le_sum fun v _ => h1 v) ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold B
    exact le_of_eq (by ring)

end

section
variable {n : ℕ} {X : Type} [Fintype X] [Nonempty X]
variable {w : Fin n → X → ℂ} {ν : Fin n → X → ℝ} {K t : ℝ}

lemma Charge.collisions (h : Charge w ν (fun _ => 1) K) (Y : Edge n → X → X → ℂ)
    (ht : ∀ x e, price K Y x e ≤ t) :
    (∑ s ∈ colliding n, ‖blend w (interact Y s)‖) ≤
      (n:ℝ)^3 * t^2 * bill ν K Y := by
  refine le_trans (sum_le_sum fun s _ => h.term Y s) ?_
  rw [← mul_sum,correction_collect,prod_const_one,one_mul,bill,positiveSum,positiveSum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm ((n:ℝ)^3*t^2)]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun i _ => h.pos _ _))
  exact collision_sum (p:=price K Y x) (fun e => by unfold price; positivity) (ht x)

lemma Charge.replace (h : Charge w ν (fun _ => 1) K) (hw : ∀ i, ∑ x, w i x = 1)
    (Y : Edge n → X → X → ℂ) (ht : ∀ x e, price K Y x e ≤ t)
    (hd : ∀ e, ‖pairAvg w Y e‖ ≤ t) :
    ‖corrected w Y - ∏ e, (1 + pairAvg w Y e)‖ ≤
      (n:ℝ)^3 * t^2 * (bill ν K Y + ∏ e, (1+‖pairAvg w Y e‖)) := by
  classical
  rw [expand_correction,prod_one_add,← sum_sub_distrib]
  have he (s : Finset (Edge n)) :
      blend w (interact Y s) - (∏ e ∈ s, pairAvg w Y e) =
      if ¬separated s then blend w (interact Y s) - (∏ e ∈ s, pairAvg w Y e) else 0 := by
    split
    · rfl
    · rename_i h
      rw [match_factor w hw Y s (not_not.mp h), sub_self]
  rw [sum_congr rfl (fun s _ => he s),← sum_filter]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun s _ => norm_sub_le _ _).trans ?_)
  simp only [sum_add_distrib, norm_prod, mul_add]
  exact add_le_add (h.collisions Y ht)
    (collision_sum (p:=fun e => ‖pairAvg w Y e‖) (fun _ => norm_nonneg _) hd)

end

section
variable {n : ℕ} {X : Type} [Fintype X]

lemma vertex_price (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) (p : Edge n → ℝ)
    (hp : ∀ e, 0 ≤ p e)
    (he : ∀ e, p e ≤ u e.val.1 + u e.val.2) :
    ∏ e, (1+p e) ≤ ∏ i, Real.exp (n * u i) := by
  have hh (e) : 1+p e ≤ Real.exp (u e.val.1 + u e.val.2) := by
    linarith only [he e,Real.add_one_le_exp (u e.val.1 + u e.val.2)]
  refine le_trans (prod_le_prod (fun e _ => add_nonneg zero_le_one (hp e)) (fun e _ => hh e)) ?_
  rw [← Real.exp_sum,← Real.exp_sum, Real.exp_le_exp,
    oriented (fun i _ => u i)]
  refine sum_le_sum fun i _ => ?_
  have h : ∑ _ : Fin n, u i = (n:ℝ) * u i := by simp
  rw [← h]
  exact sum_le_sum fun j _ => by split <;> simp [hu]

lemma bill_le {ν : Fin n → X → ℝ} (hv : ∀ i t, 0 ≤ ν i t)
    (Y : Edge n → X → X → ℂ) (K : ℝ) (u : Fin n → X → ℝ)
    (hu : ∀ i a, 0 ≤ u i a)
    (he : ∀ x (e : Edge n), price K Y x e ≤ u e.val.1 (x e.val.1) + u e.val.2 (x e.val.2)) :
    bill ν K Y ≤ ∏ i, ∑ a, ν i a * Real.exp (n * u i a) := by
  rw [Fintype.prod_sum]
  refine sum_le_sum fun x _ => ?_
  rw [prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left
    (vertex_price (fun i => u i (x i)) (fun i => hu i _) (price K Y x)
      (fun e => by unfold price; positivity) (he x)) (prod_nonneg fun i _ => hv i _)

lemma exp_small {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) :
    Real.exp x ≤ 1+2*x := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg, le_inv_comm₀ (by linarith) (Real.exp_pos _)] at h
  apply h.trans
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

lemma bill_compact {ν : Fin n → X → ℝ} (hv : ∀ i t, 0 ≤ ν i t)
    (hn : ∀ i, ∑ t, ν i t = 1)
    (Y : Edge n → X → X → ℂ) (K : ℝ) (u : Fin n → X → ℝ)
    (hu : ∀ i a, 0 ≤ u i a) (hx : ∀ i a, (n:ℝ) * u i a ≤ 1/2)
    (he : ∀ x (e : Edge n), price K Y x e ≤ u e.val.1 (x e.val.1) + u e.val.2 (x e.val.2)) :
    bill ν K Y ≤ Real.exp (2*n*∑ i, ∑ a, ν i a * u i a) := by
  refine le_trans (bill_le hv Y K u hu he) ?_
  rw [mul_sum,Real.exp_sum]
  refine prod_le_prod (fun i _ => sum_nonneg fun a _ =>
    mul_nonneg (hv i _) (Real.exp_pos _).le) (fun i _ => ?_)
  apply le_trans _ (Real.add_one_le_exp _)
  refine le_trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (exp_small (mul_nonneg (Nat.cast_nonneg _) (hu i a)) (hx i a)) (hv i a)) ?_
  simp only [mul_add, mul_one, sum_add_distrib,hn]
  rw [add_comm,mul_sum]
  exact add_le_add_left (le_of_eq (sum_congr rfl fun _ _ => by ring)) _

end

def residue (x : ℂ) := (1+x)*Complex.exp (-x)-1

lemma restore (x : ℂ) : (1+residue x)*Complex.exp x = 1+x := by
  rw [residue,add_sub_cancel, mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]

lemma exp_cubic {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖Complex.exp x - (1+x+x^2/2)‖ ≤ 3*‖x‖^3 := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp x 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  apply le_trans h
  rw [mul_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr hx).trans (by linarith [Real.exp_one_lt_d9])) (by positivity)

lemma residue_sq {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖residue x‖ ≤ 3*‖x‖^2 := by
  have h : ‖-x‖ ≤ 1 := by simpa
  rw [show residue x = (Complex.exp (-x)-1-(-x)) + x*(Complex.exp (-x)-1) by
    unfold residue; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have a := add_le_add (Complex.norm_exp_sub_one_sub_id_le h)
    (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le h) (norm_nonneg x))
  rw [norm_neg] at a
  linarith only [a]

lemma residue_cube {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖residue x + x^2/2‖ ≤ 4*‖x‖^3 := by
  have h : ‖-x‖ ≤ 1 := by simpa
  rw [show residue x + x^2/2 = (Complex.exp (-x)-(1+(-x)+(-x)^2/2)) +
      x*(Complex.exp (-x)-1-(-x)) by unfold residue; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have a := add_le_add (exp_cubic h)
    (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_sub_id_le h) (norm_nonneg x))
  rw [norm_neg] at a
  linarith only [a]

section
variable {ι : Type} [Fintype ι]

def bil (v w : ι → ℂ) := ∑ i, v i * w i

lemma bil_sq (v w : ι → ℂ) : ‖bil v w‖^2 ≤ sizeSq v * sizeSq w := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ (fun s => ‖v s‖) (fun s => ‖w s‖)

lemma interaction_price {v w : ι → ℂ} (hv : sizeSq v ≤ 1) (hw : sizeSq w ≤ 1) :
    ‖residue (bil v w)‖ ≤ 2*(sizeSq v)^2 + 2*(sizeSq w)^2 := by
  have ht : ‖bil v w‖^2 ≤ 1 := (bil_sq _ _).trans
    ((mul_le_of_le_one_right (sizeSq_pos v) hw).trans hv)
  refine le_trans (residue_sq (by nlinarith)) ?_
  linarith only [bil_sq v w,sq_nonneg (sizeSq v-sizeSq w),sq_nonneg (sizeSq v),
    sq_nonneg (sizeSq w)]

end

open MeasureTheory

def gaussBase := Real.sqrt (Real.pi / (1/2))

lemma gaussBase_pos : 0 < gaussBase := by unfold gaussBase; positivity

def gauss1 (z : ℂ) (x : ℝ) := Complex.exp (-(1/2:ℂ) * (x:ℂ)^2 + z*x)

lemma gauss1_int (z : ℂ) : Integrable (gauss1 z) := by
  unfold gauss1
  simpa only [add_zero] using integrable_cexp_quadratic
    (b:=(1/2:ℂ)) (by norm_num) z 0

lemma gauss1_eq (z : ℂ) :
    (∫ x : ℝ, gauss1 z x) = (gaussBase:ℂ) * Complex.exp (z^2/2) := by
  have h (w : ℂ) :
      (∫ x : ℝ, gauss1 w x) = ((Real.pi:ℂ) / -(-(1/2:ℂ)))^(1/2:ℂ) *
        Complex.exp (w^2/2) := by
    have he := integral_cexp_quadratic (b:= -(1/2:ℂ)) (by norm_num) w 0
    rw [show (0:ℂ) - w^2 / (4 * -(1/2:ℂ)) = w^2/2 by ring] at he
    simpa only [gauss1,add_zero] using he
  have hg : (∫ x : ℝ, gauss1 0 x) = (gaussBase:ℂ) := by
    have hh (x : ℝ) : gauss1 0 x = ↑(Real.exp (-(1/2) * x^2)) := by simp [gauss1]
    simp_rw [hh]
    rw [integral_complex_ofReal,integral_gaussian]
    rfl
  rw [h 0] at hg
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,Complex.exp_zero,mul_one] at hg
  rw [h,hg]

section
variable {ι : Type} [Fintype ι]

def gaussLin (z : ι → ℂ) (x : ι → ℝ) := ∏ i, gauss1 (z i) (x i)

lemma gaussLin_int (z : ι → ℂ) : Integrable (gaussLin z) := by
  rw [volume_pi]
  exact Integrable.fintype_prod (fun i => gauss1_int (z i))

lemma gaussLin_eq (z : ι → ℂ) : (∫ x, gaussLin z x) =
    (gaussBase:ℂ)^(Fintype.card ι) * Complex.exp (bil z z/2) := by
  unfold gaussLin
  rw [volume_pi,integral_fintype_prod_eq_prod (fun i => gauss1 (z i))]
  simp only [gauss1_eq,prod_mul_distrib,prod_const,card_univ,
    ← Complex.exp_sum,← sum_div,sq,bil]

end

section
variable {ι : Type} [Fintype ι]

lemma bil_swap (v w : ι → ℂ) : bil v w = bil w v := by
  exact sum_congr rfl fun i _ => mul_comm _ _

lemma bil_sum (v : ι → ℂ) (w : Fin n → ι → ℂ) :
    bil v (∑ i, w i) = ∑ i, bil v (w i) := by
  simp only [bil,Finset.sum_apply,mul_sum]
  rw [sum_comm]

lemma bil_diag (v : Fin n → ι → ℂ) :
    bil (∑ i, v i) (∑ i, v i) =
    (∑ i, bil (v i) (v i)) + 2 * ∑ e : Edge n, bil (v e.val.1) (v e.val.2) := by
  have he := edges_double (fun i j => bil (v i) (v j)) (fun i j => bil_swap _ _)
  rw [sum_add_distrib,← two_mul] at he
  rw [bil_sum,← he]
  exact sum_congr rfl fun i _ => by rw [bil_swap,bil_sum]

def fieldFactor (n : ℕ) (v : ι → ℂ) (x : ι → ℝ) :=
  Complex.exp (bil (embed x) v - bil v v/2 - bil (embed x) (embed x)/(2*n))

lemma gaussLin_formula (v : ι → ℂ) (x : ι → ℝ) :
    gaussLin v x = Complex.exp (bil (embed x) v - bil (embed x) (embed x)/2) := by
  unfold gaussLin gauss1
  rw [← Complex.exp_sum,bil,bil,sum_div,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold embed
  ring

lemma factor_collect (hn : 0 < n) (v : Fin n → ι → ℂ) (x : ι → ℝ) :
    ∏ i, fieldFactor n (v i) x =
      gaussLin (∑ i, v i) x * Complex.exp (-(∑ i, bil (v i) (v i))/2) := by
  unfold fieldFactor
  rw [← Complex.exp_sum,gaussLin_formula,← Complex.exp_add, bil_sum,sum_sub_distrib,
    sum_sub_distrib,← sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  congr 1
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

lemma factor_int (hn : 0 < n) (v : Fin n → ι → ℂ) :
    Integrable (fun x => ∏ i, fieldFactor n (v i) x) := by
  simp_rw [factor_collect hn]
  exact (gaussLin_int _).mul_const _

lemma factor_average (hn : 0 < n) (v : Fin n → ι → ℂ) :
    (∫ x, ∏ i, fieldFactor n (v i) x) =
      (gaussBase:ℂ)^(Fintype.card ι) *
        ∏ e : Edge n, Complex.exp (bil (v e.val.1) (v e.val.2)) := by
  simp_rw [factor_collect hn]
  rw [integral_mul_const,gaussLin_eq,mul_assoc,← Complex.exp_add,← Complex.exp_sum,bil_diag]
  congr 2
  ring

end

section
variable {ι X : Type} [Fintype ι] [Fintype X]

def linWeights (w : Fin n → X → ℂ) (v : Fin n → X → ι → ℂ)
    (g : ι → ℝ) (i : Fin n) (a : X) := w i a * fieldFactor n (v i a) g

def remEdge (v : Fin n → X → ι → ℂ) (e : Edge n) (a b : X) :=
  residue (bil (v e.val.1 a) (v e.val.2 b))

lemma corrected_expand (w : Fin n → X → ℂ) (v : Fin n → X → ι → ℂ)
    (g : ι → ℝ) :
    corrected (linWeights w v g) (remEdge v) =
      ∑ x : Fin n → X, (∏ i, w i (x i)) * (∏ i, fieldFactor n (v i (x i)) g) *
        ∏ e, (1+remEdge v e (x e.val.1) (x e.val.2)) := by
  simp only [corrected,blend,linWeights,prod_mul_distrib]

lemma corrected_int (hn : 0 < n) (w : Fin n → X → ℂ) (v : Fin n → X → ι → ℂ) :
    Integrable (fun g => corrected (linWeights w v g) (remEdge v)) := by
  simp_rw [corrected_expand]
  exact integrable_finsetSum _ (fun x _ =>
    ((factor_int hn (fun i => v i (x i))).const_mul _).mul_const _)

theorem decouple (hn : 0 < n) (w : Fin n → X → ℂ) (v : Fin n → X → ι → ℂ) :
    (∫ g, corrected (linWeights w v g) (remEdge v)) =
      (gaussBase:ℂ)^(Fintype.card ι) * blend w (fun x =>
        ∏ e : Edge n, (1 + bil (v e.val.1 (x e.val.1)) (v e.val.2 (x e.val.2)))) := by
  simp_rw [corrected_expand]
  rw [integral_finsetSum _ (fun x _ =>
    ((factor_int hn (fun i => v i (x i))).const_mul _).mul_const _),blend,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_mul_const,integral_const_mul,factor_average hn (fun i => v i (x i))]
  rw [← mul_assoc (∏ i, w i (x i)),mul_assoc, mul_comm
    (∏ e, Complex.exp _) _,← prod_mul_distrib]
  simp only [remEdge,restore]
  ring

end

abbrev Ballot (m k : ℕ) := Ax m → Fin k → Bool
abbrev Panel (m k n : ℕ) := Ax m × Fin k ↪ Fin n

def Panel.atSite (s : Panel m k n) (j : Ax m) (t : Fin k) := s (j,t)

def passed (a : Ballot m k) : Prop := ∀ j, 2 * minusCount (a j) < k
instance passedDec (a : Ballot m k) : Decidable (passed a) := by unfold passed; infer_instance

def vote (j : Ax m) (b : Bool) (x : Grid m N) := (1 + signBit b * phase (x j)) / 2
def ballotFactor (s : Panel m k n) (a : Ballot m k) (i : Fin n) (x : Grid m N) :=
  ∏ j : Ax m, ∏ t : Fin k, if s (j,t) = i then vote j (a j t) x else 1

lemma ballot_site (s : Panel m k n) (a : Ballot m k) (j : Ax m) (t : Fin k)
    (x : Grid m N) :
    ballotFactor s a (s (j,t)) x = vote j (a j t) x := by
  unfold ballotFactor
  simp only [EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq]
  rw [prod_eq_single j]
  · simp
  · intro i _ hi; simp [hi]
  · simp

lemma ballot_away (s : Panel m k n) (a : Ballot m k) {i : Fin n} (hi : i ∉ Set.range s)
    (x : Grid m N) : ballotFactor s a i x = 1 :=
  prod_eq_one fun j _ => prod_eq_one fun t _ => if_neg fun h => hi ⟨(j,t), h⟩

lemma ballot_sites (s : Panel m k n) (a : Ballot m k) (θ : Fin n → Grid m N) :
    (∏ i, ballotFactor s a i (θ i)) =
      ∏ j, voteTerm (fun t => phase (θ (s (j,t)) j)) (a j) := by
  unfold ballotFactor
  rw [Finset.prod_comm]
  refine prod_congr rfl fun j _ => ?_
  rw [Finset.prod_comm]
  simp [voteTerm,vote]

lemma chosen_expand (s : Panel m k n) (θ : Fin n → Grid m N) :
    chosen (Panel.atSite s) θ =
      ∑ a : Ballot m k, if passed a then ∏ i, ballotFactor s a i (θ i) else 0 := by
  unfold chosen majority
  rw [Fintype.prod_sum (fun (j : Ax m) (v : Fin k → Bool) =>
    if 2*minusCount v < Fintype.card (Fin k) then voteTerm (fun t => phase (θ (s.atSite j t) j)) v else 0)]
  refine sum_congr rfl fun a _ => ?_
  rw [ballot_sites]
  simp only [Fintype.card_fin,Panel.atSite,passed]
  rw [Fintype.prod_ite_zero]

lemma all_expand (s : Panel m k n) (θ : Fin n → Grid m N) :
    ∑ a : Ballot m k, ∏ i, ballotFactor s a i (θ i) = 1 := by
  simp_rw [ballot_sites]
  rw [← Fintype.prod_sum (fun j (v : Fin k → Bool) =>
    voteTerm (fun t => phase (θ (s (j,t)) j)) v)]
  refine prod_eq_one fun j _ => ?_
  exact vote_total (fun t => phase (θ (s (j,t)) j))

lemma orient_prod {n : ℕ} {M : Type*} [CommMonoid M] (f : Fin n → Fin n → M) :
    (∏ e : Edge n, (f e.val.1 e.val.2 * f e.val.2 e.val.1)) =
      ∏ i, ∏ j, if i = j then 1 else f i j := by
  let S := (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  have H (g : Fin n → Fin n → M) :
      ∏ e : Edge n, g e.val.1 e.val.2 = ∏ i, ∏ j, if i < j then g i j else 1 := by
    have h : ∀ p : Fin n × Fin n, p ∈ S ↔ p.1 < p.2 := by simp [S]
    rw [← prod_subtype S h (fun p => g p.1 p.2)]
    simp only [S, prod_filter, Fintype.prod_prod_type]
  rw [prod_mul_distrib, H f, H (fun i j => f j i)]
  conv_lhs => rhs; rw [Finset.prod_comm]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij|hij|hij
  · simp [hij,hij.not_gt,hij.ne]
  · subst j; simp
  · simp [hij,hij.not_gt,hij.ne']


section
variable {X : Type}

def presentAt (a : Option X) (f : X → ℂ) := a.elim 1 f

lemma orient_groups (τ : Fin n → Option X) (f : Fin n → ℂ) (R : Fin n → X → ℂ) :
    let L (i j : Fin n) := if (τ i).isSome then (1:ℂ) else
      f i * presentAt (τ j) (R i)
    (∏ e : Edge n, L e.val.1 e.val.2 * L e.val.2 e.val.1) =
      ∏ i, if (τ i).isSome then 1 else f i^(n-1) * ∏ j, presentAt (τ j) (R i) := by
  dsimp only
  rw [orient_prod (fun i j => if (τ i).isSome then (1:ℂ) else f i * presentAt (τ j) (R i))]
  refine prod_congr rfl fun i _ => ?_
  cases hi : τ i with
  | some => simp
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    have he (j : Fin n) :
        (if i=j then (1:ℂ) else f i * presentAt (τ j) (R i)) =
        (if j≠i then f i else 1) * presentAt (τ j) (R i) := by
      by_cases h : i=j
      · subst j; simp [hi,presentAt]
      · simp [h,Ne.symm h]
    simp_rw [he]
    rw [prod_mul_distrib,← prod_filter,filter_ne',prod_const,card_erase_of_mem (mem_univ i),
      card_univ,Fintype.card_fin]

end

section
variable {X : Type} {ι : Type} [Fintype ι]

def pinned (F : X → X → ℂ) (a b : Option X) :=
  presentAt a (fun x => presentAt b (F x))

def steer (F : X → X → ℂ) (f : X → ℂ) (a : Option X) (x : X) (b : Option X) :=
  if a.isSome then (1:ℂ) else f x * presentAt b (fun y => F x y / f x)

def fieldCut (v : X → ι → ℂ) (a : Option X) (x : X) : ι → ℂ :=
  if a.isSome then 0 else v x

def permitted (f : X → ℂ) (x : X) (a : Option X) :=
  match a with
  | none => f x ≠ 0
  | some y => x = y

lemma split_one (F : X → X → ℂ) (f : X → ℂ) (v : X → ι → ℂ)
    (hF : ∀ x y, F x y = F y x)
    (hf : ∀ x y, f x ≠ 0 → f y ≠ 0 → F x y = f x * f y * (1+bil (v x) (v y)))
    {x y : X} {a b : Option X} (hx : permitted f x a) (hy : permitted f y b) :
    F x y = pinned F a b * (steer F f a x b * steer F f b y a) *
      (1+bil (fieldCut v a x) (fieldCut v b y)) := by
  cases a <;> cases b <;> simp only [permitted] at hx hy
  · simpa [pinned,presentAt,steer,fieldCut] using hf x y hx hy
  · subst y
    simp [pinned,presentAt,steer,fieldCut,bil]
    field_simp
  · subst x
    rw [hF]
    simp [pinned,presentAt,steer,fieldCut,bil]
    field_simp
  · subst x; subst y
    simp [pinned,presentAt,steer,fieldCut,bil]

end

section
variable {X : Type} {ι : Type} [Fintype ι]

def pinProd (F : X → X → ℂ) (τ : Fin n → Option X) :=
  ∏ e : Edge n, pinned F (τ e.val.1) (τ e.val.2)

def externalField (F : X → X → ℂ) (f : X → ℂ) (τ : Fin n → Option X) (x : X) :=
  ∏ j, presentAt (τ j) (fun y => F x y / f x)

def amplitude (F : X → X → ℂ) (f : X → ℂ) (τ : Fin n → Option X) (i : Fin n) (x : X) :=
  if (τ i).isSome then (1:ℂ) else f x^(n-1)*externalField F f τ x

lemma split_edges (F : X → X → ℂ) (f : X → ℂ) (v : X → ι → ℂ)
    (hF : ∀ x y, F x y = F y x)
    (hf : ∀ x y, f x ≠ 0 → f y ≠ 0 → F x y = f x * f y * (1+bil (v x) (v y)))
    (τ : Fin n → Option X) (x : Fin n → X) (hx : ∀ i, permitted f (x i) (τ i)) :
    (∏ e : Edge n, F (x e.val.1) (x e.val.2)) =
    pinProd F τ * (∏ i, amplitude F f τ i (x i)) *
      ∏ e : Edge n, (1+bil (fieldCut v (τ e.val.1) (x e.val.1))
        (fieldCut v (τ e.val.2) (x e.val.2))) := by
  have he := orient_groups τ (fun i => f (x i)) (fun i y => F (x i) y / f (x i))
  simp_rw [fun i j => split_one F f v hF hf (hx i) (hx j)]
  rw [prod_mul_distrib,prod_mul_distrib]
  exact congrArg (fun z => pinProd F τ * z * ∏ e : Edge n, (1+bil
    (fieldCut v (τ e.val.1) (x e.val.1)) (fieldCut v (τ e.val.2) (x e.val.2)))) he

end

section
variable {X : Type} [Fintype X] [DecidableEq X] {ι : Type} [Fintype ι]

def cutWeight (F : X → X → ℂ) (f : X → ℂ) (τ : Fin n → Option X) (tag : X → Option X)
    (w : Fin n → X → ℂ) (i : Fin n) (x : X) :=
  if tag x = τ i then w i x * amplitude F f τ i x else 0

def cutVector (v : X → ι → ℂ) (τ : Fin n → Option X) (i : Fin n) (x : X) :=
  fieldCut v (τ i) x

lemma pin_sum (F : X → X → ℂ) (f : X → ℂ) (v : X → ι → ℂ)
    (hF : ∀ x y, F x y = F y x)
    (hf : ∀ x y, f x ≠ 0 → f y ≠ 0 → F x y = f x * f y * (1+bil (v x) (v y)))
    (τ : Fin n → Option X) (tag : X → Option X)
    (ht : ∀ x, permitted f x (tag x)) (w : Fin n → X → ℂ) :
    (∑ x : Fin n → X, if (fun i => tag (x i)) = τ then
      (∏ i, w i (x i)) * ∏ e : Edge n, F (x e.val.1) (x e.val.2) else 0) =
    pinProd F τ * blend (cutWeight F f τ tag w) (fun x =>
      ∏ e : Edge n, (1 + bil (cutVector v τ e.val.1 (x e.val.1))
        (cutVector v τ e.val.2 (x e.val.2)))) := by
  rw [blend,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [cutWeight,cutVector,Fintype.prod_ite_zero,funext_iff]
  split
  · rename_i h
    have hx (i) : permitted f (x i) (τ i) := h i ▸ ht (x i)
    rw [split_edges F f v hF hf τ x hx,prod_mul_distrib]
    ring
  · simp

end

section
variable {X : Type} [Fintype X] [DecidableEq X] {ι : Type} [Fintype ι]

def pinnedIntegrand (F : X → X → ℂ) (f : X → ℂ) (v : X → ι → ℂ)
    (τ : Fin n → Option X) (tag : X → Option X)
    (w : Fin n → X → ℂ) (g : ι → ℝ) :=
  pinProd F τ * corrected
    (linWeights (cutWeight F f τ tag w) (cutVector v τ) g) (remEdge (cutVector v τ))

lemma pinned_int (hn : 0 < n) (F : X → X → ℂ) (f : X → ℂ) (v : X → ι → ℂ)
    (τ : Fin n → Option X) (tag : X → Option X)
    (w : Fin n → X → ℂ) :
    Integrable (pinnedIntegrand F f v τ tag w) :=
  (corrected_int hn (cutWeight F f τ tag w) (cutVector v τ)).const_mul _

lemma pinned_eq (hn : 0 < n) (F : X → X → ℂ) (f : X → ℂ) (v : X → ι → ℂ)
    (hF : ∀ x y, F x y = F y x)
    (hf : ∀ x y, f x ≠ 0 → f y ≠ 0 → F x y = f x * f y * (1+bil (v x) (v y)))
    (τ : Fin n → Option X) (tag : X → Option X)
    (ht : ∀ x, permitted f x (tag x)) (w : Fin n → X → ℂ) :
    (∫ g, pinnedIntegrand F f v τ tag w g) =
    (gaussBase:ℂ)^(Fintype.card ι) *
    ∑ x : Fin n → X, if (fun i => tag (x i)) = τ then
      (∏ i, w i (x i)) * ∏ e : Edge n, F (x e.val.1) (x e.val.2) else 0 := by
  unfold pinnedIntegrand
  rw [pin_sum F f v hF hf τ tag ht, integral_const_mul,decouple hn,mul_left_comm]

end

abbrev Spot (m n : ℕ) := Grid m (n+1)
abbrev Pins (m n : ℕ) := Fin n → Option (Spot m n)

structure Frame (m n : ℕ) where
  D : ℕ
  h : ℕ
  T : ℝ
  dim : m ≤ 2
  large : 8 ≤ n
  mark : 0 < h
  slack : h+h ≤ D
  host : D < n-1
  pos : 1 ≤ T
  small : 24*T ≤ ((n-1:ℕ):ℝ)

namespace Frame

variable (a : Frame m n)

def p := a.D / ((n-1:ℕ):ℝ)
def b := a.h / (a.D:ℝ)
def massOne := siteMass m (n-1) a.D a.h
def cost (x : Spot m n) := stress (n-1) a.D a.h (cube x)
def barrier (τ : Pins m n) := ∑ i, (τ i).elim 0 a.cost
def good (x : Spot m n) := a.cost x ≤ a.T
instance goodDec (x : Spot m n) : Decidable (a.good x) := by unfold good; infer_instance
def tag (x : Spot m n) := if a.good x then none else some x
def edgeLaw (x y : Spot m n) := charLaw a.p a.b (cube x * cube y)
def law (x : Spot m n) := if a.good x then charLaw a.p a.b (cube x) else (0:ℂ)
def vec (x : Spot m n) : Modes m → ℂ :=
  if a.good x then contrast a.p a.b (cube x) else 0
def base (x : Spot m n) := weight a.D a.h x / (a.massOne:ℂ)

lemma p_spec : a.p ∈ Set.Icc (0:ℝ) 1 :=
  (freq_range a.mark a.slack a.host).1
lemma b_spec : a.b ∈ Set.Icc (0:ℝ) (1/2) :=
  (freq_range a.mark a.slack a.host).2
lemma b_unit : a.b ∈ Set.Icc (0:ℝ) 1 := ⟨a.b_spec.1,by linarith [a.b_spec.2]⟩
lemma mark_lt : a.h < a.D := by have := a.mark; have := a.slack; omega
lemma mass_pos : 0 < a.massOne := siteMass_pos m a.mark a.mark_lt a.host

lemma cost_nn (x : Spot m n) : 0 ≤ a.cost x :=
  mul_nonneg (Nat.cast_nonneg _) (energy_nn a.p_spec a.b_spec.1 _)

lemma good_energy {x : Spot m n} (hx : a.good x) : energy a.p a.b (cube x) ≤ 1/24 := by
  have hn : 0 < ((n-1:ℕ):ℝ) := by have := a.large; exact_mod_cast (show 0 < n-1 by omega)
  apply le_of_mul_le_mul_left _ hn
  change ((n-1:ℕ):ℝ) * energy a.p a.b (cube x) ≤ a.T at hx
  linarith only [hx,a.small]

lemma law_lower {x : Spot m n} (hx : a.good x) : 1/2 ≤ ‖charLaw a.p a.b (cube x)‖ := by
  have h := (variance_bounds a.p_spec a.b_spec a.dim (cube_unit x)).2
  nlinarith [a.good_energy hx,norm_nonneg (charLaw a.p a.b (cube x))]

lemma permit (x : Spot m n) : permitted a.law x (a.tag x) := by
  by_cases hx : a.good x
  · simp only [tag,hx,if_true,permitted,law]
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (a.law_lower hx))
  · simp [permitted,tag,hx]

end Frame

namespace Frame

variable (a : Frame m n)

lemma edge_symm (x y : Spot m n) : a.edgeLaw x y = a.edgeLaw y x := by
  unfold edgeLaw; rw [mul_comm]

lemma edge_split (x y : Spot m n) (hx : a.law x ≠ 0) (hy : a.law y ≠ 0) :
    a.edgeLaw x y = a.law x * a.law y * (1 + bil (a.vec x) (a.vec y)) := by
  have gx : a.good x := by by_contra h; simp [law,h] at hx
  have gy : a.good y := by by_contra h; simp [law,h] at hy
  simp only [edgeLaw,law,gx,gy,if_true,vec,bil,contrast] at hx hy ⊢
  rw [spectral a.p_spec a.b_unit,mul_add,mul_one,mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  field_simp

lemma vec_cost (x : Spot m n) :
    ((n-1:ℕ):ℝ) * sizeSq (a.vec x) ≤ 6 * a.cost x := by
  by_cases hx : a.good x
  · rw [vec,if_pos hx]
    have h := a.law_lower hx
    have hn := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) h)
    have ht := contrast_size a.p_spec a.b_unit (cube_unit x) hn
    have hv := (variance_bounds a.p_spec a.b_spec a.dim (cube_unit x)).2
    have hu : 1/2 ≤ ‖charLaw a.p a.b (cube x)‖^2 := by linarith [a.good_energy hx]
    have hh : sizeSq (contrast a.p a.b (cube x)) ≤ 6 * energy a.p a.b (cube x) := by
      linarith only [ht,hv,mul_le_mul_of_nonneg_right hu (sizeSq_pos (contrast a.p a.b (cube x)))]
    change _ ≤ 6 * (((n-1:ℕ):ℝ)*energy a.p a.b (cube x))
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (n-1))]
  · simp [vec,hx,sizeSq,a.cost_nn]

lemma vec_small (x : Spot m n) : sizeSq (a.vec x) ≤ 1 := by
  by_cases hx : a.good x
  · have h : 0 < ((n-1:ℕ):ℝ) := by have := a.large; exact_mod_cast (show 0 < n-1 by omega)
    apply le_of_mul_le_mul_left _ h
    linarith only [a.vec_cost x,a.small,show a.cost x ≤ a.T from hx,h]
  · simp [vec,hx,sizeSq]

end Frame

namespace Frame
variable (a : Frame m n)

def integrand (τ : Pins m n) (P : Fin n → Spot m n → ℂ) :=
  pinnedIntegrand a.edgeLaw a.law a.vec τ a.tag (fun i x => a.base x * P i x)

def key (θ : Fin n → Spot m n) : Pins m n := fun i => a.tag (θ i)

def network (θ : Fin n → Spot m n) :=
  kernel a.D a.h a.p a.b θ / (a.massOne:ℂ)^n

lemma integrable (τ : Pins m n) (P : Fin n → Spot m n → ℂ) : Integrable (a.integrand τ P) :=
  pinned_int (by have := a.large; omega : 0<n) _ _ _ _ _ _

lemma integrate (τ : Pins m n) (P : Fin n → Spot m n → ℂ) :
    (∫ g, a.integrand τ P g) =
    (gaussBase:ℂ)^(Fintype.card (Modes m)) *
    ∑ θ : Fin n → Spot m n, if a.key θ = τ then
      a.network θ * ∏ i, P i (θ i) else 0 := by
  unfold integrand
  rw [pinned_eq (by have := a.large; omega : 0<n) _ _ _ a.edge_symm a.edge_split _ _ a.permit]
  congr 1
  refine sum_congr rfl fun θ _ => ?_
  unfold key network kernel
  split
  · simp only [base,edgeLaw,prod_mul_distrib,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
    ring
  · rfl

def screened (s : Panel m k n) (τ : Pins m n) (g : Modes m → ℝ) :=
  ∑ d : Ballot m k, if passed d then a.integrand τ (ballotFactor s d) g else 0

lemma screen_int (s : Panel m k n) (τ : Pins m n) :
    Integrable (a.screened s τ) := by
  unfold screened
  apply integrable_finsetSum
  intro d _
  by_cases h : passed d
  · simp only [h,if_true]; exact a.integrable _ _
  · simp only [h,if_false]; exact integrable_zero _ _ _

lemma screen_eq (s : Panel m k n) (τ : Pins m n) :
    (∫ g, a.screened s τ g) =
      (gaussBase:ℂ)^(Fintype.card (Modes m)) *
      ∑ θ : Fin n → Spot m n, if a.key θ = τ then a.network θ * chosen s.atSite θ else 0 := by
  unfold screened
  rw [integral_finsetSum]
  · have he (d : Ballot m k) :
        (∫ g, if passed d then a.integrand τ (ballotFactor s d) g else 0) =
        (gaussBase:ℂ)^(Fintype.card (Modes m)) *
        ∑ θ : Fin n → Spot m n, if a.key θ = τ then
          a.network θ * (if passed d then ∏ i, ballotFactor s d i (θ i) else 0) else 0 := by
      by_cases h : passed d
      · simp only [h,if_true]; exact a.integrate _ _
      · simp [h]
    simp_rw [he]
    rw [← mul_sum,sum_comm]
    congr 1
    refine sum_congr rfl fun θ _ => ?_
    by_cases h : a.key θ = τ
    · simp only [h,if_true,← mul_sum,chosen_expand]
    · simp [h]
  · intro d _
    by_cases h : passed d
    · simp only [h,if_true]; exact a.integrable _ _
    · simp only [h,if_false]; exact integrable_zero _ _ _

end Frame

namespace Frame
variable (a : Frame m n)


lemma barrier_le (θ : Fin n → Spot m n) :
    a.barrier (a.key θ) ≤ loadGap (n-1) a.p a.b (angles θ) 1 := by
  rw [barrier,loadGap,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← energy_eq]
  change ((a.tag (θ i)).elim 0 a.cost) ≤ a.cost (θ i)
  rw [tag]
  split
  · exact a.cost_nn _
  · exact le_rfl

lemma grouped (s : Panel m k n) (S : Finset (Pins m n)) :
    (∫ g, ∑ τ ∈ S, a.screened s τ g) =
    (gaussBase:ℂ)^(Fintype.card (Modes m)) *
      ∑ θ ∈ univ.filter (fun θ => a.key θ ∈ S), a.network θ * chosen s.atSite θ := by
  rw [integral_finsetSum _ (fun τ _ => a.screen_int s τ)]
  simp_rw [a.screen_eq]
  rw [← mul_sum,sum_comm,sum_filter]
  congr 1
  refine sum_congr rfl fun θ _ => ?_
  rw [sum_ite_eq]
  split_ifs <;> rfl


def allowed (k : ℕ) (r : ℝ) :=
  (univ.image a.key).filter (fun τ => a.barrier τ ≤ farLimit m n k r)

def kept (s : Panel m k n) (r : ℝ) (g : Modes m → ℝ) :=
  ∑ τ ∈ a.allowed k r, a.screened s τ g

lemma kept_int (s : Panel m k n) (r : ℝ) : Integrable (a.kept s r) :=
  integrable_finsetSum _ (fun τ _ => a.screen_int s τ)

def omitted (s : Panel m k n) (r : ℝ) :=
  ∑ θ ∈ univ.filter (fun θ => a.key θ ∉ a.allowed k r), a.network θ * chosen s.atSite θ

theorem exact_ratio (s : Panel m k n) (r : ℝ) (hk : Odd k)
    (hd : Even (n*a.D)) (hh : Even (n*a.h)) :
    (gaussBase:ℂ)^(Fintype.card (Modes m)) * (scaled m n a.D a.h:ℂ) =
    (2:ℂ)^(m+1) * ((∫ g, a.kept s r g) +
      (gaussBase:ℂ)^(Fintype.card (Modes m)) * a.omitted s r) := by
  unfold kept
  rw [a.grouped,omitted,← mul_add, sum_filter_add_sum_filter_not]
  have hd' := a.host
  have hh' := a.mark_lt
  have he := filtered_eq hd hh (Nat.lt_succ_self n)
    (by omega : a.D<n+1) (by omega : a.h<n+1) a.p a.b s.atSite hk
  have hsc : (scaled m n a.D a.h:ℂ) =
      (likelihood m n a.D a.h a.p a.b:ℂ) / (a.massOne:ℂ)^n := by
    rw [scaled,Complex.ofReal_div,Complex.ofReal_pow]
    rfl
  rw [hsc,he]
  simp only [network,div_mul_eq_mul_div,← sum_div]
  ring

theorem omit_bound (s : Panel m k n) {r : ℝ} (hr : 0 ≤ r) :
    ‖a.omitted s r‖ ≤ ((2:ℝ)^k)^(m+1) * Real.exp (-r*k) *
      (2^(m+1) * (27648^(m+1))^n) := by
  have hs (j : Ax m) : Function.Injective (s.atSite j) :=
    fun _ _ h => (Prod.mk.inj (s.injective h)).2
  let S := univ.filter (fun θ => a.key θ ∉ a.allowed k r)
  have hf (θ) (hθ : θ ∈ S) :
      farLimit m n k r < loadGap (n-1) a.p a.b (angles θ) 1 := by
    apply lt_of_lt_of_le _ (a.barrier_le θ)
    have he := (mem_filter.mp hθ).2
    exact lt_of_not_ge fun h => he (mem_filter.mpr ⟨mem_image_of_mem a.key (mem_univ θ),h⟩)
  have h := far_sum a.large a.dim (Nat.sub_le n 1) a.mark a.slack a.host
    (show n-1 ≤ n+1 by omega) hr hs S hf
  simp only [omitted,network,div_mul_eq_mul_div,← sum_div,norm_div,norm_pow,
    Complex.norm_of_nonneg a.mass_pos.le]
  rw [div_le_iff₀ (pow_pos a.mass_pos n)]
  refine le_trans h ?_
  rw [mul_pow (27648^_)]
  unfold massOne
  exact le_of_eq (by ring)

end Frame

section
variable {ι : Type} [Fintype ι]

def shiftBy (n : ℕ) (g : ι → ℝ) : ι → ℝ := fun i => g i / n

lemma bil_re (v w : ι → ℂ) : (bil v w).re = ∑ i, (v i * w i).re := by
  simp [bil,Complex.re_sum]

lemma field_real (hn : 0<n) (v : ι → ℂ) (g : ι → ℝ) :
    (bil (embed g) v - bil (embed g) (embed g)/(2*n)).re =
    (n:ℝ)/2 * (sizeSq v - sizeSq (v - embed (shiftBy n g))) := by
  rw [bil,bil, sum_div, ← sum_sub_distrib, Complex.re_sum, sizeSq, sizeSq, ← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : (0:ℝ) < n := by exact_mod_cast hn
  simp only [embed,shiftBy,Pi.sub_apply,Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im, Complex.mul_re,
    Complex.div_re,show (2:ℂ).re=2 by norm_num, show (2:ℂ).im=0 by norm_num, Complex.natCast_re, Complex.natCast_im,
    Complex.mul_im]
  field_simp
  ring

lemma bil_self_re (v : ι → ℂ) : -(sizeSq v) ≤ (bil v v).re := by
  rw [bil_re,sizeSq,← sum_neg_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]
  nlinarith [sq_nonneg (v i).re]


lemma factor_decay (hn : 0<n) (v : ι → ℂ) (g : ι → ℝ) :
    ‖fieldFactor n v g‖ ≤ Real.exp
      ((n:ℝ)/2 * (sizeSq v - sizeSq (v - embed (shiftBy n g))) + sizeSq v/2) := by
  rw [fieldFactor,Complex.norm_exp,Real.exp_le_exp,sub_right_comm,
    Complex.sub_re,field_real hn,Complex.div_ofNat_re]
  linarith only [bil_self_re v]

lemma star_decay (hn : 0<n) (v : ι → ℂ) (g : ι → ℝ) {f : ℂ}
    (hf : ‖f‖^2 * (1+sizeSq v) = 1) :
    ‖f‖^(n-1) * ‖fieldFactor n v g‖ ≤ Real.exp
      (sizeSq v + (n:ℝ)/2 * sizeSq v ^ 2 -
        (n:ℝ)/2 * sizeSq (v - embed (shiftBy n g))) := by
  have h : ‖f‖ ≤ Real.exp ((-sizeSq v + sizeSq v ^ 2)/2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    have he : ‖f‖^2 ≤ 1 := by nlinarith [sizeSq_pos v]
    linarith only [sq_nonneg (‖f‖-1),hf,congrArg (· * sizeSq v) hf,
      mul_le_mul_of_nonneg_right he (sq_nonneg (sizeSq v))]
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h (n-1))
    (factor_decay hn v g) (norm_nonneg _) (by positivity)) ?_
  rw [← Real.exp_nsmul,nsmul_eq_mul,Nat.cast_sub hn,Nat.cast_one,
    ← Real.exp_add,Real.exp_le_exp]
  linarith only [sq_nonneg (sizeSq v)]

end

namespace Frame
variable (a : Frame m n)

include a in
lemma npos : 0<n := by have := a.large; omega

lemma vec_limit (x : Spot m n) : (n:ℝ) * sizeSq (a.vec x) ≤ 12*a.T := by
  by_cases hx : a.good x
  · have h : (n:ℝ) ≤ 2 * ↑(n-1:ℕ) := by
      have := a.large
      exact_mod_cast (show n ≤ 2*(n-1) by omega)
    linarith only [a.vec_cost x,show a.cost x ≤ a.T from hx,
      mul_le_mul_of_nonneg_right h (sizeSq_pos (a.vec x))]
  · simp [vec,hx,sizeSq,show 0 ≤ a.T by linarith [a.pos]]

def sqGap (x : Spot m n) (g : Modes m → ℝ) :=
  (n:ℝ) * sizeSq (a.vec x - embed (shiftBy n g))

def peakGap (s : Ax m → Bool) (g : Modes m → ℝ) :=
  (n:ℝ) * sizeSq (contrast a.p a.b (signAxis s) - embed (shiftBy n g))

lemma field_point (ht : a.T^2 ≤ n) {x : Spot m n} (hx : a.good x) (g : Modes m → ℝ) :
    ‖a.law x‖^(n-1) * ‖fieldFactor n (a.vec x) g‖ ≤
      Real.exp (73 - a.sqGap x g /2) := by
  have h : ‖a.law x‖^2 * (1+sizeSq (a.vec x)) = 1 := by
    rw [law,vec,if_pos hx,if_pos hx]
    exact contrast_size a.p_spec a.b_unit (cube_unit x)
      (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (a.law_lower hx)))
  refine le_trans (star_decay a.npos _ _ h) (Real.exp_le_exp.mpr ?_)
  have hn : (0:ℝ) < n := by exact_mod_cast a.npos
  have hz := pow_le_pow_left₀ (mul_nonneg hn.le (sizeSq_pos _)) (a.vec_limit x) 2
  have hb : n * sizeSq (a.vec x)^2 ≤ (144:ℝ) := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [hz,ht]
  unfold sqGap
  linarith only [a.vec_small x,hb]


def stressAt (s : Ax m → Bool) (x : Spot m n) :=
  ((n-1:ℕ):ℝ) * radiusSq a.p a.b (cube x) (signAxis s)

lemma rounded (x : Spot m n) : ∃ s, pole (cube x) = signAxis s := by
  refine ⟨fun j => decide (¬0 ≤ (cube x j).re),?_⟩
  funext j
  unfold pole side signAxis signBit
  split <;> simp_all

lemma at_sign {x : Spot m n} (hx : a.good x) (g : Modes m → ℝ)
    {s : Ax m → Bool} (hs : pole (cube x) = signAxis s) :
    a.stressAt s x + a.peakGap s g ≤ 1202 * a.sqGap x g := by
  have he := pole_gap a.p_spec a.b_spec a.dim (cube_unit x) (a.good_energy hx) (shiftBy n g)
  rw [hs] at he
  have hn : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hq : 0 ≤ radiusSq a.p a.b (cube x) (signAxis s) :=
    sum_nonneg (fun j _ => mul_nonneg (rate_nn a.p_spec a.b_spec.1 _) (sq_nonneg _))
  rw [stressAt,peakGap,sqGap,vec,if_pos hx]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right hn hq]

end Frame

namespace Frame
variable (a : Frame m n)

def poles : Finset (Ax m → Bool) :=
  univ.filter fun s => energy a.p a.b (signAxis s) ≤ 1/6

def absSite (g : Modes m → ℝ) (x : Spot m n) :=
  ‖a.base x‖ * (‖a.law x‖^(n-1) * ‖fieldFactor n (a.vec x) g‖)

def bump (s : Ax m → Bool) (x : Spot m n) :=
  ‖weight a.D a.h x‖ * Real.exp (-(1/4808) * a.stressAt s x)

lemma bump_sum (s : Ax m → Bool) :
    (∑ x, a.bump s x) ≤ (144/(1/4808))^(m+1) * a.massOne := by
  let e : Spot m n ≃ Spot m n := ⟨flipGrid s,flipGrid s,flip_twice s,flip_twice s⟩
  have h (x : Spot m n) :
      a.bump s x = ‖weight a.D a.h (e x)‖ *
        Real.exp (-(1/4808)*stress (n-1) a.D a.h (cube (e x))) := by
    simp only [bump,stressAt,flip_radius,weight_norm]; rfl
  simp_rw [h]
  rw [Equiv.sum_comp e (fun x => ‖weight a.D a.h x‖ *
      Real.exp (-(1/4808)*stress (n-1) a.D a.h (cube x)))]
  exact envelope m (by norm_num) a.mark a.mark_lt a.host (by omega)

lemma bump_nonneg (s : Ax m → Bool) (g : Modes m → ℝ) (x : Spot m n) :
    0 ≤ Real.exp (73 - a.peakGap s g/4808) * a.bump s x :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)

lemma bump_point (ht : a.T^2 ≤ n) (g : Modes m → ℝ) (x : Spot m n) :
    a.massOne * (a.absSite g x * Real.exp (a.sqGap x g/4)) ≤
      ∑ s ∈ a.poles, Real.exp (73 - a.peakGap s g/4808) * a.bump s x := by
  by_cases hx : a.good x
  · obtain ⟨s,hs⟩ := rounded x
    have hmem : s ∈ a.poles := by
      rw [poles,mem_filter]
      refine ⟨mem_univ _,?_⟩
      rw [← hs]
      linarith only [energy_pole a.p_spec a.b_spec.1 (cube x),a.good_energy hx]
    refine le_trans ?_ (single_le_sum (f:=fun s => Real.exp (73 - a.peakGap s g/4808) *
      a.bump s x) (fun s _ => a.bump_nonneg s g x) hmem)
    rw [absSite,base,norm_div,Complex.norm_of_nonneg a.mass_pos.le,bump,
      ← mul_assoc,← mul_assoc,mul_div_cancel₀ _ a.mass_pos.ne',
      mul_left_comm (Real.exp _),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine le_trans (mul_le_mul_of_nonneg_right (a.field_point ht hx g) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [a.at_sign hx g hs]
  · have hn : n-1 ≠ 0 := by have := a.large; omega
    simp only [absSite,law,hx,if_false,norm_zero,zero_pow hn,zero_mul,mul_zero]
    exact sum_nonneg (fun s _ => a.bump_nonneg s g x)

lemma bump_total (ht : a.T^2 ≤ n) (g : Modes m → ℝ) :
    (∑ x, a.absSite g x * Real.exp (a.sqGap x g/4)) ≤
      ∑ s ∈ a.poles, Real.exp (73 - a.peakGap s g/4808) * (144/(1/4808))^(m+1) := by
  apply le_of_mul_le_mul_left _ a.mass_pos
  rw [mul_sum,mul_sum]
  refine le_trans (sum_le_sum (fun x _ => a.bump_point ht g x)) ?_
  rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (a.bump_sum s) (Real.exp_pos _).le) ?_
  exact le_of_eq (by ring)

end Frame

namespace Frame
variable (a : Frame m n)

lemma peak_exists (g : Modes m → ℝ) :
    ∃ s ∈ a.poles, ∀ t ∈ a.poles, a.peakGap s g ≤ a.peakGap t g := by
  have h : a.poles.Nonempty := by
    refine ⟨fun _ => false,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    norm_num [energy,signAxis,signBit,markDev]
  exact exists_min_image a.poles (fun s => a.peakGap s g) h

def nearest (g : Modes m → ℝ) := (a.peak_exists g).choose

lemma nearest_mem (g : Modes m → ℝ) : a.nearest g ∈ a.poles :=
  (a.peak_exists g).choose_spec.1

def level (g : Modes m → ℝ) := a.peakGap (a.nearest g) g

lemma level_nn (g : Modes m → ℝ) : 0 ≤ a.level g :=
  mul_nonneg (Nat.cast_nonneg _) (sizeSq_pos _)

def envelopeC (m : ℕ) := Real.exp 73 * (144/(1/4808))^(m+1) * (2:ℝ)^(m+1)

lemma field_total (ht : a.T^2 ≤ n) (g : Modes m → ℝ) :
    (∑ x, a.absSite g x * Real.exp (a.sqGap x g/4)) ≤
      envelopeC m * Real.exp (-a.level g/4808) := by
  apply (a.bump_total ht g).trans
  refine le_trans (b:=∑ _ ∈ a.poles, Real.exp (73-a.level g/4808) *
    (144/(1/4808))^(m+1)) (sum_le_sum fun s hs => ?_) ?_
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Real.exp_le_exp.mpr (sub_le_sub_left
      (div_le_div_of_nonneg_right ((a.peak_exists g).choose_spec.2 s hs) (by norm_num)) _)
  · rw [sum_const,nsmul_eq_mul]
    have hc : (a.poles.card:ℝ) ≤ 2^(m+1) := by
      exact_mod_cast (show a.poles.card ≤ 2^(m+1) by
        simpa [Ax] using card_le_univ a.poles)
    refine le_trans (mul_le_mul_of_nonneg_right hc (by positivity)) ?_
    rw [envelopeC,sub_eq_add_neg,Real.exp_add,neg_div]
    exact le_of_eq (by ring)

end Frame

section
variable {ι : Type}

lemma prod_perturb (s : Finset ι) (f g : ι → ℂ) (e : ι → ℝ)
    (hg : ∀ i, ‖g i‖ ≤ 1) (he : ∀ i, ‖f i-g i‖ ≤ e i) :
    ‖∏ i ∈ s, f i‖ ≤ Real.exp (∑ i ∈ s, e i) ∧
    ‖(∏ i ∈ s, f i)-(∏ i ∈ s, g i)‖ ≤ Real.exp (∑ i ∈ s, e i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi,Real.exp_add]
    have hh : 1+e i ≤ Real.exp (e i) := by linarith [Real.add_one_le_exp (e i)]
    have hf : ‖f i‖ ≤ Real.exp (e i) := by
      linarith only [hh,he i,hg i,norm_le_norm_sub_add (f i) (g i)]
    constructor
    · rw [norm_mul]
      exact mul_le_mul hf ih.1 (norm_nonneg _) (Real.exp_pos _).le
    · rw [show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
        (f i - g i)*(∏ j ∈ s, f j) + g i*((∏ j ∈ s, f j)-(∏ j ∈ s, g j)) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul]
      have he0 := (norm_nonneg _).trans (he i)
      have ha := mul_le_mul (he i) ih.1 (norm_nonneg _) he0
      have hb := (mul_le_of_le_one_left (norm_nonneg _) (hg i)).trans ih.2
      linarith only [ha,hb,mul_le_mul_of_nonneg_right hh (Real.exp_pos (∑ j ∈ s, e j)).le]

end

namespace Frame
variable (a : Frame m n)

def radius (x : Spot m n) := Real.sqrt (a.cost x)
def wave (x : Spot m n) := charLaw a.p a.b (cube x)
def response (τ : Pins m n) := externalField a.edgeLaw a.law τ
def waveProd (τ : Pins m n) := ∏ i, presentAt (τ i) a.wave
def slope (τ : Pins m n) := 6 * (∑ i, (τ i).elim 0 a.radius) / ((n-1:ℕ):ℝ)

include a in
lemma Mpos : 0 < ((n-1:ℕ):ℝ) := by
  have hn := a.large
  exact_mod_cast (by omega : 0 < n-1)

lemma wave_bound (x : Spot m n) : ‖a.wave x‖ ≤ 1 := by
  apply (decay_bound a.p_spec a.b_spec a.dim (cube_unit x)).trans
  exact Real.exp_le_one_iff.mpr (by linarith [energy_nn a.p_spec a.b_spec.1 (cube x)])

lemma radius_sq (x : Spot m n) : a.radius x ^ 2 = a.cost x := Real.sq_sqrt (a.cost_nn x)

lemma covariance (x y : Spot m n) :
    ‖a.edgeLaw x y - a.wave x * a.wave y‖ ≤
      3 * a.radius y / ((n-1:ℕ):ℝ) * a.radius x := by
  have hu (z : Spot m n) := (variance_bounds a.p_spec a.b_spec a.dim (cube_unit z)).2
  have hv (z : Spot m n) : 0 ≤ 1 - ‖a.wave z‖^2 := by
    nlinarith [a.wave_bound z, norm_nonneg (a.wave z)]
  have h := (covariance_sq a.p_spec a.b_unit (cube_unit x) (cube_unit y)).trans
    (mul_le_mul (hu x) (hu y) (hv y) (mul_nonneg (by norm_num) (energy_nn a.p_spec a.b_spec.1 _)))
  have hM := a.Mpos
  have hx : 0 ≤ a.radius x := Real.sqrt_nonneg _
  have hy : 0 ≤ a.radius y := Real.sqrt_nonneg _
  have he : (3 * a.radius y / ((n-1:ℕ):ℝ) * a.radius x)^2 =
      3 * energy a.p a.b (cube x) * (3 * energy a.p a.b (cube y)) := by
    rw [mul_pow,div_pow,mul_pow,a.radius_sq,a.radius_sq]
    unfold cost stress p b
    field_simp
  exact le_of_sq_le_sq (h.trans_eq he.symm) (by positivity)

lemma response_one {x : Spot m n} (hx : a.good x) (y : Spot m n) :
    ‖a.edgeLaw x y / a.law x - a.wave y‖ ≤
      6 * a.radius y / ((n-1:ℕ):ℝ) * a.radius x := by
  have h : 1/2 ≤ ‖a.wave x‖ := a.law_lower hx
  have hn := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) h
  rw [law, if_pos hx,← show a.wave x = charLaw a.p a.b (cube x) from rfl,
    div_sub' (norm_pos_iff.mp hn),norm_div,div_le_iff₀ hn]
  have hx0 : 0 ≤ a.radius x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ a.radius y := Real.sqrt_nonneg _
  refine le_trans (a.covariance x y) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left h
    (show 0 ≤ 6 * a.radius y / ((n-1:ℕ):ℝ) * a.radius x by positivity))
  exact le_of_eq (by ring)

end Frame

namespace Frame
variable (a : Frame m n)

lemma slope_nn (τ : Pins m n) : 0 ≤ a.slope τ := by
  have h (i) : 0 ≤ (τ i).elim 0 a.radius := by
    cases τ i
    · exact le_rfl
    · exact Real.sqrt_nonneg _
  exact div_nonneg (mul_nonneg (by norm_num) (sum_nonneg (fun i _ => h i))) a.Mpos.le

lemma response_bounds (τ : Pins m n) {x : Spot m n} (hx : a.good x) :
    ‖a.response τ x‖ ≤ Real.exp (a.slope τ * a.radius x) ∧
    ‖a.response τ x - a.waveProd τ‖ ≤ Real.exp (a.slope τ * a.radius x) - 1 := by
  unfold response externalField waveProd slope
  rw [mul_sum,sum_div,sum_mul]
  refine prod_perturb _ _ _ _ (fun i => ?_) (fun i => ?_)
  · cases τ i
    · exact (norm_one (α:=ℂ)).le
    · exact a.wave_bound _
  · cases τ i with
    | none => simp [presentAt]
    | some y => exact a.response_one hx y

end Frame

namespace Frame
variable (a : Frame m n)

def consistent (τ : Pins m n) := ∀ i x, τ i = some x → a.T < a.cost x

lemma wave_decay (τ : Pins m n) :
    ‖a.waveProd τ‖ ≤ Real.exp (-a.barrier τ / (24 * ((n-1:ℕ):ℝ))) := by
  rw [waveProd,norm_prod,barrier,← sum_neg_distrib,sum_div,Real.exp_sum]
  refine prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
  cases τ i with
  | none => simp [presentAt]
  | some x =>
    refine (decay_bound a.p_spec a.b_spec a.dim (cube_unit x)).trans ?_
    change _ ≤ Real.exp (-(a.cost x)/(24 * ((n-1:ℕ):ℝ)))
    have h := a.Mpos
    change _ ≤ Real.exp (-(((n-1:ℕ):ℝ)*energy a.p a.b (cube x))/(24 * ((n-1:ℕ):ℝ)))
    apply Real.exp_le_exp.mpr
    field_simp
    exact le_rfl

lemma slope_bound {τ : Pins m n} (ht : a.consistent τ) :
    ((n-1:ℕ):ℝ) * a.slope τ * Real.sqrt a.T ≤ 6 * a.barrier τ := by
  rw [slope,mul_div_cancel₀ _ a.Mpos.ne',mul_assoc,barrier,sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun i _ => ?_
  cases he : τ i with
  | none => simp
  | some x =>
    change a.radius x * Real.sqrt a.T ≤ a.cost x
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ht i x he).le)
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (a.cost_nn x))

end Frame

namespace Frame
variable (a : Frame m n)

def defects (τ : Pins m n) := univ.filter (fun i => (τ i).isSome)

lemma barrier_nn (τ : Pins m n) : 0 ≤ a.barrier τ := by
  apply sum_nonneg
  intro i _
  cases τ i
  · exact le_rfl
  · exact a.cost_nn _

lemma response_cap {C : ℝ} {τ : Pins m n} (ht : a.consistent τ)
    (hc : a.barrier τ ≤ C*((n-1:ℕ):ℝ)) {x : Spot m n} (hx : a.good x) :
    a.slope τ * a.radius x ≤ 6*C := by
  have hr : a.radius x ≤ Real.sqrt a.T := Real.sqrt_le_sqrt hx
  apply (mul_le_mul_of_nonneg_left hr (a.slope_nn τ)).trans
  apply le_of_mul_le_mul_left _ a.Mpos
  linarith only [a.slope_bound ht,hc]

lemma response_delta {C : ℝ} {τ : Pins m n} (ht : a.consistent τ)
    (hc : a.barrier τ ≤ C*((n-1:ℕ):ℝ)) {x : Spot m n} (hx : a.good x) :
    ‖a.response τ x - a.waveProd τ‖ ≤ Real.exp (6*C) * (a.slope τ * a.radius x) := by
  apply (a.response_bounds τ hx).2.trans
  have h := a.response_cap ht hc hx
  have hn : 0 ≤ a.slope τ * a.radius x := mul_nonneg (a.slope_nn _) (Real.sqrt_nonneg _)
  let u := a.slope τ * a.radius x
  have hu := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hu
  exact le_trans (by dsimp [u] at hu; linarith only [hu])
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) hn)

end Frame

section
variable {X : Type} [Fintype X] 

def marksOf (τ : Fin n → Option X) := univ.filter fun i => (τ i).isSome

lemma total_pin_weight (d : X → ℝ) (t : ℝ) :
    (∑ τ : Fin n → Option X, t^(marksOf τ).card *
      Real.exp (∑ i, (τ i).elim 0 d)) =
      (1 + t*(∑ x, Real.exp (d x)))^n := by
  let w (a : Option X) := (if a.isSome then t else 1) * Real.exp (a.elim 0 d)
  have he (τ : Fin n → Option X) :
      t^(marksOf τ).card * Real.exp (∑ i, (τ i).elim 0 d) = ∏ i, w (τ i) := by
    unfold w
    rw [prod_mul_distrib,← Real.exp_sum,← prod_filter,prod_const]
    rfl
  simp_rw [he]
  rw [← Fintype.prod_sum (fun _ : Fin n => w),prod_const,card_univ,Fintype.card_fin,
    Fintype.sum_option]
  simp [w,mul_sum]


omit [Fintype X] in
lemma no_marks (d : X → ℝ) (t : ℝ) :
    t^(marksOf (fun _ : Fin n => (none : Option X))).card *
      Real.exp (∑ _ : Fin n, (none : Option X).elim 0 d) = 1 := by
  simp [marksOf]

lemma pin_sum_except [DecidableEq X] {t : ℝ} (ht : 0 ≤ t) (d : X → ℝ)
    {B : ℝ} (hd : ∀ x, d x ≤ B) :
    (∑ τ ∈ (univ : Finset (Fin n → Option X)).erase (fun _ => none),
      t^(marksOf τ).card * Real.exp (∑ i, (τ i).elim 0 d)) ≤
      (1 + t * (Fintype.card X * Real.exp B))^n - 1 := by
  classical
  rw [sum_erase_eq_sub (mem_univ _),total_pin_weight,no_marks]
  refine sub_le_sub ?_ le_rfl
  apply pow_le_pow_left₀ (by positivity)
  have he : ∑ x, Real.exp (d x) ≤ Fintype.card X * Real.exp B := by
    simpa using sum_le_sum (s:=univ) (fun x _ => Real.exp_le_exp.mpr (hd x))
  gcongr

end

namespace Frame
variable (a : Frame m n)

def blank (m n : ℕ) : Pins m n := fun _ => none

def pinError (t c : ℝ) :=
  (1+t*(Fintype.card (Spot m n) * Real.exp (-c*a.T)))^n - 1

lemma nonblank_charge {S : Finset (Pins m n)} (hs : ∀ τ ∈ S, a.consistent τ)
    (h0 : blank m n ∉ S) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) :
    (∑ τ ∈ S, t^(defects τ).card * Real.exp (-c*a.barrier τ)) ≤ a.pinError t c := by
  let d := fun x : Spot m n => -c * max a.T (a.cost x)
  have hd (x) : d x ≤ -c*a.T :=
    mul_le_mul_of_nonpos_left (le_max_left _ _) (neg_nonpos.mpr hc)
  refine le_trans ?_ (pin_sum_except ht d hd (n:=n))
  have hsub : S ⊆ univ.erase (blank m n) := fun τ hτ =>
    mem_erase.mpr ⟨fun h => h0 (h ▸ hτ),mem_univ _⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun τ _ _ => by positivity))
  refine sum_le_sum fun τ hτ => le_of_eq ?_
  have he (i) : (τ i).elim 0 d = -c * (τ i).elim 0 a.cost := by
    cases hi : τ i with
    | none => simp
    | some x => simp [d,max_eq_right (hs τ hτ i x hi).le]
  simp only [he,← mul_sum,marksOf,defects,barrier]

lemma pinError_bound {t c : ℝ} (ht : 0 ≤ t) :
    a.pinError t c ≤
      Real.exp (n * (t * (Fintype.card (Spot m n) * Real.exp (-c*a.T)))) - 1 := by
  rw [pinError,Real.exp_nat_mul]
  refine sub_le_sub (pow_le_pow_left₀ (by positivity) ?_ n) le_rfl
  rw [add_comm]; exact Real.add_one_le_exp _

lemma grid_count :
    Fintype.card (Spot m n) = (2*(n+1))^(m+1) := by
  simp [Spot,Grid,Node,Ax]

end Frame

def cutoff (n : ℕ) := (n:ℝ)^((8:ℝ)⁻¹)

lemma cutoff_pow (n : ℕ) : cutoff n ^ 8 = (n:ℝ) := by
  simpa [cutoff] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α:=ℝ) n)
    (show (8:ℕ) ≠ 0 by decide)

lemma cutoff_grows : Tendsto cutoff atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (8:ℝ)⁻¹)).comp tendsto_natCast_atTop_atTop

lemma cutoff_admissible :
    ∀ᶠ n in atTop, 1 ≤ cutoff n ∧ 24*cutoff n ≤ ((n-1:ℕ):ℝ) ∧ cutoff n^2 ≤ (n:ℝ) := by
  filter_upwards [cutoff_grows.eventually (eventually_ge_atTop 25),eventually_ge_atTop 1] with n h hn
  have hu := pow_le_pow_right₀ (show 1 ≤ cutoff n by linarith) (show 2≤8 by decide)
  rw [cutoff_pow] at hu
  rw [Nat.cast_sub hn,Nat.cast_one]
  exact ⟨by linarith, by nlinarith, hu⟩

lemma cutoff_exp {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^k * Real.exp (-c * cutoff n)) atTop (𝓝 0) := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(8*k:ℕ)) c hc).comp cutoff_grows
  simpa only [Function.comp_def,Real.rpow_natCast,pow_mul,cutoff_pow] using he

section
variable {α : Type} {l : Filter α} {N : α → ℕ} {m : ℕ}

lemma pin_limit (a : ∀ i, Frame m (N i)) (hn : Tendsto N l atTop)
    (ht : ∀ᶠ i in l, (a i).T = cutoff (N i))
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (d : ℕ) :
    Tendsto (fun i => (a i).pinError (C*(N i:ℝ)^d) c) l (𝓝 0) := by
  have he := ((cutoff_exp hc (1+d+(m+1))).comp hn).const_mul (C*4^(m+1))
  rw [mul_zero] at he
  have hu := (Real.tendsto_exp_nhds_zero_nhds_one.comp he).sub_const 1
  rw [sub_self] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards with i
    rw [Frame.pinError]
    exact sub_nonneg.mpr (one_le_pow₀ (by
      apply le_add_of_nonneg_right
      positivity))
  · filter_upwards [ht,hn.eventually (eventually_ge_atTop 1)] with i hi hi'
    refine le_trans ((a i).pinError_bound (by positivity)) (sub_le_sub ?_ le_rfl)
    simp only [Function.comp_apply,Frame.grid_count,hi]
    apply Real.exp_le_exp.mpr
    push_cast
    have hv : 2*((N i:ℝ)+1) ≤ 4*N i := by
      linarith [show (1:ℝ) ≤ N i by exact_mod_cast hi']
    refine le_trans (b:=(N i:ℝ)*(C*(N i:ℝ)^d*((4*N i)^(m+1)*
      Real.exp (-c*cutoff (N i))))) (by gcongr) ?_
    simp only [pow_add,pow_one,mul_pow]
    exact le_of_eq (by ring)

end

namespace Frame
variable (a : Frame m n)

def density (x : Spot m n) := a.base x * a.law x ^ (n-1)
def mean (f : Spot m n → ℂ) := ∑ x, a.density x * f x
def residualMass (r : ℕ) (x : Spot m n) :=
  ‖a.base x‖ * ‖a.wave x‖^(n-1-r)
def tiny := (13824:ℝ)^(m+1) * Real.exp (-a.T/96)

lemma residual_exp {r : ℕ} (hr : r ≤ 2) :
    (∑ x, a.residualMass r x * Real.exp (a.cost x/96)) ≤ (13824:ℝ)^(m+1) := by
  have h := exp_tail a.dim a.mark a.slack a.host
    (R:=n-1-r) (by have := a.large; omega) (show n-1 ≤ n+1 by omega)
  apply le_of_mul_le_mul_right _ a.mass_pos
  rw [sum_mul]
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) h
  rw [residualMass,base,norm_div,Complex.norm_of_nonneg a.mass_pos.le,starNorm]
  unfold wave cost p b
  have := a.mass_pos
  field_simp

lemma density_le (x : Spot m n) : ‖a.density x‖ ≤ a.residualMass 0 x := by
  have h : n-1 ≠ 0 := by have := a.large; omega
  rw [density,norm_mul,norm_pow,residualMass,Nat.sub_zero]
  unfold law wave
  split
  · exact le_rfl
  · rw [norm_zero,zero_pow h,mul_zero]
    positivity

lemma density_exp :
    (∑ x, ‖a.density x‖ * Real.exp (a.cost x/96)) ≤ (13824:ℝ)^(m+1) :=
  (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (a.density_le x)
    (Real.exp_pos _).le).trans (a.residual_exp (by decide : 0≤2))

lemma compare_moment {r : ℕ} (hr : r ≤ 2) (F H : Spot m n → ℂ)
    (he : ∀ x, a.good x → a.wave x^r * F x = H x)
    (hb : ∀ x, ‖H x‖ ≤ 1) :
    ‖a.mean F - (∑ x, weight a.D a.h x * H x * a.wave x^(n-1-r)) /
       (a.massOne:ℂ)‖ ≤ a.tiny := by
  rw [mean,sum_div,← sum_sub_distrib,tiny]
  refine le_trans (norm_sum_le _ _) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (a.residual_exp hr) (Real.exp_pos _).le)
  rw [sum_mul]
  have hn : n-1 ≠ 0 := by have := a.large; omega
  refine sum_le_sum fun x _ => ?_
  have ht : 0 ≤ a.residualMass r x := by unfold residualMass; positivity
  rw [density,base,law]
  by_cases hx : a.good x
  · rw [if_pos hx, ← he x hx,show charLaw a.p a.b (cube x) = a.wave x from rfl]
    have hp : a.wave x ^ (n-1) = a.wave x ^ r * a.wave x^(n-1-r) := by
      rw [← pow_add, Nat.add_sub_of_le (by have := a.large; omega : r ≤ n-1)]
    rw [hp, show weight a.D a.h x / (a.massOne:ℂ) *
      (a.wave x^r * a.wave x^(n-1-r)) * F x =
      weight a.D a.h x * (a.wave x^r*F x) * a.wave x^(n-1-r) / a.massOne by ring,
      sub_self,norm_zero]
    positivity
  · rw [if_neg hx, zero_pow hn, mul_zero,zero_mul,zero_sub,norm_neg]
    rw [show weight a.D a.h x * H x * a.wave x^(n-1-r) / (a.massOne:ℂ) =
      a.base x * a.wave x^(n-1-r) * H x by unfold base; ring,norm_mul,norm_mul,norm_pow]
    change a.residualMass r x * _ ≤ _
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left ((hb x).trans (Real.one_le_exp
      (by unfold good at hx; linarith))) ht

end Frame

namespace Frame
variable (a : Frame m n)

lemma field_bound (x : Spot m n) (s : Modes m) : ‖field a.p a.b (cube x) s‖ ≤ 1 := by
  have he := single_le_sum (f:= fun t => ‖field a.p a.b (cube x) t‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ s)
  rw [parseval a.p_spec a.b_unit (cube_unit x)] at he
  nlinarith [sq_nonneg ‖charLaw a.p a.b (cube x)‖]

lemma feature (x : Spot m n) (hx : a.good x) (s : Modes m) :
    a.wave x * a.vec x s = field a.p a.b (cube x) s := by
  have hn := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (a.law_lower hx))
  rw [wave,vec,if_pos hx,contrast,mul_div_cancel₀ _ hn]

lemma mean_const : ‖a.mean (fun _ => 1) - 1‖ ≤ a.tiny := by
  have h := a.compare_moment (by decide : 0≤2)
    (fun _ => 1) (fun _ => 1) (fun _ _ => by simp) (fun _ => by simp)
  have he := star_mass (m:=m) (N:=n+1) (M:=n-1) (D:=a.D) (h:=a.h)
    (by omega) (by have := a.host; omega) (by have := a.host; have := a.mark_lt; omega)
  change ∑ x, weight a.D a.h x * a.wave x ^ (n-1) = (a.massOne:ℂ) at he
  have hn : (a.massOne:ℂ) ≠ 0 := by exact_mod_cast a.mass_pos.ne'
  simpa only [mul_one,Nat.sub_zero,he,div_self hn] using h

include a in
lemma Dgt : 1 < a.D := by have := a.mark; have := a.slack; omega

lemma mean_linear (s : Modes m) : ‖a.mean (fun x => a.vec x s)‖ ≤ a.tiny := by
  have h := a.compare_moment (by decide : 1≤2)
    (fun x => a.vec x s) (fun x => field a.p a.b (cube x) s)
    (fun x hx => by rw [pow_one,a.feature x hx]) (fun x => a.field_bound x s)
  have he := field_first (N:=n+1) (M:=n-1) (by omega) a.Dgt a.host a.mark a.mark_lt s
  unfold starSum at he
  unfold wave p b at h
  unfold freq at he
  rw [he,zero_div,sub_zero] at h
  exact h

lemma mean_pair (s t : Modes m) :
    ‖a.mean (fun x => a.vec x s * a.vec x t) -
      (if s=t then covEig (n-1) a.D t else 0)‖ ≤ a.tiny := by
  have h := a.compare_moment (by decide : 2≤2)
    (fun x => a.vec x s * a.vec x t)
    (fun x => field a.p a.b (cube x) s * field a.p a.b (cube x) t)
    (fun x hx => by rw [sq,mul_mul_mul_comm,a.feature x hx,a.feature x hx])
    (fun x => by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (a.field_bound x t)).trans
        (a.field_bound x s))
  have he := field_second (N:=n+1) (M:=n-1) (by omega) a.Dgt a.host a.mark a.mark_lt s t
  unfold starSum freq at he
  unfold wave p b at h
  have hn : (a.massOne:ℂ) ≠ 0 := by exact_mod_cast a.mass_pos.ne'
  rw [he] at h
  change ‖_ - (a.massOne:ℂ) * _ / (a.massOne:ℂ)‖ ≤ _ at h
  rw [mul_div_cancel_left₀ _ hn] at h
  exact h

end Frame

def absorber (C : ℝ) (k : ℕ) := (k.factorial:ℝ) * Real.exp (24*(C+1)^2)

lemma absorber_pos (C : ℝ) (k : ℕ) : 0 < absorber C k := by unfold absorber; positivity

lemma absorb_power (C : ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t^k * Real.exp (C*t) ≤ absorber C k * Real.exp (t^2/96) := by
  have he := (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp t ht k)
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [absorber,mul_comm (Real.exp t),mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by linarith [sq_nonneg (t-48*(C+1))])

namespace Frame
variable (a : Frame m n)

lemma abs_moment (C : ℝ) (k : ℕ) :
    (∑ x, ‖a.density x‖ * (a.radius x ^ k * Real.exp (C*a.radius x))) ≤
      absorber C k * (13824:ℝ)^(m+1) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a.density_exp (absorber_pos C k).le)
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm (absorber C k)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [a.radius_sq] using absorb_power C k (show 0 ≤ a.radius x from Real.sqrt_nonneg _)

end Frame

def primary (s : Modes m) := (univ.filter (fun j => s j)).card ≤ 1
instance primaryDec (s : Modes m) : Decidable (primary s) := by unfold primary; infer_instance

lemma primary_card (hm : m ≤ 2) :
    (univ.filter (fun s : Modes m => primary s)).card = m+1 := by
  interval_cases m <;> decide +kernel

def coefficient (n D : ℕ) (s : Modes m) : ℝ :=
  if primary s then -1 / ((n:ℝ)-2) else 1 / (((n:ℝ)-2)*(D-1:ℝ))

lemma coefficient_eq (hm : m ≤ 2) (hn : 8≤n) {D : ℕ} (hd : 1<D) (s : Modes m) :
    covEig (n-1) D s = (coefficient n D s : ℂ) := by
  have hn' : (n:ℂ)-2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n≠2))
  have hd' : (D:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : D≠1))
  have hn2 : ((n-1:ℕ):ℂ)-1 = (n:ℂ)-2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]; ring
  have hs : ∏ j, eigen D (s j) =
      (-1/((D:ℂ)-1))^(univ.filter (fun j => s j)).card := by
    simp only [eigen,← prod_filter,prod_const]
  have he : s = emptyMode m ↔ (univ.filter (fun j => s j)).card = 0 := by
    simp [card_eq_zero,filter_eq_empty_iff,funext_iff,emptyMode]
  have hc : (univ.filter (fun j => s j)).card ≤ 2 := by
    exact le_trans (card_filter_le _ _) (by simpa)
  rw [covEig,hs,if_congr he rfl rfl,hn2]
  unfold coefficient primaryDec primary
  generalize (univ.filter (fun j => s j)).card = k at hc ⊢
  interval_cases k <;> norm_num [eigen,hn2] <;> field_simp

lemma coefficient_bounds (hn : 8 ≤ n) {D : ℕ} (hd : 9 ≤ D) (s : Modes m) :
    -2 ≤ n * coefficient n D s ∧ n * coefficient n D s ≤ 1/4 := by
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (9:ℝ) ≤ D := by exact_mod_cast hd
  have hp : 0 < (n:ℝ)-2 := by linarith
  have hq : 0 < (D:ℝ)-1 := by linarith
  unfold coefficient
  split <;> constructor <;> field_simp <;> nlinarith


section
variable {ι X : Type} [Fintype ι] [Fintype X]

def squareWeight (g : ι → ℝ) : ℝ := ∑ i, (g i)^2

lemma embed_size (g : ι → ℝ) : sizeSq (embed g) = squareWeight g := by
  simp [sizeSq,embed,squareWeight]

lemma square_nn (g : ι → ℝ) : 0 ≤ squareWeight g := sum_nonneg fun _ _ => sq_nonneg _

lemma coord_le (g : ι → ℝ) (i : ι) : (g i)^2 ≤ squareWeight g :=
  single_le_sum (f:=fun j => (g j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

lemma first_dot (g : ι → ℝ) (w : X → ℂ) (v : X → ι → ℂ) :
    (∑ x, w x * bil (embed g) (v x)) =
      ∑ i, (g i:ℂ) * ∑ x, w x * v x i := by
  simp only [bil,embed,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma second_dot (g : ι → ℝ) (w : X → ℂ) (v : X → ι → ℂ) :
    (∑ x, w x * bil (embed g) (v x)^2) =
      ∑ i, ∑ j, ((g i:ℂ)*g j) * ∑ x, w x * (v x i * v x j) := by
  simp only [bil,embed,sq,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end

namespace Frame
variable (a : Frame m n)

def quad (g : Modes m → ℝ) := ∑ i, (g i)^2 * coefficient n a.D i
def relSize (_a : Frame m n) (g : Modes m → ℝ) := squareWeight g / (n:ℝ)

lemma rel_nn (g : Modes m → ℝ) : 0 ≤ a.relSize g :=
  div_nonneg (square_nn g) (Nat.cast_nonneg _)

lemma quad_bounds (hd : 9 ≤ a.D) (g : Modes m → ℝ) :
    -2 * a.relSize g ≤ a.quad g ∧ a.quad g ≤ a.relSize g /4 := by
  have hn : (0:ℝ) < n := by have := a.large; exact_mod_cast (show 0<n by omega)
  have hh (i : Modes m) := coefficient_bounds a.large hd i
  rw [quad,relSize,squareWeight,sum_div,mul_sum,sum_div]
  constructor <;> refine sum_le_sum fun i _ => ?_
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left (hh i).1 (sq_nonneg (g i))]
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left (hh i).2 (sq_nonneg (g i))]

def linear (g : Modes m → ℝ) (x : Spot m n) := bil (embed g) (a.vec x)

lemma linear_sq (g : Modes m → ℝ) (x : Spot m n) :
    ‖a.linear g x‖^2 ≤ 12*a.relSize g * a.cost x := by
  have ht := bil_sq (embed g) (a.vec x)
  rw [embed_size] at ht
  have hn : (0:ℝ) < n := by have := a.large; exact_mod_cast (show 0<n by omega)
  apply ht.trans
  unfold relSize
  have hv : (n:ℝ) * sizeSq (a.vec x) ≤ 12 * a.cost x := by
    have h : (n:ℝ) ≤ 2 * ↑(n-1:ℕ) := by
      have := a.large
      exact_mod_cast (show n ≤ 2*(n-1) by omega)
    linarith only [a.vec_cost x,mul_le_mul_of_nonneg_right h (sizeSq_pos (a.vec x))]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hv (square_nn g)]

lemma linear_le (g : Modes m → ℝ) (x : Spot m n) :
    ‖a.linear g x‖ ≤ 4*Real.sqrt (a.relSize g)*a.radius x := by
  have h0 := a.rel_nn g
  have h1 := a.cost_nn x
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  rw [mul_pow,mul_pow,Real.sq_sqrt h0,Real.sq_sqrt h1]
  linarith only [a.linear_sq g x, mul_nonneg h0 h1]

end Frame

namespace Frame
variable (a : Frame m n)

lemma linear_mean (g : Modes m → ℝ) (hg : a.relSize g ≤ 1) :
    ‖a.mean (a.linear g)‖ ≤ (Fintype.card (Modes m):ℝ) * ((n:ℝ) * a.tiny) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (le_trans (by decide) a.large : 1≤n)
  have h : squareWeight g ≤ n := by
    rw [relSize,div_le_one (by linarith : (0:ℝ)<n)] at hg
    exact hg
  unfold mean linear
  rw [first_dot]
  refine (norm_sum_le _ _).trans ?_
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (by nlinarith [coord_le g i,sq_abs (g i)]) (a.mean_linear i)
    (norm_nonneg _) (Nat.cast_nonneg _)

lemma square_mean (g : Modes m → ℝ) (hg : a.relSize g ≤ 1) :
    ‖a.mean (fun x => a.linear g x ^ 2) - (a.quad g:ℂ)‖ ≤
      (Fintype.card (Modes m):ℝ)^2 * ((n:ℝ) * a.tiny) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide) a.large : 0<n)
  have h : squareWeight g ≤ n := (div_le_one hn).mp hg
  have he : (a.quad g:ℂ) =
      ∑ i, ∑ j, ((g i:ℂ)*g j) * (if i=j then covEig (n-1) a.D j else 0) := by
    simp only [mul_ite,mul_zero,Fintype.sum_ite_eq,quad,Complex.ofReal_sum,
      Complex.ofReal_mul,sq,coefficient_eq a.dim a.large a.Dgt]
  unfold linear mean
  rw [second_dot,he,← sum_sub_distrib,sq,mul_assoc,← card_univ,← nsmul_eq_mul,← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← mul_sub,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  refine mul_le_mul ?_ (a.mean_pair i j) (norm_nonneg _) hn.le
  nlinarith [sq_nonneg (|g i|-|g j|),sq_abs (g i),sq_abs (g j),coord_le g i,coord_le g j]

end Frame

def taylorC (m : ℕ) := 64 * (absorber 4 3 * (13824:ℝ)^(m+1))
lemma taylor_pos (m : ℕ) : 0 < taylorC m := by
  unfold taylorC absorber
  positivity

namespace Frame
variable (a : Frame m n)

def skew (g : Modes m → ℝ) := a.mean fun x => Complex.exp (a.linear g x)
def fault := (1 + Fintype.card (Modes m)*(n:ℝ) + (Fintype.card (Modes m):ℝ)^2*n) * a.tiny

lemma taylor_error (g : Modes m → ℝ) (hg : a.relSize g ≤ 1) :
    ‖a.skew g - (a.mean (fun _ => 1) + a.mean (a.linear g)
        + a.mean (fun x => a.linear g x^2)/2)‖ ≤
      taylorC m * (Real.sqrt (a.relSize g))^3 := by
  unfold skew mean
  rw [sum_div,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [taylorC,mul_right_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (a.abs_moment 4 3) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  let z := a.linear g x
  have he : ‖Complex.exp z - (1+z+z^2/2)‖ ≤ ‖z‖^3 * Real.exp ‖z‖ := by
    simpa [sum_range_succ,Nat.factorial] using Complex.norm_exp_sub_sum_le_norm_mul_exp z 3
  have hs : Real.sqrt (a.relSize g) ≤ 1 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa⟩)
  have hx : 0 ≤ a.radius x := Real.sqrt_nonneg _
  have hl : ‖z‖ ≤ 4*a.radius x := (a.linear_le g x).trans
    (mul_le_mul_of_nonneg_right (by linarith) hx)
  rw [show a.density x * Complex.exp z - (a.density x * 1 + a.density x * z +
     a.density x * z^2 / 2) = a.density x * (Complex.exp z - (1+z+z^2/2)) by ring, norm_mul]
  have ht := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (a.linear_le g x) 3)
    (Real.exp_le_exp.mpr hl) (Real.exp_pos _).le (by positivity)
  exact le_trans (mul_le_mul_of_nonneg_left (he.trans ht) (norm_nonneg _)) (le_of_eq (by ring))


lemma taylor_bound (g : Modes m → ℝ) (hg : a.relSize g ≤ 1) :
    ‖a.skew g - (1+(a.quad g:ℂ)/2)‖ ≤
      taylorC m * Real.sqrt (a.relSize g)^3 + a.fault := by
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub (a.skew g)
    (a.mean (fun _ => 1) + a.mean (a.linear g) + a.mean (fun x => a.linear g x^2)/2) _)
  refine add_le_add (a.taylor_error g hg) ?_
  rw [show (a.mean (fun _ => 1) + a.mean (a.linear g) + a.mean (fun x => a.linear g x^2)/2) -
      (1+(a.quad g:ℂ)/2) = (a.mean (fun _ => 1)-1) + a.mean (a.linear g) +
      (a.mean (fun x => a.linear g x^2) - (a.quad g:ℂ))/2 by ring]
  apply (norm_add_le _ _).trans
  rw [norm_div,Complex.norm_ofNat]
  have h := (norm_add_le _ _).trans (add_le_add a.mean_const (a.linear_mean g hg))
  have hs := a.square_mean g hg
  unfold fault
  linarith only [h, hs, norm_nonneg (a.mean (fun x => a.linear g x^2) - (a.quad g:ℂ))]

end Frame

namespace Frame
variable (a : Frame m n)

lemma fault_nn : 0 ≤ a.fault := by unfold fault tiny; positivity

lemma local_gap (hd : 9 ≤ a.D) (g : Modes m → ℝ) (hg : a.relSize g ≤ 1)
    (hs : taylorC m * Real.sqrt (a.relSize g) ≤ 1/8) :
    ‖a.skew g‖ * Real.exp (-a.relSize g/2) ≤ Real.exp (a.fault - a.relSize g/4) := by
  obtain ⟨hl,hu⟩ := a.quad_bounds hd g
  have hb : ‖1+(a.quad g:ℂ)/2‖ = 1 + a.quad g/2 := by
    rw [show (1:ℂ)+a.quad g/2 = ↑(1+a.quad g/2:ℝ) by push_cast; rfl]
    exact Complex.norm_of_nonneg (by linarith)
  have hr := mul_le_mul_of_nonneg_right hs (a.rel_nn g)
  have ht : taylorC m * Real.sqrt (a.relSize g)^3 ≤ 1/8*a.relSize g := by
    rw [pow_succ, Real.sq_sqrt (a.rel_nn g)]
    linarith
  have ha : ‖a.skew g‖ ≤ Real.exp (a.fault + a.relSize g/4) := by
    apply le_trans _ (Real.add_one_le_exp _)
    linarith only [a.taylor_bound g hg, ht, hu, hb, norm_le_norm_sub_add
      (a.skew g) (1+(a.quad g:ℂ)/2)]
  refine (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

end Frame

section
variable {α : Type} {l : Filter α} {N : α → ℕ} {m : ℕ}

lemma fault_limit (a : ∀ i, Frame m (N i)) (hn : Tendsto N l atTop)
    (ht : ∀ᶠ i in l, (a i).T = cutoff (N i)) :
    Tendsto (fun i => (N i:ℝ) * (a i).fault) l (𝓝 0) := by
  let q : ℝ := Fintype.card (Modes m)
  let B : ℝ := 13824^(m+1)
  have h₁ := ((cutoff_exp (c:=1/96) (by norm_num) 1).comp hn).const_mul B
  have h₂ := ((cutoff_exp (c:=1/96) (by norm_num) 2).comp hn).const_mul (B*(q+q^2))
  have h := h₁.add h₂
  simp only [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [ht] with i hi
  simp only [Frame.fault,Frame.tiny,hi,Function.comp_apply,B,q]
  ring_nf

lemma coeff_limit {D : α → ℕ} (hn : Tendsto N l atTop) (hd : Tendsto D l atTop)
    (s : Modes m) :
    Tendsto (fun i => (N i:ℝ) * coefficient (N i) (D i) s) l
      (𝓝 (if primary s then -1 else 0)) := by
  have hN : Tendsto (fun i => (N i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hD : Tendsto (fun i => (D i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hd
  have step {f : α → ℝ} (hf : Tendsto f l atTop) (k : ℝ) : Tendsto (fun i => f i-k) l atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hf.eventually (eventually_ge_atTop (b+k))] with i hi
    linarith
  have h₁ : Tendsto (fun i => (N i:ℝ) / (N i-2:ℝ)) l (𝓝 1) := by
    have h := ((step hN 2).inv_tendsto_atTop.const_mul 2).const_add 1
    rw [mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards [hN.eventually (eventually_gt_atTop 2)] with i hi
    have he : (N i:ℝ) - 2 ≠ 0 := by linarith
    simp only [Pi.inv_apply]
    field_simp
    ring
  have h₂ := (step hD 1).inv_tendsto_atTop
  by_cases hs : primary s
  · simpa [coefficient,hs,div_eq_mul_inv] using h₁.neg
  · simpa [coefficient,hs,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using h₁.mul h₂

def leading (g : Modes m → ℝ) := ∑ j, if primary j then (g j)^2 else 0

lemma quad_limit (a : ∀ i, Frame m (N i)) (hn : Tendsto N l atTop)
    (hd : Tendsto (fun i => (a i).D) l atTop) (g : Modes m → ℝ) :
    Tendsto (fun i => (N i:ℝ) * (a i).quad g) l (𝓝 (-leading g)) := by
  simp only [Frame.quad,leading,mul_sum,← sum_neg_distrib]
  apply tendsto_finsetSum
  intro j _
  have h := (coeff_limit hn hd j).const_mul ((g j)^2)
  by_cases hj : primary j <;> simpa [hj, mul_left_comm (g j ^ 2)] using h

end

section
variable {α : Type} {l : Filter α} {N : α → ℕ} {m : ℕ}

lemma rel_limit (a : ∀ i, Frame m (N i)) (hn : Tendsto N l atTop)
    (g : Modes m → ℝ) : Tendsto (fun i => (a i).relSize g) l (𝓝 0) := by
  have hN : Tendsto (fun i => (N i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  simpa [Frame.relSize, div_eq_mul_inv] using
    hN.inv_tendsto_atTop.const_mul (squareWeight g)

lemma scaled_cube (a : ∀ i, Frame m (N i)) (hn : Tendsto N l atTop)
    (g : Modes m → ℝ) (C : ℝ) :
    Tendsto (fun i => (N i:ℝ)*(C*Real.sqrt ((a i).relSize g)^3)) l (𝓝 0) := by
  have h := ((rel_limit a hn g).sqrt).const_mul (C*squareWeight g)
  rw [Real.sqrt_zero,mul_zero] at h
  apply h.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  rw [pow_succ, Real.sq_sqrt ((a i).rel_nn g)]
  unfold Frame.relSize
  field_simp

lemma skew_limit (a : ∀ i, Frame m (N i)) (hn : Tendsto N l atTop)
    (hd : Tendsto (fun i => (a i).D) l atTop) (ht : ∀ᶠ i in l, (a i).T = cutoff (N i))
    (g : Modes m → ℝ) :
    Tendsto (fun i => (N i:ℂ) * ((a i).skew g - 1)) l (𝓝 (-(leading g:ℂ)/2)) := by
  have hc := (scaled_cube a hn g (taylorC m)).add (fault_limit a hn ht)
  rw [zero_add] at hc
  have he : Tendsto (fun i => (N i:ℂ)*((a i).skew g - (1+((a i).quad g:ℂ)/2))) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hc
    filter_upwards [(rel_limit a hn g).eventually (gt_mem_nhds zero_lt_one)] with i hi
    rw [norm_mul,Complex.norm_natCast,← mul_add]
    exact mul_le_mul_of_nonneg_left ((a i).taylor_bound g hi.le) (Nat.cast_nonneg _)
  have hu := he.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp
    (quad_limit a hn hd g)).div_const (2:ℂ))
  simp only [Function.comp_apply,zero_add,Complex.ofReal_neg,Complex.ofReal_mul,
    Complex.ofReal_natCast] at hu
  exact hu.congr' (Eventually.of_forall fun i => by ring)

end

lemma exp_linear_err (z : ℂ) : ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp z 1

lemma diag_diff (z w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp (z+w) - Complex.exp z - w‖ ≤
    Real.exp ‖z‖ * ‖w‖^2 + ‖w‖*(‖z‖*Real.exp ‖z‖) := by
  rw [Complex.exp_add,show Complex.exp z * Complex.exp w - Complex.exp z - w =
      Complex.exp z * (Complex.exp w - 1 - w) + w * (Complex.exp z - 1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_exp]
  exact add_le_add (mul_le_mul (Real.exp_le_exp.mpr (Complex.re_le_norm _))
    (Complex.norm_exp_sub_one_sub_id_le hw) (norm_nonneg _) (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left (exp_linear_err _) (norm_nonneg _))

namespace Frame
variable (a : Frame m n)

def diagTerm (x : Spot m n) := -bil (a.vec x) (a.vec x) / 2

lemma diag_size (x : Spot m n) : ‖a.diagTerm x‖ ≤ sizeSq (a.vec x)/2 := by
  rw [diagTerm,norm_div,norm_neg,Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (le_of_sq_le_sq
    (by rw [sq (sizeSq _)]; exact bil_sq _ _) (sizeSq_pos _)) (by norm_num)

lemma diag_small (x : Spot m n) : ‖a.diagTerm x‖ ≤ 1 := by
  linarith [a.diag_size x,a.vec_small x]

lemma diag_cost (x : Spot m n) : (n:ℝ) * ‖a.diagTerm x‖ ≤ 6*a.cost x := by
  have h : (n:ℝ) ≤ 2 * ↑(n-1:ℕ) := by
    have := a.large
    exact_mod_cast (show n ≤ 2*(n-1) by omega)
  linarith only [a.vec_cost x,mul_le_mul_of_nonneg_right h (sizeSq_pos (a.vec x)),
    mul_le_mul_of_nonneg_left (a.diag_size x) (Nat.cast_nonneg n)]

end Frame

lemma trace_limit {α : Type} {l : Filter α} {N : α → ℕ} (a : ∀ i, Frame m (N i))
    (hn : Tendsto N l atTop) (hd : Tendsto (fun i => (a i).D) l atTop)
    (ht : ∀ᶠ i in l, (a i).T = cutoff (N i)) (hm : m ≤ 2) :
    Tendsto (fun i => (N i:ℂ) * (a i).mean (a i).diagTerm) l (𝓝 (((m:ℂ)+1)/2)) := by
  have he (s : Modes m) : Tendsto
      (fun i => (N i:ℂ) * (a i).mean (fun x => (a i).vec x s * (a i).vec x s)) l
      (𝓝 (if primary s then -1 else 0)) := by
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp (coeff_limit hn hd s)
    simp only [Function.comp_def,Complex.ofReal_mul,Complex.ofReal_natCast,
      apply_ite Complex.ofReal,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_zero] at hc
    have herr : Tendsto (fun i => (N i:ℂ) *
        ((a i).mean (fun x => (a i).vec x s * (a i).vec x s) -
          (coefficient (N i) (a i).D s:ℂ))) l (𝓝 0) := by
      apply squeeze_zero_norm' _ (fault_limit a hn ht)
      apply Eventually.of_forall
      intro i
      rw [norm_mul,Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have h := (a i).mean_pair s s
      rw [if_pos rfl,coefficient_eq hm (a i).large (a i).Dgt] at h
      apply h.trans
      rw [Frame.fault]
      exact le_mul_of_one_le_left (by unfold Frame.tiny; positivity)
        (by apply le_trans _ (le_add_of_nonneg_right (by positivity))
            exact le_add_of_nonneg_right (by positivity))
    have h := herr.add hc
    rw [zero_add] at h
    exact h.congr' (Eventually.of_forall fun i => by ring)
  have hl := (tendsto_finsetSum univ (fun s _ => he s)).neg.div_const (2:ℂ)
  rw [← sum_filter,sum_const,primary_card hm] at hl
  simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_neg_one,neg_neg] at hl
  refine hl.congr' (Eventually.of_forall fun i => ?_)
  simp only [Frame.mean,Frame.diagTerm,bil,← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum, ← mul_div_assoc,mul_neg,← sum_div,sum_neg_distrib]

namespace Frame
variable (a : Frame m n)

def shifted (g : Modes m → ℝ) (x : Spot m n) :=
  Complex.exp (a.linear g x + a.diagTerm x)

lemma shifted_error (g : Modes m → ℝ) (hg : a.relSize g ≤ 1) (x : Spot m n) :
    n * ‖a.shifted g x - Complex.exp (a.linear g x) - a.diagTerm x‖ ≤
      36/(n:ℝ) * (a.radius x ^ 4 * Real.exp (4*a.radius x)) +
      24*Real.sqrt (a.relSize g) * (a.radius x ^ 3 * Real.exp (4*a.radius x)) := by
  have hn : (0:ℝ) < n := by have := a.large; exact_mod_cast (by omega : 0<n)
  have hq : 0 ≤ a.radius x := Real.sqrt_nonneg _
  have ht : ‖a.diagTerm x‖ ≤ 6 * a.radius x^2 / n := by
    rw [a.radius_sq,le_div_iff₀ hn,mul_comm]
    exact a.diag_cost x
  have hs : Real.sqrt (a.relSize g) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa⟩
  have hl : ‖a.linear g x‖ ≤ 4*a.radius x :=
    (a.linear_le g x).trans (mul_le_mul_of_nonneg_right (by linarith) hq)
  refine le_trans (mul_le_mul_of_nonneg_left (diag_diff (a.linear g x) _ (a.diag_small x)) hn.le)
    ?_
  have he := Real.exp_le_exp.mpr hl
  have hi := (mul_le_mul (a.linear_le g x) he (Real.exp_pos _).le (by positivity))
  have hu := add_le_add (mul_le_mul he (pow_le_pow_left₀ (norm_nonneg _) ht 2)
    (sq_nonneg _) (Real.exp_pos _).le) (mul_le_mul ht hi (by positivity) (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left hu hn.le)
  apply le_of_eq
  field_simp
  ring

lemma shift_mean (g : Modes m → ℝ) (hg : a.relSize g ≤ 1) :
    ‖(n:ℂ) * (a.mean (a.shifted g) - a.skew g - a.mean a.diagTerm)‖ ≤
      36/(n:ℝ) * (absorber 4 4 * (13824:ℝ)^(m+1)) +
      24*Real.sqrt (a.relSize g) * (absorber 4 3 * (13824:ℝ)^(m+1)) := by
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (a.abs_moment 4 4) (by positivity))
    (mul_le_mul_of_nonneg_left (a.abs_moment 4 3) (by positivity)))
  unfold skew mean
  rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← mul_sub,← mul_sub,norm_mul,norm_mul,Complex.norm_natCast]
  apply le_trans (le_of_eq (mul_left_comm _ _ _))
  refine le_trans (mul_le_mul_of_nonneg_left (a.shifted_error g hg x) (norm_nonneg _)) ?_
  exact le_of_eq (by ring)

end Frame

section
variable {α : Type} {l : Filter α} {N : α → ℕ}

lemma shifted_limit (a : ∀ i, Frame m (N i)) (hn : Tendsto N l atTop)
    (hd : Tendsto (fun i => (a i).D) l atTop) (ht : ∀ᶠ i in l, (a i).T = cutoff (N i))
    (hm : m ≤ 2) (g : Modes m → ℝ) :
    Tendsto (fun i => (N i:ℂ) * ((a i).mean ((a i).shifted g) - 1)) l
      (𝓝 ((((m:ℂ)+1) - leading g)/2)) := by
  have hN : Tendsto (fun i => (N i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hr := rel_limit a hn g
  have h₁ := (hN.inv_tendsto_atTop.const_mul 36).mul_const
    (absorber 4 4 * (13824:ℝ)^(m+1))
  have h₂ := (hr.sqrt.const_mul 24).mul_const (absorber 4 3 * (13824:ℝ)^(m+1))
  have hh := h₁.add h₂
  simp only [Real.sqrt_zero,mul_zero,zero_mul,add_zero,Pi.inv_apply,← div_eq_mul_inv] at hh
  have he : Tendsto (fun i => (N i:ℂ) * ((a i).mean ((a i).shifted g) -
      (a i).skew g - (a i).mean (a i).diagTerm)) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hh
    filter_upwards [hr.eventually (gt_mem_nhds zero_lt_one)] with i hi
    exact (a i).shift_mean g hi.le
  have ht' := (he.add (skew_limit a hn hd ht g)).add (trace_limit a hn hd ht hm)
  rw [show (0:ℂ) + -(leading g:ℂ)/2 + ((m:ℂ)+1)/2 =
    (((m:ℂ)+1) - leading g)/2 by ring] at ht'
  exact ht'.congr' (Eventually.of_forall fun i => by ring)

end

section
variable {α : Type} {l : Filter α} {N : α → ℕ} {f : α → ℂ} {z : ℂ}

lemma scaled_to_one (hn : Tendsto N l atTop)
    (hf : Tendsto (fun i => (N i:ℂ) * (f i - 1)) l (𝓝 z)) :
    Tendsto f l (𝓝 1) := by
  have hN : Tendsto (fun i => (N i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  apply tendsto_sub_nhds_zero_iff.mp
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine (hf.norm.div_atTop hN).congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  simp only [norm_mul,Complex.norm_natCast]
  exact mul_div_cancel_left₀ _ (by positivity)

lemma scaled_to_pow (hn : Tendsto N l atTop)
    (hf : Tendsto (fun i => (N i:ℂ) * (f i - 1)) l (𝓝 z)) :
    Tendsto (fun i => (f i)^(N i)) l (𝓝 (Complex.exp z)) := by
  have h := scaled_to_one hn hf
  have h0 : Tendsto (fun i => ‖f i - 1‖) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr h)
  have he : Tendsto (fun i => (N i:ℂ) * (Complex.log (f i) - (f i-1))) l (𝓝 0) := by
    have hu := (hf.norm.mul h0).mul ((h0.const_sub 1).inv₀ (by norm_num))
    have ht := hu.div_const 2
    rw [mul_zero,zero_mul,zero_div] at ht
    apply squeeze_zero_norm' _ ht
    filter_upwards [h0.eventually (gt_mem_nhds zero_lt_one)] with i hi
    have hv := Complex.norm_log_one_add_sub_self_le hi
    rw [add_sub_cancel] at hv
    rw [norm_mul,norm_mul]
    refine (mul_le_mul_of_nonneg_left hv (norm_nonneg (N i:ℂ))).trans ?_
    exact le_of_eq (by ring)
  have hl := he.add hf
  rw [zero_add] at hl
  refine ((Complex.continuous_exp.tendsto _).comp hl).congr' ?_
  filter_upwards [h.eventually_ne one_ne_zero] with i hi
  simp only [Function.comp_apply,← mul_add,sub_add_cancel,Complex.exp_nat_mul,
    Complex.exp_log hi]

end

namespace Frame
variable (a : Frame m n)

def tilted (g : Modes m → ℝ) (x : Spot m n) := a.density x * a.shifted g x

lemma shifted_norm (g : Modes m → ℝ) (hg : a.relSize g ≤ 1) (x : Spot m n) :
    ‖a.linear g x + a.diagTerm x‖ ≤ 4*a.radius x + 1 := by
  have hs : Real.sqrt (a.relSize g) ≤ 1 := by simpa using Real.sqrt_le_sqrt hg
  exact (norm_add_le _ _).trans (add_le_add ((a.linear_le g x).trans
    (mul_le_mul_of_nonneg_right (by linarith) (show 0 ≤ a.radius x from Real.sqrt_nonneg _)))
    (a.diag_small x))

lemma tilted_abs (g : Modes m → ℝ) (hg : a.relSize g ≤ 1) (x : Spot m n) :
    ‖a.tilted g x‖ ≤ ‖a.density x‖ * (Real.exp (4*a.radius x)*Real.exp 1) := by
  rw [tilted,norm_mul,shifted,Complex.norm_exp,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (a.shifted_norm g hg x))) (norm_nonneg _)

lemma shifted_sub (g : Modes m → ℝ) (hg : a.relSize g ≤ 1) (x : Spot m n) :
    ‖a.shifted g x - 1‖ ≤
      (4*Real.sqrt (a.relSize g)*a.radius x + 6/n*a.radius x^2) *
      (Real.exp (4*a.radius x)*Real.exp 1) := by
  rw [shifted,← Real.exp_add]
  apply (exp_linear_err _).trans
  refine mul_le_mul ((norm_add_le _ _).trans (add_le_add (a.linear_le g x) ?_))
    (Real.exp_le_exp.mpr (a.shifted_norm g hg x)) (Real.exp_pos _).le (by
      have h : 0 ≤ a.radius x := Real.sqrt_nonneg _
      positivity)
  have hn := (show (0:ℝ) < n by have := a.large; exact_mod_cast (show 0<n by omega))
  rw [a.radius_sq,div_mul_eq_mul_div,le_div_iff₀ hn,mul_comm]
  exact a.diag_cost x

lemma vec_pair (x : Spot m n) (i j : Modes m) :
    n*‖a.vec x i * a.vec x j‖ ≤ 12 * a.radius x^2 := by
  have he (s) : ‖a.vec x s‖^2 ≤ sizeSq (a.vec x) :=
    single_le_sum (f:=fun t => ‖a.vec x t‖^2) (fun _ _ => sq_nonneg _) (mem_univ s)
  rw [norm_mul,a.radius_sq]
  refine le_trans (mul_le_mul_of_nonneg_left
    (show ‖a.vec x i‖ * ‖a.vec x j‖ ≤ sizeSq (a.vec x) by
      nlinarith [he i,he j,sq_nonneg (‖a.vec x i‖-‖a.vec x j‖)]) (Nat.cast_nonneg _)) ?_
  have h : (n:ℝ) ≤ 2 * ↑(n-1:ℕ) := by
    have := a.large
    exact_mod_cast (show n ≤ 2*(n-1) by omega)
  linarith only [a.vec_cost x,mul_le_mul_of_nonneg_right h (sizeSq_pos (a.vec x))]

end Frame

def momCap (m k : ℕ) := absorber 4 k * (13824:ℝ)^(m+1)

namespace Frame
variable (a : Frame m n)

def reweighted (g : Modes m → ℝ) (i j : Modes m) :=
  ∑ x, a.tilted g x * (a.vec x i * a.vec x j)

lemma tilt_pair_bound (g : Modes m → ℝ) (hg : a.relSize g ≤ 1) (i j : Modes m) :
    ‖(n:ℂ)*(a.reweighted g i j - a.mean (fun x => a.vec x i * a.vec x j))‖ ≤
      (48 * Real.exp 1 * Real.sqrt (a.relSize g)) * momCap m 3 +
      (72 * Real.exp 1 / n) * momCap m 4 := by
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left (a.abs_moment 4 3) (by positivity))
    (mul_le_mul_of_nonneg_left (a.abs_moment 4 4) (by positivity)))
  unfold reweighted tilted mean
  rw [← sum_sub_distrib,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  let p := a.vec x i * a.vec x j
  rw [show (n:ℂ)*(a.density x * a.shifted g x * p - a.density x * p) =
    a.density x * ((a.shifted g x - 1)*((n:ℂ)*p)) by ring, norm_mul,norm_mul,norm_mul,
    Complex.norm_natCast]
  have hx : 0 ≤ a.radius x := Real.sqrt_nonneg _
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (a.shifted_sub g hg x) (a.vec_pair x i j) (by positivity)
    (by positivity)) (norm_nonneg _)) ?_
  exact le_of_eq (by ring)

end Frame

section
variable {α : Type} {l : Filter α} {N : α → ℕ}

lemma tilted_limit (a : ∀ i, Frame m (N i)) (hn : Tendsto N l atTop)
    (hd : Tendsto (fun i => (a i).D) l atTop) (ht : ∀ᶠ i in l, (a i).T = cutoff (N i))
    (g : Modes m → ℝ) (u v : Modes m) :
    Tendsto (fun i => (N i:ℂ) * (a i).reweighted g u v) l
      (𝓝 (if u=v ∧ primary v then -1 else 0)) := by
  have hN : Tendsto (fun i => (N i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hr := rel_limit a hn g
  have h₁ := (hr.sqrt.const_mul (48 * Real.exp 1)).mul_const (momCap m 3)
  have h₂ := (hN.inv_tendsto_atTop.const_mul (72 * Real.exp 1)).mul_const (momCap m 4)
  have hh := h₁.add h₂
  simp only [Real.sqrt_zero,mul_zero,zero_mul,add_zero,Pi.inv_apply,← div_eq_mul_inv] at hh
  let C := fun i => if u=v then covEig (N i-1) (a i).D v else 0
  have hc : Tendsto (fun i => (N i:ℂ)*C i) l (𝓝 (if u=v ∧ primary v then -1 else 0)) := by
    by_cases huv : u=v
    · have h := Complex.continuous_ofReal.continuousAt.tendsto.comp (coeff_limit hn hd v)
      simpa only [C,huv,if_true,true_and,Function.comp_def,Complex.ofReal_mul,
        Complex.ofReal_natCast,apply_ite Complex.ofReal,Complex.ofReal_neg,
        Complex.ofReal_one,Complex.ofReal_zero,fun i =>
          coefficient_eq (a i).dim (a i).large (a i).Dgt v] using h
    · simp [C,huv]; exact tendsto_const_nhds
  have herr : Tendsto (fun i => (N i:ℂ)*((a i).reweighted g u v - C i)) l (𝓝 0) := by
    have hl := hh.add (fault_limit a hn ht)
    rw [zero_add] at hl
    apply squeeze_zero_norm' _ hl
    filter_upwards [hr.eventually (gt_mem_nhds zero_lt_one)] with i hi
    rw [mul_sub]
    apply le_trans (norm_sub_le_norm_sub_add_norm_sub _
      ((N i:ℂ)*(a i).mean (fun x => (a i).vec x u * (a i).vec x v)) _)
    rw [← mul_sub,← mul_sub]
    apply add_le_add ((a i).tilt_pair_bound g hi.le u v)
    rw [norm_mul,Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply ((a i).mean_pair u v).trans
    rw [Frame.fault]
    exact le_mul_of_one_le_left (by unfold Frame.tiny; positivity)
      (by apply le_trans _ (le_add_of_nonneg_right (by positivity))
          exact le_add_of_nonneg_right (by positivity))
  have h := herr.add hc
  rw [zero_add] at h
  exact h.congr' (Eventually.of_forall fun i => by ring)

end

section
variable {X ι : Type} [Fintype X] [Fintype ι]

lemma quadratic_swap (w : X → ℂ) (v : X → ι → ℂ) :
    (∑ x, w x * ∑ y, w y * bil (v x) (v y)^2) =
    ∑ i, ∑ j, (∑ x, w x * (v x i * v x j))^2 := by
  simp only [bil,sq,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  have hs (f : X → X → ι → ι → ℂ) :
      (∑ y, ∑ x, ∑ i, ∑ j, f y x i j) = ∑ j, ∑ i, ∑ x, ∑ y, f y x i j := by
    conv_lhs =>
      enter [2,y,2,x]
      rw [sum_comm]
    conv_lhs =>
      enter [2,y]
      rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    conv_lhs =>
      enter [2,y]
      rw [sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [hs]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

end

namespace Frame
variable (a : Frame m n)

def remAvg (g : Modes m → ℝ) :=
  ∑ x, a.tilted g x * ∑ y, a.tilted g y * residue (bil (a.vec x) (a.vec y))

lemma vec_upper (x : Spot m n) : sizeSq (a.vec x) ≤ 12*a.T / n := by
  have hn : (0:ℝ) < n := by have := a.large; exact_mod_cast (show 0<n by omega)
  rw [le_div_iff₀ hn,mul_comm]
  by_cases hx : a.good x
  · have h : (n:ℝ) ≤ 2 * ↑(n-1:ℕ) := by
      have := a.large
      exact_mod_cast (show n ≤ 2*(n-1) by omega)
    linarith only [a.vec_cost x,show a.cost x ≤ a.T from hx,
      mul_le_mul_of_nonneg_right h (sizeSq_pos (a.vec x))]
  · simp [vec,hx,sizeSq,show 0 ≤ a.T by linarith [a.pos]]

lemma edge_bilin (x y : Spot m n) :
    ‖bil (a.vec x) (a.vec y)‖ ≤ 12*a.T / n := by
  have ht : 0 ≤ a.T := by linarith [a.pos]
  refine le_of_sq_le_sq ((bil_sq _ _).trans ?_) (by positivity)
  rw [sq]
  exact mul_le_mul (a.vec_upper x) (a.vec_upper y) (sizeSq_pos _) (by positivity)

lemma edge_unit (x y : Spot m n) : ‖bil (a.vec x) (a.vec y)‖ ≤ 1 := by
  apply (a.edge_bilin x y).trans
  have hn : (0:ℝ) < n := by have := a.large; exact_mod_cast (show 0<n by omega)
  rw [div_le_one hn]
  linarith [a.small, a.pos, show ((n-1:ℕ):ℝ) ≤ n by exact_mod_cast Nat.sub_le n 1]

lemma tilted_moment (g : Modes m → ℝ) (hg : a.relSize g ≤ 1) (d : ℕ) :
    ∑ x, ‖a.tilted g x‖ * a.radius x^d ≤ Real.exp 1 * momCap m d := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (a.abs_moment 4 d) (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have ht : 0 ≤ a.radius x := Real.sqrt_nonneg _
  apply le_trans (mul_le_mul_of_nonneg_right (a.tilted_abs g hg x) (by positivity))
  exact le_of_eq (by ring)

end Frame

lemma pair_error {X : Type} [Fintype X] (w : X → ℂ) (F H : X → X → ℂ)
    {B : ℝ} (he : ∀ x y, ‖F x y + H x y/2‖ ≤ B) :
    ‖(∑ x, w x * ∑ y, w y * F x y) + (∑ x, w x * ∑ y, w y * H x y)/2‖ ≤
      (∑ x, ‖w x‖)^2 * B := by
  simp only [sum_div,mul_sum,← sum_add_distrib]
  rw [sq,sum_mul_sum,sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun x _ => ?_
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  rw [show w x * (w y * F x y) + w x * (w y * H x y)/2 =
    w x*w y*(F x y + H x y/2) by ring,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (he x y) (by positivity)

namespace Frame
variable (a : Frame m n)

lemma rem_bound (g : Modes m → ℝ) (hg : a.relSize g ≤ 1) :
    ‖a.remAvg g + (∑ i, ∑ j, (a.reweighted g i j)^2)/2‖ ≤
      (Real.exp 1 * momCap m 0)^2 * (4*(12*a.T/n)^3) := by
  have ht : 0 ≤ a.T := by linarith [a.pos]
  have hw : ∑ x, ‖a.tilted g x‖ ≤ Real.exp 1 * momCap m 0 := by
    simpa using a.tilted_moment g hg 0
  unfold remAvg reweighted
  rw [← quadratic_swap]
  refine le_trans (pair_error (a.tilted g) _ _ ?_)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw 2) (by positivity))
  exact fun x y => (residue_cube (a.edge_unit x y)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (a.edge_bilin x y) 3) (by norm_num))

end Frame

section
variable {α : Type} {l : Filter α} {N : α → ℕ}

lemma cutoff_ratio (hn : Tendsto N l atTop) {k : ℕ} (hk : k < 8) :
    Tendsto (fun i => cutoff (N i)^k / N i) l (𝓝 0) := by
  have he := ((Filter.tendsto_pow_atTop (show 8-k ≠ 0 by omega)).comp
    (cutoff_grows.comp hn)).inv_tendsto_atTop
  apply he.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  have hp : 0 < cutoff (N i) := by unfold cutoff; positivity
  have h : (N i:ℝ) = cutoff (N i)^k * cutoff (N i)^(8-k) := by
    rw [← pow_add,Nat.add_sub_of_le hk.le,cutoff_pow]
  simp only [Function.comp_apply,Pi.inv_apply]
  rw [h]
  field_simp

lemma rem_limit (a : ∀ i, Frame m (N i)) (hn : Tendsto N l atTop)
    (hd : Tendsto (fun i => (a i).D) l atTop) (ht : ∀ᶠ i in l, (a i).T = cutoff (N i))
    (hm : m ≤ 2) (g : Modes m → ℝ) :
    Tendsto (fun i => (N i:ℂ)^2 * (a i).remAvg g) l (𝓝 (-((m:ℂ)+1)/2)) := by
  have herr : Tendsto (fun i => (N i:ℂ)^2 * ((a i).remAvg g +
      (∑ u, ∑ v, ((a i).reweighted g u v)^2)/2)) l (𝓝 0) := by
    have h := (cutoff_ratio hn (by decide : 3<8)).const_mul
      ((Real.exp 1 * momCap m 0)^2 * (4*12^3))
    rw [mul_zero] at h
    apply squeeze_zero_norm' _ h
    filter_upwards [(rel_limit a hn g).eventually (gt_mem_nhds zero_lt_one),ht,
      hn.eventually (eventually_gt_atTop 0)] with i hi hT hN
    rw [norm_mul,norm_pow,Complex.norm_natCast]
    refine le_trans (mul_le_mul_of_nonneg_left ((a i).rem_bound g hi.le) (sq_nonneg _)) ?_
    rw [hT]
    apply le_of_eq
    field_simp
  have hs := tendsto_finsetSum univ (fun u _ =>
    tendsto_finsetSum univ (fun v _ => (tilted_limit a hn hd ht g u v).pow 2))
  have he (u : Modes m) : (∑ v : Modes m,
      (if u=v ∧ primary v then (-1:ℂ) else 0)^2) = if primary u then 1 else 0 := by
    rw [sum_eq_single u]
    · by_cases hu : primary u <;> simp [hu]
    · intro v _ hv; simp [Ne.symm hv]
    · simp
  simp_rw [he] at hs
  rw [← sum_filter,sum_const,primary_card hm,nsmul_eq_mul] at hs
  have h := herr.sub (hs.div_const 2)
  simp only [Nat.cast_add,Nat.cast_one,mul_one,zero_sub,neg_div] at h ⊢
  apply h.congr'
  filter_upwards with i
  simp only [mul_pow,← mul_sum]
  ring

end

lemma edge_count (n : ℕ) : 2*(Fintype.card (Edge n):ℝ) = (n:ℝ)*(n-1:ℝ) := by
  have h := oriented (fun _ _ : Fin n => (1:ℝ))
  have he (i : Fin n) : ∑ j : Fin n, (if i=j then (0:ℝ) else 1) = n-1 := by
    have ht (j : Fin n) : (if i=j then (0:ℝ) else 1) = 1 - if i=j then 1 else 0 := by
      split <;> simp
    simp only [ht,sum_sub_distrib]
    simp
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  linarith only [h]

lemma edge_atTop : Tendsto (fun n => Fintype.card (Edge n)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [eventually_ge_atTop 3] with n hn
  change n ≤ _
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  exact_mod_cast (show (n:ℝ) ≤ Fintype.card (Edge n) by nlinarith [edge_count n])

namespace Frame
variable (a : Frame m n)

def tiltMass (g : Modes m → ℝ) := a.mean (a.shifted g)
def edgeShift (g : Modes m → ℝ) := a.remAvg g / a.tiltMass g ^ 2

end Frame

section
variable {α : Type} {l : Filter α} {N : α → ℕ}

lemma edge_shift_limit (a : ∀ i, Frame m (N i)) (hn : Tendsto N l atTop)
    (hd : Tendsto (fun i => (a i).D) l atTop) (ht : ∀ᶠ i in l, (a i).T = cutoff (N i))
    (hm : m ≤ 2) (g : Modes m → ℝ) :
    Tendsto (fun i => (Fintype.card (Edge (N i)):ℂ) * (a i).edgeShift g) l
      (𝓝 (-((m:ℂ)+1)/4)) := by
  have hw := scaled_to_one hn (shifted_limit a hn hd ht hm g)
  have h := (rem_limit a hn hd ht hm g).div (hw.pow 2) (by norm_num)
  have hN : Tendsto (fun i => (N i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have he := Complex.continuous_ofReal.continuousAt.tendsto.comp hN.inv_tendsto_atTop
  have hu := (h.mul (he.const_sub 1)).div_const 2
  rw [show -((m:ℂ)+1)/2/1^2*(1-(↑(0:ℝ):ℂ))/2 = -((m:ℂ)+1)/4 by push_cast; ring] at hu
  refine hu.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  have hc : 2*(Fintype.card (Edge (N i)):ℂ) = (N i:ℂ)*((N i:ℂ)-1) := by
    have hc' := congrArg Complex.ofReal (edge_count (N i))
    push_cast at hc'
    exact hc'
  have hj : (N i:ℂ) ≠ 0 := by exact_mod_cast hi.ne'
  simp only [Function.comp_def,Pi.div_apply,Pi.inv_apply,Complex.ofReal_inv,Complex.ofReal_natCast,
    Frame.edgeShift,Frame.tiltMass]
  rw [show (Fintype.card (Edge (N i)):ℂ) = (N i:ℂ)*((N i:ℂ)-1)/2 by
    linear_combination hc/2]
  field_simp

lemma matched_limit (a : ∀ i, Frame m (N i)) (hn : Tendsto N l atTop)
    (hd : Tendsto (fun i => (a i).D) l atTop) (ht : ∀ᶠ i in l, (a i).T = cutoff (N i))
    (hm : m ≤ 2) (g : Modes m → ℝ) :
    Tendsto (fun i => (a i).tiltMass g ^ (N i) *
      (1+(a i).edgeShift g)^Fintype.card (Edge (N i))) l
      (𝓝 (Complex.exp ((((m:ℂ)+1)/4) - (leading g:ℂ)/2))) := by
  have hu := edge_shift_limit a hn hd ht hm g
  have he := scaled_to_pow (edge_atTop.comp hn)
    (f:=fun i => 1+(a i).edgeShift g) (z:= -((m:ℂ)+1)/4) (by simpa using hu)
  have h := (scaled_to_pow hn (shifted_limit a hn hd ht hm g)).mul he
  rw [← Complex.exp_add,show (((m:ℂ)+1)-leading g)/2 + -((m:ℂ)+1)/4 =
    ((m:ℂ)+1)/4 - leading g/2 by ring] at h
  exact h

end

section
variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]

def cover (w : X → ℂ) (b : ℝ) (o x : X) :=
  (‖w x‖ + if x = o then b else 0) / ((∑ y, ‖w y‖) + b)

lemma cover_pos (w : X → ℂ) {b : ℝ} (hb : 0 < b) (o x : X) :
    0 ≤ cover w b o x := by unfold cover; split <;> positivity

lemma cover_mass (w : X → ℂ) {b : ℝ} (hb : 0 < b) (o : X) :
    ∑ x, cover w b o x = 1 := by
  unfold cover
  rw [← sum_div,sum_add_distrib,Fintype.sum_ite_eq',div_self (by positivity)]

lemma charge_cover (w : Fin n → X → ℂ) (b : Fin n → ℝ) (o : X)
    {K : ℝ} (hk : 1 ≤ K) (hb : ∀ i, 0 < b i) (h₁ : ∀ i, ‖∑ x, w i x‖ ≤ b i)
    (h₂ : ∀ i, (∑ x, ‖w i x‖) ≤ (K-1)*b i) :
    Charge w (fun i => cover (w i) (b i) o) b K := by
  refine ⟨hk,fun i => cover_pos _ (hb i) o,fun i => cover_mass _ (hb i) o,h₁,?_⟩
  intro i x
  have h := hb i
  have hK : 0 < K := by linarith
  rw [cover,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hg : 0 ≤ if x = o then b i else 0 := by split <;> positivity
  linarith only [mul_le_mul_of_nonneg_left (h₂ i) (norm_nonneg (w i x)),
    mul_nonneg (mul_nonneg hK.le h.le) hg]


lemma cover_moment (w : X → ℂ) {b : ℝ} (hb : 0 < b) {o : X}
    (u : X → ℝ) (hu : u o = 0) {C : ℝ} (hc : 0 ≤ C)
    (hw : ∑ x, ‖w x‖ * u x ≤ C*b) :
    ∑ x, cover w b o x * u x ≤ C := by
  simp only [cover,div_mul_eq_mul_div,← sum_div,add_mul,ite_mul,zero_mul,
    sum_add_distrib,Fintype.sum_ite_eq',hu,mul_zero,add_zero]
  rw [div_le_iff₀ (by positivity)]
  exact hw.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (sum_nonneg fun _ _ => norm_nonneg _)) hc)

end

section
variable {n : ℕ} {X : Type} [Fintype X]
variable {w : Fin n → X → ℂ} {ν : Fin n → X → ℝ} {b : Fin n → ℝ} {K : ℝ}

lemma Charge.cheap (h : Charge w ν b K) (Y : Edge n → X → X → ℂ)
    (u : Fin n → X → ℝ) (hu : ∀ i a, 0 ≤ u i a)
    (he : ∀ x (e : Edge n), price K Y x e ≤ u e.val.1 (x e.val.1) + u e.val.2 (x e.val.2))
    {L : ℝ} (hx : ∀ i a, (n:ℝ)^2 * u i a ≤ L) (hn : 0 < n) :
    bill ν K Y ≤ Real.exp L := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply (bill_le h.pos Y K u hu he).trans
  have hh (i) : ∑ a, ν i a * Real.exp (n*u i a) ≤ Real.exp (L/n) := by
    conv_rhs => rw [← one_mul (Real.exp _),← h.mass i,sum_mul]
    apply sum_le_sum
    intro a _
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (h.pos _ _)
    rw [le_div_iff₀ hn']
    linarith only [hx i a]
  refine le_trans (prod_le_prod (fun i _ =>
    sum_nonneg (fun a _ => mul_nonneg (h.pos i a) (Real.exp_pos _).le)) (fun i _ => hh i)) ?_
  rw [prod_const,card_univ,Fintype.card_fin,← Real.exp_nat_mul,mul_div_cancel₀ _ hn'.ne']

lemma Charge.bounded (h : Charge w ν b K) (Y : Edge n → X → X → ℂ)
    (u : Fin n → X → ℝ) (hu : ∀ i a, 0 ≤ u i a)
    (he : ∀ x (e : Edge n), price K Y x e ≤ u e.val.1 (x e.val.1) + u e.val.2 (x e.val.2))
    (hx : ∀ i a, (n:ℝ) * u i a ≤ 1/2)
    {L : ℝ} (hL : 0 ≤ L) (hm : ∀ i, ∑ a, ν i a * ((n:ℝ)^2 * u i a) ≤ L) :
    bill ν K Y ≤ Real.exp (2*L) := by
  apply (bill_compact h.pos h.mass Y K u hu hx he).trans
  apply Real.exp_le_exp.mpr
  by_cases hn : n = 0
  · subst n
    simp [hL]
  have hh := sum_le_sum (s:=univ) fun i _ => hm i
  simp only [mul_left_comm (ν _ _) ((n:ℝ)^2),← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<n by positivity)
  linarith only [hh]

end

section
variable {n : ℕ} {ι X : Type} [Fintype ι]

def fee (K : ℝ) (v : ι → ℂ) := K^2 * (2*sizeSq v^2)

lemma fee_nn (K : ℝ) (v : ι → ℂ) : 0 ≤ fee K v := by unfold fee; positivity

lemma fee_pair (K : ℝ) (v : Fin n → X → ι → ℂ) (hv : ∀ i x, sizeSq (v i x) ≤ 1)
    (x : Fin n → X) (e : Edge n) :
    price K (remEdge v) x e ≤ fee K (v e.val.1 (x e.val.1)) + fee K (v e.val.2 (x e.val.2)) := by
  unfold price remEdge fee
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (interaction_price (hv _ _) (hv _ _)) (sq_nonneg _)

lemma fee_bound (K T : ℝ) (v : ι → ℂ)
    (hv : (n:ℝ) * sizeSq v ≤ 12*T) :
    (n:ℝ)^2 * fee K v ≤ 288*K^2*T^2 := by
  have h := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (sizeSq_pos _)) hv 2
  unfold fee
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg K)]

end

section
variable {n : ℕ} {ι X : Type} [Fintype ι] [Fintype X]

omit [Fintype X] in
lemma fee_max {T : ℝ} (hn : 0 < n) (v : Fin n → X → ι → ℂ)
    (hv : ∀ i x, sizeSq (v i x) ≤ 1) (ht : ∀ i x, (n:ℝ)*sizeSq (v i x) ≤ 12*T)
    (K : ℝ) (x : Fin n → X) (e : Edge n) :
    price K (remEdge v) x e ≤ 576*K^2*T^2/(n:ℝ)^2 := by
  refine (fee_pair K v hv x e).trans ?_
  rw [le_div_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^2)]
  linarith only [fee_bound K T _ (ht e.val.1 (x e.val.1)),
    fee_bound K T _ (ht e.val.2 (x e.val.2))]

lemma bill_avg [DecidableEq X] {w : Fin n → X → ℂ} {o : X} {b : Fin n → ℝ} {K L T : ℝ}
    (hw : Charge w (fun i => cover (w i) (b i) o) b K) (hb : ∀ i, 0 < b i)
    (hn : 0 < n) (hl : 0 ≤ L) (hT : 576*K^2*T^2 ≤ n)
    (v : Fin n → X → ι → ℂ) (hv : ∀ i x, sizeSq (v i x) ≤ 1)
    (ht : ∀ i x, (n:ℝ)*sizeSq (v i x) ≤ 12*T) (ho : ∀ i, v i o = 0)
    (hm : ∀ i, (∑ x, ‖w i x‖ * ((n:ℝ) * sizeSq (v i x))^2) ≤ L*b i) :
    bill (fun i => cover (w i) (b i) o) K (remEdge v) ≤ Real.exp (4*K^2*L) := by
  rw [show 4*K^2*L = 2*(2*K^2*L) by ring]
  refine hw.bounded _ (fun i x => fee K (v i x)) (fun _ _ => fee_nn _ _)
    (fee_pair K v hv) ?_ (by positivity) ?_
  · intro i x
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
    linarith only [fee_bound K T _ (ht i x),hT]
  · intro i
    refine cover_moment _ (hb i) _ ?_ (by positivity) ?_
    · simp [ho,fee,sizeSq]
    · apply le_trans _ (le_of_eq (show 2*K^2*(L*b i) = (2*K^2*L)*b i by ring))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm i) (by positivity))
      rw [mul_sum]
      exact le_of_eq (sum_congr rfl fun _ _ => by unfold fee; ring)

end

section
variable {n : ℕ} {X : Type} [Fintype X]

def iid (n : ℕ) (w : X → ℂ) (_ : Fin n) := w
def constantPair (Y : X → X → ℂ) (_ : Edge n) := Y
def replaceMean (w : X → ℂ) (Y : X → X → ℂ) :=
  ∑ x, w x * ∑ y, w y * Y x y

lemma scale_correction (w : X → ℂ) (Y : Edge n → X → X → ℂ) {c : ℂ} (hc : c ≠ 0) :
    corrected (iid n w) Y =
      c^n * corrected (iid n (fun x => w x / c)) Y := by
  unfold corrected blend iid
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  field_simp

lemma pair_sup (w : X → ℂ) (Y : X → X → ℂ) {K t : ℝ} (hw : ∑ x, ‖w x‖ ≤ K)
    (hk : 0 < K) (ht : 0 ≤ t) (he : ∀ x y, K^2*‖Y x y‖ ≤ t) :
    ‖replaceMean w Y‖ ≤ t := by
  unfold replaceMean
  simp only [mul_sum]
  refine (norm_sum_le _ _).trans ?_
  have hp : (∑ x, ‖w x‖)^2 * (t/K^2) ≤ t := by
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg (fun _ _ => norm_nonneg _)) hw 2) (by positivity)).trans ?_
    rw [mul_div_cancel₀ _ (by positivity)]
  apply le_trans _ hp
  rw [sq,sum_mul_sum,sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  rw [norm_mul,norm_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact he _ _

end

section
variable {n : ℕ} {X ι : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype ι]

def residuePair (v : X → ι → ℂ) (x y : X) := residue (bil (v x) (v y))

lemma iid_approx (hn : 0<n) (w : X → ℂ) (v : X → ι → ℂ) {o : X}
    {K L T : ℝ} (hk : 1 ≤ K) (hl : 0 ≤ L) (hT : 576*K^2*T^2 ≤ n)
    (sumw : ∑ x, w x = 1) (hw : ∑ x, ‖w x‖ ≤ K-1)
    (hv : ∀ x, sizeSq (v x) ≤ 1) (ht : ∀ x, (n:ℝ)*sizeSq (v x) ≤ 12*T) (ho : v o = 0)
    (hm : (∑ x, ‖w x‖ * ((n:ℝ) * sizeSq (v x))^2) ≤ L) :
    let d := replaceMean w (residuePair v)
    ‖corrected (iid n w) (constantPair (residuePair v)) -
      (1+d)^Fintype.card (Edge n)‖ ≤
      (n:ℝ)^3 * (576*K^2*T^2/(n:ℝ)^2)^2 *
        (Real.exp (4*K^2*L) + (1+‖d‖)^Fintype.card (Edge n)) := by
  let u := iid n w
  let V := fun _ : Fin n => v
  have hh := charge_cover u (fun _ => 1) o hk (fun _ => zero_lt_one)
    (fun _ => by simp [u,iid,sumw]) (fun _ => by simpa [u,iid] using hw)
  have hp := bill_avg hh (fun _ => zero_lt_one) hn hl hT V (fun _ => hv)
    (fun _ => ht) (fun _ => ho) (fun _ => by simpa [u,iid,V] using hm)
  have hd : ‖replaceMean w (residuePair v)‖ ≤ 576*K^2*T^2/(n:ℝ)^2 := by
    apply pair_sup _ _ (by linarith only [hw] : ∑ x, ‖w x‖ ≤ K) (by linarith) (by positivity)
    intro x y
    rw [le_div_iff₀ (by positivity)]
    have h : K^2*‖residuePair v x y‖ ≤ fee K (v x) + fee K (v y) := by
      unfold residuePair fee
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (interaction_price (hv x) (hv y)) (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (n:ℝ)),
      fee_bound K T _ (ht x),fee_bound K T _ (ht y)]
  have h := hh.replace (fun _ => sumw) (remEdge V)
    (fee_max hn V (fun _ => hv) (fun _ => ht) K) (fun _ => hd)
  have he (e) : pairAvg u (remEdge V) e = replaceMean w (residuePair v) := rfl
  simp only [he,prod_const,card_univ] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hp le_rfl) (by positivity))

end

def mainK (m : ℕ) := 2*Real.exp 1*momCap m 0 + 1
def mainL (m : ℕ) := 288*Real.exp 1*momCap m 4

lemma momCap_pos (m d : ℕ) : 0 < momCap m d := by unfold momCap absorber; positivity
lemma mainK_one (m : ℕ) : 1 ≤ mainK m :=
  le_add_of_nonneg_left (mul_nonneg (by positivity) (momCap_pos _ _).le)
lemma mainL_pos (m : ℕ) : 0 < mainL m :=
  mul_pos (by positivity) (momCap_pos _ _)

def centerSite (m n : ℕ) : Spot m n := fun _ => (false,0)

namespace Frame
variable (a : Frame m n)

lemma center_zero : a.vec (centerSite m n) = 0 := by
  have hc : a.cost (centerSite m n) = 0 := by
    simp [cost,stress,energy,markDev,cube,centerSite,phase]
  have he := a.vec_cost (centerSite m n)
  rw [hc,mul_zero] at he
  have hm : (0:ℝ) < ↑(n-1:ℕ) := a.Mpos
  funext s
  have hs : ‖a.vec (centerSite m n) s‖^2 ≤ sizeSq (a.vec (centerSite m n)) :=
    single_le_sum (f:=fun i => ‖a.vec (centerSite m n) i‖^2) (fun _ _ => sq_nonneg _)
      (mem_univ s)
  have hu := nonpos_of_mul_nonpos_right he hm
  exact norm_eq_zero.mp (by nlinarith)

def mainForm (g : Modes m → ℝ) :=
  corrected (iid n (a.tilted g)) (constantPair (residuePair a.vec))

lemma nsize (x : Spot m n) : (n:ℝ)*sizeSq (a.vec x) ≤ 12*a.cost x := by
  have h : (n:ℝ) ≤ 2 * ↑(n-1:ℕ) := by
    have := a.large
    exact_mod_cast (show n ≤ 2*(n-1) by omega)
  linarith only [a.vec_cost x,mul_le_mul_of_nonneg_right h (sizeSq_pos (a.vec x))]

lemma main_moment (g : Modes m → ℝ) (hg : a.relSize g ≤ 1) (hm : 1/2 ≤ ‖a.tiltMass g‖) :
    (∑ x, ‖a.tilted g x / a.tiltMass g‖ * ((n:ℝ)*sizeSq (a.vec x))^2) ≤ mainL m := by
  rw [mainL,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (a.tilted_moment g hg 4) (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [norm_div,div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0<‖a.tiltMass g‖)]
  have hr : a.radius x ^4 = a.cost x^2 := by rw [← a.radius_sq]; ring
  rw [hr]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg _) (sizeSq_pos _)) (a.nsize x) 2) (norm_nonneg (a.tilted g x)),
    mul_le_mul_of_nonneg_left hm (show 0 ≤ 288 * (‖a.tilted g x‖ * a.cost x^2) by positivity)]

end Frame

namespace Frame
variable (a : Frame m n)

lemma main_bound (g : Modes m → ℝ) (hg : a.relSize g ≤ 1) (hm : 1/2 ≤ ‖a.tiltMass g‖)
    (hT : 576*mainK m^2*a.T^2 ≤ n) :
    ‖a.mainForm g - a.tiltMass g ^ n * (1+a.edgeShift g)^Fintype.card (Edge n)‖ ≤
    ‖a.tiltMass g ^ n‖ * ((576*mainK m^2)^2 * (a.T^4 / n) *
      (Real.exp (4*mainK m^2*mainL m) + (1+‖a.edgeShift g‖)^Fintype.card (Edge n))) := by
  have hn : 0<n := by have := a.large; omega
  have hw : 0 < ‖a.tiltMass g‖ := by linarith
  have hc := norm_pos_iff.mp hw
  let w := fun x => a.tilted g x / a.tiltMass g
  have he : ∑ x, w x = 1 := by
    unfold w
    rw [← sum_div]
    exact div_self hc
  have hu : ∑ x, ‖w x‖ ≤ mainK m - 1 := by
    simp only [w,norm_div,← sum_div,mainK,add_sub_cancel_right]
    rw [div_le_iff₀ hw]
    have hx : ∑ x, ‖a.tilted g x‖ ≤ Real.exp 1*momCap m 0 := by
      simpa using a.tilted_moment g hg 0
    linarith only [hx,mul_le_mul_of_nonneg_left hm
      (mul_nonneg (Real.exp_pos 1).le (momCap_pos m 0).le)]
  have ht (x) : (n:ℝ)*sizeSq (a.vec x) ≤ 12*a.T := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (a.vec_upper x)
  have hs := iid_approx hn w a.vec (mainK_one m) (mainL_pos m).le hT he hu
    a.vec_small ht a.center_zero (a.main_moment g hg hm)
  have hd : replaceMean w (residuePair a.vec) = a.edgeShift g := by
    simp only [replaceMean,w,residuePair,edgeShift,remAvg,mul_sum,sum_div]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  dsimp only at hs
  rw [hd,show (n:ℝ)^3 * (576*mainK m^2*a.T^2/(n:ℝ)^2)^2 =
    (576*mainK m^2)^2 * (a.T^4/n) by field_simp] at hs
  rw [mainForm,scale_correction _ _ hc,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)

end Frame

section
variable {α : Type} {l : Filter α} {N : α → ℕ}

lemma scale_event (a : ∀ i, Frame m (N i)) (hn : Tendsto N l atTop)
    (ht : ∀ᶠ i in l, (a i).T = cutoff (N i)) (K : ℝ) :
    ∀ᶠ i in l, 576*K^2*(a i).T^2 ≤ N i := by
  have he := (cutoff_ratio hn (by decide : 2<8)).const_mul (576*K^2)
  rw [mul_zero] at he
  filter_upwards [ht,he.eventually (gt_mem_nhds zero_lt_one),
    hn.eventually (eventually_gt_atTop 0)] with i hi hh hN
  rw [hi]
  rw [← mul_div_assoc,div_lt_one (by positivity : (0:ℝ)<N i)] at hh
  exact hh.le

lemma actual_limit (a : ∀ i, Frame m (N i)) (hn : Tendsto N l atTop)
    (hd : Tendsto (fun i => (a i).D) l atTop) (ht : ∀ᶠ i in l, (a i).T = cutoff (N i))
    (hm : m ≤ 2) (g : Modes m → ℝ) :
    Tendsto (fun i => (a i).mainForm g) l
      (𝓝 (Complex.exp ((((m:ℂ)+1)/4) - (leading g:ℂ)/2))) := by
  have hs := shifted_limit a hn hd ht hm g
  have he := edge_shift_limit a hn hd ht hm g
  have hp := scaled_to_pow (edge_atTop.comp hn) (f:=fun i => 1+(‖(a i).edgeShift g‖:ℂ))
    (z:= ↑‖-((m:ℂ)+1)/4‖) (by
      simpa [Function.comp_def,norm_mul] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp he.norm))
  have hb := (hp.norm.const_add (Real.exp (4*mainK m^2*mainL m)))
  have h := (scaled_to_pow hn hs).norm.mul (((cutoff_ratio hn
    (by decide : 4<8)).const_mul ((576*mainK m^2)^2)).mul hb)
  simp only [mul_zero,zero_mul] at h
  have h₀ : Tendsto (fun i => (a i).mainForm g - ((a i).tiltMass g ^ N i *
      (1+(a i).edgeShift g)^Fintype.card (Edge (N i)))) l (𝓝 0) := by
    apply squeeze_zero_norm' _ h
    have hmass := (scaled_to_one hn hs).norm
    rw [norm_one] at hmass
    filter_upwards [ht, scale_event a hn ht (mainK m),
      (rel_limit a hn g).eventually (gt_mem_nhds zero_lt_one),
      hmass.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1))] with i hi hT hg hu
    have hh := (a i).main_bound g hg.le hu.le hT
    rw [hi] at hh
    have hnrm (x : ℂ) : ‖1+(‖x‖:ℂ)‖ = 1+‖x‖ := by
      rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_of_nonneg (by positivity)]
    simp only [norm_pow,hnrm,Function.comp_apply,Frame.tiltMass] at hh ⊢
    exact hh
  have h₁ := h₀.add (matched_limit a hn hd ht hm g)
  rw [zero_add] at h₁
  exact h₁.congr' (Eventually.of_forall fun i => sub_add_cancel _ _)

end

def drift (p t : ℝ) := t * Real.sqrt (p*(1-p))
def up (p t : ℝ) := 1 + drift p t / p
def down (p t : ℝ) := 1 - drift p t / (1-p)
def newRate (p t : ℝ) := p + drift p t
def penalty (p t : ℝ) :=
  p * (|up p t|-1)^2 + (1-p) * (|down p t|-1)^2

lemma drift_sq {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) :
    drift p t ^ 2 = t^2 * (p*(1-p)) := by
  unfold drift
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))]

lemma up_eq {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) :
    newRate p t = p * up p t := by
  unfold up newRate
  rw [mul_add,mul_one,mul_div_cancel₀ _ hp.1.ne']

lemma down_eq {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) :
    1-newRate p t = (1-p)*down p t := by
  unfold down newRate
  rw [mul_sub,mul_one,mul_div_cancel₀ _ (sub_pos.mpr hp.2).ne']
  ring

lemma penalty_nonneg {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) : 0 ≤ penalty p t :=
  add_nonneg (mul_nonneg hp.1.le (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hp.2.le) (sq_nonneg _))

lemma rate_square {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) :
    p*(up p t-1)^2 + (1-p)*(down p t-1)^2 = t^2 := by
  have h0 := hp.1
  have h1 := sub_pos.mpr hp.2
  unfold up down
  rw [add_sub_cancel_left,sub_right_comm 1 _ 1,sub_self,zero_sub,neg_sq,
    div_pow,div_pow,drift_sq hp]
  field_simp
  ring

lemma rate_gap {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) :
    2*(p*(|up p t|-1)+(1-p)*(|down p t|-1)) = t^2 - penalty p t := by
  have he := rate_square hp t
  unfold penalty
  rw [sub_sq |up p t|,sub_sq |down p t|,sq_abs,sq_abs]
  linarith only [he,up_eq hp t,down_eq hp t]

lemma penalty_exact {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) {t : ℝ}
    (ha : 0 ≤ up p t) (hc : 0 ≤ down p t) : penalty p t = t^2 := by
  rw [penalty,abs_of_nonneg ha,abs_of_nonneg hc,rate_square hp]

def gain (M a : ℕ) (t : ℝ) :=
  up (freq a M) t ^ a * down (freq a M) t ^ (M-a)

lemma gain_bound {M a : ℕ} (ha : 0<a) (ham : a<M) (t : ℝ) :
    |gain M a t| ≤ Real.exp (M * (t^2 - penalty (freq a M) t)/2) := by
  have hm : 0 < M := by omega
  have hp := freq_open ha ham
  let p := freq a M
  have he : (M:ℝ)*p = a := mul_div_cancel₀ _ (by positivity)
  have hf : (M:ℝ)*(1-p) = ↑(M-a) := by
    rw [Nat.cast_sub ham.le]; linarith
  have h (x : ℝ) (k : ℕ) : |x|^k ≤ Real.exp (k * (|x|-1)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by linarith only [Real.add_one_le_exp (|x|-1)]) _
  rw [gain,abs_mul,abs_pow,abs_pow]
  refine le_trans (mul_le_mul (h _ _) (h _ _) (by positivity) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,Real.exp_le_exp,← rate_gap hp]
  rw [← he,← hf]
  unfold p
  exact le_of_eq (by ring)

lemma bin_gain {M a : ℕ} (ha : 0<a) (ham : a<M) (t : ℝ) :
    binMass (newRate (freq a M) t) M a =
      (central M a:ℂ) * gain M a t := by
  have hp := freq_open ha ham
  rw [← binMass_central]
  change _ = binMass (freq a M) M a * _
  simp only [gain,binMass,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,down_eq hp,up_eq hp]
  push_cast
  simp only [mul_pow]
  ring

def insertRatio (M a : ℕ) (t : ℝ) :=
  (1 - freq a M) / (1-freq (a-1) M) * down (freq a M) t / up (freq a M) t

lemma lower_count {M a : ℕ} (ha : 0<a) (ham : a<M) {t : ℝ}
    (hu : up (freq a M) t ≠ 0) :
    binShift (newRate (freq a M) t) M a 1 =
      binMass (newRate (freq a M) t) M a * insertRatio M a t := by
  let p := freq a M
  let q := newRate p t
  have hp := freq_open ha ham
  have hm : 0<M := by omega
  have hlt : freq (a-1) M < 1 := by
    rw [freq,div_lt_one (by positivity : (0:ℝ)<M)]
    exact_mod_cast (by omega : a-1<M)
  change 1 ≤ a at ha
  have ht := bern_shift q hm ham.le true
  have hf := bern_shift q hm (show a-1≤M by omega) false
  simp only [bern,Bool.false_eq_true,if_true,if_false,binShift,bit,ha,zero_le,Nat.sub_zero] at ht hf
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast hp.1.ne'
  have hj : (up p t:ℂ) ≠ 0 := by exact_mod_cast hu
  have hk : 1-(freq (a-1) M:ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hlt).ne'
  have hq : (q:ℂ) = p*(up p t:ℂ) := by exact_mod_cast up_eq hp t
  have hr : 1-(q:ℂ) = (1-(p:ℂ))*(down p t:ℂ) := by exact_mod_cast down_eq hp t
  rw [hr] at hf
  rw [hq] at ht
  rw [binShift,if_pos ha,insertRatio]
  push_cast
  change binMass q M (a-1) = binMass q M a *
    ((1-(p:ℂ))/(1-(freq (a-1) M:ℂ))*(down p t:ℂ)/(up p t:ℂ))
  have hc : (up p t:ℂ)*binMass q (M-1) (a-1) = binMass q M a := by
    apply mul_left_cancel₀ hn
    rw [← mul_assoc,ht,mul_comm (binMass q M a)]
  rw [← hc]
  field_simp
  linear_combination -hf

lemma lower_trials {M a : ℕ} (ha : 0<a) (ham : a<M) {t : ℝ}
    (hd : down (freq a M) t ≠ 0) :
    binMass (newRate (freq a M) t) (M-1) a =
      binMass (newRate (freq a M) t) M a * ((down (freq a M) t:ℂ))⁻¹ := by
  have hp := freq_open ha ham
  have hh := bern_shift (newRate (freq a M) t) (ha.trans ham) ham.le false
  simp only [bern,Bool.false_eq_true,if_false,binShift,bit,zero_le,if_true,Nat.sub_zero] at hh
  have he : 1-(newRate (freq a M) t:ℂ) = (1-(freq a M:ℂ))*(down (freq a M) t:ℂ) :=
    by exact_mod_cast down_eq hp t
  have hn : 1-(freq a M:ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hp.2).ne'
  have hk : (down (freq a M) t:ℂ) ≠ 0 := by exact_mod_cast hd
  rw [he,mul_assoc,mul_comm (binMass _ M a)] at hh
  rw [← mul_left_cancel₀ hn hh]
  field_simp

lemma rate_ratio {M a : ℕ} (ha : 0<a) (ham : a<M) :
    1/2 ≤ (1 - freq a M) / (1-freq (a-1) M) ∧
    (1 - freq a M) / (1-freq (a-1) M) ≤ 1 := by
  have h : (a:ℝ)+1 ≤ M := by exact_mod_cast (show a+1≤M from ham)
  have hm : (0:ℝ)<M := by linarith [Nat.cast_nonneg (α:=ℝ) a]
  have hn : 0 < 1 - freq (a-1) M := by
    rw [freq,Nat.cast_sub (show 1≤a from ha),Nat.cast_one]
    field_simp
    linarith
  rw [le_div_iff₀ hn,div_le_one hn,freq,freq,Nat.cast_sub (show 1≤a from ha),Nat.cast_one]
  constructor <;> field_simp <;> linarith

lemma factor_sign {M a : ℕ} (ha : 0<a) (ham : a<M) {t : ℝ} :
    ((M:ℝ) * penalty (freq a M) t) =
      a * (|up (freq a M) t|-1)^2 + (↑(M-a):ℝ) * (|down (freq a M) t|-1)^2 := by
  have hm := ha.trans ham
  have h : (M:ℝ) * freq a M = a := mul_div_cancel₀ _ (by positivity)
  rw [penalty,mul_add,← mul_assoc,← mul_assoc (M:ℝ),h,mul_sub,mul_one,h,Nat.cast_sub ham.le]

section
variable {M D h : ℕ}

def projF (M D h : ℕ) (t : Ax m → ℝ) :=
  mixedLaw (newRate (freq D M) (t none)) (fun j => newRate (freq h D) (t (some j)))

def projGain (M D h : ℕ) (t : Ax m → ℝ) :=
  gain M D (t none) * ∏ j, gain D h (t (some j))

def projLoss (M D h : ℕ) (t : Ax m → ℝ) :=
  M * penalty (freq D M) (t none) + ∑ j, D * penalty (freq h D) (t (some j))

def projCost (M D : ℕ) (t : Ax m → ℝ) :=
  M * t none ^ 2 + ∑ j, D * t (some j) ^ 2

lemma proj_bound (hh : 0 < h) (hd : h<D) (hm : D<M) (t : Ax m → ℝ) :
    |projGain M D h t| ≤ Real.exp ((projCost M D t - projLoss M D h t)/2) := by
  rw [projGain,abs_mul,Finset.abs_prod]
  refine le_trans (mul_le_mul (gain_bound (hh.trans hd) hm _)
    (prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => gain_bound hh hd _))
    (prod_nonneg fun _ _ => abs_nonneg _) (Real.exp_pos _).le) ?_
  rw [← Real.exp_sum,← Real.exp_add,projCost,projLoss,← sum_div]
  simp only [mul_sub,sum_sub_distrib]
  exact le_of_eq (by ring)

end

section
variable {M D h : ℕ}

def projRatio (M D h : ℕ) (t : Ax m → ℝ) : Ax m → ℝ
  | none => insertRatio M D (t none) * ∏ j, (down (freq h D) (t (some j)))⁻¹
  | some j => insertRatio D h (t (some j))

def projSum (M D h : ℕ) (t : Ax m → ℝ) (f : Grid m N → ℂ) :=
  ∑ x, weight D h x * f x * projF M D h t (cube x)^M

lemma proj_one (hh : 0 < h) (hd : h<D) (hm : D<M) (hn : M<N) (t : Ax m → ℝ) :
    projSum M D h t (fun _ : Grid m N => 1) =
      ((central M D * (central D h)^m * projGain M D h t : ℝ):ℂ) := by
  have he := shifted_grid (newRate (freq D M) (t none))
    (fun j => newRate (freq h D) (t (some j))) (fun _ => 0)
    (R:=M) (fun _ => hn) (hm.trans hn) (hd.trans (hm.trans hn))
  simp only [charMon,pow_zero,prod_const_one,binShift,zero_le,if_true,Nat.sub_zero,
    bin_gain hh hd,bin_gain (hh.trans hd) hm,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin] at he
  unfold projSum projF
  rw [he,projGain]
  push_cast
  ring

lemma proj_insert (hh : 0 < h) (hd : h<D) (hm : D<M) (hn : M+1<N) (t : Ax m → ℝ)
    (hu : up (freq D M) (t none) ≠ 0)
    (hv : ∀ j, up (freq h D) (t (some j)) ≠ 0)
    (hw : ∀ j, down (freq h D) (t (some j)) ≠ 0) (i : Ax m) :
    projSum M D h t (fun x : Grid m N => cube x i) =
      projSum M D h t (fun _ : Grid m N => 1) * projRatio M D h t i := by
  let p := newRate (freq D M) (t none)
  let b := fun j => newRate (freq h D) (t (some j))
  let k : Ax m → ℕ := fun j => if j = i then 1 else 0
  have he := shifted_grid p b k (R:=M) (N:=N) (fun j => by unfold k; split <;> omega)
    (D:=D) (h:=h) (by omega) (by omega)
  have hf := shifted_grid p b (fun _ => 0) (R:=M) (N:=N) (fun _ => by omega)
    (D:=D) (h:=h) (by omega) (by omega)
  have hk (x : Grid m N) : charMon (cube x) k = cube x i := by
    simp [charMon,k]
  simp_rw [hk] at he
  simp only [charMon,pow_zero,prod_const_one,binShift,zero_le,if_true,Nat.sub_zero] at hf
  have zero (q : ℝ) (r a : ℕ) : binShift q r a 0 = binMass q r a := by simp [binShift]
  unfold projSum projF
  rw [he,hf]
  cases i with
  | none =>
    simp only [k,if_true,reduceCtorEq,if_false,p,b,lower_count (hh.trans hd) hm hu,zero,
      lower_trials hh hd (hw _),prod_mul_distrib,projRatio,Complex.ofReal_mul,
      Complex.ofReal_prod,Complex.ofReal_inv]
    ring
  | some j =>
    have hs (l : Fin m) :
        binShift (b l) D h (k (some l)) =
        binMass (b l) D h * (if l=j then (insertRatio D h (t (some j)):ℂ) else 1) := by
      by_cases hj : l=j
      · subst l; simp [k,b,lower_count hh hd (hv j)]
      · simp [k,hj,zero]
    have hx : k none = 0 := by simp [k]
    rw [hx,zero,Nat.sub_zero]
    simp_rw [hs]
    rw [prod_mul_distrib,prod_ite_eq',if_pos (mem_univ j),projRatio,mul_assoc]

end

def meets (x : ℝ) := 0.999 ≤ |x| ∧ |x| ≤ 1.001

lemma meets.ne {x : ℝ} (hx : meets x) : x ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (by norm_num) hx.1)

lemma meets_of_sq {x d : ℝ} (hd : 1 ≤ d) (hx : d*(|x|-1)^2 ≤ 0.000001) : meets x := by
  have h := (le_mul_of_one_le_left (sq_nonneg (|x|-1)) hd).trans hx
  constructor <;> nlinarith

lemma meets_of_penalty {M a : ℕ} (ha : 0<a) (ham : a<M) {t : ℝ}
    (ht : M * penalty (freq a M) t ≤ 0.000001) :
    meets (up (freq a M) t) ∧ meets (down (freq a M) t) := by
  rw [factor_sign ha ham] at ht
  exact ⟨meets_of_sq (d:=a) (by exact_mod_cast ha) (le_of_add_le_of_nonneg_left ht
    (by positivity)),meets_of_sq (d:=↑(M-a)) (by exact_mod_cast Nat.sub_pos_of_lt ham)
    (le_of_add_le_of_nonneg_right ht (by positivity))⟩

lemma ratio_near {M a : ℕ} (ha : 0<a) (ham : a<M) {t : ℝ}
    (hu : meets (up (freq a M) t)) (hd : meets (down (freq a M) t)) :
    0.498 ≤ |insertRatio M a t| ∧ |insertRatio M a t| ≤ 1.003 := by
  obtain ⟨h1,h2⟩ := rate_ratio ha ham
  rw [insertRatio,abs_div,abs_mul,abs_of_nonneg (show 0 ≤ (1 - freq a M) /
    (1-freq (a-1) M) by linarith),le_div_iff₀ (abs_pos.mpr hu.ne),div_le_iff₀ (abs_pos.mpr hu.ne)]
  exact ⟨by nlinarith [hd.1,hu.2], by nlinarith [hd.1,hd.2,hu.1]⟩

lemma down_pos_of_slack {M a : ℕ} (ha : 0<a) (ham : a+a≤M) {t : ℝ}
    (ht : M*t^2 < (M:ℝ)/2) : 0 < down (freq a M) t := by
  have hl : a<M := by omega
  have hp := freq_open ha hl
  have hm : (0:ℝ)<M := by exact_mod_cast ha.trans hl
  have he : (M:ℝ)*freq a M = a := mul_div_cancel₀ _ hm.ne'
  have hf : (a:ℝ)+a≤M := by exact_mod_cast ham
  have hs := rate_square hp t
  have hb : (1 - freq a M)*(down (freq a M) t - 1)^2 < 1/2 := by
    have : t^2 < 1/2 := by nlinarith
    exact lt_of_le_of_lt (le_of_add_le_of_nonneg_right hs.le (mul_nonneg hp.1.le
      (sq_nonneg _))) this
  by_contra! h
  have hc : 1/2 ≤ 1-freq a M := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (show 1≤(down (freq a M) t-1)^2 by nlinarith)
    (by linarith : 0≤1-freq a M)]

lemma prod_near {d : Fin m → ℝ} (hm : m≤2)
    (hd : ∀ j, meets (d j)) (hp : ∀ j, 0 < d j) :
    0.995 ≤ ∏ j, (d j)⁻¹ ∧ ∏ j, (d j)⁻¹ ≤ 1.005 := by
  have hu (j : Fin m) : 0.998 ≤ (d j)⁻¹ ∧ (d j)⁻¹ ≤ 1.002 := by
    have h := hd j
    unfold meets at h
    rw [abs_of_pos (hp j)] at h
    rw [← one_div,le_div_iff₀ (hp j),div_le_iff₀ (hp j)]
    constructor <;> linarith
  constructor
  · refine le_trans ?_ (prod_le_prod (fun _ _ => by norm_num) (fun j _ => (hu j).1))
    rw [prod_const,card_univ,Fintype.card_fin]
    interval_cases m <;> norm_num
  · refine le_trans (prod_le_prod (fun j _ => (inv_pos.mpr (hp j)).le) (fun j _ => (hu j).2)) ?_
    rw [prod_const,card_univ,Fintype.card_fin]
    interval_cases m <;> norm_num

lemma ratio_sign {M a : ℕ} (ha : 0<a) (ham : a<M) {t : ℝ}
    (hu : up (freq a M) t ≠ 0) (_hd : down (freq a M) t ≠ 0)
    (hr : 0 ≤ insertRatio M a t) :
    penalty (freq a M) t = t^2 := by
  obtain ⟨h1,h2⟩ := rate_ratio ha ham
  have hp := freq_open ha ham
  have he := up_eq hp t
  have hf := down_eq hp t
  unfold insertRatio at hr
  rcases hu.lt_or_gt with h|h
  · replace hr := (le_div_iff_of_neg h).mp hr
    have hn : 0 < down (freq a M) t := by nlinarith [hp.1,hp.2]
    nlinarith
  · apply penalty_exact hp h.le
    replace hr := (le_div_iff₀ h).mp hr
    by_contra! hl
    nlinarith

section
variable {M D h : ℕ}

lemma proj_nonneg (hh : 0 < h) (hd : h<D) (hm : D<M) (t : Ax m → ℝ) :
    0 ≤ projLoss M D h t :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (penalty_nonneg (freq_open (hh.trans hd) hm) _))
    (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (penalty_nonneg (freq_open hh hd) _))

lemma high_peak (hh : 0 < h) (hd : h+h≤D) (hm : D<M) (hn : M+1<N)
    (hm' : m≤2) (t : Ax m → ℝ) (ht : projCost M D t < (D:ℝ)/2)
    (hl : projLoss M D h t ≤ 0.000001) :
    (∀ i : Ax m, projSum M D h t (fun x : Grid m N => cube x i) =
      projSum M D h t (fun _ : Grid m N => 1) * projRatio M D h t i) ∧
    (∀ i, 0.49 ≤ |projRatio M D h t i| ∧ |projRatio M D h t i| ≤ 1.01) ∧
    ((∀ i, 0 ≤ projRatio M D h t i) → projLoss M D h t = projCost M D t) ∧
    (projCost M D t < 1 → ∀ i, 0 ≤ projRatio M D h t i) := by
  have ha : h < D := by omega
  have hb := hh.trans ha
  have sp (j : Fin m) : 0 ≤ D * penalty (freq h D) (t (some j)) :=
    mul_nonneg (Nat.cast_nonneg _) (penalty_nonneg (freq_open hh ha) _)
  have ss (j : Fin m) : 0 ≤ D * t (some j)^2 := by positivity
  have sm (j : Fin m) : D * t (some j)^2 ≤ projCost M D t :=
    le_add_of_nonneg_of_le (by positivity) (single_le_sum (fun i _ => ss i) (mem_univ j))
  have d (j : Fin m) := down_pos_of_slack hh hd ((sm j).trans_lt ht)
  obtain ⟨hu,hv⟩ := meets_of_penalty hb hm (le_of_add_le_of_nonneg_left hl
    (sum_nonneg fun j _ => sp j))
  have f (j : Fin m) := meets_of_penalty hh ha ((single_le_sum (fun i _ => sp i)
    (mem_univ j)).trans (le_of_add_le_of_nonneg_right hl
      (mul_nonneg (Nat.cast_nonneg _) (penalty_nonneg (freq_open hb hm) (t none)))))
  have g := prod_near hm' (fun j => (f j).2) d
  have gp : 0 < ∏ j, (down (freq h D) (t (some j)))⁻¹ := lt_of_lt_of_le (by norm_num) g.1
  refine ⟨proj_insert hh ha hm hn t hu.ne (fun j => (f j).1.ne) (fun j => (d j).ne'),?_,?_,?_⟩
  · intro i
    cases i with
    | none =>
      rw [projRatio,abs_mul,abs_of_pos gp]
      obtain ⟨l,r⟩ := ratio_near hb hm hu hv
      constructor <;> nlinarith [g.1,g.2]
    | some j =>
      rw [projRatio]
      obtain ⟨l,r⟩ := ratio_near hh ha (f j).1 (f j).2
      constructor <;> linarith
  · intro hr
    have hp := hr none
    rw [projRatio] at hp
    rw [projCost,projLoss,ratio_sign hb hm hu.ne hv.ne (nonneg_of_mul_nonneg_left hp gp)]
    exact congrArg (_ + ·) (sum_congr rfl fun j _ => congrArg (_ * ·)
      (ratio_sign hh ha (f j).1.ne (f j).2.ne (hr (some j))))
  · intro hsmall i
    have pos {k a : ℕ} (ha : 0<a) (hk : a<k) {s : ℝ} (hs : k*s^2 < 1) :
        0 ≤ insertRatio k a s := by
      have x := rate_square (freq_open ha hk) s
      have e : (k:ℝ) * freq a k = a := mul_div_cancel₀ _ (by have := ha.trans hk; positivity)
      rw [← x,mul_add,← mul_assoc,← mul_assoc (k:ℝ),e,mul_sub,mul_one,e] at hs
      have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
      have h2 : (a:ℝ)+1 ≤ k := by exact_mod_cast hk
      have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (up (freq a k) s-1))
      have h4 := mul_le_mul_of_nonneg_right (show (1:ℝ)≤k-(a:ℝ) by linarith)
        (sq_nonneg (down (freq a k) s-1))
      have u : 0≤up (freq a k) s := by nlinarith [sq_nonneg (down (freq a k) s-1)]
      have v : 0≤down (freq a k) s := by nlinarith [sq_nonneg (up (freq a k) s-1)]
      exact div_nonneg (mul_nonneg (le_trans (by norm_num) (rate_ratio ha hk).1) v) u
    cases i with
    | none => exact mul_nonneg (pos hb hm (lt_of_le_of_lt (le_add_of_nonneg_right
        (sum_nonneg fun i _ => ss i)) hsmall)) gp.le
    | some j => exact pos hh ha ((sm j).trans_lt hsmall)
end

def axisMode : Ax m → Modes m
  | none => emptyMode m
  | some j => fun i => decide (i=j)

lemma axis_inj : Function.Injective (@axisMode m) := by
  intro i j he
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some k => simpa [axisMode,emptyMode] using congrFun he k
  | some k =>
    have := congrFun he k
    cases j <;> simp_all [axisMode,emptyMode]

namespace Frame
variable (a : Frame m n)

def direction (g : Modes m → ℝ) : Ax m → ℝ
  | none => g (emptyMode m) / n
  | some j => g (axisMode (some j)) / n / Real.sqrt a.p

def normShift (g : Modes m → ℝ) := projCost (n-1) a.D (a.direction g)
def lack (g : Modes m → ℝ) := projLoss (n-1) a.D a.h (a.direction g)
def lackAll (g : Modes m → ℝ) := a.relSize g - a.normShift g + a.lack g
def amplitude (g : Modes m → ℝ) :=
  projGain (n-1) a.D a.h (a.direction g) * Real.exp (-a.relSize g/2)
def bias (g : Modes m → ℝ) := projRatio (n-1) a.D a.h (a.direction g)
def surrogate (g : Modes m → ℝ) (x : Spot m n) :=
  projF (n-1) a.D a.h (a.direction g) (cube x)

lemma p_open : a.p ∈ Set.Ioo (0:ℝ) 1 :=
  freq_open (a.mark.trans a.mark_lt) a.host

lemma p_mul : ((n-1:ℕ):ℝ) * a.p = a.D := mul_div_cancel₀ _ a.Mpos.ne'

lemma shift_le (g : Modes m → ℝ) : a.normShift g ≤ a.relSize g := by
  have hi := a.p_open.1
  have h (j : Fin m) :
      (a.D:ℝ) * a.direction g (some j)^2 =
        ((n-1:ℕ):ℝ) / n^2 * (g (axisMode (some j)))^2 := by
    rw [direction,div_pow,Real.sq_sqrt hi.le,← a.p_mul]
    field_simp
  have hn : (0:ℝ) < n := by have := a.large; exact_mod_cast (show 0<n by omega)
  have eq : a.normShift g = ((n-1:ℕ):ℝ) / n^2 * ∑ i : Ax m, (g (axisMode i))^2 := by
    rw [normShift,projCost,Fintype.sum_option,mul_add,mul_sum,direction,axisMode,div_pow]
    simp_rw [h]
    ring
  have hu : ∑ i : Ax m, (g (axisMode i))^2 ≤ squareWeight g := by
    rw [← sum_image (f:=fun s => (g s)^2) axis_inj.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [eq]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  unfold relSize
  field_simp
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) (square_nn _)

lemma lack_nn (g : Modes m → ℝ) : 0 ≤ a.lack g :=
  proj_nonneg a.mark a.mark_lt a.host _

lemma lackAll_nn (g : Modes m → ℝ) : 0 ≤ a.lackAll g :=
  add_nonneg (sub_nonneg.mpr (a.shift_le g)) (a.lack_nn g)

lemma amplitude_bound (g : Modes m → ℝ) : |a.amplitude g| ≤ Real.exp (-a.lackAll g/2) := by
  rw [amplitude,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_right (proj_bound a.mark a.mark_lt a.host _)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,lackAll,normShift,lack]
  exact le_of_eq (congrArg Real.exp (by ring))

end Frame

def pureTilt (t : Ax m → ℝ) (s : Modes m) :=
  ∏ j, if s j then t (some j) else 1

def jolt (p : ℝ) (t : Ax m → ℝ) (s : Modes m) :=
  if s = emptyMode m then t none else up p (t none) * Real.sqrt p * pureTilt t s

lemma mixed_change {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (b : ℝ)
    (t : Ax m → ℝ) (z : Ax m → ℂ) :
    mixedLaw (newRate p (t none)) (fun j => newRate b (t (some j))) z =
      charLaw p b z + ∑ s, (jolt p t s:ℂ) * field p b z s := by
  have pair (j : Fin m) : coin (newRate b (t (some j))) (z (some j)) =
      ∑ r : Bool, (if r then (t (some j):ℂ) else 1) * osc b (z (some j)) r := by
    simp [osc,coin,newRate,drift,stdev]
    ring
  have hz : (z none * ∏ j, coin (newRate b (t (some j))) (z (some j))) =
      ∑ s, (pureTilt t s:ℂ) * markMode b z s := by
    simp_rw [pair]
    rw [Fintype.prod_sum,mul_sum]
    apply sum_congr rfl
    intro s _
    simp only [prod_mul_distrib,pureTilt,Complex.ofReal_prod,apply_ite Complex.ofReal,
      Complex.ofReal_one,markMode]
    ring
  have he (s : Modes m) : (jolt p t s:ℂ) * field p b z s =
      (newRate p (t none):ℂ) * ((pureTilt t s:ℂ)*markMode b z s) -
        if s=emptyMode m then (newRate p (t none):ℂ)*markMode b z (emptyMode m) -
          (drift p (t none):ℂ) * (markMode b z (emptyMode m)-1) else 0 := by
    by_cases h : s=emptyMode m
    · subst s
      simp [jolt,field,pureTilt,emptyMode,drift,stdev]
      ring
    · simp only [jolt,field,h,if_false,up_eq hp,sub_zero,Complex.ofReal_mul]
      have ep : (Real.sqrt p:ℂ)^2 = p := by exact_mod_cast Real.sq_sqrt hp.1.le
      linear_combination (up p (t none):ℂ) * (pureTilt t s:ℂ) * markMode b z s * ep
  simp_rw [he]
  rw [mixedLaw,hz,sum_sub_distrib,← mul_sum,Fintype.sum_ite_eq',char_eq_coin]
  simp only [coin,newRate,Complex.ofReal_add]
  ring

namespace Frame
variable (a : Frame m n)

include a in
lemma np : (0:ℝ) < n := by have := a.large; exact_mod_cast (show 0<n by omega)
lemma dp : (0:ℝ) < a.D := by exact_mod_cast a.mark.trans a.mark_lt

lemma np_range : a.D ≤ (n:ℝ)*a.p ∧ (n:ℝ)*a.p ≤ 2*a.D := by
  have h := a.large
  have hp := a.p_spec.1
  constructor
  · rw [← a.p_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hp
  · rw [← a.p_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n≤2*(n-1) by omega)) hp

lemma coord_abs {g : Modes m → ℝ} {L : ℝ} (hL : 1≤L) (hg : a.relSize g ≤ L^2)
    (s : Modes m) : |g s| ≤ L * Real.sqrt n := by
  have hn := a.np
  have hp : 0 ≤ L := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hn.le]
  exact (coord_le g s).trans ((div_le_iff₀ hn).mp hg)

lemma direction_small {g : Modes m → ℝ} {L : ℝ} (hL : 1≤L) (hg : a.relSize g ≤ L^2)
    (j : Fin m) : Real.sqrt a.D * |a.direction g (some j)| ≤ L := by
  have hn := a.np
  have hp := a.p_open.1
  have h : Real.sqrt a.D ≤ Real.sqrt n * Real.sqrt a.p := by
    rw [← Real.sqrt_mul hn.le]
    exact Real.sqrt_le_sqrt a.np_range.1
  rw [direction,abs_div,abs_div,abs_of_pos hn,abs_of_pos (Real.sqrt_pos.2 hp)]
  calc
    _ ≤ Real.sqrt n * Real.sqrt a.p * (L * Real.sqrt n / n / Real.sqrt a.p) :=
      mul_le_mul h (by gcongr; exact a.coord_abs hL hg _) (by positivity) (by positivity)
    _ = L := by field_simp; rw [Real.sq_sqrt hn.le]

lemma up_small {g : Modes m → ℝ} {L : ℝ} (hL : 1≤L) (hg : a.relSize g ≤ L^2) :
    Real.sqrt a.D * |up a.p (a.direction g none)-1| ≤ L := by
  have hn := a.np
  have h := rate_square a.p_open (a.direction g none)
  have hc := le_of_add_le_of_nonneg_left h.le
    (mul_nonneg (sub_nonneg.mpr a.p_spec.2) (sq_nonneg _))
  apply le_of_sq_le_sq _ (by linarith)
  rw [mul_pow,Real.sq_sqrt a.dp.le,sq_abs]
  refine (mul_le_mul_of_nonneg_right a.np_range.1 (sq_nonneg _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hc hn.le).trans ?_
  have hh := pow_le_pow_left₀ (abs_nonneg _) (a.coord_abs hL hg (emptyMode m)) 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hn.le] at hh
  rw [direction,div_pow]
  field_simp
  exact hh.trans_eq (mul_comm _ _)

end Frame

lemma uncovered (hm : m≤2) : ∀ s : Modes m,
    (∀ i, s ≠ axisMode i) → m=2 ∧ ∀ j, s j = true := by
  interval_cases m <;> decide +kernel

namespace Frame
variable (a : Frame m n)

lemma mode_size (x : Spot m n) (s : Modes m) :
    Real.sqrt n * ‖field a.p a.b (cube x) s‖ ≤ 3*a.radius x := by
  have hn : (n:ℝ) ≤ 2 * ↑(n-1:ℕ) := by
    have := a.large; exact_mod_cast (show n ≤ 2*(n-1) by omega)
  have hs : ‖field a.p a.b (cube x) s‖^2 ≤ 3 * energy a.p a.b (cube x) := by
    refine le_trans ?_ (variance_bounds a.p_spec a.b_spec a.dim (cube_unit x)).2
    rw [← parseval a.p_spec a.b_unit (cube_unit x)]
    exact single_le_sum (f:=fun i => ‖field a.p a.b (cube x) i‖^2) (fun _ _ => sq_nonneg _) (mem_univ s)
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt a.np.le,mul_pow,Real.sq_sqrt (a.cost_nn x)]
  change _ ≤ 3^2 * (↑(n-1:ℕ) * energy a.p a.b (cube x))
  refine (mul_le_mul hn hs (sq_nonneg _) (by positivity)).trans ?_
  linarith only [show 0 ≤ ↑(n-1:ℕ) * energy a.p a.b (cube x) from a.cost_nn x]

lemma osc_size (x : Spot m n) (j : Fin m) :
    Real.sqrt a.D * ‖osc a.b (cube x (some j)) true‖ ≤ a.radius x := by
  have hb := a.b_spec.1
  have hd := a.dp
  have hm := a.Mpos
  have h : ‖cube x (some j)-1‖^2 ≤ markDev (cube x) :=
    single_le_sum (f:=fun i => ‖cube x (some i)-1‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow,Real.sq_sqrt hd.le,osc,if_pos rfl,norm_mul,mul_pow,stdev,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (mul_nonneg hb
      (sub_nonneg.mpr a.b_unit.2)),Real.sq_sqrt (a.cost_nn x)]
  change _ ≤ ↑(n-1:ℕ)*energy a.p a.b (cube x)
  rw [energy,mul_add,← mul_assoc _ (a.p * a.b),← mul_assoc _ a.p a.b,a.p_mul]
  apply le_add_of_nonneg_of_le (mul_nonneg hm.le (mul_nonneg
    (mul_nonneg a.p_spec.1 (sub_nonneg.mpr a.p_spec.2)) (sq_nonneg _)))
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith) hd.le)
    h (sq_nonneg _) (by positivity)

lemma extra_size (x : Spot m n) (s : Modes m) (hs : ∀ i, s ≠ axisMode i) :
    Real.sqrt a.D * (Real.sqrt n * ‖field a.p a.b (cube x) s‖) ≤ 2*a.cost x := by
  obtain ⟨hm,hj⟩ := uncovered a.dim s hs
  have hd := Real.sqrt_pos.2 a.dp
  have hg : Real.sqrt n * Real.sqrt a.p ≤ 2 * Real.sqrt a.D := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt a.np.le,Real.sq_sqrt a.p_spec.1,Real.sq_sqrt a.dp.le]
    linarith [a.np_range.2,a.dp]
  have hp := prod_le_prod (s:=univ) (fun j _ => mul_nonneg hd.le (norm_nonneg _))
    (fun j _ => a.osc_size x j)
  rw [prod_mul_distrib,prod_const,prod_const,card_univ,Fintype.card_fin] at hp
  simp only [hm,a.radius_sq] at hp
  rw [field,if_neg (show s ≠ emptyMode m from hs none),norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),markMode,norm_mul,cube_unit x none,one_mul,norm_prod]
  simp_rw [hj]
  rw [← mul_assoc (Real.sqrt n)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg
    (prod_nonneg fun _ _ => norm_nonneg _)) hd.le).trans ?_
  linarith only [hp]

end Frame

namespace Frame
variable (a : Frame m n)

def strength (g : Modes m → ℝ) (s : Modes m) :=
  (n:ℝ) * jolt a.p (a.direction g) s

lemma shift_multiplier {g : Modes m → ℝ} {L : ℝ} (hL : 1≤L) (hg : a.relSize g ≤ L^2)
    (hd : L ≤ Real.sqrt a.D) : |up a.p (a.direction g none)| ≤ 2 := by
  have h := (a.up_small hL hg).trans hd
  have hl : |up a.p (a.direction g none)-1| ≤ 1 :=
    le_of_mul_le_mul_left (by simpa using h) (Real.sqrt_pos.2 a.dp)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hl).1], by linarith [(abs_le.mp hl).2]⟩

lemma strength_axis (g : Modes m → ℝ) (j : Fin m) :
    a.strength g (axisMode (some j)) =
      up a.p (a.direction g none) * g (axisMode (some j)) := by
  have hj : axisMode (some j) ≠ emptyMode m := fun h => by
    simpa [axisMode,emptyMode] using congrFun h j
  have ht : pureTilt (a.direction g) (axisMode (some j)) = a.direction g (some j) := by
    simp [pureTilt,axisMode]
  rw [strength,jolt,if_neg hj,ht,show a.direction g (some j) = g (axisMode (some j)) / n / Real.sqrt a.p from rfl]
  have hp := a.p_open.1
  have hn := a.np
  field_simp

lemma strength_zero (g : Modes m → ℝ) :
    a.strength g (emptyMode m) = g (emptyMode m) := by
  rw [strength,jolt,if_pos rfl,direction,mul_div_cancel₀ _ a.np.ne']

lemma strength_bound {g : Modes m → ℝ} {L : ℝ} (hL : 1≤L) (hg : a.relSize g ≤ L^2)
    (hd : L ≤ Real.sqrt a.D) (s : Modes m) :
    |a.strength g s| ≤ 2*L * Real.sqrt n := by
  have hn := a.np
  have hp := a.p_open.1
  have hl : 0 ≤ L := by linarith
  by_cases hs : s=emptyMode m
  · subst s
    rw [a.strength_zero]
    exact (a.coord_abs hL hg _).trans (by gcongr; linarith)
  obtain ⟨j,hj⟩ : ∃ j, s j = true := by
    by_contra! h
    exact hs (funext fun j => by simpa [emptyMode] using h j)
  have hh (i : Fin m) : |a.direction g (some i)| ≤ 1 :=
    le_of_mul_le_mul_left (by simpa using (a.direction_small hL hg i).trans hd)
      (Real.sqrt_pos.2 a.dp)
  have hv : |pureTilt (a.direction g) s| ≤ |a.direction g (some j)| := by
    rw [pureTilt,Finset.abs_prod]
    have hb := prod_le_prod_of_subset_of_le_one (singleton_subset_iff.mpr (mem_univ j))
      (f:=fun i => |if s i then a.direction g (some i) else 1|) (fun _ _ => abs_nonneg _)
      (fun i _ _ => by split; exact hh i; norm_num)
    simpa [hj] using hb
  rw [strength,jolt,if_neg hs,abs_mul,abs_mul,abs_mul,abs_of_pos hn,
    abs_of_pos (Real.sqrt_pos.2 hp)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_right (a.shift_multiplier hL hg hd) (Real.sqrt_nonneg _))
    hv (abs_nonneg _) (by positivity)) hn.le).trans ?_
  rw [direction,abs_div,abs_div,abs_of_pos hn,abs_of_pos (Real.sqrt_pos.2 hp)]
  calc
    _ = 2 * |g (axisMode (some j))| := by field_simp
    _ ≤ _ := by rw [mul_assoc]; gcongr; exact a.coord_abs hL hg _

end Frame

namespace Frame
variable (a : Frame m n)

def projection (g : Modes m → ℝ) (x : Spot m n) :=
  bil (embed g) (field a.p a.b (cube x))

lemma projection_eq (g : Modes m → ℝ) (x : Spot m n) :
    (n:ℂ) * (a.surrogate g x - a.wave x) = a.projection (a.strength g) x := by
  change (n:ℂ) * (mixedLaw (newRate a.p (a.direction g none))
    (fun j => newRate a.b (a.direction g (some j))) (cube x) - charLaw a.p a.b (cube x)) = _
  rw [mixed_change a.p_open,add_sub_cancel_left,mul_sum]
  simp [projection,bil,embed,strength,mul_assoc]

lemma projection_good (g : Modes m → ℝ) {x : Spot m n} (hx : a.good x) :
    a.projection g x = a.wave x * a.linear g x := by
  have hn := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (a.law_lower hx))
  simp only [projection,bil,linear,vec,if_pos hx,contrast,wave,mul_sum]
  exact sum_congr rfl fun j _ => by field_simp

lemma mode_err {g : Modes m → ℝ} {L : ℝ} (hL : 1≤L) (hg : a.relSize g ≤ L^2)
    (hd : L ≤ Real.sqrt a.D) (x : Spot m n) (s : Modes m) :
    Real.sqrt a.D * |a.strength g s - g s| * ‖field a.p a.b (cube x) s‖ ≤
      6*L^2*(1+a.cost x) := by
  have h0 := a.cost_nn x
  have hl : 0 ≤ L := by linarith
  by_cases hs : ∃ i, s = axisMode i
  · obtain ⟨i,rfl⟩ := hs
    cases i with
    | none =>
      rw [axisMode,a.strength_zero,sub_self,abs_zero,mul_zero,zero_mul]
      positivity
    | some j =>
      rw [a.strength_axis,← sub_one_mul,abs_mul,← mul_assoc]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul (a.up_small hL hg)
        (a.coord_abs hL hg _) (abs_nonneg _) hl) (norm_nonneg _)).trans ?_
      rw [show ∀ r : ℝ, L*(L*Real.sqrt n)*r = L^2*(Real.sqrt n*r) by intro; ring]
      refine (mul_le_mul_of_nonneg_left (a.mode_size x _) (sq_nonneg _)).trans ?_
      rw [mul_comm 6,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [a.radius_sq x]) (sq_nonneg _)
  · push Not at hs
    have hb := (abs_sub _ _).trans (add_le_add (a.strength_bound hL hg hd s) (a.coord_abs hL hg s))
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))
      (norm_nonneg _)).trans ?_
    rw [show ∀ r : ℝ, Real.sqrt a.D * (2*L*Real.sqrt n + L*Real.sqrt n)*r =
      3*L*(Real.sqrt a.D*(Real.sqrt n*r)) by intro; ring]
    refine (mul_le_mul_of_nonneg_left (a.extra_size x s hs) (by positivity)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right (show L≤L^2 by nlinarith) h0]

lemma projection_err {g : Modes m → ℝ} {L : ℝ} (hL : 1≤L) (hg : a.relSize g ≤ L^2)
    (hd : L ≤ Real.sqrt a.D) (x : Spot m n) :
    Real.sqrt a.D * ‖a.projection (a.strength g) x - a.projection g x‖ ≤
      24*L^2*(1+a.cost x) := by
  rw [projection,projection,bil,bil,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (g:=fun _ => 6*L^2*(1+a.cost x)) (fun s _ => ?_)).trans ?_
  · rw [← sub_mul,norm_mul,embed,embed,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,← mul_assoc]
    exact a.mode_err hL hg hd x s
  · rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    have hc : ((2^m:ℕ):ℝ)≤4 := by have := a.dim; interval_cases m <;> norm_num
    have h0 := a.cost_nn x
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

end Frame

lemma power_sub_est {z w : ℂ} {R : ℝ} (hz : ‖z‖≤R) (hw : ‖w‖≤R) (M : ℕ) :
    ‖z^M - w^M‖ ≤ (M:ℝ)*‖z-w‖*R^(M-1) := by
  have h := (norm_nonneg z).trans hz
  induction M with
  | zero => simp
  | succ M ih =>
    rw [pow_succ,pow_succ,show z^M*z-w^M*w = z^M*(z-w)+(z^M-w^M)*w by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,Nat.add_sub_cancel,Nat.cast_succ]
    refine (add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz M)
      (norm_nonneg _)) (mul_le_mul ih hw (norm_nonneg _) (by positivity))).trans ?_
    cases M <;> simp only [Nat.cast_zero,zero_mul,Nat.add_sub_cancel,pow_succ] <;>
      exact le_of_eq (by ring)

lemma expo_window {M : ℕ} (hm : 2 ≤ M) {c L : ℝ} (hc : 0 ≤ c)
    (k : ℕ) (hk : M-1≤k) (hk' : k≤M) :
    Real.exp ((7000*L^2-c/48)/(M:ℝ))^k ≤ Real.exp (7000*L^2-c/96) := by
  have hf : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have h1 : (M:ℝ)≤2*k := by exact_mod_cast (show M≤2*k by omega)
  have h2 : (k:ℝ)≤M := by exact_mod_cast hk'
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h1 hc,mul_le_mul_of_nonneg_right h2 (sq_nonneg L)]

lemma expo_delta {M : ℕ} (hm : 0<M) {z : ℂ} (hz : ‖z‖≤M) :
    ‖(M:ℂ)*(Complex.exp (z/M)-1)-z‖ ≤ ‖z‖^2/M := by
  have hn : (0:ℝ)<M := by exact_mod_cast hm
  have hp : ‖z/(M:ℂ)‖ ≤ 1 := by rw [norm_div,Complex.norm_natCast]; exact (div_le_one hn).mpr hz
  rw [show (M:ℂ)*(Complex.exp (z/M)-1)-z = (M:ℂ)*(Complex.exp (z/M)-1-z/M)
    by rw [mul_sub _ _ (z/(M:ℂ)),mul_div_cancel₀ _ (by exact_mod_cast hm.ne' : (M:ℂ)≠0)], norm_mul,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_sub_id_le hp) hn.le).trans ?_
  rw [norm_div,Complex.norm_natCast,div_pow]
  exact le_of_eq (by field_simp)

namespace Frame
variable (a : Frame m n)

lemma sdiff_le {g : Modes m → ℝ} {L : ℝ} (hL : 1≤L) (hg : a.relSize g ≤ L^2)
    (hd : L ≤ Real.sqrt a.D) (x : Spot m n) :
    (n:ℝ)*‖a.surrogate g x-a.wave x‖ ≤ 24*L*a.radius x := by
  rw [← Complex.norm_natCast,← norm_mul,a.projection_eq,projection,bil]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => 6*L*a.radius x) (fun s _ => ?_)).trans ?_
  · rw [norm_mul,embed,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (a.strength_bound hL hg hd s) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (a.mode_size x s) (by linarith : 0≤2*L)).trans_eq (by ring)
  · rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    have hc : ((2^m:ℕ):ℝ)≤4 := by have := a.dim; interval_cases m <;> norm_num
    have hl : 0≤L := by linarith
    have hx : 0≤a.radius x := Real.sqrt_nonneg _
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

def ceilingExp (L : ℝ) (x : Spot m n) :=
  Real.exp ((7000*L^2-a.cost x/48)/((n-1:ℕ):ℝ))

def clone (g : Modes m → ℝ) (x : Spot m n) :=
  a.wave x * Complex.exp (a.linear g x/((n-1:ℕ):ℂ))

lemma compact_bounds {g : Modes m → ℝ} {L : ℝ} (hL : 1≤L) (hg : a.relSize g ≤ L^2)
    (hd : L ≤ Real.sqrt a.D) (x : Spot m n) :
    ‖a.surrogate g x‖ ≤ a.ceilingExp L x ∧ ‖a.clone g x‖ ≤ a.ceilingExp L x ∧
    ‖a.linear g x‖ ≤ ↑(n-1:ℕ) := by
  have hm := a.Mpos
  have hp : 0≤L := by linarith
  have hx : 0≤a.radius x := Real.sqrt_nonneg _
  have hl := (a.linear_le g x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hp,hg⟩) (by norm_num)) hx)
  have ht : (↑(n-1:ℕ):ℝ) * energy a.p a.b (cube x) = a.cost x := rfl
  refine ⟨?_,?_,?_⟩
  · unfold ceilingExp
    apply le_trans _ (Real.add_one_le_exp _)
    rw [← sub_le_iff_le_add,le_div_iff₀ hm]
    have h := (variance_bounds a.p_spec a.b_spec a.dim (cube_unit x)).1
    have h1 : ‖a.wave x‖ ≤ 1-energy a.p a.b (cube x)/24 := by
      unfold wave; linarith [sq_nonneg (‖charLaw a.p a.b (cube x)‖-1)]
    have h2 := (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1 :
      (↑(n-1:ℕ):ℝ) ≤ n) (norm_nonneg _)).trans (a.sdiff_le hL hg hd x)
    linarith only [mul_le_mul_of_nonneg_left (norm_sub_norm_le (a.surrogate g x) (a.wave x)) hm.le,
      h2,mul_le_mul_of_nonneg_left h1 hm.le,ht,sq_nonneg (a.radius x-576*L),
      a.radius_sq x,sq_nonneg L]
  · rw [clone,norm_mul,Complex.norm_exp]
    refine (mul_le_mul (decay_bound a.p_spec a.b_spec a.dim (cube_unit x))
      (Real.exp_le_exp.mpr (Complex.re_le_norm _)) (by positivity) (by positivity)).trans ?_
    rw [norm_div,Complex.norm_natCast,← Real.exp_add,ceilingExp,Real.exp_le_exp]
    field_simp
    linarith only [ht,hl,sq_nonneg (a.radius x-96*L),a.radius_sq x,sq_nonneg L]
  · by_cases h : a.good x
    · have hu : L^2 ≤ ↑(n-1:ℕ) := by
        have ht' := pow_le_pow_left₀ hp hd 2
        rw [Real.sq_sqrt a.dp.le] at ht'
        exact ht'.trans (by exact_mod_cast a.host.le)
      have ht' := a.small
      have hs := a.linear_sq g x
      apply le_of_sq_le_sq _ hm.le
      refine hs.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (hg.trans hu) (by norm_num))
        (show a.cost x≤a.T from h) (a.cost_nn _) (by positivity)).trans ?_)
      nlinarith
    · simp [linear,vec,h,bil]

end Frame

namespace Frame
variable (a : Frame m n)

lemma sqrtD_le : Real.sqrt a.D ≤ ↑(n-1:ℕ) := by
  have hp : (1:ℝ)≤a.D := by exact_mod_cast a.mark.trans a.mark_lt
  exact (Real.sqrt_le_iff.mpr ⟨a.dp.le,(by nlinarith : (a.D:ℝ)≤(a.D:ℝ)^2)⟩).trans
    (by exact_mod_cast a.host.le)

lemma clone_step {g : Modes m → ℝ} {L : ℝ} (hL : 1≤L) (hg : a.relSize g ≤ L^2)
    (hd : L ≤ Real.sqrt a.D) {x : Spot m n} (hx : a.good x) :
    Real.sqrt a.D * (↑(n-1:ℕ) * ‖a.surrogate g x-a.clone g x‖) ≤
      64*L^2*(1+a.cost x) := by
  let r : ℂ := a.surrogate g x - a.wave x
  let s := a.linear g x
  let M := n-1
  let w := a.wave x
  let z := (M:ℂ)*(Complex.exp (s/M)-1)-s
  have hn : (M:ℂ) = n-1 := by
    have := a.large; simp [M,Nat.cast_sub (show 1≤n by omega)]
  have hm : (0:ℝ)<M := a.Mpos
  have he : (M:ℂ) * (a.surrogate g x-a.clone g x) =
      (a.projection (a.strength g) x - a.projection g x) - r - w*z := by
    rw [← a.projection_eq,a.projection_good g hx]
    unfold clone
    change (M:ℂ)*(a.surrogate g x-w*Complex.exp (s/M)) =
      (n:ℂ)*r-w*s-r-w*((M:ℂ)*(Complex.exp (s/M)-1)-s)
    rw [hn]; unfold r w; ring
  have hz : Real.sqrt a.D*‖w*z‖ ≤ 12*L^2*a.cost x := by
    rw [norm_mul]
    have hh : ‖w‖*‖z‖ ≤ ‖s‖^2/M :=
      (mul_le_of_le_one_left (norm_nonneg _) (a.wave_bound x)).trans
        (expo_delta (by exact_mod_cast hm) (a.compact_bounds hL hg hd x).2.2)
    refine (mul_le_mul a.sqrtD_le hh (by positivity) hm.le).trans ?_
    rw [mul_div_cancel₀ _ hm.ne']
    exact (a.linear_sq g x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg (by norm_num)) (a.cost_nn _))
  have hr : Real.sqrt a.D * ‖r‖ ≤ 24*L^2*(1+a.cost x) := by
    have hu : Real.sqrt a.D ≤ n := a.sqrtD_le.trans (by exact_mod_cast Nat.sub_le n 1)
    refine ((mul_le_mul_of_nonneg_right hu (norm_nonneg r)).trans (a.sdiff_le hL hg hd x)).trans ?_
    exact mul_le_mul (by nlinarith) (by nlinarith [a.radius_sq x]) (Real.sqrt_nonneg _)
      (by positivity)
  rw [← Complex.norm_natCast (n-1),← norm_mul,he]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    (norm_sub_le _ r) le_rfl)) (Real.sqrt_nonneg _)).trans ?_
  linarith only [a.projection_err hL hg hd x,hr,hz,sq_nonneg L,mul_nonneg (sq_nonneg L) (a.cost_nn x)]

end Frame

lemma absorb_window {c : ℝ} (_hc : 0 ≤ c) (L : ℝ) :
    (1+c) * Real.exp (7000*L^2-c/96) ≤
      192 * Real.exp (7000*L^2) * Real.exp (-(1/192)*c) := by
  have h : 1+c ≤ 192 * Real.exp (c/192) := by linarith [Real.add_one_le_exp (c/192)]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  exact le_of_eq (by ring_nf)

namespace Frame
variable (a : Frame m n)

def price (L : ℝ) := (12288*L^2/Real.sqrt a.D+Real.exp (-a.T/192))*Real.exp (7000*L^2)

lemma price_pos (L : ℝ) : 0 < a.price L := by unfold price; positivity

lemma pow_sur {g : Modes m → ℝ} {L : ℝ} (hL : 1≤L) (hg : a.relSize g ≤ L^2)
    (hd : L ≤ Real.sqrt a.D) (x : Spot m n) :
    ‖a.surrogate g x ^ (n-1) - a.law x ^ (n-1) * Complex.exp (a.linear g x)‖ ≤
      a.price L * Real.exp (-(1/192)*a.cost x) := by
  have hl := a.large
  have hn : 2 ≤ n-1 := by omega
  have he := expo_window (L:=L) hn (a.cost_nn x)
  obtain ⟨hz,hw,_⟩ := a.compact_bounds hL hg hd x
  have hp := Real.sqrt_pos.2 a.dp
  by_cases hx : a.good x
  · have ha : a.law x ^ (n-1) * Complex.exp (a.linear g x) = a.clone g x ^ (n-1) := by
      rw [law,if_pos hx,clone,mul_pow,← Complex.exp_nat_mul,
        mul_div_cancel₀ _ (show ((n-1:ℕ):ℂ)≠0 by exact_mod_cast (show n-1≠0 by omega))]
      rfl
    rw [ha]
    refine (power_sub_est hz hw (n-1)).trans ?_
    have hh := (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact a.clone_step hL hg hd hx :
      ↑(n-1:ℕ) * ‖a.surrogate g x-a.clone g x‖ * Real.sqrt a.D ≤ 64*L^2*(1+a.cost x))
    refine (mul_le_mul hh (he _ le_rfl (Nat.sub_le _ _)) (by positivity)
      (by have := a.cost_nn x; positivity)).trans ?_
    rw [show 64*L^2*(1+a.cost x)/Real.sqrt a.D = 64*L^2/Real.sqrt a.D*(1+a.cost x)
      by ring,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (absorb_window (a.cost_nn x) L) (by positivity)).trans ?_
    unfold price
    rw [add_mul,add_mul]
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)
  · rw [law,if_neg hx,zero_pow (by omega : n-1≠0),zero_mul,sub_zero,norm_pow]
    refine ((pow_le_pow_left₀ (norm_nonneg _) hz _).trans (he _ (Nat.sub_le _ _) le_rfl)).trans ?_
    rw [price,add_mul,add_mul]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    unfold good at hx
    linarith

end Frame

namespace Frame
variable (a : Frame m n)

def plain (g : Modes m → ℝ) (P : Spot m n → ℂ) :=
  a.mean (fun x => P x * Complex.exp (a.linear g x)) * (Real.exp (-a.relSize g/2):ℂ)

def direct (g : Modes m → ℝ) (P : Spot m n → ℂ) :=
  projSum (n-1) a.D a.h (a.direction g) P / (a.massOne:ℂ) * (Real.exp (-a.relSize g/2):ℂ)

def margin (L : ℝ) := a.price L * 27648^(m+1)

lemma margin_nn (L : ℝ) : 0 ≤ a.margin L :=
  mul_nonneg (a.price_pos L).le (by positivity)

lemma plain_error {g : Modes m → ℝ} {L : ℝ} (hL : 1≤L) (hg : a.relSize g ≤ L^2)
    (hd : L ≤ Real.sqrt a.D) {P : Spot m n → ℂ} (hP : ∀ x, ‖P x‖≤1) :
    ‖a.direct g P - a.plain g P‖ ≤ a.margin L := by
  rw [direct,plain,← sub_mul,norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (by linarith [a.rel_nn g]))).trans ?_
  have he := envelope m (show (1/192:ℝ) ∈ Set.Ioc 0 1 by constructor <;> norm_num)
    a.mark a.mark_lt a.host (N:=n+1) (by omega)
  apply le_of_mul_le_mul_right _ a.mass_pos
  rw [projSum,sum_div,mean,← sum_sub_distrib,margin,mul_assoc,
    show (27648:ℝ) = 144/(1/192) by norm_num]
  refine ((mul_le_mul_of_nonneg_right (norm_sum_le _ _) a.mass_pos.le).trans ?_).trans
    (mul_le_mul_of_nonneg_left he (a.price_pos L).le)
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun x _ => ?_
  let d := a.surrogate g x ^ (n-1) - a.law x ^ (n-1) * Complex.exp (a.linear g x)
  change ‖weight a.D a.h x * P x * a.surrogate g x ^ (n-1) / (a.massOne:ℂ) -
    a.density x * (P x * Complex.exp (a.linear g x))‖ * a.massOne ≤ _
  rw [show weight a.D a.h x * P x * a.surrogate g x ^ (n-1) / (a.massOne:ℂ) -
      a.density x * (P x * Complex.exp (a.linear g x)) =
      weight a.D a.h x * P x * d / (a.massOne:ℂ) by unfold density base d; ring,
    norm_div,Complex.norm_of_nonneg a.mass_pos.le,div_mul_cancel₀ _ a.mass_pos.ne',
    norm_mul,norm_mul,mul_left_comm (a.price L)]
  exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (hP x)) (a.pow_sur hL hg hd x)
    (norm_nonneg d) (norm_nonneg _)

lemma direct_one (g : Modes m → ℝ) : a.direct g (fun _ => 1) = a.amplitude g := by
  rw [direct,proj_one a.mark a.mark_lt a.host (by omega),amplitude,Complex.ofReal_mul _ (projGain _ _ _ _),
    Complex.ofReal_mul _ (Real.exp _),show ((central (n-1) a.D * central a.D a.h ^ m:ℝ):ℂ) = a.massOne from rfl,
    mul_div_cancel_left₀ _ (show (a.massOne:ℂ)≠0 by exact_mod_cast a.mass_pos.ne')]

end Frame

def ticket (b : Bool) (u : ℝ) := |1 + (if b then -1 else 1)*u|/2

lemma ticket_nn (b : Bool) (u : ℝ) : 0 ≤ ticket b u := by unfold ticket; positivity

lemma ticket_sum {u : ℝ} (h : |u|≤1.01) :
    ticket true u + ticket false u ≤ 1.01 := by
  simp only [ticket,if_true,Bool.false_eq_true,if_false,one_mul,neg_one_mul]
  obtain ⟨l,r⟩ := abs_le.mp h
  rw [abs_le] at h
  simp only [abs_eq_max_neg,max_def]
  split_ifs <;> linarith

lemma ticket_wrong {u : ℝ} (h : 0.49≤|u|) (h' : |u|≤1.01) (b : Bool)
    (hb : if b then 0≤u else u≤0) : ticket b u ≤ 0.255 := by
  cases b
  · change u≤0 at hb
    rw [abs_of_nonpos hb] at h h'
    rw [ticket,if_neg (by decide),one_mul,div_le_iff₀ (by norm_num),abs_le]
    constructor <;> linarith
  · change 0≤u at hb
    rw [abs_of_nonneg hb] at h h'
    rw [ticket,if_pos rfl,neg_one_mul,div_le_iff₀ (by norm_num),abs_le]
    constructor <;> linarith

namespace Frame
variable (a : Frame m n)

lemma direct_bound (g : Modes m → ℝ) :
    ‖a.direct g (fun _ => 1)‖ ≤ Real.exp (-a.lackAll g/2) := by
  rw [a.direct_one,Complex.norm_real,Real.norm_eq_abs]
  exact a.amplitude_bound g

lemma peak_info (g : Modes m → ℝ) (hd : a.relSize g < (a.D:ℝ)/2)
    (hl : a.lackAll g ≤ 0.000001) :
    (∀ i b, ‖a.direct g (vote i b)‖ ≤ ticket b (a.bias g i)) ∧
    (∀ i, 0.49 ≤ |a.bias g i| ∧ |a.bias g i| ≤ 1.01) ∧
    ((∀ i, 0 ≤ a.bias g i) → a.relSize g = a.lackAll g) ∧
    (a.relSize g < 1 → ∀ i, 0 ≤ a.bias g i) := by
  have hh : a.lack g ≤ 0.000001 := le_of_add_le_of_nonneg_right hl (sub_nonneg.mpr (a.shift_le g))
  obtain ⟨he,hs,hp,hq⟩ := high_peak a.mark a.slack a.host
    (N:=n+1) (by have := a.large; omega) a.dim (a.direction g) ((a.shift_le g).trans_lt hd) hh
  refine ⟨?_,hs,fun h => ?_,fun h => hq ((a.shift_le g).trans_lt h)⟩
  · intro i b
    let t := a.direction g
    let f := fun x : Spot m n => a.surrogate g x ^ (n-1)
    have hr : projSum (n-1) a.D a.h t (vote i b : Spot m n → ℂ) =
        projSum (n-1) a.D a.h t (fun _ : Spot m n => 1) *
          ((1+signBit b*(a.bias g i:ℂ))/2) := by
      rw [← mul_div_assoc,mul_add,mul_one,mul_left_comm _ (signBit b)]
      unfold bias
      rw [← he i]
      unfold projSum
      rw [mul_sum,← sum_add_distrib,sum_div]
      exact sum_congr rfl fun x _ => by unfold vote cube; ring
    have hb : a.direct g (vote i b) = a.direct g (fun _ => 1) *
        ((1+signBit b*(a.bias g i:ℂ))/2) := by
      unfold direct
      rw [hr]; ring
    rw [hb,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ((a.direct_bound g).trans
      (Real.exp_le_one_iff.mpr (by linarith [a.lackAll_nn g])))).trans ?_
    have h : (1+signBit b*(a.bias g i:ℂ)) = ((1+(if b then -1 else 1)*a.bias g i:ℝ):ℂ) :=
      by cases b <;> simp [signBit]
    rw [norm_div,h,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
    exact le_rfl
  · have hu : a.lack g = a.normShift g := hp h
    rw [lackAll,hu,sub_add_cancel]

end Frame

section
variable {m k : ℕ}

def ballotMass (w : Ax m → Bool → ℝ) (d : Ballot m k) :=
  ∏ j, ∏ t, w j (d j t)

def voteMass (w : Ax m → Bool → ℝ) := ∏ j, (w j true + w j false)

lemma ballot_total (w : Ax m → Bool → ℝ) :
    (∑ d : Ballot m k, ballotMass w d) = voteMass w ^ k := by
  unfold ballotMass
  rw [← Fintype.prod_sum (fun j (s : Fin k → Bool) => ∏ t, w j (s t)),voteMass,← prod_pow]
  refine prod_congr rfl fun j _ => ?_
  rw [← Fintype.prod_sum (fun _ : Fin k => w j),prod_const,card_univ,
    Fintype.card_fin,Fintype.sum_bool]

def wrong (s : Fin k → Bool) (b : Bool) := ∑ i, if s i = b then 1 else 0

lemma wrong_false {d : Ballot m k} (h : passed d) (j : Ax m) :
    k ≤ 2*wrong (d j) false := by
  have he := minus_flip (d j)
  have hu : minusCount (fun t => !(d j t)) = wrong (d j) false := by
    simp [wrong,minusCount]
  rw [hu,Fintype.card_fin] at he
  have hh := h j
  omega

lemma wrong_true {d : Ballot m k} (h : ¬passed d) :
    ∃ j, k ≤ 2*wrong (d j) true := by
  unfold passed at h
  push Not at h
  exact h

def boost (w : Ax m → Bool → ℝ) (j : Ax m) (b : Bool) (R : ℝ) :=
  fun i s => w i s * (if i = j ∧ s = b then R^2 else 1)

lemma ballot_boost (w : Ax m → Bool → ℝ) (j : Ax m) (b : Bool) (R : ℝ)
    (d : Ballot m k) :
    ballotMass (boost w j b R) d = ballotMass w d * R^(2*wrong (d j) b) := by
  unfold ballotMass boost
  simp only [prod_mul_distrib]
  congr 1
  rw [prod_eq_single j]
  · simp only [true_and,wrong,pow_mul,← Finset.prod_pow_eq_pow_sum]
    exact prod_congr rfl fun t _ => by split <;> simp
  · intro i _ hi; simp [hi]
  · simp

end

section
variable {m k : ℕ}

lemma tilted_ballot {w : Ax m → Bool → ℝ} (hw : ∀ j b, 0 ≤ w j b) {R : ℝ} (hr : 1 ≤ R)
    (j : Ax m) (b : Bool) (d : Ballot m k) (hd : k ≤ 2*wrong (d j) b) :
    ballotMass w d ≤ ballotMass (boost w j b R) d / R^k := by
  rw [ballot_boost,le_div_iff₀ (pow_pos (by linarith) k)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hd)
    (prod_nonneg fun _ _ => prod_nonneg fun _ _ => hw _ _)

lemma boost_pos {w : Ax m → Bool → ℝ} (hw : ∀ j b, 0 ≤ w j b) (R : ℝ)
    (j : Ax m) (b : Bool) (d : Ballot m k) : 0 ≤ ballotMass (boost w j b R) d := by
  rw [ballot_boost,pow_mul]
  exact mul_nonneg (prod_nonneg fun _ _ => prod_nonneg fun _ _ => hw _ _) (by positivity)

lemma accept_est {A R : ℝ} (hA : 0 ≤ A) (hr : 1 ≤ R) {w : Ax m → Bool → ℝ}
    (hw : ∀ j b, 0 ≤ w j b) (j : Ax m) (f : Ballot m k → ℂ)
    (hf : ∀ d, ‖f d‖ ≤ A * ballotMass w d) :
    ‖∑ d, if passed d then f d else 0‖ ≤ A * (voteMass (boost w j false R) / R)^k := by
  rw [div_pow,← ballot_total (k:=k), sum_div, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
  split
  · exact le_trans (hf d) (mul_le_mul_of_nonneg_left
      (tilted_ballot hw hr j false d (wrong_false ‹_› j)) hA)
  · rw [norm_zero]
    exact mul_nonneg hA (div_nonneg (boost_pos hw _ _ _ _) (pow_nonneg (by linarith) _))

end

lemma reject_est {A R : ℝ} (hA : 0 ≤ A) (hr : 1 ≤ R) {w : Ax m → Bool → ℝ}
    (hw : ∀ j b, 0 ≤ w j b) (f : Ballot m k → ℂ)
    (hf : ∀ d, ‖f d‖ ≤ A * ballotMass w d) :
    ‖(∑ d, f d) - (∑ d, if passed d then f d else 0)‖ ≤
      A * ∑ j, (voteMass (boost w j true R) / R)^k := by
  have hr0 : 0 < R := by linarith
  have he (j) : (voteMass (boost w j true R) / R)^k =
      ∑ d : Ballot m k, ballotMass (boost w j true R) d / R^k := by
    rw [← sum_div,ballot_total,div_pow]
  simp_rw [he]
  rw [sum_comm (s:=(univ : Finset (Ax m))),mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
  have hp (j) : 0 ≤ ballotMass (boost w j true R) d / R^k :=
    div_nonneg (boost_pos hw _ _ _ _) (by positivity)
  split
  · rw [sub_self,norm_zero]
    exact mul_nonneg hA (sum_nonneg fun j _ => hp j)
  · rename_i hh
    obtain ⟨j,hj⟩ := wrong_true hh
    rw [sub_zero]
    refine (hf d).trans (mul_le_mul_of_nonneg_left ?_ hA)
    exact (tilted_ballot hw hr j true d hj).trans
      (single_le_sum (f:=fun i => ballotMass (boost w i true R) d / R^k)
        (fun i _ => hp i) (mem_univ j))

lemma panel_prod (s : Panel m k n) (w : Ax m → Bool → ℝ) (d : Ballot m k)
    (b : Fin n → ℝ) (h : ∀ j t, b (s (j,t)) = w j (d j t))
    (hu : ∀ i, i ∉ Set.range s → b i = 1) : ∏ i, b i = ballotMass w d := by
  rw [← prod_subset (subset_univ (univ.image s))
    (fun i _ hi => hu i (fun ⟨p,hp⟩ => hi (mem_image.mpr ⟨p,mem_univ _,hp⟩))),
    prod_image s.injective.injOn,Fintype.prod_prod_type]
  simp only [h,ballotMass]

lemma vote_boost_bound {C B : ℝ} {w : Ax m → Bool → ℝ} (hw : ∀ i b, 0 ≤ w i b)
    (h : ∀ i, w i true + w i false ≤ C) (j : Ax m) (b : Bool) (R : ℝ)
    (hb : w j (!b) + w j b * R^2 ≤ B) :
    voteMass (boost w j b R) ≤ B * C^m := by
  unfold voteMass
  rw [← mul_prod_erase _ _ (mem_univ j)]
  have he : boost w j b R j true + boost w j b R j false =
      w j (!b) + w j b * R^2 := by cases b <;> simp [boost,add_comm]
  rw [he]
  have hp : 0 ≤ w j (!b) + w j b * R^2 :=
    add_nonneg (hw _ _) (mul_nonneg (hw _ _) (sq_nonneg _))
  refine mul_le_mul hb ?_ ?_ (hp.trans hb)
  · have hc : (univ.erase j).card = m := by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_option,Fintype.card_fin]; omega
    conv_rhs => rw [← hc, ← prod_const]
    refine prod_le_prod (fun i hi => ?_) (fun i hi => ?_)
    · simp only [boost,(mem_erase.mp hi).1,false_and,if_false,mul_one]
      exact add_nonneg (hw _ _) (hw _ _)
    · simpa [boost,(mem_erase.mp hi).1] using h i
  · refine prod_nonneg fun i hi => ?_
    simp only [boost,(mem_erase.mp hi).1,false_and,if_false,mul_one]
    exact add_nonneg (hw _ _) (hw _ _)

section
variable {α : Type} {l : Filter α} {N : α → ℕ} {m : ℕ}

lemma margin_limit (a : ∀ i, Frame m (N i)) (hn : Tendsto N l atTop)
    (hd : Tendsto (fun i => (a i).D) l atTop)
    (ht : ∀ᶠ i in l, (a i).T = cutoff (N i)) (L : ℝ) :
    Tendsto (fun i => (a i).margin L) l (𝓝 0) := by
  have hD : Tendsto (fun i => Real.sqrt (a i).D) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hd)
  have h₁ := hD.inv_tendsto_atTop.const_mul (12288*L^2)
  have h₂ := (cutoff_exp (c:=1/192) (by norm_num) 0).comp hn
  have h := ((h₁.add h₂).mul_const (Real.exp (7000*L^2))).mul_const (27648^(m+1))
  simp only [mul_zero,add_zero,zero_mul] at h
  refine h.congr' ?_
  filter_upwards [ht] with i hi
  simp only [Frame.margin,Frame.price,hi,Function.comp_apply,Pi.inv_apply]
  ring

end

def ballotPrice (u : Ax m → ℝ) (j : Ax m) (b : Bool) :=
  ticket b (u j) + 0.004

lemma price_floor (u : Ax m → ℝ) (j : Ax m) (b : Bool) :
    0.004 ≤ ballotPrice u j b :=
  le_add_of_nonneg_left (ticket_nn _ _)

lemma boost_ticket (hm : m≤2) {u : Ax m → ℝ}
    (hu : ∀ i, 0.49 ≤ |u i| ∧ |u i| ≤ 1.01) (j : Ax m) (b : Bool)
    (hb : if b then 0≤u j else u j≤0) :
    voteMass (boost (ballotPrice u) j b (3/2)) / (3/2) ≤ 0.94 := by
  have hw (i) (s) : 0 ≤ ballotPrice u i s :=
    le_trans (by norm_num) (price_floor _ _ _)
  have hs (i) : ballotPrice u i true + ballotPrice u i false ≤ 1.02 := by
    unfold ballotPrice
    linarith only [ticket_sum (hu i).2]
  have h : ballotPrice u j (!b) + ballotPrice u j b * (3/2)^2 ≤ 1.35 := by
    have hz : ballotPrice u j b ≤ 0.259 := by
      unfold ballotPrice
      linarith only [ticket_wrong (hu j).1 (hu j).2 b hb]
    cases b <;> simp only [Bool.not_true,Bool.not_false] <;> linarith only [hs j,hz]
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<3/2)]
  refine (vote_boost_bound hw hs j b (3/2) h).trans ?_
  have hx := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤1.02) hm
  linarith only [hx]

namespace Frame
variable (a : Frame m n)

def localW (τ : Pins m n) (g : Modes m → ℝ) (P : Spot m n → ℂ) (x : Spot m n) :=
  a.density x * P x * a.response τ x * fieldFactor n (a.vec x) g

lemma waveProd_le (τ : Pins m n) : ‖a.waveProd τ‖ ≤ 1 := by
  apply (a.wave_decay τ).trans
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (a.barrier_nn _)) (by positivity))

lemma response_le {C : ℝ} {τ : Pins m n} (ht : a.consistent τ)
    (hc : a.barrier τ ≤ C*((n-1:ℕ):ℝ)) {x : Spot m n} (hx : a.good x) :
    ‖a.response τ x‖ ≤ Real.exp (6*C) :=
  (a.response_bounds τ hx).1.trans (Real.exp_le_exp.mpr (a.response_cap ht hc hx))

lemma field_formula (g : Modes m → ℝ) (x : Spot m n) :
    fieldFactor n (a.vec x) g = Complex.exp (a.linear g x) *
      Complex.exp (a.diagTerm x) * (Real.exp (-a.relSize g/2):ℂ) := by
  have h : bil (embed g) (embed g) = (squareWeight g:ℂ) := by
    simp [bil,squareWeight,embed,pow_two]
  rw [fieldFactor,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add,h]
  unfold linear diagTerm relSize
  push_cast
  congr 1
  ring

lemma tilt_delta {C : ℝ} {τ : Pins m n} (ht : a.consistent τ)
    (hc : a.barrier τ ≤ C*((n-1:ℕ):ℝ)) {x : Spot m n} (hx : a.good x) :
    ‖a.response τ x * Complex.exp (a.diagTerm x) - a.waveProd τ‖ ≤
      Real.exp (6*C)*(a.slope τ*a.radius x + 12/n*a.radius x^2) := by
  have hn : (0:ℝ)<n := by have := a.large; exact_mod_cast (show 0<n by omega)
  have hh : 2 * ‖a.diagTerm x‖ ≤ 12/n * a.radius x^2 := by
    rw [a.radius_sq,div_mul_eq_mul_div,le_div_iff₀ hn]
    linarith only [a.diag_cost x]
  rw [mul_add,add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a.response τ x) _).trans
    (add_le_add ?_ (a.response_delta ht hc hx))
  rw [← mul_sub_one,norm_mul]
  exact mul_le_mul (a.response_le ht hc hx)
    ((Complex.norm_exp_sub_one_le (a.diag_small x)).trans hh)
    (norm_nonneg _) (Real.exp_pos _).le

lemma outside {x : Spot m n} (hx : ¬a.good x) : a.density x = 0 := by
  simp [density,law,hx,zero_pow (by have := a.large; omega : n-1≠0)]

end Frame

def pot (m : ℕ) (L C : ℝ) (k : ℕ) :=
  Real.exp (6*C) * (absorber (4*L) k * (13824:ℝ)^(m+1))

lemma pot_pos (m : ℕ) (L C : ℝ) (k : ℕ) : 0 < pot m L C k := by
  unfold pot absorber
  positivity

namespace Frame
variable (a : Frame m n)

def feeErr (τ : Pins m n) (L C : ℝ) :=
  a.slope τ * pot m L C 1 + 12/n * pot m L C 2

lemma feeErr_nn (τ : Pins m n) (L C : ℝ) : 0 ≤ a.feeErr τ L C :=
  add_nonneg (mul_nonneg (a.slope_nn _) (pot_pos ..).le)
    (mul_nonneg (by positivity) (pot_pos ..).le)

lemma local_delta {C L : ℝ} {τ : Pins m n} (ht : a.consistent τ)
    (hc : a.barrier τ ≤ C*((n-1:ℕ):ℝ)) {g : Modes m → ℝ}
    (hL : 1≤L) (hg : a.relSize g ≤ L^2) {P : Spot m n → ℂ} (hP : ∀ x, ‖P x‖≤1) :
    ‖(∑ x, a.localW τ g P x) - a.waveProd τ * a.plain g P‖ ≤ a.feeErr τ L C := by
  have hm (k : ℕ) := mul_le_mul_of_nonneg_left (a.abs_moment (4*L) k) (Real.exp_pos (6*C)).le
  rw [feeErr,plain,mean,sum_mul,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (hm 1) (a.slope_nn τ))
    (mul_le_mul_of_nonneg_left (hm 2) (by positivity : (0:ℝ) ≤ 12/n))))
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hx0 : 0 ≤ a.radius x := Real.sqrt_nonneg _
  have hs := a.slope_nn τ
  by_cases hx : a.good x
  · let e := Real.exp (-a.relSize g/2)
    have hE : ‖(e:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by linarith [a.rel_nn g])
    have hF : ‖Complex.exp (a.linear g x)‖ ≤ Real.exp (4*L*a.radius x) := by
      rw [Complex.norm_exp,Real.exp_le_exp]
      exact (Complex.re_le_norm _).trans ((a.linear_le g x).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_iff.mpr ⟨by linarith,hg⟩) (by norm_num)) hx0))
    rw [localW,a.field_formula,show a.density x * P x * a.response τ x *
      (Complex.exp (a.linear g x)*Complex.exp (a.diagTerm x)*(e:ℂ)) -
      a.waveProd τ * (a.density x * (P x * Complex.exp (a.linear g x))*(e:ℂ)) =
      (a.density x * P x) * (Complex.exp (a.linear g x)*(e:ℂ)) *
        (a.response τ x * Complex.exp (a.diagTerm x) - a.waveProd τ) by ring]
    simp only [norm_mul]
    refine (mul_le_mul (mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (hP x))
      ((mul_le_of_le_one_right (norm_nonneg _) hE).trans hF) (by positivity) (norm_nonneg _))
      (a.tilt_delta ht hc hx) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  · simp only [localW,a.outside hx,zero_mul,mul_zero,sub_zero,norm_zero,add_zero,le_refl]

end Frame

namespace Frame
variable (a : Frame m n)

def ceilingFee (L C : ℝ) := 6*C/Real.sqrt a.T * pot m L C 1 + 12/n * pot m L C 2

lemma fee_ceiling {C : ℝ} {τ : Pins m n} (ht : a.consistent τ)
    (hc : a.barrier τ ≤ C*((n-1:ℕ):ℝ)) (L : ℝ) :
    a.feeErr τ L C ≤ a.ceilingFee L C := by
  have h : a.slope τ ≤ 6*C/Real.sqrt a.T := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by linarith [a.pos]))]
    apply le_of_mul_le_mul_left _ a.Mpos
    linarith only [a.slope_bound ht,hc]
  exact add_le_add (mul_le_mul_of_nonneg_right h (pot_pos ..).le) le_rfl

lemma slope_payment {τ : Pins m n} (ht : a.consistent τ) {K : ℝ}
    (hk : 576*K≤Real.sqrt a.T) :
    n*(a.slope τ*K) ≤ a.barrier τ/48 := by
  have hn : (n:ℝ) ≤ 2 * ↑(n-1:ℕ) := by
    have := a.large; exact_mod_cast (show n ≤ 2*(n-1) by omega)
  have hs := a.slope_nn τ
  have hp := mul_le_mul_of_nonneg_right hn (mul_nonneg hs (Real.sqrt_nonneg a.T))
  linarith only [hp, a.slope_bound ht,mul_le_mul_of_nonneg_left hk
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hs)]

end Frame

lemma fee_limit {α : Type} {l : Filter α} {N : α → ℕ} (a : ∀ i, Frame m (N i))
    (hn : Tendsto N l atTop) (ht : ∀ᶠ i in l, (a i).T = cutoff (N i)) (L C : ℝ) :
    Tendsto (fun i => (a i).ceilingFee L C) l (𝓝 0) := by
  have hN : Tendsto (fun i => (N i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hT : Tendsto (fun i => Real.sqrt (a i).T) l atTop :=
    Real.tendsto_sqrt_atTop.comp ((cutoff_grows.comp hn).congr' (ht.mono fun i hi => hi.symm))
  have h := ((hT.inv_tendsto_atTop.const_mul (6*C)).mul_const (pot m L C 1)).add
    ((hN.inv_tendsto_atTop.const_mul 12).mul_const (pot m L C 2))
  simpa [Frame.ceilingFee,div_eq_mul_inv] using h

lemma exp_absorb {K x e : ℝ} (hx : -K ≤ x) (he : 0 ≤ e) :
    Real.exp x + e ≤ Real.exp (x + e * Real.exp K) := by
  rw [Real.exp_add]
  have h : 1 ≤ Real.exp x * Real.exp K := by
    rw [← Real.exp_add,Real.one_le_exp_iff]; linarith
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (e*Real.exp K))
    (Real.exp_pos x).le, mul_le_mul_of_nonneg_right h he]

def innerC (m : ℕ) (C : ℝ) := 1 + 12 * pot m 1 C 2 * Real.exp (1+C)

namespace Frame
variable (a : Frame m n)

def innerRate (C : ℝ) (τ : Pins m n) (g : Modes m → ℝ) :=
  (innerC m C - squareWeight g / 4 - a.barrier τ / 48) / n

lemma inside_est {C : ℝ} (hp : 0 ≤ C) {τ : Pins m n} (ht : a.consistent τ)
    (hc : a.barrier τ ≤ C*((n-1:ℕ):ℝ)) {g : Modes m → ℝ}
    (hd : 9 ≤ a.D) (hg : a.relSize g ≤ 1)
    (hs : taylorC m * Real.sqrt (a.relSize g) ≤ 1/8)
    (hF : n*a.fault ≤ 1)
    (hT : 576*(pot m 1 C 1 * Real.exp (1+C)) ≤ Real.sqrt a.T) :
    ‖∑ x, a.localW τ g (fun _ => 1) x‖ ≤ Real.exp (a.innerRate C τ g) ∧
      -(1+C) ≤ a.innerRate C τ g := by
  have hn : (0:ℝ)<n := by have := a.large; exact_mod_cast (show 0<n by omega)
  have hm := a.Mpos
  have hn' : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hB : a.barrier τ/(24*((n-1:ℕ):ℝ)) ≤ C/24 := by
    field_simp
    linarith only [hc]
  let x := -a.barrier τ/(24*((n-1:ℕ):ℝ)) + (a.fault-a.relSize g/4)
  have hx : -(1+C) ≤ x := by
    unfold x; rw [neg_div]; linarith only [hB,a.fault_nn,hg,hp]
  have hy : x + a.feeErr τ 1 C * Real.exp (1+C) ≤ a.innerRate C τ g := by
    have hu : a.barrier τ ≤ n*(a.barrier τ/((n-1:ℕ):ℝ)) := by
      rw [← mul_div_assoc,le_div_iff₀ hm]
      linarith only [mul_le_mul_of_nonneg_left hn' (a.barrier_nn τ)]
    rw [innerRate,le_div_iff₀ hn,innerC,feeErr,add_mul,add_mul,add_mul,add_mul]
    have he : 12/(n:ℝ)*pot m 1 C 2 * Real.exp (1+C) * n =
        12 * pot m 1 C 2 * Real.exp (1+C) := by field_simp
    rw [he]
    have hv : n*a.relSize g = squareWeight g := mul_div_cancel₀ _ hn.ne'
    rw [show -a.barrier τ/(24*((n-1:ℕ):ℝ)) = -(a.barrier τ/((n-1:ℕ):ℝ))/24 by ring]
    linarith only [hu,hv,a.barrier_nn τ,a.slope_payment ht hT,hF]
  have he := a.feeErr_nn τ 1 C
  refine ⟨?_,hx.trans ((le_add_of_nonneg_right (mul_nonneg he (Real.exp_pos _).le)).trans hy)⟩
  have h1 : ‖a.plain g (fun _ => 1)‖ ≤ Real.exp (a.fault-a.relSize g/4) := by
    simpa only [plain,norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le,skew,one_mul] using
      a.local_gap hd g hg hs
  have h2 := a.local_delta ht hc (L:=1) le_rfl (by simpa using hg : a.relSize g ≤ 1^2)
    (P:=fun _ => 1) (fun _ => (norm_one (α:=ℂ)).le)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h2 ?_).trans
    ((add_comm _ _).le.trans ((exp_absorb hx he).trans (Real.exp_le_exp.mpr hy))))
  rw [norm_mul,show Real.exp x = _ from Real.exp_add _ _]
  exact mul_le_mul (a.wave_decay _) h1 (norm_nonneg _) (Real.exp_pos _).le

end Frame

namespace Frame
variable (a : Frame m n)

lemma abs_nn (g : Modes m → ℝ) (x : Spot m n) : 0 ≤ a.absSite g x := by
  unfold absSite; positivity

lemma envelope_pos (m : ℕ) : 0 < envelopeC m := by unfold envelopeC; positivity

lemma abs_total (ht : a.T^2 ≤ n) (g : Modes m → ℝ) :
    (∑ x, a.absSite g x) ≤ envelopeC m * Real.exp (-a.level g/4808) := by
  refine le_trans (sum_le_sum fun x _ => ?_) (a.field_total ht g)
  exact le_mul_of_one_le_right (a.abs_nn _ _) (Real.one_le_exp_iff.mpr
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sizeSq_pos _)) (by norm_num)))

lemma raw_total (ht : a.T^2 ≤ n) (g : Modes m → ℝ) {P : Spot m n → ℂ} (hP : ∀ x, ‖P x‖≤1) :
    ‖a.plain g P‖ ≤ Real.exp 1 * envelopeC m := by
  have ht' := (a.abs_total ht g).trans (mul_le_of_le_one_right (envelope_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith [a.level_nn g])))
  rw [plain,mean,sum_mul]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left ht' (Real.exp_pos _).le))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have he : a.density x * (P x * Complex.exp (a.linear g x)) * (Real.exp (-a.relSize g/2):ℂ) =
      Complex.exp (-a.diagTerm x) * P x * (a.density x * fieldFactor n (a.vec x) g) := by
    rw [a.field_formula,Complex.exp_neg]
    have h := Complex.exp_ne_zero (a.diagTerm x)
    field_simp
  rw [he,norm_mul,norm_mul,density,norm_mul,norm_mul,norm_pow,mul_assoc ‖a.base x‖]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _) (hP x)).trans
    (by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
      (by rw [norm_neg]; exact a.diag_small x)))) (by positivity)

lemma local_cap {C : ℝ} {τ : Pins m n} (ht : a.consistent τ)
    (hc : a.barrier τ ≤ C*((n-1:ℕ):ℝ)) (g : Modes m → ℝ) (P : Spot m n → ℂ) (x : Spot m n) :
    ‖a.localW τ g P x‖ ≤ Real.exp (6*C) * (a.absSite g x * ‖P x‖) := by
  by_cases h : a.good x
  · rw [localW,norm_mul,norm_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (a.response_le ht hc h) (norm_nonneg _)) (norm_nonneg _)).trans_eq ?_
    rw [norm_mul,density,norm_mul,norm_pow,absSite]; ring
  · rw [localW,a.outside h,zero_mul,zero_mul,zero_mul,norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (a.abs_nn _ _) (norm_nonneg _))

lemma local_total {C : ℝ} {τ : Pins m n} (ht : a.consistent τ)
    (hc : a.barrier τ ≤ C*((n-1:ℕ):ℝ)) (hT : a.T^2≤n) (g : Modes m → ℝ)
    {P : Spot m n → ℂ} (hP : ∀ x, ‖P x‖≤1) :
    (∑ x, ‖a.localW τ g P x‖) ≤
      Real.exp (6*C)*envelopeC m * Real.exp (-a.level g/4808) := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (a.abs_total hT g) (Real.exp_pos _).le)
  rw [mul_sum]
  exact sum_le_sum fun x _ => (a.local_cap ht hc g P x).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (a.abs_nn _ _) (hP x)) (Real.exp_pos _).le)

end Frame

lemma sign_unit (s : Ax m → Bool) : unitVec (signAxis s) := by
  intro j; unfold signAxis signBit; split <;> simp

lemma size_flip {ι : Type} [Fintype ι] (u v : ι → ℂ) :
    sizeSq (u-v) = sizeSq (v-u) := by
  simp [sizeSq,norm_sub_rev]

lemma vote_norm (j : Ax m) (b : Bool) (x : Grid m N) : ‖vote j b x‖ ≤ 1 := by
  rw [vote,norm_div,Complex.norm_ofNat,div_le_one (by norm_num)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,phase_norm]
  cases b <;> norm_num [signBit]

namespace Frame
variable (a : Frame m n)

lemma field_radius (g : Modes m → ℝ) :
    a.relSize g = (n:ℝ) * sizeSq (embed (shiftBy n g)) := by
  have hn : (0:ℝ)<n := by exact_mod_cast a.npos
  rw [embed_size,relSize,squareWeight,squareWeight,sum_div,mul_sum]
  exact sum_congr rfl fun i _ => by rw [shiftBy,div_pow]; field_simp

lemma rel_level (g : Modes m → ℝ) :
    a.relSize g ≤ 2*a.level g + 12*n*energy a.p a.b (signAxis (a.nearest g)) := by
  let z := signAxis (a.nearest g)
  have hz : energy a.p a.b z ≤ 1/6 := (mem_filter.mp (a.nearest_mem g)).2
  have hv := (variance_bounds a.p_spec a.b_spec a.dim (sign_unit (a.nearest g))).2
  have h : 1/2 ≤ ‖charLaw a.p a.b z‖^2 := by unfold z at *; linarith
  have he := contrast_size a.p_spec a.b_unit (sign_unit (a.nearest g))
    (by intro hx; change 1/2 ≤ ‖charLaw a.p a.b (signAxis (a.nearest g))‖^2 at h
        rw [hx,norm_zero] at h; norm_num at h)
  have hu : sizeSq (contrast a.p a.b z) ≤ 6 * energy a.p a.b z := by
    unfold z at *
    linarith only [hv,he,mul_le_mul_of_nonneg_right h
      (sizeSq_pos (contrast a.p a.b (signAxis (a.nearest g))))]
  have ht := vector_triangle (embed (shiftBy n g)) (contrast a.p a.b z) 0
  rw [sub_zero,sub_zero,size_flip (embed _)] at ht
  rw [a.field_radius,level,peakGap]
  unfold z at ht hu
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)]

lemma far_axis {g : Modes m → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hg : 2*a.level g + 144*B < a.relSize g) :
    ∃ j, a.nearest g j = true ∧ B < n * rate a.p a.b j := by
  by_contra! hh
  have he : (n:ℝ) * energy a.p a.b (signAxis (a.nearest g)) ≤ 12*B := by
    rw [energy_eq,radiusSq,mul_sum]
    refine (sum_le_sum (g:=fun _ => 4*B) (fun j _ => ?_)).trans ?_
    · cases h : a.nearest g j
      · simpa [signAxis,signBit,h] using (by linarith : 0≤4*B)
      · have h1 : ‖signAxis (a.nearest g) j - (1:Ax m → ℂ) j‖^2 = 4 := by
          norm_num [signAxis,signBit,h,Complex.sq_norm,Complex.normSq_apply]
        rw [h1]
        linarith only [hh j h]
    · rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_option,Fintype.card_fin]
      have hm : ((m+1:ℕ):ℝ) ≤ 3 := by have := a.dim; exact_mod_cast (show m+1≤3 by omega)
      nlinarith
  linarith only [a.rel_level g,he,hg]

end Frame

namespace Frame
variable (a : Frame m n)

lemma negative_gap {x : Spot m n} (hx : a.good x)
    {g : Modes m → ℝ} {j : Ax m} (hj : a.nearest g j = true) :
    n * rate a.p a.b j * ‖vote j false x‖^2 ≤ 6*(a.sqGap x g+a.level g) := by
  let z := signAxis (a.nearest g)
  have hz : energy a.p a.b z ≤ 1/6 := (mem_filter.mp (a.nearest_mem g)).2
  have h := (metric_bounds a.p_spec a.b_spec a.dim (cube_unit x) (sign_unit (a.nearest g))
    (by linarith only [a.good_energy hx]) hz).1
  have ht := vector_triangle (contrast a.p a.b (cube x)) (embed (shiftBy n g))
    (contrast a.p a.b z)
  rw [size_flip (embed _)] at ht
  have hu : rate a.p a.b j * ‖cube x j - z j‖^2 ≤ radiusSq a.p a.b (cube x) z :=
    single_le_sum (f:=fun i => rate a.p a.b i * ‖cube x i - z i‖^2)
      (fun i _ => mul_nonneg (rate_nn a.p_spec a.b_spec.1 _) (sq_nonneg _)) (mem_univ j)
  have he : ‖vote j false x‖ = ‖cube x j-z j‖/2 := by
    simp [z,signAxis,hj,vote,signBit,cube,add_comm]
  rw [he,div_pow,level,peakGap,sqGap,vec,if_pos hx]
  unfold z at ht hu
  linarith only [mul_le_mul_of_nonneg_left (hu.trans h) (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)]

lemma negative_vote {x : Spot m n} (hx : a.good x)
    {g : Modes m → ℝ} {j : Ax m} (hj : a.nearest g j = true)
    {q : ℝ} (hq : 0 < q) (hr : 24*(1+a.level g) ≤ n * rate a.p a.b j * q^2) :
    ‖vote j false x‖ ≤ q * Real.exp (a.sqGap x g/4) := by
  have hd : 0 ≤ a.sqGap x g := mul_nonneg (Nat.cast_nonneg _) (sizeSq_pos _)
  have hl := a.level_nn g
  have hpos : 0 < n * rate a.p a.b j := pos_of_mul_pos_left
    (lt_of_lt_of_le (by linarith) hr) (sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ hpos
  rw [mul_pow,← mul_assoc]
  refine (a.negative_gap hx hj).trans ?_
  have he : 1+a.sqGap x g/2 ≤ Real.exp (a.sqGap x g/4)^2 := by
    rw [pow_two,← Real.exp_add]; linarith [Real.add_one_le_exp (a.sqGap x g/4+a.sqGap x g/4)]
  exact le_trans (by nlinarith : 6*(a.sqGap x g+a.level g) ≤
    24*(1+a.level g)*(1+a.sqGap x g/2)) (mul_le_mul hr he (by linarith) (by positivity))

lemma negative_total {C : ℝ} {τ : Pins m n} (ht : a.consistent τ)
    (hc : a.barrier τ ≤ C*((n-1:ℕ):ℝ)) (hT : a.T^2≤n)
    {g : Modes m → ℝ} {j : Ax m} (hj : a.nearest g j = true)
    {q : ℝ} (hq : 0 < q) (hr : 24*(1+a.level g) ≤ n * rate a.p a.b j * q^2) :
    (∑ x, ‖a.localW τ g (vote j false) x‖) ≤ Real.exp (6*C)*envelopeC m*q := by
  have hu := (a.field_total hT g).trans (mul_le_of_le_one_right (envelope_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith [a.level_nn g])))
  rw [mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : a.good x
  · refine (a.local_cap ht hc g _ x).trans ?_
    rw [mul_assoc (Real.exp _) q,mul_left_comm q]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (a.negative_vote hx hj hq hr) (a.abs_nn _ _)) (Real.exp_pos _).le
  · rw [localW,a.outside hx,zero_mul,zero_mul,zero_mul,norm_zero]
    have := a.abs_nn g x; positivity

end Frame

namespace Frame
variable (a : Frame m n)

lemma center_cost : a.cost (centerSite m n) = 0 := by
  simp [cost,stress,energy,markDev,cube,centerSite,phase]

lemma level_le (g : Modes m → ℝ) : a.level g ≤ a.relSize g := by
  let s : Ax m → Bool := fun _ => false
  have hs : s ∈ a.poles := by simp [poles,s,energy,markDev,signAxis,signBit]
  have he : contrast a.p a.b (signAxis s) = 0 := by
    have h := a.center_zero
    have hg : a.good (centerSite m n) := by rw [good,a.center_cost]; linarith [a.pos]
    rw [vec,if_pos hg] at h
    rwa [show signAxis s = cube (centerSite m n) by funext j; simp [s,cube,centerSite,signAxis,signBit,phase]]
  refine ((a.peak_exists g).choose_spec.2 s hs).trans_eq ?_
  rw [peakGap,he,size_flip,sub_zero,a.field_radius]

lemma base_bound (x : Spot m n) : ‖a.base x‖ ≤ (144:ℝ)^(m+1) := by
  have h := envelope m (show (1:ℝ) ∈ Set.Ioc 0 1 by norm_num) a.mark a.mark_lt
    a.host (show n-1≤n+1 by omega)
  have he := (single_le_sum (fun y _ => by positivity) (mem_univ (centerSite m n))).trans h
  change ‖weight a.D a.h (centerSite m n)‖ * Real.exp (-1*a.cost _) ≤ _ at he
  rw [base,norm_div,Complex.norm_of_nonneg a.mass_pos.le,div_le_iff₀ a.mass_pos]
  simpa only [massOne,weight_norm,a.center_cost,mul_zero,Real.exp_zero,mul_one,div_one] using he

lemma pinProd_le (τ : Pins m n) : ‖pinProd a.edgeLaw τ‖ ≤ 1 := by
  apply disk_product
  intro e
  unfold pinned
  cases τ e.val.1 <;> cases τ e.val.2 <;> simp [presentAt]
  rename_i x y
  apply (decay_bound a.p_spec a.b_spec a.dim ((cube_unit x).mul (cube_unit y))).trans
  exact Real.exp_le_one_iff.mpr (by linarith [energy_nn a.p_spec a.b_spec.1 (cube x*cube y)])

def realW (τ : Pins m n) (g : Modes m → ℝ) (P : Fin n → Spot m n → ℂ) :=
  linWeights (cutWeight a.edgeLaw a.law τ a.tag (fun i x => a.base x * P i x))
    (cutVector a.vec τ) g

lemma realW_none {τ : Pins m n} (g : Modes m → ℝ) (P : Fin n → Spot m n → ℂ)
    {i : Fin n} (hi : τ i = none) : a.realW τ g P i = a.localW τ g (P i) := by
  funext x
  simp only [realW,linWeights,cutWeight,cutVector,fieldCut,hi,Option.isSome_none,
    Bool.false_eq_true,if_false,Sprinkle.amplitude,localW,tag,response,density]
  by_cases h : a.good x
  · rw [if_pos h,if_pos rfl]; ring
  · simp [h,law,zero_pow (by have := a.large; omega : n-1≠0)]

lemma realW_some {τ : Pins m n} (g : Modes m → ℝ) {P : Fin n → Spot m n → ℂ}
    (hP : ∀ i x, ‖P i x‖≤1) {i : Fin n} {y : Spot m n} (hi : τ i = some y) :
    (∑ x, ‖a.realW τ g P i x‖) ≤ 144^(m+1) * Real.exp (-a.level g/4808) := by
  rw [sum_eq_single y]
  ·
    simp only [realW,linWeights,cutWeight,cutVector,fieldCut,hi,Sprinkle.amplitude,
      Option.isSome_some,if_true,tag,mul_one]
    by_cases h : a.good y
    · simp [h]; positivity
    · simp only [h,if_false,if_true]
      have he := a.field_formula g y
      simp only [vec,h,if_false,linear,diagTerm,bil,Pi.zero_apply,mul_zero,sum_const_zero,
        Complex.exp_zero,one_mul,neg_zero,zero_div] at he
      rw [he,norm_mul,norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) (hP i y)).trans (a.base_bound _))
        (Real.exp_le_exp.mpr (by linarith [a.level_le g,a.level_nn g])) (by positivity) (by positivity)
  · intro x _ hx; simp [realW,linWeights,cutWeight,hi,tag,hx]
  · simp

end Frame

def debit (τ : Pins m n) (t : ℝ) (b : Fin n → ℝ) (i : Fin n) :=
  b i * if (τ i).isSome then t else 1

lemma debit_prod (τ : Pins m n) (t : ℝ) (b : Fin n → ℝ) :
    ∏ i, debit τ t b i = (∏ i, b i) * t^(Frame.defects τ).card := by
  simp only [debit,prod_mul_distrib,← prod_filter,prod_const,Frame.defects]

namespace Frame
variable (a : Frame m n)

lemma global_charge {τ : Pins m n} {g : Modes m → ℝ} {P : Fin n → Spot m n → ℂ}
    {B t K : ℝ} {b : Fin n → ℝ} (hk : 2≤K) (ht : 1≤t)
    (hP : ∀ i x, ‖P i x‖ ≤ 1)
    (hb : ∀ i, 0 < b i)
    (hu : ∀ i, ‖∑ x, a.localW τ g (P i) x‖ ≤ b i)
    (hv : ∀ i, (∑ x, ‖a.localW τ g (P i) x‖) ≤ B)
    (hw : ∀ i, B ≤ (K-1)*b i)
    (hp : ∀ i, 144^(m+1)*Real.exp (-a.level g/4808) ≤ b i*t) :
    Charge (a.realW τ g P)
      (fun i => cover (a.realW τ g P i) (debit τ t b i) (centerSite m n)) (debit τ t b) K := by
  have hn : 0<t := by linarith
  refine charge_cover _ _ _ (by linarith) (fun i => mul_pos (hb i) (by split <;> positivity)) ?_ ?_
  · intro i
    cases hi : τ i with
    | none => simpa [debit,hi,a.realW_none g P hi] using hu i
    | some x =>
      refine (norm_sum_le _ _).trans ((a.realW_some g hP hi).trans ?_)
      simpa [debit,hi] using hp i
  · intro i
    cases hi : τ i with
    | none => rw [a.realW_none g P hi]; simpa [debit,hi] using (hv i).trans (hw i)
    | some x =>
      refine (a.realW_some g hP hi).trans ((hp i).trans ?_)
      simp only [debit,hi,Option.isSome_some,if_true]
      exact le_mul_of_one_le_left (mul_pos (hb i) hn).le (by linarith)

lemma corrected_le {τ : Pins m n} {g : Modes m → ℝ} {P : Fin n → Spot m n → ℂ}
    {t K : ℝ} {b : Fin n → ℝ} {ν : Fin n → Spot m n → ℝ}
    (hw : Charge (a.realW τ g P) ν (debit τ t b) K)
    {E : ℝ} (he : bill ν K (remEdge (cutVector a.vec τ)) ≤ E) :
    ‖a.integrand τ P g‖ ≤ (∏ i, b i) * t^(defects τ).card * E := by
  rw [integrand,pinnedIntegrand,norm_mul,← debit_prod]
  refine (mul_le_of_le_one_left (norm_nonneg _) (a.pinProd_le τ)).trans ?_
  exact (hw.correction _).trans (mul_le_mul_of_nonneg_left he
    (prod_nonneg fun i _ => hw.nonneg i))

lemma cv_size (τ : Pins m n) (i : Fin n) (x : Spot m n) :
    sizeSq (cutVector a.vec τ i x) ≤ 1 ∧
    n*sizeSq (cutVector a.vec τ i x) ≤ 12*a.T := by
  unfold cutVector fieldCut
  split
  · simp [sizeSq,show 0 ≤ a.T by linarith [a.pos]]
  · exact ⟨a.vec_small x,a.vec_limit x⟩

lemma coarse_bill {τ : Pins m n} {g : Modes m → ℝ} {P : Fin n → Spot m n → ℂ}
    {t K : ℝ} {b : Fin n → ℝ} {ν : Fin n → Spot m n → ℝ}
    (hw : Charge (a.realW τ g P) ν (debit τ t b) K) :
    ‖a.integrand τ P g‖ ≤ (∏ i, b i) * t^(defects τ).card * Real.exp (288*K^2*a.T^2) :=
  a.corrected_le hw (hw.cheap _ (fun i x => fee K (cutVector a.vec τ i x))
    (fun _ _ => fee_nn _ _) (fee_pair _ _ (fun i x => (a.cv_size τ i x).1))
    (fun i x => fee_bound _ _ _ (a.cv_size τ i x).2) a.npos)

end Frame

namespace Frame
variable (a : Frame m n)

def multK (H J : ℝ) := 2 + Real.exp (H+J)
def multT (m : ℕ) (J : ℝ) := 1 + 144^(m+1)*Real.exp J
lemma mK (H J : ℝ) : 2 ≤ multK H J := le_add_of_nonneg_right (Real.exp_pos _).le
lemma mT (m : ℕ) (J : ℝ) : 1 ≤ multT m J := le_add_of_nonneg_right (by positivity)

structure Funds (τ : Pins m n) (H C : ℝ) : Prop where
  con : a.consistent τ
  bar : a.barrier τ ≤ C*((n-1:ℕ):ℝ)
  cut : a.T^2 ≤ n
  cap : Real.exp (6*C)*envelopeC m ≤ Real.exp H

variable {a} {τ : Pins m n} {H C J : ℝ} {g : Modes m → ℝ}

lemma Funds.covered (f : a.Funds τ H C) {P : Fin n → Spot m n → ℂ} {b : Fin n → ℝ}
    (hP : ∀ i x, ‖P i x‖ ≤ 1)
    (hb : ∀ i, Real.exp (-J-a.level g/4808) ≤ b i)
    (hu : ∀ i, ‖∑ x, a.localW τ g (P i) x‖ ≤ b i) :
    Charge (a.realW τ g P)
      (fun i => cover (a.realW τ g P i) (debit τ (multT m J) b i) (centerSite m n))
      (debit τ (multT m J) b) (multK H J) := by
  have hn (i) := (Real.exp_pos _).trans_le (hb i)
  refine a.global_charge (mK H J) (mT m J) hP hn hu (B:=Real.exp H * Real.exp (-a.level g/4808))
    (fun i => (a.local_total f.con f.bar f.cut g (hP i)).trans
      (mul_le_mul_of_nonneg_right f.cap (Real.exp_pos _).le)) ?_ ?_
  · intro i
    refine le_trans ?_ (mul_le_mul (show Real.exp (H+J) ≤ multK H J-1 by unfold multK; linarith)
      (hb i) (Real.exp_pos _).le (by linarith [mK H J]))
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]; linarith
  · intro i
    refine le_trans ?_ (mul_le_mul (hb i) (le_add_of_nonneg_left zero_le_one :
      144^(m+1)*Real.exp J ≤ multT m J) (by positivity) (hn i).le)
    rw [mul_left_comm (Real.exp _),← Real.exp_add]; apply mul_le_mul_of_nonneg_left _ (by positivity); rw [Real.exp_le_exp]; linarith

end Frame

def byPanel (s : Panel m k n) (d : Ballot m k) (w : Ax m → Bool → ℝ) (i : Fin n) :=
  ∏ j, ∏ t, if s (j,t) = i then w j (d j t) else 1

lemma by_site (s : Panel m k n) (d : Ballot m k) (w : Ax m → Bool → ℝ) (j : Ax m) (t : Fin k) :
    byPanel s d w (s (j,t)) = w j (d j t) := by
  unfold byPanel
  simp only [EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq]
  rw [prod_eq_single j]
  · simp
  · intro i _ hi; simp [hi]
  · simp

lemma by_out (s : Panel m k n) (d : Ballot m k) (w : Ax m → Bool → ℝ)
    {i : Fin n} (hi : i ∉ Set.range s) : byPanel s d w i = 1 :=
  prod_eq_one fun j _ => prod_eq_one fun t _ => if_neg fun h => hi ⟨(j,t), h⟩

namespace Frame
variable {a : Frame m n} {τ : Pins m n} {H C J : ℝ} {g : Modes m → ℝ}

def purse (a : Frame m n) (τ : Pins m n) (H J u : ℝ) :=
  Real.exp (n*u) * multT m J ^ (defects τ).card * Real.exp (288*multK H J^2*a.T^2)

lemma Funds.ballot (f : a.Funds τ H C) (s : Panel m k n)
    {w : Ax m → Bool → ℝ} {u : ℝ}
    (hu : Real.exp (-J-a.level g/4808) ≤ Real.exp u)
    (hw : ∀ j b, Real.exp (-J-a.level g/4808) ≤ Real.exp u*w j b)
    (h1 : ‖∑ x, a.localW τ g (fun _ => 1) x‖ ≤ Real.exp u)
    (h2 : ∀ j b, ‖∑ x, a.localW τ g (vote j b) x‖ ≤ Real.exp u*w j b)
    (d : Ballot m k) :
    ‖a.integrand τ (ballotFactor s d) g‖ ≤ a.purse τ H J u * ballotMass w d := by
  let P : Fin n → Spot m n → ℂ := ballotFactor s d
  let b := fun i => Real.exp u * byPanel s d w i
  have hs (i) : (∀ x, ‖P i x‖ ≤ 1) ∧ Real.exp (-J-a.level g/4808) ≤ b i ∧
      ‖∑ x, a.localW τ g (P i) x‖ ≤ b i := by
    by_cases hi : i ∈ Set.range s
    · obtain ⟨⟨j,t⟩,rfl⟩ := hi
      have he : P (s (j,t)) = vote j (d j t) := funext (ballot_site _ _ _ _)
      unfold b
      rw [he,by_site]
      exact ⟨vote_norm _ _,hw _ _,h2 _ _⟩
    · have he : P i = fun _ => 1 := funext (ballot_away _ _ hi)
      unfold b
      rw [he,by_out _ _ _ hi,mul_one]
      exact ⟨fun _ => (norm_one (α:=ℂ)).le,hu,h1⟩
  refine (a.coarse_bill (f.covered (fun i => (hs i).1) (fun i => (hs i).2.1)
    (fun i => (hs i).2.2))).trans_eq ?_
  unfold b purse
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← Real.exp_nat_mul,
    panel_prod s w d _ (by_site s d w) (fun _ hi => by_out _ _ _ hi)]
  ring

end Frame

namespace Frame
variable (a : Frame m n)

def full (τ : Pins m n) (g : Modes m → ℝ) := a.integrand τ (fun _ _ => 1) g

lemma unmask (s : Panel m k n) (τ : Pins m n) (g : Modes m → ℝ) :
    ∑ d : Ballot m k, a.integrand τ (ballotFactor s d) g = a.full τ g := by
  have he (P : Fin n → Spot m n → ℂ) (i) (x) :
      a.realW τ g P i x = a.realW τ g (fun _ _ => 1) i x * P i x := by
    unfold realW linWeights cutWeight
    split <;> ring
  have hf (P : Fin n → Spot m n → ℂ) :
      a.integrand τ P g = pinProd a.edgeLaw τ *
      ∑ x : Fin n → Spot m n, ((∏ i, a.realW τ g (fun _ _ => 1) i (x i)) *
        ∏ e, (1+remEdge (cutVector a.vec τ) e (x e.val.1) (x e.val.2))) * ∏ i, P i (x i) := by
    change pinProd a.edgeLaw τ * corrected (a.realW τ g P) _ = _
    rw [corrected,blend]
    simp_rw [he P,prod_mul_distrib]
    exact congrArg _ (sum_congr rfl fun x _ => by ring)
  unfold full
  simp_rw [hf]
  rw [← mul_sum,sum_comm]
  simp only [← mul_sum,all_expand,prod_const_one]

end Frame

namespace Frame
variable {a : Frame m n} {H C J : ℝ} {τ : Pins m n} {g : Modes m → ℝ}

def fourth (m : ℕ) (C : ℝ) := 144 * Real.exp 1 * pot m 1 C 4

lemma fourth_pos (m : ℕ) (C : ℝ) : 0 < fourth m C :=
  mul_pos (by positivity) (pot_pos ..)

lemma Funds.moment (f : a.Funds τ H C) (hg : a.relSize g ≤ 1) (i : Fin n) :
    (∑ x, ‖a.realW τ g (fun _ _ => 1) i x‖ *
      ((n:ℝ)*sizeSq (cutVector a.vec τ i x))^2) ≤ fourth m C := by
  cases hi : τ i with
  | some y =>
    simpa [cutVector,fieldCut,hi,sizeSq] using (fourth_pos m C).le
  | none =>
    rw [a.realW_none g _ hi,fourth,pot,mul_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (a.abs_moment 4 4) (Real.exp_pos _).le) (by positivity))
    rw [mul_sum]
    simp only [mul_sum,cutVector,fieldCut,hi,Option.isSome_none,Bool.false_eq_true,if_false]
    refine sum_le_sum fun x _ => ?_
    have hl : ‖a.linear g x‖ ≤ 4*a.radius x := by
      have hh : Real.sqrt (a.relSize g) ≤ 1 := by simpa using Real.sqrt_le_sqrt hg
      exact (a.linear_le g x).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
    have hs : (n:ℝ) * sizeSq (a.vec x) ≤ 12 * a.radius x^2 := by
      have hu : (n:ℝ) ≤ 2 * ↑(n-1:ℕ) := by have := a.large; exact_mod_cast (show n ≤ 2*(n-1) by omega)
      rw [a.radius_sq]
      linarith only [a.vec_cost x,mul_le_mul_of_nonneg_right hu (sizeSq_pos (a.vec x))]
    by_cases hx : a.good x
    · rw [localW,a.field_formula,mul_one]
      simp only [norm_mul,Complex.norm_exp,Complex.norm_of_nonneg (Real.exp_pos _).le]
      have he := mul_le_mul (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hl))
        (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (a.diag_small x)))
        (Real.exp_pos _).le (Real.exp_pos _).le
      have he' := (mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (Real.exp_le_one_iff.mpr (by linarith [a.rel_nn g] : -a.relSize g/2≤0))).trans he
      refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (a.response_le f.con f.bar hx)
        (norm_nonneg _)) he' (by positivity) (by positivity))
        (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (sizeSq_pos _)) hs 2)
        (sq_nonneg _) (by positivity)).trans_eq ?_
      ring
    · simp [localW,a.outside hx]

end Frame

namespace Frame
variable {a : Frame m n} {H C J : ℝ} {τ : Pins m n} {g : Modes m → ℝ}

def innerPay (m : ℕ) (H C J : ℝ) :=
  4*multK H J^2*(fourth m C * Real.exp J)

lemma Funds.unfiltered (f : a.Funds τ H C) (hg : a.relSize g ≤ 1)
    (hT : 576*multK H J^2*a.T^2 ≤ n) {u : ℝ} (hj : -J ≤ u)
    (hu : ‖∑ x, a.localW τ g (fun _ => 1) x‖ ≤ Real.exp u) :
    ‖a.full τ g‖ ≤ Real.exp (n*u) * multT m J ^ (defects τ).card *
      Real.exp (innerPay m H C J) := by
  let b : Fin n → ℝ := fun _ => Real.exp u
  have hw := f.covered (g:=g) (P:=fun _ _ => 1) (b:=b) (J:=J)
    (fun _ _ => (norm_one (α:=ℂ)).le)
    (fun _ => Real.exp_le_exp.mpr (by linarith [a.level_nn g])) (fun _ => hu)
  have hs (i) : Real.exp u ≤ debit τ (multT m J) b i := by
    apply le_mul_of_one_le_right (Real.exp_pos _).le
    split
    · exact mT _ _
    · exact le_rfl
  have he (i) : Real.exp (-J) ≤ debit τ (multT m J) b i :=
    (Real.exp_le_exp.mpr hj).trans (hs i)
  have hf := fourth_pos m C
  have hh := bill_avg hw (fun i => (Real.exp_pos _).trans_le (hs i)) a.npos
    (show 0≤fourth m C * Real.exp J by positivity) hT (cutVector a.vec τ)
    (fun i x => (a.cv_size τ i x).1) (fun i x => (a.cv_size τ i x).2)
    (fun i => by simp [cutVector,fieldCut,a.center_zero])
    (fun i => (f.moment hg i).trans (le_trans (by
      rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one])
      (mul_le_mul_of_nonneg_left (he i) (by positivity))))
  have h := a.corrected_le hw hh
  simpa only [full,b,prod_const,card_univ,Fintype.card_fin,← Real.exp_nat_mul,innerPay] using h

end Frame

namespace Frame

structure Tune (m : ℕ) where
  γ : ℝ
  U : ℝ
  δ : ℝ
  C : ℝ
  H : ℝ
  A : ℝ
  R : ℝ
  L : ℝ
  J : ℝ
  gap : 0<γ
  tiny : 8*γ ≤ 0.000001
  small : taylorC m * Real.sqrt (8*γ) ≤ 1/8
  unit : 1 ≤ U
  voteCap : Real.exp 1 * envelopeC m + 1 ≤ Real.exp (-1) * U
  frac : 0<δ
  little : δ≤γ
  budget : 6*δ*Real.log (2*U) ≤ γ
  cost : 1≤C
  far : 2*(384*(100/δ)+8*((m:ℝ)+1)*(192*Real.exp (4*(100/δ)))) ≤ C
  pos : 1≤H
  fieldCap : Real.exp (6*C)*envelopeC m ≤ Real.exp H
  high : A=9616*(H+1)
  tilt : 1≤R
  win : 16/R ≤ Real.exp (-(H+1)/δ)
  large : 1≤L
  range : 2*A+144*(24*(1+A)/(1/R^2)^2) ≤ L^2
  safe : 1+C ≤ J
  tick : Real.exp (-J) ≤ 0.004
  floor : Real.exp (-J) ≤ 1/R^2

variable (a : Frame m n)
structure Ready (p : Tune m) (k : ℕ) : Prop where
  low : p.δ * n ≤ k
  upper : (k:ℝ) ≤ 2*p.δ*n
  cut : a.T^2 ≤ n
  deg : 9 ≤ a.D
  big : 2*p.L^2 < a.D
  cap : n*a.fault ≤ 1
  bill : 576*multK p.H p.J^2*a.T^2 ≤ n
  lim : 576*(pot m 1 p.C 1 * Real.exp (1+p.C)) ≤ Real.sqrt a.T
  error : a.ceilingFee p.L p.C + a.margin p.L ≤ min (p.δ/100)
    (Real.exp (-2*p.γ) - Real.exp (-4*p.γ))
  spare : 288*multK p.H p.J^2*a.T^2 ≤ (p.δ/100)*n

end Frame

namespace Frame

lemma choose_growth (x y : ℝ) : ∃ z : ℝ, y≤z ∧ x≤Real.exp z := by
  refine ⟨max x y,le_max_right _ _,?_⟩
  linarith [le_max_left x y,Real.add_one_le_exp (max x y)]

lemma tune_exists (m : ℕ) : Nonempty (Tune m) := by
  have tp := taylor_pos m
  let γ := min 0.0000001 ((1/(8*taylorC m))^2/8)
  have hg : 0<γ := by unfold γ; positivity
  have hs : taylorC m * Real.sqrt (8*γ) ≤ 1/8 := by
    rw [mul_comm,← le_div_iff₀ tp,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [div_div]
    linarith only [show γ ≤ (1/(8*taylorC m))^2/8 from min_le_right _ _]
  let U := max 1 ((Real.exp 1*envelopeC m+1)/Real.exp (-1))
  have hu : 1≤U := le_max_left _ _
  have hl : 0 < Real.log (2*U) := Real.log_pos (by linarith)
  let δ := min γ (γ/(6*Real.log (2*U)))
  have hd : 0<δ := by unfold δ; positivity
  let C := max 1 (2*(384*(100/δ)+8*((m:ℝ)+1)*(192*Real.exp (4*(100/δ)))))
  obtain ⟨H,hH,hc⟩ := choose_growth (Real.exp (6*C)*envelopeC m) 1
  let A := 9616*(H+1)
  let R := max 1 (16/Real.exp (-(H+1)/δ))
  have hr : 1≤R := le_max_left _ _
  have hrp : 0<R := by linarith
  let Z := 2*A+144*(24*(1+A)/(1/R^2)^2)
  let L := max 1 (Real.sqrt Z)
  obtain ⟨J,hJ,hj⟩ := choose_growth (max 250 (R^2)) (1+C)
  refine ⟨⟨γ,U,δ,C,H,A,R,L,J,hg,?_,hs,hu,?_,hd,min_le_left _ _,?_,le_max_left _ _,
    le_max_right _ _,hH,hc,rfl,hr,?_,le_max_left _ _,?_,hJ,?_,?_⟩⟩
  · linarith only [show γ≤0.0000001 from min_le_left _ _]
  · rw [mul_comm (Real.exp (-1)),← div_le_iff₀ (Real.exp_pos _)]
    exact le_max_right _ _
  · have h := (le_div_iff₀ (by positivity : 0<6*Real.log (2*U))).mp
      (show δ≤γ/(6*Real.log (2*U)) from min_le_right _ _)
    linarith
  · rw [div_le_iff₀ hrp,mul_comm,← div_le_iff₀ (Real.exp_pos _)]
    exact le_max_right _ _
  · exact (Real.sqrt_le_iff.mp (show Real.sqrt Z ≤ L from le_max_right _ _)).2
  · rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
    linarith [le_trans (le_max_left _ _) hj]
  · rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) ((le_max_right _ _).trans hj)

end Frame

namespace Frame
variable (p : Tune m) (a : Frame m n)

lemma Tune.dpos : 0 < p.δ/100 := by linarith [p.frac]
lemma Tune.ale : 1 ≤ p.A := by rw [p.high]; linarith [p.pos]
lemma Tune.jpos : 1≤p.J := by linarith [p.safe,p.cost]
lemma Tune.δsmall : p.δ ≤ 0.000001 := by linarith [p.tiny,p.little,p.frac]

def core (g : Modes m → ℝ) := a.relSize g ≤ 8*p.γ
def centerPart (τ : Pins m n) (g : Modes m → ℝ) :=
  if a.core p g then a.full τ g else 0

def damp (g : Modes m → ℝ) := if p.A < a.level g then a.level g/9616 else 0
def toll (τ : Pins m n) (g : Modes m → ℝ) :=
  3*Real.exp (n*(-2*(p.δ/100)-a.damp p g)) * multT m p.J ^ (defects τ).card

lemma purse_pos (τ : Pins m n) (H J u : ℝ) : 0 < a.purse τ H J u := by
  have h : 0 < multT m J := by linarith [mT m J]
  unfold purse; positivity

lemma loss_le (g : Modes m → ℝ) : a.lackAll g ≤ a.relSize g := by
  have ht {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) : penalty q t ≤ t^2 := by
    rw [penalty,← rate_square hq t]
    have he (x : ℝ) : (|x|-1)^2 ≤ (x-1)^2 := by
      rw [sub_sq,sq_abs]; linarith [le_abs_self x]
    exact add_le_add (mul_le_mul_of_nonneg_left (he _) hq.1.le)
      (mul_le_mul_of_nonneg_left (he _) (sub_nonneg.mpr hq.2.le))
  have h : a.lack g ≤ a.normShift g :=
    add_le_add (mul_le_mul_of_nonneg_left (ht a.p_open _) (Nat.cast_nonneg _))
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (ht (freq_open a.mark a.mark_lt) (a.direction g (some j))) (Nat.cast_nonneg _))
  rw [lackAll]; linarith

variable {p a} {τ : Pins m n} {g : Modes m → ℝ} {s : Panel m k n}

lemma Ready.pay (r : a.Ready p k) {u v : ℝ}
    (hv : v+n*u ≤ n*(-3*(p.δ/100)-a.damp p g))
    (he : ‖a.screened s τ g - a.centerPart p τ g‖ ≤
      a.purse τ p.H p.J u * (3*Real.exp v)) :
    ‖a.screened s τ g - a.centerPart p τ g‖ ≤ a.toll p τ g := by
  refine he.trans ?_
  rw [purse,toll]
  have hx : Real.exp (n*u)*Real.exp (288*multK p.H p.J^2*a.T^2)*Real.exp v ≤
      Real.exp (n*(-2*(p.δ/100)-a.damp p g)) := by
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [hv,r.spare]
  have ht : 0 < multT m p.J := by linarith [mT m p.J]
  linarith only [mul_le_mul_of_nonneg_right hx (pow_pos ht (defects τ).card).le]

lemma Ready.near (r : a.Ready p k) (hg : a.relSize g ≤ p.L^2) :
    a.relSize g < (a.D:ℝ)/2 ∧ p.L ≤ Real.sqrt a.D := by
  exact ⟨by linarith [r.big],Real.le_sqrt_of_sq_le (by linarith [r.big,a.rel_nn g])⟩

lemma Ready.no_center (_r : a.Ready p k) (h : p.A < a.level g ∨ p.L^2 < a.relSize g ∨
    8*p.γ < a.lackAll g) : a.centerPart p τ g = 0 := by
  apply if_neg
  unfold core
  rcases h with h|h|h
  · linarith [a.level_le g,p.ale,p.tiny]
  · nlinarith [p.large,p.tiny]
  · linarith [a.loss_le g]

end Frame

namespace Frame
variable {p : Tune m} {a : Frame m n} {τ : Pins m n} {g : Modes m → ℝ}

lemma Ready.all_ballots (r : a.Ready p k) (f : a.Funds τ p.H p.C) (s : Panel m k n)
    (hz : a.centerPart p τ g = 0)
    (h1 : ‖∑ x, a.localW τ g (fun _ => 1) x‖ ≤ Real.exp (-2*p.γ-a.damp p g))
    (h2 : ∀ j b, ‖∑ x, a.localW τ g (vote j b) x‖ ≤ Real.exp (-2*p.γ-a.damp p g)*p.U) :
    ‖a.screened s τ g - a.centerPart p τ g‖ ≤ a.toll p τ g := by
  let w : Ax m → Bool → ℝ := fun _ _ => p.U
  let u := -2*p.γ-a.damp p g
  have h0 : Real.exp (-p.J-a.level g/4808) ≤ Real.exp u := by
    rw [Real.exp_le_exp]
    unfold u damp; split <;> linarith [p.jpos,p.tiny,a.level_nn g]
  have hb := f.ballot s (w:=w) h0 (fun _ _ => h0.trans
    (le_mul_of_one_le_right (Real.exp_pos _).le p.unit)) h1 h2
  have hp := a.purse_pos τ p.H p.J u
  apply r.pay (u:=u) (v:=p.γ*n)
  · unfold u
    linarith only [mul_le_mul_of_nonneg_right p.little (Nat.cast_nonneg (α:=ℝ) n),
      mul_pos p.gap a.np]
  rw [hz,sub_zero,screened]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b:=∑ d : Ballot m k, a.purse τ p.H p.J u * ballotMass w d)
    (sum_le_sum fun d _ => ?_) ?_
  · split
    · exact hb d
    · rw [norm_zero]
      exact mul_nonneg hp.le (prod_nonneg fun _ _ => prod_nonneg fun _ _ =>
        le_trans zero_le_one p.unit)
  rw [← mul_sum,ballot_total]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have hu : 0 < 2*p.U := by linarith [p.unit]
  have hm : voteMass w = (2*p.U)^(m+1) := by
    simp [voteMass,w,two_mul,Ax]
  rw [hm,← Real.exp_log hu,← Real.exp_nat_mul,← Real.exp_nat_mul]
  apply le_trans _ (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num : (1:ℝ) ≤ 3))
  rw [Real.exp_le_exp]
  have hl := Real.log_nonneg (by linarith [p.unit] : 1≤2*p.U)
  have hq : ((m+1:ℕ):ℝ) ≤ 3 := by have := a.dim; exact_mod_cast (show m+1≤3 by omega)
  have hx := mul_le_mul r.upper hq (Nat.cast_nonneg _) (by have := p.frac; positivity)
  linarith only [mul_le_mul_of_nonneg_right hx hl,
    mul_le_mul_of_nonneg_right p.budget (Nat.cast_nonneg (α:=ℝ) n)]

end Frame

namespace Frame
variable {p : Tune m} {a : Frame m n} {τ : Pins m n} {g : Modes m → ℝ}

lemma Ready.approx (r : a.Ready p k) (f : a.Funds τ p.H p.C)
    (hg : a.relSize g ≤ p.L^2) {P : Spot m n → ℂ} (hP : ∀ x, ‖P x‖≤1) :
    ‖∑ x, a.localW τ g P x‖ ≤ p.δ/100 + ‖a.plain g P‖ ∧
    ‖∑ x, a.localW τ g P x‖ ≤ min (p.δ/100) (Real.exp (-2*p.γ)-Real.exp (-4*p.γ)) +
      ‖a.direct g P‖ := by
  have h := (norm_le_norm_sub_add _ _).trans (add_le_add
    ((a.local_delta f.con f.bar p.large hg hP).trans (a.fee_ceiling f.con f.bar p.L))
    (show ‖a.waveProd τ*a.plain g P‖ ≤ ‖a.plain g P‖ by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (a.waveProd_le _)))
  have h1 := a.plain_error p.large hg (r.near hg).2 hP
  rw [norm_sub_rev] at h1
  constructor
  · linarith only [h,a.margin_nn p.L,le_trans r.error (min_le_left _ _)]
  · linarith only [h,h1,norm_le_norm_sub_add (a.plain g P) (a.direct g P),r.error]

lemma Ready.mid (r : a.Ready p k) (f : a.Funds τ p.H p.C) (s : Panel m k n)
    (ha : a.level g ≤ p.A) (hg : a.relSize g ≤ p.L^2) (hl : 8*p.γ < a.lackAll g) :
    ‖a.screened s τ g - a.centerPart p τ g‖ ≤ a.toll p τ g := by
  apply r.all_ballots f s (r.no_center (Or.inr (Or.inr hl)))
  · rw [damp,if_neg (not_lt.mpr ha),sub_zero]
    have he := (a.direct_bound g).trans (Real.exp_le_exp.mpr
      (by linarith : -a.lackAll g/2 ≤ -4*p.γ))
    refine (r.approx f hg (P:=fun _ => 1) (fun _ => (norm_one (α:=ℂ)).le)).2.trans ?_
    linarith only [he,min_le_right (p.δ/100) (Real.exp (-2*p.γ)-Real.exp (-4*p.γ))]
  · intro j b
    rw [damp,if_neg (not_lt.mpr ha),sub_zero]
    refine (r.approx f hg (vote_norm j b)).1.trans (le_trans ?_ (p.voteCap.trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [p.tiny]))
        (zero_le_one.trans p.unit))))
    linarith only [p.δsmall,a.raw_total r.cut g (vote_norm j b)]

lemma Ready.high (r : a.Ready p k) (f : a.Funds τ p.H p.C) (s : Panel m k n)
    (ha : p.A < a.level g) :
    ‖a.screened s τ g - a.centerPart p τ g‖ ≤ a.toll p τ g := by
  have h {P : Spot m n → ℂ} (hP : ∀ x, ‖P x‖≤1) :
      ‖∑ x, a.localW τ g P x‖ ≤ Real.exp (-2*p.γ-a.damp p g) := by
    refine ((norm_sum_le _ _).trans (a.local_total f.con f.bar r.cut g hP)).trans ?_
    refine (mul_le_mul_of_nonneg_right f.cap (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp,damp,if_pos ha]
    linarith only [ha,p.high,p.tiny]
  exact r.all_ballots f s (r.no_center (Or.inl ha)) (h (fun _ => (norm_one (α:=ℂ)).le))
    (fun j b => (h (vote_norm j b)).trans (le_mul_of_one_le_right (Real.exp_pos _).le p.unit))

end Frame

namespace Frame
variable {p : Tune m} {a : Frame m n} {τ : Pins m n} {g : Modes m → ℝ}

lemma Ready.bright (r : a.Ready p k) (f : a.Funds τ p.H p.C) (s : Panel m k n)
    (ha : a.level g ≤ p.A) (hg : a.relSize g ≤ p.L^2) (hl : a.lackAll g ≤ 8*p.γ) :
    ‖a.screened s τ g - a.centerPart p τ g‖ ≤ a.toll p τ g := by
  let u := p.δ/100
  let w := ballotPrice (a.bias g)
  have h0 : 1+u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h1 : 1≤Real.exp u := Real.one_le_exp_iff.mpr p.dpos.le
  have hw (j b) : 0 ≤ w j b := le_trans (by norm_num) (price_floor _ _ _)
  obtain ⟨hd,hb,he,hp⟩ := a.peak_info g (r.near hg).1 (hl.trans p.tiny)
  have hf : Real.exp (-p.J-a.level g/4808) ≤ 0.004 :=
    (Real.exp_le_exp.mpr (by linarith [a.level_nn g] : -p.J-a.level g/4808≤ -p.J)).trans p.tick
  have ht := f.ballot s (J:=p.J) (u:=u) (w:=w) (g:=g) (hf.trans (by linarith))
    (fun j b => hf.trans ((price_floor _ _ _).trans (le_mul_of_one_le_left (hw j b) h1)))
  have hF : ∀ d, ‖a.integrand τ (ballotFactor s d) g‖ ≤ a.purse τ p.H p.J u * ballotMass w d := by
    apply ht
    · refine (r.approx f hg (P:=fun _ => 1) (fun _ => (norm_one (α:=ℂ)).le)).2.trans ?_
      have hh := (a.direct_bound g).trans (Real.exp_le_one_iff.mpr (by linarith [a.lackAll_nn g]))
      unfold u at h0 ⊢
      linarith only [hh,h0,min_le_left (p.δ/100) (Real.exp (-2*p.γ)-Real.exp (-4*p.γ))]
    · intro j b
      refine (r.approx f hg (vote_norm j b)).2.trans ((le_trans ?_
        (le_mul_of_one_le_left (hw j b) h1)))
      unfold w ballotPrice
      linarith only [hd j b,p.δsmall,min_le_left (p.δ/100) (Real.exp (-2*p.γ)-Real.exp (-4*p.γ))]
  have hv (j : Ax m) (b : Bool) (h : if b then 0 ≤ a.bias g j else a.bias g j ≤ 0) :
      (voteMass (boost w j b (3/2))/(3/2))^k ≤ Real.exp (-(k:ℝ)/20) := by
    have hn : 0 ≤ voteMass (boost w j b (3/2)) :=
      prod_nonneg fun i _ => add_nonneg (by unfold boost; split <;> exact mul_nonneg (hw _ _) (by norm_num)) (by unfold boost; split <;> exact mul_nonneg (hw _ _) (by norm_num))
    have ht' := (boost_ticket a.dim hb j b h).trans (by
      linarith only [Real.add_one_le_exp (-1/20)] : (0.94:ℝ)≤Real.exp (-1/20))
    refine (pow_le_pow_left₀ (by positivity : 0 ≤ voteMass (boost w j b (3/2))/(3/2)) ht' k).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  apply r.pay (u:=u) (v:=-(k:ℝ)/20)
  · unfold u; rw [damp,if_neg (not_lt.mpr ha)]
    linarith only [r.low,Nat.cast_nonneg (α:=ℝ) k]
  have hA := (a.purse_pos τ p.H p.J u).le
  rw [centerPart]
  split
  · rename_i h
    have hs := hp (lt_of_le_of_lt h (by linarith [p.tiny]))
    rw [norm_sub_rev,← a.unmask s]
    refine (reject_est hA (by norm_num : (1:ℝ)≤3/2) hw _ hF).trans
      (mul_le_mul_of_nonneg_left ?_ hA)
    refine (sum_le_sum (fun j _ => hv j true (hs j))).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_option,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (by have := a.dim; exact_mod_cast (show m+1≤3 by omega))
      (Real.exp_pos _).le
  · rename_i h
    obtain ⟨j,hj⟩ : ∃ j, a.bias g j < 0 := by
      by_contra! hn
      exact h ((he hn).le.trans hl)
    rw [sub_zero]
    exact (accept_est hA (by norm_num : (1:ℝ)≤3/2) hw j _ hF).trans
      (mul_le_mul_of_nonneg_left ((hv j false hj.le).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))) hA)

end Frame

namespace Frame
variable {p : Tune m} {a : Frame m n} {τ : Pins m n} {g : Modes m → ℝ}

lemma Ready.out (r : a.Ready p k) (f : a.Funds τ p.H p.C) (s : Panel m k n)
    (ha : a.level g ≤ p.A) (hg : p.L^2 < a.relSize g) :
    ‖a.screened s τ g - a.centerPart p τ g‖ ≤ a.toll p τ g := by
  have hr : 0<p.R := by linarith [p.tilt]
  let q := 1/p.R^2
  have hq : 0<q := by unfold q; positivity
  have hq1 : q≤1 := by unfold q; rw [div_le_one (by positivity)]; nlinarith [p.tilt]
  have hA := p.ale
  obtain ⟨j,hj,hj'⟩ := a.far_axis (g:=g) (B:=24*(1+p.A)/q^2)
    (by positivity) (by unfold q; linarith only [ha,hg,p.range])
  let w := fun (i : Ax m) (b : Bool) => if i=j ∧ b=false then q else 1
  have hw (i b) : q≤w i b := by unfold w; split <;> simp [hq1]
  have hw' (i b) := hq.le.trans (hw i b)
  have h1 : 1 ≤ Real.exp p.H := Real.one_le_exp_iff.mpr (by linarith [p.pos])
  have hf : Real.exp (-p.J-a.level g/4808) ≤ q :=
    (Real.exp_le_exp.mpr (by linarith [a.level_nn g] : -p.J-a.level g/4808≤ -p.J)).trans p.floor
  have ht {P : Spot m n → ℂ} (hP : ∀ x, ‖P x‖ ≤ 1) :
      ‖∑ x, a.localW τ g P x‖ ≤ Real.exp p.H :=
    ((norm_sum_le _ _).trans (a.local_total f.con f.bar f.cut g hP)).trans
      ((mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (envelope_pos _).le)
        (Real.exp_le_one_iff.mpr (by linarith [a.level_nn g]))).trans f.cap)
  have ht' (i b) : ‖∑ x, a.localW τ g (vote i b) x‖ ≤ Real.exp p.H*w i b := by
    unfold w
    split
    · rename_i h
      rw [h.1,h.2]
      exact ((norm_sum_le _ _).trans (a.negative_total f.con f.bar r.cut hj hq
        (by linarith only [ha,(div_lt_iff₀ (by positivity : 0<q^2)).mp hj']))).trans
        (mul_le_mul_of_nonneg_right f.cap hq.le)
    · rw [mul_one]; exact ht (vote_norm i b)
  have hb := f.ballot s (J:=p.J) (w:=w) (g:=g) (hf.trans (hq1.trans h1))
    (fun i b => (hf.trans (hw i b)).trans (le_mul_of_one_le_left (hw' _ _) h1))
    (ht (fun _ => (norm_one (α:=ℂ)).le)) ht'
  have hu : voteMass (boost w j false p.R) ≤ 16 := by
    have h2 (i) : w i true + w i false ≤ 2 := by
      simp [w]; split <;> linarith
    refine (vote_boost_bound hw' h2 j false p.R (B:=2) ?_).trans ?_
    · simp [w,q,one_div,hr.ne']
      norm_num
    · linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) a.dim]
  have he : 0 ≤ voteMass (boost w j false p.R) :=
    prod_nonneg fun i _ => add_nonneg (by unfold boost; split <;> exact mul_nonneg (hw' _ _) (by positivity)) (by unfold boost; split <;> exact mul_nonneg (hw' _ _) (by positivity))
  apply r.pay (u:=p.H) (v:=(k:ℝ)*(-(p.H+1)/p.δ))
  · rw [damp,if_neg (not_lt.mpr ha)]
    have h := mul_le_mul_of_nonpos_right r.low
      (div_nonpos_of_nonpos_of_nonneg (by linarith [p.pos] : -(p.H+1)≤0) p.frac.le)
    have hx : p.δ*n*(-(p.H+1)/p.δ) = -(p.H+1)*n := by have := p.frac; field_simp
    linarith only [h,hx,mul_le_mul_of_nonneg_right p.δsmall (Nat.cast_nonneg (α:=ℝ) n),a.np]
  rw [r.no_center (Or.inr (Or.inl hg)),sub_zero]
  have hpos := (a.purse_pos τ p.H p.J p.H).le
  refine (accept_est hpos p.tilt hw' j _ hb).trans (mul_le_mul_of_nonneg_left ?_ hpos)
  rw [Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (div_nonneg he hr.le)
    ((div_le_div_of_nonneg_right hu hr.le).trans p.win) k).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

lemma Ready.by_pin (r : a.Ready p k) (f : a.Funds τ p.H p.C) (s : Panel m k n)
    (g : Modes m → ℝ) :
    ‖a.screened s τ g - a.centerPart p τ g‖ ≤ a.toll p τ g := by
  rcases lt_or_ge p.A (a.level g) with h|h
  · exact r.high f s h
  rcases lt_or_ge (p.L^2) (a.relSize g) with h'|h'
  · exact r.out f s h h'
  rcases lt_or_ge (8*p.γ) (a.lackAll g) with h''|h''
  · exact r.mid f s h h' h''
  exact r.bright f s h h' h''

end Frame

namespace Frame
variable {p : Tune m} {a : Frame m n} {τ : Pins m n} {g : Modes m → ℝ}

def Tune.pref (p : Tune m) := innerC m p.C + innerPay m p.H p.C p.J
def Tune.scaleT (p : Tune m) := multT m p.J
lemma Tune.scale_pos (p : Tune m) : 0 < p.scaleT := zero_lt_one.trans_le (mT _ _)

lemma Ready.main_charge (r : a.Ready p k) (f : a.Funds τ p.H p.C) (g : Modes m → ℝ) :
    ‖a.centerPart p τ g‖ ≤ Real.exp (p.pref - squareWeight g/4) *
      (p.scaleT ^ (defects τ).card * Real.exp (-(1/48)*a.barrier τ)) := by
  have ht := p.scale_pos
  rw [centerPart]
  split
  · rename_i h
    unfold core at h
    have hg : a.relSize g ≤ 1 := by linarith [p.tiny]
    obtain ⟨hu,hj⟩ := a.inside_est (by linarith [p.cost]) f.con f.bar r.deg hg
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (taylor_pos m).le).trans p.small)
      r.cap r.lim
    refine (f.unfiltered hg r.bill (by linarith [p.safe] : -p.J ≤ a.innerRate p.C τ g) hu).trans_eq ?_
    rw [innerRate,mul_div_cancel₀ _ a.np.ne',mul_right_comm,← Real.exp_add,Tune.pref,
      mul_left_comm (Real.exp _) (p.scaleT^_),mul_comm (p.scaleT^_),← Real.exp_add]
    unfold Tune.scaleT
    congr 2; ring
  · rw [norm_zero]; positivity

lemma Ready.provisions (r : a.Ready p k) (h : τ ∈ a.allowed k (100/p.δ)) :
    a.Funds τ p.H p.C := by
  obtain ⟨ht,hb⟩ := mem_filter.mp h
  refine ⟨?_,hb.trans ?_,r.cut,p.fieldCap⟩
  · obtain ⟨θ,_,rfl⟩ := mem_image.mp ht
    intro i x hi
    rw [key,tag] at hi
    split at hi
    · contradiction
    · rename_i hu; cases hi; exact lt_of_not_ge hu
  · have hk : (k:ℝ)≤n := r.upper.trans (by
      nlinarith [mul_le_mul_of_nonneg_right p.δsmall a.np.le])
    have hm : (n:ℝ)≤2*↑(n-1:ℕ) := by have := a.large; exact_mod_cast (show n≤2*(n-1) by omega)
    have hp := p.frac
    rw [farLimit]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right p.far a.Mpos.le)
    have he := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ 384*(100/p.δ)+8*((m:ℝ)+1)*(192*Real.exp (4*(100/p.δ))) by positivity)
    linarith only [he,mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 384*(100/p.δ))]

end Frame

namespace Frame
variable {p : Tune m} {a : Frame m n} {τ : Pins m n}

def Tune.rho (p : Tune m) := (p.δ/100)/p.C
lemma Tune.rho_pos (p : Tune m) : 0<p.rho := div_pos p.dpos (by linarith [p.cost])

def haze (a : Frame m n) (p : Tune m) (g : Modes m → ℝ) :=
  3*Real.exp (n*(-(p.δ/100)-a.damp p g))

lemma Funds.toll_cap (f : a.Funds τ p.H p.C) (g : Modes m → ℝ) :
    a.toll p τ g ≤ a.haze p g * (p.scaleT ^ (defects τ).card * Real.exp (-p.rho*a.barrier τ)) := by
  have hh : p.rho*a.barrier τ ≤ p.δ/100*n := by
    have hn : (↑(n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    refine (mul_le_mul_of_nonneg_left f.bar p.rho_pos.le).trans ?_
    rw [← mul_assoc,Tune.rho,div_mul_cancel₀ _ (by linarith [p.cost] : p.C ≠ 0)]
    exact mul_le_mul_of_nonneg_left hn p.dpos.le
  rw [toll,haze,← mul_assoc (3*_),mul_right_comm (3*_),mul_assoc (3:ℝ) (Real.exp _)
    (Real.exp _),← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hh])) (by norm_num)) (pow_pos p.scale_pos _).le

lemma blank_ok (p : Tune m) (a : Frame m n) (k : ℕ) :
    blank m n ∈ a.allowed k (100/p.δ) := by
  rw [allowed,mem_filter]
  constructor
  · refine mem_image.mpr ⟨fun _ => centerSite m n,mem_univ _,?_⟩
    funext i
    have h : a.good (centerSite m n) := by rw [good,a.center_cost]; linarith [a.pos]
    simp [key,tag,h,blank]
  · have := p.frac
    simp only [blank,barrier,Option.elim_none,sum_const_zero,farLimit]
    positivity

lemma Ready.screen_sum (r : a.Ready p k) (s : Panel m k n) (g : Modes m → ℝ) :
    ‖a.kept s (100/p.δ) g - a.centerPart p (blank m n) g‖ ≤
      a.haze p g * (1 + a.pinError p.scaleT p.rho) +
      Real.exp (p.pref-squareWeight g/4) * a.pinError p.scaleT (1/48) := by
  let S := (a.allowed k (100/p.δ)).erase (blank m n)
  have hh {c : ℝ} (hc : 0 ≤ c) := a.nonblank_charge (S:=S)
    (fun τ h => (r.provisions (mem_erase.mp h).2).con) (notMem_erase _ _)
    p.scale_pos.le hc
  have hx : 0 ≤ a.haze p g := by unfold haze; positivity
  have h₁ : ‖(∑ τ ∈ a.allowed k (100/p.δ), (a.screened s τ g - a.centerPart p τ g))‖ ≤
      a.haze p g * (1+a.pinError p.scaleT p.rho) := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (sum_le_sum fun τ h => (r.by_pin (r.provisions h) s g).trans
      (Funds.toll_cap (p:=p) (r.provisions h) g)) ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ hx
    rw [← add_sum_erase _ _ (blank_ok p a k)]
    exact add_le_add (by simp [defects,barrier,blank]) (hh p.rho_pos.le)
  have h₂ : ‖∑ τ ∈ S, a.centerPart p τ g‖ ≤
      Real.exp (p.pref-squareWeight g/4) * a.pinError p.scaleT (1/48) := by
    refine ((norm_sum_le _ _).trans (sum_le_sum fun τ h =>
      r.main_charge (r.provisions (mem_erase.mp h).2) g)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hh (by norm_num)) (Real.exp_pos _).le
  rw [sum_sub_distrib,← add_sum_erase _ (fun τ => a.centerPart p τ g) (blank_ok p a k)] at h₁
  refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans (add_le_add h₁ h₂))
  unfold kept S; congr 1; ring

end Frame

lemma laplace {c : ℝ} (hc : 0<c) : Integrable (fun x : ℝ => Real.exp (-c * |x|)) := by
  rw [← integrableOn_univ,← Set.Iic_union_Ioi (a:=(0:ℝ))]
  apply IntegrableOn.union
  · refine (integrableOn_exp_mul_Iic hc 0).congr_fun ?_ measurableSet_Iic
    intro x hx
    simp [abs_of_nonpos (show x≤0 from hx)]
  · refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0).congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp [abs_of_pos (show 0<x from hx)]

def totalSize {ι : Type} [Fintype ι] (g : ι → ℝ) := ∑ i, |g i|

lemma total_int {ι : Type} [Fintype ι] {c : ℝ} (hc : 0<c) :
    Integrable (fun g : ι → ℝ => Real.exp (-c * totalSize g)) := by
  simp only [totalSize,mul_sum,Real.exp_sum]
  rw [volume_pi]
  exact Integrable.fintype_prod (fun i => laplace hc)

namespace Frame
variable (a : Frame m n) (p : Tune m)

lemma total_bound (g : Modes m → ℝ) :
    totalSize g ≤ 8*(n+a.level g) := by
  have hh := (mem_filter.mp (a.nearest_mem g)).2
  have hu : a.relSize g ≤ 2*(n+a.level g) := by
    linarith only [a.rel_level g, mul_le_mul_of_nonneg_left hh a.np.le]
  have hl := a.level_nn g
  have he := (div_le_iff₀ a.np).mp hu
  have h (i : Modes m) : |g i| ≤ 2*(n+a.level g) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    refine ((coord_le g i).trans he).trans ?_
    nlinarith [a.np]
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  have hc : ((2^m:ℕ):ℝ)≤4 := by have := a.dim; interval_cases m <;> norm_num
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

lemma damp_nn (g : Modes m → ℝ) : 0 ≤ a.damp p g := by
  unfold damp
  have := a.level_nn g
  split <;> positivity

lemma haze_bound (g : Modes m → ℝ) :
    a.haze p g ≤ 3 * Real.exp p.A * Real.exp (-(p.δ/800)*totalSize g) := by
  rw [haze,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  have hh : p.δ/100*a.level g ≤ p.A+n*a.damp p g := by
    rw [damp]
    split
    · have hn : (1:ℝ) ≤ n := by exact_mod_cast a.npos
      linarith only [mul_le_mul_of_nonneg_right (by linarith [p.δsmall] :
        p.δ/100≤1/9616) (a.level_nn g),mul_le_mul_of_nonneg_right hn (a.level_nn g),p.ale]
    · rename_i h
      rw [mul_zero,add_zero]
      exact (mul_le_of_le_one_left (a.level_nn g) (by linarith [p.δsmall])).trans (le_of_not_gt h)
  linarith only [hh,mul_le_mul_of_nonneg_left (a.total_bound g) p.frac.le]

def Tune.major (p : Tune m) (g : Modes m → ℝ) :=
  6*Real.exp p.A * Real.exp (-(p.δ/800)*totalSize g) + 2*Real.exp (p.pref-squareWeight g/4)

lemma Tune.major_int (p : Tune m) : Integrable p.major := by
  have h : Integrable (fun g : Modes m → ℝ => Real.exp (p.pref-squareWeight g/4)) := by
    simp only [squareWeight,sum_div,sub_eq_add_neg,← Finset.sum_neg_distrib,Real.exp_add,Real.exp_sum]
    apply Integrable.const_mul
    rw [volume_pi]
    have hi : Integrable (fun x : ℝ => Real.exp (-(x^2/4))) := by
      simpa only [neg_mul,one_div,inv_mul_eq_div] using
        (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4))
    exact Integrable.fintype_prod (fun _ : Modes m => hi)
  exact ((total_int (ι:=Modes m) (by linarith [p.frac] : 0<p.δ/800)).const_mul
    (6*Real.exp p.A)).add (h.const_mul 2)

end Frame

namespace Frame
variable (a : Frame m n)

lemma blank_eq (g : Modes m → ℝ) : a.full (blank m n) g =
    (Real.exp (-squareWeight g/2):ℂ) * a.mainForm g := by
  have hv : cutVector a.vec (blank m n) = fun _ => a.vec := by
    funext i x; simp [cutVector,blank,fieldCut]
  have he : pinProd a.edgeLaw (blank m n) = 1 := by simp [pinProd,pinned,blank,presentAt]
  let c : ℂ := Real.exp (-a.relSize g/2)
  have h (i) (x) : a.realW (blank m n) g (fun _ _ => 1) i x = c * a.tilted g x := by
    rw [a.realW_none g _ (show blank m n i = none from rfl),localW,a.field_formula,
      tilted,shifted,Complex.exp_add]
    simp [blank,response,externalField,presentAt,c]
    ring
  have hp : (Real.exp (-squareWeight g/2):ℂ) = c^n := by
    unfold c
    rw [← Complex.ofReal_pow,← Real.exp_nat_mul,relSize]
    have := a.np
    congr 2
    field_simp
  change pinProd a.edgeLaw (blank m n) *
    corrected (a.realW (blank m n) g (fun _ _ => 1)) (remEdge (cutVector a.vec (blank m n))) = _
  rw [he,hv,one_mul,hp,mainForm,corrected,corrected,blend,blend,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [h,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,iid,
    constantPair,remEdge,residuePair,mul_assoc]

lemma blank_size (p : Tune m) (r : a.Ready p k) (g : Modes m → ℝ) :
    ‖a.centerPart p (blank m n) g‖ ≤ Real.exp (p.pref-squareWeight g/4) := by
  have h := r.main_charge (r.provisions (blank_ok p a k)) g
  simpa [defects,blank,barrier] using h

lemma uniform_size (p : Tune m) (r : a.Ready p k) (s : Panel m k n)
    (h₁ : a.pinError p.scaleT p.rho ≤ 1) (h₂ : a.pinError p.scaleT (1/48) ≤ 1)
    (g : Modes m → ℝ) : ‖a.kept s (100/p.δ) g‖ ≤ p.major g := by
  have hh : 0 ≤ a.haze p g := by unfold haze; positivity
  have he := (norm_le_norm_sub_add _ _).trans
    (add_le_add (r.screen_sum s g) (a.blank_size p r g))
  unfold Tune.major
  linarith only [he,mul_le_mul_of_nonneg_left h₁ hh,a.haze_bound p g,
    mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (p.pref-squareWeight g/4)).le]

end Frame

def targetWave (g : Modes m → ℝ) :=
  (Real.exp (-squareWeight g/2):ℂ) * Complex.exp ((((m:ℂ)+1)/4) - (leading g:ℂ)/2)

section
variable {m : ℕ} {N k : ℕ → ℕ}
variable (p : Frame.Tune m) (a : ∀ i, Frame m (N i)) (s : ∀ i, Panel m (k i) (N i))
    (hn : Tendsto N atTop atTop) (hd : Tendsto (fun i => (a i).D) atTop atTop)
    (ht : ∀ᶠ i in atTop, (a i).T = cutoff (N i))
    (hr : ∀ᶠ i in atTop, (a i).Ready p (k i))

include hn in
lemma haze_zero (g : Modes m → ℝ) :
    Tendsto (fun i => (a i).haze p g) atTop (𝓝 0) := by
  have hN : Tendsto (fun i => (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have h := (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (hN.atTop_mul_const p.dpos))).const_mul 3
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => by unfold Frame.haze; positivity) (fun i => ?_)
  simp only [Frame.haze,Function.comp_apply]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (N i)) ((a i).damp_nn p g)]

include hn ht in
lemma pins_zero {c : ℝ} (hc : 0<c) :
    Tendsto (fun i => (a i).pinError p.scaleT c) atTop (𝓝 0) := by
  simpa only [pow_zero,mul_one] using pin_limit a hn ht p.scale_pos.le hc 0

include hn hd ht hr in
lemma kept_limit (g : Modes m → ℝ) :
    Tendsto (fun i => (a i).kept (s i) (100/p.δ) g) atTop (𝓝 (targetWave g)) := by
  have h := ((haze_zero p a hn g).mul ((pins_zero p a hn ht p.rho_pos).const_add 1)).add
    ((pins_zero p a hn ht (by norm_num : (0:ℝ)<1/48)).const_mul
      (Real.exp (p.pref-squareWeight g/4)))
  simp only [zero_mul,mul_zero,zero_add] at h
  have he : Tendsto (fun i => (a i).kept (s i) (100/p.δ) g -
      (a i).full (Frame.blank m (N i)) g) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ h
    filter_upwards [hr,(rel_limit a hn g).eventually
      (gt_mem_nhds (by linarith [p.gap] : 0<8*p.γ))] with i hi hg
    simpa only [Frame.centerPart,if_pos (show (a i).core p g from hg.le)] using
      hi.screen_sum (s i) g
  have hb := he.add ((actual_limit a hn hd ht (a 0).dim g).const_mul (Real.exp (-squareWeight g/2):ℂ))
  simp only [zero_add,Frame.blank_eq,sub_add_cancel] at hb
  exact hb

include hn hd ht hr in
lemma integral_limit :
    Tendsto (fun i => ∫ g, (a i).kept (s i) (100/p.δ) g) atTop
      (𝓝 (∫ g : Modes m → ℝ, targetWave g)) := by
  apply tendsto_integral_filter_of_dominated_convergence p.major
    (Eventually.of_forall fun i => ((a i).kept_int (s i) _).aestronglyMeasurable) _ p.major_int
    (ae_of_all _ (kept_limit p a s hn hd ht hr))
  filter_upwards [hr,(pins_zero p a hn ht p.rho_pos).eventually (gt_mem_nhds zero_lt_one),
    (pins_zero p a hn ht (by norm_num : (0:ℝ)<1/48)).eventually (gt_mem_nhds zero_lt_one)]
    with i hi h₁ h₂
  exact ae_of_all _ ((a i).uniform_size p hi (s i) h₁.le h₂.le)

end

def unitG (i : Modes m) (x : ℝ) : ℂ :=
  Real.exp (-(if primary i then 1 else (1/2:ℝ)) * x^2)

def factorG := Real.sqrt Real.pi / gaussBase
def limitC := 2 * (Real.exp (1/4) * factorG)

lemma limitC_pos : 0 < limitC := by unfold limitC factorG gaussBase; positivity

lemma int_unitG (i : Modes m) : (∫ x, unitG i x) =
    (gaussBase:ℂ) * (if primary i then (factorG:ℂ) else 1) := by
  unfold unitG
  rw [integral_complex_ofReal,integral_gaussian]
  split
  · rw [div_one,← Complex.ofReal_mul,factorG,mul_div_cancel₀ _ gaussBase_pos.ne']
  · rw [mul_one]; rfl

lemma target_prod (g : Modes m → ℝ) :
    targetWave g = (Real.exp (1/4):ℂ)^(m+1) * ∏ i, unitG i (g i) := by
  have h : (∑ i, -(if primary i then 1 else (1/2:ℝ)) * g i^2) =
      -squareWeight g/2-leading g/2 := by
    rw [squareWeight,leading,← sum_neg_distrib,sum_div,sum_div,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by split <;> ring
  simp only [unitG,← Complex.ofReal_prod,← Real.exp_sum,h,← Complex.ofReal_pow,
    ← Real.exp_nat_mul]
  simp only [Complex.ofReal_exp,targetWave,← Complex.exp_add]
  push_cast; congr 1; ring

lemma target_integral (hm : m≤2) :
    (2:ℂ)^(m+1)*(∫ g : Modes m → ℝ, targetWave g) =
      (gaussBase:ℂ)^(Fintype.card (Modes m)) * ((limitC^(m+1):ℝ):ℂ) := by
  simp_rw [target_prod]
  rw [integral_const_mul,volume_pi,integral_fintype_prod_eq_prod unitG]
  simp_rw [int_unitG]
  rw [prod_mul_distrib,prod_const,card_univ,← prod_filter,prod_const,primary_card hm]
  unfold limitC
  push_cast
  simp only [mul_pow]
  ring

namespace Frame
variable (p : Tune m)

def Tune.voters (p : Tune m) (n : ℕ) := 2 * ⌊p.δ*n/2⌋₊ + 3

lemma panel_exists (hm : m ≤ 2) {n : ℕ} (hn : 3 ≤ p.δ*n) :
    Odd (p.voters n) ∧ p.δ*n ≤ p.voters n ∧ (p.voters n:ℝ) ≤ 2*p.δ*n ∧
      Nonempty (Panel m (p.voters n) n) := by
  have hu : (p.voters n:ℝ) ≤ 2*p.δ*n := by
    unfold Tune.voters
    push_cast
    linarith [Nat.floor_le (by linarith : 0≤p.δ*n/2)]
  refine ⟨⟨⌊p.δ*n/2⌋₊+1,by unfold Tune.voters; omega⟩,?_,hu,?_⟩
  · unfold Tune.voters; push_cast; linarith [Nat.lt_floor_add_one (p.δ*n/2)]
  · apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_option,Fintype.card_fin]
    have hx : 3*(p.voters n:ℝ)≤n := by
      linarith [mul_le_mul_of_nonneg_right p.δsmall (Nat.cast_nonneg (α:=ℝ) n)]
    exact (Nat.mul_le_mul_right _ (show m+1≤3 by omega)).trans (by exact_mod_cast hx)

lemma ready_event {N : ℕ → ℕ} (a : ∀ i, Frame m (N i))
    (hn : Tendsto N atTop atTop) (hd : Tendsto (fun i => (a i).D) atTop atTop)
    (ht : ∀ᶠ i in atTop, (a i).T = cutoff (N i)) :
    ∀ᶠ i in atTop, (a i).Ready p (p.voters (N i)) ∧ Odd (p.voters (N i)) ∧
      Nonempty (Panel m (p.voters (N i)) (N i)) := by
  have hN : Tendsto (fun i => (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hD : Tendsto (fun i => ((a i).D:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have hT : Tendsto (fun i => Real.sqrt (a i).T) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((cutoff_grows.comp hn).congr' (ht.mono fun i hi => hi.symm))
  have he := (fee_limit a hn ht p.L p.C).add (margin_limit a hn hd ht p.L)
  rw [zero_add] at he
  have hu := (cutoff_ratio hn (by decide : 2<8)).const_mul (288*multK p.H p.J^2)
  rw [mul_zero] at hu
  have hv : 0 < Real.exp (-2*p.γ)-Real.exp (-4*p.γ) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [p.gap]))
  filter_upwards [ht,hn.eventually cutoff_admissible, hd.eventually (eventually_ge_atTop 9),
    hD.eventually (eventually_gt_atTop (2*p.L^2)),
    (fault_limit a hn ht).eventually (gt_mem_nhds zero_lt_one),
    scale_event a hn ht (multK p.H p.J),
    hT.eventually (eventually_ge_atTop (576*(pot m 1 p.C 1 * Real.exp (1+p.C)))),
    he.eventually (gt_mem_nhds (lt_min p.dpos hv)),hu.eventually (gt_mem_nhds p.dpos),
    (hN.const_mul_atTop p.frac).eventually (eventually_ge_atTop 3)] with i hi ht' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  obtain ⟨ho,hl,hr,hp⟩ := panel_exists p (a i).dim h₈
  refine ⟨⟨hl,hr,hi.symm ▸ ht'.2.2,h₁,h₂,h₃.le,h₄,h₅,h₆.le,?_⟩,ho,hp⟩
  rw [hi]
  rw [← mul_div_assoc,div_lt_iff₀ (a i).np] at h₇
  exact h₇.le

end Frame

namespace Frame
variable {p : Tune m} {a : Frame m n}

lemma Ready.omitted_small (r : a.Ready p k) (s : Panel m k n) :
    ‖a.omitted s (100/p.δ)‖ ≤ 2^(m+1) * Real.exp (-(n:ℝ)) := by
  have hd := p.frac
  have hn := a.np
  have h₂ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h₃ : (27648:ℝ) ≤ Real.exp 12 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.7)
      (by linarith [Real.exp_one_gt_d9] : (2.7:ℝ)≤Real.exp 1) 12
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact le_trans (by norm_num) h
  have hk : (k:ℝ) ≤ n := r.upper.trans (by
    linarith [mul_le_mul_of_nonneg_right p.δsmall hn.le])
  have hb : ((m+1:ℕ):ℝ)≤3 := by have := a.dim; exact_mod_cast (show m+1≤3 by omega)
  have h₄ : -(100/p.δ)*k ≤ -100*n := by
    have hh := mul_le_mul_of_nonneg_left r.low (by positivity : 0 ≤ 100/p.δ)
    rw [← mul_assoc,div_mul_cancel₀ _ hd.ne'] at hh
    linarith only [hh]
  refine (a.omit_bound s (by positivity : 0≤100/p.δ)).trans ?_
  rw [mul_left_comm _ (2^_)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by norm_num) h₂ k) (m+1)) (Real.exp_pos _).le)
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h₃ (m+1)) n)
    (by positivity) (by positivity)).trans ?_
  simp only [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul hb hk (Nat.cast_nonneg _) (by norm_num),
    mul_le_mul_of_nonneg_right hb hn.le,h₄,hn]

end Frame


lemma scaled_seq {N : ℕ → ℕ} (p : Frame.Tune m)
    (a : ∀ i, Frame m (N i)) (hn : Tendsto N atTop atTop)
    (hd : Tendsto (fun i => (a i).D) atTop atTop)
    (ht : ∀ i, (a i).T = cutoff (N i))
    (hp : ∀ i, 3 ≤ p.δ*N i)
    (he : ∀ i, Even (N i*(a i).D) ∧ Even (N i*(a i).h)) :
    Tendsto (fun i => scaled m (N i) (a i).D (a i).h) atTop (𝓝 (limitC^(m+1))) := by
  let k := fun i => p.voters (N i)
  have h (i) := Frame.panel_exists p (a i).dim (hp i)
  let s : ∀ i, Panel m (k i) (N i) := fun i => (h i).2.2.2.some
  have hr : ∀ᶠ i in atTop, (a i).Ready p (k i) :=
    (Frame.ready_event p a hn hd (Eventually.of_forall ht)).mono fun _ h => h.1
  have hN : Tendsto (fun i => (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have ho : Tendsto (fun i => (a i).omitted (s i) (100/p.δ)) atTop (𝓝 0) := by
    have hx := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hN)).const_mul
      ((2:ℝ)^(m+1))
    rw [mul_zero] at hx
    exact squeeze_zero_norm' (hr.mono fun i hi => hi.omitted_small (s i)) hx
  let Z := (gaussBase:ℂ)^(Fintype.card (Modes m))
  have hz : Z ≠ 0 := pow_ne_zero _ (by exact_mod_cast gaussBase_pos.ne')
  have hh := (((integral_limit p a s hn hd (Eventually.of_forall ht) hr).add
    (ho.const_mul Z)).const_mul ((2:ℂ)^(m+1))).div_const Z
  rw [mul_zero,add_zero,target_integral (a 0).dim,mul_div_cancel_left₀ _ hz] at hh
  have hc : Tendsto (fun i => (scaled m (N i) (a i).D (a i).h:ℂ)) atTop
      (𝓝 ((limitC^(m+1):ℝ):ℂ)) := by
    apply hh.congr'
    filter_upwards with i
    rw [← (a i).exact_ratio (s i) (100/p.δ) (h i).1 (he i).1 (he i).2,
      mul_div_cancel_left₀ _ hz]
  simpa only [Function.comp_def,Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp hc

theorem star_final : StarEquiv limitC := by
  intro m hm D h l hl hd hadm
  obtain ⟨p⟩ := Frame.tune_exists m
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) l atTop := tendsto_natCast_atTop_atTop.mono_left hl
  intro t ht
  change ∀ᶠ n in l, scaled m n (D n) (h n) ∈ t
  by_contra hf
  have pick (i : ℕ) : ∃ n : ℕ, i≤n ∧ i≤D n ∧ ∃ a : Frame m n, a.D = D n ∧
      a.h = h n ∧ a.T = cutoff n ∧ 3 ≤ p.δ*n ∧ Even (n*D n) ∧ Even (n*h n) ∧
      scaled m n (D n) (h n) ∉ t := by
    by_contra hb
    apply hf
    filter_upwards [hadm,hl (eventually_ge_atTop i),hd.eventually (eventually_ge_atTop i),
      hl (eventually_ge_atTop 8),hl cutoff_admissible,
      (hn.const_mul_atTop p.frac).eventually (eventually_ge_atTop 3)] with n ha hi hD h8 hc hp
    exact Classical.byContradiction fun hbad => hb ⟨n,hi,hD,
      ⟨D n,h n,cutoff n,hm,h8,ha.1,ha.2.1,ha.2.2.1,hc.1,hc.2.1⟩,rfl,rfl,rfl,hp,
      ha.2.2.2.1,ha.2.2.2.2,hbad⟩
  choose N hN hD ha using pick
  choose a he hh ht' hp hd' he' hb using ha
  have hu := scaled_seq p a (tendsto_atTop_mono hN tendsto_id)
    (tendsto_atTop_mono (fun i => (hD i).trans_eq (he i).symm) tendsto_id)
    ht' hp (fun i => by rw [he,hh]; exact ⟨hd' i,he' i⟩)
  obtain ⟨i,hi⟩ := (hu.eventually ht).exists
  apply hb i
  rw [← he,← hh]
  exact hi

end
end OMA.Sprinkle

open OMA.Sprinkle

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_00190.main := by
  intro a b hab hd
  exact finish limitC_pos.ne' star_final a b hab hd
