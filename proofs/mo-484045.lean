import OMAStatements.S_mo_484045
import Mathlib

-- Problem: mo-484045
-- Upstream: https://mathoverflow.net/questions/484045
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

section
open scoped unitInterval NNReal

open OMA.S_mo_484045
namespace OMA.Aux_mo_484045
open ContinuousMap Set Filter Topology unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma post {f : C(Y,Y)} (h : Homotopic f (.id Y)) :
    Homotopic (⟨comp f, continuous_postcomp f⟩ : C(C(X,Y), C(X,Y))) (.id _) := by
  obtain ⟨H⟩ := h
  exact ⟨⟨⟨fun p => H.toContinuousMap.comp (prodMk (const X p.1) p.2),
    (continuous_postcomp _).comp continuous_prodMk_const⟩, fun g => by ext; simp, fun g => by ext; simp⟩⟩

lemma pre {f : C(X,X)} (h : Homotopic f (.id X)) :
    Homotopic (⟨fun g => g.comp f, continuous_precomp f⟩ : C(C(X,Y), C(X,Y))) (.id _) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨fun p => p.2.comp (H.curry p.1), continuous_compactOpen.2 fun K hK U hU =>
    isOpen_iff_mem_nhds.2 fun ⟨t,g⟩ h => ?_⟩, fun g => by ext; simp, fun g => by ext; simp⟩⟩
  obtain ⟨L,hL,hl,hc⟩ := local_compact_nhds (hK.eventually_forall_of_forall_eventually (x₀ := t)
    (P := fun s x => g (H (s,x)) ∈ U) fun x hx => (hU.preimage (g.continuous.comp H.continuous)).mem_nhds (h hx))
  filter_upwards [prod_mem_nhds hL (ContinuousMap.eventually_mapsTo ((hc.prod hK).image H.continuous) hU
    (mapsTo_image_iff.2 fun p hp => hl hp.1 _ hp.2))] with p hp x hx
  exact hp.2 ⟨(p.1,x),⟨hp.1,hx⟩,rfl⟩

lemma se {A B : SimpSet} {f g : SimpHom A B} (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  cases f; cases g; congr; ext n x; exact h n x

variable {Z : PointedSpace}

lemma me {a b : MooreLoop Z} (h : a.len = b.len) (g : ∀ t, a.path t = b.path t) : a = b := by
  have e := ContinuousMap.ext g
  cases a; cases b
  congr

lemma cl : Continuous (fun a : MooreLoop Z => a.len) :=
  continuous_fst.comp (continuous_induced_dom (f := mooreToPair))

lemma cpM : Continuous (fun a : MooreLoop Z => a.path) :=
  continuous_snd.comp (continuous_induced_dom (f := mooreToPair))

lemma cm {T : Type} [TopologicalSpace T] {f : T → MooreLoop Z} (l : Continuous fun t => (f t).len)
    (p : Continuous fun t : T × ℝ≥0 => (f t.1).path t.2) : Continuous f :=
  continuous_induced_rng.mpr (l.prodMk (continuous_of_continuous_uncurry _ p))

noncomputable def normLoop (Z : PointedSpace) : C(MooreLoop Z,Path Z.pt Z.pt) where
  toFun m :=
    { toFun := fun t => m.path (toNNReal t * max 1 m.len)
      continuous_toFun := by fun_prop
      source' := by simp [m.source]
      target' := by simpa using m.stop _ (le_max_right 1 _) }
  continuous_toFun := Path.continuous_uncurry_iff.1 <| (cpM.comp continuous_fst).eval
    ((toNNReal_continuous.comp continuous_snd).mul (continuous_const.max (cl.comp continuous_fst)))

noncomputable def inc (Z : PointedSpace) : C(Path Z.pt Z.pt,MooreLoop Z) where
  toFun p := ⟨1, ⟨fun t => p.extend t, p.extend.continuous.comp NNReal.continuous_coe⟩,
    p.extend_zero, fun _ h => p.extend_of_one_le h⟩
  continuous_toFun := cm continuous_const <|
    Continuous.pathExtend (γ := fun p : Path Z.pt Z.pt × ℝ≥0 => p.1) (by fun_prop)
      (NNReal.continuous_coe.comp continuous_snd)

noncomputable def speed (p : I × MooreLoop Z) : ℝ≥0 := max 1 ((1 - toNNReal p.1) * p.2.len)

lemma sp (p : I × MooreLoop Z) : 0 < speed p := lt_max_of_lt_left one_pos

noncomputable def deform (Z : PointedSpace) : C(I × MooreLoop Z,MooreLoop Z) where
  toFun p :=
    { len := max (1 - toNNReal p.1) (p.2.len / speed p)
      path := ⟨fun t => p.2.path (t * speed p), by fun_prop⟩
      source := by simp [p.2.source]
      stop := fun t h => p.2.stop _ ((div_le_iff₀ (sp p)).1 ((le_max_right _ _).trans h)) }
  continuous_toFun := by
    have cu : Continuous fun p : I × MooreLoop Z => 1 - toNNReal p.1 :=
      continuous_const.sub (toNNReal_continuous.comp continuous_fst)
    have cs : Continuous (speed (Z := Z)) := continuous_const.max (cu.mul (cl.comp continuous_snd))
    exact cm (cu.max ((cl.comp continuous_snd).div cs fun p => (sp p).ne'))
      ((cpM.comp continuous_fst.snd).eval (continuous_snd.mul (cs.comp continuous_fst)))

end OMA.Aux_mo_484045

open OMA.Aux_mo_484045 Set unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_484045.main := by
  refine ⟨fun X Y Z _ _ _ _ _ => ⟨((Homeomorph.prodComm X Z).arrowCongr (.refl Y)).trans .curry⟩,
    fun X A B _ _ _ ⟨e⟩ => ⟨⟨⟨_, e.toFun.continuous_postcomp⟩, ⟨_, e.invFun.continuous_postcomp⟩,
      post e.left_inv, post e.right_inv⟩⟩,
    fun A B Y _ _ _ ⟨e⟩ => ⟨⟨⟨_, e.invFun.continuous_precomp⟩, ⟨_, e.toFun.continuous_precomp⟩,
      pre e.left_inv, pre e.right_inv⟩⟩, ?james, ?filt, ?count, ?sphere, ?moore, ?adj, ?cells⟩
  case james =>
    intro K
    have r (a b : JamesRaw K) : jamesReduce K (jamesRawAppend a b) = jamesReduce K a ++ jamesReduce K b := by
      simp [jamesReduce, jamesRawAppend, List.ofFn_fin_append]
    have q {a b} (h : jamesReduce K a = jamesReduce K b) :
        Quotient.mk (jamesSetoid K) a = Quotient.mk _ b := Quotient.sound h
    refine ⟨fun a b c => Quot.induction_on₃ a b c fun a b c => q (by simp [r]),
      Quot.ind fun a => q (by rw [r]; rfl), Quot.ind fun a => q ((r _ _).trans (List.append_nil _)), ?_⟩
    intro M _ _ _ f hf
    have rp (a : JamesRaw K) : ((jamesReduce K a).map f).prod = ((List.ofFn a.2).map f).prod := by
      classical
      unfold jamesReduce
      induction List.ofFn a.2 with
      | nil => simp
      | cons x l ih => by_cases h : x = K.pt <;> simp_all
    let F : C((JamesSpace K).carrier,M) :=
      ⟨Quot.lift (fun a => ((jamesReduce K a).map f).prod)
        (fun _ _ h => congrArg (fun l : List K.carrier => (l.map f).prod) h),
        continuous_quot_lift _ <| continuous_sigma fun n => by
          simp only [rp, List.ofFn_eq_map, List.map_map]
          exact continuous_list_prod _ fun i _ => f.continuous.comp (continuous_apply i)⟩
    refine ⟨F, ⟨fun x => (rp ⟨1,fun _ => x⟩).trans (by simp), rfl, ?_⟩, ?_⟩
    · rintro ⟨a⟩ ⟨b⟩
      show ((jamesReduce K (jamesRawAppend a b)).map f).prod =
        ((jamesReduce K a).map f).prod * ((jamesReduce K b).map f).prod
      rw [r, List.map_append, List.prod_append]
    rintro G ⟨gi,go,gm⟩
    refine ContinuousMap.ext <| Quot.ind fun ⟨n,v⟩ => ?_
    refine Eq.trans ?_ (rp ⟨n,v⟩).symm
    induction n with
    | zero =>
      obtain rfl : v = Fin.elim0 := Subsingleton.elim _ _
      exact go
    | succ n ih =>
      have e : Quotient.mk (jamesSetoid K) ⟨n+1,v⟩ =
          jamesMul K ((jamesIncl K).toFun (v 0)) (Quotient.mk _ ⟨n, fun i => v i.succ⟩) :=
        q (by simp [jamesReduce, jamesRawAppend, List.ofFn_fin_append, List.ofFn_succ])
      rw [List.ofFn_succ]
      exact (congrArg G e).trans <| (gm _ _).trans <| congrArg₂ (· * ·) (gi _) (ih _)
  case filt =>
    intro K
    refine ⟨fun m n h _ ⟨k,v,hk,e⟩ => ⟨k,v,hk.trans h,e⟩,
      eq_univ_of_forall <| Quot.ind fun a => mem_iUnion.2 ⟨a.1,a.1,a.2,le_rfl,rfl⟩,
      eq_singleton_iff_unique_mem.2 ⟨⟨0,_,le_rfl,rfl⟩, ?_⟩,
      Subset.antisymm ?_ (range_subset_iff.2 fun x => ⟨1,_,le_rfl,rfl⟩)⟩
    · rintro _ ⟨n,v,h,rfl⟩
      obtain rfl := Nat.le_zero.1 h
      rw [Subsingleton.elim v Fin.elim0]
      rfl
    · rintro _ ⟨n,v,h,rfl⟩
      interval_cases n
      · exact ⟨K.pt, (jamesIncl K).map_pt.trans (congrArg (fun w => Quotient.mk (jamesSetoid K) ⟨0,w⟩)
          (Subsingleton.elim _ _))⟩
      · exact ⟨v 0, congrArg (fun w => Quotient.mk (jamesSetoid K) ⟨1,w⟩)
          (funext fun i => congrArg v (Subsingleton.elim 0 i))⟩
  case count =>
    intro A _ d hd
    have fin (k) : Finite (jamesCellsOfDim d k) :=
      ((List.finite_length_le A k).subset fun w (h : _ = k) =>
        h ▸ by simpa [wordDim] using List.length_le_sum_of_one_le (w.map d) (by simp [hd])).to_subtype
    refine ⟨fun k => Nat.card (jamesCellsOfDim d k), fun k => ⟨Finite.equivFin _⟩, ?_, fun k hk => ?_⟩
    · have : jamesCellsOfDim d 0 = {[]} := by
        ext (_|⟨a,w⟩) <;> simp [jamesCellsOfDim,wordDim,Nat.one_le_iff_ne_zero.1 (hd _)]
      simp [this]
    have ft (a) : Finite {w | d a + wordDim d w = k} :=
      ((toFinite (jamesCellsOfDim d (k - d a))).subset fun w (h : _ = k) =>
        show _ = k - d a by omega).to_subtype
    let s : (Σ a, {w | d a + wordDim d w = k}) ≃ jamesCellsOfDim d k :=
      Equiv.ofBijective (fun p => ⟨p.1 :: p.2.1, p.2.2⟩)
        ⟨fun ⟨a,w,_⟩ ⟨b,v,_⟩ h => by obtain ⟨rfl,rfl⟩ := List.cons.inj (congrArg Subtype.val h); rfl,
          fun
          | ⟨[], (h : 0 = k)⟩ => by omega
          | ⟨a :: w, h⟩ => ⟨⟨a,w,h⟩,rfl⟩⟩
    dsimp only
    rw [← Nat.card_congr s, Nat.card_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    split
    · exact Nat.card_congr (Equiv.subtypeEquivRight fun w =>
        show d a + wordDim d w = k ↔ wordDim d w = k - d a by omega)
    · simp [show ∀ w, d a + wordDim d w ≠ k by intros; omega]
  case sphere =>
    intro r hr k
    have m (w : List Unit) : wordDim (fun _ => r) w = w.length * r := by simp [wordDim]
    split_ifs with h
    · obtain ⟨n,rfl⟩ := h
      have e : jamesCellsOfDim (fun _ : Unit => r) (r * n) = {List.replicate n ()} := by
        ext w
        simp [jamesCellsOfDim, m, mul_comm r, List.eq_replicate_iff, show r ≠ 0 by omega]
      rw [e]
      exact ⟨Equiv.ofUnique _ _⟩
    · have : IsEmpty (jamesCellsOfDim (fun _ : Unit => r) k) :=
        ⟨fun ⟨w,hw⟩ => h ⟨w.length, by rw [mul_comm, ← m]; exact hw.symm⟩⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
  case adj =>
    exact fun A K L => ⟨⟨fun f => ⟨fun n a => ⟨fun m p => f.app m (A.map p.1 a,p.2),
          fun g p => by erw [A.map_comp]; exact f.natural g (_,_)⟩,
        fun g a => se fun i p => congrArg (fun x => f.app i (x,p.2)) (A.map_comp g p.1 a).symm⟩,
      fun f => ⟨fun n p => simpMapEval (f.app n p.1) n OrderHom.id p.2, fun g p =>
        (congrArg (fun z => simpMapEval z _ OrderHom.id (K.map g p.2)) (f.natural g p.1)).trans
          ((f.app _ p.1).natural g (OrderHom.id,p.2))⟩,
      fun f => se fun n p => congrArg (fun x => f.app n (x,p.2)) (A.map_id p.1),
      fun f => se fun n a => se fun m p =>
        congrArg (fun z => simpMapEval z m OrderHom.id p.2) (f.natural p.1 a)⟩⟩
  case cells =>
    intro K L
    refine ⟨⟨⟨fun f => ⟨fun n x => f.app n (OrderHom.const _ 0,x), fun g x => f.natural g (OrderHom.const _ 0,x)⟩,
      fun g => ⟨fun n p => g.app n p.2, fun h x => g.natural h x.2⟩, fun f => se fun n p => ?_, fun g => rfl⟩⟩,
      fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
    exact congrArg (fun a => f.app n (a,p.2)) (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))
  case moore =>
    intro Z
    refine ⟨fun a b c => me (add_assoc _ _ _) fun t => ?_, fun a => me (zero_add _) fun t => ?_,
      fun a => me (add_zero _) fun t => ite_eq_left_iff.2 fun h => (a.stop _ (le_of_not_ge h)).symm,
      ?_, ⟨⟨normLoop Z,inc Z,⟨⟨deform Z,fun m => ?_,fun m => ?_⟩⟩,?_⟩⟩⟩
    · simp only [mooreMul, ContinuousMap.coe_mk, tsub_tsub, tsub_le_iff_left]
      by_cases h : t ≤ a.len
      · simp [h, h.trans le_self_add]
      · simp [h]
    · simp +contextual [mooreMul, mooreOne, a.source]
    · have la : Continuous fun p : (MooreLoop Z × MooreLoop Z) × ℝ≥0 => p.1.1.len := cl.comp continuous_fst.fst
      exact cm ((cl.comp continuous_fst).add (cl.comp continuous_snd))
        (Continuous.if_le ((cpM.comp continuous_fst.fst).eval continuous_snd)
          ((cpM.comp continuous_fst.snd).eval (continuous_snd.sub la)) continuous_snd la
          fun p (h : p.2 = p.1.1.len) => by rw [h, tsub_self, p.1.2.source, p.1.1.stop _ le_rfl])
    · have e : speed (0,m) = max 1 m.len := by simp [speed]
      refine me ?_ fun t => ?_
      · change max (1 - toNNReal 0) (m.len / speed (0,m)) = 1
        rw [toNNReal_zero, tsub_zero, max_eq_left (div_le_one_of_le₀ (e ▸ le_max_right _ _) zero_le)]
      change m.path (t * speed (0,m)) = (normLoop Z m).extend t
      rw [e]
      obtain ht | ht := le_total t 1
      · rw [Path.extend_apply _ (show (t:ℝ) ∈ I from ⟨t.2,ht⟩)]
        rfl
      · rw [Path.extend_of_one_le _ (show (1:ℝ) ≤ t from ht)]
        exact m.stop _ ((le_max_right _ _).trans (le_mul_of_one_le_left zero_le ht))
    · have e : speed (1,m) = 1 := by simp [speed]
      refine me ?_ fun t => ?_
      · change max (1 - toNNReal 1) (m.len / speed (1,m)) = _
        simp [e]
      change m.path (t * speed (1,m)) = _
      rw [e,mul_one]
      rfl
    · have ri : (normLoop Z).comp (inc Z) = .id _ := by
        ext p t
        simp [normLoop, inc]
      rw [ri]

end
