import OMAStatements.S_mo_143455
import Mathlib.SetTheory.Cardinal.Ordinal

open OMA.S_mo_143455

namespace OMA.WadgeAux

def splitReal (x : Baire) : Baire × Baire := (fun k => x (2*k), fun k => x (2*k+1))

lemma splitMeas : Measurable splitReal := by
  exact (measurable_pi_lambda _ (fun _ => measurable_pi_apply _)).prodMk
    (measurable_pi_lambda _ (fun _ => measurable_pi_apply _))

lemma splitOnto : Function.Surjective splitReal := by
  intro ⟨u,v⟩
  refine ⟨fun k => if k % 2 = 0 then u (k / 2) else v (k / 2), Prod.ext (funext ?_) (funext ?_)⟩
  · intro k
    change (if (2*k) % 2 = 0 then u ((2*k)/2) else v ((2*k)/2)) = u k
    have h : (2*k) % 2 = 0 := by omega
    have h' : (2*k)/2 = k := by omega
    simp [h,h']
  · intro k
    change (if (2*k+1) % 2 = 0 then u ((2*k+1)/2) else v ((2*k+1)/2)) = v k
    have h' : (2*k+1)/2 = k := by omega
    simp [h']

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

lemma sc {n : ℕ} {P Q : X → Prop} (h : SigmaLevel n P) (e : ∀ x, P x ↔ Q x) : SigmaLevel n Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ h

lemma sMap {P : Y → Prop} {f : X → Y} (n : ℕ) (h : SigmaLevel n P) (hf : Measurable f) : SigmaLevel n (fun x => P (f x)) := by
  induction n generalizing X Y with
  | zero => exact (show MeasurableSet {x | P x} from h).preimage hf
  | succ n ih =>
    rcases h with ⟨q,hq,he⟩
    exact ⟨fun p => q (f p.1,p.2), ih hq ((hf.comp measurable_fst).prodMk measurable_snd), fun x => he (f x)⟩

lemma pMap {P : Y → Prop} {f : X → Y} {n : ℕ} (h : PiLevel n P) (hf : Measurable f) : PiLevel n (fun x => P (f x)) :=
  sMap n (P := fun y => ¬P y) h hf

lemma sBool (n : ℕ) {P Q : X → Prop} (hP : SigmaLevel n P) (hQ : SigmaLevel n Q) :
    SigmaLevel n (fun x => P x ∧ Q x) ∧ SigmaLevel n (fun x => P x ∨ Q x) := by
  induction n generalizing X with
  | zero => exact ⟨(show MeasurableSet {x | P x} from hP).inter hQ, (show MeasurableSet {x | P x} from hP).union hQ⟩
  | succ n ih =>
    classical
    rcases hP with ⟨p,hp,ep⟩
    rcases hQ with ⟨q,hq,eq⟩
    have hp' := sMap n hp (measurable_fst.prodMk (measurable_fst.comp (splitMeas.comp (measurable_snd : Measurable (Prod.snd : X × Baire → Baire)))))
    have hq' := sMap n hq (measurable_fst.prodMk (measurable_snd.comp (splitMeas.comp (measurable_snd : Measurable (Prod.snd : X × Baire → Baire)))))
    refine ⟨⟨_,(ih hp' hq').2,?_⟩, ⟨_,(ih hp' hq').1,?_⟩⟩
    · intro x
      change (P x ∧ Q x) ↔ ∃ w, ¬(p (x,(splitReal w).1) ∨ q (x,(splitReal w).2))
      rw [ep,eq]
      constructor
      · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
        obtain ⟨w,hw⟩ := splitOnto (u,v)
        exact ⟨w, by simp [hw,hu,hv]⟩
      · rintro ⟨w,hw⟩
        exact ⟨⟨(splitReal w).1, fun h => hw (Or.inl h)⟩,⟨(splitReal w).2, fun h => hw (Or.inr h)⟩⟩
    · intro x
      change (P x ∨ Q x) ↔ ∃ w, ¬(p (x,(splitReal w).1) ∧ q (x,(splitReal w).2))
      rw [ep,eq]
      constructor
      · rintro (⟨u,hu⟩ | ⟨v,hv⟩)
        · obtain ⟨w,hw⟩ := splitOnto (u,fun _ => 0)
          exact ⟨w, by simp [hw,hu]⟩
        · obtain ⟨w,hw⟩ := splitOnto (fun _ => 0,v)
          exact ⟨w, by simp [hw,hv]⟩
      · rintro ⟨w,hw⟩
        rcases not_and_or.mp hw with h | h
        · exact Or.inl ⟨(splitReal w).1,h⟩
        · exact Or.inr ⟨(splitReal w).2,h⟩

lemma sa {n : ℕ} {P Q : X → Prop} (hP : SigmaLevel n P) (hQ : SigmaLevel n Q) : SigmaLevel n (fun x => P x ∧ Q x) := (sBool n hP hQ).1
lemma so {n : ℕ} {P Q : X → Prop} (hP : SigmaLevel n P) (hQ : SigmaLevel n Q) : SigmaLevel n (fun x => P x ∨ Q x) := (sBool n hP hQ).2
lemma pa {n : ℕ} {P Q : X → Prop} (hP : PiLevel n P) (hQ : PiLevel n Q) : PiLevel n (fun x => P x ∧ Q x) := by
  exact sc (so (show SigmaLevel n (fun x => ¬P x) from hP) (show SigmaLevel n (fun x => ¬Q x) from hQ)) (fun _ => not_and_or.symm)
lemma po {n : ℕ} {P Q : X → Prop} (hP : PiLevel n P) (hQ : PiLevel n Q) : PiLevel n (fun x => P x ∨ Q x) := by
  exact sc (sa (show SigmaLevel n (fun x => ¬P x) from hP) (show SigmaLevel n (fun x => ¬Q x) from hQ)) (fun _ => not_or.symm)

lemma sNeg {n : ℕ} {P : X → Prop} (h : SigmaLevel n P) : PiLevel n (fun x => ¬P x) := by
  classical
  exact sc h (fun _ => not_not.symm)

lemma sExPi {n : ℕ} {P : X × Baire → Prop} (h : PiLevel n P) : SigmaLevel (n+1) (fun x => ∃ y, P (x,y)) := by
  classical
  exact ⟨fun p => ¬P p,h,fun _ => by simp⟩

lemma sOfPi {n : ℕ} {P : X → Prop} (h : PiLevel n P) : SigmaLevel (n+1) P :=
  sc (sExPi (pMap h (measurable_fst : Measurable (Prod.fst : X × Baire → X)))) (fun _ => ⟨fun h => h.choose_spec, fun h => ⟨fun _ => 0,h⟩⟩)

lemma sBorel (n : ℕ) {P : X → Prop} (h : MeasurableSet {x | P x}) : SigmaLevel n P := by
  induction n generalizing P with
  | zero => exact h
  | succ n ih => exact sOfPi (show PiLevel n P from ih h.compl)

lemma pBorel (n : ℕ) {P : X → Prop} (h : MeasurableSet {x | P x}) : PiLevel n P := sBorel n h.compl

lemma sStep (n : ℕ) {P : X → Prop} (h : SigmaLevel n P) : SigmaLevel (n+1) P := by
  induction n generalizing X with
  | zero => exact sBorel 1 h
  | succ n ih =>
    obtain ⟨q,hq,e⟩ := h
    exact ⟨q,ih hq,e⟩

lemma sEx (n : ℕ) {P : X × Baire → Prop} (h : SigmaLevel (n+1) P) : SigmaLevel (n+1) (fun x => ∃ y, P (x,y)) := by
  obtain ⟨q,hq,e⟩ := h
  have hm : Measurable (fun p : X × Baire => ((p.1,(splitReal p.2).1),(splitReal p.2).2)) := by
    fun_prop (disch := exact splitMeas)
  refine ⟨_,sMap n hq hm,?_⟩
  intro x
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,hz⟩ := (e (x,y)).mp hy
    obtain ⟨w,hw⟩ := splitOnto (y,z)
    exact ⟨w, by simpa [hw] using hz⟩
  · rintro ⟨w,hw⟩
    exact ⟨(splitReal w).1, (e _).mpr ⟨(splitReal w).2,hw⟩⟩

lemma pAll (n : ℕ) {P : X × Baire → Prop} (h : PiLevel (n+1) P) : PiLevel (n+1) (fun x => ∀ y, P (x,y)) :=
  sc (sEx n (show SigmaLevel (n+1) (fun p => ¬P p) from h)) (fun _ => not_forall.symm)

def good {n : ℕ} (h : CompleteNorm n) (a : Baire) : Prop := h.U (splitReal a).1

def amends (c : ContinuousCodes) (p : Baire × Baire) : Baire × Baire :=
  (c.eval ((splitReal p.1).2,p.2),(splitReal p.1).1)

def readSet {n : ℕ} (h : CompleteNorm n) (c : ContinuousCodes) (a : Baire) (x : Baire) : Prop :=
  h.belowPi (amends c (a,x))

lemma goodPi {n : ℕ} (h : CompleteNorm n) : PiLevel n (good h) :=
  pMap (P := h.U) h.coanalytic (measurable_fst.comp splitMeas)

lemma amendsMeas (c : ContinuousCodes) : Measurable (amends c) := by
  exact (c.measurable_eval.comp ((measurable_snd.comp (splitMeas.comp measurable_fst)).prodMk measurable_snd)).prodMk
    (measurable_fst.comp (splitMeas.comp measurable_fst))

lemma goodRead {n : ℕ} (h : CompleteNorm n) (c : ContinuousCodes) {a : Baire} (ha : good h a) : DeltaLevel n (readSet h c a) := by
  have hm : Measurable (fun x : Baire => amends c (a,x)) := (amendsMeas c).comp (measurable_const.prodMk measurable_id)
  refine ⟨sc (sMap n h.sigma_class hm) (fun x => ?_),pMap (P := h.belowPi) h.pi_class hm⟩
  exact (h.sigma_spec _ ha _).trans (h.pi_spec _ ha _).symm

lemma noGood {n : ℕ} (h : CompleteNorm n) : ∃ a, ¬good h a := by
  have hf : PiLevel n (fun _ : Baire => False) := pBorel n (by simp)
  obtain ⟨f,hf⟩ := h.complete _ hf
  let z : Baire := fun _ => 0
  obtain ⟨a,ha⟩ := splitOnto (f z,z)
  exact ⟨a, by simpa [good,ha] using (fun hu => (hf z).mpr hu : ¬h.U (f z))⟩

lemma cover (n : ℕ) (h : CompleteNorm (n+1)) (c : ContinuousCodes) (A : Baire → Prop) (hA : DeltaLevel (n+1) A) :
    ∃ a, good h a ∧ readSet h c a = A := by
  obtain ⟨f,ef⟩ := h.complete A hA.2
  have hf : Measurable f := f.continuous.measurable
  have hGraph : MeasurableSet {p : Baire × Baire | f p.2 = p.1} := measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst
  let S : Baire → Prop := fun x => ∃ y, A y ∧ f y = x
  have hS : SigmaLevel (n+1) S := sEx n (sa (sMap (n+1) hA.1 measurable_snd) (sBorel (n+1) hGraph))
  obtain ⟨t,ht,htb⟩ := h.bounded S hS (by rintro _ ⟨y,hy,rfl⟩; exact (ef y).mp hy)
  obtain ⟨b,hb⟩ := c.codes f
  obtain ⟨a,ha⟩ := splitOnto (t,b)
  refine ⟨a, by simpa [good,ha] using ht, funext fun x => propext ?_⟩
  simp only [readSet, amends, ha, hb]
  rw [h.pi_spec _ ht]
  exact ⟨fun hh => (ef x).mpr hh.1, fun hh => ⟨(ef x).mp hh,htb _ ⟨x,hh,rfl⟩⟩⟩

set_option maxHeartbeats 2500000 in
lemma gameLevels (n : ℕ) (g : WadgeGames (n+1))
    {V : X → Prop} (hV : PiLevel (n+1) V) {A B : X → Baire → Prop}
    (dA : ∀ x, V x → DeltaLevel (n+1) (A x)) (dB : ∀ x, V x → DeltaLevel (n+1) (B x))
    {ap an bp bn : X × Baire → Prop}
    (hAP : PiLevel (n+1) ap) (hAN : PiLevel (n+1) an)
    (hBP : PiLevel (n+1) bp) (hBN : PiLevel (n+1) bn)
    (e : ∀ x, V x → ∀ y, (ap (x,y) ↔ A x y) ∧ (an (x,y) ↔ ¬A x y) ∧
      (bp (x,y) ↔ B x y) ∧ (bn (x,y) ↔ ¬B x y)) :
    SigmaLevel (n+2) (fun x => V x ∧ WadgeLE (A x) (B x)) ∧
    SigmaLevel (n+2) (fun x => V x ∧ ¬WadgeLE (A x) (B x)) := by
  classical
  let moves := fun p : (X × Baire) × Baire => (p.1.2,p.2)
  have hm : Measurable moves := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have left (u : Plays) : Measurable (fun p : (X × Baire) × Baire => (p.1.1,u.left (moves p))) :=
    (measurable_fst.comp measurable_fst).prodMk (u.measurable_left.comp hm)
  have right (u : Plays) : Measurable (fun p : (X × Baire) × Baire => (p.1.1,u.right (moves p))) :=
    (measurable_fst.comp measurable_fst).prodMk (u.measurable_right.comp hm)
  have legal (u : Plays) : PiLevel (n+1) (fun p => u.legal (moves p)) :=
    pBorel _ (u.measurable_legal.preimage hm)
  have illegal (u : Plays) : PiLevel (n+1) (fun p => ¬u.legal (moves p)) :=
    pBorel _ ((u.measurable_legal.preimage hm).compl)
  constructor
  · have hw := pa (legal g.second) (po (pa (pMap hAP (left g.second)) (pMap hBP (right g.second)))
        (pa (pMap hAN (left g.second)) (pMap hBN (right g.second))))
    refine sc (sa (sOfPi hV) (sExPi (pAll n hw))) (fun x => and_congr_right (fun hx => ?_))
    rw [g.second_spec _ _ (dA x hx) (dB x hx)]
    apply exists_congr
    intro s
    apply forall_congr'
    intro m
    have h₁ := e x hx (g.second.left (s,m))
    have h₂ := e x hx (g.second.right (s,m))
    dsimp [moves]
    unfold Plays.win
    rw [h₁.1,h₁.2.1,h₂.2.2.1,h₂.2.2.2]
    clear h₁ h₂
    tauto
  · have hw := po (illegal g.first) (po (pa (pMap hAP (left g.first)) (pMap hBN (right g.first)))
        (pa (pMap hAN (left g.first)) (pMap hBP (right g.first))))
    refine sc (sa (sOfPi hV) (sExPi (pAll n hw))) (fun x => and_congr_right (fun hx => ?_))
    rw [g.first_spec _ _ (dA x hx) (dB x hx)]
    apply exists_congr
    intro s
    apply forall_congr'
    intro m
    have h₁ := e x hx (g.first.left (s,m))
    have h₂ := e x hx (g.first.right (s,m))
    dsimp [moves]
    unfold Plays.win
    rw [h₁.1,h₁.2.1,h₂.2.2.1,h₂.2.2.2]
    clear h₁ h₂
    tauto

noncomputable def extended {n : ℕ} {α : Ordinal.{0}} (h : CompleteNorm n) (c : ContinuousCodes) (r : WadgeRanking n α) (a : Baire) : Set.Iio (Order.succ α) := by
  classical
  refine if ha : good h a then ⟨(r.rank ⟨readSet h c a,goodRead h c ha⟩).1,?_⟩ else ⟨α,Order.lt_succ α⟩
  exact lt_trans (show (r.rank ⟨readSet h c a,goodRead h c ha⟩).1 < α from (r.rank _).2) (Order.lt_succ α)

lemma extendedOnto (n : ℕ) {α : Ordinal.{0}} (h : CompleteNorm (n+1)) (c : ContinuousCodes) (r : WadgeRanking (n+1) α) :
    Function.Surjective (extended h c r) := by
  classical
  rintro ⟨i,hi⟩
  have hi' : i ≤ α := Order.lt_succ_iff.mp hi
  rcases lt_or_eq_of_le hi' with hil | rfl
  · obtain ⟨A,hA⟩ := r.onto ⟨i,hil⟩
    obtain ⟨a,ha,he⟩ := cover n h c A.1 A.2
    refine ⟨a,Subtype.ext ?_⟩
    have he' : (⟨readSet h c a,goodRead h c ha⟩ : {A // DeltaLevel (n+1) A}) = A := Subtype.ext he
    simp [extended,ha,he',hA]
  · obtain ⟨a,ha⟩ := noGood h
    exact ⟨a, by simp [extended,ha]⟩

lemma extendedCompare {n : ℕ} {α : Ordinal.{0}} (h : CompleteNorm n) (c : ContinuousCodes) (r : WadgeRanking n α) (a b : Baire) :
    extended h c r a ≤ extended h c r b ↔
    ¬good h b ∨ ((good h a ∧ good h b) ∧ WadgeLE (readSet h c a) (readSet h c b)) ∨
      ((good h a ∧ good h b) ∧ WadgeLE (readSet h c a) (fun x => ¬readSet h c b x)) := by
  classical
  by_cases ha : good h a <;> by_cases hb : good h b
  · simp only [extended,dif_pos ha,dif_pos hb,ha,hb,not_true_eq_false,false_or,true_and]
    exact r.compare ⟨_,goodRead h c ha⟩ ⟨_,goodRead h c hb⟩
  · simp only [extended,dif_pos ha,dif_neg hb,hb,not_false_eq_true,true_or,iff_true]
    exact le_of_lt (show (r.rank ⟨readSet h c a,goodRead h c ha⟩).1 < α from (r.rank _).2)
  · simp only [extended,dif_neg ha,dif_pos hb,ha,hb,not_true_eq_false,false_or,false_and,iff_false]
    exact not_le_of_gt (show (r.rank ⟨readSet h c b,goodRead h c hb⟩).1 < α from (r.rank _).2)
  · simp [extended,ha,hb]

set_option maxHeartbeats 2500000 in
lemma extendedDelta (n : ℕ) {α : Ordinal.{0}} (h : CompleteNorm (n+1)) (c : ContinuousCodes)
    (g : WadgeGames (n+1)) (r : WadgeRanking (n+1) α) :
    DeltaLevel (n+2) (fun p : Baire × Baire => extended h c r p.1 ≤ extended h c r p.2) := by
  classical
  let A := fun p : Baire × Baire => readSet h c p.1
  let B := fun p : Baire × Baire => readSet h c p.2
  let V := fun p : Baire × Baire => good h p.1 ∧ good h p.2
  have hA : ∀ p, V p → DeltaLevel (n+1) (A p) := fun _ hp => goodRead h c hp.1
  have hB : ∀ p, V p → DeltaLevel (n+1) (B p) := fun _ hp => goodRead h c hp.2
  have v₁ := pMap (goodPi h) (measurable_fst : Measurable (Prod.fst : Baire × Baire → Baire))
  have v₂ := pMap (goodPi h) (measurable_snd : Measurable (Prod.snd : Baire × Baire → Baire))
  have hV : PiLevel (n+1) V := pa v₁ v₂
  have mA : Measurable (fun p : (Baire × Baire) × Baire => amends c (p.1.1,p.2)) :=
    (amendsMeas c).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have mB : Measurable (fun p : (Baire × Baire) × Baire => amends c (p.1.2,p.2)) :=
    (amendsMeas c).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have ap := pMap h.pi_class mA
  have an := pMap (sNeg h.sigma_class) mA
  have bp := pMap h.pi_class mB
  have bn := pMap (sNeg h.sigma_class) mB
  have negSpec (a : Baire) (ha : good h a) (x : Baire) : ¬h.belowSigma (amends c (a,x)) ↔ ¬readSet h c a x :=
    not_congr ((h.sigma_spec _ ha _).trans (h.pi_spec _ ha _).symm)
  have E := gameLevels n g hV hA hB ap an bp bn (fun p hp x => ⟨Iff.rfl,negSpec p.1 hp.1 x,Iff.rfl,negSpec p.2 hp.2 x⟩)
  have hBc : ∀ p, V p → DeltaLevel (n+1) (fun x => ¬B p x) :=
    fun p hp => ⟨(hB p hp).2,sNeg (hB p hp).1⟩
  have Ec := gameLevels n g hV hA hBc ap an bn bp (fun p hp x =>
    ⟨Iff.rfl,negSpec p.1 hp.1 x,negSpec p.2 hp.2 x,not_not.symm⟩)
  have s₁ := sStep (n+1) (show SigmaLevel (n+1) (fun p : Baire × Baire => ¬good h p.1) from v₁)
  have s₂ := sStep (n+1) (show SigmaLevel (n+1) (fun p : Baire × Baire => ¬good h p.2) from v₂)
  refine ⟨sc (so s₂ (so E.1 Ec.1)) (fun p => (extendedCompare h c r p.1 p.2).symm),?_⟩
  change SigmaLevel (n+2) (fun p : Baire × Baire => ¬(extended h c r p.1 ≤ extended h c r p.2))
  refine sc (so (sa (sOfPi v₂) s₁) (sa E.2 Ec.2)) (fun p => ?_)
  dsimp only [V,A,B]
  rw [extendedCompare]
  tauto

lemma rankBound (n : ℕ) : BddAbove {a : Ordinal.{0} | ∃ f : Baire → Set.Iio a, Function.Surjective f ∧ DeltaLevel n (fun p : Baire × Baire => f p.1 ≤ f p.2)} := by
  refine ⟨(Order.succ (Cardinal.mk Baire)).ord, ?_⟩
  rintro a ⟨f,hf,_⟩
  have hd := Cardinal.mk_le_of_surjective (Ordinal.ToType.mk.surjective.comp hf)
  rw [Cardinal.mk_toType] at hd
  by_contra! hb
  have hh := (Ordinal.card_le_card hb.le).trans hd
  rw [Cardinal.card_ord] at hh
  exact (not_le_of_gt (Order.lt_succ _)) hh

end OMA.WadgeAux

open OMA.WadgeAux

theorem OMA.solution : type_of% @OMA.S_mo_143455.main := by
  intro n hn α h c g r
  cases n with
  | zero => simp at hn
  | succ n =>
    unfold projectiveOrdinal
    exact (Order.lt_succ α).trans_le (le_csSup (rankBound _) ⟨extended h c r,extendedOnto n h c r,extendedDelta n h c g r⟩)
