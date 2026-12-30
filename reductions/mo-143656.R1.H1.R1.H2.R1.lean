import OMAReductions.R_mo_143656_R1_H1_R1
open scoped BigOperators
open Finset
namespace OMA.R_mo_143656_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (k : ℕ) (L : Fin 3 → Fin (4 * k) → Fin k),
    (∀ i a, Nat.card {v // L i v = a} = 4) → Function.Injective (fun v i => L i v) →
    ∀ T : Finset (Fin (4 * k)),
      let E := fun x y => ∃ i, L i x = L i y
      let N := fun v => T.filter (fun w => w ≠ v ∧ E v w)
      let P := fun v (c : Fin (4 * k) → Fin 6) =>
        ((T.erase v : Finset _) : Set _).Pairwise (fun x y => E x y → c x ≠ c y)
      let r := fun v (c : Fin (4*k) → Fin 6) a => ((N v).filter (fun w => c w = a)).card
      let S := fun v c => (Finset.univ : Finset (Fin 6)).filter (fun a => r v c a = 1)
      let adv := fun v w (c : Fin (4*k) → Fin 6) x => if x = v then c w else c x
      T.Nonempty →
      (¬ ∃ Q ⊆ T, Q.card = 6 ∧ (Q : Set _).Pairwise E) →
      (∀ v ∈ T, ∃ c, P v c) →
      (∀ v ∈ T, (N v).card = 9) →
      (∀ v ∈ T, ∀ c, P v c → ∀ a, r v c a = 1 ∨ r v c a = 2) →
      (∃ v ∈ T, ∃ c, P v c ∧ ∃ w ∈ N v,
        c w ∈ S v c ∧ P w (adv v w c) ∧ c w ∈ S w (adv v w c) ∧
          ((S v c) \ (S w (adv v w c))).card = 1) → False

def H2 : Prop :=
  ∀ (k : ℕ) (L : Fin 3 → Fin (4 * k) → Fin k),
    (∀ i a, Nat.card {v // L i v = a} = 4) → Function.Injective (fun v i => L i v) →
    ∀ T : Finset (Fin (4 * k)),
      let E := fun x y => ∃ i, L i x = L i y
      let N := fun v => T.filter (fun w => w ≠ v ∧ E v w)
      let P := fun v (c : Fin (4 * k) → Fin 6) =>
        ((T.erase v : Finset _) : Set _).Pairwise (fun x y => E x y → c x ≠ c y)
      let r := fun v (c : Fin (4*k) → Fin 6) a => ((N v).filter (fun w => c w = a)).card
      let S := fun v c => (Finset.univ : Finset (Fin 6)).filter (fun a => r v c a = 1)
      let adv := fun v w (c : Fin (4*k) → Fin 6) x => if x = v then c w else c x
      T.Nonempty →
      (¬ ∃ Q ⊆ T, Q.card = 6 ∧ (Q : Set _).Pairwise E) →
      (∀ v ∈ T, ∃ c, P v c) →
      (∀ v ∈ T, (N v).card = 9) →
      (∀ v ∈ T, ∀ c, P v c → ∀ a, r v c a = 1 ∨ r v c a = 2) →
      (∃ v ∈ T, ∃ c, P v c ∧ ∃ w ∈ N v,
        c w ∈ S v c ∧ P w (adv v w c) ∧ c w ∈ S w (adv v w c) ∧
          ((S v c) \ (S w (adv v w c))).card = 2) → False

def H3 : Prop :=
  ∀ (k : ℕ) (L : Fin 3 → Fin (4 * k) → Fin k),
    (∀ i a, Nat.card {v // L i v = a} = 4) → Function.Injective (fun v i => L i v) →
    ∀ T : Finset (Fin (4 * k)),
      let E := fun x y => ∃ i, L i x = L i y
      let N := fun v => T.filter (fun w => w ≠ v ∧ E v w)
      let P := fun v (c : Fin (4 * k) → Fin 6) =>
        ((T.erase v : Finset _) : Set _).Pairwise (fun x y => E x y → c x ≠ c y)
      let r := fun v (c : Fin (4*k) → Fin 6) a => ((N v).filter (fun w => c w = a)).card
      let S := fun v c => (Finset.univ : Finset (Fin 6)).filter (fun a => r v c a = 1)
      let adv := fun v w (c : Fin (4*k) → Fin 6) x => if x = v then c w else c x
      T.Nonempty →
      (¬ ∃ Q ⊆ T, Q.card = 6 ∧ (Q : Set _).Pairwise E) →
      (∀ v ∈ T, ∃ c, P v c) →
      (∀ v ∈ T, (N v).card = 9) →
      (∀ v ∈ T, ∀ c, P v c → ∀ a, r v c a = 1 ∨ r v c a = 2) →
      (∀ v ∈ T, ∀ c, P v c → ∀ w ∈ N v, c w ∈ S v c → S w (adv v w c) = S v c) →
      (∀ v ∈ T, ∀ c, P v c → ∃ R ⊆ T, v ∈ R ∧
        (∀ w ∈ R, (R.filter (fun z => z ≠ w ∧ E w z)).card = 3) ∧
        (∀ x ∈ R, ∀ y ∈ T, y ∉ R → E x y → c y ∉ S v c) ∧
        (∀ w ∈ R, ∃ d, P w d ∧ S w d = S v c ∧
          ∀ z ∈ T, (z = v ∨ c z ∈ S v c) ↔ (z = w ∨ d z ∈ S v c)) ∧
        ¬ ∃ d : Fin (4*k) → Fin 3, (R : Set _).Pairwise (fun x y => E x y → d x ≠ d y)) → False

theorem main : H1 → H2 → H3 → OMA.R_mo_143656_R1_H1_R1.H2 := by
  intro h1 h2 h3 k L hreg hinj T
  dsimp only
  intro hne hK hp hd
  classical
  let E : Fin (4*k) → Fin (4*k) → Prop := fun x y => ∃ i, L i x=L i y
  let N := fun v => T.filter (fun w => w≠v ∧ E v w)
  let P := fun v (c : Fin (4*k) → Fin 6) =>
    ((T.erase v : Finset _) : Set _).Pairwise (fun x y => E x y → c x≠c y)
  let r := fun v (c : Fin (4*k) → Fin 6) a => ((N v).filter (fun w=>c w=a)).card
  let S := fun v c => (univ : Finset (Fin 6)).filter (fun a=>r v c a=1)
  let adv := fun v w (c : Fin (4*k)→Fin 6) x => if x=v then c w else c x
  by_contra ng
  have rigid : ∀ v∈T,∀ c, P v c → ∀ a, r v c a=1 ∨ r v c a=2 := by
    intro v hv c hc a
    by_contra hn
    exact ng ⟨v,hv,c,hc,a,fun h => hn (Or.inl h),fun h => hn (Or.inr h)⟩
  have sym : ∀ x y, E x y → E y x := by intro x y he; obtain ⟨i,hi⟩:=he; exact ⟨i,hi.symm⟩
  have singleton_count_card : ∀ v∈T, ∀ c, P v c → (S v c).card=3 := by
    intro v hv c hc
    have hsum : (∑ a : Fin 6, r v c a)=9 := by
      have H : (N v).card=∑ a : Fin 6, ((N v).filter (fun w=>c w=a)).card :=
        Finset.card_eq_sum_card_fiberwise (fun w _=>mem_univ (c w))
      exact H.symm.trans (hd v hv)
    have hloc : ∀ a : Fin 6, r v c a+(if r v c a=1 then (1:Nat) else 0)=2 := by
      intro a; rcases rigid v hv c hc a with ha|ha <;> simp [ha]
    have hs : (∑ a : Fin 6, (r v c a+(if r v c a=1 then (1:Nat) else 0)))=12 := by
      simp_rw [hloc]
      decide
    rw [Finset.sum_add_distrib,hsum,Finset.sum_boole] at hs
    change 9+(S v c).card=12 at hs
    omega
  have neighbor_unique : ∀ v w c, w∈N v → c w∈S v c → ∀ z∈N v, c z=c w → z=w := by
    intro v w c hw hs
    have h : r v c (c w)=1 := (mem_filter.mp hs).2
    obtain ⟨u,hu⟩:=Finset.card_eq_one.mp h
    intro z hz hcz
    have hzm : z∈(N v).filter (fun x=>c x=c w) := mem_filter.mpr ⟨hz,hcz⟩
    have hwm : w∈(N v).filter (fun x=>c x=c w) := mem_filter.mpr ⟨hw,rfl⟩
    change (N v).filter (fun x=>c x=c w)={u} at hu
    rw [hu] at hzm hwm
    exact (mem_singleton.mp hzm).trans (mem_singleton.mp hwm).symm
  have proper_advance : ∀ v w c, P v c → w∈N v → c w∈S v c → P w (adv v w c) := by
    intro v w c hpr hw hs x hx y hy hxy e
    change x∈T.erase w at hx
    change y∈T.erase w at hy
    obtain ⟨xw,tx⟩:=mem_erase.mp hx
    obtain ⟨yw,ty⟩:=mem_erase.mp hy
    have uniq:=neighbor_unique v w c hw hs
    by_cases xv : x=v
    · subst x
      have yv : y≠v:=Ne.symm hxy
      simp only [adv,if_neg yv,if_pos rfl]
      intro he; exact yw (uniq y (mem_filter.mpr ⟨ty,yv,e⟩) he.symm)
    · by_cases yv : y=v
      · subst y
        simp only [adv,if_neg xv,if_pos rfl]
        intro he; exact xw (uniq x (mem_filter.mpr ⟨tx,xv,sym x v e⟩) he)
      · simp only [adv,if_neg xv,if_neg yv]
        exact hpr (mem_erase.mpr ⟨xv,tx⟩) (mem_erase.mpr ⟨yv,ty⟩) hxy e
  have retained : ∀ v∈T, ∀ w∈N v, ∀ c, P v c → c w∈S w (adv v w c) := by
    intro v hv w hw c hc
    obtain ⟨tw,wv,ew⟩:=mem_filter.mp hw
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change ((N w).filter (fun z=>adv v w c z=c w)).card=1
    apply card_eq_one.mpr
    refine ⟨v,?_⟩
    ext z
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hz,hzcol⟩
      by_contra zv
      obtain ⟨tz,zw,ez⟩:=mem_filter.mp hz
      have he : c z=c w := by simpa [adv,zv] using hzcol
      exact hc (mem_erase.mpr ⟨zv,tz⟩) (mem_erase.mpr ⟨wv,tw⟩) zw (sym w z ez) he
    · intro hz; subst z; exact ⟨mem_filter.mpr ⟨hv,Ne.symm wv,sym v w ew⟩,by simp [adv]⟩
  have ns : ∀ v∈T,∀ c,P v c→∀ w∈N v,c w∈S v c→ S w (adv v w c)=S v c := by
    intro v hv c hc w hw hs
    by_contra hdiff
    have tw : w∈T := (mem_filter.mp hw).1
    have pr:=proper_advance v w c hc hw hs
    have ha:=retained v hv w hw c hc
    have hcard:=singleton_count_card v hv c hc
    have hcard':=singleton_count_card w tw (adv v w c) pr
    have hle : ((S v c)\(S w (adv v w c))).card≤2 := by
      have sub : (S v c)\(S w (adv v w c)) ⊆ (S v c).erase (c w) := by
        intro a h; obtain ⟨ha',hn⟩:=mem_sdiff.mp h
        exact mem_erase.mpr ⟨fun eq=>hn (eq.symm ▸ ha),ha'⟩
      calc
        _ ≤ ((S v c).erase (c w)).card := card_le_card sub
        _ = 2 := by rw [card_erase_of_mem hs,hcard]
    have hpos : 0<((S v c)\(S w (adv v w c))).card := by
      by_contra h
      have hempty : (S v c)\(S w (adv v w c))=∅ := card_eq_zero.mp (by omega)
      have sub : S v c ⊆ S w (adv v w c) := by
        intro a ha'
        by_contra hn
        have hm : a∈(S v c)\(S w (adv v w c)) := mem_sdiff.mpr ⟨ha',hn⟩
        rw [hempty] at hm; exact notMem_empty a hm
      exact hdiff ((eq_of_subset_of_card_le sub (by omega)).symm)
    have hd' : ((S v c)\(S w (adv v w c))).card=1 ∨ ((S v c)\(S w (adv v w c))).card=2 := by omega
    rcases hd' with he|he
    · exact h1 k L hreg hinj T hne hK hp hd rigid ⟨v,hv,c,hc,w,hw,hs,pr,ha,he⟩
    · exact h2 k L hreg hinj T hne hK hp hd rigid ⟨v,hv,c,hc,w,hw,hs,pr,ha,he⟩
  apply h3 k L hreg hinj T hne hK hp hd rigid ns
  intro v0 t0 c0 p0
  let A:=S v0 c0
  have hA : A.card=3 := singleton_count_card v0 t0 c0 p0
  let H:=T.filter (fun z=>z=v0 ∨ c0 z∈A)
  have hm0 : ∀ z∈T,z∈H ↔ z=v0 ∨ c0 z∈A:=by intro z hz; simp [H,hz]
  let Reach : Fin (4*k)→Prop := fun v=> ∃ c : Fin (4*k)→Fin 6, P v c ∧ S v c=A ∧
    ∀ z∈T,z∈H ↔ z=v ∨ c z∈A
  let R:=T.filter Reach
  have subRT : R⊆T := filter_subset _ _
  have init : v0∈R := mem_filter.mpr ⟨t0,c0,p0,rfl,hm0⟩
  have subRH : R⊆H := by
    intro v rv
    obtain ⟨tv,c,hpc,hs,hm⟩:=mem_filter.mp rv
    exact (hm v tv).2 (Or.inl rfl)
  have closure : ∀ v∈R,∀ w∈H,w≠v→E v w→w∈R := by
    intro v rv w hw wv ew
    obtain ⟨tv,c,hpc,hs,hm⟩:=mem_filter.mp rv
    have tw : w∈T := (mem_filter.mp hw).1
    have sw : c w∈A := ((hm w tw).1 hw).resolve_left wv
    have sw' : c w∈S v c := hs ▸ sw
    have nw : w∈N v := mem_filter.mpr ⟨tw,wv,ew⟩
    have same := ns v tv c hpc w nw sw'
    refine mem_filter.mpr ⟨tw,adv v w c,proper_advance v w c hpc nw sw',same.trans hs,?_⟩
    intro z hz
    by_cases zv : z=v
    · subst z
      have hvw : v≠w := Ne.symm wv
      simpa [adv,hvw,sw] using (hm v tv)
    · by_cases zw : z=w
      · subst z; simp [adv,zv,hw]
      · simpa [adv,zv,zw] using hm z hz
  have deg : ∀ v∈R,(R.filter (fun z=>z≠v∧E v z)).card=3 := by
    intro v rv
    obtain ⟨tv,c,hpc,hs,hm⟩:=mem_filter.mp rv
    let NR := R.filter (fun z=>z≠v∧E v z)
    have heq : NR=(N v).filter (fun w=>c w∈A) := by
      ext w
      simp only [NR,N,mem_filter]
      constructor
      · rintro ⟨wr,wv,ew⟩
        exact ⟨⟨subRT wr,wv,ew⟩,((hm w (subRT wr)).1 (subRH wr)).resolve_left wv⟩
      · rintro ⟨⟨wt,wv,ew⟩,ws⟩
        exact ⟨closure v rv w ((hm w wt).2 (Or.inr ws)) wv ew,wv,ew⟩
    have maps : ∀ w∈NR,c w∈A := by intro w hw; rw [heq] at hw; exact (mem_filter.mp hw).2
    have hfib : ∀ a∈A, (NR.filter (fun w=>c w=a)).card=1 := by
      intro a ha
      have hf : NR.filter (fun w=>c w=a)=(N v).filter (fun w=>c w=a) := by
        rw [heq]
        ext w
        simp only [mem_filter]
        constructor
        · rintro ⟨⟨hw,hs'⟩,hca⟩; exact ⟨hw,hca⟩
        · rintro ⟨hw,hca⟩; exact ⟨⟨hw,hca.symm ▸ ha⟩,hca⟩
      rw [hf]
      have ha' : a∈S v c := hs ▸ ha
      exact (mem_filter.mp ha').2
    calc
      NR.card = ∑ a∈A, (NR.filter (fun w=>c w=a)).card := card_eq_sum_card_fiberwise maps
      _ = ∑ _a∈A,(1:Nat) := sum_congr rfl hfib
      _ = 3 := by simp [hA]
  refine ⟨R,subRT,init,deg,?_,?_,?_⟩
  · intro x xr y ty yr e hys
    have xy : x≠y := by intro eq; subst y; exact yr xr
    exact yr (closure x xr y ((hm0 y ty).2 (Or.inr hys)) (Ne.symm xy) e)
  · intro w hw
    obtain ⟨tw,c,hpc,hs,hm⟩:=mem_filter.mp hw
    refine ⟨c,hpc,hs,?_⟩
    intro z tz
    exact (hm0 z tz).symm.trans (hm z tz)
  · rintro ⟨d,pd⟩
    let e : Fin 3 ≃ {a // a∈A} := Fintype.equivOfCardEq (by simpa using hA.symm)
    let col : Fin (4*k)→Fin 6 := fun x=>if x∈R then (e (d x)).val else c0 x
    have hc : (T : Set _).Pairwise (fun x y => E x y → col x≠col y) := by
      intro x tx y ty xy exy
      change x∈T at tx
      change y∈T at ty
      by_cases xr : x∈R
      · by_cases yr : y∈R
        · simp only [col,if_pos xr,if_pos yr]
          intro eq
          exact pd xr yr xy exy (e.injective (Subtype.ext eq))
        · have yh : y∉H := by intro yh; exact yr (closure x xr y yh (Ne.symm xy) exy)
          have yn : c0 y∉A := by intro h; exact yh ((hm0 y ty).2 (Or.inr h))
          simp only [col,if_pos xr,if_neg yr]
          intro eq; exact yn (eq ▸ (e (d x)).property)
      · by_cases yr : y∈R
        · have xh : x∉H := by intro xh; exact xr (closure y yr x xh xy (sym x y exy))
          have xn : c0 x∉A := by intro h; exact xh ((hm0 x tx).2 (Or.inr h))
          simp only [col,if_neg xr,if_pos yr]
          intro eq; exact xn (eq.symm ▸ (e (d y)).property)
        · have xv : x≠v0 := by intro h; subst x; exact xr init
          have yv : y≠v0 := by intro h; subst y; exact yr init
          simp only [col,if_neg xr,if_neg yr]
          exact p0 (mem_erase.mpr ⟨xv,tx⟩) (mem_erase.mpr ⟨yv,ty⟩) xy exy
    have hcp : P v0 col := by
      intro x hx y hy hxy exy
      exact hc (mem_erase.mp hx).2 (mem_erase.mp hy).2 hxy exy
    have hnone : r v0 col (col v0)=0 := by
      change ((N v0).filter (fun w=>col w=col v0)).card=0
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨nw,eq⟩:=mem_filter.mp hw
      obtain ⟨tw,wv,ew⟩:=mem_filter.mp nw
      exact hc t0 tw (Ne.symm wv) ew eq.symm
    have bad:=rigid v0 t0 col hcp (col v0)
    omega

end OMA.R_mo_143656_R1_H1_R1_H2_R1
