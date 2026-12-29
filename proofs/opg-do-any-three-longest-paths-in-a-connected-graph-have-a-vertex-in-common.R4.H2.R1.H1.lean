import OMAReductions.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R4_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Three longest paths in a connected graph of order at most ten.

The argument through five vertices (namespace ShortPaths) is from
my #389143. For six vertices the internal edges of each path must
meet both other paths. If there is no common vertex, the middle
four vertices thus alternate between the other two paths. We use
the resulting edges to make a path on seven vertices.

For seven or more vertices on each path, count the three supports.
-/

open SimpleGraph
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common

namespace ShortPaths

variable {V : Type} {G : SimpleGraph V} {p : List V}

private structure Maximal (G : SimpleGraph V) (p : List V) : Prop where
  nd : p.Nodup
  chain : p.IsChain G.Adj
  short : p.length ≤ 5
  bound : ∀ l : List V, l.Nodup → l.IsChain G.Adj → l.length ≤ p.length

private theorem ofLongest {u v : V} {q : G.Walk u v}
    (h : IsLongestPath q) (l : q.length ≤ 4) : Maximal G q.support := by
  refine ⟨h.1.support_nodup, q.isChain_adj_support, by rw [q.length_support]; omega, ?_⟩
  intro s nd ch
  by_cases hn : s = []
  · simp [hn]
  have hb := h.2 _ _ (Walk.ofSupport s hn ch) (by
    rw [Walk.isPath_def, Walk.support_ofSupport]
    exact nd)
  have ht := (Walk.ofSupport s hn ch).length_support
  rw [Walk.support_ofSupport] at ht
  rw [q.length_support]
  omega

private theorem Maximal.forbid (h : Maximal G p)
    (s : List V) (gt : p.length < s.length) (nd : s.Nodup) (ch : s.IsChain G.Adj) :
    False := (h.bound s nd ch).not_gt gt

private def Contact (G : SimpleGraph V) (p : List V) (x : V) : Prop :=
  (∀ u ∈ p, ∀ v ∈ p, G.Adj x u → G.Adj x v → u ≠ v →
    p.length = 5 ∧ ∀ w ∈ p, G.Adj x w → w = u ∨ w = v) ∧
  (∀ y, y ∉ p → G.Adj x y → ∀ u ∈ p, G.Adj x u →
    p.length = 5 ∧ p[2]? = some u ∧ ∀ z, z ∉ p → G.Adj y z → z = x) ∧
  (∀ u ∈ p, G.Adj x u → 3 ≤ p.length)

private theorem contact1 {a x : V} (h : Maximal G [a])
    (hx : x ∉ [a]) : Contact G [a] x := by
  have nd := h.nd
  have ch := h.chain
  simp at hx nd ch
  have noa : ¬G.Adj x a := by
    intro had
    apply h.forbid [x, a] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, List.length_cons, List.length_nil]
    grind
  · intro y hy hxy u hu hxu
    simp at hy hu
    grind
  · simp only [List.mem_cons, List.not_mem_nil, List.length_cons, List.length_nil]
    grind

private theorem contact2 {a b x : V} (h : Maximal G [a, b])
    (hx : x ∉ [a, b]) : Contact G [a, b] x := by
  have nd := h.nd
  have ch := h.chain
  simp at hx nd ch
  have noa : ¬G.Adj x a := by
    intro had
    apply h.forbid [x, a, b] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  have nob : ¬G.Adj x b := by
    intro had
    apply h.forbid [a, b, x] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, List.length_cons, List.length_nil]
    grind
  · intro y hy hxy u hu hxu
    simp at hy hu
    grind
  · simp only [List.mem_cons, List.not_mem_nil, List.length_cons, List.length_nil]
    grind

private theorem contact3 {a b c x : V} (h : Maximal G [a, b, c])
    (hx : x ∉ [a, b, c]) : Contact G [a, b, c] x := by
  have nd := h.nd
  have ch := h.chain
  simp at hx nd ch
  have noa : ¬G.Adj x a := by
    intro had
    apply h.forbid [x, a, b, c] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  have noc : ¬G.Adj x c := by
    intro had
    apply h.forbid [a, b, c, x] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, List.length_cons, List.length_nil]
    grind
  · intro y hy hxy u hu hxu
    simp at hy hu
    have yx := hxy.ne
    have outb : ¬G.Adj x b := by
      intro had
      apply h.forbid [y, x, b, c] (by simp)
      · simp; grind
      · simp; grind [SimpleGraph.adj_comm]
    grind
  · simp only [List.mem_cons, List.not_mem_nil, List.length_cons, List.length_nil]
    grind

private theorem contact4 {a b c d x : V} (h : Maximal G [a, b, c, d])
    (hx : x ∉ [a, b, c, d]) : Contact G [a, b, c, d] x := by
  have nd := h.nd
  have ch := h.chain
  simp at hx nd ch
  have noa : ¬G.Adj x a := by
    intro had
    apply h.forbid [x, a, b, c, d] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  have nod : ¬G.Adj x d := by
    intro had
    apply h.forbid [a, b, c, d, x] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  have skipb : ¬(G.Adj x b ∧ G.Adj x c) := by
    intro had
    apply h.forbid [a, b, x, c, d] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, List.length_cons, List.length_nil]
    grind
  · intro y hy hxy u hu hxu
    simp at hy hu
    have yx := hxy.ne
    have outb : ¬G.Adj x b := by
      intro had
      apply h.forbid [y, x, b, c, d] (by simp)
      · simp; grind
      · simp; grind [SimpleGraph.adj_comm]
    have outc : ¬G.Adj x c := by
      intro had
      apply h.forbid [a, b, c, x, y] (by simp)
      · simp; grind
      · simp; grind [SimpleGraph.adj_comm]
    grind
  · simp only [List.mem_cons, List.not_mem_nil, List.length_cons, List.length_nil]
    grind

private theorem contact5 {a b c d e x : V} (h : Maximal G [a, b, c, d, e])
    (hx : x ∉ [a, b, c, d, e]) : Contact G [a, b, c, d, e] x := by
  have nd := h.nd
  have ch := h.chain
  simp at hx nd ch
  have noa : ¬G.Adj x a := by
    intro had
    apply h.forbid [x, a, b, c, d, e] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  have noe : ¬G.Adj x e := by
    intro had
    apply h.forbid [a, b, c, d, e, x] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  have skipb : ¬(G.Adj x b ∧ G.Adj x c) := by
    intro had
    apply h.forbid [a, b, x, c, d, e] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  have skipc : ¬(G.Adj x c ∧ G.Adj x d) := by
    intro had
    apply h.forbid [a, b, c, x, d, e] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, List.length_cons, List.length_nil]
    grind
  · intro y hy hxy u hu hxu
    simp at hy hu
    have yx := hxy.ne
    have outb : ¬G.Adj x b := by
      intro had
      apply h.forbid [y, x, b, c, d, e] (by simp)
      · simp; grind
      · simp; grind [SimpleGraph.adj_comm]
    have outd : ¬G.Adj x d := by
      intro had
      apply h.forbid [a, b, c, d, x, y] (by simp)
      · simp; grind
      · simp; grind [SimpleGraph.adj_comm]
    have eq : u = c := by grind
    refine ⟨by simp, by simp [eq], ?_⟩
    intro z hz hyz
    by_contra hzx
    have zy := hyz.ne
    simp at hz
    apply h.forbid [z, y, x, c, d, e] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  · simp only [List.mem_cons, List.not_mem_nil, List.length_cons, List.length_nil]
    grind

private theorem contact (h : Maximal G p) {x : V} (hx : x ∉ p) : Contact G p x := by
  have le := h.short
  match p with
  | [] => simp [Contact]
  | [_] => exact contact1 h hx
  | [_,_] => exact contact2 h hx
  | [_,_,_] => exact contact3 h hx
  | [_,_,_,_] => exact contact4 h hx
  | [_,_,_,_,_] => exact contact5 h hx
  | _::_::_::_::_::_::_ => simp at le; omega

private def Near (G : SimpleGraph V) (p : List V) (x : V) : Prop :=
  ∃ u ∈ p, G.Adj x u

private theorem access (h : Maximal G p) (conn : G.Connected) (ne : p ≠ []) (x : V) :
    x ∈ p ∨ Near G p x ∨ ∃ y ∉ p, Near G p y ∧ G.Adj x y := by
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil p ne
  obtain ⟨walk⟩ := conn x t
  induction walk with
  | nil => exact .inl ht
  | @cons x y _ e _ ih =>
    by_cases hx : x ∈ p
    · exact .inl hx
    right
    rcases ih ht with hy | hy | ⟨w,hw,⟨u,hu,hwu⟩,hyw⟩
    · exact .inl ⟨y,hy,e⟩
    · by_cases hm : y ∈ p
      · exact .inl ⟨y,hm,e⟩
      exact .inr ⟨y,hm,hy,e⟩
    · by_cases hm : y ∈ p
      · exact .inl ⟨y,hm,e⟩
      have eq := ((contact h hw).2.1 y hm hyw.symm u hu hwu).2.2 x hx e.symm
      exact .inl ⟨u,hu,eq.symm ▸ hwu⟩

private theorem attached (h : Maximal G p) (conn : G.Connected) (ne : p ≠ [])
    {x y : V} (hx : x ∉ p) (hy : y ∉ p) (e : G.Adj x y) :
    Near G p x ∨ Near G p y := by
  rcases access h conn ne x with hm | hn | ⟨w,hw,⟨u,hu,hwu⟩,hxw⟩
  · contradiction
  · exact .inl hn
  · have eq := ((contact h hw).2.1 x hx hxw.symm u hu hwu).2.2 y hy e
    exact .inr ⟨u,hu,eq.symm ▸ hwu⟩

private theorem nextTo (h : Maximal G p)
    {x y u z : V} (hx : x ∉ p) (hy : y ∉ p) (e : G.Adj x y)
    (hu : u ∈ p) (hxu : G.Adj x u) (hyz : G.Adj y z) (hz : z ≠ x) :
    z = u := by
  obtain ⟨_,mid,tail⟩ := (contact h hx).2.1 y hy e u hu hxu
  have hm : z ∈ p := by by_contra hn; exact hz (tail z hn hyz)
  have eq := ((contact h hy).2.1 x hx e.symm z hm hyz).2.1
  exact Option.some.inj (eq.symm.trans mid)

-- Every longest path meets the middle edge of a four-vertex path.
private theorem cover (h : Maximal G p) (conn : G.Connected) (ne : p ≠ [])
    {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (ac : a ≠ c) (bd : b ≠ d) (ad : a ≠ d) : b ∈ p ∨ c ∈ p := by
  by_contra! hmiss
  obtain ⟨hb,hc⟩ := hmiss
  apply ad
  rcases attached h conn ne hb hc bc with ⟨u,hu,e⟩ | ⟨u,hu,e⟩
  · have eq := nextTo h hb hc bc hu e cd bd.symm
    subst u
    exact nextTo h hc hb bc.symm hu cd ab.symm ac
  · have eq := nextTo h hc hb bc.symm hu e ab.symm ac
    subst u
    exact (nextTo h hb hc bc hu ab.symm cd bd.symm).symm

private theorem shortTouch (h : Maximal G p) (conn : G.Connected) (ne : p ≠ [])
    (lt : p.length < 5) {x y : V} (hx : x ∉ p) (e : G.Adj x y) : y ∈ p := by
  by_contra hy
  rcases attached h conn ne hx hy e with ⟨u,hu,ex⟩ | ⟨u,hu,ey⟩
  · exact lt.ne ((contact h hx).2.1 y hy e u hu ex).1
  · exact lt.ne ((contact h hy).2.1 x hx e.symm u hu ey).1

private theorem shortCenter (h : Maximal G p) (conn : G.Connected) (ne : p ≠ [])
    (lt : p.length < 5) {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (ac : a ≠ c) :
    b ∈ p := by
  by_contra hb
  have ha := shortTouch h conn ne lt hb ab.symm
  have hc := shortTouch h conn ne lt hb bc
  exact lt.ne ((contact h hb).1 a ha c hc ab.symm bc ac).1

private theorem tiny (h : Maximal G p) (conn : G.Connected) (ne : p ≠ [])
    (lt : p.length < 3) (x : V) : x ∈ p := by
  by_contra hx
  have no : ∀ y, ¬G.Adj x y := by
    intro y e
    exact lt.not_ge ((contact h hx).2.2 y (shortTouch h conn ne (by omega) hx e) e)
  rcases access h conn ne x with hm | ⟨y,_,e⟩ | ⟨y,_,_,e⟩
  · contradiction
  · exact no y e
  · exact no y e

private theorem neighbour {x : V} (ch : p.IsChain G.Adj) (hx : x ∈ p)
    (len : 2 ≤ p.length) : Near G p x := by
  induction p with
  | nil => contradiction
  | cons a l ih =>
    obtain _ | ⟨b,t⟩ := l
    · simp at len
    have ab := ch.rel
    rcases List.mem_cons.mp hx with rfl | hm
    · exact ⟨b,by simp,ab⟩
    rcases List.mem_cons.mp hm with rfl | ht
    · exact ⟨a,by simp,ab.symm⟩
    have ht' := List.length_pos_of_mem ht
    obtain ⟨y, hy, e⟩ := ih ch.of_cons hm (by simp; omega)
    exact ⟨y, List.mem_cons_of_mem a hy, e⟩

private theorem fiveCase {a b c d e : V} {q r : List V} (conn : G.Connected)
    (hp : Maximal G [a,b,c,d,e]) (hq : Maximal G q) (hr : Maximal G r)
    (lq : q.length = 5) (lr : r.length = 5) (hc : c ∉ q) :
    ∃ x ∈ [a,b,c,d,e], x ∈ q ∧ x ∈ r := by
  have nq : q ≠ [] := by rintro rfl; simp at lq
  have nr : r ≠ [] := by rintro rfl; simp at lr
  have nd := hp.nd
  have ch := hp.chain
  simp at nd ch
  obtain ⟨ab,bc,cd,de⟩ := ch
  have hb := (cover hq conn nq ab bc cd (by grind) (by grind) (by grind)).resolve_right hc
  have hd := (cover hq conn nq bc cd de (by grind) (by grind) (by grind)).resolve_left hc
  have bd : b ≠ d := by grind
  have only (z : V) (hz : G.Adj c z) : z = b ∨ z = d := by
    by_cases h : z ∈ q
    · exact ((contact hq hc).1 b hb d hd bc.symm cd bd).2 z h hz
    have mid := (contact hq hc).2.1 z h hz
    exact (bd (Option.some.inj ((mid b hb bc.symm).2.1.symm.trans (mid d hd cd).2.1))).elim
  have alt : b ∈ r ∨ d ∈ r := by
    rcases cover hr conn nr ab bc cd (by grind) (by grind) (by grind) with h | h
    · exact .inl h
    obtain ⟨z,hz,ez⟩ := neighbour hr.chain h (by omega)
    rcases only z ez with rfl | rfl
    · exact .inl hz
    · exact .inr hz
  rcases alt with h | h
  · exact ⟨b,by simp,hb,h⟩
  · exact ⟨d,by simp,hd,h⟩

private theorem common {q r : List V} (conn : G.Connected)
    (hp : Maximal G p) (hq : Maximal G q) (hr : Maximal G r)
    (ne : p ≠ []) (lq : q.length = p.length) (lr : r.length = p.length) :
    ∃ x ∈ p, x ∈ q ∧ x ∈ r := by
  have nq : q ≠ [] := by rintro rfl; have := List.length_pos_iff.mpr ne; simp at *; omega
  have nr : r ≠ [] := by rintro rfl; have := List.length_pos_iff.mpr ne; simp at *; omega
  have le := hp.short
  have nd := hp.nd
  have ch := hp.chain
  match p with
  | [] => contradiction
  | [a] | [a,_] =>
    simp at lq lr
    exact ⟨a, by simp, tiny hq conn nq (by omega) a, tiny hr conn nr (by omega) a⟩
  | [a,b,c] | [a,b,c,_] =>
    simp at lq lr nd ch
    have ab : G.Adj a b := by grind
    have bc : G.Adj b c := by grind
    have ac : a ≠ c := by grind
    exact ⟨b, by simp, shortCenter hq conn nq (by omega) ab bc ac,
      shortCenter hr conn nr (by omega) ab bc ac⟩
  | [a,b,c,d,e] =>
    by_cases hc : c ∈ q
    · by_cases hc' : c ∈ r
      · exact ⟨c,by simp,hc,hc'⟩
      obtain ⟨x,hx,hxr,hxq⟩ := fiveCase conn hp hr hq lr lq hc'
      exact ⟨x,hx,hxq,hxr⟩
    · exact fiveCase conn hp hq hr lq lr hc
  | _::_::_::_::_::_::_ => simp at le; omega

end ShortPaths

namespace SixPaths

variable {V : Type} {G : SimpleGraph V} {p : List V}

private structure Maximal (G : SimpleGraph V) (p : List V) : Prop where
  nd : p.Nodup
  chain : p.IsChain G.Adj
  size : p.length = 6
  bound : ∀ l : List V, l.Nodup → l.IsChain G.Adj → l.length ≤ p.length

private theorem ofLongest {u v : V} {q : G.Walk u v}
    (h : IsLongestPath q) (l : q.length = 5) : Maximal G q.support := by
  refine ⟨h.1.support_nodup, q.isChain_adj_support, by rw [q.length_support]; omega, ?_⟩
  intro s nd ch
  by_cases hn : s = []
  · simp [hn]
  have hb := h.2 _ _ (Walk.ofSupport s hn ch) (by
    rw [Walk.isPath_def, Walk.support_ofSupport]
    exact nd)
  have ht := (Walk.ofSupport s hn ch).length_support
  rw [Walk.support_ofSupport] at ht
  rw [q.length_support]
  omega

private theorem Maximal.forbid (h : Maximal G p)
    (s : List V) (gt : p.length < s.length) (nd : s.Nodup) (ch : s.IsChain G.Adj) :
    False := (h.bound s nd ch).not_gt gt

private def Near (G : SimpleGraph V) (p : List V) (x : V) : Prop :=
  ∃ u ∈ p, G.Adj x u


private theorem middle {a b c d e f x y u : V} (h : Maximal G [a,b,c,d,e,f])
    (hx : x ∉ [a,b,c,d,e,f]) (hy : y ∉ [a,b,c,d,e,f]) (xy : G.Adj x y)
    (hu : u ∈ [a,b,c,d,e,f]) (xu : G.Adj x u) : u = c ∨ u = d := by
  have nd := h.nd
  have ch := h.chain
  have := xy.ne
  simp at hx hy nd ch hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · apply False.elim
    apply h.forbid [y,x,u,b,c,d,e] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  · apply False.elim
    apply h.forbid [y,x,u,c,d,e,f] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  · exact .inl rfl
  · exact .inr rfl
  · apply False.elim
    apply h.forbid [y,x,u,d,c,b,a] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  · apply False.elim
    apply h.forbid [y,x,u,e,d,c,b] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]

private theorem nextTo (h : Maximal G p)
    {x y u z : V} (hx : x ∉ p) (hy : y ∉ p) (xy : G.Adj x y)
    (hu : u ∈ p) (xu : G.Adj x u) (yz : G.Adj y z) (zx : z ≠ x) :
    z = u := by
  have size := h.size
  match p with
  | [a,b,c,d,e,f] =>
    have mid := middle h hx hy xy hu xu
    have nd := h.nd
    have ch := h.chain
    have := xy.ne
    have := yz.ne
    by_cases hz : z ∈ [a,b,c,d,e,f]
    · have mid' := middle h hy hx xy.symm hz yz
      by_contra diff
      simp at hx hy nd ch
      rcases mid with rfl|rfl
      · apply h.forbid [a,b,u,x,y,d,e] (by simp)
        · simp; grind
        · simp; grind [SimpleGraph.adj_comm]
      · apply h.forbid [a,b,c,y,x,u,e] (by simp)
        · simp; grind
        · simp; grind [SimpleGraph.adj_comm]
    · simp at hx hy hz nd ch
      rcases mid with rfl|rfl
      · apply False.elim
        apply h.forbid [z,y,x,u,d,e,f] (by simp)
        · simp; grind
        · simp; grind [SimpleGraph.adj_comm]
      · apply False.elim
        apply h.forbid [z,y,x,u,c,b,a] (by simp)
        · simp; grind
        · simp; grind [SimpleGraph.adj_comm]
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _::_::_::_::_::_::_::_ =>
    simp at size

private theorem access (h : Maximal G p) (conn : G.Connected) (ne : p ≠ []) (x : V) :
    x ∈ p ∨ Near G p x ∨ ∃ y ∉ p, Near G p y ∧ G.Adj x y := by
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil p ne
  obtain ⟨walk⟩ := conn x t
  induction walk with
  | nil => exact .inl ht
  | @cons x y _ e _ ih =>
    by_cases hx : x ∈ p
    · exact .inl hx
    right
    rcases ih ht with hy | hy | ⟨w,hw,⟨u,hu,hwu⟩,hyw⟩
    · exact .inl ⟨y,hy,e⟩
    · by_cases hm : y ∈ p
      · exact .inl ⟨y,hm,e⟩
      exact .inr ⟨y,hm,hy,e⟩
    · by_cases hm : y ∈ p
      · exact .inl ⟨y,hm,e⟩
      by_cases xw : x = w
      · exact .inl ⟨u,hu,xw.symm ▸ hwu⟩
      exact (hx ((nextTo h hw hm hyw.symm hu hwu e.symm xw).symm ▸ hu)).elim

private theorem attached (h : Maximal G p) (conn : G.Connected) (ne : p ≠ [])
    {x y : V} (hx : x ∉ p) (hy : y ∉ p) (e : G.Adj x y) :
    Near G p x ∨ Near G p y := by
  rcases access h conn ne x with hm | hn | ⟨w,hw,⟨u,hu,hwu⟩,hxw⟩
  · contradiction
  · exact .inl hn
  · by_cases yw : y = w
    · exact .inr ⟨u,hu,yw.symm ▸ hwu⟩
    exact (hy ((nextTo h hw hx hxw.symm hu hwu e yw).symm ▸ hu)).elim

-- Every longest path meets the middle edge of a four-vertex path.
private theorem cover (h : Maximal G p) (conn : G.Connected) (ne : p ≠ [])
    {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (ac : a ≠ c) (bd : b ≠ d) (ad : a ≠ d) : b ∈ p ∨ c ∈ p := by
  by_contra! hmiss
  obtain ⟨hb,hc⟩ := hmiss
  apply ad
  rcases attached h conn ne hb hc bc with ⟨u,hu,e⟩ | ⟨u,hu,e⟩
  · have eq := nextTo h hb hc bc hu e cd bd.symm
    subst u
    exact nextTo h hc hb bc.symm hu cd ab.symm ac
  · have eq := nextTo h hc hb bc.symm hu e ab.symm ac
    subst u
    exact (nextTo h hb hc bc hu ab.symm cd bd.symm).symm


variable {q r : List V}

-- The path is oriented with its second vertex on q. Any vertex
-- with a neighbour off the path must be internal.
private structure Frame (G : SimpleGraph V) (p q r : List V) (a b c d e : V) : Prop where
  nd : [a,b,c,d,e].Nodup
  ch : [a,b,c,d,e].IsChain G.Adj
  mem : a ∈ p ∧ b ∈ p ∧ c ∈ p ∧ d ∈ p ∧ e ∈ p
  alt : b ∈ q ∧ c ∈ r ∧ d ∈ q ∧ e ∈ r
  inner : ∀ x ∈ p, ∀ y ∉ p, G.Adj x y → x = b ∨ x = c ∨ x = d ∨ x = e

private theorem frame (cp : G.Connected) (hp : Maximal G p)
    (hq : Maximal G q) (hr : Maximal G r) (empty : ∀ v ∈ p, v ∈ q → v ∉ r) :
    ∃ a b c d e, Frame G p q r a b c d e := by
  have size := hp.size
  have nq : q ≠ [] := by intro eq; have := hq.size; simp [eq] at this
  have nr : r ≠ [] := by intro eq; have := hr.size; simp [eq] at this
  match p with
  | [a,b,c,d,e,f] =>
    have nd := hp.nd
    have ch := hp.chain
    simp at nd ch
    have ab : G.Adj a b := by grind
    have bc : G.Adj b c := by grind
    have cd : G.Adj c d := by grind
    have de : G.Adj d e := by grind
    have ef : G.Adj e f := by grind
    have alt (w : List V) (hw : Maximal G w) (nw : w ≠ []) :
        (b ∈ w ∨ c ∈ w) ∧ (c ∈ w ∨ d ∈ w) ∧ (d ∈ w ∨ e ∈ w) :=
      ⟨cover hw cp nw ab bc cd (by grind) (by grind) (by grind),
       cover hw cp nw bc cd de (by grind) (by grind) (by grind),
       cover hw cp nw cd de ef (by grind) (by grind) (by grind)⟩
    have bounds (x : V) (hx : x ∈ [a,b,c,d,e,f]) (y : V)
        (hy : y ∉ [a,b,c,d,e,f]) (xy : G.Adj x y) :
        x = b ∨ x = c ∨ x = d ∨ x = e := by
      simp at hx hy
      by_contra h
      have ex : x = a ∨ x = f := by grind
      rcases ex with rfl|rfl
      · apply hp.forbid [y,x,b,c,d,e,f] (by simp)
        · simp; grind
        · simp; grind [SimpleGraph.adj_comm]
      · apply hp.forbid [a,b,c,d,e,x,y] (by simp)
        · simp; grind
        · simp; grind
    have choice : (b ∈ q ∧ c ∈ r ∧ d ∈ q ∧ e ∈ r) ∨
        (e ∈ q ∧ d ∈ r ∧ c ∈ q ∧ b ∈ r) := by
      have := alt q hq nq
      have := alt r hr nr
      have := empty b (by simp)
      have := empty c (by simp)
      have := empty d (by simp)
      have := empty e (by simp)
      grind
    rcases choice with h|h
    · refine ⟨a,b,c,d,e,?_,?_,?_,h,bounds⟩
      · simp; grind
      · simp; grind
      · simp
    · refine ⟨f,e,d,c,b,?_,?_,?_,h,?_⟩
      · simp; grind
      · simp; grind [SimpleGraph.adj_comm]
      · simp
      · intro x hx y hy xy
        exact (bounds x hx y hy xy).elim (fun xb => .inr (.inr (.inr xb)))
          fun h' => by grind
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _::_::_::_::_::_::_::_ =>
    simp at size

-- For the two internal vertices on p, one of the internal vertices
-- on r is adjacent to both and the other is adjacent to at least one.
private theorem crossing {a b c d e i j t : V} (f : Frame G q p r a b c d e)
    (empty : ∀ v ∈ p, v ∈ q → v ∉ r) (ip : i ∈ p) (iq : i ∈ q) (jp : j ∈ p)
    (jq : j ∈ q) (ij : i ≠ j) (tq : t ∉ q) (it : G.Adj i t) (jt : G.Adj j t) :
    ∃ u v, u ∈ q ∧ u ∈ r ∧ v ∈ q ∧ v ∈ r ∧ u ≠ v ∧ G.Adj i u ∧ G.Adj j u ∧
      (G.Adj i v ∨ G.Adj j v) := by
  obtain ⟨_,_,cq,_,eq⟩ := f.mem
  obtain ⟨_,cr,_,er⟩ := f.alt
  have nd := f.nd
  have ch := f.ch
  simp at nd ch
  have i' := f.inner i iq t tq it
  have j' := f.inner j jq t tq jt
  have cn : c ∉ p := fun h => empty c h cq cr
  have en : e ∉ p := fun h => empty e h eq er
  refine ⟨c,e,cq,cr,eq,er,?_,?_,?_,?_⟩
  all_goals grind [SimpleGraph.adj_comm]

private theorem common (cp : G.Connected) (hp : Maximal G p)
    (hq : Maximal G q) (hr : Maximal G r) :
    ∃ x ∈ p, x ∈ q ∧ x ∈ r := by
  by_contra! empty
  obtain ⟨a,b,c,d,e,f⟩ := frame cp hp hq hr empty
  obtain ⟨i,j,k,l,m,h⟩ := frame cp hq hp hr (fun x xq xp => empty x xp xq)
  obtain ⟨i',j',k',l',m',h'⟩ := frame cp hr hq hp
    (fun x xr xq xp => empty x xp xq xr)
  obtain ⟨ap,bp,cp',dp,ep⟩ := f.mem
  obtain ⟨bq,cr,dq,er⟩ := f.alt
  have nd := f.nd
  have ch := f.ch
  simp at nd ch
  have nc : c ∉ q := fun hc => empty c cp' hc cr
  have nb := empty b bp bq
  have nd' := empty d dp dq
  obtain ⟨u,v,uq,ur,vq,vr,uv,bu,du,last⟩ :=
    crossing h empty bp bq dp dq (by grind) nc (by grind)
      (by grind [SimpleGraph.adj_comm])
  have nu : u ∉ p := fun h => empty u h uq ur
  have nv : v ∉ p := fun h => empty v h vq vr
  obtain ⟨w,nw,uw,vw⟩ : ∃ w ∉ r, G.Adj u w ∧ G.Adj v w := by
    rcases last with bv | dv
    · exact ⟨b,nb,bu.symm,bv.symm⟩
    · exact ⟨d,nd',du.symm,dv.symm⟩
  obtain ⟨x,y,xr,xp,yr,yp,xy,ux,vx,other⟩ :=
    crossing h' (fun z zq zr zp => empty z zp zq zr) uq ur vq vr uv nw uw vw
  have which (z : V) (zp : z ∈ p) (zr : z ∈ r) (t : V) (nt : t ∉ p)
      (tz : G.Adj t z) : z = c ∨ z = e := by
    have := f.inner z zp t nt tz.symm
    grind
  have first := which x xp xr u nu ux
  have second := other.elim (which y yp yr u nu) (which y yp yr v nv)
  have pair : (G.Adj c u ∧ G.Adj e v) ∨ (G.Adj e u ∧ G.Adj c v) := by
    grind [SimpleGraph.adj_comm]
  have nu' : u ∉ [a,b,c,d,e] := by simp; grind
  have nv' : v ∉ [a,b,c,d,e] := by simp; grind
  simp at nu' nv'
  rcases pair with ⟨cu,ev⟩ | ⟨eu,cv⟩
  · apply hp.forbid [a,b,c,u,d,e,v] (by simp [hp.size])
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  · apply hp.forbid [a,b,u,e,d,c,v] (by simp [hp.size])
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]

end SixPaths

private theorem large {V : Type} [Fintype V] (small : Fintype.card V ≤ 10)
    {p q r : List V} (hp : p.Nodup) (hq : q.Nodup) (hr : r.Nodup)
    (ple : 7 ≤ p.length) (qle : 7 ≤ q.length) (rle : 7 ≤ r.length) :
    ∃ x ∈ p, x ∈ q ∧ x ∈ r := by
  classical
  by_contra! none
  have dis : Disjoint (p.toFinset ∩ q.toFinset) r.toFinset := by
    apply Finset.disjoint_left.mpr
    intro x h k
    simp at h k
    exact none x h.1 h.2 k
  have one := Finset.card_le_univ (p.toFinset ∪ q.toFinset)
  have two := Finset.card_le_univ ((p.toFinset ∩ q.toFinset) ∪ r.toFinset)
  rw [Finset.card_union_of_disjoint dis, List.toFinset_card_of_nodup hr] at two
  have sum := Finset.card_union_add_card_inter p.toFinset q.toFinset
  rw [List.toFinset_card_of_nodup hp, List.toFinset_card_of_nodup hq] at sum
  omega

theorem OMA.solution : OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R4_H2_R1.H1 := by
  intro V _ G hn conn _ _ _ _ _ _ p q r hp hq hr _ _
  have eq : q.length = p.length := le_antisymm (hp.2 _ _ q hq.1) (hq.2 _ _ p hp.1)
  have er : r.length = p.length := le_antisymm (hp.2 _ _ r hr.1) (hr.2 _ _ p hp.1)
  by_cases short : p.length ≤ 4
  · apply ShortPaths.common conn (ShortPaths.ofLongest hp short)
      (ShortPaths.ofLongest hq (by omega)) (ShortPaths.ofLongest hr (by omega))
    · exact p.support_ne_nil
    · simp [eq]
    · simp [er]
  by_cases six : p.length = 5
  · exact SixPaths.common conn (SixPaths.ofLongest hp six)
      (SixPaths.ofLongest hq (by omega)) (SixPaths.ofLongest hr (by omega))
  apply large hn hp.1.support_nodup hq.1.support_nodup hr.1.support_nodup
  all_goals rw [Walk.length_support]; omega
