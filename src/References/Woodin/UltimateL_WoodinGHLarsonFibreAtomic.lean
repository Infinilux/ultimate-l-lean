import UltimateL_WoodinGHLarsonValuationRestriction
import YesMetaZFC.Model.Forcing.Atomic.Truth
import YesMetaZFC.Model.Forcing.Extension.GenericSet

/-! A ground atomic forcing table for all pairs in one closed support,
whose entries are read in the outer universe without class quantification. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel UltimateL.Sealing
universe u
variable {N M : Structure.{u}}

theorem gh_larson_fibre_atom_table (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
    {B R z S : N.Domain} (support : Supp_d N B S) :
    ∃ A : M.Domain, ∀ p s t, N.mem p B → N.mem s S → N.mem t S →
      (Eq_force_d N B R z p s t ↔ Rel_d M A (e.map p) (e.map s) (e.map t)) := by
  let K := ZF.modelsKP W
  obtain ⟨X,x⟩ := triple_carrier_l N K B S
  obtain ⟨F,f⟩ := bisim_max_support_l N K (ZF.separates_l W) (R:=R) (z:=z) support x
  refine ⟨e.map F,fun p s t hp hs ht => (eq_force_local_l N K support x f hp hs ht).trans ?_⟩
  constructor
  · rintro ⟨q,⟨a,pair,tr⟩,hq⟩
    exact ⟨e.map q,⟨e.map a,image_kpair_l e.map e.full pair,image_kpair_l e.map e.full tr⟩,
      (image_member_l e.map e.inj e.full).mpr hq⟩
  · rintro ⟨q,⟨a,pair,tr⟩,hq⟩
    obtain ⟨q0,hq0,rfl⟩ := (e.full F q).mp hq
    obtain ⟨p0,a0,pa,ep,ea⟩ := image_kpair_pull_l K Z.1 e.map e.inj e.full tr
    subst a
    obtain ⟨s0,t0,pair0,es,et⟩ := image_kpair_pull_l K Z.1 e.map e.inj e.full pair
    have eqp := e.inj ep
    have eqs := e.inj es
    have eqt := e.inj et
    subst p0
    subst s0
    subst t0
    exact ⟨q0,⟨a0,pair0,pa⟩,hq0⟩

/-- A uniform atomic assertion on the finite collection of names supported
by one ground set. Recursive predecessors are accepted edges, not an
externally well-founded presentation of the ambient membership relation. -/
def GhLarsonAtomTruth (e : FullMap N M) (B R z : N.Domain)
    (H F : M.Domain) (s t : N.Domain) : Prop :=
  ∀ x y, Rd_entry_d (e.map s) x F → Rd_entry_d (e.map t) y F →
    ((∃ p, M.mem (e.map p) H ∧ Eq_force_d N B R z p s t) ↔ x = y)

theorem gh_larson_fibre_atomic_induction (Z : M.Models ZF) (W : N.Models ZF)
    (e : FullMap N M) {B R z S : N.Domain} {H U V F : M.Domain}
    (small : M.MemberSubset H (e.map B)) (support : Supp_d N B S)
    (val : Wc_map_d (e.map S) U V F)
    (step : ∀ s, N.mem s S →
      (∀ a, N.mem a S → Rd_entry_d (e.map a) (e.map s) U →
        ∀ t, N.mem t S → GhLarsonAtomTruth e B R z H F a t) →
      ∀ t, N.mem t S → GhLarsonAtomTruth e B R z H F s t) :
    ∀ s, N.mem s S → ∀ t, N.mem t S → GhLarsonAtomTruth e B R z H F s t := by
  let K := ZF.modelsKP Z
  obtain ⟨A,table⟩ := gh_larson_fibre_atom_table Z W e (R:=R) (z:=z) support
  let S₀ := e.map S
  obtainₛ Y, bad := ⟪a ∈ S₀ | ∃ b ∈ S₀, ∃ x ∈ V, ∃ y ∈ V,
    rd_entry0_sat_l(a, x, F) ∧ rd_entry0_sat_l(b, y, F) ∧
    ¬ ((∃ p ∈ H, rel_sat_l(A, p, a, b)) ↔ x = y)⟫ via Z
  have hit {s t} (hs : N.mem s S) (ht : N.mem t S) :
      (∃ p, M.mem (e.map p) H ∧ Eq_force_d N B R z p s t) ↔
      (∃ p, M.mem p H ∧ Rel_d M A p (e.map s) (e.map t)) := by
    constructor
    · rintro ⟨p,ph,he⟩
      exact ⟨e.map p,ph,(table p s t he.1 hs ht).mp he⟩
    · rintro ⟨p,ph,he⟩
      obtain ⟨q,hq,rfl⟩ := (e.full B p).mp (small p ph)
      exact ⟨q,ph,(table q s t hq hs ht).mpr he⟩
  have memBad {s} (hs : N.mem s S) : M.mem (e.map s) Y ↔
      ∃ t, N.mem t S ∧ ¬ GhLarsonAtomTruth e B R z H F s t := by
    have hs' := (image_member_l e.map e.inj e.full).mpr hs
    constructor
    · intro sy
      obtain ⟨_,t,tS,x,hx,y,hy,ex,ey,n⟩ := (bad _).mp sy
      obtain ⟨u,hu,rfl⟩ := (e.full S t).mp tS
      exact ⟨u,hu,fun ok => n ((hit hs hu).symm.trans (ok x y ex ey))⟩
    · rintro ⟨t,tS,h⟩
      apply Classical.byContradiction
      intro ny
      apply h
      intro x y ex ey
      apply (hit hs tS).trans
      apply Classical.byContradiction
      intro n
      exact ny ((bad _).mpr ⟨hs',e.map t,(image_member_l e.map e.inj e.full).mpr tS,
        x,(val.function.bound_l ex).2,y,(val.function.bound_l ey).2,ex,ey,n⟩)
  intro s hs t ht
  apply Classical.byContradiction
  intro nope
  have hb := (memBad hs).mpr ⟨t,ht,nope⟩
  have subset : M.MemberSubset Y (e.map S) := fun a ha => ((bad a).mp ha).1
  obtain ⟨a,ay,m⟩ := val.well_founded_l K Y subset ⟨e.map s,hb⟩
  obtain ⟨b,bS,rfl⟩ := (e.full S a).mp (subset a ay)
  obtain ⟨c,cS,bc⟩ := (memBad bS).mp ay
  apply bc (step b bS (fun d dS ed u uS => ?_) c cS)
  apply Classical.byContradiction
  intro nu
  exact m (e.map d) ((memBad dS).mpr ⟨u,uS,nu⟩) ed

set_option maxHeartbeats 700000 in
theorem gh_larson_fibre_atomic_truth (Z : M.Models ZF) (W : N.Models ZF)
    (e : FullMap N M) {B R z S : N.Domain} {H U V F : M.Domain}
    (O : Cond_order_d N B R z) (small : M.MemberSubset H (e.map B))
    (G : Generic_d N B R z (fun p => M.mem (e.map p) H)) (support : Supp_d N B S)
    (edges : Nv_edges_d H (e.map S) U) (val : Wc_map_d (e.map S) U V F) :
    ∀ s, N.mem s S → ∀ t, N.mem t S → GhLarsonAtomTruth e B R z H F s t := by
  let K := ZF.modelsKP W
  let sep : Sep_schema_d N := fun {n} => @ZF.separates_l N W n
  let hit : N.Domain → Prop := fun p => M.mem (e.map p) H
  let value : N.Domain → M.Domain → Prop := fun a u => Rd_entry_d (e.map a) u F
  have em {a b} : M.mem (e.map a) (e.map b) ↔ N.mem a b :=
    image_member_l e.map e.inj e.full
  have pair := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) Z.1
  have name {a} (ha : N.mem a S) : Name_d N B a := ⟨S,ha,support⟩
  have child {a b t} (ht : N.mem t S) (ent : Entry_d N a b t) :=
    supp_entry_l N support ht ent
  have pred {a b t} (ht : N.mem t S) (ent : Entry_d N a b t) (hb : hit b) :
      Rd_entry_d (e.map a) (e.map t) U :=
    (edges.read _ _).mpr ⟨em.mpr (child ht ent).1,em.mpr ht,e.map b,hb,(pair a b t).mp ent⟩
  have ex {a} (ha : N.mem a S) : ∃ x, value a x := by
    obtain ⟨x,_,v⟩ := val.function.2.1 (e.map a) (em.mpr ha)
    exact ⟨x,v⟩
  have mem {t y} (ty : value t y) (x : M.Domain) :
      M.mem x y ↔ ∃ a b, Entry_d N a b t ∧ hit b ∧ value a x := by
    refine ((val.graph_l.2 _ _ ty).2.2 x).trans ⟨?_,?_⟩
    · rintro ⟨d,ds,de,dx⟩
      obtain ⟨a,_,rfl⟩ := (e.full S d).mp ds
      obtain ⟨_,_,c,ch,ce⟩ := (edges.read _ _).mp de
      obtain ⟨b,_,rfl⟩ := (e.full B c).mp (small c ch)
      exact ⟨a,b,(pair a b t).mpr ce,ch,dx⟩
    · rintro ⟨a,b,ab,bh,ax⟩
      have ts := em.mp (val.function.bound_l ty).1
      exact ⟨e.map a,em.mpr (child ts ab).1,pred ts ab bh,ax⟩
  have weakenEq {p q a b} (ha : N.mem a S) (hb : N.mem b S) (hp : hit p)
      (hq : Below_d N B R z q p) (h : Eq_force_d N B R z p a b) :
      Eq_force_d N B R z q a b :=
    eq_force_lower_weak_l O K sep (name ha) (name hb) p q (G.proper p hp).1 hq h
  have strengthen {p q r} (hq : hit q) (hp : N.mem p B) (hr : Below_d N B R z r q)
      (hqp : Entry_d N q p R) : Below_d N B R z r p :=
    ⟨hr.1,hr.2.1,O.trans r q p hr.1 (G.proper q hq).1 hp hr.2.2 hqp⟩
  have matchMem {p s t a b} (k : Bool) (hp : hit p) (hb : hit b)
      (hm : Eq_match_d N k B R z p s t) (ab : Entry_d N a b s) :
      ∃ q, hit q ∧ Wit_d N k B R z q a t := by
    obtain ⟨r,hr,hrp,hrb⟩ := G.directed p b hp hb
    apply generic_pick_sep_l sep G (wit_defined_l N K.1 k B R z a t) hr
    intro q hq
    obtain ⟨v,d,c,hv,hd,hvc,hve⟩ := hm a b ab q
      (strengthen hr (G.proper p hp).1 hq hrp)
      (strengthen hr (G.proper b hb).1 hq hrb).2.2
    exact ⟨v,hv,d,c,hd,hvc,hve⟩
  have noWit {d t q} (k : Bool) (dS : N.mem d S) (tS : N.mem t S) (hq : hit q)
      (neg : ∀ p, Below_d N B R z p q → ¬ Wit_d N k B R z p d t)
      (found : ∃ p, hit p ∧ Wit_d N k B R z p d t) : False := by
    obtain ⟨p,hp,a,b,ab,pb,eab⟩ := found
    obtain ⟨r,hr,rq,rp⟩ := G.directed q p hq hp
    have rr := G.proper r hr
    have hrp : Below_d N B R z r p := ⟨rr.1,rr.2,rp⟩
    apply neg r ⟨rr.1,rr.2,rq⟩
    refine ⟨a,b,ab,(strengthen hp (child tS ab).2 hrp pb).2.2,?_⟩
    cases k
    · exact weakenEq dS (child tS ab).1 hp hrp eab
    · exact weakenEq (child tS ab).1 dS hp hrp eab
  have wit {d t x y} (k : Bool) (dS : N.mem d S) (tS : N.mem t S) (ty : value t y)
      (comp : ∀ a b, Entry_d N a b t → hit b → ∀ u, value a u →
        ((∃ p, hit p ∧ (if k then Eq_force_d N B R z p a d else Eq_force_d N B R z p d a)) ↔ x = u)) :
      (∃ p, hit p ∧ Wit_d N k B R z p d t) ↔ M.mem x y := by
    constructor
    · rintro ⟨p,hp,a,b,ab,pb,eq⟩
      have hb := G.upward p b hp (child tS ab).2 pb
      obtain ⟨u,au⟩ := ex (child tS ab).1
      have e' := (comp a b ab hb u au).mp ⟨p,hp,eq⟩
      exact (mem ty x).mpr ⟨a,b,ab,hb,e'.symm ▸ au⟩
    · intro h
      obtain ⟨a,b,ab,hb,ax⟩ := (mem ty x).mp h
      obtain ⟨p,hp,eq⟩ := (comp a b ab hb x ax).mpr rfl
      obtain ⟨r,hr,rp,rb⟩ := G.directed p b hp hb
      have rr := G.proper r hr
      have hrp : Below_d N B R z r p := ⟨rr.1,rr.2,rp⟩
      refine ⟨r,hr,a,b,ab,rb,?_⟩
      cases k
      · exact weakenEq dS (child tS ab).1 hp hrp eq
      · exact weakenEq (child tS ab).1 dS hp hrp eq
  apply gh_larson_fibre_atomic_induction Z W e small support val
  intro s sS ih t tS x y sx ty
  have left {a b u} (ab : Entry_d N a b s) (bh : hit b) (au : value a u) :
      (∃ q, hit q ∧ Wit_d N false B R z q a t) ↔ M.mem u y :=
    wit false (child sS ab).1 tS ty (fun d c dc _ v dv =>
      ih a (child sS ab).1 (pred sS ab bh) d (child tS dc).1 u v au dv)
  have right {a b u} (ab : Entry_d N a b t) (bh : hit b) (au : value a u) :
      (∃ q, hit q ∧ Wit_d N true B R z q a s) ↔ M.mem u x :=
    wit true (child tS ab).1 sS sx (fun d c dc hc v dv =>
      (ih d (child sS dc).1 (pred sS dc hc) a (child tS ab).1 v u dv au).trans eq_comm)
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨_,hl,hr⟩ := (eq_force_unfold_weak_l N K sep (name sS) (name tS)).mp he
    apply Z.1.eq_of_same_members x y
    intro u
    constructor
    · intro ux
      obtain ⟨a,b,ab,bh,au⟩ := (mem sx u).mp ux
      exact (left ab bh au).mp (matchMem false hp bh hl ab)
    · intro uy
      obtain ⟨a,b,ab,bh,au⟩ := (mem ty u).mp uy
      exact (right ab bh au).mp (matchMem true hp bh hr ab)
  · intro eq
    apply Classical.byContradiction
    intro none
    obtain ⟨p,hp,hn⟩ := (generic_decide_sep_l O K.1 sep G (eq_force_defined_l N K.1 B R z s t)).elim
      (fun yes => False.elim (none yes)) id
    obtain ⟨q,hq,bad⟩ := generic_pick_sep_l sep G (bad_defined_l N K.1 B R z s t) hp
      (neq_bad_dense_l N K sep (name sS) (name tS) hn)
    rcases bad with ⟨a,b,ab,qb,neg⟩ | ⟨a,b,ab,qb,neg⟩
    · have bh := G.upward q b hq (child sS ab).2 qb
      obtain ⟨u,au⟩ := ex (child sS ab).1
      have ux := (mem sx u).mpr ⟨a,b,ab,bh,au⟩
      exact noWit false (child sS ab).1 tS hq neg ((left ab bh au).mpr (eq ▸ ux))
    · have bh := G.upward q b hq (child tS ab).2 qb
      obtain ⟨u,au⟩ := ex (child tS ab).1
      have uy := (mem ty u).mpr ⟨a,b,ab,bh,au⟩
      exact noWit true (child tS ab).1 sS hq neg ((right ab bh au).mpr (eq.symm ▸ uy))

theorem gh_larson_fibre_equivalent_names (Z : M.Models ZF) (W : N.Models ZF)
    (e : FullMap N M) {B R z s t : N.Domain} {H x y : M.Domain}
    (O : Cond_order_d N B R z) (small : M.MemberSubset H (e.map B))
    (G : Generic_d N B R z (fun p => M.mem (e.map p) H))
    (sx : GhLarsonFibreValue e B s H x) (ty : GhLarsonFibreValue e B t H y) :
    (∃ p, M.mem (e.map p) H ∧ Eq_force_d N B R z p s t) ↔ x = y := by
  obtain ⟨S,hs,ht,sup⟩ := name_support_l N
    (KP.exists_pair (ZF.modelsKP W)) (KP.exists_union (ZF.modelsKP W))
    (show Name_d N B s from let ⟨U,hu,su,_⟩ := sx; ⟨U,hu,su⟩)
    (show Name_d N B t from let ⟨U,hu,su,_⟩ := ty; ⟨U,hu,su⟩)
  obtain ⟨U,V,F,edges,val⟩ := nv_eval_exists_l Z H (e.map S)
  have take {a} (ha : N.mem a S) {w} (av : GhLarsonFibreValue e B a H w) :
      Rd_entry_d (e.map a) w F := by
    have ha' := (image_member_l e.map e.inj e.full).mpr ha
    obtain ⟨u,_,edge⟩ := val.function.2.1 (e.map a) ha'
    have uv : GhLarsonFibreValue e B a H u := ⟨S,ha,sup,ha',U,V,F,edges,val,edge⟩
    obtain ⟨j,_,one⟩ := gh_larson_fibre_values_exist Z W e H (show Name_d N B a from ⟨S,ha,sup⟩)
    have wu := (one w av).trans (one u uv).symm
    exact wu.symm ▸ edge
  exact gh_larson_fibre_atomic_truth Z W e O small G sup edges val s hs t ht x y
    (take hs sx) (take ht ty)

/-- Realization of a genuine forcing extension of a full inner class.
No set of all ground names, external well-foundedness, or countable
presentation of the whole ground is required. -/
theorem gh_larson_fibre_extension_realize (Z : M.Models ZF) (W : N.Models ZF)
    (e : FullMap N M) {B R z : N.Domain} {H : M.Domain}
    (O : Cond_order_d N B R z) (small : M.MemberSubset H (e.map B))
    (G : Generic_d N B R z (fun p => M.mem (e.map p) H)) :
    let E := extension_l N W B R z (fun p => M.mem (e.map p) H)
    ∃ j : FullMap E M, ∀ τ x, Qval_d N B R z (fun p => M.mem (e.map p) H) τ x →
      GhLarsonFibreValue e B τ H (j.map x) := by
  classical
  let hit : N.Domain → Prop := fun p => M.mem (e.map p) H
  let E := extension_l N W B R z hit
  let n (x : E.Domain) := Classical.choose (value_name_l (M:=N) (B:=B) (R:=R) (z:=z) (U:=hit) x)
  have data (x : E.Domain) : Name_d N B (n x) ∧ Qval_d N B R z hit (n x) x :=
    Classical.choose_spec (value_name_l (M:=N) (B:=B) (R:=R) (z:=z) (U:=hit) x)
  let j (x : E.Domain) := Classical.choose (gh_larson_fibre_values_exist Z W e H (data x).1)
  have jv (x : E.Domain) : GhLarsonFibreValue e B (n x) H (j x) :=
    (Classical.choose_spec (gh_larson_fibre_values_exist Z W e H (data x).1)).1
  have exactVal {τ : N.Domain} {x : E.Domain} (q : Qval_d N B R z hit τ x) :
      GhLarsonFibreValue e B τ H (j x) := by
    obtain ⟨v,vv,_⟩ := gh_larson_fibre_values_exist Z W e H (qval_name_l q)
    have eq := (gh_larson_fibre_equivalent_names Z W e O small G vv (jv x)).mp
      ((qval_eq_l O W G q (data x).2).mpr rfl)
    exact eq ▸ vv
  have same {τ : N.Domain} {x : E.Domain} {u : M.Domain}
      (q : Qval_d N B R z hit τ x) (v : GhLarsonFibreValue e B τ H u) : j x = u := by
    obtain ⟨a,_,one⟩ := gh_larson_fibre_values_exist Z W e H (qval_name_l q)
    exact (one (j x) (exactVal q)).trans (one u v).symm
  let F : FullMap E M := {
    map := j
    inj := fun {a b} hx => (qval_eq_l O W G (data a).2 (data b).2).mp
      ((gh_larson_fibre_equivalent_names Z W e O small G (jv _) (jv _)).mpr hx)
    full := by
      intro x y
      refine (gh_larson_fibre_value_member Z W e small (jv x) y).trans ⟨?_,?_⟩
      · rintro ⟨u,p,up,ph,uy⟩
        obtain ⟨v,vq⟩ := name_value_l (R:=R) (z:=z) (U:=hit) (name_entry_l N (data x).1 up).1
        exact ⟨v,(qval_mem_l O W G (data x).2).mpr ⟨u,p,up,ph,vq⟩,same vq uy⟩
      · rintro ⟨v,vx,eq⟩
        obtain ⟨u,p,up,ph,vq⟩ := (qval_mem_l O W G (data x).2).mp vx
        exact ⟨u,p,up,ph,eq ▸ exactVal vq⟩ }
  exact ⟨F,fun _ _ q => exactVal q⟩

/-- The ambient class realization fixes all ground objects and contains
the actual generic filter, literally the same set used to form it. -/
theorem gh_larson_fibre_extension_grounded (Z : M.Models ZF) (W : N.Models ZF)
    (e : FullMap N M) {B R z : N.Domain} {H : M.Domain}
    (O : Cond_order_d N B R z) (small : M.MemberSubset H (e.map B))
    (G : Generic_d N B R z (fun p => M.mem (e.map p) H)) :
    let G₀ := fun p => M.mem (e.map p) H
    let E := extension_l N W B R z G₀
    ∃ (j : FullMap E M) (F : E.Domain),
      j.map F = H ∧
      (∀ a x, Gval_d N B R z G₀ a x → j.map x = e.map a) ∧
      ∀ τ x, Qval_d N B R z G₀ τ x → GhLarsonFibreValue e B τ H (j.map x) := by
  let G₀ : N.Domain → Prop := fun p => M.mem (e.map p) H
  let E := extension_l N W B R z G₀
  obtain ⟨j,read⟩ := gh_larson_fibre_extension_realize Z W e O small G
  have fixed a (x : E.Domain) (g : Gval_d N B R z G₀ a x) : j.map x = e.map a := by
    obtain ⟨b,t,hb,check,tv⟩ := g
    obtain ⟨S,_,sup,ev⟩ := read t x tv
    exact gh_larson_check_native_value Z hb
      ((image_supp_l (ZF.modelsKP W) Z.1 e.map e.inj e.full).mp sup)
      (image_check_l e.map e.inj e.full (ZF.modelsKP W) Z.1 check) ev
  obtain ⟨b,hb⟩ := G.inhabited
  obtain ⟨i,checks,_,_⟩ := check_map_l O W G hb
  have orig a := (gval_check_map_l O W G hb i checks a (i a)).mpr rfl
  obtain ⟨F,members,_⟩ := G.value_set_l W O i orig
  refine ⟨j,F,?_,fixed,read⟩
  apply Z.1.eq_of_same_members
  intro y
  constructor
  · intro hy
    obtain ⟨p,pp,rfl⟩ := (j.full F y).mp hy
    obtain ⟨a,ha,rfl⟩ := (members p).mp pp
    exact (fixed a (i a) (orig a)).symm ▸ ha
  · intro hy
    obtain ⟨a,_,rfl⟩ := (e.full B y).mp (small y hy)
    exact (j.full F (e.map a)).mpr ⟨i a,(members (i a)).mpr ⟨a,hy,rfl⟩,fixed a (i a) (orig a)⟩

#print axioms gh_larson_fibre_atom_table
#print axioms gh_larson_fibre_atomic_induction
#print axioms gh_larson_fibre_atomic_truth
#print axioms gh_larson_fibre_equivalent_names
#print axioms gh_larson_fibre_extension_realize
#print axioms gh_larson_fibre_extension_grounded
end UltimateL.Intro.RankMarker
