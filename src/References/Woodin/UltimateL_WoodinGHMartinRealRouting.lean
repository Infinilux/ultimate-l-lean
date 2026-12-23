import UltimateL_WoodinGHMartinRoutingTable

/-! Actual total routing maps on the reals of an arbitrary model. The two
routes share the same internal table over the original finite neighbourhood. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhMartinCutCode / ghMartinCutCode_m (w D x k t s c a) in M :=
  ⟪k ∈ w ∧ t ∈ w ∧ Formula.satisfies_isSuccessor_iff(t,k) ∧
    Fn0_d(k,w,s) ∧ s ⊆ x ∧ s ∈ D ∧ Fn0_d(t,w,c) ∧ c ⊆ x ∧ ¬ c ∈ D ∧
    rd_entry0_sat_l(k,a,c) ∧ ∀ j ∈ t, ∀ v, Fn0_d(j,w,v) → v ⊆ x → v ∈ D⟫

theorem gh_martin_cut_code {w D x k t s c a : M.Domain} :
    GhMartinCutCode (M := M) w D x k t s c a ↔ GhMartinFirstExit (M := M) w D x k t s c a :=
  ⟨fun ⟨a,b,c,d,e,f,g,h,i,j,k⟩ => ⟨a,b,c,d,e,f,g,h,i,j,fun u v ut => k u ut v⟩,
    fun ⟨a,b,c,d,e,f,g,h,i,j,k⟩ => ⟨a,b,c,d,e,f,g,h,i,j,fun u ut v => k u v ut⟩⟩

set_predicate GhMartinChange / ghMartinChange_m (w k d x y) in M :=
  ⟪∀ i b, rd_entry0_sat_l(i,b,y) ↔ i ∈ w ∧
     ((Formula.satisfies_extensionalEq_iff_eq(i,k) ∧ Formula.satisfies_extensionalEq_iff_eq(b,d)) ∨
      (¬ Formula.satisfies_extensionalEq_iff_eq(i,k) ∧ rd_entry0_sat_l(i,b,x)))⟫

set_predicate GhMartinTag / ghMartinTag_m (o L H T) in M :=
  ⟪(Formula.satisfies_isEmpty_iff(o) ∧ Formula.satisfies_extensionalEq_iff_eq(T,L)) ∨
    ((∃ i, i ∈ o) ∧ Formula.satisfies_extensionalEq_iff_eq(T,H))⟫

set_predicate GhMartinTransport / ghMartinTransport_m (w D F o x y) in M :=
  ⟪∃ k t s c a z L H T d v, GhMartinCutCode(w,D,x,k,t,s,c,a) ∧
    rd_entry0_sat_l(s,z,F) ∧ kpair0_sat_l(z,L,H) ∧ GhMartinTag(o,L,H,T) ∧
    rd_entry0_sat_l(a,d,T) ∧ GhMartinChange(w,k,d,x,y) ∧ GhMartinCutCode(w,D,y,k,t,s,v,d)⟫

variable {w R D Q F : M.Domain} (hw : M.IsOmega w)

include Z hw in
private theorem gh_routing_cut_eq {x k t s c a l h p v d : M.Domain} (xf : Fn0_d w w x)
    (A : GhMartinFirstExit (M := M) w D x k t s c a) (B : GhMartinFirstExit (M := M) w D x l h p v d) :
    k = l ∧ t = h ∧ s = p ∧ c = v ∧ a = d := by
  have th : t = h := (KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem A.tw) ((hw.isOrdinal K).mem B.tw)).elim id
    (fun hh => hh.elim (fun lt => (A.child_missing (B.earlier t c lt A.child A.child_prefix)).elim)
      (fun gt => (B.child_missing (A.earlier h v gt B.child B.child_prefix)).elim))
  subst h
  obtain rfl := A.successor.predecessor_eq Z.1 ((hw.isOrdinal K).mem A.kw) B.successor
  have fx := (fn0_function_l K xf).1
  have one {k u v} (uf : Fn0_d k w u) (vf : Fn0_d k w v) (ux : M.MemberSubset u x) (vx : M.MemberSubset v x) :
      u = v := ((ds_restrict_iff_l J (fn0_function_l K uf) fx).mpr ux).eq Z.1
        ((ds_restrict_iff_l J (fn0_function_l K vf) fx).mpr vx)
  obtain rfl := one A.previous B.previous A.previous_prefix B.previous_prefix
  obtain rfl := one A.child B.child A.child_prefix B.child_prefix
  exact ⟨rfl,rfl,rfl,rfl,(fn0_function_l K A.child).1.2 k a d A.digit B.digit⟩

private theorem gh_tag_unique {o L H T U : M.Domain}
    (t : GhMartinTag (M := M) o L H T) (u : GhMartinTag (M := M) o L H U) : T = U := by
  rcases t with ⟨empty,rfl⟩|⟨⟨i,io⟩,rfl⟩
  · rcases u with ⟨_,rfl⟩|⟨⟨i,io⟩,_⟩
    · rfl
    · exact (empty i io).elim
  · rcases u with ⟨empty,_⟩|⟨_,rfl⟩
    · exact (empty i io).elim
    · rfl

private theorem gh_tag_inj {C o L H T : M.Domain} (s : GhMartinSafeSplit Z C L H)
    (h : GhMartinTag (M := M) o L H T) : M.IsSetInjectionFromTo J T C C := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact s.left
  · exact s.right

include Z in
private theorem gh_split_in_row {k t s z : M.Domain} (sf : Fn0_d k w s) (tk : M.SuccessorOf t k)
    (row : GhMartinRouteRow (M := M) w D s z) :
    ∃ C L H, KPair_d M z L H ∧ GhMartinChildAlphabet (M := M) w D k t s C ∧ GhMartinSafeSplit Z C L H := by
  obtain ⟨k',_,t',_,sf',tk',C,L,H,al,lh,sp⟩ := row
  obtain rfl := sf.domain_eq_l Z.1 sf'
  obtain rfl := tk.eq Z.1 tk'
  exact ⟨C,L,H,lh,al,(gh_martin_split_code Z).mp sp⟩

variable (fin : Finite_d J w D) (words : ∀ s, M.mem s D → ∃ n, M.mem n w ∧ Fn0_d n w s)
  (root : ∀ k s, (∀ b, ¬ M.mem b k) → Fn0_d k w s → M.mem s D)
  (table : Fn0_d D Q F) (rows : ∀ s z, Rd_entry_d s z F → GhMartinRouteRow (M := M) w D s z)

include hw fin words root table rows in
private theorem gh_routing_total {x : M.Domain} (o : M.Domain) (xf : Fn0_d w w x) :
    ∃ y, Fn0_d w w y ∧ GhMartinTransport (M := M) w D F o x y := by
  obtain ⟨k,t,s,c,a,e⟩ := gh_martin_first_exit Z hw fin words root xf
  obtain ⟨z,_,sz⟩ := table.2.1 s e.previous_fixed
  obtain ⟨C,L,H,lh,al,sp⟩ := gh_split_in_row Z e.previous e.successor (rows s z sz)
  have ac := e.allowed Z xf al
  have tag : ∃ T, GhMartinTag (M := M) o L H T := by
    by_cases ne : ∃ i, M.mem i o
    · exact ⟨H,.inr ⟨ne,rfl⟩⟩
    · exact ⟨L,.inl ⟨fun i io => ne ⟨i,io⟩,rfl⟩⟩
  obtain ⟨T,tag⟩ := tag
  obtain ⟨d,dc,ad⟩ := (gh_tag_inj Z sp tag).1.2.2 a ac
  obtain ⟨y,v,yf,f,change⟩ := e.reroute Z hw xf al dc
  exact ⟨y,yf,k,t,s,c,a,z,L,H,T,d,v,gh_martin_cut_code.mpr e,sz,lh,tag,ad,change,gh_martin_cut_code.mpr f⟩

include Z hw table rows in
private theorem gh_routing_unique {o x y y' : M.Domain} (xf : Fn0_d w w x)
    (yf : Fn0_d w w y) (y'f : Fn0_d w w y')
    (p : GhMartinTransport (M := M) w D F o x y) (q : GhMartinTransport (M := M) w D F o x y') : y = y' := by
  obtain ⟨k,t,s,c,a,z,L,H,T,d,v,e,sz,tag,h,ad,g,_⟩ := p
  obtain ⟨k',t',s',c',a',z',L',H',T',d',v',e',sz',tag',h',ad',g',_⟩ := q
  have ex := gh_martin_cut_code.mp e
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_routing_cut_eq Z hw xf ex (gh_martin_cut_code.mp e')
  obtain rfl := (fn0_function_l K table).1.2 s z z' sz sz'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
  obtain rfl := gh_tag_unique h h'
  obtain ⟨C,L',H',lh,_,split⟩ := gh_split_in_row Z ex.previous ex.successor (rows s z sz)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag lh
  obtain rfl := (gh_tag_inj Z split h).1.1.2 a d d' ad ad'
  exact (fn0_function_l K yf).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K y'f).1.1
    (fun i b => (g i b).trans (g' i b).symm)

include hw fin words root table rows in
theorem gh_martin_real_route (real : Baire_d J w R) (o : M.Domain) :
    ∃ G, Fn0_d R R G ∧ ∀ x y, Rd_entry_d x y G ↔ M.mem x R ∧ M.mem y R ∧
      GhMartinTransport (M := M) w D F o x y := by
  obtainₛ (point) G,gf,gr := ⟪x ∈ R ↦ y ∈ R | y ∈ R ∧ GhMartinTransport(w,D,F,o,x,y)⟫ using J
  case total =>
    intro x xr
    have xf := fn0_of_function_l K ((real.2 x).mp xr)
    obtain ⟨y,yf,p⟩ := gh_routing_total Z hw fin words root table rows o xf
    have yr := (real.2 y).mpr (fn0_function_l K yf)
    exact ⟨y,yr,p⟩
  case unique =>
    rintro x xr y y' ⟨yr,p⟩ ⟨y'r,q⟩
    exact gh_routing_unique Z hw table rows (fn0_of_function_l K ((real.2 x).mp xr))
      (fn0_of_function_l K ((real.2 y).mp yr)) (fn0_of_function_l K ((real.2 y').mp y'r)) p q
  exact ⟨G,fn0_of_function_l K gf,gr⟩

private theorem gh_cut_input_digit {w D x k t s c a : M.Domain}
    (e : GhMartinFirstExit (M := M) w D x k t s c a) : Rd_entry_d k a x := by
  obtain ⟨p,tag,pc⟩ := e.digit
  exact ⟨p,tag,e.child_prefix p pc⟩

include Z in
private theorem gh_change_inverse {k a d x y : M.Domain} (xf : Fn0_d w w x)
    (atK : Rd_entry_d k a x) (g : GhMartinChange (M := M) w k d x y) :
    GhMartinChange (M := M) w k a y x := by
  intro i b
  by_cases ik : i = k
  · subst i
    exact ⟨fun e => ⟨(xf.bound_l e).1,.inl ⟨rfl,(fn0_function_l K xf).1.2 k b a e atK⟩⟩,
      fun e => ((e.2.resolve_right (fun h => h.1 rfl)).2).symm ▸ atK⟩
  · exact ⟨fun e => ⟨(xf.bound_l e).1,.inr ⟨ik,(g i b).mpr ⟨(xf.bound_l e).1,.inr ⟨ik,e⟩⟩⟩⟩,
      fun e => ((((g i b).mp ((e.2.resolve_left (fun h => ik h.1)).2)).2).resolve_left (fun h => ik h.1)).2⟩

include Z hw table rows in
private theorem gh_route_inj {o x x' y : M.Domain} (xf : Fn0_d w w x)
    (x'f : Fn0_d w w x') (yf : Fn0_d w w y)
    (p : GhMartinTransport (M := M) w D F o x y) (q : GhMartinTransport (M := M) w D F o x' y) : x = x' := by
  obtain ⟨k,t,s,c,a,z,L,H,T,d,v,e,sz,tag,h,ad,g,f⟩ := p
  obtain ⟨k',t',s',c',a',z',L',H',T',d',v',e',sz',tag',h',ad',g',f'⟩ := q
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_routing_cut_eq Z hw yf (gh_martin_cut_code.mp f) (gh_martin_cut_code.mp f')
  obtain rfl := (fn0_function_l K table).1.2 s z z' sz sz'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
  obtain rfl := gh_tag_unique h h'
  have ex := gh_martin_cut_code.mp e
  obtain ⟨C,L',H',lh,_,split⟩ := gh_split_in_row Z ex.previous ex.successor (rows s z sz)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag lh
  obtain rfl := (gh_tag_inj Z split h).2 a a' d ad ad'
  have gi := gh_change_inverse Z xf (gh_cut_input_digit ex) g
  have gi' := gh_change_inverse Z x'f (gh_cut_input_digit (gh_martin_cut_code.mp e')) g'
  exact (fn0_function_l K xf).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K x'f).1.1
    (fun i b => (gi i b).trans (gi' i b).symm)

include Z hw table rows in
private theorem gh_routes_disjoint {o o' x x' y : M.Domain} (zero : ∀ i, ¬ M.mem i o)
    (ne : ∃ i, M.mem i o') (yf : Fn0_d w w y)
    (p : GhMartinTransport (M := M) w D F o x y) (q : GhMartinTransport (M := M) w D F o' x' y) : False := by
  obtain ⟨k,t,s,_,a,z,L,H,T,d,v,_,sz,tag,h,ad,_,f⟩ := p
  obtain ⟨k',t',s',_,a',z',L',H',T',d',v',_,sz',tag',h',ad',_,f'⟩ := q
  have ex := gh_martin_cut_code.mp f
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_routing_cut_eq Z hw yf ex (gh_martin_cut_code.mp f')
  obtain rfl := (fn0_function_l K table).1.2 s z z' sz sz'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
  obtain ⟨C,L',H',lh,_,split⟩ := gh_split_in_row Z ex.previous ex.successor (rows s z sz)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag lh
  obtain rfl := (h.resolve_right (fun h => h.1.elim (fun i io => zero i io))).2
  obtain rfl := (h'.resolve_left (fun h => ne.elim (fun i io => h.1 i io))).2
  exact split.disjoint a a' d ad ad'

include hw fin words root table rows in
private theorem gh_routes_cover {o o' y : M.Domain} (zero : ∀ i, ¬ M.mem i o)
    (ne : ∃ i, M.mem i o') (yf : Fn0_d w w y) :
    ∃ x, Fn0_d w w x ∧ (GhMartinTransport (M := M) w D F o x y ∨ GhMartinTransport (M := M) w D F o' x y) := by
  obtain ⟨k,t,s,v,d,e⟩ := gh_martin_first_exit Z hw fin words root yf
  obtain ⟨z,_,sz⟩ := table.2.1 s e.previous_fixed
  obtain ⟨C,L,H,lh,al,sp⟩ := gh_split_in_row Z e.previous e.successor (rows s z sz)
  obtain ⟨a,ac,ad⟩ := sp.covers d (e.allowed Z yf al)
  obtain ⟨x,c,xf,f,g⟩ := e.reroute Z hw yf al ac
  have back := gh_change_inverse Z yf (gh_cut_input_digit e) g
  refine ⟨x,xf,ad.elim (fun left => .inl ?_) (fun right => .inr ?_)⟩
  · exact ⟨k,t,s,c,a,z,L,H,L,d,v,gh_martin_cut_code.mpr f,sz,lh,.inl ⟨zero,rfl⟩,left,back,gh_martin_cut_code.mpr e⟩
  · exact ⟨k,t,s,c,a,z,L,H,H,d,v,gh_martin_cut_code.mpr f,sz,lh,.inr ⟨ne,rfl⟩,right,back,gh_martin_cut_code.mpr e⟩

include hw fin words root in
theorem gh_martin_real_partition (real : Baire_d J w R) :
    ∃ Q F o o' G H, Fn0_d D Q F ∧ (∀ s z, Rd_entry_d s z F → GhMartinRouteRow (M := M) w D s z) ∧ (∀ i, ¬ M.mem i o) ∧ (∃ i, M.mem i o') ∧
      M.IsSetInjectionFromTo J G R R ∧ M.IsSetInjectionFromTo J H R R ∧
      (∀ x y, Rd_entry_d x y G ↔ M.mem x R ∧ M.mem y R ∧ GhMartinTransport (M := M) w D F o x y) ∧
      (∀ x y, Rd_entry_d x y H ↔ M.mem x R ∧ M.mem y R ∧ GhMartinTransport (M := M) w D F o' x y) ∧
      (∀ x x' y, Rd_entry_d x y G → ¬ Rd_entry_d x' y H) ∧
      ∀ y, M.mem y R → ∃ x, M.mem x R ∧ (Rd_entry_d x y G ∨ Rd_entry_d x y H) := by
  obtain ⟨Q,F,tab,read⟩ := gh_martin_routing_table Z hw fin words
  obtain ⟨o,empty,ow⟩ := hw.1.1
  obtain ⟨o',os,_⟩ := hw.1.2 o ow
  have ne : ∃ i, M.mem i o' := ⟨o,os.predecessor_mem⟩
  obtain ⟨G,gf,gr⟩ := gh_martin_real_route Z hw fin words root tab read real o
  obtain ⟨H,hf,hr⟩ := gh_martin_real_route Z hw fin words root tab read real o'
  have realf x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  refine ⟨Q,F,o,o',G,H,tab,read,empty,ne,⟨fn0_function_l K gf,?_⟩,⟨fn0_function_l K hf,?_⟩,gr,hr,?_,?_⟩
  · intro x x' y h h'
    obtain ⟨xr,yr,g⟩ := (gr x y).mp h
    obtain ⟨x'r,_,g'⟩ := (gr x' y).mp h'
    exact gh_route_inj Z hw tab read (realf x xr) (realf x' x'r) (realf y yr) g g'
  · intro x x' y h h'
    obtain ⟨xr,yr,g⟩ := (hr x y).mp h
    obtain ⟨x'r,_,g'⟩ := (hr x' y).mp h'
    exact gh_route_inj Z hw tab read (realf x xr) (realf x' x'r) (realf y yr) g g'
  · intro x x' y h h'
    obtain ⟨_,yr,g⟩ := (gr x y).mp h
    exact gh_routes_disjoint Z hw tab read empty ne (realf y yr) g ((hr x' y).mp h').2.2
  · intro y yr
    obtain ⟨x,xf,g⟩ := gh_routes_cover Z hw fin words root tab read empty ne (realf y yr)
    have xr := (real.2 x).mpr (fn0_function_l K xf)
    exact ⟨x,xr,g.elim (fun l => .inl ((gr x y).mpr ⟨xr,yr,l⟩)) (fun r => .inr ((hr x y).mpr ⟨xr,yr,r⟩))⟩

/-- Agreement at every internal coordinate below n, not just at standard coordinates. -/
def GhMartinAgree (n x y : M.Domain) : Prop :=
  ∀ i, M.mem i n → ∀ b, Rd_entry_d i b x ↔ Rd_entry_d i b y

include Z in
private theorem gh_route_move_prefix {n m s x y : M.Domain} (sf : Fn0_d m w s)
    (xf : Fn0_d w w x) (yf : Fn0_d w w y) (mn : M.MemberSubset m n)
    (agree : GhMartinAgree (M := M) n x y) (sx : M.MemberSubset s x) : M.MemberSubset s y := by
  have fs := fn0_function_l K sf
  have r := (ds_restrict_iff_l J fs (fn0_function_l K xf).1).mpr sx
  have ry : M.IsRestrictionOf J s y m := ⟨r.1,fun i b => (r.2 i b).trans
    (and_congr_right fun im => agree i (mn i im) b)⟩
  exact (ds_restrict_iff_l J fs (fn0_function_l K yf).1).mp ry

include Z hw in
private theorem gh_route_move_cut {n x y k t s c a : M.Domain} (nw : M.mem n w) (kn : M.mem k n)
    (xf : Fn0_d w w x) (yf : Fn0_d w w y) (agree : GhMartinAgree (M := M) n x y)
    (e : GhMartinFirstExit (M := M) w D x k t s c a) : GhMartinFirstExit (M := M) w D y k t s c a := by
  have tn : M.MemberSubset t n := fun j jt => ((e.successor j).mp jt).elim
    (fun jk => ((hw.isOrdinal K).mem nw).transitive k kn j jk)
    (fun eq => (Z.1.eq_of_same_members j k eq).symm ▸ kn)
  refine ⟨e.kw,e.tw,e.successor,e.previous,gh_route_move_prefix Z e.previous xf yf
    (fun i ik => tn i ((e.successor i).mpr (.inl ik))) agree e.previous_prefix,e.previous_fixed,
    e.child,gh_route_move_prefix Z e.child xf yf tn agree e.child_prefix,e.child_missing,e.digit,?_⟩
  exact fun j v jt vf vy => e.earlier j v jt vf
    (gh_route_move_prefix Z vf yf xf (fun i ij => tn i (((hw.isOrdinal K).mem e.tw).transitive j jt i ij))
      (fun i h b => (agree i h b).symm) vy)

include Z hw table rows in
theorem gh_martin_route_lipschitz {o n x x' y y' : M.Domain} (nw : M.mem n w)
    (xf : Fn0_d w w x) (x'f : Fn0_d w w x') (same : GhMartinAgree (M := M) n x x')
    (p : GhMartinTransport (M := M) w D F o x y) (q : GhMartinTransport (M := M) w D F o x' y') :
    GhMartinAgree (M := M) n y y' := by
  obtain ⟨k,t,s,c,a,z,L,H,T,d,v,e,sz,tag,h,ad,g,_⟩ := p
  obtain ⟨k',t',s',c',a',z',L',H',T',d',v',e',sz',tag',h',ad',g',_⟩ := q
  have ex := gh_martin_cut_code.mp e
  have ex' := gh_martin_cut_code.mp e'
  by_cases kn : M.mem k n
  · have cut := gh_route_move_cut Z hw nw kn xf x'f same ex
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_routing_cut_eq Z hw x'f cut ex'
    obtain rfl := (fn0_function_l K table).1.2 s z z' sz sz'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    obtain rfl := gh_tag_unique h h'
    obtain ⟨C,L',H',lh,_,split⟩ := gh_split_in_row Z ex.previous ex.successor (rows s z sz)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag lh
    obtain rfl := (gh_tag_inj Z split h).1.1.2 a d d' ad ad'
    intro i hi b
    exact (g i b).trans ((and_congr_right fun _ => or_congr Iff.rfl
      (and_congr Iff.rfl (same i hi b))).trans (g' i b).symm)
  · have k'n : ¬ M.mem k' n := by
      intro kn'
      have cut := gh_route_move_cut Z hw nw kn' x'f xf (fun i hi b => (same i hi b).symm) ex'
      exact kn ((gh_routing_cut_eq Z hw xf cut ex).1 ▸ kn')
    intro i hi b
    have ii : i ≠ k := fun eq => kn (eq ▸ hi)
    have ii' : i ≠ k' := fun eq => k'n (eq ▸ hi)
    have iw := hw.transitive K n nw i hi
    have outside {k d x y} (c : GhMartinChange (M := M) w k d x y) (ik : i ≠ k) :
        Rd_entry_d i b y ↔ Rd_entry_d i b x :=
      ⟨fun yy => ((((c i b).mp yy).2).resolve_left (fun h => ik h.1)).2,
        fun xx => (c i b).mpr ⟨iw,.inr ⟨ik,xx⟩⟩⟩
    exact (outside g ii).trans ((same i hi b).trans (outside g' ii').symm)

include Z hw rows in
theorem gh_martin_route_safe {o x y : M.Domain} (p : GhMartinTransport (M := M) w D F o x y) :
    ∃ k a d, M.mem k w ∧ Rd_entry_d k a x ∧ Rd_entry_d k d y ∧
      GhMartinChange (M := M) w k d x y ∧ (a = d ∨ M.mem a d) ∧
      ((∃ i, M.mem i o) → M.mem a d) ∧
      ∀ n v, M.mem n w → Fn0_d n w v → M.MemberSubset v x → ¬ M.mem v D → M.mem k n := by
  obtain ⟨k,t,s,c,a,z,L,H,T,d,v,e,sz,tag,h,ad,g,f⟩ := p
  have ex := gh_martin_cut_code.mp e
  have ey := gh_martin_cut_code.mp f
  obtain ⟨C,L',H',lh,_,split⟩ := gh_split_in_row Z ex.previous ex.successor (rows s z sz)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag lh
  have nondec : a = d ∨ M.mem a d := by
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact split.low_left a d ad
    · exact .inr (split.low_right a d ad)
  have strict (ne : ∃ i, M.mem i o) : M.mem a d := by
    obtain rfl := (h.resolve_left (fun h => ne.elim fun i io => h.1 i io)).2
    exact split.low_right a d ad
  refine ⟨k,a,d,ex.kw,gh_cut_input_digit ex,gh_cut_input_digit ey,g,nondec,strict,?_⟩
  intro n v nw vf vx miss
  rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem ex.kw) ((hw.isOrdinal K).mem nw) with eq|kn|nk
  · exact (miss (ex.earlier n v (eq ▸ ex.successor.predecessor_mem) vf vx)).elim
  · exact kn
  · exact (miss (ex.earlier n v ((ex.successor n).mpr (.inl nk)) vf vx)).elim

include Z hw in
theorem gh_martin_fixes_neighbourhood {o x y n v : M.Domain} (xf : Fn0_d w w x) (yf : Fn0_d w w y)
    (closed : ∀ p l u, M.mem p D → M.mem l w → Fn0_d l w u → M.MemberSubset u p → M.mem u D)
    (nw : M.mem n w) (vf : Fn0_d n w v) (vd : M.mem v D) (vx : M.MemberSubset v x)
    (route : GhMartinTransport (M := M) w D F o x y) : M.MemberSubset v y := by
  obtain ⟨k,t,s,c,_,_,_,_,_,d,_,e,_,_,_,_,g,_⟩ := route
  have ex := gh_martin_cut_code.mp e
  have no : ¬ M.mem k n := by
    intro kn
    have sub : M.MemberSubset t n := fun j jt => ((ex.successor j).mp jt).elim
      (fun jk => ((hw.isOrdinal K).mem nw).transitive k kn j jk)
      (fun eq => (Z.1.eq_of_same_members j k eq).symm ▸ kn)
    have cs := (ds_restrict_iff_l J (fn0_function_l K ex.child) (fn0_function_l K xf).1).mpr ex.child_prefix
    have vs := (ds_restrict_iff_l J (fn0_function_l K vf) (fn0_function_l K xf).1).mpr vx
    exact ex.child_missing (closed v t c vd ex.tw ex.child
      (ds_prefix_mono_l J (fn0_function_l K ex.child) (fn0_function_l K vf).1 cs vs sub))
  refine gh_route_move_prefix Z vf xf yf (fun _ a => a) (fun i hi b => ?_) vx
  have iw := hw.transitive K n nw i hi
  have ne : i ≠ k := fun eq => no (eq ▸ hi)
  exact ⟨fun q => (g i b).mpr ⟨iw,.inr ⟨ne,q⟩⟩,fun q => ((((g i b).mp q).2).resolve_left (fun h => ne h.1)).2⟩

#print axioms gh_martin_route_lipschitz
#print axioms gh_martin_route_safe
#print axioms gh_martin_fixes_neighbourhood

#print axioms gh_martin_real_partition

#print axioms gh_martin_real_route
end UltimateL.Intro.RankMarker
