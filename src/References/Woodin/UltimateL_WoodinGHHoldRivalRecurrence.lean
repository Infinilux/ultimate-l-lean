import UltimateL_WoodinGHHoldReturn

/-! A rival stays at one elementary source. Global truth is compared at
the actual image of its old assignment, not at a fictitiously fixed name. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 4800000 in
set_predicate GhHoldRivalOffer / ghHoldRivalOffer_m (H w C Y q y a b z) in M using Z, Z.1, K, J :=
  ⟪∃ N ∈ H, ∃ h ∈ H, Formula.satisfies_isTransitive_iff(N) ∧ Y ∈ N ∧ a ∈ N ∧
    Formula.satisfies_isOrdinal_iff(q) ∧ GhEchoElem(w,Y,N,h) ∧
    rd_entry0_sat_l(q,q,h) ∧ rd_entry0_sat_l(y,y,h) ∧ rd_entry0_sat_l(w,w,h) ∧
    rd_entry0_sat_l(C,C,h) ∧ (∀ t ∈ C, rd_entry0_sat_l(t,t,h)) ∧ rd_entry0_sat_l(b,z,h)⟫

set_option maxHeartbeats 4800000 in
set_predicate GhHoldRivalXTrue / ghHoldRivalXTrue_m
    (H w C Y q y W P Sx m F r b) in M using Z, Z.1, K, J :=
  ⟪∀ a ∈ H, ∃ z ∈ P, GhHoldRivalOffer(H,w,C,Y,q,y,a,b,z) ∧
    Ssat_d(W,Sx,P,F,m,r,z)⟫

set_option maxHeartbeats 4800000 in
set_predicate GhHoldRivalXFalse / ghHoldRivalXFalse_m
    (H w C Y q y W P Sx m F r b) in M using Z, Z.1, K, J :=
  ⟪∀ a ∈ H, ∃ z ∈ P, GhHoldRivalOffer(H,w,C,Y,q,y,a,b,z) ∧
    ¬Ssat_d(W,Sx,P,F,m,r,z)⟫

variable {H w C Y q y T x α V E U D W P m F k g cy Sy Hy cx Sx Hx : M.Domain}

private theorem gh_hold_rival_offer_iff {a b z : M.Domain}
    (hc : ∀ a, M.mem a H ↔ Kh_counted_d w a) :
    GhHoldRivalOffer Z H w C Y q y a b z ↔
      ∃ N h, Kh_counted_d w N ∧ Kh_counted_d w h ∧
        GhEchoArrow Z true w y C Y q a N q h ∧ Rd_entry_d b z h := by
  constructor
  · rintro ⟨N,NH,h,hH,tn,yn,an,oq,el,eq,ey,ew,ec,keep,eb⟩
    exact ⟨N,h,(hc N).mp NH,(hc h).mp hH,⟨tn,yn,an,oq,rfl,el,eq,ey,ew,ec,keep⟩,eb⟩
  · rintro ⟨N,h,nH,hh,⟨tn,yn,an,oq,_,el,eq,ey,ew,ec,keep⟩,eb⟩
    exact ⟨N,(hc N).mpr nH,h,(hc h).mpr hh,tn,yn,an,oq,el,eq,ey,ew,ec,keep,eb⟩

private theorem gh_hold_rival_nor_case {r b d i j : M.Domain}
    (hw : M.IsOmega w) (hc : ∀ a, M.mem a H ↔ Kh_counted_d w a)
    (src : GhHoldTable Z Y w U D m F cy Sy Hy)
    (dst : GhHoldTable Z T w W P m F cx Sx Hx)
    (bd : M.mem b D) (op : Sop_d J 2 d i j) (rd : Rd_entry_d r d F) :
    ((Ssat_d J U Sy D F m r b ∧ GhHoldRivalXFalse Z H w C Y q y W P Sx m F r b) ∨
     (¬Ssat_d J U Sy D F m r b ∧ GhHoldRivalXTrue Z H w C Y q y W P Sx m F r b)) →
    ∃ l, (l = i ∨ l = j) ∧
      ((Ssat_d J U Sy D F m l b ∧ GhHoldRivalXFalse Z H w C Y q y W P Sx m F l b) ∨
       (¬Ssat_d J U Sy D F m l b ∧ GhHoldRivalXTrue Z H w C Y q y W P Sx m F l b)) := by
  classical
  obtain ⟨_,_,_,pr,_,ev⟩ := gh_hold_contents Z src
  obtain ⟨_,_,_,_,_,ev'⟩ := gh_hold_contents Z dst
  intro bad
  rcases bad with ⟨yes,xno⟩ | ⟨no,xyes⟩
  · have neither := (ssat_nor_l J Z pr ev rd op bd).mp yes
    have some z (zp : M.mem z P) (nz : ¬ Ssat_d J W Sx P F m r z) :
        Ssat_d J W Sx P F m i z ∨ Ssat_d J W Sx P F m j z :=
      Classical.byContradiction fun h => nz ((ssat_nor_l J Z pr ev' rd op zp).mpr h)
    have split : GhHoldRivalXTrue Z H w C Y q y W P Sx m F i b ∨
        GhHoldRivalXTrue Z H w C Y q y W P Sx m F j b := by
      by_cases il : GhHoldRivalXTrue Z H w C Y q y W P Sx m F i b
      · exact .inl il
      by_cases jl : GhHoldRivalXTrue Z H w C Y q y W P Sx m F j b
      · exact .inr jl
      exfalso
      have block l (fail : ¬ GhHoldRivalXTrue Z H w C Y q y W P Sx m F l b) :
          ∃ a, M.mem a H ∧ ∀ z, M.mem z P → GhHoldRivalOffer Z H w C Y q y a b z →
            ¬ Ssat_d J W Sx P F m l z :=
        Classical.byContradiction fun no => fail (by
          intro a ah
          exact Classical.byContradiction fun none =>
            no ⟨a,ah,fun z zp hz hit => none ⟨z,zp,hz,hit⟩⟩)
      obtain ⟨a,ah,ic⟩ := block i il
      obtain ⟨a',a'h,jc⟩ := block j jl
      obtain ⟨o,to,so,ao,a'o⟩ := gh_hull_support Z hw ((hc a).mp ah) ((hc a').mp a'h)
      have oh := (hc o).mpr (gh_counted_subset Z hw to so (show M.MemberSubset o o from fun _ => id))
      obtain ⟨z,zp,hz,nz⟩ := xno o oh
      obtain ⟨N,h,nh,hh,⟨tn,yn,on,oq,shift,el,eq,ey,ew,ec,keep⟩,bz⟩ :=
        (gh_hold_rival_offer_iff Z hc).mp hz
      have offer a (an : M.mem a N) : GhHoldRivalOffer Z H w C Y q y a b z :=
        (gh_hold_rival_offer_iff Z hc).mpr
          ⟨N,h,nh,hh,⟨tn,yn,an,oq,shift,el,eq,ey,ew,ec,keep⟩,bz⟩
      rcases some z zp nz with hi | hj
      · exact ic z zp (offer a (tn o on a ao)) hi
      exact jc z zp (offer a' (tn o on a' a'o)) hj
    rcases split with li | lj
    · exact ⟨i,.inl rfl,.inr ⟨fun h => neither (.inl h),li⟩⟩
    exact ⟨j,.inr rfl,.inr ⟨fun h => neither (.inr h),lj⟩⟩
  have one : Ssat_d J U Sy D F m i b ∨ Ssat_d J U Sy D F m j b :=
    Classical.byContradiction fun h => no ((ssat_nor_l J Z pr ev rd op bd).mpr h)
  have keep l (edge : l = i ∨ l = j) : GhHoldRivalXFalse Z H w C Y q y W P Sx m F l b := by
    intro a ah
    obtain ⟨z,zp,hz,xz⟩ := xyes a ah
    exact ⟨z,zp,hz,fun hit =>
      (ssat_nor_l J Z pr ev' rd op zp).mp xz (edge.elim (fun e => .inl (e ▸ hit)) (fun e => .inr (e ▸ hit)))⟩
  exact one.elim (fun hi => ⟨i,.inl rfl,.inl ⟨hi,keep i (.inl rfl)⟩⟩)
    (fun hj => ⟨j,.inr rfl,.inl ⟨hj,keep j (.inr rfl)⟩⟩)

variable (hw : M.IsOmega w) (hc : ∀ a, M.mem a H ↔ Kh_counted_d w a)
variable (tt : M.TransitiveSet T) (inside : ∀ a, Kh_counted_d w a → M.mem a T)
variable (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
variable (yh : Kh_counted_d w Y) (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y) (cyMem : M.mem C Y)
variable (base : GhCutFrame Z C w q x α V E) (rival : GhCutFrame Z Y w q y α U D)
variable (trueFrame : GhCutFrame Z T w q x α W P)
variable (tape : GhExitTape Z w q x α V m F k g)
variable (src : GhHoldTable Z Y w U D m F cy Sy Hy) (dst : GhHoldTable Z T w W P m F cx Sx Hx)

include hw hc tt inside tc rc yh ty ry cyMem base rival trueFrame tape src in
private theorem gh_hold_rival_replay {a b z : M.Domain}
    (reply : GhHoldRivalOffer Z H w C Y q y a b z) :
    ∃ N h V' E' c' S' H',
      Kh_counted_d w N ∧ Kh_counted_d w h ∧ GhEchoArrow Z true w y C Y q a N q h ∧
      GhHullMap Z w N C Y h ∧ Rd_closed_d N ∧ Rd_entry_d b z h ∧
      (∀ i, M.mem i w → Rd_entry_d i i h) ∧
      Rd_entry_d U V' h ∧ GhHoldTable Z N w V' E' m F c' S' H' ∧
      GhHoldTransfer Z h m F U Sy D V' S' E' ∧
      M.MemberSubset V' W ∧ M.MemberSubset E' P ∧ GhStableSpace Z w V' E' := by
  obtain ⟨N,h,nh,hh,arrow,bz⟩ := (gh_hold_rival_offer_iff Z hc).mp reply
  have step := arrow
  obtain ⟨tn,_,_,_,_,el,_,_,fw,_,keep⟩ := arrow
  have lift : GhHullMap Z w N C Y h := ⟨ty,gh_thin_small Z hw yh,ty C cyMem,keep,el⟩
  have wy := (gh_hold_domain Z rival).1
  have source := (gh_cut_frames Z ty ry hw wy).mpr ⟨α,U,D,rival⟩
  let p : Formula 1 2 := .conj ghMoveRud decode
  have cl : p.FreeClosed := ⟨gh_move_rud_closed,decode_closed⟩
  have root : GhMovePoint (M:=M) p Y q y := (gh_move_with_rud Z decode ty).mpr ⟨ry,source⟩
  obtain ⟨rn,dec⟩ := (gh_move_with_rud Z decode tn).mp
    (gh_echo_image Z hw p cl true yh ty cyMem step root)
  have wn := (gh_echo_elem_inj Z el).1.output_mem_of_pairMember fw
  obtain ⟨β,V',E',nf⟩ := (gh_cut_frames Z tn rn hw wn).mp dec
  obtain rfl := gh_move_height Z base nf
  obtain ⟨c',S',H',tab⟩ := gh_hold_table Z hw tn rn nf tape
  have uv := gh_hold_levels Z hw lift ry tn rn base rival nf
  have wb := (gh_hold_domain Z base).1
  obtain ⟨inc,de,stable,_⟩ := gh_hold_nested Z tn rn tt (tt N (inside N nh)) nf trueFrame
  exact ⟨N,h,V',E',c',S',H',nh,hh,step,lift,rn,bz,fun i iw => keep i (tc w wb i iw),uv,tab,
    gh_hold_transfer Z hw lift ry tn rn tc rc wb src tab uv,inc,de,stable⟩

include hw hc tt inside tc rc yh ty ry cyMem base rival trueFrame tape src dst in
set_option maxHeartbeats 5200000 in
private theorem gh_hold_rival_y_exists {r b d i j : M.Domain}
    (rm : M.mem r m) (bd : M.mem b D) (op : Sop_d J 3 d i j)
    (rd : Rd_entry_d r d F) (iw : M.mem i w) (jr : M.mem j r)
    (yes : Ssat_d J U Sy D F m r b) (no : GhHoldRivalXFalse Z H w C Y q y W P Sx m F r b) :
    ∃ b', M.mem b' D ∧ Ssat_d J U Sy D F m j b' ∧
      GhHoldRivalXFalse Z H w C Y q y W P Sx m F j b' := by
  obtain ⟨_,_,_,pr,_,ev⟩ := gh_hold_contents Z src
  obtain ⟨_,_,_,_,_,ev'⟩ := gh_hold_contents Z dst
  have jm := pr.2.1.1.transitive r rm j jr
  obtain ⟨v,b',vu,up,hit⟩ := (ssat_exists_l J Z pr ev rd op bd).mp yes
  have b'd := gh_hold_sat_mem Z pr ev jm hit
  refine ⟨b',b'd,hit,?_⟩
  intro a ah
  obtain ⟨z,zp,offer,xno⟩ := no a ah
  obtain ⟨N,h,V',E',c',S',H',nh,hh,step,lift,rn,bz,fix,uv,tab,read,inc,de,_⟩ :=
    gh_hold_rival_replay Z hw hc tt inside tc rc yh ty ry cyMem base rival trueFrame tape src offer
  obtain ⟨v',z',hv,hz,vV,tup,_⟩ :=
    gh_hold_witness Z hw lift ry step.1 rn src read uv jm (fix i iw) bz vu up hit
  have z'E := (read j jm b' b'd z' hz).1
  refine ⟨z',de z' z'E,(gh_hold_rival_offer_iff Z hc).mpr ⟨N,h,nh,hh,step,hz⟩,?_⟩
  exact fun fail => xno ((ssat_exists_l J Z pr ev' rd op zp).mpr ⟨v',z',inc v' vV,tup,fail⟩)


include hw hc tt inside tc rc yh ty ry cyMem base rival trueFrame tape src dst in
set_option maxHeartbeats 5200000 in
private theorem gh_hold_rival_atom {a r b z d i j : M.Domain}
    (rm : M.mem r m) (bd : M.mem b D) (zp : M.mem z P)
    (rd : Rd_entry_d r d F) (atom : Sop_d J 0 d i j ∨ Sop_d J 1 d i j)
    (offer : GhHoldRivalOffer Z H w C Y q y a b z) :
    Ssat_d J U Sy D F m r b ↔ Ssat_d J W Sx P F m r z := by
  obtain ⟨N,h,V',E',c',S',H',_,_,_,_,_,bz,_,_,tab,read,inc,_,stable⟩ :=
    gh_hold_rival_replay Z hw hc tt inside tc rc yh ty ry cyMem base rival trueFrame tape src offer
  obtain ⟨ze,yz⟩ := read r rm b bd z bz
  obtain ⟨_,_,_,pr,sm,ev⟩ := gh_hold_contents Z tab
  obtain ⟨_,_,_,_,sn,ev'⟩ := gh_hold_contents Z dst
  apply yz.trans
  rcases atom with op | op
  · rw [ssat_op_l J Z pr ev rd 0 op z,ssat_op_l J Z pr ev' rd 0 op z,
      and_iff_right ze,and_iff_right zp]
    change (∃ u v, M.PairMember J i u z ∧ M.PairMember J j v z ∧ M.PairMember J u v S') ↔
      ∃ u v, M.PairMember J i u z ∧ M.PairMember J j v z ∧ M.PairMember J u v Sx
    apply exists_congr
    intro u
    apply exists_congr
    intro v
    apply and_congr_right
    intro iu
    apply and_congr_right
    intro jv
    have uv := (stable z ze).1.output_mem_of_pairMember iu
    have vv := (stable z ze).1.output_mem_of_pairMember jv
    exact ⟨fun h => (sn.2 u v).mpr ⟨inc u uv,inc v vv,((sm.2 u v).mp h).2.2⟩,
      fun h => (sm.2 u v).mpr ⟨uv,vv,((sn.2 u v).mp h).2.2⟩⟩
  · rw [ssat_op_l J Z pr ev rd 1 op z,ssat_op_l J Z pr ev' rd 1 op z,
      and_iff_right ze,and_iff_right zp]
    rfl

set_option maxHeartbeats 5000000 in
/-- Actual signed disagreement with the fixed first rival. Opposite
global signs must occur beyond every challenge at genuine image assignments. -/
set_predicate GhHoldRivalBad / ghHoldRivalBad_m
    (H w C Y q y U D Sy W P Sx m F r b) in M using Z, J :=
  ⟪b ∈ D ∧ ((Ssat_d(U,Sy,D,F,m,r,b) ∧ GhHoldRivalXFalse(H,w,C,Y,q,y,W,P,Sx,m,F,r,b)) ∨
    (¬Ssat_d(U,Sy,D,F,m,r,b) ∧ GhHoldRivalXTrue(H,w,C,Y,q,y,W,P,Sx,m,F,r,b)))⟫

include hw hc tt inside tc rc yh ty ry cyMem base rival trueFrame tape src dst in
set_option maxHeartbeats 5600000 in
/-- Foundation applied to the actual internal set of recurring disagreements.
An atomic, NOR, or y-positive existential row cannot be minimal. What
remains is precisely an x-positive existential at the varying echo images,
with no smaller recurring disagreement at any assignment in the same Y. -/
theorem gh_hold_rival_minimum
    (seed : ∃ r b, M.mem r m ∧ GhHoldRivalBad Z H w C Y q y U D Sy W P Sx m F r b) :
    ∃ r b d i j, M.mem r m ∧ M.mem b D ∧ Rd_entry_d r d F ∧ Sop_d J 3 d i j ∧
      M.mem i w ∧ M.mem j r ∧ ¬Ssat_d J U Sy D F m r b ∧
      GhHoldRivalXTrue Z H w C Y q y W P Sx m F r b ∧
      ∀ l b', M.mem l r → ¬GhHoldRivalBad Z H w C Y q y U D Sy W P Sx m F l b' := by
  classical
  obtainₛ Q,read := ⟪r ∈ m | ∃ b, ghHoldRivalBad_sat_l(H,w,C,Y,q,y,U,D,Sy,W,P,Sx,m,F,r,b)⟫ using J
  obtain ⟨s,u,sm,su⟩ := seed
  obtain ⟨r,rQ,minimal⟩ := KP.mem_minimal_exists_d K ⟨s,(read s).mpr ⟨sm,u,su⟩⟩
  obtain ⟨rm,b,bd,bad⟩ := (read r).mp rQ
  obtain ⟨_,_,_,pr,_,_⟩ := gh_hold_contents Z src
  have low l b' (lr : M.mem l r) : ¬ GhHoldRivalBad Z H w C Y q y U D Sy W P Sx m F l b' :=
    fun h => minimal l ((read l).mpr ⟨pr.2.1.1.transitive r rm l lr,b',h⟩) lr
  obtain ⟨d,rd⟩ := (pr.2.1.2.2 r).mp rm
  have atom {i j} (op : Sop_d J 0 d i j ∨ Sop_d J 1 d i j) : False := by
    have yn := (hc Y).mpr yh
    rcases bad with ⟨yes,no⟩ | ⟨no,yes⟩
    · obtain ⟨z,zp,off,miss⟩ := no Y yn
      exact miss ((gh_hold_rival_atom Z hw hc tt inside tc rc yh ty ry cyMem base rival
        trueFrame tape src dst rm bd zp rd op off).mp yes)
    obtain ⟨z,zp,off,hit⟩ := yes Y yn
    exact no ((gh_hold_rival_atom Z hw hc tt inside tc rc yh ty ry cyMem base rival
      trueFrame tape src dst rm bd zp rd op off).mpr hit)
  rcases pr.2.2 r d rd with ⟨i,j,op,_,_⟩ | ⟨i,j,op,_,_⟩ |
      ⟨i,j,op,ir,jr⟩ | ⟨i,j,op,iw,jr⟩
  · exact (atom (.inl op)).elim
  · exact (atom (.inr op)).elim
  · obtain ⟨l,edge,h⟩ := gh_hold_rival_nor_case Z hw hc src dst bd op rd bad
    exact (low l b (edge.elim (fun e => e.symm ▸ ir) (fun e => e.symm ▸ jr)) ⟨bd,h⟩).elim
  rcases bad with ⟨yes,no⟩ | ⟨no,yes⟩
  · obtain ⟨b',b'D,yj,xj⟩ := gh_hold_rival_y_exists Z hw hc tt inside tc rc yh ty ry cyMem
      base rival trueFrame tape src dst rm bd op rd iw jr yes no
    exact (low j b' jr ⟨b'D,.inl ⟨yj,xj⟩⟩).elim
  exact ⟨r,b,d,i,j,rm,bd,rd,op,iw,jr,no,yes,low⟩

#print axioms gh_hold_rival_minimum


set_option maxHeartbeats 5000000 in
/-- The decoder's root assignment is internal to the old frame and is
read at the same literal value in every larger frame of the same code. -/
private theorem gh_hold_rival_root_rows
    (hw : M.IsOmega w) (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (base : GhCutFrame Z C w q x α V E) :
    ∃ m F k g, GhExitTape Z w q x α V m F k g ∧ M.mem k m ∧ M.mem g E ∧
      ∀ N y U D, M.TransitiveSet N → Rd_closed_d N → M.MemberSubset C N →
        GhCutFrame Z N w q y α U D →
        ∃ c S A, GhHoldTable Z N w U D m F c S A ∧ M.mem g D ∧
          (Ssat_d J U S D F m k g ↔ y = x) := by
  have old := base
  obtain ⟨z,p,t,e,a,s,wc,xc,vc,_,zα,qp,scode,seq,zero,ex,space,loc,_⟩ := gh_move_trace Z tc rc base
  obtain ⟨c,S,n,f,g,m,F,k,A,L,_,_,nc,fc,gc,_,_,_,_,_,_,xu,nw,par,fill,up,prog,tab,lk,lg⟩ := loc
  have ge := gh_hold_sat_mem Z prog.2.1 tab prog.2.2 ((ssat_value_l J Z tab lk g).mpr lg)
  refine ⟨m,F,k,g,⟨z,p,t,e,a,s,n,f,zα,qp,scode,seq,zero,nw,par,fill,up,prog⟩,prog.2.2,ge,?_⟩
  intro N y U D tn rn cn fr
  obtain ⟨vu,ed,_,_⟩ := gh_hold_nested Z tc rc tn cn old fr
  obtain ⟨z',p',t',e',a',s',wn,_,un,_,zα',qp',scode',seq',zero',e'u,space',
    loc',only⟩ := gh_move_trace Z tn rn fr
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z qp qp'
  obtain rfl := (oc_pair_injective_l J Z zα zα').2
  obtain rfl := sc_num_injective_l J Z hw scode scode'
  obtain rfl := oc_seq_injective_l J Z hw seq seq'
  obtain rfl := Z.1.eq_of_same_members e e' fun v => iff_of_false (zero v) (zero' v)
  obtain ⟨c',S',n',f',g',m',F',k',A',L',cc',sc',_,_,_,mc',Fc',kc',Ac',Lc',sm',_,
    _,par',fill',up',prog',tbl,lk',lg'⟩ := loc'
  obtain ⟨rfl,rfl,rfl⟩ := sformula_unique_l J Z.1 prog prog'
  refine ⟨c',S',A',⟨wn,un,space',cc',sc',mc',Fc',Ac',prog.2.1,sm',tbl⟩,ed g ge,?_⟩
  constructor
  · intro row
    have yes := (ssat_value_l J Z tbl lk' g).mp row
    have localX : GhFixedLocal Z N w U e a s x D :=
      ⟨c',S',n,f,g,m,F,k,A',L',cc',sc',cn n nc,cn f fc,cn g gc,mc',Fc',kc',Ac',Lc',
        sm',vu x xu,nw,par.mono_target_l J vu,fill,up,prog,tbl,lk',yes⟩
    exact (only x (cn x xc) localX).symm
  intro eq
  subst y
  have nn := (fn0_of_function_l K par).domain_eq_l Z.1 (fn0_of_function_l K par')
  subst n'
  obtain rfl := senv_fill_unique_l J Z.1 fill fill'
  obtain rfl := senv_update_unique_l J Z.1 up up'
  exact (ssat_value_l J Z tbl lk' g).mpr lg'

variable {R θ I f g₀ : M.Domain} (φ : Formula 1 2) (cl : φ.FreeClosed)
variable (gap : GhIndexedGap Z w R θ I x f g₀) (wide : GhThinWide Z w R x)

include cl gap wide in
set_option maxHeartbeats 5800000 in
/-- Start the recurring disagreement with the actual decoder input x.
Every rival echo fixes this literal root assignment, since it is already
in the original support C. The descent itself does not require later
updated assignments to be fixed. -/
theorem gh_hold_rival_competition
    (oq : M.IsOrdinal q) (qh : Kh_counted_d w q)
    (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
    (inside : ∀ a, Kh_counted_d w a → M.mem a T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x)
    (ch : Kh_counted_d w C) (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (base : GhCutFrame Z C w q x α V E) (L : M.Domain) (small : M.CardinalLessOrEqual J L w) :
    ∃ H y Y U D W P m F k g cy Sy Hy cx Sx Hx r b d i j,
      (∀ a, M.mem a H ↔ Kh_counted_d w a) ∧ M.mem y R ∧ ¬M.mem y L ∧ ¬Od_d y ∧
      Kh_counted_d w Y ∧ M.TransitiveSet Y ∧ Rd_closed_d Y ∧ M.mem C Y ∧
      GhCutFrame Z Y w q y α U D ∧ GhMovePoint (M:=M) φ Y q y ∧
      GhCutFrame Z T w q x α W P ∧ GhExitTape Z w q x α V m F k g ∧
      GhHoldTable Z Y w U D m F cy Sy Hy ∧ GhHoldTable Z T w W P m F cx Sx Hx ∧
      M.mem r m ∧ M.mem b D ∧ Rd_entry_d r d F ∧ Sop_d J 3 d i j ∧
      M.mem i w ∧ M.mem j r ∧ ¬Ssat_d J U Sy D F m r b ∧
      GhHoldRivalXTrue Z H w C Y q y W P Sx m F r b ∧
      ∀ l b', M.mem l r → ¬GhHoldRivalBad Z H w C Y q y U D Sy W P Sx m F l b' := by
  have hw := gap.real.1
  obtain ⟨H,hc⟩ := gh_hc_exists Z gap.dc gap.real
  obtain ⟨_,rivals⟩ := gh_echo_rivals Z φ cl true gap wide oq qh oq
    (show GhRichParam (M:=M) true w q q from rfl) tt rt inside root test
  obtain ⟨y,yr,out,non,ys⟩ := rivals L small
  have ne : y ≠ x := fun eq => non (eq.symm ▸ gap.od)
  obtain ⟨Y,q',yh,ty,cy,wy,_,_,eq,_,ry,yhit,ypass,more⟩ := ys C ch
  have qr : q' = q := eq qh
  subst q'
  obtain ⟨β,U,D,rival⟩ := (gh_cut_frames Z ty ry hw wy).mp yhit
  obtain rfl := gh_move_height Z base rival
  have wc := (gh_hold_domain Z base).1
  have wt := tt C (inside C ch) w wc
  obtain ⟨β,W,P,global⟩ := (gh_cut_frames Z tt rt hw wt).mp root
  obtain rfl := gh_move_height Z base global
  obtain ⟨m,F,k,g,tape,km,ge,rows⟩ := gh_hold_rival_root_rows Z hw tc rc base
  obtain ⟨cy',Sy,Hy,yTable,gd,truthY⟩ := rows Y y U D ty ry (ty C cy) rival
  obtain ⟨cx,Sx,Hx,xTable,gp,truthX⟩ := rows T x W P tt rt (tt C (inside C ch)) global
  have gc := tc E (gh_hold_domain Z base).2.2.2.2.1 g ge
  have yes : GhHoldRivalXTrue Z H w C Y q y W P Sx m F k g := by
    intro a ah
    obtain ⟨N,s,h,nh,hh,arrow,_,_,_⟩ := more a ((hc a).mp ah)
    have same : s = q := arrow.2.2.2.2.1
    subst s
    have gg := arrow.2.2.2.2.2.2.2.2.2.2 g gc
    exact ⟨g,gp,(gh_hold_rival_offer_iff Z hc).mpr ⟨N,h,nh,hh,arrow,gg⟩,truthX.mpr rfl⟩
  have seed : ∃ r b, M.mem r m ∧ GhHoldRivalBad Z H w C Y q y U D Sy W P Sx m F r b :=
    ⟨k,g,km,gd,.inr ⟨fun h => ne (truthY.mp h),yes⟩⟩
  obtain ⟨r,b,d,i,j,state⟩ := gh_hold_rival_minimum Z hw hc tt inside tc rc yh ty ry cy
    base rival global tape yTable xTable seed
  exact ⟨H,y,Y,U,D,W,P,m,F,k,g,cy',Sy,Hy,cx,Sx,Hx,r,b,d,i,j,hc,yr,out,non,yh,ty,ry,cy,
    rival,ypass,global,tape,yTable,xTable,state⟩

#print axioms gh_hold_rival_competition

end UltimateL.Intro.RankMarker
