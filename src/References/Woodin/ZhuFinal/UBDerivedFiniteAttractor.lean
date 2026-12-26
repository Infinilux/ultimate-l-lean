import UBDerivedPureSignRows
import ColumnPrikryCountableIntersection
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
open UltimateL.HODSeat.UBScaleSource
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

/- The actual transfinite attractor stabilizes already at the union
of its finite stages for a countably complete ultrafilter. This is
an internal ω-sequence, not an external induction on standard naturals. -/
include Z in
theorem vp_finite_large_attractor {w F X U E B : M.Domain}
    (hw : M.IsOmega w) (ult : Maximal_d (ℳ:=M) X U) (cc : FilterZF.Cc_d w X U)
    (unique : ∀ t q s v,ChoiceNext E t q s→ChoiceNext E t q v→s=v) :
    ∃ P G Q r,M.IsPowerSetOf P F∧M.IsSetFunctionFromTo J G w P∧
      (∀ a C,Rd_entry_d a C G→LargeStep (M:=M) F X U E B G a C)∧
      (∀ t,M.mem t Q↔M.mem t F∧∃ a,M.mem a w∧AttrAt (M:=M) G a t)∧
      RankedULarge Z F X U E B Q w r := by
  have ow := hw.isOrdinal K
  obtain ⟨P,G,pow,gf,law⟩ := large_attractor_stages Z (F:=F) (X:=X) (U:=U) (E:=E) (B:=B) ow
  obtainₛ Q,qr := ⟪t ∈ F | ∃ a ∈ w,AttrAt(G,a,t)⟫
  have sub : M.MemberSubset Q F := fun t tq=>((qr t).mp tq).1
  have total x (xq:M.mem x Q) : ∃ a,M.mem a w∧AttrFirst (M:=M) G a x := by
    obtain ⟨a,aw,ax⟩:=((qr x).mp xq).2
    obtainₛ C,cr := ⟪i ∈ w | AttrAt(G,i,x)⟫
    obtain ⟨i,ic,min⟩:=KP.mem_minimal_exists_d K ⟨a,(cr a).mpr ⟨aw,ax⟩⟩
    obtain ⟨iw,ix⟩:=(cr i).mp ic
    exact ⟨i,iw,ix,fun ⟨j,ji,D,jd,xd⟩=>min j ((cr j).mpr ⟨ow.transitive i iw j ji,D,jd,xd⟩) ji⟩
  have uniq x a b (aw:M.mem a w) (bw:M.mem b w) (ha:AttrFirst (M:=M) G a x) (hb:AttrFirst (M:=M) G b x) : a=b := by
    rcases KP.ordinal_trichotomy_l K (ow.mem aw) (ow.mem bw) with eq|ab|ba
    · exact eq
    · obtain ⟨C,ac,xc⟩:=ha.1; exact (hb.2 ⟨a,ab,C,ac,xc⟩).elim
    · obtain ⟨C,bc,xc⟩:=hb.1; exact (ha.2 ⟨b,ba,C,bc,xc⟩).elim
  obtainₛ (point) r,rf,rr := ⟪x ∈ Q ↦ a ∈ w | AttrFirst(G,a,x)⟫ using J
  case unique =>
    intro x _ a b ha hb
    obtain ⟨C,ac,xc⟩:=ha.1
    obtain ⟨D,bd,xd⟩:=hb.1
    exact uniq x a b (gf.input_mem_of_pairMember ac) (gf.input_mem_of_pairMember bd) ha hb
  case bound =>
    intro x a _ ha
    obtain ⟨C,ac,xc⟩:=ha.1
    exact gf.input_mem_of_pairMember ac
  have first x a (xa:Rd_entry_d x a r) := ((rr x a).mp xa).2
  refine ⟨P,G,Q,r,pow,gf,law,qr,⟨ow,sub,?_,rf,?_,?_⟩⟩
  · intro t tf tb
    obtain ⟨o,_,ow'⟩:=hw.1.1
    obtain ⟨C,cp,oc⟩:=gf.2.2 o ow'
    exact (qr t).mpr ⟨tf,o,ow',C,oc,(law o C oc t).mpr ⟨tf,.inl tb⟩⟩
  · intro t tq nb
    obtain ⟨a,aw,ta⟩:=rf.2.2 t tq
    obtain ⟨C,ac,tc⟩:=(first t a ta).1
    obtain ⟨A,au,ar⟩:=(((law a C ac t).mp tc).2.resolve_left nb).resolve_left (first t a ta).2
    refine ⟨A,au,?_⟩
    intro q s qa sf next
    obtain ⟨_,v,vf,n',b,ba,D,bd,vd⟩:=(ar q).mp qa
    obtain rfl:=unique t q s v next n'
    have sw:M.mem b w:=gf.input_mem_of_pairMember bd
    have sq: M.mem s Q:=(qr s).mpr ⟨sf,b,sw,D,bd,vd⟩
    refine ⟨sq,fun i j ti sj=>?_⟩
    have ie:=rf.1.2 t a i ta ti
    subst i
    rcases KP.ordinal_trichotomy_l K (ow.mem (rf.output_mem_of_pairMember sj)) (ow.mem sw) with eq|jb|bj
    · exact eq.symm ▸ ba
    · exact (ow.mem aw).transitive b ba j jb
    · exact ((first s j sj).2 ⟨b,bj,D,bd,vd⟩).elim
  · intro t tf nt
    obtainₛ (point) h,hf,hr := ⟪n ∈ w ↦ A ∈ U | ∃ C,rd_entry0_sat_l(n,C,G) ∧
       ∀ q,q ∈ A ↔ q ∈ X ∧ ¬∃ s ∈ C,ChoiceNext(E,t,q,s)⟫ using J
    case value =>
      intro n nw
      obtain ⟨C,cP,nc⟩:=gf.2.2 n nw
      obtainₛ A,ar:=⟪q ∈ X | ¬ ∃ s ∈ C,ChoiceNext(E,t,q,s)⟫
      obtainₛ D,dr:=⟪q ∈ X | ∃ s ∈ C,ChoiceNext(E,t,q,s)⟫
      obtain ⟨_,_,_⟩:=hw.1.1
      have au:M.mem A U:=by
        obtain ⟨Y,py⟩:=ZF.exists_powerSet Z X
        rcases maximal_decides_d K py ult (fun q qd=>((dr q).mp qd).1)
          (fun q=>(ar q).trans (and_congr_right fun qx=>not_congr ((dr q).trans (and_iff_right qx)).symm)) with du|au
        · obtain ⟨m,nm,mw⟩:=hw.1.2 n nw
          obtain ⟨C',c'P,mc⟩:=gf.2.2 m mw
          obtainₛ V,vr:=⟪q ∈ X | ∃ s∈F,ChoiceNext(E,t,q,s) ∧ AttrOld(G,m,s)⟫
          have vu:=ult.1.2.2.1 D V du (fun q qd=>by
            obtain ⟨qx,s,sc,next⟩:=(dr q).mp qd
            exact (vr q).mpr ⟨qx,s,(pow C).mp cP s sc,next,n,nm.predecessor_mem,C,nc,sc⟩) (fun q qv=>((vr q).mp qv).1)
          have tc: M.mem t C':=(law m C' mc t).mpr ⟨tf,.inr (.inr ⟨V,vu,vr⟩)⟩
          exact (nt ((qr t).mpr ⟨tf,m,mw,C',mc,tc⟩)).elim
        · exact au
      refine ⟨A,au,⟨C,nc,ar⟩,?_⟩
      intro V h
      obtain ⟨C',nc',vr⟩:=h
      obtain rfl:=gf.1.2 _ _ _ nc nc'
      exact Z.1.eq_of_same_members A V fun q=>(ar q).trans (vr q).symm
    obtainₛ A,ar:=⟪q ∈ X | ∀ n ∈ w,∀ C,rd_entry0_sat_l(n,C,h)→q ∈ C⟫
    have au:=cc_intersection_in_filter Z ult cc hf ar
    refine ⟨A,au,?_⟩
    intro q s qa sf next sq
    obtain ⟨n,nw,C,nc,sc⟩:=((qr s).mp sq).2
    obtain ⟨V,vu,nv⟩:=hf.2.2 n nw
    obtain ⟨C',nc',vr⟩:=((hr n V).mp nv).2
    obtain rfl:=gf.1.2 _ _ _ nc nc'
    exact ((vr q).mp (((ar q).mp qa).2 n nw V nv)).2 ⟨s,sc,next⟩

#print axioms vp_finite_large_attractor
end UltimateL.HODSeat.RelativeDegree.Vopenka
