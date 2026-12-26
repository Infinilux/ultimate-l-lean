import ColumnZhuInvariantRank
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

set_predicate ZhuPositive / zhuPositive_m (b D C p) in M using J :=
  ⟪∀d ∈ D,∃x ∈ p,∃e ∈ D,rd_entry0_sat_l(x,e,b)∧rd_entry0_sat_l(d,e,C)⟫

set_predicate ZhuCone / zhuCone_m (b D C d p) in M using J :=
  ⟪∀x ∈ p,∃e ∈ D,rd_entry0_sat_l(x,e,b)∧rd_entry0_sat_l(d,e,C)⟫

set_predicate ZhuConeMeasure / zhuConeMeasure_m (D C U) in M using J :=
  ⟪∀A,A ∈ U↔ A ⊆ D∧∃d ∈ D,∀e ∈ D,rd_entry0_sat_l(d,e,C)→e ∈ A⟫

structure ZhuDegreeData {M:Structure.{0}} (Z:M.Models ZF) (R D b C:M.Domain):Prop where
  map:M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) b R D
  onto:M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) b R D
  nonempty:∃d,M.mem d D
  refl:∀d,M.mem d D→Rd_entry_d d d C
  trans:∀d e f,Rd_entry_d d e C→Rd_entry_d e f C→Rd_entry_d d f C
  directed:∀d e,M.mem d D→M.mem e D→∃f,M.mem f D∧Rd_entry_d d f C∧Rd_entry_d e f C

include Z in
theorem zhu_positive_cone_refinement {R D b C d p:M.Domain}
    (B:ZhuDegreeData Z R D b C) (dd:M.mem d D) (pos:ZhuPositive (M:=M) b D C p):
    ∃q,M.MemberSubset q p∧ZhuPositive (M:=M) b D C q∧ZhuCone (M:=M) b D C d q:=by
  obtainₛ q,read := ⟪x ∈ p | ∃e ∈ D,rd_entry0_sat_l(x,e,b)∧rd_entry0_sat_l(d,e,C)⟫
  refine ⟨q,fun x xq=>((read x).mp xq).1,?_,fun x xq=>((read x).mp xq).2⟩
  intro e ed
  obtain ⟨f,fd,df,ef⟩:=B.directed d e dd ed
  obtain ⟨x,xp,g,gd,xg,fg⟩:=pos f fd
  exact ⟨x,(read x).mpr ⟨xp,g,gd,xg,B.trans d f g df fg⟩,g,gd,xg,B.trans e f g ef fg⟩

include Z in
theorem zhu_generic_hits_cone {R D b C d P L:M.Domain} {G:M.Domain→Prop}
    (B:ZhuDegreeData Z R D b C) (dd:M.mem d D)
    (pc:∀p,M.mem p P↔M.MemberSubset p R∧ZhuPositive (M:=M) b D C p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧M.MemberSubset p q)
    (gen:Generic_d M P L P G):
    ∃p,G p∧ZhuCone (M:=M) b D C d p:=by
  obtainₛ Q,qr := ⟪p ∈ P | ZhuCone(b,D,C,d,p)⟫
  obtain ⟨t,tg⟩:=gen.inhabited
  have dense:Dense_d M P L P (fun p=>M.mem p Q) t:=by
    intro p pt
    obtain ⟨q,qp,pos,cone⟩:=zhu_positive_cone_refinement Z B dd ((pc p).mp pt.1).2
    have qP: M.mem q P:=(pc q).mpr ⟨fun x xq=>((pc p).mp pt.1).1 x (qp x xq),pos⟩
    exact ⟨q,⟨qP,fun e=>KP.mem_irrefl_d K P (e ▸ qP),(order q p).mpr ⟨qP,pt.1,qp⟩⟩,
      (qr q).mpr ⟨qP,cone⟩⟩
  obtain ⟨p,pg,pQ⟩:=gen.meets t tg Q dense
  exact ⟨p,pg,((qr p).mp pQ).2⟩

include Z in
theorem zhu_generic_bodies {e:FullMap M E} {R D b C P L:M.Domain} {H:E.Domain}
    (B:ZhuDegreeData Z R D b C)
    (pc:∀p,M.mem p P↔M.MemberSubset p R∧ZhuPositive (M:=M) b D C p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧M.MemberSubset p q)
    (hsub:E.MemberSubset H (e.map P))
    (gen:Generic_d M P L P (fun p=>E.mem (e.map p) H)):
    ZhuGenericBodies e R P H:=by
  refine ⟨hsub,fun p pP=>((pc p).mp pP).1,?_,?_⟩
  · intro p pg
    obtain ⟨d,dd⟩:=B.nonempty
    obtain ⟨x,xp,_,_,_,_⟩:=((pc p).mp (gen.proper p pg).1).2 d dd
    exact ⟨x,xp⟩
  · intro p q pg qg
    obtain ⟨r,rg,rp,rq⟩:=gen.directed p q pg qg
    exact ⟨r,rg,((order r p).mp rp).2.2,((order r q).mp rq).2.2⟩

#print axioms zhu_generic_hits_cone
#print axioms zhu_generic_bodies
end UltimateL.RouteCol
