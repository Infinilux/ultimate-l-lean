import ColumnZhuClassConstantValue
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

include Z ZE in
theorem zhu_class_zero_constant {e:FullMap M E}{w R S D b C μ P L o:M.Domain}{H:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H):
    ∃f,FactorConst R o f∧ZhuClassValue Z e R S o H f (e.map o):=by
  obtain ⟨f,v,fc,cv⟩:=zhu_constant_class_value Z ZE base
    (fun x _ T seed=>la_ordinal_l T (ZF.models_kpi_l Z) seed.transitive (Structure.IsOrdinal.of_no_members base.oe))
  have no t:¬E.mem t v:=by
    intro tv
    obtain ⟨V,F,X,C₀,Q,h,B,sys,fa⟩:=cv
    obtain ⟨g,_,gt⟩:=sys.read.onto t (sys.read.trans v (sys.read.bounds f v fa).2 t tv)
    have body:=zhu_positive_body_law Z base.data base.pc base.order base.gen
    have sub p (pg:E.mem (e.map p) H):=body.sub p (base.gen.proper p pg).1
    obtain ⟨p,pg,hit⟩:=(factor_member_const Z e sys.read gt fa fc sub).mp tv
    obtain ⟨x,xp⟩:=zhu_body_nonempty Z base.real body (base.gen.proper p pg).1
    obtain ⟨u,_,uo⟩:=hit x xp
    exact base.oe u uo
  have eq:v=e.map o:=ZE.1.eq_of_same_members _ _ fun t=>⟨fun tv=>(no t tv).elim,fun to=>by
    obtain ⟨u,uo,_⟩:=(e.full o t).mp to
    exact (base.oe u uo).elim⟩
  exact ⟨f,fc,eq▸cv⟩

#print axioms zhu_class_zero_constant
end UltimateL.RouteCol
