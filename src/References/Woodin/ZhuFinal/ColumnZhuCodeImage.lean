import ColumnZhuFactorOmegaAlign
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {M E:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

set_predicate ZhuOnCone / zhuOnCone_m (b D C f S) in M using J :=
  ⟪∃d ∈ D,∀x e,rd_entry0_sat_l(x,e,b)→e ∈ D→rd_entry0_sat_l(d,e,C)→
    ∃v ∈ S,rd_entry0_sat_l(x,v,f)⟫

set_predicate ZhuCodeImage / zhuCodeImage_m (b D C S I δ k T) in M using J :=
  ⟪∀a,a ∈ T↔a ∈ δ∧∃f ∈ I,rd_entry0_sat_l(f,a,k)∧ZhuOnCone(b,D,C,f,S)⟫

include Z in
theorem zhu_code_image_exists (b D C S I δ k:M.Domain):∃T,ZhuCodeImage (M:=M) b D C S I δ k T:=by
  obtainₛ T,tr := ⟪a ∈ δ | ∃f ∈ I,rd_entry0_sat_l(f,a,k)∧ZhuOnCone(b,D,C,f,S)⟫
  exact ⟨T,tr⟩

include Z in
theorem zhu_on_cone_generic {e:FullMap M E} {R D b C U P L f γ S:M.Domain} {H:E.Domain}
    (B:ZhuDegreeData Z R D b C)
    (ul:Maximal_d (ℳ:=M) D U) (cone:ZhuConeMeasure (M:=M) D C U)
    (pc:∀p,M.mem p P↔M.MemberSubset p R∧ZhuPositive (M:=M) b D C p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧M.MemberSubset p q)
    (gen:Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (ff:M.IsSetFunctionFromTo J f R γ) (inv:ZhuInvariant (M:=M) b f):
    ZhuOnCone (M:=M) b D C f S↔
      GroundLarge (fun p=>E.mem (e.map p) H) (fun x=>∃v,Rd_entry_d x v f∧M.mem v S):=by
  obtain ⟨h,hf,fac⟩:=zhu_invariant_factor Z B.map B.onto ff inv
  obtainₛ A,ar := ⟪d ∈ D | ∃v ∈ S,rd_entry0_sat_l(d,v,h)⟫
  have sub:M.MemberSubset A D:=fun d da=>((ar d).mp da).1
  have ae:ZhuOnCone (M:=M) b D C f S↔M.mem A U:=by
    constructor
    · rintro ⟨d,dd,hit⟩
      refine (cone A).mpr ⟨sub,d,dd,fun u ud du=>?_⟩
      obtain ⟨x,xr,xu⟩:=B.onto u ud
      obtain ⟨v,vs,xv⟩:=hit x u xu ud du
      exact (ar u).mpr ⟨ud,v,vs,(fac x u v xu).mp xv⟩
    · intro au
      obtain ⟨_,d,dd,law⟩:=(cone A).mp au
      refine ⟨d,dd,fun x u xu ud du=>?_⟩
      obtain ⟨_,v,vs,uv⟩:=(ar u).mp (law u ud du)
      exact ⟨v,vs,(fac x u v xu).mpr uv⟩
  refine ae.trans ((zhu_generic_degree_large Z B pc order gen ul cone sub).trans ?_)
  constructor
  · rintro ⟨p,pg,hit⟩
    exact ⟨p,pg,fun x xp=>by
      obtain ⟨d,da,xd⟩:=hit x xp
      obtain ⟨_,v,vs,dv⟩:=(ar d).mp da
      exact ⟨v,(fac x d v xd).mpr dv,vs⟩⟩
  · rintro ⟨p,pg,hit⟩
    exact ⟨p,pg,fun x xp=>by
      obtain ⟨d,dd,xd⟩:=B.map.2.2 x (((pc p).mp (gen.proper p pg).1).1 x xp)
      obtain ⟨v,xv,vs⟩:=hit x xp
      exact ⟨d,(ar d).mpr ⟨dd,v,vs,(fac x d v xd).mp xv⟩,xd⟩⟩

#print axioms zhu_code_image_exists
#print axioms zhu_on_cone_generic
end UltimateL.RouteCol
