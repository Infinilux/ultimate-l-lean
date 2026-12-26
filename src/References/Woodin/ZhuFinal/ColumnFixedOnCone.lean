import ColumnFixedOrdinalImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem fixed_on_cone_filter {R S D U f g A γ : M.Domain}
    (deg : RelDegreeSpace R S D) (martin : RelMartin R S D U)
    (fac : VpDegreeFactor (M:=M) R S D f g)
    (_gf : M.IsSetFunctionFromTo J g D γ) :
    VpOnCone (M:=M) R S f A ↔ GroundLarge (fun p=>M.mem p U) (fun d=>∃y,Rd_entry_d d y g∧M.mem y A) := by
  constructor
  · rintro ⟨c,cr,cone⟩
    obtainₛ C,read := ⟪d∈D | ∃y∈A,rd_entry0_sat_l(d,y,g)⟫
    have cu : M.mem C U := (martin C).mpr ⟨fun d dc=>((read d).mp dc).1,c,cr,fun x xr d cx xd=>by
      obtain ⟨y,yA,xy⟩ := cone x xr cx
      have dd := (deg d).mpr ⟨x,xr,xd⟩
      exact (read d).mpr ⟨dd,y,yA,(fac x xr d dd xd y).mp xy⟩⟩
    exact ⟨C,cu,fun d dc=>by obtain ⟨_,y,yA,dy⟩ := (read d).mp dc; exact ⟨y,dy,yA⟩⟩
  · rintro ⟨C,cu,read⟩
    obtain ⟨sub,c,cr,cone⟩ := (martin C).mp cu
    refine ⟨c,cr,fun x xr cx=>?_⟩
    obtain ⟨d,xd⟩ := relative_degree Z R S x
    have dd := (deg d).mpr ⟨x,xr,xd⟩
    obtain ⟨y,dy,yA⟩ := read d (cone x xr d cx xd)
    exact ⟨y,yA,(fac x xr d dd xd y).mpr dy⟩

#print axioms fixed_on_cone_filter
end UltimateL.RouteCol
