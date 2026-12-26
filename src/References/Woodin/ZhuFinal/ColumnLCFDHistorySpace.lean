import ColumnLCFDRealColumns
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCHistory / lcHistory_m (θ P H) in M using Z,I,Z.1 :=
  ⟪∃i∈θ,Fn0_d(i,P,H)⟫

theorem history_space (θ P:M.Domain) (oθ:M.IsOrdinal θ):
    ∃X,∀H,M.mem H X↔∃i,M.mem i θ∧M.IsSetFunctionFromTo I H i P:=by
  obtainₛ V,vr:=⟪θ × P⟫ using I
  obtainₛ W,wr:=⟪𝒫(V)⟫
  obtainₛ X,xr:=⟪H∈W | LCHistory(θ,P,H)⟫
  refine ⟨X,fun H=>⟨?_,?_⟩⟩
  · intro h
    obtain ⟨_,i,iθ,ff⟩:=(xr H).mp h
    exact ⟨i,iθ,fn0_function_l K ff⟩
  · rintro ⟨i,iθ,ff⟩
    have sub:M.MemberSubset H V:=by
      intro p ph
      obtain ⟨a,b,pair⟩:=ff.1.1 p ph
      have ent:Rd_entry_d a b H:=⟨p,pair,ph⟩
      exact (vr p).mpr ⟨a,oθ.transitive i iθ a (ff.input_mem_of_pairMember ent),b,ff.output_mem_of_pairMember ent,pair⟩
    exact (xr H).mpr ⟨(wr H).mpr sub,i,iθ,fn0_of_function_l K ff⟩

#print axioms history_space
end UltimateL.RouteCol.LCFD
