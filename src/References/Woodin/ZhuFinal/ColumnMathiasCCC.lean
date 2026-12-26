import ColumnHCCounted
import YesMetaZFC.Model.Forcing.CCC.Predense
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem mathias_ccc {w F X U P L : M.Domain}
    (ult : Maximal_d (ℳ:=M) X U)
    (cf : M.CardinalLessOrEqual J F w)
    (pc : ∀ p,M.mem p P ↔ MathiasCondition Z w F X U p)
    (ord : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ MathiasOrder p q) :
    Ccc_d M J w P L P := by
  intro A anti
  obtainₛ (point) f,ff,fr := ⟪p ∈ A ↦ t ∈ F | ∃ C,kpair0_sat_l(p,t,C)⟫ using J
  case value =>
    intro p pa
    obtain ⟨t,C,pair,tree⟩ := (pc p).mp (anti.1 p pa).1
    exact ⟨t,tree.1,⟨C,pair⟩,fun u ⟨D,pd⟩=>(kpair_injective_l M pair pd).1⟩
  have fi : M.IsSetInjectionFromTo J f A F := ⟨ff,fun p q t pt qt=>by
    obtain ⟨pa,C,pair⟩ := (fr p t).mp pt
    obtain ⟨qa,D,qp⟩ := (fr q t).mp qt
    obtain ⟨u,C',up,tc⟩ := (pc p).mp (anti.1 p pa).1
    obtain ⟨v,D',vp,td⟩ := (pc q).mp (anti.1 q qa).1
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair up
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M qp vp
    obtain ⟨B,bt,bc,bd⟩ := mathias_intersection Z ult tc td (fun _ h=>h) tc.2.1
    obtain ⟨r,rp⟩ := J.total t B
    have rm := (pc r).mpr ⟨t,B,rp,bt⟩
    exact anti.2 p q pa qa ⟨r,
      ⟨rm,fun eq=>KP.mem_irrefl_d K P (eq ▸ rm),
        (ord r p).mpr ⟨rm,(anti.1 p pa).1,t,B,t,C,rp,pair,fun _ h=>h,bc⟩⟩,
      (ord r q).mpr ⟨rm,(anti.1 q qa).1,t,B,t,D,rp,qp,fun _ h=>h,bd⟩⟩⟩
  obtain ⟨g,gi⟩ := cf
  exact ZF.exists_compositionInjection Z J fi gi

#print axioms mathias_ccc
end UltimateL.RouteCol
