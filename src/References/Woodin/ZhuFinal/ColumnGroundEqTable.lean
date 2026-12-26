import ColumnCountablePosetGeneric
import YesMetaZFC.Model.Forcing.Names.ActualValuation
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate AtomicEqRow / atomicEqRow_m (P T b a c A) in M using Z.1 :=
  ⟪∀ p,p ∈ A ↔ p ∈ P ∧ eq_force_sat_l(P,T,b,p,a,c)⟫

theorem ground_eq_table {P T b S : M.Domain} :
    ∃ X D B, M.IsCartesianProduct J X S S ∧ M.IsSetFunctionFromTo J D X B ∧
      ∀ a c p,M.mem a S → M.mem c S →
      (Eq_force_d M P T b p a c ∧ M.mem p P ↔
      ∃ u A,KPair_d M u a c ∧ Rd_entry_d u A D ∧ M.mem p A) := by
  obtainₛ X,prod := ⟪S × S⟫ using J
  obtainₛ B,bp := ⟪𝒫(P)⟫
  obtainₛ (point) D,df,read := ⟪u ∈ X ↦ A ∈ B | ∃ a ∈ S, ∃ c ∈ S,
    kpair0_sat_l(u,a,c) ∧ AtomicEqRow(P,T,b,a,c,A)⟫ using J
  case value =>
    intro u ux
    obtain ⟨a,as,c,cs,uc⟩ := (prod u).mp ux
    obtainₛ A,ar := ⟪p ∈ P | eq_force_sat_l(P,T,b,p,a,c)⟫
    have law : AtomicEqRow P T b a c A := fun p=>(ar p)
    refine ⟨A,(bp A).mpr (fun p pa=>((ar p).mp pa).1),⟨a,as,c,cs,uc,law⟩,?_⟩
    rintro C ⟨a',as',c',cs',uc',law'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M uc uc'
    exact Z.1.eq_of_same_members A C (fun p=>(law p).trans (law' p).symm)
  refine ⟨X,D,B,prod,df,fun a c p as cs=>?_⟩
  constructor
  · intro ⟨force,pp⟩
    obtain ⟨u,uc⟩ := J.total a c
    have ux := (prod u).mpr ⟨a,as,c,cs,uc⟩
    obtain ⟨A,ab,ua⟩ := df.2.2 u ux
    obtain ⟨_,a',as',c',cs',uc',law⟩ := (read u A).mp ua
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M uc uc'
    exact ⟨u,A,uc,ua,(law p).mpr ⟨pp,force⟩⟩
  · rintro ⟨u,A,uc,ua,pa⟩
    obtain ⟨_,a',as',c',cs',uc',law⟩ := (read u A).mp ua
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M uc uc'
    exact ⟨((law p).mp pa).2,((law p).mp pa).1⟩
#print axioms ground_eq_table
end UltimateL.RouteCol
