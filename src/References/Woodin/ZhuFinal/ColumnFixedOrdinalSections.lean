import ColumnFixedDegreeRankMap
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem fixed_ordinal_sections {R V X γ Y : M.Domain}
    (γV : M.MemberSubset γ V)
    (secs : M.IsFunctionSpace J X R V)
    (space : M.IsFunctionSpace J Y R γ) : M.MemberSubset Y X := by
  intro f fy
  have ff := (space f).mp fy
  have ffV : Fn0_d R V f := by
    refine ⟨?_,?_⟩
    · intro z zf
      obtain ⟨x,xr,y,yg,p,q,px,qxy,pz⟩ := (fn0_of_function_l K ff).1 z zf
      exact ⟨x,xr,y,γV y yg,p,q,px,qxy,pz⟩
    · refine ⟨?_,?_⟩
      · intro x xr
        obtain ⟨y,yg,xy⟩ := (fn0_of_function_l K ff).2.1 x xr
        exact ⟨y,γV y yg,xy⟩
      · intro x xr y yV z zV xy xz
        exact ff.1.2 x y z xy xz
  exact (secs f).mpr (fn0_function_l K ffV)

theorem fixed_truncate_section {R V X γ Y o f p : M.Domain}
    (og : M.mem o γ) (secs : M.IsFunctionSpace J X R V) (space : M.IsFunctionSpace J Y R γ)
    (fx : M.mem f X) (sub : M.MemberSubset p R)
    (hit : ∀ x,M.mem x p → ∃ y,M.mem y γ ∧ Rd_entry_d x y f) :
    ∃g,M.mem g Y ∧ ∀ x,M.mem x p→∃ y,Rd_entry_d x y f ∧ Rd_entry_d x y g := by
  have ff := (secs f).mp fx
  obtainₛ (point) g,gf,gr := ⟪x ∈ R ↦ y ∈ γ | (x∈p ∧ rd_entry0_sat_l(x,y,f)) ∨ (x∉p ∧ y=o)⟫ using J
  case value =>
    intro x xr
    by_cases xp : M.mem x p
    · obtain ⟨y,yg,xy⟩ := hit x xp
      exact ⟨y,yg,.inl ⟨xp,xy⟩,fun z h=>h.elim (fun h=>ff.1.2 x y z xy h.2) (fun h=>(h.1 xp).elim)⟩
    · exact ⟨o,og,.inr ⟨xp,rfl⟩,fun z h=>h.elim (fun h=>(xp h.1).elim) (fun h=>h.2.symm)⟩
  refine ⟨g,(space g).mpr gf,?_⟩
  intro x xp
  obtain ⟨y,yγ,xy⟩ := gf.2.2 x (sub x xp)
  rcases ((gr x y).mp xy).2 with ⟨_,xf⟩|⟨no,_⟩
  · exact ⟨y,xf,xy⟩
  · exact (no xp).elim

#print axioms fixed_ordinal_sections
#print axioms fixed_truncate_section
end UltimateL.RouteCol
