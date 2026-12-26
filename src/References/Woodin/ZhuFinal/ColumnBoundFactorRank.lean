import ColumnPositiveGenericFilter
import YesMetaZFC.SetTheory.Rank
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate FactorRankSection / factorRankSection_m (R V η f g) in M using J,Z.1 :=
  ⟪fn0_sat_l(R,η,g) ∧ ∀ x ∈ R,∀ y ∈ V,∀ a ∈ η,
    rd_entry0_sat_l(x,y,f) → rd_entry0_sat_l(x,a,g) → rk_sat_l(y,a)⟫

/-- Actual rank functions for all ground representatives. This uses
the native internal rank recursion, never external well-foundedness. -/
theorem factor_rank_sections {R V η X : M.Domain}
    (lev : V_d J η V)
    (all : ∀ f,M.mem f X → Fn0_d R V f) :
    ∃ P K',M.IsFunctionSpace J P R η ∧ M.IsSetFunctionFromTo J K' X P ∧
      ∀ f g,Rd_entry_d f g K' → FactorRankSection Z R V η f g := by
  obtain ⟨P,pw⟩ := ZF.exists_functionSpace Z J R η
  have one f (fx : M.mem f X) : ∃ g, M.mem g P ∧ FactorRankSection Z R V η f g := by
    have ff := fn0_function_l K (all f fx)
    obtainₛ (point) g,gf,gr := ⟪x ∈ R ↦ a ∈ η | ∃ y ∈ V,rd_entry0_sat_l(x,y,f) ∧ rk_sat_l(y,a)⟫ using J
    case value =>
      intro x xr
      obtain ⟨y,yV,xy⟩ := ff.2.2 x xr
      obtain ⟨a,ra⟩ := ZF.rk_exists_l J Z y
      have aη := (ZF.rk_mem_l J Z ra lev).mp yV
      refine ⟨a,aη,⟨y,yV,xy,ra⟩,?_⟩
      rintro b ⟨t,tV,xt,rt⟩
      exact rk_unique_l J Z.1 ra (ff.1.2 x t y xt xy ▸ rt)
    refine ⟨g,(pw g).mpr gf,fn0_of_function_l K gf,?_⟩
    intro x xr y yV a aη xy xa
    obtain ⟨_,t,tV,xt,rt⟩ := (gr x a).mp xa
    exact ff.1.2 x t y xt xy ▸ rt
  have unique f (fx : M.mem f X) g h (a : FactorRankSection Z R V η f g) (b : FactorRankSection Z R V η f h) : g=h := by
    have ff := fn0_function_l K (all f fx)
    have gf := fn0_function_l K a.1
    have hf := fn0_function_l K b.1
    apply gf.1.1.eq_of_pairMember_iff Z.1 hf.1.1
    intro x u
    constructor
    · intro xu
      have xr := gf.input_mem_of_pairMember xu
      obtain ⟨v,vη,xv⟩ := hf.2.2 x xr
      obtain ⟨y,yV,xy⟩ := ff.2.2 x xr
      exact (rk_unique_l J Z.1 (a.2 x xr y yV u (gf.output_mem_of_pairMember xu) xy xu)
        (b.2 x xr y yV v vη xy xv)).symm ▸ xv
    · intro xu
      have xr := hf.input_mem_of_pairMember xu
      obtain ⟨v,vη,xv⟩ := gf.2.2 x xr
      obtain ⟨y,yV,xy⟩ := ff.2.2 x xr
      exact (rk_unique_l J Z.1 (b.2 x xr y yV u (hf.output_mem_of_pairMember xu) xy xu)
        (a.2 x xr y yV v vη xy xv)).symm ▸ xv
  obtainₛ (point) K',kf,kr := ⟪f ∈ X ↦ g ∈ P | FactorRankSection(R,V,η,f,g)⟫ using J
  case bound =>
    intro f g fx rank
    exact (pw g).mpr (fn0_function_l K rank.1)
  exact ⟨P,K',pw,kf,fun f g fg=>((kr f g).mp fg).2⟩
#print axioms factor_rank_sections
end UltimateL.RouteCol
