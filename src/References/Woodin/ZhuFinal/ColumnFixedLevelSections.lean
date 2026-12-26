import ColumnFixedLevelCarrier
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem fixed_level_sections {D V X γ f p t : M.Domain}
    (space : M.IsFunctionSpace J X D V) (ff : M.IsSetFunctionFromTo J f D γ)
    (od : ∀a,M.mem a V→Ob_d p a)
    (data : ∀a,M.mem a γ→∃y b,M.mem y V∧M.mem b V∧FixedJaCert (M:=M) t a y b) :
    ∃g c,M.mem g X ∧ M.mem c X ∧ ∀d α y b,Rd_entry_d d α f → Rd_entry_d d y g → Rd_entry_d d b c →
      FixedJaCert (M:=M) t α y b := by
  obtainₛ (point) g,gf,gr := ⟪d∈D ↦ y∈V | ∃α,∃b∈V,rd_entry0_sat_l(d,α,f) ∧ FixedJaCert(t,α,y,b)⟫ using J
  case value =>
    intro d dd
    obtain ⟨α,ag,dα⟩ := ff.2.2 d dd
    obtain ⟨y,b,yV,bV,cert⟩ := data α ag
    refine ⟨y,yV,⟨α,b,bV,dα,cert⟩,?_⟩
    rintro z ⟨α',c,cV,dα',cert'⟩
    have eq : α'=α := ff.1.2 d α' α dα' dα
    subst α'
    exact ja_value_unique_l t (ZF.models_kpi_l Z) (fixedJaCert_value Z cert).2 (fixedJaCert_value Z cert').2
  obtainₛ U,ur := ⟪D ∪ V⟫
  obtainₛ P,_rel,pr := ⟪d,b∈U | ∃α y,rd_entry0_sat_l(d,α,f) ∧ rd_entry0_sat_l(d,y,g) ∧ FixedJaCert(t,α,y,b)⟫ using J
  obtain ⟨c,cf,cr⟩ := fixed_od_uniformize Z (p:=p) (P:=P) (D:=D) (Y:=V) (by
    intro d dd
    obtain ⟨α,ag,dα⟩ := ff.2.2 d dd
    obtain ⟨y,yV,dy⟩ := gf.2.2 d dd
    obtain ⟨_,α',b,bV,dα',cert⟩ := (gr d y).mp dy
    have eq : α'=α := ff.1.2 d α' α dα' dα
    subst α'
    exact ⟨b,bV,(pr d b).mpr ⟨(ur d).mpr (.inl dd),(ur b).mpr (.inr bV),α,y,dα,dy,cert⟩,od b bV⟩)
  refine ⟨g,c,(space g).mpr gf,(space c).mpr cf,?_⟩
  intro d α y b dα dy db
  obtain ⟨_,_,α',y',dα',dy',cert⟩ := (pr d b).mp (cr d b db)
  have eq : α'=α := ff.1.2 d α' α dα' dα
  have eq' : y'=y := gf.1.2 d y' y dy' dy
  exact eq ▸ eq' ▸ cert

#print axioms fixed_level_sections
end UltimateL.RouteCol
