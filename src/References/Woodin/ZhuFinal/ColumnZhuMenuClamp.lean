import ColumnZhuCanonicalFamily
import UBStrongCodeWinning
import UltimateL_WoodinGHRootDiffuse
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Sealing UltimateL.RouteOrdGame InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 4000000

theorem vp_menu_widen {s n δ η : M.Domain} (sf : M.IsSetFunctionFromTo J s n δ)
    (sub : M.MemberSubset δ η) : M.IsSetFunctionFromTo J s n η :=
  ⟨sf.1,sf.2.1,fun i hn=>by obtain ⟨p,pδ,ip⟩ := sf.2.2 i hn; exact ⟨p,sub p pδ,ip⟩⟩

include Z in
theorem vp_menu_clamp_strategy {w δ η F H σ z : M.Domain}
    (fs : Fseq_space_d J w η F) (hs : Fseq_space_d J w δ H)
    (sub : M.MemberSubset δ η) (sf : M.IsSetFunctionFromTo J σ F η)
    (zd : M.mem z δ) :
    ∃ τ,M.IsSetFunctionFromTo J τ H δ ∧ ∀ s a,Rd_entry_d s a τ ↔
      M.mem s H ∧ ∃ v,Rd_entry_d s v σ ∧ ((M.mem v δ ∧ a=v) ∨ (¬ M.mem v δ ∧ a=z)) := by
  obtainₛ (point) τ,tf,tr := ⟪s ∈ H ↦ a ∈ δ |
    ∃ v,rd_entry0_sat_l(s,v,σ) ∧ ((v ∈ δ ∧ a=v) ∨ (v ∉ δ ∧ a=z))⟫ using J
  case value =>
    intro s sh
    obtain ⟨n,nw,sc⟩ := (hs s).mp sh
    obtain ⟨v,_,sv⟩ := sf.2.2 s ((fs s).mpr ⟨n,nw,vp_menu_widen Z sc sub⟩)
    by_cases h : M.mem v δ
    · refine ⟨v,h,⟨v,sv,.inl ⟨h,rfl⟩⟩,?_⟩
      rintro a ⟨v',sv',ha⟩
      have eq := sf.1.2 s v' v sv' sv
      subst v'
      rcases ha with ⟨_,eq⟩|⟨no,_⟩
      · exact eq.symm
      · exact (no h).elim
    · refine ⟨z,zd,⟨v,sv,.inr ⟨h,rfl⟩⟩,?_⟩
      rintro a ⟨v',sv',ha⟩
      have eq := sf.1.2 s v' v sv' sv
      subst v'
      rcases ha with ⟨yes,_⟩|⟨_,eq⟩
      · exact (h yes).elim
      · exact eq.symm
  exact ⟨τ,tf,tr⟩

#print axioms vp_menu_clamp_strategy
end UltimateL.RouteCol
