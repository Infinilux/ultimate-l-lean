import UltimateL_WoodinKWPrefixBase

/-! From each condition one extension simultaneously meets a full
ground dense set, passes any prescribed height, and captures any
prescribed exterior real. Only this external existence property is
needed for the countable construction. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 680000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)

open UltimateL.Intro.WeakCollapse.ProductLevy
variable {R : M.Domain} (real : Baire_d J w R)
  (birth : ∀ x, M.mem x R → GhKWCollapseBirth C e Ω x)


def GhKWJob (Ω : M.Domain) (v D a : N.Domain) (x F : M.Domain) : Prop :=
  (∃ r,M.mem (e.map r) F ∧ N.mem r D) ∧
  ∃ α K₀ Q T U, N.mem a α ∧ GhKWStage C e (Ω:=Ω) v α K₀ Q T U ∧
    (∀ y,M.mem y F ↔ ∃ q,U q ∧ e.map q=y) ∧
    ∃ l : FullMap (extension_l N W Q T Q U) M,
      (∀ b y,Gval_d N Q T Q U b y → l.map y = e.map b) ∧ ∃ t,l.map t=x

include small real birth
theorem gh_kw_requirements {v δ K₁ P S D a : N.Domain} {B O F x : M.Domain}
    (hw : N.IsOmega v) (frame : GhKWPrefixOrder C e Ω v B O)
    (high : Levy W v δ K₁ P S) (height : e.map δ=Ω)
    (dense : Dense_set_d N P S P D) (ad : N.mem a δ) (xr : M.mem x R)
    (fb : M.mem F B) : ∃ F',M.mem F' B ∧ Entry_d M F' F O ∧ GhKWJob C e Ω v D a x F' := by
  obtain ⟨α,K₀,Q,T,U,stage,filter⟩ := (frame.filters F).mp fb
  obtain ⟨β,K₂,B₂,O₂,G,_,g,keep,r,gr,rd⟩ := gh_kw_dense_step Z C e small hw stage high height dense
  obtain ⟨γ,K₃,B₃,O₃,H,_,past,h,keep',seen⟩ := gh_kw_stretch Z C e small real birth hw g xr
    (show M.mem (e.map a) Ω from height ▸ e.mem.mpr ad)
  obtain ⟨L,ll⟩ := gh_kw_filter_value C e (Levy.poset W h.levy) h.generic h.inside
  have good := (frame.filters L).mpr ⟨γ,K₃,B₃,O₃,H,h,ll⟩
  have inc : M.MemberSubset F L := by
    intro y yf
    obtain ⟨p,up,rfl⟩ := (filter y).mp yf
    exact (ll _).mpr ⟨p,((keep' p).mp ((keep p).mp up).2).2,rfl⟩
  exact ⟨L,good,(frame.edge L F).mpr ⟨good,fb,inc⟩,
    ⟨r,(ll _).mpr ⟨r,((keep' r).mp gr).2,rfl⟩,rd⟩,γ,K₃,B₃,O₃,H,past,h,ll,seen⟩

#print axioms gh_kw_requirements
end UltimateL.Intro.RankMarker
