import UBDerivedLevyBoundedSubset
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {W X : Structure.{0}} (CW : W.Models ZFC) (ZX : X.Models ZF)
local_alias "ZW" => ZFC.models_zf_l CW
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
local_alias "KX" => ZF.modelsKP ZX
local_alias "I" => kp_pair_l KX
set_option maxHeartbeats 8000000

include CW ZX in
theorem vp_standard_prefix_subset_forward (j:FullMap W X)
    {ω A A₀ P R lam T U Q S B L X₀ P' R' G F E H n C V Dg:W.Domain} {g f g₀ x:X.Domain}
    (hw:W.IsOmega ω) (af:W.IsSetFunctionFromTo J A ω A₀)
    (big:∀ i κ,Entry_d W i κ A→W.IsUncountableCardinal J ω κ)
    (inc:∀ i j κ δ,W.mem i j→Entry_d W i κ A→Entry_d W j δ A→W.mem κ δ)
    (prod:Fp_product_d ZW ω A P R)
    (comp:VpStandardComparison CW ω A P R lam T U Q S B L X₀ P' R' G F E H)
    (generic:Generic_d W P R P (fun q=>X.mem (j.map q) g))
    (readf:∀ q,X.mem (j.map q) f↔Push_generic_d P' R' H (fun p=>X.mem (j.map p) g) q)
    (nw:W.mem n ω) (pref:Fp_prefix_d ZW ω A n C V)
    (gs:X.MemberSubset g₀ (j.map C))
    (gr:∀ p,X.mem (j.map p) g₀↔Fp_project_d J C (fun q=>X.mem (j.map q) g) p)
    (subx:X.MemberSubset x (j.map Dg))
    (named:∃ V₀ τ:W.Domain,W.mem τ V₀∧Supp_d W C V₀∧Nv_value_d (M:=X) g₀ (j.map V₀) (j.map τ) x) :
    VpNativeBoundedValue ZW j ω lam f x := by
    obtain ⟨V₀,τ,τV,supp,val⟩ := named
    obtain ⟨δ,δl,od,idx⟩ := vp_stage_for_prefix CW hw af big inc comp nw
    obtain ⟨Y,D,J₀,native⟩ := levy_exists ZW ω δ
    have sub := comp.ordinal.transitive.memberSubset δl
    obtain ⟨I₀,map,spec⟩ := vp_standard_stage_map CW hw nw af prod comp idx od sub pref native
    obtain ⟨f₀,ff⟩ := KP.intersection_exists_d KX (j.map D) f
    have fs : X.MemberSubset f₀ (j.map D) := fun a h=>((ff a).mp h).1
    have fr p : X.mem (j.map p) f₀↔W.mem p D∧X.mem (j.map p) f :=
      (ff (j.map p)).trans (and_congr j.mem Iff.rfl)
    obtain ⟨V',τ',τ'V',supp',val'⟩ := (vp_standard_stage_subset_iff CW ZX j hw nw af prod comp idx sub pref native map spec
      generic readf gs gr fs fr subx).mp ⟨V₀,τ,τV,supp,val⟩
    exact ⟨δ,Y,D,J₀,f₀,V',τ',δl,native,fs,fr,τ'V',supp',val'⟩

#print axioms vp_standard_prefix_subset_forward
end UltimateL.HODSeat.RelativeDegree.Vopenka
