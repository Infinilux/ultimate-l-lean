import UBDerivedLevyStageReals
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

/-- The literal symmetric real carrier for the original native
Levy presentation. All bounded collapse stages α<lam are allowed,
and each is interpreted with the restriction of the SAME full generic. -/
def VpNativeBoundedReal (Z:W.Models ZF) (j:FullMap W X) (ω lam:W.Domain) (f x:X.Domain) : Prop :=
  Fn0_d (j.map ω) (j.map ω) x∧
  ∃ α Y C S H V τ,W.mem α lam∧Levy Z ω α Y C S∧X.MemberSubset H (j.map C)∧
    (∀ p,X.mem (j.map p) H↔W.mem p C∧X.mem (j.map p) f)∧
    W.mem τ V∧Supp_d W C V∧Nv_value_d (M:=X) H (j.map V) (j.map τ) x

include CW ZX in
theorem vp_standard_all_bounded_reals (j:FullMap W X)
    {ω A A₀ P R lam T U Q S B L X₀ P' R' G F E H:W.Domain} {g f:X.Domain}
    (hw:W.IsOmega ω) (af:W.IsSetFunctionFromTo J A ω A₀)
    (big:∀ i κ,Entry_d W i κ A→W.IsUncountableCardinal J ω κ)
    (inc:∀ i j κ δ,W.mem i j→Entry_d W i κ A→Entry_d W j δ A→W.mem κ δ)
    (prod:Fp_product_d ZW ω A P R)
    (comp:VpStandardComparison CW ω A P R lam T U Q S B L X₀ P' R' G F E H)
    (generic:Generic_d W P R P (fun q=>X.mem (j.map q) g))
    (readf:∀ q,X.mem (j.map q) f↔Push_generic_d P' R' H (fun p=>X.mem (j.map p) g) q) :
    ∀ x,VpBoundedReal ZW j (FullMap.identity X) ω A g x↔VpNativeBoundedReal ZW j ω lam f x := by
  intro x
  constructor
  · rintro ⟨xf,n,C,V,g₀,V₀,τ,nw,pref,gs,gr,τV,supp,val⟩
    obtain ⟨δ,δl,od,idx⟩ := vp_stage_for_prefix CW hw af big inc comp nw
    obtain ⟨Y,D,J₀,native⟩ := levy_exists ZW ω δ
    have sub := comp.ordinal.transitive.memberSubset δl
    obtain ⟨I₀,map,spec⟩ := vp_standard_stage_map CW hw nw af prod comp idx od sub pref native
    obtain ⟨f₀,ff⟩ := KP.intersection_exists_d KX (j.map D) f
    have fs : X.MemberSubset f₀ (j.map D) := fun a h=>((ff a).mp h).1
    have fr p : X.mem (j.map p) f₀↔W.mem p D∧X.mem (j.map p) f :=
      (ff (j.map p)).trans (and_congr j.mem Iff.rfl)
    obtain ⟨V',τ',τ'V',supp',val'⟩ := (vp_standard_stage_real_iff CW ZX j hw nw af prod comp idx sub pref native map spec
      generic readf gs gr fs fr xf).mp ⟨V₀,τ,τV,supp,val⟩
    exact ⟨xf,δ,Y,D,J₀,f₀,V',τ',δl,native,fs,fr,τ'V',supp',val'⟩
  · rintro ⟨xf,α,Y₀,D₀,J₁,f₁,V₀,τ,αl,old,fs₁,fr₁,τV,supp,val⟩
    obtain ⟨n,δ,nw,δl,αδ,od,idx⟩ := vp_stage_cofinal CW hw af big inc comp αl
    obtain ⟨C,V,pref⟩ := prod.prefix_l ZW nw
    obtain ⟨Y,D,J₀,native⟩ := levy_exists ZW ω δ
    have sub := comp.ordinal.transitive.memberSubset δl
    have oldsub : W.MemberSubset D₀ D := fun p pD₀=>vp_levy_sub_condition CW (od.transitive.memberSubset αδ) native old pD₀
    obtain ⟨I₀,map,spec⟩ := vp_standard_stage_map CW hw nw af prod comp idx od sub pref native
    obtain ⟨g₀,gs,gread,gr⟩ := vp_prefix_actual_filter ZW ZX j prod pref nw generic
    obtain ⟨f₀,ff⟩ := KP.intersection_exists_d KX (j.map D) f
    have fs : X.MemberSubset f₀ (j.map D) := fun a h=>((ff a).mp h).1
    have fr p : X.mem (j.map p) f₀↔W.mem p D∧X.mem (j.map p) f :=
      (ff (j.map p)).trans (and_congr j.mem Iff.rfl)
    have agree p (pD₀:W.mem p D₀) : X.mem (j.map p) f₁↔X.mem (j.map p) f₀ :=
      (fr₁ p).trans ((and_iff_right pD₀).trans ((fr p).trans (and_iff_right (oldsub p pD₀))).symm)
    have val' := (vp_nv_filter_agree ZW ZX j supp agree).mp val
    have supp' : Supp_d W D V₀ := fun t tV a at₀=>by
      obtain ⟨u,p,pair,uV,pD₀⟩ := supp t tV a at₀
      exact ⟨u,p,pair,uV,oldsub p pD₀⟩
    obtain ⟨V',τ',τ'V',supp'',val''⟩ := (vp_standard_stage_real_iff CW ZX j hw nw af prod comp idx sub pref native map spec
      generic readf gs gr fs fr xf).mpr ⟨V₀,τ,τV,supp',val'⟩
    exact ⟨xf,n,C,V,g₀,V',τ',nw,pref,gs,gr,τ'V',supp'',val''⟩

#print axioms vp_standard_all_bounded_reals
end UltimateL.HODSeat.RelativeDegree.Vopenka
