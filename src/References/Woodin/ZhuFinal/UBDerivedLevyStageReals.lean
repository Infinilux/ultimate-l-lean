import UBDerivedLevyRealNamed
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

include ZX in
theorem vp_actual_set_eq {j:FullMap W X} {C:W.Domain} {H F:X.Domain}
    (hs:X.MemberSubset H (j.map C)) (fs:X.MemberSubset F (j.map C))
    (eq:∀ a,X.mem (j.map a) H↔X.mem (j.map a) F) : H=F := by
  apply ZX.1.eq_of_same_members
  intro a
  constructor
  · intro ah
    obtain ⟨b,bC,rfl⟩ := (j.full C a).mp (hs a ah)
    exact (eq b).mp ah
  · intro ah
    obtain ⟨b,bC,rfl⟩ := (j.full C a).mp (fs a ah)
    exact (eq b).mpr ah

include CW ZX in
theorem vp_standard_stage_real_iff (j:FullMap W X)
    {ω A A₀ P R lam T U Q S B L X₀ P' R' G F E H n δ C V Y D J₀ I₀:W.Domain}
    {g f g₀ f₀ x:X.Domain}
    (hw:W.IsOmega ω) (nw:W.mem n ω) (af:W.IsSetFunctionFromTo J A ω A₀)
    (prod:Fp_product_d ZW ω A P R)
    (comp:VpStandardComparison CW ω A P R lam T U Q S B L X₀ P' R' G F E H)
    (idx:∀ ξ i,VpLevyIndex T i ξ→(W.mem ξ δ↔W.mem i n))
    (sub:W.MemberSubset δ lam)
    (pref:Fp_prefix_d ZW ω A n C V) (native:Levy ZW ω δ Y D J₀)
    (map:Dmap_d C V C D J₀ D I₀)
    (spec:∀ p q,Entry_d W p q I₀↔W.mem p C∧W.mem q D∧Entry_d W p q H)
    (generic:Generic_d W P R P (fun q=>X.mem (j.map q) g))
    (readf:∀ q,X.mem (j.map q) f↔Push_generic_d P' R' H (fun p=>X.mem (j.map p) g) q)
    (gs:X.MemberSubset g₀ (j.map C))
    (gr:∀ p,X.mem (j.map p) g₀↔Fp_project_d J C (fun q=>X.mem (j.map q) g) p)
    (fs:X.MemberSubset f₀ (j.map D))
    (fr:∀ p,X.mem (j.map p) f₀↔W.mem p D∧X.mem (j.map p) f)
    (xf:Fn0_d (j.map ω) (j.map ω) x) :
    (∃ V₀ τ:W.Domain,W.mem τ V₀∧Supp_d W C V₀∧Nv_value_d (M:=X) g₀ (j.map V₀) (j.map τ) x)↔
      ∃ V₀ τ:W.Domain,W.mem τ V₀∧Supp_d W D V₀∧Nv_value_d (M:=X) f₀ (j.map V₀) (j.map τ) x := by
  have eqg : (fun p=>X.mem (j.map p) g₀)=Fp_project_d J C (fun q=>X.mem (j.map q) g) := funext fun p=>propext (gr p)
  have ggen : Generic_d W C V C (fun p=>X.mem (j.map p) g₀) := eqg.symm ▸ prod.project_generic_l ZW hw nw af pref generic
  have OC := pref.order_l ZW
  obtain ⟨r,law⟩ := actual_generic_full_map ZW ZX j OC gs ggen
  have rg a y (h:Gval_d W C V C (fun p=>X.mem (j.map p) g₀) a y) : r.map y=j.map a := by
    obtain ⟨b,t,bg,ck,ty⟩ := h
    exact checked_name_matches_ground_anchor ZX ZW j OC gs ggen bg r law ck ty
  obtain ⟨a,aD,top⟩ := Levy.top ZW hw native
  obtain ⟨f₁,f₁sub,f₁read,fgen,s,sg,forward,backward⟩ := vp_actual_dense_push_both ZW ZX j OC
    (Levy.poset ZW native) map aD top ggen r rg
  have eq : f₁=f₀ := vp_actual_set_eq ZX f₁sub fs (fun p=>
    (f₁read p).trans ((eqg ▸ Iff.rfl : Push_generic_d D J₀ I₀ (fun p=>X.mem (j.map p) g₀) p↔
      Push_generic_d D J₀ I₀ (Fp_project_d J C (fun q=>X.mem (j.map q) g)) p).trans
      ((vp_standard_stage_generic CW hw nw af prod comp idx sub pref native map spec generic p).trans
       ((fr p).trans (and_congr_right fun _=>readf p)).symm)))
  subst f₁
  refine (vp_named_real_image_iff ZW ZX j hw xf OC gs ggen r rg).trans ?_
  refine ⟨fun ⟨y,ry⟩=>?_,fun h=>?_⟩
  · obtain ⟨z,sz⟩ := forward y
    exact (vp_named_real_image_iff ZW ZX j hw xf (Levy.poset ZW native) fs fgen s sg).mpr ⟨z,sz.trans ry⟩
  · obtain ⟨z,sz⟩ := (vp_named_real_image_iff ZW ZX j hw xf (Levy.poset ZW native) fs fgen s sg).mp h
    obtain ⟨y,ry⟩ := backward z
    exact ⟨y,ry.trans sz⟩

#print axioms vp_standard_stage_real_iff
end UltimateL.HODSeat.RelativeDegree.Vopenka
