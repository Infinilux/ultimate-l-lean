import UBDerivedLevyArbitraryStage
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {W X:Structure.{0}} (CW:W.Models ZFC) (ZX:X.Models ZF)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KX" => ZF.modelsKP ZX
set_option maxHeartbeats 7000000

include ZX in
theorem vp_full_compose {A B:Structure.{0}} (f:FullMap A B) (g:FullMap B X) :
    ∃ h:FullMap A X,∀ a,h.map a=g.map (f.map a) := by
  -- Keep the existing public parameter for compatibility.
  have _ := ZX
  exact ⟨⟨g.map ∘ f.map,g.inj.comp f.inj,fun a y=>⟨fun hy=>by
    obtain ⟨b,ba,by₀⟩ := (g.full (f.map a) y).mp hy
    obtain ⟨c,ca,cb⟩ := (f.full a b).mp ba
    exact ⟨c,ca,(congrArg g.map cb).trans by₀⟩,fun ⟨c,ca,eq⟩=>eq ▸ g.mem.mpr (f.mem.mpr ca)⟩⟩,
    fun _=>rfl⟩

include CW ZX in
theorem vp_native_bounded_quotient_iff (j:FullMap W X) {ω lam Y P R:W.Domain} {f x:X.Domain}
    (hw:W.IsOmega ω) (ol:W.IsOrdinal lam)
    (full:Levy Z ω lam Y P R)
    (generic:Generic_d W P R P (fun p=>X.mem (j.map p) f))
    (r:FullMap (extension_l W Z P R P (fun p=>X.mem (j.map p) f)) X)
    (rg:∀ a y,Gval_d W P R P (fun p=>X.mem (j.map p) f) a y→r.map y=j.map a)
    (xf:Fn0_d (j.map ω) (j.map ω) x) :
    VpNativeBoundedReal Z j ω lam f x↔
      ∃ α Y₀ C S,W.mem α lam∧Levy Z ω α Y₀ C S∧
        let h := fun p=>W.mem p C∧X.mem (j.map p) f
        let D := extension_l W Z C S C h
        ∃ _gl:Generic_d W C S C h,∃ i:FullMap D (extension_l W Z P R P (fun p=>X.mem (j.map p) f)),
          (∀ τ y,Qval_d W C S C h τ y→Qval_d W P R P (fun p=>X.mem (j.map p) f) τ (i.map y))∧
          (∀ a y,Gval_d W C S C h a y→Gval_d W P R P (fun p=>X.mem (j.map p) f) a (i.map y))∧
          ∃ y,r.map (i.map y)=x := by
  constructor
  · rintro ⟨_,α,Y₀,C,S,H,V,τ,αl,small,hs,hr,τV,supp,val⟩
    obtain ⟨gl,i,keep,ground⟩ := vp_native_stage_extension CW hw (ol.mem αl) (ol.transitive.memberSubset αl) full small generic
    have eq : (fun p=>X.mem (j.map p) H)=(fun p=>W.mem p C∧X.mem (j.map p) f) := funext fun p=>propext (hr p)
    have gl' : Generic_d W C S C (fun p=>X.mem (j.map p) H) := eq.symm ▸ gl
    obtain ⟨s,align⟩ := vp_full_compose ZX i r
    have st := vp_named_real_image_iff Z ZX j hw xf (Levy.poset Z small) hs gl'
    -- Re-express the actual named value directly in the same bounded quotient.
    have exactImage : ∀ (s' : FullMap (extension_l W Z C S C (fun p=>X.mem (j.map p) H)) X),
        (∀ a y,Gval_d W C S C (fun p=>X.mem (j.map p) H) a y→s'.map y=j.map a)→∃ y,s'.map y=x :=
      fun s' sg=>(st s' sg).mp ⟨V,τ,τV,supp,val⟩
    rw [eq] at exactImage
    obtain ⟨y,sy⟩ := exactImage s (fun a y hy=>(align y).trans (rg a _ (ground a y hy)))
    exact ⟨α,Y₀,C,S,αl,small,gl,i,keep,ground,y,(align y).symm.trans sy⟩
  · rintro ⟨α,Y₀,C,S,αl,small,gl,i,keep,ground,y,ry⟩
    obtain ⟨H,hr⟩ := KP.intersection_exists_d KX (j.map C) f
    have hs : X.MemberSubset H (j.map C) := fun a ha=>((hr a).mp ha).1
    have read p := (hr (j.map p)).trans (and_congr j.mem Iff.rfl)
    have eq : (fun p=>X.mem (j.map p) H)=(fun p=>W.mem p C∧X.mem (j.map p) f) := funext fun p=>propext (read p)
    have gl' : Generic_d W C S C (fun p=>X.mem (j.map p) H) := eq.symm ▸ gl
    obtain ⟨s,align⟩ := vp_full_compose ZX i r
    have existsImage : ∃ s' : FullMap (extension_l W Z C S C (fun p=>X.mem (j.map p) H)) X,
      (∀ a y,Gval_d W C S C (fun p=>X.mem (j.map p) H) a y→s'.map y=j.map a)∧∃ y,s'.map y=x := by
      rw [eq]
      exact ⟨s,fun a y hy=>(align y).trans (rg a _ (ground a y hy)),y,(align y).trans ry⟩
    obtain ⟨s',sg,img⟩ := existsImage
    obtain ⟨V,τ,τV,supp,val⟩ := (vp_named_real_image_iff Z ZX j hw xf (Levy.poset Z small) hs gl' s' sg).mpr img
    exact ⟨xf,α,Y₀,C,S,H,V,τ,αl,small,hs,read,τV,supp,val⟩

#print axioms vp_native_bounded_quotient_iff
end UltimateL.HODSeat.RelativeDegree.Vopenka
