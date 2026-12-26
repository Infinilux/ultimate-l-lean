import UBDerivedNameBridge
import YesMetaZFC.Model.Forcing.Collapse.ProductQueryTop
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {W X : Structure.{0}} (ZW : W.Models ZF) (ZX : X.Models ZF)
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
local_alias "KX" => ZF.modelsKP ZX
local_alias "I" => kp_pair_l KX
set_option maxHeartbeats 4000000

include ZW ZX in
theorem vp_prefix_actual_filter (j : FullMap W X) {ω A P L n C S : W.Domain} {F : X.Domain}
    (prod : Fp_product_d ZW ω A P L) (stage : Fp_prefix_d ZW ω A n C S) (hn : W.mem n ω)
    (gen : Generic_d W P L P (fun q=>X.mem (j.map q) F)) :
    ∃ H,X.MemberSubset H (j.map C)∧
      (∀ p,X.mem (j.map p) H↔W.mem p C∧X.mem (j.map p) F)∧
      (∀ p,X.mem (j.map p) H↔W.mem p C∧∃ q,X.mem (j.map q) F∧Fp_le_d J q p) := by
  obtain ⟨H,hr⟩ := KP.intersection_exists_d KX (j.map C) F
  have read p := (hr (j.map p)).trans (and_congr j.mem Iff.rfl)
  refine ⟨H,fun p hp=>((hr p).mp hp).1,read,fun p=>(read p).trans ⟨?_,?_⟩⟩
  · rintro ⟨pC,pF⟩; exact ⟨pC,p,pF,Fp_le_d.refl_l J p⟩
  · rintro ⟨pC,q,qF,qp⟩
    have pP := (prod.conditions p).mpr ⟨n,hn,(stage.conditions p).mp pC⟩
    exact ⟨pC,gen.upward q p qF pP ((prod.order q p).mpr ⟨(gen.proper q qF).1,pP,qp⟩)⟩

include ZW ZX in
/-- Interpret the library's actual canonical R* name in a genuine
full product generic. Its interpretation is precisely the complete
bounded-prefix real carrier proved by the inverse construction. -/
theorem vp_rp_named_real_image (j : FullMap W X) {ω A A₀ P L : W.Domain} {F : X.Domain}
    (hw : W.IsOmega ω) (fa : W.IsSetFunctionFromTo J A ω A₀) (prod : Fp_product_d ZW ω A P L)
    (sub : X.MemberSubset F (j.map P)) (gen : Generic_d W P L P (fun q=>X.mem (j.map q) F)) :
    ∃ r : FullMap (extension_l W ZW P L P (fun q=>X.mem (j.map q) F)) X,
      (∀ a y,Gval_d W P L P (fun q=>X.mem (j.map q) F) a y→r.map y=j.map a)∧
      ∃ σ Z₀,Rp_name_d ZW ω A P σ∧Qval_d W P L P (fun q=>X.mem (j.map q) F) σ Z₀∧
        ∀ x,X.mem x (r.map Z₀)↔VpBoundedReal ZW j (FullMap.identity X) ω A F x := by
  let G := fun q : W.Domain=>X.mem (j.map q) F
  let B := extension_l W ZW P L P G
  let O := prod.order_l ZW
  let ZB := preserves_zf_l O ZW gen
  obtain ⟨r,law⟩ := actual_generic_full_map ZW ZX j O sub gen
  have ground a y (h : Gval_d W P L P G a y) : r.map y=j.map a := by
    obtain ⟨b,t,bg,ck,ty⟩ := h
    exact checked_name_matches_ground_anchor ZX ZW j O sub gen bg r law ck ty
  obtain ⟨σ,name⟩ := rp_name_exists_l ZW hw fa prod
  obtain ⟨Z₀,vZ,read⟩ := name.value_l ZW hw fa prod gen
  obtain ⟨b,bg⟩ := gen.inhabited
  obtain ⟨k,checks,kfull,ki⟩ := check_map_l O ZW gen bg
  have kg a := (gval_check_map_l O ZW gen bg k checks a (k a)).mpr rfl
  have kr a := ground a (k a) (kg a)
  refine ⟨r,ground,σ,Z₀,name,vZ,fun x=>?_⟩
  constructor
  · intro hx
    obtain ⟨y,yZ,rfl⟩ := (r.full Z₀ x).mp hx
    have rp := (read y).mp yZ
    have yf := rp.function_l ZW hw fa prod gen k kg
    have xf : Fn0_d (j.map ω) (j.map ω) (r.map y) := kr ω ▸ (rq_fn_image_l ZB ZX r.map r.inj r.full _ _ _).mp yf
    obtain ⟨n,C,S,b₀,hn,stage,k₀,k₀g,τ,v,τv,τy,realv⟩ := rp
    obtain ⟨H,hs,hr,hpr⟩ := vp_prefix_actual_filter ZW ZX j prod stage.stage hn gen
    obtain ⟨V,τV,supp⟩ := qval_name_l τv
    have cp : W.MemberSubset C P := fun q qC=>(prod.conditions q).mpr ⟨n,hn,(stage.stage.conditions q).mp qC⟩
    have suppP : Supp_d W P V := fun t tV p pt=>by
      obtain ⟨a,b,pair,aV,bC⟩ := supp t tV p pt
      exact ⟨a,b,pair,aV,cp b bC⟩
    have val := (vp_nv_actual_qvalue_iff ZW ZX j O sub gen r law τV suppP τy _).mpr rfl
    have valH := (vp_nv_filter_agree ZW ZX j supp (fun p pC=>(hr p).trans (and_iff_right pC))).mpr val
    exact ⟨xf,n,C,S,H,V,τ,hn,stage.stage,hs,hpr,τV,supp,valH⟩
  · rintro ⟨xf,n,C,S,H,V,τ,hn,stage,hs,hpr,τV,supp,val⟩
    obtain ⟨C',S',b₀,stage'⟩ := prod.stage_l ZW hw hn fa
    have ce : C'=C := ZW.1.eq_of_same_members _ _ fun p=>(stage'.stage.conditions p).trans (stage.conditions p).symm
    subst C'
    obtain ⟨small,j₀,jinj,jfull,keep,base⟩ := stage'.stage.extension_l ZW prod hw hn fa gen
    -- small filter is the original literal C∩G, identified with H.
    have hr p : X.mem (j.map p) H↔W.mem p C∧G p := by
      refine (hpr p).trans ⟨?_,?_⟩
      · rintro ⟨pC,q,qF,qp⟩
        have pP := (prod.conditions p).mpr ⟨n,hn,(stage.conditions p).mp pC⟩
        exact ⟨pC,gen.upward q p qF pP ((prod.order q p).mpr ⟨(gen.proper q qF).1,pP,qp⟩)⟩
      · rintro ⟨pC,pF⟩; exact ⟨pC,p,pF,Fp_le_d.refl_l J p⟩
    have eqg : (fun p=>X.mem (j.map p) H) = (fun p=>W.mem p C∧G p) := funext fun p=>propext (hr p)
    have gH : Generic_d W C S' C (fun p=>X.mem (j.map p) H) := eqg.symm ▸ small
    obtain ⟨s,slaw⟩ := actual_generic_full_map ZW ZX j (stage'.stage.order_l ZW) hs gH
    obtain ⟨v,τv⟩ := name_value_l (R:=S') (z:=C) (U:=fun p=>X.mem (j.map p) H) (show Name_d W C τ from ⟨V,τV,supp⟩)
    have sv := (vp_nv_actual_qvalue_iff ZW ZX j (stage'.stage.order_l ZW) hs gH s slaw τV supp τv x).mp val
    obtain ⟨b',bh'⟩ := gH.inhabited
    obtain ⟨k',checks',kf',ki'⟩ := check_map_l (stage'.stage.order_l ZW) ZW gH bh'
    have kg' a := (gval_check_map_l (stage'.stage.order_l ZW) ZW gH bh' k' checks' a (k' a)).mpr rfl
    have sk a : s.map (k' a)=j.map a := by
      obtain ⟨t,ck,_,_⟩ := zf_check_l W ZW (gH.proper b' bh').1 a
      exact checked_name_matches_ground_anchor ZX ZW j (stage'.stage.order_l ZW) hs gH bh' s slaw ck (checks' a t ck)
    let ZH := preserves_zf_l (stage'.stage.order_l ZW) ZW gH
    have realv : Fn0_d (k' ω) (k' ω) v := (rq_fn_image_l ZH ZX s.map s.inj s.full _ _ _).mpr ((sk ω).symm ▸ sv ▸ xf)
    have cp : W.MemberSubset C P := fun q qC=>(prod.conditions q).mpr ⟨n,hn,(stage.conditions q).mp qC⟩
    have suppP : Supp_d W P V := fun t tV p pt=>by
      obtain ⟨a,b,pair,aV,bC⟩ := supp t tV p pt
      exact ⟨a,b,pair,aV,cp b bC⟩
    obtain ⟨y,τy⟩ := name_value_l (R:=L) (z:=P) (U:=G) (show Name_d W P τ from ⟨V,τV,suppP⟩)
    have valF := (vp_nv_filter_agree ZW ZX j supp (fun p pC=>(hr p).trans (and_iff_right pC))).mp val
    have ry := (vp_nv_actual_qvalue_iff ZW ZX j O sub gen r law τV suppP τy x).mp valF
    have hdata : ∃ k' : W.Domain → (extension_l W ZW C S' C (fun p=>X.mem (j.map p) H)).Domain,
      (∀ a,Gval_d W C S' C (fun p=>X.mem (j.map p) H) a (k' a))∧∃ v,Qval_d W C S' C (fun p=>X.mem (j.map p) H) τ v∧Fn0_d (k' ω) (k' ω) v :=
      ⟨k',kg',v,τv,realv⟩
    rw [eqg] at hdata
    obtain ⟨k',kg',v,τv,realv⟩ := hdata
    exact (r.full Z₀ x).mpr ⟨y,(read y).mpr ⟨n,C,S',b₀,hn,stage',k',kg',τ,v,τv,τy,realv⟩,ry.symm⟩

#print axioms vp_rp_named_real_image
end UltimateL.HODSeat.RelativeDegree.Vopenka
