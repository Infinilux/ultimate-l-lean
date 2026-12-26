import ColumnZhuBadFilterBirth
import YesMetaZFC.Model.Forcing.Names.CheckPools
import YesMetaZFC.Model.Forcing.Ground.CheckPool

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 7500000

/-- All subsets of a fixed small old set in the high extension by
the exact bad generic occur in its genuine low extension. The
normalized check-name pool is reconstructed, not assumed to lie
in the lower rank. This is the dense-test coverage needed for
the first-block generic. -/
theorem zhu_high_low_subset_cover
    {D D' Q R G A : M.Domain}
    (B : ZhuBGValues CM D Q R G) (B' : ZhuBGValues CM D' Q R G)
    (dd : M.MemberSubset D D') (aD : M.mem A D)
    (cover : ∀p,M.mem p D→∀t,M.mem t D'→M.MemberSubset t p→M.mem t D)
    {y : M.Domain} (hy : M.mem y B'.base.Y) (ys : M.MemberSubset y A) :
    M.mem y B.base.Y := by
  let L := smdl_structure_l I (R:=B.base.T) B.base.source.1.2.1
  let H := smdl_structure_l I (R:=B'.base.T) B'.base.source.1.2.1
  let ZL := ZFC.models_zf_l B.base.native
  let ZH := ZFC.models_zf_l B'.base.native
  let l : L.Domain→M.Domain := Subtype.val
  let h : H.Domain→M.Domain := Subtype.val
  have li : Function.Injective l := fun _ _ eq=>Subtype.ext eq
  have hi : Function.Injective h := fun _ _ eq=>Subtype.ext eq
  have lf := smem_full_l I B.base.source B.base.transitive
  have hf := smem_full_l I B'.base.source B'.base.transitive
  let q : L.Domain := ⟨Q,B.base.qD⟩
  let q' : H.Domain := ⟨Q,B'.base.qD⟩
  let r : L.Domain := ⟨R,B.base.rD⟩
  let r' : H.Domain := ⟨R,B'.base.rD⟩
  let a : L.Domain := ⟨A,aD⟩
  let a' : H.Domain := ⟨A,dd _ aD⟩
  have gen := ((B.base.source.generic_code_l I Z.1 B.base.transitive (ZF.modelsKP ZL) q r q G).mp B.base.gset).2
  have gen' := ((B'.base.source.generic_code_l I Z.1 B'.base.transitive (ZF.modelsKP ZH) q' r' q' G).mp B'.base.gset).2
  obtain ⟨b,bg⟩ := B.base.gset.inhabited
  have bq := (B.base.gset.proper b bg).1
  let b₀ : L.Domain := ⟨b,B.base.transitive _ B.base.qD _ bq⟩
  let b₁ : H.Domain := ⟨b,B'.base.transitive _ B'.base.qD _ bq⟩
  have b₀q : L.mem b₀ q := (image_member_l l li lf).mp bq
  have b₁q : H.mem b₁ q' := (image_member_l h hi hf).mp bq
  obtain ⟨j,jc,jf,ji⟩ := check_map_l B'.base.order ZH gen' (show M.mem b₁.val G from bg)
  have ground x := (gval_check_map_l B'.base.order ZH gen' bg j jc x (j x)).mpr rfl
  have apin : B'.base.e (j a')=A := B'.base.checks a' (j a') (ground a')
  obtain ⟨x,xe⟩ := B'.base.onto y hy
  have sub' : ∀v, (extension_l H ZH q' r' q' (fun p=>M.mem p.val G)).mem v x→
      (extension_l H ZH q' r' q' (fun p=>M.mem p.val G)).mem v (j a') := by
    intro v vx
    have va := ys _ (xe ▸ (B'.base.full x _).mpr ⟨v,vx,rfl⟩)
    obtain ⟨v',vv,eq⟩ := (B'.base.full (j a') _).mp (apin.symm▸va)
    exact (B'.base.inj eq) ▸ vv
  obtain ⟨pool,pr⟩ := ck_pool_exists_l ZH b₁q a'
  obtain ⟨at0,ac,_,_⟩ := zf_check_l H ZH b₁q a'
  obtain ⟨τ,tp,tx⟩ := pr.represent_l ZH B'.base.order b₁q ac gen' (jc _ _ ac) sub'
  have bound := (pr τ).mp tp
  obtain ⟨S,sr,_⟩ := check_image_l ZL b₀q a
  let JL := kp_pair_l (ZF.modelsKP ZL)
  obtain ⟨P,pp⟩ := ZF.exists_cartesianProduct ZL JL S q
  have product := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) l li lf pp
  have small : M.MemberSubset τ.val P.val := by
    intro v vt
    let v' : H.Domain := ⟨v,B'.base.transitive _ τ.property _ vt⟩
    obtain ⟨s,p,d,kp,pq,da,cs⟩ := bound v' ((image_member_l h hi hf).mp vt)
    have dA := (image_member_l h hi hf).mpr da
    have pd := (image_member_l h hi hf).mpr pq
    let d0 : L.Domain := ⟨d.val,B.base.transitive _ aD _ dA⟩
    obtain ⟨t,ct,_,_⟩ := zf_check_l L ZL b₀q d0
    have ts := (sr t).mpr ⟨d0,(image_member_l l li lf).mp dA,ct⟩
    have cs0 := image_check_l h hi hf (ZF.modelsKP ZH) Z.1 cs
    have ct0 := image_check_l l li lf (ZF.modelsKP ZL) Z.1 ct
    have eq := check_unique_l M Z.1 (check_ind_l M Z) b d.val s.val t.val cs0 ct0
    exact (product v).mpr ⟨t.val,(image_member_l l li lf).mpr ts,p.val,pd,eq ▸ image_kpair_l h hf kp⟩
  have tD := cover P.val P.property τ.val τ.property small
  let t : L.Domain := ⟨τ.val,tD⟩
  have bt : Ck_bound_d q b₀ a t := by
    intro v vt
    have vm := (image_member_l l li lf).mpr vt
    let v' : H.Domain := ⟨v.val,B'.base.transitive _ τ.property _ vm⟩
    obtain ⟨s,p,d,kp,pq,da,cs⟩ := bound v' ((image_member_l h hi hf).mp vm)
    have dA := (image_member_l h hi hf).mpr da
    have pd := (image_member_l h hi hf).mpr pq
    let d0 : L.Domain := ⟨d.val,B.base.transitive _ aD _ dA⟩
    let p0 : L.Domain := ⟨p.val,B.base.transitive _ B.base.qD _ pd⟩
    obtain ⟨s0,cs',_,_⟩ := zf_check_l L ZL b₀q d0
    have csh := image_check_l h hi hf (ZF.modelsKP ZH) Z.1 cs
    have csl := image_check_l l li lf (ZF.modelsKP ZL) Z.1 cs'
    have eq := check_unique_l M Z.1 (check_ind_l M Z) b d.val s.val s0.val csh csl
    have k0 : KPair_d M v.val s0.val p0.val := eq ▸ image_kpair_l h hf kp
    let ξ : Env L 3 := ⟨fun i=>[v,s0,p0].get i,fun _=>v⟩
    have pair := (kpair0_sat_l ZL.1 ξ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mp
      ((smem_delta_image_l I B.base.source B.base.transitive (kpair0_delta_l ..) ξ).mpr
        ((kpair0_sat_l Z.1 (image_env_l l ξ) (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mpr k0))
    exact ⟨s0,p0,d0,pair,(image_member_l l li lf).mp pd,(image_member_l l li lf).mp dA,cs'⟩
  have nt := bt.name_l ZL b₀q
  obtain ⟨z,zv⟩ := name_value_l (R:=r) (z:=q) (U:=fun p=>M.mem p.val G) nt
  obtain ⟨s,ts,ss⟩ := nt
  have support := (image_supp_l (ZF.modelsKP ZL) Z.1 l li lf).mp ss
  have tv : M.mem t.val s.val := (image_member_l l li lf).mpr ts
  obtain ⟨V,W,F,ed,ev⟩ := nv_eval_exists_l Z G s.val
  obtain ⟨z0,_,zr⟩ := ev.function.2.1 t.val tv
  let val : Nv_value_d G s.val t.val z0 := ⟨tv,V,W,F,ed,ev,zr⟩
  obtain ⟨sa,cl⟩ := B.support_read CM s.property support
  have zl := zhu_background_name_restrict CM B.edges B.valuation sa cl val
  have ze := B.values t z zv
  have eq0 := B.valuation.function.2.2 t.val (sa _ tv) z0 (B.valuation.function.bound_l zl).2
    (B.base.e z) (B.base.range z) zl ze
  obtain ⟨sa',cl'⟩ := B'.support_read CM (dd _ s.property) support
  have zh := zhu_background_name_restrict CM B'.edges B'.valuation sa' cl' val
  have ye := B'.values τ x tx
  have eq1 := B'.valuation.function.2.2 τ.val (sa' _ tv) z0 (B'.valuation.function.bound_l zh).2
    (B'.base.e x) (B'.base.range x) zh ye
  exact (eq1.trans xe) ▸ (eq0.symm ▸ B.base.range z)

#print axioms zhu_high_low_subset_cover
end UltimateL.RouteCol
