import UBDerivedMixedStandardCarry
import UBDerivedInverseWoodinLimit
import UBDerivedHomOldSCS
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing InnerModel.Relative
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open UltimateL.Sealing.Measure
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "IE" => kp_pair_l KE
set_option maxHeartbeats 8000000

include Z ZE in
/-- Actual standard inverse collapse and ordinary maximal-code model.
The same full native Coll(ω,<lam) generic is used for every bounded
ordinal stage. Its symmetric real carrier is exactly the original
model's reals, and the original N is literally represented by
L(S∞,R*) inside that full collapse quotient. Every old SCS pointset is genuinely in the native symmetric Hom* pointclass.
The reverse direction for arbitrary high seeds and the Woodin supply remain distinct. -/
theorem vp_actual_inverse_native_L_woodins (e : FullMap M E) {w R S U₀ : M.Domain} {T g : E.Domain}
    {ω A A₀ P L : (hb_model_l ZE T).Domain}
    (real : Baire_d I w R) (dc : Dc_d I w) (real' : Baire_d IE (e.map w) (e.map R))
    (capture : ∀ b,M.mem b R→VpCommonHODReal Z ZE e T w b)
    (supply : VpHODCollapseSupply Z ZE e T w ω A A₀ P L)
    (wood:∀i δ,Rd_entry_d i δ A→Woodin_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l ZE T))) δ)
    (eo : ∀ a,E.IsOrdinal a→∃ i,e.map i=a)
    (ordS : ∀ a,M.mem a S→M.IsOrdinal a)
    (pair : KPair_d E T (e.map S) g)
    (seed : Seed (M:=M) S R U₀) (all : ∀ a,La_d U₀ a) :
    let W := hb_model_l ZE T
    let ZW := hb_model_zf_l ZE T
    let CW := hb_model_zfc_l ZE T
    ∃ lam T₀ U Q S₀ B L₀ X₀ P' R' G₀ F₀ E₀ H₀,∃ comp : VpStandardComparison CW ω A P L lam T₀ U Q S₀ B L₀ X₀ P' R' G₀ F₀ E₀ H₀,
      W.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP ZW)) ω lam∧
      (∀α,W.mem α lam→∃κ,W.mem κ lam∧W.mem α κ∧Woodin_d (kp_pair_l (ZF.modelsKP ZW)) κ)∧
      (∀α,W.mem α lam→∃κ,W.mem κ lam∧W.mem α κ∧W.mem ω κ∧W.IsRegularCardinal (kp_pair_l (ZF.modelsKP ZW)) κ∧
          W.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP ZW)) κ)∧
      ∃ Qₐ Uₐ,(∃ p,E.mem p Qₐ)∧∃ O : Cond_order_d E Qₐ Uₐ Qₐ,
        ∀ (G : E.Domain→Prop),(gen : Generic_d E Qₐ Uₐ Qₐ G)→
          let X := extension_l E ZE Qₐ Uₐ Qₐ G
          let _ZX := preserves_zf_l O ZE gen
          ∃ k : FullMap E X,
            let j' : FullMap W X := ⟨fun a=>k.map a.val,fun _ _ h=>Subtype.ext (k.inj h),
              fun a y=>⟨fun h=>by obtain ⟨b,ba,rfl⟩ := (k.full a.val y).mp h; exact ⟨⟨b,ha_trans_l a.property ba⟩,ba,rfl⟩,
                fun ⟨b,ba,eq⟩=>eq ▸ k.mem.mpr ba⟩⟩
            ∃ f : X.Domain,
            X.MemberSubset f (k.map P'.val)∧
            ∃ gg : Generic_d W P' R' P' (fun q=>X.mem (k.map q.val) f),
              let Y := extension_l W ZW P' R' P' (fun q=>X.mem (k.map q.val) f)
              let ZY := preserves_zf_l (Levy.poset ZW comp.native) ZW gg
              ∃ r : FullMap Y X,
              (∀ a y,Gval_d W P' R' P' (fun q=>X.mem (k.map q.val) f) a y→r.map y=j'.map a)∧
              ∃ Z₀ S₁ U₁,
                r.map Z₀=k.map (e.map R)∧r.map S₁=k.map (e.map S)∧Seed (M:=Y) S₁ Z₀ U₁∧
                (∀ x,X.mem x (r.map Z₀)↔VpNativeBoundedReal ZW j' ω lam f x)∧
                (∃ h : FullMap M (relativeModel ZY U₁),Function.Surjective h.map∧∀ a,r.map (h.map a).val=k.map (e.map a))∧
                (∀ a β,M.IsOrdinal β→M.MemberSubset a β→VpNativeBoundedValue ZW j' ω lam f (k.map (e.map a)))∧
                (∃ u:FullMap W Y,
                  (∀ b,Gval_d W P' R' P' (fun q=>X.mem (k.map q.val) f) b (u.map b))∧
                  ∀ B Ω Q F T S,M.MemberSubset B R→M.IsOrdinal Ω→GroundPair Z w R B Ω Q F T S→
                    VpSymmetricHomWitness CW (w:=ω) (lam:=lam) j' u (k.map (e.map B)) (k.map (e.map R)) r) := by
  intro W ZW CW
  let KW := ZF.modelsKP ZW
  let J := kp_pair_l KW
  let j : FullMap W E := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  have big i κ (ik:Entry_d W i κ A) : W.IsUncountableCardinal J ω κ :=
    ⟨(supply.inaccessible i κ ik).2.1.isCardinal,(supply.inaccessible i κ ik).1⟩
  obtain ⟨lam,T₀,U,Q,S₀,B,L₀,X₀,P',R',G₀,F₀,E₀,H₀,comp⟩ :=
    vp_standard_levy CW supply.omega supply.fn big supply.increasing supply.prod
  obtain ⟨Qₐ,Uₐ,nonempty,O,data⟩ := vp_actual_aux_symmetric_reals_ord Z ZE e real dc real' capture supply
  have sHod : Hb_d T (e.map S) := by
    have so := (ordered_pair_ob ZE pair).1
    exact ha_of_members_l ZE (oa_bracket_l.mpr so) (fun a aS=>by
      obtain ⟨b,bS,rfl⟩ := (e.full S a).mp aS
      exact ha_ordinal_l ZE false T ((KP.kp_ord_image_l K KE e.map e.inj e.full).mp (ordS b bS)))
  let s : W.Domain := ⟨e.map S,sHod⟩
  obtain ⟨inf,wd,cof⟩:=vp_actual_inverse_limit_woodins Z ZE e supply wood comp
  refine ⟨lam,T₀,U,Q,S₀,B,L₀,X₀,P',R',G₀,F₀,E₀,H₀,comp,inf,wd,cof,Qₐ,Uₐ,nonempty,O,?_⟩
  intro G gen X ZX
  let KX := ZF.modelsKP ZX
  obtain ⟨k,ords,f₀,f₀sub,g₀,realEq⟩ := data G gen
  let j' : FullMap W X := ⟨k.map ∘ j.map,k.inj.comp j.inj,by
    intro a y
    constructor
    · intro h
      obtain ⟨p,pa,rfl⟩ := (k.full (j.map a) y).mp h
      obtain ⟨q,qa,rfl⟩ := (j.full a p).mp pa
      exact ⟨q,qa,rfl⟩
    · rintro ⟨q,qa,rfl⟩
      exact k.mem.mpr (j.mem.mpr qa)⟩
  obtain ⟨r₀,rg₀,σ,Z₀,name,val,image⟩ := vp_rp_named_real_image ZW ZX j' supply.omega supply.fn supply.prod f₀sub g₀
  have zEq : r₀.map Z₀=k.map (e.map R) := ZX.1.eq_of_same_members _ _ fun x=>(image x).trans (realEq x).symm
  obtain ⟨a,aP,top⟩ := Levy.top ZW supply.omega comp.native
  obtain ⟨f,fsub,fr,gg,r,rg,forward,backward⟩ := vp_actual_dense_push_both ZW ZX j'
    (supply.prod.order_l ZW) (Levy.poset ZW comp.native) comp.fullMap aP top g₀ r₀ rg₀
  let Y := extension_l W ZW P' R' P' (fun q=>X.mem (k.map q.val) f)
  let ZY := preserves_zf_l (Levy.poset ZW comp.native) ZW gg
  obtain ⟨Z₁,z₁⟩ := forward Z₀
  have ze : r.map Z₁=k.map (e.map R) := z₁.trans zEq
  obtain ⟨S₁,sg⟩ := gval_exists_l ZW gg s
  have se : r.map S₁=k.map (e.map S) := rg s S₁ sg
  have bounded x : X.mem x (r.map Z₁)↔VpNativeBoundedReal ZW j' ω lam f x := by
    rw [z₁]
    exact (image x).trans (vp_standard_all_bounded_reals CW ZX j' supply.omega supply.fn big supply.increasing supply.prod comp g₀ fr x)
  let ek : FullMap M X := ⟨k.map ∘ e.map,k.inj.comp e.inj,by
    intro a y
    constructor
    · intro h
      obtain ⟨p,pa,rfl⟩ := (k.full (e.map a) y).mp h
      obtain ⟨b,ba,rfl⟩ := (e.full a p).mp pa
      exact ⟨b,ba,rfl⟩
    · rintro ⟨b,ba,rfl⟩
      exact k.mem.mpr (e.mem.mpr ba)⟩
  have eko a (oa : X.IsOrdinal a) : ∃ i,ek.map i=a := by
    obtain ⟨b,rfl⟩ := ords a oa
    have ob := (KP.kp_ord_image_l KE KX k.map k.inj k.full).mpr oa
    obtain ⟨c,rfl⟩ := eo b ob
    exact ⟨c,rfl⟩
  have ro a (oa : X.IsOrdinal a) : ∃ i,r.map i=a := by
    obtain ⟨b,rfl⟩ := ords a oa
    have ob := (KP.kp_ord_image_l KE KX k.map k.inj k.full).mpr oa
    let b' : W.Domain := ⟨b,ha_ordinal_l ZE false T ob⟩
    obtain ⟨v,bg⟩ := gval_exists_l ZW gg b'
    exact ⟨v,rg b' v bg⟩
  obtain ⟨U₁,seed₁,_,h,onto,align⟩ := vp_relative_ground_recover Z ZY ZX ek r eko ro seed all se ze
  let Y₀ := extension_l W ZW P L P (fun q=>X.mem (k.map q.val) f₀)
  let ZY₀ := preserves_zf_l (supply.prod.order_l ZW) ZW g₀
  obtain ⟨bb,bg⟩ := g₀.inhabited
  obtain ⟨k₀,checks,kfull,ki⟩ := check_map_l (supply.prod.order_l ZW) ZW g₀ bg
  have kg₀ a := (gval_check_map_l (supply.prod.order_l ZW) ZW g₀ bg k₀ checks a (k₀ a)).mpr rfl
  have r0o a (oa:X.IsOrdinal a) : ∃ i,r₀.map i=a := by
    obtain ⟨b,rfl⟩ := ords a oa
    have ob := (KP.kp_ord_image_l KE KX k.map k.inj k.full).mpr oa
    let b':W.Domain := ⟨b,ha_ordinal_l ZE false T ob⟩
    exact ⟨k₀ b',rg₀ b' _ (kg₀ b')⟩
  have sEq:r₀.map (k₀ s)=k.map (e.map S) := rg₀ s _ (kg₀ s)
  obtain ⟨U₀',seed₀',_,h₀,onto₀,align₀⟩ := vp_relative_ground_recover Z ZY₀ ZX ek r₀ eko r0o seed all sEq zEq
  have sOrd : ∀ a,W.mem a s→W.IsOrdinal a := by
    intro a as
    obtain ⟨b,bS,eq⟩ := (e.full S a.val).mp as
    apply image_ordinal_reflect_l j.map j.inj j.full ZE.1
    change E.IsOrdinal a.val
    exact eq ▸ (KP.kp_ord_image_l K KE e.map e.inj e.full).mp (ordS b bS)
  have ne : ∃ y,Y₀.mem y Z₀ := by
    obtain ⟨z,_,zw⟩ := real.1.1.1
    obtain ⟨c,cf,_⟩ := fn0_constant_l K (A:=w) zw
    have cR := (real.2 c).mpr (fn0_function_l K cf)
    obtain ⟨y,yr,_⟩ := (r₀.full Z₀ (k.map (e.map c))).mp (zEq.symm ▸ ek.mem.mpr cR)
    exact ⟨y,yr⟩
  have carry a β (oβ:M.IsOrdinal β) (sub:M.MemberSubset a β) :
      VpNativeBoundedValue ZW j' ω lam f (k.map (e.map a)) := by
    let β':W.Domain := ⟨e.map β,ha_ordinal_l ZE false T
      ((KP.kp_ord_image_l K KE e.map e.inj e.full).mp oβ)⟩
    have sa:X.MemberSubset (r₀.map (h₀.map a).val) (j'.map β') := by
      rw [align₀ a]
      exact (image_subset_iff_l ek.map ek.inj ek.full).mpr sub
    have result := vp_mixed_standard_subset_carry CW ZX j' supply.omega supply.fn big supply.increasing
      supply.prod comp g₀ fr name r₀ rg₀ k₀ kg₀ val seed₀' sOrd ne (h₀.map a).property sa
    exact align₀ a ▸ result
  obtain ⟨p,pg⟩:=gg.inhabited
  obtain ⟨u₀,uc,uf,ui⟩:=check_map_l (Levy.poset ZW comp.native) ZW gg pg
  let u:FullMap W Y:=⟨u₀,ui,uf⟩
  have ug b:Gval_d W P' R' P' (fun q=>X.mem (k.map q.val) f) b (u.map b):=
    (gval_check_map_l (Levy.poset ZW comp.native) ZW gg pg u₀ uc b (u₀ b)).mpr rfl
  have cofin α (αl:W.mem α lam):∃κ,W.mem κ lam∧W.mem α κ∧W.mem ω κ∧
      W.IsRegularCardinal J κ∧W.IsStrongLimitCardinal J κ:=by
    obtain ⟨i,κ,iw,ik,ακ⟩:=(comp.supremum α).mp αl
    obtain ⟨n,ns,nw⟩:=supply.omega.1.2 i iw
    obtain ⟨κ',_,nk⟩:=supply.fn.2.2 n nw
    have κκ':W.mem κ κ':=supply.increasing i n κ κ' ns.predecessor_mem ik nk
    obtain ⟨wκ,reg,str,_,_,_⟩:=supply.inaccessible i κ ik
    exact ⟨κ,(comp.supremum κ).mpr ⟨n,κ',nw,nk,κκ'⟩,ακ,wκ,reg,str⟩
  have ordW b (ob:X.IsOrdinal b):∃ a,W.IsOrdinal a∧j'.map a=b:=by
    obtain ⟨a,rfl⟩:=ords b ob
    have oa:E.IsOrdinal a:=(KP.kp_ord_image_l KE KX k.map k.inj k.full).mpr ob
    let a':W.Domain:=⟨a,ha_ordinal_l ZE false T oa⟩
    exact ⟨a',image_ordinal_reflect_l j.map j.inj j.full ZE.1 oa,rfl⟩
  refine ⟨k,f,fsub,gg,r,rg,Z₁,S₁,U₁,ze,se,seed₁,bounded,⟨h,onto,align⟩,carry,u,ug,?_⟩
  intro B Ω Q F T S sub oΩ pair
  exact vp_native_old_scs_homstar Z CW ZX j' u ek supply.omega comp.ordinal cofin comp.native gg ug r rg
    ordW carry real dc sub oΩ pair (fun x=>by change X.mem x (k.map (e.map R)) ↔ VpNativeBoundedReal ZW j' ω lam f x; rw [←ze]; exact bounded x)


#print axioms vp_actual_inverse_native_L_woodins
end UltimateL.HODSeat.RelativeDegree.Vopenka
