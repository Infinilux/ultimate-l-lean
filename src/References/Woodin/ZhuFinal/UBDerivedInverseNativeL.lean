import UBDerivedLevyAllBoundedReals
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing InnerModel.Relative
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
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
L(S∞,R*) inside that full collapse quotient. The source of a
cofinal Woodin sequence and the Hom* identification remain distinct. -/
theorem vp_actual_inverse_native_L (e : FullMap M E) {w R S U₀ : M.Domain} {T g : E.Domain}
    {ω A A₀ P L : (hb_model_l ZE T).Domain}
    (real : Baire_d I w R) (dc : Dc_d I w) (real' : Baire_d IE (e.map w) (e.map R))
    (capture : ∀ b,M.mem b R→VpCommonHODReal Z ZE e T w b)
    (supply : VpHODCollapseSupply Z ZE e T w ω A A₀ P L)
    (eo : ∀ a,E.IsOrdinal a→∃ i,e.map i=a)
    (ordS : ∀ a,M.mem a S→M.IsOrdinal a)
    (pair : KPair_d E T (e.map S) g)
    (seed : Seed (M:=M) S R U₀) (all : ∀ a,La_d U₀ a) :
    let W := hb_model_l ZE T
    let ZW := hb_model_zf_l ZE T
    let CW := hb_model_zfc_l ZE T
    ∃ lam T₀ U Q S₀ B L₀ X₀ P' R' G₀ F₀ E₀ H₀,∃ comp : VpStandardComparison CW ω A P L lam T₀ U Q S₀ B L₀ X₀ P' R' G₀ F₀ E₀ H₀,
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
              ∃ r : FullMap Y X,∃ Z₀ S₁ U₁,
                r.map Z₀=k.map (e.map R)∧r.map S₁=k.map (e.map S)∧Seed (M:=Y) S₁ Z₀ U₁∧
                (∀ x,X.mem x (r.map Z₀)↔VpNativeBoundedReal ZW j' ω lam f x)∧
                ∃ h : FullMap M (relativeModel ZY U₁),Function.Surjective h.map∧∀ a,r.map (h.map a).val=k.map (e.map a) := by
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
  refine ⟨lam,T₀,U,Q,S₀,B,L₀,X₀,P',R',G₀,F₀,E₀,H₀,comp,Qₐ,Uₐ,nonempty,O,?_⟩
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
  exact ⟨k,f,fsub,gg,r,Z₁,S₁,U₁,ze,se,seed₁,bounded,h,onto,align⟩

#print axioms vp_actual_inverse_native_L
end UltimateL.HODSeat.RelativeDegree.Vopenka
