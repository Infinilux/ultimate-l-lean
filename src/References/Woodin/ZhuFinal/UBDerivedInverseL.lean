import UBDerivedRelativeRecovery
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
set_option maxHeartbeats 3500000

include Z ZE in
/-- Exact inverse-L recovery for the actual maximal ordinal code.
The original N=L(S,R) is naturally isomorphic to L(S,R*) inside
the true full product quotient of the one common HOD. Here R* is
the actual canonical forcing name. The cofinal inaccessible supply
is isolated and a Woodin/Hom* pointclass claim is not assumed. -/
theorem vp_actual_inverse_L (e : FullMap M E) {w R S U₀ : M.Domain} {T g : E.Domain}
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
    ∃ Q U,(∃ p,E.mem p Q)∧∃ O : Cond_order_d E Q U Q,
      ∀ (G : E.Domain→Prop),(gen : Generic_d E Q U Q G)→
        let X := extension_l E ZE Q U Q G
        let _ZX := preserves_zf_l O ZE gen
        ∃ k : FullMap E X,∃ F : X.Domain,
          X.MemberSubset F (k.map P.val)∧
          ∃ gg : Generic_d W P L P (fun q=>X.mem (k.map q.val) F),
            let Y := extension_l W ZW P L P (fun q=>X.mem (k.map q.val) F)
            let ZY := preserves_zf_l (supply.prod.order_l ZW) ZW gg
            ∃ r : FullMap Y X,∃ σ Z₀ S₀ U₁,
              Rp_name_d ZW ω A P σ∧Qval_d W P L P (fun q=>X.mem (k.map q.val) F) σ Z₀∧
              r.map Z₀=k.map (e.map R)∧r.map S₀=k.map (e.map S)∧Seed (M:=Y) S₀ Z₀ U₁∧
              ∃ h : FullMap M (relativeModel ZY U₁),Function.Surjective h.map∧∀ a,r.map (h.map a).val=k.map (e.map a) := by
  intro W ZW
  let KW := ZF.modelsKP ZW
  obtain ⟨Q,U,nonempty,O,data⟩ := vp_actual_inverse_rstar_ord Z ZE e real dc real' capture supply
  have sHod : Hb_d T (e.map S) := by
    have so := (ordered_pair_ob ZE pair).1
    exact ha_of_members_l ZE (oa_bracket_l.mpr so) (fun a aS=>by
      obtain ⟨b,bS,rfl⟩ := (e.full S a).mp aS
      exact ha_ordinal_l ZE false T ((KP.kp_ord_image_l K KE e.map e.inj e.full).mp (ordS b bS)))
  let s : W.Domain := ⟨e.map S,sHod⟩
  refine ⟨Q,U,nonempty,O,?_⟩
  intro G gen X ZX
  let KX := ZF.modelsKP ZX
  obtain ⟨k,ords,F,Fsub,gg,r,rg,σ,Z₀,name,val,eq⟩ := data G gen
  let Y := extension_l W ZW P L P (fun q=>X.mem (k.map q.val) F)
  let ZY := preserves_zf_l (supply.prod.order_l ZW) ZW gg
  obtain ⟨S₀,sg⟩ := gval_exists_l ZW gg s
  have se : r.map S₀=k.map (e.map S) := rg s S₀ sg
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
  obtain ⟨U₁,seed₁,_,h,onto,align⟩ := vp_relative_ground_recover Z ZY ZX ek r eko ro seed all se eq
  exact ⟨k,F,Fsub,gg,r,σ,Z₀,S₀,U₁,name,val,eq,se,seed₁,h,onto,align⟩

#print axioms vp_actual_inverse_L
end UltimateL.HODSeat.RelativeDegree.Vopenka
