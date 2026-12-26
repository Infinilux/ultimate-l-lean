import UBDerivedAuxSymmetricOrd
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "IE" => kp_pair_l KE
set_option maxHeartbeats 3000000

include Z ZE in
/-- The A31 inverse real carrier is literally the existing
YesMeta canonical R* name in the true full product forcing, not an
alternate expression of a real set. -/
theorem vp_actual_inverse_rstar_ord (e : FullMap M E) {w R : M.Domain} {T : E.Domain}
    {ω A A₀ P L : (hb_model_l ZE T).Domain}
    (real : Baire_d I w R) (dc : Dc_d I w) (real' : Baire_d IE (e.map w) (e.map R))
    (capture : ∀ b,M.mem b R→VpCommonHODReal Z ZE e T w b)
    (supply : VpHODCollapseSupply Z ZE e T w ω A A₀ P L) :
    let W := hb_model_l ZE T
    let ZW := hb_model_zf_l ZE T
    ∃ Q U,(∃ p,E.mem p Q)∧∃ O : Cond_order_d E Q U Q,
      ∀ (G : E.Domain→Prop),(gen : Generic_d E Q U Q G)→
        let X := extension_l E ZE Q U Q G
        let _ZX := preserves_zf_l O ZE gen
        ∃ k : FullMap E X,(∀ a,X.IsOrdinal a→∃ i,k.map i=a)∧∃ F : X.Domain,
          X.MemberSubset F (k.map P.val)∧
          ∃ _g : Generic_d W P L P (fun q=>X.mem (k.map q.val) F),
            ∃ r : FullMap (extension_l W ZW P L P (fun q=>X.mem (k.map q.val) F)) X,
              (∀ a y,Gval_d W P L P (fun q=>X.mem (k.map q.val) F) a y→r.map y=k.map a.val)∧
              ∃ σ Z₀,Rp_name_d ZW ω A P σ∧Qval_d W P L P (fun q=>X.mem (k.map q.val) F) σ Z₀∧
                r.map Z₀=k.map (e.map R) := by
  intro W ZW
  let j : FullMap W E := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨Q,U,nonempty,O,data⟩ := vp_actual_aux_symmetric_reals_ord Z ZE e real dc real' capture supply
  refine ⟨Q,U,nonempty,O,?_⟩
  intro G gen X ZX
  obtain ⟨k,ords,F,Fsub,gg,realEq⟩ := data G gen
  let j' : FullMap W X := ⟨k.map ∘ j.map,k.inj.comp j.inj,by
    intro a y
    constructor
    · intro h
      obtain ⟨p,pa,rfl⟩ := (k.full (j.map a) y).mp h
      obtain ⟨q,qa,rfl⟩ := (j.full a p).mp pa
      exact ⟨q,qa,rfl⟩
    · rintro ⟨q,qa,rfl⟩
      exact k.mem.mpr (j.mem.mpr qa)⟩
  obtain ⟨r,rg,σ,Z₀,name,val,image⟩ := vp_rp_named_real_image ZW ZX j' supply.omega supply.fn supply.prod Fsub gg
  have eq : r.map Z₀=k.map (e.map R) := ZX.1.eq_of_same_members _ _ fun x=>(image x).trans (realEq x).symm
  exact ⟨k,ords,F,Fsub,gg,r,rg,σ,Z₀,name,val,eq⟩

#print axioms vp_actual_inverse_rstar_ord
end UltimateL.HODSeat.RelativeDegree.Vopenka
