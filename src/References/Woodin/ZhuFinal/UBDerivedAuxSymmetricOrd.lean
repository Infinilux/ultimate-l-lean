import UBDerivedCanonicalRStar
import YesMetaZFC.Model.Forcing.Ground.Ordinals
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
set_option maxHeartbeats 4000000

include Z ZE in
/-- Actual inverse-derived-model real-carrier theorem for the
countably indexed finite-support collapse product. From the single
common HOD's actual small-real capture and cofinal inaccessible
supply, construct a nonempty auxiliary set forcing. In every
actual generic extension of the auxiliary forcing, there is a
literal W-generic for the full product, whose bounded-name real
carrier is precisely the original N's real set. All old ground
sets are mapped fully. This does not identify its Hom* pointclass. -/
theorem vp_actual_aux_symmetric_reals_ord (e : FullMap M E) {w R : M.Domain} {T : E.Domain}
    {ω A A₀ P L : (hb_model_l ZE T).Domain}
    (real : Baire_d I w R) (dc : Dc_d I w) (real' : Baire_d IE (e.map w) (e.map R))
    (capture : ∀ b,M.mem b R→VpCommonHODReal Z ZE e T w b)
    (supply : VpHODCollapseSupply Z ZE e T w ω A A₀ P L) :
    let W := hb_model_l ZE T
    let ZW := hb_model_zf_l ZE T
    let j : FullMap W E := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨_b,h,eq⟩=>eq ▸ h⟩⟩
    ∃ Q U, (∃ p,E.mem p Q)∧∃ O : Cond_order_d E Q U Q,
      ∀ (G : E.Domain→Prop),(gen : Generic_d E Q U Q G)→
        let X := extension_l E ZE Q U Q G
        let _ZX := preserves_zf_l O ZE gen
        ∃ k : FullMap E X,(∀ a,X.IsOrdinal a→∃ i,k.map i=a)∧∃ F : X.Domain,
          X.MemberSubset F (k.map P.val)∧
          ∃ (_ : Generic_d W P L P (fun q=>X.mem (k.map q.val) F)),
            (∀ x,X.mem x (k.map (e.map R))↔VpBoundedReal ZW j k ω A F x) := by
  intro W ZW j
  let CW := hb_model_zfc_l ZE T
  obtain ⟨Ftab,B,table,rows⟩ := vp_prefix_table CW supply.prod
  obtain ⟨Q,U,qs,order,O⟩ := vp_aux_order ZW ZE j supply.prod table rows
  have nonempty := vp_aux_initial ZW ZE j supply.omega supply.fn supply.prod table rows qs
  refine ⟨Q,U,nonempty,O,?_⟩
  intro G gen X ZX
  obtain ⟨hits,hitx⟩ := vp_aux_hits_all Z ZE e real dc real' capture supply table rows qs order gen
  have fullgen := vp_aux_union_generic ZW ZE j supply.omega supply.fn supply.prod table rows qs order gen hits
  obtain ⟨b,bg⟩ := gen.inhabited
  obtain ⟨k₀,checks,kfull,ki,ords⟩ := check_map_ordinals_l O ZE gen bg
  let k : FullMap E X := ⟨k₀,ki,kfull⟩
  obtain ⟨Haux,read,_⟩ := gen.value_set_l ZE O k.map (fun a=>(gval_check_map_l O ZE gen bg k.map checks a (k.map a)).mpr rfl)
  obtain ⟨F,Fsub,Fread⟩ := vp_aux_union_value ZW ZE ZX j k supply.prod table rows qs (fun p h=>(gen.proper p h).1) read
  have eqG : (fun q : W.Domain=>X.mem (k.map q.val) F)=VpAuxUnion ZW j P G := funext fun q=>propext (Fread q)
  have truegen : Generic_d W P L P (fun q=>X.mem (k.map q.val) F) := eqG.symm ▸ fullgen
  exact ⟨k,fun a oa=>by obtain ⟨i,_,eq⟩ := (ords a).mp oa; exact ⟨i,eq⟩,F,Fsub,truegen,vp_bounded_reals_equal Z ZW ZE ZX e j k real real' supply.omega supply.fn
    (fun V h=>⟨⟨V,h⟩,rfl⟩) supply.prod table rows qs (fun p h=>(gen.proper p h).1) fullgen hitx Fread⟩

#print axioms vp_actual_aux_symmetric_reals_ord
end UltimateL.HODSeat.RelativeDegree.Vopenka
