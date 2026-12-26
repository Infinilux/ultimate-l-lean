import UBDerivedFullDenseCut
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "IE" => kp_pair_l KE
set_option maxHeartbeats 3000000
include Z ZE in
/-- The prescribed prefix can meet any dense set of the full HOD
collapse product, even when the full dense set itself is not HC.
Only its actual finite cut is used in the larger rank window. -/
theorem vp_hod_full_dense_hit (e : FullMap M E) {w R : M.Domain} {T H : E.Domain}
    {ω A A₀ P L n C S D : (hb_model_l ZE T).Domain}
    (real : Baire_d I w R) (dc : Dc_d I w) (real' : Baire_d IE (e.map w) (e.map R))
    (supply : VpHODCollapseSupply Z ZE e T w ω A A₀ P L)
    (hn : (hb_model_l ZE T).mem n ω) (stage : Fp_prefix_d (hb_model_zf_l ZE T) ω A n C S)
    (small : Generic_d (hb_model_l ZE T) C S C (fun q=>E.mem q.val H))
    (hs : E.MemberSubset H C.val)
    (dense : Dense_set_d (hb_model_l ZE T) P L P D) :
    let W := hb_model_l ZE T
    let ZW := hb_model_zf_l ZE T
    let J := kp_pair_l (ZF.modelsKP ZW)
    ∃ m B U,(W.mem m ω)∧W.MemberSubset n m∧Fp_prefix_d ZW ω A m B U∧
      ∃ K₀,E.MemberSubset K₀ B.val∧HCActual (M:=E) (e.map w) K₀∧
        (∃ p,W.mem p D∧E.mem p.val K₀)∧
        (∀ p,W.mem p C→(E.mem p.val H↔∃ q,E.mem q.val K₀∧Fp_le_d J q p))∧
        Generic_d W B U B (fun q=>E.mem q.val K₀) := by
  intro W ZW J
  let CW := hb_model_zfc_l ZE T
  let KW := ZF.modelsKP ZW
  let j : FullMap W E := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨p,c,m,pD,ch,hm,nm,fp,cut⟩ := vp_full_dense_cut ZW stage supply.prod dense small hn
  obtain ⟨l,sl,hl⟩ := supply.omega.1.2 m hm
  obtain ⟨κ,κA,letter⟩ := supply.fn.2.2 m hm
  obtain ⟨δ,δA,dl⟩ := supply.fn.2.2 l hl
  obtain ⟨wκ,rκ,sκ,χ₀,eχ₀,cχ₀⟩ := supply.inaccessible m κ letter
  obtain ⟨wδ,rδ,sδ,χ,eχ,cχ⟩ := supply.inaccessible l δ dl
  have κδ := supply.increasing m l κ δ sl.predecessor_mem letter dl
  have bound i γ (im : W.mem i m) (iγ : Entry_d W i γ A) : W.MemberSubset γ κ :=
    rκ.isCardinal.1.transitive.memberSubset (supply.increasing i m γ κ im iγ letter)
  have inf : W.IsInfiniteCardinal J ω κ := ⟨rκ.isCardinal,ZF.exists_inclusionInjection ZW J (rκ.isCardinal.1.transitive ω wκ)⟩
  have sz := stage.bound_l ZW supply.omega hn inf (fun i γ ih ig=>bound i γ (nm i ih) ig)
  obtain ⟨B,U,long⟩ := supply.prod.prefix_l ZW hm
  obtain ⟨V,rank⟩ := ZF.v_exists_l J ZW rδ.isCardinal.1
  have ωV := ZF.v_ordinal_mem_l J ZW rank wδ
  have κV := ZF.v_ordinal_mem_l J ZW rank κδ
  have BV := vp_prefix_rank ZW long supply.omega hm rank rδ.isLimitOrdinal ωV κV bound
  obtain ⟨K₀,sub,hc,hit,read,kg⟩ := vp_prefix_hit Z CW ZE e j real dc real' supply.omega hm supply.fn nm stage long wδ rδ sδ rank BV κδ sz eχ.symm cχ hs small ((long.conditions p).mpr fp) cut ch
  exact ⟨m,B,U,hm,nm,long,K₀,sub,hc,⟨p,pD,hit⟩,read,kg⟩

#print axioms vp_hod_full_dense_hit
end UltimateL.HODSeat.RelativeDegree.Vopenka
