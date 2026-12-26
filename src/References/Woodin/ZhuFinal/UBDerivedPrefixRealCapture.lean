import UBDerivedPrefixRank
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
set_option maxHeartbeats 4000000

/-- The actual inaccessible sequence needed for inverse DMT. Its
cofinality requirement speaks precisely about original countable
ordinal carriers. No regularity of the full supremum is required. -/
structure VpHODCollapseSupply (e : FullMap M E) (T : E.Domain) (w : M.Domain)
    (ω A A₀ P L : (hb_model_l ZE T).Domain) : Prop where
  omega : (hb_model_l ZE T).IsOmega ω
  fn : (hb_model_l ZE T).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (hb_model_zf_l ZE T))) A ω A₀
  prod : Fp_product_d (hb_model_zf_l ZE T) ω A P L
  increasing : ∀ i j κ δ, (hb_model_l ZE T).mem i j→
    Entry_d (hb_model_l ZE T) i κ A→Entry_d (hb_model_l ZE T) j δ A→(hb_model_l ZE T).mem κ δ
  inaccessible : ∀ i δ,Entry_d (hb_model_l ZE T) i δ A→
    (hb_model_l ZE T).mem ω δ∧(hb_model_l ZE T).IsRegularCardinal (kp_pair_l (ZF.modelsKP (hb_model_zf_l ZE T))) δ∧
      (hb_model_l ZE T).IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (hb_model_zf_l ZE T))) δ∧
      ∃ χ,e.map χ=δ.val∧M.CardinalLessOrEqual I χ w
  cofinal : ∀ a f,M.IsOrdinal a→M.IsSetFunctionFromTo I f w a→M.IsSetSurjectiveOnto I f w a→
    ∀ n,(hb_model_l ZE T).mem n ω→∃ m κ,(hb_model_l ZE T).mem m ω∧(hb_model_l ZE T).mem n m∧
      Entry_d (hb_model_l ZE T) m κ A∧E.mem (e.map a) κ.val

include Z ZE in
/-- Each actual old real can be put into a longer collapse prefix
while preserving an arbitrarily prescribed HC prefix generic
literally. Every value captured by the previous small forcing
survives; the new prefix filter is an actual HC set as well. -/
theorem vp_hod_prefix_real_capture (e : FullMap M E) {w R x : M.Domain} {T H : E.Domain}
    {ω A A₀ P L n C S : (hb_model_l ZE T).Domain}
    (real : Baire_d I w R) (dc : Dc_d I w) (real' : Baire_d IE (e.map w) (e.map R))
    (capture : ∀ b,M.mem b R→VpCommonHODReal Z ZE e T w b)
    (supply : VpHODCollapseSupply Z ZE e T w ω A A₀ P L)
    (hn : (hb_model_l ZE T).mem n ω) (stage : Fp_prefix_d (hb_model_zf_l ZE T) ω A n C S)
    (small : Generic_d (hb_model_l ZE T) C S C (fun q=>E.mem q.val H))
    (hs : E.MemberSubset H C.val) (hcH : HCActual (M:=E) (e.map w) H)
    (xr : M.mem x R) :
    let W := hb_model_l ZE T
    let ZW := hb_model_zf_l ZE T
    let J := kp_pair_l (ZF.modelsKP ZW)
    ∃ l B U,(W.mem l ω)∧W.mem n l∧Fp_prefix_d ZW ω A l B U∧
      ∃ K₀,E.MemberSubset K₀ B.val∧HCActual (M:=E) (e.map w) K₀∧
        (∀ p,W.mem p C→(E.mem p.val H↔∃ q,E.mem q.val K₀∧Fp_le_d J q p))∧
        ∃ (_ : Generic_d W B U B (fun q=>E.mem q.val K₀)),
          ∃ j : FullMap (extension_l W ZW B U B (fun q=>E.mem q.val K₀)) E,
            (∀ a y,Gval_d W B U B (fun q=>E.mem q.val K₀) a y→j.map y=a.val)∧
            ∃ y,j.map y=e.map x := by
  intro W ZW J
  let CW := hb_model_zfc_l ZE T
  let KW := ZF.modelsKP ZW
  let j : FullMap W E := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨p,pair⟩ := IE.total H (e.map x)
  have xc := actual_real_hc_zf ZE real'.1 (fn0_of_function_l KE ((real'.2 _).mp (e.mem.mpr xr)))
  have pc := vp_hc_pair_zf ZE real'.1 hcH xc pair
  obtain ⟨a,oa,⟨f₀,ff,fs⟩,ha,Q,L₀,b,G,sub,O,gen,bg,top,i,⟨y,yp⟩,ig⟩ := vp_common_hod_hc Z ZE e real real' capture pc
  obtain ⟨m,κ,hm,nm,letter,aκ⟩ := supply.cofinal a f₀ oa ff fs n hn
  obtain ⟨l,sl,hl⟩ := supply.omega.1.2 m hm
  obtain ⟨δ,δA,ld⟩ := supply.fn.2.2 l hl
  obtain ⟨α,αA,nα⟩ := supply.fn.2.2 n hn
  obtain ⟨wκ,rκ,sκ,χ₀,eχ₀,cχ₀⟩ := supply.inaccessible m κ letter
  obtain ⟨wδ,rδ,sδ,χ,eχ,cχ⟩ := supply.inaccessible l δ ld
  have κδ := supply.increasing m l κ δ sl.predecessor_mem letter ld
  have ακ := supply.increasing n m α κ nm nα letter
  have nl : W.mem n l := (sl n).mpr (.inl nm)
  have nsub := ((supply.omega.isOrdinal KW).mem hl).transitive.memberSubset nl
  have mn : ¬W.mem m n := fun h=>KP.mem_irrefl_d KW m (((supply.omega.isOrdinal KW).mem hm).transitive n nm m h)
  have bound i γ (il : W.mem i l) (iγ : Entry_d W i γ A) : W.MemberSubset γ κ := by
    rcases (sl i).mp il with im|eq

    · exact rκ.isCardinal.1.transitive.memberSubset (supply.increasing i m γ κ im iγ letter)
    · have im : i=m := ZW.1.eq_of_same_members i m eq
      subst i
      exact fun _ h=>(supply.fn.1.2 m γ κ iγ letter) ▸ h
  have bound₀ i γ (iN : W.mem i n) (iγ : Entry_d W i γ A) : W.MemberSubset γ α :=
    (supply.inaccessible n α nα).2.1.isCardinal.1.transitive.memberSubset (supply.increasing i n γ α iN iγ nα)
  have aκ' : W.mem ⟨e.map a,ha⟩ κ := aκ
  obtain ⟨s₀,sj⟩ := ZF.exists_inclusionInjection ZW J sub
  obtain ⟨t₀,tj⟩ := ZF.exists_inclusionInjection ZW J (rκ.isCardinal.1.transitive.memberSubset aκ')
  have qsz := ZF.exists_compositionInjection ZW J sj tj
  obtain ⟨B,U,long⟩ := supply.prod.prefix_l ZW hl
  obtain ⟨P₀,space⟩ := ZF.fseq_space_exists_l J ZW supply.omega κ
  obtain ⟨L₁,order,LO,typed⟩ := subset_order_l W ZW P₀
  obtain ⟨F,Fsub,large,r,rg,keep⟩ := vp_small_extension_collapse Z CW ZE e j real dc real' supply.omega ⟨rκ.isCardinal,wκ⟩ κδ rδ sδ eχ.symm cχ O gen bg top qsz space LO typed order i ig
  have hIn : ∃ v,E.mem (i.map v) (i.map y)∧E.mem H (i.map v) := by
    obtain ⟨a,b,ab,at',pt⟩ := pair
    obtain ⟨v,vy,va⟩ := (i.full y a).mp (yp.symm ▸ (pt a).mpr (.inl rfl))
    exact ⟨v,i.mem.mpr vy,va.symm ▸ (ab H).mpr rfl⟩
  obtain ⟨v,hv,hvH⟩ := hIn
  obtain ⟨u,uH,ue⟩ := (i.full v H).mp hvH
  obtain ⟨u',Hlarge⟩ := keep u
  have hin : ∃ u',r.map u'=H := ⟨u',Hlarge.trans ue⟩
  have infα : W.IsInfiniteCardinal J ω α := ⟨(supply.inaccessible n α nα).2.1.isCardinal,
    ZF.exists_inclusionInjection ZW J ((supply.inaccessible n α nα).2.1.isCardinal.1.transitive ω (supply.inaccessible n α nα).1)⟩
  have sz := stage.bound_l ZW supply.omega hn infα bound₀
  obtain ⟨K₀,Ksub,read,gg,h,hg,same⟩ := vp_fixed_prefix_capture CW ZE j stage long supply.omega hl hm sl mn nsub supply.fn letter ⟨rκ.isCardinal,wκ⟩ ακ sz bound space LO order large small hs r rg hin
  obtain ⟨V,rank⟩ := ZF.v_exists_l J ZW rδ.isCardinal.1
  have ωV := ZF.v_ordinal_mem_l J ZW rank wδ
  have κV := ZF.v_ordinal_mem_l J ZW rank κδ
  have BV := vp_prefix_rank ZW long supply.omega hl rank rδ.isLimitOrdinal ωV κV bound
  have BHC := vp_countable_inaccessible_hc Z CW ZE e j supply.omega wδ rδ sδ rank BV eχ.symm cχ
  have KHC := vp_hc_subset ZE real'.1 BHC Ksub
  have xIn : ∃ v,E.mem (i.map v) (i.map y)∧E.mem (e.map x) (i.map v) := by
    obtain ⟨a,b,ab,at',pt⟩ := pair
    obtain ⟨v,vy,vb⟩ := (i.full y b).mp (yp.symm ▸ (pt b).mpr (.inr rfl))
    exact ⟨v,i.mem.mpr vy,vb.symm ▸ (at' (e.map x)).mpr (.inr rfl)⟩
  obtain ⟨v,_,vx⟩ := xIn
  obtain ⟨u,_,ux⟩ := (i.full v (e.map x)).mp vx
  obtain ⟨u',uEq⟩ := keep u
  obtain ⟨y',yEq⟩ := same u'
  exact ⟨l,B,U,hl,nl,long,K₀,Ksub,KHC,read,gg,h,hg,⟨y',yEq.trans (uEq.trans ux)⟩⟩

#print axioms vp_hod_prefix_real_capture
end UltimateL.HODSeat.RelativeDegree.Vopenka
