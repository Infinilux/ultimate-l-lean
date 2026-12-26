import UBDerivedCountableInaccessible
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M W E : Structure.{0}} (Z : M.Models ZF) (CW : W.Models ZFC) (ZE : E.Models ZF)
local_alias "ZW" => ZFC.models_zf_l CW
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "IE" => kp_pair_l KE
set_option maxHeartbeats 3000000
include Z CW ZE in
/-- Absorb an already actual small generic extension into a genuine
κ-collapse obtained with original DC. A larger inaccessible δ that
is countable in the original universe bounds the complete dense
family in the small extension. -/
theorem vp_small_extension_collapse (e : FullMap M E) (j : FullMap W E)
    {w R χ : M.Domain} {ω κ δ Q T b P L : W.Domain} {H : W.Domain→Prop}
    (real : Baire_d I w R) (dc : Dc_d I w) (real' : Baire_d IE (e.map w) (e.map R))
    (hw : W.IsOmega ω) (big : W.IsUncountableCardinal J ω κ) (κδ : W.mem κ δ)
    (reg : W.IsRegularCardinal J δ) (strong : W.IsStrongLimitCardinal J δ)
    (eq : j.map δ=e.map χ) (count : M.CardinalLessOrEqual I χ w)
    (O : Cond_order_d W Q T Q) (small : Generic_d W Q T Q H)
    (hb : H b) (top : ∀q,W.mem q Q→Entry_d W q b T)
    (sz : W.CardinalLessOrEqual J Q κ)
    (space : Fseq_space_d J ω κ P) (LO : Cond_order_d W P L P)
    (typed : ∀ q,W.mem q L→∃ a b,KPair_d W q a b)
    (order : ∀ p q,Entry_d W p q L↔W.mem p P∧W.mem q P∧W.MemberSubset q p)
    (i : FullMap (extension_l W ZW Q T Q H) E)
    (ground : ∀ a y,Gval_d W Q T Q H a y→i.map y=j.map a) :
    ∃ F,E.MemberSubset F (j.map P)∧
      ∃ (_ : Generic_d W P L P (fun q=>E.mem (j.map q) F)),
      ∃ r : FullMap (extension_l W ZW P L P (fun q=>E.mem (j.map q) F)) E,
        (∀ a y,Gval_d W P L P (fun q=>E.mem (j.map q) F) a y→r.map y=j.map a)∧
        ∀ x : (extension_l W ZW Q T Q H).Domain,∃ y,r.map y=i.map x := by
  let A := extension_l W ZW Q T Q H
  let CA := preserves_zfc_l O CW small
  let ZA := ZFC.models_zf_l CA
  let JA := kp_pair_l (ZF.modelsKP ZA)
  obtain ⟨k₀,ck,kf,ki⟩ := check_map_l O ZW small hb
  let k : FullMap W A := ⟨k₀,ki,kf⟩
  have align a : i.map (k.map a)=j.map a := ground a (k.map a) ((gval_check_map_l O ZW small hb k.map ck a (k.map a)).mpr rfl)
  have wδ := reg.isCardinal.1.transitive κ κδ ω big.2
  obtain ⟨regA,strongA⟩ := small_inaccessible_l CW hw wδ sz κδ reg strong O small hb k.map k.inj k.full ck
  have hwA := image_omega_l (hEN:=ZA.1) k.map k.inj k.full ZW (internal_foundation_l O ZW small) hw
    (fun x=>KP.difference_exists_d (ZF.modelsKP ZA) x (k.map ω))
  obtain ⟨V,rank⟩ := ZF.v_exists_l JA ZA regA.isCardinal.1
  have wV := ZF.v_ordinal_mem_l JA ZA rank (k.mem.mpr wδ)
  have κV := ZF.v_ordinal_mem_l JA ZA rank (k.mem.mpr κδ)
  have fsA := image_fseq_l ZW ZA k.map k.inj k.full hw hwA space
  have PV := ZF.v_fseq_mem_l JA ZA rank regA.isLimitOrdinal hwA wV κV fsA
  have rel : ∀ p,A.mem p (k.map L)→∃ a,A.mem a (k.map P)∧∃ b,A.mem b (k.map P)∧KPair_d A p a b := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := (k.full L p).mp hp
    obtain ⟨a,b,ab⟩ := typed q hq
    have eab : Entry_d W a b L := ⟨q,ab,hq⟩
    exact ⟨k.map a,k.mem.mpr ((order a b).mp eab).1,k.map b,k.mem.mpr ((order a b).mp eab).2.1,image_kpair_l k.map k.full ab⟩
  have LV := v_relation_mem_l JA rank regA.isLimitOrdinal PV rel
  have ordA := image_cond_order_l KW ZA.1 k.map k.inj k.full LO
  obtain ⟨p,empty,pw⟩ := hw.1.1
  have pP := (space p).mpr ⟨p,pw,ds_empty_fun_l J empty⟩
  obtain ⟨G,gsub,_,gen⟩ := vp_rank_window_generic Z CA ZE e i real dc real' hwA (k.mem.mpr wδ) regA strongA rank PV LV
    ((align δ).trans eq) count ordA (k.mem.mpr pP)
  have sub : E.MemberSubset (e.map G) (j.map P) := align P ▸ gsub
  exact vp_actual_pair_collapse CW ZE j O small hb top hw big sz space LO order k ck i align sub gen

#print axioms vp_small_extension_collapse
end UltimateL.HODSeat.RelativeDegree.Vopenka
