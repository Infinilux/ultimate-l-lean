import UBDerivedWoodinTransfer
import UBDerivedStemCapture
import YesMetaZFC.SetTheory.InaccessibleEnumeration
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l KE
set_option maxHeartbeats 2400000

include Z ZE in
/-- The exact two directions of the Prikry HOD preservation
lemma imply native Woodin preservation. The coding bound is
the local Woodin itself, not a larger or externally wellordered pool. -/
theorem vp_hod_woodin_preserved (e : FullMap M E) {p : M.Domain} {T : E.Domain}
    {δ : (hb_model_l Z p).Domain}
    (up : ∀ y,Hb_d p y→Hb_d T (e.map y))
    (preserve : ∀ B,E.MemberSubset B (e.map δ.val)→Hb_d T B→
      ∃ B₀,M.MemberSubset B₀ δ.val∧Hb_d p B₀∧e.map B₀=B)
    (woodin : Woodin_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z p))) δ) :
    ∃ δ' : (hb_model_l ZE T).Domain,δ'.val=e.map δ.val∧
      Woodin_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l ZE T))) δ' := by
  let W := hb_model_l Z p
  let A := hb_model_l ZE T
  let ZW := hb_model_zf_l Z p
  let ZA := hb_model_zf_l ZE T
  let CW := hb_model_zfc_l Z p
  let JW := kp_pair_l (ZF.modelsKP ZW)
  let JA := kp_pair_l (ZF.modelsKP ZA)
  let k : FullMap W A := ⟨fun x=>⟨e.map x.val,up x.val x.property⟩,
    fun _ _ eq=>Subtype.ext (e.inj (congrArg Subtype.val eq)),
    fun a y=>⟨fun h=>by
      obtain ⟨x,xa,eq⟩ := (e.full a.val y.val).mp h
      exact ⟨⟨x,ha_trans_l a.property xa⟩,xa,Subtype.ext eq⟩,
      fun ⟨x,xa,eq⟩=>show E.mem y.val (e.map a.val) from (congrArg Subtype.val eq) ▸ e.mem.mpr xa⟩⟩
  have wood := woodin
  obtain ⟨w,X,hw,above,reg,strong,rank,_⟩ := wood
  obtain ⟨f,bj⟩ := ZFC.inaccessible_enumeration_l JW CW hw above reg strong rank
  obtain ⟨g,gi⟩ := ZF.exists_inverseBijection ZW JW bj
  have pres (B : A.Domain) (sub : A.MemberSubset B (k.map δ)) :
      ∃ B₀ : W.Domain,W.MemberSubset B₀ δ∧k.map B₀=B := by
    obtain ⟨B₀,bs,bh,eq⟩ := preserve B.val
      (fun y yb=>sub ⟨y,ha_trans_l B.property yb⟩ yb) B.property
    exact ⟨⟨B₀,bh⟩,fun y hy=>bs y.val hy,Subtype.ext eq⟩
  exact ⟨k.map δ,rfl,vp_preserved_woodin ZW ZA k rank gi.1 pres woodin⟩

include Z ZE in
/-- Local HOD_{S,s} Woodin, preserved by the already constructed
master, is a literal Woodin in HOD_{S,g}. The upward inclusion
evaluates OD codes in the definable old principal class. -/
theorem vp_preserved_stem_woodin (e : FullMap M E) {w R S D s n U p : M.Domain}
    {g T q : E.Domain}
    (seed : Seed (M:=M) S R U) (all : ∀ y,La_d U y)
    (ords : ∀ i,E.IsOrdinal i→∃ j,e.map j=i)
    (real' : Baire_d I (e.map w) (e.map R))
    (sn : M.IsSetFunctionFromTo J s n D) (no : M.IsOrdinal n)
    (gf : E.IsSetFunctionFromTo I g (e.map w) (e.map D))
    (ss : E.MemberSubset (e.map s) g)
    (base : KPair_d E T (e.map S) g)
    (p0 : KPair_d M p S s) (pair : KPair_d E q (e.map p) g)
    {δ : (hb_model_l Z p).Domain}
    (preserve : ∀ B,E.MemberSubset B (e.map δ.val)→Ob_d q B→
      ∃ B₀,M.MemberSubset B₀ δ.val∧Hb_d p B₀∧e.map B₀=B)
    (woodin : Woodin_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z p))) δ) :
    ∃ δ' : (hb_model_l ZE T).Domain,δ'.val=e.map δ.val∧
      Woodin_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l ZE T))) δ' := by
  have sn' := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full sn
  have no' := (KP.kp_ord_image_l K KE e.map e.inj e.full).mp no
  have p0' := (image_kpair_iff_l K ZE.1 e.map e.inj e.full).mp p0
  obtain ⟨po,_,tq⟩ := vp_stem_parameters ZE base p0' pair no' sn' gf ss
  have so := (ordered_pair_ob ZE base).1
  have ro := baire_is_ob ZE (p:=T) real'
  obtain ⟨v,vpair⟩ := I.total (e.map S) (e.map R)
  have vo := ob_pair_l ZE T so ro vpair
  have uo := ob_trans_l ZE vo (seed_ob ZE vpair (vp_seed_image ZE Z e seed))
  exact vp_hod_woodin_preserved Z ZE e
    (fun y yh=>vp_ground_hod_up Z ZE e ords seed.transitive all uo po yh)
    (fun B Bs Bh=>preserve B Bs (ob_trans_l ZE tq (oa_bracket_l.mp (ha_oa_l Bh)))) woodin

#print axioms vp_hod_woodin_preserved
#print axioms vp_preserved_stem_woodin
end UltimateL.HODSeat.RelativeDegree.Vopenka
