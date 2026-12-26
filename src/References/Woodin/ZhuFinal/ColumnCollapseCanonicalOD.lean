import ColumnCollapseGeneratorFinal
import UBRelativeDegreeODChoice
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem vp_hb_pair {B a b p : M.Domain} (ha : Hb_d B a) (hb : Hb_d B b)
    (pair : Pair_d M p a b) : Hb_d B p := by
  have obA := oa_bracket_l.mp (ha_oa_l ha)
  have obB := oa_bracket_l.mp (ha_oa_l hb)
  let φ : UnarySchema 2 := ⟨closedₛ pair0_m .newest (.bound 1) (.bound 2)⟩
  let ρ : Env M 2 := ⟨fun i=>[a,b].get i,fun _=>a⟩
  have ob : Ob_d B p := by
    apply ob_closed_l Z B φ ρ (Fin.cases obA (Fin.cases obB (fun i=>i.elim0)))
    intro q
    have sat : φ.denote ρ q↔Pair_d M q a b := readₛ pair0_sat_l Z.1 _ _ _ _
    exact sat.trans ⟨fun h=>Z.1.eq_of_same_members q p (fun x=>(h x).trans (pair x).symm),
      fun eq=>eq.symm ▸ pair⟩
  exact ha_of_members_l Z (oa_bracket_l.mpr ob) (fun y hy=>((pair y).mp hy).elim
    (fun eq=>eq.symm ▸ ha) (fun eq=>eq.symm ▸ hb))
include Z in
theorem vp_hb_kpair {B a b p : M.Domain} (ha : Hb_d B a) (hb : Hb_d B b)
    (pair : KPair_d M p a b) : Hb_d B p := by
  obtain ⟨s,t,si,pa,pt⟩ := pair
  have hs : Pair_d M s a a := fun x=>(si x).trans ⟨fun eq=>.inl eq,fun h=>h.elim id id⟩
  exact vp_hb_pair Z (vp_hb_pair Z ha ha hs) (vp_hb_pair Z ha hb pa) pt

include Z in
theorem vp_ob_real_hb {B w r : M.Domain} (hw : M.IsOmega w)
    (rf : Fn0_d w w r) (ro : Ob_d B r) : Hb_d B r := by
  apply ha_of_members_l Z (oa_bracket_l.mpr ro)
  intro p pr
  obtain ⟨i,iw,j,jw,pair⟩ := rf.1 p pr
  exact vp_hb_kpair Z (ha_ordinal_l Z false B (hw.members_areOrdinals K i iw))
    (ha_ordinal_l Z false B (hw.members_areOrdinals K j jw)) pair

include Z in
/-- In the actual L(S,r) extension, every object has an ordinal
definition from the sole parameter (S,r). This supplies a canonical
least code, without choosing any generating real of an old degree. -/
theorem vp_ordinal_real_all_ob {w S r U p : M.Domain} (hw : M.IsOmega w)
    (so : ∀a,M.mem a S→M.IsOrdinal a) (rf : Fn0_d w w r)
    (seed : Seed (M:=M) S r U) (all : ∀y,La_d U y)
    (pair : KPair_d M p S r) : ∀y,Ob_d p y := by
  obtain ⟨os,or⟩ := ordered_pair_ob Z pair
  have hs : Hb_d p S := ha_of_members_l Z (oa_bracket_l.mpr os)
    (fun a as=>ha_ordinal_l Z false p (so a as))
  have hr : Hb_d p r := vp_ob_real_hb Z hw rf or
  let H := hb_model_l Z p
  let W := hb_model_zf_l Z p
  let e : FullMap H M := ⟨Subtype.val,fun _ _ eq=>Subtype.ext eq,fun a y=>⟨
    fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  have ord a (oa : M.IsOrdinal a) : ∃b,H.IsOrdinal b∧e.map b=a := by
    let b : H.Domain := ⟨a,ha_ordinal_l Z false p oa⟩
    exact ⟨b,(image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mpr oa,rfl⟩
  intro y
  obtain ⟨z,eq⟩ := vp_la_full_capture W Z e seed ord (a:=⟨S,hs⟩) (b:=⟨r,hr⟩) rfl rfl (all y)
  exact eq ▸ (oa_bracket_l.mp (ha_oa_l z.property))

#print axioms vp_ordinal_real_all_ob
end UltimateL.RouteCol

