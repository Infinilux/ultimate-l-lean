import ColumnDirectSubsetStable
import ColumnBoundFactorCarrier
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

include Z in
theorem vp_direct_relative_ob {w S x T p : M.Domain}
    (hw : M.IsOmega w) (ord : ∀ a,M.mem a S → M.IsOrdinal a)
    (xf : Fn0_d w w x) (seed : Seed (M:=M) S x T)
    (so:Ob_d p S) (xo:Ob_d p x): ∀ y,La_d T y → Ob_d p y := by
  have hs : Hb_d p S := ha_of_members_l Z (oa_bracket_l.mpr so)
    (fun a sa=>ha_ordinal_l Z false p (ord a sa))
  have hx : Hb_d p x := by
    apply ha_of_members_l Z (oa_bracket_l.mpr xo)
    intro a ax
    obtain ⟨i,iw,j,jw,ij⟩ := xf.1 a ax
    exact ha_kpair_l Z (ha_ordinal_l Z false p ((hw.isOrdinal K).mem iw))
      (ha_ordinal_l Z false p ((hw.isOrdinal K).mem jw)) ij
  obtain ⟨p',pp',tc⟩ := seed
  obtain ⟨q,hq,qr⟩ := ha_pair_l Z hs hx
  have eq : q=p' := Z.1.eq_of_same_members q p' (fun a=>(qr a).trans (pp' a).symm)
  have hT : Hb_d p T := ha_tc_closed_l Z (eq ▸ hq) tc
  let H := hb_model_l Z p
  let v : H.Domain → M.Domain := Subtype.val
  have vi : Function.Injective v := fun _ _ eq => Subtype.ext eq
  have vf a y : M.mem y (v a) ↔ ∃ b,H.mem b a ∧ v b = y :=
    ⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩
  have native : H.Models KPi := ZF.models_kpi_l (hb_model_zf_l Z p)
  intro y alive
  obtain ⟨α,Y,lev,yY⟩ := alive
  let t : H.Domain := ⟨T,hT⟩
  let a : H.Domain := ⟨α,ha_ordinal_l Z false p lev.1⟩
  obtain ⟨Y₀,hY₀⟩ := ja_value_exists_l t native a
  have out := ja_value_image_l (M:=H) (N:=M) Subtype.val vi vf (S:=t) (α:=a) (Y:=Y₀) hY₀
  have eq := ja_value_unique_l (M:=M) T (ZF.models_kpi_l Z)
    (a:=α) (X:=Y₀.val) (Y:=Y) out lev.2
  exact oa_bracket_l.mp (ha_oa_l (ha_trans_l Y₀.property (eq.symm ▸ yY)))

include Z in
theorem vp_direct_ob_value {p D B f d a:M.Domain} (ff:M.IsSetFunctionFromTo J f D B)
    (fo:Ob_d p f) (do':Ob_d p d) (da:Rd_entry_d d a f):Ob_d p a := by
  let φ:UnarySchema 2:=⟨closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)⟩
  let ρ:Env M 2:=⟨fun i=>[d,f].get i,fun _=>d⟩
  apply ob_closed_l Z p φ ρ (Fin.cases do' (Fin.cases fo (fun i=>i.elim0)))
  intro y
  have read : φ.denote ρ y↔Rd_entry_d d y f := by
    simp only [φ,ρ,schema_eval,rd_entry0_sat_l Z.1];rfl
  exact read.trans ⟨fun dy=>ff.1.2 d y a dy da,fun eq=>eq.symm ▸ da⟩

include Z in
theorem vp_direct_packet_factor_ob {w x cf D B a d S T y:M.Domain}
    (hw:M.IsOmega w) (xf:Fn0_d w w x) (pair:KPair_d M a cf x)
    (ff:M.IsSetFunctionFromTo J cf D B) (ds:Rd_entry_d d S cf)
    (ord:∀i,M.mem i S→M.IsOrdinal i) (seed:Seed (M:=M) S x T)
    (alive:La_d T y):∃p,KPair_d M p a d∧Ob_d p y := by
  obtain ⟨p,pp⟩:=J.total a d
  obtain ⟨ao,do'⟩:=ordered_pair_ob Z pp
  obtain ⟨cfa,xa⟩:=ordered_pair_ob Z pair
  have cfo:=ob_trans_l Z ao cfa
  have xo:=ob_trans_l Z ao xa
  have so:=vp_direct_ob_value Z ff cfo do' ds
  exact ⟨p,pp,vp_direct_relative_ob Z hw ord xf seed so xo y alive⟩

#print axioms vp_direct_relative_ob
#print axioms vp_direct_ob_value
#print axioms vp_direct_packet_factor_ob
end UltimateL.RouteCol

