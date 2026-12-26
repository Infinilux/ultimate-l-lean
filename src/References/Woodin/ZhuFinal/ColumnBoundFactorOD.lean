import ColumnOrdinalRealZFC
import UBRelativeDegreeODChoice
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
/-- Every object of the actual relative factor L(S,x), where S is a
set of ordinals and x is a real, is OD from the literal pair (S,x)
in the ambient ZF model. The real is the index, not a selected
representative of a relative degree. -/
theorem relative_factor_all_ob {w S x T p : M.Domain}
    (hw : M.IsOmega w) (ord : ∀ a,M.mem a S → M.IsOrdinal a)
    (xf : Fn0_d w w x) (seed : Seed (M:=M) S x T)
    (pair : KPair_d M p S x) : ∀ y,La_d T y → Ob_d p y := by
  obtain ⟨so,xo⟩ := ordered_pair_ob Z pair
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

#print axioms relative_factor_all_ob
end UltimateL.RouteCol
