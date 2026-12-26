import ColumnVpConeODCapture
import ColumnCollapseSubsetCode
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
theorem relative_factor_all_hb {w S x T p : M.Domain}
    (hw : M.IsOmega w) (ord : ∀ a,M.mem a S → M.IsOrdinal a)
    (xf : Fn0_d w w x) (seed : Seed (M:=M) S x T)
    (pair : KPair_d M p S x) : ∀ y,La_d T y → Hb_d p y := by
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
  exact ha_trans_l Y₀.property (eq.symm ▸ yY)

/-- Maximal code cone: every ordinal definable subset of a locally
countable set is actually in that same relative factor. -/
theorem local_od_counted_subset {w R S x U p a b F : M.Domain}
    (real : Baire_d J w R) (ord : ∀q, M.mem q S → M.IsOrdinal q)
    (xr : M.mem x R) (seed : Seed (M:=M) S x U) (pair : KPair_d M p S x)
    (cap : ∀y,M.mem y R→Ob_d p y→La_d U y)
    (al : La_d U a) (fl : La_d U F)
    (ff : M.IsSetFunctionFromTo J F w a)
    (fo : M.IsSetSurjectiveOnto J F w a)
    (sub : M.MemberSubset b a) (bod : Ob_d p b) : La_d U b := by
  have hh := relative_factor_all_hb Z real.1 ord (fn0_of_function_l K ((real.2 x).mp xr)) seed pair
  have hb : Hb_d p b := ha_of_members_l Z (oa_bracket_l.mpr bod)
    (fun z zb=>ha_trans_l (hh a al) (sub z zb))
  let H := hb_model_l Z p
  let W := hb_model_zf_l Z p
  let e : FullMap H M := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun z y=>⟨fun h=>⟨⟨y,ha_trans_l z.property h⟩,h,rfl⟩,fun ⟨v,h,eq⟩=>eq ▸ h⟩⟩
  let w₀ : H.Domain := ⟨w,ha_ordinal_l Z false p (real.1.isOrdinal K)⟩
  let b₀ : H.Domain := ⟨b,hb⟩
  let F₀ : H.Domain := ⟨F,hh F fl⟩
  obtain ⟨v,vw⟩ := ZF.exists_omega W
  have ev : e.map v=w := (real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K vw)).symm
  have eqw : v=w₀ := e.inj ev
  have hw : H.IsOmega w₀ := eqw ▸ vw
  obtain ⟨r,rb,read⟩ := preimage_binary W Z e (g:=F₀) (a:=b₀) hw
  have rreal : M.mem r.val R := (real.2 r.val).mpr (fn0_function_l K
    ((rq_fn_image_l W Z e.map e.inj e.full w₀ w₀ r).mp rb.1))
  have rl := cap r.val rreal (oa_bracket_l.mp (ha_oa_l r.property))
  let N := relativeModel Z U
  let V := la_model_zf_l U Z seed.transitive
  let i : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let w' : N.Domain := ⟨w,la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive (real.1.isOrdinal K)⟩
  let a' : N.Domain := ⟨a,al⟩
  let F' : N.Domain := ⟨F,fl⟩
  let r' : N.Domain := ⟨r.val,rl⟩
  have gf := fn0_function_l (ZF.modelsKP V) ((rq_fn_image_l V Z i.map i.inj i.full w' a' F').mpr (fn0_of_function_l K ff))
  have go : N.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP V)) F' w' a' := by
    intro z za
    obtain ⟨n,nw,nz⟩ := fo z.val za
    obtain ⟨n',nw',eq⟩ := (i.full w' n).mp nw
    exact ⟨n',nw',(image_entry_iff_l i.map i.inj i.full (KP.exists_pair (ZF.modelsKP V)) Z.1 ..).mpr (eq.symm ▸ nz)⟩
  obtain ⟨d,eq⟩ := binary_collapse_reconstruct V Z i (b:=r') gf go sub read
  exact eq ▸ d.property

#print axioms relative_factor_all_hb
#print axioms local_od_counted_subset
end UltimateL.RouteCol

