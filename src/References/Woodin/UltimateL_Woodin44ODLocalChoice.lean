import UltimateL_Woodin44ODDenseCount
import UltimateL_WoodinGHLowDefinition
import YesMetaZFC.SetTheory.InnerModel.Relative.WellOrderedSeed
import YesMetaZFC.SetTheory.InnerModel.Relative.TransitiveRecognition

/-! For the actual Chan–Jackson local models there is no assumption of
local choice: the parameter p is an ordinal set and x an actual Baire
real. Inside L(p,x) the transitive seed is itself hereditarily OD from
the ordered pair (p,x), hence natively wellorderable. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative
open Internal Descriptive UltimateL.Sealing UltimateL.Intro LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z
theorem gh_cj_seed_hod {w p x T : M.Domain} (hw : M.IsOmega w)
    (po : ∀ i, M.mem i p → M.IsOrdinal i) (xf : Fn0_d w w x) (sd : Seed (M:=M) p x T) :
    ∃ k, Hb_d k T := by
  obtain ⟨k,kpx⟩ := J.total p x
  obtain ⟨op,ox⟩ := ob_pair_components_l Z k (ob_parameter_l Z k) kpx
  have ph : Hb_d k p := ha_of_members_l Z (oa_bracket_l.mpr op)
    (fun i ip => ha_ordinal_l Z false k (po i ip))
  have xh : Hb_d k x := ha_of_members_l Z (oa_bracket_l.mpr ox) (by
    intro v vx
    obtain ⟨i,iw,b,bw,iv⟩ := xf.1 v vx
    exact ha_kpair_l Z (ha_ordinal_l Z false k ((hw.isOrdinal K).mem iw))
      (ha_ordinal_l Z false k ((hw.isOrdinal K).mem bw)) iv)
  obtain ⟨a,ap,tc⟩ := sd
  obtain ⟨u,uh,law⟩ := ha_pair_l Z ph xh
  have eq := Z.1.eq_of_same_members u a (fun i => (law i).trans (ap i).symm)
  exact ⟨k,ha_tc_closed_l Z (eq ▸ uh) tc⟩

theorem gh_cj_real_ordinal_seed_zfc {w p x T : M.Domain} (hw : M.IsOmega w)
    (po : ∀ i, M.mem i p → M.IsOrdinal i) (xf : Fn0_d w w x) (sd : Seed (M:=M) p x T) :
    (relativeModel Z T).Models ZFC := by
  let N := relativeModel Z T
  let W := la_model_zf_l T Z sd.transitive
  let I := kp_pair_l (ZF.modelsKP W)
  let inner := la_inner_l Z sd.transitive
  let e : FullMap N M := ⟨Subtype.val,inner.inj,inner.full⟩
  let p' : N.Domain := ⟨p,sd.contains_left Z⟩
  let x' : N.Domain := ⟨x,sd.contains_right Z⟩
  let t : N.Domain := ⟨T,la_seed_l T (ZF.models_kpi_l Z)⟩
  obtain ⟨v,vo⟩ := ZF.exists_omega W
  have same : e.map v=w := (image_omega_kp_l e.map e.inj e.full W K vo).eq_l Z.1 hw
  have pord i (ip : N.mem i p') : N.IsOrdinal i :=
    (image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mpr (po i.val ip)
  have fx : Fn0_d v v x' := (rq_fn_image_l W Z e.map e.inj e.full v v x').mpr (by
    change Fn0_d (e.map v) (e.map v) x
    simpa only [same] using xf)
  obtain ⟨t',native⟩ := seed_exists W p' x'
  have up := native.image Z W (e:=e.map) ⟨e.inj,e.full,fun a oa =>
    ⟨⟨a,la_ordinal_l T (ZF.models_kpi_l Z) sd.transitive oa⟩,rfl⟩⟩
  have eq : t' = t := Subtype.ext ((show Seed (M:=M) p x (e.map t') from up).unique Z sd)
  obtain ⟨k,hk⟩ := gh_cj_seed_hod W vo pord fx (eq ▸ native)
  let L := hb_model_l W k
  let C := hb_model_zfc_l W k
  let j : FullMap L N :=
    ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun b y =>
      ⟨fun h => ⟨⟨y,ha_trans_l b.property h⟩,h,rfl⟩,fun ⟨_,h,eq'⟩ => eq' ▸ h⟩⟩
  let u : L.Domain := ⟨t,hk⟩
  obtain ⟨μ,oμ,f,inj⟩ := gh_cj_local_wellordered W C j u
  have trans : N.TransitiveSet t := fun a at' b ba => sd.transitive a.val at' b.val ba
  have choice := la_wellordered_seed_choice_l W trans oμ (show N.IsSetInjectionFromTo I f t μ from inj)
    (la_model_all_l Z sd.transitive)
  exact ⟨W.1, fun _ ax => by cases ax with | zf h => exact W.2 _ h | choice => exact choice⟩


/-- Each actual S-ordinal/d-real source L(S,d) has, in the original
AD+DC universe, a single countable envelope for *all* local subsets
of the actual product poset.  The coded point filters are constructed
internally, and meet local HOD[S]-dense sets, not all dense sets in L. -/
theorem gh_cj_actual_product_dense_envelope {w R p x T : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (po : ∀ i, M.mem i p → M.IsOrdinal i) (xr : M.mem x R)
    (sd : Seed (M:=M) p x T) :
    let N := relativeModel Z T
    let W := la_model_zf_l T Z sd.transitive
    let p' : N.Domain := ⟨p,sd.contains_left Z⟩
    ∃ (v X I₀ U D : N.Domain), Baire_d (kp_pair_l (ZF.modelsKP W)) v X ∧
      Hb_d p' I₀ ∧ GhCjCodePool W p' X I₀ ∧
      N.IsCartesianProduct (kp_pair_l (ZF.modelsKP W)) U I₀ I₀ ∧ N.IsPowerSetOf D U ∧
      M.CardinalLessOrEqual J X.val w ∧ M.CardinalLessOrEqual J I₀.val w ∧
      M.CardinalLessOrEqual J U.val w ∧ M.CardinalLessOrEqual J D.val w ∧
      ∀ a, N.mem a X → ∃ F, (∀ i, N.mem i F ↔ N.mem i I₀ ∧
        ∃ B, GhCjODMin W p' B i ∧ N.mem a B) ∧
        ∀ V, Hb_d p' V → N.MemberSubset V I₀ →
        (∀ i, N.mem i I₀ → ∃ j, N.mem j V ∧ GhCjStronger W p' j i) →
        ∃ j, N.mem j F ∧ N.mem j V := by
  let N := relativeModel Z T
  let W := la_model_zf_l T Z sd.transitive
  let I := kp_pair_l (ZF.modelsKP W)
  let p' : N.Domain := ⟨p,sd.contains_left Z⟩
  let inner := la_inner_l Z sd.transitive
  let e : FullMap N M := ⟨Subtype.val,inner.inj,inner.full⟩
  obtain ⟨v,vo⟩ := ZF.exists_omega W
  obtain ⟨X,localreal⟩ := baire_exists_l I W vo
  have same : e.map v=w := (image_omega_kp_l e.map e.inj e.full W K vo).eq_l Z.1 real.1
  have xsub : M.MemberSubset (e.map X) R := by
    intro y yX
    obtain ⟨a,ax,rfl⟩ := (e.full X y).mp yX
    apply (real.2 (e.map a)).mpr
    have fx := (rq_fn_image_l W Z e.map e.inj e.full v v a).mp (fn0_of_function_l (ZF.modelsKP W) ((localreal.2 a).mp ax))
    simpa only [same] using (fn0_function_l K fx)
  obtain ⟨I₀,hh,codes,filters⟩ := gh_vopenka_hod_coded_filters W
    (ob_of_od_l W p' (gh_baire_od W localreal))
  have CL := gh_cj_real_ordinal_seed_zfc Z real.1 po (fn0_of_function_l K ((real.2 x).mp xr)) sd
  obtain ⟨U,D,prod,pow,xc,ic,uc,dc'⟩ :=
    gh_vopenka_countable_product_denses Z CL e real ad dc xsub codes
  exact ⟨v,X,I₀,U,D,localreal,hh,codes,prod,pow,xc,ic,uc,dc',filters⟩

#print axioms gh_cj_actual_product_dense_envelope

#print axioms gh_cj_seed_hod
#print axioms gh_cj_real_ordinal_seed_zfc
end UltimateL.Intro.RankMarker



