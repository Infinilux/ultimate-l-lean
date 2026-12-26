import ColumnSubsetImageRead
namespace UltimateL.RouteCol
set_option maxHeartbeats 2000000
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem countable_image_family {w α g A E : M.Domain} (hw : M.IsOmega w)
    (af : M.IsSetFunctionFromTo J E w A) (ao : M.IsSetSurjectiveOnto J E w A) :
    ∃ C,M.CardinalLessOrEqual J C w ∧ ∀ d a,M.mem d A →
      (∀ x,M.mem x a ↔ M.mem x α ∧ ∃ i,M.mem i w ∧ M.mem i d ∧ Rd_entry_d i x g) → M.mem a C := by
  obtainₛ C,cr,F,ff,fr := ⟪d ∈ A ↦ a | ∀ x,x ∈ a ↔ x ∈ α ∧ ∃ i ∈ w,i ∈ d ∧ rd_entry0_sat_l(i,x,g)⟫ using J
  case total =>
    intro d da
    obtainₛ a,ar := ⟪x ∈ α | ∃ i ∈ w,i ∈ d ∧ rd_entry0_sat_l(i,x,g)⟫
    exact ⟨a,ar⟩
  case unique =>
    intro d da x y hx hy
    exact Z.1.eq_of_same_members x y (fun a=>(hx a).trans (hy a).symm)
  obtain ⟨G,gf,gr⟩ := ZF.fseq_compose_l J Z ff af
  have go : M.IsSetSurjectiveOnto J G w C := by
    intro x xc
    obtain ⟨d,da,dx⟩ := (cr x).mp xc
    obtain ⟨i,iw,id⟩ := ao d da
    exact ⟨i,iw,(gr.2 i x).mpr ⟨d,id,(fr d x).mpr ⟨da,dx⟩⟩⟩
  obtain ⟨h,hi,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z J (hw.isOrdinal K) gf go
  exact ⟨C,⟨h,hi⟩,fun d a da ar=>(cr a).mpr ⟨d,da,ar⟩⟩

include Z in
theorem power_cover_on_counted_cone {w R o S T c x U V α : M.Domain}
    (real : Baire_d J w R)
    (tord : ∀ a,M.mem a T → M.IsOrdinal a)
    (cone : ∀ y,M.mem y R → RelLe (M:=M) o c y → CountedSubsets Z w S T y)
    (xr : M.mem x R) (cx : RelLe (M:=M) o c x)
    (su : Seed (M:=M) S x U) (tv : Seed (M:=M) T x V)
    (oα : M.IsOrdinal α) (nonempty : ∃ a,M.mem a α)
    (ct : let Q := relativeModel Z V
      let VQ := la_model_zf_l V Z tv.transitive
      Q.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP VQ))
        ⟨α,la_ordinal_l V (ZF.models_kpi_l Z) tv.transitive oα⟩
        ⟨w,la_ordinal_l V (ZF.models_kpi_l Z) tv.transitive (real.1.isOrdinal K)⟩) :
    ∃ C : (relativeModel Z V).Domain,
      (relativeModel Z V).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (la_model_zf_l V Z tv.transitive))) C
        ⟨w,la_ordinal_l V (ZF.models_kpi_l Z) tv.transitive (real.1.isOrdinal K)⟩ ∧
      ∀ a,La_d U a → M.MemberSubset a α → M.mem a C.val := by
  let Q := relativeModel Z V
  let CQ := ordinal_real_relative_zfc Z real.1 tord (fn0_of_function_l K ((real.2 x).mp xr)) tv
  let VQ := ZFC.models_zf_l CQ
  let I := kp_pair_l (ZF.modelsKP VQ)
  let qi := la_inner_l Z tv.transitive
  let q : FullMap Q M := ⟨Subtype.val,qi.inj,qi.full⟩
  let w0 : Q.Domain := ⟨w,la_ordinal_l V (ZF.models_kpi_l Z) tv.transitive (real.1.isOrdinal K)⟩
  let α0 : Q.Domain := ⟨α,la_ordinal_l V (ZF.models_kpi_l Z) tv.transitive oα⟩
  let x0 : Q.Domain := ⟨x,tv.contains_right Z⟩
  have ww : Q.IsOmega w0 := la_omega_l V Z tv.transitive real.1
  have oa : Q.IsOrdinal α0 := (image_ordinal_kp_iff_l q.map q.inj q.full (ZF.modelsKP VQ) K).mpr oα
  obtain ⟨a,aa⟩ := nonempty
  have ane : ∃ a,Q.mem a α0 := ⟨⟨a,la_ordinal_l V (ZF.models_kpi_l Z) tv.transitive (oα.mem aa)⟩,aa⟩
  obtain ⟨g,gf,go⟩ := countable_nonempty_enum VQ ct ane
  have xf := (rq_fn_image_l VQ Z q.map q.inj q.full w0 w0 x0).mpr (fn0_of_function_l K ((real.2 x).mp xr))
  obtain ⟨p,b,zero,f,k,D,Y,F,pp,oe,idx,bb,bcode⟩ := hc_surj_pair_code CQ ww oa xf gf go
  let y := q.map b
  have yr : M.mem y R := (real.2 y).mpr (fn0_function_l K ((rq_fn_image_l VQ Z q.map q.inj q.full w0 w0 b).mp bb.1))
  obtain ⟨B,by'⟩ := seed_exists Z o y
  have unpack B U (us : Seed (M:=M) B y U) := relative_packet_unpack VQ Z q ww oe idx bb.1 bcode pp us
  have xy := (rel_le_seed Z by').mpr (unpack o B by').1
  have cy := rel_le_trans Z cx xy
  obtain ⟨U',s'⟩ := seed_exists Z S y
  obtain ⟨V',t'⟩ := seed_exists Z T y
  obtain ⟨A,E,al,el,ef,eo,cover⟩ := cone y yr cy
  have down a (av : La_d V' a) : La_d V a :=
    seed_mono_both Z t' (tv.contains_left Z) b.property tv.transitive av
  let A0 : Q.Domain := ⟨A,down A ((rel_le_seed Z t').mp al)⟩
  let E0 : Q.Domain := ⟨E,down E ((rel_le_seed Z t').mp el)⟩
  have ef0 := fn0_function_l (ZF.modelsKP VQ) ((rq_fn_image_l VQ Z q.map q.inj q.full w0 A0 E0).mpr ef)
  have eo0 : Q.IsSetSurjectiveOnto I E0 w0 A0 := by
    intro a aa
    obtain ⟨i,iw,ia⟩ := eo (q.map a) (q.mem.mpr aa)
    obtain ⟨i',iw',rfl⟩ := (q.full w0 i).mp iw
    exact ⟨i',iw',(image_entry_iff_l q.map q.inj q.full (KP.exists_pair (ZF.modelsKP VQ)) Z.1 ..).mpr ia⟩
  obtain ⟨C,cc,read⟩ := countable_image_family VQ ww ef0 eo0 (α:=α0) (g:=g)
  refine ⟨C,cc,?_⟩
  intro a aU asub
  have aU' := seed_mono_both Z su (s'.contains_left Z) (unpack S U' s').1 s'.transitive aU
  let W := relativeModel Z U'
  let TW := la_model_zf_l U' Z s'.transitive
  let e : FullMap W M := ⟨Subtype.val,(la_inner_l Z s'.transitive).inj,(la_inner_l Z s'.transitive).full⟩
  let w' : W.Domain := ⟨w,la_ordinal_l U' (ZF.models_kpi_l Z) s'.transitive (real.1.isOrdinal K)⟩
  let a' : W.Domain := ⟨a,aU'⟩
  let g' : W.Domain := ⟨q.map g,(unpack S U' s').2⟩
  obtain ⟨d,dsub,dread⟩ := preimage_subset TW Z e (w:=w') (g:=g') (a:=a')
  have dA : M.mem (e.map d) A := cover d.val dsub ((rel_le_seed Z s').mpr d.property)
  let d0 : Q.Domain := ⟨d.val,la_transitive_l V (ZF.models_kpi_l Z) tv.transitive A0.property dA⟩
  have read' (i : M.Domain) (iw : M.mem i (q.map w0)) : M.mem i (q.map d0) ↔
      ∃ z,Rd_entry_d i z (q.map g) ∧ M.mem z a := dread i iw
  obtain ⟨a0,eq,ar⟩ := subset_image_reconstruct VQ Z q gf go asub read'
  exact eq ▸ q.mem.mpr (read d0 a0 dA ar)

#print axioms power_cover_on_counted_cone
end UltimateL.RouteCol
