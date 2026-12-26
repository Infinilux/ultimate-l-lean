import ColumnExternalSplitter
import YesMetaZFC.SetTheory.Card.CountableUnion
import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealObject
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate HCActual / hcActual_m (w x) in M :=
  ⟪∃ T h,Kc_cover_d(w,T,h,x)⟫
set_predicate HCTransCover / hcTransCover_m (w x T) in M :=
  ⟪∃ h,Kc_cover_d(w,T,h,x)⟫

omit Z in
theorem hc_member {w x y : M.Domain} (hc : HCActual (M:=M) w x) (yx : M.mem y x) :
    HCActual (M:=M) w y := by
  obtain ⟨T,h,tr,xt,fn,inj⟩ := hc
  exact ⟨T,h,tr,tr x xt y yx,fn,inj⟩

theorem hc_countable_set (AC : M.Models ZFC) {w A : M.Domain}
    (hw : M.IsOmega w) (ct : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AC))) A w)
    (members : ∀ x,M.mem x A → HCActual (M:=M) w x) :
    HCActual (M:=M) w A := by
  let Z := ZFC.models_zf_l AC
  let K := ZF.modelsKP Z
  let J := kp_pair_l K
  let φ : BinarySchema 1 := ⟨closedₛ hcTransCover_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _=>w,fun _=>w⟩
  have sat x T : φ.denote ρ x T ↔ HCTransCover (M:=M) w x T := by
    exact hcTransCover_sat_l Z.1 ((ρ.push x).push T) (.bound 2) (.bound 1) .newest
  obtain ⟨D,dr⟩ := ZF.collection_exists_d Z φ ρ A (fun x xa=>by
    obtain ⟨T,h,cover⟩ := members x xa
    exact ⟨T,(sat x T).mpr ⟨h,cover⟩⟩)
  obtain ⟨f,ff,fr⟩ := ZFC.uniformize_formula_l J AC φ ρ (X:=A) (Y:=D) dr
  obtain ⟨R,rr⟩ := ZF.exists_range_of_setFunction Z J ff.1 ff.2.1
  have fnR : M.IsSetFunctionFromTo J f A R := ⟨ff.1,ff.2.1,fun x xa=>by
    obtain ⟨T,TD,xt⟩ := ff.2.2 x xa; exact ⟨T,(rr T).mpr ⟨x,xt⟩,xt⟩⟩
  obtain ⟨g,gj⟩ := ZFC.surjection_bound_l J AC fnR (fun T tr=>by
    obtain ⟨x,xt⟩ := (rr T).mp tr; exact ⟨x,ff.input_mem_of_pairMember xt,xt⟩)
  obtain ⟨k,kj⟩ := ct
  have cR := ZF.exists_compositionInjection Z J gj kj
  have cv T (tr : M.mem T R) : ∃ x h,Kc_cover_d w T h x := by
    obtain ⟨x,xt⟩ := (rr T).mp tr
    obtain ⟨h,hc⟩ := (sat x T).mp (fr x T xt)
    exact ⟨x,h,hc⟩
  obtain ⟨U,ur⟩ := KP.exists_union K R
  have cu := ZFC.countable_union_l J AC hw cR ur (fun T tr=>by
    obtain ⟨x,h,hc⟩ := cv T tr
    have fn := fn0_function_l K hc.2.2.1
    exact ⟨h,fn,fun a b i ai bi=>hc.2.2.2 a (fn.input_mem_of_pairMember ai) b
      (fn.input_mem_of_pairMember bi) i (fn.output_mem_of_pairMember ai) ai bi⟩)
  have trU : M.TransitiveSet U := by
    intro x xu y yx
    obtain ⟨T,tr,xt⟩ := (ur x).mp xu
    obtain ⟨a,h,cover⟩ := cv T tr
    exact (ur y).mpr ⟨T,tr,cover.1 x xt y yx⟩
  have aU : M.MemberSubset A U := by
    intro x xa
    obtain ⟨T,_,xt⟩ := ff.2.2 x xa
    obtain ⟨h,hc⟩ := (sat x T).mp (fr x T xt)
    exact (ur x).mpr ⟨T,(rr T).mpr ⟨x,xt⟩,hc.2.1⟩
  obtain ⟨V,vr⟩ := KP.exists_insert K U A
  have trV : M.TransitiveSet V := by
    intro x xv y yx
    exact (vr y).mpr (.inl (((vr x).mp xv).elim (fun xu=>trU x xu y yx) (fun eq=>aU y (eq ▸ yx))))
  obtain ⟨h,hj⟩ := ZF.infinite_insert_l J Z hw
    ⟨ZF.omega_cardinal_l J Z hw,ZF.exists_inclusionInjection Z J (fun _ h=>h)⟩ cu vr
  exact ⟨V,h,trV,(vr A).mpr (.inr rfl),fn0_of_function_l K hj.1,fun a _ b _ i _ ai bi=>hj.2 a b i ai bi⟩

theorem hc_nat (AC : M.Models ZFC) {w n : M.Domain} (hw : M.IsOmega w) (nw : M.mem n w) :
    HCActual (M:=M) w n := by
  let Z := ZFC.models_zf_l AC
  let K := ZF.modelsKP Z
  let J := kp_pair_l K
  obtain ⟨h,hj⟩ := ZF.exists_identityBijection Z J w
  exact ⟨w,h,(hw.isOrdinal K).transitive,nw,fn0_of_function_l K hj.1.1,fun a _ b _ i _ ai bi=>hj.1.2 a b i ai bi⟩

theorem hc_unordered_pair (AC : M.Models ZFC) {w p x y : M.Domain} (hw : M.IsOmega w)
    (hx : HCActual (M:=M) w x) (hy : HCActual (M:=M) w y) (pair : Pair_d M p x y) :
    HCActual (M:=M) w p := by
  let Z := ZFC.models_zf_l AC
  let K := ZF.modelsKP Z
  let J := kp_pair_l K
  obtain ⟨o,oe,ow⟩ := hw.1.1
  obtain ⟨a,ar⟩ := KP.exists_singleton K x
  have af := ZF.finite_insert_l J Z hw (ZF.finite_empty_l J Z hw oe)
    (fun z=>(ar z).trans ⟨Or.inr,fun h=>h.elim (fun h=>(oe z h).elim) id⟩)
  have pf := ZF.finite_insert_l J Z hw af (fun z=>(pair z).trans (or_congr (ar z).symm Iff.rfl))
  exact hc_countable_set AC hw (ZF.finite_countable_l J Z hw pf)
    (fun z zp=>((pair z).mp zp).elim (fun eq=>eq.symm ▸ hx) (fun eq=>eq.symm ▸ hy))

theorem hc_actual_pair (AC : M.Models ZFC) {w p x y : M.Domain} (hw : M.IsOmega w)
    (hx : HCActual (M:=M) w x) (hy : HCActual (M:=M) w y) (pair : KPair_d M p x y) :
    HCActual (M:=M) w p := by
  obtain ⟨s,t,ss,st,pt⟩ := pair
  have hs := hc_unordered_pair AC hw hx hx (fun z=>(ss z).trans ⟨Or.inl,fun h=>h.elim id id⟩)
  exact hc_unordered_pair AC hw hs (hc_unordered_pair AC hw hx hy st) pt

theorem hc_actual_function (AC : M.Models ZFC) {w X Y f : M.Domain} (hw : M.IsOmega w)
    (ct : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AC))) X w)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AC))) f X Y)
    (inputs : ∀ x,M.mem x X → HCActual (M:=M) w x)
    (outputs : ∀ x y,Rd_entry_d x y f → HCActual (M:=M) w y) : HCActual (M:=M) w f := by
  let Z := ZFC.models_zf_l AC
  let K := ZF.modelsKP Z
  let J := kp_pair_l K
  obtainₛ (point) g,gf,gr := ⟪p ∈ f ↦ i ∈ X | ∃ x,kpair0_sat_l(p,i,x)⟫ using J
  case value =>
    intro p pf
    obtain ⟨i,x,pair⟩ := fn.1.1 p pf
    exact ⟨i,fn.input_mem_of_pairMember ⟨p,pair,pf⟩,⟨x,pair⟩,
      fun j ⟨y,pair'⟩=>(kpair_injective_l M pair pair').1⟩
  have gi : M.IsSetInjectionFromTo J g f X := ⟨gf,fun p q i pi qi=>by
    obtain ⟨pp,x,px⟩ := (gr p i).mp pi
    obtain ⟨qp,y,qy⟩ := (gr q i).mp qi
    obtain rfl := fn.1.2 i x y ⟨p,px,pp⟩ ⟨q,qy,qp⟩
    exact kpair_unique_l M Z.1 px qy⟩
  obtain ⟨k,kj⟩ := ct
  exact hc_countable_set AC hw (ZF.exists_compositionInjection Z J gi kj) (fun p pf=>by
    obtain ⟨i,x,px⟩ := fn.1.1 p pf
    exact hc_actual_pair AC hw (inputs i (fn.input_mem_of_pairMember ⟨p,px,pf⟩)) (outputs i x ⟨p,px,pf⟩) px)

#print axioms hc_countable_set
#print axioms hc_actual_function
end UltimateL.RouteCol
