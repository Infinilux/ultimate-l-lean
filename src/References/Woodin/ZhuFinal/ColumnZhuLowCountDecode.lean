import ColumnZhuEvalLowNiceSource

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include CM
set_option maxHeartbeats 3200000

/-- A genuine counted collapse of an old lower rank, read in the later
actual background by an exact natural-number domain and edge diagram.
The ambient well-founded relation supplies genuine *internal* WF,
without requiring external well-foundedness of any raw tower. -/
theorem zhu_low_count_decode
    {Y w D L B F : M.Domain}
    (yt : M.TransitiveSet Y) (hn : Nonempty {x // M.mem x Y})
    (NY : (rt_model_l Y hn).Models ZF)
    (wy : M.mem w Y) (dy : M.mem D Y) (ly : M.mem L Y)
    (dw : M.MemberSubset D w) (iso : Wc_iso_d D L B F) :
    ∃ by' : M.mem B Y,
      (rt_model_l Y hn).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP NY)) ⟨B,by'⟩ ⟨w,wy⟩ := by
  let N := rt_model_l Y hn
  let i : N.Domain→M.Domain := Subtype.val
  have ii : Function.Injective i := fun _ _ eq=>Subtype.ext eq
  have ff : ∀ a z,M.mem z (i a)↔∃ b,N.mem b a∧i b=z :=
    fun a z=>⟨fun h=>⟨⟨z,yt a.val a.property z h⟩,h,rfl⟩,by rintro ⟨b,h,rfl⟩;exact h⟩
  let d : N.Domain := ⟨D,dy⟩
  let l : N.Domain := ⟨L,ly⟩
  let ω : N.Domain := ⟨w,wy⟩
  have wf : Wf_rel_d d l := image_wf_reflect_l i ff (iso.well_founded_l (ZF.modelsKP Z))
  have ext : Wc_ext_d d l := by
    let ρ : Env N 2 := ⟨fun j=>[d,l].get j,fun _=>d⟩
    apply (wc_ext_sat_l NY.1 ρ (.bound (0:Fin 2)) (.bound 1)).mp
    exact (delta0_image_l i ii ff (wc_ext_delta_l ..) ρ).mpr
      ((wc_ext_sat_l Z.1 (image_env_l i ρ) (.bound (0:Fin 2)) (.bound 1)).mpr
        (iso.extensional_l Z.1))
  obtain ⟨b,f,iv⟩ := wc_iso_exists_l (ZF.modelsKP NY) (ZF.separates_l NY) wf ext
  let ρ : Env N 4 := ⟨fun j=>[d,l,b,f].get j,fun _=>d⟩
  have iv' : Wc_iso_d D L b.val f.val :=
    (wc_iso_sat_l Z.1 (image_env_l i ρ) (.bound (0:Fin 4)) (.bound 1) (.bound 2) (.bound 3)).mp
      ((delta0_image_l i ii ff (wc_iso_delta_l ..) ρ).mp
        ((wc_iso_sat_l NY.1 ρ (.bound (0:Fin 4)) (.bound 1) (.bound 2) (.bound 3)).mpr iv))
  have w1 : Wc_map_d D L B F := ⟨iso.transitive,iso.function,iso.onto,fun a aa x xx ax y yy=>
    (iso.graph_l.2 a x ax).2.2 y⟩
  have w2 : Wc_map_d D L b.val f.val := ⟨iv'.transitive,iv'.function,iv'.onto,fun a aa x xx ax y yy=>
    (iv'.graph_l.2 a x ax).2.2 y⟩
  have eqF := Wc_map_d.graph_unique_l Z w2 w1
  have eqB : b.val=B := Z.1.eq_of_same_members _ _ fun y=>⟨fun hy=>by
    obtain ⟨x,_,xy⟩ := iv'.onto y hy
    exact (iso.function.bound_l (eqF ▸ xy)).2,
    fun hy=>by
      obtain ⟨x,_,xy⟩ := iso.onto y hy
      exact (iv'.function.bound_l (eqF.symm ▸ xy)).2⟩
  have cnt : N.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP NY)) d ω :=
    ZF.exists_inclusionInjection NY (kp_pair_l (ZF.modelsKP NY)) (fun p hp=>dw p.val hp)
  obtain ⟨g,gi⟩ := cnt
  obtain ⟨f',bi,_⟩ := ZF.exists_inverseBijectionWithPairs NY (kp_pair_l (ZF.modelsKP NY)) (iv.bijection_l (ZF.modelsKP NY))
  have cntb := ZF.exists_compositionInjection NY (kp_pair_l (ZF.modelsKP NY)) bi.1 gi
  have by' : M.mem B Y := eqB ▸ b.property
  have he : (⟨B,by'⟩ : N.Domain)=b := Subtype.ext eqB.symm
  exact ⟨by',he.symm ▸ cntb⟩

#print axioms zhu_low_count_decode
end UltimateL.RouteCol
