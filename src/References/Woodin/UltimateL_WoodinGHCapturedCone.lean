import UltimateL_WoodinGHCapturedProjection

/-! Every finite prefix of an outer branch admits a branch with
captured real projection through the same prefix, including all its
ordinal labels. The prefix need not be provided by the inner model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse
variable {V : Structure.{0}} (C : V.Models ZFC)
local_alias "D" => ZFC.models_zf_l C
local_alias "J" => pairs C

private theorem gh_captured_cone {R Γ T s : V.Domain}
    (code : GhCapturedTree C R Γ T) (st : V.mem s T) :
    ∃ U, GhCapturedTree C R Γ U ∧ ∀ t, V.mem t U ↔ V.mem t T ∧
      (V.MemberSubset s t ∨ V.MemberSubset t s) := by
  obtain ⟨A,S,hA,seed,a,rfl⟩ := code
  let H := relativeHOD D seed.transitive
  let W := ZFC.models_zf_l (relativeHOD_zfc D seed.transitive)
  let j := relativeHOD_inner D seed.transitive
  obtain ⟨b,_,rfl⟩ := (j.full a s).mp st
  obtainₛ u,read := ⟪z ∈ a | b ⊆ z ∨ z ⊆ b⟫
  refine ⟨u.val.val,⟨A,S,hA,seed,u,rfl⟩,?_⟩
  intro t
  constructor
  · intro ht
    obtain ⟨c,hc,rfl⟩ := (j.full u t).mp ht
    obtain ⟨ca,eq⟩ := (read c).mp hc
    exact ⟨ca,eq.imp (image_subset_iff_l _ j.inj j.full).mpr
      (image_subset_iff_l _ j.inj j.full).mpr⟩
  · rintro ⟨ht,eq⟩
    obtain ⟨c,hc,rfl⟩ := (j.full a t).mp ht
    exact (read c).mpr ⟨hc,eq.imp (image_subset_iff_l _ j.inj j.full).mp
      (image_subset_iff_l _ j.inj j.full).mp⟩

set_option maxHeartbeats 1400000 in
theorem gh_captured_projection_dense {w R Γ κ Q F T x p n s : V.Domain}
    (hw : V.IsOmega w) (ord : V.IsOrdinal κ)
    (prod : V.IsCartesianProduct J Q w κ) (fs : Fseq_space_d J w Q F)
    (tree : Tree_d (M := V) F T) (code : GhCapturedTree C R Γ T)
    (pf : V.IsSetFunctionFromTo J p w Q) (path : Branch_d (M := V) F T p)
    (left : V.IsLeftFunctionProjection J x p w w)
    (nw : V.mem n w) (sf : V.IsSetFunctionFromTo J s n Q) (sp : V.MemberSubset s p) :
    ∃ y q, RealCapture D R Γ y ∧ V.IsSetFunctionFromTo J q w Q ∧
      Branch_d (M := V) F T q ∧ V.IsLeftFunctionProjection J y q w w ∧ V.MemberSubset s q := by
  have wo := hw.isOrdinal (ZF.modelsKP D)
  obtain ⟨U,uc,read⟩ := gh_captured_cone C code (path s ((fs s).mpr ⟨n,nw,sf⟩) sp)
  have tr : Tree_d (M := V) F U := by
    refine ⟨fun t ht => tree.1 t ((read t).mp ht).1,?_⟩
    intro t ht r rf rt
    obtain ⟨tm,h⟩ := (read t).mp ht
    refine (read r).mpr ⟨tree.2 t tm r rf rt,?_⟩
    rcases h with st | ts
    · obtain ⟨m,mw,mf⟩ := (fs r).mp rf
      obtain ⟨_,_,tf⟩ := (fs t).mp (tree.1 _ tm)
      exact ds_prefix_compare_l J D.1 wo nw mw sf mf tf.1 st rt
    · exact .inr (fun z hz => ts z (rt z hz))
  have hit : Tp_projection_d J w w Q F U x := by
    refine ⟨p,pf,?_,left⟩
    intro t tf tp
    obtain ⟨m,mw,mf⟩ := (fs t).mp tf
    exact (read t).mpr ⟨path t tf tp,ds_prefix_compare_l J D.1 wo nw mw sf mf pf.1 sp tp⟩
  obtain ⟨y,cap,q,qf,qb,yl⟩ := gh_captured_projection C hw ord prod fs tr uc ⟨x,hit⟩
  refine ⟨y,q,cap,qf,fun t tf tq => ((read t).mp (qb t tf tq)).1,yl,?_⟩
  obtain ⟨t,tf,res,_⟩ := ds_prefix_l J D hw qf nw
  have tq := (ds_restrict_iff_l J tf qf.1).mp res
  rcases ((read t).mp (qb t ((fs t).mpr ⟨n,nw,tf⟩) tq)).2 with st | ts
  · exact fun z hz => tq z (st z hz)
  · have same : t = s := by
      apply Fn0_d.ext_l D.1 (fn0_of_function_l (ZF.modelsKP D) tf)
        (fn0_of_function_l (ZF.modelsKP D) sf)
      intro i hi
      obtain ⟨b,_,a,ab,at'⟩ := tf.2.2 i hi
      exact ⟨b,⟨a,ab,at'⟩,a,ab,ts a at'⟩
    exact same ▸ tq

#print axioms gh_captured_projection_dense
end UltimateL.Intro.RankMarker
