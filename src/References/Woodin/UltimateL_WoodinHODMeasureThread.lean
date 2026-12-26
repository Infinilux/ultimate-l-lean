import UltimateL_WoodinHODMeasureCoherence
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedThreadLimit

/-! A test sequence in HOD has a common thread in HOD whenever the
same sequence has a common thread in the ambient model. Build the
literal test tree in HOD and transport its hypothetical rank, not
the ambient thread. This is the countable-completeness step for the
HOD restriction of a homogeneous system. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

private def inclH : FullMap H M :=
  ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun a y =>
    ⟨fun h => ⟨⟨y,hod_transitive_l a.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩

include Z in
private theorem fn_up {A B F : H.Domain} (f : Fn0_d A B F) :
    Fn0_d A.val B.val F.val := by
  let e := inclH Z
  exact fn0_of_function_l (ZF.modelsKP Z)
    (KP.kp_function_from_to_image_l (ZF.modelsKP W) (ZF.modelsKP Z) Subtype.val e.inj e.full
      (fn0_function_l (ZF.modelsKP W) f))

include Z in
/-- Keep the exact HOD test sequence. An ambient branch produces some
HOD branch through the same test tree, by internal DC and rank
absoluteness. The two branches need not be identical. -/
theorem hod_common_measure_thread {w p C A : H.Domain}
    (hw : H.IsOmega w) (tests : Fn0_d w C A)
    (has : ∃ b, Fn0_d w.val p.val b ∧ ∀ n Q, Rd_entry_d n Q A.val →
      ∃ r, M.mem r Q ∧ Fn0_d n p.val r ∧ M.MemberSubset r b) :
    ∃ b, Fn0_d w p b ∧ ∀ n Q, Rd_entry_d n Q A →
      ∃ r, H.mem r Q ∧ Fn0_d n p r ∧ H.MemberSubset r b := by
  let CH := hod_zfc Z
  let e := inclH Z
  have hw' := image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) hw
  obtain ⟨S,space⟩ := ZF.fseq_space_exists_l I W hw p
  have gs := image_fseq_l W Z e.map e.inj e.full hw hw' space
  obtain ⟨T,tree,read,branch⟩ := td_thread_tree_l W hw space tests
  obtain ⟨T',tree',read',branch'⟩ := td_thread_tree_l Z hw' gs (fn_up Z tests)
  have node (a : H.Domain) : Td_thread_node_d w p C A a ↔
      Td_thread_node_d w.val p.val C.val A.val a.val := by
    let ρ : Env H 5 := ⟨fun i => [w,p,C,A,a].get i,fun _ => w⟩
    exact (td_thread_node_sat_l W ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
      ((delta0_image_l e.map e.inj e.full
        (td_thread_node_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)) ρ).trans
        (td_thread_node_sat_l Z (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)))
  have same : T.val = T' := Z.1.eq_of_same_members T.val T' fun x => by
    refine ⟨?_,?_⟩
    · intro h
      let a : H.Domain := ⟨x,hod_transitive_l T.property h⟩
      exact (read' x).mpr ((node a).mp ((read a).mp h))
    · intro h
      have good := (read' x).mp h
      obtain ⟨n,nw,fx,checks⟩ := good
      have xs := (gs x).mpr ⟨n,nw,fn0_function_l (ZF.modelsKP Z) fx⟩
      let a : H.Domain := ⟨x,hod_transitive_l S.property xs⟩
      exact (read a).mpr ((node a).mpr ⟨n,nw,fx,checks⟩)
  obtain ⟨b,bF,hit⟩ := has
  have fb := fn0_function_l (ZF.modelsKP Z) bF
  have bb := (branch' b fb).mpr hit
  by_cases inner : ∃ f, H.IsSetFunctionFromTo I f w p ∧ Branch_d S T f
  · obtain ⟨f,g,h⟩ := inner
    exact ⟨f,fn0_of_function_l (ZF.modelsKP W) g,(branch f g).mp h⟩
  · obtain ⟨θ,R,rank⟩ := tree_rank_l W hw (ZFC.dc_l I CH hw) space tree
      (fun f g h => inner ⟨f,g,h⟩)
    have up : Cg_rank_d w.val p.val T.val θ.val R.val := by
      let ρ : Env H 5 := ⟨fun i => [w,p,T,θ,R].get i,fun _ => w⟩
      exact (cg_rank0_sat_l (ZF.modelsKP Z) (image_env_l e.map ρ)
        (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
        ((delta0_image_l e.map e.inj e.full
          (cg_rank0_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)) ρ).mp
          ((cg_rank0_sat_l (ZF.modelsKP W) ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr rank))
    exact (Cg_rank_d.no_branch_l Z hw' gs tree' (same ▸ up) fb bb).elim

include Z in
/-- Countable-thread completeness transfers along the **same** literal
measure table. Every HOD test family maps to an ambient test family.
No statement that arbitrary ambient test families belong to HOD. -/
theorem hod_joint_measure_completeness_of_trace {w p N : H.Domain} {F : M.Domain}
    (hw : H.IsOmega w)
    (trace : ∀ n U : H.Domain, Rd_entry_d n U N → MeasureHODRow_d F n.val U.val)
    (complete : ∀ C A, Fn0_d w.val C A →
      (∀ n Q, Rd_entry_d n Q A → ∃ U, Rd_entry_d n U F ∧ M.mem Q U) →
      ∃ b, Fn0_d w.val p.val b ∧ ∀ n Q, Rd_entry_d n Q A →
        ∃ r, M.mem r Q ∧ Fn0_d n p.val r ∧ M.MemberSubset r b) :
    ∀ C A, Fn0_d w C A →
      (∀ n Q, Rd_entry_d n Q A → ∃ U, Rd_entry_d n U N ∧ H.mem Q U) →
      ∃ b, Fn0_d w p b ∧ ∀ n Q, Rd_entry_d n Q A →
        ∃ r, H.mem r Q ∧ Fn0_d n p r ∧ H.MemberSubset r b := by
  intro C A tests large
  let e := inclH Z
  have orig := fn_up Z tests
  have up₀ (n Q : H.Domain) : Rd_entry_d n Q A ↔ Rd_entry_d n.val Q.val A.val := by
    transferₛ via (Subtype.val : H.Domain → M.Domain) using
      [e.inj,e.full,W.1,Z.1] reading rd_entry0_sat_l
  apply hod_common_measure_thread Z hw tests
  apply complete C.val A.val orig
  intro n Q nQ
  obtain ⟨nw,qC⟩ := orig.bound_l nQ
  let j : H.Domain := ⟨n,hod_transitive_l w.property nw⟩
  let B : H.Domain := ⟨Q,hod_transitive_l C.property qC⟩
  obtain ⟨U,jU,bu⟩ := large j B ((up₀ j B).mpr nQ)
  obtain ⟨u,ju,ut⟩ := trace j U jU
  exact ⟨u,ju,((ut Q).mp bu).1⟩

#print axioms hod_common_measure_thread
#print axioms hod_joint_measure_completeness_of_trace
end UltimateL.Intro.RankMarker
