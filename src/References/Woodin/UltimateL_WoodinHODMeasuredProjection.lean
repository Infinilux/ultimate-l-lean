import UltimateL_WoodinHODMeasurePool
import UltimateL_WoodinHODMeasureConcentration
import UltimateL_WoodinHODMeasureThread
import UltimateL_WoodinHODMeasurePrefix

/-! The actual strong homogeneous system in the GH 9.2 negative-tree
step gives the RQ measured presentation of its HOD projection. Only
the usual ambient strong-homogeneity clauses are inputs. Internal
HOD countability, coherence, concentration and common-thread
completeness are all constructed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

private def eH : FullMap H M :=
  ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun a y =>
    ⟨fun h => ⟨⟨y,hod_transitive_l a.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩

/-- The ambient strong-homogeneity condition in the exact row format
used here: on a real in the projection, the tower of real-prefix
measures is coherent, concentrated on the tree and jointly complete.
This is not stated with a forcing extension or an assumed UB test. -/
def StrongPrefixHomogeneity (w p Q S T F : M.Domain) : Prop :=
  ∀ x, Fn0_d w w x → Tp_projection_d J w w Q S T x →
    ∀ N, (∀ n U, Rd_entry_d n U N ↔ M.mem n w ∧ PrefixMeasureRow_d w x F n U) →
    Td_coherent_tower_d p N ∧
    (∀ n, M.mem n w → ∃ E, Td_section_test_d w p Q T x N n E) ∧
    ∀ C A, Fn0_d w C A →
      (∀ n E, Rd_entry_d n E A → ∃ U, Rd_entry_d n U N ∧ M.mem E U) →
      ∃ b, Fn0_d w p b ∧ ∀ n E, Rd_entry_d n E A →
        ∃ r, M.mem r E ∧ Fn0_d n p r ∧ M.MemberSubset r b

set_option maxHeartbeats 60000 in
include Z in
/-- Produce precisely the countable complete pool and the equivalence
of measured and tree projections needed by the local absolute-
complement construction, for the actual HOD tree and actual HOD reals. -/
theorem hod_measured_projection_of_ordinal_definable_homogeneity
    {w p k A Q S T : H.Domain} {C F : M.Domain}
    (hw : H.IsOmega w) (indices : Fseq_space_d I w w A)
    (pair : H.IsCartesianProduct I Q w p) (space : Fseq_space_d I w Q S)
    (tree : Tree_d S T) (od : Od_d F) (tab : Fn0_d A.val C F)
    (completeRows : ∀ s n U, M.mem n w.val → Fn0_d n w.val s → Rd_entry_d s U F →
      ∃ X, Rq_words_d n p.val X ∧ Maximal_d (ℳ := M) X U ∧ Ed_complete_d k.val X U)
    (hom : StrongPrefixHomogeneity Z w.val p.val Q.val S.val T.val F) :
    ∃ B : H.Domain, H.CardinalLessOrEqual I B w ∧ Rq_complete_pool_d w p k B ∧
      ∀ x, Fn0_d w w x →
        (Tp_projection_d I w w Q S T x ↔ Td_measured_projection_d w p Q T B x) := by
  let e := eH Z
  let kp := ZF.modelsKP W
  let kp' := ZF.modelsKP Z
  let CZ := hod_zfc Z
  have ow := image_omega_kp_l e.map e.inj e.full W kp' hw
  have is := image_fseq_l W Z e.map e.inj e.full hw ow indices
  have gs := image_fseq_l W Z e.map e.inj e.full hw ow space
  have poolRows s U (su : Rd_entry_d s U F) : ∃ n X, M.mem n w.val ∧
      Rq_words_d n p.val X ∧ Maximal_d (ℳ := M) X U ∧ Ed_complete_d k.val X U := by
    obtain ⟨n,nw,fs⟩ := (is s).mp (tab.bound_l su).1
    obtain ⟨X,word,max,cl⟩ := completeRows s n U nw (fn0_of_function_l kp' fs) su
    exact ⟨n,X,nw,word,max,cl⟩
  obtain ⟨G,B,gF,gRead,bound,pool⟩ := hod_countable_complete_measure_pool Z hw indices od tab poolRows
  refine ⟨B,bound,pool,fun x fx => ⟨?_,fun h => h.branch_l W CZ hw pair space fx⟩⟩
  intro px
  have ox := (rq_fn_image_l W Z e.map e.inj e.full w w x).mp fx
  have outer := (projection_trace_of_inner_tree W Z e hw (ZFC.dc_l I CZ hw) space gs tree).mp px
  obtain ⟨N,odN,nF,nRead⟩ := od_prefix_measure_tower Z ow is tab od x.property ox
  obtain ⟨coh,sections,complete⟩ := hom x.val ox outer N nRead
  have nMeasures n U (nU : Rd_entry_d n U N) : ∃ X, Rq_words_d n p.val X ∧
      Maximal_d (ℳ := M) X U ∧ Ed_complete_d k.val X U := by
    obtain ⟨nw,s,fs,_,su⟩ := (nRead n U).mp nU
    exact completeRows s n U nw fs su
  obtain ⟨L,R,lF,lRead,lC,_⟩ := hod_coherent_measure_tower_trace Z hw odN nF coh nMeasures
  have inside {n U : H.Domain} (nU : Rd_entry_d n U L) : H.mem U B := by
    obtain ⟨u,nu,ut⟩ := (lRead n U).mp nU
    obtain ⟨_,s,_,_,su⟩ := (nRead n.val u).mp nu
    let a : H.Domain := ⟨s,hod_transitive_l A.property (tab.bound_l su).1⟩
    exact (gF.bound_l ((gRead a U).mpr ⟨u,su,ut⟩)).2
  have fL := fn0_function_l kp lF
  have lB : H.IsSetFunctionFromTo I L w B := ⟨fL.1,fL.2.1,fun n hn =>
    (fL.2.2 n hn).imp fun U h => ⟨inside h.2,h.2⟩⟩
  refine ⟨L,fn0_of_function_l kp lB,?_,lC,
    hod_joint_measure_completeness_of_trace Z hw (fun n U h => (lRead n U).mp h) complete⟩
  intro n nw
  obtain ⟨U,_,nU⟩ := lB.2.2 n nw
  obtain ⟨u,nu,ut⟩ := (lRead n U).mp nU
  obtain ⟨E,V,X,s,nV,eV,xw,fs,sx,tag⟩ := sections n.val nw
  have uv := (fn0_function_l kp' nF).1.2 _ _ _ nV nu
  subst V
  obtain ⟨Y,yw,yo⟩ := hod_paired_finite_words Z (p := p) hw nw
  have eq := Z.1.eq_of_same_members X Y.val (fun a => (xw a).trans (yo a).symm)
  subst X
  have sA := (is s).mpr ⟨n.val,nw,fn0_function_l kp' fs⟩
  let t : H.Domain := ⟨s,hod_transitive_l A.property sA⟩
  have ft := (rq_fn_image_l W Z e.map e.inj e.full n w t).mpr fs
  have tx : H.MemberSubset t x := (image_subset_iff_l e.map e.inj e.full).mp sx
  obtain ⟨D,dU,sec⟩ := (hod_tag_concentration_trace Z
    (p := p) (fn0_function_l kp ft).1.1 yw ut).mp ⟨E,eV,tag⟩
  exact ⟨D,U,Y,t,nU,dU,yw,ft,tx,sec⟩

#print axioms hod_measured_projection_of_ordinal_definable_homogeneity
end UltimateL.Intro.RankMarker
