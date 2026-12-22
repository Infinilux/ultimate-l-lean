import UltimateL_TdHitProjection
import UltimateL_TdDescRepsPullback
import UltimateL_SteelLabelMapBuild
import YesMetaZFC.SetTheory.Card.CountablePair

/-!
# The measured representation of a Steel system

Choose the comparison tree, the orbit graph and its countable measure
pool independently of the real. The section equivalence consumes the
base-hit proof. The pullback of descent supplies completeness on `A`.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- A single pool and a single tree give the exact two projection tests.
The section and coherence conclusions hold over every real. -/
theorem RQNodeData.measured_tree {w R A κ : M.Domain}
    (hw : M.IsOmega w) (real : Baire_d I w R)
    (ok : M.IsOrdinal κ) (wk : M.mem w κ)
    (d : RQNodeData (M := M) w R A κ) :
    ∃ Q S D U, M.IsCartesianProduct I Q w d.X ∧ Fseq_space_d I w Q S ∧ Tree_d S D ∧
      M.CardinalLessOrEqual I U w ∧
      RQOrbitPoolData (M := M) (ω := w) (P := d.X) (U_t := U) d ∧
      (∀ x, M.mem x R → ∃ N, Fn0_d w U N ∧
        (∀ n, M.mem n w → ∃ E, Td_section_test_d w d.X Q D x N n E) ∧
        Td_coherent_tower_d d.X N ∧ (M.mem x A → Rq_thread_complete_d w d.X N)) ∧
      (∀ x, Fn0_d w w x → (M.mem x A ↔ Td_measured_projection_d w d.X Q D U x)) ∧
      (∀ x, Fn0_d w w x → (Tp_projection_d I w w Q S D x ↔ M.mem x A)) := by
  let kp := ZF.modelsKP Z
  obtain ⟨m⟩ := d.buildInternalLabelMaps Z
  obtain ⟨Q,S,D,pair,words,tree,sound,hit⟩ := d.exists_base_hit C hw real ok wk m
  obtain ⟨H,W,space,seq,slices,_,recurs⟩ := internal_orbit_family_exists Z hw d.projection
  -- The identity real supplies an initial tower. Its pool is determined by W
  -- and the node graph alone, so it will serve all the other towers as well.
  obtain ⟨idw,fi⟩ := ZF.exists_identityBijection Z I w
  have hid : M.mem idw R := (real.2 idw).mpr fi.1.1
  obtain ⟨initial⟩ := m.buildRealTower Z real d hid
  obtain ⟨Idx,U,π,_,_,_,idx,_,_,fπ,rows₀,onto,_,_,_,_,_,_,pool⟩ :=
    initial.buildTdTower_from_orbit Z hw real d m hid space seq slices recurs
  have smallIdx := ZF.countable_product_l I Z hw ⟨idw,fi.1⟩ ⟨idw,fi.1⟩ idx
  have small := pool_small_of_surjection Z C smallIdx fπ onto
  have closed := RQOrbitPoolData.toCompletePool Z d ok pool
  obtain ⟨θ,hart⟩ := ZF.exists_hartogsNumber Z I H
  have towers : ∀ x, M.mem x R → ∃ N, Fn0_d w U N ∧
      (∀ n, M.mem n w → ∃ E, Td_section_test_d w d.X Q D x N n E) ∧
      Td_coherent_tower_d d.X N ∧ (M.mem x A → Rq_thread_complete_d w d.X N) := by
    intro x hx
    obtain ⟨tw⟩ := m.buildRealTower Z real d hx
    obtain ⟨J,V,ρ,_,N,_,prod,_,_,fρ,rows,onto',_,_,fn,spec,_,coh,_⟩ :=
      tw.buildTdTower_from_orbit Z hw real d m hx space seq slices recurs
    have same : J = Idx := Z.1.eq_of_same_members J Idx fun a => (prod a).trans (idx a).symm
    rw [same] at fρ rows onto'
    have pool_eq := orbit_pool_eq Z seq d.measureGraph fπ fρ rows₀ rows onto onto'
    subst V
    have sections : ∀ n, M.mem n w → ∃ E, Td_section_test_d w d.X Q D x N n E :=
      (tw.sections_iff_buildTdTower_base_preimage Z seq fn spec).mpr
        (hit x hx tw W seq slices recurs)
    refine ⟨N,fn,sections,coh,?_⟩
    intro xa
    have cand : Rq_candidate_d w d.X Q D x N :=
      ⟨fun n _ e => sections n (fn.bound_l e).1,coh⟩
    have tower := cand.tower_l Z (closed.countably_complete_l wk) fn
    exact rq_thread_complete_of_mem_A_pullback Z C hw space hart.1
      (hart.not_cardinalLessOrEqual kp) tower tw seq slices
      (fun k n g h hk hn sn kg nh => recurs k n g h hk hn sn kg.1 nh.1) spec hx xa
  have forward (x : M.Domain) (hx : M.mem x R) (xa : M.mem x A) :
      Td_measured_projection_d w d.X Q D U x := by
    obtain ⟨N,fn,sections,coh,complete⟩ := towers x hx
    exact ⟨N,fn,sections,coh,complete xa⟩
  refine ⟨Q,S,D,U,pair,words,tree,small,pool,towers,?_,?_⟩
  · intro x fx
    have hx := (real.2 x).mpr (fn0_function_l kp fx)
    exact ⟨forward x hx,fun measured => sound x hx (measured.branch_l Z C hw pair words fx)⟩
  · intro x fx
    have hx := (real.2 x).mpr (fn0_function_l kp fx)
    exact ⟨sound x hx,fun xa => (forward x hx xa).branch_l Z C hw pair words fx⟩

end UltimateL.Sealing.Measure
