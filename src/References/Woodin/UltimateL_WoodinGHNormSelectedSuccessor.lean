import UltimateL_WoodinGHNormFlatDepth
import UltimateL_WoodinGHNormSelectedNotLimit

/-! An accepted key cannot even read one positive cell at stage zero.
This argument inspects the real bracket formula directly: no rud closure,
internal Pairing, or internal model of KP is assumed for the flat seed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead

include Z in
set_option maxHeartbeats 900000 in
theorem gh_norm_read_four_edges {S z r t : M.Domain} (st : M.TransitiveSet S)
    (hit : St_d S ghNormODRealRead_m (fun i=>[z,r,t].get i)) :
    ∃ Y o p F, M.mem z Y ∧ M.mem Y o ∧ M.mem o p ∧ M.mem p F ∧ M.mem F S := by
  obtain ⟨nh,η,values,h⟩ := hit
  let N := rt_model_l S nh
  have ext : Extensional N := rt_model_ext_l Z.1 st nh
  simp only [ghNormODRealRead_m,ob_eval_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.orderedPairMem,Formula.satisfies_mem_iff] at h
  obtain ⟨Y,⟨F,_,_,p,pc,pF⟩,zY⟩ := h
  have kp : KPair_d N p (η.bound 1) Y := (kpair_sat_l N ext _ _ _ _).mp pc
  obtain ⟨o,op,Yo⟩ := (kpair_union_l N kp Y).mpr (.inr rfl)
  have e : (η.bound 0).val=z := values 0
  have inside : M.mem (η.bound 0).val Y.val := zY
  exact ⟨Y.val,o.val,p.val,F.val,e ▸ inside,Yo,op,pF,F.property⟩

include Z in
theorem gh_norm_zero_stage_no_positive_cell {w R P S D β z r t : M.Domain}
    (real : Baire_d J w R) (family : ∀ A, M.mem A P → M.MemberSubset A R)
    (seed : Seed (M:=M) P R S) (stage : Ja_d S β D) (zero : ∀ i, ¬M.mem i β) (zr : M.mem z R) :
    ¬St_d D ghNormODRealRead_m (fun i=>[z,r,t].get i) := by
  obtain rfl : D=S := ja_zero_l S (ZF.models_kpi_l Z) zero stage.2
  intro hit
  obtain ⟨Y,o,p,F,zy,yo,op,pf,fs⟩ := gh_norm_read_four_edges Z seed.transitive hit
  exact gh_norm_flat_no_four_edges Z real family seed zr zy yo op pf fs

include Z in
theorem gh_norm_selected_stage_successor {b : Basis M} {R x f g H B P S β D t : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β D t) :
    ∃ α, M.IsOrdinal α ∧ M.SuccessorOf β α := by
  rcases js_ordinal_cases_l Z.1 sel.genuine.level.1 with zero|⟨α,ab,succ⟩|lim
  · obtain ⟨T,L,G,_,_,_,fr,base,tags,_⟩ := gh_norm_selected_actual_chart Z sel
    obtain ⟨r,E,_,er,yes,_,read⟩ :=
      gh_norm_raw_passing_stage_row Z bs.reals idx xr fr.1 base tags sel.legal_core.1
    obtain ⟨z,ze⟩ := gh_norm_fixed_goal_inhabited Z bs.reals dc idx xr er yes
    exact False.elim <| gh_norm_zero_stage_no_positive_cell Z bs.reals
      (fun A ap => ((sel.genuine.downset A).mp ap).1) sel.genuine.seed sel.genuine.level zero (er z ze)
      ((read z (er z ze)).mp ze)
  · exact ⟨α,sel.genuine.level.1.mem ab,succ⟩
  · exact False.elim (gh_norm_selected_stage_not_limit Z bs dc idx xr sel lim)

#print axioms gh_norm_read_four_edges
#print axioms gh_norm_zero_stage_no_positive_cell
#print axioms gh_norm_selected_stage_successor
end UltimateL.Intro.RankMarker
