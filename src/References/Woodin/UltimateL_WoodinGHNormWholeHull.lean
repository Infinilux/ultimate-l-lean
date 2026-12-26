import UltimateL_WoodinGHNormProgramNames
import UltimateL_WoodinRemark44JensenCover

/-! An internal family of real names for a generator names an entire
rudimentary hull in the very same Jensen successor. The generator can
include stage constants at any internally real-named ordinal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1200000

 theorem gh_norm_whole_hull_names {w R f g V U D C F : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (tv : M.TransitiveSet V)
    (level : Jh_step_d V U) (ru : M.mem R U) (du : M.mem D U) (cu : M.mem C U)
    (closure : Rd_closure_d D C) (nc : ∃ y, M.mem y C) (fu : M.mem F U)
    (names : GhNormPartialNames (M:=M) R D F) :
    ∃ H, M.mem H U ∧ GhNormPartialNames (M:=M) R C H := by
  have rud := (jh_step_spec_l K₁ level).1
  have tr := jh_step_transitive_l K₁ tv level
  have rc := (rd_closure_spec_l K₁ closure).1
  obtain ⟨a,ac⟩ := nc
  obtain ⟨e,empty,ew⟩ := real.1.1.1
  obtain ⟨one,succ,ow⟩ := real.1.1.2 e ew
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  have ec : M.mem e C := rc .diff a a a ac ac ac e (fun x=>
    ⟨fun xe=>False.elim (empty x xe),fun h=>False.elim (h.2 h.1)⟩)
  have zero {i} (io : M.mem i one) : i=e := Z.1.eq_of_same_members _ _ (((succ i).mp io).resolve_left (empty i))
  have no {i y} : ¬Rd_entry_d (M:=M) i y e := fun ⟨p,_,pe⟩=>empty p pe
  obtain ⟨L,lu,onto,field⟩ := gh_norm_partial_names_clean Z tv level ru du fu names
  apply gh_norm_program_names_full Z real idx tv level ru cu (tr w wu e ew) lu (tr w wu one ow)
    (fun i h=>zero h ▸ ew) (fun i h=>zero h ▸ ec) ⟨e,(succ e).mpr (.inr (fun _=>Iff.rfl))⟩ ⟨a,ac⟩ rc closure
    (S:=D) (G:=e)
  · exact fun y=>⟨Or.inl,fun h=>h.elim id (fun ⟨_,_,iy⟩=>False.elim (no iy))⟩
  · exact onto
  · exact field
  · exact fun _ _ _ h _=>False.elim (no h)

set_predicate GhNormComposeRow / ghNormComposeRow_m (I F G r y) in M :=
  ⟪∃ i ∈ I, rd_entry0_sat_l(r,i,F) ∧ rd_entry0_sat_l(i,y,G)⟫

include Z in
theorem gh_norm_named_range {V U R I F G : M.Domain}
    (tv : M.TransitiveSet V) (level : Jh_step_d V U) (ru : M.mem R U) (iu : M.mem I U)
    (fu : M.mem F U) (names : GhNormPartialNames (M:=M) R I F) (gu : M.mem G U)
    (dom : ∀ i y, Rd_entry_d i y G → M.mem i I)
    (field : ∀ i x y, Rd_entry_d i x G → Rd_entry_d i y G → x=y) :
    ∃ A H, M.mem A U ∧ (∀ y, M.mem y A ↔ ∃ i, Rd_entry_d i y G) ∧ M.mem H U ∧
      GhNormPartialNames (M:=M) R A H := by
  have rud := (jh_step_spec_l K₁ level).1
  obtain ⟨A,au,rng⟩ := rud.exists_l K .range gu gu gu
  have ran y : M.mem y A ↔ ∃ i, Rd_entry_d i y G := rng y
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ ghNormComposeRow_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  let ρ : Env M 3 := ⟨fun k=>[I,F,G].get k,fun _=>I⟩
  obtain ⟨H,hu,hh⟩ := gh_norm_successor_binary Z tv level ru au φ ρ
    (Fin.cases iu (Fin.cases fu (Fin.cases gu (fun k=>k.elim0))))
  have read {r y} (rr : M.mem r R) (ya : M.mem y A) : Rd_entry_d r y H ↔
      GhNormComposeRow (M:=M) I F G r y := by
    rw [hh r y rr ya]; simp only [φ,schema_eval];apply ghNormComposeRow_sat_l <;> exact Z.1
  refine ⟨A,H,au,ran,hu,?_,?_⟩
  · intro y ya
    obtain ⟨i,iy⟩ := (ran y).mp ya
    have ii := dom i y iy
    obtain ⟨r,rr,ri⟩ := names.1 i ii
    exact ⟨r,rr,(read rr ya).mpr ⟨i,ii,ri,iy⟩⟩
  · intro r rr x xa y ya rx ry
    obtain ⟨i,ii,ri,ix⟩ := (read rr xa).mp rx
    obtain ⟨j,jj,rj,jy⟩ := (read rr ya).mp ry
    obtain rfl := names.unique Z rr ii jj ri rj
    exact (gh_norm_obj_eq Z).mpr (field i x y ix jy)

 theorem gh_norm_stage_from_named_index {w R f g S α V U F L G : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (ts : M.TransitiveSet S) (stage : Ja_d S α V) (level : Jh_step_d V U)
    (nz : ∃ i, M.mem i α) (rs : M.mem R S) (su : M.mem S U) (au : M.mem α U)
    (fu : M.mem F U) (fs : GhNormPartialNames (M:=M) R S F)
    (lu : M.mem L U) (ls : GhNormPartialNames (M:=M) R α L) (gu : M.mem G U)
    (history : ∀ i y, Rd_entry_d i y G ↔ M.mem i α ∧ Relative.Ja_value_d S i y) :
    ∃ H, M.mem H U ∧ GhNormPartialNames (M:=M) R V H := by
  have tv := ja_transitive_l S K₁ ts stage.2
  have rv := ja_seed_l S K₁ stage.2 R rs
  obtain ⟨_,sub,vu⟩ := jh_step_spec_l K₁ level
  have ru := sub R rv
  obtain ⟨A,N,an,rng,nu,nA⟩ := gh_norm_named_range Z tv level ru au lu ls gu
    (fun i y h=>((history i y).mp h).1) (fun i x y hx hy=>
      ja_value_unique_l S K₁ ((history i x).mp hx).2 ((history i y).mp hy).2)
  obtain ⟨D,H,du,uu,hu,hD⟩ := gh_norm_successor_union_cover Z real idx tv level ru su an fu fs nu nA
  have flat y : M.mem y D ↔ M.mem y S ∨ ∃ i, M.mem i α ∧ Relative.Ja_value_d S i y :=
    (uu y).trans (or_congr Iff.rfl ((rng y).trans (exists_congr fun i=>history i y)))
  exact gh_norm_whole_hull_names Z real idx tv level ru du vu (ja_flat_rudimentary Z stage nz flat)
    ⟨R,rv⟩ hu hD

#print axioms gh_norm_whole_hull_names
#print axioms gh_norm_named_range
#print axioms gh_norm_stage_from_named_index
end UltimateL.Intro.RankMarker
