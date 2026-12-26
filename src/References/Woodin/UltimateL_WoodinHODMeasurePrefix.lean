import UltimateL_WoodinHODMeasureFamily
import YesMetaZFC.SetTheory.Descriptive.Game.GameWitness

/-! Read the actual one-row-per-prefix measure tower for a real.
Since the whole strong homogeneity table is OD and the real is in
HOD, the selected ambient tower is OD as a set. Its measures need
not individually belong to HOD. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate PrefixMeasureRow_d / prefixMeasureRow_m (w x F n U) in M :=
  ⟪∃ s, Fn0_d(n,w,s) ∧ s ⊆ x ∧ rd_entry0_sat_l(s,U,F)⟫

private set_predicate PrefixMeasureGraph_d / prefixMeasureGraph_m (w x F p) in M :=
  ⟪∃ n ∈ w, ∃ U, PrefixMeasureRow_d(w,x,F,n,U) ∧ kpair0_sat_l(p,n,U)⟫

include Z in
/-- Assemble the exact ambient tower on all internal prefixes of one
HOD real. The word length is the actual model's length, and no
external standardness or choice of a branch label is used. -/
theorem od_prefix_measure_tower {w A C F x : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d I w w A)
    (tab : Fn0_d A C F) (od : Od_d F) (hx : Hod_d x) (fx : Fn0_d w w x) :
    ∃ N, Od_d N ∧ Fn0_d w C N ∧ ∀ n U,
      Rd_entry_d n U N ↔ M.mem n w ∧ PrefixMeasureRow_d w x F n U := by
  let kp := ZF.modelsKP Z
  have fX := fn0_function_l kp fx
  let hZF := Z
  obtainₛ (point) N, nf, reads := ⟪n ∈ w ↦ U ∈ C | PrefixMeasureRow_d(w,x,F,n,U)⟫ using I
  case value =>
    intro n nw
    obtain ⟨s,sf,sr,_⟩ := ds_prefix_l I Z hw fX nw
    obtain ⟨U,uC,sU⟩ := tab.2.1 s ((space s).mpr ⟨n,nw,sf⟩)
    have sx := (ds_restrict_iff_l I sf fX.1).mp sr
    refine ⟨U,uC,⟨s,fn0_of_function_l kp sf,sx,sU⟩,?_⟩
    rintro V ⟨t,tf,tx,tV⟩
    have eq := sr.eq Z.1 ((ds_restrict_iff_l I (fn0_function_l kp tf) fX.1).mpr tx)
    subst t
    exact (fn0_function_l kp tab).1.2 _ _ _ sU tV
  have graph p : M.mem p N ↔ PrefixMeasureGraph_d w x F p := by
    constructor
    · intro hp
      obtain ⟨n,nw,U,_,pair⟩ := (fn0_of_function_l kp nf).1 p hp
      exact ⟨n,nw,U,((reads n U).mp ⟨p,pair,hp⟩).2,pair⟩
    · rintro ⟨n,nw,U,row,pair⟩
      obtain ⟨q,pr,hq⟩ := (reads n U).mpr ⟨nw,row⟩
      exact (kpair_unique_l M Z.1 pr pair) ▸ hq
  let φ : UnarySchema 3 := { code := closedₛ (Definitional.Formula.forallE
    (.iff (.mem .newest (.bound 1)) (prefixMeasureGraph_m (.bound 2) (.bound 3) (.bound 4) .newest))) }
  let ρ : Env M 3 := ⟨Fin.cases w (Fin.cases x (fun _ => F)),fun _ => w⟩
  have sat T : φ.denote ρ T ↔ ∀ p, M.mem p T ↔ PrefixMeasureGraph_d w x F p := by
    simp only [schema_eval,φ,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff,prefixMeasureGraph_sat_l Z.1]
    rfl
  have ob : Ob_d w N := ob_closed_l Z w φ ρ
    (Fin.cases (ob_ordinal_l Z w (hw.isOrdinal kp))
      (Fin.cases (ob_of_od_l Z w (hod_od_l hx)) (fun _ => ob_of_od_l Z w od))) fun T =>
      (sat T).trans ⟨fun h => Z.1.eq_of_same_members T N (fun p => (h p).trans (graph p).symm),
        fun eq => eq.symm ▸ graph⟩
  exact ⟨N,(ob_ordinal_parameter_l Z (hw.isOrdinal kp)).mp ob,fn0_of_function_l kp nf,reads⟩

#print axioms od_prefix_measure_tower
end UltimateL.Intro.RankMarker
