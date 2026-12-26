import UltimateL_WoodinGHSectionGraph

/-! Separate the exact preimage of the child row under one write.
Only the top evaluator is used. All quantifiers of the filter are bounded
by sets already present at the decoded Jensen level. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable {N W' Sx Sy Hy Hx θ I cy cx : M.Domain}

set_predicate GhSectionFilter / ghSectionFilter_m (w W Y z i t) in M :=
  ⟪∃ a ∈ Y, rd_entry0_sat_l(i,t,a) ∧ ∀ k ∈ w, ∀ u ∈ W, rd_entry0_sat_l(k,u,z) →
    rd_entry0_sat_l(k,u,a) ∨ (k ⊆ i ∧ i ⊆ k)⟫

theorem gh_section_filter_delta {n} (w W Y z i t : Term n) :
    (ghSectionFilter_m w W Y z i t).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.disj (rd_entry0_delta_l ..) (.conj (.atom _ _ _) (.atom _ _ _)))))))

set_option maxHeartbeats 2400000 in
theorem gh_section_filter_exact (stable : GhStableSpace Z w W P)
    (pr : Sfm_d J w m F) (ev : Seval_d J W Sx P F m Hx)
    (zp : M.mem z P) (iw : M.mem i w) (jm : M.mem j m) (jy : Rd_entry_d j Y Hx) :
    M.mem t W ∧ GhSectionFilter (M:=M) w W Y z i t ↔ GhSectionTrue Z W P Sx m F z i j t := by
  constructor
  · rintro ⟨tw,a,ay,it,check⟩
    have hit := (ssat_value_l J Z ev jy a).mpr ay
    have ap := gh_hold_sat_mem Z pr ev jm hit
    obtain ⟨a',up,fn⟩ := senv_update_exists_l J Z (stable z zp).1 iw tw
    have eq : a = a' := by
      apply Fn0_d.ext_l Z.1 (fn0_of_function_l K (stable a ap).1) (fn0_of_function_l K fn)
      intro k kw
      by_cases ki : k = i
      · subst k
        exact ⟨t,it,(up.2 i t).mpr (.inl ⟨rfl,rfl⟩)⟩
      obtain ⟨u,uw,ku⟩ := (stable z zp).1.2.2 k kw
      have ka := (check k kw u uw ku).resolve_right
        (fun h => ki (Z.1.eq_of_same_members k i fun o => ⟨h.1 o,h.2 o⟩))
      exact ⟨u,ka,(up.2 k u).mpr (.inr ⟨ki,ku⟩)⟩
    exact ⟨tw,a,eq.symm ▸ up,hit⟩
  rintro ⟨tw,a,up,hit⟩
  refine ⟨tw,a,(ssat_value_l J Z ev jy a).mp hit,(up.2 i t).mpr (.inl ⟨rfl,rfl⟩),?_⟩
  intro k _ u _ ku
  by_cases ki : k = i
  · subst k
    exact .inr ⟨fun _ => id,fun _ => id⟩
  exact .inl ((up.2 k u).mpr (.inr ⟨ki,ku⟩))

set_option maxHeartbeats 3000000 in
theorem gh_section_filter (graph : GhSectionGraph Z w R f g E T D)
    (top : GhHoldTable Z T w W P m F cx Sx Hx)
    (zp : M.mem z P) (iw : M.mem i w) (jm : M.mem j m) :
    ∃ L, M.mem L T ∧ ∀ t, M.mem t L ↔ GhSectionTrue Z W P Sx m F z i j t := by
  obtain ⟨S,β,tr,lim,lev⟩ := graph.level
  have tt := graph.transitive
  have rt := plain_jensen_limit_rud Z lim lev
  obtain ⟨wt,wt',sp,_,_,_,_,ht,pr,_,ev⟩ := top
  obtain ⟨Y,jy⟩ := (ev.1.2.2 j).mp jm
  have yt := (rd_entry_transitive_l tt ht jy).2
  have stable := gh_move_stable Z tt rt wt wt' sp
  have zt := tt P sp.1 z zp
  let ψ : Delta0UnarySchema 5 := {
    code := closedₛ ghSectionFilter_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ gh_section_filter_delta .. }
  let ρ : Env M 5 := ⟨fun l => [w,W,Y,z,i].get l,fun _ => w⟩
  obtain ⟨L,lt,read⟩ := plain_jensen_limit_separation Z lim tr lev wt' ψ ρ
    (Fin.cases wt (Fin.cases wt' (Fin.cases yt (Fin.cases zt (Fin.cases (tt w wt i iw) (fun l => l.elim0))))))
  refine ⟨L,lt,fun t => ?_⟩
  have law : M.mem t L ↔ M.mem t W ∧ GhSectionFilter (M:=M) w W Y z i t := by
    rw [read]
    simp only [ψ,schema_eval,ghSectionFilter_sat_l Z.1]
    rfl
  exact law.trans (gh_section_filter_exact Z stable pr ev zp iw jm jy)

#print axioms gh_section_filter_delta
#print axioms gh_section_filter_exact
#print axioms gh_section_filter
end UltimateL.Intro.RankMarker
