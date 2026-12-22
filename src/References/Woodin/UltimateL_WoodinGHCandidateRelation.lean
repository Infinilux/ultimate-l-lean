import UltimateL_WoodinGHClosedFamily

/-! The joint search for an input table and an ill-foundedness
witness is an OD relation when the input real is OD. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w X q T κ Q B p x W : M.Domain} (hw : M.IsOmega w)

set_predicate GhSearchDomain / ghSearchDomain_m (w X p Y) in M :=
  ⟪∀ y, y ∈ Y ↔ y ∈ X ∨ Fn0_d(w,p,y)⟫

include Z hw in
theorem gh_search_domain (ox : Od_d X) (op : Od_d p) :
    ∃ Y, Od_d Y ∧ GhSearchDomain (M := M) w X p Y := by
  obtain ⟨C,space⟩ := ZF.exists_functionSpace Z J w p
  obtainₛ Y,un := ⟪X ∪ C⟫
  have law : GhSearchDomain (M := M) w X p Y := fun y => (un y).trans
    (or_congr_right ((space y).trans ⟨fn0_of_function_l K,fn0_function_l K⟩))
  let φ : UnarySchema 3 := ⟨closedₛ ghSearchDomain_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [w,X,p].get i,fun _ => w⟩
  refine ⟨Y,?_,law⟩
  apply gh_od_from_parameters Z hw φ ρ (Fin.cases (od_ordinal_l Z (hw.isOrdinal K))
    (Fin.cases ox (Fin.cases op (fun i => i.elim0))))
  intro A
  have sat : φ.denote ρ A ↔ GhSearchDomain (M := M) w X p A := by
    simp only [φ,schema_eval,ghSearchDomain_sat_l Z.1]
    rfl
  exact sat.trans ⟨fun h => Z.1.eq_of_same_members _ _ fun y => (h y).trans (law y).symm,
    fun e => e.symm ▸ law⟩

include Z hw in
theorem gh_candidate_relation (ox : Od_d X) (oq : Od_d q) (ot : Od_d T)
    (ok : Od_d κ) (oQ : Od_d Q) (oB : Od_d B) (op : Od_d p) (od : Od_d x) :
    ∃ W, Od_d W ∧ ∀ F t, Rd_entry_d F t W ↔ GhCandidate (M := M) w X q T κ Q B p x F t := by
  obtain ⟨Y,oy,u⟩ := gh_search_domain Z hw ox op
  let φ : BinarySchema 9 := ⟨closedₛ ghCandidate_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 1) .newest⟩
  let ρ : Env M 9 := ⟨fun i => [w,X,q,T,κ,Q,B,p,x].get i,fun _ => w⟩
  have os : ∀ i, Od_d (ρ.bound i) :=
    Fin.cases (od_ordinal_l Z (hw.isOrdinal K)) (Fin.cases ox (Fin.cases oq
      (Fin.cases ot (Fin.cases ok (Fin.cases oQ (Fin.cases oB (Fin.cases op
      (Fin.cases od (fun i => i.elim0)))))))))
  obtain ⟨W,ow,r⟩ := gh_od_relation Z φ hw ρ (GhCandidate (M := M) w X q T κ Q B p x) (by
    intro F t
    simp only [φ,schema_eval,ghCandidate_sat_l Z]
    rfl) oy os
  exact ⟨W,ow,fun F t => (r F t).trans ⟨fun h => h.2.2,
    fun h => ⟨(u F).mpr (.inl h.1),(u t).mpr (.inr h.2.1),h⟩⟩⟩

include Z hw in
theorem gh_candidate_run {I F A L : M.Domain} (xf : Fn0_d w w x)
    (flip : GhLocalOutput Z w q I Q B κ A p L) (fa : Rd_entry_d F A T)
    {θ E : M.Domain} (tr : GhContinuousMap Z w θ I X q T E) :
    (∃ t, GhCandidate (M := M) w X q T κ Q B p x F t) ↔
      ¬ GhEvaluates (M := M) w q T F x := by
  obtain ⟨_,_,neg,D,G,S,pair,words,_,tree,_,proj⟩ := flip
  obtain ⟨_,tf⟩ := tr.1.2.2.1
  refine Iff.trans ?_ (((proj x xf).trans (neg x xf)).trans (not_congr (gh_evaluates_iff Z tr fa).symm))
  constructor
  · rintro ⟨t,_,h,C,fc,run⟩
    obtain rfl := (fn0_function_l K tf).1.2 _ _ _ fa fc
    obtain ⟨b,bf,z⟩ := td_zip_exists_l Z pair xf h
    exact (tp_zip_branch_l Z pair xf).mpr
      ⟨t,b,h,bf,z,(gh_label_branch Z hw words tree xf h bf z).mpr run⟩
  · intro pos
    obtain ⟨t,b,h,bf,z,br⟩ := (tp_zip_branch_l Z pair xf).mp pos
    exact ⟨t,(tf.bound_l fa).1,h,A,fa,(gh_label_branch Z hw words tree xf h bf z).mp br⟩

#print axioms gh_search_domain
#print axioms gh_candidate_relation
#print axioms gh_candidate_run
end UltimateL.Intro.RankMarker
