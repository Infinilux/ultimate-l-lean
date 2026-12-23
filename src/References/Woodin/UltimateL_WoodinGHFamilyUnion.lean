import UltimateL_WoodinGHFamilyTruth

/-! Taking the union of a definable family before restricting to HOD
avoids choosing a definable family member. Only agreements on old reals
matter. The union is not asserted to belong to the family. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

private def slots {k : Nat} : Fin k → Term (k+4) :=
  fun i => .bound i.succ.succ.succ.succ

private noncomputable def unionBody {k} (p : Rt_form_m k) : Formula 1 (k+2) :=
  .forallE (.iff (.mem .newest (.bound 1)) (.conj (.mem .newest (.bound 2))
    (.existsE (.conj (Formula.subset .newest (.bound 3))
      (.conj (.mem (.bound 1) .newest) (rt_lower_m p .newest (.bound 3) slots))))))

private theorem unionClosed {k} (p : Rt_form_m k) : (unionBody p).FreeClosed := by
  have rt := rt_lower_closed_l p (.newest : Term (k+4)) (.bound 3) slots rfl rfl (fun _ => rfl)
  have sub := (Formula.subset_freeClosed_iff (.newest : Term (k+4)) (.bound 3)).mpr ⟨rfl,rfl⟩
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,sub,⟨rfl,rfl⟩,rt⟩

private noncomputable def unionDef {k} (p : Rt_form_m k) : UnarySchema (k+1) :=
  ⟨closedₛ[unionClosed p] unionBody p⟩

private noncomputable def memberBody {k} (p : Rt_form_m k) : Formula 1 (k+2) :=
  .existsE (.conj (Formula.subset .newest (.bound 2))
    (.conj (.mem (.bound 1) .newest)
      (rt_lower_m p .newest (.bound 2) (fun i => .bound i.succ.succ.succ))))

private theorem memberClosed {k} (p : Rt_form_m k) : (memberBody p).FreeClosed := by
  refine ⟨(Formula.subset_freeClosed_iff .newest (.bound 2)).mpr ⟨rfl,rfl⟩,⟨rfl,rfl⟩,?_⟩
  exact rt_lower_closed_l p _ _ _ rfl rfl (fun _ => rfl)

private noncomputable def memberDef {k} (p : Rt_form_m k) : UnarySchema (k+1) :=
  ⟨closedₛ[memberClosed p] memberBody p⟩

def GhFamilyUnion {k} (R : M.Domain) (v : Fin k → M.Domain) (p : Rt_form_m k)
    (U : M.Domain) : Prop :=
  ∀ x, M.mem x U ↔ M.mem x R ∧ ∃ D, M.MemberSubset D R ∧ M.mem x D ∧ Rt_truth_d D R p v

set_option maxHeartbeats 1000000 in
theorem gh_family_union_od {w R : M.Domain} (real : Baire_d J w R)
    {k} (v : Fin k → M.Domain) (od : ∀ i, Od_d (v i)) (p : Rt_form_m k) :
    ∃ U, Od_d U ∧ GhFamilyUnion (M := M) R v p U := by
  let ρ : Env M (k+1) := ⟨Fin.cases R v,fun _ => R⟩
  obtain ⟨U,read⟩ := ZF.separates_l Z (memberDef p) ρ R
  have law : GhFamilyUnion (M := M) R v p U := by
    intro x
    refine (read x).trans (and_congr_right fun _ => ?_)
    simp only [memberDef,schema_eval,memberBody,Formula.satisfies_mem_iff,
      Formula.satisfies_conj_iff,Formula.satisfies_exists_iff,
      Formula.satisfies_subset_iff,rt_lower_sat_l Z.1]
    exact exists_congr fun D => and_congr Iff.rfl (and_congr Iff.rfl
      (Iff.of_eq (congrArg (Rt_truth_d D R p) (funext fun _ => rfl))))
  refine ⟨U,?_,law⟩
  have params : ∀ i, Od_d (ρ.bound i) := Fin.cases (gh_baire_od Z real) od
  apply (ob_ordinal_parameter_l Z (real.1.isOrdinal (ZF.modelsKP Z))).mp
  refine ob_closed_l Z w (unionDef p) ρ (fun i => ob_of_od_l Z w (params i)) ?_
  intro A
  have sat : (unionDef p).denote ρ A ↔ GhFamilyUnion (M := M) R v p A := by
    simp only [unionDef,schema_eval,unionBody,Formula.satisfies_forall_iff,
      Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_exists_iff,Formula.satisfies_subset_iff,rt_lower_sat_l Z.1]
    exact forall_congr' fun x => iff_congr Iff.rfl (and_congr_right fun _ =>
      exists_congr fun D => and_congr Iff.rfl (and_congr Iff.rfl
        (Iff.of_eq (congrArg (Rt_truth_d D R p) (funext fun _ => rfl)))))
  exact sat.trans ⟨fun h => Z.1.eq_of_same_members A U (fun x => (h x).trans (law x).symm),
    fun h => h.symm ▸ law⟩

/-- The family decides every query about a real of HOD, but it need
not decide questions about other reals. -/
def GhDecidesOld (r : H.Domain) (R : M.Domain) {k} (v : Fin k → H.Domain)
    (p : Rt_form_m k) : Prop :=
  ∀ E F, M.MemberSubset E R → M.MemberSubset F R →
    Rt_truth_d E R p (Subtype.val ∘ v) → Rt_truth_d F R p (Subtype.val ∘ v) →
    ∀ b, H.mem b r → (M.mem b.val E ↔ M.mem b.val F)

theorem gh_trace_of_family {w r : H.Domain} {R : M.Domain}
    (lower : Baire_d I w r) (upper : Baire_d J w.val R)
    {k} {v : Fin k → H.Domain} {p : Rt_form_m k}
    (decides : GhDecidesOld Z r R v p) :
    ∃ U T, Od_d U ∧ GhFamilyUnion (M := M) R (Subtype.val ∘ v) p U ∧
      (∀ b, H.mem b T ↔ H.mem b r ∧ M.mem b.val U) ∧ GhFamilyTrace Z r T R v p := by
  obtain ⟨U,od,law⟩ := gh_family_union_od Z upper (Subtype.val ∘ v)
    (fun i => hod_od_l (v i).property) p
  obtain ⟨T,read⟩ := hod_measure_trace Z od
  let e := ghHodIncl Z
  have tr (b : H.Domain) : H.mem b T ↔ M.mem b.val U :=
    (read b.val).trans (and_iff_left b.property)
  refine ⟨U,T,od,law,?_,?_⟩
  · intro b
    refine (tr b).trans ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
    exact (lower.2 b).mpr (fn0_function_l (ZF.modelsKP W)
      ((rq_fn_image_l W Z e.map e.inj e.full w w b).mpr
        (fn0_of_function_l (ZF.modelsKP Z) ((upper.2 b.val).mp ((law b.val).mp h).1))))
  · intro E er pin b br
    refine (tr b).trans ⟨?_,fun be => (law b.val).mpr ⟨er _ be,E,er,be,pin⟩⟩
    intro h
    obtain ⟨_,F,fr,bf,pf⟩ := (law b.val).mp h
    exact (decides F E fr er pf pin b br).mp bf

#print axioms gh_trace_of_family
#print axioms gh_family_union_od
end UltimateL.Intro.RankMarker
