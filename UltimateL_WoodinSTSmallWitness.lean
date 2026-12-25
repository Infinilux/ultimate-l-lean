import UltimateL_WoodinSTLocalProductBound

/-! A genuinely small witness for a binary Σ₁ assertion, proved in
ZFC.  This will be applied only in the relative constructible model,
not in the ambient determinacy model.  The transitive cover fixes
both parameters under the internal collapse. No choice of witnesses
for a real-indexed family, nor uniqueness of a Σ₁ output, is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w κ A Y Q : M.Domain}

include Z in
set_option maxHeartbeats 1700000 in
theorem gh_st_small_witness (C : M.Models ZFC) (hw : M.IsOmega w)
    (inf : M.IsInfiniteCardinal J w κ)
    (tr : M.TransitiveSet Q) (aq : M.mem A Q) (yq : M.mem Y Q)
    (size : M.CardinalLessOrEqual J Q κ)
    (φ : S1_binary 0) (ρ : Env M 0) (hit : φ.schema.denote ρ A Y) :
    ∃ B t, M.TransitiveSet B ∧ M.mem t B ∧ M.CardinalLessOrEqual J B κ ∧
      φ.matrix.toUnarySchema.denote ((ρ.push A).push Y) t := by
  let kp := ZF.models_kpi_l Z
  obtain ⟨T, read⟩ := (φ.sat_l ρ A Y).mp hit
  obtainₛ P, pair := ⟪Q ∪ {T}⟫
  obtain ⟨_,U,rank,pu⟩ := ZF.v_cover_l J Z P
  have tu := v_transitive_l J rank
  have qu : M.MemberSubset Q U := fun x xq => tu _ pu _ ((pair x).mpr (.inl xq))
  have ut := tu _ pu _ ((pair T).mpr (.inr rfl))
  obtain ⟨X,hull,qx,count⟩ := s1_hull_l J C hw inf ⟨A,qu _ aq⟩ qu size
  obtain ⟨B,F,tb,iso,graph⟩ := mc_collapse_l kp (hull.extensional_l Z.1 tu)
  have fixed (a : M.Domain) (h : M.mem a Q) : Rd_entry_d a a F := by
    obtain ⟨b,_,ab⟩ := iso.function.2.1 _ (qx _ h)
    have eq := mc_fixed_subset_l kp tr qx (tr _ h) ((graph a b).mp ab).2
    exact eq.symm ▸ ab
  have aa := fixed _ aq
  have yy := fixed _ yq
  have ab := (iso.function.bound_l aa).2
  have yb := (iso.function.bound_l yy).2
  have nb := iso.nonempty_l hull.nonempty
  let ξ : Env (rt_model_l X hull.nonempty) 2 :=
    ⟨Fin.cases ⟨Y,qx _ yq⟩ (fun _ => ⟨A,qx _ aq⟩), fun _ => ⟨A,qx _ aq⟩⟩
  let η : Env (rt_model_l U hull.target_nonempty_l) 2 :=
    ⟨Fin.cases ⟨Y,qu _ yq⟩ (fun _ => ⟨A,qu _ aq⟩), fun _ => ⟨A,qu _ aq⟩⟩
  let ζ : Env (rt_model_l B nb) 2 :=
    ⟨Fin.cases ⟨Y,yb⟩ (fun _ => ⟨A,ab⟩), fun _ => ⟨A,ab⟩⟩
  have inside : ∃ t, φ.matrix.toUnarySchema.denote η t := by
    refine ⟨⟨T,ut⟩,(UnarySchema.denote_iff φ.matrix.toUnarySchema η _).mpr ?_⟩
    apply (rt_model_delta_l tu hull.target_nonempty_l φ.matrix.delta0 (η.push ⟨T,ut⟩)).mpr
    exact (Formula.closed_env_l _ φ.matrix.code.closed
      (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))).mpr
        ((UnarySchema.denote_iff φ.matrix.toUnarySchema _ T).mp read)
  have smaller := (hull.witness _ _ φ.matrix ξ η (fun i => by cases i using Fin.cases <;> rfl)).mpr inside
  have moved := (iso.formula_l hull.nonempty nb (.existsE φ.matrix.code.erase) φ.schema.code.closed ξ ζ
    (Fin.cases yy (fun _ => aa))).mp
      ((Definitional.ClosedFormula.denote_iff φ.schema.code ξ).mp smaller)
  obtain ⟨t,ht⟩ := (Formula.satisfies_exists_iff ζ φ.matrix.code.erase).mp moved
  obtain ⟨G,idB⟩ := ZF.exists_inclusionInjection Z J (show M.MemberSubset B B from fun _ => id)
  obtain ⟨_,back⟩ := iso.pull_injection_l K idB
  obtain ⟨_,ix⟩ := count
  refine ⟨B,t.val,tb,t.property,ZF.exists_compositionInjection Z J back ix,
    (UnarySchema.denote_iff φ.matrix.toUnarySchema _ t.val).mpr ?_⟩
  have tt := (rt_model_delta_l tb nb φ.matrix.delta0 (ζ.push t)).mp ht
  exact (Formula.closed_env_l _ φ.matrix.code.closed
    (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))).mp tt

noncomputable def ghSTInRelative : S1_binary 0 where
  matrix := { code := closedₛ la0_m (.bound 2) .newest (.bound 1), delta0 := deltaₛ la0_delta_l .. }

include Z in
theorem gh_st_small_relative (C : M.Models ZFC) (hw : M.IsOmega w)
    (inf : M.IsInfiniteCardinal J w κ)
    (tr : M.TransitiveSet Q) (aq : M.mem A Q) (yq : M.mem Y Q)
    (size : M.CardinalLessOrEqual J Q κ) (hit : La_d A Y) :
    ∃ B t, M.TransitiveSet B ∧ M.mem t B ∧ M.CardinalLessOrEqual J B κ ∧ La0_d A t Y := by
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => A⟩
  have check (t : M.Domain) :
      ghSTInRelative.matrix.toUnarySchema.denote ((ρ.push A).push Y) t ↔ La0_d A t Y := by
    simp only [ghSTInRelative,schema_eval]
    exact la0_sat_l K _ _ _ _
  have h := (ghSTInRelative.sat_l ρ A Y).mpr ((exists_congr check).mpr ((la_witness_l A Z.1 Y).mp hit))
  obtain ⟨B,t,tb,bt,small,rd⟩ := gh_st_small_witness Z C hw inf tr aq yq size ghSTInRelative ρ h
  exact ⟨B,t,tb,bt,small,(check t).mp rd⟩

#print axioms gh_st_small_witness
#print axioms gh_st_small_relative
end UltimateL.Intro.RankMarker
