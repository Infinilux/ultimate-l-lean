import UltimateL_WoodinGHSigmaRankSeed
import UltimateL_WoodinGHCanonicalTest

/-! A singleton definition can use an arbitrary positive witness, rather than
a uniformly chosen one. If *one* such witness has a definition over all reals
with parameters in a seed, the actual canonical UB decoder in the ZFC cut
succeeds. There is no determinacy or dependent choice hypothesis. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private def readSlots {k} : Fin (k+1) → Term (k+2) :=
  Fin.cases .newest (fun j => .bound j.succ.succ)
private noncomputable def readSch {k} (q : Rt_form_m (k+1)) : UnarySchema (k+1) :=
  ⟨closedₛ[rt_lower_closed_l q (.bound 1) (.bound 1) readSlots rfl rfl
       (Fin.cases rfl (fun _ => rfl))]
    rt_lower_m q (.bound 1) (.bound 1) readSlots⟩

include Z in
theorem gh_projective_positive_in_seed {R A S E : M.Domain} (t : Seed (M:=M) A R S)
    {k} {v : Fin k → M.Domain} (vs : ∀ i, La_d S (v i)) (q : Rt_form_m (k+1))
    (read : ∀ y, M.mem y E ↔ M.mem y R ∧ Rt_truth_d R R q (Fin.cases y v)) : La_d S E := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z t.transitive
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let r := t.real Z
  let a (i) : L.Domain := ⟨v i,vs i⟩
  let ρ : Env L (k+1) := ⟨Fin.cases r a,fun _ => r⟩
  obtain ⟨d,rd⟩ := ZF.separates_l W (readSch q) ρ r
  have test (b : L.Domain) : (readSch q).denote ρ b ↔ Rt_truth_d R R q (Fin.cases b.val v) := by
    simp only [readSch,schema_eval,rt_lower_sat_l W.1]
    have aeq : (fun i => (readSlots i).eval (ρ.push b)) = Fin.cases b a :=
      funext (Fin.cases rfl (fun _ => rfl))
    change Rt_truth_d r r q _ ↔ _
    rw [aeq]
    have abs := rt_truth_of_full_real_set e (A:=r) (R:=r) q (Fin.cases b a)
    have eq : e.map ∘ Fin.cases b a = Fin.cases b.val v :=
      funext (Fin.cases rfl (fun _ => rfl))
    exact abs.trans (Iff.of_eq (congrArg (Rt_truth_d R R q) eq))
  suffices eq : d.val=E from eq ▸ d.property
  apply Z.1.eq_of_same_members
  intro y
  constructor
  · intro yd
    obtain ⟨b,bd,rfl⟩ := (e.full d y).mp yd
    obtain ⟨br,h⟩ := (rd b).mp bd
    exact (read b.val).mpr ⟨e.mem.mpr br,(test b).mp h⟩
  · intro yE
    obtain ⟨yr,h⟩ := (read y).mp yE
    obtain ⟨b,br,rfl⟩ := (e.full r y).mp yr
    exact e.mem.mpr ((rd b).mpr ⟨br,(test b).mpr h⟩)

include Z in
theorem gh_projective_positive_sigma_capture {w R Γ x E : M.Domain} (real : Baire_d I w R)
    (top : TopGamma (M:=M) w R Γ) (xr : M.mem x R) {n} {u : Fin n → M.Domain}
    (ord : ∀ i, M.IsOrdinal (u i)) (p : Rt_form_m (n+1))
    (uniq : ∀ y, M.mem y R → ∀ D, M.MemberSubset D R → Rt_truth_d D R p (Fin.cases y u) → y=x)
    (yes : Rt_truth_d E R p (Fin.cases x u))
    {k} {v : Fin k → M.Domain} (pars : ∀ i, M.mem (v i) R ∨ M.IsOrdinal (v i))
    (q : Rt_form_m (k+1))
    (read : ∀ y, M.mem y E ↔ M.mem y R ∧ Rt_truth_d R R q (Fin.cases y v)) :
    RealCapture Z R Γ x := by
  obtain ⟨S,t⟩ := seed_exists Z R R
  have vs (i) : La_d S (v i) := (pars i).elim
    (la_transitive_l S (ZF.models_kpi_l Z) t.transitive (t.contains_right Z))
    (la_ordinal_l S (ZF.models_kpi_l Z) t.transitive)
  exact (capture_iff_od Z real xr).mpr ⟨R,S,(top R).mpr ⟨fun _ => id,real_ub Z w R⟩,t,
    gh_sigma_singleton_in_seed Z real t xr ord p uniq (fun y h => ((read y).mp h).1) yes
      (gh_projective_positive_in_seed Z t vs q read)⟩

theorem gh_projective_positive_fixed (C : M.Models ZFC) {w R Γ x E : M.Domain}
    (real : Baire_d (pairs C) w R) (top : TopGamma (M:=M) w R Γ) (trace : Trace (M:=M) R Γ)
    (xr : M.mem x R) {n} {u : Fin n → M.Domain} (ord : ∀ i, M.IsOrdinal (u i))
    (p : Rt_form_m (n+1))
    (uniq : ∀ y, M.mem y R → ∀ D, M.MemberSubset D R → Rt_truth_d D R p (Fin.cases y u) → y=x)
    (yes : Rt_truth_d E R p (Fin.cases x u))
    {k} {v : Fin k → M.Domain} (pars : ∀ i, M.mem (v i) R ∨ M.IsOrdinal (v i))
    (q : Rt_form_m (k+1))
    (read : ∀ y, M.mem y E ↔ M.mem y R ∧ Rt_truth_d R R q (Fin.cases y v)) :
    GhFixedPass C w R x :=
  gh_fixed_of_capture C real top trace xr
    (gh_projective_positive_sigma_capture (ZFC.models_zf_l C) real top xr ord p uniq yes pars q read)

#print axioms gh_projective_positive_in_seed
#print axioms gh_projective_positive_sigma_capture
#print axioms gh_projective_positive_fixed
end UltimateL.Intro.RankMarker
