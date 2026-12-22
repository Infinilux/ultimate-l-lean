import UltimateL_SteelRQAdapter
import YesMetaZFC.SetTheory.CollectionChoice

/-! Use a single internal table to retain rejection witnesses for all
reals outside A. At each node, completeness gives one set on which
all applicable ordinal drops hold. -/
namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary

universe u
variable {M : Structure.{u}}

/-- The same witness as in BadBranch, with the family of ordinal maps exposed. -/
set_predicate RejectionRow / rejectionRow_m (w X Q p G x F) in M :=
  ⟪∃ Y B, Formula.satisfies_isOrdinal_iff(Y) ∧ fn0_sat_l(w,B,F) ∧
    (∀ n ∈ w, ∀ f, rd_entry0_sat_l(n,f,F) → fn0_sat_l(X,Y,f)) ∧
    ∀ n ∈ w, ∀ m ∈ w, Step(Q,x,n,m) → ∀ f h μ, rd_entry0_sat_l(n,f,F) →
      rd_entry0_sat_l(m,h,F) → rd_entry0_sat_l(m,μ,G) → Drops(μ,p,f,h)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include CM in
/-- Collection and Choice build a model-internal table. The rejection
witnesses may originally take values in different ordinals. -/
theorem exists_rejection_table {w R A T : M.Domain}
    (d : RQNodeData (M := M) w R A T) :
    ∃ B Y F, (∀ x, M.mem x B ↔ M.mem x R ∧ ¬ M.mem x A) ∧
      Fn0_d (M := M) B Y F ∧
      (∀ x f, Rd_entry_d (M := M) x f F → RejectionRow w d.X d.Q d.p d.G x f) := by
  let z := Z
  obtainₛ B, bad := ⟪x ∈ R | x ∉ A⟫ using I
  let φ : BinarySchema 5 := ⟨closedₛ rejectionRow_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨fun j => [w,d.X,d.Q,d.p,d.G].get j,fun _ => A⟩
  have read x f : φ.denote ρ x f ↔ RejectionRow w d.X d.Q d.p d.G x f := by
    simp only [schema_read, φ, rejectionRow_sat_l Z.1]
    rfl
  obtain ⟨Y,F,fn,rows⟩ := ZFC.collect_choice_l I CM φ ρ B (by
    intro x hx
    obtain ⟨hr,ha⟩ := (bad x).mp hx
    have no : BadBranch (M := M) w d.X d.Q d.p d.G x :=
      Classical.byContradiction (fun absent => ha ((d.test x hr).mpr absent))
    obtain ⟨α,W,f,ord,fn,values,law⟩ := no
    exact ⟨f,(read x f).mpr ⟨α,W,ord,fn,values,law⟩⟩)
  exact ⟨B,Y,F,bad,fn0_of_function_l (ZF.modelsKP Z) fn,
    fun x f xf => (read x f).mp (rows x f xf)⟩

#print axioms exists_rejection_table
end UltimateL.Sealing.Measure
