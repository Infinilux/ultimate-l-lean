import UltimateL_WoodinIssue30PrefixCapture
/-!
# Steel 6.7: code the outer search by actual object-language formulas

At stage i output the pair (δ,Y), where δ already belongs to the
union of earlier hulls and Y is the repaired hull. Every earlier rank
window is held fixed. There is no external recursion on model ordinals.
-/
namespace UltimateL.Intro.WeakCollapse.Steel67
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ A U X Y T G δ ε V W P R : M.Domain}


set_predicate Row / row_m (s i δ Y) in M using I :=
  ⟪∃ p, Formula.satisfies_orderedPairMem_iff(i,p,s) ∧
     OrderedPairConvention.Interpretation.satisfies_code_iff(p,δ,Y)⟫

set_predicate Frame / frame_m (w A U H X δ Y) in M using I, C :=
  ⟪δ ∈ A ∧ Bh_elem_d(w,H,Y) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(Y,w) ∧ X ⊆ Y ∧
    (∀ z ∈ U, z ∈ Y ↔ z ∈ X) ∧ Done(w,A,Y,δ)⟫

set_predicate Next / next_m (w A U H X s p) in M using I, C :=
  ⟪∃ δ Y, OrderedPairConvention.Interpretation.satisfies_code_iff(p,δ,Y) ∧
    Frame(w,A,U,H,X,δ,Y) ∧
    (δ ∈ X ∨ ∃ j ε W, Row(s,j,ε,W) ∧ δ ∈ W) ∧
    ∀ j ε W, Row(s,j,ε,W) → ε ∈ δ ∧ W ⊆ Y ∧ Lock(W,Y,ε)⟫

noncomputable def step : BinarySchema 5 :=
  ⟨closedₛ next_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest⟩

def start (M : Structure.{u}) (w A U H X : M.Domain) : Env M 5 :=
  ⟨fun i => [w,A,U,H,X].get i, fun _ => X⟩

theorem read (s p : M.Domain) :
    step.denote (start M w A U H X) s p ↔ Next C w A U H X s p := by
  simp only [step,schema_eval,next_sat_l C Z.1]
  rfl

variable {C} {s i j e p : M.Domain}
def Trail (C : M.Models ZFC) (w A U H X s i : M.Domain) : Prop :=
  M.IsRecursiveSequence I (step.denote (start M w A U H X)) s i

namespace Trail
variable (run : Trail C w A U H X s i)
include run

theorem stage (row : Row C s j δ Y) : M.mem j i :=
  (run.1.2.2 j).mpr (by obtain ⟨p,h,_⟩ := row; exact ⟨p,h⟩)

theorem lookup (hj : M.mem j i) : ∃ δ Y, Row C s j δ Y := by
  obtain ⟨p,hp⟩ := (run.1.2.2 j).mp hj
  obtain ⟨t,_,adv⟩ := run.2 j hj p hp
  obtain ⟨δ,Y,h,_,_⟩ := (read C t p).mp adv
  exact ⟨δ,Y,p,hp,h⟩

theorem unique (r : Row C s j δ Y) (t : Row C s j ε W) : δ = ε ∧ Y = W := by
  obtain ⟨p,hp,h⟩ := r
  obtain ⟨q,hq,kq⟩ := t
  obtain rfl := run.1.2.1.2 j p q hp hq
  exact I.injective h kq

theorem row (r : Row C s j δ Y) :
    Frame C w A U H X δ Y ∧
    (M.mem δ X ∨ ∃ e ε W, M.mem e j ∧ Row C s e ε W ∧ M.mem δ W) ∧
    ∀ e ε W, M.mem e j → Row C s e ε W → M.mem ε δ ∧ M.MemberSubset W Y ∧ Lock C W Y ε := by
  have hj := run.stage r
  obtain ⟨p,hp,h⟩ := r
  obtain ⟨t,rest,adv⟩ := run.2 j hj p hp
  obtain ⟨δ',Y',pr,frame,old,move⟩ := (read C t p).mp adv
  obtain ⟨rfl,rfl⟩ := I.injective h pr
  refine ⟨frame,old.imp_right ?_,?_⟩
  · rintro ⟨e,ε,W,⟨q,hq,kq⟩,inW⟩
    obtain ⟨ej,qs⟩ := (rest.2 e q).mp hq
    exact ⟨e,ε,W,ej,⟨q,qs,kq⟩,inW⟩
  · rintro e ε W ej ⟨q,qs,kq⟩
    exact move e ε W ⟨q,(rest.2 e q).mpr ⟨ej,qs⟩,kq⟩

end Trail
#print axioms Trail.row
end UltimateL.Intro.WeakCollapse.Steel67
