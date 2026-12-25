import UltimateL_WoodinIssue30BoundedName
/-!
# Steel 6.5: the natural coordinates of any point in the second hull admit one old name

The source is the first collapse. The representing condition belongs to
the one bounded generic and provides the base of the check names.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}

variable {C} {K : N.Models KP} {x y : M.Domain}
local_alias "J₀" => kp_pair_l K


namespace TraceStages
variable (s : TraceStages C w Λ V b X π K)

def Hit (t : Stage s) (a τ i j : N.Domain) : Prop :=
  ∃ c, TraceFilter C w V X π c ∧ N.mem c t.Q ∧ Accept (M:=N) a τ i j c

def Named (x : M.Domain) : Prop :=
  ∃ (t : Stage s) (a D τ : N.Domain), TraceFilter C w V X π a ∧ N.mem a t.Q ∧
    N.IsCartesianProduct J₀ D s.n s.n ∧ Ck_bound_d (M:=N) t.Q a D τ ∧ Name_d N t.Q τ ∧
    ∀ i, N.mem i s.n → ∀ j, N.mem j s.n →
      (Rd_entry_d (M:=M) (π i) (π j) x ↔ Hit s t a τ i j)

theorem named_of_rep (p : Prepared C w Λ V θ H b χ L B X) (f : MapOn X Φ π)
    (q : OnStages Φ) (digit : ∀ c ∈ digitQuestions, c ∈ Φ) (name : nameQ ∈ Φ)
    (r : Rep C w V X π K) (v : Value r x) : s.Named x := by
  obtain ⟨t,rq⟩ := s.above p f q r.condition r.generic
  obtain ⟨D,τ,prod,bd,valid,read⟩ := f.name q name r s.n t.Q s.parameters.1 rq
  refine ⟨t,r.condition,D,τ,r.generic,rq,prod,bd,valid,?_⟩
  intro i iw j jw
  refine (s.digit_iff p f q digit r v t rq i j).trans ?_
  constructor
  · rintro ⟨c,g,cq,h⟩
    exact ⟨c,g,cq,(read i iw j jw c cq).mpr h⟩
  · rintro ⟨c,g,cq,h⟩
    exact ⟨c,g,cq,(read i iw j jw c cq).mp h⟩

theorem named_of_image (p : Prepared C w Λ V θ H b χ L B X) (f : MapOn X Φ π)
    (q : OnStages Φ) (digit : ∀ c ∈ digitQuestions, c ∈ Φ) (name : nameQ ∈ Φ)
    (im : Image C w Λ H X Y) (ey : Bh_elem_d I w H Y) (sub : M.MemberSubset X Y)
    (xy : M.mem x Y) : s.Named x := by
  obtain ⟨r,v⟩ := (p.range_iff f q.atoms K im ey sub x).mp xy
  exact s.named_of_rep p f q digit name r v

end TraceStages
#print axioms TraceStages.named_of_image
end UltimateL.Intro.WeakCollapse.Steel66
