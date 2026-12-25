import UltimateL_WoodinIssue30TowerPresentation
/-!
# Steel 6.6: the trace filter is coded over the *first* collapse

The filter, maps, and seeds used to evaluate the actual tower
quotient all belong to the ambient model. This is a filter of the
whole tower, not a claim of genericity for the entire height.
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


theorem MapOn.seed (f : MapOn X Φ π) (u : N.Domain) (t : M.Domain) :
    Sp_inter_d (M:=M) (π u) X t ↔
      ∀ z, M.mem z t ↔ ∃ y, N.mem y u ∧ π y = z := by
  constructor
  · intro h z
    rw [h z]
    constructor
    · rintro ⟨zx,zu⟩
      obtain ⟨y,rfl⟩ := (f.range z).mp zx
      exact ⟨y,(f.mem _ _).mpr zu,rfl⟩
    · rintro ⟨y,yu,rfl⟩
      exact ⟨f.in_range y,(f.mem _ _).mp yu⟩
  · intro h z
    rw [h z]
    constructor
    · rintro ⟨y,yu,rfl⟩
      exact ⟨f.in_range y,(f.mem _ _).mp yu⟩
    · rintro ⟨zx,zu⟩
      obtain ⟨y,rfl⟩ := (f.range z).mp zx
      exact ⟨y,(f.mem _ _).mpr zu,rfl⟩

theorem Prepared.trace_directed (p : Prepared C w Λ V θ H b χ L B X)
    (left : MapOn X Φ π) (q : OnAtoms Φ) (a d : N.Domain)
    (ha : TraceFilter C w V X π a) (hd : TraceFilter C w V X π d) :
    ∃ c, TraceFilter C w V X π c ∧ Ft_le_d (M:=N) c a ∧ Ft_le_d (M:=N) c d := by
  obtain ⟨P,sel,pa,pd⟩ := p.filter_directed left q.filters ha hd
  obtain ⟨c,rfl⟩ := (left.range P).mp sel.1
  exact ⟨c,sel,(q.order left _ _).mpr pa,(q.order left _ _).mpr pd⟩

theorem coded_trace {A : Structure.{0}} {C : A.Models ZFC} {w V X Y : A.Domain}
    (D : Collapses C w X Y Φ) {π : D.left.Domain → A.Domain}
    (gp : ∀ x, Entry_d A x.val (π x) D.P) :
    ∃ G, A.MemberSubset G D.W ∧
      ∀ x : D.left.Domain, A.mem x.val G ↔ TraceFilter C w V X π x := by
  let P := D.P
  let W := D.W
  obtainₛ G, spec := ⟪a ∈ W | ∃ z, Rd_entry_d(a,z,P) ∧ Selected(w,V,X,z)⟫ using I
  refine ⟨G,fun a h => ((spec a).mp h).1,?_⟩
  intro x
  rw [spec]
  constructor
  · rintro ⟨_,z,az,sel⟩
    obtain rfl := D.ground.unique_l (gp x) az
    exact sel
  · exact fun h => ⟨x.property,π x,gp x,h⟩

#print axioms MapOn.seed
#print axioms Prepared.trace_directed
#print axioms coded_trace
end UltimateL.Intro.WeakCollapse.Steel66
