import UltimateL_WoodinGHScottValues

/-! The collapsed values agree over all transitive windows and
identify precisely the equivalent representatives. The induction is
internal foundation on a set of counterexamples. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {κ U : M.Domain} (choice : GhAlmostChoice Z κ U)
    (ultra : Maximal_d (ℳ := M) κ U)
local_alias "N" => nu_structure_l J (And.left ultra) Z

set_predicate GhNuCorrect / ghNuCorrect_m (κ U x) in M using Z.1 :=
  ⟪∀ f g y, GhNuValue(κ,U,f,x) → GhNuValue(κ,U,g,y) →
    (GhNuEq(U,f,g) ↔ GhEqual(x,y))⟫

include ultra in
theorem gh_nu_compare {s t : Nu_rep_m J κ} {x y : M.Domain}
    (good : GhNuCorrect (M := M) κ U x)
    (h : GhNuValue (M := M) κ U s.graph x) (k : GhNuValue (M := M) κ U t.graph y) :
    nu_class_l J ultra.1 s = nu_class_l J ultra.1 t ↔ x = y :=
  (nu_class_eq_l J ultra.1 s t).trans ((gh_nu_eq_iff Z).symm.trans (good _ _ _ h k))

include choice ultra in
theorem gh_nu_correct (a : M.Domain) : GhNuCorrect (M := M) κ U a := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨V,tc⟩ := ZF.tc_exists_l J Z a
  obtainₛ B,read := ⟪x ∈ V | ¬ GhNuCorrect(κ,U,x)⟫
  obtain ⟨x,xb,min⟩ := KP.mem_minimal_exists_d K ⟨a,(read a).mpr ⟨tc.2.1,bad⟩⟩
  obtain ⟨xv,fail⟩ := (read x).mp xb
  have ih z (zx : M.mem z x) : GhNuCorrect (M := M) κ U z :=
    Classical.byContradiction fun h => min z ((read z).mpr ⟨tc.1 x xv z zx,h⟩) zx
  apply fail
  intro f g y h k
  obtain ⟨s,rfl⟩ := gh_nu_rep Z h
  obtain ⟨t,rfl⟩ := gh_nu_rep Z k
  refine (gh_nu_eq_iff Z (f := s) (g := t)).trans ((nu_class_eq_l J ultra.1 s t).symm.trans ?_)
  constructor
  · intro eq
    apply Z.1.eq_of_same_members
    intro z
    constructor
    · intro zx
      obtain ⟨r,v,m⟩ := gh_nu_down Z ultra h zx
      obtain ⟨u,e,w,wy,b⟩ := gh_nu_up Z ultra k (eq ▸ m)
      exact ((gh_nu_compare Z ultra (ih z zx) v b).mp e.symm).symm ▸ wy
    · intro zy
      obtain ⟨r,v,m⟩ := gh_nu_down Z ultra k zy
      obtain ⟨u,e,w,wx,b⟩ := gh_nu_up Z ultra h (eq.symm ▸ m)
      exact (gh_nu_compare Z ultra (ih w wx) b v).mp e ▸ wx
  · rintro rfl
    apply (gh_nu_extensional Z choice ultra).eq_of_same_members
    intro p
    constructor
    · intro ps
      obtain ⟨r,e,z,zx,v⟩ := gh_nu_up Z ultra h ps
      obtain ⟨u,b,m⟩ := gh_nu_down Z ultra k zx
      have eq := (gh_nu_compare Z ultra (ih z zx) b v).mpr rfl
      exact (eq.trans e) ▸ m
    · intro pt
      obtain ⟨r,e,z,zx,v⟩ := gh_nu_up Z ultra k pt
      obtain ⟨u,b,m⟩ := gh_nu_down Z ultra h zx
      have eq := (gh_nu_compare Z ultra (ih z zx) b v).mpr rfl
      exact (eq.trans e) ▸ m

#print axioms gh_nu_compare
#print axioms gh_nu_correct
end UltimateL.Intro.RankMarker
