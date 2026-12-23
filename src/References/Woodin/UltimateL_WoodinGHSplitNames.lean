import UltimateL_WoodinGHNameComposition

/-! Split one input into two independently variable real names. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {w R E : M.Domain} (real : Baire_d J w R)

include Z in
theorem gh_od_clocks (hw : M.IsOmega w) :
    ∃ L H, GhDigits Z w L H ∧ Od_d L ∧ Od_d H := by
  obtain ⟨L,H,h⟩ := gh_clock_exists Z hw
  have v : GhDigits Z w L H := ⟨h.turns.left.1,h.turns.right.1,h.left_read,h.right_read⟩
  let φ : UnarySchema 1 := ⟨closedₛ (.existsE (ghDigits_m (.bound 2) (.bound 1) .newest))⟩
  let ψ : UnarySchema 1 := ⟨closedₛ (.existsE (ghDigits_m (.bound 2) .newest (.bound 1)))⟩
  let ρ : Env M 1 := ⟨fun _ => w,fun _ => w⟩
  have od := od_ordinal_l Z (hw.isOrdinal K)
  refine ⟨L,H,v,?_,?_⟩
  · apply gh_od_from_parameters Z hw φ ρ (fun _ => od)
    intro A
    have sat : φ.denote ρ A ↔ ∃ B, GhDigits Z w A B := by
      simp only [φ,schema_eval,Formula.satisfies_exists_iff,ghDigits_sat_l Z Z.1]
      rfl
    exact sat.trans ⟨fun ⟨_,u⟩ => (gh_digits_eq Z hw u v).1,fun e => e.symm ▸ ⟨H,v⟩⟩
  · apply gh_od_from_parameters Z hw ψ ρ (fun _ => od)
    intro B
    have sat : ψ.denote ρ B ↔ ∃ A, GhDigits Z w A B := by
      simp only [ψ,schema_eval,Formula.satisfies_exists_iff,ghDigits_sat_l Z Z.1]
      rfl
    exact sat.trans ⟨fun ⟨_,u⟩ => (gh_digits_eq Z hw u v).2,fun e => e.symm ▸ ⟨L,v⟩⟩

include real in
theorem gh_coordinate (ef : M.IsSetFunctionFromTo J E w w) (oe : Od_d E) :
    ∃ f, GhRealName (M := M) w f ∧ ∀ x, Fn0_d w w x → Re_d J E x (f x) := by
  let φ : BinarySchema 1 := ⟨closedₛ re_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => E,fun _ => w⟩
  obtain ⟨f,r,h⟩ := gh_reading_make Z real φ ρ (fun _ => oe) (S := Re_d J E) (by
    intro x a
    simp only [φ,schema_eval,re_sat_l J]
    rfl) (by
      intro x xf
      obtain ⟨y,_,ry⟩ := re_exists_l J Z ef (fn0_function_l K xf)
      exact ⟨y,ry,fun _ => re_unique_l J Z.1 ry⟩)
  have fn x (xf : Fn0_d w w x) : Fn0_d w w (f x) := by
    obtain ⟨y,yf,ry⟩ := re_exists_l J Z ef (fn0_function_l K xf)
    exact re_unique_l J Z.1 ry (h x xf) ▸ fn0_of_function_l K yf
  refine ⟨f,⟨r,?_,fn⟩,h⟩
  intro x xf d
  obtain ⟨n,nw,k⟩ := gh_stable_id Z real.1 _ (fn x xf) d
  obtain ⟨m,mw,bnd⟩ := omega_fn_bound_l J Z real.1 ef n nw
  refine ⟨m,mw,?_⟩
  intro y yf near
  apply k _ (fn y yf)
  intro i hi v
  refine ((h x xf).2 i v).trans (Iff.trans ?_ ((h y yf).2 i v).symm)
  exact exists_congr fun j => and_congr_right fun ij => near j (bnd i j hi ij) v

def GhCoordinates (w : M.Domain) (p q : M.Domain → M.Domain) : Prop :=
  GhRealName (M := M) w p ∧ GhRealName (M := M) w q ∧ ∀ x y, Fn0_d w w x → Fn0_d w w y →
    ∃ z, Fn0_d w w z ∧ p z = x ∧ q z = y

include real in
theorem gh_coordinates : ∃ p q, GhCoordinates (M := M) w p q := by
  obtain ⟨L,H,d,ol,oh⟩ := gh_od_clocks Z real.1
  obtain ⟨p,a,u⟩ := gh_coordinate Z real d.1 ol
  obtain ⟨q,b,v⟩ := gh_coordinate Z real d.2.1 oh
  refine ⟨p,q,a,b,?_⟩
  intro x y xf yf
  obtain ⟨z,zr,s⟩ := gh_split_pair Z real ((real.2 x).mpr (fn0_function_l K xf))
    ((real.2 y).mpr (fn0_function_l K yf))
  have zf := fn0_of_function_l K ((real.2 z).mp zr)
  exact ⟨z,zf,gh_split_eq Z real.1 ⟨L,H,d,u z zf,v z zf⟩ s⟩

#print axioms gh_od_clocks
#print axioms gh_coordinate
#print axioms gh_coordinates
end UltimateL.Intro.RankMarker
