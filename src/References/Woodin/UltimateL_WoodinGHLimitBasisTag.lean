import UltimateL_Intro_Basis
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence

/-! A finite basis certificate suitable for a transitive carrier that
may fail ZF: prefix completeness is checked over the whole real space,
and the remainder is Δ₀. -/
namespace UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate GhProd0_d / ghProd0_m (P X Y) in M :=
  ⟪(∀ p ∈ P, ∃ x ∈ X, ∃ y ∈ Y, kpair0_sat_l(p,x,y)) ∧
    (∀ x ∈ X, ∀ y ∈ Y, ∃ p ∈ P, kpair0_sat_l(p,x,y))⟫

omit Z in
theorem ghProd0_delta {n} (P X Y : Term n) : (ghProd0_m P X Y).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.existsMem _ (kpair0_delta_l ..))))

theorem gh_prod0_iff {P X Y : M.Domain} :
    GhProd0_d P X Y ↔ M.IsCartesianProduct I P X Y := by
  constructor
  · intro g p
    exact ⟨g.1 p,fun ⟨x,xX,y,yY,kp⟩ => by
      obtain ⟨q,qP,kq⟩ := g.2 x xX y yY
      exact kpair_unique_l M Z.1 kq kp ▸ qP⟩
  · intro g
    refine ⟨fun p pP => (g p).mp pP,?_⟩
    intro x xX y yY
    obtain ⟨p,kp⟩ := I.total x y
    exact ⟨p,(g p).mpr ⟨x,xX,y,yY,kp⟩,kp⟩

set_predicate GhBasis0_d / ghBasis0_m (w R T U V E d) in M :=
  ⟪Gs_space_d(w,R,T) ∧ GhProd0_d(U,T,T) ∧ GhProd0_d(V,T,U) ∧
    Gs_index_d(w,V,E) ∧ d ∈ w⟫

omit Z in
theorem ghBasis0_delta {n} (w R T U V E d : Term n) : (ghBasis0_m w R T U V E d).IsDelta0 :=
  .conj (gs_space_delta_l ..) (.conj (ghProd0_delta ..) (.conj (ghProd0_delta ..)
    (.conj (gs_index_delta_l ..) (.mem _ _))))

theorem gh_basis0_iff {w R T U V E d : M.Domain} (real : Baire_d I w R) :
    GhBasis0_d w R T U V E d ↔ (⟨w,T,U,V,E,d⟩ : UltimateL.Intro.Wadge.Basis M).Valid Z R := by
  refine ⟨fun h => ⟨real,(gs_space_iff_l Z real).mp h.1,(gh_prod0_iff Z).mp h.2.1,
    (gh_prod0_iff Z).mp h.2.2.1,(gs_index_iff_l (ZF.modelsKP Z)).mp h.2.2.2.1,h.2.2.2.2⟩,
    fun h => ⟨(gs_space_iff_l Z real).mpr h.finite,(gh_prod0_iff Z).mpr h.two,
      (gh_prod0_iff Z).mpr h.three,(gs_index_iff_l (ZF.modelsKP Z)).mpr h.index,h.digit⟩⟩

set_predicate GhHasBasis_d / ghHasBasis_m (S) in M :=
  ⟪∀ w, ∀ R ∈ S, Formula.satisfies_isOmega_iff(w) →
    (∀ r, r ∈ R ↔ Fn0_d(w,w,r)) →
    ∃ T U V E d, GhBasis0_d(w,R,T,U,V,E,d)⟫

theorem gh_has_basis_of_zf {S : M.Domain} : GhHasBasis_d S := by
  intro w R _ hw read
  have real : Baire_d I w R := ⟨hw,fun r =>
    (read r).trans ⟨fn0_function_l (ZF.modelsKP Z),fn0_of_function_l (ZF.modelsKP Z)⟩⟩
  obtain ⟨⟨w',T,U,V,E,d⟩,hb⟩ := UltimateL.Intro.Wadge.basis_exists Z real
  have eq : w' = w := hb.reals.1.eq_l Z.1 hw
  subst w'
  exact ⟨T,U,V,E,d,(gh_basis0_iff Z real).mpr hb⟩

/-- Actual basis carried by a transitive local stage, read by the
bounded membership interpretation. No ZF on this stage is required. -/
theorem gh_basis_of_native {Y S w R : M.Domain}
    (real : Baire_d I w R) (trY : M.TransitiveSet Y) (sY : M.mem S Y)
    (rS : M.mem R S) (wY : M.mem w Y)
    (tag : GhHasBasis_d (M := rt_model_l Y (show Nonempty {a // M.mem a Y} from ⟨⟨S,sY⟩⟩)) ⟨S,sY⟩) :
    ∃ b : UltimateL.Intro.Wadge.Basis M, b.Valid Z R ∧ M.mem b.w Y ∧ M.mem b.T Y ∧
      M.mem b.U Y ∧ M.mem b.V Y ∧ M.mem b.E Y ∧ M.mem b.d Y := by
  let nz : Nonempty {a // M.mem a Y} := ⟨⟨S,sY⟩⟩
  let N := rt_model_l Y nz
  let w₀ : N.Domain := ⟨w,wY⟩
  let r₀ : N.Domain := ⟨R,trY S sY R rS⟩
  have ext := rt_model_ext_l Z.1 trY nz
  have read (u : N.Domain) : N.mem u r₀ ↔ Fn0_d w₀ w₀ u := by
    have hfn : Fn0_d w₀ w₀ u ↔ Fn0_d w w u.val := rt_fn_l trY nz Z.1 w₀ w₀ u
    exact (real.2 u.val).trans
      ((⟨fn0_of_function_l (ZF.modelsKP Z),fn0_function_l (ZF.modelsKP Z)⟩ : _ ↔ _).trans hfn.symm)
  obtain ⟨T,U,V,E,d,valid⟩ := tag w₀ r₀ rS (rt_omega_l trY nz Z.1 w₀ real.1) read
  let η : Env N 7 := ⟨fun i => [w₀,r₀,T,U,V,E,d].get i,fun _ => d⟩
  have up := (ghBasis0_sat_l ext η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6)).mpr valid
  have moved := (rt_model_delta_l trY nz (ghBasis0_delta ..) η).mp up
  have actual := (ghBasis0_sat_l Z.1 (image_env_l Subtype.val η) (.bound 0) (.bound 1)
    (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).mp moved
  exact ⟨⟨w,T.val,U.val,V.val,E.val,d.val⟩,(gh_basis0_iff Z real).mp actual,
    wY,T.property,U.property,V.property,E.property,d.property⟩

end UltimateL.Intro.Remark44.Bounded
