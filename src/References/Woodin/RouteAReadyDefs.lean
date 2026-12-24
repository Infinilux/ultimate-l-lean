import RouteAExistential
import RouteAJensenCert
import YesMetaZFC.SetTheory.Descriptive.Game.GameWitness
namespace UltimateL.RouteAOriginal.Bounded
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
universe u
variable {M : Structure.{u}}
set_predicate JensenReady_d / jensenReady_m (S) in M :=
  ⟪(∃ e, ∀ y ∈ e, ⊥) ∧
    (∀ a, KP.ord0_native_sat_l(a) →
      ((∃ b, KP.succ0_sat_l(b,a)) ∧ (∃ Y, Relative.ja_value_sat_l(S,a,Y)))) ∧
    (∀ x, ∃ a Y, KP.ord0_native_sat_l(a) ∧ Relative.ja_value_sat_l(S,a,Y) ∧ x ∈ Y)⟫

set_predicate AllJensenValues_d / allJensenValues_m (n) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(n,n) ∧
    (∀ S a, KP.ord0_native_sat_l(a) → ∃ Y, Relative.ja_value_sat_l(S,a,Y))⟫

set_predicate GhProd0_d / ghProd0_m (P X Y) in M :=
  ⟪(∀ p ∈ P, ∃ x ∈ X, ∃ y ∈ Y, kpair0_sat_l(p,x,y)) ∧
    (∀ x ∈ X, ∀ y ∈ Y, ∃ p ∈ P, kpair0_sat_l(p,x,y))⟫

theorem ghProd0_delta {n} (P X Y : Term n) : (ghProd0_m P X Y).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.existsMem _ (kpair0_delta_l ..))))

set_predicate GhBasis0_d / ghBasis0_m (w R T U V E d) in M :=
  ⟪Gs_space_d(w,R,T) ∧ GhProd0_d(U,T,T) ∧ GhProd0_d(V,T,U) ∧
    Gs_index_d(w,V,E) ∧ d ∈ w⟫

theorem ghBasis0_delta {n} (w R T U V E d : Term n) : (ghBasis0_m w R T U V E d).IsDelta0 :=
  .conj (gs_space_delta_l ..) (.conj (ghProd0_delta ..) (.conj (ghProd0_delta ..)
    (.conj (gs_index_delta_l ..) (.mem _ _))))

set_predicate GhHasBasis_d / ghHasBasis_m (S) in M :=
  ⟪∀ w, ∀ R ∈ S, Formula.satisfies_isOmega_iff(w) →
    (∀ r, r ∈ R ↔ Fn0_d(w,w,r)) →
    ∃ T U V E d, GhBasis0_d(w,R,T,U,V,E,d)⟫

set_predicate GhReady_d / ghReady_m (S) in M :=
  ⟪JensenReady_d(S) ∧ AllJensenValues_d(S) ∧ GhHasBasis_d(S)⟫

/-- A single test on the seed in the carrier. The carrier need not model ZF. -/
def GhReadyAt (S Y : M.Domain) (sY : M.mem S Y) : Prop :=
  GhReady_d (M := rt_model_l Y ⟨⟨S,sY⟩⟩) ⟨S,sY⟩

end UltimateL.RouteAOriginal.Bounded
