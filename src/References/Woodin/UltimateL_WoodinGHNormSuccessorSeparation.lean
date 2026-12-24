import UltimateL_WoodinGHNormFlatFamilySeed
import YesMetaZFC.SetTheory.InnerModel.Order.LocalSuccessor

/-! Transitive enclosures and actual bounded separation in a single genuine
Jensen successor. The level need not be admissible or a limit. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
set_predicate GhNormEnclosed / ghNormEnclosed_m (U x) in M :=
  ⟪∃ T ∈ U, Formula.satisfies_isTransitive_iff(T) ∧ x ∈ T⟫

include Z in
theorem gh_norm_successor_enclosure {V U : M.Domain} (tv : M.TransitiveSet V)
    (step : Jh_step_d V U) (a : M.Domain) (au : M.mem a U) :
    ∃ T, M.mem T U ∧ M.TransitiveSet T ∧ M.mem a T := by
  let k := ZF.models_kpi_l Z
  obtain ⟨rud,sub,vu⟩ := jh_step_spec_l k step
  have tr := jh_step_transitive_l k tv step
  obtain ⟨X,hX,cl⟩ := step
  obtainₛ H,eq := ⟪x ∈ U | GhNormEnclosed(U,x)⟫
  have law x : M.mem x H ↔ M.mem x U ∧ ∃ T, M.mem T U ∧ M.TransitiveSet T ∧ M.mem x T := eq x
  apply ((law a).mp ((rd_closure_spec_l k cl).2.2 H ?_ ?_ a au)).2
  · intro k a b c aH bH cH y h
    have en := rd_fun_enclosed_l K rud ((law a).mp aH).2 ((law b).mp bH).2 ((law c).mp cH).2 h
    obtain ⟨T,tu,tt,yt⟩ := en
    exact (law y).mpr ⟨tr T tu y yt,T,tu,tt,yt⟩
  · intro x xx
    rcases (hX x).mp xx with xv | eqV
    · exact (law x).mpr ⟨sub x xv,V,vu,tv,xv⟩
    obtain rfl : x=V := Z.1.eq_of_same_members _ _ eqV
    exact (law _).mpr ⟨vu,rd_transitive_enclosed_l K rud vu tv⟩

include Z in
theorem gh_norm_successor_separation {V U A : M.Domain} (tv : M.TransitiveSet V)
    (step : Jh_step_d V U) (au : M.mem A U) {n} (φ : Delta0UnarySchema n) (ρ : Env M n)
    (params : ∀ i, M.mem (ρ.bound i) U) :
    ∃ Y, M.mem Y U ∧ ∀ x, M.mem x Y ↔ M.mem x A ∧ φ.toUnarySchema.denote ρ x := by
  let k := ZF.models_kpi_l Z
  have rud := (jh_step_spec_l k step).1
  obtain ⟨T,tu,tr,at'⟩ := gh_norm_successor_enclosure Z tv step A au
  obtain ⟨W,wu,tw,le,all⟩ := rd_finite_enclosed_l K rud tu tr (List.ofFn ρ.bound) (by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact gh_norm_successor_enclosure Z tv step _ (params i))
  exact rd_separation_l K rud (jh_step_transitive_l k tv step) wu tw φ ρ
    (fun i => all _ (List.mem_ofFn.mpr ⟨i,rfl⟩)) (le A at')

include Z in
theorem gh_norm_successor_binary {V U X Y : M.Domain} (tv : M.TransitiveSet V)
    (step : Jh_step_d V U) (xu : M.mem X U) (yu : M.mem Y U)
    {n} (φ : Delta0BinarySchema n) (ρ : Env M n) (params : ∀ i, M.mem (ρ.bound i) U) :
    ∃ F, M.mem F U ∧ ∀ x y, M.mem x X → M.mem y Y →
      (Rd_entry_d x y F ↔ φ.toBinarySchema.denote ρ x y) := by
  let k := ZF.models_kpi_l Z
  have rud := (jh_step_spec_l k step).1
  have tr := jh_step_transitive_l k tv step
  obtain ⟨B,bu,uu⟩ := rud.union_l K xu yu
  obtain ⟨F,tab⟩ := rw_rel_exists_l K φ ρ B
  obtain ⟨T,tu,_,ft⟩ := rw_rel_enclosed_l K rud tr φ ρ
    (fun i => gh_norm_successor_enclosure Z tv step _ (params i))
    (gh_norm_successor_enclosure Z tv step _ bu) tab
  exact ⟨F,tr T tu F ft,fun x y xx yy => (tab.entry_l K).trans
    (and_iff_right ((uu x).mpr (.inl xx)) |>.trans (and_iff_right ((uu y).mpr (.inr yy))))⟩

#print axioms gh_norm_successor_binary
#print axioms gh_norm_successor_enclosure
#print axioms gh_norm_successor_separation
end UltimateL.Intro.RankMarker
