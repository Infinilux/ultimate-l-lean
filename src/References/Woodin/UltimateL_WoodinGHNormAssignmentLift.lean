import UltimateL_WoodinGHNormNamedOmegaStock
import UltimateL_WoodinGHNormProperMicroDescent
import UltimateL_WoodinGHReadyLocalTruth

/-! An assignment missing from the collapsed microstep has an actual
upstairs assignment outside the real-named hull, all of whose values
belong to that hull. Only two fixed finite-fragment queries are needed.
Upstairs membership is proved from ambient DC and the real naming
in the old Jensen successor; no internal countable closure is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1700000

noncomputable def ghNormLiftQueries : Lr_family :=
  ghPureQueries (fn0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2))
    (fn0_m_freeClosed _ _ _ rfl rfl rfl) ++
  ghPureQueries (rd_entry0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2))
    (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl)

theorem gh_norm_assignment_source_lift {w R f g S V U A H G C F X X' E q : M.Domain}
    {extra : List M.Domain} {Φ : Lr_family} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (dc : Dc_d J w) (tv : M.TransitiveSet V) (step : Jh_step_d V U) (ru : M.mem R U)
    (fr : GhNormRealFragment Z R S U A H G extra Φ) (co : GhNormFragmentCopy (M:=M) S H C F)
    (xx : Rd_entry_d X X' F) (assigned : GhRelativeAssignments Z U w X E)
    (qfn : M.IsSetFunctionFromTo J q w X') :
    ∃ h, M.mem h E ∧ M.IsSetFunctionFromTo J h w H ∧ M.IsSetFunctionFromTo J h w X ∧
      ∀ n y, Rd_entry_d n y h → ∃ z, Rd_entry_d n z q ∧ Rd_entry_d y z F := by
  obtain ⟨B,_,bu,space,_⟩ := gh_norm_successor_named_omega_stock Z real idx dc tv step ru fr.hull fr.graph
    (gh_norm_partial_names_of_surjection Z fr.surjection.1 fr.surjection.2)
  obtainₛ (point) h,fn,read := ⟪n ∈ w ↦ y ∈ H | ∃ z ∈ X', rd_entry0_sat_l(n,z,q) ∧ rd_entry0_sat_l(y,z,F)⟫ using J
  case value =>
    intro n nw
    obtain ⟨z,zx,nz⟩ := qfn.2.2 n nw
    obtain ⟨y,yz⟩ := co.copy.onto z (co.transit X' (co.copy.function.bound_l xx).2 z zx)
    refine ⟨y,(co.copy.function.bound_l yz).1,⟨z,zx,nz,yz⟩,?_⟩
    rintro b ⟨a,_,na,ba⟩
    obtain rfl := qfn.1.2 n z a nz na
    exact co.copy.injective y b z yz ba
  have xf := (fn0_of_function_l K fn).retarget_l (fun n y ny => by
    obtain ⟨_,z,zx,_,yz⟩ := (read n y).mp ny
    exact (co.copy.member y X z X' yz xx).mpr zx)
  have hu := jh_step_transitive_l K₁ tv step B bu h ((space h).mpr fn)
  exact ⟨h,(assigned.2 h hu).mpr (fn0_function_l K xf),fn,fn0_function_l K xf,fun n y ny=>by
    obtain ⟨_,z,_,nz,yz⟩ := (read n y).mp ny
    exact ⟨z,nz,yz⟩⟩

theorem gh_norm_missing_assignment_lifts {w R f g S V U A H G C F X X' E q M₀ T : M.Domain}
    {extra : List M.Domain} {Φ : Lr_family} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (dc : Dc_d J w) (tv : M.TransitiveSet V) (step : Jh_step_d V U) (ru : M.mem R U)
    (fr : GhNormRealFragment Z R S U A H G extra Φ) (ta : M.TransitiveSet A)
    (co : GhNormFragmentCopy (M:=M) S H C F) (queries : ∀p∈ghNormLiftQueries,p∈Φ)
    (ww : Rd_entry_d w w F) (fix : ∀n,M.mem n w → Rd_entry_d n n F)
    (xx : Rd_entry_d X X' F) (mt : Rd_entry_d M₀ T F) (tm : M.TransitiveSet M₀) (em : M.mem E M₀)
    (assigned : GhRelativeAssignments Z U w X E) (qfn : M.IsSetFunctionFromTo J q w X') (miss : ¬M.mem q T) :
    ∃ h, M.mem h E ∧ ¬M.mem h H ∧ M.IsSetFunctionFromTo J h w H ∧ M.IsSetFunctionFromTo J h w X ∧
      ∀ n y, Rd_entry_d n y h → ∃ z, Rd_entry_d n z q ∧ Rd_entry_d y z F := by
  obtain ⟨h,he,fn,xf,read⟩ := gh_norm_assignment_source_lift Z real idx dc tv step ru fr co xx assigned qfn
  refine ⟨h,he,?_,fn,xf,read⟩
  intro hh
  obtain ⟨k,_,hk⟩ := co.copy.function.2.1 h hh
  have kt := (co.copy.member h M₀ k T hk mt).mp (tm E em h he)
  let v (a b d : M.Domain) : Fin 3 → M.Domain := fun j=>[a,b,d].get j
  have kk : Fn0_d w X' k := by
    let η : Env M 3 := ⟨v w X h,fun _=>S⟩
    let ρ : Env M 3 := ⟨v w X' k,fun _=>S⟩
    exact (fn0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
      ((fr.transfer Z ta co (fn0_m (.bound (0:Fin 3)) (.bound 1) (.bound 2)) (fn0_m_freeClosed _ _ _ rfl rfl rfl)
      (fn0_delta_l ..) (fun p hp=>queries p (List.mem_append_left _ hp)) η.bound ρ.bound
      (Fin.cases ww (Fin.cases xx (Fin.cases hk fun j=>j.elim0)))).mp
      ((fn0_sat_l Z.1 η (.bound 0) (.bound 1) (.bound 2)).mpr (fn0_of_function_l K xf)))
  have eq := Fn0_d.ext_l Z.1 kk (fn0_of_function_l K qfn) (fun n nw=>by
    obtain ⟨y,_,ny⟩ := fn.2.2 n nw
    obtain ⟨z,nz,yz⟩ := read n y ny
    let η : Env M 3 := ⟨v n y h,fun _=>S⟩
    let ρ : Env M 3 := ⟨v n z k,fun _=>S⟩
    refine ⟨z,?_,nz⟩
    exact (rd_entry0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
      ((fr.transfer Z ta co (rd_entry0_m (.bound (0:Fin 3)) (.bound 1) (.bound 2)) (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl)
      (rd_entry0_delta_l ..) (fun p hp=>queries p (List.mem_append_right _ hp)) η.bound ρ.bound
      (Fin.cases (fix n nw) (Fin.cases yz (Fin.cases hk fun j=>j.elim0)))).mp
      ((rd_entry0_sat_l Z.1 η (.bound 0) (.bound 1) (.bound 2)).mpr ny)))
  exact miss (eq ▸ kt)

#print axioms gh_norm_assignment_source_lift
#print axioms gh_norm_missing_assignment_lifts
end UltimateL.Intro.RankMarker
