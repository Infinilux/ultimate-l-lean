import UltimateL_WoodinGHConeComplete
import UltimateL_WoodinGHDegreeClass

/-! The numerical pairing and the response evaluator can be
chosen OD. Only the numbering is taken from HOD. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {ω R N P o a X G : M.Domain} (real : Baire_d J ω R)
    (np : Npair_d J ω N) (zero : ∀ z, ¬ M.mem z o) (ow : M.mem o ω)
    (resp : GhResponses (M := M) ω R P)

include Z in
theorem gh_od_from_parameters {n} (hw : M.IsOmega ω) (φ : UnarySchema n) (ρ : Env M n)
    (od : ∀ i, Od_d (ρ.bound i)) {x} (law : ∀ y, φ.denote ρ y ↔ y = x) : Od_d x :=
  (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_closed_l Z ω φ ρ (fun i => ob_of_od_l Z ω (od i)) law)

include real in
theorem gh_pairing_od : ∃ B, Npair_d J ω B ∧ Od_d B := by
  let W := ZFC.models_zf_l (hod_zfc Z)
  let e := ghHodIncl Z
  obtain ⟨w,hw⟩ := ZF.exists_omega W
  obtain ⟨B,A,prod,bij⟩ := npair_exists_l (kp_pair_l (ZF.modelsKP W)) W hw
  have eq : ω = e.map w := real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K hw)
  rw [eq]
  exact ⟨e.map B,⟨e.map A,image_product_l e.map e.inj e.full prod,
    KP.kp_bijection_image_l (ZF.modelsKP W) K e.map e.inj e.full bij⟩,hod_od_l B.property⟩

set_predicate GhRecord / ghRecord_m (w R T B V E d p) in M :=
  ⟪∃ c ∈ R, ∃ x ∈ R, ∃ y ∈ R, ∃ q,
    kpair0_sat_l(q,c,x) ∧ kpair0_sat_l(p,q,y) ∧ Decodes(w,T,B,V,E,d,c,x,y,x)⟫

set_predicate GhEvaluator / ghEvaluator_m (w R T B V E d P) in M :=
  ⟪∀ p, p ∈ P ↔ GhRecord(w,R,T,B,V,E,d,p)⟫

theorem gh_evaluator_od {b : Basis M} (h : b.Valid Z R) (od : GhODB b)
    (ev : GhEvaluator (M := M) b.w R b.T b.U b.V b.E b.d P) : Od_d P := by
  let φ : UnarySchema 7 := ⟨closedₛ ghEvaluator_m (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest⟩
  let ρ : Env M 7 := ⟨fun i => [b.w,R,b.T,b.U,b.V,b.E,b.d].get i,fun _ => R⟩
  obtain ⟨w,t,u,v,e,d⟩ := od
  apply gh_od_from_parameters Z h.reals.1 φ ρ (Fin.cases w (Fin.cases (gh_baire_od Z h.reals)
    (Fin.cases t (Fin.cases u (Fin.cases v (Fin.cases e (Fin.cases d (fun i => i.elim0))))))))
  intro Q
  have read : φ.denote ρ Q ↔ GhEvaluator (M := M) b.w R b.T b.U b.V b.E b.d Q := by
    simp only [φ,schema_eval,ghEvaluator_sat_l Z.1]
    rfl
  exact read.trans ⟨fun r => Z.1.eq_of_same_members Q P fun p => (r p).trans (ev p).symm,
    fun eq => eq.symm ▸ ev⟩

include real in
theorem gh_od_responses : ∃ D, GhResponses (M := M) ω R D ∧ Od_d D := by
  obtain ⟨b,h,od⟩ := gh_od_basis Z real
  obtain rfl := real.1.eq_l Z.1 h.reals.1
  let w := b.w
  let T := b.T
  let B := b.U
  let V := b.V
  let E := b.E
  let d := b.d
  obtainₛ X,prod := ⟪R × R⟫ using J
  obtainₛ Y,prod' := ⟪X × R⟫ using J
  obtainₛ D,read := ⟪p ∈ Y | GhRecord(w,R,T,B,V,E,d,p)⟫
  have ev : GhEvaluator (M := M) w R T B V E d D := by
    intro p
    refine (read p).trans ⟨And.right,fun hp => ⟨?_,hp⟩⟩
    obtain ⟨c,cr,x,xr,y,yr,q,cx,qy,_⟩ := hp
    exact (prod' p).mpr ⟨q,(prod q).mpr ⟨c,cr,x,xr,cx⟩,y,yr,qy⟩
  refine ⟨D,?_,gh_evaluator_od Z h od ev⟩
  intro f mf
  have cf := (gh_continuous_iff_prefix_map Z h.reals h.finite).mpr mf
  obtain ⟨c,cr,code⟩ := continuous_baire_graph_real_code Z h cf
  refine ⟨c,cr,fun x y xr yr => ?_⟩
  constructor
  · rintro ⟨q,cx,p,qy,pd⟩
    obtain ⟨_,_,_,_,_,_,_,a,g,hit⟩ := (ev p).mp pd
    obtain ⟨rfl,rfl⟩ := J.injective qy g
    obtain ⟨rfl,rfl⟩ := J.injective cx a
    exact (code _ xr y yr _ xr).mp hit
  · intro xy
    obtain ⟨q,cx⟩ := J.total c x
    obtain ⟨p,qy⟩ := J.total q y
    exact ⟨q,cx,p,qy,(ev p).mpr ⟨c,cr,x,xr,y,yr,q,cx,qy,(code x xr y yr x xr).mpr xy⟩⟩

#print axioms gh_od_from_parameters
#print axioms gh_pairing_od
#print axioms gh_evaluator_od
#print axioms gh_od_responses
end UltimateL.Intro.RankMarker
