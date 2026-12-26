import UltimateL_WoodinGHWoodinDegreePreservation
import UltimateL_WoodinGHConeOD
import UltimateL_WoodinGHLarsonWellorderedReals

/-! Koellner–Woodin §6.2: order on genuine relative HOD degrees.
The degree class is a set of generators, not the set of reals below it.
The latter is recorded separately as its real trace. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1900000

set_predicate GhKWBelow / ghKWBelow_m (Y x r) in M using Z.1 :=
  ⟪∃ p, kpair0_sat_l(p,Y,x) ∧ Ob_d(p,r)⟫

include Z in
theorem gh_kw_below_at {Y x p r : M.Domain} (pair : KPair_d M p Y x) :
    GhKWBelow Y x r ↔ Ob_d p r := by
  refine ⟨?_,fun h => ⟨p,pair,h⟩⟩
  rintro ⟨q,k,h⟩
  exact J.unique k pair ▸ h

include Z in
theorem gh_kw_below_refl (Y x : M.Domain) : GhKWBelow Y x x := by
  obtain ⟨p,h⟩ := J.total Y x
  exact ⟨p,h,(ob_pair_components_l Z p (ob_parameter_l Z p) h).2⟩

include Z in
theorem gh_kw_below_trans {Y x y r : M.Domain}
    (yx : GhKWBelow Y x y) (ry : GhKWBelow Y y r) : GhKWBelow Y x r := by
  obtain ⟨p,px,oy⟩ := yx
  obtain ⟨q,qy,ox⟩ := ry
  exact ⟨p,px,ob_trans_l Z (ob_pair_l Z p
    (ob_pair_components_l Z p (ob_parameter_l Z p) px).1 oy qy) ox⟩

include Z in
theorem gh_kw_real_hod {p w r : M.Domain} (hw : M.IsOmega w) (rr : Fn0_d w w r) :
    Hb_d p r ↔ Ob_d p r := by
  refine ⟨fun h => oa_bracket_l.mp (ha_oa_l h),fun h => ha_of_members_l Z (oa_bracket_l.mpr h) ?_⟩
  intro z zr
  obtain ⟨i,_,v,_,kp⟩ := rr.1 z zr
  have iv : Rd_entry_d i v r := ⟨z,kp,zr⟩
  exact ha_kpair_l Z (ha_ordinal_l Z false p ((hw.isOrdinal K).mem (rr.bound_l iv).1))
    (ha_ordinal_l Z false p ((hw.isOrdinal K).mem (rr.bound_l iv).2)) kp

include Z in
theorem gh_kw_hod_mono {p q : M.Domain} (hq : Ob_d p q) (v : M.Domain)
    (hv : Hb_d q v) : Hb_d p v := by
  obtain ⟨T,t,vt,h⟩ := hv
  exact ⟨T,t,vt,fun a ha => oa_bracket_l.mpr (ob_trans_l Z hq (oa_bracket_l.mp (h a ha)))⟩

set_predicate GhKWTrace / ghKWTrace_m (Y R x X) in M using Z.1 :=
  ⟪∀ r, r ∈ X ↔ r ∈ R ∧ GhKWBelow(Y,x,r)⟫

set_predicate GhKWClass / ghKWClass_m (Y R x d) in M using Z.1 :=
  ⟪∀ r, r ∈ d ↔ r ∈ R ∧ GhKWBelow(Y,x,r) ∧ GhKWBelow(Y,r,x)⟫

set_predicate GhKWDegrees / ghKWDegrees_m (Y R D) in M using Z.1 :=
  ⟪∀ d, d ∈ D ↔ ∃ x ∈ R, GhKWClass(Y,R,x,d)⟫

include Z in
theorem gh_kw_trace_exists (Y R x : M.Domain) : ∃ X, GhKWTrace Y R x X := by
  obtainₛ X,h := ⟪r ∈ R | GhKWBelow(Y,x,r)⟫
  exact ⟨X,h⟩

include Z in
theorem gh_kw_class_exists (Y R x : M.Domain) : ∃ d, GhKWClass Y R x d := by
  obtainₛ d,h := ⟪r ∈ R | GhKWBelow(Y,x,r) ∧ GhKWBelow(Y,r,x)⟫
  exact ⟨d,h⟩

include Z in
theorem gh_kw_degrees_exists (Y R : M.Domain) : ∃ D, GhKWDegrees Y R D := by
  obtainₛ P,pow := ⟪𝒫(R)⟫
  obtainₛ D,h := ⟪d ∈ P | ∃ x ∈ R, GhKWClass(Y,R,x,d)⟫
  refine ⟨D,fun d => (h d).trans ⟨And.right,?_⟩⟩
  rintro ⟨x,xr,deg⟩
  exact ⟨(pow d).mpr (fun r hr => ((deg r).mp hr).1),x,xr,deg⟩

include Z in
theorem gh_kw_class_same {Y R x y d e : M.Domain} (_xr : M.mem x R) (yr : M.mem y R)
    (a : GhKWClass Y R x d) (b : GhKWClass Y R y e) :
    d = e ↔ GhKWBelow Y x y ∧ GhKWBelow Y y x := by
  constructor
  · rintro rfl
    exact ((a y).mp ((b y).mpr ⟨yr,gh_kw_below_refl Z _ _,gh_kw_below_refl Z _ _⟩)).2
  · rintro ⟨xy,yx⟩
    exact Z.1.eq_of_same_members d e fun r => (a r).trans
      ((and_congr_right fun _ => ⟨fun ⟨rx,xr'⟩ =>
        ⟨gh_kw_below_trans Z yx rx,gh_kw_below_trans Z xr' xy⟩,fun ⟨ry,yr'⟩ =>
        ⟨gh_kw_below_trans Z xy ry,gh_kw_below_trans Z yr' yx⟩⟩).trans (b r).symm)

include Z in
theorem gh_kw_class_is_hod_equality {Y R x y d e w p q : M.Domain}
    (real : Baire_d J w R) (xr : M.mem x R) (yr : M.mem y R)
    (a : GhKWClass Y R x d) (b : GhKWClass Y R y e)
    (px : KPair_d M p Y x) (qy : KPair_d M q Y y) :
    d = e ↔ ∀ v, Hb_d p v ↔ Hb_d q v := by
  have hy := gh_kw_real_hod Z (p:=q) real.1 (fn0_of_function_l K ((real.2 y).mp yr))
  have hx := gh_kw_real_hod Z (p:=p) real.1 (fn0_of_function_l K ((real.2 x).mp xr))
  have hy' := gh_kw_real_hod Z (p:=p) real.1 (fn0_of_function_l K ((real.2 y).mp yr))
  have hx' := gh_kw_real_hod Z (p:=q) real.1 (fn0_of_function_l K ((real.2 x).mp xr))
  rw [gh_kw_class_same Z xr yr a b,gh_kw_below_at Z px,gh_kw_below_at Z qy]
  have pp := ob_pair_components_l Z _ (ob_parameter_l Z p) px
  have qq := ob_pair_components_l Z _ (ob_parameter_l Z q) qy
  exact ⟨fun ⟨py,qx⟩ v =>
    ⟨gh_kw_hod_mono Z (ob_pair_l Z _ qq.1 qx px) v,
      gh_kw_hod_mono Z (ob_pair_l Z _ pp.1 py qy) v⟩,
    fun h => ⟨hy'.mp ((h y).mpr (hy.mpr qq.2)),hx'.mp ((h x).mp (hx.mpr pp.2))⟩⟩

#print axioms gh_kw_class_is_hod_equality
#print axioms gh_kw_degrees_exists
end UltimateL.Intro.RankMarker
