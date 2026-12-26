import UltimateL_WoodinGHKWArithmetic

/-! Under AD every family of genuine Y-HOD degrees is constant on
a genuine Y-HOD cone. The pullback to arithmetic hulls is well-defined;
lifting its base uses a degree-preserving join, not the invalid assertion
that every real in HOD(Y,x) is arithmetical in x. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2400000

set_predicate GhKWBase / ghKWBase_m (Y R c A) in M using Z.1 :=
  ⟪∀ x ∈ R, GhKWBelow(Y,x,c) → ∀ d, GhKWClass(Y,R,x,d) → d ∈ A⟫

set_predicate GhKWMartin / ghKWMartin_m (Y R D U) in M using Z.1 :=
  ⟪∀ A, A ∈ U ↔ A ⊆ D ∧ ∃ c ∈ R, GhKWBase(Y,R,c,A)⟫

include Z in
theorem gh_kw_cone_exists (Y R D : M.Domain) : ∃ U, GhKWMartin Y R D U := by
  obtainₛ U,h := ⟪A ∈ 𝒫(D) | ∃ c ∈ R, GhKWBase(Y,R,c,A)⟫
  exact ⟨U,h⟩

theorem gh_kw_from_hull {Y a c w R N P o T : M.Domain}
    (real : Baire_d J w R) (zero : ∀ v, ¬ M.mem v o) (ow : M.mem o w)
    (no : Od_d N) (po : Od_d P) (h : GhGenerates Z w R N P o a T)
    (ct : M.mem c T) : GhKWBelow Y a c := by
  obtain ⟨X,tr⟩ := gh_kw_trace_exists Z Y R a
  obtain ⟨p,px⟩ := J.total Y a
  exact ((tr c).mp (gh_kw_arithmetic_in_trace Z real zero ow no po px tr h c ct)).2

theorem gh_kw_dichotomy {w R : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (Y A : M.Domain) :
    ∃ c, M.mem c R ∧ ∃ b : Prop, ∀ x, M.mem x R → GhKWBelow Y x c →
      ∀ d, GhKWClass Y R x d → (M.mem d A ↔ b) := by
  obtain ⟨N,np,no⟩ := gh_pairing_od Z real
  obtain ⟨P,resp,po⟩ := gh_od_responses Z real
  obtain ⟨o,zero,ow⟩ := real.1.1.1
  obtainₛ V,pow := ⟪𝒫(R)⟫
  obtainₛ U,raw := ⟪T ∈ V | ∃ x ∈ R, GhGenerates(w,R,N,P,o,x,T) ∧
    ∃ d, GhKWClass(Y,R,x,d) ∧ d ∈ A⟫
  have read {z T d} (h : GhGenerates Z w R N P o z T) (label : GhKWClass Y R z d) :
      M.mem T U ↔ M.mem d A := by
    have zr := h.2.1.1 z h.1
    constructor
    · intro tu
      obtain ⟨_,x,xr,hx,e,he,ea⟩ := (raw T).mp tu
      have de := (gh_kw_class_same Z zr xr label he).mpr
        ⟨gh_kw_from_hull Z real zero ow no po h hx.1,gh_kw_from_hull Z real zero ow no po hx h.1⟩
      exact de.symm ▸ ea
    · intro da
      exact (raw T).mpr ⟨(pow T).mpr h.2.1.1,z,zr,h,d,label,da⟩
  obtain ⟨c,cr,b,verdict⟩ := gh_hull_dichotomy Z real ow resp ad N U
  refine ⟨c,cr,b,fun a ar low d lab => ?_⟩
  obtain ⟨p,px⟩ := J.total Y a
  obtain ⟨z,zr,az,both⟩ := gh_kw_join_below (P:=P) Z real np no ow zero ar cr px low
  obtain ⟨T,h⟩ := gh_hull_exists Z (ω:=w) N P o zr
  obtain ⟨e,he⟩ := gh_kw_class_exists Z Y R z
  obtain ⟨at',ct⟩ := both T h
  have de := (gh_kw_class_same Z ar zr lab he).mpr
    ⟨az,gh_kw_from_hull Z real zero ow no po h at'⟩
  exact de.symm ▸ (read h he).symm.trans (verdict z T h ct)

#print axioms gh_kw_dichotomy
#print axioms gh_kw_cone_exists
end UltimateL.Intro.RankMarker
