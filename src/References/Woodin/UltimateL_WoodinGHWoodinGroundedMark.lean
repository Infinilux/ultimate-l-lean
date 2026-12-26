import UltimateL_WoodinGHWoodinMarkedTruth
import UltimateL_WoodinGHLarsonFibreAtomic

/-! A single concrete realization of the pointed name extension and its
canonical generic/check assignment, simultaneously for all formulas. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal
open UltimateL.Sealing WoodinProduct.Hod
variable {M H : Structure.{0}} (Z : M.Models ZF) (V : H.Models ZF)
set_option maxHeartbeats 2700000

include Z in
theorem gh_grounded_marked_env (e : FullMap H M) {B O z : H.Domain} {F : M.Domain}
    (ord : Cond_order_d H B O z) (sub : M.MemberSubset F (e.map B))
    (gen : Generic_d H B O z (fun q => M.mem (e.map q) F)) :
    let P := fun q => M.mem (e.map q) F
    let E := extension_l H V B O z P
    ∃ (j : FullMap H E) (k : FullMap E M) (Y : E.Domain), k.map Y=F ∧ (∀ a, k.map (j.map a)=e.map a) ∧
      ∀ {n : Nat} (φ : Formula 1 (n+1)) (v : Fin n → H.Domain), MarkedTruth V B O z P φ v ↔
        Formula.satisfies ⟨Fin.cases Y (fun i => j.map (v i)),fun _ => j.map B⟩ φ := by
  let P := fun q => M.mem (e.map q) F
  let E := extension_l H V B O z P
  let W := preserves_zf_l ord V gen
  obtain ⟨k,Y,kY,fix,_⟩ := gh_larson_fibre_extension_grounded Z V e ord sub gen
  obtain ⟨p,pg⟩ := gen.inhabited
  obtain ⟨im,checks,full,inj⟩ := check_map_l ord V gen pg
  let j : FullMap H E := ⟨im,inj,full⟩
  have old a : Gval_d H B O z P a (j.map a) := (gval_check_map_l ord V gen pg im checks a (im a)).mpr rfl
  have agree a := fix a (j.map a) (old a)
  have marked (b : E.Domain) : E.mem b Y ↔ ∃ a, P a ∧ j.map a=b := by
    constructor
    · intro by'
      have kF : M.mem (k.map b) F := (congrArg (fun a => M.mem (k.map b) a) kY).mp (k.mem.mpr by')
      obtain ⟨a,_,eq⟩ := (e.full B (k.map b)).mp (sub _ kF)
      exact ⟨a,(show M.mem (e.map a) F by rw [eq]; exact kF),k.inj ((agree a).trans eq)⟩
    · rintro ⟨a,af,rfl⟩
      apply k.mem.mp
      rw [agree,kY]
      exact af
  refine ⟨j,k,Y,kY,agree,?_⟩
  intro n φ v
  constructor
  · rintro ⟨u,Y',uv,seen,yes⟩
    have je : im=u := funext fun a => (gval_check_map_l ord V gen pg im checks a (u a)).mp (uv a)
    subst u
    obtain rfl : Y'=Y := W.1.eq_of_same_members Y' Y (fun b => (seen b).trans (marked b).symm)
    exact yes
  · exact fun yes => ⟨j.map,Y,old,marked,yes⟩

#print axioms gh_grounded_marked_env
end UltimateL.Intro.RankMarker
