import UltimateL_WoodinGHWoodinNamePairTruth
import UltimateL_WoodinGHWoodinMarkedTruth

/-! The pointed first-order sentence is evaluated in the genuine first
name extension. The joint point filter and the check image are its
canonical marked context; neither is passed to the forcing test as an
external predicate parameter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax BooleanZF
open UltimateL.Sealing WoodinProduct.Hod
variable {M H : Structure.{0}} (Z : M.Models ZF) (V : H.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000

theorem gh_name_pair_marked (e : FullMap H M) (ords : ∀ a, M.IsOrdinal a → ∃ b, e.map b=a)
    {w S B O z L C f g D τ : H.Domain} (hw : H.IsOmega w) (support : Supp_d H B D) (td : H.mem τ D)
    (idx : Kc_index_d J (e.map w) (e.map f) (e.map g)) {x y t G F c : M.Domain}
    (fx : Fn0_d (e.map w) (e.map w) x) (fy : Fn0_d (e.map w) (e.map w) y)
    (pair : GhCodePair (e.map w) (e.map f) (e.map g) x y t)
    (ord : Cond_order_d H B O z) (sub : M.MemberSubset F (e.map B))
    (gen : Generic_d H B O z (fun q => M.mem (e.map q) F))
    (dec : GhPrefixDecode (e.map S) (e.map C) F t)
    (point : GhWideFilter Z (e.map w) (e.map S) (e.map B) (e.map L) x G)
    (actual : Nv_value_d G (e.map D) (e.map τ) c) :
    MarkedTruth V B O z (fun q => M.mem (e.map q) F) ghWoodinNamePointFormula
      (fun i => [w,S,B,L,C,f,g,D,τ].get i) ↔ GhWideCodeRead Z (e.map w) (e.map S) c y := by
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
  let v : Fin 9 → H.Domain := fun i => [w,S,B,L,C,f,g,D,τ].get i
  let η : Env E 10 := ⟨Fin.cases Y (fun i => j.map (v i)),fun _ => j.map B⟩
  have atEnv : MarkedTruth V B O z P ghWoodinNamePointFormula v ↔ Formula.satisfies η ghWoodinNamePointFormula := by
    constructor
    · rintro ⟨u,Y',uv,seen,yes⟩
      have je : im=u := funext fun a => (gval_check_map_l ord V gen pg im checks a (u a)).mp (uv a)
      subst u
      obtain rfl : Y'=Y := W.1.eq_of_same_members Y' Y (fun b => (seen b).trans (marked b).symm)
      exact yes
    · exact fun yes => ⟨j.map,Y,old,marked,yes⟩
  apply atEnv.trans
  apply (gh_woodin_name_point_read W η).trans
  have onto a (oa : M.IsOrdinal a) : ∃ b, k.map b=a := by
    obtain ⟨b,rfl⟩ := ords a oa
    exact ⟨j.map b,agree b⟩
  have hw' := image_omega_kp_l j.map j.inj j.full V (ZF.modelsKP W) hw
  have so := (image_supp_l (ZF.modelsKP V) W.1 j.map j.inj j.full).mp support
  have val := @gh_name_pair_truth M E Z W k onto Y (j.map w) (j.map S) (j.map B) (j.map L) (j.map C)
    (j.map f) (j.map g) (j.map D) (j.map τ) hw' so (j.mem.mpr td)
  simp only [agree,kY] at val
  exact val idx fx fy pair dec point actual

#print axioms gh_name_pair_marked
end UltimateL.Intro.RankMarker
