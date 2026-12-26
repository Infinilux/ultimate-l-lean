import ColumnVpPrikryOutside
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem check_is_ob {O b a t : M.Domain} (ob : Ob_d O b) (oa : Ob_d O a) (ck : Check_d M b a t) : Ob_d O t := by
  let φ : UnarySchema 2 := ⟨closedₛ check_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i=>[b,a].get i,fun _=>O⟩
  apply ob_closed_l Z O φ ρ (Fin.cases ob (Fin.cases oa (fun i=>i.elim0)))
  intro s
  have read : φ.denote ρ s↔Check_d M b a s := by
    simp only [φ,schema_eval,check_sat_l M Z.1]
    rfl
  exact read.trans ⟨fun h=>check_unique_l M Z.1 (check_ind_l M Z) b a s t h ck,fun eq=>eq.symm ▸ ck⟩

set_predicate PrikryGroundODCut / prikryGroundODCut_m (O α H) in M := ⟪∀ y,y∈H↔y⊆α ∧ ob_sat_l(O,y)⟫

include Z in
theorem prikry_ground_cut_exists {O α : M.Domain} (oa : M.IsOrdinal α) :
    ∃ H,Ob_d O H∧PrikryGroundODCut (M:=M) O α H := by
  obtainₛ H,hr := ⟪y∈𝒫(α) | ob_sat_l(O,y)⟫
  refine ⟨H,?_,hr⟩
  let φ : UnarySchema 2 := ⟨closedₛ prikryGroundODCut_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i=>[O,α].get i,fun _=>O⟩
  apply ob_closed_l Z O φ ρ (Fin.cases (ob_parameter_l Z O) (Fin.cases (ob_ordinal_l Z O oa) (fun i=>i.elim0)))
  intro S
  have read : φ.denote ρ S↔PrikryGroundODCut (M:=M) O α S := by
    simp only [φ,schema_eval,prikryGroundODCut_sat_l]
    rfl
  exact read.trans ⟨fun h=>Z.1.eq_of_same_members _ _ (fun y=>(h y).trans (hr y).symm),fun eq=>eq.symm ▸ hr⟩

#print axioms check_is_ob
#print axioms prikry_ground_cut_exists
end UltimateL.RouteCol
