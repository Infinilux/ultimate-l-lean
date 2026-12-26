import ColumnSolovayChoiceRead
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem carrier_sign {S T U e R x f g p z E : M.Domain} (ψ : Rt_form_m 3) (sign : Bool)
    (minimal : MinimalGood ψ S U (env e R x f g p S))
    (ne : Nonempty {u // M.mem u U}) (ρ : Env (rt_model_l U ne) 6)
    (params : ∀ i,(ρ.bound i).val=(env e R x f g p S).bound i)
    (selected : ∀ zz : (rt_model_l U ne).Domain, ∀ s : Bool,
      Formula.satisfies (append ρ zz) (signed ψ s) ↔
      (if s then M.mem zz.val E else ¬M.mem zz.val E))
    (test : CarrierChoice ψ S T e R x f g p z sign) :
    if sign then M.mem z E else ¬ M.mem z E := by
  obtain ⟨mt,nt,η,zz,vr,zval,_,sg⟩ := test
  obtain rfl := minimalGood_unique Z ψ _ mt minimal
  have eq (i : Fin 6) : η.bound i = ρ.bound i := Subtype.ext ((vr i).trans (params i).symm)
  have eql : (append η zz).bound = (append ρ zz).bound :=
    funext (Fin.lastCases rfl (fun i=>by simpa only [append,Fin.lastCases_castSucc] using eq i))
  have h := (Formula.closed_env_l _ (signed_closed ψ sign) eql).mp sg
  exact zval ▸ (selected zz sign).mp h

#print axioms carrier_sign
end EmptyBasis
end UltimateL.Intro.RankMarker
