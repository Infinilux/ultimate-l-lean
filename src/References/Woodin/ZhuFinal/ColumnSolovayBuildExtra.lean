import ColumnSolovayMinimalNative
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 900000 in
include Z in
theorem build_extra {w R e S T a x f g p z : M.Domain}
    (real : Baire_d J w R) (empty : ∀ u, ¬M.mem u e) (seed : Seed (M:=M) e R S)
    (tr : M.TransitiveSet T) (all : M.MemberSubset R T)
    (lev : Ja_d S a T) (st : M.mem S T) (ready : GhReadyAt (M:=M) S T st)
    (ψ : Rt_form_m 3) (sign : Bool)
    (ρ : Env (rt_model_l T ⟨⟨S,st⟩⟩) 6)
    (params : ∀ i,(ρ.bound i).val=(env e R x f g p S).bound i)
    (earlier : ∀ b, M.mem b a → ∀ V, Relative.Ja_value_d S b V → ¬Local ψ S V (env e R x f g p S))
    (goodHere : Formula.satisfies ρ (good ψ))
    (zr : M.mem z R)
    (signedHere : Formula.satisfies (append ρ ⟨z,all z zr⟩) (signed ψ sign)) :
    ActualExtra T x f g p z ψ sign := by
  let ne : Nonempty {u // M.mem u T} := ⟨⟨S,st⟩⟩
  let N := rt_model_l T ne
  let s : N.Domain := ⟨S,st⟩
  let zz : N.Domain := ⟨z,all z zr⟩
  have e0 : (ρ.bound 0).val=e := params 0
  have r0 : (ρ.bound 1).val=R := params 1
  have ht := (gh_native_jensen_ready_height Z lev tr st ready).2
  have no : Formula.satisfies (levelEnv s ρ) (noEarlier ψ) :=
    (noEarlier_read Z tr ne s ready ht ψ ρ).mpr fun b bb V jv pos =>
      earlier b bb V jv ((local_congr ψ S V (image_env_l (fun y : N.Domain=>y.val) ρ)
        (env e R x f g p S) params).mp pos)
  have es : GhEmptySeed_d s (ρ.bound 0) (ρ.bound 1) :=
    (empty_seed_iff Z real tr all ne s (ρ.bound 0) (ρ.bound 1)).mpr
      ⟨r0,fun u h=>empty u (e0 ▸ h),e0.symm ▸ seed,ready⟩
  refine ⟨ne,extraEnv s zz ρ,(extra_read (rt_model_ext_l Z.1 tr ne) ψ sign s zz ρ).mpr
    ⟨es,no,goodHere,signedHere⟩,?_⟩
  exact Fin.cases (params 2) (Fin.cases (params 3) (Fin.cases (params 4) (Fin.cases (params 5)
    (Fin.cases rfl (fun i=>i.elim0)))))
#print axioms build_extra
end EmptyBasis
end UltimateL.Intro.RankMarker
