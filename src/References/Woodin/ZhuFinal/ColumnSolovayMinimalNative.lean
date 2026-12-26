import ColumnSolovayExtraSplit
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem local_congr (ψ : Rt_form_m 3) (S T : M.Domain) (ρ ν : Env M 6)
    (eq : ∀ i,ρ.bound i=ν.bound i) : Local ψ S T ρ ↔ Local ψ S T ν :=
  Formula.closed_env_l _ (localGood_closed ψ) (funext (Fin.cases rfl (Fin.cases rfl eq)))

theorem minimum_congr (ψ : Rt_form_m 3) (S T : M.Domain) (ρ ν : Env M 6)
    (eq : ∀ i,ρ.bound i=ν.bound i) : MinimalGood ψ S T ρ ↔ MinimalGood ψ S T ν := by
  unfold MinimalGood
  exact exists_congr fun a => and_congr Iff.rfl
    (and_congr (local_congr ψ S T ρ ν eq)
      (forall_congr' fun b => forall_congr' fun _ => forall_congr' fun U =>
        imp_congr Iff.rfl (not_congr (local_congr ψ S U ρ ν eq))))

include Z in
theorem native_good {T : M.Domain} (tr : M.TransitiveSet T)
    (ne : Nonempty {u // M.mem u T}) (s : (rt_model_l T ne).Domain)
    (ψ : Rt_form_m 3) (ρ : Env (rt_model_l T ne) 6)
    (ready : GhReady_d s) (inside : ∀ i, M.mem (ρ.bound i).val s.val)
    (goodHere : Formula.satisfies ρ (good ψ)) :
    Local ψ s.val T (image_env_l (fun x : (rt_model_l T ne).Domain=>x.val) ρ) := by
  let ρ0 : Env M 6 := image_env_l Subtype.val ρ
  refine (local_read Z ψ ρ0 tr inside).mpr ⟨s.property,ready,?_⟩
  exact (Formula.closed_env_l _ (good_closed ψ)
    (funext (fun i=>Subtype.ext rfl))).mp goodHere

include Z in
theorem native_minimal {T : M.Domain} (tr : M.TransitiveSet T)
    (ne : Nonempty {u // M.mem u T}) (s : (rt_model_l T ne).Domain)
    (ψ : Rt_form_m 3) (ρ : Env (rt_model_l T ne) 6)
    (ready : GhReady_d s) (inside : ∀ i, M.mem (ρ.bound i).val s.val)
    (goodHere : Formula.satisfies ρ (good ψ))
    (early : Formula.satisfies (levelEnv s ρ) (noEarlier ψ)) :
    MinimalGood ψ s.val T (image_env_l (fun x : (rt_model_l T ne).Domain=>x.val) ρ) := by
  obtain ⟨a,_,lev,ht,_⟩ := gh_ready_limit Z tr s.property ready
  exact ⟨a,lev,native_good Z tr ne s ψ ρ ready inside goodHere,
    (noEarlier_read Z tr ne s ready ht ψ ρ).mp early⟩

#print axioms native_minimal
end EmptyBasis
end UltimateL.Intro.RankMarker
