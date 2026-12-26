import ColumnSolovayChoiceRead
import ColumnSolovayOldSeedAnchor
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The anchored literal real-set slot is required, not a claim that
the new universe has the old Baire space. -/
def AnchoredExtra (R T x f g p z : M.Domain) (ψ : Rt_form_m 3) (sign : Bool) : Prop :=
  ∃ (ne : Nonempty {u // M.mem u T}) (η : Env (rt_model_l T ne) 8),
    Formula.satisfies η (extra ψ sign) ∧ (η.bound 2).val=R ∧
    ∀ i : Fin 5, (η.bound (litName i)).val = [x,f,g,p,z].get i

set_option maxHeartbeats 1200000 in
include Z in
theorem anchored_extra_choice {R e S T x f g p z : M.Domain}
    (empty : ∀ a, ¬M.mem a e) (seed : Seed (M:=M) e R S)
    (tr : M.TransitiveSet T)
    (xr : M.mem x R) (fr : M.mem f R) (gr : M.mem g R) (pr : M.mem p R)
    (ψ : Rt_form_m 3) (sign : Bool) (yes : AnchoredExtra R T x f g p z ψ sign) :
    CarrierChoice ψ S T e R x f g p z sign := by
  obtain ⟨ne,η,he,rr,lit⟩ := yes
  let N := rt_model_l T ne
  let s := η.bound 0
  let ρ := midEnv η
  obtain ⟨se,early,goodHere,signHere⟩ := (extra_split (rt_model_ext_l Z.1 tr ne) η ψ sign).mp he
  obtain ⟨ae,seed0,ready⟩ := empty_seed_anchor tr ne s (η.bound 1) (η.bound 2) se
  have se' : Seed (M:=M) (η.bound 1).val R s.val := rr ▸ seed0
  have ee : (η.bound 1).val=e := Z.1.eq_of_same_members _ _ fun a =>
    ⟨fun h => (ae a h).elim,fun h => (empty a h).elim⟩
  have ss : s.val=S := (show Seed (M:=M) e R s.val from ee ▸ se').unique Z seed
  have eq : ∀ i,(ρ.bound i).val=(env e R x f g p S).bound i :=
    Fin.cases ee (Fin.cases rr (Fin.cases (lit 0) (Fin.cases (lit 1)
      (Fin.cases (lit 2) (Fin.cases (lit 3) (fun i=>i.elim0))))))
  have vr : ∀ i, M.mem (ρ.bound i).val s.val := fun i =>
    (eq i).symm ▸ ss.symm ▸ params_inside seed xr fr gr pr i
  have mm := native_minimal Z tr ne s ψ ρ ready vr goodHere early
  have norm := (minimum_congr ψ s.val T (image_env_l (fun y : N.Domain=>y.val) ρ) (env e R x f g p S) eq).mp mm
  exact ⟨ss ▸ norm,ne,ρ,η.bound 7,eq,lit 4,goodHere,signHere⟩

#print axioms anchored_extra_choice
end EmptyBasis
end UltimateL.Intro.RankMarker
