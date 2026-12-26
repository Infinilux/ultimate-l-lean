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

theorem params_inside {S e R x f g p : M.Domain} (seed : Seed (M:=M) e R S)
    (xr : M.mem x R) (fr : M.mem f R) (gr : M.mem g R) (pr : M.mem p R) :
    ∀ i, M.mem ((env e R x f g p S).bound i) S := by
  obtain ⟨a,pa,tc⟩ := seed
  have es := tc.1 a tc.2.1 e ((pa e).mpr (.inl rfl))
  have rs := tc.1 a tc.2.1 R ((pa R).mpr (.inr rfl))
  exact Fin.cases es (Fin.cases rs
    (Fin.cases (tc.1 R rs x xr) (Fin.cases (tc.1 R rs f fr)
      (Fin.cases (tc.1 R rs g gr) (Fin.cases (tc.1 R rs p pr) (fun i=>i.elim0))))))

def CarrierChoice (ψ : Rt_form_m 3) (S T e R x f g p z : M.Domain) (sign : Bool) : Prop :=
  MinimalGood ψ S T (env e R x f g p S) ∧
  ∃ (ne : Nonempty {u // M.mem u T}) (ρ : Env (rt_model_l T ne) 6)
    (zz : (rt_model_l T ne).Domain),
    (∀ i,(ρ.bound i).val=(env e R x f g p S).bound i) ∧ zz.val=z ∧
    Formula.satisfies ρ (good ψ) ∧ Formula.satisfies (append ρ zz) (signed ψ sign)

set_option maxHeartbeats 1200000 in
include Z in
theorem actual_extra_choice {w R e S T x f g p z : M.Domain}
    (real : Baire_d J w R) (empty : ∀ a, ¬M.mem a e) (seed : Seed (M:=M) e R S)
    (tr : M.TransitiveSet T) (all : M.MemberSubset R T)
    (xr : M.mem x R) (fr : M.mem f R) (gr : M.mem g R) (pr : M.mem p R)
    (ψ : Rt_form_m 3) (sign : Bool) (yes : ActualExtra T x f g p z ψ sign) :
    CarrierChoice ψ S T e R x f g p z sign := by
  obtain ⟨ne,η,he,lit⟩ := yes
  let N := rt_model_l T ne
  let s := η.bound 0
  let ρ := midEnv η
  obtain ⟨se,early,goodHere,signHere⟩ := (extra_split (rt_model_ext_l Z.1 tr ne) η ψ sign).mp he
  obtain ⟨rr,ae,se',ready⟩ := (empty_seed_iff Z real tr all ne s (η.bound 1) (η.bound 2)).mp se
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

#print axioms actual_extra_choice
end EmptyBasis
end UltimateL.Intro.RankMarker
