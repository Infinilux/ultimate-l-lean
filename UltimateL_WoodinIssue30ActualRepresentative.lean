import UltimateL_WoodinIssue30NamePoint
/-!
# The concrete Łoś comparison for one arbitrary represented real

The tower quotient is used only for the fact that the real name has
a real value. The truth of the queried formula on that very point is
obtained inside the other factor, not postulated of the tower.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} {C : M.Models ZFC} {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

open Ultra SmallStep
variable {N K : Structure.{0}} {e : FullMap M N} {j : M.Domain → K.Domain}
  {H G : N.Domain} {δ Q T γ P A R α : M.Domain}

namespace TwinGround
variable (F : TwinGround M w Λ pack)
local_alias "zN" => ZFC.models_zf_l F.cn
local_alias "zW" => ZFC.models_zf_l F.cw
local_alias "zK" => ZFC.models_zf_l F.ck
local_alias "kN" => ZF.modelsKP zN
local_alias "kW" => ZF.modelsKP zW
local_alias "kK" => ZF.modelsKP zK
variable {δ Q V' B D X' f ν : F.W.Domain} {L : F.N.Domain}
  (v : TowerView F.cw F.n δ V' Q (StageCut F.u L Q))
local_alias "g" => StageCut F.u L Q
local_alias "R" => v.ext


variable {b' t : F.W.Domain}
  (s : Ladder kW F.u F.j F.n F.l b' t F.H L)
  (wd : Woodin_d (kp_pair_l kW) δ)
  {A' : F.W.Domain} {n : Nat} {φ : UnarySchema n} {a : Env F.W n}

include wd in
set_option maxHeartbeats 1900000 in
theorem representative_real
    (gd : g D) (sq : F.W.IsCartesianProduct (kp_pair_l kW) B F.n F.n)
    (name : Issue30Name F.cw Q D B X' f ν)
    (un : F.W.IsUnionOf X' D) (fn : F.W.IsSetFunctionFromTo (kp_pair_l kW) f D A')
    (ex : Issue30Exact φ a F.n A') :
    ∃ x : R.Domain, Fn0_d (M:=R) (v.j.map F.n) (v.j.map F.n) x ∧
      Qval_d F.W Q v.order Q g ν x := by
  obtain ⟨π,_,_,cp,_⟩ := ct_reals_l F.cw v.omega wd v.rank v.carrier v.read v.generic
    v.j.map v.j.inj v.j.full v.ground
  let r : Ft_rep_m (kp_pair_l kW) g := ⟨D,X',un,f,fn.1,fn.2.1,gd⟩
  obtain ⟨A'',ai,mem⟩ := ft_representative_member_l zW v.read v.generic r fn
  let U := ft_structure_l zW v.read v.generic
  obtain ⟨c,iv⟩ := Classical.axiomOfChoice
    (fun j => ft_image_total_l zW v.read v.generic (a.bound j))
  let η : Env U n := ⟨c,fun _ => A''⟩
  have real := ((issue30_image_exact F.cw v.omega wd v.rank v.carrier v.read v.generic
    v.j.map v.ground π cp ex ai (η:=η) iv (ft_class_l zW v.read v.generic r)).mp mem).1
  exact ⟨_,real,issue30_real_evaluation F.cw v.omega wd v.rank v.carrier v.read v.generic
    v.j.map v.ground π cp r sq name real⟩

include wd s in
set_option maxHeartbeats 2100000 in
theorem actual_representative
    (gd : g D) (sq : F.W.IsCartesianProduct (kp_pair_l kW) B F.n F.n)
    (name : Issue30Name F.cw Q D B X' f ν)
    (un : F.W.IsUnionOf X' D) (fn : F.W.IsSetFunctionFromTo (kp_pair_l kW) f D A')
    (ex : Issue30Exact φ a F.n A') :
    ∃ (m : FullMap R F.N) (x : R.Domain) (z : F.K.Domain),
      (∀ a, m.map (v.j.map a) = F.u.map a) ∧ Qval_d F.W Q v.order Q g ν x ∧
      Fn0_d (M:=R) (v.j.map F.n) (v.j.map F.n) x ∧
      F.K.mem z F.Q ∧ m.map x = F.v.map z ∧ φ.denote (image_env_l F.j a) z := by
  obtain ⟨m,over⟩ := v.realize zN F.u F.range (stage_realized zN F.u L Q)
  obtain ⟨x,rx,vx⟩ := F.representative_real v wd gd sq name un fn ex
  obtain ⟨z,rz,hz,accept⟩ := seed_value F.cw F.ck F.elem
    (g:=StageCut F.u L Q) (fun p h => s.seed p h.1) un fn gd ex
  exact ⟨m,x,z,over,vx,rx,(F.actual.2 z).mpr (fn0_function_l kK rz),
    F.same_name_real v m over gd sq name rx rz vx accept,hz⟩

end TwinGround
#print axioms TwinGround.representative_real
#print axioms TwinGround.actual_representative
end UltimateL.Intro.WeakCollapse.Steel66
