import UltimateL_WoodinIssue30FactorValue
/-!
# The queried real is the actual interpretation of the original name

One inclusion uses every literal edge of the name and the seed at
the accepting condition. Totality on the common internal ω gives
equality, including for nonstandard naturals.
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

theorem total_eq_of_sub (k : M.Models KP) {w x y : M.Domain}
    (fx : Fn0_d (M:=M) w w x) (fy : Fn0_d (M:=M) w w y) (sub : M.MemberSubset x y) :
    x = y := by
  have f := fn0_function_l k fx
  have g := fn0_function_l k fy
  apply k.1.eq_of_same_members
  intro p
  refine ⟨sub p,fun h => ?_⟩
  obtain ⟨a,b,pair,edge⟩ := g.1.1.mem_iff_pairMember.mp h
  obtain ⟨c,_,ac⟩ := f.2.2 _ (g.input_mem_of_pairMember edge)
  have lift : M.PairMember (kp_pair_l k) a c y := by
    obtain ⟨t,code,tx⟩ := ac
    exact ⟨t,code,sub _ tx⟩
  obtain rfl := g.1.2 _ _ _ edge lift
  exact f.1.1.mem_iff_pairMember.mpr ⟨a,b,pair,ac⟩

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

theorem pair_fixed (nw : F.W.IsOmega F.n)
    (sq : F.W.IsCartesianProduct (kp_pair_l kW) B F.n F.n)
    {t : F.W.Domain} (ht : F.W.mem t B) : F.u.map t = F.v.map (F.j t) := by
  obtain ⟨a,ha,b,hb,pair⟩ := (sq t).mp ht
  have common := issue30_common_naturals zW zK zN F.u F.v F.elem nw F.fn
    (fun i _ => F.graph i)
  let ρ : Env F.W 3 := ⟨fun i => [t,a,b].get i,fun _ => t⟩
  have step : KPair_d F.K (F.j t) (F.j a) (F.j b) := by
    apply (kpair_sat_l F.K zK.1 (image_env_l F.j ρ) .newest (.bound 1) (.bound 2)).mp
    apply (F.elem _ (kpair_m_freeClosed _ _ _ rfl rfl rfl) ρ).mp
    exact (kpair_sat_l F.W zW.1 ρ .newest (.bound 1) (.bound 2)).mpr pair
  have copy := image_kpair_l F.v.map F.v.full step
  rw [← common a ha,← common b hb] at copy
  exact kpair_unique_l F.N zN.1 (image_kpair_l F.u.map F.u.full pair) copy

set_option maxHeartbeats 1700000 in
theorem same_name_real (m : FullMap R F.N)
    (over : ∀ z, m.map (v.j.map z) = F.u.map z)
    (gd : g D) (sq : F.W.IsCartesianProduct (kp_pair_l kW) B F.n F.n)
    (name : Issue30Name F.cw Q D B X' f ν)
    {x : R.Domain} {z : F.K.Domain}
    (rx : Fn0_d (M:=R) (v.j.map F.n) (v.j.map F.n) x)
    (rz : Fn0_d (M:=F.K) (F.j F.n) (F.j F.n) z)
    (val : Qval_d F.W Q v.order Q g ν x)
    (accept : ∀ p t, g p → Ft_le_d (M:=F.W) p D →
      Issue30Accept F.cw X' f p t → F.K.mem (F.j t) z) :
    m.map x = F.v.map z := by
  have checks {t s} (ct : Check_d F.W D t s) : Qval_d F.W Q v.order Q g s (v.j.map t) := by
    obtain ⟨i,ci,_,_⟩ := check_map_l v.po zW v.generic gd
    have eq := (gval_check_map_l v.po zW v.generic gd i ci t _).mp (v.ground t)
    exact eq ▸ ci t s ct
  have both : m.map (v.j.map F.n) = F.v.map (F.j F.n) :=
    (over F.n).trans (issue30_common_omega zW zK zN F.u F.v F.elem v.omega)
  have fx := fn0_of_function_l kN (image_function_l m.map m.inj m.full
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l v.zfc)) rx))
  have fz := fn0_of_function_l kN (image_function_l F.v.map F.v.inj F.v.full
      (fn0_function_l kK rz))
  rw [both] at fx
  apply total_eq_of_sub kN fx fz
  intro u hu
  obtain ⟨r,hr,rfl⟩ := (m.full x u).mp hu
  obtain ⟨s,p,edge,gp,vr⟩ := (qval_mem_l v.po zW v.generic val).mp hr
  obtain ⟨_,le,t,ht,ct,acc⟩ := (name.2 s p).mp edge
  obtain rfl := qval_unique_l vr (checks ct)
  rw [over,F.pair_fixed v.omega sq ht]
  exact F.v.mem.mpr (accept p t gp le acc)

end TwinGround
#print axioms total_eq_of_sub
#print axioms TwinGround.pair_fixed
#print axioms TwinGround.same_name_real
end UltimateL.Intro.WeakCollapse.Steel66
