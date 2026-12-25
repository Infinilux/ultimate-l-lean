import UltimateL_WoodinIssue30MarkedFault
/-!
# Contradiction to a concrete marked failure of either sign in W

There is one filter, containing the marked common strengthening q.
It therefore contains D, where the representative is defined, and p,
the condition forcing the wrong sign. No countability is assumed.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric SmallStep
namespace TwinGround
variable {C} (F : TwinGround M w Λ pack)
local_alias "zN" => ZFC.models_zf_l F.cn
local_alias "zW" => ZFC.models_zf_l F.cw
local_alias "zK" => ZFC.models_zf_l F.ck
local_alias "kN" => ZF.modelsKP zN
local_alias "kW" => ZF.modelsKP zW
local_alias "kK" => ZF.modelsKP zK
local_alias "G" => F.genericFilter
variable {A P R : F.W.Domain}
local_alias "E" => extension_l F.W zW P R P G
variable {X₀ B S : M.Domain} {H : M.Domain → Prop}
local_alias "T" => extension_l M Z B S B H
open Window
variable (ψ : Rt_form_m 4) (q : Packet F.W)


variable {δ Q V' a t : F.W.Domain} {L : F.N.Domain}
  (s : Ladder kW F.u F.j F.n F.l a t F.H L)
  (wd : StageWoodin kW δ) (dl : F.W.mem δ F.l)
  (nw : F.W.IsOmega F.n) (lim : F.W.IsLimitOrdinal F.l) (cof : Unbounded F.cw F.l)
  (high : Levy zW F.n F.l A P R) (gen : Generic_d F.W P R P G)
  (d : FullMap E F.N) (base : ∀ a x, Gval_d F.W P R P G a x → d.map x = F.u.map a)
  (i : F.W.Domain → E.Domain) (ci : ∀ a, Gval_d F.W P R P G a (i a))
  {U : E.Domain} (read : ReadsStar F.cw F.n F.l P R G U) (eqQ : d.map U = F.v.map F.Q)
  (l : List Request)
  (works : ∀ D : Diagram, Admits D l → Input ψ D → FiniteShell.Output ψ D)
  {b : Bool} (sat : Formula.satisfies ((q.map i).row (i F.n) U) (ask ψ l b))

include s wd dl nw lim cof high gen base ci read eqQ works sat in
set_option maxHeartbeats 3200000 in
theorem refute_marked {T₀ D ν Y : F.W.Domain} (φ : UnarySchema 5)
    (sign : φ = issue30VirtualReadSchema ψ ∨ φ = issue30Neg (issue30VirtualReadSchema ψ))
    (ex : Issue30Exact φ (args5 q) F.n Y)
    (rp : Issue30Rep F.cw F.n δ Y Q T₀ D ν)
    (fail : MarkedFault φ (args5 q) Q T₀ D ν a) : False := by
  obtain ⟨V,B',X',f,rank,car,ord,dq,un,fn,sq,name⟩ := rp
  obtain ⟨p,aq,pq,ad,ap,u,checks,forced⟩ := fail
  obtain ⟨v,eq⟩ := s.view (C:=F.cw) (T:=T₀) nw wd dl rank car ord aq
  change v.order = T₀ at eq
  subst T₀
  have hit : StageCut F.u L Q a := ⟨s.start,aq⟩
  have gd := v.generic.upward a D hit dq ad
  have gp := v.generic.upward a p hit pq ap
  obtain ⟨m,x,z,over,vx,rx,rz,same,yes⟩ :=
    F.actual_representative v s wd.1 gd sq name un fn ex
  have agree := F.ladder_read ψ q s v wd.1 dl nw lim cof high gen d base i ci read eqQ
    l works sat m over rx rz same
  have trueAt : φ.denote (image_env_l v.j.map (args5 q)) x := by
    rcases sign with rfl | rfl
    · exact agree.mpr yes
    · rw [issue30Neg_denote] at yes ⊢
      exact fun h => yes (agree.mp h)
  obtain ⟨j,jc,_,_⟩ := check_map_l v.po zW v.generic gd
  have ck (e : Fin 5) : Qval_d F.W Q v.order Q (StageCut F.u L Q) (u e)
      (v.j.map ((args5 q).bound e)) := by
    have eq := (gval_check_map_l v.po zW v.generic gd j jc _ _).mp
      (v.ground ((args5 q).bound e))
    exact eq ▸ jc _ _ (checks e)
  have no := (forcing_closed_truth_l zW v.po v.generic (.neg φ.code.erase) φ.code.closed
    ((⟨u,(args5 q).free⟩ : Env F.W 5).push ν) ((image_env_l v.j.map (args5 q)).push x)
    (Fin.cases vx ck)).mp ⟨p,gp,forced⟩
  exact (Formula.satisfies_neg_iff _ _).mp no ((UnarySchema.denote_iff φ _ _).mp trueAt)

end TwinGround
#print axioms TwinGround.refute_marked
end UltimateL.Intro.WeakCollapse.Steel66
