import ColumnLCFDGame

/-! Actual one-round lowering in the LCFD strategic game. For a nonempty
set of desired real codes, project a genuine response on its even track.
The same response object is kept in the next position; no choice of
representatives of the relative degree is made. -/
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate EvenTarget / evenTarget_m (w R Q A) in M using Z,Z.1,I :=
  ⟪∀r,r∈A↔r∈R∧∃x∈Q, ∃y∈R,GhSplit(w,r,x,y)⟫

include Z in
theorem even_target_exists (w R Q : M.Domain) :
    ∃A,EvenTarget Z w R Q A := by
  obtainₛ A,ar := ⟪r∈R | ∃x∈Q,∃y∈R,GhSplit(w,r,x,y)⟫
  exact ⟨A,ar⟩

include Z in
theorem even_target_unique {w R Q A A' : M.Domain}
    (a : EvenTarget Z w R Q A) (b : EvenTarget Z w R Q A') : A=A' :=
  Z.1.eq_of_same_members _ _ fun r=>(a r).trans (b r).symm

include Z in
theorem even_target_od {w R Q A p : M.Domain}
    (real : Baire_d I w R) (ro : Ob_d p R) (qo : Ob_d p Q)
    (a : EvenTarget Z w R Q A) : Ob_d p A := by
  let φ : UnarySchema 3 := ⟨closedₛ evenTarget_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun i=>[w,R,Q].get i,fun _=>p⟩
  apply ob_closed_l Z p φ ρ
    (Fin.cases (ob_ordinal_l Z p (real.1.isOrdinal K)) (Fin.cases ro (Fin.cases qo (fun i=>i.elim0))))
  intro A'
  have read : φ.denote ρ A'↔EvenTarget Z w R Q A' := by
    simp only [φ,schema_eval,evenTarget_sat_l Z]; rfl
  exact read.trans ⟨fun h=>even_target_unique Z h a,fun eq=>eq.symm ▸ a⟩

include Z in
theorem even_target_win {w R T Q A : M.Domain}
    (real : Baire_d I w R) (space : Fseq_space_d I w w T)
    (sub : M.MemberSubset Q R) (ne : ∃x,M.mem x Q)
    (a : EvenTarget Z w R Q A) : ∃σ,Gm_win_d I true w R T A σ := by
  obtain ⟨x,xq⟩ := ne
  have xr := sub x xq
  obtain ⟨L,H,clock⟩ := gh_clock_exists Z real.1
  obtain ⟨σ,sf,law⟩ := fixed_even_strategy Z real space clock xr
  refine ⟨σ,sf,?_⟩
  intro r rr follow
  obtain ⟨y,yf,yr⟩ := re_exists_l I Z clock.turns.right.1 ((real.2 r).mp rr)
  exact (a r).mpr ⟨rr,x,xq,y,(real.2 y).mpr yf,L,H,
    ⟨clock.turns.left.1,clock.turns.right.1,clock.left_read,clock.right_read⟩,law r rr follow,yr⟩

/-- Literal response to a winning target cannot belong to the wrong player.
Except for its genuine winning strategy, no representative of the degree is
chosen. -/
theorem even_target_response {S w R T Q A F : M.Domain}
    (real : Baire_d I w R) (space : Fseq_space_d I w w T)
    (sub : M.MemberSubset Q R) (ne : ∃x,M.mem x Q)
    (basis : ∀x,M.mem x R→∀y,M.mem y R→RelLe S x y)
    (a : EvenTarget Z w R Q A)
    (resp : VpStrategicResponse Z S w R T A F) :
    VpStrategicWinner Z true S w R T A F := by
  rcases resp with yes|no
  · exact yes
  · exfalso
    obtain ⟨x,xq⟩ := ne
    obtain ⟨V,ff,_⟩ := no.1.1
    obtain ⟨τ,_,xτ⟩ := ff.2.2 x (sub x xq)
    obtain ⟨σ,sw⟩ := even_target_win Z real space sub ⟨x,xq⟩ a
    exact game_exclusive Z real space sw (no.2 x τ xτ (fun y yr=>basis y yr x (sub x xq)))

include Z in
theorem strategic_step {S w R T p A : M.Domain} (n : Nat)
    (good : ¬ (vp_ambient_failure_at (n+1)).denote
      (⟨fun i=>[S,w,R,T].get i,fun _=>p⟩ : Env M 4) p)
    (sub : M.MemberSubset A R) (ao : Ob_d p A) :
    ∃F q,VpStrategicResponse Z S w R T A F ∧ RelLe S F R ∧ KPair_d M q p F ∧
      ¬ (vp_ambient_failure_at n).denote
        (⟨fun i=>[S,w,R,T].get i,fun _=>q⟩ : Env M 4) q := by
  apply Classical.byContradiction
  intro no
  have bad : VpAmbientStrategicBad Z (vp_ambient_failure_at n) S w R T p A := by
    refine ⟨sub,ao,?_⟩
    intro F q resp local' pair free
    apply Classical.byContradiction
    intro fail
    apply no
    refine ⟨F,q,resp,local',pair,?_⟩
    intro h
    rw [UnarySchema.denote_iff] at h fail
    apply fail
    have iso : Formula.satisfies ((⟨fun i=>[S,w,R,T].get i,fun _=>q⟩ : Env M 4).push q)
          (vp_ambient_failure_at n).code.erase ↔
        Formula.satisfies ((⟨fun i=>[S,w,R,T].get i,free⟩ : Env M 4).push q)
          (vp_ambient_failure_at n).code.erase :=
      Formula.closed_env_l (vp_ambient_failure_at n).code.erase
        (vp_ambient_failure_at n).code.closed rfl
    exact iso.mp h
  exact good ((vp_ambient_failure_step_read Z (vp_ambient_failure_at n) S w R T p (fun _=>p)).mpr ⟨A,bad⟩)

/-- This is the actual LCFD 5.22 move at the level of a real target code:
a nonempty OD target consumes precisely one strategic round. -/
theorem even_target_step {S w R T p Q : M.Domain} (n : Nat)
    (real : Baire_d I w R) (space : Fseq_space_d I w w T)
    (sub : M.MemberSubset Q R) (ne : ∃x,M.mem x Q)
    (ro : Ob_d p R) (qo : Ob_d p Q)
    (basis : ∀x,M.mem x R→∀y,M.mem y R→RelLe S x y)
    (good : ¬ (vp_ambient_failure_at (n+1)).denote
      (⟨fun i=>[S,w,R,T].get i,fun _=>p⟩ : Env M 4) p) :
    ∃A F q,EvenTarget Z w R Q A ∧
      VpStrategicWinner Z true S w R T A F ∧ RelLe S F R ∧ KPair_d M q p F ∧
      ¬ (vp_ambient_failure_at n).denote
        (⟨fun i=>[S,w,R,T].get i,fun _=>q⟩ : Env M 4) q := by
  obtain ⟨A,a⟩ := even_target_exists Z w R Q
  obtain ⟨F,q,resp,loc,pair,next⟩ := strategic_step Z n good
    (fun r ar=>((a r).mp ar).1) (even_target_od Z real ro qo a)
  exact ⟨A,F,q,a,even_target_response Z real space sub ne basis a resp,loc,pair,next⟩

#print axioms even_target_exists
#print axioms even_target_od
#print axioms even_target_win
#print axioms even_target_response
#print axioms strategic_step
#print axioms even_target_step
end UltimateL.RouteCol.LCFD
