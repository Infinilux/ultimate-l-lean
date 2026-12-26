import UBStrongCodeWinning
import UBStrongCodeComplement
import ColumnVpGuardTreeSmall
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2400000

/-- The empty real set has a literal ordinal tree, including in
a model with a nonstandard internal omega. -/
theorem vp_empty_projection {w R θ o A : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ)
    (eo : ∀ z,¬ M.mem z o) (ea : ∀ z,¬ M.mem z A) :
    M.mem o θ ∧ GhOrdinaryProjection Z w o A := by
  have oo : M.IsOrdinal o := Structure.IsOrdinal.of_no_members eo
  have lim := gh_theta_limit Z real th
  have ot : M.mem o θ := by
    rcases KP.ordinal_trichotomy_l K oo lim.1 with eq | ot | to
    · obtain ⟨x,xt⟩ := lim.2.1
      exact (eo x (eq.symm ▸ xt)).elim
    · exact ot
    · exact (eo θ to).elim
  obtain ⟨Q,qp⟩ := ZF.exists_cartesianProduct Z J w o
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l J Z real.1 Q
  refine ⟨ot,Q,F,o,qp,fs,⟨fun s so=>(eo s so).elim,fun s so=>(eo s so).elim⟩,fun x xf=>?_⟩
  exact ⟨fun ⟨r,rf,b,_⟩=>by
    obtain ⟨n,_,nw⟩ := real.1.1.1
    obtain ⟨s,so,_⟩ := (tree_branch_l J Z real.1 fs rf).mp b n nw
    exact (eo s so).elim,fun xa=>(ea x xa).elim⟩

/-- Larson's nonmaximal-code consequence with a genuine small ordinal
tree. All forcing, degree quotient, game and coverage assumptions are
eliminated, apart from the stated determinacy and degree comparison. -/
theorem vp_nonmaximal_code_projection {w R θ o S P A : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (theta : Theta J R θ)
    (det : ∀ δ,M.mem δ θ → OrdinalPullbackDetAt Z w δ R)
    (empty : ∀ z,¬ M.mem z o)
    (sord : ∀ a,M.mem a S → M.IsOrdinal a) (pord : ∀ a,M.mem a P → M.IsOrdinal a)
    (no : ¬ ∃ c,M.mem c R ∧ ∀ x,M.mem x R → RelLe (M:=M) o c x → RelativeIncl (M:=M) R P S x)
    (sub : M.MemberSubset A R)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔
      Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ))) :
    ∃ ρ,M.mem ρ θ ∧ GhOrdinaryProjection Z w ρ A := by
  by_cases non : ∃ y,M.mem y A
  · obtain ⟨δ,C,B,L,z,E,T,H,σ,_,δθ,_,digits,fs,win,cover⟩ :=
      vp_nonmaximal_winning_I Z real ad dc theta det empty sord pord no sub non φ closed pay
    exact vp_guard_tree_small Z real theta δθ fs (fun p a pa=>by
      obtain ⟨i,n,iw,nw,h⟩ := digits p a pa
      exact ⟨i,iw,n,nw,h⟩) win cover
  · exact ⟨o,vp_empty_projection Z real theta empty (fun y ya=>non ⟨y,ya⟩)⟩

/-- The same nonmaximal ordinal code gives actual SCS, on both signs,
without choosing a distinct comparison code for the complement. -/
theorem vp_nonmaximal_code_scs {w R θ o S P A : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (theta : Theta J R θ)
    (det : ∀ δ,M.mem δ θ → OrdinalPullbackDetAt Z w δ R)
    (empty : ∀ z,¬ M.mem z o)
    (sord : ∀ a,M.mem a S → M.IsOrdinal a) (pord : ∀ a,M.mem a P → M.IsOrdinal a)
    (no : ¬ ∃ c,M.mem c R ∧ ∀ x,M.mem x R → RelLe (M:=M) o c x → RelativeIncl (M:=M) R P S x)
    (sub : M.MemberSubset A R)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔
      Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ))) :
    GhTwoSuslin Z w R A := by
  obtain ⟨α,αth,pos⟩ := vp_nonmaximal_code_projection Z real ad dc theta det empty sord pord no sub φ closed pay
  obtain ⟨B,law,payB⟩ := vp_complement_payoff Z φ closed pay
  obtain ⟨β,βth,neg⟩ := vp_nonmaximal_code_projection Z real ad dc theta det empty sord pord no
    (fun y hy=>((law y).mp hy).1) (.neg φ) closed payB
  exact ⟨sub,B,α,β,law,theta.1.mem αth,pos,theta.1.mem βth,neg⟩

#print axioms vp_empty_projection
#print axioms vp_nonmaximal_code_projection
#print axioms vp_nonmaximal_code_scs
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
