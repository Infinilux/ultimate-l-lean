import OrdGameContinuity
import UBScaleGhTraceComplete
import UltimateL_WoodinGHSCSCarrierSeparation
namespace UltimateL.RouteOrdGame
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.UBScaleSource
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)


open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge

theorem alphabet_below_up {w R θ γ : N.Domain} {θ' : M.Domain} (r : Baire_d I w R)
    (t : Theta I R θ) (upper : Theta J (e.map R) θ') (g : N.mem γ θ) :
    M.mem (e.map γ) θ' := by
  obtain ⟨μ,f,ord,_,gm,ff,onto⟩ := gh_seed_norm W r t g
  have mo := (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e.map e.inj e.full).mp ord
  have f' := KP.kp_function_from_to_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e.map e.inj e.full ff
  have bound := surjection_below_theta Z upper mo f' (Wadge.move_onto W Z e.inj e.full onto)
  exact gm.elim (fun eq=>eq ▸ bound) (fun h=>upper.1.transitive _ bound _ (e.mem.mpr h))

/-- Only the localized conclusion of Larson 3.19 is needed (the two
trees for this actual pointset may have different ordinal alphabets).
No unproved partition/determinacy theorem is declared an axiom. -/
def ScsOrdinalGames (L : M.Models ZF) (w R θ : M.Domain) : Prop :=
  ∀ γ,M.mem γ θ → ∀ A,GhTwoSuslin L w R A → ∀ U,
    M.IsFunctionSpace (kp_pair_l (ZF.modelsKP L)) U w γ →
    ∀ F,Fseq_space_d (kp_pair_l (ZF.modelsKP L)) w γ F →
    ∀ π,Fn0_d U R π → OrdContinuous w γ U R π →
      ∃ b : Bool,∃ σ,OrdWinner L b w γ F σ (PullPay π A)

theorem pullback_games_of_common_scs {w R θ γ : N.Domain} {θ' : M.Domain} (real : Baire_d I w R)
    (same : Baire_d J (e.map w) (e.map R)) (ad : AD_d J) (th : Theta I R θ) (below : N.mem γ θ)
    (upperTheta : Theta J (e.map R) θ')
    (scs : ∀ A,N.MemberSubset A R → GhTwoSuslin Z (e.map w) (e.map R) (e.map A))
    (upper : ScsOrdinalGames Z (e.map w) (e.map R) θ') :
    OrdinalPullbackDetAt W w γ R := by
  intro A sub U runs F finite π fn cont
  obtain ⟨μ,_,h⟩ := bounded_game_card Z W e real same ad th below
  obtain ⟨b,σ,win⟩ := upper (e.map γ) (alphabet_below_up Z W e real th upperTheta below) (e.map A) (scs _ sub)
    (e.map U) (all_runs_image Z W e real.1 h runs) (e.map F) (exact_finite_context Z W e real.1 h finite)
    (e.map π) ((rq_fn_image_l W Z e.map e.inj e.full U R π).mp fn) ((continuous_image Z W e).mp cont)
  obtain ⟨s,_,wins⟩ := winner_down Z W e b real.1 h finite (PullPay π A) (PullPay (e.map π) (e.map A))
    (fun _ _=>pull_pay_image Z W e) win
  exact ⟨b,s,wins⟩

section
variable (C : M.Models ZFC)
local_alias "B" => ZFC.models_zf_l C
local_alias "P" => kp_pair_l (ZF.modelsKP B)

theorem actual_trace_ordinal_games {w R Γ A S T : M.Domain}
    (count : ∃ f : Nat → M.Domain,Function.Surjective f) (pc : Wd_proper_d (pairs C))
    (real : Baire_d P w R) (top : TopGamma (M:=M) w R Γ) (tr : Trace (M:=M) R Γ)
    (sub : M.MemberSubset A R) (ub : UniversalBaire (M:=M) w R A)
    (small : Seed (M:=M) A R S) (big : Seed (M:=M) Γ R T) :
    let L := relativeModel B S
    let _D := relativeModel B T
    let W := la_model_zf_l S B small.transitive
    let Z := la_model_zf_l T B big.transitive
    let Rp := big.real B
    (∀ v Θ, Baire_d (kp_pair_l (ZF.modelsKP Z)) v Rp → Theta (kp_pair_l (ZF.modelsKP Z)) Rp Θ →
       ScsOrdinalGames Z v Rp Θ) →
    ∀ v θ γ : L.Domain,Baire_d (kp_pair_l (ZF.modelsKP W)) v (small.real B) →
      Theta (kp_pair_l (ZF.modelsKP W)) (small.real B) θ → L.mem γ θ →
      OrdinalPullbackDetAt W v γ (small.real B) := by
  intro L D W Z Rp games v θ γ nr nt gt
  obtain ⟨ad,e,_,rr,trees⟩ := gh_trace_common_ad_scale_cover_l C count pc real top tr sub ub small big
  have hw := image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) nr.1
  obtain ⟨v₁,rv⟩ := Wadge.reflect_reals B Z (la_inner_l B big.transitive) (r:=Rp) real
  obtain rfl : v₁=e.map v := rv.1.eq_l Z.1 hw
  obtain ⟨θ',th⟩ := theta_exists Z Rp
  have real' : Baire_d (kp_pair_l (ZF.modelsKP Z)) (e.map v) (e.map (small.real B)) := rr.symm ▸ rv
  have rr' : e.map (small.real B)=Rp := rr
  refine pullback_games_of_common_scs Z W e (θ':=θ') nr real' ((ad_axiom_sat_l (ZF.modelsKP Z)).mp ad) nt gt (rr'.symm ▸ th) ?_ (rr'.symm ▸ games _ _ rv th)
  intro E er
  let r := small.real B
  obtainₛ K,ck := ⟪y ∈ r | y ∉ E⟫
  have get (B₀ : L.Domain) (br : L.MemberSubset B₀ r) :
      ∃ α,D.IsOrdinal α ∧ GhOrdinaryProjection Z (e.map v) α (e.map B₀) := by
    obtain ⟨v',α,Q,F,U,ba,oa,q,f,t,eq⟩ := trees B₀ br
    obtain rfl := ba.1.eq_l Z.1 hw
    exact ⟨α,oa,Q,F,U,q,f,t,fun x _=>eq x⟩
  obtain ⟨α,oa,treeA⟩ := get E er
  obtain ⟨β,ob,treeB⟩ := get K (fun x hx=>((ck x).mp hx).1)
  refine ⟨(image_subset_iff_l e.map e.inj e.full).mpr er,e.map K,α,β,?_,oa,treeA,ob,treeB⟩
  intro z
  constructor
  · intro zK
    obtain ⟨y,yk,rfl⟩ := (e.full K z).mp zK
    obtain ⟨yr,no⟩ := (ck y).mp yk
    exact ⟨e.mem.mpr yr,fun h=>no (e.mem.mp h)⟩
  · rintro ⟨zr,no⟩
    obtain ⟨y,yr,rfl⟩ := (e.full r z).mp zr
    exact e.mem.mpr ((ck y).mpr ⟨yr,fun h=>no (e.mem.mpr h)⟩)
end
#print axioms pullback_games_of_common_scs
#print axioms actual_trace_ordinal_games
end UltimateL.RouteOrdGame
