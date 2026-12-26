import OrdGameWinning
namespace UltimateL.RouteOrdGame
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.UBScaleSource
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)


section
variable {D : Structure.{0}} (hE : Extensional D)
set_predicate PrefixEq / prefixEq_m (k alphabet p q) in D using hE :=
  ⟪∀ i ∈ k, ∀ a ∈ alphabet, rd_entry0_sat_l(i,a,p) ↔ rd_entry0_sat_l(i,a,q)⟫
set_predicate OrdContinuous / ordContinuous_m (w γ runs R π) in D using hE :=
  ⟪∀ p ∈ runs, ∀ n ∈ w, ∃ k ∈ w, ∀ q ∈ runs, PrefixEq(k,γ,p,q) →
    ∀ y ∈ R, ∀ z ∈ R, rd_entry0_sat_l(p,y,π) → rd_entry0_sat_l(q,z,π) → PrefixEq(n,w,y,z)⟫
end

theorem prefix_delta {d} (k a p q : Term d) : (prefixEq_m k a p q).IsDelta0 :=
  .forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))

theorem cont_delta {d} (w γ U R π : Term d) : (ordContinuous_m w γ U R π).IsDelta0 :=
  .forallMem _ (.forallMem _ (.existsMem _ (.forallMem _ (.imp (prefix_delta ..)
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (prefix_delta ..)))))))))

include Z W in
theorem continuous_image {w γ U R π : N.Domain} :
    OrdContinuous (D:=N) w γ U R π ↔
      OrdContinuous (D:=M) (e.map w) (e.map γ) (e.map U) (e.map R) (e.map π) := by
  let η : Env N 5 := ⟨fun i=>[w,γ,U,R,π].get i,fun _=>w⟩
  exact (ordContinuous_sat_l W.1 η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((delta0_image_l e.map e.inj e.full (cont_delta ..) η).trans (ordContinuous_sat_l Z.1 (image_env_l e.map η) ..))

theorem all_runs_image {w γ μ U : N.Domain} (hw : N.IsOmega w) (h : BoundedGameCard e w γ μ)
    (runs : N.IsFunctionSpace I U w γ) :
    M.IsFunctionSpace J (e.map U) (e.map w) (e.map γ) := by
  intro r
  constructor
  · intro ru
    obtain ⟨p,pu,rfl⟩ := (e.full U r).mp ru
    exact KP.kp_function_from_to_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e.map e.inj e.full ((runs p).mp pu)
  · intro fn
    obtain ⟨p,rfl,hp⟩ := plays_down Z W e hw h (fn0_of_function_l (ZF.modelsKP Z) fn)
    exact e.mem.mpr ((runs p).mpr (fn0_function_l (ZF.modelsKP W) hp))

def PullPay {D : Structure.{0}} (π A p : D.Domain) : Prop :=
  ∃ y,D.mem y A ∧ Rd_entry_d p y π

include Z W in
theorem pull_pay_image {π A p : N.Domain} : PullPay (D:=N) π A p ↔ PullPay (D:=M) (e.map π) (e.map A) (e.map p) := by
  constructor
  · rintro ⟨y,ya,py⟩
    exact ⟨e.map y,e.mem.mpr ya,(entry_image Z W e p y π).mp py⟩
  · rintro ⟨z,za,pz⟩
    obtain ⟨y,ya,rfl⟩ := (e.full A z).mp za
    exact ⟨y,ya,(entry_image Z W e p y π).mpr pz⟩

/-- Literal discrete ordinal moves, pointwise prefix continuity, actual
set-valued strategies on the player's own turns.  The quantifiers over
finite/infinite function spaces do not limit legal plays. -/
def OrdinalPullbackDetAt {D : Structure.{0}} (L : D.Models ZF) (w γ R : D.Domain) : Prop :=
  ∀ A, D.MemberSubset A R → ∀ U, D.IsFunctionSpace (kp_pair_l (ZF.modelsKP L)) U w γ →
    ∀ F,Fseq_space_d (kp_pair_l (ZF.modelsKP L)) w γ F →
    ∀ π,Fn0_d U R π → OrdContinuous w γ U R π →
      ∃ b : Bool,∃ σ,OrdWinner L b w γ F σ (PullPay π A)

/-- A common-model ordinal determinacy proof at this alphabet descends
with the SAME underlying winning strategy and its actual payoff. -/
theorem original_ordinal_game_down {w R θ γ : N.Domain} (real : Baire_d I w R)
    (same : Baire_d J (e.map w) (e.map R)) (ad : AD_d J) (th : Theta I R θ) (below : N.mem γ θ)
    (upper : OrdinalPullbackDetAt Z (e.map w) (e.map γ) (e.map R)) :
    OrdinalPullbackDetAt W w γ R := by
  intro A sub U runs F finite π fn cont
  obtain ⟨μ,_,h⟩ := bounded_game_card Z W e real same ad th below
  obtain ⟨b,σ,win⟩ := upper (e.map A) ((image_subset_iff_l e.map e.inj e.full).mpr sub)
    (e.map U) (all_runs_image Z W e real.1 h runs) (e.map F) (exact_finite_context Z W e real.1 h finite)
    (e.map π) ((rq_fn_image_l W Z e.map e.inj e.full U R π).mp fn) ((continuous_image Z W e).mp cont)
  obtain ⟨s,_,wins⟩ := winner_down Z W e b real.1 h finite (PullPay π A) (PullPay (e.map π) (e.map A))
    (fun _ _=>pull_pay_image Z W e) win
  exact ⟨b,s,wins⟩

#print axioms continuous_image
#print axioms all_runs_image
#print axioms original_ordinal_game_down
end UltimateL.RouteOrdGame
