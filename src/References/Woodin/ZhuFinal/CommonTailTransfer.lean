import SmallProjectionName
namespace UltimateL.RouteOrdGame
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.UBScaleSource
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- Tail transfer for any real parameters of the identical decoded sentence.
Even the original payoff may live only in D; N reconstructs it and both trees. -/
theorem fixed_of_external_bounded_at {w R θ x f g : N.Domain} {κ B C : M.Domain}
    (real : Baire_d I w R) (same : Baire_d J (e.map w) (e.map R))
    (ad : AD_d I) (dc : Dc_d I w) (upperAD : AD_d J) (th : Theta I R θ)
    (kt : M.mem κ (e.map θ)) (br : M.MemberSubset B (e.map R)) (neg : Cm_d (e.map R) B C)
    (positive : GhOrdinaryProjection Z (e.map w) κ B) (negative : GhOrdinaryProjection Z (e.map w) κ C)
    (success : GhFixedGoal (M:=M) (e.map x) (e.map f) (e.map g) B (e.map R)) :
    ∃ b, e.map b = B ∧ GhFixedGoal (M:=N) x f g b R ∧ GhPresented W w R θ b := by
  obtain ⟨p,pt,rfl⟩ := (e.full θ κ).mp kt
  obtain ⟨b,bs,rfl,trb⟩ := name_of_small_projected_set Z W e real same upperAD th pt br positive
  obtain ⟨c,_,rfl,trc⟩ := name_of_small_projected_set Z W e real same upperAD th pt
    (fun z zc=>((neg z).mp zc).1) negative
  have cn : Cm_d R b c := fun z=>e.mem.symm.trans ((neg (e.map z)).trans (and_congr e.mem (not_congr e.mem)))
  exact ⟨b,rfl,(fixed_truth_shared Z W e ..).mpr success,
    (gh_martin_two_suslin W real ad dc th ⟨bs,c,p,p,cn,th.1.mem pt,trb,th.1.mem pt,trc⟩).1⟩

/-- A single bound κ in D may serve all members of a parameter pool (X∈Pool).
The payoffs and trees may vary between inputs, but the same witness found in D
is a literal witness for the original fixed test in each principal seed above κ. -/
theorem no_fixed_gap_above_uniform_alphabet {w R θ I x f g : N.Domain} {κ : M.Domain}
    (gap : GhIndexedGap W w R θ I x f g) (same : Baire_d J (e.map w) (e.map R)) (ad : AD_d J)
    (kt : M.mem κ (e.map θ))
    (row : ∃ B C,M.MemberSubset B (e.map R) ∧ Cm_d (e.map R) B C ∧
      GhOrdinaryProjection Z (e.map w) κ B ∧ GhOrdinaryProjection Z (e.map w) κ C ∧
      GhFixedGoal (M:=M) (e.map x) (e.map f) (e.map g) B (e.map R)) : False := by
  obtain ⟨B,C,br,neg,tr,tc,ok⟩ := row
  obtain ⟨b,_,hit,p⟩ := fixed_of_external_bounded_at Z W e gap.real same gap.ad gap.dc ad gap.theta
    kt br neg tr tc ok
  exact gap.miss ⟨decode,decode_closed,b,hit,p⟩

#print axioms fixed_of_external_bounded_at
#print axioms no_fixed_gap_above_uniform_alphabet
end UltimateL.RouteOrdGame
