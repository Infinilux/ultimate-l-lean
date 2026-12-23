import UltimateL_WoodinGHFixedSplit

/-! Bounded instructions have exactly the ambient transition semantics. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {ω R l h P Q F θ a b t u x y c p q i : M.Domain} (real : Baire_d J ω R)
    (clock : GhDigits Z ω l h) (prod : M.IsCartesianProduct J Q R R)

set_predicate GhFixedReply / ghFixedReply_m (w R l h Q F P t c i p) in M :=
  ⟪∃ x ∈ R, rd_entry0_sat_l(x,i,F) ∧ ∃ r ∈ R, GhFixedTag(w,R,l,h,t,r,c,x) ∧
    GhFixedRun(Q,P,c,r,p)⟫

theorem ghFixedReply_delta {n} (w R l h Q F P t c i p : Term n) :
    (ghFixedReply_m w R l h Q F P t c i p).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (.existsMem _
    (.conj (ghFixedTag_delta ..) (ghFixedRun_delta ..))))

include real clock prod in
theorem gh_fixed_reply (tr : M.mem t R) (cr : M.mem c R) :
    GhFixedReply ω R l h Q F P t c i p ↔ GhReply Z ω R F P t c i p :=
  exists_congr fun _ => and_congr_right fun xr => and_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun rr =>
      and_congr (gh_fixed_tag Z real clock tr rr cr xr) (gh_fixed_run Z prod cr rr)

set_predicate GhFixedEmit / ghFixedEmit_m (w R l h a p y) in M :=
  ⟪∃ q ∈ R, GhFixedTag(w,R,l,h,a,p,y,q)⟫

theorem ghFixedEmit_delta {n} (w R l h a p y : Term n) :
    (ghFixedEmit_m w R l h a p y).IsDelta0 :=
  .existsMem _ (ghFixedTag_delta ..)

include real clock in
theorem gh_fixed_emit (ar : M.mem a R) (pr : M.mem p R) (yr : M.mem y R) :
    GhFixedEmit ω R l h a p y ↔ GhEmit Z ω R a p y :=
  exists_congr fun _ => and_congr_right fun qr => gh_fixed_tag Z real clock ar pr yr qr

set_predicate GhFixedGo / ghFixedGo_m (w R l h Q θ F P a b t u p q) in M :=
  ⟪(∃ y ∈ R, GhFixedTag(w,R,l,h,a,p,y,q)) ∨
    (∃ c ∈ R, GhFixedSplit(w,l,h,p,b,c) ∧ ∃ x ∈ R, GhFixedRun(Q,P,c,x,q)) ∨
    (∃ c ∈ R, ∃ x ∈ R, GhFixedTag(w,R,l,h,t,p,c,x) ∧
      ∃ i ∈ θ, rd_entry0_sat_l(x,i,F) ∧ ∃ j ∈ i, GhFixedReply(w,R,l,h,Q,F,P,t,c,j,q)) ∨
    (∃ c ∈ R, GhFixedSplit(w,l,h,p,u,c) ∧ ∃ i ∈ θ, GhFixedReply(w,R,l,h,Q,F,P,t,c,i,q))⟫

theorem ghFixedGo_delta {n} (w R l h Q θ F P a b t u p q : Term n) :
    (ghFixedGo_m w R l h Q θ F P a b t u p q).IsDelta0 :=
  .disj (.existsMem _ (ghFixedTag_delta ..)) <| .disj
    (.existsMem _ (.conj (ghFixedSplit_delta ..) (.existsMem _ (ghFixedRun_delta ..)))) <|
    .disj (.existsMem _ (.existsMem _ (.conj (ghFixedTag_delta ..) (.existsMem _
      (.conj (rd_entry0_delta_l ..) (.existsMem _ (ghFixedReply_delta ..)))))))
      (.existsMem _ (.conj (ghFixedSplit_delta ..) (.existsMem _ (ghFixedReply_delta ..))))

include real clock prod in
theorem gh_fixed_go (tags : GhTags (M := M) R a b t u) (pr : M.mem p R) (qr : M.mem q R) :
    GhFixedGo ω R l h Q θ F P a b t u p q ↔ GhGo Z ω R θ F P a b t u p q := by
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  · exact exists_congr fun _ => and_congr_right fun yr =>
      gh_fixed_tag Z real clock tags.ar pr yr qr
  · exact exists_congr fun _ => and_congr_right fun cr =>
      and_congr (gh_fixed_split Z real clock pr tags.br cr)
        (exists_congr fun _ => and_congr_right fun xr => gh_fixed_run Z prod cr xr)
  · exact exists_congr fun _ => and_congr_right fun cr =>
      exists_congr fun _ => and_congr_right fun xr =>
        and_congr (gh_fixed_tag Z real clock tags.tr pr cr xr)
          (exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
            exists_congr fun _ => and_congr_right fun _ => gh_fixed_reply Z real clock prod tags.tr cr)
  · exact exists_congr fun _ => and_congr_right fun cr =>
      and_congr (gh_fixed_split Z real clock pr tags.ur cr)
        (exists_congr fun _ => and_congr_right fun _ => gh_fixed_reply Z real clock prod tags.tr cr)

#print axioms ghFixedReply_delta
#print axioms gh_fixed_reply
#print axioms ghFixedEmit_delta
#print axioms gh_fixed_emit
#print axioms ghFixedGo_delta
#print axioms gh_fixed_go
end UltimateL.Intro.RankMarker
