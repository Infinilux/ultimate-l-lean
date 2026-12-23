import UltimateL_WoodinGHReadySignTags
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.Wadge
variable {w R A B S β T F P U C D c d x y : M.Domain}
variable {b : UltimateL.Intro.Wadge.Basis M} (basis : b.Valid Z R)

/- One real indexes a signed preimage, its two sign choices being
available even when B or its complement is empty. No use of AD. -/
variable {f g : M.Domain} (idx : Kc_index_d J b.w f g)

def GhRowRead (R P c A : M.Domain) :=
  ∀ x, M.mem x R → (Rd_entry_d c x P ↔ M.mem x A)

include basis idx in
set_option maxHeartbeats 2200000 in
theorem gh_ready_signed_row_exact
    (rows : GhReadyRows b R B U) (tag : GhReadyTagRows (M:=M) b.w R f g U P) :
    (∃ c, M.mem c R ∧ GhRowRead (M:=M) R P c A) ↔ EitherReduces (M:=M) b.w R A B := by
  have real := basis.reals
  have fn a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  obtain ⟨Y,cmp⟩ := cm_exists_l K R A
  have neg x (xr : M.mem x R) := (cmp x).trans (and_iff_right xr)
  constructor
  · rintro ⟨c,cr,ca⟩
    by_cases paired : ∃ a, M.mem a R ∧ (GhCodePair b.w f g a f c ∨ GhCodePair b.w f g a g c)
    · obtain ⟨a,ar,pos|flip⟩ := paired
      · left
        exact gh_ready_row_bound Z basis rows ar fun x xr =>
          ((tag c x cr xr).trans (gh_ready_tag_positive Z real idx ar pos)).symm.trans (ca x xr)
      · right
        have old : GhRowRead (M:=M) R U a Y := by
          intro x xr
          have h := ((tag c x cr xr).trans (gh_ready_tag_negative Z real idx ar flip)).symm.trans (ca x xr)
          exact Classical.not_not.symm.trans ((not_congr h).trans (neg x xr).symm)
        obtain ⟨h,map,law⟩ := gh_ready_row_bound Z basis rows ar old
        exact ⟨h,map,fun x xr y yr xy => Classical.not_not.symm.trans
          (not_congr ((neg x xr).symm.trans (law x xr y yr xy)))⟩
    · left
      apply gh_ready_row_bound Z basis rows cr
      intro x xr
      refine Iff.trans ?_ (ca x xr)
      refine Iff.trans ?_ (tag c x cr xr).symm
      refine ⟨fun cx => .inr (.inr ⟨paired,cx⟩),?_⟩
      rintro (⟨a,ar,p,_⟩|⟨a,ar,n,_⟩|⟨_,cx⟩)
      · exact (paired ⟨a,ar,.inl p⟩).elim
      · exact (paired ⟨a,ar,.inr n⟩).elim
      · exact cx
  · rintro (red|⟨h,map,law⟩)
    · obtain ⟨a,ar,aa⟩ := gh_ready_row_rep Z basis rows red
      obtain ⟨c,pair⟩ := gh_codePair_exists Z real.1 idx (fn _ ar) idx.fst
      have cr := (real.2 c).mpr (fn0_function_l K pair.1)
      exact ⟨c,cr,fun x xr => (tag c x cr xr).trans
        ((gh_ready_tag_positive Z real idx ar pair).trans (aa x xr))⟩
    · have red : WadgeRed (D:=M) b.w R Y B := by
        exact ⟨h,map,fun x xr y yr xy =>
          (neg x xr).trans ((not_congr (law x xr y yr xy)).trans Classical.not_not)⟩
      obtain ⟨a,ar,ay⟩ := gh_ready_row_rep Z basis rows red
      obtain ⟨c,pair⟩ := gh_codePair_exists Z real.1 idx (fn _ ar) idx.snd
      have cr := (real.2 c).mpr (fn0_function_l K pair.1)
      exact ⟨c,cr,fun x xr => (tag c x cr xr).trans ((gh_ready_tag_negative Z real idx ar pair).trans
        ((not_congr ((ay x xr).trans (neg x xr))).trans Classical.not_not))⟩

set_predicate GhReadyFlipRed / ghReadyFlipRed_m (w R F U V E d H c a) in M :=
  ⟪∃ k ∈ R, GhReadyMap(w,R,F,U,V,E,d,k) ∧
    ∀ x ∈ R, ∀ y ∈ R, Decodes(w,F,U,V,E,d,k,x,y,y) →
      (rd_entry0_sat_l(c,x,H) ↔ ¬ rd_entry0_sat_l(a,y,H))⟫

theorem ghReadyFlipRed_delta {n} (w R F U V E d H c a : Term n) :
    (ghReadyFlipRed_m w R F U V E d H c a).IsDelta0 :=
  .existsMem _ <| .conj (ghReadyMap_delta ..) <| .forallMem _ <| .forallMem _ <|
    .imp (decodes_delta ..) (.iff (rd_entry0_delta_l ..) (.neg (rd_entry0_delta_l ..)))

include basis in
theorem gh_ready_flip_iff (ca : GhRowRead (M:=M) R P c A) (dd : GhRowRead (M:=M) R P d D) :
    GhReadyFlipRed (M:=M) b.w R b.T b.U b.V b.E b.d P c d ↔ FlipReduces (M:=M) b.w R A D := by
  constructor
  · rintro ⟨k,_,good,law⟩
    obtain ⟨h,cont,read⟩ := gh_good_map_graph (b:=b) Z good
    exact ⟨h,(gh_continuous_iff_prefix_map Z basis.reals basis.finite).mp cont,fun x xr y yr xy =>
      (ca x xr).symm.trans ((law x xr y yr ((read x xr y yr).mpr xy)).trans (not_congr (dd y yr)))⟩
  · rintro ⟨h,map,law⟩
    obtain ⟨k,kr,good,read⟩ := gh_good_map_code Z basis
      ((gh_continuous_iff_prefix_map Z basis.reals basis.finite).mpr map)
    exact ⟨k,kr,good,fun x xr y yr rd =>
      (ca x xr).trans ((law x xr y yr ((read x xr y yr).mp rd)).trans (not_congr (dd y yr).symm))⟩

#print axioms gh_ready_signed_row_exact
#print axioms gh_ready_flip_iff

end UltimateL.Intro.RankMarker
