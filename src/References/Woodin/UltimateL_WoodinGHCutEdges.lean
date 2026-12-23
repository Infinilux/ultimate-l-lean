import UltimateL_WoodinGHPointPrograms

/-! Filter earlier calls at the rank of the output. All final calls remain available. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {w R θ P I F E D G U L A B p q d κ x y z f g a b s t n i j N : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    {h k : M.Domain → Prop} {l r : M.Domain → M.Domain}
    (index : Fseq_space_d J w w I)
variable {m v u c e o X H T V W : M.Domain} (np : Npair_d J w N)
    (zero : ∀ d, ¬ M.mem d z) (zw : M.mem z w)
variable {α β γ δ ε : M.Domain → M.Domain}
    (coord : GhCoordinates (M := M) w l r)
    (spl : ∀ x, Fn0_d w w x → GhSplit Z w x (l x) (r x))
    (top : GhPointclass Z w R θ (fun _ => True))

variable {η : M.Domain} (ord : M.IsOrdinal η) (rank : M.IsSetFunctionFromTo J F R η)
    (eval : GhResponseTest Z w R θ P)
variable (cmp : GhBinaryTest Z w R θ (GhRankLt (M := M) η F))
variable (onto : ∀ i, M.mem i η → ∃ x, M.mem x R ∧ Rd_entry_d x i F)

variable {ρ h₀ : M.Domain}
    (tags : GhTags (M := M) R a b t u)
    (response : GhResponses (M := M) w R P)
    (emits : ∀ p y, Rd_entry_d p y D ↔ M.mem p R ∧ M.mem y R ∧ GhEmit Z w R a p y)

set_predicate GhKeepRank / ghKeepRank_m (F y j) in M :=
  ⟪∀ k, rd_entry0_sat_l(y,k,F) → k ∉ j⟫

set_predicate GhCutStep / ghCutStep_m (w R η F P a b t u i p q) in M using Z :=
  ⟪(∃ v ∈ R, GhTagPair(w,R,a,p,v,q)) ∨
    (∃ c ∈ R, GhSplit(w,p,b,c) ∧ ∃ x ∈ R, GhRun(P,c,x,q)) ∨
    (∃ c ∈ R, ∃ x ∈ R, GhTagPair(w,R,t,p,c,x) ∧
      ∃ k ∈ η, rd_entry0_sat_l(x,k,F) ∧ ∃ j ∈ k, i ∉ j ∧ GhReply(w,R,F,P,t,c,j,q)) ∨
    (∃ c ∈ R, GhSplit(w,p,u,c) ∧ ∃ k ∈ η, GhReply(w,R,F,P,t,c,k,q))⟫

set_predicate GhCutEdges / ghCutEdges_m (w R η F P a b t u i E) in M using Z :=
  ⟪∀ e, e ∈ E ↔ ∃ p ∈ R, ∃ q ∈ R, kpair0_sat_l(e,p,q) ∧ GhCutStep(w,R,η,F,P,a,b,t,u,i,p,q)⟫

theorem gh_cut_edges (w R η F P a b t u i : M.Domain) :
    ∃ E, GhCutEdges Z w R η F P a b t u i E := by
  obtainₛ X,prod := ⟪R × R⟫ using J
  obtainₛ E,get := ⟪e ∈ X | ∃ p ∈ R, ∃ q ∈ R, kpair0_sat_l(e,p,q) ∧
    GhCutStep(w,R,η,F,P,a,b,t,u,i,p,q)⟫
  exact ⟨E,fun e => (get e).trans (and_iff_right_of_imp fun ⟨p,pr,q,qr,h,_⟩ =>
    (prod e).mpr ⟨p,pr,q,qr,h⟩)⟩

theorem gh_cut_read (edges : GhCutEdges Z w R η F P a b t u i E) (p q : M.Domain) :
    Rd_entry_d p q E ↔ M.mem p R ∧ M.mem q R ∧ GhCutStep Z w R η F P a b t u i p q := by
  constructor
  · rintro ⟨e,h,m⟩
    obtain ⟨_,pr,_,qr,pair,k⟩ := (edges e).mp m
    obtain ⟨rfl,rfl⟩ := J.injective h pair
    exact ⟨pr,qr,k⟩
  · rintro ⟨pr,qr,k⟩
    obtain ⟨e,h⟩ := J.total p q
    exact ⟨e,h,(edges e).mpr ⟨p,pr,q,qr,h,k⟩⟩

include rank in
theorem gh_cut_filtered (yi : Rd_entry_d y i F) :
    GhCutStep Z w R η F P a b t u i p q ↔
      GhFilteredStep Z w R η F P a b t u y p q (GhKeepRank (M := M) F) := by
  have eq j : ¬ M.mem i j ↔ GhKeepRank (M := M) F y j := by
    refine ⟨fun no k yk => ?_,fun h => h i yi⟩
    obtain rfl := rank.1.2 _ _ _ yi yk
    exact no
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ Iff.rfl))
  exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => exists_congr fun j =>
        and_congr_right fun _ => and_congr (eq j) Iff.rfl

#print axioms gh_cut_edges
#print axioms gh_cut_read
#print axioms gh_cut_filtered
end UltimateL.Intro.RankMarker
