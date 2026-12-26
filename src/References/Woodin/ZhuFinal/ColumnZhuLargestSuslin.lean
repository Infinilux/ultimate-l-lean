import UBSuslinBound
import ColumnZhuPartitionNorm
import UltimateL_WoodinGHSCSCarrierSeparation
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.WeakCollapse UltimateL.Sealing UltimateL.Sealing.Reduction
open UltimateL.RouteOrdGame InnerModel.Relative UltimateL.Intro.Wadge UltimateL.HODSeat.UBScaleSource
open UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 4000000

include Z in
theorem vp_suslin_alphabet_widen {w α κ A : M.Domain}
    (hw : M.IsOmega w) (le : M.CardinalLessOrEqual J α κ)
    (proj : GhOrdinaryProjection Z w α A) : GhOrdinaryProjection Z w κ A := by
  obtain ⟨Q,H,T,qp,hs,tree,read⟩ := proj
  obtain ⟨j,ji⟩ := le
  obtain ⟨Q',qp'⟩ := ZF.exists_cartesianProduct Z J w κ
  obtain ⟨H',hs'⟩ := ZF.fseq_space_exists_l J Z hw Q'
  obtain ⟨e,ei⟩ := exists_coord_inj Z qp qp' ji
  obtain ⟨U,ut,_,ur⟩ := recode_tree_of_inj Z hw ei hs hs' tree
  exact ⟨Q',H',U,qp',hs',ut,fun x xf=>(ur x).trans (read x xf)⟩

/-- For an infinite cardinal the ordinary continuous preimage construction
does not need to enlarge the ordinal alphabet at all. -/
theorem vp_suslin_same_cardinal {w R κ E A f I : M.Domain}
    (real : Baire_d J w R) (card : M.IsInfiniteCardinal J w κ)
    (index : Fseq_space_d J w w I) (cont : Cont_d J I R f)
    (ip : Ip_d J R f E A) (proj : GhOrdinaryProjection Z w κ E) :
    GhOrdinaryProjection Z w κ A := by
  obtain ⟨Q,H,T,pair,space,tree,read⟩ := proj
  obtain ⟨C,law⟩ := gh_map_pair Z real index ((gh_continuous_iff_prefix_map Z real index).mp cont)
  obtain ⟨e,inj⟩ := ZF.infinite_product_l J Z real.1 card card.2
    ⟨_,(ZF.exists_identityBijection Z J κ).choose_spec.1⟩ pair
  obtainₛ D,prod := ⟪w × κ⟫ using J
  obtain ⟨G,words⟩ := ZF.fseq_space_exists_l J Z real.1 D
  obtain ⟨U,ut,join⟩ := ordinary_join_tree Z (w:=w) (P:=κ) (Q:=Q) (T:=T) (C:=C) (B:=κ) (e:=e) (D:=D) (G:=G)
  refine ⟨D,G,U,prod,words,ut,?_⟩
  intro x xf
  constructor
  · intro hit
    obtain ⟨y,yf,guard,yp⟩ := gh_join_projects Z real.1 pair space inj prod words join xf hit
    exact (ip x).mpr ⟨(real.2 x).mpr (fn0_function_l K xf),y,
      (law x y xf yf).mp guard,(read y yf).mp yp⟩
  · intro xa
    obtain ⟨_,y,xy,ye⟩ := (ip x).mp xa
    have yf := fn0_of_function_l K ((real.2 y).mp (cont.1.output_mem_of_pairMember xy))
    exact ordinary_join_reverse Z real.1 pair space tree inj prod words join xf yf ((law x y xf yf).mpr xy) ((read y yf).mpr ye)

theorem vp_suslin_reduction_same_cardinal {w R κ A B : M.Domain}
    (real : Baire_d J w R) (card : M.IsInfiniteCardinal J w κ)
    (proj : GhOrdinaryProjection Z w κ B) (ar : M.MemberSubset A R)
    (reduce : Reduces (M:=M) w R A B) :
    GhOrdinaryProjection Z w κ A := by
  obtain ⟨f,map,law⟩ := reduce
  obtain ⟨I,index⟩ := ZF.fseq_space_exists_l J Z real.1 w
  have cont := (gh_continuous_iff_prefix_map Z real index).mpr map
  have ip : Ip_d J R f B A := by
    intro x
    constructor
    · intro xa
      obtain ⟨y,yr,xy⟩ := cont.1.2.2 x (ar x xa)
      exact ⟨ar x xa,y,xy,(law x (ar x xa) y yr xy).mp xa⟩
    · rintro ⟨xr,y,xy,yb⟩
      exact (law x xr y (cont.1.output_mem_of_pairMember xy) xy).mpr yb
  exact vp_suslin_same_cardinal Z real card index cont ip proj

/-- A positive but not co-Suslin set is Wadge-complete for all Suslin
sets. We obtain an attained largest infinite alphabet, not merely a
cofinal family of upper bounds; the very same tree alphabet works for
every Suslin continuous preimage. -/
theorem vp_largest_suslin_of_positive_exit {w R θ α A : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (th : Theta J R θ)
    (αθ : M.mem α θ) (ar : M.MemberSubset A R)
    (proj : GhOrdinaryProjection Z w α A) (no : ¬ GhTwoSuslin Z w R A) :
    ∃ κ,M.mem κ θ ∧ M.IsInfiniteCardinal J w κ ∧ GhOrdinaryProjection Z w κ A ∧
      (∀ γ,M.mem γ κ → M.IsInfiniteCardinal J w γ → ¬ GhOrdinaryProjection Z w γ A) ∧
      ∀ B,M.MemberSubset B R → (∃ γ,M.IsOrdinal γ ∧ GhOrdinaryProjection Z w γ B) →
        Reduces (M:=M) w R B A ∧ GhOrdinaryProjection Z w κ B := by
  obtain ⟨D,d⟩ := cm_exists_l K R A
  have dr : M.MemberSubset D R := fun x xd=>((d x).mp xd).1
  have noD : ¬ ∃ p,M.IsOrdinal p ∧ GhOrdinaryProjection Z w p D := by
    rintro ⟨p,po,pd⟩
    exact no ⟨ar,D,α,p,d,th.1.mem αθ,proj,po,pd⟩
  have comp := cm_symm_l ar d
  obtain ⟨ν,_,_,wv,vt,_⟩ := gh_reflecting_ranks Z real th αθ α
  have wt := th.1.transitive ν vt w wv
  obtain ⟨κ₀,κt,inf,ακ,_⟩ := ZF.common_cardinal_l J Z th.1 wt αθ wt
  have tree := vp_suslin_alphabet_widen Z real.1 ακ proj
  obtainₛ P,pr := ⟪p ∈ θ | Formula.satisfies_isInfiniteCardinal_iff(w,p) ∧ GhTreeOn(w,R,A,p)⟫ using J
  obtain ⟨κ,kp,min⟩ := th.1.wellOrder.least P (fun p hp=>((pr p).mp hp).1)
    ⟨κ₀,(pr κ₀).mpr ⟨κt,inf,(tree_on_iff Z real).mpr tree⟩⟩
  obtain ⟨κθ,inf',kpA⟩ := (pr κ).mp kp
  have kp' := (tree_on_iff Z real).mp kpA
  refine ⟨κ,κθ,inf',kp',fun γ γκ ic h=>?_,fun B br bproj=>?_⟩
  · have γp := (pr γ).mpr ⟨th.1.transitive κ κθ γ γκ,ic,(tree_on_iff Z real).mpr h⟩
    rcases min γ γp with eq|lt
    · have e := Z.1.eq_of_same_members κ γ eq
      exact KP.mem_irrefl_d K γ (e ▸ γκ)
    · exact KP.mem_irrefl_d K κ ((th.1.mem κθ).transitive γ γκ κ lt)
  · obtain ⟨γ,og,bg⟩ := bproj
    have red := suslin_below_non_suslin Z real ad th dr comp br og bg noD
    exact ⟨red,vp_suslin_reduction_same_cardinal Z real inf' kp' br red⟩

#print axioms vp_suslin_same_cardinal
#print axioms vp_largest_suslin_of_positive_exit
end UltimateL.RouteCol

