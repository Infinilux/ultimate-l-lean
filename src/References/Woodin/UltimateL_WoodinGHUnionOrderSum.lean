import UltimateL_WoodinGHUnionOrderClean

/-! The supremum of an SCS family of ordinal prewellorders has one SCS presentation. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

variable (height : GhUnionHeight (M:=M) U δ) (card : M.IsCardinal J δ)

include real idx ad dc th un height card in
set_option maxHeartbeats 5000000 in
theorem gh_union_order_sum (cmp : GhUnionTriple Z w R θ (GhUnionOrder Z w R P))
    (total : ∀ d, M.mem d R → ∃ η F, GhUnionRanking Z w R P d η F) :
    ∃ β, M.mem β δ ∧ ∀ i, M.mem i β ↔
      ∃ d, M.mem d R ∧ ∃ η F, GhUnionRanking Z w R P d η F ∧ M.mem i η := by
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  obtain ⟨H,pr,cover⟩ := gh_union_pair_cover Z real ad dc th @cmp
  have rr {v} (h : Fn0_d w w v) := (real.2 v).mpr (fn0_function_l K h)
  have rf v (h : M.mem v R) := fn0_of_function_l K ((real.2 v).mp h)
  obtainₛ β,cut := ⟪i ∈ δ | ∃ d ∈ R, ∃ η F, GhUnionRanking(w,R,P,d,η,F) ∧ i ∈ η⟫
  have law i : M.mem i β ↔ ∃ d, M.mem d R ∧ ∃ η F, GhUnionRanking Z w R P d η F ∧ M.mem i η := by
    refine (cut i).trans (and_iff_right_of_imp ?_)
    rintro ⟨d,dr,η,F,rank,ie⟩
    exact card.1.transitive _ (gh_union_rank_length Z real idx ad dc th un height @cmp dr rank) _ ie
  have ord : M.IsOrdinal β := by
    apply card.1.of_transitive_subset fun i ib => ((cut _).mp ib).1
    intro i ib j ji
    obtain ⟨d,dr,η,F,rank,ie⟩ := (law _).mp ib
    exact (law j).mpr ⟨d,dr,η,F,rank,rank.1.transitive i ie j ji⟩
  obtainₛ (point) T,fn,read := ⟪p ∈ R ↦ i ∈ β | ∃ d ∈ R, ∃ x ∈ R, GhSplit(w,p,d,x) ∧
    ∃ η F, GhUnionRanking(w,R,P,d,η,F) ∧ rd_entry0_sat_l(x,i,F)⟫ using J
  case value =>
    intro p pp
    have pf := rf p pp
    have dr := rr (co.1.2.2 p pf)
    have xr := rr (co.2.1.2.2 p pf)
    obtain ⟨η,F,rank⟩ := total _ dr
    obtain ⟨i,ie,xi⟩ := rank.2.1.2.2 _ xr
    refine ⟨i,(law i).mpr ⟨_,dr,η,F,rank,ie⟩,⟨_,dr,_,xr,spl p pf,η,F,rank,xi⟩,?_⟩
    rintro j ⟨d,_,x,_,sp,ν,G,rank',xj⟩
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl _ pf) sp
    exact gh_union_rank_unique Z cover dr rank rank' xi xj
  have onto : M.IsSetSurjectiveOnto J T R β := by
    intro i ib
    obtain ⟨d,dr,η,F,rank,ie⟩ := (law i).mp ib
    obtain ⟨x,xr,xi⟩ := rank.2.2.1 i ie
    obtain ⟨p,pp,sp⟩ := gh_split_pair Z real dr xr
    exact ⟨p,pp,(read p i).mpr ⟨pp,d,dr,x,xr,sp,η,F,rank,xi⟩⟩
  let test a b := GhUnionCompare Z w R P H (l a) (l b) (r a) (r b)
  have pc : GhBinaryTest Z w R θ test := by
    intro a b na nb
    have h := gh_union_compare_pc Z real ad dc th @cmp @pr (gh_real_comp Z real co.1 na)
      (gh_real_comp Z real co.1 nb) (gh_real_comp Z real co.2.1 na) (gh_real_comp Z real co.2.1 nb)
    exact h
  refine ⟨β,(height _).mpr ⟨gh_union_carrier_member Z real idx ad dc un ?_,ord⟩,law⟩
  apply gh_union_of_binary Z real idx ad dc th ord.transitive fn onto (test:=test) @pc
  intro a b i j ai bj
  obtain ⟨ar,d,dr,x,_,sp,η,F,left,xi⟩ := (read a i).mp ai
  obtain ⟨br,e,_,y,_,sq,ν,G,right,yj⟩ := (read b j).mp bj
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl _ (rf a ar)) sp
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl _ (rf b br)) sq
  exact gh_union_compare_iff Z left right cover dr xi yj

include real idx ad dc th un height card in
theorem gh_union_uniform_bound (ep : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P)) :
    ∃ β, M.mem β δ ∧ ∀ d, M.mem d R → ∀ η F, GhUnionRanking Z w R P d η F → M.MemberSubset η β := by
  obtain ⟨Q,cmp,all,keep⟩ := gh_union_order_clean Z real ad dc th @ep
  obtain ⟨β,bd,law⟩ := gh_union_order_sum Z real idx ad dc th un height card @cmp all
  exact ⟨β,bd,fun d dr η F rank i ie => (law i).mpr ⟨d,dr,η,F,keep d dr η F rank,ie⟩⟩

#print axioms gh_union_order_sum
#print axioms gh_union_uniform_bound
end UltimateL.Intro.RankMarker
