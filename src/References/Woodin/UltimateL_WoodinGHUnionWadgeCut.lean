import UltimateL_WoodinGHUnionDegreeCut
import UltimateL_WoodinGHUnionOldThreshold

/-! The real part of the SCS quotient union is exactly the Wadge cut at its ordinal height. Every boundary set from the marked counterexample has that rank. -/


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
variable (rw : RankedWadge (D:=M) w R Q α G)

include real idx ad dc th un height rw in
theorem gh_union_wadge_iff (hb : Rd_entry_d B ρ G) :
    GhPresented Z w R θ B ↔ M.mem ρ δ :=
  ⟨gh_union_wadge_height Z real idx ad dc th un height rw hb,
    gh_union_wadge_below Z real idx ad dc th un height rw hb⟩

include real idx ad dc th un height rw in
theorem gh_union_wadge_trees (hb : Rd_entry_d B ρ G) :
    GhTwoSuslin Z w R B ↔ M.mem ρ δ :=
  (show GhTwoSuslin Z w R B ↔ GhPresented Z w R θ B from
    ⟨fun s => (gh_martin_two_suslin Z real ad dc th s).1,
      gh_two_suslin_of_presented Z real ad dc th⟩).trans
    (gh_union_wadge_iff Z real idx ad dc th un height rw hb)

include real idx ad dc th un height rw in
theorem gh_union_wadge_class (scs : ∀ Y, M.mem Y H ↔ GhTwoSuslin Z w R Y) :
    WadgeOrdinalCut (D:=M) w R δ H := by
  refine ⟨Q,α,G,rw,fun B => (scs B).trans ⟨fun s => ?_,?_⟩⟩
  · have bq := (rw.1 B).mpr s.1
    obtain ⟨ρ,_,hb⟩ := rw.2.2.1.2.1 B bq
    exact ⟨bq,ρ,(gh_union_wadge_trees Z real idx ad dc th un height rw hb).mp s,hb⟩
  rintro ⟨_,ρ,rd',hb⟩
  exact (gh_union_wadge_trees Z real idx ad dc th un height rw hb).mpr rd'

include real idx ad dc th un height card rw in
theorem gh_union_wadge_boundary (finite : Fseq_space_d J w w I)
    (first : ∀ Y, M.MemberSubset Y R →
      (GhPresented Z w R θ Y ↔ ¬ GhSignedReducible Z R I D Y))
    (hd : Rd_entry_d D ρ G) : ρ = δ := by
  obtain ⟨dq,ra⟩ := rw.2.2.1.bound_l hd
  have dr := (rw.1 _).mp dq
  rcases KP.ordinal_trichotomy_l K (rw.2.1.mem ra) card.1 with eq|lt|lt
  · exact eq
  · have refl := (gh_signed_iff_either_reduces Z real finite dr).mpr (either_reduces_refl Z real)
    exact ((first D dr).mp (gh_union_wadge_below Z real idx ad dc th un height rw hd lt) refl).elim
  have da := rw.2.1.transitive _ ra _ lt
  obtain ⟨A,aq,ha⟩ := rw.2.2.2.1 δ da
  have strict := (rw.2.2.2.2 A aq D dq δ da ρ ra ha hd).mpr lt
  have pres := (first _ ((rw.1 _).mp aq)).mpr (gh_not_reverse_of_wadge_strict Z real finite dr strict)
  exact (KP.mem_irrefl_d K δ (gh_union_wadge_height Z real idx ad dc th un height rw ha pres)).elim

include un height card in
set_option maxHeartbeats 2900000 in
theorem gh_union_indexed_wadge (gap : GhIndexedGap Z w R θ I x f g) :
    ∃ H Q α G D, (∀ B, M.mem B H ↔ GhTwoSuslin Z w R B) ∧
      WadgeOrdinalCut (D:=M) w R δ H ∧ Od_d (M:=M) H ∧
      RankedWadge (D:=M) w R Q α G ∧ M.mem δ α ∧ M.mem D Q ∧ Rd_entry_d D δ G ∧
      (∀ B, M.mem B H ↔ M.MemberSubset B R ∧ WadgeStrict w R B D) ∧
      (∀ (φ : Formula 1 2) (cl : φ.FreeClosed) E, M.MemberSubset E R →
        Rt_truth_d E R (ghTraceReal φ cl) (fun j => [x,f,g].get j) →
        ∀ ρ, Rd_entry_d E ρ G → M.MemberSubset δ ρ) := by
  obtain ⟨Q,pow⟩ := ZF.exists_powerSet Z R
  obtain ⟨α,G,rw⟩ := ranked_wadge_of_internal_minima Z gap.real
    (unary_wadge_semilinearity_of_ad Z gap.real gap.ad) pow
    (gh_wadge_minimal_of_degree_minimum Z gap.real gap.finite pow gap.minimum)
  obtain ⟨H,scs⟩ := gh_old_scs_pointclass Z gap.real gap.ad gap.dc gap.theta
  have cut := gh_union_wadge_class Z gap.real gap.idx gap.ad gap.dc gap.theta un height rw scs
  have lower (φ : Formula 1 2) (cl : φ.FreeClosed) E (_ : M.MemberSubset E R)
      (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun j => [x,f,g].get j))
      ρ (he : Rd_entry_d E ρ G) : M.MemberSubset δ ρ := by
    have ra := (rw.2.2.1.bound_l he).2
    rcases KP.ordinal_trichotomy_l K card.1 (rw.2.1.mem ra) with eq|lt|lt
    · exact eq ▸ fun _ => id
    · exact (rw.2.1.mem ra).transitive.memberSubset lt
    exact (gap.miss ⟨φ,cl,E,yes,gh_union_wadge_below Z gap.real gap.idx gap.ad gap.dc
      gap.theta un height rw he lt⟩).elim
  obtain ⟨E,er,pass⟩ := gap.start
  obtain ⟨ε,ea,he⟩ := rw.2.2.1.2.1 E ((pow E).mpr er)
  have le := lower decode decode_closed E er pass ε he
  have da : M.mem δ α := by
    rcases KP.ordinal_trichotomy_l K card.1 (rw.2.1.mem ea) with eq|lt|lt
    · exact eq.symm ▸ ea
    · exact rw.2.1.transitive _ ea _ lt
    exact (KP.mem_irrefl_d K ε (le _ lt)).elim
  obtain ⟨D,dq,hd⟩ := rw.2.2.2.1 δ da
  refine ⟨H,Q,α,G,D,scs,cut,od_of_wadge_ordinal_cut Z gap.real card.1 cut,rw,da,dq,hd,?_,lower⟩
  intro B
  rw [scs B]
  by_cases br : M.MemberSubset B R
  · have bq := (pow B).mpr br
    obtain ⟨ρ,ra,hb⟩ := rw.2.2.1.2.1 B bq
    rw [and_iff_right br,rw.2.2.2.2 B bq D dq ρ ra δ da hb hd]
    exact gh_union_wadge_trees Z gap.real gap.idx gap.ad gap.dc gap.theta un height rw hb
  exact iff_of_false (fun h => br h.1) (fun h => br h.1)

#print axioms gh_union_wadge_iff
#print axioms gh_union_wadge_trees
#print axioms gh_union_wadge_class
#print axioms gh_union_wadge_boundary
#print axioms gh_union_indexed_wadge
end UltimateL.Intro.RankMarker
