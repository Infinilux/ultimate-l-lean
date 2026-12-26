import UltimateL_WoodinGHBlockJoin
import UltimateL_WoodinGHClubQuotient

/-! # The weak partition input, in its binary club formulation

Only binary subsets of correct assignments on small well-orders are
tested. The derivation of this property at suitable cardinals is not
part of these ZF implications. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def GhWeakPartition (ω κ : M.Domain) : Prop :=
  ∀ A R X θ, M.mem θ κ → M.CardinalLessOrEqual J A θ → M.IsSetCodedWellOrder J R A →
    GhCorrectSpace (M := M) ω κ A R X → ∀ D, M.MemberSubset D X →
      ∃ C, Oc_club_d κ C ∧ ∃ p : Prop, ∀ a, M.mem a X → GhInside a C → (M.mem a D ↔ p)

variable {ω κ θ A R X : M.Domain} (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (reg : M.IsRegularCardinal J κ) (weak : GhWeakPartition Z ω κ)
    (tk : M.mem θ κ) (small : M.CardinalLessOrEqual J A θ)
    (order : M.IsSetCodedWellOrder J R A) (space : GhCorrectSpace (M := M) ω κ A R X)

include hw wk reg weak tk small order space in
theorem gh_weak_pairs : GhPairPartition (M := M) κ X := by
  intro E
  obtain ⟨e,empty,ew⟩ := hw.1.1
  obtain ⟨l,sl,lw⟩ := hw.1.2 e ew
  obtain ⟨B,sb,bw⟩ := hw.1.2 l lw
  have two u : M.mem u B ↔ u = e ∨ u = l := by
    constructor
    · intro ub
      rcases (sb u).mp ub with ul | eq
      · exact .inl (Z.1.eq_of_same_members u e (((sl u).mp ul).resolve_left (empty u)))
      · exact .inr (Z.1.eq_of_same_members u l eq)
    · rintro (rfl | rfl)
      · exact (sb _).mpr (.inl sl.predecessor_mem)
      · exact sb.predecessor_mem
  obtainₛ P,prod := ⟪A × B⟫ using J
  have ow := hw.isOrdinal K
  obtain ⟨ν,vk,pv⟩ := gh_blocks_small Z hw wk reg.isCardinal.1 tk small
    (ow.transitive.memberSubset bw) prod
  obtain ⟨S,wo,lex⟩ := gh_block_order Z order (ow.mem bw) prod
  obtain ⟨Y,ys⟩ := gh_correct_space Z ω κ P S
  obtainₛ D,h := ⟪c ∈ Y | ∃ a ∈ X, ∃ b ∈ X, GhBlock(c,e,a) ∧ GhBlock(c,l,b) ∧
    rd_entry0_sat_l(a,b,E)⟫
  obtain ⟨C,hc,p,color⟩ := weak P S Y ν vk pv wo ys D (fun c h' => ((h c).mp h').1)
  refine ⟨C,hc,p,?_⟩
  intro a b z ax bx ac bc _ az bz
  have ga := (space a).mp ax
  have gb := (space b).mp bx
  obtain ⟨c,gc,cc,ca,cb⟩ := gh_join_correct Z prod two sl.predecessor_mem lex reg.isCardinal.1 ga gb az bz ac bc
  have cy := (ys c).mpr gc
  refine Iff.trans ?_ (color c cy cc)
  constructor
  · exact fun ab => (h c).mpr ⟨cy,a,ax,b,bx,ca,cb,ab⟩
  · intro cd
    obtain ⟨_,a',ax',b',bx',ca',cb',ab⟩ := (h c).mp cd
    obtain rfl := gh_block_unique Z ga.1 ((space a').mp ax').1 ca ca'
    obtain rfl := gh_block_unique Z gb.1 ((space b').mp bx').1 cb cb'
    exact ab

include hw wk reg weak tk small order space in
theorem gh_weak_all_colors : GhPartition (M := M) κ X :=
  gh_small_correct_partition Z hw wk reg tk small order space
    (gh_weak_pairs Z hw wk reg weak tk small order space)

include hw wk reg weak tk small order in
theorem gh_weak_measure (active : ∃ i, M.mem i A) :
    ∃ X U, GhCorrectSpace (M := M) ω κ A R X ∧ GhClubMeasure κ X U ∧
      Maximal_d (ℳ := M) X U ∧ Ed_complete_d κ X U ∧ Ed_nonprincipal_d U := by
  obtain ⟨X,xs⟩ := gh_correct_space Z ω κ A R
  obtain ⟨a,ax,_⟩ := gh_small_correct_rich Z hw wk reg tk small order xs κ
    (oc_self_club_l reg.isLimitOrdinal)
  obtain ⟨U,h⟩ := gh_correct_measure Z reg xs ⟨a,ax⟩ hw wk
    (gh_weak_all_colors Z hw wk reg weak tk small order xs) active
  exact ⟨X,U,xs,h⟩

include hw wk reg weak tk small order in
theorem gh_weak_quotient {D U t ν : M.Domain} (dc : Dc_d J ω)
    (vk : M.mem ν κ) (support : M.CardinalLessOrEqual J D ν) (idx : Fn0_d D A t)
    (ultra : Maximal_d (ℳ := M) D U) (cc : Cc_d ω D U) :
    ∃ X G δ q F V, GhCorrectSpace (M := M) ω κ A R X ∧
      Rq_ordinal_quotient_d Z D κ U G δ q ∧ Fn0_d X δ F ∧
      (∀ a y, Rd_entry_d a y F ↔ M.mem a X ∧ ∃ g, Cp0_d D A κ t a g ∧ Rd_entry_d g y q) ∧
      GhClubImage κ X δ F V ∧ Maximal_d (ℳ := M) δ V ∧ Ed_complete_d κ δ V ∧
      Ed_nonprincipal_d V := by
  obtain ⟨G,δ,q,quot⟩ := rq_ordinal_quotient_l Z hw dc reg.isCardinal.1 ⟨ω,wk⟩ ultra cc
  obtain ⟨X,xs⟩ := gh_correct_space Z ω κ A R
  obtain ⟨α,e,ak,_,bij⟩ := ZF.small_enumeration_l J Z reg.isCardinal vk support
  obtain ⟨F,V,h⟩ := gh_quotient_measure Z reg ak bij.1.1 bij.2 ultra quot idx hw wk
    (fun a ha => ((xs a).mp ha).1) (gh_small_correct_rich Z hw wk reg tk small order xs)
    (gh_weak_all_colors Z hw wk reg weak tk small order xs)
  exact ⟨X,G,δ,q,F,V,xs,quot,h⟩

#print axioms gh_weak_pairs
#print axioms gh_weak_all_colors
#print axioms gh_weak_measure
#print axioms gh_weak_quotient
end UltimateL.Intro.RankMarker
