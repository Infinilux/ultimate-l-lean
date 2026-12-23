import UltimateL_WoodinGHUnionMapTest

/-! The real comparison test reads exactly continuous reducibility between sections, including the empty section. -/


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

variable (resp : GhResponses (M:=M) w R L) (total : GhTotalResponses (M:=M) R L)

include Z resp total in
set_option maxHeartbeats 1850000 in
theorem gh_union_reduction_iff (ca : GhIndexCell (M:=M) R P a A)
    (cb : GhIndexCell (M:=M) R P b B) :
    GhUnionReduction (M:=M) w R L P a b ↔ Reduces (M:=M) w R A B := by
  have eq x y (xr : M.mem x R) (yr : M.mem y R) :
      (M.mem x A ↔ M.mem y B) ↔ (Rd_entry_d a x P ↔ Rd_entry_d b y P) := by
    rw [ca x,cb y,and_iff_right xr,and_iff_right yr]
  constructor
  · rintro ⟨c,cr,cont,hit⟩
    obtainₛ (point) h,hf,law := ⟪x ∈ R ↦ y ∈ R | y ∈ R ∧ GhRun(L,c,x,y)⟫ using J
    case total =>
      intro x xr
      obtain ⟨y,yr,xy,_⟩ := total _ cr x xr
      exact ⟨y,yr,xy⟩
    case unique =>
      rintro x xr y u ⟨yr,xy⟩ ⟨ur,xu⟩
      obtain ⟨_,_,_,one⟩ := total _ cr x xr
      exact (one _ yr xy).symm.trans (one _ ur xu)
    refine ⟨h,⟨fn0_of_function_l K hf,?_⟩,?_⟩
    · intro x xr y yr xy i iw
      obtain ⟨n,nw,get⟩ := cont x xr y yr ((law _ _).mp xy).2.2 i iw
      exact ⟨n,nw,fun u ur v vr uv => get u ur v vr ((law _ _).mp uv).2.2⟩
    exact fun x xr y yr xy => (eq x y xr yr).mpr (hit x xr y yr ((law _ _).mp xy).2.2)
  rintro ⟨h,m,yes⟩
  obtain ⟨c,cr,run⟩ := resp h m
  refine ⟨c,cr,?_,?_⟩
  · intro x xr y yr xy i iw
    obtain ⟨n,nw,get⟩ := m.2 x xr y yr ((run _ _ xr yr).mp xy) i iw
    exact ⟨n,nw,fun u ur v vr uv => get u ur v vr ((run _ _ ur vr).mp uv)⟩
  exact fun x xr y yr xy => (eq x y xr yr).mp (yes x xr y yr ((run _ _ xr yr).mp xy))

def GhUnionStrict (w R L P a b : M.Domain) : Prop :=
  GhUnionReduction (M:=M) w R L P a b ∧ ¬ GhUnionReduction (M:=M) w R L P b a

include Z resp total in
theorem gh_union_strict_iff (ca : GhIndexCell (M:=M) R P a A)
    (cb : GhIndexCell (M:=M) R P b B) :
    GhUnionStrict (M:=M) w R L P a b ↔ WadgeStrict (D:=M) w R A B :=
  and_congr (gh_union_reduction_iff Z resp total ca cb)
    (not_congr (gh_union_reduction_iff Z resp total cb ca))

include real ad dc th in
theorem gh_union_strict_pc (ev : GhResponseTest Z w R θ L)
    (ep : GhBinaryTest Z w R θ (fun x y => Rd_entry_d x y P)) :
    GhBinaryTest Z w R θ (GhUnionStrict (M:=M) w R L P) := by
  intro a b na nb
  exact gh_pc_and Z real ad dc th (gh_union_reduction_pc Z real ad dc th @ev @ep na nb)
    (gh_pc_not Z real ad dc th (gh_union_reduction_pc Z real ad dc th @ev @ep nb na))

#print axioms gh_union_reduction_iff
#print axioms gh_union_strict_iff
#print axioms gh_union_strict_pc
end UltimateL.Intro.RankMarker
