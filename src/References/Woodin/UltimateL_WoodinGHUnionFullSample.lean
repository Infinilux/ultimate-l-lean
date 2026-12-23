import UltimateL_WoodinGHUnionRealVote

/-! One countable sample contains all ordinal-definable reals in any full real model with AD. Countable choice for arbitrary sets is not assumed. -/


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

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}


variable (rcc : Rcc_d J w R)

include real ad rcc in
set_option maxHeartbeats 2200000 in
theorem gh_union_od_sample :
    ∃ S, M.MemberSubset S R ∧
      (∃ g, Fn0_d w S g ∧ M.IsSetSurjectiveOnto J g w S) ∧
      ∀ x, M.mem x R → Od_d x → M.mem x S := by
  obtain ⟨D,U,_,ultra,cc,fine,C,cu,count⟩ := gh_union_fine_martin Z real ad rcc
  apply Classical.byContradiction
  intro no
  obtainₛ (point) F,ff,read := ⟪S ∈ C ↦ x ∈ R | x ∈ R ∧ Od_d(x) ∧ x ∉ S ∧
    ∀ y ∈ R, Od_d(y) → y ∉ S → x = y ∨ Od_lt_d(x,y)⟫ using J
  case total =>
    intro S sc
    obtainₛ P,p := ⟪x ∈ R | Od_d(x) ∧ x ∉ S⟫ using J
    have ne : ∃ x, M.mem x P := by
      obtain ⟨sr,sz⟩ := count S sc
      exact Classical.byContradiction fun miss => no ⟨S,sr,sz,fun x xr ox =>
        Classical.byContradiction fun xs => miss ⟨x,(p x).mpr ⟨xr,ox,xs⟩⟩⟩
    obtain ⟨x,xp,least⟩ := od_lt_least_l J Z (A:=P) (fun a h => ((p a).mp h).2.1) ne
    obtain ⟨xr,ox,xs⟩ := (p x).mp xp
    exact ⟨x,xr,ox,xs,fun y yr oy ys => least y ((p y).mpr ⟨yr,oy,ys⟩)⟩
  case unique =>
    rintro _ _ x y ⟨xr,ox,xs,lx⟩ ⟨yr,oy,ys,ly⟩
    rcases lx y yr oy ys with eq|lt
    · exact eq
    rcases ly x xr ox xs with eq|gt
    · exact eq.symm
    exact (od_lt_irrefl_l J Z x (od_lt_trans_l J Z lt gt)).elim
  obtain ⟨x,B,bu,hit⟩ := gh_union_real_vote Z real ultra cc cu ff
  obtain ⟨a,ab⟩ := ultra.2.1 B bu
  obtain ⟨A,au,all⟩ := fine x (ff.output_mem_of_pairMember (hit a ab).2)
  obtain ⟨L,lu,lb,la⟩ := ultra.1.2.2.2 B A bu au
  obtain ⟨S,sl⟩ := ultra.2.1 L lu
  exact ((read S x).mp (hit S (lb S sl)).2).2.2.2.1 (all S (la S sl))

#print axioms gh_union_od_sample
end UltimateL.Intro.RankMarker
