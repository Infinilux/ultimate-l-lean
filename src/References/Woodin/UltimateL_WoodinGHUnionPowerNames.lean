import UltimateL_WoodinGHUnionAdjoin
import UltimateL_WoodinGHRankRow

/-! The internal coding lemma gives names for all subsets of a measured ordinal. The same names for the ordinals support both ordinal comparison and subset membership. -/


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

def GhUnionEval (G L x y : M.Domain) : Prop :=
  ∃ A i, Rd_entry_d x A L ∧ Rd_entry_d y i G ∧ M.mem i A

include real ad dc th in
set_option maxHeartbeats 4200000 in
theorem gh_union_power_names (ok : M.IsOrdinal κ) (norm : GhPresentedNorm Z w R θ κ)
    (power : M.IsPowerSetOf X κ) :
    ∃ G L, M.IsSetFunctionFromTo J G R κ ∧ M.IsSetSurjectiveOnto J G R κ ∧
      M.IsSetFunctionFromTo J L R X ∧ M.IsSetSurjectiveOnto J L R X ∧
      GhBinaryTest Z w R θ (GhRankLt (M:=M) κ G) ∧ GhBinaryTest Z w R θ (GhUnionEval (M:=M) G L) := by
  obtain ⟨F,Y,fn,onto,pres,test⟩ := norm
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  have rr {u} (h : Fn0_d w w u) := (real.2 u).mpr (fn0_function_l K h)
  have cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) κ F) := by
    apply gh_pc_binary Z real ad dc th co
    exact ⟨Y,pres,fun t tf => test t (rr tf) _ (rr (co.1.2.2 t tf))
      _ (rr (co.2.1.2.2 t tf)) (spl t tf)⟩
  obtain ⟨G,lift⟩ := gh_rank_lift Z real co spl fn onto
  have gc : GhBinaryTest Z w R θ (GhRankLt (M:=M) κ G) :=
    gh_pc_lifted_rank Z real co spl @cmp lift
  obtain ⟨D,op,cover⟩ := gh_pc_coding Z real ad dc th ok lift.1 @gc lift.2.1
  obtain ⟨a,b,_,_,tags⟩ := gh_tags Z real
  obtainₛ (point) H,hf,idlaw := ⟪i ∈ κ ↦ j ∈ κ | GhEqual(j,i)⟫ using J
  case value => exact fun i hi => ⟨i,hi,rfl,fun _ h => h.symm⟩
  have inj : M.IsSetInjectionFromTo J H κ κ := ⟨hf,fun i j v h k =>
    ((idlaw _ _).mp h).2.symm.trans ((idlaw _ _).mp k).2⟩
  obtain ⟨L,lf,chart⟩ := gh_program_chart Z w R κ H G D a
  have sur : M.IsSetSurjectiveOnto J L R X := fun S h =>
    gh_program_onto_injection Z real lift cover tags.ar tags.br tags.ab inj chart S ((power S).mp h)
  have ev p A (pa : Rd_entry_d p A L) (i : M.Domain) : M.mem i A ↔ M.mem i κ ∧ GhMarkedRow Z w R G D a p i := by
    rw [((chart p A).mp pa).2 i]
    apply and_congr_right
    intro ih
    constructor
    · rintro ⟨j,ij,hit⟩
      exact ((idlaw _ _).mp ij).2 ▸ hit
    exact fun hit => ⟨i,(idlaw _ _).mpr ⟨ih,rfl⟩,hit⟩
  have total p (pr : M.mem p R) : ∃ A, M.mem A X ∧ Rd_entry_d p A L := by
    obtainₛ A,law := ⟪i ∈ κ | ∃ j, rd_entry0_sat_l(i,j,H) ∧ GhMarkedRow(w,R,G,D,a,p,j)⟫
    exact ⟨A,(power A).mpr fun _ h => ((law _).mp h).1,(chart _ _).mpr ⟨pr,law⟩⟩
  have funL : M.IsSetFunctionFromTo J L R X := by
    refine ⟨lf,?_,total⟩
    intro p
    constructor
    · intro pr
      obtain ⟨A,_,pa⟩ := total _ pr
      exact ⟨A,pa⟩
    rintro ⟨A,pa⟩
    exact ((chart p A).mp pa).1
  refine ⟨G,L,lift.1,lift.2.1,funL,sur,@gc,?_⟩
  obtain ⟨B,bp,read⟩ := gh_pc_marked_row Z real ad dc th co spl ok lift @op @gc a
  apply gh_pc_binary Z real ad dc th co
  refine ⟨B,bp,?_⟩
  intro t tf
  obtain ⟨A,_,la⟩ := funL.2.2 _ (rr (co.1.2.2 t tf))
  obtain ⟨i,ik,ri⟩ := lift.1.2.2 _ (rr (co.2.1.2.2 t tf))
  apply (read t (rr tf) _ _ (rr (co.2.1.2.2 t tf)) (spl t tf) i ri).trans
  constructor
  · exact fun h => ⟨A,i,la,ri,(ev _ _ la i).mpr ⟨ik,h⟩⟩
  rintro ⟨C,j,lc,rj,jc⟩
  obtain rfl := lf.2 _ _ _ la lc
  obtain rfl := lift.1.1.2 _ _ _ ri rj
  exact ((ev _ _ la _).mp jc).2

#print axioms gh_union_power_names
end UltimateL.Intro.RankMarker
