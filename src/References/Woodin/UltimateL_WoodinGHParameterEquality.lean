import UltimateL_WoodinGHParameterApart
import UltimateL_WoodinGHParameterLaw

/-! Both sides of equality of names are ordinary projections. This supplies the equivalence relation of the quotient separately from its membership relation. -/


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

variable (range : GhDigitRange (M:=M) w C) (ef : Fn0_d w C E)
  (onto : M.IsSetSurjectiveOnto J E w C)
  (zw : M.mem z w) (ow : M.mem o w) (zo : z ≠ o)

variable (out : ∀ x, M.mem x R → ¬ M.mem x C)
  (law : ∀ u, M.mem u T ↔ u = R ∨ M.mem u R ∨ M.mem u C)
  (fn : M.IsSetFunctionFromTo J F R T)
  (read : ∀ x u, Rd_entry_d x u F ↔ M.mem x R ∧ GhParameterName (M:=M) w R f g E z o x u)

include real idx ef zw fn read in
set_option maxHeartbeats 3100000 in
theorem gh_parameter_equality :
    ∃ D, GhTwoSuslin Z w R D ∧
      ∀ a b c u v, GhCodePair w f g a b c → Rd_entry_d a u F → Rd_entry_d b v F →
        (M.mem c D ↔ u = v) := by
  obtainₛ D,test := ⟪c ∈ R | ∃ a b u, GhCodePair(w,f,g,a,b,c) ∧
    rd_entry0_sat_l(a,u,F) ∧ rd_entry0_sat_l(b,u,F)⟫ using J
  have rf d (dr : M.mem d R) := fn0_of_function_l K ((real.2 d).mp dr)
  have code a b c u v (pair : GhCodePair w f g a b c)
      (au : Rd_entry_d a u F) (bv : Rd_entry_d b v F) : M.mem c D ↔ u = v := by
    constructor
    · intro cd
      obtain ⟨_,x,y,d,xy,xd,yd⟩ := (test c).mp cd
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx
        (rf _ (fn.input_mem_of_pairMember au)) (rf _ (fn.input_mem_of_pairMember bv))
        (rf _ (fn.input_mem_of_pairMember xd)) (rf _ (fn.input_mem_of_pairMember yd)) pair xy
      exact (fn.1.2 _ _ _ au xd).trans (fn.1.2 _ _ _ bv yd).symm
    rintro rfl
    exact (test c).mpr ⟨(real.2 c).mpr (fn0_function_l K pair.1),a,b,u,pair,au,bv⟩
  have loc := gh_parameter_unequal Z real idx ef zw fn read code
  have sub : M.MemberSubset D R := fun x xd => ((test x).mp xd).1
  have ord := real.1.isOrdinal K
  obtainₛ N,comp := ⟪x ∈ R | x ∉ D⟫
  refine ⟨D,⟨sub,N,w,w,comp,ord,gh_parameter_closed_tree Z real sub loc,ord,
    gh_parameter_open_tree Z real ?_⟩,code⟩
  intro x xn
  obtain ⟨xr,out⟩ := (comp x).mp xn
  obtain ⟨n,nw,avoid⟩ := loc x xr out
  exact ⟨n,nw,fun y yr near => (comp y).mpr ⟨yr,avoid y yr near⟩⟩

def GhSCSPresentation (w R f g T : M.Domain) : Prop :=
  ∃ F D B, M.TransitiveSet T ∧ M.IsSetFunctionFromTo J F R T ∧ M.IsSetSurjectiveOnto J F R T ∧
    GhTwoSuslin Z w R D ∧ GhTwoSuslin Z w R B ∧
    ∀ a b c u v, GhCodePair w f g a b c → Rd_entry_d a u F → Rd_entry_d b v F →
      (M.mem c D ↔ u = v) ∧ (M.mem c B ↔ M.mem u v)

include real idx in
set_option maxHeartbeats 3400000 in
theorem gh_parameter_presentation (xr : M.mem x R) :
    ∃ T, M.mem R T ∧ M.mem x T ∧ M.mem f T ∧ M.mem g T ∧ GhSCSPresentation Z w R f g T := by
  obtain ⟨C,E,range,ef,onto,out,_⟩ := gh_parameter_small Z real
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨o,suc,ow⟩ := real.1.1.2 z zw
  have zo : z ≠ o := fun h => KP.mem_irrefl_d K o (h ▸ suc.predecessor_mem)
  obtain ⟨T,F,tr,rt,law,fn,all,read⟩ :=
    gh_parameter_map Z real idx range ef onto zw ow zo suc.predecessor_mem
  obtain ⟨_,B,_,_,_,sub,code⟩ := gh_parameter_graph Z real idx fn tr all
  have loc := gh_parameter_clopen Z real idx range ef zw out law fn read code
  obtain ⟨D,sus,eq⟩ := gh_parameter_equality Z real idx ef zw fn read
  exact ⟨T,rt,tr R rt x xr,tr R rt f ((real.2 f).mpr (fn0_function_l K idx.fst)),
    tr R rt g ((real.2 g).mpr (fn0_function_l K idx.snd)),F,D,B,tr,fn,all,sus,
    gh_parameter_trees Z real sub loc,fun a b c u v ab au bv =>
      ⟨eq a b c u v ab au bv,code a b c u v ab au bv⟩⟩

#print axioms gh_parameter_equality
#print axioms gh_parameter_presentation
end UltimateL.Intro.RankMarker
