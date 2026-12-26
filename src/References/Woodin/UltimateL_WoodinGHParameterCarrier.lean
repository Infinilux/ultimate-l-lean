import UltimateL_WoodinGHParameterGraph

/-! A transitive carrier for the actual parameters R,x,f,g. Its membership code is clopen; its two ordinary trees both use the alphabet ω. -/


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

include real idx ef zw range out law fn read in
set_option maxHeartbeats 3300000 in
theorem gh_parameter_clopen
    (code : ∀ a b c u v, GhCodePair w f g a b c → Rd_entry_d a u F → Rd_entry_d b v F →
        (M.mem c B ↔ M.mem u v)) : GhParameterClopen (M:=M) w R B := by
  intro c cr
  obtain ⟨a,b,af,bf,pair⟩ := gh_unpair_real Z idx (fn0_of_function_l K ((real.2 c).mp cr))
  obtain ⟨u,_,au⟩ := fn.2.2 a ((real.2 a).mpr (fn0_function_l K af))
  obtain ⟨v,vt,bv⟩ := fn.2.2 b ((real.2 b).mpr (fn0_function_l K bf))
  obtain ⟨n,nw,zn,win⟩ := gh_parameter_window Z real.1 zw u
  refine ⟨n,nw,?_⟩
  intro c' cr' near
  obtain ⟨a',b',af',bf',pair'⟩ := gh_unpair_real Z idx (fn0_of_function_l K ((real.2 c').mp cr'))
  obtain ⟨u',_,au'⟩ := fn.2.2 a' ((real.2 a').mpr (fn0_function_l K af'))
  obtain ⟨v',vt',bv'⟩ := fn.2.2 b' ((real.2 b').mpr (fn0_function_l K bf'))
  obtain ⟨left,right⟩ := gh_pair_prefix_components Z idx af bf af' bf'
    (real.1.transitive K n nw) pair pair' near
  have one := gh_parameter_prefix Z real idx ef nw zn ((read a u).mp au).2 ((read a' u').mp au').2 left
  have two := gh_parameter_prefix Z real idx ef nw zn ((read b v).mp bv).2 ((read b' v').mp bv').2 right
  exact (code a b c u v pair au bv).trans ((gh_parameter_member Z real range out law nw win vt vt'
    one two).trans (code a' b' c' u' v' pair' au' bv').symm)

def GhSCSCarrier (w R f g T : M.Domain) : Prop :=
  ∃ P F B, Wc_map_d R P T F ∧
    (∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v)) ∧
    (∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair w f g a b c ∧ M.mem c B) ∧
    GhTwoSuslin Z w R B

include real idx in
set_option maxHeartbeats 4300000 in
theorem gh_parameter_carrier (xr : M.mem x R) :
    ∃ T, M.mem R T ∧ M.mem x T ∧ M.mem f T ∧ M.mem g T ∧ GhSCSCarrier Z w R f g T := by
  obtain ⟨C,E,range,ef,onto,out,_⟩ := gh_parameter_small Z real
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨o,suc,ow⟩ := real.1.1.2 z zw
  have zo : z ≠ o := fun h => KP.mem_irrefl_d K o (h ▸ suc.predecessor_mem)
  obtain ⟨T,F,tr,rt,law,fn,all,read⟩ :=
    gh_parameter_map Z real idx range ef onto zw ow zo suc.predecessor_mem
  obtain ⟨P,B,collapse,edge,graph,sub,code⟩ := gh_parameter_graph Z real idx fn tr all
  have loc := gh_parameter_clopen Z real idx range ef zw out law fn read code
  exact ⟨T,rt,tr R rt x xr,tr R rt f ((real.2 f).mpr (fn0_function_l K idx.fst)),
    tr R rt g ((real.2 g).mpr (fn0_function_l K idx.snd)),
    P,F,B,collapse,edge,graph,gh_parameter_trees Z real sub loc⟩

#print axioms gh_parameter_clopen
#print axioms gh_parameter_carrier
end UltimateL.Intro.RankMarker
