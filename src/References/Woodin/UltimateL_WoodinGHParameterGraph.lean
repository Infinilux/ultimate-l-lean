import UltimateL_WoodinGHParameterMember

/-! Pull back membership along a surjection, preserving every representative. A code real is accepted exactly when its two literal values form an edge. -/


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

include real idx fn in
set_option maxHeartbeats 2700000 in
theorem gh_parameter_graph (tr : M.TransitiveSet T) (all : M.IsSetSurjectiveOnto J F R T) :
    ∃ P B, Wc_map_d R P T F ∧
      (∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v)) ∧
      (∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair w f g a b c ∧ M.mem c B) ∧
      M.MemberSubset B R ∧
      ∀ a b c u v, GhCodePair w f g a b c → Rd_entry_d a u F → Rd_entry_d b v F →
        (M.mem c B ↔ M.mem u v) := by
  obtainₛ P,_rel,read := ⟪a,b ∈ R | ∃ u v, rd_entry0_sat_l(a,u,F) ∧
    rd_entry0_sat_l(b,v,F) ∧ u ∈ v⟫ using J
  obtainₛ B,code := ⟪c ∈ R | ∃ a b, GhCodePair(w,f,g,a,b,c) ∧ rd_entry0_sat_l(a,b,P)⟫
  have rf d (dr : M.mem d R) := fn0_of_function_l K ((real.2 d).mp dr)
  have edge a b u v (au : Rd_entry_d a u F) (bv : Rd_entry_d b v F) :
      Rd_entry_d a b P ↔ M.mem u v := by
    refine ⟨?_,fun uv => (read a b).mpr
      ⟨fn.input_mem_of_pairMember au,fn.input_mem_of_pairMember bv,u,v,au,bv,uv⟩⟩
    intro ab
    obtain ⟨_,_,x,y,ax,by',xy⟩ := (read a b).mp ab
    obtain rfl := fn.1.2 a u x au ax
    obtain rfl := fn.1.2 b v y bv by'
    exact xy
  have exactCode a b c (ar : M.mem a R) (br : M.mem b R) (ab : GhCodePair w f g a b c) :
      M.mem c B ↔ Rd_entry_d a b P := by
    refine ⟨?_,fun h => (code c).mpr ⟨(real.2 c).mpr (fn0_function_l K ab.1),a,b,ab,h⟩⟩
    intro cb
    obtain ⟨_,x,y,xy,hit⟩ := (code c).mp cb
    obtain ⟨xr,yr,_⟩ := (read x y).mp hit
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf _ ar) (rf _ br) (rf _ xr) (rf _ yr) ab xy
    exact hit
  refine ⟨P,B,⟨tr,fn0_of_function_l K fn,all,?_⟩,edge,?_,fun c h => ((code c).mp h).1,?_⟩
  · intro a _ v _ av u ut
    constructor
    · intro uv
      obtain ⟨b,br,bu⟩ := all u ut
      exact ⟨b,br,(edge b a u v bu av).mpr uv,bu⟩
    rintro ⟨b,_,ba,bu⟩
    exact (edge b a u v bu av).mp ba
  · intro a b
    constructor
    · intro h
      obtain ⟨ar,br,_⟩ := (read a b).mp h
      obtain ⟨c,ab⟩ := gh_codePair_exists Z real.1 idx (rf _ ar) (rf _ br)
      exact ⟨ar,br,c,ab,(exactCode a b c ar br ab).mpr h⟩
    rintro ⟨ar,br,c,ab,cb⟩
    exact (exactCode a b c ar br ab).mp cb
  intro a b c u v ab au bv
  exact (exactCode a b c (fn.input_mem_of_pairMember au) (fn.input_mem_of_pairMember bv) ab).trans
    (edge a b u v au bv)

#print axioms gh_parameter_graph
end UltimateL.Intro.RankMarker
