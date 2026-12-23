import UltimateL_WoodinGHUnionMartinLaw
import UltimateL_WoodinGHCardinalQuotientNorm

/-! Internal transitive carriers from arbitrary presented membership tests. Equality of names is recovered by extensionality, including for carriers with no literal reals. Hence the whole union is independent of the chosen pairing indices. -/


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

include real idx ad dc th in
theorem gh_union_paired {test : M.Domain → M.Domain → Prop}
    (pr : GhBinaryTest Z w R θ test) :
    ∃ B, GhTwoSuslin Z w R B ∧ ∀ a b c, M.mem a R → M.mem b R →
      GhCodePair w f g a b c → (M.mem c B ↔ test a b) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  obtain ⟨B,p,read⟩ := gh_pc_paired_image Z real ad dc th co
    (gh_pc_unconditional_top Z real ad dc th) (Q:=test) @pr f g
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  refine ⟨B,gh_two_suslin_of_presented Z real ad dc th p,?_⟩
  intro a b c ar br code
  constructor
  · intro cb
    obtain ⟨u,ur,v,vr,uv,hit⟩ := (read c code.1).mp cb
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf a ar) (rf b br) (rf u ur) (rf v vr) code uv
    exact hit
  intro ab
  exact (read c code.1).mpr ⟨a,ar,b,br,code,ab⟩

include real idx ad dc th in
set_option maxHeartbeats 2300000 in
theorem gh_union_of_binary {test : M.Domain → M.Domain → Prop} (tr : M.TransitiveSet T)
    (fn : M.IsSetFunctionFromTo J F R T) (onto : M.IsSetSurjectiveOnto J F R T)
    (pr : GhBinaryTest Z w R θ test)
    (law : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (test a b ↔ M.mem u v)) :
    GhSCSQuotient Z w R f g T := by
  obtain ⟨P,_,wc,edge,_⟩ := gh_parameter_graph Z real idx fn tr onto
  let rel := fun a b : M.Domain => Rd_entry_d a b P
  have ep : GhBinaryTest Z w R θ rel := by
    intro l r nl nr
    apply gh_pc_congr Z (pr nl nr)
    intro x xf
    obtain ⟨u,_,lu⟩ := fn.2.2 (l x) ((real.2 _).mpr (fn0_function_l K (nl.2.2 _ xf)))
    obtain ⟨v,_,rv⟩ := fn.2.2 (r x) ((real.2 _).mpr (fn0_function_l K (nr.2.2 _ xf)))
    exact (law _ _ _ _ lu rv).trans (edge _ _ _ _ lu rv).symm
  have eqp : GhBinaryTest Z w R θ (GhAdjEq (M:=M) R rel) :=
    @gh_adj_eq_pointclass _ Z w R θ real ad dc th rel @ep
  obtain ⟨D,sd,rd⟩ := gh_union_paired Z real idx ad dc th (test:=GhAdjEq (M:=M) R rel) @eqp
  obtain ⟨B,sb,rb⟩ := gh_union_paired Z real idx ad dc th (test:=test) @pr
  apply (gh_parameter_quotient_iff Z).mpr
  refine ⟨F,D,B,tr,fn,onto,sd,sb,?_⟩
  intro a b c u v code au bv
  have ar := fn.input_mem_of_pairMember au
  have br := fn.input_mem_of_pairMember bv
  exact ⟨(rd _ _ _ ar br code).trans (gh_adj_eq_value Z wc edge au bv),
    (rb _ _ _ ar br code).trans (law a b u v au bv)⟩

include real idx ad dc in
theorem gh_union_recode (idx' : Kc_index_d J w a b) (q : GhSCSQuotient Z w R a b T) :
    GhSCSQuotient Z w R f g T := by
  obtain ⟨θ,t⟩ := theta_exists Z R
  obtain ⟨P,F,D,B,wc,_,s,edge,read,_⟩ := (gh_parameter_carrier_iff Z real idx').mp q
  have p := (gh_martin_two_suslin Z real ad dc t s).1
  have pr : GhBinaryTest Z w R θ (fun u v => Rd_entry_d u v P) :=
    gh_presented_edges_pc Z real ad dc t p read
  exact gh_union_of_binary Z real idx ad dc t wc.transitive (fn0_function_l K wc.function)
    wc.onto (test:=fun u v => Rd_entry_d u v P) @pr edge

include real idx ad dc un in
theorem gh_union_pairing_independent (idx' : Kc_index_d J w a b)
    (un' : GhSCSUniverse Z w R a b V) : U = V := by
  apply Z.1.eq_of_same_members
  intro y
  rw [un y,un' y]
  exact exists_congr fun T => and_congr Iff.rfl
    ⟨gh_union_recode Z real idx' ad dc idx,gh_union_recode Z real idx ad dc idx'⟩

#print axioms gh_union_paired
#print axioms gh_union_of_binary
#print axioms gh_union_recode
#print axioms gh_union_pairing_independent
end UltimateL.Intro.RankMarker
