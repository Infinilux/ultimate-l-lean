import UltimateL_WoodinGHPathCofinal

/-! One row of an evaluation, using a space of assignments closed under
single-coordinate updates. It need not contain all assignments. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_option maxHeartbeats 2000000 in
set_predicate GhEchoProbe_d / ghEchoProbe_m (w X a f L) in M using I :=
  ⟪∃ D c R n F k G, GhShortSpace_d(w,X,D) ∧ f ∈ D ∧ Smem_d(c,X,R) ∧
    Sformula_d(w,a,n,F,k) ∧ Seval_d(X,R,D,F,n,G) ∧ Formula.satisfies_orderedPairMem_iff(k,L,G)⟫

set_predicate GhEchoLink_d / ghEchoLink_m (w X Y j f g) in M using I :=
  ⟪∀ i ∈ w, ∀ x ∈ X, ∀ y ∈ Y, Formula.satisfies_orderedPairMem_iff(i,x,f) →
    Formula.satisfies_orderedPairMem_iff(x,y,j) → Formula.satisfies_orderedPairMem_iff(i,y,g)⟫

set_option maxHeartbeats 1600000 in
set_predicate GhEchoFault_d / ghEchoFault_m (w X Y j) in M using I :=
  ⟪∃ a f g L P, GhEchoProbe_d(w,X,a,f,L) ∧ GhEchoProbe_d(w,Y,a,g,P) ∧
    GhEchoLink_d(w,X,Y,j,f,g) ∧ ¬ (f ∈ L ↔ g ∈ P)⟫
end

def GhEchoProbe (T w X a f L : M.Domain) : Prop :=
  ∃ D c R n F k G, M.mem D T ∧ M.mem c T ∧ M.mem R T ∧ M.mem n T ∧ M.mem F T ∧
    M.mem k T ∧ M.mem G T ∧ GhStableSpace Z w X D ∧ M.mem f D ∧ Smem_d J c X R ∧
    Sformula_d J w a n F k ∧ Seval_d J X R D F n G ∧ Rd_entry_d k L G

def GhEchoFault (T w X Y j : M.Domain) : Prop :=
  ∃ a f g L P, M.mem a T ∧ M.mem f T ∧ M.mem g T ∧ M.mem L T ∧ M.mem P T ∧
    GhEchoProbe Z T w X a f L ∧ GhEchoProbe Z T w Y a g P ∧
    GhEchoLink_d J w X Y j f g ∧ ¬ (M.mem f L ↔ M.mem g P)

noncomputable def ghEchoFault : Formula 1 4 :=
  ghEchoFault_m (𝒞:=kpair_convention_l) .newest (.bound 1) (.bound 2) (.bound 3)

theorem gh_echo_closed : ghEchoFault.FreeClosed :=
  ghEchoFault_m_freeClosed _ _ _ _ rfl rfl rfl rfl

#print axioms gh_echo_closed
end UltimateL.Intro.RankMarker
