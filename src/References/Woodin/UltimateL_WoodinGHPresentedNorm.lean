import UltimateL_WoodinGHRankMatrix

/-! A homogeneous strict comparison of a norm on the reals suffices for the matrix. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {w R θ P I F E D G U L A B p q d κ x y z f g a b s t n i j N : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    {h k : M.Domain → Prop} {l r : M.Domain → M.Domain}
    (index : Fseq_space_d J w w I)
variable {m v u c e o X H T V W : M.Domain} (np : Npair_d J w N)
    (zero : ∀ d, ¬ M.mem d z) (zw : M.mem z w)
variable {α β γ δ ε : M.Domain → M.Domain}
    (coord : GhCoordinates (M := M) w l r)
    (spl : ∀ x, Fn0_d w w x → GhSplit Z w x (l x) (r x))
    (top : GhPointclass Z w R θ (fun _ => True))

variable {η : M.Domain} (ord : M.IsOrdinal η) (rank : M.IsSetFunctionFromTo J F R η)
    (eval : GhResponseTest Z w R θ P)
variable (cmp : GhBinaryTest Z w R θ (GhRankLt (M := M) η F))
variable (onto : ∀ i, M.mem i η → ∃ x, M.mem x R ∧ Rd_entry_d x i F)

variable (bij : M.IsSetBijectionFromTo J H D η) (lifted : GhLiftedRank Z w R η F G)
    (binary : GhBinaryTest Z w R θ (fun p y => Rd_entry_d p y U))
    (coverRows : ∀ A, (∀ i, M.mem i η → ∃ x, M.mem x R ∧ M.mem x A ∧ Rd_entry_d x i G) →
      GhCoverGoal (M := M) R η G U A)
    (ar : M.mem a R) (br : M.mem b R) (ne : a ≠ b)

set_option maxHeartbeats 2300000 in
set_predicate GhPresentedNorm / ghPresentedNorm_m (w R θ η) in M using Z, Z.1, J :=
  ⟪∃ F Y, Formula.satisfies_isFunctionFromTo_iff(F,R,η) ∧
    (∀ i ∈ η, ∃ x ∈ R, rd_entry0_sat_l(x,i,F)) ∧ GhPresented(w,R,θ,Y) ∧
    ∀ t ∈ R, ∀ x ∈ R, ∀ y ∈ R, GhSplit(w,t,x,y) → (t ∈ Y ↔ GhRankLt(η,F,x,y))⟫

include real ad dc th in
theorem gh_matrix_of_preorder (inf : M.IsInfiniteCardinal J w κ)
    (norm : GhPresentedNorm Z w R θ κ) : GhMatrix Z w R θ κ := by
  obtain ⟨F,Y,fn,sur,pres,test⟩ := norm
  obtain ⟨l,r,coord,spl⟩ := gh_coordinates_split Z real
  obtain ⟨D,space⟩ := ZF.fseq_space_exists_l J Z real.1 κ
  refine gh_rank_matrix Z real ad dc th inf.1.1 fn ?_ sur space (gh_word_bijection Z real inf space)
  apply gh_pc_binary Z real ad dc th coord
  refine ⟨Y,pres,fun t tf => ?_⟩
  exact test t ((real.2 t).mpr (fn0_function_l K tf))
    (l t) ((real.2 _).mpr (fn0_function_l K (coord.1.2.2 t tf)))
    (r t) ((real.2 _).mpr (fn0_function_l K (coord.2.1.2.2 t tf))) (spl t tf)

#print axioms gh_matrix_of_preorder
end UltimateL.Intro.RankMarker
