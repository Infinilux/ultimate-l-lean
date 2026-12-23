import UltimateL_WoodinGHDiagonalExtend
import UltimateL_WoodinGHShortCover

/-! Cut the alphabet of a projected tree while keeping its ambient branch test. This gives a definable family of actual subprojections. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {w R θ P I F E D G U X Y W H κ η A B x y d i j Λ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)

variable {f g h t u v a b c l k m n r s z V J₀ C L S T N Q o : M.Domain}
    (wk : M.mem w κ)
variable {δ ν ρ : M.Domain}
    (pair : M.IsCartesianProduct J Q w κ)
    (space : Fseq_space_d J w Q H)
    (tree : Tree_d (M := M) H T)
    (pk : M.mem P κ)

set_predicate GhBoundedProjection / ghBoundedProjection_m (w H T P x) in M using J :=
  ⟪∃ D, Formula.satisfies_isCartesianProduct_iff(D,w,P) ∧ tp_projection_sat_l(w,w,D,H,T,x)⟫

include Z in
theorem gh_bounded_projection_iff (p : M.IsCartesianProduct J D w P) :
    GhBoundedProjection Z w H T P x ↔ Tp_projection_d J w w D H T x := by
  refine ⟨?_,fun h => ⟨D,p,h⟩⟩
  rintro ⟨L,h,proj⟩
  obtain rfl := Z.1.eq_of_same_members L D fun y => (h y).trans (p y).symm
  exact proj

include pair in
theorem gh_alphabet_product (sub : M.MemberSubset P κ) (p : M.IsCartesianProduct J D w P) :
    M.MemberSubset D Q := by
  intro y yd
  obtain ⟨a,aw,b,bp,ab⟩ := (p y).mp yd
  exact (pair y).mpr ⟨a,aw,b,sub b bp,ab⟩

include pair in
theorem gh_bounded_projection_up (sub : M.MemberSubset P κ)
    (h : GhBoundedProjection Z w H T P x) : Tp_projection_d J w w Q H T x := by
  obtain ⟨_,p,q,f,b,c⟩ := h
  exact ⟨q,f.mono_target_l J (gh_alphabet_product Z pair sub p),b,c⟩

include real pair space tree in
set_option maxHeartbeats 1700000 in
theorem gh_bounded_projection_tree (sub : M.MemberSubset P κ)
    (law : ∀ x, M.mem x Y ↔ M.mem x R ∧ GhBoundedProjection Z w H T P x) :
    GhOrdinaryProjection Z w P Y := by
  obtain ⟨D,p⟩ := ZF.exists_cartesianProduct Z J w P
  have low := gh_alphabet_product Z pair sub p
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l J Z real.1 D
  obtainₛ S,cut := ⟪s ∈ G | s ∈ T⟫
  have gh : M.MemberSubset G H := by
    intro s sg
    obtain ⟨n,nw,sf⟩ := (gs s).mp sg
    exact (space s).mpr ⟨n,nw,sf.mono_target_l J low⟩
  refine ⟨D,G,S,p,gs,⟨fun s h => ((cut s).mp h).1,?_⟩,?_⟩
  · intro s hs t tg ts
    exact (cut t).mpr ⟨tg,tree.2 s ((cut s).mp hs).2 t (gh t tg) ts⟩
  intro x xf
  have right := (law x).trans ((and_iff_right ((real.2 _).mpr (fn0_function_l K xf))).trans
    (gh_bounded_projection_iff Z p))
  refine Iff.trans ?_ right.symm
  constructor
  · rintro ⟨q,qf,br,left⟩
    refine ⟨q,qf,?_,left⟩
    intro s sh sq
    obtain ⟨n,nw,sf⟩ := (space s).mp sh
    exact ((cut s).mp (br s ((gs s).mpr ⟨n,nw,gh_subword_range Z sf qf sq⟩) sq)).2
  rintro ⟨q,qf,br,left⟩
  exact ⟨q,qf,fun s sg sq => (cut s).mpr ⟨sg,br s (gh s sg) sq⟩,left⟩

#print axioms gh_bounded_projection_iff
#print axioms gh_alphabet_product
#print axioms gh_bounded_projection_up
#print axioms gh_bounded_projection_tree
end UltimateL.Intro.RankMarker
