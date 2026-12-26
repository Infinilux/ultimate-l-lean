import UltimateL_WoodinGHPointPrograms

/-! Lift a prewellordering through the first coordinate, leaving the second free for a bit. -/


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

def GhLiftedRank (w R η F G : M.Domain) : Prop :=
  M.IsSetFunctionFromTo J G R η ∧ (∀ i, M.mem i η → ∃ x, M.mem x R ∧ Rd_entry_d x i G) ∧
  ∀ p x y, M.mem p R → M.mem x R → M.mem y R → GhSplit Z w p x y →
    ∀ i, Rd_entry_d p i G ↔ Rd_entry_d x i F

include real coord spl rank onto in
set_option maxHeartbeats 1600000 in
theorem gh_rank_lift : ∃ G, GhLiftedRank Z w R η F G := by
  obtainₛ (point) G,gf,read := ⟪p ∈ R ↦ i ∈ η | ∃ x ∈ R, ∃ y ∈ R,
    GhSplit(w,p,x,y) ∧ rd_entry0_sat_l(x,i,F)⟫ using J
  case value =>
    intro p pr
    have pf := fn0_of_function_l K ((real.2 p).mp pr)
    have xr := (real.2 _).mpr (fn0_function_l K (coord.1.2.2 p pf))
    have yr := (real.2 _).mpr (fn0_function_l K (coord.2.1.2.2 p pf))
    obtain ⟨i,it,xi⟩ := rank.2.2 _ xr
    refine ⟨i,it,⟨_,xr,_,yr,spl p pf,xi⟩,?_⟩
    rintro j ⟨a,_,b,_,split,aj⟩
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl p pf) split
    exact rank.1.2 _ _ _ xi aj
  have law p x y (pr : M.mem p R) (xr : M.mem x R) (yr : M.mem y R)
      (h : GhSplit Z w p x y) i : Rd_entry_d p i G ↔ Rd_entry_d x i F := by
    refine (read p i).trans ⟨?_,fun e => ⟨pr,x,xr,y,yr,h,e⟩⟩
    rintro ⟨_,a,_,b,_,split,ai⟩
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 h split
    exact ai
  refine ⟨G,gf,?_,law⟩
  intro i it
  obtain ⟨x,xr,xi⟩ := onto i it
  obtain ⟨p,pr,sp⟩ := gh_split_pair Z real xr xr
  exact ⟨p,pr,(law p x x pr xr xr sp i).mpr xi⟩

include real coord spl cmp in
theorem gh_pc_lifted_rank (lifted : GhLiftedRank Z w R η F G) :
    GhBinaryTest Z w R θ (GhRankLt (M := M) η G) := by
  intro α β na nb
  apply gh_pc_congr Z (cmp (gh_real_comp Z real coord.1 na) (gh_real_comp Z real coord.1 nb))
  intro x xf
  have law p (pf : Fn0_d w w p) := lifted.2.2 p _ _ ((real.2 _).mpr (fn0_function_l K pf))
    ((real.2 _).mpr (fn0_function_l K (coord.1.2.2 p pf)))
    ((real.2 _).mpr (fn0_function_l K (coord.2.1.2.2 p pf))) (spl p pf)
  exact exists_congr fun i => and_congr_right fun _ =>
    and_congr (law _ (na.2.2 x xf) i).symm (exists_congr fun j => and_congr_right fun _ =>
      and_congr (law _ (nb.2.2 x xf) j).symm Iff.rfl)

#print axioms gh_rank_lift
#print axioms gh_pc_lifted_rank
end UltimateL.Intro.RankMarker
