import UltimateL_WoodinGHNormSquareRelations
import UltimateL_WoodinGHOmegaOneCover

/-! From a presented norm onto η choose genuine names for every nonempty
ordinal injecting into η, without a closure hypothesis for β-indexed
unions. In particular every nonzero β below the internal Hartogs(ω₁)
has such a norm, with no assumption about a Jensen stage or its graph. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ η β L : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

include real ad dc th in
set_option maxHeartbeats 2000000 in
theorem gh_presented_norm_quotient (ord : M.IsOrdinal η)
    (norm : GhPresentedNorm Z w R θ η) (hf : M.IsSetFunctionFromTo J L η β)
    (ho : M.IsSetSurjectiveOnto J L η β) (nonempty : ∃ j, M.mem j β) :
    GhPresentedNorm Z w R θ β := by
  obtain ⟨F,Y,fn,onto,pres,test⟩ := norm
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  have rr {u} (h : Fn0_d w w u) := (real.2 u).mpr (fn0_function_l K h)
  have cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) η F) := by
    apply gh_pc_binary Z real ad dc th co
    exact ⟨Y,pres,fun t tf => test t (rr tf) _ (rr (co.1.2.2 t tf))
      _ (rr (co.2.1.2.2 t tf)) (spl t tf)⟩
  obtain ⟨j,jb⟩ := nonempty
  obtain ⟨i,ih,_⟩ := ho _ jb
  obtainₛ G,gf,read := ⟪L ∘ F⟫ via fn, hf
  obtainₛ E,_e,rel := ⟪i,j ∈ η | ∃ a b, rd_entry0_sat_l(i,a,L) ∧ rd_entry0_sat_l(j,b,L) ∧ a ∈ b⟫ using J
  obtain ⟨Q,pq,law⟩ := gh_norm_binary_relation Z real ad dc th ord ⟨i,ih⟩ fn onto @cmp E co.1 co.2.1
  refine ⟨G,Q,gf,?_,pq,?_⟩
  · intro j jb
    obtain ⟨i,ih,ij⟩ := ho j jb
    obtain ⟨x,xr,xi⟩ := onto i ih
    exact ⟨x,xr,(read _ _).mpr ⟨xr,i,xi,ij⟩⟩
  · intro t tr x xr y yr sp
    have tf := fn0_of_function_l K ((real.2 _).mp tr)
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl t tf) sp
    apply (law t tf).trans
    constructor
    · rintro ⟨i,j,xi,yj,ij⟩
      obtain ⟨_,_,a,b,ia,jb,ab⟩ := (rel i j).mp ij
      exact ⟨a,hf.output_mem_of_pairMember ia,(read _ _).mpr ⟨xr,i,xi,ia⟩,b,
        hf.output_mem_of_pairMember jb,(read _ _).mpr ⟨yr,j,yj,jb⟩,ab⟩
    · rintro ⟨a,_,xa,b,_,yb,ab⟩
      obtain ⟨_,i,xi,ia⟩ := (read _ _).mp xa
      obtain ⟨_,j,yj,jb⟩ := (read _ _).mp yb
      exact ⟨i,j,xi,yj,(rel _ _).mpr
        ⟨fn.output_mem_of_pairMember xi,fn.output_mem_of_pairMember yj,a,b,ia,jb,ab⟩⟩

include real ad dc th in
set_option maxHeartbeats 2000000 in
theorem gh_presented_norm_cardinal_bound (ord : M.IsOrdinal η)
    (norm : GhPresentedNorm Z w R θ η) (bound : M.CardinalLessOrEqual J β η)
    (nonempty : ∃ j, M.mem j β) : GhPresentedNorm Z w R θ β := by
  obtain ⟨H,fn,inj⟩ := bound
  obtain ⟨o,ob⟩ := nonempty
  obtainₛ (point) L,lf,read := ⟪i ∈ η ↦ j ∈ β | (j ∈ β ∧ rd_entry0_sat_l(j,i,H)) ∨
    (GhEqual(j,o) ∧ ¬ ∃ t ∈ β, rd_entry0_sat_l(t,i,H))⟫ using J
  case value =>
    intro i _
    by_cases hit : ∃ t, M.mem t β ∧ Rd_entry_d t i H
    · obtain ⟨j,jb,ji⟩ := hit
      refine ⟨j,jb,.inl ⟨jb,ji⟩,?_⟩
      rintro k (⟨_,ki⟩|⟨_,miss⟩)
      · exact inj j k i ji ki
      exact (miss ⟨j,jb,ji⟩).elim
    refine ⟨o,ob,.inr ⟨rfl,hit⟩,?_⟩
    rintro k (hi|⟨eq,_⟩)
    · exact (hit ⟨k,hi⟩).elim
    exact eq.symm
  apply gh_presented_norm_quotient Z real ad dc th ord norm lf _ ⟨o,ob⟩
  intro j jb
  obtain ⟨i,ih,ji⟩ := fn.2.2 j jb
  exact ⟨i,ih,(read _ _).mpr ⟨ih,.inl ⟨jb,ji⟩⟩⟩

include real ad dc th in
theorem gh_below_omega_two_presented_norm {Ω Ω₂ : M.Domain}
    (one : M.IsHartogsNumber J Ω w) (two : M.IsHartogsNumber J Ω₂ Ω)
    (below : M.mem β Ω₂) (nonempty : ∃ j, M.mem j β) :
    GhPresentedNorm Z w R θ β :=
  gh_presented_norm_cardinal_bound Z real ad dc th one.1 (gh_omega_one_presented_norm Z real ad dc th one)
    ((two.2 β (two.1.mem below)).mp below) nonempty

#print axioms gh_presented_norm_quotient
#print axioms gh_presented_norm_cardinal_bound
#print axioms gh_below_omega_two_presented_norm
end UltimateL.Intro.RankMarker
