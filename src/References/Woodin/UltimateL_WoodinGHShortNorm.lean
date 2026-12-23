import UltimateL_WoodinGHBoundedRank

/-! Retract a local norm to an arbitrary nonempty shorter ordinal. Overflow goes to one designated value. -/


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
variable {δ ν ρ : M.Domain} (od' : M.IsOrdinal δ) (dk : M.mem δ κ)
    (closed : GhUnionClosed Z w R θ δ)
    (fiber : ∀ i, M.mem i δ → GhPointclass Z w R θ (fun x => Rd_entry_d x i F))

include real ad dc th od' closed fiber in
set_option maxHeartbeats 2100000 in
theorem gh_retract_norm
    (prior : ∀ i, M.mem i δ → GhUnionClosed Z w R θ i)
    (fn : M.IsSetFunction J F) (zd : M.mem z δ)
    (sur : ∀ i, M.mem i δ → ∃ x, M.mem x R ∧ Rd_entry_d x i F) :
    GhPresentedNorm Z w R θ δ := by
  obtainₛ (point) G,gf,read := ⟪x ∈ R ↦ i ∈ δ |
    (i ∈ δ ∧ rd_entry0_sat_l(x,i,F)) ∨
      (GhEqual(i,z) ∧ ¬ ∃ j ∈ δ, rd_entry0_sat_l(x,j,F))⟫ using J
  case value =>
    intro x _
    by_cases hit : ∃ j, M.mem j δ ∧ Rd_entry_d x j F
    · obtain ⟨i,id',xi⟩ := hit
      refine ⟨i,id',.inl ⟨id',xi⟩,?_⟩
      rintro j (⟨_,xj⟩|⟨_,no⟩)
      · exact fn.2 x i j xi xj
      exact (no ⟨i,id',xi⟩).elim
    refine ⟨z,zd,.inr ⟨rfl,hit⟩,?_⟩
    rintro j (yes|⟨eq,_⟩)
    · exact (hit ⟨j,yes⟩).elim
    exact eq.symm
  refine gh_norm_of_small_fibers Z real ad dc th od' closed (F := G) ?_ prior gf ?_
  · intro i hi
    by_cases eq : i = z
    · apply gh_pc_congr Z (gh_pc_or Z real ad dc th (fiber i hi)
        (gh_pc_not Z real ad dc th (gh_pc_in_segment Z real closed fiber)))
      intro x xf
      refine ⟨fun h => (read x i).mpr ⟨(real.2 _).mpr (fn0_function_l K xf),
        h.imp (fun q => ⟨hi,q⟩) (fun n => ⟨eq,n⟩)⟩,?_⟩
      exact fun h => ((read x i).mp h).2.imp And.right And.right
    apply gh_pc_congr Z (fiber i hi)
    intro x xf
    refine ⟨fun h => (read x i).mpr ⟨(real.2 _).mpr (fn0_function_l K xf),.inl ⟨hi,h⟩⟩,?_⟩
    exact fun h => (((read x i).mp h).2.resolve_right (fun u => eq u.1)).2
  intro i hi
  obtain ⟨x,xr,xi⟩ := sur i hi
  exact ⟨x,xr,(read x i).mpr ⟨xr,.inl ⟨hi,xi⟩⟩⟩

include real ad dc th ok small dk in
set_option maxHeartbeats 2100000 in
theorem gh_short_norm (nonempty : ∃ i, M.mem i δ) (localNorm : GhLocalNorm Z w R θ κ) :
    GhPresentedNorm Z w R θ δ := by
  obtain ⟨η,F,ord,sub,fn,cover,each⟩ := localNorm
  obtain ⟨j,jd⟩ := nonempty
  have low := ok.transitive.memberSubset dk
  refine gh_retract_norm Z real ad dc th (ok.mem dk) (small δ dk) ?_
    (fun i id' => small i (low i id')) fn.1 jd (fun i id' => cover i (sub i (low i id')))
  intro i hi
  obtain ⟨l,r,coord,spl⟩ := gh_coordinates_split Z real
  obtain ⟨Y,pres,test⟩ := each i (low i hi)
  have cmp : GhBinaryTest Z w R θ (GhCutLess (M := M) η F i) := by
    apply gh_pc_binary Z real ad dc th coord
    refine ⟨Y,pres,fun p pf => ?_⟩
    exact test p ((real.2 p).mpr (fn0_function_l K pf))
      _ ((real.2 _).mpr (fn0_function_l K (coord.1.2.2 p pf)))
      _ ((real.2 _).mpr (fn0_function_l K (coord.2.1.2.2 p pf))) (spl p pf)
  exact gh_pc_cut_fiber Z real ad dc th coord (gh_pc_true Z real ad dc th (cmp coord.1 coord.2.1))
    ord fn cover cmp (sub i (low i hi)) (gh_real_id Z real)

#print axioms gh_retract_norm
#print axioms gh_short_norm
end UltimateL.Intro.RankMarker
