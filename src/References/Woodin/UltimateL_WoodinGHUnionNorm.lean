import UltimateL_WoodinGHUnionTail

/-! A disjoint family of presented sets gives a local norm up to its index length. -/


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

variable {C S Y ρ σ ν τ δ₁ ξ h₀ : M.Domain}
    (ok : M.IsOrdinal κ)
    (below : M.MemberSubset κ η)

variable (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (cells : ∀ i, M.mem i κ → GhPointclass Z w R θ (fun x => Rd_entry_d x i F))

include real ad dc th ord rank ok below small cells in
set_option maxHeartbeats 2000000 in
theorem gh_local_norm_of_fibers (onto' : ∀ i, M.mem i η → ∃ x, M.mem x R ∧ Rd_entry_d x i F) :
    GhLocalNorm Z w R θ κ := by
  refine ⟨η,F,ord,below,rank,onto',?_⟩
  intro i ik
  obtain ⟨l,r,coord,spl⟩ := gh_coordinates_split Z real
  obtainₛ V,un := ⟪κ ∪ R⟫
  obtainₛ W,_rel,read := ⟪j,p ∈ V | GhCompareCell(w,R,η,F,j,p)⟫ using J
  have jk j (h : M.mem j i ∨ j = i) : M.mem j κ :=
    h.elim (fun m => ok.transitive i ik j m) (fun e => e.symm ▸ ik)
  have eq j (h : M.mem j i ∨ j = i) p (pr : M.mem p R) :
      Rd_entry_d j p W ↔ GhCompareCell Z w R η F j p :=
    (read j p).trans ((and_iff_right ((un _).mpr (.inl (jk j h)))).trans
      (and_iff_right ((un _).mpr (.inr pr))))
  have each j (h : M.mem j i ∨ j = i) :
      GhPointclass Z w R θ (fun p => Rd_entry_d j p W) :=
    gh_pc_congr Z (gh_pc_compare_cell Z real ad dc th coord spl ord rank ok below small cells (jk j h))
      (fun p pf => (eq j h p ((real.2 _).mpr (fn0_function_l K pf))).symm)
  obtain ⟨Y,yes,rows⟩ := gh_pc_union_through Z real ad dc th (small i ik) each
  refine ⟨Y,yes,?_⟩
  intro p pr x xr y yr pair
  refine (rows p (fn0_of_function_l K ((real.2 p).mp pr))).trans ⟨?_,?_⟩
  · rintro ⟨j,h,jp⟩
    obtain ⟨_,_,_,_,k,xj,d,dt,yd,jd⟩ := (eq j h p pr).mp jp
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 pair k
    refine ⟨j,below j (jk j h),xj,d,dt,yd,jd,fun ij => ?_⟩
    rcases h with ji|rfl
    · exact KP.mem_irrefl_d K i ((ok.mem ik).transitive _ ji i ij)
    exact KP.mem_irrefl_d K _ ij
  · rintro ⟨j,jt,xj,k,kt,yk,lt,notlt⟩
    have h : M.mem j i ∨ j = i := by
      rcases KP.ordinal_trichotomy_l K (ord.mem jt) (ord.mem (below i ik)) with e|ji|ij
      · exact .inr e
      · exact .inl ji
      exact (notlt ij).elim
    exact ⟨j,h,(eq j h p pr).mpr ⟨x,xr,y,yr,pair,xj,k,kt,yk,lt⟩⟩

#print axioms gh_local_norm_of_fibers
end UltimateL.Intro.RankMarker
