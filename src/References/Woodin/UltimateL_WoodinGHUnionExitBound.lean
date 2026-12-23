import UltimateL_WoodinGHUnionWadgeFamily
import UltimateL_WoodinGHPairMap

/-! A closed ordinal union operation gives a common continuous upper bound via tagged slices. -/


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

include real ad dc th in
theorem gh_union_norm_cell (ok : M.IsOrdinal κ)
    (fn : M.IsSetFunctionFromTo J F R κ) (onto : M.IsSetSurjectiveOnto J F R κ)
    (cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) κ F)) (ik : M.mem i κ) :
    GhPointclass Z w R θ (fun y => Rd_entry_d y i F) := by
  obtain ⟨l,r,co,_⟩ := gh_coordinates_split Z real
  obtain ⟨x,xr,xi⟩ := onto i ik
  have pc := gh_pc_pin_real Z real ad dc th co xr
    (fun y z => ¬ GhRankLt (M:=M) κ F y z ∧ ¬ GhRankLt (M:=M) κ F z y)
    (gh_pc_and Z real ad dc th (gh_pc_not Z real ad dc th (cmp co.1 co.2.1))
      (gh_pc_not Z real ad dc th (cmp co.2.1 co.1)))
  exact gh_pc_congr Z pc fun y yf => gh_test_equal_rank Z ok fn xr
    ((real.2 y).mpr (fn0_function_l K yf)) xi

include real idx ad dc th in
set_option maxHeartbeats 4200000 in
theorem gh_union_bound_from_closed (ok : M.IsOrdinal κ) (norm : GhPresentedNorm Z w R θ κ)
    (closed : GhUnionClosed Z w R θ κ)
    (each : ∀ i, M.mem i κ → ∀ Y, GhIndexCell (M:=M) R W i Y → GhPresented Z w R θ Y) :
    ∃ B, GhPresented Z w R θ B ∧
      ∀ i, M.mem i κ → ∀ Y, GhIndexCell (M:=M) R W i Y → Reduces (M:=M) w R Y B := by
  obtain ⟨F,Y,fn,onto,pres,test⟩ := norm
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  have rr {u} (h : Fn0_d w w u) := (real.2 u).mpr (fn0_function_l K h)
  have rf u (h : M.mem u R) := fn0_of_function_l K ((real.2 u).mp h)
  have cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) κ F) := by
    apply gh_pc_binary Z real ad dc th co
    exact ⟨Y,pres,fun t tf => test t (rr tf) _ (rr (co.1.2.2 t tf))
      _ (rr (co.2.1.2.2 t tf)) (spl t tf)⟩
  obtainₛ V,uv := ⟪κ ∪ R⟫
  obtainₛ P,_rel,read := ⟪i,x ∈ V | ∃ a ∈ R, ∃ b ∈ R, GhCodePair(w,f,g,a,b,x) ∧
    rd_entry0_sat_l(i,a,W) ∧ rd_entry0_sat_l(b,i,F)⟫ using J
  have row i (ik : M.mem i κ) : GhPointclass Z w R θ (fun x => Rd_entry_d i x P) := by
    obtain ⟨A,cell⟩ := gh_index_cell Z R W i
    have left : GhPointclass Z w R θ (fun a => Rd_entry_d i a W) :=
      ⟨A,each i ik A cell,fun a af => (cell a).trans (and_iff_right (rr af))⟩
    have right := gh_union_norm_cell Z real ad dc th ok fn onto @cmp ik
    have both : GhBinaryTest Z w R θ (fun a b => Rd_entry_d i a W ∧ Rd_entry_d b i F) := by
      intro α β na nb
      exact gh_pc_and Z real ad dc th (gh_pc_subst Z real ad dc th na left)
        (gh_pc_subst Z real ad dc th nb right)
    apply gh_pc_congr Z (gh_pc_paired_image Z real ad dc th co
      (gh_pc_unconditional_top Z real ad dc th) @both f g)
    intro x xf
    exact ((read i x).trans ((and_iff_right ((uv i).mpr (.inl ik))).trans
      (and_iff_right ((uv x).mpr (.inr (rr xf)))))).symm
  obtain ⟨B,base,law⟩ := gh_pc_union Z real closed row
  refine ⟨B,base,?_⟩
  intro i ik A cell
  obtain ⟨b,br,bi⟩ := onto i ik
  obtain ⟨h,m,hit⟩ := gh_pair_map Z real idx br
  refine ⟨h,m,?_⟩
  intro a ar x xr ax
  have p := hit a x ax
  rw [law x (rf x xr),cell a,and_iff_right ar]
  constructor
  · exact fun ia => ⟨i,ik,(read i x).mpr ⟨(uv i).mpr (.inl ik),(uv x).mpr (.inr xr),
      a,ar,b,br,p,ia,bi⟩⟩
  rintro ⟨j,_,jx⟩
  obtain ⟨_,_,a',ar',b',br',p',ja,bj⟩ := (read j x).mp jx
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf a ar) (rf b br) (rf _ ar') (rf _ br') p p'
  obtain rfl := fn.1.2 _ _ _ bi bj
  exact ja

#print axioms gh_union_norm_cell
#print axioms gh_union_bound_from_closed
end UltimateL.Intro.RankMarker
