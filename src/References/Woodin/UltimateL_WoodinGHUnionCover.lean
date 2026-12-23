import UltimateL_WoodinGHUnionOldThreshold
import UltimateL_WoodinGHRankLift
import UltimateL_WoodinGHPointPrograms
import UltimateL_WoodinGHUnionLevels
import UltimateL_WoodinGHOrdinalNameFibers
import UltimateL_WoodinGHRankRow

/-! Uniformize section codes along a presented norm using the coding lemma, without choosing a transversal. -/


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
set_option maxHeartbeats 4500000 in
theorem gh_union_cover_graph (ok : M.IsOrdinal κ)
    (fn : M.IsSetFunctionFromTo J F R κ) (onto : M.IsSetSurjectiveOnto J F R κ)
    (cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) κ F))
    (ep : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P))
    (codes : ∀ i, M.mem i κ → ∃ a, M.mem a R ∧
      ∀ b, M.mem b R → (Rd_entry_d a b P ↔ Rd_entry_d i b W)) :
    GhBinaryTest Z w R θ (fun a b => ∃ i, M.mem i κ ∧ Rd_entry_d a i F ∧ Rd_entry_d i b W) := by
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  obtain ⟨G,lift⟩ := gh_rank_lift Z real co spl fn onto
  obtain ⟨D,op,cover⟩ := gh_pc_coding Z real ad dc th ok lift.1
    (gh_pc_lifted_rank Z real co spl @cmp lift) lift.2.1
  obtainₛ A,law := ⟪t ∈ R | ∃ i ∈ κ, rd_entry0_sat_l(t,i,G) ∧
    ∃ x ∈ R, ∃ y ∈ R, GhSplit(w,t,x,y) ∧
    ∀ z ∈ R, rd_entry0_sat_l(y,z,P) ↔ rd_entry0_sat_l(i,z,W)⟫
  have hit i (ik : M.mem i κ) : ∃ t, M.mem t R ∧ M.mem t A ∧ Rd_entry_d t i G := by
    obtain ⟨x,xr,xi⟩ := onto i ik
    obtain ⟨y,yr,code⟩ := codes i ik
    obtain ⟨t,tr,sp⟩ := gh_split_pair Z real xr yr
    have ti := (lift.2.2 t x y tr xr yr sp i).mpr xi
    exact ⟨t,tr,(law t).mpr ⟨tr,i,ik,ti,x,xr,y,yr,sp,code⟩,ti⟩
  obtain ⟨p,pr,safe,meets⟩ := cover A hit
  have rr {u} (h : Fn0_d w w u) := (real.2 u).mpr (fn0_function_l K h)
  have get t (tr : M.mem t R) (pt : Rd_entry_d p t D) i (ti : Rd_entry_d t i G) z (zr : M.mem z R) :
      Rd_entry_d (r t) z P ↔ Rd_entry_d i z W := by
    obtain ⟨_,j,_,tj,x,_,y,_,sp,code⟩ := (law t).mp (safe t tr pt)
    obtain rfl := lift.1.1.2 _ _ _ ti tj
    have tf := fn0_of_function_l K ((real.2 _).mp tr)
    rw [(gh_split_eq Z real.1 (spl t tf) sp).2]
    exact code z zr
  have picked := gh_pc_pin_real Z real ad dc th co pr (fun t q => Rd_entry_d q t D)
    (op co.2.1 co.1)
  intro α β na nb
  let body x t := Rd_entry_d p t D ∧
    (¬ GhRankLt (M:=M) κ F (l t) (α x) ∧ ¬ GhRankLt (M:=M) κ F (α x) (l t)) ∧
    Rd_entry_d (r t) (β x) P
  have pc : GhPointclass Z w R θ (fun x => ∃ t, M.mem t R ∧ body x t) := by
    apply gh_pc_ex Z real ad dc th co (body:=body)
    have ax := gh_real_comp Z real na co.1
    have bx := gh_real_comp Z real nb co.1
    have lt := gh_real_comp Z real co.1 co.2.1
    have rt := gh_real_comp Z real co.2.1 co.2.1
    exact gh_pc_and Z real ad dc th (gh_pc_subst Z real ad dc th co.2.1 picked)
      (gh_pc_and Z real ad dc th (gh_pc_and Z real ad dc th (gh_pc_not Z real ad dc th (cmp lt ax))
        (gh_pc_not Z real ad dc th (cmp ax lt))) (ep rt bx))
  apply gh_pc_congr Z pc
  intro x xf
  have ar := rr (na.2.2 x xf)
  have br := rr (nb.2.2 x xf)
  obtain ⟨i,ik,ai⟩ := fn.2.2 _ ar
  have eq t (tr : M.mem t R) := by
    have tf := fn0_of_function_l K ((real.2 _).mp tr)
    have lr := rr (co.1.2.2 t tf)
    exact (gh_test_equal_rank Z ok fn ar lr ai).trans
      (lift.2.2 t _ _ tr lr (rr (co.2.1.2.2 t tf)) (spl t tf) i).symm
  constructor
  · rintro ⟨t,tr,pt,e,z⟩
    exact ⟨i,ik,ai,(get t tr pt i ((eq t tr).mp e) _ br).mp z⟩
  rintro ⟨j,_,aj,z⟩
  obtain rfl := fn.1.2 _ _ _ ai aj
  obtain ⟨t,tr,pt,ti⟩ := meets i ik
  exact ⟨t,tr,pt,(eq t tr).mpr ti,(get t tr pt i ti _ br).mpr z⟩

include real ad dc th in
theorem gh_union_cover (ok : M.IsOrdinal κ) (norm : GhPresentedNorm Z w R θ κ)
    (ep : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P))
    (codes : ∀ i, M.mem i κ → ∃ a, M.mem a R ∧
      ∀ b, M.mem b R → (Rd_entry_d a b P ↔ Rd_entry_d i b W))
    (join : GhIndexUnion (M:=M) R W κ E) : GhPresented Z w R θ E := by
  obtain ⟨F,Y,fn,onto,pres,test⟩ := norm
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  have rr {u} (h : Fn0_d w w u) := (real.2 u).mpr (fn0_function_l K h)
  have cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) κ F) := by
    apply gh_pc_binary Z real ad dc th co
    exact ⟨Y,pres,fun t tf => test t (rr tf) _ (rr (co.1.2.2 t tf))
      _ (rr (co.2.1.2.2 t tf)) (spl t tf)⟩
  have graph := gh_union_cover_graph Z real ad dc th ok fn onto @cmp @ep codes co.2.1 co.1
  apply gh_presented_of_pc Z real (fun _ h => ((join _).mp h).1)
  apply gh_pc_congr Z (gh_pc_ex Z real ad dc th co (body:=fun b a =>
    ∃ i, M.mem i κ ∧ Rd_entry_d a i F ∧ Rd_entry_d i b W) graph)
  intro x xf
  constructor
  · rintro ⟨_,_,i,ik,_,z⟩
    exact (join x).mpr ⟨rr xf,i,ik,z⟩
  intro h
  obtain ⟨_,i,ik,z⟩ := (join x).mp h
  obtain ⟨a,ar,ai⟩ := onto _ ik
  exact ⟨a,ar,i,ik,ai,z⟩

#print axioms gh_union_cover_graph
#print axioms gh_union_cover
end UltimateL.Intro.RankMarker
