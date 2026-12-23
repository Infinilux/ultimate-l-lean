import UltimateL_WoodinGHPathLimit

/-! A rank bound may be an arbitrary ordinal. There is no OD
enumeration of that ordinal among the hypotheses. Apply the closed
image theorem directly to the additional ordinal coordinates. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R κ P δ A G T f g B L U x y i j a b c t r s n m u v p q z : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
variable (pr : M.IsCartesianProduct J P w κ) (outer : M.IsCartesianProduct J A P δ)
    (words : Fseq_space_d J w P G)
variable {l d : M.Domain → M.Domain} (co : GhCoordinates (M:=M) w l d)

include real dc pr words co in
set_option maxHeartbeats 2800000 in
theorem gh_path_bound_count (ok : M.IsOrdinal κ) (ord : M.IsOrdinal δ)
    (ot : Od_d T) (of' : Od_d f) (og : Od_d g)
    {D : M.Domain} (small : M.CardinalLessOrEqual J D w)
    (cover : ∀ v s, Tp_projection_d J w w P G T v → Fn0_d w δ s →
      GhPathRanks (M:=M) f g (d v) s → M.mem (l v) D)
    (hit : Tp_projection_d J w w P G T b) (rank : Fn0_d w δ r)
    (bound : GhPathRanks (M:=M) f g (d b) r) :
    Od_d (l b) := by
  have hw := real.1
  obtainₛ A,pair := ⟪P × δ⟫ using J
  have hp := gh_path_product Z (hod_ordinal_l Z (hw.isOrdinal K)) (hod_ordinal_l Z ok) pr
  have ha := gh_path_product Z hp (hod_ordinal_l Z ord) pair
  obtain ⟨L,ol,out⟩ := co.1.1
  obtain ⟨U,ou,code⟩ := co.2.1.1
  obtain ⟨F,od,graph⟩ := gh_ranked_path_graph Z real words ok hp ord ha ot of' og ol ou
  have sep := gh_ranked_path_apart Z co out code graph
  have closed := gh_ranked_path_limit Z hw pr pair words co out code graph
  have map (z x) (zx : Rd_entry_d z x F) : M.mem x D := by
    obtain ⟨_,y,s,a,c,yf,sf,_,af,cf,ac,br,eq,rs⟩ :=
      (gh_ranked_path_read co out code graph).mp zx
    subst x
    exact cover a s ⟨y,fn0_function_l K yf,br,gh_path_left Z af cf ac⟩ sf rs
  obtain ⟨y,yf,br,left⟩ := hit
  have path := fn0_of_function_l K yf
  obtain ⟨a,c,af,cf,ac⟩ := gh_unpack Z pr path
  have eq : a = b := gh_path_left_eq Z (gh_path_left Z af cf ac) left
  subst a
  obtain ⟨z,zf,zp⟩ := td_zip_exists_l Z pair path rank
  exact gh_path_count Z hw (fun a x ax => ((graph a x).mp ax).1) ha od sep dc closed map small
    ((gh_ranked_path_read co out code graph).mpr ⟨zf,y,r,b,c,path,rank,zp,af,cf,ac,br,rfl,bound⟩)

#print axioms gh_path_bound_count
end UltimateL.Intro.RankMarker
