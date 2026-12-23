import UltimateL_WoodinGHHcTruthClosed
import UltimateL_WoodinGHCutPair
import UltimateL_WoodinGHReadyPairSupport

/-! The canonical ordinal pairing of two countable ordinals, including all its witnesses, is read inside HC. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

variable {κ κ' τ γ σ : M.Domain}

variable (real : Baire_d J w R) (hc : ∀ z, M.mem z H ↔ Kh_counted_d w z)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

include Z hw hc in
theorem gh_critical_subset (ah : M.mem A H) (ba : M.MemberSubset B A) : M.mem B H := by
  obtain ⟨L,tl,sl,al,_⟩ := gh_hull_support Z hw ((hc A).mp ah) ((hc A).mp ah)
  exact (hc B).mpr (gh_counted_subset Z hw tl sl (fun x xb => tl A al x (ba x xb)))

include dc real hc in
set_option maxHeartbeats 3800000 in
theorem gh_critical_pair (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (ah : M.mem a H) (bh : M.mem b H) :
    ∃ c, M.IsOrdinal c ∧ M.mem c H ∧ GhPairCert J H a b c := by
  have hw := real.1
  have tr := gh_hc_space_transitive hc
  have rd := gh_hc_space_closed Z dc real hc
  obtain ⟨κ,hart⟩ := ZF.exists_hartogsNumber Z J w
  have wk := gh_hull_omega_lt Z hw hart
  have reg := gh_hull_omega_regular Z hw dc hart
  have ak := (hart.2 a oa).mpr ((gh_hc_space_ord Z hw hc oa).mp ah)
  have bk := (hart.2 b ob).mpr ((gh_hc_space_ord Z hw hc ob).mp bh)
  obtain ⟨t,tk,at',bt,_⟩ := gh_club_larger Z hw wk reg tr ak bk
  have ot := hart.1.mem tk
  have th := (gh_hc_space_ord Z hw hc ot).mpr ((hart.2 t ot).mp tk)
  obtain ⟨c,pair⟩ := oc_pair_exists_l J Z oa ob
  have oc := (oc_pair_types_l J Z pair).2.2
  obtain ⟨_,p,pab,op⟩ := pair
  obtain ⟨X,xh,prod⟩ := gh_club_product Z rd th th
  have px := (prod p).mpr ⟨a,at',b,bt,pab⟩
  obtain ⟨L,order,_⟩ := ZF.exists_canonicalOrdinalPairWellOrder Z J ot prod
  obtain ⟨D,F,pred,collapse,ran⟩ := oc_at_value_l J Z ot order px op
  have ck := gh_cut_grid_range Z reg tk prod collapse ran oc
  have ch := (gh_hc_space_ord Z hw hc oc).mpr ((hart.2 c oc).mp ck)
  obtain ⟨P,ph,square⟩ := gh_club_product Z rd xh xh
  have lh : M.mem L H := by
    apply gh_critical_subset Z hw hc ph
    intro z zl
    obtain ⟨i,j,code⟩ := order.2.1.1 z zl
    obtain ⟨ix,jx,_⟩ := (order.2.2 i j).mp ⟨z,code,zl⟩
    exact (square z).mpr ⟨i,ix,j,jx,code⟩
  have dh := gh_critical_subset Z hw hc xh collapse.2.2.1.1
  obtain ⟨Q,qh,grid⟩ := gh_club_product Z rd dh ch
  have fh : M.mem F H := by
    apply gh_critical_subset Z hw hc qh
    intro z zf
    obtain ⟨i,j,code⟩ := collapse.1.1 z zf
    exact (grid z).mpr ⟨i,(collapse.2.1 i).mpr ⟨j,z,code,zf⟩,
      j,(ran j).mpr ⟨i,z,code,zf⟩,code⟩
  exact ⟨c,oc,ch,ah,bh,ch,t,th,p,tr X xh p px,X,xh,L,lh,D,dh,F,fh,pab,ot,order,px,pred,collapse,ran⟩

#print axioms gh_critical_subset
#print axioms gh_critical_pair
end UltimateL.Intro.RankMarker
