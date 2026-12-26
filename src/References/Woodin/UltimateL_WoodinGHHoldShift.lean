import UltimateL_WoodinGHHoldDerivation

/-! If an assignment moves, an actual value in a named coordinate
moves. This value must have an element outside the fixed carrier. -/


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

set_predicate GhHoldShift / ghHoldShift_m (f B w V u) in M using Z.1 :=
  ⟪∃ n ∈ w, ∃ z ∈ V, ∃ t, rd_entry0_sat_l(n,z,u) ∧ rd_entry0_sat_l(z,t,f) ∧
    ¬ (z = t) ∧ ∃ a ∈ z, ¬ a ∈ B⟫

include hw map tt in
set_option maxHeartbeats 2400000 in
theorem gh_hold_shift (tb : M.TransitiveSet B) (wb : M.mem w B) (bb : Rd_entry_d B B f)
    (src : GhHoldTable Z C w V E m F c S H)
    (dst : GhHoldTable Z T w W E' m F c' S' H')
    (rows : GhHoldTransfer Z f m F V S E W S' E')
    (km : M.mem k m) (ue : M.mem u E) :
    Rd_entry_d u u f ∨ GhHoldShift (M:=M) f B w V u := by
  classical
  by_cases moved : GhHoldShift (M:=M) f B w V u
  · exact .inr moved
  obtain ⟨_,vc,space,_⟩ := gh_hold_contents Z src
  obtain ⟨_,_,space',_⟩ := gh_hold_contents Z dst
  obtain ⟨d,R,d',R',mc,mt,emb⟩ := map.2.2.2.2
  have uc := map.1 E space.1 u ue
  obtain ⟨u',ut,uu⟩ := emb.1.1.2.2 u uc
  have func := (space.2 u uc).mp ue
  have func' := (space'.2 u' ut).mp (rows k km u ue u' uu).1
  have eq : u = u' := by
    apply Fn0_d.ext_l Z.1 (fn0_of_function_l K func) (fn0_of_function_l K func')
    intro n nw
    obtain ⟨z,zv,nz⟩ := func.2.2 n nw
    obtain ⟨t,_,zt⟩ := emb.1.1.2.2 z (map.1 V vc z zv)
    have same : z = t := by
      apply Classical.byContradiction
      intro ne
      apply moved
      refine ⟨n,nw,z,zv,t,nz,zt,fun h => ne (Z.1.eq_of_same_members z t h),?_⟩
      apply Classical.byContradiction
      intro no
      exact ne ((gh_hold_fixed Z hw map tt bb zt).2 fun a az =>
        Classical.byContradiction fun ab => no ⟨a,az,ab⟩)
    subst t
    have nn := map.2.2.2.1 n (tb w wb n nw)
    exact ⟨z,nz,(emb.entry_l Z hw map.1 tt mc mt nn zt uu).mp nz⟩
  subst u'
  exact .inl uu

#print axioms gh_hold_shift
end UltimateL.Intro.RankMarker
