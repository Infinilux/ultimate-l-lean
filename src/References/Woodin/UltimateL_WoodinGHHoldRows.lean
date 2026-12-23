import UltimateL_WoodinGHHoldTable

/-! Compare a transported local truth row with the target's own evaluator. -/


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

theorem gh_hold_from_probe (tc : M.TransitiveSet C) (rd : Rd_closed_d C)
    (tab : GhHoldTable Z C w V E m F c S H)
    (pr : Sformula_d J w a m F k) (gc : M.mem g C) (hit : GhEchoProbe Z C w V a g L) :
    M.mem g E ∧ (Ssat_d J V S E F m k g ↔ M.mem g L) := by
  obtain ⟨wc,vc,space,_,sm,ev⟩ := gh_hold_contents Z tab
  obtain ⟨D,d,R,n,G,l,Q,_,_,_,_,_,_,_,stable,gd,sn,pr',ev',kl⟩ := hit
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 sm sn
  obtain ⟨rfl,rfl,rfl⟩ := sformula_unique_l J Z.1 pr pr'
  have ge := (space.2 g gc).mpr (stable _ gd).1
  exact ⟨ge,(gh_move_common Z (gh_move_stable Z tc rd wc vc space) stable
    pr.2.1 ev ev' pr.2.2 ge gd).trans (ssat_value_l J Z ev' kl g)⟩

include hw map rc tt rt in
set_option maxHeartbeats 3100000 in
theorem gh_hold_row (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (wb : M.mem w B)
    (src : GhHoldTable Z C w V E m F c S H)
    (dst : GhHoldTable Z T w W E' m F c' S' H') (vw : Rd_entry_d V W f)
    (km : M.mem k m) (ge : M.mem g E) (gg : Rd_entry_d g g' f) :
    M.mem g' E' ∧ (Ssat_d J V S E F m k g ↔ Ssat_d J W S' E' F m k g') := by
  obtain ⟨wc,vc,space,cc,sc,mc,fc,hc,syn,sm,ev⟩ := src
  obtain ⟨a,pair⟩ := J.total F k
  have pr : Sformula_d J w a m F k := ⟨pair,syn,km⟩
  have ab := (gh_cut_program Z hw rb tb wb pr).1
  obtain ⟨L,kl⟩ := (ev.1.2.2 k).mp km
  have lc : M.mem L C := by
    obtain ⟨p,pp,ph⟩ := kl
    exact (trans_kpair_l map.1 (map.1 H hc p ph) pp).2
  have old : GhEchoProbe Z C w V a g L :=
    ⟨E,c,S,m,F,k,H,space.1,cc,sc,mc,fc,map.1 m mc k km,hc,
      gh_move_stable Z map.1 rc wc vc space,ge,sm,pr,ev,kl⟩
  obtain ⟨d,R,d',R',u₀,u₁,emb⟩ := map.2.2.2.2
  obtain ⟨P,_,lp⟩ := emb.1.1.2.2 L lc
  have new := (gh_hold_probe Z hw map rc tt rt (map.2.2.2.1 w wb)
    vw (map.2.2.2.1 a ab) gg lp).mp old
  obtain ⟨mem,sat⟩ := gh_hold_from_probe Z tt rt dst pr (emb.1.1.output_mem_of_pairMember gg) new
  exact ⟨mem,(ssat_value_l J Z ev kl g).trans
    ((emb.member_l J Z hw u₀ u₁ gg lp).trans sat.symm)⟩

#print axioms gh_hold_from_probe
#print axioms gh_hold_row
end UltimateL.Intro.RankMarker
