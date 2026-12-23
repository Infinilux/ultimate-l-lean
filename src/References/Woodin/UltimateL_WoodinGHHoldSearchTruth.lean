import UltimateL_WoodinGHHoldSearchMap

/-! Read the bounded search against the frame's evaluator, in either direction. -/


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

include rc in
set_option maxHeartbeats 2500000 in
theorem gh_hold_search_truth (tc : M.TransitiveSet C)
    (tab : GhHoldTable Z C w V E m F c S H) (pr : Sformula_d J w a m F j) :
    GhHoldSearch Z C w B V a u i ↔
      ∃ v b, M.mem v V ∧ M.MemberSubset v B ∧ Senv_update_d J u i v b ∧
        Ssat_d J V S E F m j b := by
  constructor
  · rintro ⟨v,b,L,vv,sub,bc,_,up,hit,run⟩
    exact ⟨v,b,vv,sub,up,(gh_hold_from_probe Z tc rc tab pr bc run).2.mpr hit⟩
  rintro ⟨v,b,vv,sub,up,sat⟩
  obtain ⟨wc,vc,space,cc,sc,mc,fc,hc,syn,sm,ev⟩ := tab
  obtain ⟨L,jl⟩ := (ev.1.2.2 j).mp pr.2.2
  have lc : M.mem L C := by
    obtain ⟨p,pp,ph⟩ := jl
    exact (trans_kpair_l tc (tc H hc p ph) pp).2
  have be := gh_hold_sat_mem Z syn ev pr.2.2 sat
  refine ⟨v,b,L,vv,sub,tc E space.1 b be,lc,up,(ssat_value_l J Z ev jl b).mp sat,?_⟩
  exact ⟨E,c,S,m,F,j,H,space.1,cc,sc,mc,fc,tc m mc j pr.2.2,hc,
    gh_move_stable Z tc rc wc vc space,be,sm,pr,ev,jl⟩

include hw map rc tt rt in
set_option maxHeartbeats 2400000 in
theorem gh_hold_common (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (wb : M.mem w B)
    (src : GhHoldTable Z C w V E m F c S H)
    (dst : GhHoldTable Z T w W E' m F c' S' H') (vw : Rd_entry_d V W f)
    (jm : M.mem j m) (ii : Rd_entry_d i i f) (uu : Rd_entry_d u u f)
    (bb : Rd_entry_d B B f)
    (hit : ∃ z h, M.mem z W ∧ M.MemberSubset z B ∧ Senv_update_d J u i z h ∧
      Ssat_d J W S' E' F m j h) :
    ∃ v b, M.mem v V ∧ M.mem v W ∧ M.MemberSubset v B ∧
      Rd_entry_d v v f ∧ Rd_entry_d b b f ∧ Senv_update_d J u i v b ∧
      Ssat_d J V S E F m j b ∧ Ssat_d J W S' E' F m j b := by
  obtain ⟨a,pair⟩ := J.total F j
  have pr : Sformula_d J w a m F j := ⟨pair,(gh_hold_contents Z src).2.2.2.1,jm⟩
  have ab := (gh_cut_program Z hw rb tb wb pr).1
  have test := gh_hold_search Z hw map rc tt rt (map.2.2.2.1 w wb) bb vw
    (map.2.2.2.1 a ab) uu ii
  obtain ⟨v,b,vv,sub,up,sat⟩ := (gh_hold_search_truth Z rc map.1 src pr).mp
    (test.mpr ((gh_hold_search_truth Z rt tt dst pr).mpr hit))
  have rows := gh_hold_transfer Z hw map rc tt rt tb rb wb src dst vw
  obtain ⟨fv,fb,mem,read⟩ := gh_hold_identical Z hw map rc tt rt src rows vw jm ii uu bb sub vv up sat
  exact ⟨v,b,vv,mem,sub,fv,fb,up,sat,read⟩

#print axioms gh_hold_search_truth
#print axioms gh_hold_common
end UltimateL.Intro.RankMarker
