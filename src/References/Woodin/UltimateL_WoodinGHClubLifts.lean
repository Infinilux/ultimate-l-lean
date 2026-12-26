import UltimateL_WoodinGHClubRows
import UltimateL_WoodinGHMarkedLiftSystems

/-! # Constructing full branch measures from ordinal assignments

The witness assignment space may depend on the real. Its restrictions
only have to agree with the specified finite maps on initial segments.
All measures below are constructed in the ambient ZF model. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω κ p I L D F Q G T x : M.Domain}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal J κ)
    (data : GhAssignments Z ω κ p I L D)

structure GhBranchAssignments (ω κ p L D Q G T x : M.Domain) where
  X : M.Domain
  f : M.Domain
  Y : M.Domain
  words : Rq_words_d ω p Y
  fn : Fn0_d X Y f
  rich : ∀ C, Oc_club_d κ C → ∃ a, M.mem a X ∧ GhInside a C
  partition : GhPartition (M := M) κ X
  branch : ∀ a b, Rd_entry_d a b f → ∃ q, Fn0_d ω Q q ∧ Branch_d G T q ∧ Td_zip_d x b q
  restrict : ∀ n s A t, M.mem n ω → Fn0_d n ω s → M.MemberSubset s x →
    Rd_entry_d s A L → Rd_entry_d s t D →
    ∀ C, Oc_club_d κ C → ∀ a, M.mem a X → GhInside a C →
      ∀ b, Rd_entry_d a b f → ∃ l r, M.mem l A ∧ GhInside l C ∧
        Rd_entry_d l r t ∧ M.MemberSubset r b

include Z reg in
theorem GhBranchAssignments.projects (d : GhBranchAssignments (M := M) ω κ p L D Q G T x)
    (xf : Fn0_d ω ω x) : Tp_projection_d J ω ω Q G T x := by
  obtain ⟨a,ha,_⟩ := d.rich κ (oc_self_club_l reg.isLimitOrdinal)
  obtain ⟨b,hb,ab⟩ := d.fn.2.1 a ha
  obtain ⟨q,qf,br,zip⟩ := d.branch a b ab
  have bf := (d.words b).mp hb
  refine ⟨q,fn0_function_l K qf,br,fn0_function_l K xf,fun i y => ⟨?_,?_⟩⟩
  · intro iy
    obtain ⟨c,_,ic⟩ := bf.2.1 i (xf.bound_l iy).1
    obtain ⟨u,pair⟩ := J.total y c
    exact ⟨u,c,(zip i u).mpr ⟨y,c,iy,ic,pair⟩,pair⟩
  · rintro ⟨u,c,iu,yc⟩
    obtain ⟨_,_,iy,_,pair⟩ := (zip i u).mp iu
    exact (kpair_injective_l M pair yc).1 ▸ iy

include hw wk reg data in
theorem gh_club_full_lift (d : GhBranchAssignments (M := M) ω κ p L D Q G T x)
    (table : ∀ s U, Rd_entry_d s U F ↔ M.mem s I ∧ GhClubRow (M := M) ω κ p L D s U)
    {N : M.Domain} (read : ∀ n U, Rd_entry_d n U N ↔ M.mem n ω ∧ PrefixMeasureRow_d ω x F n U) :
    Nonempty (GhFullBranchLift ω p Q G T x N κ) := by
  obtain ⟨V,image,ultra,comp⟩ := gh_image_measure Z hw wk reg d.rich d.partition d.fn
  refine ⟨⟨⟨d.Y,V,d.words,ultra,comp,?_⟩,?_⟩⟩
  · intro n U nu
    obtain ⟨nw,s,sn,sx,su⟩ := (read n U).mp nu
    have row := ((table s U).mp su).2
    obtain ⟨B,bw,u,_⟩ := gh_club_row_measure Z hw wk reg data sn row
    obtain ⟨m,_,A,t,B',sm,sa,st,bw',left⟩ := row
    obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sn).2.1 (fn0_function_l K sm).2.1
    obtain rfl := Z.1.eq_of_same_members B B' fun a => (bw a).trans (bw' a).symm
    have short := data.values _ _ _ _ _ nw sn sa st bw
    apply gh_image_projects Z d.fn ((hw.isOrdinal K).transitive.memberSubset nw) bw d.words left image u ultra
    intro C hc a ha ac b ab
    obtain ⟨l,r,hl,lc,lr,rb⟩ := d.restrict n s A t nw sn sx sa st C hc a ha ac b ab
    exact ⟨l,r,hl,lc,lr,(short.bound_l lr).2,rb⟩
  · let Y := d.Y
    let t := d.f
    obtainₛ E,h := ⟪b ∈ Y | ∃ a, rd_entry0_sat_l(a,b,t)⟫
    refine ⟨E,(image E).mpr ⟨fun b hb => ((h b).mp hb).1,κ,oc_self_club_l reg.isLimitOrdinal,
      fun a _ _ b ab => (h b).mpr ⟨(d.fn.bound_l ab).2,a,ab⟩⟩,?_⟩
    intro b hb
    obtain ⟨_,a,ab⟩ := (h b).mp hb
    exact d.branch a b ab

include hw wk reg data in
theorem gh_club_strong (space : Fseq_space_d J ω Q G)
    (branches : ∀ x, Fn0_d ω ω x → Tp_projection_d J ω ω Q G T x →
      Nonempty (GhBranchAssignments (M := M) ω κ p L D Q G T x))
    {B : M.Domain} (fn : Fn0_d I B F)
    (table : ∀ s U, Rd_entry_d s U F ↔ M.mem s I ∧ GhClubRow (M := M) ω κ p L D s U) :
    StrongPrefixHomogeneity Z ω p Q G T F := by
  apply gh_strong_homogeneity_of_full_lifts Z hw wk data.indices fn space
  · intro s n U _ sn su
    obtain ⟨Y,wy,u,_⟩ := gh_club_row_measure Z hw wk reg data sn (((table s U).mp su).2)
    exact ⟨Y,wy,u⟩
  · intro y yf yp N _ read
    obtain ⟨d⟩ := branches y yf yp
    exact gh_club_full_lift Z hw wk reg data d table read

local_alias "H" => hod_model_l Z
set_option maxHeartbeats 650000 in
theorem gh_negative_at_of_assignments {w k : H.Domain} {test : M.Domain → Prop}
    (hw' : M.IsOmega w.val) (wk' : M.mem w.val k.val) (reg' : M.IsRegularCardinal J k.val)
    (op : M.IsOrdinal p) (oi : Od_d I) (ol : Od_d L) (od : Od_d D)
    (assign : GhAssignments Z w.val k.val p I L D)
    (pair : M.IsCartesianProduct J Q w.val p) (space : Fseq_space_d J w.val Q G)
    (tree : Tree_d G T) (ot : Od_d T)
    (sound : ∀ y, Fn0_d w.val w.val y → Tp_projection_d J w.val w.val Q G T y → ¬ test y)
    (branches : ∀ y, Fn0_d w.val w.val y → ¬ test y →
      Nonempty (GhBranchAssignments (M := M) w.val k.val p L D Q G T y)) :
    GhNegativeAt Z w k test := by
  obtain ⟨B,F,fn,tab,read⟩ := gh_club_table Z hw' wk' reg' assign
  have of' := gh_club_table_od Z hw' reg'.isCardinal.1 op oi ol od tab
  refine ⟨p,I,Q,G,T,B,F,op,assign.indices,pair,space,tree,ot,of',fn,?_,?_,?_⟩
  · exact fun s _ U _ sn su => gh_club_row_measure Z hw' wk' reg' assign sn (((read s U).mp su).2)
  · exact gh_club_strong Z hw' wk' reg' assign space
      (fun y yf yp => branches y yf (sound y yf yp)) fn read
  · intro y yf
    refine ⟨sound y yf,fun no => ?_⟩
    obtain ⟨d⟩ := branches y yf no
    exact GhBranchAssignments.projects Z reg' d yf

#print axioms GhBranchAssignments.projects
#print axioms gh_club_full_lift
#print axioms gh_club_strong
#print axioms gh_negative_at_of_assignments
end UltimateL.Intro.RankMarker
