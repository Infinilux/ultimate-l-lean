import UltimateL_WoodinGHCofinalStateCover
import UltimateL_WoodinGHExitAtState
import UltimateL_WoodinGHRichCofinal

/-! For a fixed competing real at a fixed countable code, one and the same
old opcode *and full old assignment* produce a signed new-witness exit in
upper decoding frames containing any prescribed HC challenge. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R q x y α U D B : M.Domain} (real : Baire_d J w R) (dc : Dc_d J w)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)
include real dc in
set_option maxHeartbeats 5000000 in
theorem gh_rich_cofinal_exit_state (qh : Kh_counted_d w q)
    (bh : Kh_counted_d w B) (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (first : GhCutFrame Z B w q x α U D) (ne : y ≠ x)
    (answers : GhRichAnswers (M:=M) φ w q y) :
    ∃ r u, M.mem r w ∧ M.mem u D ∧ ∀ a, Kh_counted_d w a →
      ∃ C, Kh_counted_d w C ∧ M.mem a C ∧
        GhStateReply Z (ghRichAt φ cl) B w q x y α U D C r u := by
  let pat := ghRichAt φ cl
  obtain ⟨H,space⟩ := gh_hc_exists Z dc real
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ds,_,_⟩ := gh_move_trace Z tb rb first
  have dsmall := gh_thin_small Z real.1 (gh_hc_trans B bh D ds.1)
  obtainₛ P,prod := ⟪w × D⟫ using J
  obtainₛ idw,hid := ⟪idₛ(w)⟫ using J
  have small := ZF.countable_product_l J Z real.1 ⟨idw,hid.1⟩ dsmall prod
  obtainₛ X,cup := ⟪P ∪ H⟫
  obtainₛ L,_rel,edge := ⟪p,C ∈ X | p ∈ P ∧ C ∈ H ∧ ∃ r u,
    kpair0_sat_l(p,r,u) ∧ ghStateReply_sat_l[pat] (B,w,q,x,y,α,U,D,C,r,u)⟫ using J
  have tr p C (pc : M.PairMember J p C L) : M.TransitiveSet C := by
    obtain ⟨_,_,_,_,_,_,_,reply⟩ := (edge p C).mp pc
    exact reply.1
  obtain ⟨p,pp,all⟩ := gh_cofinal_hc_label Z real.1 dc space small tr (by
    intro a ah
    obtain ⟨b,tb',sb,ab,bb⟩ := gh_hull_support Z real.1 ((space a).mp ah) bh
    have hb := gh_counted_subset Z real.1 tb' sb (show M.MemberSubset b b from fun _ h => h)
    obtain ⟨C,q',ch,tc,bc,wc,_,_,eq,_,rc,hit,test⟩ := answers b hb
    obtain rfl := eq qh
    have bC := tc b bc B bb
    obtain ⟨β,V,E,second⟩ := (gh_cut_frames Z tc rc real.1 wc).mp hit
    obtain ⟨exit,_⟩ := gh_rich_anchored_rank_exit Z real.1 tb rb tc rc (tc B bC) first second ne
    obtain ⟨r,u,rw,ud,atState⟩ := gh_exit_state_of_anchor Z real.1 exit
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,es,_,_⟩ := gh_move_trace Z tc rc second
    have rep : GhStateReply Z pat B w q' x y α U D C r u :=
      ⟨tc,rc,bC,wc,(gh_cut_decodes tc).mpr hit,(gh_rich_point φ cl tc).mpr test,V,E,
        (gh_move_domain Z tc second).mpr rfl,es,atState⟩
    obtain ⟨p,pair⟩ := J.total r u
    have pp := (prod p).mpr ⟨r,rw,u,ud,pair⟩
    have C_h := (space C).mpr ch
    exact ⟨p,C,pp,(edge p C).mpr ⟨(cup p).mpr (.inl pp),(cup C).mpr (.inr C_h),
      pp,C_h,r,u,pair,rep⟩,tc b bc a ab⟩)
  obtain ⟨r,rw,u,ud,pair⟩ := (prod p).mp pp
  refine ⟨r,u,rw,ud,?_⟩
  intro a ah
  obtain ⟨C,pc,ac⟩ := all a ((space a).mpr ah)
  obtain ⟨_,_,_,ch,r',u',pair',rep⟩ := (edge p C).mp pc
  obtain ⟨rfl,rfl⟩ := J.injective pair pair'
  exact ⟨C,(space C).mp ch,ac,rep⟩

end UltimateL.Intro.RankMarker