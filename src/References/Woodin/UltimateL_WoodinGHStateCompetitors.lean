import UltimateL_WoodinGHRichCofinalState
import UltimateL_WoodinGHPathRich

/-! At an actual wide indexed gap, a single old opcode and a single old
assignment work for an internally uncountable family of non-OD competitors.
Each member still has upper responses to *every* HC challenge. We select
neither a frame for each real nor a real for each challenge. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable (pat : BinarySchema 1)
set_option maxHeartbeats 6000000 in
set_predicate GhCofinalState / ghCofinalState_m (H B w q x y α U D p) in M using pat, Z, Z.1, K, J :=
  ⟪¬Od_d(y) ∧ ∃ r u, kpair0_sat_l(p,r,u) ∧
    ∀ a ∈ H, ∃ C ∈ H, a ∈ C ∧ GhStateReply(B,w,q,x,y,α,U,D,C,r,u)⟫

variable {w R q T x θ I f g α U D B : M.Domain}
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

set_option maxHeartbeats 6000000 in
theorem gh_path_uncountable_exit_state (gap : GhIndexedGap Z w R θ I x f g)
    (wide : GhThinWide Z w R x) (oq : M.IsOrdinal q) (qh : Kh_counted_d w q)
    (tt : M.TransitiveSet T) (rt : Rd_closed_d T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x)
    (bh : Kh_counted_d w B) (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (first : GhCutFrame Z B w q x α U D) :
    ∃ r u Y, M.mem r w ∧ M.mem u D ∧ ¬M.CardinalLessOrEqual J Y w ∧
      ∀ y, M.mem y Y → M.mem y R ∧ ¬Od_d y ∧ ∀ a, Kh_counted_d w a →
        ∃ C, Kh_counted_d w C ∧ M.mem a C ∧
          GhStateReply Z (ghRichAt φ cl) B w q x y α U D C r u := by
  classical
  let pat := ghRichAt φ cl
  have hw := gap.real.1
  obtain ⟨H,space⟩ := gh_hc_exists Z gap.dc gap.real
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ds,_,_⟩ := gh_move_trace Z tb rb first
  have dsmall := gh_thin_small Z hw (gh_hc_trans B bh D ds.1)
  obtainₛ P,prod := ⟪w × D⟫ using J
  obtainₛ idw,hid := ⟪idₛ(w)⟫ using J
  have ps := ZF.countable_product_l J Z hw ⟨idw,hid.1⟩ dsmall prod
  obtainₛ power,pow := ⟪𝒫(R)⟫
  obtainₛ (point) F,fn,edge := ⟪p ∈ P ↦ Y ∈ power | ∀ y, y ∈ Y ↔ y ∈ R ∧
    ghCofinalState_sat_l[pat] (H,B,w,q,x,y,α,U,D,p)⟫ using J
  case value =>
    intro p _
    obtainₛ Y,law := ⟪y ∈ R | ghCofinalState_sat_l[pat] (H,B,w,q,x,y,α,U,D,p)⟫ using J
    exact ⟨Y,(pow Y).mpr (fun y h => ((law y).mp h).1),law,
      fun V v => Z.1.eq_of_same_members Y V (fun y => (law y).trans (v y).symm)⟩
  obtainₛ X,union := ⟪y ∈ R | ∃ p ∈ P, ∃ Y, ⟨p,Y⟩[_] ∈ F ∧ y ∈ Y⟫ using J
  have read y : M.mem y X ↔ ∃ p Y, M.mem p P ∧ M.PairMember J p Y F ∧ M.mem y Y := by
    refine (union y).trans ⟨?_,?_⟩
    · rintro ⟨_,p,pp,Y,pY,yY⟩
      exact ⟨p,Y,pp,pY,yY⟩
    rintro ⟨p,Y,pp,pY,yY⟩
    exact ⟨((((edge p Y).mp pY).2 y).mp yY).1,p,pp,Y,pY,yY⟩
  have uncount : ¬M.CardinalLessOrEqual J X w := by
    intro small
    obtain ⟨y,yr,out,no,answers⟩ := gh_path_answers Z gap wide φ cl oq tt rt inside root test X small
    obtain ⟨r,u,rw,ud,all⟩ := gh_rich_cofinal_exit_state Z gap.real gap.dc φ cl (y:=y) qh bh tb rb first
      (fun e => no (e.symm ▸ gap.od)) answers
    obtain ⟨p,pr⟩ := J.total r u
    have pp := (prod p).mpr ⟨r,rw,u,ud,pr⟩
    obtain ⟨Y,_,pY⟩ := fn.2.2 p pp
    apply out ((read y).mpr ⟨p,Y,pp,pY,?_⟩)
    apply (((edge p Y).mp pY).2 y).mpr
    refine ⟨yr,no,r,u,pr,?_⟩
    intro a ah
    obtain ⟨C,ch,ac,rep⟩ := all a ((space a).mp ah)
    exact ⟨C,(space C).mpr ch,ac,rep⟩
  have big : ∃ p Y, M.mem p P ∧ M.PairMember J p Y F ∧ ¬M.CardinalLessOrEqual J Y w := by
    apply Classical.byContradiction
    intro all
    apply uncount (gh_dc_countable_indexed_union Z hw gap.dc ps fn.1 ?_ read)
    exact fun p Y pp pY => Classical.byContradiction fun nope => all ⟨p,Y,pp,pY,nope⟩
  obtain ⟨p,Y,pp,pY,ys⟩ := big
  obtain ⟨r,rw,u,ud,pr⟩ := (prod p).mp pp
  refine ⟨r,u,Y,rw,ud,ys,?_⟩
  intro y yY
  obtain ⟨yr,no,r',u',pr',all⟩ := ((((edge p Y).mp pY).2 y).mp yY)
  obtain ⟨rfl,rfl⟩ := J.injective pr pr'
  refine ⟨yr,no,?_⟩
  intro a ah
  obtain ⟨C,ch,ac,rep⟩ := all a ((space a).mpr ah)
  exact ⟨C,(space C).mp ch,ac,rep⟩

end UltimateL.Intro.RankMarker