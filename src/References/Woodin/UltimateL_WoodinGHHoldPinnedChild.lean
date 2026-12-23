import UltimateL_WoodinGHHoldReturn

/-! A strict child can be retained over cofinally many fresh challenges
when the return maps fix its parent assignment. The child index and its
updated assignment are chosen before the fresh challenge. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def GhHoldRowSign (sign : Bool) (C w V E m F j b : M.Domain) : Prop :=
  ∃ c S H, GhHoldTable Z C w V E m F c S H ∧
    if sign then Ssat_d J V S E F m j b else ¬ Ssat_d J V S E F m j b

/-- The positive frame and the assignment are literal fixed objects.
The opposite answer refutes that same assignment beyond every
counted challenge, in a frame containing the positive frame. -/
def GhHoldPinnedCofinal (φ : Formula 1 2) (w q α pos neg m F j b : M.Domain) : Prop :=
  ∃ A V E, Kh_counted_d w A ∧ M.TransitiveSet A ∧ Rd_closed_d A ∧
    GhCutFrame Z A w q pos α V E ∧ GhMovePoint (M := M) φ A q pos ∧
    GhHoldRowSign Z true A w V E m F j b ∧
    ∀ a, Kh_counted_d w a → ∃ T U D,
      Kh_counted_d w T ∧ M.TransitiveSet T ∧ Rd_closed_d T ∧ M.mem A T ∧ M.mem a T ∧
      GhCutFrame Z T w q neg α U D ∧ GhMovePoint (M := M) φ T q neg ∧
      GhHoldRowSign Z false T w U D m F j b

set_option maxHeartbeats 4900000 in
theorem gh_hold_pinned_child {B C w q x y α X A V E r u : M.Domain}
    (hw : M.IsOmega w) (φ : Formula 1 2)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (ch : Kh_counted_d w C) (tc : M.TransitiveSet C) (rc : Rd_closed_d C) (bc : M.mem B C)
    (base : GhCutFrame Z B w q x α X A)
    (first : GhCutFrame Z C w q x α V E) (pass : GhMovePoint (M := M) φ C q x)
    (again : GhHoldReturn Z φ B C w q x y α V E r u)
    (fixed : ∀ {T b f}, GhEchoArrow Z true w x B C q b T q f → Rd_entry_d u u f) :
    ∃ m F k g d i j b, GhExitTape Z w q x α V m F k g ∧ M.mem r m ∧
      Rd_entry_d r d F ∧ Sop_d J 3 d i j ∧ M.mem i w ∧ M.mem j r ∧
      (GhHoldPinnedCofinal Z φ w q α x y m F j b ∨
        GhHoldPinnedCofinal Z φ w q α y x m F j b) := by
  classical
  obtain ⟨Y,U,D,v,b,yh,ty,ry,cy,second,passy,_,held,next⟩ := again
  obtain ⟨m,F,k,g,c,a,S,R,H,G,tape,sm,sn,ev,ev',_,_,rm,ue,_,d,i,j,
    rd,op,iw,jr,vU,_,up,hit,absent⟩ := held
  obtain ⟨c₀,S₀,H₀,src⟩ := gh_hold_table Z hw tc rc first tape
  obtain ⟨c₁,S₁,H₁,mid⟩ := gh_hold_table Z hw ty ry second tape
  obtain ⟨_,_,space,pr,sm₀,_⟩ := gh_hold_contents Z src
  obtain ⟨_,_,_,_,sm₁,_⟩ := gh_hold_contents Z mid
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 sm sm₀
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 sn sm₁
  have jm := pr.2.1.1.transitive r rm j jr
  by_cases yes : Ssat_d J V S E F m r u
  · obtain ⟨z,b₀,zV,upd,truth⟩ := (ssat_exists_l J Z pr ev rd op ue).mp yes
    have bE := gh_hold_sat_mem Z pr ev jm truth
    have bC := tc E space.1 b₀ bE
    have ⟨vu,de,_,_⟩ := gh_hold_nested Z tc rc ty (ty C cy) first second
    have bD := de b₀ bE
    refine ⟨m,F,k,g,d,i,j,b₀,tape,rm,rd,op,iw,jr,.inl
      ⟨C,V,E,ch,tc,rc,first,pass,⟨c,S,H₀,src,truth⟩,?_⟩⟩
    intro o oh
    obtain ⟨T,W,P,f,th,fh,oT,YT,xArrow,rT,third,passx,drop,
      L,U',D',h,v',b',lh,hh,yArrow,rL,fourth,passL,uw,vv,bb,out,atL⟩ := next o oh
    obtain ⟨tl,yl,tL,_,_,el,_,_,_,_,keep⟩ := yArrow
    have lift : GhHullMap Z w L C Y h := ⟨ty,gh_thin_small Z hw yh,ty C cy,keep,el⟩
    obtain ⟨c₂,S₂,H₂,dst⟩ := gh_hold_table Z hw tl rL fourth tape
    have uw' := gh_hold_levels Z hw lift ry tl rL first second fourth
    have rows := gh_hold_transfer Z hw lift ry tl rL tc rc (gh_hold_domain Z first).1 mid dst uw'
    have read := (rows j jm b₀ bD b₀ (keep b₀ bC)).2
    exact ⟨L,U',D',lh,tl,rL,tl Y yl C cy,tl T tL o oT,fourth,passL,
      ⟨c₂,S₂,H₂,dst,fun sat => absent z zV b₀ upd (read.mpr sat)⟩⟩
  · refine ⟨m,F,k,g,d,i,j,b,tape,rm,rd,op,iw,jr,.inr
      ⟨Y,U,D,yh,ty,ry,second,passy,⟨a,R,H₁,mid,hit⟩,?_⟩⟩
    intro o oh
    obtain ⟨T,W,P,f,th,fh,oT,YT,xArrow,rT,third,passT,_⟩ := next o oh
    have uu := fixed xArrow
    obtain ⟨tt,ct,_,_,_,el,_,_,_,_,keep⟩ := xArrow
    have lift : GhHullMap Z w T B C f := ⟨tc,gh_thin_small Z hw ch,tc B bc,keep,el⟩
    obtain ⟨c₂,S₂,H₂,dst⟩ := gh_hold_table Z hw tt rT third tape
    have vw := gh_hold_levels Z hw lift rc tt rT base first third
    have rows := gh_hold_transfer Z hw lift rc tt rT tb rb (gh_hold_domain Z base).1 src dst vw
    have uw := (gh_hold_nested Z ty ry tt (tt Y YT) second third).1
    refine ⟨T,W,P,th,tt,rT,YT,oT,third,passT,⟨c₂,S₂,H₂,dst,?_⟩⟩
    intro sat
    have old := (gh_hold_pullback Z src dst rows rd op ue uu).mpr ⟨v,b,uw v vU,up,sat⟩
    exact yes ((ssat_exists_l J Z pr ev rd op ue).mpr old)


/-- A pinned disagreement cannot terminate in equality or membership:
both evaluators read the same values from the very same assignment. -/
theorem gh_hold_pinned_no_atom {φ : Formula 1 2} {w q α x y m F j b d i l : M.Domain}
    (pinned : GhHoldPinnedCofinal Z φ w q α x y m F j b)
    (rd : Rd_entry_d j d F) (atom : Sop_d J 0 d i l ∨ Sop_d J 1 d i l) : False := by
  obtain ⟨C,V,E,ch,tc,rc,first,_,⟨c,S,H,src,yes⟩,next⟩ := pinned
  obtain ⟨T,W,P,_,tt,rT,cT,_,second,_,⟨a,R,G,dst,no⟩⟩ := next C ch
  obtain ⟨wc,vc,space,pr,sm,ev⟩ := gh_hold_contents Z src
  obtain ⟨_,_,_,_,sn,ev'⟩ := gh_hold_contents Z dst
  have jm := (pr.2.1.2.2 j).mpr ⟨d,rd⟩
  have be := gh_hold_sat_mem Z pr ev jm yes
  obtain ⟨vw,ep,stable,_⟩ := gh_hold_nested Z tc rc tt (tt C cT) first second
  have bp := ep b be
  have ff := (stable b be).1
  apply no
  rcases atom with op | op
  · rw [ssat_op_l J Z pr ev rd 0 op b,and_iff_right be] at yes
    rw [ssat_op_l J Z pr ev' rd 0 op b,and_iff_right bp]
    obtain ⟨z,t,iz,lt,zt⟩ := yes
    have zv := ff.output_mem_of_pairMember iz
    have tv := ff.output_mem_of_pairMember lt
    exact ⟨z,t,iz,lt,(sn.2 z t).mpr ⟨vw z zv,vw t tv,((sm.2 z t).mp zt).2.2⟩⟩
  · rw [ssat_op_l J Z pr ev rd 1 op b,and_iff_right be] at yes
    rw [ssat_op_l J Z pr ev' rd 1 op b,and_iff_right bp]
    exact yes


end UltimateL.Intro.RankMarker
