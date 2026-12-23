import UltimateL_WoodinGHNamedSquare

/-! Descent on fixed x-source names in the actual varying comparison
squares. The same name may have a different value in each square. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {H w B C T Y q x y α e V R E m F A X k g : M.Domain}
variable {a0 b N K₁ f W P U' D' YK b' i r d j : M.Domain}
local_alias "Off" => GhNamedOffer Z H w B C T Y q x y α e V E m F
local_alias "Yes" => GhNamedYes Z H w B C T Y q x y α e V E m F
local_alias "No" => GhNamedNo Z H w B C T Y q x y α e V E m F
local_alias "Bad" => GhNamedBad Z H w B C T Y q x y α e V R E m F

private theorem data_of (be : M.mem b E) (off : Off a0 b N K₁ f W P U' D' YK b') :
    M.TransitiveSet N ∧ M.mem b' D' ∧ ∃ c G, Smem_d J c U' YK ∧ Seval_d J U' YK D' F m G := by
  obtain ⟨_,bb,_,_,_,_,_,_,up,_,_,_,_,_,_,_,typed,_,pd,data⟩ := off
  exact ⟨up.1,pd b' (typed b be b' bb),data⟩

theorem gh_named_positive_step {cy G : M.Domain} (hw : M.IsOmega w) (rc : Rd_closed_d C)
    (wc : M.mem w B) (tb : M.TransitiveSet B)
    (src : GhHoldTable Z C w V E m F cy R G)
    (be : M.mem b E) (rd : Rd_entry_d r d F) (op : Sop_d J 3 d i j)
    (iw : M.mem i w) (jr : M.mem j r) (rm : M.mem r m)
    (hit : Ssat_d J V R E F m r b) (all : No r b) :
    ∃ h, M.mem h E ∧ Ssat_d J V R E F m j h ∧ No j h := by
  obtain ⟨_,vc,es,pr,_,ev⟩ := gh_hold_contents Z src
  obtain ⟨t,h,tv,put,yes⟩ := (ssat_exists_l J Z pr ev rd op be).mp hit
  have he := gh_hold_sat_mem Z pr ev (pr.2.1.1.transitive r rm j jr) yes
  refine ⟨h,he,yes,?_⟩
  intro a0 aH
  obtain ⟨N,K₁,f,W,P,U',D',YK,b',offer,no⟩ := all a0 aH
  obtain ⟨an,bb,back,L,square⟩ := offer
  have kept := square
  obtain ⟨_,_,_,map,up,_,_,rn,_,_,_,vw,typed,wu,pd,_,_,_,ev'⟩ := square
  obtain ⟨_,_,_,_,mc,mn,emb⟩ := map.2.2.2.2
  obtain ⟨t',_,et⟩ := emb.1.1.2.2 t (map.1 V vc t tv)
  obtain ⟨h',_,eh⟩ := emb.1.1.2.2 h (map.1 E es.1 h he)
  have tw := (emb.member_l J Z hw mc mn et vw).mp tv
  have ii := map.2.2.2.1 i (tb w wc i iw)
  have put' := (gh_hold_update Z hw map rc up.1 rn bb ii et eh).mp put
  have bd := pd b' (typed b be b' bb)
  exact ⟨N,K₁,f,W,P,U',D',YK,h',⟨an,eh,back,L,kept⟩,fun acc =>
    no ((ssat_exists_l J Z pr ev' rd op bd).mpr ⟨t',h',wu t' tw,put',acc⟩)⟩

private theorem gh_named_nor {cy G : M.Domain} (hw : M.IsOmega w)
    (hc : ∀ a, M.mem a H ↔ Kh_counted_d w a)
    (src : GhHoldTable Z C w V E m F cy R G)
    (rd : Rd_entry_d r d F) (op : Sop_d J 2 d i j) (bad : Bad r b) :
    (Bad i b ∨ Bad j b) := by
  classical
  obtain ⟨be,sign⟩ := bad
  obtain ⟨_,_,_,pr,_,ev⟩ := gh_hold_contents Z src
  have old := ssat_nor_l J Z pr ev rd op be
  rcases sign with ⟨yes,all⟩|⟨no,all⟩
  · have either : Yes i b ∨ Yes j b := by
      by_cases yi : Yes i b
      · exact .inl yi
      by_cases yj : Yes j b
      · exact .inr yj
      exfalso
      have block n (fail : ¬Yes n b) : ∃ a0, M.mem a0 H ∧
          ∀ N K₁ f W P U' D' YK b', Off a0 b N K₁ f W P U' D' YK b' →
            ¬Ssat_d J U' YK D' F m n b' :=
        Classical.byContradiction fun no => fail (by
          intro a0 ah
          exact Classical.byContradiction fun none => no
            ⟨a0,ah,fun _ _ _ _ _ _ _ _ _ off hit => none ⟨_,_,_,_,_,_,_,_,_,off,hit⟩⟩)
      obtain ⟨a1,aa,bi⟩ := block i yi
      obtain ⟨a2,ab,bj⟩ := block j yj
      obtain ⟨o,to,sz,ao,bo⟩ := gh_hull_support Z hw ((hc a1).mp aa) ((hc a2).mp ab)
      have oh := (hc o).mpr (gh_counted_subset Z hw to sz (fun _ => id))
      obtain ⟨N,K₁,f,W,P,U',D',YK,b',off,neg⟩ := all o oh
      obtain ⟨tn,bd,_,_,_,ev'⟩ := data_of Z be off
      have lift a (ao : M.mem a o) : Off a b N K₁ f W P U' D' YK b' :=
        ⟨tn o off.1 a ao,off.2⟩
      exact neg ((ssat_nor_l J Z pr ev' rd op bd).mpr
        (fun dis => dis.elim (bi _ _ _ _ _ _ _ _ _ (lift a1 ao)) (bj _ _ _ _ _ _ _ _ _ (lift a2 bo))))
    exact either.elim
      (fun a => .inl ⟨be,.inr ⟨fun h => (old.mp yes) (.inl h),a⟩⟩)
      (fun a => .inr ⟨be,.inr ⟨fun h => (old.mp yes) (.inr h),a⟩⟩)
  have some : Ssat_d J V R E F m i b ∨ Ssat_d J V R E F m j b :=
    Classical.byContradiction fun none => no (old.mpr none)
  have keep n (which : n = i ∨ n = j) : No n b := by
    intro a0 ah
    obtain ⟨N,K₁,f,W,P,U',D',YK,b',off,yes⟩ := all a0 ah
    obtain ⟨_,bd,_,_,_,ev'⟩ := data_of Z be off
    exact ⟨N,K₁,f,W,P,U',D',YK,b',off,fun hit =>
      (ssat_nor_l J Z pr ev' rd op bd).mp yes
        (which.elim (fun eq => .inl (eq ▸ hit)) (fun eq => .inr (eq ▸ hit)))⟩
  exact some.elim (fun a => .inl ⟨be,.inl ⟨a,keep i (.inl rfl)⟩⟩)
    (fun a => .inr ⟨be,.inl ⟨a,keep j (.inr rfl)⟩⟩)

private theorem gh_named_atom {cy G : M.Domain} (hw : M.IsOmega w)
    (rc : Rd_closed_d C) (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (wb : M.mem w B)
    (src : GhHoldTable Z C w V E m F cy R G) (tape : GhExitTape Z w q x α V m F k g)
    (rm : M.mem r m) (be : M.mem b E) (rd : Rd_entry_d r d F)
    (atom : Sop_d J 0 d i j ∨ Sop_d J 1 d i j)
    (off : Off a0 b N K₁ f W P U' D' YK b') :
    Ssat_d J V R E F m r b ↔ Ssat_d J U' YK D' F m r b' := by
  obtain ⟨_,bb,back,L,_,_,_,map,up,_,_,rn,_,frame,_,vw,_,wu,pd,cK,GK,sn,evK⟩ := off
  obtain ⟨cx,Sx,Hx,dst⟩ := gh_hold_table Z hw up.1 rn ((gh_hold_frame Z hw rn up.1).mp frame) tape
  obtain ⟨wt,wc,ps,pr,sm,ev⟩ := gh_hold_contents Z dst
  have stable := gh_move_stable Z up.1 rn wt wc ps
  obtain ⟨bp,same⟩ := gh_hold_transfer Z hw map rc up.1 rn tb rb wb src dst vw r rm b be b' bb
  have bd := pd b' bp
  apply same.trans
  rcases atom with op|op
  · rw [ssat_op_l J Z pr ev rd 0 op b',ssat_op_l J Z pr evK rd 0 op b',
      and_iff_right bp,and_iff_right bd]
    change (∃ u v, M.PairMember J i u b' ∧ M.PairMember J j v b' ∧ M.PairMember J u v Sx) ↔
      ∃ u v, M.PairMember J i u b' ∧ M.PairMember J j v b' ∧ M.PairMember J u v YK
    apply exists_congr
    intro u
    apply exists_congr
    intro v
    apply and_congr_right
    intro iu
    apply and_congr_right
    intro jv
    have uv := (stable b' bp).1.output_mem_of_pairMember iu
    have vv := (stable b' bp).1.output_mem_of_pairMember jv
    exact ⟨fun h => (sn.2 u v).mpr ⟨wu u uv,wu v vv,((sm.2 u v).mp h).2.2⟩,
      fun h => (sm.2 u v).mpr ⟨uv,vv,((sn.2 u v).mp h).2.2⟩⟩
  · rw [ssat_op_l J Z pr ev rd 1 op b',ssat_op_l J Z pr evK rd 1 op b',and_iff_right bp,and_iff_right bd]
    rfl

set_option maxHeartbeats 7800000 in
theorem gh_named_minimum {cy G : M.Domain} (hw : M.IsOmega w) (hc : ∀ a, M.mem a H ↔ Kh_counted_d w a)
    (rc : Rd_closed_d C) (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (base : GhCutFrame Z B w q x α X A)
    (src : GhHoldTable Z C w V E m F cy R G) (tape : GhExitTape Z w q x α V m F k g)
    (seed : ∃ n b, M.mem n m ∧ Bad n b) :
    ∃ s a d i l, M.mem s m ∧ M.mem a E ∧ Rd_entry_d s d F ∧ Sop_d J 3 d i l ∧ M.mem i w ∧
      M.mem l s ∧ ¬Ssat_d J V R E F m s a ∧ Yes s a ∧ ∀ j h, M.mem j s → ¬Bad j h := by
  classical
  obtainₛ Q,read := ⟪s ∈ m | ∃ a ∈ E, GhNamedBad(H,w,B,C,T,Y,q,x,y,α,e,V,R,E,m,F,s,a)⟫ using J
  obtain ⟨j,b,jm,init⟩ := seed
  obtain ⟨s,sq,least⟩ := KP.mem_minimal_exists_d K ⟨j,(read j).mpr ⟨jm,b,init.1,init⟩⟩
  obtain ⟨sm,a,ae,bad⟩ := (read s).mp sq
  obtain ⟨_,_,_,pr,_,_⟩ := gh_hold_contents Z src
  have low n h (ns : M.mem n s) (fail : Bad n h) : False :=
    least n ((read n).mpr ⟨pr.2.1.1.transitive s sm n ns,h,fail.1,fail⟩) ns
  have wb := (gh_hold_domain Z base).1
  have wh := (hc w).mpr (gh_counted_omega_reals Z hw).1
  obtain ⟨d,sd⟩ := (pr.2.1.2.2 s).mp sm
  have noAtom i j (op : Sop_d J 0 d i j ∨ Sop_d J 1 d i j) : False := by
    rcases bad.2 with ⟨yes,all⟩|⟨no,all⟩
    · obtain ⟨_,_,_,_,_,_,_,_,_,off,neg⟩ := all w wh
      exact neg ((gh_named_atom Z hw rc tb rb wb src tape sm ae sd op off).mp yes)
    obtain ⟨_,_,_,_,_,_,_,_,_,off,yes⟩ := all w wh
    exact no ((gh_named_atom Z hw rc tb rb wb src tape sm ae sd op off).mpr yes)
  rcases pr.2.2 s d sd with ⟨i,j,op,_,_⟩|⟨i,j,op,_,_⟩|⟨i,j,op,is,js⟩|⟨i,j,op,iw,js⟩
  · exact (noAtom i j (.inl op)).elim
  · exact (noAtom i j (.inr op)).elim
  · exact (gh_named_nor Z hw hc src sd op bad).elim (fun h => (low i a is h).elim) (fun h => (low j a js h).elim)
  rcases bad.2 with ⟨yes,all⟩|⟨no,all⟩
  · obtain ⟨h,he,accept,again⟩ := gh_named_positive_step Z hw rc wb tb src ae sd op iw js sm yes all
    exact (low j h js ⟨he,.inl ⟨accept,again⟩⟩).elim
  exact ⟨s,a,d,i,j,sm,ae,sd,op,iw,js,no,all,low⟩

#print axioms gh_named_positive_step
#print axioms gh_named_minimum
end UltimateL.Intro.RankMarker
