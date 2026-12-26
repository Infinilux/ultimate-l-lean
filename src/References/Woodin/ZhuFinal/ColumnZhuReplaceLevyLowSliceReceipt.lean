import ColumnZhuReplaceLevyLowSlice
import ColumnZhuReplaceFirstProductWithLow

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5500000

theorem zhu_slice_low_projection
    {w lam K D D0 D1 P R Q T A U C S F:M.Domain}
    (hw:M.IsOmega w)
    (whole:ZhuLevySlice Z w lam K D P R)
    (left:ZhuLevySlice Z w lam K D0 Q T)(right:ZhuLevySlice Z w lam K D1 A U)
    (part:∀ξ,M.mem ξ D↔M.mem ξ D0∨M.mem ξ D1)
    (prod:Prod_d Z Q T A U C S)
    (reads:∀c p,Entry_d M c p F↔M.mem c C∧∃q a,KPair_d M c q a∧∀x,M.mem x p↔M.mem x q∨M.mem x a)
    {G:M.Domain→Prop}(g:Generic_d M P R P G)
    {p:M.Domain}(pp:M.mem p Q):
    (∃c q,Pull_generic_d M F G c∧KPair_d M c p q)↔G p:=by
  have pP:M.mem p P:=by
    obtain ⟨fn,lv⟩:=(left.conditions p).mp pp
    exact (whole.conditions p).mpr ⟨fn,fun x y xy=>by
      obtain ⟨ξ,ξD,n,nw,px,yξ⟩:=lv x y xy
      exact ⟨ξ,(part ξ).mpr (.inl ξD),n,nw,px,yξ⟩⟩
  constructor
  · rintro ⟨c,q,⟨v,cv,vg⟩,cp⟩
    obtain ⟨_,p',q',cp',read⟩:=(reads c v).mp cv
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M cp cp'
    exact g.upward v p vg pP ((whole.order v p).mpr
      ⟨(g.proper v vg).1,pP,fun x h=>(read x).mpr (.inl h)⟩)
  · intro hp
    obtain ⟨o,empty⟩:=KP.exists_empty (ZF.modelsKP Z)
    have oA:=(right.empty Z hw empty).1
    obtain ⟨c,cp⟩:=I.total p o
    have cv:Entry_d M c p F:=(reads c p).mpr ⟨(prod.pair c).mpr ⟨p,pp,o,oA,cp⟩,
      p,o,cp,fun x=>⟨Or.inl,fun h=>h.elim id (fun h=>(empty _ h).elim)⟩⟩
    exact ⟨c,o,⟨p,cv,hp⟩,cp⟩

theorem zhu_replace_levy_low_slice_with_receipt
    {w lam K κ a D D0 D1 Dh P0 R0 P1 R1 Q0 T0 Q1 T1 A U Pfull Rfull:M.Domain}
    (hw:M.IsOmega w)(ol:M.IsOrdinal lam)(big:M.IsUncountableCardinal I w κ)(succ:M.SuccessorOf a κ)
    (whole0:ZhuLevySlice Z w lam K D P0 R0)
    (whole1:ZhuLevySlice Z w lam K lam P1 R1)
    (left0:ZhuLevySlice Z w lam K D0 Q0 T0)
    (left1:ZhuLevySlice Z w lam K D1 Q1 T1)
    (right:ZhuLevySlice Z w lam K Dh A U)
    (part0:∀ξ,M.mem ξ D↔M.mem ξ D0∨M.mem ξ Dh)
    (part1:∀ξ,M.mem ξ lam↔M.mem ξ D1∨M.mem ξ Dh)
    (disj0:∀ξ,M.mem ξ D0→¬M.mem ξ Dh)
    (disj1:∀ξ,M.mem ξ D1→¬M.mem ξ Dh)
    (d0:M.MemberSubset D0 a)(d1:M.MemberSubset D1 a)
    (u0:M.MemberSubset D0 lam)(u1:M.MemberSubset D1 lam)
    (κ0:M.mem κ D0)(κ1:M.mem κ D1)
    (high:Levy Z w lam K Pfull Rfull)
    {G0:M.Domain→Prop}(g0:Generic_d M P0 R0 P0 G0):
    ∃ G1:M.Domain→Prop,Generic_d M P1 R1 P1 G1∧
      Miso_over_d (extension_l M Z P0 R0 P0 G0) (extension_l M Z P1 R1 P1 G1)
        (Gval_d M P0 R0 P0 G0) (Gval_d M P1 R1 P1 G1)∧
      (∀p,M.mem p A→(G0 p↔G1 p))∧
      Miso_over_d (extension_l M Z Q0 T0 Q0 (fun q=>M.mem q Q0∧G0 q))
        (extension_l M Z Q1 T1 Q1 (fun q=>M.mem q Q1∧G1 q))
        (Gval_d M Q0 T0 Q0 (fun q=>M.mem q Q0∧G0 q))
        (Gval_d M Q1 T1 Q1 (fun q=>M.mem q Q1∧G1 q)):=by
  obtain ⟨C0,S0,F0,prod0,OC0,dm0,read0⟩:=zhu_levy_slice_product Z hw whole0 left0 right part0 disj0
  obtain ⟨C1,S1,F1,prod1,OC1,dm1,read1⟩:=zhu_levy_slice_product Z hw whole1 left1 right part1 disj1
  let O0:=whole0.poset Z
  let O1:=whole1.poset Z
  let H0:=Pull_generic_d M F0 G0
  obtain ⟨p0,pG0⟩:=g0.inhabited
  have hit:∃q,H0 q:=(dm0.regular_l O0).dense_hit_l Z O0 g0 pG0 (fun q hq=>dm0.dense q hq.1 hq.2.1)
  have h0:Generic_d M C0 S0 C0 H0:=reg_generic_l OC0 O0 Z (dm0.regular_l O0) g0 hit
  obtain ⟨o,empty⟩:=KP.exists_empty (ZF.modelsKP Z)
  have ⟨o0,top0⟩:=left0.empty Z hw empty
  have ⟨o1,top1⟩:=left1.empty Z hw empty
  obtain ⟨H1,h1,iso,highRead,J0,J1,j0,j1,lowIso⟩:=zhu_replace_first_product_with_low Z prod0 prod1 (left0.poset Z) (left1.poset Z) (right.poset Z)
    OC0 OC1 o0 top0 o1 top1 (fun {_} h=>zhu_levy_slice_replace CM hw ol big succ left0 left1 d0 d1 u0 u1 κ0 κ1 high h) h0
  let G1:=Push_generic_d P1 R1 F1 H1
  have g1:Generic_d M P1 R1 P1 G1:=zhu_dense_push_global Z dm1 OC1 O1 h1
  have i0:=dm0.ground_l Z OC0 O0 g0
  have i1:=dm1.ground_l Z OC1 O1 g1
  have eq:Pull_generic_d M F1 G1=H1:=dm1.pull_push_l Z OC1 O1 h1
  rw [eq] at i1
  have highRead0 p (pA:M.mem p A):G0 p↔G1 p:=by
    have r0:=zhu_slice_high_projection CM hw whole0 left0 right part0 prod0 read0 g0 pA
    have r1:=zhu_slice_high_projection CM hw whole1 left1 right part1 prod1 read1 g1 pA
    rw [eq] at r1
    exact r0.symm.trans ((highRead p).trans r1)
  have eq0:J0=(fun q=>M.mem q Q0∧G0 q):=by
    funext q
    apply propext
    constructor
    · intro h
      obtain ⟨c,p,hc,cp⟩:=(j0 q).mp h
      obtain ⟨a0,qa,b0,pa,kp⟩:=(prod0.pair c).mp (h0.proper c hc).1
      have qQ:M.mem q Q0:=(kpair_injective_l M kp cp).1 ▸ qa
      exact ⟨qQ,(zhu_slice_low_projection CM hw whole0 left0 right part0 prod0 read0 g0 qQ).mp ⟨c,p,hc,cp⟩⟩
    · rintro ⟨qQ,qG⟩
      exact (j0 q).mpr ((zhu_slice_low_projection CM hw whole0 left0 right part0 prod0 read0 g0 qQ).mpr qG)
  have eq1:J1=(fun q=>M.mem q Q1∧G1 q):=by
    funext q
    apply propext
    constructor
    · intro h
      obtain ⟨c,p,hc,cp⟩:=(j1 q).mp h
      obtain ⟨a0,qa,b0,pa,kp⟩:=(prod1.pair c).mp (h1.proper c hc).1
      have qQ:M.mem q Q1:=(kpair_injective_l M kp cp).1 ▸ qa
      have rr:=zhu_slice_low_projection CM hw whole1 left1 right part1 prod1 read1 g1 qQ
      rw [eq] at rr
      exact ⟨qQ,rr.mp ⟨c,p,hc,cp⟩⟩
    · rintro ⟨qQ,qG⟩
      have rr:=zhu_slice_low_projection CM hw whole1 left1 right part1 prod1 read1 g1 qQ
      rw [eq] at rr
      exact (j1 q).mpr (rr.mpr qG)
  exact ⟨G1,g1,i0.symm_l.trans_l (iso.trans_l i1),highRead0,eq0 ▸ eq1 ▸ lowIso⟩

#print axioms zhu_slice_low_projection
#print axioms zhu_replace_levy_low_slice_with_receipt
end UltimateL.RouteCol
