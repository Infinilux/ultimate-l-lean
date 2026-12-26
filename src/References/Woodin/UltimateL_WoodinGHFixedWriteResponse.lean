import UltimateL_WoodinGHTruthPivotDeparture

/-! At the first departing existential, the parent assignment is fixed.
Transport its actual update, not the later terminal assignment. The only
non-cross-carrier alternative is a moved write outside the rival carrier,
read at exactly its written slot on a genuine distinguishing play. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w B C T q x α X A V E U D W P r u v b e m F k g R S : M.Domain}
variable {s a c p l t h : M.Domain}

def GhDepartureCross (w U S D W Y P m F l a p t h t' h' : M.Domain) : Prop :=
  ∃ z b, ((z = t ∧ b = h) ∨ (z = t' ∧ b = h')) ∧ M.mem p w ∧
    M.mem z U ∧ M.mem z W ∧ Senv_update_d J a p z b ∧ M.mem b D ∧ M.mem b P ∧
    (GhRowSplit Z U S D W Y P F m l b ∨ GhRowSplit Z W Y P U S D F m l b)

set_option maxHeartbeats 7800000 in
theorem gh_fixed_write_response (hw : M.IsOmega w)
    (orig : GhHullMap Z w T B C e) (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (rc : Rd_closed_d C)
    (base : GhCutFrame Z B w q x α X A) (first : GhCutFrame Z C w q x α V E)
    (top : GhCutFrame Z T w q x α W P)
    (vu : M.MemberSubset V U) (uw : M.MemberSubset U W) (ed : M.MemberSubset E D)
    (rivalStable : GhStableSpace Z w U D)
    (atV : GhTruthAt Z w q x α V U E D m F k g R S r u v b)
    (depart : GhTruthDepartureAt Z w V R E U S D F m k g B X A r u s a c p l t h)
    (fixA : Rd_entry_d a a e) :
    ∃ Y t' h', Rd_entry_d t t' e ∧ Rd_entry_d h h' e ∧ M.mem t' W ∧
      Senv_update_d J a p t' h' ∧ M.mem h' P ∧
      (Ssat_d J V R E F m l h ↔ Ssat_d J W Y P F m l h') ∧
      (GhDepartureCross Z w U S D W Y P m F l a p t h t' h' ∨
       (¬M.mem t' U ∧ t ≠ t' ∧ GhRowSplit Z V R E U S D F m s a ∧
        ¬Ssat_d J W Y P F m l h ∧ Ssat_d J W Y P F m l h' ∧
        GhLiveAtomicPlay Z w W Y P F m l h h' p t t')) := by
  classical
  obtain ⟨sm,_,_,_,tv,_,_,_,rd,op,pw,_,upd,_,before,edge,_⟩ := depart
  obtain ⟨tape,⟨_,_,_,_,smR,_,_,evS⟩,_⟩ := atV
  obtain ⟨u₁,R',G,src⟩ := gh_hold_table Z hw orig.1 rc first tape
  obtain ⟨u₂,Y,H,dst⟩ := gh_hold_table Z hw tt rt top tape
  obtain ⟨_,vc,es,pr,smR',evR⟩ := gh_hold_contents Z src
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 smR smR'
  obtain ⟨wt,wtgt,ps,_,_,evY⟩ := gh_hold_contents Z dst
  have stable := gh_move_stable Z tt rt wt wtgt ps
  have vw := gh_hold_levels Z hw orig rc tt rt base first top
  have wb := (gh_hold_domain Z base).1
  have rows := gh_hold_transfer Z hw orig rc tt rt tb rb wb src dst vw
  have ae := edge.2.1
  have lm := edge.2.2.1
  have he := edge.2.2.2.2.1
  have ad := ed a ae
  have hd := ed h he
  have tu := vu t tv
  have tw := uw t tu
  obtain ⟨ap,sameParent⟩ := rows s sm a ae a fixA
  have hp := (stable a ap).2 p pw t tw h upd
  obtain ⟨_,_,_,_,mc,mt,emb⟩ := orig.2.2.2.2
  obtain ⟨t',_,et⟩ := emb.1.1.2.2 t (orig.1 V vc t tv)
  obtain ⟨h',_,eh⟩ := emb.1.1.2.2 h (orig.1 E es.1 h he)
  have t'w := (emb.member_l J Z hw mc mt et vw).mp tv
  have fixP := orig.2.2.2.1 p (tb w wb p pw)
  have upd' := (gh_hold_update Z hw orig rc tt rt fixA fixP et eh).mp upd
  obtain ⟨h'p,sameChild⟩ := rows l lm h he h' eh
  refine ⟨Y,t',h',et,eh,t'w,upd',h'p,sameChild,?_⟩
  have old := ssat_exists_l J Z pr evR rd op ae
  have rival := ssat_exists_l J Z pr evS rd op ad
  have new := ssat_exists_l J Z pr evY rd op ap
  have signs := before.2.2.2.2.2.1
  have ends := (gh_truth_follow Z before edge).2.2.2.2.2.1
  by_cases ok : Ssat_d J V R E F m l h
  · have yes := old.mpr ⟨t,h,tv,upd,ok⟩
    have sign := signs.resolve_right (fun n => n.2 yes)
    have reject (z b) (zu : M.mem z U) (put : Senv_update_d J a p z b) :
        ¬Ssat_d J U S D F m l b := fun acc => sign.2 (rival.mpr ⟨z,b,zu,put,acc⟩)
    by_cases literal : Ssat_d J W Y P F m l h
    · exact .inl ⟨t,h,.inl ⟨rfl,rfl⟩,pw,tu,tw,upd,hd,hp,.inr ⟨literal,reject t h tu upd⟩⟩
    by_cases common : M.mem t' U
    · exact .inl ⟨t',h',.inr ⟨rfl,rfl⟩,pw,common,t'w,upd',
        (rivalStable a ad).2 p pw t' common h' upd',h'p,.inr ⟨sameChild.mp ok,reject t' h' common upd'⟩⟩
    have ne : t ≠ t' := fun eq => common (eq ▸ tu)
    refine .inr ⟨common,ne,sign,literal,sameChild.mp ok,?_⟩
    obtain ⟨Q,G,I,b₁,b₂,n,z,z',diag,corr,play,atom,_,nz,nz',nzNe,hn,hn'⟩ :=
      gh_pivot_sync_atomic Z pr evY stable lm hp h'p (fun eq => literal (eq.mpr (sameChild.mp ok)))
    have np : n = p := by
      apply Classical.byContradiction
      intro dif
      have lft := ((upd.2 n z).mp hn).resolve_left (fun v => dif v.1)
      have rgt := ((upd'.2 n z').mp hn').resolve_left (fun v => dif v.1)
      exact nzNe ((stable a ap).1.1.2 n z z' lft.2 rgt.2)
    subst n
    have zt := ((upd.2 p z).mp hn).resolve_right (fun f => f.1 rfl)
    have z't := ((upd'.2 p z').mp hn').resolve_right (fun f => f.1 rfl)
    exact ⟨Q,G,I,b₁,b₂,diag,corr,play,atom,zt.2 ▸ nz,z't.2 ▸ nz'⟩
  have yes := (ends.resolve_left (fun y => ok y.1)).1
  have sign := signs.resolve_left (fun y => y.2 (rival.mpr ⟨t,h,tu,upd,yes⟩))
  have no : ¬Ssat_d J W Y P F m l h :=
    fun accept => sign.2 (sameParent.mpr (new.mpr ⟨t,h,tw,upd,accept⟩))
  exact .inl ⟨t,h,.inl ⟨rfl,rfl⟩,pw,tu,tw,upd,hd,hp,.inl ⟨yes,no⟩⟩

#print axioms gh_fixed_write_response
end UltimateL.Intro.RankMarker
