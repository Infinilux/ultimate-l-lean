import UltimateL_WoodinGHMartinRoutedCut
import UltimateL_WoodinGHMartinNestedRange

/-! The bad payoff is compatible with the actual nested first-exit
map. A strict comparison persists at the deeper cut. If the two
earlier words are equal, the right-hand later cut is already a valid
later cut of the left witness, because they have that same prefix. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal LargeCardinal
open UltimateL.Intro.WeakCollapse UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
set_option maxHeartbeats 1800000 in
theorem gh_ms_lift_left_cut {w δ G k l r s u u' v : M.Domain}
    (hw : M.IsOmega w) (rf : Fn0_d w δ r)
    (old : GhMSCut (M:=M) w δ G k r u) (new : GhMSCut (M:=M) w δ G l r u')
    (target : GhMSCut (M:=M) w δ G l s v) (ext : M.MemberSubset u u')
    (le : GhMSCutLex (M:=M) w u v) :
    GhMSCutLex (M:=M) w u' v := by
  rcases le with eq | ⟨i,iw,agree,a,b,ia,ib,ab⟩
  · have eq' : u=v := Z.1.eq_of_same_members u v eq
    obtain ⟨m,mw,vf,vs,out,past⟩ := target
    obtain ⟨_,_,_,ur,_,_⟩ := old
    have vr : M.MemberSubset v r := eq' ▸ ur
    have vf' := fn0_function_l K vf
    have oldRestriction := (ds_restrict_iff_l J vf' (fn0_function_l K rf).1).mpr vr
    have also : GhMSCut (M:=M) w δ G l r v := by
      refine ⟨m,mw,vf,vr,out,?_⟩
      intro j jm q h
      have qr' := (ds_restrict_iff_l J (fn0_function_l K h.1) (fn0_function_l K rf).1).mpr h.2
      have qv := ds_prefix_mono_l J (fn0_function_l K h.1) vf'.1 qr' oldRestriction
        (((hw.isOrdinal K).mem mw).transitive.memberSubset jm)
      exact past j jm q ⟨h.1,fun s hs => vs s (qv s hs)⟩
    have eqv : u'=v := gh_martin_cut_unique Z hw (fn0_function_l K rf).1 new also
    exact .inl (eqv ▸ fun _ => Iff.rfl)
  · obtain ⟨m,mw,uf,_,_,_⟩ := old
    obtain ⟨_,_,u'f,_,_,_⟩ := new
    have atNew {j d : M.Domain} (p : Rd_entry_d j d u) : Rd_entry_d j d u' := by
      obtain ⟨a,aa,h⟩ := p
      exact ⟨a,aa,ext a h⟩
    have in' := (uf.bound_l ia).1
    have same : GhAgree (M:=M) i u' u := by
      intro j ji d
      constructor
      · intro jd
        obtain ⟨a,_,ja⟩ := uf.2.1 j (((hw.isOrdinal K).mem mw).transitive i in' j ji)
        have eq : a=d := (fn0_function_l K u'f).1.2 _ _ _ (atNew ja) jd
        exact eq ▸ ja
      · exact atNew
    exact .inr ⟨i,iw,fun j ji d => (same j ji d).trans (agree j ji d),a,b,atNew ia,ib,ab⟩

set_option maxHeartbeats 2000000 in
theorem gh_ms_nested_source_cut
    {w R I e k l D D' Q₀ F π δ digit G x r u : M.Domain}
    (real : Baire_d J w R) (kw : M.mem k w) (lw : M.mem l w) (kl : M.MemberSubset k l)
    (map : GhMSNestedMap Z w R I e k l D D' Q₀ F π)
    (pf : Fn0_d δ w digit) (gate : GhMSDomainGate (M:=M) w δ I e digit G)
    (xf : Fn0_d w w x) (rf : Fn0_d w δ r) (inp : GhMSInputWord (M:=M) digit r x)
    (old : GhMSCut (M:=M) w δ G k r u) :
    ∃ v, GhMSCut (M:=M) w δ G l r v ∧ M.MemberSubset u v := by
  let hw := real.1
  let ow := hw.isOrdinal K
  obtain ⟨a,t,s,c,d,first⟩ := gh_martin_first_exit Z hw map.oldFinite map.oldWords map.oldRoot xf
  obtain ⟨b,t',s',c',d',last⟩ := gh_martin_first_exit Z hw map.newFinite map.newWords map.newRoot xf
  have subD : M.MemberSubset D D' := by
    intro h hD
    obtain ⟨hi,i,ik,addr⟩ := (map.old h).mp hD
    exact (map.new h).mpr ⟨hi,i,kl i ik,addr⟩
  have tt' : M.MemberSubset t t' := by
    rcases ow.compare_eq_l Z.1 first.tw last.tw with eq | lt | gt
    · exact eq ▸ fun _ => id
    · exact (ow.mem last.tw).transitive.memberSubset lt
    · exact (last.child_missing (subD c' (first.earlier t' c' gt last.child last.child_prefix))).elim
  obtain ⟨s₀,s₀f,s₀r,s₀cut⟩ := gh_ms_cut_from_numbered_exit Z real kw map.old map.oldClosed pf gate xf rf inp first
  obtain ⟨s₁,s₁f,s₁r,s₁cut⟩ := gh_ms_cut_from_numbered_exit Z real lw map.new map.newClosed pf gate xf rf inp last
  have eq : u=s₀ := gh_martin_cut_unique Z hw (fn0_function_l K rf).1 old s₀cut
  exact ⟨s₁,s₁cut,eq.symm ▸ ds_prefix_mono_l J (fn0_function_l K s₀f) (fn0_function_l K s₁f).1 s₀r s₁r tt'⟩

set_option maxHeartbeats 1800000 in
theorem gh_ms_nested_packed_cuts
    {w R I e k l D D' Q₀ F π P Q δ J₀ digit G x y f h h' r r' : M.Domain}
    (real : Baire_d J w R) (kw : M.mem k w) (lw : M.mem l w)
    (map : GhMSNestedMap Z w R I e k l D D' Q₀ F π)
    (chart : GhMSLexChart Z w P Q δ J₀) (pair : M.IsCartesianProduct J Q w P)
    (pf : Fn0_d δ w digit) (gate : GhMSDomainGate (M:=M) w δ I e digit G)
    (digits : ∀ a x, Rd_entry_d a x digit ↔
      ∃ b t, M.mem x w ∧ M.mem b P ∧ J.Codes t x b ∧ Rd_entry_d t a J₀)
    (xf : Fn0_d w w x) (yf : Fn0_d w w y) (ff : Fn0_d w P f)
    (hf : Fn0_d w Q h) (hf' : Fn0_d w Q h') (rf : Fn0_d w δ r) (rf' : Fn0_d w δ r')
    (zip : Td_zip_d x f h) (zip' : Td_zip_d y f h')
    (rec : Fseq_recode_d J J₀ h r) (rec' : Fseq_recode_d J J₀ h' r')
    (xy : Rd_entry_d x y π) :
    ∃ u v, GhMSCut (M:=M) w δ G k r u ∧ GhMSCut (M:=M) w δ G l r' v ∧
      GhMSCutLex (M:=M) w u v := by
  obtain ⟨j,t,s,c,a,H,d,v,ex,sh,ad,chg,ex'⟩ := ((map.read x y).mp xy).2.2
  have first := gh_martin_cut_code.mp ex
  have last := gh_martin_cut_code.mp ex'
  obtain ⟨_,_,_,_,_,_,C,C',_,_,shift⟩ := map.rows s H sh
  have ad' : a=d ∨ M.mem a d := by
    by_cases q : C=C'
    · exact .inl (shift.2.2.1 q a d ad)
    · exact .inr (shift.2.2.2 q a d ad)
  have in₀ := gh_ms_packed_input Z chart pair digits xf ff zip rec
  have in₁ := gh_ms_packed_input Z chart pair digits yf ff zip' rec'
  obtain ⟨u,uf,ur,cu⟩ := gh_ms_cut_from_numbered_exit Z real kw map.old map.oldClosed pf gate xf rf in₀ first
  obtain ⟨v',vf,vr,cv⟩ := gh_ms_cut_from_numbered_exit Z real lw map.new map.newClosed pf gate yf rf' in₁ last
  obtain ⟨pa,pa',pc⟩ := first.digit
  obtain ⟨pd,pd',pv⟩ := last.digit
  obtain ⟨le,_⟩ := gh_ms_compare_changed_prefixes Z real.1 first.tw first.kw first.successor.predecessor_mem
    chart xf yf ff hf hf' zip zip' rec rec' uf vf ur vr ⟨pa,pa',first.child_prefix pa pc⟩
    ⟨pd,pd',last.child_prefix pd pv⟩ chg ad'
  exact ⟨u,v',cu,cv,le⟩

#print axioms gh_ms_lift_left_cut
#print axioms gh_ms_nested_source_cut
#print axioms gh_ms_nested_packed_cuts
end UltimateL.Intro.RankMarker
