import UltimateL_WoodinGHDepartureRivalBad

/-! An actual model-internal minimum of the truth-guided run *before*
leaving a chosen base assignment space. The base is a restriction on
the path, not a change to either of the truth tables. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w X A V R E U S D F m k g s a p l t h : M.Domain}

set_option maxHeartbeats 3800000 in
set_predicate GhFixedTruthState / ghFixedTruthState_m (w V R E U S D F m k g A s a) in M using J, Z, Z.1 :=
  ⟪GhTruthBasePrefix(w,V,R,E,U,S,D,F,m,A,k,g,s,a) ∧ GhTruthReach(w,V,R,E,U,S,D,F,m,k,g,s,a)⟫

def GhFixedTruthMinimum (w V R E U S D F m k g A s a : M.Domain) : Prop :=
  GhFixedTruthState Z w V R E U S D F m k g A s a ∧
    ∀ j b, M.mem j s → ¬GhFixedTruthState Z w V R E U S D F m k g A j b

theorem gh_prefix_extend (st : GhFixedTruthState Z w V R E U S D F m k g A s a)
    (go : GhTruthEdge Z w V R E U S D F m s a l h) (ha : M.mem h A) :
    GhFixedTruthState Z w V R E U S D F m k g A l h :=
  ⟨⟨st.1.1,ha,fun Q seed close => close s a l h (st.1.2.2 Q seed close) go ha⟩,
    gh_truth_follow Z st.2 go⟩

theorem gh_prefix_enlarge {A' : M.Domain} (inc : M.MemberSubset A A')
    (st : GhFixedTruthState Z w V R E U S D F m k g A s a) :
    GhFixedTruthState Z w V R E U S D F m k g A' s a :=
  ⟨⟨inc g st.1.1,inc a st.1.2.1,fun Q seed close =>
    st.1.2.2 Q seed (fun j h o t jh step ta => close j h o t jh step (inc t ta))⟩,st.2⟩

set_option maxHeartbeats 4300000 in
theorem gh_prefix_minimum_exists (km : M.mem k m) (ge : M.mem g E) (ga : M.mem g A)
    (root : GhRowSplit Z V R E U S D F m k g) :
    ∃ s a, GhFixedTruthMinimum Z w V R E U S D F m k g A s a := by
  obtainₛ Q,read := ⟪s ∈ m | ∃ a ∈ A, GhFixedTruthState(w,V,R,E,U,S,D,F,m,k,g,A,s,a)⟫ using J
  have seed : GhFixedTruthState Z w V R E U S D F m k g A k g :=
    ⟨⟨ga,ga,fun _ base _ => base⟩,gh_truth_start Z km ge root⟩
  obtain ⟨s,sq,least⟩ := KP.mem_minimal_exists_d K ⟨k,(read k).mpr ⟨km,g,ga,seed⟩⟩
  obtain ⟨_,a,_,st⟩ := (read s).mp sq
  exact ⟨s,a,st,fun j b js child =>
    least j ((read j).mpr ⟨child.2.2.2.2.1,b,child.1.2.1,child⟩) js⟩

set_option maxHeartbeats 6100000 in
theorem gh_prefix_minimum_write {c d G H : M.Domain}
    (base : GhStableSpace Z w X A) (xv : M.MemberSubset X V)
    (stable : GhStableSpace Z w V E) (vu : M.MemberSubset V U) (ed : M.MemberSubset E D)
    (sm : Smem_d J c V R) (sn : Smem_d J d U S) (pr : Sfm_d J w m F)
    (ev : Seval_d J V R E F m G) (ev' : Seval_d J U S D F m H)
    (mini : GhFixedTruthMinimum Z w V R E U S D F m k g A s a) :
    ∃ inst p l, Rd_entry_d s inst F ∧ Sop_d J 3 inst p l ∧ M.mem p w ∧ M.mem l s ∧
      (∀ t h, M.mem t X → Senv_update_d J a p t h →
        ¬Ssat_d J V R E F m l h ∧ ¬Ssat_d J U S D F m l h) ∧
      ((GhRowSplit Z V R E U S D F m s a ∧
         ∃ t h, M.mem t V ∧ ¬M.mem t X ∧ Senv_update_d J a p t h ∧
           Ssat_d J V R E F m l h ∧ GhTruthEdge Z w V R E U S D F m s a l h) ∨
       (GhRowSplit Z U S D V R E F m s a ∧
         ∃ t h, M.mem t U ∧ ¬M.mem t X ∧ Senv_update_d J a p t h ∧ Ssat_d J U S D F m l h)) := by
  classical
  have before := mini.1.2
  have aa := mini.1.1.2.1
  have smem := before.2.2.2.1
  have ae := before.2.2.2.2.1
  have sign := before.2.2.2.2.2.1
  have ex : ∃ inst p l, Rd_entry_d s inst F ∧ Sop_d J 3 inst p l ∧ M.mem p w ∧ M.mem l s := by
    rcases gh_truth_step Z stable vu ed sm sn pr ev ev' smem ae sign with ⟨o,b,go⟩|⟨_,v,h,wit⟩
    · have step := go
      obtain ⟨_,_,_,os,_,d,i,j,rd,op⟩ := step
      rcases op with ⟨_,_,_,_,eq,_⟩|⟨ex,iw,eq,_⟩
      · exact (mini.2 o b os (gh_prefix_extend Z mini.1 go (eq.symm ▸ aa))).elim
      exact ⟨d,i,j,rd,ex,iw,eq ▸ os⟩
    obtain ⟨d,i,j,rd,op,iw,js,_⟩ := wit
    exact ⟨d,i,j,rd,op,iw,js⟩
  obtain ⟨inst,p,l,rd,op,pw,ls⟩ := ex
  have lm := pr.2.1.1.transitive s smem l ls
  have old := ssat_exists_l J Z pr ev rd op ae
  have rival := ssat_exists_l J Z pr ev' rd op (ed a ae)
  have edge t h (tv : M.mem t V) (put : Senv_update_d J a p t h)
      (split : (GhRowSplit Z V R E U S D F m s a ∧ GhRowSplit Z V R E U S D F m l h) ∨
        (GhRowSplit Z U S D V R E F m s a ∧ GhRowSplit Z U S D V R E F m l h)) :
      GhTruthEdge Z w V R E U S D F m s a l h :=
    ⟨smem,ae,lm,ls,(stable a ae).2 p pw t tv h put,inst,p,l,rd,.inr ⟨op,pw,rfl,⟨t,tv,put⟩,split⟩⟩
  have dead t h (tx : M.mem t X) (put : Senv_update_d J a p t h) :
      ¬Ssat_d J V R E F m l h ∧ ¬Ssat_d J U S D F m l h := by
    have tv := xv t tx
    have ha := (base a aa).2 p pw t tx h put
    constructor
    · intro hit
      have sg := sign.resolve_right (fun n => n.2 (old.mpr ⟨t,h,tv,put,hit⟩))
      have no := fun yes => sg.2 (rival.mpr ⟨t,h,vu t tv,put,yes⟩)
      exact mini.2 l h ls (gh_prefix_extend Z mini.1 (edge t h tv put (.inl ⟨sg,hit,no⟩)) ha)
    intro hit
    have sg := sign.resolve_left (fun p => p.2 (rival.mpr ⟨t,h,vu t tv,put,hit⟩))
    have no := fun yes => sg.2 (old.mpr ⟨t,h,tv,put,yes⟩)
    exact mini.2 l h ls (gh_prefix_extend Z mini.1 (edge t h tv put (.inr ⟨sg,hit,no⟩)) ha)
  refine ⟨inst,p,l,rd,op,pw,ls,dead,?_⟩
  rcases sign with sg|sg
  · obtain ⟨t,h,tv,put,yes⟩ := old.mp sg.1
    have no := fun hit => sg.2 (rival.mpr ⟨t,h,vu t tv,put,hit⟩)
    exact .inl ⟨sg,t,h,tv,fun tx => (dead t h tx put).1 yes,put,yes,
      edge t h tv put (.inl ⟨sg,yes,no⟩)⟩
  obtain ⟨t,h,tu,put,yes⟩ := rival.mp sg.1
  exact .inr ⟨sg,t,h,tu,fun tx => (dead t h tx put).2 yes,put,yes⟩

set_option maxHeartbeats 4200000 in
theorem gh_prefix_minimum_decreases {A' s' b' : M.Domain} (pr : Sfm_d J w m F)
    (inc : M.MemberSubset A A') (old : GhFixedTruthMinimum Z w V R E U S D F m k g A s a)
    (new : GhFixedTruthMinimum Z w V R E U S D F m k g A' s' b')
    (go : GhTruthEdge Z w V R E U S D F m s a l h) (ha : M.mem h A') : M.mem s' s := by
  have child := gh_prefix_extend Z (gh_prefix_enlarge Z inc old.1) go ha
  have os := pr.2.1.1.mem new.1.2.2.2.2.1
  have ol := pr.2.1.1.mem go.2.2.1
  rcases KP.ordinal_trichotomy_l K os ol with eq|sl|ls
  · exact eq.symm ▸ go.2.2.2.1
  · exact (pr.2.1.1.mem old.1.2.2.2.2.1).transitive l go.2.2.2.1 s' sl
  exact (new.2 l h ls child).elim

/- The enlargement is not hypothetical: retaining the same two evaluators
and taking the whole original assignment space E absorbs every genuine
continuing update. Its own minimum is a genuine negative rank exit. -/
set_option maxHeartbeats 5200000 in
theorem gh_prefix_full_or_exit {c d G H : M.Domain} (inc : M.MemberSubset A E)
    (stable : GhStableSpace Z w V E) (vu : M.MemberSubset V U) (ed : M.MemberSubset E D)
    (sm : Smem_d J c V R) (sn : Smem_d J d U S) (pr : Sfm_d J w m F)
    (ev : Seval_d J V R E F m G) (ev' : Seval_d J U S D F m H)
    (mini : GhFixedTruthMinimum Z w V R E U S D F m k g A s a) :
    (∃ z b, GhTruthExit Z w V R E U S D F m k g s a z b) ∨
    ∃ s' a' z b, M.mem s' s ∧ GhFixedTruthMinimum Z w V R E U S D F m k g E s' a' ∧
      GhTruthExit Z w V R E U S D F m k g s' a' z b := by
  have reach := mini.1.2
  obtain ⟨km,ge,root,smem,ae,sg,_⟩ := reach
  rcases gh_truth_step Z stable vu ed sm sn pr ev ev' smem ae sg with ⟨l,h,edge⟩|⟨rev,z,b,wit⟩
  · obtain ⟨s',a',new⟩ := gh_prefix_minimum_exists Z km ge ge root
    have lt := gh_prefix_minimum_decreases Z pr inc mini new edge edge.2.2.2.2.1
    have rr := new.1.2
    rcases gh_truth_step Z stable vu ed sm sn pr ev ev' rr.2.2.2.1 rr.2.2.2.2.1 rr.2.2.2.2.2.1 with
      ⟨l',h',go⟩|⟨rev,z,b,wit⟩
    · exact (new.2 l' h' go.2.2.2.1 (gh_prefix_extend Z new.1 go go.2.2.2.2.1)).elim
    exact .inr ⟨s',a',z,b,lt,new,rr,rev,wit⟩
  exact .inl ⟨z,b,mini.1.2,rev,wit⟩

#print axioms gh_prefix_full_or_exit
#print axioms gh_prefix_minimum_exists
#print axioms gh_prefix_minimum_write
#print axioms gh_prefix_minimum_decreases
end UltimateL.Intro.RankMarker
