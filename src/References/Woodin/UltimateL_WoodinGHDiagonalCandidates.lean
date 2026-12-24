import UltimateL_WoodinGHDiagonalArena
import YesMetaZFC.SetTheory.Card.FiniteSequenceRecursion

/-! All candidates and their degreewise diagonal maps live in actual
set-coded charts. Computing one local state here does not assert that
the state belongs to the local legal arena, or that it is ranked there. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhSliceCandidateShape / ghSliceCandidateShape_m (w H X q s n m F A) in M :=
  ⟪n ∈ w ∧ m ∈ w ∧ (∃ p r, kpair0_sat_l(s,n,r) ∧ kpair0_sat_l(r,m,p) ∧ kpair0_sat_l(p,F,A)) ∧
    Fn0_d(m,H,F) ∧ Fn0_d(m,X,A) ∧ GhSliceDistinctWord(F,q) ∧
    ∀ i f b, rd_entry0_sat_l(i,f,F) → rd_entry0_sat_l(i,b,A) → rd_entry0_sat_l(f,b,q)⟫

set_predicate GhSliceCandidate / ghSliceCandidate_m (w H X q s) in M :=
  ⟪∃ n m F A, GhSliceCandidateShape(w,H,X,q,s,n,m,F,A)⟫

set_predicate GhSliceNativeGraph / ghSliceNativeGraph_m (m F A d h) in M :=
  ⟪∀ p, p ∈ h ↔ ∃ x b, kpair0_sat_l(p,x,b) ∧ GhSlicePair(m,F,A,d,x,b)⟫

set_predicate GhSliceNativeState / ghSliceNativeState_m (w H X q s d o) in M :=
  ⟪∃ n m F A h, GhSliceCandidateShape(w,H,X,q,s,n,m,F,A) ∧
    GhSliceNativeGraph(m,F,A,d,h) ∧ kpair0_sat_l(o,n,h)⟫

private set_predicate GhSliceNativeStateRow / ghSliceNativeStateRow_m (w H X q p o) in M :=
  ⟪∃ s d, kpair0_sat_l(p,s,d) ∧ GhSliceNativeState(w,H,X,q,s,d,o)⟫

include Z in
theorem gh_slice_candidate_shape_unique {w H X q s n m F A n' m' F' A' : M.Domain}
    (old : GhSliceCandidateShape (M:=M) w H X q s n m F A)
    (new : GhSliceCandidateShape (M:=M) w H X q s n' m' F' A') :
    n=n' ∧ m=m' ∧ F=F' ∧ A=A' := by
  obtain ⟨p,r,sr,rp,pfa⟩ := old.2.2.1
  obtain ⟨p',r',sr',rp',pfa'⟩ := new.2.2.1
  obtain ⟨rfl,rfl⟩ := J.injective sr sr'
  obtain ⟨rfl,rfl⟩ := J.injective rp rp'
  obtain ⟨rfl,rfl⟩ := J.injective pfa pfa'
  exact ⟨rfl,rfl,rfl,rfl⟩

include Z in
theorem gh_slice_candidate_code_exists {w H X q n m F A : M.Domain}
    (nw : M.mem n w) (mw : M.mem m w) (ff : Fn0_d m H F) (af : Fn0_d m X A)
    (di : GhSliceDistinctWord (M:=M) F q)
    (law : ∀ i f a, Rd_entry_d i f F → Rd_entry_d i a A → Rd_entry_d f a q) :
    ∃ s, GhSliceCandidateShape (M:=M) w H X q s n m F A := by
  obtain ⟨p,pfa⟩ := J.total F A
  obtain ⟨r,rmp⟩ := J.total m p
  obtain ⟨s,snr⟩ := J.total n r
  exact ⟨s,nw,mw,⟨p,r,snr,rmp,pfa⟩,ff,af,di,law⟩

include Z in
theorem gh_slice_candidate_set_exists {w H X q : M.Domain} (hw : M.IsOmega w) :
    ∃ C, ∀ s, M.mem s C ↔ GhSliceCandidate (M:=M) w H X q s := by
  obtain ⟨Ff,fp⟩ := ZF.fseq_space_exists_l J Z hw H
  obtain ⟨Af,ap⟩ := ZF.fseq_space_exists_l J Z hw X
  obtainₛ P,pp := ⟪Ff × Af⟫ using J
  obtainₛ R,rp := ⟪w × P⟫ using J
  obtainₛ T,tp := ⟪w × R⟫ using J
  obtainₛ C,read := ⟪s ∈ T | GhSliceCandidate(w,H,X,q,s)⟫
  refine ⟨C,fun s => (read s).trans ⟨And.right,?_⟩⟩
  rintro ⟨n,m,F,A,nw,mw,⟨p,r,sr,rr,pa⟩,ff,af,di,law⟩
  have fh := (fp F).mpr ⟨m,mw,fn0_function_l K ff⟩
  have ah := (ap A).mpr ⟨m,mw,fn0_function_l K af⟩
  have sp := (tp s).mpr ⟨n,nw,r,(rp r).mpr ⟨m,mw,p,(pp p).mpr ⟨F,fh,A,ah,pa⟩,rr⟩,sr⟩
  exact ⟨sp,n,m,F,A,nw,mw,⟨p,r,sr,rr,pa⟩,ff,af,di,law⟩

include Z in
theorem gh_slice_native_graph_info {m F A d h : M.Domain}
    (g : GhSliceNativeGraph (M:=M) m F A d h) :
    M.IsSetRelation J h ∧ ∀ x a, Rd_entry_d x a h ↔ GhSlicePair (M:=M) m F A d x a := by
  refine ⟨fun p hp => ?_,fun x a => ⟨?_,?_⟩⟩
  · obtain ⟨x,a,pr,_⟩ := (g p).mp hp
    exact ⟨x,a,pr⟩
  · rintro ⟨p,pa,hp⟩
    obtain ⟨v,b,pb,have'⟩ := (g p).mp hp
    obtain ⟨rfl,rfl⟩ := J.injective pa pb
    exact have'
  · intro ha
    obtain ⟨p,pr⟩ := J.total x a
    exact ⟨p,pr,(g p).mpr ⟨x,a,pr,ha⟩⟩

include Z in
theorem gh_slice_native_graph_exists {m H D κ X F A d : M.Domain}
    (ff : Fn0_d m H F) (af : Fn0_d m X A) (ranks : ∀ f, M.mem f H → Fn0_d D κ f) :
    ∃ h, GhSliceNativeGraph (M:=M) m F A d h := by
  obtain ⟨h,hr,read⟩ := gh_slice_graph_exists Z ff af (d:=d) ranks
  refine ⟨h,fun p => ⟨?_,?_⟩⟩
  · intro hp
    obtain ⟨x,a,pr⟩ := hr p hp
    exact ⟨x,a,pr,(read x a).mp ⟨p,pr,hp⟩⟩
  · rintro ⟨x,a,pr,ha⟩
    obtain ⟨r,pair,rh⟩ := (read x a).mpr ha
    exact J.unique pair pr ▸ rh

private set_predicate GhSliceNativePoint / ghSliceNativePoint_m (F A d i p) in M :=
  ⟪∃ x b, kpair0_sat_l(p,x,b) ∧ GhSliceCoordinate(F,d,i,x) ∧ rd_entry0_sat_l(i,b,A)⟫

include Z in
theorem gh_slice_native_graph_finite {w m H D κ X F A d h : M.Domain}
    (hw : M.IsOmega w) (mw : M.mem m w) (dd : M.mem d D)
    (ff : Fn0_d m H F) (af : Fn0_d m X A) (ranks : ∀ f, M.mem f H → Fn0_d D κ f)
    (graph : GhSliceNativeGraph (M:=M) m F A d h) :
    Finite_d J w h := by
  let ρ : Env M 3 := ⟨fun i => [F,A,d].get i,fun _ => d⟩
  let φ : BinarySchema 3 := ⟨closedₛ ghSliceNativePoint_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  have read i p : φ.denote ρ i p ↔ ∃ x b, KPair_d M p x b ∧
      GhSliceCoordinate (M:=M) F d i x ∧ Rd_entry_d i b A := by
    simp only [φ,schema_eval,ghSliceNativePoint_sat_l Z.1]
    rfl
  have mf : Finite_d J w m := ⟨m,mw,ZF.exists_inclusionInjection Z J (fun _ h => h)⟩
  apply ZF.finite_defined_image_l J Z hw mf φ ρ
  · intro i im
    obtain ⟨f,fh,if'⟩ := ff.2.1 i im
    obtain ⟨x,_,dx⟩ := (ranks f fh).2.1 d dd
    obtain ⟨b,_,ib⟩ := af.2.1 i im
    obtain ⟨p,pxb⟩ := J.total x b
    exact ⟨p,(read i p).mpr ⟨x,b,pxb,⟨f,if',dx⟩,ib⟩⟩
  · intro i _ p r hp hr
    obtain ⟨x,b,pxb,ix,ib⟩ := (read i p).mp hp
    obtain ⟨y,c,ryc,iy,ic⟩ := (read i r).mp hr
    have ex := gh_slice_coordinate_unique Z ff ranks ix iy
    have eb := (fn0_function_l K af).1.2 i b c ib ic
    exact J.unique (ex ▸ eb ▸ pxb) ryc
  · intro p
    refine (graph p).trans ⟨?_,?_⟩
    · rintro ⟨x,b,pr,i,im,ix,ib⟩
      exact ⟨i,im,(read i p).mpr ⟨x,b,pr,ix,ib⟩⟩
    · rintro ⟨i,im,ip⟩
      obtain ⟨x,b,pr,ix,ib⟩ := (read i p).mp ip
      exact ⟨x,b,pr,i,im,ix,ib⟩

include Z in
theorem gh_slice_native_state_unique {w H X q s d t u : M.Domain}
    (a : GhSliceNativeState (M:=M) w H X q s d t) (b : GhSliceNativeState (M:=M) w H X q s d u) : t=u := by
  obtain ⟨n,m,F,A,h,sh,gh,th⟩ := a
  obtain ⟨n',m',F',A',h',sh',gh',th'⟩ := b
  obtain ⟨rfl,rfl,rfl,rfl⟩ := gh_slice_candidate_shape_unique Z sh sh'
  have eh := Z.1.eq_of_same_members h h' fun p => (gh p).trans (gh' p).symm
  exact J.unique (eh ▸ th) th'

include Z in
theorem gh_slice_candidate_table {w H X q D κ : M.Domain}
    (hw : M.IsOmega w) (ranks : ∀ f, M.mem f H → Fn0_d D κ f) :
    ∃ C S, (∀ s, M.mem s C ↔ GhSliceCandidate (M:=M) w H X q s) ∧ M.IsSetFunction J S ∧
      ∀ s, M.mem s C → ∀ d, M.mem d D → ∀ p t, KPair_d M p s d →
        (Rd_entry_d p t S ↔ GhSliceNativeState (M:=M) w H X q s d t) := by
  obtain ⟨C,cs⟩ := gh_slice_candidate_set_exists Z hw (H:=H) (X:=X) (q:=q)
  obtainₛ B,bp := ⟪C × D⟫ using J
  obtainₛ _Y,_yr,S,sf,read := ⟪p ∈ B ↦ t | GhSliceNativeStateRow(w,H,X,q,p,t)⟫ using J
  case total =>
    intro p pb
    obtain ⟨s,sc,d,_,ps⟩ := (bp p).mp pb
    obtain ⟨n,m,F,A,sh⟩ := (cs s).mp sc
    obtain ⟨h,gh⟩ := gh_slice_native_graph_exists Z sh.2.2.2.1 sh.2.2.2.2.1 (d:=d) ranks
    obtain ⟨t,th⟩ := J.total n h
    exact ⟨t,s,d,ps,n,m,F,A,h,sh,gh,th⟩
  case unique =>
    rintro _ _ t u ⟨s,d,ps,st⟩ ⟨s',d',ps',su⟩
    obtain ⟨rfl,rfl⟩ := J.injective ps ps'
    exact gh_slice_native_state_unique Z st su
  refine ⟨C,S,cs,sf.1,fun s sc d dd p t pr => (read p t).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,s',d',pr',ok⟩
    obtain ⟨rfl,rfl⟩ := J.injective pr pr'
    exact ok
  · intro hit
    exact ⟨(bp p).mpr ⟨s,sc,d,dd,pr⟩,s,d,pr,hit⟩

#print axioms gh_slice_candidate_table
#print axioms gh_slice_native_graph_finite
end UltimateL.Intro.RankMarker
