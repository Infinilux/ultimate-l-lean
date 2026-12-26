import UltimateL_WoodinGHDiagonalRun

/-! A native sequence of nested finite local maps has an actual map as
its union. The source is the entire enumerated alphabet; the range is
an actual internal countable subset, and every scheduled atom is reflected. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhSliceRunNode / ghSliceRunNode_m (F n s h) in M :=
  ⟪rd_entry0_sat_l(n,s,F) ∧ kpair0_sat_l(s,n,h)⟫

include Z in
theorem gh_slice_node_unique {w W F n s t h k : M.Domain} (ff : Fn0_d w W F)
    (a : GhSliceRunNode (M:=M) F n s h) (b : GhSliceRunNode (M:=M) F n t k) : h=k := by
  have st := (fn0_function_l K ff).1.2 n s t a.1 b.1
  subst t
  exact (J.injective a.2 b.2).2

include Z in
theorem gh_slice_run_adjacent {w W Ar Ops e F i j s t h k : M.Domain}
    (run : GhSliceUnrankedRun (M:=M) w W Ar Ops e F)
    (ij : M.SuccessorOf j i) (a : GhSliceRunNode (M:=M) F i s h) (b : GhSliceRunNode (M:=M) F j t k) :
    M.MemberSubset h k ∧ (∃ v, Rd_entry_d i v e ∧ ∃ c, Rd_entry_d v c k) ∧
      ∃ Old, GhSliceOldRange (M:=M) h Old ∧ ∀ p c,
        GhSliceDeadlineJob (M:=M) w j Old Ar p → GhSliceDeadlineValue (M:=M) Ops p c →
          ∃ x, Rd_entry_d x c k := by
  obtain ⟨v,iv,l,lw,n,nw,h',k',sh',tk',next,sub,cover,Old,rg,dead⟩ := run.step i j s t ij a.1 b.1
  obtain ⟨el,eh⟩ := J.injective sh' a.2
  obtain ⟨en,ek⟩ := J.injective tk' b.2
  subst l n h' k'
  exact ⟨sub,⟨v,iv,cover⟩,Old,rg,dead⟩

private set_predicate GhSliceRunMonotone / ghSliceRunMonotone_m (F j) in M :=
  ⟪∀ i, i ⊆ j → ∀ s h t k, GhSliceRunNode(F,i,s,h) → GhSliceRunNode(F,j,t,k) → h ⊆ k⟫

include Z in
theorem gh_slice_run_nested {w W Ar Ops e F : M.Domain}
    (hw : M.IsOmega w) (run : GhSliceUnrankedRun (M:=M) w W Ar Ops e F) :
    ∀ j, M.mem j w → GhSliceRunMonotone (M:=M) F j := by
  apply hw.induction (fun j => GhSliceRunMonotone (M:=M) F j)
  · obtainₛ B,br := ⟪j ∈ w | GhSliceRunMonotone(F,j)⟫
    exact ⟨B,br⟩
  · intro j empty i ij s h t k a b
    have eq := Z.1.eq_of_same_members i j (fun p => ⟨ij p,fun pj => (empty p pj).elim⟩)
    subst i
    exact (gh_slice_node_unique Z run.function a b) ▸ (fun _ h => h)
  · intro l lw ih j succ i ij s h t k a b
    have iw := (run.function.bound_l a.1).1
    have jw := (run.function.bound_l b.1).1
    rcases (hw.isOrdinal K).compare_eq_l Z.1 iw jw with eq|lt|gt
    · subst i
      exact (gh_slice_node_unique Z run.function a b) ▸ (fun _ h => h)
    · have il : M.MemberSubset i l := ((succ i).mp lt).elim
        ((hw.isOrdinal K).mem lw).transitive.memberSubset (fun hh x hx => (hh x).mp hx)
      obtain ⟨u,_,lu⟩ := run.function.2.1 l lw
      obtain ⟨v,uv⟩ := run.index l u lu
      exact fun p ph => (gh_slice_run_adjacent Z run succ ⟨lu,uv⟩ b).1 p
        (ih i il s h u v a ⟨lu,uv⟩ p ph)
    · exact (KP.mem_irrefl_d K j (ij j gt)).elim

include Z in
theorem gh_slice_run_position {w W X Y G L d Ar Ops e F n s h : M.Domain}
    (run : GhSliceUnrankedRun (M:=M) w W Ar Ops e F)
    (wp : GhSliceArenaPositions Z w X Y G L d W) (a : GhSliceRunNode (M:=M) F n s h) :
    GhFiniteDiagonalReply Z n X Y G L d h := by
  obtain ⟨m,_,k,pr,_,bounds,fn,inj,atom⟩ := (wp s).mp (run.function.bound_l a.1).2
  obtain ⟨rfl,rfl⟩ := J.injective pr a.2
  refine ⟨⟨?_,fn⟩,inj,?_,atom⟩
  · intro p ph
    obtain ⟨x,_,b,_,pr⟩ := bounds p ph
    exact ⟨x,b,pr⟩
  · rintro x b ⟨p,pr,ph⟩
    obtain ⟨y,yy,c,cx,pr'⟩ := bounds p ph
    obtain ⟨rfl,rfl⟩ := J.injective pr pr'
    exact ⟨yy,cx⟩

private set_predicate GhSliceThreadMem / ghSliceThreadMem_m (F p) in M :=
  ⟪∃ n s h, GhSliceRunNode(F,n,s,h) ∧ p ∈ h⟫

include Z in
theorem gh_slice_union_graph {w W X Y G L d Ar Ops e F : M.Domain}
    (run : GhSliceUnrankedRun (M:=M) w W Ar Ops e F)
    (wp : GhSliceArenaPositions Z w X Y G L d W) :
    ∃ f, M.IsSetRelation J f ∧ ∀ x a, Rd_entry_d x a f ↔
      ∃ n s h, GhSliceRunNode (M:=M) F n s h ∧ Rd_entry_d x a h := by
  obtainₛ P,pp := ⟪Y × X⟫ using J
  obtainₛ f,read := ⟪p ∈ P | GhSliceThreadMem(F,p)⟫
  refine ⟨f,fun p pf => ?_,fun x a => ⟨?_,?_⟩⟩
  · obtain ⟨x,_,a,_,pr⟩ := (pp p).mp ((read p).mp pf).1
    exact ⟨x,a,pr⟩
  · rintro ⟨p,pr,pf⟩
    obtain ⟨_,n,s,h,node,ph⟩ := (read p).mp pf
    exact ⟨n,s,h,node,p,pr,ph⟩
  · rintro ⟨n,s,h,node,p,pr,ph⟩
    obtain ⟨xy,ax⟩ := (gh_slice_run_position Z run wp node).domain x a ⟨p,pr,ph⟩
    exact ⟨p,pr,(read p).mpr ⟨(pp p).mpr ⟨x,xy,a,ax,pr⟩,n,s,h,node,ph⟩⟩

include Z in
theorem gh_slice_run_common_stage {w W Ar Ops e F i j s t h k : M.Domain}
    (hw : M.IsOmega w) (run : GhSliceUnrankedRun (M:=M) w W Ar Ops e F)
    (a : GhSliceRunNode (M:=M) F i s h) (b : GhSliceRunNode (M:=M) F j t k) :
    ∃ n u r, GhSliceRunNode (M:=M) F n u r ∧ M.MemberSubset h r ∧ M.MemberSubset k r := by
  have iw := (run.function.bound_l a.1).1
  have jw := (run.function.bound_l b.1).1
  rcases (hw.isOrdinal K).compare_eq_l Z.1 iw jw with eq|ij|ji
  · subst j
    exact ⟨i,s,h,a,fun _ h => h,(gh_slice_node_unique Z run.function b a) ▸ (fun _ h => h)⟩
  · exact ⟨j,t,k,b,gh_slice_run_nested Z hw run j jw i
      (((hw.isOrdinal K).mem jw).transitive.memberSubset ij) s h t k a b,fun _ h => h⟩
  · exact ⟨i,s,h,a,fun _ h => h,gh_slice_run_nested Z hw run i iw j
      (((hw.isOrdinal K).mem iw).transitive.memberSubset ji) t k s h b a⟩

include Z in
theorem gh_slice_step_above {w n k : M.Domain} (hw : M.IsOmega w)
    (nw : M.mem n w) (kw : M.mem k w) : ∃ m, M.mem m w ∧ M.MemberSubset n m ∧ M.mem k m := by
  rcases (hw.isOrdinal K).compare_eq_l Z.1 nw kw with eq|lt|gt
  · subst n
    obtain ⟨m,step,mw⟩ := hw.1.2 k kw
    exact ⟨m,mw,fun i ik => (step i).mpr (.inl ik),step.predecessor_mem⟩
  · obtain ⟨m,step,mw⟩ := hw.1.2 k kw
    exact ⟨m,mw,fun i in' => (step i).mpr (.inl (((hw.isOrdinal K).mem kw).transitive n lt i in')),
      step.predecessor_mem⟩
  · exact ⟨n,nw,fun _ h => h,gt⟩

structure GhSliceUnionMap (w X Y G L d F Range f : M.Domain) : Prop where
  subrange : M.MemberSubset Range X
  function : M.IsSetFunctionFromTo J f Y Range
  onto : M.IsSetSurjectiveOnto J f Y Range
  injective : M.IsSetInjective J f
  read : ∀ x a, Rd_entry_d x a f ↔ ∃ n s h, GhSliceRunNode (M:=M) F n s h ∧ Rd_entry_d x a h
  atomic : ∀ k, M.mem k w → ∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f →
    (GhSliceGlobalRel (M:=M) G k a b ↔ GhSliceLocalRel (M:=M) L d k x y)

theorem gh_slice_union_map {w W X Y G L d Ar Ops e F : M.Domain}
    (hw : M.IsOmega w) (run : GhSliceUnrankedRun (M:=M) w W Ar Ops e F)
    (wp : GhSliceArenaPositions Z w X Y G L d W)
    (ef : Fn0_d w Y e) (eonto : M.IsSetSurjectiveOnto J e w Y) :
    ∃ Range f, GhSliceUnionMap Z w X Y G L d F Range f := by
  obtain ⟨f,rel,read⟩ := gh_slice_union_graph Z run wp
  have merge x y a b (xa : Rd_entry_d x a f) (yb : Rd_entry_d y b f) :
      ∃ n s h, GhSliceRunNode (M:=M) F n s h ∧ Rd_entry_d x a h ∧ Rd_entry_d y b h := by
    obtain ⟨i,s,h,sn,⟨p,pa,ph⟩⟩ := (read x a).mp xa
    obtain ⟨j,t,k,tn,⟨q,qb,qk⟩⟩ := (read y b).mp yb
    obtain ⟨n,u,r,node,hr,kr⟩ := gh_slice_run_common_stage Z hw run sn tn
    exact ⟨n,u,r,node,⟨p,pa,hr p ph⟩,⟨q,qb,kr q qk⟩⟩
  have funGraph : M.IsSetFunction J f := ⟨rel,fun x a b xa xb => by
    obtain ⟨_,_,_,node,xa',xb'⟩ := merge x x a b xa xb
    exact (gh_slice_run_position Z run wp node).function.2 x a b xa' xb'⟩
  have injective : M.IsSetInjective J f := fun x y a xa ya => by
    obtain ⟨_,_,_,node,xa',ya'⟩ := merge x y a a xa ya
    exact (gh_slice_run_position Z run wp node).injective x y a xa' ya'
  have bounds x a (xa : Rd_entry_d x a f) : M.mem x Y ∧ M.mem a X := by
    obtain ⟨n,s,h,node,xa'⟩ := (read x a).mp xa
    exact (gh_slice_run_position Z run wp node).domain x a xa'
  have total x (xy : M.mem x Y) : ∃ a, Rd_entry_d x a f := by
    obtain ⟨n,nw,nx⟩ := eonto x xy
    obtain ⟨m,step,mw⟩ := hw.1.2 n nw
    obtain ⟨s,_,ns⟩ := run.function.2.1 n nw
    obtain ⟨t,_,mt⟩ := run.function.2.1 m mw
    obtain ⟨h,sh⟩ := run.index n s ns
    obtain ⟨k,tk⟩ := run.index m t mt
    obtain ⟨v,nv,a,va⟩ := (gh_slice_run_adjacent Z run step ⟨ns,sh⟩ ⟨mt,tk⟩).2.1
    have eq := (fn0_function_l K ef).1.2 n v x nv nx
    exact ⟨a,(read x a).mpr ⟨m,t,k,⟨mt,tk⟩,eq ▸ va⟩⟩
  obtainₛ Range,rg := ⟪a ∈ X | ∃ x ∈ Y, rd_entry0_sat_l(x,a,f)⟫
  have fn : M.IsSetFunctionFromTo J f Y Range := by
    refine ⟨funGraph,?_,?_⟩
    · intro x
      exact ⟨total x,fun ⟨a,xa⟩ => (bounds x a xa).1⟩
    · intro x xy
      obtain ⟨a,xa⟩ := total x xy
      exact ⟨a,(rg a).mpr ⟨(bounds x a xa).2,x,xy,xa⟩,xa⟩
  refine ⟨Range,f,fun a ar => ((rg a).mp ar).1,fn,fun a ar => ((rg a).mp ar).2,injective,read,?_⟩
  intro k kw x y a b xa yb
  obtain ⟨i,s,h,node,⟨p,pa,ph⟩,⟨q,qb,qh⟩⟩ := merge x y a b xa yb
  have iw := (run.function.bound_l node.1).1
  obtain ⟨m,mw,im,km⟩ := gh_slice_step_above Z hw iw kw
  obtain ⟨t,_,mt⟩ := run.function.2.1 m mw
  obtain ⟨h',th⟩ := run.index m t mt
  have sub := gh_slice_run_nested Z hw run m mw i im s h t h' node ⟨mt,th⟩
  exact (gh_slice_run_position Z run wp ⟨mt,th⟩).atomic k km x y a b ⟨p,pa,sub p ph⟩ ⟨q,qb,sub q qh⟩

#print axioms gh_slice_run_nested
#print axioms gh_slice_union_map
end UltimateL.Intro.RankMarker
