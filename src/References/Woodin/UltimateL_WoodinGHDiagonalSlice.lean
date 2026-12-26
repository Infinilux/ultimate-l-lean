import UltimateL_WoodinGHDiagonalUnion

/-! The countable range is closed under the entire given operation
schedule. Each internally finite argument word has an internal bound
on its first appearances; no iteration over a host list is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate GhSliceTupleHit / ghSliceTupleHit_m (F t i n) in M :=
  ⟪∃ b s h x, rd_entry0_sat_l(i,b,t) ∧ GhSliceRunNode(F,n,s,h) ∧ rd_entry0_sat_l(x,b,h)⟫

def GhSliceOpsClosed (w Ar Ops B : M.Domain) : Prop :=
  ∀ k, M.mem k w → ∀ j, M.mem j w → Rd_entry_d k j Ar →
    ∀ t, Fn0_d j B t → ∀ O a, Rd_entry_d k O Ops → Rd_entry_d t a O → M.mem a B

theorem gh_slice_union_closed {w W X Y G L d Ar Ops e F B f : M.Domain}
    (hw : M.IsOmega w) (run : GhSliceUnrankedRun (M:=M) w W Ar Ops e F)
    (iso : GhSliceUnionMap Z w X Y G L d F B f) :
    GhSliceOpsClosed (M:=M) w Ar Ops B := by
  intro k kw j jw kj t tf O a kO ta
  let ρ : Env M 2 := ⟨fun i => [F,t].get i,fun _ => F⟩
  let φ : BinarySchema 2 := ⟨closedₛ ghSliceTupleHit_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  have read i n : φ.denote ρ i n ↔ GhSliceTupleHit (M:=M) F t i n := by
    simp only [φ,schema_eval,ghSliceTupleHit_sat_l Z.1]
    rfl
  have select (i : M.Domain) (ij : M.mem i j) : ∃ n, M.mem n w ∧ φ.denote ρ i n := by
    obtain ⟨b,bB,ib⟩ := tf.2.1 i ij
    obtain ⟨x,_,xb⟩ := iso.onto b bB
    obtain ⟨n,s,h,node,xb'⟩ := (iso.read x b).mp xb
    exact ⟨n,(run.function.bound_l node.1).1,(read i n).mpr ⟨b,s,h,x,ib,node,xb'⟩⟩
  obtain ⟨P,pf,choice⟩ := ZF.finite_uniformize_l J Z hw jw φ ρ select
  obtain ⟨V,vfin,vr⟩ := gh_slice_finite_range Z hw jw (fn0_of_function_l K pf)
  obtain ⟨q,qw,vq⟩ := ZF.finite_nat_bound_l J Z hw vfin (fun n nv => ((vr n).mp nv).1)
  obtain ⟨m,mw,qm,km⟩ := gh_slice_step_above Z hw qw kw
  obtain ⟨s,_,ms⟩ := run.function.2.1 m mw
  obtain ⟨h,sh⟩ := run.index m s ms
  obtain ⟨n',next,n'w⟩ := hw.1.2 m mw
  obtain ⟨u,_,nu⟩ := run.function.2.1 n' n'w
  obtain ⟨g,ug⟩ := run.index n' u nu
  obtain ⟨Old,old,dead⟩ := (gh_slice_run_adjacent Z run next ⟨ms,sh⟩ ⟨nu,ug⟩).2.2
  have tuple : Fn0_d j Old t := by
    let func := fn0_function_l K tf
    apply fn0_of_function_l K
    refine ⟨func.1,func.2.1,fun i ij => ?_⟩
    obtain ⟨b,_,ib⟩ := func.2.2 i ij
    obtain ⟨n,nw,in'⟩ := pf.2.2 i ij
    obtain ⟨b',s',h',x,ib',node,⟨p,pr,ph⟩⟩ := (read i n).mp (choice i n in')
    have bv := func.1.2 i b' b ib' ib
    have nq := vq n ((vr n).mpr ⟨nw,i,ij,in'⟩)
    have nm : M.MemberSubset n m := fun k' kn' =>
      qm k' (((hw.isOrdinal K).mem qw).transitive n nq k' kn')
    have sub := gh_slice_run_nested Z hw run m mw n nm s' h' s h node ⟨ms,sh⟩
    exact ⟨b,(old b).mpr ⟨x,bv ▸ ⟨p,pr,sub p ph⟩⟩,ib⟩
  obtain ⟨p,pk⟩ := J.total k t
  have job : GhSliceDeadlineJob (M:=M) w n' Old Ar p :=
    ⟨k,(next k).mpr (.inl km),j,jw,t,pk,kj,tuple⟩
  obtain ⟨x,xa⟩ := dead p a job ⟨k,t,O,pk,kO,ta⟩
  exact iso.function.output_mem_of_pairMember ((iso.read x a).mpr ⟨n',u,g,⟨nu,ug⟩,xa⟩)

theorem gh_slice_union_countable {w X Y G L d F B f e : M.Domain}
    (iso : GhSliceUnionMap Z w X Y G L d F B f)
    (ef : Fn0_d w Y e) (onto : M.IsSetSurjectiveOnto J e w Y) :
    ∃ h, Fn0_d w B h ∧ M.IsSetSurjectiveOnto J h w B := by
  obtainₛ h,hf,read := ⟪f ∘ e⟫ using J via (fn0_function_l K ef), iso.function
  refine ⟨h,fn0_of_function_l K hf,fun b bb => ?_⟩
  obtain ⟨x,xy,xb⟩ := iso.onto b bb
  obtain ⟨n,nw,nx⟩ := onto x xy
  exact ⟨n,nw,(read n b).mpr ⟨nw,x,nx,xb⟩⟩

structure GhSameSCountableSlice (w X Y G L Ar Ops d B f : M.Domain) : Prop where
  subset : M.MemberSubset B X
  function : M.IsSetFunctionFromTo J f Y B
  onto : M.IsSetSurjectiveOnto J f Y B
  injective : M.IsSetInjective J f
  enumeration : ∃ h, Fn0_d w B h ∧ M.IsSetSurjectiveOnto J h w B
  nonempty : ∃ a, M.mem a B
  atomic : ∀ k, M.mem k w → ∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f →
    (GhSliceGlobalRel (M:=M) G k a b ↔ GhSliceLocalRel (M:=M) L d k x y)
  closed : GhSliceOpsClosed (M:=M) w Ar Ops B

/-- The same-N countable slice theorem. The output is a true internal
bijection from the entire local alphabet, preserves and reflects every
code relation, and the range is nonempty and closed under the actual
countable schedule. There is no local-successor or reduction premise. -/
theorem gh_sameS_countable_slice {w D U κ z H X YSpace V G L q Ar Ops B : M.Domain}
    (input : GhSameSDiagonalInput Z w D U κ z H X YSpace V G L q Ar Ops) (bu : M.mem B U)
    (countable : ∀ d, M.mem d B → ∀ Y, Rd_entry_d d Y V →
      ∃ e, Fn0_d w Y e ∧ M.IsSetSurjectiveOnto J e w Y) :
    ∃ d Y Range f, M.mem d B ∧ Rd_entry_d d Y V ∧
      GhSameSCountableSlice Z w X Y G L Ar Ops d Range f := by
  obtain ⟨d,Y,W,E,db,dY,wp,ep,A,o,s,e,ow,empty,root,sw,safe,ef,onto⟩ :=
    gh_sameS_unranked_empty Z input bu countable
  obtain ⟨F,run⟩ := gh_slice_unranked_run Z input.omega input.dc ef wp ep A empty root sw safe
  obtain ⟨Range,f,iso⟩ := gh_slice_union_map Z input.omega run wp ef onto
  obtain ⟨b,by'⟩ := input.nonemptyAlphabet d Y dY
  obtain ⟨a,ar,_⟩ := iso.function.2.2 b by'
  exact ⟨d,Y,Range,f,db,dY,iso.subrange,iso.function,iso.onto,iso.injective,
    gh_slice_union_countable Z iso ef onto,⟨a,ar⟩,iso.atomic,gh_slice_union_closed Z input.omega run iso⟩

#print axioms gh_slice_union_closed
#print axioms gh_sameS_countable_slice
end UltimateL.Intro.RankMarker
