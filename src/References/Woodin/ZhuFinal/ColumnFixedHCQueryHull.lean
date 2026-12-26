import ColumnFixedHCQueryStep
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1200000

/-- Actual countable elementary substructure in ZF+DC. The only choice
is countably many witnesses on each countable stage and the DC chain.
This does not use global choice to Skolemize the underlying model. -/
theorem countable_elementary_hull_dc {w c T R A u : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d I w) (coded : Smdl_d I c T R)
    (ut : M.mem u T) (sub : M.MemberSubset A T) (ct : M.CardinalLessOrEqual I A w) :
    ∃P d S,M.MemberSubset A P∧M.CardinalLessOrEqual I P w∧
      Ssub_d I c d T R P S∧Selem_d I w c d := by
  obtain ⟨C,cs⟩ := scode_exists_l I Z hw
  obtain ⟨A₀,a₀⟩ := KP.exists_insert K A u
  have a₀T : M.MemberSubset A₀ T := fun z za=>((a₀ z).mp za).elim (sub z) (fun eq=>eq.symm ▸ ut)
  have ct₀ := ZF.countable_insert_l I Z hw ct a₀
  have u₀ := (a₀ u).mpr (.inr rfl)
  obtainₛ D,dr := ⟪P∈𝒫(T) | CountedNonempty(w,P)⟫
  obtainₛ E,_rel,er := ⟪P,Q ∈ D | VpActualSkolemStep(w,c,T,u,C,P,Q)⟫ using I
  obtain ⟨G,chain⟩ := dc D E A₀ ((dr A₀).mpr ⟨a₀T,⟨u,u₀,True.intro⟩,ct₀⟩) (fun P pD=>by
    obtain ⟨ps,pne,pc⟩ := (dr P).mp pD
    obtain ⟨Q,qs,qc,step⟩ := countable_skolem_step_dc Z hw dc ut cs ps pc
    obtain ⟨p,pp,_⟩ := pne
    have qD := (dr Q).mpr ⟨qs,⟨p,step.1 p pp,True.intro⟩,qc⟩
    exact ⟨Q,qD,(er P Q).mpr ⟨pD,qD,step⟩⟩)
  obtain ⟨P,f,ff,fo,pr⟩ := countable_union_dc_enum Z hw dc chain.1 (Q:=T) (fun i a ia=>by
    obtain ⟨asub,ane,ac⟩ := (dr a).mp (chain.1.output_mem_of_pairMember ia)
    exact ⟨asub,countable_nonempty_enum Z ac (ane.imp (fun _ h=>h.1))⟩)
  have inc := ZF.cc_increasing_of_successor_l I Z hw chain.1
    (fun i j A B succ ia jb=>((er A B).mp (chain.2.2 i j A B succ ia jb)).2.2.1)
  have union : Cc_union_d I G P := fun x=>(pr x)
  have pT : M.MemberSubset P T := fun p pp=>by
    obtain ⟨i,a,ia,pa⟩ := (pr p).mp pp
    exact ((dr a).mp (chain.1.output_mem_of_pairMember ia)).1 p pa
  obtain ⟨o,oe,ow⟩ := hw.1.1
  have aP : M.MemberSubset A₀ P := fun p pp=>(pr p).mpr ⟨o,A₀,chain.2.1 o oe,pp⟩
  have closed : Ssk_closed_d I w c T u C P := by
    intro a k n s aC kw nw sf wit
    obtain ⟨i,B,ib,sB⟩ := ZF.cc_fseq_bound_l I Z hw chain.1 inc union nw sf
    obtain ⟨j,succ,jw⟩ := hw.1.2 i (chain.1.input_mem_of_pairMember ib)
    obtain ⟨Q,qD,jq⟩ := chain.1.2.2 j jw
    obtain ⟨z,zQ,zW⟩ := ((er B Q).mp (chain.2.2 i j B Q succ ib jq)).2.2.2 a aC k kw n nw s
      ⟨fn0_of_function_l K sB,wit⟩
    exact ⟨z,(pr z).mpr ⟨j,Q,jq,zQ⟩,zW⟩
  obtain ⟨d,S,ps,elem⟩ := selem_of_skolem_l I Z hw coded cs pT (aP u u₀) closed
  obtain ⟨i,ii,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z I (hw.isOrdinal K) ff fo
  exact ⟨P,d,S,fun z za=>aP z ((a₀ z).mpr (.inl za)),⟨i,ii⟩,ps,elem⟩

#print axioms countable_elementary_hull_dc
end UltimateL.RouteCol
