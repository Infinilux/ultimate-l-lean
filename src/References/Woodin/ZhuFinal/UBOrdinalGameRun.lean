import UBOrdinalGamePolicy
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem run_step {w X f i n p t x : M.Domain}
    (hw : M.IsOmega w) (ff : M.IsSetFunctionFromTo I f w X)
    (nw : M.mem n w) (next : M.SuccessorOf n i) (ft : M.IsSetFunctionFromTo I t n X)
    (tf : M.MemberSubset t f) (fp : M.IsSetFunctionFromTo I p i X)
    (pr : M.IsRestrictionOf I p f i) (ix : Rd_entry_d i x f) :
    Fseq_end_d I w t p x := by
  have no := (hw.isOrdinal K).mem nw
  have hi := (hw.isOrdinal K).transitive n nw i next.predecessor_mem
  have tr := (ds_restrict_iff_l I ft ff.1).mpr tf
  have pt := ds_prefix_mono_l I fp ft.1 pr tr (no.transitive i next.predecessor_mem)
  exact ⟨n,i,⟨nw,no,ft.1,ft.2.1⟩,hi,next,⟨hi,(hw.isOrdinal K).mem hi,fp.1,fp.2.1⟩,
    (ds_restrict_iff_l I fp ft.1).mpr pt,(tr.2 i x).mpr ⟨next.predecessor_mem,ix⟩⟩

set_predicate AttrRunFailure / attrRunFailure_m (w X F Q f n) in M using Z.1 :=
  ⟪n ∈ w ∧ ∃ t ∈ F, Fn0_d(n,X,t) ∧ t ⊆ f ∧ t ∈ Q⟫
set_predicate AttrRunEscape / attrRunEscape_m (w X F Q f n) in M using Z.1 :=
  ⟪n ∈ w ∧ ∃ t ∈ F, Fn0_d(n,X,t) ∧ t ⊆ f ∧ t ∉ Q⟫

include Z in
theorem ordinal_run_outside {w X F J E B U Q H r σ f e : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d I w X F)
    (attr : RankedAttractor Z F E B U Q H r)
    (er : ∀ s t, Rd_entry_d s t E ↔ M.mem s F ∧ M.mem t F ∧ OrdArenaEdge Z w X s t)
    (ur : ∀ s, M.mem s U ↔ M.mem s F ∧ OrdOpenTurn (M:=M) w X J s)
    (policy : ∀ s x, Rd_entry_d s x σ → AttrMove Z w X F U B Q r s x)
    (empty : ∀ p, ¬ M.mem p e) (root : ¬ M.mem e Q)
    (ff : M.IsSetFunctionFromTo I f w X) (follow : Cg_follows_d I true w J σ f) :
    ∀ s, M.mem s F → M.MemberSubset s f → ¬ M.mem s Q := by
  classical
  intro s sF sf sQ
  obtain ⟨k,kw,ks⟩ := (space s).mp sF
  obtainₛ D,cut := ⟪n ∈ w | AttrRunFailure(w,X,F,Q,f,n)⟫
  obtain ⟨n,nd,min⟩ := KP.mem_minimal_exists_d K ⟨k,(cut k).mpr ⟨kw,kw,s,sF,fn0_of_function_l K ks,sf,sQ⟩⟩
  obtain ⟨_,nw,t,tF,ft₀,tf,tQ⟩ := (cut n).mp nd
  have ft := fn0_function_l K ft₀
  have ne : ∃ x, M.mem x n := by
    apply Classical.byContradiction
    intro no
    have eq : t=e := Z.1.eq_of_same_members t e (fun p=>iff_of_false (fun hp=>by
      obtain ⟨i,hi,_,_,_⟩ := ft₀.1 p hp
      exact no ⟨i,hi⟩) (empty p))
    exact root (eq ▸ tQ)
  obtain ⟨i,iw,next⟩ := hw.exists_predecessor_of_mem_of_nonempty Z nw ne
  obtain ⟨p,fp,pr,_⟩ := ds_prefix_l I Z hw ff iw
  have pF := (space p).mpr ⟨i,iw,fp⟩
  have pf := (ds_restrict_iff_l I fp ff.1).mp pr
  have npQ : ¬ M.mem p Q := fun h=>min i ((cut i).mpr ⟨iw,iw,p,pF,fn0_of_function_l K fp,pf,h⟩) next.predecessor_mem
  obtain ⟨x,xX,ix⟩ := ff.2.2 i iw
  have step := run_step Z hw ff nw next ft tf fp pr ix
  have pt := (er p t).mpr ⟨pF,tF,x,xX,step⟩
  by_cases turn : M.mem i J
  · have pu : ¬ M.mem p U := fun h=>(arena_turn Z hw space ur iw pF fp).mp h turn
    exact (policy p x (follow i iw turn p pr x ix)).1 ⟨npQ,pu⟩ t tF step tQ
  · exact attr.openOutside p pF npQ ((arena_turn Z hw space ur iw pF fp).mpr turn) t tF pt tQ

include Z in
theorem ordinal_run_inside {w X F J E B U Q H r σ f e : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d I w X F)
    (attr : RankedAttractor Z F E B U Q H r)
    (er : ∀ s t, Rd_entry_d s t E ↔ M.mem s F ∧ M.mem t F ∧ OrdArenaEdge Z w X s t)
    (ur : ∀ s, M.mem s U ↔ M.mem s F ∧ OrdOpenTurn (M:=M) w X J s)
    (policy : ∀ s x, Rd_entry_d s x σ → AttrMove Z w X F U B Q r s x)
    (empty : ∀ p, ¬ M.mem p e) (root : M.mem e Q)
    (ff : M.IsSetFunctionFromTo I f w X) (follow : Cg_follows_d I false w J σ f)
    (noBad : ∀ s, M.mem s F → M.MemberSubset s f → ¬ M.mem s B) :
    ∀ s, M.mem s F → M.MemberSubset s f → M.mem s Q := by
  classical
  intro s sF sf
  apply Classical.byContradiction
  intro nsQ
  obtain ⟨k,kw,ks⟩ := (space s).mp sF
  obtainₛ D,cut := ⟪n ∈ w | AttrRunEscape(w,X,F,Q,f,n)⟫
  obtain ⟨n,nd,min⟩ := KP.mem_minimal_exists_d K ⟨k,(cut k).mpr ⟨kw,kw,s,sF,fn0_of_function_l K ks,sf,nsQ⟩⟩
  obtain ⟨_,nw,t,tF,ft₀,tf,ntQ⟩ := (cut n).mp nd
  have ft := fn0_function_l K ft₀
  have ne : ∃ x, M.mem x n := by
    apply Classical.byContradiction
    intro no
    have eq : t=e := Z.1.eq_of_same_members t e (fun p=>iff_of_false (fun hp=>by
      obtain ⟨i,hi,_,_,_⟩ := ft₀.1 p hp
      exact no ⟨i,hi⟩) (empty p))
    exact ntQ (eq.symm ▸ root)
  obtain ⟨i,iw,next⟩ := hw.exists_predecessor_of_mem_of_nonempty Z nw ne
  obtain ⟨p,fp,pr,_⟩ := ds_prefix_l I Z hw ff iw
  have pF := (space p).mpr ⟨i,iw,fp⟩
  have pf := (ds_restrict_iff_l I fp ff.1).mp pr
  have pQ : M.mem p Q := Classical.byContradiction fun h=>min i ((cut i).mpr ⟨iw,iw,p,pF,fn0_of_function_l K fp,pf,h⟩) next.predecessor_mem
  obtain ⟨x,xX,ix⟩ := ff.2.2 i iw
  have step := run_step Z hw ff nw next ft tf fp pr ix
  have pt := (er p t).mpr ⟨pF,tF,x,xX,step⟩
  by_cases turn : M.mem i J
  · have pu : ¬ M.mem p U := fun h=>(arena_turn Z hw space ur iw pF fp).mp h turn
    exact ntQ (attr.closedInside p pQ (noBad p pF pf) pu t tF pt).1
  · have pu := (arena_turn Z hw space ur iw pF fp).mpr turn
    exact ntQ ((policy p x (follow i iw turn p pr x ix)).2 ⟨pQ,pu,noBad p pF pf⟩ t tF step).1

#print axioms run_step
#print axioms ordinal_run_inside
#print axioms ordinal_run_outside
end UltimateL.HODSeat.UBScaleSource
