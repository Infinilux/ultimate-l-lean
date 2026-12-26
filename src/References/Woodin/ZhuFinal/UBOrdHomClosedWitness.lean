import UBOrdHomOpenWin
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.RankMarker UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w γ p q F V L O T e o S E B A Q H r σ d τ I Utab Ctab κ R U π root P G : M.Domain}

set_predicate HomPred / homPred_m (w s t) in M using Z, J, Z.1 :=
  ⟪∃ a, fseq_end_sat_l(w,t,s,a)⟫

include Z in
theorem hom_predecessor (hw : M.IsOmega w) (finite : Fseq_space_d J w γ F) :
    ∃ B, Wf_rel_d F B ∧ ∀ s t,Rd_entry_d s t B ↔ M.mem s F ∧ M.mem t F ∧ HomPred Z w s t := by
  -- Keep the existing public parameter for compatibility.
  have _ := hw
  obtainₛ B,_rel,br := ⟪s,t ∈ F | HomPred(w,s,t)⟫ using J
  obtainₛ (point) K₀,kf,kr := ⟪s ∈ F ↦ n ∈ w | Fn0_d(n,γ,s)⟫ using J
  case value =>
    intro s sf
    obtain ⟨n,nw,nf⟩ := (finite s).mp sf
    exact ⟨n,nw,fn0_of_function_l K nf,fun m mf=>(fn0_of_function_l K nf).domain_eq_l Z.1 mf⟩
  obtain ⟨C,wf,cr⟩ := wf_membership_l Z w
  have wb := wf_of_map_l Z wf (fn0_of_function_l K kf)
    (fun s t i j st si tj=>by
      obtain ⟨sF,tF,a,k,l,edge⟩ := (br s t).mp st
      have sf := ((kr s i).mp si).2
      have tf := ((kr t j).mp tj).2
      have eqi := edge.prefix_sequence.2.2.2.eq Z.1 ((fn0_function_l K sf).2.1)
      have eqj := edge.source.2.2.2.eq Z.1 ((fn0_function_l K tf).2.1)
      subst l
      subst k
      exact (cr i j).mpr ⟨kf.output_mem_of_pairMember si,kf.output_mem_of_pairMember tj,edge.length_successor.predecessor_mem⟩)
  exact ⟨B,wb,br⟩

set_predicate HomPendingValue / homPendingValue_m (V e o σ t b c) in M :=
  ⟪c ∈ V ∧ ∃ x y, HomState(o,t,b,x) ∧ rd_entry0_sat_l(x,y,σ) ∧ HomState(e,t,c,y)⟫

set_predicate HomWitnessCand / homWitnessCand_m (V e o σ B G t c) in M :=
  ⟪∃ s b, rd_entry0_sat_l(s,t,B) ∧ rd_entry0_sat_l(s,b,G) ∧ HomPendingValue(V,e,o,σ,t,b,c)⟫

set_predicate HomWitnessStep / homWitnessStep_m (V e o σ B G t c) in M :=
  ⟪HomWitnessCand(V,e,o,σ,B,G,t,c) ∨
    (GhEqual(c,e) ∧ ¬ ∃ v ∈ V, HomWitnessCand(V,e,o,σ,B,G,t,v))⟫

include Z in
theorem pending_value_unique (sig : Fn0_d S S σ) {t b c c' : M.Domain}
    (a : HomPendingValue (M:=M) V e o σ t b c)
    (b' : HomPendingValue (M:=M) V e o σ t b c') : c=c' := by
  obtain ⟨_,x,y,sx,xy,sy⟩ := a
  obtain ⟨_,x',y',sx',xy',sy'⟩ := b'
  obtain rfl := hom_state_unique Z sx sx'
  obtain rfl := (fn0_function_l K sig).1.2 x y y' xy xy'
  exact (hom_state_inj Z sy sy').2.2

set_option maxHeartbeats 1500000 in
include Z in
/-- The closed player has one actual recursive witness table on all
finite histories. If a pending vertex is safely outside the attractor,
its policy successor is the chosen witness; otherwise use a default.
Recursion is ordered by actual internal finite lengths. -/
theorem closed_witness_table (hw : M.IsOmega w) (finite : Fseq_space_d J w γ F)
    (ev : M.mem e V) (sig : Fn0_d S S σ) :
    ∃ B M₀,Fn0_d F V M₀ ∧
      (∀ s t,Rd_entry_d s t B ↔ M.mem s F ∧ M.mem t F ∧ HomPred Z w s t) ∧
      ∀ t c,Rd_entry_d t c M₀ → HomWitnessStep (M:=M) V e o σ B M₀ t c := by
  obtain ⟨B,wf,br⟩ := hom_predecessor Z hw finite
  -- use a direct schema with G as the last fixed variable
  let ψ : BinarySchema 6 := ⟨closedₛ homWitnessStep_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨fun i=>[B,σ,o,e,V].get i,fun _=>e⟩
  have read G t c : ψ.denote (ρ.push G) t c ↔ HomWitnessStep (M:=M) V e o σ B G t c := by
    exact homWitnessStep_sat_l Z.1 (((ρ.push G).push t).push c)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have cand_unique {G t c c'} (gf : M.IsSetFunction J G)
      (a : HomWitnessCand (M:=M) V e o σ B G t c)
      (b : HomWitnessCand (M:=M) V e o σ B G t c') : c=c' := by
    obtain ⟨s,u,st,su,pend⟩ := a
    obtain ⟨s',u',st',su',pend'⟩ := b
    obtain ⟨_,_,c,fc⟩ := (br s t).mp st
    obtain ⟨_,_,c',fc'⟩ := (br s' t).mp st'
    obtain ⟨rfl,_⟩ := fseq_end_unique_l J Z.1 fc fc'
    obtain rfl := gf.2 s u u' su su'
    exact pending_value_unique Z sig pend pend'
  have total t G (_ : M.mem t F) (gf : M.IsSetFunction J G)
      (_ : ∀ b,M.mem b F → Rd_entry_d b t B → ∃ v,M.mem v V ∧ Rd_entry_d b v G) :
      ∃ c,M.mem c V ∧ ψ.denote (ρ.push G) t c := by
    by_cases yes : ∃ c,M.mem c V ∧ HomWitnessCand (M:=M) V e o σ B G t c
    · obtain ⟨c,cv,h⟩ := yes
      exact ⟨c,cv,(read G t c).mpr (.inl h)⟩
    · exact ⟨e,ev,(read G t e).mpr (.inr ⟨rfl,yes⟩)⟩
  have unique t G G' c c' (tf : M.mem t F) (gf : M.IsSetFunction J G) (gf' : M.IsSetFunction J G')
      (agree : ∀ b v,M.mem b F → Rd_entry_d b t B → (Rd_entry_d b v G ↔ Rd_entry_d b v G'))
      (hc : ψ.denote (ρ.push G) t c) (hc' : ψ.denote (ρ.push G') t c') : c=c' := by
    have transfer v : HomWitnessCand (M:=M) V e o σ B G t v ↔ HomWitnessCand (M:=M) V e o σ B G' t v := by
      exact exists_congr fun b=>exists_congr fun u=>and_congr_right fun bt=>
        and_congr (agree b u ((br b t).mp bt).1 bt) Iff.rfl
    have h := (read G t c).mp hc
    have h' := (read G' t c').mp hc'
    have h'' : HomWitnessStep (M:=M) V e o σ B G t c' := by
      exact h'.elim (fun a=>.inl ((transfer c').mpr a)) (fun a=>.inr ⟨a.1,
        fun ⟨v,vV,m⟩=>a.2 ⟨v,vV,(transfer v).mp m⟩⟩)
    rcases h with a|a <;> rcases h'' with b|b
    · exact cand_unique gf a b
    · obtain ⟨s,u,st,su,cv,rest⟩ := a
      exact (b.2 ⟨c,cv,s,u,st,su,cv,rest⟩).elim
    · obtain ⟨s,u,st,su,cv,rest⟩ := b
      exact (a.2 ⟨c',cv,s,u,st,su,cv,rest⟩).elim
    · exact a.1.trans b.1.symm
  obtain ⟨M₀,mf,law⟩ := wf_bounded_recursion_l J total unique Z wf
  exact ⟨B,M₀,fn0_of_function_l K mf,br,fun t c tc=>(read M₀ t c).mp (law t c tc)⟩

#print axioms hom_predecessor
#print axioms closed_witness_table
end UltimateL.HODSeat.UBScaleSource
