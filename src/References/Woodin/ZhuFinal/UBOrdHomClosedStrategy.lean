import UBOrdHomClosedWitness
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.RankMarker UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w γ p q F V L O T e o S E B A Q H r σ d τ I Utab Ctab κ R U π root P G M₀ B₀ : M.Domain}

set_predicate HomClosedReply / homClosedReply_m (e M₀ τ s a) in M :=
  ⟪∃ b, rd_entry0_sat_l(s,b,M₀) ∧ HomReplyValue(e,s,τ,b,a)⟫

include Z in
theorem closed_projected_strategy
    (arena : HomArena Z w γ p q F V L O T e o S E B A)
    (mf : Fn0_d F V M₀) (τfn : Fn0_d S γ τ) :
    ∃ ρ,Gm_strategy_d J true w γ F ρ ∧ ∀ s a,Rd_entry_d s a ρ →
      HomClosedReply (M:=M) e M₀ τ s a := by
  obtain ⟨J₀,own⟩ := gm_turns_l Z true w γ F
  obtainₛ (point) ρ,rf,read := ⟪s ∈ J₀ ↦ a ∈ γ | HomClosedReply(e,M₀,τ,s,a)⟫ using J
  case value =>
    intro s so
    have sf := ((own s).mp so).1
    obtain ⟨b,bV,sb⟩ := mf.2.1 s sf
    obtain ⟨x,sx⟩ := hom_state_exists Z e s b
    have xs := (arena.carrier x).mpr ⟨s,sf,b,bV,.inl sx⟩
    obtain ⟨a,ag,xa⟩ := τfn.2.1 x xs
    refine ⟨a,ag,⟨b,sb,x,sx,xa⟩,?_⟩
    rintro a' ⟨b',sb',x',sx',xa'⟩
    obtain rfl := (fn0_function_l K mf).1.2 s b b' sb sb'
    obtain rfl := hom_state_unique Z sx sx'
    exact (fn0_function_l K τfn).1.2 x a a' xa xa'
  exact ⟨ρ,⟨J₀,own,fn0_of_function_l K rf⟩,fun s a sa=>((read s a).mp sa).2⟩

include Z in
theorem closed_empty_witness
    (hw : M.IsOmega w) (empty : ∀ b,¬ M.mem b e) (ev : M.mem e V)
    (finite : Fseq_space_d J w γ F)
    (br : ∀ s t,Rd_entry_d s t B₀ ↔ M.mem s F ∧ M.mem t F ∧ HomPred Z w s t)
    (law : ∀ t c,Rd_entry_d t c M₀ → HomWitnessStep (M:=M) V e o σ B₀ M₀ t c)
    {b : M.Domain} (eb : Rd_entry_d e b M₀) : b=e := by
  -- Keep the existing public parameter for compatibility.
  have _ := ev
  have _ := hw
  rcases law e b eb with ⟨s,u,se,su,pend⟩|h
  · obtain ⟨_,ef,a,n,m,end'⟩ := (br s e).mp se
    obtain ⟨k,kw,fn⟩ := (finite e).mp ef
    have kzero : k=e := Z.1.eq_of_same_members k e fun i=>iff_of_false
      (fun ik=>by obtain ⟨c,_,z,_,ze⟩ := fn.2.2 i ik; exact empty z ze) (empty i)
    have eq := end'.source.2.2.2.eq Z.1 fn.2.1
    exact (empty m (kzero ▸ eq ▸ end'.length_successor.predecessor_mem)).elim
  · exact h.1

include Z in
theorem closed_successor_witness
    (arena : HomArena Z w γ p q F V L O T e o S E B A)
    (attr : RankedAttractor Z S E B A Q H r)
    (sig : Fn0_d S S σ) (policy : ∀ x y,Rd_entry_d x y σ → HomPolicyMove (M:=M) E B A Q r x y)
    (digit : ∀ x c,Rd_entry_d x c τ → HomDigitChoice Z w γ F V e o σ d x c)
    (mf : Fn0_d F V M₀)
    (br : ∀ s t,Rd_entry_d s t B₀ ↔ M.mem s F ∧ M.mem t F ∧ HomPred Z w s t)
    (law : ∀ t c,Rd_entry_d t c M₀ → HomWitnessStep (M:=M) V e o σ B₀ M₀ t c)
    {s t b c a n x y : M.Domain}
    (sf : M.mem s F) (tf : M.mem t F) (sn : Fn0_d n γ s) (nw : M.mem n w)
    (ag : M.mem a γ) (ts : Fseq_end_d J w t s a)
    (sb : Rd_entry_d s b M₀) (tc : Rd_entry_d t c M₀)
    (sx : HomState (M:=M) e s b x) (ty : HomState (M:=M) e t c y)
    (xq : ¬ M.mem x Q) (reply : Gm_turn_d J true w n → Rd_entry_d x a τ) :
    ¬ M.mem y Q ∧ M.MemberSubset b c := by
  have bv := (mf.bound_l sb).2
  obtain ⟨xs,_,owner⟩ := hom_complete_facts Z arena sf bv sx sn nw
  obtain ⟨z,tz⟩ := hom_state_exists Z o t b
  obtain ⟨zs,_,nza⟩ := hom_pending_facts Z arena tf bv tz
  have xz := (hom_complete_edges Z arena sf bv sx).mpr ⟨t,tf,a,ag,ts,tz⟩
  have zq : ¬ M.mem z Q := by
    classical
    by_cases own : Gm_turn_d J true w n
    · have nxa : ¬ M.mem x A := fun xa=> (owner.mp xa) own
      obtain ⟨v,_,xv⟩ := sig.2.1 x xs
      obtain ⟨edge,vq⟩ := (policy x v xv).1 ⟨xq,nxa⟩
      obtain rfl := chosen_digit_edge Z arena sig digit sf bv sx xv edge (reply own) ts tz
      exact vq
    · exact attr.openOutside x xs xq (owner.mpr own) z zs xz
  obtain ⟨y',_,zy'⟩ := sig.2.1 z zs
  obtain ⟨edge,y'q⟩ := (policy z y' zy').1 ⟨zq,nza⟩
  obtain ⟨c',cv',bc',ty'⟩ := (hom_pending_edges Z arena tf bv tz).mp edge
  have cand : HomWitnessCand (M:=M) V e o σ B₀ M₀ t c' :=
    ⟨s,b,(br s t).mpr ⟨sf,tf,a,ts⟩,sb,cv',z,y',tz,zy',ty'⟩
  have found : HomWitnessCand (M:=M) V e o σ B₀ M₀ t c := by
    rcases law t c tc with h|h
    · exact h
    · exact (h.2 ⟨c',cv',cand⟩).elim
  obtain ⟨s',b',s't,sb',pend⟩ := found
  obtain ⟨_,_,a',ts'⟩ := (br s' t).mp s't
  obtain ⟨rfl,_⟩ := fseq_end_unique_l J Z.1 ts ts'
  obtain rfl := (fn0_function_l K mf).1.2 s b b' sb sb'
  obtain rfl := pending_value_unique Z sig pend ⟨cv',z,y',tz,zy',ty'⟩
  obtain rfl := hom_state_unique Z ty ty'
  exact ⟨y'q,bc'⟩

#print axioms closed_projected_strategy
#print axioms closed_empty_witness
#print axioms closed_successor_witness
end UltimateL.HODSeat.UBScaleSource
