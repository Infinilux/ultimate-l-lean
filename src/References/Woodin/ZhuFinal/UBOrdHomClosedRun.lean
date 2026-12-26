import UBOrdHomClosedStrategy
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.RankMarker UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w γ p q F V L O T e o S E B A Q H r σ d τ I Utab Ctab κ R U π root P G M₀ B₀ x ρ W : M.Domain}

set_predicate ClosedRunValue / closedRunValue_m (γ x M₀ n b) in M :=
  ⟪∃ s, HomRunPrefix(γ,x,n,s) ∧ rd_entry0_sat_l(s,b,M₀)⟫

include Z in
theorem closed_run_table (hw : M.IsOmega w) (finite : Fseq_space_d J w γ F)
    (mf : Fn0_d F V M₀) (xf : Fn0_d w γ x) :
    ∃ W,Fn0_d w V W ∧ ∀ n b,Rd_entry_d n b W ↔ M.mem n w ∧ ClosedRunValue (M:=M) γ x M₀ n b := by
  obtainₛ (point) W,wf,read := ⟪n ∈ w ↦ b ∈ V | ClosedRunValue(γ,x,M₀,n,b)⟫ using J
  case value =>
    intro n nw
    obtain ⟨s,sf,sr,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) nw
    have sx := (ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sr
    obtain ⟨b,bV,sb⟩ := mf.2.1 s ((finite s).mpr ⟨n,nw,sf⟩)
    refine ⟨b,bV,⟨s,⟨fn0_of_function_l K sf,sx⟩,sb⟩,?_⟩
    rintro c ⟨t,tx,tc⟩
    obtain rfl := run_prefix_unique Z xf ⟨fn0_of_function_l K sf,sx⟩ tx
    exact (fn0_function_l K mf).1.2 s b c sb tc
  exact ⟨W,fn0_of_function_l K wf,read⟩

set_predicate ClosedRunBad / closedRunBad_m (γ x M₀ e Q n) in M :=
  ⟪∃ s b z, HomRunPrefix(γ,x,n,s) ∧ rd_entry0_sat_l(s,b,M₀) ∧ HomState(e,s,b,z) ∧ z ∈ Q⟫

set_option maxHeartbeats 1500000 in
include Z in
theorem closed_run_safe
    (hw : M.IsOmega w) (empty : ∀ i,¬ M.mem i e) (ew : M.mem e w) (ev : M.mem e V)
    (finite : Fseq_space_d J w γ F) (mf : Fn0_d F V M₀)
    (br : ∀ s t,Rd_entry_d s t B₀ ↔ M.mem s F ∧ M.mem t F ∧ HomPred Z w s t)
    (law : ∀ t c,Rd_entry_d t c M₀ → HomWitnessStep (M:=M) V e o σ B₀ M₀ t c)
    (arena : HomArena Z w γ p q F V L O T e o S E B A)
    (attr : RankedAttractor Z S E B A Q H r)
    (sig : Fn0_d S S σ) (policy : ∀ x y,Rd_entry_d x y σ → HomPolicyMove (M:=M) E B A Q r x y)
    (digit : ∀ x c,Rd_entry_d x c τ → HomDigitChoice Z w γ F V e o σ d x c)
    (read : ∀ s a,Rd_entry_d s a ρ → HomClosedReply (M:=M) e M₀ τ s a)
    (start : HomState (M:=M) e e e root) (rootq : ¬ M.mem root Q)
    (xf : Fn0_d w γ x) (follow : Gm_follows_d J true w ρ x) :
    ∀ n,M.mem n w → ¬ ClosedRunBad (M:=M) γ x M₀ e Q n := by
  intro n nw bad
  obtainₛ C,cs := ⟪n ∈ w | ClosedRunBad(γ,x,M₀,e,Q,n)⟫
  obtain ⟨j,jc,min⟩ := KP.mem_minimal_exists_d K ⟨n,(cs n).mpr ⟨nw,bad⟩⟩
  obtain ⟨jw,t,c,y,⟨tf,tx⟩,tc,ty,yq⟩ := (cs j).mp jc
  have jnon : ∃ i,M.mem i j := by
    apply Classical.byContradiction
    intro no
    have je : j=e := Z.1.eq_of_same_members j e fun i=>iff_of_false (fun ij=>no ⟨i,ij⟩) (empty i)
    subst j
    have te : t=e := Z.1.eq_of_same_members t e fun u=>iff_of_false
      (fun ut=>by obtain ⟨i,ie,_⟩ := tf.1 u ut; exact empty i ie) (empty u)
    subst t
    obtain rfl := closed_empty_witness Z hw empty ev finite br law tc
    obtain rfl := hom_state_unique Z ty start
    exact rootq yq
  obtain ⟨m,mw,suc⟩ := hw.exists_predecessor_of_mem_of_nonempty Z jw jnon
  obtain ⟨s,sf,sr,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) mw
  have sx := (ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sr
  have sF := (finite s).mpr ⟨m,mw,sf⟩
  obtain ⟨b,bV,sb⟩ := mf.2.1 s sF
  obtain ⟨z,sz⟩ := hom_state_exists Z e s b
  have zq : ¬ M.mem z Q := fun zQ=>min m ((cs m).mpr
    ⟨mw,s,b,z,⟨fn0_of_function_l K sf,sx⟩,sb,sz,zQ⟩) suc.predecessor_mem
  obtain ⟨a,ag,ma⟩ := xf.2.1 m mw
  have ts := run_step Z hw (fn0_function_l K xf) jw suc (fn0_function_l K tf) tx sf sr ma
  have reply : Gm_turn_d J true w m → Rd_entry_d z a τ := by
    intro own
    obtain ⟨b',sb',z',sz',za⟩ := read s a (follow m mw own s sr a ma)
    obtain rfl := (fn0_function_l K mf).1.2 s b b' sb sb'
    obtain rfl := hom_state_unique Z sz sz'
    exact za
  exact (closed_successor_witness Z arena attr sig policy digit mf br law sF
    ((finite t).mpr ⟨j,jw,fn0_function_l K tf⟩) (fn0_of_function_l K sf) mw ag ts
    sb tc sz ty zq reply).1 yq

include Z in
theorem closed_run_next
    (hw : M.IsOmega w) (finite : Fseq_space_d J w γ F) (mf : Fn0_d F V M₀)
    (br : ∀ s t,Rd_entry_d s t B₀ ↔ M.mem s F ∧ M.mem t F ∧ HomPred Z w s t)
    (law : ∀ t c,Rd_entry_d t c M₀ → HomWitnessStep (M:=M) V e o σ B₀ M₀ t c)
    (arena : HomArena Z w γ p q F V L O T e o S E B A)
    (attr : RankedAttractor Z S E B A Q H r)
    (sig : Fn0_d S S σ) (policy : ∀ x y,Rd_entry_d x y σ → HomPolicyMove (M:=M) E B A Q r x y)
    (digit : ∀ x c,Rd_entry_d x c τ → HomDigitChoice Z w γ F V e o σ d x c)
    (read : ∀ s a,Rd_entry_d s a ρ → HomClosedReply (M:=M) e M₀ τ s a)
    (xf : Fn0_d w γ x) (follow : Gm_follows_d J true w ρ x)
    (safe : ∀ n,M.mem n w → ¬ ClosedRunBad (M:=M) γ x M₀ e Q n)
    (wr : ∀ n b,Rd_entry_d n b W ↔ M.mem n w ∧ ClosedRunValue (M:=M) γ x M₀ n b)
    {n m b c : M.Domain} (nw : M.mem n w) (suc : M.SuccessorOf m n)
    (nb : Rd_entry_d n b W) (mc : Rd_entry_d m c W) :
    M.MemberSubset b c := by
  obtain ⟨_,s,⟨sf,sx⟩,sb⟩ := (wr n b).mp nb
  obtain ⟨mw,t,⟨tf,tx⟩,tc⟩ := (wr m c).mp mc
  obtain ⟨a,ag,na⟩ := xf.2.1 n nw
  obtain ⟨z,sz⟩ := hom_state_exists Z e s b
  obtain ⟨y,ty⟩ := hom_state_exists Z e t c
  have zq : ¬ M.mem z Q := fun h=>safe n nw ⟨s,b,z,⟨sf,sx⟩,sb,sz,h⟩
  have sr := (ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K xf).1).mpr sx
  have ts := run_step Z hw (fn0_function_l K xf) mw suc (fn0_function_l K tf) tx
    (fn0_function_l K sf) sr na
  have reply : Gm_turn_d J true w n → Rd_entry_d z a τ := by
    intro own
    obtain ⟨b',sb',z',sz',za⟩ := read s a (follow n nw own s sr a na)
    obtain rfl := (fn0_function_l K mf).1.2 s b b' sb sb'
    obtain rfl := hom_state_unique Z sz sz'
    exact za
  exact (closed_successor_witness Z arena attr sig policy digit mf br law
    ((finite s).mpr ⟨n,nw,fn0_function_l K sf⟩) ((finite t).mpr ⟨m,mw,fn0_function_l K tf⟩)
    sf nw ag ts sb tc sz ty zq reply).2

#print axioms closed_run_table
#print axioms closed_run_safe
#print axioms closed_run_next
end UltimateL.HODSeat.UBScaleSource
