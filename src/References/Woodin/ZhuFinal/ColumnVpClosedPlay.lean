import ColumnVpArenaBattle
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem total_strategy_on_alphabet {b : Bool} {w Q F σ q : M.Domain}
    (strat : Gm_strategy_d J b w Q F σ) (qq : M.mem q Q) :
    ∃ σ',M.IsSetFunctionFromTo J σ' F Q ∧ M.MemberSubset σ σ' := by
  obtain ⟨A,own,fn0⟩ := strat
  have fn := fn0_function_l K fn0
  obtainₛ (point) s,sf,sr := ⟪p ∈ F ↦ y ∈ Q |
    y ∈ Q ∧ ((p ∈ A ∧ rd_entry0_sat_l(p,y,σ)) ∨ (p ∉ A ∧ y=q))⟫ using J
  case total =>
    intro p pF
    by_cases pa : M.mem p A
    · obtain ⟨y,yq,py⟩ := fn.2.2 p pa
      exact ⟨y,yq,.inl ⟨pa,py⟩⟩
    · exact ⟨q,qq,.inr ⟨pa,rfl⟩⟩
  case unique =>
    intro p pF y z ⟨yq,hy⟩ ⟨zq,hz⟩
    rcases hy with ⟨pa,py⟩|⟨no,rfl⟩
    · rcases hz with ⟨_,pz⟩|⟨no,_⟩
      · exact fn.1.2 _ _ _ py pz
      · exact (no pa).elim
    · rcases hz with ⟨pa,_⟩|⟨_,rfl⟩
      · exact (no pa).elim
      · rfl
  refine ⟨s,sf,?_⟩
  intro p pσ
  obtain ⟨r,y,ry⟩ := fn.1.1 p pσ
  have ent : Rd_entry_d r y σ := ⟨p,ry,pσ⟩
  have pa := fn.input_mem_of_pairMember ent
  have rs := (sr r y).mpr ⟨((own r).mp pa).1,fn.output_mem_of_pairMember ent,.inl ⟨pa,ent⟩⟩
  obtain ⟨p',p'ry,p's⟩ := rs
  exact kpair_unique_l M Z.1 ry p'ry ▸ p's

include Z in
theorem vp_closed_range_play {b : Bool} {w Q F σ P e : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w Q F)
    (sf : M.IsSetFunctionFromTo J σ F Q) (sub : M.MemberSubset P Q)
    (ef : M.IsSetFunctionFromTo J e w P) (eo : M.IsSetSurjectiveOnto J e w P)
    (closed : ∀ s n q,M.mem n w → M.IsSetFunctionFromTo J s n P →
      Rd_entry_d s q σ → M.mem q P) :
    ∃ r,Fn0_d w Q r ∧ Gm_follows_d J b w σ r ∧ VpPlayRange (M:=M) w r P := by
  obtain ⟨L,H,turns⟩ := turns_exist Z hw
  let side := if b then H else L
  have si : M.IsSetInjectionFromTo J side w w := by
    cases b
    · simpa [side] using turns.left
    · simpa [side] using turns.right
  have spar i n (in' : Rd_entry_d i n side) : Gm_turn_d J (!b) w n := by
    cases b
    · exact turns.even i n in'
    · exact turns.odd i n in'
  obtain ⟨o,oe,ow⟩ := hw.1.1
  obtain ⟨p0,pP,op⟩ := ef.2.2 o ow
  obtainₛ (point) opp,of',or' := ⟪n ∈ w ↦ p ∈ P | p ∈ P ∧
    ((∃ i ∈ w,rd_entry0_sat_l(i,n,side) ∧ rd_entry0_sat_l(i,p,e)) ∨
      ((∀ i ∈ w,¬ rd_entry0_sat_l(i,n,side)) ∧ p=p0))⟫ using J
  case total =>
    intro n nw
    by_cases hit : ∃ i,M.mem i w ∧ Rd_entry_d i n side
    · obtain ⟨i,iw,in'⟩ := hit
      obtain ⟨p,pP,ip⟩ := ef.2.2 i iw
      exact ⟨p,pP,.inl ⟨i,iw,in',ip⟩⟩
    · exact ⟨p0,pP,.inr ⟨fun i iw in'=>hit ⟨i,iw,in'⟩,rfl⟩⟩
  case unique =>
    intro n nw p q ⟨pP,pp⟩ ⟨qP,qq⟩
    rcases pp with ⟨i,iw,in',ip⟩|⟨no,rfl⟩
    · rcases qq with ⟨j,jw,jn,jq⟩|⟨no,_⟩
      · obtain rfl := si.2 i j n in' jn
        exact ef.1.2 _ _ _ ip jq
      · exact (no i iw in').elim
    · rcases qq with ⟨j,jw,jn,jq⟩|⟨_,rfl⟩
      · exact (no j jw jn).elim
      · rfl
  obtain ⟨F',fs⟩ := ZF.fseq_space_exists_l J Z hw P
  have fsub : M.MemberSubset F' F := by
    intro s ss
    obtain ⟨n,nw,sf'⟩ := (fs s).mp ss
    exact (space s).mpr ⟨n,nw,sf'.1,sf'.2.1,fun i in'=>by
      obtain ⟨p,pP,ip⟩ := sf'.2.2 i in'
      exact ⟨p,sub p pP,ip⟩⟩
  obtainₛ (point) σ',ss,sr := ⟪s ∈ F' ↦ q ∈ P | q ∈ P ∧ rd_entry0_sat_l(s,q,σ)⟫ using J
  case total =>
    intro s ss
    obtain ⟨n,nw,sf'⟩ := (fs s).mp ss
    obtain ⟨q,qQ,sq⟩ := sf.2.2 s (fsub s ss)
    exact ⟨q,closed s n q nw sf' sq,sq⟩
  case unique =>
    exact fun s _ q r h k=>sf.1.2 s q r h.2 k.2
  obtain ⟨r,rf,follow,reply⟩ := arena_battle Z b hw fs ss of'
  have rQ : M.IsSetFunctionFromTo J r w Q := ⟨rf.1,rf.2.1,fun i iw=>by
    obtain ⟨a,aP,ia⟩ := rf.2.2 i iw; exact ⟨a,sub a aP,ia⟩⟩
  refine ⟨r,fn0_of_function_l K rQ,?_,?_⟩
  · intro n nw own s cut a na
    obtain ⟨t,tf,rest,_⟩ := ds_prefix_l J Z hw rf nw
    have eq := cut.eq Z.1 rest
    subst s
    have ta := follow n nw own t rest a na
    exact ((sr t a).mp ta).2.2
  · intro p
    constructor
    · intro pp
      obtain ⟨i,iw,ip⟩ := eo p pp
      obtain ⟨n,nw,in'⟩ := si.1.2.2 i iw
      have np := (or' n p).mpr ⟨nw,pp,.inl ⟨i,iw,in',ip⟩⟩
      exact ⟨n,nw,reply n nw (spar i n in') p np⟩
    · rintro ⟨i,iw,ip⟩
      exact rf.output_mem_of_pairMember ip
#print axioms total_strategy_on_alphabet
#print axioms vp_closed_range_play
end UltimateL.RouteCol
