import ColumnZhuMenuShift
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Sealing UltimateL.RouteOrdGame InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 4000000

/-- A literal first illegal letter, with all preceding coordinates legal.
It is evaluated in the tail, so no hidden shift of the player is used. -/
def VpMenuIllegal {M : Structure.{0}} (Z : M.Models ZF) (b : Bool) (w δ f : M.Domain) : Prop :=
  ∃ n,M.mem n w ∧ Gm_turn_d (kp_pair_l (ZF.modelsKP Z)) b w n ∧
    (∃ v,Rd_entry_d n v f ∧ ¬ M.mem v δ) ∧
    ∀ m,M.mem m n → ∀ a,Rd_entry_d m a f → M.mem a δ

/-- Exact signs for one selected component, with the same global payoff.
The fixed global real set Y is independent of the component index. -/
structure MenuLocalPay (η w o a i δ R Y C B L z E T : M.Domain) (P : M.Domain → Prop) : Prop where
  bad : ∀ b f q g,Fn0_d w η f → Fn0_d w η q → Fn0_d w η g →
    Cons_d J o i f q → Cons_d J o a q g → VpMenuIllegal Z b w δ f →
    (if b then ¬P g else P g)
  good : ∀ f q g,Fn0_d w δ f → Fn0_d w η q → Fn0_d w η g →
    Cons_d J o i f q → Cons_d J o a q g →
    (P g ↔ VpPlayGood w R Y C B L z E T f)

set_predicate VpMenuLocalStrategy / vpMenuLocalStrategy_m (w δ o i σ₁ z H τ) in M using Z.1,J :=
  ⟪fseq_space_sat_l(w,δ,H) ∧ Formula.satisfies_isFunctionFromTo_iff(τ,H,δ) ∧
    (∀s v,rd_entry0_sat_l(s,v,τ) ↔ s ∈ H ∧
      ∃ h u,cons_sat_l(o,i,s,h) ∧ rd_entry0_sat_l(h,u,σ₁) ∧
        ((u ∈ δ ∧ Formula.satisfies_extensionalEq_iff_eq(v,u)) ∨
         (u ∉ δ ∧ Formula.satisfies_extensionalEq_iff_eq(v,z))))⟫

include Z in
theorem vp_menu_local_strategy_unique {w δ o i σ₁ z H τ H' τ' : M.Domain}
    (h : VpMenuLocalStrategy Z w δ o i σ₁ z H τ)
    (h' : VpMenuLocalStrategy Z w δ o i σ₁ z H' τ') : H=H' ∧ τ=τ' := by
  have eH := Z.1.eq_of_same_members H H' fun s=>(h.1 s).trans (h'.1 s).symm
  subst H'
  exact ⟨rfl,h.2.1.1.1.eq_of_pairMember_iff Z.1 h'.2.1.1.1 fun s v=>(h.2.2 s v).trans (h'.2.2 s v).symm⟩

/- True global winner restricts to a genuine local strategy. The
restriction would lose immediately at its first illegal original move;
the actual arena battle proof rules that out. -/
include Z in
theorem vp_menu_local_win {b : Bool} {w η F σ σ₁ o a i δ R Y C B L z E T : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w η F)
    (empty : ∀ x,¬ M.mem x o) (aη : M.mem a η) (iη : M.mem i η)
    (sf₁ : M.IsSetFunctionFromTo J σ₁ F η)
    (first : b=true → Rd_entry_d o a σ)
    (second : b=false → Rd_entry_d o i σ₁)
    (read₁ : ∀ s v,Rd_entry_d s v σ₁ ↔ M.mem s F ∧ ∃ t,Cons_d J o a s t ∧ Rd_entry_d t v σ)
    (P : M.Domain → Prop)
    (win : ∀ g,Fn0_d w η g → Gm_follows_d J b w σ g → (if b then P g else ¬P g))
    (law : MenuLocalPay Z η w o a i δ R Y C B L z E T P)
    (sub : M.MemberSubset δ η) (zd : M.mem z δ) :
    ∃ H τ,VpMenuLocalStrategy Z w δ o i σ₁ z H τ ∧
      ∀ f,Fn0_d w δ f → Gm_follows_d J b w τ f →
        (if b then VpPlayGood w R Y C B L z E T f
          else ¬VpPlayGood w R Y C B L z E T f) := by
  obtain ⟨σ₂,sf₂,read₂,lift⟩ := vp_menu_second_shift Z hw fs empty aη iη sf₁ first second read₁
  obtain ⟨H,hs⟩ := ZF.fseq_space_exists_l J Z hw δ
  obtain ⟨τ,tf,read⟩ := vp_menu_clamp_strategy Z fs hs sub sf₂ zd
  have canonical : VpMenuLocalStrategy Z w δ o i σ₁ z H τ := by
    refine ⟨hs,tf,fun s v=>(read s v).trans (and_congr_right fun sh=>?_ )⟩
    have sf' : M.mem s F := by
      obtain ⟨n,nw,sc⟩ := (hs s).mp sh
      exact (fs s).mpr ⟨n,nw,vp_menu_widen Z sc sub⟩
    constructor
    · rintro ⟨u,su,h⟩
      obtain ⟨_,t,ct,tu⟩ := (read₂ s u).mp su
      exact ⟨t,u,ct,tu,h⟩
    · rintro ⟨t,u,ct,tu,h⟩
      exact ⟨u,(read₂ s u).mpr ⟨sf',t,ct,tu⟩,h⟩
  refine ⟨H,τ,canonical,fun f ff follow=>?_⟩
  have wide := fn0_of_function_l K (vp_menu_widen Z (fn0_function_l K ff) sub)
  rcases vp_menu_clamp_battle Z hw fs sub sf₂ ff follow read with fol|⟨g,gf,gfol,bad⟩
  · obtain ⟨q,g,qf,gf,cq,cg,gfol⟩ := lift f wide fol
    have h := win g gf gfol
    have agree := law.good f q g ff qf gf cq cg
    cases b
    · exact fun good=>h (agree.mpr good)
    · exact agree.mp h
  · obtain ⟨q,g',qf,g'f,cq,cg,g'fol⟩ := lift g gf gfol
    have bad' := law.bad b g q g' gf qf g'f cq cg bad
    have h := win g' g'f g'fol
    cases b
    · exact (h bad').elim
    · exact (bad' h).elim

#print axioms vp_menu_local_strategy_unique
#print axioms vp_menu_local_win
end UltimateL.RouteCol

