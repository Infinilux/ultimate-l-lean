import UBOrdHomPolicy
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.RankMarker UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w γ p q F V L O T e o S E B A Q H r σ d : M.Domain}

set_predicate HomDigit / homDigit_m (w γ F V e o σ x c) in M using Z, J, Z.1 :=
  ⟪c ∈ γ ∧ ∃ s ∈ F, ∃ b ∈ V, HomState(e,s,b,x) ∧
    ∃ y, rd_entry0_sat_l(x,y,σ) ∧ ∃ t ∈ F,
      fseq_end_sat_l(w,t,s,c) ∧ HomState(o,t,b,y)⟫

set_predicate HomDigitChoice / homDigitChoice_m (w γ F V e o σ d x c) in M using Z :=
  ⟪HomDigit(w,γ,F,V,e,o,σ,x,c) ∨
    (GhEqual(c,d) ∧ ¬ ∃ j ∈ γ, HomDigit(w,γ,F,V,e,o,σ,x,j))⟫

include Z in
theorem hom_digit_unique (fn : Fn0_d S S σ) {x c c' : M.Domain}
    (a : HomDigit Z w γ F V e o σ x c) (b : HomDigit Z w γ F V e o σ x c') : c=c' := by
  obtain ⟨_,s,_,u,_,sx,y,xy,t,_,ts,ty⟩ := a
  obtain ⟨_,s',_,u',_,sx',y',xy',t',_,ts',ty'⟩ := b
  obtain ⟨_,rfl,rfl⟩ := hom_state_inj Z sx sx'
  obtain rfl := (fn0_function_l K fn).1.2 x y y' xy xy'
  obtain ⟨_,rfl,_⟩ := hom_state_inj Z ty ty'
  exact (fseq_end_unique_l J Z.1 ts ts').2

include Z in
theorem hom_digit_table (fn : Fn0_d S S σ) (dg : M.mem d γ) :
    ∃ τ,Fn0_d S γ τ ∧ ∀ x c,Rd_entry_d x c τ → HomDigitChoice Z w γ F V e o σ d x c := by
  classical
  obtainₛ (point) τ,tf,law := ⟪x ∈ S ↦ c ∈ γ | c ∈ γ ∧ HomDigitChoice(w,γ,F,V,e,o,σ,d,x,c)⟫ using J
  case total =>
    intro x xs
    by_cases hit : ∃ c, M.mem c γ ∧ HomDigit Z w γ F V e o σ x c
    · obtain ⟨c,cg,h⟩ := hit
      exact ⟨c,cg,.inl h⟩
    · exact ⟨d,dg,.inr ⟨rfl,hit⟩⟩
  case unique =>
    intro x _ c c' ⟨cg,a⟩ ⟨c'g,b⟩
    rcases a with ha|ha <;> rcases b with hb|hb
    · exact hom_digit_unique Z fn ha hb
    · exact (hb.2 ⟨c,cg,ha⟩).elim
    · exact (ha.2 ⟨c',c'g,hb⟩).elim
    · exact ha.1.trans hb.1.symm
  exact ⟨τ,fn0_of_function_l K tf,fun x c xc=>((law x c).mp xc).2.2⟩

include Z in
theorem chosen_digit_edge (arena : HomArena Z w γ p q F V L O T e o S E B A)
    (fn : Fn0_d S S σ) {τ x y s b c t z : M.Domain}
    (read : ∀ x c,Rd_entry_d x c τ → HomDigitChoice Z w γ F V e o σ d x c)
    (sf : M.mem s F) (bv : M.mem b V) (sx : HomState (M:=M) e s b x)
    (xy : Rd_entry_d x y σ) (edge : Rd_entry_d x y E)
    (xc : Rd_entry_d x c τ) (ts : Fseq_end_d J w t s c) (tz : HomState (M:=M) o t b z) : y=z := by
  obtain ⟨t',tf',a,ag,end',ty⟩ := (hom_complete_edges Z arena sf bv sx).mp edge
  have digit : HomDigit Z w γ F V e o σ x a := ⟨ag,s,sf,b,bv,sx,y,xy,t',tf',end',ty⟩
  have eq : c=a := by
    rcases read x c xc with h|h
    · exact hom_digit_unique Z fn h digit
    · exact (h.2 ⟨a,ag,digit⟩).elim
  obtain rfl := eq
  obtain rfl := fseq_end_rebuild_l J Z.1 end' ts
  exact hom_state_unique Z ty tz

/-- For a fixed original history the entire real witness digit-response
is an actual function on its finite-word carrier. -/
set_predicate HomReplyValue / homReplyValue_m (e s τ b c) in M :=
  ⟪∃ x, HomState(e,s,b,x) ∧ rd_entry0_sat_l(x,c,τ)⟫

include Z in
theorem hom_reply_value {X τ s : M.Domain}
    (arena : HomArena Z w γ p q F V L O T e o S E B A)
    (fn : Fn0_d S γ τ) (sf : M.mem s F) (sub : M.MemberSubset X V) :
    ∃ f,Fn0_d X γ f ∧ ∀ b c,Rd_entry_d b c f ↔ M.mem b X ∧ HomReplyValue (M:=M) e s τ b c := by
  obtainₛ (point) f,ff,law := ⟪b ∈ X ↦ c ∈ γ | HomReplyValue(e,s,τ,b,c)⟫ using J
  case value =>
    intro b bx
    obtain ⟨x,sx⟩ := hom_state_exists Z e s b
    have xs := (arena.carrier x).mpr ⟨s,sf,b,sub b bx,.inl sx⟩
    obtain ⟨c,cg,xc⟩ := fn.2.1 x xs
    refine ⟨c,cg,⟨x,sx,xc⟩,?_⟩
    rintro c' ⟨y,sy,yc'⟩
    obtain rfl := hom_state_unique Z sx sy
    exact (fn0_function_l K fn).1.2 x c c' xc yc'
  exact ⟨f,fn0_of_function_l K ff,law⟩

#print axioms hom_digit_table
#print axioms chosen_digit_edge
#print axioms hom_reply_value
end UltimateL.HODSeat.UBScaleSource
