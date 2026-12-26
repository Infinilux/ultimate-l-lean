import ColumnLCFDLocalImage

namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate ZeroOpponent / zeroOpponent_m (w T τ) in M using Z,I,Z.1 :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(τ,T,w) ∧
    ∀h a,rd_entry0_sat_l(h,a,τ)→∀i,i∉a⟫

set_predicate CanonSelector / canonSelector_m (w R T F G) in M using Z,Z.1,I :=
  ⟪∃τ L H,ZeroOpponent(w,T,τ)∧GhDigits(w,L,H)∧SelectorGraph(w,R,F,τ,L,G)⟫

include Z in
theorem zero_opponent_exists {w T : M.Domain} (hw : M.IsOmega w) :
    ∃τ,ZeroOpponent Z w T τ := by
  obtain ⟨z,ze,zw⟩ := hw.1.1
  obtain ⟨τ,tf,tr⟩ := ZF.exists_constantFunction Z I (source:=T) zw
  refine ⟨τ,tf,?_⟩
  intro h a e
  exact ((tr h a).mp e).2.symm ▸ ze

include Z in
theorem zero_opponent_unique {w T τ τ' : M.Domain}
    (a : ZeroOpponent Z w T τ) (b : ZeroOpponent Z w T τ') : τ=τ' := by
  apply (fn0_of_function_l K a.1).ext_l Z.1 (fn0_of_function_l K b.1)
  intro h ht
  obtain ⟨x,_,hx⟩ := a.1.2.2 h ht
  obtain ⟨y,_,hy⟩ := b.1.2.2 h ht
  have eq := Z.1.eq_of_same_members x y (fun i=>iff_of_false (a.2 h x hx i) (b.2 h y hy i))
  exact ⟨x,hx,eq.symm ▸ hy⟩

include Z in
theorem canon_selector_unique {w R T F G G' : M.Domain}
    (hw : M.IsOmega w) (a : CanonSelector Z w R T F G)
    (b : CanonSelector Z w R T F G') : G=G' := by
  obtain ⟨τ,L,H,t,d,g⟩ := a
  obtain ⟨τ',L',H',t',d',g'⟩ := b
  obtain rfl := zero_opponent_unique Z t t'
  obtain ⟨rfl,_⟩ := gh_digits_eq Z hw d d'
  exact selector_graph_unique Z g g'

include Z in
theorem canon_selector_exists {w R T Q A F V : M.Domain}
    (real : Baire_d I w R) (space : Fseq_space_d I w w T)
    (ff : M.IsSetFunctionFromTo I F R V)
    (wins : ∀ y σ,Rd_entry_d y σ F→Gm_win_d I true w R T A σ)
    (a : EvenTarget Z w R Q A) :
    ∃G,M.IsSetFunctionFromTo I G R Q ∧ CanonSelector Z w R T F G := by
  obtain ⟨τ,t⟩ := zero_opponent_exists Z (T:=T) real.1
  obtain ⟨L,H,clock⟩ := gh_clock_exists Z real.1
  obtain ⟨G,gf,gr⟩ := selector_graph_exists Z real space clock t.1 ff wins a
  exact ⟨G,gf,τ,L,H,t,⟨clock.turns.left.1,clock.turns.right.1,clock.left_read,clock.right_read⟩,gr⟩

#print axioms zero_opponent_exists
#print axioms canon_selector_unique
#print axioms canon_selector_exists
end UltimateL.RouteCol.LCFD
