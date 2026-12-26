import ColumnLCFDPlayUnique

namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate SelectorValue / selectorValue_m (w R F τ L y x) in M using Z,Z.1,I :=
  ⟪∃σ r,rd_entry0_sat_l(y,σ,F)∧ r∈R∧
    gm_follows_sat_l[true] (w,σ,r)∧ gm_follows_sat_l[false] (w,τ,r)∧Re_d(L,r,x)⟫

set_predicate SelectorGraph / selectorGraph_m (w R F τ L G) in M using Z,Z.1,I :=
  ⟪Formula.satisfies_isRelation_iff(G)∧
    ∀ y x,rd_entry0_sat_l(y,x,G) ↔ y∈R∧SelectorValue(w,R,F,τ,L,y,x)⟫

include Z in
theorem selector_graph_unique {w R F τ L G H : M.Domain}
    (a : SelectorGraph Z w R F τ L G) (b : SelectorGraph Z w R F τ L H) : G=H :=
  a.1.eq_of_pairMember_iff Z.1 b.1 fun y x=>(a.2 y x).trans (b.2 y x).symm

/-- Actual internal strategy family, not an externally selected collection of
strategies. Its graph gives a single canonical real-code function. -/
theorem selector_graph_exists {w R T Q A F V τ L H : M.Domain}
    (real : Baire_d I w R) (space : Fseq_space_d I w w T)
    (clock : GhExactClock Z w L H) (tf : M.IsSetFunctionFromTo I τ T w)
    (ff : M.IsSetFunctionFromTo I F R V)
    (wins : ∀ y σ,Rd_entry_d y σ F→Gm_win_d I true w R T A σ)
    (a : EvenTarget Z w R Q A) :
    ∃G,M.IsSetFunctionFromTo I G R Q ∧ SelectorGraph Z w R F τ L G := by
  let φ : BinarySchema 5 := ⟨closedₛ selectorValue_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨fun i=>[w,R,F,τ,L].get i,fun _=>w⟩
  have read y x : φ.denote ρ y x ↔ SelectorValue Z w R F τ L y x := by
    simp only [φ,schema_eval,selectorValue_sat_l Z]; rfl
  have uniq y (_ : M.mem y R) x x' (hx : φ.denote ρ y x) (hx' : φ.denote ρ y x') : x=x' := by
    obtain ⟨σ,r,ys,rr,left,right,code⟩ := (read ..).mp hx
    obtain ⟨σ',r',ys',rr',left',right',code'⟩ := (read ..).mp hx'
    obtain rfl := ff.1.2 y σ σ' ys ys'
    obtain rfl := game_play_unique Z real (wins y σ ys).1 tf rr rr' left right left' right'
    exact re_unique_l I Z.1 code code'
  have total y (yr : M.mem y R) : ∃x,φ.denote ρ y x := by
    obtain ⟨σ,_,ys⟩ := ff.2.2 y yr
    obtain ⟨r,rr,left,right⟩ := game_battle Z real space (wins y σ ys).1 tf
    obtain ⟨x,_,code⟩ := re_exists_l I Z clock.turns.left.1 ((real.2 r).mp rr)
    exact ⟨x,(read ..).mpr ⟨σ,r,ys,rr,left,right,code⟩⟩
  have hit y x (_ : M.mem y R) (hx : φ.denote ρ y x) : M.mem x Q := by
    obtain ⟨σ,r,ys,rr,left,_,code⟩ := (read ..).mp hx
    have rA := (wins y σ ys).2 r rr left
    obtain ⟨_,z,zq,u,_,L',H',digits,zcode,_⟩ := (a r).mp rA
    have clockDigits : GhDigits Z w L H :=
      ⟨clock.turns.left.1,clock.turns.right.1,clock.left_read,clock.right_read⟩
    obtain ⟨rfl,_⟩ := gh_digits_eq Z real.1 digits clockDigits
    exact re_unique_l I Z.1 zcode code ▸ zq
  obtain ⟨G,gf,gr⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ
    (source:=R) (target:=Q) total uniq hit
  exact ⟨G,gf,gf.1.1,fun y x=>(gr y x).trans (and_congr_right fun _=>read ..)⟩

include Z in
theorem selector_graph_od {w R F τ L G p : M.Domain}
    (wo : Ob_d p w) (ro : Ob_d p R) (fo : Ob_d p F)
    (to : Ob_d p τ) (lo : Ob_d p L) (graph : SelectorGraph Z w R F τ L G) : Ob_d p G := by
  let φ : UnarySchema 5 := ⟨closedₛ selectorGraph_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest⟩
  let ρ : Env M 5 := ⟨fun i=>[w,R,F,τ,L].get i,fun _=>p⟩
  apply ob_closed_l Z p φ ρ
    (Fin.cases wo (Fin.cases ro (Fin.cases fo (Fin.cases to (Fin.cases lo (fun i=>i.elim0))))))
  intro G'
  have read : φ.denote ρ G' ↔ SelectorGraph Z w R F τ L G' := by
    simp only [φ,schema_eval,selectorGraph_sat_l Z]; rfl
  exact read.trans ⟨fun h=>selector_graph_unique Z h graph,fun e=>e.symm ▸ graph⟩

#print axioms selector_graph_unique
#print axioms selector_graph_exists
#print axioms selector_graph_od
end UltimateL.RouteCol.LCFD
