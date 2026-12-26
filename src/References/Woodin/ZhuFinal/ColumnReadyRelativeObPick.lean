import ColumnReadyRelativeObCell
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1600000

set_predicate VpCellCandidateAt / vp_cell_candidate_at_m (V P C D y b q) in M :=
  ⟪∃a∈D,rd_entry0_sat_l(y,a,C)∧VpRelObCell(V,P,y,a,b,q)⟫
theorem vp_cell_candidate_at_delta {n} (V P C D y b q : Term n) :
    (vp_cell_candidate_at_m V P C D y b q).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (vp_rel_ob_cell_delta ..))

set_predicate VpCellCandidateHeight / vp_cell_candidate_height_m (V P C D y b) in M :=
  ⟪∃q∈V,VpCellCandidateAt(V,P,C,D,y,b,q)⟫
theorem vp_cell_candidate_height_delta {n} (V P C D y b : Term n) :
    (vp_cell_candidate_height_m V P C D y b).IsDelta0 :=
  .existsMem _ (vp_cell_candidate_at_delta ..)

set_predicate VpChosenRelOb / vp_chosen_rel_ob_m (V P C D y a) in M :=
  ⟪a∈D∧rd_entry0_sat_l(y,a,C)∧∃b∈V,∃q∈V,VpRelObCell(V,P,y,a,b,q)∧
    (∀t∈b,¬VpCellCandidateHeight(V,P,C,D,y,t))∧
    (∀t∈q,¬VpCellCandidateAt(V,P,C,D,y,b,t))⟫
theorem vp_chosen_rel_ob_delta {n} (V P C D y a : Term n) :
    (vp_chosen_rel_ob_m V P C D y a).IsDelta0 :=
  .conj (.mem ..) (.conj (rd_entry0_delta_l ..) (.existsMem _ (.existsMem _
    (.conj (vp_rel_ob_cell_delta ..) (.conj (.forallMem _ (.neg (vp_cell_candidate_height_delta ..)))
      (.forallMem _ (.neg (vp_cell_candidate_at_delta ..))))))))

include Z in
theorem vp_chosen_rel_exists {V P C D y : M.Domain}
    (yes : ∃a b q,M.mem a D∧Rd_entry_d y a C∧VpRelObCell V P y a b q) :
    ∃a,VpChosenRelOb V P C D y a := by
  obtain ⟨a,b,q,ad,ya,h⟩ := yes
  obtain ⟨bv,qv,bo,qo⟩ := vp_rel_ob_cell_ord Z h
  let φ : UnarySchema 5 := ⟨closedₛ vp_cell_candidate_height_m
    (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest⟩
  let ρ : Env M 5 := ⟨fun i=>[V,P,C,D,y].get i,fun _=>P⟩
  have read b : φ.denote ρ b↔VpCellCandidateHeight V P C D y b := by
    simp only [φ,schema_eval,vp_cell_candidate_height_sat_l Z.1 Z]
    rfl
  obtain ⟨b',ob,hit,minb⟩ := ZF.ordinal_min_l Z φ ρ bo ((read b).mpr ⟨q,qv,a,ad,ya,h⟩)
  obtain ⟨q',_,a',ad',ya',h'⟩ := (read b').mp hit
  obtain ⟨bv',qv',_,qo'⟩ := vp_rel_ob_cell_ord Z h'
  let ψ : UnarySchema 6 := ⟨closedₛ vp_cell_candidate_at_m
    (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest⟩
  let σ : Env M 6 := ⟨fun i=>[V,P,C,D,y,b'].get i,fun _=>P⟩
  have readq q : ψ.denote σ q↔VpCellCandidateAt V P C D y b' q := by
    simp only [ψ,schema_eval,vp_cell_candidate_at_sat_l Z.1 Z]
    rfl
  obtain ⟨q'',_,hitq,minq⟩ := ZF.ordinal_min_l Z ψ σ qo' ((readq q').mpr ⟨a',ad',ya',h'⟩)
  obtain ⟨v,vd,yv,cell⟩ := (readq q'').mp hitq
  obtain ⟨bv'',qv'',_,_⟩ := vp_rel_ob_cell_ord Z cell
  exact ⟨v,vd,yv,b',bv'',q'',qv'',cell,
    fun t tb h=>minb t tb ((read t).mpr h),
    fun t tq h=>minq t tq ((readq t).mpr h)⟩

theorem vp_chosen_rel_unique {V P C D y a a' w κ l : M.Domain}
    (hw : M.IsOmega w) (kc : M.IsInfiniteCardinal I w κ)
    (lc : M.IsCardinal I l) (kl : M.mem κ l)
    (vt : M.TransitiveSet V)
    (envelope : ∀B,M.TransitiveSet B→M.CardinalLessOrEqual I B l→M.mem B V)
    (ps : M.MemberSubset P κ) (yf : Fn0_d w w y)
    (h : VpChosenRelOb V P C D y a) (h' : VpChosenRelOb V P C D y a') : a=a' := by
  obtain ⟨ad,ya,b,bv,q,qv,cell,minb,minq⟩ := h
  obtain ⟨ad',ya',b',bv',q',qv',cell',minb',minq'⟩ := h'
  obtain ⟨_,_,bo,qo⟩ := vp_rel_ob_cell_ord Z cell
  obtain ⟨_,_,bo',qo'⟩ := vp_rel_ob_cell_ord Z cell'
  have eqb : b=b' := by
    rcases KP.ordinal_trichotomy_l K bo bo' with eq|lt|gt
    · exact eq
    · exact (minb' b lt ⟨q,qv,a,ad,ya,cell⟩).elim
    · exact (minb b' gt ⟨q',qv',a',ad',ya',cell'⟩).elim
  subst b'
  have eqq : q=q' := by
    rcases KP.ordinal_trichotomy_l K qo qo' with eq|lt|gt
    · exact eq
    · exact (minq' q lt ⟨a,ad,ya,cell⟩).elim
    · exact (minq q' gt ⟨a',ad',ya',cell'⟩).elim
  subst q'
  exact vp_rel_ob_cell_unique Z hw kc lc kl vt envelope ps yf cell cell'

#print axioms vp_chosen_rel_exists
#print axioms vp_chosen_rel_unique
end UltimateL.RouteCol

