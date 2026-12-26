import UltimateL_WoodinGHRankWords
import UltimateL_WoodinGHDefinableTable
import UltimateL_WoodinGHClubLifts

/-! # Two OD tables for all finite sections of the given positive tree -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω P Q T κ F p I C L D n s A R X f : M.Domain}
  (hw : M.IsOmega ω) (wk : M.mem ω κ) (ok : M.IsOrdinal κ)
  (index : Fseq_space_d J ω ω I) (tab : Fn0_d I C F)
  (alpha : GhAlphabet Z ω P κ F p)

set_predicate GhStage / ghStage_m (ω P Q T κ n s A R X) in M :=
  ⟪GhCarrier(ω,P,Q,T,n,s,A) ∧ GhKB(ω,A,R) ∧ GhCorrectSpace(ω,κ,A,R,X)⟫

set_predicate GhSourceOf / ghSourceOf_m (ω P Q T κ s X) in M :=
  ⟪∃ n ∈ ω, Fn0_d(n,ω,s) ∧ ∃ A R, GhStage(ω,P,Q,T,κ,n,s,A,R,X)⟫

set_predicate GhMapOf / ghMapOf_m (ω P Q T κ F p s f) in M using Z, Z.1 :=
  ⟪∃ n ∈ ω, Fn0_d(n,ω,s) ∧ ∃ A R X, GhStage(ω,P,Q,T,κ,n,s,A,R,X) ∧ GhEncoder(ω,P,κ,F,p,n,s,A,X,f)⟫

include Z hw in
theorem gh_stage (P Q T κ s : M.Domain) (nw : M.MemberSubset n ω) :
    ∃ A R X, GhStage (M := M) ω P Q T κ n s A R X := by
  obtain ⟨A,h⟩ := gh_carrier_exists Z hw nw P Q T s
  obtain ⟨R,kb⟩ := gh_kb_exists Z ω A
  obtain ⟨X,src⟩ := gh_correct_space Z ω κ A R
  exact ⟨A,R,X,h,kb,src⟩

include Z in
theorem gh_stage_unique {B S Y : M.Domain} (left : GhStage (M := M) ω P Q T κ n s A R X)
    (right : GhStage (M := M) ω P Q T κ n s B S Y) : A = B ∧ R = S ∧ X = Y := by
  obtain rfl := Z.1.eq_of_same_members A B fun u => (left.1 u).trans (right.1 u).symm
  obtain rfl := Z.1.eq_of_same_members R S fun u => (left.2.1 u).trans (right.2.1 u).symm
  exact ⟨rfl,rfl,Z.1.eq_of_same_members X Y fun u => (left.2.2 u).trans (right.2.2 u).symm⟩

include Z in
theorem gh_stage_map {Y : M.Domain} (stage : GhStage (M := M) ω P Q T κ n s A R X)
    (sf : Fn0_d n ω s) (map : GhMapOf (M := M) ω P Q T κ F p s f)
    (enc : GhEncoder (M := M) ω P κ F p n s A X Y) : f = Y := by
  obtain ⟨m,_,sm,B,S,U,h,k⟩ := map
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K sm).2.1
  obtain ⟨rfl,rfl,rfl⟩ := gh_stage_unique Z stage h
  exact Z.1.eq_of_same_members f Y fun d => (k d).trans (enc d).symm

variable (oi : Od_d I) (oP : Od_d P) (oQ : Od_d Q) (ot : Od_d T) (of' : Od_d F) (op : M.IsOrdinal p)

include hw ok index oi oP oQ ot in
theorem gh_sources :
    ∃ B L, Fn0_d I B L ∧ Od_d L ∧
      ∀ s X, Rd_entry_d s X L ↔ M.mem s I ∧ GhSourceOf (M := M) ω P Q T κ s X := by
  let φ : BinarySchema 5 := ⟨closedₛ ghSourceOf_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨fun i => [ω,P,Q,T,κ].get i,fun _ => ω⟩
  have sat s X : φ.denote ρ s X ↔ GhSourceOf ω P Q T κ s X := by
    simp only [φ,schema_read,ghSourceOf_sat_l Z.1]
    rfl
  refine gh_table Z φ hw ρ _ sat oi (Fin.cases (od_ordinal_l Z (hw.isOrdinal K))
    (Fin.cases oP (Fin.cases oQ (Fin.cases ot (Fin.cases (od_ordinal_l Z ok)
    (fun i => i.elim0)))))) ?_ ?_
  · intro s si
    obtain ⟨n,nw,sf⟩ := (index s).mp si
    obtain ⟨A,R,X,h⟩ := gh_stage Z hw P Q T κ s ((hw.isOrdinal K).transitive n nw)
    exact ⟨X,n,nw,fn0_of_function_l K sf,A,R,h⟩
  · rintro s _ X Y ⟨n,_,sf,A,R,h⟩ ⟨m,_,sm,B,S,k⟩
    obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K sm).2.1
    exact (gh_stage_unique Z h k).2.2

include hw wk ok index tab alpha oi oP oQ ot of' op in
theorem gh_maps :
    ∃ B D, Fn0_d I B D ∧ Od_d D ∧
      ∀ s f, Rd_entry_d s f D ↔ M.mem s I ∧ GhMapOf (M := M) ω P Q T κ F p s f := by
  let φ : BinarySchema 7 := ⟨closedₛ ghMapOf_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest⟩
  let ρ : Env M 7 := ⟨fun i => [ω,P,Q,T,κ,F,p].get i,fun _ => ω⟩
  have sat s f : φ.denote ρ s f ↔ GhMapOf ω P Q T κ F p s f := by
    simp only [φ,schema_read,ghMapOf_sat_l Z]
    rfl
  refine gh_table Z φ hw ρ _ sat oi (Fin.cases (od_ordinal_l Z (hw.isOrdinal K))
    (Fin.cases oP (Fin.cases oQ (Fin.cases ot (Fin.cases (od_ordinal_l Z ok)
    (Fin.cases of' (Fin.cases (od_ordinal_l Z op) (fun i => i.elim0)))))))) ?_ ?_
  · intro s si
    obtain ⟨n,nw,sf⟩ := (index s).mp si
    have ow := hw.isOrdinal K
    obtain ⟨A,R,X,h⟩ := gh_stage Z hw P Q T κ s (ow.transitive n nw)
    obtain ⟨Y,ys⟩ := ZF.exists_functionSpace Z J n p
    obtain ⟨f,_,enc⟩ := gh_encoder Z wk index tab alpha (fn0_of_function_l K sf)
      (ow.transitive n nw) (ow.mem nw) h.2.2 ((rq_words_l Z).mpr ys)
    exact ⟨f,n,nw,fn0_of_function_l K sf,A,R,X,h,enc⟩
  · rintro s _ f g m ⟨_,_,sf,_,_,_,h,enc⟩
    exact gh_stage_map Z h sf m enc

include hw wk index tab alpha in
theorem gh_table_values {Y : M.Domain} (nw : M.mem n ω) (sf : Fn0_d n ω s)
    (src : GhSourceOf (M := M) ω P Q T κ s X) (map : GhMapOf (M := M) ω P Q T κ F p s f)
    (ys : Rq_words_d n p Y) : Fn0_d X Y f := by
  obtain ⟨m,_,sm,A,R,h⟩ := src
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K sm).2.1
  have ow := hw.isOrdinal K
  obtain ⟨g,gf,enc⟩ := gh_encoder Z wk index tab alpha sf (ow.transitive n nw) (ow.mem nw) h.2.2 ys
  exact (gh_stage_map Z h sf map enc).symm ▸ gf

#print axioms gh_stage
#print axioms gh_stage_unique
#print axioms gh_stage_map
#print axioms gh_sources
#print axioms gh_maps
#print axioms gh_table_values
end UltimateL.Intro.RankMarker
