import UltimateL_WoodinGHReadyPairRank
import UltimateL_WoodinGHRealSeed

/-! A single block of the marked membership relation for two selected
rows of a moving Jensen hull. The row graphs and their value bounds
are sufficient to separate the block in the old carrier. The graph
of the entire sequence of moving hulls is not a parameter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The marked real names are literal. The other marked names have
a row number, and an unmarked name has the fixed default value. -/
set_predicate GhSlidePartial / ghSlidePartial_m (w R f g z i F a y) in M :=
  ⟪(y ∈ R ∧ GhCodePair(w,f,g,y,f,a)) ∨
    (∃ p ∈ R, GhCodePair(w,f,g,p,g,a) ∧ ∃ u ∈ R, ∃ b ∈ R,
      GhCodePair(w,f,g,u,b,p) ∧ rd_entry0_sat_l(z,i,u) ∧ rd_entry0_sat_l(b,y,F)) ∨
    (¬ (∃ r ∈ R, GhCodePair(w,f,g,r,f,a)) ∧ ¬ (∃ r ∈ R, GhCodePair(w,f,g,r,g,a)) ∧ y = f)⟫

theorem gh_sliding_partial_delta {n} (w R f g z i F a y : Term n) :
    (ghSlidePartial_m w R f g z i F a y).IsDelta0 := by
  refine .disj (.conj (.mem ..) (gh_ready_pair_delta ..)) (.disj ?_ ?_)
  · refine .existsMem _ (.conj (gh_ready_pair_delta ..) (.existsMem _ (.existsMem _ ?_)))
    exact .conj (gh_ready_pair_delta ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))
  · exact .conj (.neg (.existsMem _ (gh_ready_pair_delta ..)))
      (.conj (.neg (.existsMem _ (gh_ready_pair_delta ..))) (.atom ..))

include Z in
theorem gh_sliding_partial_iff (w R f g z i F a y : M.Domain) :
    GhSlidePartial w R f g z i F a y ↔
      (M.mem y R ∧ GhCodePair w f g y f a) ∨
      (∃ p, M.mem p R ∧ GhCodePair w f g p g a ∧
        ∃ u, M.mem u R ∧ ∃ b, M.mem b R ∧ GhCodePair w f g u b p ∧
          Rd_entry_d z i u ∧ Rd_entry_d b y F) ∨
      (¬ (∃ r, M.mem r R ∧ GhCodePair w f g r f a) ∧
        ¬ (∃ r, M.mem r R ∧ GhCodePair w f g r g a) ∧ y = f) := by
  have eq : (∀ v, M.mem v y ↔ M.mem v f) ↔ y = f :=
    ⟨Z.1.eq_of_same_members y f,fun h => h ▸ fun _ => Iff.rfl⟩
  simp only [GhSlidePartial,eq]

/-- The input graph uses the independently selected rows i and j. -/
set_predicate GhSlideEdge / ghSlideEdge_m (w R f g z i j F G H T c) in M :=
  ⟪∃ a ∈ R, ∃ b ∈ R, ∃ y ∈ H, ∃ t ∈ T, GhCodePair(w,f,g,a,b,c) ∧
    GhSlidePartial(w,R,f,g,z,i,F,a,y) ∧ GhSlidePartial(w,R,f,g,z,j,G,b,t) ∧ y ∈ t⟫

theorem gh_sliding_edge_delta {n} (w R f g z i j F G H T c : Term n) :
    (ghSlideEdge_m w R f g z i j F G H T c).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (gh_ready_pair_delta ..) (.conj (gh_sliding_partial_delta ..)
      (.conj (gh_sliding_partial_delta ..) (.mem ..)))))))

include Z in
set_option maxHeartbeats 1400000 in
theorem gh_sliding_block {w R f g S β U z i j F G H T : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β U)
    (rU : M.mem R U) (zw : M.mem z w) (iw : M.mem i w) (jw : M.mem j w)
    (fu : M.mem F U) (gu : M.mem G U) (hu : M.mem H U) (tu : M.mem T U) :
    ∃ E, M.mem E U ∧ ∀ c, M.mem c E ↔ M.mem c R ∧ GhSlideEdge w R f g z i j F G H T c := by
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) trS up.2
  have rud := plain_jensen_limit_rud Z lim up
  obtain ⟨_,_,wU,_⟩ := gh_rud_closed_real_core Z real rud rU
  have fU := tr R rU f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gU := tr R rU g ((real.2 g).mpr (fn0_function_l K idx.snd))
  let φ : Delta0UnarySchema 11 := {
    code := closedₛ ghSlideEdge_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) .newest
    delta0 := deltaₛ gh_sliding_edge_delta .. }
  let ρ : Env M 11 := ⟨fun n => [w,R,f,g,z,i,j,F,G,H,T].get n,fun _ => w⟩
  have params : ∀ n, M.mem (ρ.bound n) U :=
    Fin.cases wU (Fin.cases rU (Fin.cases fU (Fin.cases gU (Fin.cases (tr w wU z zw)
      (Fin.cases (tr w wU i iw) (Fin.cases (tr w wU j jw) (Fin.cases fu (Fin.cases gu
        (Fin.cases hu (Fin.cases tu (fun n => n.elim0)))))))))))
  obtain ⟨E,eU,read⟩ := plain_jensen_limit_separation Z lim trS up rU φ ρ params
  refine ⟨E,eU,fun c => ?_⟩
  rw [read]
  simp only [schema_read,φ,ghSlideEdge_sat_l Z.1]
  rfl

#print axioms gh_sliding_partial_iff
#print axioms gh_sliding_edge_delta
#print axioms gh_sliding_block
end UltimateL.Intro.RankMarker
