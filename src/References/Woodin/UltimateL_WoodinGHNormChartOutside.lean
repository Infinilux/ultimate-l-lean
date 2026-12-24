import UltimateL_WoodinGHNormSelectedPassing
import UltimateL_WoodinGHNormSuccessorSeparation

/-! The selected oracle cannot itself be a set of its selected stage.
The marked chart names that entire stage, so internal bounded separation
from the oracle would give a literal diagonal real set. In particular
the selected main Wadge degree is strictly above the original minimal
passing degree. No internal collapse or real enumeration is presumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead
set_option maxHeartbeats 2300000

set_predicate GhNormChartEdgeRead / ghNormChartEdgeRead_m (w R f g H a b) in M :=
  ⟪∃ c∈R, ∃ d∈H, GhCodePair(w,f,g,a,b,c) ∧ GhCodePair(w,f,g,c,f,d)⟫

set_predicate GhNormChartDiagonal / ghNormChartDiagonal_m (w R f g H s r) in M :=
  ⟪GhNormChartEdgeRead(w,R,f,g,H,r,s) ∧
    ∃ a∈R, GhCodePair(w,f,g,r,f,a) ∧ ¬ GhNormChartEdgeRead(w,R,f,g,H,a,r)⟫

private theorem chart_pair_delta {n} (w f g a b c : Term n) :
    (ghCodePair_m w f g a b c).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))

private theorem chart_edge_delta {n} (w R f g H a b : Term n) :
    (ghNormChartEdgeRead_m w R f g H a b).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (chart_pair_delta ..) (chart_pair_delta ..)))

private theorem chart_diagonal_delta {n} (w R f g H s r : Term n) :
    (ghNormChartDiagonal_m w R f g H s r).IsDelta0 :=
  .conj (chart_edge_delta ..) (.existsMem _ (.conj (chart_pair_delta ..) (.neg (chart_edge_delta ..))))

include Z in
theorem gh_norm_raw_chart_outside_stage {w R f g H T L G U t V : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (tv : M.TransitiveSet V) (step : Jh_step_d V U)
    (ru : M.mem R U) (ut : M.mem U T)
    (base : GhNormChartBase (M:=M) w R f g T L G)
    (tags : GhNormChartTags (M:=M) w R f g H L G U t) : ¬ M.mem H U := by
  intro hu
  have rud := (jh_step_spec_l P₀ step).1
  have trU := jh_step_transitive_l P₀ tv step
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  obtain ⟨lr,trT,Q,wc,rd,edge,anchor⟩ := base
  obtain ⟨_,_,_,_,_,_,_,_,_,lane,_⟩ := tags
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  have fr a (af : Fn0_d w w a) := (real.2 a).mpr (fn0_function_l K af)
  have fU := trU R ru f (fr f idx.fst)
  have gU := trU R ru g (fr g idx.snd)
  obtain ⟨s,sr,sU⟩ := wc.onto U ut
  have su := trU R ru s sr
  have read a b (ar : M.mem a R) (br : M.mem b R) A B
      (aA : Rd_entry_d a A G) (bB : Rd_entry_d b B G) :
      GhNormChartEdgeRead (M:=M) w R f g H a b ↔ M.mem A B := by
    rw [← edge a b A B aA bB,rd]
    constructor
    · rintro ⟨c,cr,d,dh,cp,dp⟩
      exact ⟨ar,br,c,cp,(lane c cr).mpr ⟨d,dh,dp⟩⟩
    · rintro ⟨_,_,c,cp,cl⟩
      have cr := lr c cl
      obtain ⟨d,dh,dp⟩ := (lane c cr).mp cl
      exact ⟨c,cr,d,dh,cp,dp⟩
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ ghNormChartDiagonal_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ chart_diagonal_delta .. }
  let ρ : Env M 6 := ⟨fun i => [w,R,f,g,H,s].get i,fun _ => R⟩
  obtain ⟨D,du,law⟩ := gh_norm_successor_separation Z tv step ru φ ρ
    (Fin.cases wu (Fin.cases ru (Fin.cases fU (Fin.cases gU (Fin.cases hu (Fin.cases su (fun i => i.elim0)))))))
  have hit r : M.mem r D ↔ M.mem r R ∧ GhNormChartDiagonal (M:=M) w R f g H s r := by
    rw [law]
    simp only [φ,schema_read,ghNormChartDiagonal_sat_l Z.1]
    rfl
  obtain ⟨r,rr,rD⟩ := wc.onto D (trT U ut D du)
  obtain ⟨a,ap⟩ := gh_codePair_exists Z real.1 idx (rf r rr) idx.fst
  have ar := fr a ap.1
  have aR := anchor r rr a ap
  have rs := (read r s rr sr D U rD sU).mpr du
  have d : M.mem r D ↔ ¬ M.mem r D := by
    constructor
    · intro rd'
      obtain ⟨_,_,a',ar',ap',notEdge⟩ := (hit r).mp rd'
      have a'R := anchor r rr a' ap'
      exact fun rd'' => notEdge ((read a' r ar' rr r D a'R rD).mpr rd'')
    · intro no
      exact (hit r).mpr ⟨rr,rs,a,ar,ap,fun q=>no ((read a r ar rr r D aR rD).mp q)⟩
  exact (fun n => n ((d.mpr n))) (fun rd' => (d.mp rd') rd')

theorem gh_norm_selected_main_strictly_above_old {b : Basis M} {R x f g H B P S β U t E A S₀ U₀ β₀ ζ : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t)
    (old : GhSlidingMinimum Z b.w R b.T x f g E A S₀ U₀ β₀ ζ) :
    ¬ M.mem H U ∧ ¬ GhSignedReducible Z R b.T H E := by
  obtain ⟨α,oa,succ⟩ := gh_norm_selected_stage_successor Z bs dc idx xr sel
  obtain ⟨V,v⟩ := ja_value_exists_l S P₀ α
  have lev := sel.genuine.level
  have step := ja_successor_l S P₀ oa succ v lev.2
  have tv := ja_transitive_l S P₀ sel.genuine.seed.transitive v
  obtain ⟨tr,rud,ru,D,du,dr,pass⟩ := gh_norm_selected_passing_in_stage Z bs dc idx xr sel
  obtain ⟨T,L,G,_,_,_,fr,base,tags,_,_,_,_,_,_⟩ := gh_norm_selected_actual_chart Z sel
  have tagsCopy := tags
  obtain ⟨na,nar,nb,nbr,m,mr,mp,at',bd,l,k⟩ := tagsCopy
  have baseCopy := base
  obtain ⟨lr,trT,Q,wc,rd,edge,anchor⟩ := baseCopy
  have uT := (wc.function.bound_l bd).2
  have no := gh_norm_raw_chart_outside_stage Z bs.reals idx tv step ru uT base tags
  have eu := (gh_norm_selected_extends_old_reals Z bs dc idx xr sel old).1.1
  refine ⟨no,fun red=>no ?_⟩
  exact gh_norm_rud_signed_downward Z bs.reals idx bs.finite tr rud ru eu fr.1 old.1 red

#print axioms gh_norm_raw_chart_outside_stage
#print axioms gh_norm_selected_main_strictly_above_old
end UltimateL.Intro.RankMarker
