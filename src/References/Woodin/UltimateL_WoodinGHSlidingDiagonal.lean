import UltimateL_WoodinGHSlidingListing
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}
variable {I α ζ V θ ν ξ τ δ : M.Domain}


set_predicate GhChartNegative / ghChartNegative_m (w R F U V E d f g P G z) in M :=
  ⟪∃ a ∈ R, ∃ k ∈ R, ∃ B ∈ P, ∃ Y ∈ P,
    GhCodePair(w,f,g,a,k,z) ∧ rd_entry0_sat_l(a,B,G) ∧ GhChartReads(w,R,F,U,V,E,d,Y,B,k) ∧ ¬ z ∈ Y⟫

theorem gh_chart_negative_delta {n} (w R F U V E d f g P G z : Term n) :
    (ghChartNegative_m w R F U V E d f g P G z).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (gh_ordinal_pair_delta ..) <| .conj (rd_entry0_delta_l ..) <|
      .conj (gh_chart_reads_delta ..) (.neg (.mem _ _))

include Z in
set_option maxHeartbeats 2100000 in
/-- A real-indexed cofinal Wadge list in U would diagonalize against its
own real part. Only the real code of a single continuous map is required. -/
theorem gh_sliding_diagonal
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (seed : Seed (M:=M) A R S)
    (lev : Ja_d S β U) (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (pu : M.mem P U) (power : GhSlidingPower (M:=M) R U P)
    (gu : M.mem G U) (list : GhSlideListing (M:=M) w R P G) : False := by
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have rud := plain_jensen_limit_rud Z lim lev
  have rs : M.mem R S := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))
  have ru := tu S su R rs
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  obtain ⟨v,basis,carried⟩ := gh_basis_of_native Z real tu su rs wu ready.2.2
  have eq : v.w = w := basis.reals.1.eq_l Z.1 real.1
  subst w
  have fu := tu R ru f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gv := tu R ru g ((real.2 g).mpr (fn0_function_l K idx.snd))
  let φ : Delta0UnarySchema 11 := {
    code := closedₛ ghChartNegative_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) .newest
    delta0 := deltaₛ gh_chart_negative_delta .. }
  let ρ : Env M 11 := ⟨fun i => [v.w,R,v.T,v.U,v.V,v.E,v.d,f,g,P,G].get i,fun _ => R⟩
  obtain ⟨_,ti,ui,vi,ei,di⟩ := carried
  have vals : ∀ i, M.mem (ρ.bound i) U := Fin.cases wu (Fin.cases ru (Fin.cases ti
    (Fin.cases ui (Fin.cases vi (Fin.cases ei (Fin.cases di (Fin.cases fu
      (Fin.cases gv (Fin.cases pu (Fin.cases gu (fun i => i.elim0)))))))))))
  obtain ⟨D,du,filter⟩ := plain_jensen_limit_separation Z lim tr lev ru φ ρ vals
  have law z : M.mem z D ↔ M.mem z R ∧ GhChartNegative v.w R v.T v.U v.V v.E v.d f g P G z := by
    rw [filter]
    simp only [φ,schema_read,ghChartNegative_sat_l Z.1]
    rfl
  have dr : M.MemberSubset D R := fun z zd => ((law z).mp zd).1
  have dp := (power D).mpr ⟨du,dr⟩
  obtain ⟨a,ar,B,bp,ab,red⟩ := list.2 D dp
  obtain ⟨k,kr,code⟩ := (gh_chart_iff Z basis).mpr red
  have raw y (yr : M.mem y R) := fn0_of_function_l K ((real.2 y).mp yr)
  obtain ⟨z,pack⟩ := gh_codePair_exists Z real.1 idx (raw a ar) (raw k kr)
  have zr := (real.2 z).mpr (fn0_function_l K pack.1)
  apply iff_not_self (a := M.mem z D)
  constructor
  · intro zd
    obtain ⟨_,u,ur,l,lr,C,cp,Y,yp,pack',uc,code',ny⟩ := (law z).mp zd
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (raw _ ar) (raw _ kr) (raw _ ur) (raw _ lr) pack pack'
    obtain rfl := list.1 a B C ar bp cp ab uc
    obtain rfl := gh_chart_reads_unique Z dr ((power Y).mp yp).2 code code'
    exact ny
  exact fun nd => (law z).mpr ⟨zr,a,ar,k,kr,B,bp,D,dp,pack,ab,code,nd⟩

#print axioms gh_sliding_diagonal
end UltimateL.Intro.RankMarker
