import UBEffectiveQLiteralAssemble
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

/-- Only the extra finite fixed-frame assertions not already
read by the GTG trace law. These are evaluated in the actual
source and carried as a finite native query. -/
set_predicate EffQFrameLaw / effQFrameLaw_m (w z H h F idx NP o) in M using J,Z.1,K :=
  ⟪(∀a,¬a∈z) ∧ o∈w ∧ F∈H ∧ NP∈H ∧ idx∈H ∧
    Descriptive.npair_sat_l(w,NP) ∧ fseq_space_sat_l(w,w,F) ∧ EffQLowBase(z,H,h)⟫

noncomputable def effQFrameFormula:Formula 1 8:=
  effQFrameLaw_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7)

theorem effQFrameFormula_closed:effQFrameFormula.FreeClosed:=by
  apply effQFrameLaw_m_freeClosed <;> rfl

include Z in
theorem eff_Q_frame_formula_read (ρ:Env M 8):
    Formula.satisfies ρ effQFrameFormula↔EffQFrameLaw Z
      (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3)
      (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) (ρ.bound 7):=
  effQFrameLaw_sat_l Z Z ρ ..

include Z in
theorem eff_Q_frame_law_source
    {w R z H h F idx L A NP D b C U P O Q V k o:M.Domain}
    (src:EffCommonAnalyticSource Z w R z H h F idx L A NP D b C U P O Q V k)
    (ow:M.mem o w):EffQFrameLaw Z w z H h F idx NP o:=
  ⟨src.ze,ow,src.base.fh,src.nh,src.base.eh,src.np,src.base.space,
    eff_Q_low_base_source Z src src.zw⟩

include Z in
theorem eff_Q_literal_source_of_frame
    {w R z H h F idx NP o Q V τ p:M.Domain}
    (hw:M.IsOmega w)
    (typed:∀r,M.mem r R→M.IsSetFunctionFromTo J r w w)(ne:∃r,M.mem r R)
    (frame:EffQFrameLaw Z w z H h F idx NP o)
    (join:∀a b,M.mem a R→M.mem b R→∃u,M.mem u R∧RelLe z a u∧RelLe z b u)
    (closure:∀u U a,M.mem u R→Seed (M:=M) z u U→La_d U a→Fn0_d w w a→M.mem a R)
    (tests:EffQDenseTests Z w R H F NP Q V)
    (tr:ZhuGTGTraceLaw Z w H h R F NP idx o Q V τ p):
    EffLiteralQSource Z w R z H h F idx NP o Q V τ:=by
  obtain ⟨ze,ow,fh,nh,ih,np,space,base⟩:=frame
  exact eff_Q_literal_source_of_trace Z hw ze ow typed ne fh nh ih np space base join closure tests tr

#print axioms effQFrameFormula_closed
#print axioms eff_Q_frame_formula_read
#print axioms eff_Q_frame_law_source
#print axioms eff_Q_literal_source_of_frame
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
