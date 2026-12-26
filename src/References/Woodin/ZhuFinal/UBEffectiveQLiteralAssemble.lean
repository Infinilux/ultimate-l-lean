import UBEffectiveQLowBase
import ColumnZhuGTGTraceLaw
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

include Z in
/-- Direct use of the true GTG trace deck with literal old Rstar
closure and joins, and the actual fixed density tests. The source
does not require AD or an all-ordinal map in the evaluated model. -/
theorem eff_Q_literal_source_of_trace
    {w R z H h F idx NP o Q V τ p:M.Domain}
    (hw:M.IsOmega w)(ze:∀a,¬M.mem a z)(ow:M.mem o w)
    (typed:∀r,M.mem r R→M.IsSetFunctionFromTo J r w w)(ne:∃r,M.mem r R)
    (fh:M.mem F H)(nh:M.mem NP H)(ih:M.mem idx H)
    (np:Npair_d J w NP)(space:Fseq_space_d J w w F)
    (base:EffQLowBase z H h)
    (join:∀a b,M.mem a R→M.mem b R→∃u,M.mem u R∧RelLe z a u∧RelLe z b u)
    (closure:∀u U a,M.mem u R→Seed (M:=M) z u U→La_d U a→Fn0_d w w a→M.mem a R)
    (tests:EffQDenseTests Z w R H F NP Q V)
    (tr:ZhuGTGTraceLaw Z w H h R F NP idx o Q V τ p):
    EffLiteralQSource Z w R z H h F idx NP o Q V τ:=by
  obtain ⟨ht,hr,hwh,hf,ho,law,ord,bp,pp,top⟩:=tr
  exact ⟨hw,ze,ow,typed,ne,ht,hr,hwh,fh,nh,ih,hf,ho,np,space,
    fun _ _ _ seed=>eff_Q_low_from_base Z base seed,
    join,closure,tests,law.1,law.2.2.1,ord,bp,top,⟨law.2.2.2.1,law.2.2.2.2⟩⟩

#print axioms eff_Q_literal_source_of_trace
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
