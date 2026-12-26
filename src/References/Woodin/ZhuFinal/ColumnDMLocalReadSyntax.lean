import PrincipalActualADPlus
import UBMaximalTraceReflection
namespace UltimateL.RouteDM
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.UBScaleSource
open UltimateL.RouteOrdGame UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 3000000

noncomputable def dmReader (b:Bool):Formula 1 2:=
  if b then packedRootRead_m (.bound 0) (.bound 1) else packedRankRead_m (.bound 0) (.bound 1)

theorem dm_reader_closed (b:Bool):(dmReader b).FreeClosed:=by
  cases b
  · exact packedRankRead_m_freeClosed _ _ rfl rfl
  · exact packedRootRead_m_freeClosed _ _ rfl rfl

noncomputable def dmLocalRead_m (b:Bool) {d} (c x:Term d):Formula 1 d:=
  .existsE (.conj (vpSeedSyntax_m c.weaken x.weaken .newest)
    (la_rel_m (dmReader b) .newest (fun i=>[c.weaken,x.weaken].get i)))

@[simp] theorem dmLocalRead_m_freeClosed (b:Bool) {d} (c x:Term d)
    (cc:c.freeSupport=[]) (xc:x.freeSupport=[]):(dmLocalRead_m b c x).FreeClosed:=by
  refine ⟨vpSeedSyntax_m_freeClosed _ _ _ (by simpa using cc) (by simpa using xc) rfl,
    la_rel_closed_l _ (dm_reader_closed b) _ _ rfl ?_⟩
  intro i
  exact Fin.cases (by simpa using cc) (Fin.cases (by simpa using xc) (fun i=>i.elim0)) i

/-- The two given infinity-Borel readers are interpreted inside the
actual relative model, not read by syntax in the full ambient universe. -/
theorem dmLocalRead_sat_l (b:Bool) {d} (ρ:Env M d) (c x:Term d):
    Formula.satisfies ρ (dmLocalRead_m b c x)↔
      ∃U,∃seed:Seed (M:=M) (c.eval ρ) (x.eval ρ) U,
        if b then LocalRootRead Z seed else LocalRankRead Z seed:=by
  change (∃ U,Formula.satisfies (ρ.push U) (vpSeedSyntax_m c.weaken x.weaken .newest)∧
      Formula.satisfies (ρ.push U) (la_rel_m (dmReader b) .newest (fun i=>[c.weaken,x.weaken].get i)))↔_
  have se U:Formula.satisfies (ρ.push U) (vpSeedSyntax_m c.weaken x.weaken .newest)↔
      Seed (M:=M) (c.eval ρ) (x.eval ρ) U:=by
    rw [vpSeedSyntax_sat_l Z,Definitional.Term.eval_weaken,Definitional.Term.eval_weaken]
    rfl
  have re U (h:Seed (M:=M) (c.eval ρ) (x.eval ρ) U):
      Formula.satisfies (ρ.push U) (la_rel_m (dmReader b) .newest (fun i=>[c.weaken,x.weaken].get i))↔
      if b then LocalRootRead Z h else LocalRankRead Z h:=by
    let L:=relativeModel Z U
    let η:Env L 2:=⟨Fin.cases ⟨c.eval ρ,h.contains_left Z⟩ (fun _=>⟨x.eval ρ,h.contains_right Z⟩),
      fun _=>⟨U,la_seed_l U (ZF.models_kpi_l Z)⟩⟩
    have tr:=la_rel_sat_l (ZF.models_kpi_l Z) U h.transitive (dmReader b) (dm_reader_closed b) η (ρ.push U)
      .newest (fun i=>[c.weaken,x.weaken].get i) rfl (by
        intro i; exact Fin.cases (by change c.weaken.eval (ρ.push U)=c.eval ρ; exact Definitional.Term.eval_weaken ρ U c)
          (Fin.cases (by change x.weaken.eval (ρ.push U)=x.eval ρ; exact Definitional.Term.eval_weaken ρ U x) (fun i=>i.elim0)) i)
    refine tr.trans ?_
    cases b
    · change Formula.satisfies η (packedRankRead_m (.bound 0) (.bound 1))↔LocalRankRead Z h
      exact packedRankRead_sat_l (la_model_zf_l U Z h.transitive) η (.bound 0) (.bound 1)
    · change Formula.satisfies η (packedRootRead_m (.bound 0) (.bound 1))↔LocalRootRead Z h
      exact packedRootRead_sat_l (la_model_zf_l U Z h.transitive) η (.bound 0) (.bound 1)
  constructor
  · rintro ⟨U,s,r⟩
    exact ⟨U,(se U).mp s,(re U ((se U).mp s)).mp r⟩
  · rintro ⟨U,s,r⟩
    exact ⟨U,(se U).mpr s,(re U s).mpr r⟩

#print axioms dmLocalRead_sat_l
end UltimateL.RouteDM
