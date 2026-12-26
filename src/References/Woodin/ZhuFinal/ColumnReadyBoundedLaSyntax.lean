import ColumnReadyBoundedConstructible
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2200000

noncomputable def vp_bounded_la_m {n} (V S a : Term n) : Formula 1 n :=
  .existsMem V (.conj (Formula.isTransitive .newest)
    (.conj (.mem S.weaken .newest) (.conj (.mem a.weaken .newest)
      (lr_rel_m (ghReady_m (.newest : Term 1)) .newest (fun _ => S.weaken)))))

theorem vp_bounded_la_delta {n} (V S a : Term n) : (vp_bounded_la_m V S a).IsDelta0 :=
  .existsMem _ (.conj (.forallMem _ (.forallMem _ (.mem _ _)))
    (.conj (.mem _ _) (.conj (.mem _ _) (lr_rel_delta_l ..))))

theorem vp_bounded_la_closed {n} (V S a : Term n)
    (vc : V.freeSupport = []) (sc : S.freeSupport = []) (ac : a.freeSupport = []) :
    (vp_bounded_la_m V S a).FreeClosed := by
  have sw := (Definitional.Term.freeSupport_weaken S).trans sc
  have aw := (Definitional.Term.freeSupport_weaken a).trans ac
  have rel := lr_rel_closed_l (ghReady_m (.newest : Term 1)) (ghReady_m_freeClosed _ rfl)
    (.newest : Term (n+1)) (fun _=>S.weaken) rfl (fun _=>sw)
  have tc : (Formula.isTransitive (.newest : Term (n+1))).FreeClosed := by
    simp [Formula.isTransitive,Definitional.Formula.FreeClosed,Definitional.Term.freeSupport_weaken]
  have vw := (Definitional.Term.freeSupport_weaken V).trans vc
  exact ⟨⟨rfl,vw⟩,tc,⟨sw,rfl⟩,⟨aw,rfl⟩,rel⟩

include Z in
theorem vp_bounded_la_sat {n} (ρ : Env M n) (V S a : Term n) :
    Formula.satisfies ρ (vp_bounded_la_m V S a) ↔
      ∃B,M.mem B (V.eval ρ)∧M.TransitiveSet B∧M.mem (a.eval ρ) B∧
        ∃sb : M.mem (S.eval ρ) B,GhReadyAt (M:=M) (S.eval ρ) B sb := by
  simp only [vp_bounded_la_m,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_isTransitive_iff,Formula.satisfies_mem_iff,Definitional.Term.eval_newest,Definitional.Term.eval_weaken]
  refine exists_congr fun B=>and_congr_right fun _=>?_
  have eq (bt : M.TransitiveSet B) (sb : M.mem (S.eval ρ) B) :
      Formula.satisfies (ρ.push B) (lr_rel_m (ghReady_m (.newest : Term 1)) .newest (fun _=>S.weaken)) ↔
      GhReadyAt (M:=M) (S.eval ρ) B sb := by
    let η : Env (rt_model_l B ⟨⟨S.eval ρ,sb⟩⟩) 1 := ⟨fun _=>⟨S.eval ρ,sb⟩,fun _=>⟨S.eval ρ,sb⟩⟩
    have h := sc_relative_sat_l bt _ (ghReady_m (.newest : Term 1)) (ghReady_m_freeClosed _ rfl)
      η (ρ.push B) .newest (fun _=>S.weaken) rfl (fun _=>by simp [η,Definitional.Term.eval_weaken])
    exact h.trans (ghReady_sat_l (rt_model_ext_l Z.1 bt _) η .newest)
  exact ⟨fun ⟨bt,sb,ab,ok⟩=>⟨bt,ab,sb,(eq bt sb).mp ok⟩,
    fun ⟨bt,ab,sb,ok⟩=>⟨bt,sb,ab,(eq bt sb).mpr ok⟩⟩

#print axioms vp_bounded_la_sat
end UltimateL.RouteCol

