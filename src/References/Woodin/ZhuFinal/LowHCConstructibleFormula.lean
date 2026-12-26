import LowHCConstructible
import UltimateL_WoodinGHCountedQuery
import UltimateL_WoodinGHProjectiveBase

namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 200000

/-- The sole unbounded quantifier is over an HC witness. Every test
on that witness is a fixed bounded formula (including full relative
Jensen readiness as computed inside the witness). -/
noncomputable def lowConstructibleMatrix : Formula 1 3 :=
  .conj (Formula.isTransitive .newest)
    (.conj (.mem (.bound 1) .newest)
      (.conj (.mem (.bound 2) .newest)
        (lr_rel_m (ghReady_m (.newest : Term 1)) .newest (fun _ => .bound 1))))

theorem lowConstructibleMatrix_closed : lowConstructibleMatrix.FreeClosed := by
  have tc : (Formula.isTransitive (.newest : Term 3)).FreeClosed := by decide
  have relc := lr_rel_closed_l (ghReady_m (.newest : Term 1)) (ghReady_m_freeClosed _ rfl)
    (.newest : Term 3) (fun _=>.bound 1) rfl (fun _=>rfl)
  exact ⟨tc,by decide,by decide,relc⟩

theorem lowConstructibleMatrix_delta : lowConstructibleMatrix.IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.mem _ _)))
    (.conj (.mem _ _) (.conj (.mem _ _) (lr_rel_delta_l ..)))

noncomputable def lowConstructibleHC : Kh_form_m 2 :=
  .existsE (Kh_form_m.of_formula_l lowConstructibleMatrix lowConstructibleMatrix_closed)

include Z in
theorem lowConstructibleMatrix_read {B S a : M.Domain} :
    Formula.satisfies (⟨fun i => [B,S,a].get i,fun _=>S⟩ : Env M 3) lowConstructibleMatrix ↔
      M.TransitiveSet B ∧ M.mem a B ∧ ∃ sb : M.mem S B,GhReadyAt (M:=M) S B sb := by
  let ρ : Env M 3 := ⟨fun i=>[B,S,a].get i,fun _=>S⟩
  change Formula.satisfies ρ lowConstructibleMatrix ↔ _
  simp only [lowConstructibleMatrix,Formula.satisfies_conj_iff,Formula.satisfies_isTransitive_iff,
    Formula.satisfies_mem_iff]
  change M.TransitiveSet B ∧ M.mem S B ∧ M.mem a B ∧
    Formula.satisfies ρ (lr_rel_m (ghReady_m (.newest : Term 1)) .newest (fun _=>.bound 1)) ↔ _
  have eq (bt : M.TransitiveSet B) (sb : M.mem S B) :
      Formula.satisfies ρ (lr_rel_m (ghReady_m (.newest : Term 1)) .newest (fun _=>.bound 1)) ↔
      GhReadyAt (M:=M) S B sb := by
    let η : Env (rt_model_l B ⟨⟨S,sb⟩⟩) 1 := ⟨fun _=>⟨S,sb⟩,fun _=>⟨S,sb⟩⟩
    have h := sc_relative_sat_l bt _ (ghReady_m (.newest : Term 1)) (ghReady_m_freeClosed _ rfl)
      η ρ .newest (fun _=>.bound 1) rfl (fun _=>rfl)
    exact h.trans (ghReady_sat_l (rt_model_ext_l Z.1 bt _) η .newest)
  exact ⟨fun ⟨bt,sb,ab,ok⟩=>⟨bt,ab,sb,(eq bt sb).mp ok⟩,
    fun ⟨bt,ab,sb,ok⟩=>⟨bt,sb,ab,(eq bt sb).mpr ok⟩⟩

attribute [local irreducible] lowConstructibleMatrix

set_option maxHeartbeats 1400000 in
theorem lowConstructibleHC_read {w z S a : M.Domain} (hw:M.IsOmega w) (dc:Dc_d J w)
    (tr:M.TransitiveSet S) (shc:Kh_counted_d w S) (ahc:Kh_counted_d w a) :
    Kh_truth_d z (Kh_counted_d w) lowConstructibleHC (fun i=>[S,a].get i) ↔ La_d S a := by
  change (∃ B,Kh_counted_d w B ∧ Kh_truth_d z (Kh_counted_d w)
    (Kh_form_m.of_formula_l lowConstructibleMatrix lowConstructibleMatrix_closed)
      (Fin.cases B (fun i=>[S,a].get i))) ↔ _
  rw [hc_constructible_ready_iff Z hw dc tr shc ahc]
  refine exists_congr fun B=>and_congr_right fun bh=>?_
  have names : ∀ i:Fin 3,Kh_counted_d w (Fin.cases B (fun i=>[S,a].get i) i) :=
    Fin.cases bh (Fin.cases shc (Fin.cases ahc (fun i=>i.elim0)))
  have pass := kh_delta0_truth_l Z.1 z gh_hc_trans lowConstructibleMatrix
    lowConstructibleMatrix_closed lowConstructibleMatrix_delta
    (Fin.cases B (fun i=>[S,a].get i)) names shc
  have same : (Fin.cases B (fun i:Fin 2=>[S,a].get i)) = (fun i:Fin 3=>[B,S,a].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))
  rw [same] at pass ⊢
  exact pass.trans (lowConstructibleMatrix_read Z)

#print axioms lowConstructibleHC_read
end UltimateL.RouteUniform
