import ColumnReadySmallObHull
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2200000

noncomputable def vp_ob_in_m {n} (B q p a : Term n) : Formula 1 n :=
  .conj (Formula.isTransitive B) (.conj (.mem q B) (.conj (.mem p B) (.conj (.mem a B)
    (lr_rel_m vp_ob_test_m B (fun i=>[q,p,a].get i)))))

theorem vp_ob_in_delta {n} (B q p a : Term n) : (vp_ob_in_m B q p a).IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.mem ..)))
    (.conj (.mem ..) (.conj (.mem ..) (.conj (.mem ..) (lr_rel_delta_l ..))))

theorem vp_ob_in_closed {n} (B q p a : Term n)
    (bc : B.freeSupport=[]) (qc : q.freeSupport=[]) (pc : p.freeSupport=[]) (ac : a.freeSupport=[]) :
    (vp_ob_in_m B q p a).FreeClosed := by
  have bt : (Formula.isTransitive B).FreeClosed := by
    simp [Formula.isTransitive,Definitional.Formula.FreeClosed,Definitional.Term.freeSupport_weaken,bc]
  exact ⟨bt,⟨qc,bc⟩,⟨pc,bc⟩,⟨ac,bc⟩,lr_rel_closed_l vp_ob_test_m vp_ob_test_closed
    B (fun i=>[q,p,a].get i) bc (Fin.cases qc (Fin.cases pc (Fin.cases ac (fun i=>i.elim0))))⟩

theorem vp_ob_in_sat {n} (ρ : Env M n) (B q p a : Term n) :
    Formula.satisfies ρ (vp_ob_in_m B q p a) ↔
      M.TransitiveSet (B.eval ρ)∧
        ∃ qb : M.mem (q.eval ρ) (B.eval ρ), ∃ pb : M.mem (p.eval ρ) (B.eval ρ),
        ∃ ab : M.mem (a.eval ρ) (B.eval ρ),
        Formula.satisfies (⟨fun i=>[⟨q.eval ρ,qb⟩,⟨p.eval ρ,pb⟩,⟨a.eval ρ,ab⟩].get i,
          fun _=>⟨q.eval ρ,qb⟩⟩ : Env (rt_model_l (B.eval ρ) ⟨⟨q.eval ρ,qb⟩⟩) 3) vp_ob_test_m := by
  simp only [vp_ob_in_m,Formula.satisfies_conj_iff,Formula.satisfies_isTransitive_iff,Formula.satisfies_mem_iff]
  refine and_congr_right fun bt=>?_
  have iff (qb : M.mem (q.eval ρ) (B.eval ρ)) (pb : M.mem (p.eval ρ) (B.eval ρ))
      (ab : M.mem (a.eval ρ) (B.eval ρ)) := sc_relative_sat_l bt _ vp_ob_test_m vp_ob_test_closed
    (⟨fun i=>[⟨q.eval ρ,qb⟩,⟨p.eval ρ,pb⟩,⟨a.eval ρ,ab⟩].get i,fun _=>⟨q.eval ρ,qb⟩⟩ :
      Env (rt_model_l (B.eval ρ) ⟨⟨q.eval ρ,qb⟩⟩) 3)
    ρ B (fun i=>[q,p,a].get i) rfl
    (fun i=>Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j=>j.elim0))) i)
  exact ⟨fun ⟨qb,pb,ab,h⟩=>⟨qb,pb,ab,(iff qb pb ab).mp h⟩,
    fun ⟨qb,pb,ab,h⟩=>⟨qb,pb,ab,(iff qb pb ab).mpr h⟩⟩

def VpObIn (B q p a : M.Domain) : Prop :=
  Formula.satisfies (⟨fun i=>[B,q,p,a].get i,fun _=>B⟩ : Env M 4)
    (vp_ob_in_m .newest (.bound 1) (.bound 2) (.bound 3))

theorem vp_ob_in_iff {B q p a : M.Domain} : VpObIn B q p a ↔
    M.TransitiveSet B∧∃ qb : M.mem q B,∃pb : M.mem p B,∃ ab : M.mem a B,
      Formula.satisfies (⟨fun i=>[⟨q,qb⟩,⟨p,pb⟩,⟨a,ab⟩].get i,fun _=>⟨q,qb⟩⟩ :
        Env (rt_model_l B ⟨⟨q,qb⟩⟩) 3) vp_ob_test_m :=
  vp_ob_in_sat _ _ _ _ _

include Z in
theorem vp_ob_in_ordinal {B q p a : M.Domain} (ob : VpObIn B q p a) : M.IsOrdinal q := by
  obtain ⟨bt,qb,pb,ab,h⟩ := vp_ob_in_iff.mp ob
  let ne : Nonempty {x : M.Domain // M.mem x B} := ⟨⟨q,qb⟩⟩
  let η : Env (rt_model_l B ne) 3 := ⟨fun i=>[⟨q,qb⟩,⟨p,pb⟩,⟨a,ab⟩].get i,fun _=>⟨q,qb⟩⟩
  have t : Formula.satisfies η (KP.ord0_m .newest) := (Formula.satisfies_conj_iff _ _ _).mp h |>.1
  exact (KP.ord0_sat_l K _ .newest).mp
    ((rt_model_delta_l bt ne (KP.ord0_delta_l (.newest : Term 3)) η).mp t)

#print axioms vp_ob_in_ordinal
end UltimateL.RouteCol

