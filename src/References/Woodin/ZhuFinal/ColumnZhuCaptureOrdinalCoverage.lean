import ColumnZhuHighLiteralPins
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- The two actual high collapsed ranks have nested ordinal heights,
although their high real-set seeds need not be nested. The native
old-to-evaluated membership map on a predecessor segment cannot
move any ordinal down. -/
theorem ZhuHighRankPair.ordinal_coverage
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {D : M.Domain} (dt : M.TransitiveSet D) (P : ZhuHighRankPair CM S D)
    {α : M.Domain} (αold : M.mem α P.old) (oa : M.IsOrdinal α) :
    M.mem α P.moved := by
  obtain ⟨J,inj,read,mem⟩ := zhu_capture_compare_map CM S
  have αW := S.W0tr _ (S.F0iso.function.bound_l P.oldEdge).2 _ αold
  obtain ⟨β,_,αβ⟩ := inj.1.2.2 α αW
  obtain ⟨a,aX,aα,aβ⟩ := (read _ _).mp αβ
  have ad := (S.F0iso.member a D α P.old aα P.oldEdge).mpr αold
  have bm := (S.FUiso.member a D β P.moved aβ P.movedEdge).mp ad
  let dn : Nonempty {x // M.mem x D} := ⟨⟨a,ad⟩⟩
  let bn : Nonempty {x // M.mem x P.old} := ⟨⟨w,P.oldw⟩⟩
  let mn : Nonempty {x // M.mem x P.moved} := ⟨⟨w,P.movedw⟩⟩
  let a0 : (rt_model_l D dn).Domain := ⟨a,ad⟩
  let α0 : (rt_model_l P.old bn).Domain := ⟨α,αold⟩
  let β0 : (rt_model_l P.moved mn).Domain := ⟨β,bm⟩
  let φ : Formula 1 1 := Formula.isOrdinal .newest
  let ρ : Env (rt_model_l D dn) 1 := ⟨fun _=>a0,fun _=>a0⟩
  let τ : Env (rt_model_l P.old bn) 1 := ⟨fun _=>α0,fun _=>α0⟩
  let ζ : Env (rt_model_l P.moved mn) 1 := ⟨fun _=>β0,fun _=>β0⟩
  have cl : φ.FreeClosed := by decide
  have tr := ZF.h_transitive_l I Z S.hereditary
  have old := (Formula.satisfies_isOrdinal_iff τ .newest).mpr
    ((rt_ordinal_iff_l P.oldtr bn (ZF.modelsKP Z) α0).mpr oa)
  have src := (zhu_actual_ground_rank_truth CM hw tr S.model S.sub S.elem ⟨⟨w,S.omegaIn⟩⟩
    S.W0tr S.F0iso dt P.oldEdge dn bn φ cl ρ τ (fun _=>aα)).2.mpr old
  have moved := (zhu_actual_eval_rank_truth CM hw tr ⟨⟨w,S.sub.subset _ S.omegaIn⟩⟩ ⟨⟨w,S.XE _ S.omegaIn⟩⟩
    S.EH S.witness S.Utr S.FUiso dt P.movedEdge dn mn φ cl ρ ζ (fun _=>aβ)).2.mp src
  have bo : M.IsOrdinal β := (rt_ordinal_iff_l P.movedtr mn (ZF.modelsKP Z) β0).mp
    ((Formula.satisfies_isOrdinal_iff ζ .newest).mp moved)
  rcases oa.trichotomy Z.1 bo (KP.difference_exists_d (ZF.modelsKP Z))
    (KP.intersection_exists_d (ZF.modelsKP Z) α β) with eq|ab|ba
  · exact (Z.1.eq_of_same_members _ _ eq).symm ▸ bm
  · exact P.movedtr _ bm _ ab
  · exfalso
    obtain ⟨A,ar⟩ := KP.exists_insert (ZF.modelsKP Z) α α
    obtainₛ B,br := ⟪u∈A | ∃v∈u,rd_entry0_sat_l(u,v,J)⟫
    have αB := (br α).mpr ⟨(ar α).mpr (.inr rfl),β,ba,αβ⟩
    obtain ⟨u,uB,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) (show ∃v,M.mem v B from ⟨α,αB⟩)
    obtain ⟨uA,v,vu,uv⟩ := (br u).mp uB
    have vw : M.mem v P.old := by
      rcases (ar u).mp uA with ua|eq
      · exact P.oldtr _ (P.oldtr _ αold _ ua) _ vu
      · exact P.oldtr _ αold _ (eq ▸ vu)
    have vW := S.W0tr _ (S.F0iso.function.bound_l P.oldEdge).2 _ vw
    obtain ⟨z,_,vz⟩ := inj.1.2.2 v vW
    have zv : M.mem z v := (mem v u z v vz uv).mp vu
    have vA : M.mem v A := (ar v).mpr (.inl ((ar u).mp uA |>.elim
      (fun ua=>oa.transitive _ ua _ vu) (fun eq=>eq ▸ vu)))
    exact min v ((br v).mpr ⟨vA,z,zv,vz⟩) vu

#print axioms ZhuHighRankPair.ordinal_coverage
end UltimateL.RouteCol
