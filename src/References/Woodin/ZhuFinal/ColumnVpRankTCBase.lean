import ColumnVpHartogsRank
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem vp_rank_tc_base {w R κ T Q G J H Pω : M.Domain}
    (real : Baire_d I w R) (inf : M.IsInfiniteCardinal I w κ)
    (rc : M.CardinalLessOrEqual I R κ)
    (space : Fseq_space_d I w w T)
    (prod : M.IsCartesianProduct I Q w w) (inj : M.IsSetInjectionFromTo I J Q w)
    (gprod : M.IsCartesianProduct I G T T) (hinj : M.IsSetInjectionFromTo I H G w)
    (ps : M.IsPowerSetOf Pω w) :
    ∃B,M.TransitiveSet B∧M.CardinalLessOrEqual I B κ∧
      M.mem w B∧M.mem R B∧M.mem T B∧M.mem Q B∧M.mem G B∧
      M.mem J B∧M.mem H B∧M.mem Pω B := by
  have ws := vp_tc_ordinal_bound C real.1 inf (real.1.isOrdinal K) inf.2
  have rs : ∃D,Tc_d (M:=M) R D∧M.CardinalLessOrEqual I D κ := by
    obtain ⟨D,dt⟩ := ZF.tc_exists_l I Z R
    exact ⟨D,dt,tc_reals_bound_l C real.1 inf (fun r rr=>fn0_of_function_l K ((real.2 r).mp rr)) rc dt⟩
  have ts := vp_finite_history_tc_bound C real.1 inf space
  have qs := vp_tc_relation_bound C real.1 inf ws ws (fun p hp=>by obtain ⟨x,xw,y,yw,pr⟩ := (prod p).mp hp; exact ⟨x,y,xw,yw,pr⟩)
  have gs := vp_tc_relation_bound C real.1 inf ts ts (fun p hp=>by obtain ⟨x,xt,y,yt,pr⟩ := (gprod p).mp hp; exact ⟨x,y,xt,yt,pr⟩)
  have js := vp_tc_relation_bound C real.1 inf qs ws (fun p hp=>by obtain ⟨x,xq,y,yw,pr⟩ := (fn0_of_function_l K inj.1).1 p hp; exact ⟨x,y,xq,yw,pr⟩)
  have hs := vp_tc_relation_bound C real.1 inf gs ws (fun p hp=>by obtain ⟨x,xg,y,yw,pr⟩ := (fn0_of_function_l K hinj.1).1 p hp; exact ⟨x,y,xg,yw,pr⟩)
  have ps' := vp_rank_real_power_base C real inf rc ps
  let items : List M.Domain := [w,R,T,Q,G,J,H,Pω]
  obtain ⟨B,bt,bc,read⟩ := vp_tc_finite_base C real.1 inf items (by
    intro x hx
    simp only [items,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with e|e|e|e|e|e|e|e <;> subst x <;> assumption)
  exact ⟨B,bt,bc,read w (by simp [items]),read R (by simp [items]),read T (by simp [items]),read Q (by simp [items]),
    read G (by simp [items]),read J (by simp [items]),read H (by simp [items]),read Pω (by simp [items])⟩

/-- Realistically sized transitive base has a small actual transitive closure. -/
theorem vp_rank_transitive_base_tc {w κ B : M.Domain} (hw : M.IsOmega w)
    (inf : M.IsInfiniteCardinal I w κ) (bt : M.TransitiveSet B) (bc : M.CardinalLessOrEqual I B κ) :
    ∃X,Tc_d (M:=M) B X∧M.CardinalLessOrEqual I X κ := by
  obtain ⟨V,vr⟩ := KP.exists_insert K B B
  have vt : M.TransitiveSet V := by
    intro a av b ba
    exact (vr b).mpr (.inl (((vr a).mp av).elim (fun ab=>bt a ab b ba) (fun eq=>eq ▸ ba)))
  obtain ⟨X,tc⟩ := ZF.tc_exists_l I Z B
  exact ⟨X,tc,vp_card_subset C (tc.2.2 V vt ((vr B).mpr (.inr rfl))) (ZF.infinite_insert_l I Z hw inf bc vr)⟩

#print axioms vp_rank_tc_base
end UltimateL.RouteCol
