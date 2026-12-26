import ColumnVpBaseMinimal
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_predicate VpRankBase / vpRankBase_m (w R T Q G J H Pω B) in M :=
  ⟪(∀u∈B,∀v∈u,v∈B)∧w∈B∧R∈B∧T∈B∧Q∈B∧G∈B∧J∈B∧H∈B∧Pω∈B∧
    ∀V,((∀u∈V,∀v∈u,v∈V)∧w∈V∧R∈V∧T∈V∧Q∈V∧G∈V∧J∈V∧H∈V∧Pω∈V)→∀u∈B,u∈V⟫

include C in
theorem vp_rank_base_unique {w R T Q G J H Pω B B' : M.Domain}
    (a : VpRankBase (M:=M) w R T Q G J H Pω B) (b : VpRankBase (M:=M) w R T Q G J H Pω B') : B=B' := by
  obtain ⟨at',aw,ar,atc,aq,ag,aj,ah,ap,amin⟩ := a
  obtain ⟨bt,bw,br,btc,bq,bg,bj,bh,bp,bmin⟩ := b
  exact Z.1.eq_of_same_members _ _ fun x=> ⟨amin B' ⟨bt,bw,br,btc,bq,bg,bj,bh,bp⟩ x,bmin B ⟨at',aw,ar,atc,aq,ag,aj,ah,ap⟩ x⟩

theorem vp_rank_base_exists {w R κ T Q G J H Pω : M.Domain}
    (real : Baire_d I w R) (inf : M.IsInfiniteCardinal I w κ)
    (rc : M.CardinalLessOrEqual I R κ)
    (space : Fseq_space_d I w w T)
    (prod : M.IsCartesianProduct I Q w w) (inj : M.IsSetInjectionFromTo I J Q w)
    (gprod : M.IsCartesianProduct I G T T) (hinj : M.IsSetInjectionFromTo I H G w)
    (ps : M.IsPowerSetOf Pω w) :
    ∃B,VpRankBase (M:=M) w R T Q G J H Pω B∧M.CardinalLessOrEqual I B κ := by
  obtain ⟨U,ut,uc,wu,ru,tu,qu,gu,ju,hu,pu⟩ := vp_rank_tc_base C real inf rc space prod inj gprod hinj ps
  let items : List M.Domain := [w,R,T,Q,G,J,H,Pω]
  have cover : ∀x,x∈items→M.mem x U := by
    intro x hx
    simp only [items,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with e|e|e|e|e|e|e|e <;> subst x <;> assumption
  obtain ⟨B,bt,bc,read,min⟩ := vp_tc_finite_base_minimal C real.1 inf items (by
    intro x hx
    obtain ⟨D,dt⟩ := ZF.tc_exists_l I Z x
    exact ⟨D,dt,vp_card_subset C (dt.2.2 U ut (cover x hx)) uc⟩)
  refine ⟨B,⟨bt,read w (by simp [items]),read R (by simp [items]),read T (by simp [items]),read Q (by simp [items]),
    read G (by simp [items]),read J (by simp [items]),read H (by simp [items]),read Pω (by simp [items]),?_⟩,bc⟩
  intro V ⟨vt,wv,rv,tv,qv,gv,jv,hv,pv⟩
  apply min V vt
  intro x hx
  simp only [items,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e|e|e|e|e|e|e|e <;> subst x <;> assumption

#print axioms vp_rank_base_exists
end UltimateL.RouteCol
