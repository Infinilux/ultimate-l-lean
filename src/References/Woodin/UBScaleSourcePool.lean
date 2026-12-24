import UBScaleInvariance
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureComplement

namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

include C in
theorem complete_pool_every_actual_carrier {w P κ Pool : M.Domain}
    (pool : Rq_complete_pool_d w P κ Pool) :
    ∀ U, M.mem U Pool → ∀ D, FilterZF.Maximal_d (ℳ:=M) D U → Ed_complete_d κ D U := by
  intro U up D u
  obtain ⟨n,X,nw,words,v,comp⟩ := pool U up
  have eq : D=X := Z.1.eq_of_same_members D X fun a =>
    ⟨fun ad => v.1.1 D u.1.2.1 a ad,fun ax => u.1.1 X v.1.2.1 a ax⟩
  exact eq.symm ▸ comp

include C in
private theorem ordinal_upper_pair (pc : Wd_proper_d I) {a b : M.Domain}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) :
    ∃ κ, M.mem a κ ∧ M.mem b κ ∧ Woodin_d I κ := by
  rcases KP.ordinal_trichotomy_l K oa ob with eq | lt | gt
  · obtain ⟨κ,ak,wd⟩ := pc a oa
    exact ⟨κ,ak,eq ▸ ak,wd⟩
  · obtain ⟨κ,bk,wd⟩ := pc b ob
    have wd' := wd
    obtain ⟨_,_,_,_,reg,_,_,_⟩ := wd'
    have ok := reg.isCardinal.1
    exact ⟨κ,ok.transitive b bk a lt,bk,wd⟩
  · obtain ⟨κ,ak,wd⟩ := pc a oa
    have wd' := wd
    obtain ⟨_,_,_,_,reg,_,_,_⟩ := wd'
    have ok := reg.isCardinal.1
    exact ⟨κ,ak,ok.transitive a ak b gt,wd⟩

include C in
theorem choose_measure_threshold (pc : Wd_proper_d I) {w δ P : M.Domain}
    (_hw : M.IsOmega w) (oδ : M.IsOrdinal δ) (wd : M.mem w δ) :
    ∃ κ μ k W τ, M.IsOrdinal κ ∧ M.mem δ κ ∧ M.mem w κ ∧
      M.mem μ κ ∧ M.IsSetInjectionFromTo I k P μ ∧
      M.IsPowerSetOf W w ∧ M.CardinalLessOrEqual I W τ ∧ M.mem τ κ := by
  obtain ⟨μ,card,bj⟩ := ZFC.cardinal_rep_l I C P
  obtain ⟨k,kbj⟩ := bj.symm Z I
  obtain ⟨W,pow⟩ := ZF.exists_powerSet Z w
  obtain ⟨τ,cardτ,bjτ⟩ := ZFC.cardinal_rep_l I C W
  obtain ⟨g,gbj⟩ := bjτ.symm Z I
  obtain ⟨η,δη,μη,wh⟩ := ordinal_upper_pair C pc oδ card.1
  obtain ⟨v,_,hv,_,reg,_,_,_⟩ := wh
  obtain ⟨κ,ηκ,τκ,wk⟩ := ordinal_upper_pair C pc reg.isCardinal.1 cardτ.1
  obtain ⟨v',_,hv',_,reg',_,_,_⟩ := wk
  have ok := reg'.isCardinal.1
  have δκ := ok.transitive η ηκ δ δη
  exact ⟨κ,μ,k,W,τ,ok,δκ,ok.transitive δ δκ w wd,
    ok.transitive η ηκ μ μη,kbj.1,pow,⟨g,gbj.1⟩,τκ⟩

/- Same native weak complement-tree constructor as rq_measured_complements_l,
but with θ and Λ chosen inaccessible by proper-class Woodins. This ensures
the invariance theorem can use the actual tree that gives the complement. -/
include C in
theorem measured_complement_inaccessible (pc : Wd_proper_d I)
    {w P Pool W τ κ : M.Domain}
    (hw : M.IsOmega w) (small : M.CardinalLessOrEqual I Pool w)
    (power : M.IsPowerSetOf W w) (size : M.CardinalLessOrEqual I W τ)
    (oκ : M.IsOrdinal κ) (τκ : M.mem τ κ) (wκ : M.mem w κ)
    (pool : Rq_complete_pool_d w P κ Pool) :
    ∃ L e θ Codes charts Λ A F Vθ VΛ,
      Fseq_space_d I w Pool L ∧ M.IsSetInjectionFromTo I e L w ∧
      M.mem κ θ ∧ M.mem θ Λ ∧
      M.IsRegularCardinal I θ ∧ M.IsStrongLimitCardinal I θ ∧ V_d I θ Vθ ∧
      M.IsRegularCardinal I Λ ∧ M.IsStrongLimitCardinal I Λ ∧ V_d I Λ VΛ ∧
      Rq_complement_budget_d Z w P Pool κ θ Λ charts ∧ Rq_pool_quotients_d Z w P θ Pool Codes charts ∧
      M.IsCartesianProduct I A w Λ ∧ Fseq_space_d I w A F ∧ ∀ Q T, ∃ S, Tree_d F S ∧
      (∀ b, M.mem b S ↔ M.mem b F ∧ Rq_complement_node_d w P Q T Pool e θ charts Λ b) ∧
      ∀ x, Fn0_d w w x → (Tp_projection_d I w w A F S x ↔ ¬ Td_measured_projection_d w P Q T Pool x) := by
  obtain ⟨L,words,e,ei⟩ := ZF.fseq_countable_space_l I Z hw small
  obtain ⟨V,prod⟩ := ZF.exists_cartesianProduct Z I Pool P
  obtain ⟨B,bw⟩ := ZF.fseq_space_exists_l I Z hw V
  obtain ⟨β,card,bj⟩ := ZFC.cardinal_rep_l I C B
  obtain ⟨g,gb⟩ := bj.symm Z I
  obtain ⟨θ,κθ,βθ,wdθ⟩ := ordinal_upper_pair C pc oκ card.1
  obtain ⟨v,Vθ,hv,wθ,regθ,strongθ,rθ,_⟩ := wdθ
  have ordθ := regθ.isCardinal.1
  have bound : ¬ M.CardinalLessOrEqual I θ B := fun ⟨f,ff⟩ =>
    ZF.cardinal_not_le_member_l I Z regθ.isCardinal βθ (ZF.exists_compositionInjection Z I ff gb.1)
  obtain ⟨Codes,charts,cht⟩ := rq_pool_quotients_l Z C hw ordθ ⟨κ,κθ⟩ (pool.countably_complete_l wκ)
  obtain ⟨lam,ordlam,sub,range⟩ := rq_label_alphabet_l Z C ordθ cht
  obtain ⟨Λ,θΛ,lamΛ,wdΛ⟩ := ordinal_upper_pair C pc ordθ ordlam
  obtain ⟨v',VΛ,hv',wΛ,regΛ,strongΛ,rΛ,_⟩ := wdΛ
  have ordΛ := regΛ.isCardinal.1
  have subΛ := ordΛ.transitive.memberSubset θΛ
  have rangeΛ U a (ba : Rq_label_bound_d charts U a) : M.mem a Λ :=
    ordΛ.transitive lam lamΛ a (range U a ba)
  obtain ⟨A,pair⟩ := ZF.exists_cartesianProduct Z I w Λ
  obtain ⟨F,space⟩ := ZF.fseq_space_exists_l I Z hw A
  refine ⟨L,e,θ,Codes,charts,Λ,A,F,Vθ,VΛ,words,ei,κθ,θΛ,regθ,strongθ,rθ,regΛ,strongΛ,rΛ,
    ⟨regθ.isCardinal,κθ,⟨V,B,β,prod,bw,βθ,g,gb.1⟩,subΛ,rangeΛ⟩,cht,pair,space,?_⟩
  intro Q T
  obtain ⟨S,tree,nodes,proj⟩ :=
    rq_complement_tree_l Z hw pair space (P:=P) (Q:=Q) (T:=T) (U_t:=Pool) (e:=e) (θ:=θ) (J:=charts)
  exact ⟨S,tree,nodes,fun x fx => (proj x fx).trans
    (rq_checks_exact_l Z C hw small power size oκ τκ wκ pool prod bw ordθ bound cht words ei
      (subΛ κ κθ) rangeΛ)⟩

#print axioms complete_pool_every_actual_carrier
#print axioms choose_measure_threshold
#print axioms measured_complement_inaccessible
end UltimateL.HODSeat.UBScaleSource

