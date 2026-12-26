import ColumnVpTaggedRestriction
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "Kπ" => ZF.models_kpi_l Z

theorem vp_tc_ordinal_bound {w κ α : M.Domain} (hw : M.IsOmega w)
    (inf : M.IsInfiniteCardinal I w κ) (oa : M.IsOrdinal α)
    (ac : M.CardinalLessOrEqual I α κ) : ∃D,Tc_d (M:=M) α D∧M.CardinalLessOrEqual I D κ := by
  obtain ⟨A,ar⟩ := KP.exists_insert K α α
  have at' : M.TransitiveSet A := by
    intro a aa b ba
    exact (ar b).mpr (.inl (((ar a).mp aa).elim (fun h=>oa.transitive a h b ba) (fun eq=>eq ▸ ba)))
  obtain ⟨D,tc⟩ := ZF.tc_exists_l I Z α
  exact ⟨D,tc,vp_card_subset C (tc.2.2 A at' ((ar α).mpr (.inr rfl))) (ZF.infinite_insert_l I Z hw inf ac ar)⟩

/-- An actual graph with two small transitive coordinate enclosures
has small transitive closure. -/
theorem vp_tc_relation_bound {w κ X Y F : M.Domain} (hw : M.IsOmega w)
    (inf : M.IsInfiniteCardinal I w κ)
    (xa : ∃U,Tc_d (M:=M) X U∧M.CardinalLessOrEqual I U κ)
    (ya : ∃V,Tc_d (M:=M) Y V∧M.CardinalLessOrEqual I V κ)
    (rel : ∀p,M.mem p F→∃x y,M.mem x X∧M.mem y Y∧KPair_d M p x y) :
    ∃D,Tc_d (M:=M) F D∧M.CardinalLessOrEqual I D κ := by
  obtain ⟨A,at',ac⟩ := xa
  obtain ⟨B,bt,bc⟩ := ya
  obtain ⟨U,ur,ut,uc⟩ := vp_transitive_union C at'.1 bt.1 w κ hw inf ac bc
  obtain ⟨V,vs⟩ := jh_step_exists_l Kπ U
  have vt := jh_step_transitive_l Kπ ut vs
  have vc := vp_jh_step_cardinal C hw inf ut uc vs
  have spec := jh_step_spec_l Kπ vs
  have sub : M.MemberSubset F V := by
    intro p pf
    obtain ⟨x,y,xx,yy,pair⟩ := rel p pf
    exact vp_rud_pair_closed spec.1
      (spec.2.1 x ((ur x).mpr (.inl (at'.1 X at'.2.1 x xx))))
      (spec.2.1 y ((ur y).mpr (.inr (bt.1 Y bt.2.1 y yy)))) pair
  obtain ⟨W,wr⟩ := KP.exists_insert K V F
  have wt : M.TransitiveSet W := by
    intro a aw b ba
    exact (wr b).mpr (.inl (((wr a).mp aw).elim (fun h=>vt a h b ba) (fun eq=>sub b (eq ▸ ba))))
  obtain ⟨D,tc⟩ := ZF.tc_exists_l I Z F
  exact ⟨D,tc,vp_card_subset C (tc.2.2 W wt ((wr F).mpr (.inr rfl))) (ZF.infinite_insert_l I Z hw inf vc wr)⟩

theorem vp_tc_pair_bound {w κ x y p : M.Domain} (hw : M.IsOmega w)
    (inf : M.IsInfiniteCardinal I w κ)
    (xa : ∃U,Tc_d (M:=M) x U∧M.CardinalLessOrEqual I U κ)
    (ya : ∃V,Tc_d (M:=M) y V∧M.CardinalLessOrEqual I V κ)
    (pair : KPair_d M p x y) :
    ∃D,Tc_d (M:=M) p D∧M.CardinalLessOrEqual I D κ := by
  obtain ⟨A,at',ac⟩ := xa
  obtain ⟨B,bt,bc⟩ := ya
  obtain ⟨U,ur,ut,uc⟩ := vp_transitive_union C at'.1 bt.1 w κ hw inf ac bc
  obtain ⟨V,vs⟩ := jh_step_exists_l Kπ U
  have vt := jh_step_transitive_l Kπ ut vs
  have vc := vp_jh_step_cardinal C hw inf ut uc vs
  have spec := jh_step_spec_l Kπ vs
  have pv := vp_rud_pair_closed spec.1 (spec.2.1 x ((ur x).mpr (.inl at'.2.1)))
    (spec.2.1 y ((ur y).mpr (.inr bt.2.1))) pair
  obtain ⟨D,tc⟩ := ZF.tc_exists_l I Z p
  exact ⟨D,tc,vp_card_subset C (tc.2.2 V vt pv) vc⟩

theorem vp_tc_subset_ordinal_bound {w κ α X : M.Domain} (hw : M.IsOmega w)
    (inf : M.IsInfiniteCardinal I w κ) (oa : M.IsOrdinal α)
    (ac : M.CardinalLessOrEqual I α κ) (sub : M.MemberSubset X α) :
    ∃D,Tc_d (M:=M) X D∧M.CardinalLessOrEqual I D κ := by
  obtain ⟨U,ur⟩ := KP.exists_insert K α X
  have ut : M.TransitiveSet U := by
    intro a au b ba
    exact (ur b).mpr (.inl (((ur a).mp au).elim (fun h=>oa.transitive a h b ba) (fun eq=>sub b (eq ▸ ba))))
  obtain ⟨D,tc⟩ := ZF.tc_exists_l I Z X
  exact ⟨D,tc,vp_card_subset C (tc.2.2 U ut ((ur X).mpr (.inr rfl))) (ZF.infinite_insert_l I Z hw inf ac ur)⟩

/-- Small transitive base containing every real and its full powerset
of natural numbers. All cardinal witnesses live in the local ZFC model. -/
theorem vp_rank_real_power_base {w R κ P : M.Domain} (real : Baire_d I w R)
    (inf : M.IsInfiniteCardinal I w κ) (rc : M.CardinalLessOrEqual I R κ)
    (ps : M.IsPowerSetOf P w) :
    ∃D,Tc_d (M:=M) P D∧M.CardinalLessOrEqual I D κ := by
  obtain ⟨z,ze,zw⟩ := real.1.1.1
  obtain ⟨o,os,ow⟩ := real.1.1.2 z zw
  have ne : z≠o := fun h=>ze z (h.symm ▸ os.predecessor_mem)
  obtain ⟨T,tr⟩ := KP.exists_pair K z o
  obtain ⟨Q,space⟩ := ZF.exists_functionSpace Z I w T
  obtain ⟨f,ff⟩ := ZF.equinumerous_powerSet_functionSpace Z I ps tr ne space
  have qR : M.MemberSubset Q R := fun x xq=>by
    have fn := (space x).mp xq
    exact (real.2 x).mpr ⟨fn.1,fn.2.1,fun i iw=>by
      obtain ⟨a,at',ia⟩ := fn.2.2 i iw
      exact ⟨a,((tr a).mp at').elim (fun e=>e.symm ▸ zw) (fun e=>e.symm ▸ ow),ia⟩⟩
  obtain ⟨g,gg⟩ := vp_card_subset C qR rc
  have pc := ZF.exists_compositionInjection Z I ff.1 gg
  obtain ⟨U,ur⟩ := KP.exists_unionOfTwo K P w
  have ut : M.TransitiveSet U := by
    intro a au b ba
    exact (ur b).mpr (.inr (((ur a).mp au).elim (fun h=>(ps a).mp h b ba) (fun h=>(real.1.isOrdinal K).transitive a h b ba)))
  have uc := ZF.infinite_union_two_l I Z real.1 inf pc inf.2 ur
  obtain ⟨V,vr⟩ := KP.exists_insert K U P
  have vt : M.TransitiveSet V := by
    intro a av b ba
    exact (vr b).mpr (.inl (((vr a).mp av).elim (fun h=>ut a h b ba) (fun h=>(ur b).mpr (.inl (h ▸ ba)))))
  have vc := ZF.infinite_insert_l I Z real.1 inf uc vr
  obtain ⟨D,tc⟩ := ZF.tc_exists_l I Z P
  exact ⟨D,tc,vp_card_subset C (tc.2.2 V vt ((vr P).mpr (.inr rfl))) vc⟩

#print axioms vp_tc_relation_bound
#print axioms vp_rank_real_power_base
end UltimateL.RouteCol

