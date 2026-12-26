import ColumnZhuEvalOldRankExact

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2600000

/-- Reverse inclusion of the old bounded name family: every literal
natural relation obtained by the old low-stage generic appears in the
higher genuinely transitive evaluated target. Same K0, no coordinate
collapse ambiguity. -/
theorem zhu_eval_old_named_relations
    {w χ H E t K X V W0 F0 B U FU HF : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H)
    (hn : Nonempty {x // M.mem x H}) (EH : M.MemberSubset E H)
    (wit : ZhuFiniteWitness E H hn)
    (wE : M.mem w E) (wsub : M.MemberSubset w E) (tE : M.mem t E) (kE : M.mem K E)
    (count : M.CardinalLessOrEqual I t w) (kt : M.MemberSubset K t)
    (tr : M.TransitiveSet V) (vt : Sp_inter_d V X t)
    (wi : Mc_iso_d X W0 F0) (wt : M.TransitiveSet W0) (edge : Rd_entry_d V B F0)
    (ui : Mc_iso_d E U FU)
    (uread : ∀ x y,Rd_entry_d x y FU↔M.mem x E∧Mc_value_d E x y)
    (ht : M.TransitiveSet HF) (he : M.MemberSubset HF E) :
    ∃ K0,M.mem K0 U∧
      (∀ y,M.mem y K0↔∃ x,M.mem x K∧Rd_entry_d x y F0)∧
      ∀ S τ y,M.mem S B→M.mem τ B→M.MemberSubset y HF→Nv_value_d K0 S τ y→M.mem y U := by
  obtain ⟨bE,bs,bc,bU,bsub,K0,kE,kU,kb,kr⟩ :=
    zhu_eval_old_rank_contains_exact CM hw reg above hH hn EH wit wE wsub tE kE count kt tr vt wi wt edge ui uread
  obtain ⟨F,mp,fr⟩ := zhu_old_rank_map CM tr vt wi wt edge
  have btr := (zhu_old_map_iff.mp mp).1
  refine ⟨K0,kU,kr,?_⟩
  intro S τ y sB τB yh val
  obtain ⟨j,ji⟩ := bc
  obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection Z I (btr S sB)
  have sc := ZF.exists_compositionInjection Z I fi ji
  have yE := zhu_eval_named_value CM hw reg above hH hn EH wit kE (bs S sB) (bs τ τB) sc val
  obtain ⟨y',yU,yy⟩ := ui.function.2.1 y yE
  exact (mc_fixed_subset_l (ZF.models_kpi_l Z) ht he yh ((uread y y').mp yy).2).symm ▸ yU

#print axioms zhu_eval_old_named_relations
end UltimateL.RouteCol
