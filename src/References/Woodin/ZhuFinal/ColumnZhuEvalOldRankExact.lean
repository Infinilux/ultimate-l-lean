import ColumnZhuEvalNamedValue

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2900000
theorem zhu_eval_old_rank_contains_exact
    {w χ H E t K X V W0 F0 B U FU : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H)
    (hn : Nonempty {x // M.mem x H}) (EH : M.MemberSubset E H)
    (wit : ZhuFiniteWitness E H hn)
    (wE : M.mem w E) (wsub : M.MemberSubset w E) (tE : M.mem t E) (kE : M.mem K E)
    (count : M.CardinalLessOrEqual I t w) (kt : M.MemberSubset K t)
    (tr : M.TransitiveSet V) (vt : Sp_inter_d V X t)
    (wi : Mc_iso_d X W0 F0) (wt : M.TransitiveSet W0) (edge : Rd_entry_d V B F0)
    (ui : Mc_iso_d E U FU)
    (uread : ∀ x y,Rd_entry_d x y FU↔M.mem x E∧Mc_value_d E x y) :
    M.mem B E∧M.MemberSubset B E∧M.CardinalLessOrEqual I B w∧M.mem B U∧M.MemberSubset B U∧
      ∃ K0,M.mem K0 E∧M.mem K0 U∧M.MemberSubset K0 B∧
        ∀ y,M.mem y K0↔∃ x,M.mem x K∧Rd_entry_d x y F0 := by
  obtain ⟨F,mp,fr⟩ := zhu_old_rank_map CM tr vt wi wt edge
  obtain ⟨bE,fE,bc⟩ := zhu_eval_old_map CM hw reg above hH hn EH wit tE count mp
  obtain ⟨btr,mc⟩ := zhu_old_map_iff.mp mp
  obtain ⟨K0,k0E,kb,kr⟩ := zhu_eval_filter_image CM reg hH hn EH wit bE fE kE mc.function
  have bsub := zhu_eval_counted_members CM hw reg above hH hn EH wit wE wsub bE bc
  obtain ⟨b',b'U,bb'⟩ := ui.function.2.1 B bE
  have eqB := mc_fixed_subset_l (ZF.models_kpi_l Z) btr bsub (fun _ h=>h) ((uread B b').mp bb').2
  obtain ⟨k',k'U,kk'⟩ := ui.function.2.1 K0 k0E
  have eqK := mc_fixed_subset_l (ZF.models_kpi_l Z) btr bsub kb ((uread K0 k').mp kk').2
  refine ⟨bE,bsub,bc,eqB.symm ▸ b'U,?_,K0,k0E,eqK.symm ▸ k'U,kb,?_⟩
  · intro z zb
    obtain ⟨z',z'U,zz'⟩ := ui.function.2.1 z (bsub z zb)
    exact (mc_fixed_transitive_l (ZF.models_kpi_l Z) btr bsub zb ((uread z z').mp zz').2).symm ▸ z'U
  · intro y
    exact (kr y).trans (exists_congr fun x=>and_congr_right fun xk=>
      (fr x y).trans ⟨And.right,fun h=>⟨kt x xk,h⟩⟩)


#print axioms zhu_eval_old_rank_contains_exact
end UltimateL.RouteCol
