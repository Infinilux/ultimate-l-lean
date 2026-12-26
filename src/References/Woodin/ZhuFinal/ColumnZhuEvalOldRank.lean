import ColumnZhuOldRankMap

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3000000

set_predicate ZhuFilterImage / zhu_filter_image_m (B F K K0) in M satisfies zhu_filter_image_read :=
  ⟪(∀ y ∈ K0,y ∈ B ∧ ∃ x ∈ K,rd_entry0_sat_l(x,y,F)) ∧
    (∀ y ∈ B,(∃ x ∈ K,rd_entry0_sat_l(x,y,F)) → y ∈ K0)⟫

theorem zhu_filter_image_delta {n} (B F K K0 : Term n) : (zhu_filter_image_m B F K K0).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem ..) (.existsMem _ (rd_entry0_delta_l ..))))
    (.forallMem _ (.imp (.existsMem _ (rd_entry0_delta_l ..)) (.mem ..)))

/-- Actual image of the low hit filter under the literal old collapse
is an actual member of the same higher evaluation set. -/
theorem zhu_eval_filter_image
    {χ H E t B F K : M.Domain}
    (reg : M.IsRegularCardinal I χ) (hH : H_d I χ H)
    (hn : Nonempty {x // M.mem x H}) (EH : M.MemberSubset E H)
    (wit : ZhuFiniteWitness E H hn)
    (bE : M.mem B E) (fE : M.mem F E) (kE : M.mem K E)
    (fn : Fn0_d t B F) :
    ∃ K0,M.mem K0 E∧M.MemberSubset K0 B∧
      ∀ y,M.mem y K0↔∃ x,M.mem x K∧Rd_entry_d x y F := by
  obtainₛ K0,kr := ⟪y ∈ B | ∃ x ∈ K,rd_entry0_sat_l(x,y,F)⟫
  have kH := ZF.h_subsets_l I Z reg.isLimitOrdinal hH (EH _ bE) K0 (fun y hy=>((kr y).mp hy).1)
  have img : ZhuFilterImage B F K K0 := ⟨fun y hy=>(kr y).mp hy,fun y hy h=>(kr y).mpr ⟨hy,h⟩⟩
  let N := rt_model_l H hn
  let bN : N.Domain := ⟨B,EH _ bE⟩
  let fN : N.Domain := ⟨F,EH _ fE⟩
  let kN : N.Domain := ⟨K,EH _ kE⟩
  let ρ : Env N 3 := ⟨fun i=>[bN,fN,kN].get i,fun _=>bN⟩
  let φ : UnarySchema 3 := {code := closedₛ zhu_filter_image_m (.bound 1) (.bound 2) (.bound 3) .newest}
  have rd y : φ.denote ρ y↔ZhuFilterImage B F K y.val := by
    simp only [φ,schema_eval]
    rw [rt_model_delta_l (ZF.h_transitive_l I Z hH) hn (zhu_filter_image_delta ..)]
    exact zhu_filter_image_read Z.1 ..
  obtain ⟨k,ke,h⟩ := wit 2 φ ρ (Fin.cases bE (Fin.cases fE (Fin.cases kE (fun i=>Fin.elim0 i))))
    ⟨⟨K0,kH⟩,(rd _).mpr img⟩
  have h := (rd k).mp h
  exact ⟨k.val,ke,fun y hy=>(h.1 y hy).1,
    fun y=>⟨fun hy=>(h.1 y hy).2,fun ⟨x,xK,xy⟩=>h.2 y (fn.bound_l xy).2 ⟨x,xK,xy⟩⟩⟩

/-- Old literal bounded ground and its genuine low generic both occur
in the transitive higher evaluation target, with original (not moved)
values. The counted old rank is fixed by collapse. -/
theorem zhu_eval_old_rank_contains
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
    M.mem B U∧M.MemberSubset B U∧
      ∃ K0,M.mem K0 U∧M.MemberSubset K0 B∧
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
  refine ⟨eqB.symm ▸ b'U,?_,K0,eqK.symm ▸ k'U,kb,?_⟩
  · intro z zb
    obtain ⟨z',z'U,zz'⟩ := ui.function.2.1 z (bsub z zb)
    exact (mc_fixed_transitive_l (ZF.models_kpi_l Z) btr bsub zb ((uread z z').mp zz').2).symm ▸ z'U
  · intro y
    exact (kr y).trans (exists_congr fun x=>and_congr_right fun xk=>
      (fr x y).trans ⟨And.right,fun h=>⟨kt x xk,h⟩⟩)

#print axioms zhu_eval_filter_image
#print axioms zhu_eval_old_rank_contains
end UltimateL.RouteCol
