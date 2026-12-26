import ColumnZhuCapturedSignedTruth
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3900000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- Real rows of the actual evaluated collapse are literally fixed
and belong to the true high moved rank. -/
theorem ZhuHighRankPair.moved_real_pin
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {m D HF x : M.Domain} (rank : V_d I m D) (above : M.mem w m)
    (P : ZhuHighRankPair CM S D) (hf : V_d I w HF) (hfX : M.mem HF S.X)
    (xe : M.mem x S.E) (rel : ZhuNatRelation w x) :
    M.mem x D∧M.mem x P.moved∧Rd_entry_d x x S.FU := by
  have hfs := ch_countable_subset_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem
    S.omegaIn hfX (ZFC.v_omega_countable_l CM hw hf)
  have sub : M.MemberSubset x HF := by
    intro p hp
    obtain ⟨n,nw,m,mw,pp⟩ := rel p hp
    exact ZF.v_kpair_mem_l Z (hw.isLimitOrdinal (ZF.modelsKP Z)) hf
      (ZF.v_ordinal_mem_l I Z hf nw) (ZF.v_ordinal_mem_l I Z hf mw) pp
  have xD := v_subset_mem_l I rank (ZF.v_mem_l I Z hf rank above) sub
  obtain ⟨u,_,xu⟩ := S.FUiso.function.2.1 x xe
  have eq := mc_fixed_subset_l (ZF.models_kpi_l Z) (v_transitive_l I hf)
    (fun a ha=>S.XE a (hfs a ha)) sub ((S.FUread x u).mp xu).2
  have same : Rd_entry_d x x S.FU := eq.symm ▸ xu
  exact ⟨xD,(S.FUiso.member x D x P.moved same P.movedEdge).mp xD,same⟩

/-- Old captured real pins are also literal in the high old rank. -/
theorem ZhuHighRankPair.old_real_pin
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {m D HF x : M.Domain} (rank : V_d I m D) (above : M.mem w m)
    (P : ZhuHighRankPair CM S D) (hf : V_d I w HF) (hfX : M.mem HF S.X)
    (xx : M.mem x S.X) (rel : ZhuNatRelation w x) :
    M.mem x D∧M.mem x P.old∧Rd_entry_d x x S.F0 := by
  have hfs := ch_countable_subset_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem
    S.omegaIn hfX (ZFC.v_omega_countable_l CM hw hf)
  have sub : M.MemberSubset x HF := by
    intro p hp
    obtain ⟨n,nw,m,mw,pp⟩ := rel p hp
    exact ZF.v_kpair_mem_l Z (hw.isLimitOrdinal (ZF.modelsKP Z)) hf
      (ZF.v_ordinal_mem_l I Z hf nw) (ZF.v_ordinal_mem_l I Z hf mw) pp
  have xD := v_subset_mem_l I rank (ZF.v_mem_l I Z hf rank above) sub
  obtain ⟨u,_,xu⟩ := S.F0iso.function.2.1 x xx
  have eq := mc_fixed_subset_l (ZF.models_kpi_l Z) (v_transitive_l I hf) hfs sub ((S.F0read x u).mp xu).2
  have same : Rd_entry_d x x S.F0 := eq.symm ▸ xu
  exact ⟨xD,(S.F0iso.member x D x P.old same P.oldEdge).mp xD,same⟩

/-- The exact fixed query read in the high source rank is carried
to the evaluated high rank at the literal actual real, and not via
a guessed value of the high deck. -/
theorem ZhuHighRankPair.moved_query
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {D : M.Domain} (dt : M.TransitiveSet D) (P : ZhuHighRankPair CM S D)
    {n} (φ : Formula 1 n) (cl : φ.FreeClosed)
    (dn : Nonempty {x // M.mem x D}) (ρ : Env (rt_model_l D dn) n)
    (ζ : Env (rt_model_l P.moved ⟨⟨w,P.movedw⟩⟩) n)
    (pins : ∀i,Rd_entry_d (ρ.bound i).val (ζ.bound i).val S.FU) :
    Formula.satisfies ρ φ↔Formula.satisfies ζ φ :=
  (zhu_actual_eval_rank_truth CM hw (ZF.h_transitive_l I Z S.hereditary)
    ⟨⟨w,S.sub.subset _ S.omegaIn⟩⟩ ⟨⟨w,S.XE _ S.omegaIn⟩⟩ S.EH S.witness
    S.Utr S.FUiso dt P.movedEdge dn ⟨⟨w,P.movedw⟩⟩ φ cl ρ ζ pins).2

#print axioms ZhuHighRankPair.moved_real_pin
#print axioms ZhuHighRankPair.old_real_pin
#print axioms ZhuHighRankPair.moved_query
end UltimateL.RouteCol
