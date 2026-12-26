import ColumnZhuEvalOldNamedRelations
import YesMetaZFC.Model.SetTheory.Reflection.ZfcTransfer

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2800000

/-- Native Models ZFC uses ALL standard project sentences as a genuine
meta-level schema. Each sentence is closed, so exact finite rank truth
suffices for every axiom instance. There is no internal nonstandard code
assertion in this theorem. -/
theorem zhu_ground_inaccessible_zfc
    {w H c R X d T B F δ D D' : M.Domain}
    (hw : M.IsOmega w) (htr : M.TransitiveSet H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (hn : Nonempty {x // M.mem x X})
    (bt : M.TransitiveSet B) (iso : Mc_iso_d X B F)
    (above : M.mem w δ) (reg : M.IsRegularCardinal I δ) (strong : M.IsStrongLimitCardinal I δ)
    (rank : V_d I δ D) (edge : Rd_entry_d D D' F)
    (ne' : Nonempty {x // M.mem x D'}) :
    M.TransitiveSet D'∧(rt_model_l D' ne').Models ZFC := by
  let tr := v_transitive_l I rank
  let ne : Nonempty {x // M.mem x D} := ⟨⟨w,ZF.v_ordinal_mem_l I Z rank above⟩⟩
  obtain ⟨c',R',hm,th⟩ := zc_inaccessible_l CM hw above reg strong rank
  have src := th.membership_l I Z hw hm ne
  let N := rt_model_l D ne
  let N' := rt_model_l D' ne'
  let ρ : Env N 0 := ⟨Fin.elim0,fun _=>Classical.choice N.nonempty⟩
  let η : Env N' 0 := ⟨Fin.elim0,fun _=>Classical.choice N'.nonempty⟩
  have tr' := (zhu_actual_ground_rank_truth CM hw htr model sub elem hn bt iso tr edge ne ne'
    (.truth : Formula 1 0) trivial ρ η (fun i=>Fin.elim0 i)).1
  refine ⟨tr',rt_model_ext_l Z.1 tr' ne',?_⟩
  intro s hs
  rw [Structure.satisfiesSentence_iff]
  intro free
  exact (zhu_actual_ground_rank_truth CM hw htr model sub elem hn bt iso tr edge ne ne'
    s.formula s.freeClosed ρ ⟨Fin.elim0,free⟩ (fun i=>Fin.elim0 i)).2.mp
      ((Structure.satisfiesSentence_iff N s).mp (src.2 s hs) ρ.free)

theorem zhu_eval_inaccessible_zfc
    {w H E B F δ D D' : M.Domain}
    (hw : M.IsOmega w) (htr : M.TransitiveSet H)
    (hn : Nonempty {x // M.mem x H}) (en : Nonempty {x // M.mem x E})
    (EH : M.MemberSubset E H) (wit : ZhuFiniteWitness E H hn)
    (bt : M.TransitiveSet B) (iso : Mc_iso_d E B F)
    (above : M.mem w δ) (reg : M.IsRegularCardinal I δ) (strong : M.IsStrongLimitCardinal I δ)
    (rank : V_d I δ D) (edge : Rd_entry_d D D' F)
    (ne' : Nonempty {x // M.mem x D'}) :
    M.TransitiveSet D'∧(rt_model_l D' ne').Models ZFC := by
  let tr := v_transitive_l I rank
  let ne : Nonempty {x // M.mem x D} := ⟨⟨w,ZF.v_ordinal_mem_l I Z rank above⟩⟩
  obtain ⟨c',R',hm,th⟩ := zc_inaccessible_l CM hw above reg strong rank
  have src := th.membership_l I Z hw hm ne
  let N := rt_model_l D ne
  let N' := rt_model_l D' ne'
  let ρ : Env N 0 := ⟨Fin.elim0,fun _=>Classical.choice N.nonempty⟩
  let η : Env N' 0 := ⟨Fin.elim0,fun _=>Classical.choice N'.nonempty⟩
  have tr' := (zhu_actual_eval_rank_truth CM hw htr hn en EH wit bt iso tr edge ne ne'
    (.truth : Formula 1 0) trivial ρ η (fun i=>Fin.elim0 i)).1
  refine ⟨tr',rt_model_ext_l Z.1 tr' ne',?_⟩
  intro s hs
  rw [Structure.satisfiesSentence_iff]
  intro free
  exact (zhu_actual_eval_rank_truth CM hw htr hn en EH wit bt iso tr edge ne ne'
    s.formula s.freeClosed ρ ⟨Fin.elim0,free⟩ (fun i=>Fin.elim0 i)).2.mp
      ((Structure.satisfiesSentence_iff N s).mp (src.2 s hs) ρ.free)

#print axioms zhu_ground_inaccessible_zfc
#print axioms zhu_eval_inaccessible_zfc
end UltimateL.RouteCol
