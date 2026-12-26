import ColumnZhuActualLowStage

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- Every true real-relation of the evaluated collapse already has a
literal original low name, and occurs in a genuine low background.
The stage must contain the actual chosen accepting representative,
not merely be a stage with a large cardinal. -/
theorem zhu_eval_low_real_cover
    (S : ZhuFiniteAdequateCapture CM w η C A Φ)
    (hw : M.IsOmega w) {i j : M.Domain}
    (si : ZhuCapturedStage CM w η S.X i ⟨⟨w,S.omegaIn⟩⟩)
    (sj : ZhuCapturedStage CM w η S.X j ⟨⟨w,S.omegaIn⟩⟩)
    (B : ZhuActualLowStage CM S si sj.rankSet)
    (ij : M.mem si.delta sj.delta)
    (wi : Woodin_d I si.delta) (wj : Woodin_d I sj.delta)
    {HF y : M.Domain} (hf : V_d I w HF) (hfX : M.mem HF S.X)
    (_hy : ZhuEvalValue S.X S.G y)
    (covered : ∃ a f V t,M.mem a S.G∧M.mem a si.conditions∧M.mem f S.X∧M.mem V S.X∧
      Fn0_d a V f∧M.mem t a∧Ch_hit_d a S.X t∧Rd_entry_d t y f)
    (rel : ∀ p,M.mem p y→∃ n,M.mem n w∧∃ m,M.mem m w∧KPair_d M p n m) :
    M.mem y B.data.base.Y := by
  obtain ⟨w0,_,hw0,wi0,ri,_,_,_⟩ := wi
  obtain ⟨w1,_,hw1,wj1,rj,ss,_,_⟩ := wj
  have wd : M.mem w si.delta := hw0.eq_l Z.1 hw ▸ wi0
  have we : M.mem w sj.delta := hw1.eq_l Z.1 hw ▸ wj1
  have qj : M.mem si.conditions sj.rankSet := v_subset_mem_l I sj.rank (ZF.v_mem_l I Z si.rank sj.rank ij)
    (fun a aq=>((si.carrier a).mp aq).1.1)
  obtain ⟨K,kr⟩ := zhu_stage_hit_set CM S.X si.conditions
  obtain ⟨a,f,V,t,ag,aq,fX,VX,fn,ta,ht,ty⟩ := covered
  have val : ZhuEvalValue S.X K y := ⟨a,(kr a).mpr ⟨aq,S.Gsub _ ag,t,ta,ht⟩,f,fX,V,VX,fn,t,ta,ht,ty⟩
  let dN : Nonempty {x // M.mem x B.D} := ⟨⟨B.Q,B.data.base.qD⟩⟩
  -- Obtain actual literal low ZFC directly from the previous ground rank;
  -- reusing its native membership presentation is optional.
  obtain ⟨_,CD⟩ := zhu_ground_inaccessible_zfc CM hw (ZF.h_transitive_l I Z S.hereditary)
    S.model S.sub S.elem ⟨⟨w,S.omegaIn⟩⟩ S.W0tr S.F0iso we rj 
    ss sj.rank B.rankEdge dN
  obtain ⟨Q0,K0,τ,N,qe,τD,nD,supp,kread,v⟩ := zhu_eval_low_nice_source CM hw S.reg S.above
    S.hereditary S.model S.sub S.elem S.omegaIn si.rankIn si.condIn ri.isLimitOrdinal si.rank
    (ZF.v_ordinal_mem_l I Z si.rank wd) si.carrier kr val rel sj.rank rj.isLimitOrdinal
    (ZF.v_ordinal_mem_l I Z sj.rank we) qj hf hfX (ZF.v_mem_l I Z hf sj.rank we) S.W0tr S.F0iso
    S.F0read B.rankEdge B.data.base.transitive dN CD
  have eqQ := S.F0iso.function.2.2 si.conditions si.condIn Q0 (S.F0iso.function.bound_l qe).2
    B.Q (S.F0iso.function.bound_l B.qEdge).2 qe B.qEdge
  have eqK : K0=B.K := Z.1.eq_of_same_members _ _ fun q=>
    (kread q).trans ((exists_congr fun p=>and_congr (kr p) Iff.rfl).trans (B.hits q).symm)
  exact B.data.value_mem CM nD (eqQ ▸ supp) (eqK ▸ v)

#print axioms zhu_eval_low_real_cover
end UltimateL.RouteCol
