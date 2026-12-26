import ColumnZhuGroundVoteExact

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3200000

/-- The actual finite reflecting source rank supplies the exact old
nice name in its literal transitive ground image. Both name and support
are members of that actual rank, not just externally constructible. -/
theorem zhu_rank_nice_name
    {w H c R X d T B F D D' : M.Domain}
    (hw : M.IsOmega w) (htr : M.TransitiveSet H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (hn : Nonempty {x // M.mem x X})
    (bt : M.TransitiveSet B) (iso : Mc_iso_d X B F)
    (tr : M.TransitiveSet D) (edge : Rd_entry_d D D' F)
    (ne : Nonempty {x // M.mem x D}) (ne' : Nonempty {x // M.mem x D'})
    (reflects : Lr_reflect_d zhuNiceVoteExistFormula D)
    {Q a A P V Q' a' A' P' V' : M.Domain}
    (qD : M.mem Q D) (aD : M.mem a D) (AD : M.mem A D) (PD : M.mem P D) (VD : M.mem V D)
    (qD' : M.mem Q' D') (aD' : M.mem a' D') (AD' : M.mem A' D') (PD' : M.mem P' D') (VD' : M.mem V' D')
    (qe : Rd_entry_d Q Q' F) (ae : Rd_entry_d a a' F) (Ae : Rd_entry_d A A' F)
    (Pe : Rd_entry_d P P' F) (Ve : Rd_entry_d V V' F)
    (aQ' : M.mem a' Q') (atr' : M.TransitiveSet A') :
    ∃ C J τ S,M.mem C D'∧M.mem J D'∧M.mem τ D'∧M.mem S D'∧
      ZhuNiceVoteFrame Q' a' A' P' V' C J τ S := by
  let N := rt_model_l D ne
  let N' := rt_model_l D' ne'
  let v : Fin 5→N.Domain := fun i=>[⟨Q,qD⟩,⟨a,aD⟩,⟨A,AD⟩,⟨P,PD⟩,⟨V,VD⟩].get i
  let v' : Fin 5→N'.Domain := fun i=>[⟨Q',qD'⟩,⟨a',aD'⟩,⟨A',AD'⟩,⟨P',PD'⟩,⟨V',VD'⟩].get i
  let ρ : Env N 5 := ⟨v,fun _=>v 0⟩
  let η : Env N' 5 := ⟨v',fun _=>v' 0⟩
  let ρM := image_env_l (fun (x : N.Domain)=>x.val) ρ
  have ptrue : Formula.satisfies ρM zhuNiceVoteExistFormula :=
    (zhu_nice_vote_exist_read CM ρM (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>Fin.elim0 i))))))).mpr
      (fun ⟨aq,trA⟩=>zhu_nice_vote_frame_exists CM aq trA)
  have srank : Formula.satisfies ρ zhuNiceVoteExistFormula :=
    (vp_rt_rel_read CM tr ne zhuNiceVoteExistFormula zhu_nice_vote_exist_closed ρ (ρM.push D)
      .newest (fun i=>.bound i.succ) rfl (fun _=>rfl)).mp
        ((reflects ρM (fun i=>(v i).property)).mp ptrue)
  obtain ⟨tr',same⟩ := zhu_actual_ground_rank_truth CM hw htr model sub elem hn bt iso tr edge ne ne'
    zhuNiceVoteExistFormula zhu_nice_vote_exist_closed ρ η
    (Fin.cases qe (Fin.cases ae (Fin.cases Ae (Fin.cases Pe (Fin.cases Ve (fun i=>Fin.elim0 i))))))
  have truth := same.mp srank
  simp only [zhuNiceVoteExistFormula,Formula.satisfies_imp_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff,Formula.satisfies_isTransitive_iff,Formula.satisfies_exists_iff] at truth
  have tA : N'.TransitiveSet (v' 2) := fun x xa y yx=>atr' x.val xa y.val yx
  obtain ⟨C,J,τ,S,fr⟩ := truth ⟨aQ',tA⟩
  let θ := (((η.push C).push J).push τ).push S
  have ff : Formula.satisfies θ (zhu_nice_vote_frame_m (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
      (.bound 3) (.bound 2) (.bound 1) .newest) := fr
  have out := (rt_model_delta_l tr' ne' (zhu_nice_vote_frame_delta ..) θ).mp ff
  have native := (zhu_nice_vote_frame_read Z.1 (image_env_l Subtype.val θ)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 3) (.bound 2) (.bound 1) .newest).mp out
  exact ⟨C.val,J.val,τ.val,S.val,C.property,J.property,τ.property,S.property,native⟩

#print axioms zhu_rank_nice_name
end UltimateL.RouteCol
