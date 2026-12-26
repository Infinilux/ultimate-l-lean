import ColumnZhuEvalRankCut

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2600000
include CM

/-- Every fixed standard formula at the distinguished actual rank carrier
is preserved through actual evaluation/collapse, including formulas which
are not bounded until relativized. No full rank-model ZFC claim is used. -/
theorem zhu_actual_eval_rank_truth
    {w H E B F D D' : M.Domain}
    (hw : M.IsOmega w) (htr : M.TransitiveSet H)
    (hn : Nonempty {x // M.mem x H}) (en : Nonempty {x // M.mem x E})
    (EH : M.MemberSubset E H) (wit : ZhuFiniteWitness E H hn)
    (bt : M.TransitiveSet B) (iso : Mc_iso_d E B F)
    (tr : M.TransitiveSet D) (edge : Rd_entry_d D D' F)
    (ne : Nonempty {x // M.mem x D}) (ne' : Nonempty {x // M.mem x D'})
    {n : Nat} (φ : Formula 1 n) (cl : φ.FreeClosed)
    (ρ : Env (rt_model_l D ne) n) (η : Env (rt_model_l D' ne') n)
    (pin : ∀ i,Rd_entry_d (ρ.bound i).val (η.bound i).val F) :
    M.TransitiveSet D' ∧ (Formula.satisfies ρ φ ↔ Formula.satisfies η φ) := by
  have rtruth := zhu_eval_collapse_delta CM hw htr hn en EH wit bt iso
    (Formula.isTransitive (.newest : Term 1)) (by decide) (Formula.isTransitive_delta0 _) (by omega)
    ⟨fun _=>D,fun _=>D⟩ ⟨fun _=>D',fun _=>D'⟩ (fun _=>edge)
  let ψ := lr_rel_m φ .newest (fun i=>.bound i.succ)
  have ctruth := zhu_eval_collapse_delta CM hw htr hn en EH wit bt iso ψ
    (lr_rel_closed_l _ cl _ _ rfl (fun _=>rfl)) (lr_rel_delta_l ..) (by omega)
    ((image_env_l Subtype.val ρ).push D) ((image_env_l Subtype.val η).push D')
    (Fin.cases edge pin)
  exact zhu_rank_cut_delta_receiver CM tr ne ne' φ cl ρ η rtruth ctruth

/-- The same actual finite reflecting rank also transports into the
original capturing hull's genuine transitive collapse. -/
theorem zhu_actual_ground_rank_truth
    {w H c R X d T B F D D' : M.Domain}
    (hw : M.IsOmega w) (htr : M.TransitiveSet H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (hn : Nonempty {x // M.mem x X})
    (bt : M.TransitiveSet B) (iso : Mc_iso_d X B F)
    (tr : M.TransitiveSet D) (edge : Rd_entry_d D D' F)
    (ne : Nonempty {x // M.mem x D}) (ne' : Nonempty {x // M.mem x D'})
    {n : Nat} (φ : Formula 1 n) (cl : φ.FreeClosed)
    (ρ : Env (rt_model_l D ne) n) (η : Env (rt_model_l D' ne') n)
    (pin : ∀ i,Rd_entry_d (ρ.bound i).val (η.bound i).val F) :
    M.TransitiveSet D' ∧ (Formula.satisfies ρ φ ↔ Formula.satisfies η φ) := by
  have rtruth := zhu_ground_collapse_delta CM hw htr model sub elem bt iso
    (Formula.isTransitive (.newest : Term 1)) (by decide) (Formula.isTransitive_delta0 _)
    ⟨fun _=>D,fun _=>D⟩ ⟨fun _=>D',fun _=>D'⟩ (fun _=>edge) hn
  let ψ := lr_rel_m φ .newest (fun i=>.bound i.succ)
  have ctruth := zhu_ground_collapse_delta CM hw htr model sub elem bt iso ψ
    (lr_rel_closed_l _ cl _ _ rfl (fun _=>rfl)) (lr_rel_delta_l ..)
    ((image_env_l Subtype.val ρ).push D) ((image_env_l Subtype.val η).push D')
    (Fin.cases edge pin) hn
  exact zhu_rank_cut_delta_receiver CM tr ne ne' φ cl ρ η rtruth ctruth

#print axioms zhu_actual_eval_rank_truth
#print axioms zhu_actual_ground_rank_truth
end UltimateL.RouteCol
