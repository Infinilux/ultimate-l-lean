import ColumnZhuEvalElementary
import YesMetaZFC.SetTheory.Collapse.Mostowski

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2800000

/-- A genuine actual transitive evaluation target. Its underlying set and
collapse graph are obtained from the old captured hull, not a presumed
well-founded raw tower or a nonstandard compactness model. -/
theorem zhu_eval_collapse
    {w χ H c R X d T G : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (wX : M.mem w X)
    (gsub : M.MemberSubset G X)
    (nonempty : ∃ a,M.mem a G)
    (hit : ∀ a,M.mem a G→∃ t,M.mem t a∧Ch_hit_d a X t)
    (dir : ∀ a b,M.mem a G→M.mem b G→∃ e,M.mem e G∧
      (∃ t,M.mem t e∧Ch_hit_d e X t)∧Ft_le_d e a∧Ft_le_d e b) :
    ∃ E B F,
      (∀ y,M.mem y E↔ZhuEvalValue X G y) ∧ M.MemberSubset X E ∧
      M.MemberSubset E H ∧ M.TransitiveSet B ∧ Mc_iso_d E B F ∧
      ZhuFiniteWitness E H ⟨⟨w,sub.subset _ wX⟩⟩ := by
  let tr := ZF.h_transitive_l I Z hH
  let hn : Nonempty {x // M.mem x H} := ⟨⟨w,sub.subset _ wX⟩⟩
  obtain ⟨E,EH,er⟩ := zhu_eval_domain_exists Z tr sub.subset (X:=X) (G:=G)
  obtain ⟨a,aG⟩ := nonempty
  obtain ⟨t,ta,ht⟩ := hit a aG
  have XE : M.MemberSubset X E := fun x hx=>(er x).mpr
    (zhu_eval_constant CM hw reg above hH model sub elem aG (gsub a aG) ta ht hx)
  have wit : ZhuFiniteWitness E H hn := by
    intro n φ ρ ie ex
    obtain ⟨y,yG,hy⟩ := zhu_eval_finite_witness CM hw reg above hH model sub elem gsub dir hn φ ρ
      (fun i=>(er _).mp (ie i)) ex
    exact ⟨y,(er _).mpr yG,hy⟩
  have ext := zhu_finite_witness_ext Z.1 tr EH hn wit
  obtain ⟨B,F,Btr,iso,_⟩ := mc_collapse_l (ZF.models_kpi_l Z) ext
  exact ⟨E,B,F,er,XE,EH,Btr,iso,wit⟩

/-- Both actual evaluation sets are elementary in the same Hχ.
A nested pair has exact finite elementary inclusion: no general
comparison of two separate ultrapowers is assumed. -/
theorem zhu_eval_nested_truth {E E' H : M.Domain}
    (ee : M.MemberSubset E E') (eh : M.MemberSubset E H) (e'h : M.MemberSubset E' H)
    (hn : Nonempty {x // M.mem x H}) (en : Nonempty {x // M.mem x E})
    (en' : Nonempty {x // M.mem x E'})
    (wit : ZhuFiniteWitness E H hn) (wit' : ZhuFiniteWitness E' H hn)
    {n : Nat} (φ : Formula 1 n) (cl : φ.FreeClosed) (pos : 0<n)
    (ρ : Env (rt_model_l E en) n) :
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l (N:=rt_model_l E' en')
      (fun (a : (rt_model_l E en).Domain)=>
        (⟨a.val,ee _ a.property⟩ : (rt_model_l E' en').Domain)) ρ) φ := by
  exact (zhu_eval_finite_elementary eh hn en wit φ cl pos ρ).trans
    (zhu_eval_finite_elementary e'h hn en' wit' φ cl pos
      (image_env_l (N:=rt_model_l E' en') (fun (a : (rt_model_l E en).Domain)=>
        (⟨a.val,ee _ a.property⟩ : (rt_model_l E' en').Domain)) ρ)).symm

#print axioms zhu_eval_collapse
#print axioms zhu_eval_nested_truth
end UltimateL.RouteCol
