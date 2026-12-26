import ColumnZhuCapturedBadMarked

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4600000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- Select the two actual witnesses of a fixed reflected formula in the
evaluated hull.  The witness formula is read back in the ORIGINAL
ambient model, not merely in the collapsed evaluated rank. -/
theorem zhu_eval_reflected_pair
    (S : ZhuFiniteAdequateCapture CM w η C A Φ)
    {n : Nat} (ψ : Formula 1 (n+2)) (cl : ψ.FreeClosed)
    (ref₀ : Lr_reflect_d (.existsE (.existsE ψ)) S.rankCarrier)
    (ref₁ : Lr_reflect_d ψ S.rankCarrier)
    (ρ : Env M n) (inE : ∀i,M.mem (ρ.bound i) S.E)
    (inV : ∀i,M.mem (ρ.bound i) S.rankCarrier)
    (hit : ∃a b,Formula.satisfies ((ρ.push a).push b) ψ) :
    ∃a b,M.mem a S.E∧M.mem b S.E∧
      Formula.satisfies ((ρ.push a).push b) ψ := by
  let D := S.rankCarrier
  let Hn : Nonempty {x // M.mem x S.H} := ⟨⟨w,S.sub.subset _ S.omegaIn⟩⟩
  let En : Nonempty {x // M.mem x S.E} := ⟨⟨w,S.XE _ S.omegaIn⟩⟩
  let H := rt_model_l S.H Hn
  let E := rt_model_l S.E En
  let e : E.Domain→H.Domain := fun a=>⟨a.val,S.EH _ a.property⟩
  let k : H.Domain→M.Domain := Subtype.val
  have dE : M.mem D S.E := S.XE _ S.rankIn
  let rE : Env E n := ⟨fun i=>⟨ρ.bound i,inE i⟩,fun _=>⟨w,S.XE _ S.omegaIn⟩⟩
  let d : E.Domain := ⟨D,dE⟩
  let ζ := rE.push d
  let φ : Formula 1 n := .existsE (.existsE ψ)
  have fc : φ.FreeClosed := cl
  let rel : Formula 1 (n+1) := lr_rel_m φ .newest (fun i=>.bound i.succ)
  have rc : rel.FreeClosed := lr_rel_closed_l _ fc _ _ rfl (fun _=>rfl)
  have db : rel.IsDelta0 := lr_rel_delta_l ..
  have tr := ZF.h_transitive_l I Z S.hereditary
  have truth : Formula.satisfies ρ φ :=
    (Formula.satisfies_exists_iff _ _).mpr (hit.imp fun a h=>(Formula.satisfies_exists_iff _ _).mpr h)
  have top : Formula.satisfies (ρ.push D) rel := (ref₀ ρ inV).mp truth
  have top' : Formula.satisfies (image_env_l k (image_env_l e ζ)) rel :=
    (Formula.closed_env_l _ rc (by
      funext i
      exact Fin.cases rfl (fun _=>rfl) i)).mp top
  have hh : Formula.satisfies (image_env_l e ζ) rel := (rt_model_delta_l tr Hn db _).mpr top'
  have ee : Formula.satisfies ζ rel :=
    (zhu_eval_finite_elementary S.EH Hn En S.witness rel rc (by omega) ζ).mpr hh
  let v₀ : Fin (n+1)→Term (n+2) := Fin.cases .newest (fun i=>(Term.bound i.succ).weaken)
  let v : Fin (n+2)→Term (n+3) := Fin.cases .newest (fun i=>(v₀ i).weaken)
  let tail : Formula 1 (n+3) := lr_rel_m ψ (.bound 2) v
  have tc : tail.FreeClosed := lr_rel_closed_l _ cl _ _ rfl
    (Fin.cases rfl (Fin.cases rfl (fun _=>rfl)))
  have td : tail.IsDelta0 := lr_rel_delta_l ..
  change Formula.satisfies ζ (.existsMem .newest (.existsMem (.bound 1) tail)) at ee
  obtain ⟨a,ad,ex⟩ := (Formula.satisfies_existsMem_iff ζ _ _).mp ee
  obtain ⟨b,bd,ev⟩ := (Formula.satisfies_existsMem_iff (ζ.push a) _ _).mp ex
  have h₂ := (zhu_eval_finite_elementary S.EH Hn En S.witness tail tc (by omega) ((ζ.push a).push b)).mp ev
  have ambient := (rt_model_delta_l tr Hn td _).mp h₂
  let ρ' := (ρ.push a.val).push b.val
  have R₁ : Formula.satisfies (ρ'.push D) (lr_rel_m ψ .newest (fun i=>.bound i.succ)) := by
    apply (lr_rel_open_sat_l ψ _ _ _).mpr
    have h := (lr_rel_open_sat_l ψ (image_env_l k (image_env_l e ((ζ.push a).push b))) v (.bound 2)).mp ambient
    have eq : (fun i => (v i).eval (image_env_l k (image_env_l e ((ζ.push a).push b)))) = ρ'.bound := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (fun _=>rfl)) i
    -- The relative formula is closed, so its free environment is immaterial.
    rw [eq] at h
    let ρ'' : Env M (n+2) := ⟨ρ'.bound,(image_env_l k (image_env_l e ((ζ.push a).push b))).free⟩
    have h' : Formula.satisfies (ρ''.push D) (lr_rel_m ψ .newest (fun i=>.bound i.succ)) :=
      (lr_rel_open_sat_l ψ _ _ _).mpr h
    have h'' := (Formula.closed_env_l _ (lr_rel_closed_l _ cl _ _ rfl (fun _=>rfl)) (show (ρ''.push D).bound=(ρ'.push D).bound from rfl)).mp h'
    exact (lr_rel_open_sat_l ψ _ _ _).mp h''
  have bad := (ref₁ ρ' (Fin.cases bd (Fin.cases ad inV))).mpr R₁
  exact ⟨a.val,b.val,a.property,b.property,bad⟩

#print axioms zhu_eval_reflected_pair
end UltimateL.RouteCol
