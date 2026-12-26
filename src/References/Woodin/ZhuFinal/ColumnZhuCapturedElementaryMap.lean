import ColumnZhuBadGenericGlobal
import YesMetaZFC.Model.SetTheory.ProjectEmbedding

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6500000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- Restrict the actual old small-source elementary map to a capture,
then collapse both ends. Each finite query is reflected through the
same original capture.  This is not a full map on any generic model
and does not identify the old high deck with its moved image. -/
theorem zhu_captured_elementary_map
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {X Y B D j : M.Domain} (xt : M.TransitiveSet X) (yt : M.TransitiveSet Y)
    (xn : Nonempty {x // M.mem x X}) (yn : Nonempty {y // M.mem y Y})
    (bn : Nonempty {x // M.mem x B}) (dn : Nonempty {x // M.mem x D})
    (xe : Rd_entry_d X B S.F0) (ye : Rd_entry_d Y D S.F0)
    (jX : M.mem j S.X) (jf : Fn0_d X Y j)
    (f : (rt_model_l X xn).Domain→(rt_model_l Y yn).Domain)
    (el : Pe_d f) (rows : ∀x,Rd_entry_d x.val (f x).val j) :
    ∃ g : (rt_model_l B bn).Domain→(rt_model_l D dn).Domain,
      Pe_d g ∧ ∀ (x : (rt_model_l X xn).Domain) (p : (rt_model_l B bn).Domain),
        Rd_entry_d x.val p.val S.F0→Rd_entry_d (f x).val (g p).val S.F0 := by
  let X₀ := rt_model_l X xn
  let Y₀ := rt_model_l Y yn
  let B₀ := rt_model_l B bn
  let D₀ := rt_model_l D dn
  let hn : Nonempty {z // M.mem z S.X} := ⟨⟨w,S.omegaIn⟩⟩
  have ht := ZF.h_transitive_l I Z S.hereditary
  have pull (p:B₀.Domain) : ∃x:X₀.Domain,Rd_entry_d x.val p.val S.F0 := by
    obtain ⟨x,edge⟩ := S.F0iso.onto p.val (S.W0tr _ (S.F0iso.function.bound_l xe).2 _ p.property)
    exact ⟨⟨x,(S.F0iso.member x X p.val B edge xe).mpr p.property⟩,edge⟩
  let orig : B₀.Domain→X₀.Domain := fun p=>Classical.choose (pull p)
  have back p : Rd_entry_d (orig p).val p.val S.F0 := Classical.choose_spec (pull p)
  have out (p:B₀.Domain) : ∃q:D₀.Domain,Rd_entry_d (f (orig p)).val q.val S.F0 := by
    have fx := mh_function_value_mem_l Z hw ht S.model S.sub S.elem jX
      (S.F0iso.function.bound_l (back p)).1 jf (rows (orig p))
    obtain ⟨q,_,edge⟩ := S.F0iso.function.2.1 (f (orig p)).val fx
    exact ⟨⟨q,(S.F0iso.member _ Y q D edge ye).mp (f (orig p)).property⟩,edge⟩
  let g : B₀.Domain→D₀.Domain := fun p=>Classical.choose (out p)
  have rg p : Rd_entry_d (f (orig p)).val (g p).val S.F0 := Classical.choose_spec (out p)
  refine ⟨g,?_,?_⟩
  · intro n φ cl ρ
    let ξ : Env X₀ n := image_env_l orig ρ
    let ξ' : Env Y₀ n := image_env_l f ξ
    have t0 := (zhu_actual_ground_rank_truth CM hw ht S.model S.sub S.elem hn S.W0tr S.F0iso
      xt xe xn bn φ cl ξ ρ (fun i=>back (ρ.bound i))).2
    have t1 := (zhu_actual_ground_rank_truth CM hw ht S.model S.sub S.elem hn S.W0tr S.F0iso
      yt ye yn dn φ cl ξ' (image_env_l g ρ) (fun i=>rg (ρ.bound i))).2
    exact t0.symm.trans ((el φ cl ξ).trans t1)
  · intro x p xp
    have eq : orig p=x := Subtype.ext (S.F0iso.injective (orig p).val x.val p.val (back p) xp)
    exact eq ▸ rg p

#print axioms zhu_captured_elementary_map
end UltimateL.RouteCol
