import ColumnZhuGroundCollapseRead

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3000000
include CM

/-- A fixed finite bounded query in a genuinely transitive evaluation
target has the exact ambient truth at the literal pre-collapse values. -/
theorem zhu_eval_collapse_delta
    {w H E B F : M.Domain} (hw : M.IsOmega w)
    (tr : M.TransitiveSet H) (hn : Nonempty {x // M.mem x H})
    (en : Nonempty {x // M.mem x E}) (EH : M.MemberSubset E H)
    (wit : ZhuFiniteWitness E H hn)
    (bt : M.TransitiveSet B) (iso : Mc_iso_d E B F)
    {n : Nat} (φ : Formula 1 n) (cl : φ.FreeClosed) (db : φ.IsDelta0) (pos : 0<n)
    (ρ η : Env M n) (pin : ∀ i,Rd_entry_d (ρ.bound i) (η.bound i) F) :
    Formula.satisfies ρ φ↔Formula.satisfies η φ := by
  obtain ⟨c,R,sm,rr⟩ := smdl_membership_l I Z (en.elim fun x=>⟨x.val,x.property⟩)
  let hE : Smem_d I c E R := ⟨sm,rr⟩
  obtain ⟨e,S,j,hB,hmap,_,_,_⟩ := mc_smaps_l Z hw iso hE
  let L := smdl_structure_l I (R:=R) hE.1.2.1
  let U := smdl_structure_l I (R:=S) hB.1.2.1
  let ξ : Env L n := ⟨fun i=>⟨ρ.bound i,(iso.function.bound_l (pin i)).1⟩,fun _=>Classical.choice L.nonempty⟩
  let ζ : Env U n := ⟨fun i=>⟨η.bound i,(iso.function.bound_l (pin i)).2⟩,fun _=>Classical.choice U.nonempty⟩
  let ξ' : Env (rt_model_l E en) n := ⟨ξ.bound,ξ.free⟩
  let ξH : Env (rt_model_l H hn) n := image_env_l (fun (a : (rt_model_l E en).Domain)=>
    (⟨a.val,EH _ a.property⟩ : (rt_model_l H hn).Domain)) ξ'
  have left : Formula.satisfies ξ φ↔Formula.satisfies ρ φ :=
    (smem_formula_l I hE en φ ξ').symm.trans
      ((zhu_eval_finite_elementary EH hn en wit φ cl pos ξ').trans
        ((rt_model_delta_l tr hn db ξH).trans (Formula.closed_env_l _ cl rfl)))
  have right : Formula.satisfies ζ φ↔Formula.satisfies η φ :=
    (smem_delta_image_l I hB bt db ζ).trans (Formula.closed_env_l _ cl rfl)
  exact left.symm.trans ((smap_source_l I Z hw hE.1 hB.1 hmap φ cl ξ ζ pin).trans right)

/-- The actual source and target distinguished rank carriers (the old
finite-reflecting Vθ and its image) have literal finite truth comparison.
The target carrier is genuinely transitive, not merely internally
declared to be so. This is the finite-rank receiver needed for fixed GTG. -/
theorem zhu_rank_cut_delta_receiver
    {D D' : M.Domain} (tr : M.TransitiveSet D)
    (ne : Nonempty {x // M.mem x D}) (ne' : Nonempty {x // M.mem x D'})
    {n : Nat} (φ : Formula 1 n) (cl : φ.FreeClosed)
    (ρ : Env (rt_model_l D ne) n) (η : Env (rt_model_l D' ne') n)
    (rankTruth : Formula.satisfies (⟨fun _ : Fin 1=>D,fun _=>D⟩ : Env M 1)
      (Formula.isTransitive .newest) ↔ Formula.satisfies (⟨fun _ : Fin 1=>D',fun _=>D'⟩ : Env M 1)
      (Formula.isTransitive .newest))
    (queryTruth : Formula.satisfies ((image_env_l Subtype.val ρ).push D)
      (lr_rel_m φ .newest (fun i=>.bound i.succ)) ↔
      Formula.satisfies ((image_env_l Subtype.val η).push D')
      (lr_rel_m φ .newest (fun i=>.bound i.succ))) :
    M.TransitiveSet D' ∧ (Formula.satisfies ρ φ↔Formula.satisfies η φ) := by
  have tr' := (Formula.satisfies_isTransitive_iff (⟨fun _ : Fin 1=>D',fun _=>D'⟩ : Env M 1) .newest).mp
    (rankTruth.mp ((Formula.satisfies_isTransitive_iff (⟨fun _ : Fin 1=>D,fun _=>D⟩ : Env M 1) .newest).mpr tr))
  exact ⟨tr',((vp_rt_rel_read CM tr ne φ cl ρ ((image_env_l Subtype.val ρ).push D) .newest
    (fun i=>.bound i.succ) rfl (fun i=>rfl)).symm.trans
      (queryTruth.trans (vp_rt_rel_read CM tr' ne' φ cl η ((image_env_l Subtype.val η).push D') .newest
        (fun i=>.bound i.succ) rfl (fun i=>rfl))))⟩

#print axioms zhu_eval_collapse_delta
#print axioms zhu_rank_cut_delta_receiver
end UltimateL.RouteCol
