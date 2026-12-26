import UBScaleComparisonTower
import YesMetaZFC.Model.SetTheory.Reflection.ReflectedSeed
import YesMetaZFC.SetTheory.InaccessibleHierarchy

/-! Bounded reflected shell for Steel 4.2, without pretending that
finite reflection gives a ZFC model. Generalizes the existing countable
rf_hull to an arbitrary κ-small transitive seed below the tower Woodin. -/
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

structure SmallReflectedShell (w T κ δ Vδ : M.Domain) (Φ : List Lr_formula)
    {n} (v : Fin n → M.Domain) (α V d S P c R π : M.Domain) : Prop where
  rank : V_d I α V
  limit : M.IsLimitOrdinal α
  reflect : ∀ q ∈ Φ, Lr_reflect_d q.2.val V
  target : Smem_d I d V S
  model : Smem_d I c P R
  transitive : M.TransitiveSet P
  small : M.CardinalLessOrEqual I P κ
  towerRank : M.mem P Vδ
  map : Smap_d I w c d P V π
  seed : M.MemberSubset T P
  fixed : ∀ x, M.mem x T → Rd_entry_d x x π
  params : ∀ i, ∃ x, Rd_entry_d x (v i) π

include C in
theorem bounded_reflected_shell {w T κ δ Vδ : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w κ)
    (trans : M.TransitiveSet T) (small : M.CardinalLessOrEqual I T κ)
    (κδ : M.mem κ δ) (wδ : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (strong : M.IsStrongLimitCardinal I δ)
    (rank : V_d I δ Vδ)
    (Φ : List Lr_formula) {n} (v : Fin n → M.Domain) :
    ∃ α V d S P c R π, SmallReflectedShell C w T κ δ Vδ Φ v α V d S P c R π := by
  obtain ⟨B,fin,params⟩ := ZF.finite_params_l I Z hw v
  obtain ⟨A,union⟩ := KP.exists_unionOfTwo K T B
  obtain ⟨f,ff⟩ := ZF.finite_countable_l I Z hw fin
  obtain ⟨g,gg⟩ := inf.2
  have bκ := ZF.exists_compositionInjection Z I ff gg
  have aκ := ZF.infinite_union_two_l I Z hw inf small bκ union
  obtain ⟨α,V,rV,lim,hA,refl⟩ := ZF.lr_finite_l I Z Φ A
  have vt := v_transitive_l I rV
  obtain ⟨d,S,mdl,rel⟩ := smdl_membership_l I Z ⟨A,hA⟩
  have tgt : Smem_d I d V S := ⟨mdl,rel⟩
  obtain ⟨X,d₀,S₀,sub,cover,bound,elem⟩ :=
    selem_hull_bound_l I C hw inf mdl (vt A hA) aκ
  obtain ⟨P,F,π,c,R,pt,iso,bj,inverse,model,map⟩ :=
    selem_collapse_l Z hw vt tgt sub elem
  have preimage x (hx : M.mem x A) : ∃ y, Rd_entry_d y x π := by
    obtain ⟨y,_,xy⟩ := iso.function.2.1 x (cover x hx)
    exact ⟨y,(inverse x y).mpr xy⟩
  have seed x (hx : M.mem x T) := preimage x ((union x).mpr (.inl hx))
  obtain ⟨inside,fixed⟩ := mem_embedding_fixed_l Z pt map.1
    (fun _ _ _ _ hx hy => map.member_l I Z hw model tgt hx hy) trans seed
  obtain ⟨j,jf⟩ := bound
  have pκ := ZF.exists_compositionInjection Z I bj.1 jf
  have hereditary := ZFC.inaccessible_hereditary_l I C hw wδ reg strong rank
  have pV : M.mem P Vδ := (hereditary P).mpr
    (ZF.hmem_of_subset_l I Z reg.isLimitOrdinal pt (fun _ h => h) κδ pκ)
  exact ⟨α,V,d,S,P,c,R,π,rV,lim,refl,tgt,model,pt,pκ,pV,map,inside,fixed,
    fun i => preimage (v i) ((union (v i)).mpr (.inr ((params (v i)).mpr ⟨i,rfl⟩)))⟩

include C in
theorem SmallReflectedShell.formula_l {w T κ δ Vδ α V d S P c R π : M.Domain}
    {Φ : List Lr_formula} {n} {v : Fin n → M.Domain}
    (h : SmallReflectedShell C w T κ δ Vδ Φ v α V d S P c R π)
    (hw : M.IsOmega w) {m} (φ : Formula 1 m) (hc : φ.FreeClosed) (mem : (⟨m,φ,hc⟩ : Lr_formula) ∈ Φ)
    (ρ : Env (smdl_structure_l I (R := R) h.model.1.2.1) m) (η : Env M m)
    (images : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i) π) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  let N := smdl_structure_l I (R := S) h.target.1.2.1
  obtain ⟨z,hz⟩ := h.target.1.2.1
  let θ : Env N m := ⟨fun i => ⟨η.bound i,h.map.1.1.output_mem_of_pairMember (images i)⟩,fun _ => ⟨z,hz⟩⟩
  have tr := smap_source_l I Z hw h.model.1 h.target.1 h.map φ hc ρ θ images
  have read := lr_rel_decode_l I h.target.1 h.target.2 (v_transitive_l I h.rank) φ hc θ
    (η.push V) .newest (fun i => .bound i.succ) rfl (fun _ => rfl)
  exact tr.trans (read.symm.trans (h.reflect ⟨m,φ,hc⟩ mem η
    (fun i => h.map.1.1.output_mem_of_pairMember (images i))).symm)

#print axioms bounded_reflected_shell
#print axioms SmallReflectedShell.formula_l
end UltimateL.HODSeat.UBScaleSource

