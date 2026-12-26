import ColumnZhuQueryOrdinalTrees
import YesMetaZFC.SetTheory.Stationary.CountableSharpGoodClubInstance
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4500000

/-- The small source for the fixed continuation packet. The actual
high packed parameter is included by one name in an elementary hull;
its collapse is not assumed fixed. The entire bounded forcing/name
universe is fixed literally. This requires a genuinely inaccessible
upper rank containing the packet, not unbounded reflection alone. -/
theorem vp_fixed_query_small_source {w χ δ m Vχ Vδ Vm a : M.Domain}
    (hw:M.IsOmega w)
    (wχ:M.mem w χ) (regχ:M.IsRegularCardinal I χ) (strχ:M.IsStrongLimitCardinal I χ)
    (χδ:M.mem χ δ) (cardδ:M.IsCardinal I δ)
    (δm:M.mem δ m) (regm:M.IsRegularCardinal I m) (strm:M.IsStrongLimitCardinal I m)
    (rχ:V_d I χ Vχ) (rδ:V_d I δ Vδ) (rm:V_d I m Vm)
    (aM:M.mem a Vm):
    ∃ X c R d S j a₀, M.mem X Vδ ∧ M.TransitiveSet X ∧ Smem_d I c X R ∧ Smem_d I d Vm S ∧
      Zc_model_d I w c X R ∧ Zc_model_d I w d Vm S ∧ Smap_d I w c d X Vm j ∧
      M.MemberSubset Vχ X ∧ M.mem χ X ∧ M.mem Vχ X ∧ M.mem w X ∧ M.mem a₀ X ∧
      (∀ x,M.mem x Vχ→Rd_entry_d x x j)∧Rd_entry_d χ χ j∧Rd_entry_d Vχ Vχ j∧Rd_entry_d a₀ a j∧
      Vr_d X χ Vχ := by
  have χm := regm.isCardinal.1.transitive δ δm χ χδ
  have wm := regm.isCardinal.1.transitive χ χm w wχ
  have χW := ZF.v_ordinal_mem_l I Z rm χm
  have low := ZF.v_mono_l I Z rχ rm (regm.isCardinal.1.transitive.memberSubset χm)
  obtain_dep ⟨f,bij⟩ := ZFC.inaccessible_enumeration_l I CM hw wχ regχ strχ rχ
  obtain_dep ⟨g,inv,_⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  have inf : M.IsInfiniteCardinal I w χ := ⟨regχ.isCardinal,
    ZF.exists_inclusionInjection Z I (regχ.isCardinal.1.transitive.memberSubset wχ)⟩
  obtain ⟨V₀,ins₀⟩ := KP.exists_insert (ZF.modelsKP Z) Vχ χ
  obtain ⟨V₁,ins₁⟩ := KP.exists_insert (ZF.modelsKP Z) V₀ Vχ
  obtain_dep ⟨A,ins⟩ := KP.exists_insert (ZF.modelsKP Z) V₁ a
  have size := ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf
    (ZF.infinite_insert_l I Z hw inf ⟨g,inv.1⟩ ins₀) ins₁) ins
  have vW := ZF.v_mem_l I Z rχ rm χm
  have subset : M.MemberSubset A Vm := fun x h => ((ins x).mp h).elim
    (fun h => ((ins₁ x).mp h).elim
      (fun h => ((ins₀ x).mp h).elim (low x) (fun e => e.symm ▸ χW)) (fun e => e.symm ▸ vW))
    (fun e => e.symm ▸ aM)
  obtain_dep ⟨d,RW,dst,theory⟩ := zc_inaccessible_l CM hw wm regm strm rm
  obtain_dep ⟨Y,dY,RY,sy,subY,yχ,elem⟩ := selem_hull_bound_l I CM hw inf dst.1 subset size
  obtain_dep ⟨X,F,j,c,RX,tr,iso,jbij,read,src,map⟩ :=
    selem_collapse_l Z hw (v_transitive_l I rm) dst sy elem
  have zj := theory.pull_l Z hw src.1 map
  have trans₀ : M.TransitiveSet V₀ := fun a ha b hb => (ins₀ b).mpr (.inl
    (((ins₀ a).mp ha).elim (fun h => v_transitive_l I rχ a h b hb)
      (fun e => ZF.v_ordinal_mem_l I Z rχ (e ▸ hb))))
  have trans : M.TransitiveSet V₁ := fun a ha b hb => (ins₁ b).mpr (.inl
    (((ins₁ a).mp ha).elim (fun h => trans₀ a h b hb) (fun e => (ins₀ b).mpr (.inl (e ▸ hb)))))
  have ⟨lowX,fix⟩ := mem_embedding_fixed_l Z tr jbij.1
    (fun a b x y ax by₀ => (iso.member x y a b ((read x a).mp ax) ((read y b).mp by₀)).symm)
    trans (fun x hx => (jbij.2 x (subY x ((ins x).mpr (.inl hx)))).imp fun _ h => h.2)
  have v₁ x (hx : M.mem x Vχ) := (ins₁ x).mpr (.inl ((ins₀ x).mpr (.inl hx)))
  have χ₁ := (ins₁ χ).mpr (.inl ((ins₀ χ).mpr (.inr rfl)))
  have V₁mem := (ins₁ Vχ).mpr (.inr rfl)
  have xv : M.MemberSubset Vχ X := fun x h => lowX x (v₁ x h)
  have χx := lowX χ χ₁
  have Vx := lowX Vχ V₁mem
  have wx := xv w (ZF.v_ordinal_mem_l I Z rχ wχ)
  obtain_dep ⟨C,F,CW,FW,history,_⟩ := vr_source_l Z rm regm.isLimitOrdinal χm rχ
  have relW : Vr_d Vm χ Vχ := ⟨C,F,CW,FW,fun t _ => history t⟩
  have rr := (rr_rank_mem_l I (ZF.modelsKP Z) dst (v_transitive_l I rm) χW vW).mpr relW
  have move := ((rr_rank_truth_l I).mp rr).pull_l I Z hw src.1 dst.1 map
    (v := Fin.cases Vχ (fun _ : Fin 1 => χ)) (by simp -implicitDefEqProofs) (Fin.cases (fix Vχ V₁mem) (fun _ => fix χ χ₁))
  have relX := (rr_rank_mem_l I (ZF.modelsKP Z) src tr χx Vx).mp ((rr_rank_truth_l I).mpr move)
  have aY := subY a ((ins a).mpr (.inr rfl))
  obtain_dep ⟨a₀,ax,entry⟩ := jbij.2 a aY
  obtain_dep ⟨e,ei⟩ := yχ
  have xχ := ZF.exists_compositionInjection Z I jbij.1 ei
  have xV := ZF.rk_transitive_mem_l I Z tr cardδ χδ xχ rδ
  exact_pack ⟨X,c,RX,d,RW,j,a₀,xV,tr,src,dst,zj,theory,map,xv,χx,Vx,wx,ax,
    fun x h=>fix x (v₁ x h),fix χ χ₁,fix Vχ V₁mem,entry,relX⟩

#print axioms vp_fixed_query_small_source
end YesMetaZFC.SetTheory.Stationary
