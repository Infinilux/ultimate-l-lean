import ColumnZhuBackgroundNameRestriction

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3500000

/-- The actual full name valuation table fixes every old ground value.
Proof uses the native ZFC ground to create the actual check-row chart,
then the bounded read into true ambient M and internal membership
induction on that chart. -/
theorem zhu_background_ground_fixed
    {c D T : M.Domain} (source : Smem_d I c D T) (tr : M.TransitiveSet D)
    (NC : (smdl_structure_l I (R:=T) source.1.2.1).Models ZFC)
    {Q R z : (smdl_structure_l I (R:=T) source.1.2.1).Domain} {K : M.Domain}
    (O : Cond_order_d (smdl_structure_l I (R:=T) source.1.2.1) Q R z)
    (gset : Gset_d Q.val R.val z.val D K)
    {A P Y F : M.Domain}
    (names : ∀ t : (smdl_structure_l I (R:=T) source.1.2.1).Domain,M.mem t.val A↔Name_d
      (smdl_structure_l I (R:=T) source.1.2.1) Q t)
    (ed : Nv_edges_d K A P) (ev : Wc_map_d A P Y F)
    (e : (extension_l (smdl_structure_l I (R:=T) source.1.2.1) (ZFC.models_zf_l NC)
      Q R z (fun p=>M.mem p.val K)).Domain→M.Domain)
    (values : ∀ t x,Qval_d (smdl_structure_l I (R:=T) source.1.2.1)
      Q R z (fun p=>M.mem p.val K) t x→Rd_entry_d t.val (e x) F) :
    ∀ a x,Gval_d (smdl_structure_l I (R:=T) source.1.2.1)
      Q R z (fun p=>M.mem p.val K) a x→e x=a.val := by
  let N := smdl_structure_l I (R:=T) source.1.2.1
  let NZ := ZFC.models_zf_l NC
  let J := kp_pair_l (ZF.modelsKP NZ)
  let G : N.Domain→Prop := fun p=>M.mem p.val K
  have g := ((source.generic_code_l I Z.1 tr (ZF.modelsKP NZ) Q R z K).mp gset).2
  intro a x gx
  obtain ⟨b,bg⟩ := g.inhabited
  obtain ⟨D0,aD0,trD0⟩ := ZF.mem_hull_l N NZ J a
  obtain ⟨B0,F0,tab,rr⟩ := zhu_check_rows_exists NC (g.proper b bg).1 trD0
  have fn := tab.1
  obtain ⟨τ,τB,aτ⟩ := fn.2.1 a aD0
  have checkg := zhu_check_rows_certificate NC trD0 tab
  have ck : Check_d N b a τ := ⟨F0,checkg,aτ⟩
  obtain ⟨s,sc,sn,su⟩ := zf_check_l N NZ (g.proper b bg).1 a
  have steq := su τ ck
  subst τ
  obtain ⟨x',sx⟩ := name_value_l (R:=R) (z:=z) (U:=G) sn
  have gx' : Gval_d N Q R z G a x' := ⟨b,s,bg,ck,sx⟩
  have eqx := Gval_d.unique_l O NZ g gx gx'
  have tab' : ZhuCheckRows D0.val b.val B0.val F0.val := by
    let ρ : Env N 4 := ⟨fun i=>[D0,b,B0,F0].get i,fun _=>D0⟩
    have h := (zhu_check_rows_read NZ.1 ρ (.bound (0:Fin 4)) (.bound 1) (.bound 2) (.bound 3)).mpr tab
    exact (zhu_check_rows_read Z.1 (image_env_l Subtype.val ρ) (.bound (0:Fin 4)) (.bound 1) (.bound 2) (.bound 3)).mp
      ((smem_delta_image_l I source tr (zhu_check_rows_delta ..) ρ).mp h)
  have td : M.TransitiveSet D0.val := by
    let ρ : Env N 1 := ⟨fun _=>D0,fun _=>D0⟩
    exact (Formula.satisfies_isTransitive_iff (image_env_l Subtype.val ρ) .newest).mp
      ((smem_delta_image_l I source tr (Formula.isTransitive_delta0 _) ρ).mp
        ((Formula.satisfies_isTransitive_iff ρ .newest).mpr trD0))
  let i : N.Domain→M.Domain := Subtype.val
  have ii : Function.Injective i := fun _ _ eq=>Subtype.ext eq
  have full := smem_full_l I source tr
  have ent := image_entry_iff_l i ii full (KP.exists_pair (ZF.modelsKP NZ)) Z.1
  have mem {u v : N.Domain} := image_member_l i ii full (a:=u) (b:=v)
  have BA : M.MemberSubset B0.val A := by
    intro t tb
    obtain ⟨tN,tB,rfl⟩ := (full B0 t).mp tb
    have ci : ∃ a,N.mem a D0∧Rd_entry_d a tN F0 := (rr tN).mp tB
    obtain ⟨a,aD,aT⟩ := ci
    have check : Check_d N b a tN := ⟨F0,checkg,aT⟩
    obtain ⟨u,uc,un,uu⟩ := zf_check_l N NZ (g.proper b bg).1 a
    exact (names tN).mpr ((uu tN check).symm ▸ un)
  exact eqx.symm ▸ zhu_check_value_actual CM td tab' bg BA ed ev (mem.mpr aD0) ((ent a s F0).mp aτ) (values s x' sx)

#print axioms zhu_background_ground_fixed
end UltimateL.RouteCol
