import UltimateL_WoodinIssue30BadSet

/-!
# Issue 30: a stationary set of failures gives a genuine bad point

Apply the countable stationary tower to the actual failure set.
At its seed the collapse is the original X, and the forcing, order
and name are the original P,V,σ, *not* j(P), j(V), j(σ). In contrast
the set tested at that point is j(A). No well-foundedness of the
ambient universe is used, and the tower collapse is constructed.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_option maxHeartbeats 1800000 in
theorem issue30_failure_at_seed
    {w δ W Q T X P V σ A S : M.Domain}
    (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ W)
    (carrier : Ct_carrier_d I w W Q)
    (order : ∀ a b, Entry_d M a b T ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d a b)
    (xW : M.mem X W) (trans : M.TransitiveSet X) (un : M.IsUnionOf X S)
    (px : M.mem P X) (vx : M.mem V X) (sx : M.mem σ X)
    (bad : ∀ Y, M.mem Y S → Issue30Bad C w X P V σ A Y)
    {G : M.Domain → Prop} (g : Generic_d M Q T Q G) (gs : G S) :
    let E := extension_l M Z Q T Q G
    let N := ft_structure_l Z order g
    ∃ i : M.Domain → E.Domain, ∃ π : N.Domain → E.Domain,
      Function.Injective i ∧ (∀ d y, E.mem y (i d) ↔ ∃ x, M.mem x d ∧ i x = y) ∧
      (∀ d t, Check_d M S d t → Qval_d M Q T Q G t (i d)) ∧
      (∀ d, Gval_d M Q T Q G d (i d)) ∧
      Function.Injective π ∧ (∀ d y, E.mem y (π d) ↔ ∃ x, N.mem x d ∧ π x = y) ∧
      (∀ d, Ct_copy_d C order g i d (π d)) ∧
      ∃ B p t s a : N.Domain, N.TransitiveSet B ∧ N.mem p B ∧ N.mem t B ∧ N.mem s B ∧
        π B = i X ∧ π p = i P ∧ π t = i V ∧ π s = i σ ∧
        Ft_image_d Z order g A a ∧ Issue30Mismatch B p t s a := by
  let E := extension_l M Z Q T Q G
  let N := ft_structure_l Z order g
  let ref := carrier.refines_l I
  have CN := ft_models_zfc_l C hw rank ref order g
  let ZN := ZFC.models_zf_l CN
  let O := ct_order_l Z carrier order
  obtain ⟨i,ic,ifull,ii⟩ := check_map_l O Z g gs
  have ig d := (gval_check_map_l O Z g gs i ic d (i d)).mpr rfl
  obtain ⟨π,pi,pf,copies,_⟩ := ct_reals_l C hw wd rank carrier order g i ii ifull ig
  obtain ⟨seed,B,F,_,tr,iso,be,_,_,fixed,select⟩ :=
    ct_seed_collapse_l C hw wd rank carrier order g i ii ifull ig π pi pf copies xW trans
  obtain ⟨J,ij⟩ := ft_image_total_l Z order g S
  have sj := (select S (g.proper S gs).1 un J ij).mpr gs
  obtain ⟨w₀,wi⟩ := ft_image_total_l Z order g w
  obtain ⟨X₀,xi⟩ := ft_image_total_l Z order g X
  obtain ⟨P₀,qi⟩ := ft_image_total_l Z order g P
  obtain ⟨V₀,vi⟩ := ft_image_total_l Z order g V
  obtain ⟨σ₀,si⟩ := ft_image_total_l Z order g σ
  obtain ⟨a,ai⟩ := ft_image_total_l Z order g A
  let ρ : Env M 7 := ⟨fun i => [w,X,P,V,σ,A,S].get i,fun _ => X⟩
  let η : Env N 7 := ⟨fun i => [w₀,X₀,P₀,V₀,σ₀,a,J].get i,fun _ => X₀⟩
  let ψ := Formula.forallMem (.bound (6 : Fin 7)) (issue30Bad_m
    (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest)
  have cl : ψ.FreeClosed := ⟨⟨rfl,rfl⟩,issue30Bad_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl⟩
  have images : ∀ i, Ft_image_d Z order g (ρ.bound i) (η.bound i) :=
    Fin.cases wi (Fin.cases xi (Fin.cases qi (Fin.cases vi (Fin.cases si
      (Fin.cases ai (Fin.cases ij (fun k => Fin.elim0 k)))))))
  have gp : Formula.satisfies ρ ψ := (Formula.satisfies_forallMem_iff ρ _ _).mpr
    (fun x hx => (issue30Bad_sat_l C (ρ.push x) ..).mpr (bad x hx))
  have np := (ft_project_elementary_l C hw rank ref order g ψ cl ρ η images).mpr gp
  have sb : Issue30Bad CN w₀ X₀ P₀ V₀ σ₀ a seed :=
    (issue30Bad_sat_l CN (η.push seed) ..).mp ((Formula.satisfies_forallMem_iff η _ _).mp np seed sj)
  obtain ⟨_,_,B',F',p,t,s,⟨tr',iso'⟩,pp,vt,ss,mismatch⟩ := sb
  obtain ⟨rfl,rfl⟩ := mc_map_unique_l (ZF.models_kpi_l ZN) iso.toMc_map_d iso'.toMc_map_d tr tr'
  have points (d : M.Domain) (hd : G d) : ∃ z, M.mem z d := by
    obtain ⟨_,_,_,_,stat⟩ := ref.valid d (g.proper d hd).1
    exact stat.2.2.1
  have same {u : M.Domain} {v r : N.Domain} (hv : Ft_image_d Z order g u v)
      (hr : Rd_entry_d (M:=N) v r F) (ux : M.mem u X) : π r = i u := by
    obtain ⟨q,⟨p,hp,pq⟩,read⟩ := fixed u ux
    have eq := (ft_image_eq_l Z order g points hv hp).mpr rfl
    exact ((fn0_function_l (ZF.modelsKP ZN) iso.function).1.2 v r q hr (eq.symm ▸ pq)) ▸ read
  exact ⟨i,π,ii,ifull,ic,ig,pi,pf,copies,B,p,t,s,a,tr,(iso.function.bound_l pp).2,
    (iso.function.bound_l vt).2,(iso.function.bound_l ss).2,be,
    same qi pp px,same vi vt vx,same si ss sx,ai,mismatch⟩

#print axioms issue30_failure_at_seed
end UltimateL.Intro.WeakCollapse
