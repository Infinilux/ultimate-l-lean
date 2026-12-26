import ColumnZhuBadOfFailure
import YesMetaZFC.SetTheory.Stationary.SingleTowerSeedCollapse
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000

/-- One accepted bad-family tower condition produces a bad witness at
the literal tower seed. Its collapsed source and every query pin agree
with the original checked values in the forcing quotient. -/
theorem zhu_tower_bad_seed {φ:Formula 1 4} (hc:φ.FreeClosed)
    {ω δ Vδ P R χ V X Q T σ a D A:M.Domain}
    (hw:M.IsOmega ω) (woodin:Woodin_d I δ) (rank:V_d I δ Vδ)
    (carrier:Ct_carrier_d I ω Vδ P)
    (order:∀ a b,Entry_d M a b R↔M.mem a P∧M.mem b P∧Ft_le_d a b)
    (xV:M.mem X Vδ) (xt:M.TransitiveSet X) (un:M.IsUnionOf X A)
    (params:M.mem ω X∧M.mem χ X∧M.mem V X∧M.mem Q X∧M.mem T X∧M.mem σ X∧M.mem a X)
    (bad:∀ x,M.mem x A→ZhuBadShell Z φ hc ω χ V X Q T σ a D x)
    {G:M.Domain→Prop} (g:Generic_d M P R P G) (ga:G A) :
    let E:=extension_l M Z P R P G
    let N:=ft_structure_l Z order g
    let ZN:=ZFC.models_zf_l (ft_models_zfc_l CM hw rank (Ct_carrier_d.refines_l I carrier) order g)
    ∀ (i:M.Domain→E.Domain),Function.Injective i→
      (∀ a y,E.mem y (i a)↔∃ x,M.mem x a∧i x=y)→
      (∀ a,Gval_d M P R P G a (i a))→
    ∀ (π:N.Domain→E.Domain),Function.Injective π→
      (∀ a y,E.mem y (π a)↔∃ x,N.mem x a∧π x=y)→
      (∀ p,Ct_copy_d CM order g i p (π p))→
    ∀ {D₀:N.Domain},Ft_image_d Z order g D D₀→
      ∃ B w k V' Q' T' σ' a' e L:N.Domain,π B=i X∧π w=i ω∧π k=i χ∧π V'=i V∧π Q'=i Q∧π T'=i T∧π σ'=i σ∧π a'=i a∧
        ZhuBadWitness ZN φ hc B e L w Q' T' σ' a' D₀ := by
  dsimp only
  intro i ii ifull ic π pi pf copies D₀ di
  let E:=extension_l M Z P R P G
  let N:=ft_structure_l Z order g
  let ref:=Ct_carrier_d.refines_l I carrier
  let ZN:=ZFC.models_zf_l (ft_models_zfc_l CM hw rank ref order g)
  let K:=kp_pair_l (ZF.modelsKP ZN)
  obtain_dep ⟨s,B,F,_,tr,iso,be,_,_,fixed,select⟩:=ct_seed_collapse_l CM hw woodin rank carrier order g i ii ifull ic π pi pf copies xV xt
  obtain ⟨A₀,aimage⟩:=ft_image_total_l Z order g A
  have sA:=(select A (g.proper A ga).1 un A₀ aimage).mpr ga
  obtain ⟨ω₀,wi⟩:=ft_image_total_l Z order g ω
  obtain ⟨χ₀,ki⟩:=ft_image_total_l Z order g χ
  obtain ⟨V₀,vi⟩:=ft_image_total_l Z order g V
  obtain ⟨X₀,xi⟩:=ft_image_total_l Z order g X
  obtain ⟨Q₀,qi⟩:=ft_image_total_l Z order g Q
  obtain ⟨T₀,ti⟩:=ft_image_total_l Z order g T
  obtain ⟨σ₀,si⟩:=ft_image_total_l Z order g σ
  obtain ⟨a₀,ai⟩:=ft_image_total_l Z order g a
  let ρ:Env M 10:=⟨fun i=>[ω,χ,V,X,Q,T,σ,a,D,A].get i,fun _=>X⟩
  let η:Env N 10:=⟨fun i=>[ω₀,χ₀,V₀,X₀,Q₀,T₀,σ₀,a₀,D₀,A₀].get i,fun _=>X₀⟩
  let ψ:=Formula.forallMem (.bound (9:Fin 10)) (zhu_bad_shell_m φ hc
    (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) .newest)
  have cl:ψ.FreeClosed:=⟨⟨rfl,rfl⟩,zhu_bad_shell_m_freeClosed φ hc _ _ _ _ _ _ _ _ _ _ hc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  have image : ∀ i,Ft_image_d Z order g (ρ.bound i) (η.bound i):=
    Fin.cases wi (Fin.cases ki (Fin.cases vi (Fin.cases xi (Fin.cases qi (Fin.cases ti (Fin.cases si (Fin.cases ai (Fin.cases di (Fin.cases aimage (fun k=>k.elim0))))))))))
  have gp:Formula.satisfies ρ ψ:=(Formula.satisfies_forallMem_iff ρ _ _).mpr
    (fun x hx=>(zhu_bad_shell_sat_l Z φ hc (ρ.push x) ..).mpr (bad x hx))
  have np:=(ft_project_elementary_l CM hw rank ref order g ψ cl ρ η image).mpr gp
  have sb:ZhuBadShell ZN φ hc ω₀ χ₀ V₀ X₀ Q₀ T₀ σ₀ a₀ D₀ s :=
    (zhu_bad_shell_sat_l ZN φ hc (η.push s) ..).mp ((Formula.satisfies_forallMem_iff η _ _).mp np s sA)
  obtain_dep ⟨_,_,B',F',w,k,V',Q',T',σ',a',e,L,⟨tr',iso'⟩,ww,kk,vv,qq,tt,ss,aa,wit⟩:=sb
  obtain ⟨rfl,rfl⟩:=mc_map_unique_l (ZF.models_kpi_l ZN) iso.toMc_map_d iso'.toMc_map_d tr tr'
  have points (a:M.Domain) (ha:G a):∃ z,M.mem z a:=by
    obtain_dep ⟨_,_,_,_,stat⟩:=ref.valid a (g.proper a ha).1
    exact stat.2.2.1
  have same {u:M.Domain} {v r:N.Domain} (hv:Ft_image_d Z order g u v)
      (hr:Rd_entry_d (M:=N) v r F) (uX:M.mem u X):π r=i u:=by
    obtain_dep ⟨q,⟨p,hp,pq⟩,read⟩:=fixed u uX
    have eq:=(ft_image_eq_l Z order g points hv hp).mpr rfl
    exact ((fn0_function_l (ZF.modelsKP ZN) iso.function).1.2 v r q hr (eq.symm ▸ pq)) ▸ read
  exact_pack ⟨B,w,k,V',Q',T',σ',a',e,L,be,same wi ww params.1,same ki kk params.2.1,
    same vi vv params.2.2.1,same qi qq params.2.2.2.1,same ti tt params.2.2.2.2.1,
    same si ss params.2.2.2.2.2.1,same ai aa params.2.2.2.2.2.2,wit⟩

#print axioms zhu_tower_bad_seed
end YesMetaZFC.SetTheory.Stationary
