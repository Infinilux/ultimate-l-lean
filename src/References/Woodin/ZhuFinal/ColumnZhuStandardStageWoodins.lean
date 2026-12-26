import UBDerivedCofinalWoodinTail
import UBDerivedLevySliceBirth
import UltimateL_WoodinSeedPosetAlignment
import UltimateL_WoodinPreservation
import UltimateL_WoodinDerivedHCUnion
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 8500000
set_option maxRecDepth 6000

/-- A genuine old Woodin above the bounded collapse survives in
the actual born stage. Its order is first cleaned inside Vδ to
avoid silently assuming that the abstract order relation has no
non-pair junk. The original native stage is recovered by the
literal order-congruence isomorphism. -/
theorem zhu_standard_stage_woodin
    {w lam P R:M.Domain}{G:M.Domain→Prop}
    {e:FullMap M (extension_l M Z P R P G)}
    (s:OrdinaryHCStage (w:=w) (δ:=lam) CM e)
    (hw:M.IsOmega w){δ:M.Domain}(wd:Woodin_d I δ)(aδ:M.mem s.α δ):
    Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map δ):=by
  let K:=ZF.modelsKP Z
  let H:=fun p=>M.mem p s.P₀∧G p
  obtain ⟨w0,V,hw0,wδ,reg,str,rank,ww⟩:=wd
  have eqw:w0=w:=hw0.eq_l Z.1 hw
  have wδ':M.mem w δ:=eqw ▸ wδ
  have wd:Woodin_d I δ:=⟨w0,V,hw0,wδ,reg,str,rank,ww⟩
  have lim:=reg.isLimitOrdinal
  have wV:=ZF.v_ordinal_mem_l I Z rank wδ'
  have aV:=ZF.v_ordinal_mem_l I Z rank aδ
  have kV:=ZF.v_product_mem_l I Z rank lim aV wV s.low.positions
  obtain ⟨X,cart⟩:=ZF.exists_cartesianProduct Z I s.K₀ s.α
  have xV:=ZF.v_product_mem_l I Z rank lim kV aV cart
  obtain ⟨Q,pow⟩:=ZF.exists_powerSet Z X
  have qV:=v_power_mem_l I rank lim xV pow
  have pV:M.mem s.P₀ V:=by
    apply v_subset_mem_l I rank qV
    intro p hp
    have fn:=((s.low.conditions p).mp hp).1.1
    apply (pow p).mpr
    intro a ha
    obtain ⟨x,y,pair⟩:=fn.1.1 a ha
    have xy:=fn.2 x y ⟨a,pair,ha⟩
    exact (cart a).mpr ⟨x,xy.1,y,xy.2,pair⟩
  obtain ⟨U,uV,low,g,iso⟩:=clean_levy_order_in_rank (C:=CM) rank lim s.low pV s.gen
  let O:=Levy.poset Z low
  let E:=extension_l M Z s.P₀ U s.P₀ H
  let ZE:=preserves_zf_l O Z g
  let ZS:=ZFC.models_zf_l s.zfc
  obtain ⟨b,bg⟩:=g.inhabited
  obtain ⟨q,ck,qf,qi⟩:=check_map_l O Z g bg
  let j:FullMap M E:=⟨q,qi,qf⟩
  have jg a:Gval_d M s.P₀ U s.P₀ H a (j.map a):=(gval_check_map_l O Z g bg q ck a (q a)).mpr rfl
  have v:=small_woodin CM hw wd rank pV uV pV O g bg q qi qf ck
  obtain ⟨f,onto,over⟩:=zhu_residual_iso_full iso.symm_l
  have pin:f.map (j.map δ)=s.j.map δ:=Gval_d.unique_l (Levy.poset Z s.low) Z s.gen ((over δ (j.map δ)).mp (jg δ)) (s.ground δ)
  let ρ:Env E 1:=⟨fun _=>j.map δ,fun _=>j.map δ⟩
  have t:Formula.satisfies ρ (woodin_m (.bound 0)) :=(woodin_sat_l (kp_pair_l (ZF.modelsKP ZE)) ZE.1 ρ (.bound 0)).mpr v
  have h:Formula.satisfies (image_env_l f.map ρ) (woodin_m (.bound 0)) :=
    (formula_image_l f.map onto (fun _ _=>f.mem.symm) _ ρ).mp t
  exact pin ▸ (woodin_sat_l (kp_pair_l (ZF.modelsKP ZS)) ZS.1 (image_env_l f.map ρ) (.bound 0)).mp h

/-- A single actual ω-tail of the original Woodin sequence survives
unchanged under the checked ordinals; it is cofinal in the original
checked λ and consists of genuine Woodins in the born stage. -/
theorem zhu_standard_stage_woodin_tail
    {w lam P R A V:M.Domain}{G:M.Domain→Prop}
    {e:FullMap M (extension_l M Z P R P G)}
    (s:OrdinaryHCStage (w:=w) (δ:=lam) CM e)
    (hw:M.IsOmega w)(ol:M.IsOrdinal lam)
    (af:M.IsSetFunctionFromTo I A w V)
    (inc:∀i j κ δ,M.mem i j→Rd_entry_d i κ A→Rd_entry_d j δ A→M.mem κ δ)
    (sup:∀ξ,M.mem ξ lam↔∃i κ,M.mem i w∧Rd_entry_d i κ A∧M.mem ξ κ)
    (wood:∀i δ,Rd_entry_d i δ A→Woodin_d I δ):
    let N:=s.model
    let J:=kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))
    ∃ A' V':N.Domain,N.IsSetFunctionFromTo J A' (s.j.map w) V'∧
      (∀i j κ δ,N.mem i j→Rd_entry_d i κ A'→Rd_entry_d j δ A'→N.mem κ δ)∧
      (∀ξ,N.mem ξ (s.j.map lam)↔∃i κ,N.mem i (s.j.map w)∧Rd_entry_d i κ A'∧N.mem ξ κ)∧
      (∀i δ,Rd_entry_d i δ A'→Woodin_d J δ):=by
  obtain ⟨A',_,_,z,κ,zw,ze,first,above,af',inc',sup',wood',_⟩:=
    vp_cofinal_woodin_tail CM hw ol s.lt af inc sup wood
  let NZ:=ZFC.models_zf_l s.zfc
  let J:=kp_pair_l (ZF.modelsKP NZ)
  let N:=s.model
  have r:=image_fn0_weak_l (ZF.modelsKP Z) NZ.1 s.j.map s.j.inj s.j.full (fn0_of_function_l (ZF.modelsKP Z) af')
  have fn:=fn0_function_l (ZF.modelsKP NZ) r
  have entry:=image_entry_iff_l s.j.map s.j.inj s.j.full (KP.exists_pair (ZF.modelsKP Z)) NZ.1
  have pull {i δ:N.Domain}(h:Rd_entry_d i δ (s.j.map A')):
      ∃i0 δ0,M.mem i0 w∧Rd_entry_d i0 δ0 A'∧s.j.map i0=i∧s.j.map δ0=δ:=by
    have ti:=r.bound_l h
    obtain ⟨i0,iw,rfl⟩:=(s.j.full w i).mp ti.1
    obtain ⟨δ0,dv,rfl⟩:=(s.j.full V δ).mp ti.2
    exact ⟨i0,δ0,iw,(entry i0 δ0 A').mpr h,rfl,rfl⟩
  refine ⟨s.j.map A',s.j.map V,fn,?_,?_,?_⟩
  · intro i j k l ij ik jl
    obtain ⟨i0,k0,_,ik0,rfl,rfl⟩:=pull ik
    obtain ⟨j0,l0,_,jl0,rfl,rfl⟩:=pull jl
    exact s.j.mem.mpr (inc' _ _ _ _ (s.j.mem.mp ij) ik0 jl0)
  · intro ξ
    constructor
    · intro h
      obtain ⟨ξ0,hξ,rfl⟩:=(s.j.full lam ξ).mp h
      obtain ⟨i,δ,iw,ir,xd⟩:=(sup' ξ0).mp hξ
      exact ⟨s.j.map i,s.j.map δ,s.j.mem.mpr iw,(entry _ _ _).mp ir,s.j.mem.mpr xd⟩
    · rintro ⟨i,δ,_,ir,xd⟩
      obtain ⟨i0,d0,iw,ir0,rfl,rfl⟩:=pull ir
      obtain ⟨x0,x0d,rfl⟩:=(s.j.full d0 ξ).mp xd
      exact s.j.mem.mpr ((sup' x0).mpr ⟨i0,d0,iw,ir0,x0d⟩)
  · intro i δ ir
    obtain ⟨i0,d0,iw,ir0,rfl,rfl⟩:=pull ir
    have lt:M.mem s.α d0:=by
      rcases (hw.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 zw iw with h|h|h
      · exact (af'.1.2 _ _ _ (h ▸ first) ir0) ▸ above
      · have kd:=inc' _ _ _ _ h first ir0
        obtain ⟨_,_,_,_,reg,_,_,_⟩:=wood' i0 d0 ir0
        exact reg.isCardinal.1.transitive κ kd _ above
      · exact (ze i0 h).elim
    exact zhu_standard_stage_woodin CM s hw (wood' i0 d0 ir0) lt

#print axioms zhu_standard_stage_woodin
#print axioms zhu_standard_stage_woodin_tail
end UltimateL.RouteCol
