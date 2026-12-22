import UltimateL_WoodinRestriction
import YesMetaZFC.SetTheory.LargeCardinal.Extender.BoundedValue

/-! # The height of a short extender ultrapower at an inaccessible rank -/
namespace UltimateL.Sealing.SC
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω κ δ α β X Y V A A₀ U e ν L F K R b N d S i θ H : M.Domain}

/-- In an inaccessible rank the injection certifying the smallness
of any member is itself in the rank. -/
theorem small (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
    (st : M.IsStrongLimitCardinal I δ) (rv : V_d I δ V) (av : M.mem A V) :
    Sc_small_d V A := by
  obtain ⟨μ,md,f,inj⟩ := ZFC.inaccessible_member_small_l C hw wd reg st rv av
  have mv := ZF.v_ordinal_mem_l I Z rv md
  obtain ⟨P,pv,ap,mp⟩ := v_joint_bound_l I rv av mv
  have fv := v_relation_mem_l I rv reg.isLimitOrdinal pv (F := f) (fun p hp => by
    obtain ⟨x,y,h⟩ := inj.1.1.1 p hp
    exact ⟨x,ap x (inj.1.input_mem_of_pairMember ⟨p,h,hp⟩),
      y,mp y (inj.1.output_mem_of_pairMember ⟨p,h,hp⟩),h⟩)
  exact ⟨μ,f,mv,fv,reg.isCardinal.1.mem md,inj.1.2.2,
    fun x _ y _ z _ => inj.1.1.2 x y z,fun x _ y _ z _ => inj.2 x y z⟩

/-- The image of every transitive member belongs to the source.
Use bounded representatives rather than assuming a rank bound for
the collapse of the full ultrapower. -/
theorem image_mem {B B' : M.Domain} (wd : M.mem ω δ)
    (reg : M.IsRegularCardinal I δ) (st : M.IsStrongLimitCardinal I δ)
    (rv : V_d I δ V) (hL : M.mem L δ) (short : Ex_short_d I ω κ L F)
    (src : Ep_source_d I ω κ K V R) (mx : Smem_d I b V R) (mn : Smem_d I d N S)
    (ul : It_ultra_d I ω κ L F b d i) (bt : M.TransitiveSet B) (bb : Rd_entry_d B B' i) :
    M.mem B' V := by
  have nt := ul.transitive_l Z mn.1
  have fam := short.measures.source_l (ZF.modelsKP Z) (fun _ D _ _ => ZF.exists_powerSet Z D) V
  have lv := ZF.v_ordinal_mem_l I Z rv hL
  have fv := short.measures.rank_mem_l Z short.graph.1 src.omega rv reg.isLimitOrdinal
    src.omega_mem src.cardinal_mem lv
  obtain ⟨X₀,R₀,N₀,S₀,J,O,Z₀,A₁,p,D,T,q,c,C₀,W,t,e,
    hx,hn,system,lim,_,wc,bij,_,_,constants,mp,js⟩ := ul
  obtain ⟨ex,er⟩ := smdl_unique_l I hx.1 mx.1
  obtain ⟨en,es⟩ := smdl_unique_l I hn.1 mn.1
  subst X₀ R₀ N₀ S₀
  have bv := mp.1.1.input_mem_of_pairMember bb
  have tr := smap_delta_l I Z src.omega src.transitive nt mx mn mp (n := 1)
    (Formula.isTransitive .newest) (by simp -implicitDefEqProofs) (Formula.isTransitive_delta0 _)
    ⟨fun _ => B,fun _ => B⟩ ⟨fun _ => B',fun _ => B'⟩ (fun _ => bb)
  simp only [Formula.satisfies_isTransitive_iff] at tr
  let φ : BinarySchema 0 := { code := .mem 1 0 }
  obtain ⟨V₀,hV₀,shape,rel⟩ := sc_relation_source_l Z src.omega src.transitive mx src.theory φ (.mem ..)
    ⟨Fin.elim0,fun _ => B⟩ (fun k => Fin.elim0 k) bv bv
  have read x y : Rd_entry_d x y V₀ ↔ M.mem x B ∧ M.mem y B ∧ M.mem x y :=
    (rel x y).trans (and_congr_right fun _ => and_congr_right fun _ => Iff.rfl)
  have membership : Rd_fun_d .mem B B B V₀ := by
    intro p
    refine ⟨fun hp => ?_,?_⟩
    · obtain ⟨x,y,pair⟩ := shape p hp
      obtain ⟨hx',hy',hm⟩ := (read x y).mp ⟨p,pair,hp⟩
      exact ⟨x,y,hx',hy',hm,pair⟩
    · rintro ⟨x,y,hx',hy',hxy,pair⟩
      obtain ⟨p',qp,hp⟩ := (read x y).mpr ⟨hx',hy',hxy⟩
      exact kpair_unique_l M Z.1 qp pair ▸ hp
  obtain ⟨_,_,_,pool⟩ := eb_pool_l Z src (sc_v_power_l (ZF.modelsKP Z) reg.isLimitOrdinal rv)
    lv bv system.indices
  obtain ⟨_,_,_,hQ,range,graph,edges⟩ := pool.relation_l Z src lv bv fv hV₀
  obtain ⟨H,hBH,hHB⟩ := (js.2 B B').mp bb
  obtain ⟨u,a,E,f,D₀,_,sf,fc,hfE,pair,huH⟩ := constants B H hBH
  obtain ⟨_,map,_,member⟩ := pool.realize_l Z src src (fun _ _ _ _ _ _ => Iff.rfl) bv fam
    system lim wc bij (sf.function_l src.transitive) fc ⟨u,E,pair,hfE,huH⟩ hHB (tr.mp bt)
    range membership edges
  exact (sc_presentation_l Z src.omega src.transitive mx src.theory src.collapse pool.carrier hQ
    (small C src.omega wd reg st rv pool.carrier) graph (tr.mp bt) map.function map.onto member).1

/-- The entire collapsed target is contained in Vδ and has height δ.
Every representative belongs to some transitive member B, and every
output of the representative consequently belongs to B. -/
theorem rank_height (wd : M.mem ω δ)
    (reg : M.IsRegularCardinal I δ) (st : M.IsStrongLimitCardinal I δ)
    (rv : V_d I δ V) (hL : M.mem L δ) (short : Ex_short_d I ω κ L F)
    (src : Ep_source_d I ω κ K V R) (mx : Smem_d I b V R) (mn : Smem_d I d N S)
    (ul : It_ultra_d I ω κ L F b d i) :
    M.TransitiveSet N ∧ M.MemberSubset N V ∧ M.MemberSubset δ N := by
  have nt := ul.transitive_l Z mn.1
  have mp := ul.elementary_l Z mx.1 mn.1
  refine ⟨nt,?_,fun x hx => mp.ordinal_mem_l Z src.omega src.transitive nt mx mn
    (ZF.v_ordinal_mem_l I Z rv hx) (reg.isCardinal.1.mem hx)⟩
  have owned {B B'} (ht : M.TransitiveSet B) (h : Rd_entry_d B B' i) :=
    image_mem C wd reg st rv hL short src mx mn ul ht h
  have fam := short.measures.source_l (ZF.modelsKP Z) (fun _ D _ _ => ZF.exists_powerSet Z D) V
  intro y yn
  obtain ⟨X₀,R₀,N₀,S₀,J,O,Z₀,A₁,p,D,T,q,c,C₀,W,t,e,
    hx,hn,system,lim,_,wc,bij,_,_,constants,_,js⟩ := ul
  obtain ⟨ex,er⟩ := smdl_unique_l I hx.1 mx.1
  obtain ⟨en,es⟩ := smdl_unique_l I hn.1 mn.1
  subst X₀ R₀ N₀ S₀
  obtain ⟨E,ec,ee⟩ := bij.2 y yn
  obtain ⟨n,a,D',g,no,_,na,space,gv,gg,ge⟩ := ep_repr_surjective_l Z fam system lim ec
  obtain ⟨γ,B,gd,rB,gb⟩ := (ZF.v_limit_mem_l I Z rv reg.isLimitOrdinal.2.2 g).mp gv
  have bv := ZF.v_mem_l I Z rB rv gd
  have bt := v_transitive_l I rB
  have gb' : Fn0_d D' B g := gg.retarget_l (fun x z hz => by
    obtain ⟨u,⟨_,v,_,av,uv⟩,ug⟩ := hz
    exact bt v (bt u (bt g gb u ug) v ((uv v).mpr (.inr rfl))) z ((av z).mpr (.inr rfl)))
  obtain ⟨B',_,bb⟩ := mp.1.1.2.2 B bv
  obtain ⟨H,hBH,hHB⟩ := (js.2 B B').mp bb
  obtain ⟨u,a₀,E₀,f,D₀,_,sf,fc,hfE,pair,huH⟩ := constants B H hBH
  have edge := ep_repr_bound_mem_l Z src fam system lim (sf.function_l src.transitive)
    fc (a := a₀) ⟨u,E₀,pair,hfE,huH⟩ bv no na space gb' ge
  have yb := (wc.member_l (fn0_of_function_l (ZF.modelsKP Z) bij.1.1) bij.1.2 ee hHB).mp edge
  exact src.transitive B' (owned bt bb) y yb

end UltimateL.Sealing.SC
