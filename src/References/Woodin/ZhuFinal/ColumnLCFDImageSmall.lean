import ColumnLCFDTupleUltrapower
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Strength
import YesMetaZFC.SetTheory.LargeCardinal.Extender.UltraSupport

namespace UltimateL.RouteLCFD
open YesMetaZFC.SetTheory Definitional.Project Internal InnerModel LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (AC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l AC
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2500000

/-- All elements of an image of B use B-valued representatives, and the
whole pool of such finite-support names belongs to the inaccessible source.
Thus its image is strictly smaller than the source height. -/
theorem tuple_ultra_image_small {w κ L F X R Q δ N S b d j B B' : M.Domain}
    (ex : Ex_short_d I w κ L F) (source : Ep_source_d I w κ Q X R)
    (rank : V_d I δ X) (reg : M.IsRegularCardinal I δ) (strong : M.IsStrongLimitCardinal I δ)
    (wδ : M.mem w δ) (LX : M.mem L X)
    (hm : Smem_d I b X R) (hn : Smem_d I d N S)
    (ultra : It_ultra_d I w κ L F b d j)
    (hB : M.mem B X) (hBB : Rd_entry_d B B' j) :
    ∃ μ, M.mem μ δ ∧ M.CardinalLessOrEqual I B' μ := by
  have ht := ultra.transitive_l Z hn.1
  obtain ⟨X₀,R₀,N₀,S₀,J,O,G,A,p,T,V,q,c,C,W,i,e,mx,nx,system,limit,_,wc,bij,_,_,constants,hj,comp⟩ := ultra
  obtain ⟨ex₀,er⟩:=smdl_unique_l I mx.1 hm.1
  obtain ⟨en,es⟩:=smdl_unique_l I nx.1 hn.1
  subst X₀ R₀ N₀ S₀
  -- The finite support family is read from the same extender.
  have family := ex.measures.source_l K (fun _ D _ _=>ZF.exists_powerSet Z D) X
  obtain ⟨P,G₀,D,pool⟩ := eb_pool_l Z source (sc_v_power_l K reg.isLimitOrdinal rank) LX hB system.indices
  have sub := source.transitive B hB
  obtain ⟨r,rf,rs⟩:=eb_projection_l Z source family system limit sub (fun a ha=>by
    obtain ⟨n,t,E,f,hn,ht,ft,hE,hf,ff,hp⟩:=pool.read_l K (source.finite_l K) ha
    exact ⟨t,ht,f,hf,hp,n,hn,E,source.space_mem_l Z hn hE,ft,
      (eb_space_iff_l K (source.finite_l K) hn).mpr hE,ff⟩)
  obtain ⟨g,gf,gs⟩:=ZF.exists_compositionFunction Z I (fn0_function_l K rf) bij.1.1
  obtain ⟨H,hBH,hHB⟩:=(comp.2 B B').mp hBB
  obtain ⟨u,a,E,f,D₀,_,sf,fc,hfE,hp,huH⟩:=constants B H hBH
  have fv : Ep_repr_d q a f H := ⟨u,E,hp,hfE,huH⟩
  obtain ⟨_,n,hnw,ha,D',space,ff⟩:=fv.source_l Z family system limit
  have eq := (sf.function_l source.transitive).domain_eq_l Z.1 ff
  subst D'
  have into s y (hsy : Rd_entry_d s y g) : M.mem y B' := by
    obtain ⟨hs,E,hse,hey⟩:=(gs s y).mp hsy
    obtain ⟨_,a',f',hs',gv⟩:=(rs s E).mp hse
    obtain ⟨m,b,Q',g',hm,hbJ,hb,hQ,hg,gg,hp⟩:=pool.read_l K (source.finite_l K) hs
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M hs' hp
    exact (wc.member_l (fn0_of_function_l K bij.1.1) bij.1.2 hey hHB).mp
      (ep_repr_bound_mem_l Z source family system limit ff fc fv hB hm hb hQ gg gv)
  have onto y (hy : M.mem y B') : ∃ s, M.mem s D ∧ Rd_entry_d s y g := by
    obtain ⟨E,_,hEy⟩:=bij.2 y (ht B' (hj.1.1.output_mem_of_pairMember hBB) y hy)
    have edge := (wc.member_l (fn0_of_function_l K bij.1.1) bij.1.2 hEy hHB).mpr hy
    obtain ⟨m,a',Q',g',hm,haJ,ha',hQ,hg,gg,gv⟩:=ep_repr_bounded_l Z source family system limit hnw ha space ff fc fv hB edge
    obtain ⟨s,hp⟩:=I.total a' g'
    have hs := pool.node_l K (source.finite_l K) hm haJ ha' hQ (source.space_mem_l Z hm hQ) hg gg hp
    exact ⟨s,hs,(gs s y).mpr ⟨hs,E,(rs s E).mpr ⟨hs,a',g',hp,gv⟩,hEy⟩⟩
  obtain ⟨μ,hμ,size⟩:=ZFC.inaccessible_member_small_l AC source.omega wδ reg strong rank pool.carrier
  exact ⟨μ,hμ,ZF.ordinal_image_bound_l I Z (reg.isCardinal.1.mem hμ) size
    (fn0_function_l K ((fn0_of_function_l K gf).retarget_l into)) onto⟩

#print axioms tuple_ultra_image_small
end UltimateL.RouteLCFD
