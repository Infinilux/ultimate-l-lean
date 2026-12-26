import ColumnLCFDImageSmall
import YesMetaZFC.Model.Forcing.Reflection.Transitive
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RankAgreement

namespace UltimateL.RouteLCFD
open YesMetaZFC.SetTheory Definitional.Project Internal InnerModel LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (AC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l AC
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2400000

/-- A genuinely shorter-than-delta extender on V_delta has a transitive
target inside V_delta, containing every old ordinal below delta. -/
theorem tuple_ultra_local_target {w κ L F X R Q δ N S b d j : M.Domain}
    (ex : Ex_short_d I w κ L F) (source : Ep_source_d I w κ Q X R)
    (rank : V_d I δ X) (reg : M.IsRegularCardinal I δ) (strong : M.IsStrongLimitCardinal I δ)
    (wδ : M.mem w δ) (LX : M.mem L X)
    (hm : Smem_d I b X R) (hn : Smem_d I d N S)
    (ultra : It_ultra_d I w κ L F b d j) :
    M.MemberSubset N X ∧ M.MemberSubset δ N := by
  have ht := ultra.transitive_l Z hn.1
  have hdom := ZFC.inaccessible_hereditary_l I AC source.omega wδ reg strong rank
  have small : ∀ B B', M.mem B X → Rd_entry_d B B' j → ∃ μ, M.mem μ δ ∧ M.CardinalLessOrEqual I B' μ := fun _ _ bX hBB => tuple_ultra_image_small AC ex source rank reg strong wδ LX hm hn ultra bX hBB
  obtain ⟨X₀,R₀,N₀,S₀,J,O,G,A,p,T,V,q,c,C,W,i,e,mx,nx,system,limit,_,wc,bij,_,_,constants,hj,comp⟩:=ultra
  obtain ⟨ex₀,er⟩:=smdl_unique_l I mx.1 hm.1
  obtain ⟨en,es⟩:=smdl_unique_l I nx.1 hn.1
  subst X₀ R₀ N₀ S₀
  have family := ex.measures.source_l K (fun _ D _ _=>ZF.exists_powerSet Z D) X
  refine ⟨?_,fun α hα=>hj.ordinal_mem_l Z source.omega source.transitive ht hm hn
    (ZF.v_ordinal_mem_l I Z rank hα) (reg.isCardinal.1.mem hα)⟩
  intro x hx
  obtain ⟨H,hH,hHx⟩:=bij.2 x hx
  obtain ⟨m,a,D,f,hmw,haJ,ha,hD,hfX,ff,fv⟩:=ep_repr_surjective_l Z family system limit hH
  obtain ⟨β,B,hβ,rb,hfB⟩:=(ZF.v_limit_mem_l I Z rank reg.isLimitOrdinal.2.2 f).mp hfX
  have bt := v_transitive_l I rb
  have bX := ZF.v_mem_l I Z rb rank hβ
  have fB : Fn0_d D B f := ff.retarget_l (fun s y hsy=>
    YesMetaZFC.Model.Forcing.Internal.trans_entry_l bt hfB hsy |>.2)
  obtain ⟨B',_,hBB⟩:=hj.1.1.2.2 B bX
  obtain ⟨G,hBG,hGB⟩:=(comp.2 B B').mp hBB
  obtain ⟨u,a',E,f',D',_,sf,fc,hfE,hp,huG⟩:=constants B G hBG
  have gv : Ep_repr_d q a' f' G := ⟨u,E,hp,hfE,huG⟩
  obtain ⟨_,n,hn,ha',D₀,space,gf⟩:=gv.source_l Z family system limit
  have eq := (sf.function_l source.transitive).domain_eq_l Z.1 gf
  subst D₀
  have xB := (wc.member_l (fn0_of_function_l K bij.1.1) bij.1.2 hHx hGB).mp
    (ep_repr_bound_mem_l Z source family system limit gf fc gv bX hmw ha hD fB fv)
  have b't : M.TransitiveSet B' := by
    have tr := smap_delta_l I Z source.omega source.transitive ht hm nx hj
      (n:=1) (Formula.isTransitive (.bound 0)) (by simp -implicitDefEqProofs)
      (.forallMem _ (.forallMem _ (.mem ..)))
      ⟨fun _=>B,fun _=>B⟩ ⟨fun _=>B',fun _=>B'⟩ (fun _=>hBB)
    exact (Formula.satisfies_isTransitive_iff ..).mp (tr.mp ((Formula.satisfies_isTransitive_iff ..).mpr bt))
  obtain ⟨μ,hμ,size⟩:=small B B' bX hBB
  exact (hdom x).mpr (ZF.hmem_of_transitive_l I Z b't xB hμ size)

#print axioms tuple_ultra_local_target
end UltimateL.RouteLCFD
