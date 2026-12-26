import ColumnLCFDOrdinalSigns
import YesMetaZFC.SetTheory.CumulativeRegularCover

namespace UltimateL.RouteLCFD
open YesMetaZFC.SetTheory Definitional.Project Internal InnerModel LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (AC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l AC
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2200000

/-- Apply the same actual finite-support extender in a larger regular
rank containing the ordinal code and its original decoding data. Its
image of V_delta is exactly the separate local ultrapower, by the native
rank-agreement construction. In particular no external wellfoundedness
or target-height control is assumed. -/
theorem tuple_upper_rank {w κ L F δ V η X : M.Domain}
    (ex : Ex_short_d I w κ L F)
    (wδ : M.mem w δ) (reg : M.IsRegularCardinal I δ) (strong : M.IsStrongLimitCardinal I δ)
    (rv : V_d I δ V) (Lδ : M.mem L δ)
    (regη : M.IsRegularCardinal I η) (rx : V_d I η X) (δη : M.mem δ η) :
    ∃ R Q N S b d J k Y r R₀ S₀ c e q,
      Ep_source_d I w κ Q X R ∧ Smem_d I b X R ∧ Smem_d I d N S ∧ M.TransitiveSet N ∧
      Smap_d I w b d X N J ∧ It_ultra_d I w κ L F b d J ∧
      Wd_crit_d I X J κ k ∧ M.MemberSubset L k ∧
      Rd_entry_d V Y J ∧ M.mem Y N ∧
      Smem_d I c V R₀ ∧ Smem_d I e Y S₀ ∧
      Smap_d I w c e V Y r ∧ It_ultra_d I w κ L F c e r ∧
      Ep_source_d I w κ q V R₀ ∧
      M.IsRestrictionOf I r J V ∧ M.TransitiveSet Y ∧ M.MemberSubset Y V ∧ M.MemberSubset δ Y ∧
      Wd_crit_d I V r κ k := by
  have κδ := reg.isCardinal.1.transitive L Lδ κ ex.above
  have κη := regη.isCardinal.1.transitive δ δη κ κδ
  have wη := regη.isCardinal.1.transitive δ δη w wδ
  obtain ⟨Q,hQ⟩:=ZF.fseq_space_exists_l I Z ex.omega κ
  obtain ⟨R,source⟩:=ep_regular_source_l AC ex.omega wη regη rx κη
    (ex.critical.1.transitive.memberSubset ex.uncountable) hQ
  obtain ⟨N,S,b,d,J,k,hm,hn,nt,Jmap,ultra,crit,bound⟩:=tuple_extender_ultrapower AC ex source
  have hV := ZF.v_mem_l I Z rv rx δη
  obtain ⟨D,G,hD,hG,rg,_⟩:=vr_source_l Z rx regη.isLimitOrdinal δη rv
  have relV : Vr_d X δ V := ⟨D,G,hD,hG,fun x _=>rg x⟩
  obtain ⟨_,q,c,R₀,β,Y,e,S₀,r,low,cm,hβ,hδβ,hY,rankY,_regY,cn,ur,cut,_rest⟩:=
    it_ultra_rank_l AC source
      (ex.measures.source_l K (fun _ D _ _=>ZF.exists_powerSet Z D) X)
      (ex.coherent.source_l I X) hm hn ultra hV relV (sc_regular_l Z reg X)
      (ZF.v_ordinal_mem_l I Z rv κδ) ex.critical.1
  obtain ⟨Y',hY',hVY'⟩:=Jmap.1.1.2.2 V hV
  have rankY' := (Jmap.hierarchy_l Z source.omega source.transitive nt hm hn hδβ hVY').mp relV
  have eqY := rankY.unique_l Z nt hY hY' rankY'
  have hYJ : Rd_entry_d V Y J := eqY.symm ▸ hVY'
  have rt := ur.transitive_l Z cn.1
  have rmap := ur.elementary_l Z cm.1 cn.1
  obtain ⟨sub,ords⟩:=tuple_ultra_local_target AC ex low rv reg strong wδ
    (ZF.v_ordinal_mem_l I Z rv Lδ) cm cn ur
  have ck : Wd_crit_d I V r κ k := ⟨crit.ordinal,low.cardinal_mem,crit.ordinal_image,
    (cut.2 κ k).mpr ⟨low.cardinal_mem,crit.image⟩,crit.moved,fun a ha=>
      (cut.2 a a).mpr ⟨low.transitive κ low.cardinal_mem a ha,crit.fixed a ha⟩⟩
  exact ⟨R,Q,N,S,b,d,J,k,Y,r,R₀,S₀,c,e,q,source,hm,hn,nt,Jmap,ultra,crit,bound,
    hYJ,hY,cm,cn,rmap,ur,low,cut,rt,sub,ords,ck⟩

#print axioms tuple_upper_rank
end UltimateL.RouteLCFD
