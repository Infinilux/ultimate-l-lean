import YesMetaZFC.SetTheory.LargeCardinal.Extender.Limit
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint

namespace UltimateL.RouteLCFD
open YesMetaZFC.SetTheory Definitional.Project Internal InnerModel LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (AC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l AC
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1400000

/-- The exact finite-support extender received from Generation, not an
assumed ambient elementary embedding, produces its own well-founded
set ultrapower and the true native critical-point/support certificate. -/
theorem tuple_extender_ultrapower {w κ L F X R Q : M.Domain}
    (ex : Ex_short_d I w κ L F) (source : Ep_source_d I w κ Q X R) :
    ∃ N S b d j k, Smem_d I b X R ∧ Smem_d I d N S ∧ M.TransitiveSet N ∧
      Smap_d I w b d X N j ∧ It_ultra_d I w κ L F b d j ∧
      Wd_crit_d I X j κ k ∧ M.MemberSubset L k := by
  obtain ⟨J,O,G,A,p,T,V,q,c,C,W,system,limit,model,_,_,collapse⟩ := ex.limit_l AC source
  obtain ⟨_,b,i,N,e,_,d,S,j,hm,hi,constants,ht,wc,bij,hn,he,_,_,_,hj,js,_,_⟩:=collapse
  have ultra : It_ultra_d I w κ L F b d j := ⟨X,R,N,S,J,O,G,A,p,T,V,q,c,C,W,i,e,
    hm,hn,system,limit,model,wc,bij,he,hi,constants,hj,hj.1.1.1.1,
    fun x y => (js x y).trans ⟨And.right,fun ⟨z,hxz,hzy⟩=>⟨hi.1.1.input_mem_of_pairMember hxz,z,hxz,hzy⟩⟩⟩
  obtain ⟨k,_,κk⟩:=hj.1.1.2.2 κ source.cardinal_mem
  refine ⟨N,S,b,d,j,k,hm,hn,ht,hj,ultra,ultra.critical_pre_l Z source ex.toEx_pre_d hm hn κk,?_⟩
  exact ultra.support_l Z source (ex.measures.source_l K (fun _ D _ _=>ZF.exists_powerSet Z D) X)
    (ex.coherent.source_l I X) ex.atoms (ex.normal.source_l X) ex.critical.1 ex.length hm hn κk

#print axioms tuple_extender_ultrapower
end UltimateL.RouteLCFD
