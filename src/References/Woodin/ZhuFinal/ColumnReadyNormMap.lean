import ColumnReadyNormStage
import UltimateL_WoodinGHNativeJensenSuccessor
import UltimateL_WoodinGHReadyPairSupport
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1800000

theorem vp_norm_map_in_ready {S U β R C α f : M.Domain}
    (trS : M.TransitiveSet S) (lim : M.IsLimitOrdinal β) (lev : Ja_d (M:=M) S β U)
    (sU : M.mem S U) (ready : GhReadyAt S U sU)
    (rU : M.mem R U) (cU : M.mem C U) (aβ : M.mem α β)
    (fn : M.IsSetFunctionFromTo I f R α) (onto : M.IsSetSurjectiveOnto I f R α)
    (compare : ∀ x y i j,Rd_entry_d x i f→ Rd_entry_d y j f→ (Rd_entry_d x y C ↔ M.mem i j)) :
    M.mem f U := by
  have trU := ja_transitive_l S K₁ trS lev.2
  have rud := plain_jensen_limit_rud Z lim lev
  have ao := lim.1.mem aβ
  have aU := ja_ordinal_subset_l K₁ trS lev.1 lev.2 α aβ
  obtain ⟨Q,qU,prod⟩ := rud.exists_l K .prod rU aU rU
  obtain ⟨i,iβ,T,jT,keep⟩ := gh_support_finite Z lim lev [R,C,α,Q] (by simp [rU,cU,aU,qU])
  have tU := ja_mem_l S K₁ iβ jT.2 lev.2
  have trT := ja_transitive_l S K₁ trS jT.2
  have pp p : M.mem p Q ↔ ∃ x,M.mem x R∧∃ a,M.mem a α∧KPair_d M p x a := by
    refine (prod p).trans ?_
    exact ⟨fun ⟨x,a,xr,aa,pa⟩=>⟨x,xr,a,aa,pa⟩,fun ⟨x,xr,a,aa,pa⟩=>⟨x,a,xr,aa,pa⟩⟩
  obtain ⟨b,V,H,suc,jV,hV,pref⟩ := vp_prefix_at_stage Z trT
    (keep R (by simp)) (keep C (by simp)) (keep α (by simp)) (keep Q (by simp))
    pp ao fn onto compare
  have bβ := gh_native_jensen_index_below Z lim aβ suc
  have cross := limit_cross_values_of_native Z lim.1 trU sU
    (ja_ordinal_subset_l K₁ trS lev.1 lev.2) ready.2.1
  obtain ⟨V',vU,jV'⟩ := cross T tU b bβ
  obtain rfl := ja_value_unique_l T K₁ jV' jV
  have hU := trU V' vU H hV
  have read := vp_prefix_exact Z ao (fun _=>id) ao fn onto compare pref
  have eq : H=f := by
    apply Z.1.eq_of_same_members H f
    intro p
    constructor
    · intro pH
      obtain ⟨x,xr,a,aa,pair⟩ := pref.1 p pH
      obtain ⟨q,qp,qf⟩ := ((read x a).mp ⟨p,pair,pH⟩).1
      have eq := kpair_unique_l M Z.1 pair qp
      exact eq.symm ▸ qf
    · intro pf
      obtain ⟨x,a,pair⟩ := fn.1.1 p pf
      obtain ⟨q,qp,qH⟩ := (read x a).mpr ⟨⟨p,pair,pf⟩,fn.output_mem_of_pairMember ⟨p,pair,pf⟩⟩
      have eq := kpair_unique_l M Z.1 pair qp
      exact eq.symm ▸ qH
  exact eq ▸ hU

#print axioms vp_norm_map_in_ready
end UltimateL.RouteCol
