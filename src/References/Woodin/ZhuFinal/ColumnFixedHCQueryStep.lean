import ColumnVpCountableHull
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {M : Structure.{0}} (Z : M.Models ZF)
set_option maxHeartbeats 1200000
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate VpActualSkolemStep / vpActualSkolemStep_m (w c T u C P Q) in M using Z.1,I :=
  ⟪P⊆Q ∧ ∀a∈C,∀i∈w,∀n∈w,∀s,(Fn0_d(n,P,s)∧∃z∈T,ssk_wit_sat_l(w,c,T,u,a,i,s,z))→
    ∃z∈Q,ssk_wit_sat_l(w,c,T,u,a,i,s,z)⟫

set_predicate VpSkQuery / vpSkQuery_m (w c T u e i z) in M using I,Z.1 :=
  ⟪∃p,rd_entry0_sat_l(i,p,e)∧ssk_choice_sat_l(w,c,T,u,p,z)⟫

/-- A single genuine countable block of all internal finite Skolem
queries. DC chooses only from an actual omega-indexed query table. -/
theorem countable_skolem_step_dc {w c T u C P : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d I w) (ut : M.mem u T)
    (codes : Scode_d I w C) (sub : M.MemberSubset P T)
    (ct : M.CardinalLessOrEqual I P w) :
    ∃Q,M.MemberSubset Q T∧M.CardinalLessOrEqual I Q w∧VpActualSkolemStep Z w c T u C P Q := by
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l I Z hw P
  have fc := ZF.countable_fseq_l I Z hw ct fs
  obtain ⟨L,lp⟩ := ZF.exists_cartesianProduct Z I C w
  have lc := ZF.countable_product_l I Z hw (scode_countable_l I Z hw codes) (ZF.exists_inclusionInjection Z I (fun _ h=>h)) lp
  obtain ⟨D,dp⟩ := ZF.exists_cartesianProduct Z I L F
  have dct := ZF.countable_product_l I Z hw lc fc dp
  by_cases dn : ∃p,M.mem p D
  · obtain ⟨e,ef,eo⟩ := countable_nonempty_enum Z dct dn
    let ρ : Env M 5 := ⟨fun i=>[w,c,T,u,e].get i,fun _=>w⟩
    let φ : BinarySchema 5 := ⟨closedₛ vpSkQuery_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest⟩
    have sat i z : φ.denote ρ i z↔VpSkQuery Z w c T u e i z := by
      exact vpSkQuery_sat_l Z ((ρ.push i).push z) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
    obtain ⟨G,gfn,gr⟩ := dc_uniformize_formula_l Z φ ρ hw dc (X:=T) (by
      intro i iw
      obtain ⟨p,pd,ip⟩ := ef.2.2 i iw
      obtain ⟨l,ll,s,sf,pls⟩ := (dp p).mp pd
      obtain ⟨a,aC,k,kw,lak⟩ := (lp l).mp ll
      by_cases wit : ∃z,M.mem z T∧Ssk_wit_d I w c T u a k s z
      · obtain ⟨z,zt,zw⟩ := wit
        exact ⟨z,zt,(sat i z).mpr ⟨p,ip,a,k,l,s,lak,pls,.inl zw⟩⟩
      · exact ⟨u,ut,(sat i u).mpr ⟨p,ip,a,k,l,s,lak,pls,.inr ⟨wit,rfl⟩⟩⟩)
    have gf := fn0_function_l K gfn
    obtain ⟨B,br⟩ := ZF.exists_range_of_setFunction Z I gf.1 gf.2.1
    have gb : M.IsSetFunctionFromTo I G w B := ⟨gf.1,gf.2.1,fun i iw=>by
      obtain ⟨z,zt,iz⟩ := gf.2.2 i iw
      exact ⟨z,(br z).mpr ⟨i,iz⟩,iz⟩⟩
    have go : M.IsSetSurjectiveOnto I G w B := fun z zb=>by
      obtain ⟨i,iz⟩ := (br z).mp zb
      exact ⟨i,gf.input_mem_of_pairMember iz,iz⟩
    obtain ⟨h,hi,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z I (hw.isOrdinal K) gb go
    obtain ⟨Q,qr⟩ := KP.exists_unionOfTwo K P B
    refine ⟨Q,fun z zq=>((qr z).mp zq).elim (sub z) (fun zb=>by
      obtain ⟨i,iz⟩ := (br z).mp zb; exact gf.output_mem_of_pairMember iz),
      ZF.countable_union_two_l I Z hw ct ⟨h,hi⟩ qr,fun z zp=>(qr z).mpr (.inl zp),?_⟩
    intro a aC k kw n nw s ⟨sf,wit⟩
    obtain ⟨l,lak⟩ := I.total a k
    obtain ⟨p,pls⟩ := I.total l s
    have pd := (dp p).mpr ⟨l,(lp l).mpr ⟨a,aC,k,kw,lak⟩,s,(fs s).mpr ⟨n,nw,fn0_function_l K sf⟩,pls⟩
    obtain ⟨i,iw,ip⟩ := eo p pd
    obtain ⟨z,zt,iz⟩ := gf.2.2 i iw
    obtain ⟨p',ip',a',k',l',s',lak',pls',selected⟩ := (sat i z).mp (gr i z iz)
    obtain rfl := ef.1.2 i p p' ip ip'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pls pls'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M lak lak'
    exact ⟨z,(qr z).mpr (.inr ((br z).mpr ⟨i,iz⟩)),selected.elim id (fun no=>(no.1 wit).elim)⟩
  · exact ⟨P,sub,ct,fun a ap=>ap,fun a aC i iw n nw s ⟨sf,wit⟩=>
      False.elim (dn (by
        obtain ⟨l,lai⟩ := I.total a i
        obtain ⟨p,pls⟩ := I.total l s
        exact ⟨p,(dp p).mpr ⟨l,(lp l).mpr ⟨a,aC,i,iw,lai⟩,s,(fs s).mpr ⟨n,nw,fn0_function_l K sf⟩,pls⟩⟩))⟩
end UltimateL.RouteCol
#print axioms UltimateL.RouteCol.countable_skolem_step_dc

