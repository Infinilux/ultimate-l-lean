import ColumnLCFDMarkedImage
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness

namespace UltimateL.RouteLCFD
open YesMetaZFC.SetTheory Definitional.Project Internal InnerModel LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (AC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l AC
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1800000

include AC
theorem lcfd_two_bound {δ a b:M.Domain} (lim:M.IsLimitOrdinal δ) (ad:M.mem a δ) (bd:M.mem b δ) :
    ∃s,M.mem s δ∧M.mem a s∧M.mem b s := by
  obtain ⟨m,hm⟩:=Structure.IsOrdinalMaximum.exists_of_mem Z.1 lim.1 ad bd
  obtain ⟨s,sd,ms⟩:=lim.2.2 m (hm.mem ad bd)
  exact ⟨s,sd,hm.left_mem_or_eq.elim (fun h=>(lim.1.mem sd).transitive m ms a h) (fun h=>h.symm ▸ ms),
    hm.right_mem_or_eq.elim (fun h=>(lim.1.mem sd).transitive m ms b h) (fun h=>h.symm ▸ ms)⟩

/-- One actual strict initial segment contains every name of every
member of the requested small rank. No chosen enumeration of arbitrary
local candidates is involved. -/
theorem lcfd_mark_bound {w δ V ν W E:M.Domain}
    (hw:M.IsOmega w) (wδ:M.mem w δ) (reg:M.IsRegularCardinal I δ) (strong:M.IsStrongLimitCardinal I δ)
    (rv:V_d I δ V) (nδ:M.mem ν δ) (rw:V_d I ν W) (bij:M.IsSetBijectionFromTo I E δ V) :
    ∃t ρ,M.mem t δ∧M.mem ρ δ∧Rd_entry_d t W E∧LcfdMark_d δ V E t ρ := by
  have wV:=ZF.v_mem_l I Z rw rv nδ
  obtain ⟨t,ht,tw⟩:=bij.2 W wV
  have sub:=ZF.v_mono_l I Z rw rv (reg.isCardinal.1.transitive.memberSubset nδ)
  obtain ⟨e,ei,es⟩:=ZF.exists_inverseBijectionWithPairs Z I bij
  obtain ⟨g,cut⟩:=ZF.exists_restriction Z I e W
  have gf:=cut.isSetFunctionFromTo ei.1.1 sub
  obtain ⟨I₀,range⟩:=ZF.exists_range_of_setFunction Z I gf.1 gf.2.1
  have into i (hi:M.mem i I₀):M.mem i δ:=((range i).mp hi).elim fun x hx=>gf.output_mem_of_pairMember hx
  have gr : M.IsSetFunctionFromTo I g W I₀ :=
    ⟨gf.1,gf.2.1,fun x hx=>by
      obtain ⟨i,_,xi⟩:=gf.2.2 x hx
      exact ⟨i,(range i).mpr ⟨x,xi⟩,xi⟩⟩
  have go:M.IsSetSurjectiveOnto I g W I₀:=fun i hi=>((range i).mp hi).imp fun x xi=>⟨gf.input_mem_of_pairMember xi,xi⟩
  obtain ⟨μ,μδ,size⟩:=ZFC.inaccessible_member_small_l AC hw wδ reg strong rv wV
  have small:=ZF.ordinal_image_bound_l I Z (reg.isCardinal.1.mem μδ) size gr go
  obtain ⟨ξ,F,ξδ,card,b⟩:=ZF.small_enumeration_l I Z reg.isCardinal μδ small
  obtain ⟨u,uδ,bound⟩:=(Structure.IsCofinality.bounded_of_cardinality_mem Z I reg into ⟨card,F,b⟩ ξδ).exists_bound
  obtain ⟨ρ,ρδ,uρ⟩:=reg.isLimitOrdinal.2.2 u uδ
  refine ⟨t,ρ,ht,ρδ,tw,W,wV,tw,v_transitive_l I rw,fun i hi x hx ix=>?_⟩
  have xi:Rd_entry_d x i g:=(cut.2 x i).mpr ⟨hx,(es x i).mpr ix⟩
  exact (bound i ((range i).mpr ⟨x,xi⟩)).elim (fun h=>h ▸ uρ)
    (fun h=>(reg.isCardinal.1.mem ρδ).transitive u uρ i h)

-- One bound for both levels of canonical pairing in the code, fixed
-- independently of the extender chosen later.
theorem lcfd_double_pair_bound {w δ V α:M.Domain}
    (hw:M.IsOmega w) (wδ:M.mem w δ) (reg:M.IsRegularCardinal I δ) (strong:M.IsStrongLimitCardinal I δ)
    (rv:V_d I δ V) (aδ:M.mem α δ) :
    ∃ h,M.mem h δ∧M.mem α h∧
    (∀i j k,M.mem i α→M.mem j α→Oc_pair_d I i j k→M.mem k h)∧
    ∀z i j k c,M.mem z α→M.mem i α→M.mem j α→Oc_pair_d I i j k→Oc_pair_d I z k c→M.mem c h := by
  obtain ⟨_,β,_,_,βδ,first⟩:=lcfd_square_cut AC hw wδ reg strong rv aδ
  obtain ⟨γ,γδ,aγ,βγ⟩:=lcfd_two_bound AC reg.isLimitOrdinal aδ βδ
  obtain ⟨_,θ,_,_,θδ,second⟩:=lcfd_square_cut AC hw wδ reg strong rv γδ
  obtain ⟨h,hδ,γh,θh⟩:=lcfd_two_bound AC reg.isLimitOrdinal γδ θδ
  have gh:=reg.isCardinal.1.mem hδ
  have og:=reg.isCardinal.1.mem γδ
  exact ⟨h,hδ,gh.transitive γ γh α aγ,
    fun i j k hi hj code=>gh.transitive γ γh k (og.transitive β βγ k (first i j k hi hj code)),
    fun z i j k c hz hi hj p q=>gh.transitive θ θh c
      (second z k c (og.transitive α aγ z hz) (og.transitive β βγ k (first i j k hi hj p)) q)⟩

#print axioms lcfd_mark_bound
#print axioms lcfd_double_pair_bound
end UltimateL.RouteLCFD
