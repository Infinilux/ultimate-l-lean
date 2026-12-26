import ColumnLCFDExpandedRank
import YesMetaZFC.SetTheory.Ord.Code.SquareCertificate
import YesMetaZFC.SetTheory.Card.BoundedComparison

namespace UltimateL.RouteLCFD
open YesMetaZFC.SetTheory Definitional.Project Internal InnerModel LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (AC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l AC
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1700000

/-- Every genuinely smaller square has a whole canonical ordinal coding
bound below the inaccessible height. -/
theorem lcfd_square_cut {w δ V α:M.Domain}
    (hw:M.IsOmega w) (wδ:M.mem w δ) (reg:M.IsRegularCardinal I δ) (strong:M.IsStrongLimitCardinal I δ)
    (rv:V_d I δ V) (aδ:M.mem α δ) :
    ∃ P β H, Oc_square_d α P β H ∧ M.mem β δ ∧
      ∀ i j c,M.mem i α→M.mem j α→Oc_pair_d I i j c→M.mem c β := by
  obtain ⟨P,prod⟩:=ZF.exists_cartesianProduct Z I α α
  obtain ⟨β,H,cert⟩:=oc_square_exists_l Z (reg.isCardinal.1.mem aδ) prod
  have aV:=ZF.v_ordinal_mem_l I Z rv aδ
  have pV:=ZF.v_product_mem_l I Z rv reg.isLimitOrdinal aV aV prod
  obtain ⟨μ,hμ,sm⟩:=ZFC.inaccessible_member_small_l AC hw wδ reg strong rv pV
  have size := ZF.ordinal_image_bound_l I Z (reg.isCardinal.1.mem hμ) sm
    (fn0_function_l K cert.2.2.2.1) (fun c hc=>cert.2.2.2.2.1 c hc)
  have βδ : M.mem β δ := by
    rcases KP.ordinal_trichotomy_l K cert.2.2.1 reg.isCardinal.1 with eq | lt | gt
    · exact (ZF.cardinal_not_le_member_l I Z reg.isCardinal hμ (eq ▸ size)).elim
    · exact lt
    · obtain ⟨f,fi⟩:=ZF.exists_inclusionInjection Z I (cert.2.2.1.transitive.memberSubset gt)
      obtain ⟨g,gi⟩:=size
      exact (ZF.cardinal_not_le_member_l I Z reg.isCardinal hμ (ZF.exists_compositionInjection Z I fi gi)).elim
  refine ⟨P,β,H,cert,βδ,fun i j c hi hj hc=>?_⟩
  obtain ⟨p,pp⟩:=I.total i j
  have hp: M.mem p P := (prod p).mpr ⟨i,hi,j,hj,pp⟩
  obtain ⟨R,co,func,_⟩:=cert.collapse_l Z
  obtain ⟨t,q,pair,code⟩:=hc
  have eq:=I.unique pair pp
  subst q
  exact (cert.2.2.2.1.bound_l (oc_at_function_l I Z cert.1 co func hp code)).2

/-- Closure of δ under the actual canonical pairing, with no appeal to
continuum arithmetic or any external ordinal recursion. -/
theorem lcfd_pair_closed {w δ V i j c:M.Domain}
    (hw:M.IsOmega w) (wδ:M.mem w δ) (reg:M.IsRegularCardinal I δ) (strong:M.IsStrongLimitCardinal I δ)
    (rv:V_d I δ V) (iδ:M.mem i δ) (jδ:M.mem j δ) (hc:Oc_pair_d I i j c) : M.mem c δ := by
  obtain ⟨α,ha⟩:=Structure.IsOrdinalMaximum.exists_of_mem Z.1 reg.isCardinal.1 iδ jδ
  obtain ⟨s,hs,as⟩:=reg.isLimitOrdinal.2.2 α (ha.mem iδ jδ)
  have iS:=ha.left_mem_or_eq.elim (fun h=>(reg.isCardinal.1.mem hs).transitive α as i h) (fun h=>h.symm ▸ as)
  have jS:=ha.right_mem_or_eq.elim (fun h=>(reg.isCardinal.1.mem hs).transitive α as j h) (fun h=>h.symm ▸ as)
  obtain ⟨_,β,_,_,βδ,bound⟩:=lcfd_square_cut AC hw wδ reg strong rv hs
  exact reg.isCardinal.1.transitive β βδ c (bound i j c iS jS hc)

#print axioms lcfd_square_cut
#print axioms lcfd_pair_closed
end UltimateL.RouteLCFD
