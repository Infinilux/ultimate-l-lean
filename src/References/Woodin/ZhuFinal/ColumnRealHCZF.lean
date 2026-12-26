import ColumnExtensionCountedSubsets
import YesMetaZFC.SetTheory.Pmax.Prep.MAIterand
import YesMetaZFC.SetTheory.InnerModel.Relative.WellOrderedSeed

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem actual_real_hc_zf {w x : M.Domain} (hw : M.IsOmega w) (xf : Fn0_d w w x) :
    HCActual (M:=M) w x := by
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct Z J w w
  obtain ⟨U,ur⟩ := KP.exists_union K P
  have wc : M.CardinalLessOrEqual J w w := ZF.exists_inclusionInjection Z J (fun _ h=>h)
  have pc := ZF.countable_product_l J Z hw wc wc prod
  have uc : M.CardinalLessOrEqual J U w := by
    apply Pmax.Prep.finite_subsets_card_le_l J Z hw ⟨ZF.omega_cardinal_l J Z hw,wc⟩ wc
    intro t tu
    obtain ⟨p,pp,tp⟩ := (ur t).mp tu
    obtain ⟨i,iw,j,jw,s,a,si,aij,pa⟩ := (prod p).mp pp
    obtain ⟨o,oe,ow⟩ := hw.1.1
    rcases (pa t).mp tp with rfl|rfl
    · exact ⟨fun v vs=>(si v).mp vs ▸ iw,
        ZF.finite_insert_l J Z hw (ZF.finite_empty_l J Z hw oe)
          (fun v=>(si v).trans ⟨Or.inr,fun h=>h.elim (fun h=>(oe v h).elim) id⟩)⟩
    · obtain ⟨B,br⟩ := KP.exists_singleton K i
      have bf := ZF.finite_insert_l J Z hw (ZF.finite_empty_l J Z hw oe)
        (fun v=>(br v).trans ⟨Or.inr,fun h=>h.elim (fun h=>(oe v h).elim) id⟩)
      exact ⟨fun v va=>((aij v).mp va).elim (fun eq=>eq.symm ▸ iw) (fun eq=>eq.symm ▸ jw),
        ZF.finite_insert_l J Z hw bf (fun v=>(aij v).trans (or_congr (br v).symm Iff.rfl))⟩
  obtain ⟨D,dr⟩ := KP.exists_unionOfTwo K P U
  obtain ⟨C,cr⟩ := KP.exists_unionOfTwo K D w
  obtain ⟨B,br⟩ := KP.exists_insert K C x
  have xc : M.MemberSubset x P := by
    intro p px
    obtain ⟨i,iw,j,jw,pair⟩ := xf.1 p px
    exact (prod p).mpr ⟨i,iw,j,jw,pair⟩
  have trans : M.TransitiveSet B := by
    intro a ab v va
    apply (br v).mpr
    left
    rcases (br a).mp ab with ac|rfl
    · rcases (cr a).mp ac with ad|aw
      · rcases (dr a).mp ad with ap|au
        · exact (cr v).mpr (.inl ((dr v).mpr (.inr ((ur v).mpr ⟨a,ap,va⟩))))
        · obtain ⟨p,pp,ap⟩ := (ur a).mp au
          obtain ⟨i,iw,j,jw,t,s,ti,sij,ps⟩ := (prod p).mp pp
          exact (cr v).mpr (.inr (((ps a).mp ap).elim (fun eq=>(ti v).mp (eq ▸ va) ▸ iw)
            (fun eq=>((sij v).mp (eq ▸ va)).elim (fun e=>e.symm ▸ iw) (fun e=>e.symm ▸ jw))))
      · exact (cr v).mpr (.inr ((hw.isOrdinal K).transitive a aw v va))
    · exact (cr v).mpr (.inl ((dr v).mpr (.inl (xc v va))))
  have bc := ZF.countable_insert_l J Z hw (ZF.countable_union_two_l J Z hw
    (ZF.countable_union_two_l J Z hw pc uc dr) wc cr) br
  obtain ⟨h,hi⟩ := bc
  exact ⟨B,h,trans,(br x).mpr (.inr rfl),fn0_of_function_l K hi.1,fun a _ b _ i _ ai bi=>hi.2 a b i ai bi⟩

#print axioms actual_real_hc_zf
end UltimateL.RouteCol
