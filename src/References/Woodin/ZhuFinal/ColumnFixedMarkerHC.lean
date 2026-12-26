import ColumnRealHCZF
import ColumnHCCodeCertificate
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- A countable real set has a single genuine HC certificate already
in ambient ZF: all its real graphs share the same countable transitive
coordinate enclosure. No collection of choices of individual HC codes. -/
theorem countable_real_set_hc_zf {w R H : M.Domain} (real : Baire_d J w R)
    (sub : M.MemberSubset H R) (count : M.CardinalLessOrEqual J H w) :
    HCActual (M:=M) w H := by
  let hw := real.1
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
  have ct : M.TransitiveSet C := by
    intro a ac v va
    rcases (cr a).mp ac with ad|aw
    · rcases (dr a).mp ad with ap|au
      · exact (cr v).mpr (.inl ((dr v).mpr (.inr ((ur v).mpr ⟨a,ap,va⟩))))
      · obtain ⟨p,pp,ap⟩ := (ur a).mp au
        obtain ⟨i,iw,j,jw,t,s,ti,sij,ps⟩ := (prod p).mp pp
        exact (cr v).mpr (.inr (((ps a).mp ap).elim (fun eq=>(ti v).mp (eq ▸ va) ▸ iw)
          (fun eq=>((sij v).mp (eq ▸ va)).elim (fun e=>e.symm ▸ iw) (fun e=>e.symm ▸ jw))))
    · exact (cr v).mpr (.inr ((hw.isOrdinal K).transitive a aw v va))
  have rows x (xh : M.mem x H) : M.MemberSubset x C := by
    intro p px
    obtain ⟨i,iw,j,jw,pair⟩ := (fn0_of_function_l K ((real.2 x).mp (sub x xh))).1 p px
    exact (cr p).mpr (.inl ((dr p).mpr (.inl ((prod p).mpr ⟨i,iw,j,jw,pair⟩))))
  obtain ⟨V,vr⟩ := KP.exists_unionOfTwo K C H
  have vt : M.TransitiveSet V := by
    intro x xv a ax
    exact (vr a).mpr (.inl (((vr x).mp xv).elim (fun xc=>ct x xc a ax) (fun xh=>rows x xh a ax)))
  obtain ⟨B,br⟩ := KP.exists_insert K V H
  have bt : M.TransitiveSet B := by
    intro x xb a ax
    exact (br a).mpr (.inl (((br x).mp xb).elim (fun xv=>vt x xv a ax) (fun eq=>(vr a).mpr (.inr (eq ▸ ax)))))
  have cc := ZF.countable_union_two_l J Z hw (ZF.countable_union_two_l J Z hw pc uc dr) wc cr
  have bc := ZF.countable_insert_l J Z hw (ZF.countable_union_two_l J Z hw cc count vr) br
  obtain ⟨h,hi⟩ := bc
  exact ⟨B,h,bt,(br H).mpr (.inr rfl),fn0_of_function_l K hi.1,fun a _ b _ i _ ai bi=>hi.2 a b i ai bi⟩
#print axioms countable_real_set_hc_zf
end UltimateL.RouteCol
