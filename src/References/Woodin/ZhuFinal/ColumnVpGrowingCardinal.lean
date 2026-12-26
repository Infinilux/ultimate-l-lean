import ColumnVpGrowingUnion
import YesMetaZFC.SetTheory.Collapse.Sigma1Bound
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "Kπ" => ZF.models_kpi_l Z

theorem vp_jh_step_cardinal {w κ U Y : M.Domain} (hw : M.IsOmega w)
    (inf : M.IsInfiniteCardinal I w κ) (ut : M.TransitiveSet U)
    (bound : M.CardinalLessOrEqual I U κ) (step : Jh_step_d U Y) :
    M.CardinalLessOrEqual I Y κ := by
  let ρ : Env M 0 := ⟨Fin.elim0,fun _=>U⟩
  exact s1_value_bound_l C hw inf ut bound jh_step_s ρ
    ((jh_step_sat_l K ρ U Y).mpr step)
    (fun Y' hy=>jh_step_unique_l Kπ step ((jh_step_sat_l K ρ U Y').mp hy))

theorem vp_card_subset {X Y κ : M.Domain} (sub : M.MemberSubset X Y)
    (bound : M.CardinalLessOrEqual I Y κ) : M.CardinalLessOrEqual I X κ := by
  obtain ⟨f,ff⟩ := ZF.exists_inclusionInjection Z I sub
  obtain ⟨g,gg⟩ := bound
  exact ZF.exists_compositionInjection Z I ff gg

theorem vp_rud_pair_closed {X a b p : M.Domain} (cl : Rd_closed_d X)
    (ax : M.mem a X) (bx : M.mem b X) (pair : KPair_d M p a b) :
    M.mem p X := by
  obtain ⟨s,t,hs,ht,hp⟩ := pair
  have sc : M.mem s X := cl .pair a a a ax ax ax s (fun z=>(hs z).trans ⟨Or.inl,fun h=>h.elim id id⟩)
  have tc : M.mem t X := cl .pair a b a ax bx ax t ht
  exact cl .pair s t s sc tc sc p hp

theorem vp_transitive_union {A B : M.Domain} (at' : M.TransitiveSet A)
    (bt : M.TransitiveSet B) (w κ : M.Domain) (hw : M.IsOmega w)
    (inf : M.IsInfiniteCardinal I w κ)
    (ac : M.CardinalLessOrEqual I A κ) (bc : M.CardinalLessOrEqual I B κ) :
    ∃D,M.IsUnionOfTwo D A B∧M.TransitiveSet D∧M.CardinalLessOrEqual I D κ := by
  obtain ⟨D,dr⟩ := KP.exists_unionOfTwo K A B
  refine ⟨D,dr,?_,ZF.infinite_union_two_l I Z hw inf ac bc dr⟩
  intro x xd y yx
  exact (dr y).mpr (((dr x).mp xd).elim (fun h=>.inl (at' x h y yx)) (fun h=>.inr (bt x h y yx)))

/-- Actual hereditary-size bound for a set function whose domain and
transitive values are uniformly small. Uses an actual union, one
Jensen hull, and one insertion, rather than assuming TC cardinality. -/
theorem vp_transitive_table_bound {w κ α F : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w κ)
    (oa : M.IsOrdinal α) (ac : M.CardinalLessOrEqual I α κ)
    (ff : M.IsSetFunction I F) (fd : M.IsDomainOf I α F)
    (small : ∀i Y,Rd_entry_d i Y F→M.TransitiveSet Y∧M.CardinalLessOrEqual I Y κ) :
    ∃D,Tc_d (M:=M) F D∧M.CardinalLessOrEqual I D κ := by
  obtain ⟨V,vr⟩ := ZF.exists_range_of_setFunction Z I ff fd
  have fV : M.IsSetFunctionFromTo I F α V := ⟨ff,fd,fun i ia=>by
    obtain ⟨y,iy⟩ := (fd i).mp ia
    exact ⟨y,(vr y).mpr ⟨i,iy⟩,iy⟩⟩
  have fs : M.IsSetSurjectiveOnto I F α V := fun y yv=>by
    obtain ⟨i,iy⟩ := (vr y).mp yv
    exact ⟨i,(fd i).mpr ⟨y,iy⟩,iy⟩
  have vc := ZF.ordinal_image_bound_l I Z inf.1.1 ac fV fs
  obtain ⟨U,ur⟩ := KP.exists_union K V
  obtain ⟨Q,qr⟩ := ZF.exists_cartesianProduct Z I κ κ
  obtain ⟨g,gg⟩ := ZFC.union_bound_l I C vc ur (fun y yv=>by
    obtain ⟨i,iy⟩ := (vr y).mp yv
    exact (small i y iy).2) qr
  have idκ : M.CardinalLessOrEqual I κ κ := by
    obtain ⟨j,jj⟩ := ZF.exists_identityBijection Z I κ
    exact ⟨j,jj.1⟩
  obtain ⟨h,hh⟩ := ZF.infinite_product_l I Z hw inf idκ idκ qr
  have uc := ZF.exists_compositionInjection Z I gg hh
  obtain ⟨A,ar⟩ := KP.exists_unionOfTwo K V U
  have at' : M.TransitiveSet A := by
    intro a aa b ba
    apply (ar b).mpr
    right
    rcases (ar a).mp aa with av|au
    · exact (ur b).mpr ⟨a,av,ba⟩
    · obtain ⟨y,yv,ay⟩ := (ur a).mp au
      obtain ⟨i,iy⟩ := (vr y).mp yv
      exact (ur b).mpr ⟨y,yv,(small i y iy).1 a ay b ba⟩
  have alc := ZF.infinite_union_two_l I Z hw inf vc uc ar
  obtain ⟨L,lr,lt,lc⟩ := vp_transitive_union C at' oa.transitive w κ hw inf alc ac
  obtain ⟨Y,step⟩ := jh_step_exists_l Kπ L
  have yt := jh_step_transitive_l Kπ lt step
  have ys := jh_step_spec_l Kπ step
  have yc := vp_jh_step_cardinal C hw inf lt lc step
  have sub : M.MemberSubset F Y := by
    intro p pf
    obtain ⟨i,y,pair⟩ := ff.1 p pf
    have e : Rd_entry_d i y F := ⟨p,pair,pf⟩
    have iα := (fd i).mpr ⟨y,e⟩
    have yv := (vr y).mpr ⟨i,e⟩
    exact vp_rud_pair_closed ys.1 (ys.2.1 i ((lr i).mpr (.inr iα)))
      (ys.2.1 y ((lr y).mpr (.inl ((ar y).mpr (.inl yv))))) pair
  obtain ⟨Y',yr⟩ := KP.exists_insert K Y F
  have y't : M.TransitiveSet Y' := by
    intro a aa b ba
    exact (yr b).mpr (.inl (((yr a).mp aa).elim (fun ay=>yt a ay b ba) (fun eq=>sub b (eq ▸ ba))))
  have y'c := ZF.infinite_insert_l I Z hw inf yc yr
  obtain ⟨D,tc⟩ := ZF.tc_exists_l I Z F
  exact ⟨D,tc,vp_card_subset C (tc.2.2 Y' y't ((yr F).mpr (.inr rfl))) y'c⟩

#print axioms vp_jh_step_cardinal
#print axioms vp_transitive_table_bound
end UltimateL.RouteCol

