import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointCodingPoset
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.CumulativeOmega

/-! Internally finite stems give CCC in ZFC. The proof uses the
actual countable Vω, not external wellfoundedness or standard ω. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Pmax
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_larson_ad_stem_compatible {w κ B Y T P R p q s F H : M.Domain}
    (O : Co_code_poset_d K w κ B Y T P R) (hw : M.IsOmega w)
    (pp : M.mem p P) (qp : M.mem q P) (pt : KPair_d M p s F) (qt : KPair_d M q s H) :
    Cmp_d M P R P p q := by
  obtain ⟨s',F',pt',c⟩ := (O.point p).mp pp
  obtain ⟨s'',H',qt',d⟩ := (O.point q).mp qp
  obtain ⟨rfl,rfl⟩ := J.injective pt pt'
  obtain ⟨rfl,rfl⟩ := J.injective qt qt'
  obtainₛ A,aa := ⟪F ∪ H⟫
  obtain ⟨r,rt⟩ := J.total s A
  have rp := (O.point r).mpr ⟨s,A,rt,c.1,c.2.1,
    fun j ja => ((aa j).mp ja).elim (c.2.2.1 j) (d.2.2.1 j),
    ZF.finite_union_l J Z hw c.2.2.2 d.2.2.2 aa⟩
  have re₀ := (O.edge rp pp rt pt).mpr ⟨fun _ h => h,fun j jF => (aa j).mpr (.inl jF),
    fun _ h nh => (nh h).elim⟩
  have re₁ := (O.edge rp qp rt qt).mpr ⟨fun _ h => h,fun j jH => (aa j).mpr (.inr jH),
    fun _ h nh => (nh h).elim⟩
  exact ⟨r,⟨rp,fun e => KP.mem_irrefl_d K P (e ▸ rp),re₀⟩,re₁⟩

include Z in
theorem gh_larson_ad_stem_mem_vomega {w V s : M.Domain}
    (hw : M.IsOmega w) (rv : V_d J w V) (fs : Finite_d J w s) (sw : M.MemberSubset s w) :
    M.mem s V := by
  obtain ⟨n,nw,sn⟩ := ZF.finite_nat_bound_l J Z hw fs sw
  obtain ⟨i,ni,iw⟩ := hw.1.2 n nw
  have ow := hw.isOrdinal K
  obtain ⟨U,rU⟩ := ZF.v_exists_l J Z (ow.mem nw)
  obtain ⟨Q,rQ⟩ := ZF.v_exists_l J Z (ow.mem iw)
  have sQ := (ZF.v_successor_l J Z rU rQ ni s).mpr
    (fun a as' => ZF.v_ordinal_subset_l J Z rU a (sn a as'))
  exact (ZF.v_limit_mem_l J Z rv
    (fun j jw => let ⟨k,hk,kw⟩ := hw.1.2 j jw; ⟨k,kw,hk.predecessor_mem⟩) s).mpr
    ⟨i,Q,iw,rQ,sQ⟩

include Z in
theorem gh_larson_ad_ccc (C : M.Models ZFC) {w κ B Y T P R : M.Domain}
    (O : Co_code_poset_d K w κ B Y T P R) (hw : M.IsOmega w) :
    Ccc_d M J w P R P := by
  obtain ⟨V,rank⟩ := ZF.v_exists_l J Z (hw.isOrdinal K)
  obtain ⟨f,ff⟩ := ZFC.v_omega_countable_l C hw rank
  intro A ant
  obtainₛ (point) h,hf,read := ⟪p ∈ A ↦ s ∈ V | ∃ F, kpair0_sat_l(p,s,F)⟫ using J
  case value =>
    intro p pa
    obtain ⟨s,F,tag,c⟩ := (O.point p).mp (ant.1 p pa).1
    refine ⟨s,gh_larson_ad_stem_mem_vomega Z hw rank c.2.1 c.1,⟨F,tag⟩,?_⟩
    rintro t ⟨H,pt⟩
    exact (J.injective tag pt).1
  have hi : M.IsSetInjectionFromTo J h A V := by
    refine ⟨hf,?_⟩
    intro p q s ps qs
    obtain ⟨pa,F,pt⟩ := (read p s).mp ps
    obtain ⟨qa,H,qt⟩ := (read q s).mp qs
    exact ant.2 p q pa qa (gh_larson_ad_stem_compatible Z O hw (ant.1 p pa).1 (ant.1 q qa).1 pt qt)
  exact ZF.exists_compositionInjection Z J hi ff

#print axioms gh_larson_ad_stem_compatible
#print axioms gh_larson_ad_stem_mem_vomega
#print axioms gh_larson_ad_ccc
end UltimateL.Intro.RankMarker
