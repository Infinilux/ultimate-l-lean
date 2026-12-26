import UBDerivedHCPair
import ColumnCountedQTruthTable
import ColumnFixedMarkerHCCone
import UBRelativeFirstHartogsConstant
import UBDerivedDegreeCounted
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

include Z in
theorem vp_stem_hc {w R S D F s : M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w)
    (sord:∀a,M.mem a S→M.IsOrdinal a)
    (degrees:RelDegreeSpace R S D) (space:Fseq_space_d J w D F)
    (sf:M.mem s F) : HCActual (M:=M) w s := by
  obtain ⟨n,nw,sn⟩ := (space s).mp sf
  obtainₛ (point) h,hf,hr := ⟪i∈n ↦ p∈s | p∈s∧∃d∈D,kpair0_sat_l(p,i,d)⟫ using J
  case total =>
    intro i ni
    obtain ⟨d,dd,pair⟩ := sn.2.2 i ni
    obtain ⟨p,pp,ps⟩ := pair
    exact ⟨p,ps,d,dd,pp⟩
  case unique =>
    intro i ni p q hp hq
    obtain ⟨ps,d,dd,pp⟩ := hp
    obtain ⟨qs,a,aD,qp⟩ := hq
    have eq := sn.1.2 i d a ⟨p,pp,ps⟩ ⟨q,qp,qs⟩
    exact kpair_unique_l M Z.1 (eq ▸ pp) qp
  have onto : M.IsSetSurjectiveOnto J h n s := by
    intro p ps
    obtain ⟨i,d,pair⟩ := sn.1.1 p ps
    have id:Rd_entry_d i d s := ⟨p,pair,ps⟩
    have ni := sn.input_mem_of_pairMember id
    exact ⟨i,ni,(hr i p).mpr ⟨ni,ps,d,sn.output_mem_of_pairMember id,pair⟩⟩
  have no := (real.1.isOrdinal K).mem nw
  obtain ⟨inv,ii,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z J no hf onto
  obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection Z J ((real.1.isOrdinal K).transitive.memberSubset nw)
  have sc := ZF.exists_compositionInjection Z J ii gi
  apply counted_set_of_hc Z real.1 dc sc
  intro p ps
  obtain ⟨i,d,pair⟩ := sn.1.1 p ps
  have id : Rd_entry_d i d s := ⟨p,pair,ps⟩
  have iw := (real.1.isOrdinal K).transitive n nw i (sn.input_mem_of_pairMember id)
  have ih := vp_countable_ordinal_hc Z real.1 ((real.1.isOrdinal K).mem iw)
    (ZF.exists_inclusionInjection Z J ((real.1.isOrdinal K).transitive.memberSubset iw))
  have dd := sn.output_mem_of_pairMember id
  obtain ⟨y,yr,deg⟩ := (degrees d).mp dd
  obtain ⟨f,ff,fo⟩ := vp_degree_counted Z S real ad dc sord ⟨y,yr,deg⟩
  obtain ⟨dInv,di,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z J (real.1.isOrdinal K) ff fo
  have dh := counted_set_of_hc Z real.1 dc ⟨dInv,di⟩ (fun x xd=>
    actual_real_hc_zf Z real.1 (fn0_of_function_l K ((real.2 x).mp ((deg x).mp xd).1)))
  exact vp_hc_pair_zf Z real.1 ih dh pair

include Z in
theorem vp_ob_function_entry {p f i a : M.Domain} (fo:Ob_d p f) (io:M.IsOrdinal i)
    (ff:M.IsSetFunction J f) (ia:Rd_entry_d i a f) : Ob_d p a := by
  let φ : UnarySchema 2 := ⟨closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)⟩
  -- use explicit parameter names to avoid shadowing
  let η : Env M 2 := ⟨fun j=>[i,f].get j,fun _=>p⟩
  apply ob_closed_l Z p φ η (Fin.cases (ob_ordinal_l Z p io) (Fin.cases fo (fun j=>j.elim0)))
  intro a'
  have read : φ.denote η a'↔Rd_entry_d i a' f := by
    simp only [φ,schema_eval,rd_entry0_sat_l Z.1]; rfl
  exact read.trans ⟨fun h=>ff.2 i a' a h ia,fun eq=>eq.symm ▸ ia⟩

include Z in
theorem vp_stem_local_parameters {w R S D F s : M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w)
    (sord:∀a,M.mem a S→M.IsOrdinal a)
    (degrees:RelDegreeSpace R S D) (space:Fseq_space_d J w D F)
    (sf:M.mem s F) :
    ∃ c,M.mem c R∧∀y,M.mem y R→RelLe S c y→∀d,RelDegree R S y d→
      ∀t,M.mem t F→Fseq_end_d J w t s d→∀p q,KPair_d M p S t→KPair_d M q S y→
        Ob_d p S∧Ob_d p d∧Ob_d q p := by
  obtain ⟨c,cr,cap⟩ := fixed_hc_object_on_cone Z (S:=S) real (vp_stem_hc Z real ad dc sord degrees space sf)
  refine ⟨c,cr,?_⟩
  intro y yr cy d deg t tf ve p q pp qp
  obtain ⟨T,seed⟩ := seed_exists Z S y
  obtain ⟨_,s',_,eq,_⟩ := cap y yr cy T seed
  obtain ⟨_,d',_,deq,_⟩ := relative_degree_is_inner_reals Z real seed deg
  have fob := relative_factor_all_ob Z real.1 sord (fn0_of_function_l K ((real.2 y).mp yr)) seed qp
  have so : Ob_d q s := fob s (eq ▸ s'.property)
  have do' : Ob_d q d := fob d (deq ▸ d'.property)
  have to : Ob_d q t := by
    let φ : UnarySchema 3 := ⟨closedₛ fseq_end_m (𝒞:=kpair_convention_l) (.bound 1) .newest (.bound 2) (.bound 3)⟩
    let ρ : Env M 3 := ⟨fun i=>[w,s,d].get i,fun _=>q⟩
    apply ob_closed_l Z q φ ρ (Fin.cases (ob_ordinal_l Z q (real.1.isOrdinal K))
      (Fin.cases so (Fin.cases do' (fun j=>j.elim0))))
    intro t'
    have read : φ.denote ρ t'↔Fseq_end_d J w t' s d := by
      simp only [φ,schema_eval,fseq_end_sat_l J Z.1]; rfl
    exact read.trans ⟨fun h=>fseq_end_rebuild_l J Z.1 h ve,fun eq=>eq.symm ▸ ve⟩
  obtain ⟨n,m,end'⟩ := ve
  obtain ⟨n₀,_,tn⟩ := (space t).mp tf
  have dp : Ob_d p d := vp_ob_function_entry Z (ordered_pair_ob Z pp).2
    ((real.1.isOrdinal K).mem end'.predecessor_mem_omega) tn.1 end'.last_value
  exact ⟨(ordered_pair_ob Z pp).1,dp,ob_pair_l Z q (ordered_pair_ob Z qp).1 to pp⟩

#print axioms vp_stem_hc
#print axioms vp_stem_local_parameters
end UltimateL.HODSeat.RelativeDegree.Vopenka
