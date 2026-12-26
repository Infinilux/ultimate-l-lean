import UBDerivedFixedMaximalSeed
import UBDerivedStemClockFloor
import UBMaximalHODRealCapture
import ColumnLCFDActualStrongSource
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.RouteOrdGame
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong UltimateL.RouteCol.LCFD
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

include Z in
/-- Actual finite-stem local Generation inputs: the same stopped
reflection/coding source, genuine 4-good parameter, original HOD's
real Hartogs θ, its strict first-Hartogs floor and literal ambient
countability, on one measure-one next-degree row. No local extender
or Woodin assertion is assumed or inferred in this lemma. -/
theorem vp_stem_generation_source
    {w R S o D U F G B lam T0 s : M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w)
    (sord:∀a,M.mem a S→M.IsOrdinal a)
    (inf:LocalInfinityClause Z R) (empty:∀a,¬M.mem a o)
    (maximal:∀P,(∀a,M.mem a P→M.IsOrdinal a)→
      ∃c,M.mem c R∧∀y,M.mem y R→RelLe o c y→RelativeIncl R P S y)
    (degrees:RelDegreeSpace R S D) (martin:RelMartin R S D U)
    (space:Fseq_space_d J w D F) (graph:VpFirstGraph Z S D B G)
    (hart:M.IsHartogsNumber J lam w) (finite:Fseq_space_d J w w T0)
    (sf:M.mem s F) :
    ∃ A,M.mem A U∧∀d,M.mem d A→∀t,M.mem t F→Fseq_end_d J w t s d→
      ∃x p q h,M.mem x R∧RelDegree R S x d∧KPair_d M p S t∧KPair_d M q S x∧
        Rd_entry_d d h G∧(∀y,M.mem y R→(RelLe S y x↔Ob_d q y))∧
        Ob_d p S∧Ob_d p d∧Ob_d q p∧
        ¬(vp_ambient_failure_at 4).denote (⟨fun i=>[S,w,d,T0].get i,fun _=>p⟩ : Env M 4) p∧
        ∃ C:LocalStrongSource Z q p S w d T0,M.mem h C.θ.val∧M.mem C.θ.val lam := by
  obtain ⟨a,ar,cap⟩ := vp_maximal_hod_real_capture Z real sord inf empty maximal
  obtain ⟨b,br,pins⟩ := vp_stem_local_parameters Z real ad dc sord degrees space sf
  obtain ⟨c,cr,good⟩ := vp_stem_ambient_strategic_cone Z real ad space degrees sf finite 4
  obtain ⟨u,ur,au,bu⟩ := vp_relative_cone_join Z (S:=S) real ar br
  obtain ⟨v,vr,uv,cv⟩ := vp_relative_cone_join Z (S:=S) real ur cr
  obtainₛ A,read := ⟪d∈D | v∈d⟫
  have Amu : M.mem A U := (martin A).mpr ⟨fun d da=>((read d).mp da).1,v,vr,
    fun x xr d vx deg=>(read d).mpr ⟨(degrees d).mpr ⟨x,xr,deg⟩,(deg v).mpr ⟨vr,vx⟩⟩⟩
  refine ⟨A,Amu,?_⟩
  intro d da t tf ve
  obtain ⟨dd,vd⟩ := (read d).mp da
  obtain ⟨x,xr,deg⟩ := (degrees d).mp dd
  have vx := ((deg v).mp vd).2
  obtain ⟨p,pp⟩ := J.total S t
  obtain ⟨q,qp⟩ := J.total S x
  obtain ⟨h,_,dh⟩ := graph.1.2.2 d dd
  have acap := cap x xr (rel_le_trans Z au (rel_le_trans Z uv vx)) q qp
  obtain ⟨so,do',po⟩ := pins x xr (rel_le_trans Z bu (rel_le_trans Z uv vx)) d deg t tf ve p q pp qp
  have good4 := good x xr (rel_le_trans Z cv vx) d deg t tf ve p pp
  obtain ⟨C⟩ := actual_local_strong_source Z real ad dc sord xr deg qp acap so do' po finite
  let N := hb_model_l Z q
  let W := hb_model_zf_l Z q
  let CH := hb_model_zfc_l Z q
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨θ,ht,fn,fr,onto⟩ := vp_ground_hartogs_countable Z CH e real ad dc C.real
  have eq : θ=C.θ := W.1.eq_of_same_members _ _ fun y=>⟨fun yt=>
    (C.hart.2 y (ht.1.mem yt)).mpr ((ht.2 y (ht.1.mem yt)).mp yt),fun yt=>
    (ht.2 y (C.hart.1.mem yt)).mpr ((C.hart.2 y (C.hart.1.mem yt)).mp yt)⟩
  subst θ
  have θord : M.IsOrdinal C.θ.val :=
    (image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp C.hart.1
  obtain ⟨g,gi,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z J
    (real.1.isOrdinal K) fr onto
  have θlam := (hart.2 _ θord).mpr ⟨g,gi⟩
  exact ⟨x,p,q,h,xr,deg,pp,qp,dh,acap,so,do',po,good4,C,
    vp_local_hod_clock_above_first Z real sord xr deg qp graph dh C.vw C.real C.hart,θlam⟩

#print axioms vp_stem_generation_source
end UltimateL.HODSeat.RelativeDegree.Vopenka
