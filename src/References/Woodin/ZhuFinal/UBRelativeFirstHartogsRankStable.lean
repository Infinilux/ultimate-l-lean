import UBRelativeHCOldSection
import UBRelativeBoundedRankLift
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong UltimateL.RouteOrdGame UltimateL.HODSeat.RelativeDegree
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (e:FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "K0" => ZF.modelsKP W
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l K0
set_option maxHeartbeats 6000000

/-- The entire first-Hartogs bounded rank is preserved by a same-real
and all-ordinal native inclusion, even for maximal ordinal codes S.
The outer model may have genuinely more sections; no new quotient
class can be inserted because each degree-wise HC chart reads old. -/
theorem vp_actual_outer_first_rank {w R S D F B V X U δ k z:N.Domain}
    (ords:∀ a,M.IsOrdinal a→∃ i,e.map i=a)
    (real:Baire_d I w R) (upper:Baire_d J (e.map w) (e.map R))
    (ad:AD_d J)
    (space:RelDegreeSpace R S D) (law:RelMartin R S D U)
    (graph:VpFirstGraph W S D B F)
    (secs:RelSectionSet D F V X) (rank:RelBoundedRank W X U δ k)
    (zero:∀ d a,Entry_d N d a F→N.mem z a) (zV:N.mem z V) :
    ∃ U' X' k',RelMartin (e.map R) (e.map S) (e.map D) U' ∧
      RelSectionSet (e.map D) (e.map F) (e.map V) X' ∧
      RelBoundedRank Z X' U' (e.map δ) k' := by
  have space' := relative_degree_space_image Z W e ords space
  obtain ⟨U',law'⟩ := relative_martin_exists Z (e.map R) (e.map S) (e.map D)
  have ultra := relative_martin_maximal Z upper ad space' law'
  obtain ⟨X',secs'⟩ := relative_sections_exist Z (e.map D) (e.map F) (e.map V)
  have capture s (sX:M.mem s X') : ∃ h,N.mem h X∧RelEq U' s (e.map h) := by
    have sec := (secs' s).mp sX
    have localHC o f g (oe:∀ i,¬M.mem i o) (ix:Kc_index_d J (e.map w) f g)
        y (yR:M.mem y (e.map R)) d (degree:RelDegree (e.map R) (e.map S) y d) :
        ∃ a b,Entry_d M d a s∧M.mem b (e.map R)∧RelLe (e.map S) b y∧
          HCDecoded (M:=M) (e.map w) o f g b a := by
      have dD := (space' d).mpr ⟨y,yR,degree⟩
      obtain ⟨d0,d0D,rfl⟩ := (e.full D d).mp dD
      obtain ⟨y0,y0R,rfl⟩ := (e.full R y).mp yR
      have degree0 := (degree_reader_image Z W e ords).mpr degree
      obtain ⟨v,vV,dv⟩ := (fn0_function_l K sec.1).2.2 _ dD
      obtain ⟨a,aB,da⟩ := graph.1.2.2 d0 d0D
      have va := sec.2 _ _ _ ((entry_image Z W e _ _ _).mp da) dv
      obtain ⟨v0,v0a,rfl⟩ := (e.full a v).mp va
      obtain ⟨o0,oe0,ow0⟩ := real.1.1.1
      obtain ⟨f0,g0,ix0⟩ := kc_index_exists_l W real.1
      obtain ⟨b,bR,bl,hc⟩ := vp_first_graph_local_hc W real oe0 ix0 y0R degree0 graph da v0a
      have eoe:e.map o0=o := Z.1.eq_of_same_members _ _ fun i=>⟨fun io=>by
        obtain ⟨j,jo,_⟩:=(e.full o0 i).mp io; exact (oe0 j jo).elim,fun io=>(oe i io).elim⟩
      have ixe := Kc_index_d.image_l W Z e.map e.inj e.full real.1 ix0
      obtain ⟨ef,eg⟩ := kc_index_unique Z ixe ix
      have hc' := (vp_hc_decode_image_iff Z W e real.1 ix0 (fn0_of_function_l K0 ((real.2 b).mp bR))).mp hc
      rw [eoe,ef,eg] at hc'
      exact ⟨e.map v0,e.map b,dv,e.mem.mpr bR,(vp_rel_image_iff Z W e ords).mp bl,hc'⟩
    obtain ⟨h,hX,_,eq⟩ := vp_outer_hc_section_capture Z W e ords real upper ad space' law'
      graph.1 secs zero zV sec localHC
    exact ⟨h,hX,eq⟩
  obtain ⟨k',rk⟩ := relative_bounded_rank_lift Z W e ords space law law' ultra secs secs' rank capture
  exact ⟨U',X',k',law',secs',rk⟩

#print axioms vp_actual_outer_first_rank
end UltimateL.HODSeat.RelativeDegree.Vopenka
