import UBStrongCodeRankDescent
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 1000000

include Z in
/-- The weak native countable-completeness interface (a common point)
plus maximality yields the actual measure-one intersection. -/
theorem vp_cc_large_intersection {w D U F : M.Domain}
    (hw : M.IsOmega w) (ultra : Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (fn : Fn0_d w U F) :
    ∃ A,M.mem A U ∧ ∀ d,M.mem d A ↔ M.mem d D ∧
      ∀ i B,M.mem i w → Rd_entry_d i B F → M.mem d B := by
  obtainₛ A,law := ⟪d ∈ D | ∀ i ∈ w,∀ B,rd_entry0_sat_l(i,B,F) → d ∈ B⟫
  have read d : M.mem d A ↔ M.mem d D ∧
      ∀ i B,M.mem i w → Rd_entry_d i B F → M.mem d B := by
    exact (law d).trans (and_congr_right fun _=>⟨fun h i B iw=>h i iw B,fun h i iw B=>h i B iw⟩)
  obtainₛ C,claw := ⟪d ∈ D | d ∉ A⟫
  obtainₛ P,pow := ⟪𝒫(D)⟫
  rcases maximal_decides_d K pow ultra (fun d da=>((read d).mp da).1) claw with au|cu
  · exact ⟨A,au,read⟩
  obtainₛ (point) H,hfn,hr := ⟪i ∈ w ↦ B ∈ U |
    ∃ E,rd_entry0_sat_l(i,E,F) ∧ ∀ d,d ∈ B ↔ d ∈ C ∧ d ∈ E⟫ using J
  case value =>
    intro i iw
    obtain ⟨E,eu,ie⟩ := fn.2.1 i iw
    obtain ⟨B,bu,bc,be⟩ := ultra.1.2.2.2 C E cu eu
    -- Use exact intersection, because filter intersection witness is
    -- only a subset rather than a literal equality.
    obtainₛ V,v := ⟪d ∈ C | d ∈ E⟫
    have vu := ultra.1.2.2.1 B V bu (fun d db=>(v d).mpr ⟨bc d db,be d db⟩)
      (fun d dv=>ultra.1.1 C cu d ((v d).mp dv).1)
    refine ⟨V,vu,⟨E,ie,v⟩,?_⟩
    rintro W ⟨E',ie',we⟩
    have eq := fn.2.2 i iw E' (fn.bound_l ie').2 E eu ie' ie
    subst E'
    exact Z.1.eq_of_same_members V W fun d=>(v d).trans (we d).symm
  obtain ⟨d,dd,hit⟩ := cc H (fn0_of_function_l K hfn)
  have da : M.mem d A := (read d).mpr ⟨dd,fun i B iw ib=>by
    obtain ⟨E,eu,ie⟩ := hfn.2.2 i iw
    obtain ⟨_,B',ib',law⟩ := (hr i E).mp ie
    have eq := fn.2.2 i iw B' (fn.bound_l ib').2 B (fn.bound_l ib).2 ib' ib
    subst B'
    exact ((law d).mp (hit i E iw ie)).2⟩
  obtain ⟨i,_,iw⟩ := hw.1.1
  obtain ⟨E,_,ie⟩ := hfn.2.2 i iw
  obtain ⟨_,B,ib,rel⟩ := (hr i E).mp ie
  have dc : M.mem d C := ((rel d).mp (hit i E iw ie)).1
  exact (((claw d).mp dc).2 da).elim

#print axioms vp_cc_large_intersection
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
