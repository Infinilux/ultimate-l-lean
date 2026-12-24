import UltimateL_WoodinSteelSharpRelativeMeasure
import UltimateL_WoodinGHAlmostLos
/-! The trace of a genuinely external ultrafilter; neither its set nor the
outer support selected by completeness needs to lie in the inner L(C,R).
Its Scott-row fibre, however, is definable inside that L(C,R). -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "K₀" => ZF.modelsKP W
local_alias "J" => kp_pair_l K₀
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include W Z in
theorem trace_filter {κ : N.Domain} {U : M.Domain}
    (ultra : Maximal_d (ℳ:=M) (e.map κ) U) :
    Nu_filter_d (M:=N) κ (fun a => M.mem (e.map a) U) := by
  let V := nu_filter_l Z ultra
  have lift {a b : N.Domain} (ab : N.MemberSubset a b) : M.MemberSubset (e.map a) (e.map b) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (e.full a x).mp hx
    exact e.mem.mpr (ab _ hy)
  refine ⟨fun a h x hx => e.mem.mp (V.bounds _ h _ (e.mem.mpr hx)),V.top,?_,?_,?_⟩
  · intro a b ha hb
    obtain ⟨d,hd⟩ := KP.intersection_exists_d K₀ a b
    obtain ⟨E,hE,ea,eb⟩ := V.directed _ _ ha hb
    refine ⟨d,ultra.1.2.2.1 E (e.map d) hE ?_ (lift fun i hi => e.mem.mp
      (V.bounds _ ha _ (e.mem.mpr (((hd i).mp hi).1)))),fun i hi => ((hd i).mp hi).1,fun i hi => ((hd i).mp hi).2⟩
    intro x hx
    obtain ⟨i,ia,rfl⟩ := (e.full a x).mp (ea x hx)
    exact e.mem.mpr ((hd i).mpr ⟨ia,e.mem.mp (eb _ hx)⟩)
  · intro a h
    obtain ⟨x,hx⟩ := V.proper _ h
    obtain ⟨i,ia,_⟩ := (e.full a x).mp hx
    exact ⟨i,ia⟩
  · intro a b ak law
    apply V.decides _ _ (lift ak)
    intro x
    constructor
    · intro h
      obtain ⟨i,ib,rfl⟩ := (e.full b x).mp h
      exact ⟨e.mem.mpr (((law i).mp ib).1),fun h => ((law i).mp ib).2 (e.mem.mp h)⟩
    · rintro ⟨h,na⟩
      obtain ⟨i,ik,rfl⟩ := (e.full κ x).mp h
      exact e.mem.mpr ((law i).mpr ⟨ik,fun h => na (e.mem.mpr h)⟩)

include Z in
theorem trace_real_rows {w R θ κ Q G : N.Domain} {U : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (ok : N.IsOrdinal κ)
    (rw : RankedWadge (D:=N) w R Q θ G) (tk : N.mem θ κ)
    (ultra : Maximal_d (ℳ:=M) (e.map κ) U) (cc : Ed_complete_d (M:=M) (e.map κ) (e.map κ) U) :
    ∀ P, ∃ i, N.mem i κ ∧ ∃ D, M.mem (e.map D) U ∧ ∀ j, N.mem j D → GhRealSame (M:=N) R P i j := by
  intro P
  obtainₛ (point) F,fn,read := ⟪i ∈ κ ↦ A ∈ Q | GhScottRow(R,P,i,A)⟫ using J
  case value =>
    intro i _
    obtain ⟨A,law⟩ := gh_scott_row W R P i
    exact ⟨A,(rw.1 _).mpr (fun x h => ((law x).mp h).1),law,
      fun B h => W.1.eq_of_same_members A B (fun x => (law x).trans (h x).symm)⟩
  obtain ⟨A,E,_,eu,hit⟩ := relative_ranked_constant W Z e real th ok rw fn tk ultra cc
  obtain ⟨x,xe⟩ := ultra.2.1 E eu
  obtain ⟨i,ik,rfl⟩ := (e.full κ x).mp (ultra.1.1 E eu x xe)
  obtainₛ D,law := ⟪j ∈ κ | rd_entry0_sat_l(j,A,F)⟫
  refine ⟨i,ik,D,ultra.1.2.2.1 E (e.map D) eu ?_ ?_,fun j h =>
    gh_real_same (((read i A).mp (hit i xe)).2) (((read j A).mp (((law j).mp h).2)).2)⟩
  · intro z h
    obtain ⟨j,jk,rfl⟩ := (e.full κ z).mp (ultra.1.1 E eu _ h)
    exact e.mem.mpr ((law j).mpr ⟨jk,hit j h⟩)
  · intro z h
    obtain ⟨j,jd,rfl⟩ := (e.full D z).mp h
    exact e.mem.mpr (((law j).mp jd).1)

end UltimateL.Intro.RankMarker.SteelCaseTwo
