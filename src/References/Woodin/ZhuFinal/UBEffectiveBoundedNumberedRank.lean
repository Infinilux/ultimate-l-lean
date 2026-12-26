import ColumnCapsuleDiagram
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
/-- Preserve the actual fixed ordinal alphabet of a bounded numbered diagram. -/
theorem vp_numbered_rank_at {w B D R g κ V : M.Domain} (hw : M.IsOmega w)
    (rankV:V_d I κ V)(wκ:M.mem w κ)(subV:M.MemberSubset B V)
    (_dw : M.MemberSubset D w) (h : Wc_iso_d D R B g)
    (bound : ∀i j,Rd_entry_d i j R→M.mem i D∧M.mem j D) :
    ∃ρ,Fn0_d w κ ρ∧∀i j a b,M.mem i w→M.mem j w→
      Rd_entry_d i j R→Rd_entry_d i a ρ→Rd_entry_d j b ρ→M.mem a b := by
  obtain ⟨α,H,oa,hf,onto,read⟩ := ZF.rk_image_l I Z h.transitive
  obtain ⟨o,oe,ow⟩ := hw.1.1
  have ok0:M.mem o κ:=(v_ordinal_l I rankV).transitive w wκ o ow
  let φ : BinarySchema 5 := ⟨closedₛ vpRankTotal_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest⟩
  let σ : Env M 5 := ⟨fun i=>[D,B,g,H,o].get i,fun _=>o⟩
  have sat i a : φ.denote σ i a↔
      (M.mem i D∧∃b,M.mem b B∧Rd_entry_d i b g∧Rd_entry_d b a H)∨(¬M.mem i D∧a=o) := by
    simp only [φ,σ,schema_eval,vpRankTotal_sat_l Z]
    rfl
  obtain ⟨ρ,rf,rr⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ σ (source:=w) (target:=κ)
    (fun i iw=>by
      by_cases id : M.mem i D
      · obtain ⟨b,bB,ib⟩ := h.function.2.1 i id
        obtain ⟨a,ba⟩ := (hf.2.1 b).mp bB
        exact ⟨a,(sat i a).mpr (.inl ⟨id,b,bB,ib,ba⟩)⟩
      · exact ⟨o,(sat i o).mpr (.inr ⟨id,rfl⟩)⟩)
    (fun i iw a b ia ib=>by
      rcases (sat i a).mp ia with ⟨id,x,xB,ix,xa⟩|⟨id,ha⟩ <;> rcases (sat i b).mp ib with ⟨jd,y,yB,iy,yb⟩|⟨jd,hb⟩
      · have eq := (fn0_function_l K h.function).1.2 i x y ix iy
        exact hf.1.2 x a b xa (eq.symm ▸ yb)
      · exact (jd id).elim
      · exact (id jd).elim
      · exact ha.trans hb.symm)
    (fun i a iw ia=>((sat i a).mp ia).elim
      (fun ⟨_,b,_,_,ba⟩=>(ZF.rk_mem_l I Z ((read b a).mp ba).2 rankV).mp (subV b ((read b a).mp ba).1)) (fun ⟨_,eq⟩=>eq.symm ▸ ok0))
  refine ⟨ρ,fn0_of_function_l K rf,?_⟩
  intro i j a b iw jw ij ia jb
  obtain ⟨id,jd⟩ := bound i j ij
  rcases (sat i a).mp ((rr i a).mp ia).2 with ⟨_,x,xB,ix,xa⟩|⟨no,_⟩
  · rcases (sat j b).mp ((rr j b).mp jb).2 with ⟨_,y,yB,jy,yb⟩|⟨no,_⟩
    · exact ZF.rk_member_l I Z ((read x a).mp xa).2 ((read y b).mp yb).2
        ((h.member i id j jd x xB y yB ix jy).mp ij)
    · exact (no jd).elim
  · exact (no id).elim

#print axioms vp_numbered_rank_at
end UltimateL.RouteCol
