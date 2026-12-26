import ColumnZhuActualTraceBody
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(e:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 4500000

include Z ZE in
/-- A fixed low frame belonging to L(∅,u) for every old real u
belongs to any actual target relative model, even when its
generator is a newly added generic real. Use the old constant-zero
real, which exists literally in every such model, not the effective
closure whose enumeration requires the frame itself. -/
theorem zhu_low_frame_relative {w R z A:M.Domain}{S y T:E.Domain}
    (real:Baire_d J w R)(ze:∀a,¬M.mem a z)(zw:M.mem z w)
    (low:∀u U,M.mem u R→Seed (M:=M) z u U→La_d U A)
    (seed:Seed (M:=E) S y T):La_d T (e.map A):=by
  obtain ⟨c,cf,cr⟩:=fn0_constant_l K (A:=w) zw
  have cR:M.mem c R:=(real.2 c).mpr (fn0_function_l K cf)
  obtain ⟨U,u⟩:=seed_exists Z z c
  have aU:=low c U cR u
  have uE:Seed (M:=E) (e.map z) (e.map c) (e.map U):=by
    obtain ⟨p,pp,tc⟩:=u
    exact ⟨e.map p,image_pair_l e.map e.full pp,Tc_d.image_l (ZF.models_kpi_l Z) (ZF.models_kpi_l ZE) e.map e.inj e.full tc⟩
  have aE:=vp_la_image Z ZE e aU
  have ow:E.IsOrdinal (e.map w):=(KP.kp_ord_image_l K KE e.map e.inj e.full).mp (real.1.isOrdinal K)
  have oz:E.IsOrdinal (e.map z):=(KP.kp_ord_image_l K KE e.map e.inj e.full).mp (Structure.IsOrdinal.of_no_members ze)
  have wh:=la_ordinal_l T (ZF.models_kpi_l ZE) seed.transitive ow
  have zh:=la_ordinal_l T (ZF.models_kpi_l ZE) seed.transitive oz
  let N:=relativeModel ZE T
  let V:=la_model_zf_l T ZE seed.transitive
  let I:=kp_pair_l (ZF.modelsKP V)
  let j:FullMap N E:=⟨Subtype.val,(la_inner_l ZE seed.transitive).inj,(la_inner_l ZE seed.transitive).full⟩
  let w₀:N.Domain:=⟨e.map w,wh⟩
  let z₀:N.Domain:=⟨e.map z,zh⟩
  obtain ⟨r,rf,rr⟩:=fn0_constant_l (ZF.modelsKP V) (A:=w₀) (show N.mem z₀ w₀ from e.mem.mpr zw)
  have cfE:=image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full (fn0_function_l K cf)
  have rfE:=image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) j.map j.inj j.full (fn0_function_l (ZF.modelsKP V) rf)
  have cRead i v (iv:Rd_entry_d i v (e.map c)):v=e.map z:=by
    obtain ⟨i₀,v₀,iv₀,_,rfl⟩:=image_entry_pull_l K ZE.1 e.map e.inj e.full iv
    obtain ⟨_,eq⟩:=(cr i₀ v₀).mp iv₀
    exact congrArg e.map eq
  have rRead i v (iv:Rd_entry_d i v (j.map r)):v=e.map z:=by
    obtain ⟨i₀,v₀,iv₀,_,rfl⟩:=image_entry_pull_l (ZF.modelsKP V) ZE.1 j.map j.inj j.full iv
    obtain ⟨_,eq⟩:=(rr i₀ v₀).mp iv₀
    exact congrArg j.map eq
  have same:e.map c=j.map r:=by
    apply cfE.1.1.eq_of_pairMember_iff ZE.1 rfE.1.1
    intro i v
    constructor
    · intro iv
      obtain ⟨t,_,it⟩:=rfE.2.2 i (cfE.input_mem_of_pairMember iv)
      exact ((cRead i v iv).trans (rRead i t it).symm).symm▸it
    · intro iv
      obtain ⟨t,_,it⟩:=cfE.2.2 i (rfE.input_mem_of_pairMember iv)
      exact ((rRead i v iv).trans (cRead i t it).symm).symm▸it
  exact seed_mono_both ZE uE zh (same.symm▸r.property) seed.transitive aE

#print axioms zhu_low_frame_relative
end UltimateL.RouteCol
