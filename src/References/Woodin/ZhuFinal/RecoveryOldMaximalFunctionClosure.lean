import ColumnActualFunctionCode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (e:FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

include W Z in
theorem vp_relative_le_up {S x y:N.Domain}
    (inner:Im_d e.map) (h:RelLe (M:=N) S x y) : RelLe (M:=M) (e.map S) (e.map x) (e.map y) := by
  obtain ⟨T,t⟩:=seed_exists W S y
  exact (rel_le_seed Z (t.image Z W inner)).mpr
    (vp_la_image W Z e ((rel_le_seed W t).mp h))

/-- Maximal ordinal degree code, on one genuine cone, supplies
closure of its ENTIRE local real domain under any already chosen
single-valued real operation. No arbitrary relation is uniformized. -/
theorem vp_maximal_function_closed {w R F S o:M.Domain}
    (real:Baire_d J w R) (fn:M.IsSetFunctionFromTo J F R R)
    (inf:LocalInfinityClause Z R) (empty:∀a,¬M.mem a o)
    (maximal:∀P,(∀a,M.mem a P→M.IsOrdinal a)→
      ∃c,M.mem c R∧∀y,M.mem y R→RelLe (M:=M) o c y→RelativeIncl R P S y) :
    ∃c,M.mem c R∧∀y,M.mem y R→RelLe (M:=M) o c y→
      ∀x v,Rd_entry_d x v F→RelLe (M:=M) S x y→RelLe (M:=M) S v y := by
  obtain ⟨P,po,read⟩:=vp_actual_function_code Z real fn inf
  obtain ⟨c,cr,cone⟩:=maximal P po
  refine ⟨c,cr,?_⟩
  intro y yr cy x v xv xy
  obtain ⟨T,seed⟩:=seed_exists Z S y
  let H:=relativeModel Z T
  let C:=la_model_zf_l T Z seed.transitive
  let hi:=la_inner_l Z seed.transitive
  let j:FullMap H M:=⟨Subtype.val,hi.inj,hi.full⟩
  let w₀:H.Domain:=⟨w,la_ordinal_l T (ZF.models_kpi_l Z) seed.transitive (real.1.isOrdinal K)⟩
  let o₀:H.Domain:=⟨o,la_ordinal_l T (ZF.models_kpi_l Z) seed.transitive (Structure.IsOrdinal.of_no_members empty)⟩
  let x₀:H.Domain:=⟨x,(rel_le_seed Z seed).mp xy⟩
  let c₀:H.Domain:=⟨c,(rel_le_seed Z seed).mp (rel_base_mono Z empty cy)⟩
  obtain ⟨R₀,br⟩:=baire_exists_l (kp_pair_l (ZF.modelsKP C)) C (la_omega_l T Z seed.transitive real.1)
  have xc : H.mem x₀ R₀ := (br.2 x₀).mpr (function_down Z C j ((real.2 x).mp (fn.input_mem_of_pairMember xv)))
  have cc : H.mem c₀ R₀ := (br.2 c₀).mpr (function_down Z C j ((real.2 c).mp cr))
  obtain ⟨p,pr,xp,cp⟩:=rel_le_canonical_pair C (S:=o₀) br xc cc
  have pp : M.mem p.val R := (real.2 p.val).mpr
    (image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) j.map j.inj j.full ((br.2 p).mp pr))
  have xpair:RelLe (M:=M) o x p.val:=vp_relative_le_up Z C j hi xp
  have cpair:RelLe (M:=M) o c p.val:=vp_relative_le_up Z C j hi cp
  have pv:RelLe (M:=M) P v p.val:=rel_le_trans Z (read x v xv) (rel_base_mono Z empty xpair)
  exact rel_le_trans Z (cone p.val pp cpair v (fn.output_mem_of_pairMember xv) pv)
    ((rel_le_seed Z seed).mpr p.property)

#print axioms vp_relative_le_up
#print axioms vp_maximal_function_closed
end UltimateL.RouteCol
