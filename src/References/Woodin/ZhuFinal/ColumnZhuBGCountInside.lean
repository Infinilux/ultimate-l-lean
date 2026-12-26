import ColumnZhuActualLowCover

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000
include CM

/-- Once a later actual transitive ZF model counts the original lower
ground and contains its genuine generic, it counts the ENTIRE old
actual forcing extension internally. This is via the actual set of
old names on that one lower ground, not an external countable cover. -/
theorem zhu_bg_count_inside
    {D Q R K Y w : M.Domain} (B : ZhuBGValues CM D Q R K)
    (yt : M.TransitiveSet Y) (hn : Nonempty {x // M.mem x Y})
    (NY : (rt_model_l Y hn).Models ZF)
    (dy : M.mem D Y) (ky : M.mem K Y) (wy : M.mem w Y)
    (hw : M.IsOmega w)
    (count : (rt_model_l Y hn).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP NY)) ⟨D,dy⟩ ⟨w,wy⟩) :
    ∃ by' : M.mem B.base.Y Y,
      (rt_model_l Y hn).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP NY)) ⟨B.base.Y,by'⟩ ⟨w,wy⟩ := by
  let N := rt_model_l Y hn
  let J := kp_pair_l (ZF.modelsKP NY)
  let i : N.Domain→M.Domain := Subtype.val
  have ii : Function.Injective i := fun _ _ e=>Subtype.ext e
  have ff : ∀ a z,M.mem z (i a)↔∃ b,N.mem b a∧i b=z :=
    fun a z=>⟨fun h=>⟨⟨z,yt a.val a.property z h⟩,h,rfl⟩,by rintro ⟨b,h,rfl⟩;exact h⟩
  let d : N.Domain := ⟨D,dy⟩
  let k : N.Domain := ⟨K,ky⟩
  let q : N.Domain := ⟨Q,yt D dy Q B.base.qD⟩
  let ω : N.Domain := ⟨w,wy⟩
  let G := smdl_structure_l I (R:=B.base.T) B.base.source.1.2.1
  let Q0 : G.Domain := ⟨Q,B.base.qD⟩
  have fi : Function.Injective (Subtype.val : G.Domain→M.Domain) := fun _ _ e=>Subtype.ext e
  have full := smem_full_l I B.base.source B.base.transitive
  have GK := ZF.modelsKP (ZFC.models_zf_l B.base.native)
  obtainₛ A,ar := ⟪t ∈ d | ∃ S ∈ d,t ∈ S ∧ Supp_d(q,S)⟫
  have aread : ∀ t,M.mem t A.val↔M.mem t B.A := by
    intro t
    constructor
    · intro ta
      let u : N.Domain := ⟨t,yt A.val A.property t ta⟩
      obtain ⟨td,s,sd,ts,ss⟩ := (ar u).mp ta
      let a : G.Domain := ⟨t,td⟩
      let b : G.Domain := ⟨s.val,sd⟩
      have sa := (image_supp_l (ZF.modelsKP NY) Z.1 i ii ff).mp ss
      exact (B.names a).mpr ⟨b,(image_member_l Subtype.val fi full).mp ts,(image_supp_l GK Z.1 Subtype.val fi full).mpr sa⟩
    · intro ta
      let a : G.Domain := ⟨t,B.inside t ta⟩
      obtain ⟨s,ts,ss⟩ := (B.names a).mp ta
      let u : N.Domain := ⟨t,yt D dy t a.property⟩
      let v : N.Domain := ⟨s.val,yt D dy s.val s.property⟩
      exact (ar u).mpr ⟨a.property,v,s.property,(image_member_l Subtype.val fi full).mpr ts,
        (image_supp_l (ZF.modelsKP NY) Z.1 i ii ff).mpr ((image_supp_l GK Z.1 Subtype.val fi full).mp ss)⟩
  have eqA := Z.1.eq_of_same_members _ _ aread
  obtain ⟨P,V,F,ed,ev⟩ := nv_eval_exists_l NY k A
  obtain ⟨ed',ev'⟩ := nv_eval_image_l NY Z i ii ff ed ev
  have edB : Nv_edges_d K B.A P.val := eqA ▸ ed'
  have evB : Wc_map_d B.A P.val V.val F.val := eqA ▸ ev'
  have eqP : P.val=B.P := Z.1.eq_of_same_members _ _ fun p=>⟨fun hp=>by
    obtain ⟨x,y,pp⟩ := edB.pairs p hp
    obtain ⟨v,vp,vB⟩ := (B.edges.read x y).mpr ((edB.read x y).mp ⟨p,pp,hp⟩)
    exact (kpair_unique_l M Z.1 vp pp) ▸ vB,
    fun hp=>by
      obtain ⟨x,y,pp⟩ := B.edges.pairs p hp
      obtain ⟨v,vp,vP⟩ := (edB.read x y).mpr ((B.edges.read x y).mp ⟨p,pp,hp⟩)
      exact (kpair_unique_l M Z.1 vp pp) ▸ vP⟩
  have eqF := Wc_map_d.graph_unique_l Z (eqP ▸ evB) B.valuation
  have eqV : V.val=B.base.Y := Z.1.eq_of_same_members _ _ fun y=>⟨fun hy=>by
    obtain ⟨x,_,xy⟩ := evB.onto y hy
    exact (B.valuation.function.bound_l (eqF ▸ xy)).2,
    fun hy=>by
      obtain ⟨x,_,xy⟩ := B.valuation.onto y hy
      exact (evB.function.bound_l (eqF.symm ▸ xy)).2⟩
  have sub : N.MemberSubset A d := fun x hx=>((ar x).mp hx).1
  obtain ⟨f,fi'⟩ := ZF.exists_inclusionInjection NY J sub
  obtain ⟨g,gi⟩ := count
  have countA := ZF.exists_compositionInjection NY J fi' gi
  obtain ⟨o,ho,_⟩ := KPi.exists_omega_l (ZF.models_kpi_l NY)
  have oe := (image_omega_kp_l i ii ff NY (ZF.modelsKP Z) ho).eq_l Z.1 hw
  have eo : o=ω := Subtype.ext oe
  have ow : N.IsOmega ω := eo ▸ ho
  have countV := ZF.ordinal_image_bound_l J NY (ow.isOrdinal (ZF.modelsKP NY)) countA
    (fn0_function_l (ZF.modelsKP NY) ev.function) ev.onto
  have by' : M.mem B.base.Y Y := eqV ▸ V.property
  have hh : (⟨B.base.Y,by'⟩ : N.Domain)=V := Subtype.ext eqV.symm
  exact ⟨by',hh.symm ▸ countV⟩

#print axioms zhu_bg_count_inside
end UltimateL.RouteCol
