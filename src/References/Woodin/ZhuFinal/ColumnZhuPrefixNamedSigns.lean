import ColumnZhuGlobalNamedSigns
import ColumnZhuIsoReal
import YesMetaZFC.Model.Forcing.Collapse.ProductGroundComparison

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6500000

/-- Compare the actual bounded product birth of a real to the probe
on its exact last alphabet. The genuine native comparison is an
onto isomorphism with all checked values fixed. Hence the global
tree's sign has a genuine high-window name, with the same born real
transported by that isomorphism. -/
theorem zhu_prefix_global_named_signs
    {φ:Formula 1 4} {hc:φ.FreeClosed} {w R D lam α Vm a Y F T S η n m C L κ:M.Domain}
    (global:GroundPair Z w R D lam Y F T S)
    (comp:∀ B Q,M.CardinalLess I B lam→Cond_order_d M B Q B→QComplements (M:=M) B Q w Y F T S)
    (inf:M.IsInfiniteCardinal I w lam)
    (cnt:∃e:Nat→M.Domain,Function.Surjective e)
    (s:ZhuNonstationaryProbe CM φ hc w D lam α)
    (h:ZhuProbeHighData CM s Vm a) (sameκ:s.κ=κ)
    (stage:Fp_prefix_d Z w η m C L)
    (nw:M.mem n w) (mw:M.mem m w) (succ:M.SuccessorOf m n)
    (fn:M.IsSetFunction I η) (last:Entry_d M n κ η)
    (bound:∀ i β,M.mem i m→Entry_d M i β η→M.MemberSubset β κ)
    {H:M.Domain→Prop} (gen:Generic_d M C L C H)
    (j:FullMap M (extension_l M Z C L C H))
    (jg:∀c,Gval_d M C L C H c (j.map c))
    {x:(extension_l M Z C L C H).Domain} (xr:Fn0_d (j.map w) (j.map w) x):
    let E:=extension_l M Z C L C H
    let J:=kp_pair_l (ZF.modelsKP (preserves_zf_l (stage.order_l Z) Z gen))
    ∃ G:M.Domain→Prop,∃ _g:Generic_d M s.p.val s.q.val s.p.val G,
      ∃ j0:FullMap M (extension_l M Z s.p.val s.q.val s.p.val G),
      ∃ f:FullMap (extension_l M Z s.p.val s.q.val s.p.val G) E,
      ∃ y:(extension_l M Z s.p.val s.q.val s.p.val G).Domain,
        (∀c,Gval_d M s.p.val s.q.val s.p.val G c (j0.map c))∧
        Function.Surjective f.map ∧
        (∀c,f.map (j0.map c)=j.map c)∧f.map y=x∧Fn0_d (j0.map w) (j0.map w) y∧
        (Tp_projection_d J (j.map w) (j.map w) (j.map Y) (j.map F) (j.map T) x→
          ZhuProbeNamedSign CM global.1.1 h G j0.map y true)∧
        (Tp_projection_d J (j.map w) (j.map w) (j.map Y) (j.map F) (j.map S) x→
          ZhuProbeNamedSign CM global.1.1 h G j0.map y false):=by
  let E:=extension_l M Z C L C H
  let EZ:=preserves_zf_l (stage.order_l Z) Z gen
  let J:=kp_pair_l (ZF.modelsKP EZ)
  obtain ⟨b,Γ,bH,dm,g,iso⟩:=stage.comparison_l CM global.1.1 nw mw succ fn last
    (sameκ ▸ s.card) bound (sameκ ▸ s.space) s.O s.order gen
  let G:=Pull_generic_d M Γ H
  obtain ⟨r,rg⟩:=g.inhabited
  obtain ⟨k,kc,kf,ki⟩:=check_map_l s.O Z g rg
  let j0:FullMap M (extension_l M Z s.p.val s.q.val s.p.val G):=⟨k,ki,kf⟩
  have j0g c:=(gval_check_map_l s.O Z g rg k kc c (k c)).mpr rfl
  obtain ⟨f0,mem,inj,onto,over⟩:=iso
  let N:=extension_l M Z s.p.val s.q.val s.p.val G
  let NZ:=preserves_zf_l s.O Z g
  let K:=kp_pair_l (ZF.modelsKP NZ)
  let f:FullMap N E:=⟨f0,inj,fun t v=>by
    obtain ⟨z,rfl⟩:=onto v
    exact ⟨fun h=>⟨z,(mem z t).mpr h,rfl⟩,by rintro ⟨q,h,e⟩;exact (inj e) ▸ (mem q t).mp h⟩⟩
  have comm c:f.map (j0.map c)=j.map c:=
    ((over c _).mp (j0g c)).unique_l (stage.order_l Z) Z gen (jg c)
  obtain ⟨y,ye⟩:=onto x
  have yr:Fn0_d (j0.map w) (j0.map w) y:=by
    apply (zhu_full_fn0_iff NZ EZ f.map f.inj f.full).mpr
    simpa only [comm,show f.map y=x from ye] using xr
  have signs:=zhu_global_pair_named_signs CM global comp inf cnt s h g j0 j0g y yr
  have project (T0:M.Domain):
      Tp_projection_d K (j0.map w) (j0.map w) (j0.map Y) (j0.map F) (j0.map T0) y↔
      Tp_projection_d J (j.map w) (j.map w) (j.map Y) (j.map F) (j.map T0) x :=by
    let ρ:Env N 5:=⟨fun i=>[j0.map w,j0.map Y,j0.map F,j0.map T0,y].get i,fun _=>y⟩
    let φ0:=tp_projection_m (.bound 0:Term 5) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    have r:Tp_projection_d K (j0.map w) (j0.map w) (j0.map Y) (j0.map F) (j0.map T0) y↔
        Formula.satisfies ρ φ0:=(tp_projection_sat_l K NZ.1 ρ (.bound 0) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm
    have r':Formula.satisfies (image_env_l f.map ρ) φ0↔
        Tp_projection_d J (f.map (j0.map w)) (f.map (j0.map w)) (f.map (j0.map Y))
          (f.map (j0.map F)) (f.map (j0.map T0)) (f.map y):=
      tp_projection_sat_l J EZ.1 (image_env_l f.map ρ) (.bound 0) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    have iso:=r.trans ((formula_image_l f.map onto (fun _ _=>f.mem.symm) φ0 ρ).trans r')
    simpa only [comm,show f.map y=x from ye] using iso
  exact ⟨G,g,j0,f,y,j0g,onto,comm,ye,yr,fun pos=>signs.1 ((project T).mpr pos),
    fun neg=>signs.2 ((project S).mpr neg)⟩

#print axioms zhu_prefix_global_named_signs
end UltimateL.RouteCol
