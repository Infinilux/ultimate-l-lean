import ColumnZhuEveryBornPrefix
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
variable {M Y:Structure.{0}} (CM:M.Models ZFC)(ZY:Y.Models ZF)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
local_alias "J"=>kp_pair_l (ZF.modelsKP ZY)
set_option maxHeartbeats 6500000

/-- The global λ-complemented pair has its exact two actual signs
on every literal symmetric real, once the fixed signed continuation
is read at that real's genuine bounded native birth. Both positive
and negative branches persist to the same full upper model.
This receiver does not mistake equality on the old ground reals
for equality on the symmetric carrier. -/
theorem zhu_Rstar_pair_exact_signs
    {w lam η U P R r Rold Dpoint B F T S deck:M.Domain}
    (global:GroundPair Z w Rold Dpoint lam B F T S)
    (comp:∀ C L,M.CardinalLess I C lam→Cond_order_d M C L C→QComplements (M:=M) C L w B F T S)
    (inf:M.IsInfiniteCardinal I w lam)
    (heights:M.IsSetFunctionFromTo I η w U)
    (inc:∀i j κ δ,M.mem i j→Rd_entry_d i κ η→Rd_entry_d j δ η→M.mem κ δ)
    (below:∀i δ,Rd_entry_d i δ η→M.mem δ lam)
    (wood:∀i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (prod:Fp_product_d Z w η P R)(rp:Rp_name_d Z w η P r)
    {G:M.Domain→Prop}(gen:Generic_d M P R P G)
    (t:FullMap (extension_l M Z P R P G) Y)(onto:Function.Surjective t.map)
    (u:FullMap M Y)
    (comm:∀a v,Gval_d M P R P G a v→t.map v=u.map a)
    {R0:(extension_l M Z P R P G).Domain}{Rstar:Y.Domain}
    (rv:Qval_d M P R P G r R0)(same:t.map R0=Rstar)
    (signed:∀y,Y.mem y Rstar→∀p:ZhuBornPrefixReceipt CM w lam η P R G u y,
      let _E:=extension_l M Z p.C p.S p.C (fun q=>M.mem q p.C∧G q)
      let EZ:=preserves_zf_l (p.stage.stage.order_l Z) Z p.g
      let K:=kp_pair_l (ZF.modelsKP EZ)
      let ρ:Env Y 3:=⟨fun i=>[Rstar,u.map deck,y].get i,fun _=>Rstar⟩
      (Tp_projection_d K (p.j.map w) (p.j.map w) (p.j.map B) (p.j.map F) (p.j.map T) p.x→Formula.satisfies ρ zhuStableInnerFormula)∧
      (Tp_projection_d K (p.j.map w) (p.j.map w) (p.j.map B) (p.j.map F) (p.j.map S) p.x→¬Formula.satisfies ρ zhuStableInnerFormula)):
    ∀ y,Y.mem y Rstar→
      (Tp_projection_d J (u.map w) (u.map w) (u.map B) (u.map F) (u.map T) y↔
        Formula.satisfies (⟨fun i=>[Rstar,u.map deck,y].get i,fun _=>Rstar⟩:Env Y 3) zhuStableInnerFormula)∧
      (Tp_projection_d J (u.map w) (u.map w) (u.map B) (u.map F) (u.map S) y↔
        ¬Formula.satisfies (⟨fun i=>[Rstar,u.map deck,y].get i,fun _=>Rstar⟩:Env Y 3) zhuStableInnerFormula):=by
  have hw:=global.1.1
  have hwY:=image_omega_kp_l u.map u.inj u.full Z (ZF.modelsKP ZY) hw
  have dc:=ZFC.dc_l I CM hw
  have dis:=tp_disjoint_image_l Z ZY u.map u.inj u.full hw hwY dc global.2.1 global.2.1 global.2.2.1 global.2.2.1
    global.2.2.2.1 global.2.2.2.2.1 (fun x px nx=>by
      have px0:=px
      obtain ⟨_,_,_,xr,_⟩:=px0
      have fx:=fn0_of_function_l (ZF.modelsKP Z) xr
      exact ((global.2.2.2.2.2 x fx).2.mp nx) ((global.2.2.2.2.2 x fx).1.mp px))
  intro y yr
  obtain ⟨p⟩:=zhu_every_Rstar_born_prefix CM hw heights inc below wood prod rp gen t onto u comm rv same yr
  let E:=extension_l M Z p.C p.S p.C (fun q=>M.mem q p.C∧G q)
  let O:=p.stage.stage.order_l Z
  let EZ:=preserves_zf_l O Z p.g
  let K:=kp_pair_l (ZF.modelsKP EZ)
  have κinf:M.IsInfiniteCardinal I w p.κ:=⟨p.card.1,ZF.exists_inclusionInjection Z I
    (p.card.1.1.transitive.memberSubset p.card.2)⟩
  obtain ⟨f,fi⟩:=p.stage.stage.bound_l Z hw p.nw κinf p.bound
  obtain ⟨k,ki⟩:=ZF.exists_inclusionInjection Z I (inf.1.1.transitive.memberSubset p.κl)
  have small:M.CardinalLess I p.C lam:=⟨ZF.exists_compositionInjection Z I fi ki,fun eq=>by
    obtain ⟨g,gg⟩:=eq.symm Z I
    exact ZF.cardinal_not_le_member_l I Z inf.1 p.κl (ZF.exists_compositionInjection Z I gg.1 fi)⟩
  have cover:=Cr_force_cover_d.truth_l CM
    (force_cover_of_complement Z O ((qComplements_iff p.C p.S w B F T S).mp (comp p.C p.S small O))) O p.g p.j.map p.ground p.x p.xr
  have pair:=image_product_l (hEN:=EZ.1) (hPN:=KP.exists_pair (ZF.modelsKP EZ)) p.j.map p.j.inj p.j.full global.2.1
  have move {T0:M.Domain}(hit:Tp_projection_d K (p.j.map w) (p.j.map w) (p.j.map B) (p.j.map F) (p.j.map T0) p.x):
      Tp_projection_d J (u.map w) (u.map w) (u.map B) (u.map F) (u.map T0) y:=by
    have h:=Tp_projection_d.image_l EZ ZY p.e.map p.e.inj p.e.full pair hit
    simpa only [p.comm,p.xy] using h
  obtain ⟨pos,neg⟩:=signed y yr p
  rcases cover with yes|no
  · have yesY:=move yes
    have bit:=pos yes
    exact ⟨⟨fun _=>bit,fun _=>yesY⟩,⟨fun h=>(dis y yesY h).elim,fun no=>(no bit).elim⟩⟩
  · have noY:=move no
    have bit:=neg no
    exact ⟨⟨fun h=>(dis y h noY).elim,fun h=>(bit h).elim⟩,⟨fun _=>bit,fun _=>noY⟩⟩

#print axioms zhu_Rstar_pair_exact_signs
end UltimateL.RouteCol
