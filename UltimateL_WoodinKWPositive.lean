import UltimateL_WoodinKWRealPoint
import UltimateL_WoodinKWFullCollapse

/-! Remove the zero of the actual sample algebra to apply the product
absorption theorem. The filter predicate has not changed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 390000
open LargeCardinal Pmax

open BooleanZF

theorem gh_kw_positive {B O z : M.Domain} {G : M.Domain → Prop}
    (cba : Cba_d J B O z) (g : Generic_d M B O z G) :
    ∃ Q T b, (∀ q, M.mem q Q ↔ M.mem q B ∧ q ≠ z) ∧
      Cond_order_d M Q T Q ∧ Generic_d M Q T Q G ∧
      G b ∧ ∀ q, M.mem q Q → Entry_d M q b T := by
  have L := cond_order_l M Z.1 (KP.exists_pair K) cba.toBoolean_d
  obtainₛ Q,pos := ⟪q ∈ B | q ≠ z⟫
  have pre : Preord_d M Q O :=
    ⟨fun x hx => L.refl x ((pos x).mp hx).1,
     fun x y r hx hy hr => L.trans x y r ((pos x).mp hx).1 ((pos y).mp hy).1 ((pos r).mp hr).1⟩
  obtain ⟨T,edge,ord,transfer,_⟩ := preord_order_l Z pre
  obtain ⟨b,hb⟩ := cba.imp z z cba.bot_mem cba.bot_mem
  have top q hq : Entry_d M q b O := (hb.2 q hq).mpr
    (fun m meet => (meet_bounds_d J cba.order meet).2)
  obtain ⟨p,pg⟩ := g.inhabited
  have bg := g.upward p b pg hb.1 (top p (g.proper p pg).1)
  have mem q (qg : G q) := (pos q).mpr (g.proper q qg)
  refine ⟨Q,T,b,pos,ord,(transfer G).mp ?_,bg,
    fun q hq => (edge q b).mpr ⟨hq,mem b bg,top q ((pos q).mp hq).1⟩⟩
  refine ⟨fun q qg => ⟨mem q qg,fun eq => KP.mem_irrefl_d K Q (eq ▸ mem q qg)⟩,
    g.inhabited,fun a q ag hq => g.upward a q ag ((pos q).mp hq).1,g.directed,?_⟩
  intro a ag D dense
  apply g.meets a ag D
  intro q hq
  have qq := (pos q).mpr ⟨hq.1,hq.2.1⟩
  obtain ⟨r,rq,rD⟩ := dense q ⟨qq,fun eq => KP.mem_irrefl_d K Q (eq ▸ qq),hq.2.2⟩
  exact ⟨r,⟨((pos r).mp rq.1).1,((pos r).mp rq.1).2,rq.2.2⟩,rD⟩

#print axioms gh_kw_positive
end UltimateL.Intro.RankMarker
