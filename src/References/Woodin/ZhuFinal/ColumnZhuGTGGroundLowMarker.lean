import ColumnZhuGTGLowMarker
import ColumnZhuGTGSourceInner
import ColumnCollapseDigitReflect
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(e:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

/-- The actual fixed source packet reads the 18 CHECKED ground
fields, and its exact actual effective analytic frame supplies a
single counted transitive marker. No old high certificate/tree
object is counted; only the literal low pins of the 18-slot deck. -/
theorem zhu_gtg_ground_low_marker {a:Fin 18→M.Domain}{s:Fin 7→M.Domain}{source:M.Domain}
    (hw:M.IsOmega (a 0))(dp:Rt_tuple_d a (s 0))(sp:Rt_tuple_d s source)
    {v:Fin 30→E.Domain}{Rstar:E.Domain}
    (read:ZhuGTGSourceInnerRead ZE v Rstar (e.map source))
    (xr:E.mem (e.map (a 15)) Rstar)(fr:E.mem (e.map (a 16)) Rstar)(gr:E.mem (e.map (a 17)) Rstar):
    (∀i:Fin 18,v ⟨i.val,by omega⟩=e.map (a i))∧
    v 18=e.map (s 1)∧v 19=e.map (s 2)∧v 20=e.map (s 3)∧
    v 21=e.map (s 4)∧v 22=e.map (s 5)∧v 23=e.map (s 6)∧
    ∃P,M.TransitiveSet P∧M.CardinalLessOrEqual I P (a 0)∧
      ∀i:Fin 18,i.val<9∨14≤i.val→M.mem (a i) P:=by
  have se:(fun i:Fin 7=>[v 24,v 18,v 19,v 20,v 21,v 22,v 23].get i)=fun i=>e.map (s i):=
    rt_tuple_inj_l read.2.1 (zhu_trace_tuple_image e sp)
  have de:v 24=e.map (s 0):=congrFun se 0
  have ae:(fun i:Fin 18=>v ⟨i.val,by omega⟩)=fun i=>e.map (a i):=
    rt_tuple_inj_l (de ▸ read.1) (zhu_trace_tuple_image e dp)
  have av i:v ⟨i.val,by omega⟩=e.map (a i):=congrFun ae i
  refine ⟨av,congrFun se 1,congrFun se 2,congrFun se 3,congrFun se 4,congrFun se 5,congrFun se 6,?_⟩
  have tr:=read.2.2.2.1
  obtain ⟨ht,hr,wh,hf,ho,law,ord,bp,pp,top⟩:=tr
  have fl:=read.2.2.2.2.2.2.2.1
  obtain ⟨ze,ow0,fh0,nh0,ih0,np,fs,base⟩:=fl
  have cl:=read.2.2.1
  obtain ⟨d,ba,zw,ne,eq,st⟩:=cl
  have ht0:M.TransitiveSet (a 1):=by
    intro x xH y yx
    exact e.mem.mp ((av 1) ▸ ht _ ((av 1).symm ▸ e.mem.mpr xH) _ (e.mem.mpr yx))
  have wh0:M.mem (a 0) (a 1):=e.mem.mp ((av 0) ▸ (av 1) ▸ wh)
  have hf0:M.IsSetFunctionFromTo I (a 2) (a 0) (a 1):=
    fn0_function_l K ((image_fn0_weak_iff_l K ZE.1 e.map e.inj e.full).mpr
      ((av 0) ▸ (av 1) ▸ (av 2) ▸ fn0_of_function_l (ZF.modelsKP ZE) hf))
  have ho0:M.IsSetSurjectiveOnto I (a 2) (a 0) (a 1):=by
    intro x xH
    obtain ⟨y,yw,yx⟩:=ho (e.map x) ((av 1).symm ▸ e.mem.mpr xH)
    obtain ⟨n,nw,rfl⟩:=(e.full (a 0) y).mp ((av 0) ▸ yw)
    refine ⟨n,nw,?_⟩
    exact (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 n x (a 2)).mpr
      ((av 2) ▸ yx)
  have fh:M.mem (a 3) (a 1):=e.mem.mp ((av 3) ▸ (av 1) ▸ fh0)
  have nh:M.mem (a 4) (a 1):=e.mem.mp ((av 4) ▸ (av 1) ▸ nh0)
  have ih:M.mem (a 5) (a 1):=e.mem.mp ((av 5) ▸ (av 1) ▸ ih0)
  have ow:M.mem (a 6) (a 0):=e.mem.mp ((av 6) ▸ (av 0) ▸ ow0)
  have npc:Npair_d I (a 0) (a 7):=vp_npair_reflect Z ZE e ((av 0) ▸ (av 7) ▸ ba.1)
  have one:M.mem (a 8) (a 0):=e.mem.mp ((av 8) ▸ (av 0) ▸ ba.2.2.1)
  have ps:M.MemberSubset (a 14) (a 3):=(image_subset_iff_l e.map e.inj e.full).mp
    ((av 14) ▸ (av 3) ▸ ((law.1 _).mp pp).1.1.1)
  have real (i:Fin 18)(rr:E.mem (e.map (a i)) Rstar):Fn0_d (a 0) (a 0) (a i):=
    (image_fn0_weak_iff_l K ZE.1 e.map e.inj e.full).mpr ((av 0) ▸ read.2.2.2.2.2.2.2.2.2.1 _ rr)
  exact zhu_gtg_low_marker Z hw ht0 wh0 hf0 ho0 fh nh ih ow npc one ps (real 15 xr) (real 16 fr) (real 17 gr)

#print axioms zhu_gtg_ground_low_marker
end UltimateL.RouteCol
