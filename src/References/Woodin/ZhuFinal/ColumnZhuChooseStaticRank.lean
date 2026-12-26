import ColumnZhuActualGlobalPair
import ColumnZhuRankWindowChoose

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6000000

/-- One genuine inaccessible rank is selected from the actual
fixed ground packet, before any variable tail or real birth is
chosen.  All fixed fields, not all arbitrary future names, are
literal members of this rank. -/
theorem zhu_choose_static_rank
    {w lam Rold HF P_low S k l n U0 B0 α β:M.Domain}
    (hw:M.IsOmega w)(ol:M.IsOrdinal lam)
    (larg:∀a,M.IsOrdinal a→∃m,M.mem a m∧M.IsRegularCardinal I m∧M.IsStrongLimitCardinal I m)
    (a:Fin 18→M.Domain)(s:Fin 9→M.Domain):
    ∃ m Vm,M.mem w m∧M.mem lam m∧M.IsRegularCardinal I m∧M.IsStrongLimitCardinal I m∧V_d I m Vm∧
      M.mem Rold Vm∧M.mem HF Vm∧M.mem P_low Vm∧
      (∀i,M.mem (a i) Vm)∧(∀i,M.mem (s i) Vm)∧
      (M.mem S Vm∧M.mem k Vm∧M.mem l Vm∧M.mem n Vm∧M.mem U0 Vm∧M.mem B0 Vm)∧
      M.mem α Vm∧M.mem β Vm∧
      ∃ dn:Nonempty {x // M.mem x Vm},(rt_model_l Vm dn).Models ZF:=by
  let d:Fin 11→M.Domain:=fun i=>[Rold,HF,P_low,S,k,l,n,U0,B0,α,β].get i
  let c:Fin 38→M.Domain:=fun i=>if h:i.val<18 then a ⟨i.val,h⟩ else
    if h':i.val<27 then s ⟨i.val-18,by omega⟩ else d ⟨i.val-27,by omega⟩
  let id:FullMap M M:=⟨fun x=>x,fun _ _ h=>h,fun a y=>⟨fun h=>⟨y,h,rfl⟩,by rintro ⟨x,h,rfl⟩;exact h⟩⟩
  obtain ⟨m,Vm,_,wm,lm,_,reg,str,rank,_,cm,_⟩:=
    zhu_gtg_choose_window CM CM id (fun a _=>⟨a,rfl⟩) larg hw ol ol c (fun _ :Fin 1=>w)
  have ad i:M.mem (a i) Vm:=by
    have hh:=cm ⟨i.val,by omega⟩
    change M.mem (if p:i.val<18 then a ⟨i.val,p⟩ else _) Vm at hh
    rw [dite_eq_left i.isLt] at hh;exact hh
  have sd i:M.mem (s i) Vm:=by
    have hh:=cm ⟨i.val+18,by omega⟩
    change M.mem (if p:i.val+18<18 then _ else if p':i.val+18<27 then s ⟨i.val+18-18,by omega⟩ else _) Vm at hh
    rw [dite_eq_right (by omega),dite_eq_left (by omega)] at hh
    have eq:(⟨i.val+18-18,by omega⟩:Fin 9)=i:=Fin.ext (by change i.val+18-18=i.val; omega)
    exact eq ▸ hh
  have dd i:M.mem (d i) Vm:=by
    have hh:=cm ⟨i.val+27,by omega⟩
    change M.mem (if p:i.val+27<18 then _ else if p':i.val+27<27 then _ else d ⟨i.val+27-27,by omega⟩) Vm at hh
    rw [dite_eq_right (by omega),dite_eq_right (by omega)] at hh
    have eq:(⟨i.val+27-27,by omega⟩:Fin 11)=i:=Fin.ext (by change i.val+27-27=i.val; omega)
    exact eq ▸ hh
  have wo:=ZF.v_ordinal_mem_l I Z rank wm
  let dn:Nonempty {x // M.mem x Vm}:=⟨⟨w,wo⟩⟩
  obtain ⟨c0,T,sm,zc⟩:=zc_inaccessible_l CM hw wm reg str rank
  let DZ:=ZFC.models_zf_l (zc.membership_l I Z hw sm dn)
  exact ⟨m,Vm,wm,lm,reg,str,rank,dd 0,dd 1,dd 2,ad,sd,
    ⟨dd 3,dd 4,dd 5,dd 6,dd 7,dd 8⟩,dd 9,dd 10,dn,DZ⟩

#print axioms zhu_choose_static_rank
end UltimateL.RouteCol
