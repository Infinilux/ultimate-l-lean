import ColumnZhuWindowZeroAgreement

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000

/-- The actual original full Baire set belongs to its marked high
rank. Hence the rank's native Baire set is literally that SAME set,
not a guessed real-space restriction. -/
theorem zhu_window_native_baire {w R D:M.Domain}(hw:M.IsOmega w)
    (real:Baire_d I w R) (tr:M.TransitiveSet D)
    (wd:M.mem w D) (rd:M.mem R D)
    (DZ:(rt_model_l D ⟨⟨w,wd⟩⟩).Models ZF):
    Baire_d (kp_pair_l (ZF.modelsKP DZ)) ⟨w,wd⟩ ⟨R,rd⟩:=by
  obtain ⟨R0,rD,br,read⟩:=zhu_literal_baire_read CM tr wd DZ hw
  have eq:R0=R:=Z.1.eq_of_same_members _ _ fun r=>by
    rw [read]
    exact ⟨fun h=>(real.2 r).mpr (fn0_function_l (ZF.modelsKP Z) h.2),
      fun h=>⟨tr R rd r h,fn0_of_function_l (ZF.modelsKP Z) ((real.2 r).mp h)⟩⟩
  exact (Subtype.ext eq : (⟨R0,rD⟩:(rt_model_l D ⟨⟨w,wd⟩⟩).Domain)=⟨R,rd⟩) ▸ br

/-- The original marked whole Baire set's evaluated literal image
is exactly the complete moved Baire set produced by the common
symmetric product. This identifies the fourth universal-law pin. -/
theorem zhu_window_baire_row
    {w η C A D R Rstar:M.Domain}{Φ:List Lr_formula}
    (S:ZhuFiniteAdequateCapture CM w η C A Φ) (hw:M.IsOmega w)
    (high:ZhuHighRankPair CM S D) (dt:M.TransitiveSet D)
    (wd:M.mem w D) (rd:M.mem R D)
    (DZ:(rt_model_l D ⟨⟨w,wd⟩⟩).Models ZF)
    (real:Baire_d I w R) (RX:M.mem R S.X)
    (we:Rd_entry_d w w S.FU)
    (rs:M.mem Rstar high.moved)
    (bs:Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l high.movedZF))) ⟨w,high.movedw⟩ ⟨Rstar,rs⟩):
    Rd_entry_d R Rstar S.FU:=by
  obtain ⟨R1,_,edge⟩:=S.FUiso.function.2.1 R (S.XE _ RX)
  have r1:M.mem R1 high.moved:=(S.FUiso.member R D R1 high.moved edge high.movedEdge).mp rd
  let N:=rt_model_l D ⟨⟨w,wd⟩⟩
  let E:=rt_model_l high.moved ⟨⟨w,high.movedw⟩⟩
  let EZ:=ZFC.models_zf_l high.movedZF
  let ρ:Env N 2:=⟨fun i=>[⟨w,wd⟩,⟨R,rd⟩].get i,fun _=>⟨w,wd⟩⟩
  let ζ:Env E 2:=⟨fun i=>[⟨w,high.movedw⟩,⟨R1,r1⟩].get i,fun _=>⟨w,high.movedw⟩⟩
  have moved:=high.moved_query CM S hw dt (baire_m (𝒞:=kpair_convention_l) (.bound 0) (.bound 1))
    (baire_free_l _ _ rfl rfl) ⟨⟨w,wd⟩⟩ ρ ζ (Fin.cases we (Fin.cases edge (fun i=>i.elim0)))
  have br0:=zhu_window_native_baire CM hw real dt wd rd DZ
  have br1: Baire_d (kp_pair_l (ZF.modelsKP EZ)) ⟨w,high.movedw⟩ ⟨R1,r1⟩:=
    (baire_sat_l (kp_pair_l (ZF.modelsKP EZ)) EZ.1 ζ (.bound 0) (.bound 1)).mp
      (moved.mp ((baire_sat_l (kp_pair_l (ZF.modelsKP DZ)) DZ.1 ρ (.bound 0) (.bound 1)).mpr br0))
  have eq:=ds_space_unique_l (kp_pair_l (ZF.modelsKP EZ)) EZ.1 br1.2 bs.2
  have eqR:R1=Rstar:=congrArg Subtype.val eq
  exact eqR ▸ edge

#print axioms zhu_window_native_baire
#print axioms zhu_window_baire_row
end UltimateL.RouteCol
