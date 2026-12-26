import RouteGProjectiveName


namespace UltimateL.RouteA
open UltimateL.Intro
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.RankMarker UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


local_alias "P₀" => ZF.models_kpi_l Z


set_option maxHeartbeats 1800000 in
theorem low_ordinal_request_of_unique_formula {w α X x : M.Domain} (hw : M.IsOmega w)
    (suc : M.SuccessorOf α w) (rX : V_d J α X) (hx : M.mem x X)
    {d : Nat} (φ : UnarySchema d) (η : Env (rt_model_l X ⟨⟨x,hx⟩⟩) d)
    (ord : ∀ i,M.IsOrdinal (η.bound i).val)
    (unique : ∀ y, φ.denote η y ↔ y.val=x) : HfOrdinalRequest J x := by
  let N := rt_model_l X ⟨⟨x,hx⟩⟩
  have tx := v_transitive_l J rX
  obtain ⟨e,he,ew⟩ := hw.1.1
  have eX : M.mem e X := ZF.v_ordinal_subset_l J Z rX e ((suc e).mpr (.inl ew))
  let p₀ : Fin d → M.Domain := fun i=>(η.bound i).val
  obtain ⟨B,_,b⟩ := ZF.finite_params_l J Z hw (Fin.cases e p₀)
  have eB := (b e).mpr ⟨0,rfl⟩
  have par i : M.mem (p₀ i) B := (b _).mpr ⟨i.succ,rfl⟩
  have ob v (hv : M.mem v B) : M.IsOrdinal v := by
    obtain ⟨i,rfl⟩ := (b v).mp hv
    exact Fin.cases (Structure.IsOrdinal.of_no_members he) ord i
  have BX : M.MemberSubset B X := by
    intro v hv
    obtain ⟨i,rfl⟩ := (b v).mp hv
    exact Fin.cases eX (fun j=>(η.bound j).property) i
  obtain ⟨a,n,s,⟨m,F,k,prog⟩,nw,fn,comp⟩ := source_finite_compile_l J Z hw he eB φ.code.erase φ.code.closed p₀ par
  obtain ⟨p,ps⟩ := oc_seq_exists_l J Z nw ⟨⟨hw.members_areOrdinals K n nw,fn.1,fn.2.1⟩,fun _ _ v iv => ob v (fn.output_mem_of_pairMember iv)⟩
  obtain ⟨z,az⟩ := sc_num_exists_l J Z hw prog
  obtain ⟨c,R,hM,hR⟩ := smdl_membership_l J Z ⟨e,eX⟩
  let ν : Env (smdl_structure_l J (R:=R) hM.2.1) d := ⟨fun j=>⟨p₀ j,(η.bound j).property⟩,fun _=>⟨e,eX⟩⟩
  let θ : Env M d := ⟨p₀,fun _=>e⟩
  have decode' (y : M.Domain) : Ssk_mem_d J w X e a e s y ↔ M.mem y X ∧ y=x := by
    rw [ssk_mem_decode_l J Z.1 ⟨hM,hR⟩]
    apply and_congr_right
    intro hy
    let y' : N.Domain := ⟨y,hy⟩
    have one := lr_rel_decode_l J hM hR tx φ.code.erase φ.code.closed (ν.push ⟨y,hy⟩) ((θ.push y).push X)
      .newest (fun i=> .bound i.succ) rfl (Fin.cases rfl (fun _=>rfl))
    have two := sc_relative_sat_l tx ⟨⟨x,hx⟩⟩ φ.code.erase φ.code.closed (η.push y') ((θ.push y).push X)
      .newest (fun i=> .bound i.succ) rfl (Fin.cases rfl (fun _=>rfl))
    exact (comp X c R hM BX ν (fun _=>rfl) ⟨y,hy⟩).trans (one.symm.trans (two.trans
      ((UnarySchema.denote_iff φ η y').symm.trans (unique y'))))
  have oc : Od_code_d J α z p x := ⟨w,X,e,a,s,hw,rX,he,eX,az,ps,(decode' x).mpr ⟨hx,rfl⟩,fun y hy=>((decode' y).mp hy).2⟩
  obtain ⟨oa,oz,op⟩ := od_code_types_l J Z oc
  obtain ⟨t,at'⟩ := oc_pair_exists_l J Z oa oz
  obtain ⟨q,pq⟩ := oc_pair_exists_l J Z (oc_pair_types_l J Z at').2.2 op
  exact ⟨w,α,z,p,t,q,hw,suc,at',pq,α,z,p,t,at',pq,oc⟩

#print axioms low_ordinal_request_of_unique_formula
end UltimateL.RouteA
