import ColumnZhuIsoReal

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N E : Structure.{0}} (NZ : N.Models ZF) (EZ : E.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP NZ)
local_alias "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l
set_option maxHeartbeats 5600000

/-- Explicit nonzero-stage representation of one symmetric real. -/
noncomputable def ZhuRpNonzero {N : Structure.{0}} (NZ : N.Models ZF)
    (o ω η P R : N.Domain) (G : N.Domain→Prop) (x : (ext N NZ P R P G).Domain) : Prop :=
  ∃ n C S b, N.mem n ω∧n≠o∧Fp_stage_d NZ ω η n C S b∧
    let H := fun p=>N.mem p C∧G p
    let X := ext N NZ C S C H
    ∃ j : N.Domain→X.Domain,(∀ a,Gval_d N C S C H a (j a))∧
      ∃ τ y,Qval_d N C S C H τ y∧Qval_d N P R P G τ x∧Fn0_d (j ω) (j ω) y

/-- Every specified coherent pair of full and prefix maps transfers
the actual nonempty-prefix symmetric-real predicate in both directions.
The target may have more sets; its old natural indices and canonical
product prefix carriers are pulled back through the full ground map. -/
theorem zhu_coherent_nonzero_transfer
    (j : FullMap N E)
    {o ω η P R W : N.Domain} (hw : N.IsOmega ω)
    (heights : N.IsSetFunctionFromTo I η ω W) (prod : Fp_product_d NZ ω η P R)
    {G : N.Domain→Prop} (g : Generic_d N P R P G)
    {K : E.Domain→Prop} (kg : Generic_d E (j.map P) (j.map R) (j.map P) K)
    (f : (ext N NZ P R P G).Domain→(ext E EZ (j.map P) (j.map R) (j.map P) K).Domain)
    (coherent : ∀ n C S b,N.mem n ω→n≠o→Fp_stage_d NZ ω η n C S b→
      let H := fun p=>N.mem p C∧G p
      let K' := fun p=>E.mem p (j.map C)∧K p
      let X := ext N NZ C S C H
      let Y := ext E EZ (j.map C) (j.map S) (j.map C) K'
      ∃ e : X.Domain→Y.Domain,(∀ a b,X.mem a b↔Y.mem (e a) (e b))∧
        Function.Injective e∧Function.Surjective e∧
        (∀ a x,Gval_d N C S C H a x↔Gval_d E (j.map C) (j.map S) (j.map C) K' (j.map a) (e x))∧
        ∀ x y,(∃ τ,Qval_d N C S C H τ x∧Qval_d N P R P G τ y)↔
          ∃ σ,Qval_d E (j.map C) (j.map S) (j.map C) K' σ (e x)∧
            Qval_d E (j.map P) (j.map R) (j.map P) K σ (f y)) :
    ∀ x,ZhuRpNonzero NZ o ω η P R G x↔
      ZhuRpNonzero EZ (j.map o) (j.map ω) (j.map η) (j.map P) (j.map R) K (f x) := by
  have hw' := image_omega_kp_l j.map j.inj j.full NZ (ZF.modelsKP EZ) hw
  have hj := image_function_l (hEN:=EZ.1) (hPN:=KP.exists_pair (ZF.modelsKP EZ)) j.map j.inj j.full heights
  have product' := prod.ground_image_l NZ EZ j.map j.inj j.full hw hw' heights
  have stageTransfer {n C S b : N.Domain} (nw : N.mem n ω) (ne : n≠o) (stage : Fp_stage_d NZ ω η n C S b)
      (x : (ext N NZ P R P G).Domain) :
      (let H := fun p=>N.mem p C∧G p
       let X := ext N NZ C S C H
       ∃ j0 : N.Domain→X.Domain,(∀ a,Gval_d N C S C H a (j0 a))∧
         ∃ τ y,Qval_d N C S C H τ y∧Qval_d N P R P G τ x∧Fn0_d (j0 ω) (j0 ω) y)↔
      (let H := fun p=>E.mem p (j.map C)∧K p
       let Y := ext E EZ (j.map C) (j.map S) (j.map C) H
       ∃ j0 : E.Domain→Y.Domain,(∀ a,Gval_d E (j.map C) (j.map S) (j.map C) H a (j0 a))∧
         ∃ τ y,Qval_d E (j.map C) (j.map S) (j.map C) H τ y∧
           Qval_d E (j.map P) (j.map R) (j.map P) K τ (f x)∧Fn0_d (j0 (j.map ω)) (j0 (j.map ω)) y) := by
    dsimp only
    let H := fun p=>N.mem p C∧G p
    let K' := fun p=>E.mem p (j.map C)∧K p
    let X := ext N NZ C S C H
    let Y := ext E EZ (j.map C) (j.map S) (j.map C) K'
    have nw' := (image_member_l j.map j.inj j.full).mpr nw
    have stage' := stage.ground_image_l NZ EZ j.map j.inj j.full hw hw' heights nw
    obtain ⟨h,_,_,_,_,_⟩ := stage.stage.extension_l NZ prod hw nw heights g
    obtain ⟨k,_,_,_,_,_⟩ := stage'.stage.extension_l EZ product' hw' nw' hj kg
    have XZ := preserves_zf_l (stage.stage.order_l NZ) NZ h
    have YZ := preserves_zf_l (stage'.stage.order_l EZ) EZ k
    obtain ⟨e,em,ei,eo,eg,ev⟩ := coherent n C S b nw ne stage
    have ef := zhu_iso_full e em eo
    obtain ⟨p,hp⟩ := h.inhabited
    obtain ⟨a,acheck,afull,ainj⟩ := check_map_l (stage.stage.order_l NZ) NZ h hp
    have ag x := (gval_check_map_l (stage.stage.order_l NZ) NZ h hp a acheck x (a x)).mpr rfl
    obtain ⟨q,kq⟩ := k.inhabited
    obtain ⟨d,dcheck,dfull,dinj⟩ := check_map_l (stage'.stage.order_l EZ) EZ k kq
    have dg x := (gval_check_map_l (stage'.stage.order_l EZ) EZ k kq d dcheck x (d x)).mpr rfl
    have eqω : e (a ω)=d (j.map ω) := ((eg ω (a ω)).mp (ag ω)).unique_l
      (stage'.stage.order_l EZ) EZ k (dg (j.map ω))
    have real y : Fn0_d (a ω) (a ω) y↔Fn0_d (d (j.map ω)) (d (j.map ω)) (e y) :=
      eqω ▸ (zhu_full_fn0_iff XZ YZ e ei ef (D:=a ω) (R:=a ω) (x:=y))
    constructor
    · rintro ⟨a',a'g,τ,y,ty,tx,fy⟩
      have eq := (a'g ω).unique_l (stage.stage.order_l NZ) NZ h (ag ω)
      obtain ⟨σ,ss,st⟩ := (ev y x).mp ⟨τ,ty,tx⟩
      exact ⟨d,dg,σ,e y,ss,st,(real y).mp (eq ▸ fy)⟩
    · rintro ⟨d',d'g,σ,z,sz,sx,fz⟩
      have eq := (d'g (j.map ω)).unique_l (stage'.stage.order_l EZ) EZ k (dg (j.map ω))
      obtain ⟨y,rfl⟩ := eo z
      obtain ⟨τ,ty,tx⟩ := (ev y x).mpr ⟨σ,sz,sx⟩
      exact ⟨a,ag,τ,y,ty,tx,(real y).mpr (eq ▸ fz)⟩
  intro x
  constructor
  · rintro ⟨n,C,S,b,nw,ne,stage,h⟩
    exact ⟨j.map n,j.map C,j.map S,j.map b,(image_member_l j.map j.inj j.full).mpr nw,
      fun e=>ne (j.inj e),stage.ground_image_l NZ EZ j.map j.inj j.full hw hw' heights nw,
      (stageTransfer nw ne stage x).mp h⟩
  · rintro ⟨n',C',S',b',nw',ne',stage',h⟩
    obtain ⟨n,nw,rfl⟩ := (j.full ω n').mp nw'
    have ne : n≠o := fun e=>ne' (congrArg j.map e)
    obtain ⟨C,S,b,stage⟩ := prod.stage_l NZ hw nw heights
    have native := stage.ground_image_l NZ EZ j.map j.inj j.full hw hw' heights nw
    obtain ⟨rfl,rfl,rfl⟩ := stage'.unique_l EZ native
    exact ⟨n,C,S,b,nw,ne,stage,(stageTransfer nw ne stage x).mpr h⟩

#print axioms zhu_coherent_nonzero_transfer
end UltimateL.RouteCol
