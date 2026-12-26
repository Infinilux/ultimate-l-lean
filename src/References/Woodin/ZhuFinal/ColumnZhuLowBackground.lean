import ColumnZhuGroundLowGeneric

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2800000

/-- Exact native background extension of a true low inaccessible rank.
The actual generic is only generic over this rank, not the ambient
ground. The full true transitive extension is the native internal
background quotient construction. -/
structure ZhuLowBackground (D Q R K : M.Domain) where
  c : M.Domain
  T : M.Domain
  source : Smem_d I c D T
  transitive : M.TransitiveSet D
  native : (smdl_structure_l I (R:=T) source.1.2.1).Models ZFC
  qD : M.mem Q D
  rD : M.mem R D
  order : Cond_order_d (smdl_structure_l I (R:=T) source.1.2.1) ⟨Q,qD⟩ ⟨R,rD⟩ ⟨Q,qD⟩
  gset : Gset_d Q R Q D K
  Y : M.Domain
  Ytr : M.TransitiveSet Y
  e : (extension_l (smdl_structure_l I (R:=T) source.1.2.1) (ZFC.models_zf_l native)
    ⟨Q,qD⟩ ⟨R,rD⟩ ⟨Q,qD⟩ (fun p=>M.mem p.val K)).Domain→M.Domain
  range : ∀ x,M.mem (e x) Y
  inj : Function.Injective e
  full : ∀ x y,M.mem y (e x)↔∃ a,(extension_l (smdl_structure_l I (R:=T) source.1.2.1)
    (ZFC.models_zf_l native) ⟨Q,qD⟩ ⟨R,rD⟩ ⟨Q,qD⟩ (fun p=>M.mem p.val K)).mem a x ∧ e a=y
  checks : ∀ a x,Gval_d (smdl_structure_l I (R:=T) source.1.2.1)
    ⟨Q,qD⟩ ⟨R,rD⟩ ⟨Q,qD⟩ (fun p=>M.mem p.val K) a x → e x=a.val
  onto : ∀ y,M.mem y Y→∃ x,e x=y

theorem zhu_low_background
    {D Q R K : M.Domain}
    (tr : M.TransitiveSet D)
    (dn : Nonempty {x // M.mem x D})
    (native : (rt_model_l D dn).Models ZFC)
    (qD : M.mem Q D) (rD : M.mem R D)
    (order : Cond_order_d M Q R Q)
    (gset : Gset_d Q R Q D K) :
    Nonempty (ZhuLowBackground CM D Q R K) := by
  obtain ⟨c,T,sm,rr⟩ := smdl_membership_l I Z (dn.elim fun x=>⟨x.val,x.property⟩)
  let source : Smem_d I c D T := ⟨sm,rr⟩
  let N := smdl_structure_l I (R:=T) source.1.2.1
  have NC : N.Models ZFC := by
    refine ⟨?_,?_⟩
    · refine ⟨fun a b h=>Subtype.ext (Z.1.eq_of_same_members a.val b.val (fun x=>?_))⟩
      constructor
      · intro xa
        let xN : N.Domain := ⟨x,tr a.val a.property x xa⟩
        exact ((source.2 x b.val).mp ((h xN).mp ((source.2 x a.val).mpr ⟨xN.property,a.property,xa⟩))).2.2
      · intro xb
        let xN : N.Domain := ⟨x,tr b.val b.property x xb⟩
        exact ((source.2 x a.val).mp ((h xN).mpr ((source.2 x b.val).mpr ⟨xN.property,b.property,xb⟩))).2.2
    ·
      intro s hs
      rw [Structure.satisfiesSentence_iff]
      intro free
      exact (smem_formula_l I source dn s.formula ⟨Fin.elim0,free⟩).mp
        ((Structure.satisfiesSentence_iff (rt_model_l D dn) s).mp (native.2 s hs) free)
  let NZ := ZFC.models_zf_l NC
  let QN : N.Domain := ⟨Q,qD⟩
  let RN : N.Domain := ⟨R,rD⟩
  have O : Cond_order_d N QN RN QN := image_cond_order_reflect_l (ZF.modelsKP NZ) Z.1 Subtype.val
    (fun _ _ eq=>Subtype.ext eq) (smem_full_l I source tr) order
  obtain ⟨Y,e,Ytr,range,inj,full,checks,onto⟩ := bg_extension_l Z source tr NZ O gset
  let result : ZhuLowBackground CM D Q R K := {
    c := c
    T := T
    source := source
    transitive := tr
    native := NC
    qD := qD
    rD := rD
    order := O
    gset := gset
    Y := Y
    Ytr := Ytr
    e := e
    range := range
    inj := inj
    full := full
    checks := checks
    onto := onto }
  exact ⟨result⟩

#print axioms zhu_low_background
end UltimateL.RouteCol
