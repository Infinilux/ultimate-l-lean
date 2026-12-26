import ColumnZhuBGValues

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2800000

theorem ZhuLowBackground.target_native {D Q R K : M.Domain}
    (B : ZhuLowBackground CM D Q R K) :
    ∃ hn : Nonempty {x // M.mem x B.Y},(rt_model_l B.Y hn).Models ZFC := by
  let N := smdl_structure_l I (R:=B.T) B.source.1.2.1
  let NZ := ZFC.models_zf_l B.native
  let G : N.Domain→Prop := fun p=>M.mem p.val K
  let E := extension_l N NZ ⟨Q,B.qD⟩ ⟨R,B.rD⟩ ⟨Q,B.qD⟩ G
  have gen := ((B.source.generic_code_l I Z.1 B.transitive (ZF.modelsKP NZ)
    ⟨Q,B.qD⟩ ⟨R,B.rD⟩ ⟨Q,B.qD⟩ K).mp B.gset).2
  have CE : E.Models ZFC := preserves_zfc_l B.order B.native gen
  let hn : Nonempty {x // M.mem x B.Y} := ⟨⟨B.e (Classical.choice E.nonempty),B.range _⟩⟩
  let Y := rt_model_l B.Y hn
  let f : E.Domain→Y.Domain := fun x=>⟨B.e x,B.range x⟩
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨x,eq⟩ := B.onto y.val y.property
    exact ⟨x,Subtype.ext eq⟩
  have mem x y : E.mem x y↔Y.mem (f x) (f y) :=
    ⟨fun h=>(B.full y (B.e x)).mpr ⟨x,h,rfl⟩,fun h=>by
      obtain ⟨z,zy,eq⟩ := (B.full y (B.e x)).mp h
      exact B.inj eq ▸ zy⟩
  refine ⟨hn,?_,?_⟩
  · refine ⟨fun a b h=>Subtype.ext (Z.1.eq_of_same_members _ _ fun y=>?_)⟩
    constructor
    · intro hy
      let v : Y.Domain := ⟨y,B.Ytr a.val a.property y hy⟩
      exact (h v).mp hy
    · intro hy
      let v : Y.Domain := ⟨y,B.Ytr b.val b.property y hy⟩
      exact (h v).mpr hy
  · intro s hs
    rw [Structure.satisfiesSentence_iff]
    intro free
    let ρ : Env E 0 := ⟨Fin.elim0,fun i=>Classical.choose (onto (free i))⟩
    have eq : image_env_l f ρ=⟨Fin.elim0,free⟩ := by
      rw [image_env_l, Env.mk.injEq]
      exact ⟨funext (fun i=>Fin.elim0 i),funext (fun i=>Classical.choose_spec (onto (free i)))⟩
    exact eq ▸ (formula_image_l f onto mem s.formula ρ).mp
      ((Structure.satisfiesSentence_iff E s).mp (CE.2 s hs) ρ.free)

theorem ZhuLowBackground.ground_filter {D Q R K : M.Domain}
    (B : ZhuLowBackground CM D Q R K) : M.MemberSubset D B.Y ∧ M.mem K B.Y := by
  let N := smdl_structure_l I (R:=B.T) B.source.1.2.1
  let NZ := ZFC.models_zf_l B.native
  let G : N.Domain→Prop := fun p=>M.mem p.val K
  let E := extension_l N NZ ⟨Q,B.qD⟩ ⟨R,B.rD⟩ ⟨Q,B.qD⟩ G
  have gen := ((B.source.generic_code_l I Z.1 B.transitive (ZF.modelsKP NZ)
    ⟨Q,B.qD⟩ ⟨R,B.rD⟩ ⟨Q,B.qD⟩ K).mp B.gset).2
  obtain ⟨b,bG⟩ := gen.inhabited
  obtain ⟨j,ck,jf,ji⟩ := check_map_l B.order NZ gen bG
  have ground a : Gval_d N ⟨Q,B.qD⟩ ⟨R,B.rD⟩ ⟨Q,B.qD⟩ G a (j a) :=
    (gval_check_map_l B.order NZ gen bG j ck a (j a)).mpr rfl
  have pins a := B.checks a (j a) (ground a)
  refine ⟨?_,?_⟩
  · intro a ha
    have eq : B.e (j ⟨a,ha⟩)=a := pins ⟨a,ha⟩
    rw [← eq]
    exact B.range _
  obtain ⟨H,hr,_⟩ := gen.value_set_l NZ B.order j ground
  have eq : B.e H=K := by
    apply Z.1.eq_of_same_members
    intro x
    rw [B.full]
    constructor
    · rintro ⟨v,vH,rfl⟩
      obtain ⟨p,pG,rfl⟩ := (hr v).mp vH
      change M.mem p.val K at pG
      rw [pins p]
      exact pG
    · intro hx
      have xq := (B.gset.1 x hx).1
      let p : N.Domain := ⟨x,B.transitive Q B.qD x xq⟩
      exact ⟨j p,(hr _).mpr ⟨p,hx,rfl⟩,pins p⟩
  exact Eq.mp (congrArg (fun k=>M.mem k B.Y) eq) (B.range H)

#print axioms ZhuLowBackground.target_native
#print axioms ZhuLowBackground.ground_filter
end UltimateL.RouteCol
