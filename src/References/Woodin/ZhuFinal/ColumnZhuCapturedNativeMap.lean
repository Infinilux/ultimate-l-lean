import ColumnZhuBadHighQueryTruth

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4300000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- The actual source embedding transfers to the original collapsed
bad model and high model, with exact native structure numbering. -/
theorem zhu_captured_native_map
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {X Y B D j c₀ R₀ c₁ R₁ : M.Domain}
    (xt : M.TransitiveSet X) (yt : M.TransitiveSet Y)
    (xn : Nonempty {x // M.mem x X}) (yn : Nonempty {y // M.mem y Y})
    (src : Smem_d I c₀ B R₀) (dst : Smem_d I c₁ D R₁)
    (xe : Rd_entry_d X B S.F0) (ye : Rd_entry_d Y D S.F0)
    (jX : M.mem j S.X) (jf : Fn0_d X Y j)
    (f : (rt_model_l X xn).Domain→(rt_model_l Y yn).Domain)
    (el : Pe_d f) (rows : ∀x,Rd_entry_d x.val (f x).val j) :
    ∃ g : (smdl_structure_l I (R:=R₀) src.1.2.1).Domain→(smdl_structure_l I (R:=R₁) dst.1.2.1).Domain,
      Pe_d g∧∀ (x : (rt_model_l X xn).Domain) (p : (smdl_structure_l I (R:=R₀) src.1.2.1).Domain),
        Rd_entry_d x.val p.val S.F0→Rd_entry_d (f x).val (g p).val S.F0 := by
  let N := smdl_structure_l I (R:=R₀) src.1.2.1
  let O := smdl_structure_l I (R:=R₁) dst.1.2.1
  let bn : Nonempty {x // M.mem x B} := N.nonempty
  let dn : Nonempty {x // M.mem x D} := O.nonempty
  obtain ⟨g,pe,gr⟩ := zhu_captured_elementary_map CM S hw xt yt xn yn bn dn xe ye jX jf f el rows
  refine ⟨g,?_,gr⟩
  intro n φ cl ρ
  let ζ : Env (rt_model_l B bn) n := ⟨ρ.bound,ρ.free⟩
  exact (smem_formula_l I src bn φ ζ).symm.trans ((pe φ cl ζ).trans
    (smem_formula_l I dst dn φ (image_env_l g ζ)))

/-- A native captured source map fixes the literal image of every
old parameter below the original fixed window. -/
theorem zhu_captured_native_fixed
    (S : ZhuFiniteAdequateCapture CM w η C A Φ)
    {X Y B D V c₀ R₀ c₁ R₁ : M.Domain}
    (xn : Nonempty {x // M.mem x X}) (yn : Nonempty {y // M.mem y Y})
    (src : Smem_d I c₀ B R₀) (dst : Smem_d I c₁ D R₁)
    (xe : Rd_entry_d X B S.F0)
    (f : (rt_model_l X xn).Domain→(rt_model_l Y yn).Domain)
    (fixed : ∀x,M.mem x.val V→(f x).val=x.val)
    (g : (smdl_structure_l I (R:=R₀) src.1.2.1).Domain→(smdl_structure_l I (R:=R₁) dst.1.2.1).Domain)
    (gr : ∀x p,Rd_entry_d x.val p.val S.F0→Rd_entry_d (f x).val (g p).val S.F0)
    {V0 : M.Domain} (ve : Rd_entry_d V V0 S.F0)
    (p : (smdl_structure_l I (R:=R₀) src.1.2.1).Domain)
    (pv : M.mem p.val V0) : (g p).val=p.val := by
  obtain ⟨x,edge⟩ := S.F0iso.onto p.val (S.W0tr _ (S.F0iso.function.bound_l xe).2 _ p.property)
  let x0 : (rt_model_l X xn).Domain := ⟨x,(S.F0iso.member x X p.val B edge xe).mpr p.property⟩
  have fx := fixed x0 ((S.F0iso.member x V p.val V0 edge ve).mpr pv)
  change (f x0).val=x at fx
  have gx : Rd_entry_d x (g p).val S.F0 := fx ▸ gr x0 p edge
  exact S.F0iso.function.2.2 x (S.F0iso.function.bound_l edge).1 (g p).val (S.F0iso.function.bound_l gx).2
    p.val (S.F0iso.function.bound_l edge).2 gx edge

#print axioms zhu_captured_native_map
#print axioms zhu_captured_native_fixed
end UltimateL.RouteCol
