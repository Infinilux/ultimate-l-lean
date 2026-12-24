import UltimateL_WoodinGHSteelNewStageSection
import YesMetaZFC.Model.Forcing.Collapse.ProductStepCoherence
import YesMetaZFC.Model.Forcing.Collapse.ProductQueryTop

/-! Actual coherent first-block absorption preserves the entire symmetric
real set, not just each ground real or a selected fixed real parameter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l

/-- The literal nonempty-stage chart. Its common-name condition
is evaluated in both full extensions, with no arbitrary image
predicate substituted for the actual prefix-stage real set. -/
structure GhSymmetricJointChart (w A P R Q T J U n : M.Domain)
    (G F : M.Domain → Prop)
    (f : (ext M Z P R P G).Domain → (ext M Z J U J F).Domain) where
  C : M.Domain
  S : M.Domain
  b : M.Domain
  D : M.Domain
  V : M.Domain
  stage : Fp_stage_d Z w A n C S b
  joint : Prod_d Z Q T C S D V
  order : Cond_order_d M D V D
  small : Generic_d M C S C (fun p => M.mem p C ∧ G p)
  gen : Generic_d M D V D (fun p => M.mem p D ∧ F p)
  e : (ext M Z C S C (fun p => M.mem p C ∧ G p)).Domain →
    (ext M Z D V D (fun p => M.mem p D ∧ F p)).Domain
  mem : ∀ a b, (ext M Z C S C (fun p => M.mem p C ∧ G p)).mem a b ↔
    (ext M Z D V D (fun p => M.mem p D ∧ F p)).mem (e a) (e b)
  inj : Function.Injective e
  onto : Function.Surjective e
  ground : ∀ a x, Gval_d M C S C (fun p => M.mem p C ∧ G p) a x ↔
    Gval_d M D V D (fun p => M.mem p D ∧ F p) a (e x)
  common : ∀ x y,
    (∃ τ, Qval_d M C S C (fun p => M.mem p C ∧ G p) τ x ∧ Qval_d M P R P G τ y) ↔
    ∃ σ, Qval_d M D V D (fun p => M.mem p D ∧ F p) σ (e x) ∧ Qval_d M J U J F σ (f y)

/-- A completely literal real from the joint prefix extension:
both the prefix and global evaluations use the same actual name. -/
def GhSymmetricJointChart.Real {w A P R Q T J U n : M.Domain}
    {G F : M.Domain → Prop}
    {f : (ext M Z P R P G).Domain → (ext M Z J U J F).Domain}
    (c : GhSymmetricJointChart Z w A P R Q T J U n G F f)
    (y : (ext M Z J U J F).Domain) : Prop :=
  ∃ k : M.Domain → (ext M Z c.D c.V c.D (fun p => M.mem p c.D ∧ F p)).Domain,
    (∀ a, Gval_d M c.D c.V c.D (fun p => M.mem p c.D ∧ F p) a (k a)) ∧
    ∃ σ z, Qval_d M c.D c.V c.D (fun p => M.mem p c.D ∧ F p) σ z ∧
      Qval_d M J U J F σ y ∧ Fn0_d (k w) (k w) z

/-- A uniform stage chart with all its original ground checks. -/
private theorem gh_joint_chart_real_iff {w A P R Q T J U n : M.Domain}
    {G F : M.Domain → Prop}
    {f : (ext M Z P R P G).Domain → (ext M Z J U J F).Domain}
    (c : GhSymmetricJointChart Z w A P R Q T J U n G F f)
    (y : (ext M Z P R P G).Domain) :
    c.Real Z (f y) ↔
      ∃ k : M.Domain → (ext M Z c.C c.S c.C (fun p => M.mem p c.C ∧ G p)).Domain,
      (∀ a, Gval_d M c.C c.S c.C (fun p => M.mem p c.C ∧ G p) a (k a)) ∧
      ∃ τ x, Qval_d M c.C c.S c.C (fun p => M.mem p c.C ∧ G p) τ x ∧
      Qval_d M P R P G τ y ∧ Fn0_d (k w) (k w) x := by
  let D := ext M Z c.C c.S c.C (fun p => M.mem p c.C ∧ G p)
  let E := ext M Z c.D c.V c.D (fun p => M.mem p c.D ∧ F p)
  let O := c.stage.stage.order_l Z
  have ZD : D.Models ZF := preserves_zf_l O Z c.small
  have ZE : E.Models ZF := preserves_zf_l c.order Z c.gen
  let e := c.e
  have ei := c.inj
  have ef a b : E.mem b (e a) ↔ ∃ x, D.mem x a ∧ e x = b := by
    constructor
    · intro h
      obtain ⟨x,rfl⟩ := c.onto b
      exact ⟨x,(c.mem x a).mpr h,rfl⟩
    · rintro ⟨x,h,rfl⟩
      exact (c.mem x a).mp h
  obtain ⟨p,hp⟩ := c.small.inhabited
  obtain ⟨j,check,_,_⟩ := check_map_l O Z c.small hp
  have jg a := (gval_check_map_l O Z c.small hp j check a (j a)).mpr rfl
  have real (a b : D.Domain) : Fn0_d a a b ↔ Fn0_d (e a) (e a) (e b) :=
    by transferₛ via e using [ZD.1]
  constructor
  · rintro ⟨k,kg,σ,z,sz,sy,fn⟩
    obtain ⟨x,xe⟩ := c.onto z
    have eq a : k a = e (j a) := (kg a).unique_l c.order Z c.gen ((c.ground a (j a)).mp (jg a))
    obtain ⟨τ,tx,ty⟩ := (c.common x y).mpr ⟨σ,xe.symm ▸ sz,sy⟩
    refine ⟨j,jg,τ,x,tx,ty,(real _ _).mpr ?_⟩
    change Fn0_d (e (j w)) (e (j w)) (c.e x)
    rw [xe, ← eq w]
    exact fn
  · rintro ⟨k,kg,τ,x,tx,ty,fn⟩
    obtain ⟨σ,sz,sy⟩ := (c.common x y).mp ⟨τ,tx,ty⟩
    exact ⟨e ∘ k,(fun a => (c.ground a (k a)).mp (kg a)),σ,e x,sz,sy,(real _ _).mp fn⟩

/-- Replace the possibly empty source stage by a nonempty actual
stage. No new real or change in the full generic is involved. -/
private theorem gh_rp_nonempty_stage {w A P R W o one : M.Domain}
    (hw : M.IsOmega w) (ho : M.mem o w) (empty : ∀ x, ¬ M.mem x o)
    (hone : M.mem one w) (suc : M.SuccessorOf one o)
    (heights : M.IsSetFunctionFromTo I A w W) (product : Fp_product_d Z w A P R)
    {G} (generic : Generic_d M P R P G)
    {y : (ext M Z P R P G).Domain}
    (hy : Rp_value_d Z w A P R G y) :
    ∃ n C S b, M.mem n w ∧ n ≠ o ∧ Fp_stage_d Z w A n C S b ∧
      ∃ k : M.Domain → (ext M Z C S C (fun p => M.mem p C ∧ G p)).Domain,
      (∀ a, Gval_d M C S C (fun p => M.mem p C ∧ G p) a (k a)) ∧
      ∃ τ x, Qval_d M C S C (fun p => M.mem p C ∧ G p) τ x ∧
      Qval_d M P R P G τ y ∧ Fn0_d (k w) (k w) x := by
  obtain ⟨n,C,S,b,hn,stage,k,kg,τ,x,tx,ty,fn⟩ := hy
  by_cases ne : n ≠ o
  · exact ⟨n,C,S,b,hn,ne,stage,k,kg,τ,x,tx,ty,fn⟩
  have eq : n = o := Classical.not_not.mp ne
  subst n
  obtain ⟨C',S',b',stage'⟩ := product.stage_l Z hw hone heights
  obtain ⟨σ,ns,sy⟩ := stage.stage.name_extend_l Z hw ho hone heights product stage'.stage
    (fun a ao => (empty a ao).elim) generic (qval_name_l tx) ty
  let E := ext M Z P R P G
  let D := ext M Z C' S' C' (fun p => M.mem p C' ∧ G p)
  let O := product.order_l Z
  let OD := stage'.stage.order_l Z
  obtain_dep ⟨small,e,ei,ef,keep,base⟩ := stage'.stage.extension_l Z product hw hone heights generic
  have ZD : D.Models ZF := preserves_zf_l OD Z small
  have ZE : E.Models ZF := preserves_zf_l O Z generic
  obtain ⟨p,hp⟩ := small.inhabited
  obtain ⟨j,check,jf,ji⟩ := check_map_l OD Z small hp
  have jg a := (gval_check_map_l OD Z small hp j check a (j a)).mpr rfl
  have eg a := base a (j a) (jg a)
  obtain ⟨z,sz⟩ := name_value_l (R := S') (z := C') (U := fun p => M.mem p C' ∧ G p) ns
  have zy : e z = y := qval_unique_l (keep z σ sz) sy
  have fy : Fn0_d ((e ∘ j) w) ((e ∘ j) w) y :=
    Rp_value_d.function_l Z hw heights product generic (e ∘ j) eg
      ⟨o,C,S,b,ho,stage,k,kg,τ,x,tx,ty,fn⟩
  have reflect : Fn0_d (j w) (j w) z ↔ Fn0_d (e (j w)) (e (j w)) (e z) :=
    by transferₛ via e using [ZD.1]
  refine ⟨one,C',S',b',hone,?_,stage',j,jg,σ,z,sz,sy,reflect.mpr ?_⟩
  · intro oneo
    exact empty o (oneo ▸ suc.predecessor_mem)
  · exact zy.symm ▸ fy

#print axioms gh_rp_nonempty_stage
#print axioms gh_joint_chart_real_iff

variable (zC : M.Models ZFC)
local_alias "Z0" => ZFC.models_zf_l zC
local_alias "I0" => kp_pair_l (ZF.modelsKP Z0)

/-- Apply actual first-block absorption to one joint generic. The
image of the canonical symmetric real name is exactly the union
of the joint nonempty-prefix real sets. Every stage is physically
constructed by the pinned coherence theorem, with its original
common-name evaluations and ground checks. -/
theorem gh_joint_symmetric_reals {w A P R W Q T J U b κ o one r : M.Domain}
    (hw : M.IsOmega w) (ho : M.mem o w) (empty : ∀ x, ¬ M.mem x o)
    (hone : M.mem one w) (suc : M.SuccessorOf one o)
    (heights : M.IsSetFunctionFromTo I0 A w W) (row : Entry_d M o κ A)
    (card : M.IsUncountableCardinal I0 w κ) (size : M.CardinalLessOrEqual I0 Q κ)
    (O : Cond_order_d M Q T Q) (hb : M.mem b Q) (top : ∀ q, M.mem q Q → Entry_d M q b T)
    (product : Fp_product_d Z0 w A P R) (name : Rp_name_d Z0 w A P r)
    (joint : Prod_d Z0 Q T P R J U) (OJ : Cond_order_d M J U J)
    {F} (gen : Generic_d M J U J F) :
    ∃ G : M.Domain → Prop, Generic_d M P R P G ∧
      ∃ f : (ext M Z0 P R P G).Domain → (ext M Z0 J U J F).Domain,
      (∀ a b, (ext M Z0 P R P G).mem a b ↔ (ext M Z0 J U J F).mem (f a) (f b)) ∧
      Function.Injective f ∧ Function.Surjective f ∧
      (∀ a x, Gval_d M P R P G a x ↔ Gval_d M J U J F a (f x)) ∧
      ∃ X : (ext M Z0 P R P G).Domain, Qval_d M P R P G r X ∧
      ∃ c : ∀ n, M.mem n w → n ≠ o → GhSymmetricJointChart Z0 w A P R Q T J U n G F f,
        ∀ y, (ext M Z0 J U J F).mem y (f X) ↔
          ∃ (n : M.Domain) (hn : M.mem n w) (ne : n ≠ o), (c n hn ne).Real Z0 y := by
  obtain_dep ⟨G,g,f,mem,fi,fo,fg,coherence⟩ :=
    fp_first_coherent_l zC hw ho empty hone suc heights row card size O hb top product joint OJ gen
  have charts (n : M.Domain) (hn : M.mem n w) (ne : n ≠ o) :
      Nonempty (GhSymmetricJointChart Z0 w A P R Q T J U n G F f) := by
    obtain ⟨C,S,b',stage⟩ := product.stage_l Z0 hw hn heights
    obtain_dep ⟨D,V,joint',order',small,gen',e,mem',ei,eo,eg,eq⟩ := coherence n C S b' hn ne stage
    exact ⟨⟨C,S,b',D,V,stage,joint',order',small,gen',e,mem',ei,eo,eg,eq⟩⟩
  let c n hn ne := Classical.choice (charts n hn ne)
  obtain ⟨X,val,read⟩ := name.value_l Z0 hw heights product g
  refine ⟨G,g,f,mem,fi,fo,fg,X,val,c,fun y => ?_⟩
  obtain ⟨u,rfl⟩ := fo y
  change f u ∈ f X ↔ _
  rw [← mem u X,read u]
  constructor
  · intro hu
    obtain ⟨n,C,S,b',hn,ne,stage,k,kg,τ,z,tz,tu,real⟩ :=
      gh_rp_nonempty_stage Z0 hw ho empty hone suc heights product g hu
    obtain ⟨eC,eS,eb⟩ := stage.unique_l Z0 (c n hn ne).stage
    subst C
    subst S
    exact ⟨n,hn,ne,(gh_joint_chart_real_iff Z0 (c n hn ne) u).mpr ⟨k,kg,τ,z,tz,tu,real⟩⟩
  · rintro ⟨n,hn,ne,hr⟩
    have h := (gh_joint_chart_real_iff Z0 (c n hn ne) u).mp hr
    exact ⟨n,(c n hn ne).C,(c n hn ne).S,(c n hn ne).b,hn,(c n hn ne).stage,h⟩

#print axioms gh_joint_symmetric_reals

/-- Compose the actual joint-prefix name evaluation with the same
two-step (fresh-ground) extension. The ground function on the
fresh side ranges over the entire first generic extension. -/
private theorem gh_joint_chart_step_real {w A P R Q T J U n : M.Domain}
    {G F g : M.Domain → Prop}
    {f : (ext M Z P R P G).Domain → (ext M Z J U J F).Domain}
    (c : GhSymmetricJointChart Z w A P R Q T J U n G F f)
    (O : Cond_order_d M Q T Q) (hg : Generic_d M Q T Q g)
    (j : M.Domain → (ext M Z Q T Q g).Domain)
    {K : (ext M Z Q T Q g).Domain → Prop}
    (small : Generic_d (ext M Z Q T Q g) (j c.C) (j c.S) (j c.C)
      (fun p => (ext M Z Q T Q g).mem p (j c.C) ∧ K p))
    (stageOrder : Cond_order_d (ext M Z Q T Q g) (j c.C) (j c.S) (j c.C))
    (v : (ext M Z J U J F).Domain →
      (ext (ext M Z Q T Q g) (preserves_zf_l O Z hg) (j P) (j R) (j P) K).Domain)
    (e : (ext M Z c.D c.V c.D (fun p => M.mem p c.D ∧ F p)).Domain →
      (ext (ext M Z Q T Q g) (preserves_zf_l O Z hg) (j c.C) (j c.S) (j c.C)
        (fun p => (ext M Z Q T Q g).mem p (j c.C) ∧ K p)).Domain)
    (mem : ∀ a b, (ext M Z c.D c.V c.D (fun p => M.mem p c.D ∧ F p)).mem a b ↔
      (ext (ext M Z Q T Q g) (preserves_zf_l O Z hg) (j c.C) (j c.S) (j c.C)
        (fun p => (ext M Z Q T Q g).mem p (j c.C) ∧ K p)).mem (e a) (e b))
    (ei : Function.Injective e) (eo : Function.Surjective e)
    (ground : ∀ a x, Gval_d M c.D c.V c.D (fun p => M.mem p c.D ∧ F p) a x ↔
      Gval_d (ext M Z Q T Q g) (j c.C) (j c.S) (j c.C)
        (fun p => (ext M Z Q T Q g).mem p (j c.C) ∧ K p) (j a) (e x))
    (common : ∀ x y, (∃ τ, Qval_d M c.D c.V c.D (fun p => M.mem p c.D ∧ F p) τ x ∧
      Qval_d M J U J F τ y) ↔
      ∃ σ, Qval_d (ext M Z Q T Q g) (j c.C) (j c.S) (j c.C)
        (fun p => (ext M Z Q T Q g).mem p (j c.C) ∧ K p) σ (e x) ∧
      Qval_d (ext M Z Q T Q g) (j P) (j R) (j P) K σ (v y))
    (y : (ext M Z J U J F).Domain) :
    let E := ext M Z Q T Q g
    let L := fun p => E.mem p (j c.C) ∧ K p
    let Y := ext E (preserves_zf_l O Z hg) (j c.C) (j c.S) (j c.C) L
    c.Real Z y ↔
    ∃ l : E.Domain → Y.Domain, (∀ a, Gval_d E (j c.C) (j c.S) (j c.C) L a (l a)) ∧
      ∃ σ z, Qval_d E (j c.C) (j c.S) (j c.C) L σ z ∧
        Qval_d E (j P) (j R) (j P) K σ (v y) ∧ Fn0_d (l (j w)) (l (j w)) z := by
  dsimp only
  let D := ext M Z c.D c.V c.D (fun p => M.mem p c.D ∧ F p)
  let E := ext M Z Q T Q g
  let ZE := preserves_zf_l O Z hg
  let L := fun p => E.mem p (j c.C) ∧ K p
  let Y := ext E ZE (j c.C) (j c.S) (j c.C) L
  have ZD : D.Models ZF := preserves_zf_l c.order Z c.gen
  have ZY : Y.Models ZF := preserves_zf_l stageOrder ZE small
  have ef a b : Y.mem b (e a) ↔ ∃ x, D.mem x a ∧ e x = b := by
    constructor
    · intro h
      obtain ⟨x,rfl⟩ := eo b
      exact ⟨x,(mem x a).mpr h,rfl⟩
    · rintro ⟨x,h,rfl⟩
      exact (mem x a).mp h
  have real (a b : D.Domain) : Fn0_d a a b ↔ Fn0_d (e a) (e a) (e b) :=
    by transferₛ via e using [ZD.1]
  obtain ⟨p,hp⟩ := c.gen.inhabited
  obtain ⟨k,kc,_,_⟩ := check_map_l c.order Z c.gen hp
  have kg a := (gval_check_map_l c.order Z c.gen hp k kc a (k a)).mpr rfl
  obtain ⟨q,hq⟩ := small.inhabited
  obtain ⟨l,lc,_,_⟩ := check_map_l stageOrder ZE small hq
  have lg a := (gval_check_map_l stageOrder ZE small hq l lc a (l a)).mpr rfl
  constructor
  · rintro ⟨k',kg',τ,x,tx,ty,fn⟩
    have eq : e (k' w) = l (j w) := ((ground w (k' w)).mp (kg' w)).unique_l stageOrder ZE small (lg (j w))
    obtain ⟨σ,sz,sy⟩ := (common x y).mp ⟨τ,tx,ty⟩
    exact ⟨l,lg,σ,e x,sz,sy,eq ▸ (real _ _).mp fn⟩
  · rintro ⟨l',lg',σ,z,sz,sy,fn⟩
    obtain ⟨x,rfl⟩ := eo z
    have eq : e (k w) = l' (j w) := ((ground w (k w)).mp (kg w)).unique_l stageOrder ZE small (lg' (j w))
    obtain ⟨τ,tx,ty⟩ := (common x y).mpr ⟨σ,sz,sy⟩
    exact ⟨k,kg,τ,x,tx,ty,(real _ _).mpr (eq.symm ▸ fn)⟩

#print axioms gh_joint_chart_step_real

/-- Actual small forcing can be absorbed into a fresh first
collapse block without changing the symmetric-real set. This
compares the literal canonical real names in the original collapse
and the collapse over the actual small-forcing extension. -/
theorem gh_fresh_absorbed_symmetric_reals {w A P R W Q T J U b κ o one r : M.Domain}
    (hw : M.IsOmega w) (ho : M.mem o w) (empty : ∀ x, ¬ M.mem x o)
    (hone : M.mem one w) (suc : M.SuccessorOf one o)
    (heights : M.IsSetFunctionFromTo I0 A w W) (row : Entry_d M o κ A)
    (card : M.IsUncountableCardinal I0 w κ) (size : M.CardinalLessOrEqual I0 Q κ)
    (O : Cond_order_d M Q T Q) (hb : M.mem b Q) (top : ∀ q, M.mem q Q → Entry_d M q b T)
    (product : Fp_product_d Z0 w A P R) (name : Rp_name_d Z0 w A P r)
    (joint : Prod_d Z0 Q T P R J U) (OJ : Cond_order_d M J U J)
    {g} (hg : Generic_d M Q T Q g) (gb : g b)
    (j : M.Domain → (ext M Z0 Q T Q g).Domain)
    (ji : Function.Injective j) (jf : ∀ a y, (ext M Z0 Q T Q g).mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
    (checks : ∀ a t, Check_d M b a t → Qval_d M Q T Q g t (j a))
    {K} (k : Generic_d (ext M Z0 Q T Q g) (j P) (j R) (j P) K) :
    let E := ext M Z0 Q T Q g
    let ZE := preserves_zf_l O Z0 hg
    let Y := ext E ZE (j P) (j R) (j P) K
    ∃ G : M.Domain → Prop, Generic_d M P R P G ∧
      ∃ f : (ext M Z0 P R P G).Domain → Y.Domain,
      (∀ a b, (ext M Z0 P R P G).mem a b ↔ Y.mem (f a) (f b)) ∧
      Function.Injective f ∧ Function.Surjective f ∧
      (∀ a x, Gval_d M P R P G a x ↔ Gval_d E (j P) (j R) (j P) K (j a) (f x)) ∧
      ∃ r' X Y₀, Rp_name_d ZE (j w) (j A) (j P) r' ∧ Qval_d M P R P G r X ∧
        Qval_d E (j P) (j R) (j P) K r' Y₀ ∧ f X = Y₀ := by
  dsimp only
  let E := ext M Z0 Q T Q g
  let ZE := preserves_zf_l O Z0 hg
  let Y := ext E ZE (j P) (j R) (j P) K
  let F := Prod_generic_d Z0 J j K
  have omega : E.IsOmega (j w) := image_omega_kp_l j ji jf Z0 (ZF.modelsKP ZE) hw
  have heights' : E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZE)) (j A) (j w) (j W) :=
    image_function_l j ji jf heights
  have p' := product.ground_image_l Z0 ZE j ji jf hw omega heights
  have empty' : ∀ a, ¬ E.mem a (j o) := by
    intro a ha
    obtain ⟨x,hx,_⟩ := (jf o a).mp ha
    exact empty x hx
  have suc' : E.SuccessorOf (j one) (j o) := image_successor_l (hEN := ZE.1) j ji jf Z0.1 suc
  have ZY : Y.Models ZF := preserves_zf_l (p'.order_l ZE) ZE k
  obtain_dep ⟨gen,v,vm,vi,vo,vg,step⟩ := joint.step_prefix_l Z0 hw heights O top product OJ hg gb j ji jf checks k
  obtain ⟨G,gG,f,fm,fi,fo,fg,X,val,charts,chartUnion⟩ :=
    gh_joint_symmetric_reals zC hw ho empty hone suc heights row card size O hb top product name joint OJ gen
  obtain ⟨r',name'⟩ := rp_name_exists_l ZE omega heights' p'
  obtain ⟨Y₀,vy,read⟩ := name'.value_l ZE omega heights' p' k
  have stageFresh (n : M.Domain) (hn : M.mem n w) (ne : n ≠ o) :
      Fp_stage_d ZE (j w) (j A) (j n) (j (charts n hn ne).C) (j (charts n hn ne).S) (j (charts n hn ne).b) :=
    (charts n hn ne).stage.ground_image_l Z0 ZE j ji jf hw omega heights hn
  have chartMatch (n : M.Domain) (hn : M.mem n w) (ne : n ≠ o)
      (x : (ext M Z0 J U J F).Domain) :
      let c := charts n hn ne
      let L := fun p => E.mem p (j c.C) ∧ K p
      let Y₁ := ext E ZE (j c.C) (j c.S) (j c.C) L
      c.Real Z0 x ↔
        ∃ l : E.Domain → Y₁.Domain, (∀ a, Gval_d E (j c.C) (j c.S) (j c.C) L a (l a)) ∧
          ∃ σ z, Qval_d E (j c.C) (j c.S) (j c.C) L σ z ∧
            Qval_d E (j P) (j R) (j P) K σ (v x) ∧ Fn0_d (l (j w)) (l (j w)) z := by
    let c := charts n hn ne
    obtain_dep ⟨e,em,ei,eo,eg,common⟩ := step n c.C c.S c.D c.V hn c.stage.stage c.joint c.order
    let sf := stageFresh n hn ne
    have sg := (sf.stage.extension_l ZE p' omega ((image_member_l j ji jf).mpr hn) heights' k).1
    exact gh_joint_chart_step_real Z0 c O hg j sg (sf.stage.order_l ZE) v e em ei eo eg common x
  have symm (x : (ext M Z0 J U J F).Domain) : (ext M Z0 J U J F).mem x (f X) ↔
      Y.mem (v x) Y₀ := by
    change _ ↔ v x ∈ Y₀
    rw [chartUnion x,read (v x)]
    constructor
    · rintro ⟨n,hn,ne,real⟩
      let c := charts n hn ne
      exact ⟨j n,j c.C,j c.S,j c.b,(image_member_l j ji jf).mpr hn,stageFresh n hn ne,
        (chartMatch n hn ne x).mp real⟩
    · intro real
      obtain ⟨m,C,S,t,hm,mne,stage,l,lg,σ,z,vz,vx,fn⟩ :=
        gh_rp_nonempty_stage ZE omega ((image_member_l j ji jf).mpr ho) empty'
          ((image_member_l j ji jf).mpr hone) suc' heights' p' k real
      obtain ⟨n,hn,rfl⟩ := (jf w m).mp hm
      have ne : n ≠ o := fun eq => mne (congrArg j eq)
      let c := charts n hn ne
      obtain ⟨ec,es,_⟩ := stage.unique_l ZE (stageFresh n hn ne)
      subst C
      subst S
      exact ⟨n,hn,ne,(chartMatch n hn ne x).mpr ⟨l,lg,σ,z,vz,vx,fn⟩⟩
  have eq : v (f X) = Y₀ := by
    apply ZY.1.eq_of_same_members
    intro y
    obtain ⟨x,rfl⟩ := vo y
    exact (vm x (f X)).symm.trans (symm x)
  exact ⟨G,gG,v ∘ f,(fun a b => (fm a b).trans (vm (f a) (f b))),vi.comp fi,vo.comp fo,
    (fun a x => (fg a x).trans (vg a (f x))),r',X,Y₀,name',val,vy,eq⟩

#print axioms gh_fresh_absorbed_symmetric_reals

end UltimateL.Intro.RankMarker
