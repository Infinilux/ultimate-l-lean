import UltimateL_CaptureRanks
import UltimateL_PrelimCollapse

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {n m k : Nat} {A X Y U x y z ω κ W R G B T D : M.Domain}

open YesMetaZFC.SetTheory.LargeCardinal
universe v
variable {N : Structure.{v}} {C : M.Models ZFC} {CN : N.Models ZFC}
    {δ b θ E F V S : M.Domain} {j : M.Domain → N.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "ZN" => ZFC.models_zf_l CN
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))

variable {s W' π σ : N.Domain} {c : M.Domain → N.Domain}

namespace CutCopy

variable (d : CutCopy M N T j s W' π σ c)
include d

theorem restriction (ZN' : N.Models ZF) (h : Seed C CN δ T j s) (vt : M.mem V T) :
    ∃ f, N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZN')) f (c V) (j V) ∧
      ∀ x y, Rd_entry_d x y f ↔ N.mem x (c V) ∧ Rd_entry_d x y σ := by
  let I' := kp_pair_l (ZF.modelsKP ZN')
  obtain ⟨f,hr⟩ := ZF.exists_restriction ZN' I' σ (c V)
  have el : Elementary M N j := h.el
  have total (x : N.Domain) (hx : N.mem x (c V)) :
      ∃ y, N.mem y (j V) ∧ Rd_entry_d x y f := by
    obtain ⟨a,av,rfl⟩ := (d.at_mem vt _).mp hx
    exact ⟨j a,(el.mem _ _).mpr av,(hr.2 _ _).mpr ⟨hx,
      (d.collapse.converse _ _).mpr (d.graph _ (d.source _ vt _ av))⟩⟩
  refine ⟨f,⟨⟨hr.1,?_⟩,?_,total⟩,hr.2⟩
  · intro x y z xy xz
    exact d.collapse.inverse_eq ((hr.2 _ _).mp xy).2 ((hr.2 _ _).mp xz).2
  · intro x
    exact ⟨fun hx => (total _ hx).elim fun y hy => ⟨y,hy.2⟩,
      fun ⟨_,h⟩ => ((hr.2 _ _).mp h).1⟩

variable (Z' : M.Models ZF) (ZN' : N.Models ZF)
local notation "I₁" => kp_pair_l (ZF.modelsKP Z')
local notation "J₁" => kp_pair_l (ZF.modelsKP ZN')

theorem function (xt : M.mem x T) (yt : M.mem y T) (ft : M.mem F T) :
    N.IsSetFunctionFromTo J₁ (c F) (c x) (c y) ↔ M.IsSetFunctionFromTo I₁ F x y := by
  let nt : Nonempty {x // M.mem x T} := ⟨⟨x,xt⟩⟩
  let nw : Nonempty {x // N.mem x W'} := ⟨⟨c x,d.inside xt⟩⟩
  let a : (rt_model_l T nt).Domain := ⟨x,xt⟩
  let b : (rt_model_l T nt).Domain := ⟨y,yt⟩
  let f : (rt_model_l T nt).Domain := ⟨F,ft⟩
  let ρ : Env (rt_model_l T nt) 3 := ⟨push f (push a (fun _ => b)),fun _ => a⟩
  let τ := image_env_l (M := rt_model_l T nt) (N := rt_model_l W' nw) d.map ρ
  exact ((rt_function_from_formula_l d.source nt Z'.1 (KP.exists_pair (ZF.modelsKP Z')) ρ
      .newest (.bound 1) (.bound 2)).symm.trans
    ((d.elementary nt nw _ (by simp -implicitDefEqProofs) ρ).trans
      (rt_function_from_formula_l d.collapse.transitive nw ZN'.1
        (KP.exists_pair (ZF.modelsKP ZN')) τ .newest (.bound 1) (.bound 2)))).symm

theorem injection (xt : M.mem x T) (yt : M.mem y T) (ft : M.mem F T) :
    N.IsSetInjectionFromTo J₁ (c F) (c x) (c y) ↔ M.IsSetInjectionFromTo I₁ F x y := by
  let nt : Nonempty {x // M.mem x T} := ⟨⟨x,xt⟩⟩
  let nw : Nonempty {x // N.mem x W'} := ⟨⟨c x,d.inside xt⟩⟩
  let a : (rt_model_l T nt).Domain := ⟨x,xt⟩
  let b : (rt_model_l T nt).Domain := ⟨y,yt⟩
  let f : (rt_model_l T nt).Domain := ⟨F,ft⟩
  let ρ : Env (rt_model_l T nt) 3 := ⟨push f (push a (fun _ => b)),fun _ => a⟩
  let τ := image_env_l (M := rt_model_l T nt) (N := rt_model_l W' nw) d.map ρ
  exact ((rt_injection_formula_l d.source nt Z'.1 (KP.exists_pair (ZF.modelsKP Z')) ρ
      .newest (.bound 1) (.bound 2)).symm.trans
    ((d.elementary nt nw _ (by simp -implicitDefEqProofs) ρ).trans
      (rt_injection_formula_l d.collapse.transitive nw ZN'.1
        (KP.exists_pair (ZF.modelsKP ZN')) τ .newest (.bound 1) (.bound 2)))).symm

theorem product (xt : M.mem x T) (yt : M.mem y T) (pt : M.mem F T)
    (prod : M.IsCartesianProduct I₁ F x y) : N.IsCartesianProduct J₁ (c F) (c x) (c y) := by
  intro p
  constructor
  · intro hp
    obtain ⟨a,af,rfl⟩ := (d.at_mem pt _).mp hp
    obtain ⟨u,ux,v,vy,pa⟩ := (prod _).mp af
    exact ⟨c u,(d.at_mem xt _).mpr ⟨u,ux,rfl⟩,c v,(d.at_mem yt _).mpr ⟨v,vy,rfl⟩,
      d.kpair (d.source _ pt _ af) pa⟩
  · rintro ⟨u,ux,v,vy,q⟩
    obtain ⟨a,ax,rfl⟩ := (d.at_mem xt _).mp ux
    obtain ⟨b,by',rfl⟩ := (d.at_mem yt _).mp vy
    obtain ⟨t,ht⟩ := (I₁).total a b
    have tf := (prod _).mpr ⟨a,ax,b,by',ht⟩
    exact (d.at_mem pt _).mpr ⟨t,tf,(J₁).unique (d.kpair (d.source _ pt _ tf) ht) q⟩

variable (top : V_d (kp_pair_l (ZF.modelsKP Z')) θ T) (lim : M.IsLimitOrdinal θ)
include top

include ZN' in
theorem power (xt : M.mem x T) (pt : M.mem y T) (pow : M.IsPowerSetOf y x) :
    N.IsPowerSetOf (c y) (c x) := by
  intro q
  constructor
  · intro qy
    obtain ⟨a,ay,rfl⟩ := (d.at_mem pt _).mp qy
    exact (d.sub (d.source _ pt _ ay) xt).mpr ((pow _).mp ay)
  · intro sub
    obtain ⟨a,at',rfl⟩ := d.subset_copy Z' ZN' top xt sub
    exact (d.mem at' pt).mpr ((pow _).mpr ((d.sub at' xt).mp sub))

include lim

/-- Every graph over the copied sets is itself a copy. In particular,
this applies to arbitrary target club functions, not just j-images. -/
theorem function_copy (xt : M.mem x T) (yt : M.mem y T) {g : N.Domain}
    (fn : N.IsSetFunctionFromTo J₁ g (c x) (c y)) :
    ∃ f, M.mem f T ∧ c f = g := by
  obtain ⟨P,hp⟩ := ZF.exists_cartesianProduct Z' I₁ x y
  have pt := ZF.v_product_mem_l I₁ Z' top lim xt yt hp
  have p := d.product Z' ZN' xt yt pt hp
  apply d.subset_copy Z' ZN' top pt
  intro u ug
  obtain ⟨a,b,h⟩ := fn.1.1 _ ug
  have e : N.PairMember J₁ a b g := ⟨u,h,ug⟩
  exact (p _).mpr ⟨a,fn.input_mem_of_pairMember e,b,fn.output_mem_of_pairMember e,h⟩

theorem compare (xt : M.mem x T) (yt : M.mem y T) :
    N.CardinalLessOrEqual J₁ (c x) (c y) ↔ M.CardinalLessOrEqual I₁ x y := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨f,ft,rfl⟩ := d.function_copy Z' ZN' top lim xt yt hg.1
    exact ⟨f,(d.injection Z' ZN' xt yt ft).mp hg⟩
  · rintro ⟨f,hf⟩
    have ft := graph_in_rank Z' top lim xt yt hf.1
    exact ⟨c f,(d.injection Z' ZN' xt yt ft).mpr hf⟩

end CutCopy
end UltimateL.CaptureModel
