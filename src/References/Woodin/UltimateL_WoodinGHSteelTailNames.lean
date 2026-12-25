import UltimateL_WoodinGHSteelTailPrefix
import UltimateL_WoodinGHSteelJointRealUnion

/-! Coherence at every literal finite prefix of the first-coordinate
factorization. Common prefix names continue to name the same full
extension value after the factor map. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l

def GhPrefixReal {w A S P U : M.Domain} {G : M.Domain → Prop}
    (y : (ext M Z P U P G).Domain) : Prop :=
  let H := fun p => M.mem p A ∧ G p
  let X := ext M Z A S A H
  ∃ k : M.Domain → X.Domain, (∀ a, Gval_d M A S A H a (k a)) ∧
    ∃ σ x, Qval_d M A S A H σ x ∧ Qval_d M P U P G σ y ∧ Fn0_d (k w) (k w) x

/- This name-commutation argument uses the two actual push maps,
not absolute reals between the complete collapse extensions. -/
set_option maxHeartbeats 11000000 in
theorem gh_steel_tail_prefix_names
    {w o η η' P U D V C S J R F n m W W' A T b A' T' b' E L : M.Domain}
    (hw : M.IsOmega w) (empty : ∀ x, ¬ M.mem x o)
    (nw : M.mem n w) (mw : M.mem m w) (suc : M.SuccessorOf m n)
    (oldHeight : M.IsSetFunctionFromTo I η w W) (tailHeight : M.IsSetFunctionFromTo I η' w W')
    (prod : Fp_product_d Z w η P U) (tail : Fp_product_d Z w η' D V)
    (OC : Cond_order_d M C S C) (OJ : Cond_order_d M J R J)
    (OE : Cond_order_d M E L E)
    (hc : M.mem o C) (ctop : ∀ p, M.mem p C → Entry_d M p o S)
    (joint : Prod_d Z C S D V J R) (short : Prod_d Z C S A' T' E L)
    (pfx : Fp_stage_d Z w η m A T b) (sfx : Fp_stage_d Z w η' n A' T' b')
    (DM : Dmap_d J R J P U P F)
    (surj : ∀ t, M.mem t P → t ≠ o → ∃ a, Entry_d M a t F)
    (compat : ∀ a t p q n m, Entry_d M a t F → KPair_d M a p q →
      M.mem n w → M.SuccessorOf m n →
      (Fp_at_d I w η' n q ↔ Fp_at_d I w η m t))
    {G} (gen : Generic_d M P U P G)
    (jgen : Generic_d M J R J (Pull_generic_d M F G))
    (f : (ext M Z J R J (Pull_generic_d M F G)).Domain → (ext M Z P U P G).Domain)
    (fval : ∀ a s t, Qval_d M J R J (Pull_generic_d M F G) s a → Nmap_d M F s t →
      Qval_d M P U P G t (f a)) (fi : Function.Injective f)
    (y : (ext M Z J R J (Pull_generic_d M F G)).Domain) :
    GhPrefixReal (w:=w) (A:=E) (S:=L) Z y ↔ GhPrefixReal (w:=w) (A:=A) (S:=T) Z (f y) := by
  let FG := Pull_generic_d M F G
  let H := fun p => M.mem p A ∧ G p
  let K := fun p => M.mem p E ∧ FG p
  let X := ext M Z E L E K
  let Y := ext M Z A T A H
  let OY := pfx.stage.order_l Z
  let OY' := prod.order_l Z
  obtain ⟨D₀,DM₀,restr⟩ := gh_steel_tail_prefix_map Z hw empty nw mw suc oldHeight tailHeight
    prod tail joint short pfx sfx DM surj compat
  obtain_dep ⟨xg,ix,ixInj,ixFull,ixValue⟩ :=
    Prod_d.prefix_extension_l Z joint short sfx.stage tail hw nw tailHeight OC OJ OE hc ctop jgen
  obtain_dep ⟨yg,iy,iyInj,iyFull,iyValue,iyGround⟩ :=
    pfx.stage.extension_l Z prod hw mw oldHeight gen
  have eq : Pull_generic_d M D₀ H = K := funext fun a => propext
    ⟨fun ⟨t,ae,ht⟩ => let h := (restr a t).mp ae; ⟨h.1,t,h.2,ht.2⟩,
     fun ⟨aE,t,ae,tG⟩ => let h := (restr a t).mpr ⟨aE,ae⟩; ⟨t,h,(DM₀.domain a t h).2.1,tG⟩⟩
  obtain ⟨p,hp⟩ := yg.inhabited
  have iso := (DM₀.regular_l OY).dense_ground_values_l Z OE OY DM₀.functional yg hp
    (fun t pr => DM₀.dense t pr.1 pr.2.1)
  rw [eq] at iso
  obtain ⟨e,eVal,eMem,eInj,eOnto,eg⟩ := iso
  have comm (a : X.Domain) : iy (e a) = f (ix a) := by
    obtain ⟨s,ns,xv⟩ := value_name_l a
    obtain ⟨t,st⟩ := nmap_exists_l M Z F s
    have st' := (nmap_restriction_l Z restr ns).mp st
    exact qval_unique_l (iyValue (e a) t (eVal a s t xv st')) (fval (ix a) s t (ixValue a s xv) st)
  have gx := preserves_zf_l OE Z xg
  have gy := preserves_zf_l OY Z yg
  have ef a p : Y.mem p (e a) ↔ ∃ x, X.mem x a ∧ e x = p := by
    constructor
    · intro h
      obtain ⟨x,rfl⟩ := eOnto p
      exact ⟨x,(eMem x a).mpr h,rfl⟩
    · rintro ⟨x,h,rfl⟩
      exact (eMem x a).mp h
  have real (a z : X.Domain) : Fn0_d a a z ↔ Fn0_d (e a) (e a) (e z) :=
    by transferₛ via e using [gx.1, gy.1]
  change (∃ k : M.Domain → X.Domain, (∀ a, Gval_d M E L E K a (k a)) ∧
      ∃ σ x, Qval_d M E L E K σ x ∧ Qval_d M J R J FG σ y ∧ Fn0_d (k w) (k w) x) ↔
    (∃ k : M.Domain → Y.Domain, (∀ a, Gval_d M A T A H a (k a)) ∧
      ∃ σ x, Qval_d M A T A H σ x ∧ Qval_d M P U P G σ (f y) ∧ Fn0_d (k w) (k w) x)
  constructor
  · rintro ⟨k,kg,s,x,sx,sy,fx⟩
    obtain ⟨t,st⟩ := nmap_exists_l M Z F s
    have st' := (nmap_restriction_l Z restr (qval_name_l sx)).mp st
    exact ⟨e ∘ k,(fun a => (eg a (k a)).mp (kg a)),t,e x,eVal x s t sx st',
      fval y s t sy st,(real _ _).mp fx⟩
  · rintro ⟨k,kg,t,z,tz,ty,fz⟩
    obtain ⟨x,rfl⟩ := eOnto z
    obtain ⟨b,hb⟩ := xg.inhabited
    obtain ⟨j,jc,_,_⟩ := check_map_l OE Z xg hb
    have jg a := (gval_check_map_l OE Z xg hb j jc a (j a)).mpr rfl
    have same : e (j w) = k w := ((eg w (j w)).mp (jg w)).unique_l OY Z yg (kg w)
    obtain ⟨s,_,sx⟩ := value_name_l x
    have fxy : f (ix x) = f y := (comm x).symm.trans (qval_unique_l (iyValue (e x) t tz) ty)
    have xy : ix x = y := fi fxy
    exact ⟨j,jg,s,x,sx,xy ▸ ixValue x s sx,(real _ _).mpr (same.symm ▸ fz)⟩

#print axioms gh_steel_tail_prefix_names
end UltimateL.Intro.RankMarker
