import YesMetaZFC.Model.SetTheory.TransitiveImage
import UltimateL_NativeFull
import YesMetaZFC.SetTheory.Stationary.FullExtensionData
namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.CollapseTrace UltimateL.Factor
universe u v w z
variable {M : Structure.{u}} {N : Structure.{v}} {E : Structure.{w}} {W : Structure.{z}}

variable {j : M.Domain → N.Domain} (e : Pe_d (M := M) (N := N) j)
  (m : M.Models KP) (n : N.Models KP) (w : W.Models ZF)
  {l : M.Domain → W.Domain} (il : Function.Injective l)
  (fl : ∀ x y, W.mem y (l x) ↔ ∃ t, M.mem t x ∧ l t = y)
  {ι : N.Domain → W.Domain} (ii : Function.Injective ι)
  (fi : ∀ x y, W.mem y (ι x) ↔ ∃ t, N.mem t x ∧ ι t = y)
  {σ : W.Domain} (graph : ∀ x y, Rd_entry_d (l x) y σ ↔ y = ι (j x))

include n w ii fi in
theorem lift_order_type {t ξ : N.Domain} (typ : Fo_type_d (M := N) t ξ) :
    Fo_type_d (M := W) (ι t) (ι ξ) := by
  obtain ⟨ord,f,iso⟩ := typ
  refine ⟨(KP.kp_ord_image_l n (ZF.modelsKP w) ι ii fi).mp ord,ι f,
    ⟨(fe_fn_image_l n.1 w.1 ι ii fi _ _ _).mp iso.function,?_,?_⟩,?_⟩
  · intro y hy
    obtain ⟨b,hb,rfl⟩ := (fi ξ y).mp hy
    obtain ⟨a,ab⟩ := iso.onto b hb
    exact ⟨ι a,(image_entry_iff_l ι ii fi (KP.exists_pair n) w.1 _ _ _).mp ab⟩
  · intro x y u v xu yv
    obtain ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l n w.1 ι ii fi xu
    obtain ⟨c,d,cd,rfl,rfl⟩ := image_entry_pull_l n w.1 ι ii fi yv
    exact (image_member_l ι ii fi).trans ((iso.member _ _ _ _ ab cd).trans
      (image_member_l ι ii fi).symm)
  · intro x y u xu yu
    obtain ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l n w.1 ι ii fi xu
    obtain ⟨c,d,cd,rfl,eq⟩ := image_entry_pull_l n w.1 ι ii fi yu
    obtain rfl := ii eq
    exact congrArg ι (iso.injective _ _ _ ab cd)

include w in
theorem inverse_graph {T B σ : W.Domain}
    (tot : ∀ x, W.mem x T → ∃ y, W.mem y B ∧ Rd_entry_d y x σ)
    (uniq : ∀ x y z, W.mem y B → W.mem z B → Rd_entry_d y x σ → Rd_entry_d z x σ → y = z) :
    ∃ f, Fn0_d T B f ∧ ∀ x y, Rd_entry_d x y f ↔ W.mem x T ∧ W.mem y B ∧ Rd_entry_d y x σ := by
  let I := kp_pair_l (ZF.modelsKP w)
  obtainₛ f, fn, read := ⟪x ∈ T ↦ y ∈ B | y ∈ B ∧ Rd_entry_d(y,x,σ)⟫ using I
  case unique => exact fun x _ y z hy hz => uniq x y z hy.1 hz.1 hy.2 hz.2
  exact ⟨f,fn0_of_function_l (ZF.modelsKP w) fn,read⟩

include e m n w il fl ii fi graph in
theorem graph_order_type {β : M.Domain} {t : N.Domain} (ord : M.IsOrdinal β)
    (seed : AtSeed M N j β t) : Fo_type_d (M := W) (ι t) (l β) := by
  have seed' (x) : W.mem x (ι t) ↔ ∃ y, M.mem y β ∧ ι (j y) = x := by
    rw [fi]
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨y,hy,rfl⟩ := (seed u).mp hu
      exact ⟨y,hy,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨j y,(seed _).mpr ⟨y,hy,rfl⟩,rfl⟩
  have tot : ∀ x, W.mem x (ι t) → ∃ y, W.mem y (l β) ∧ Rd_entry_d y x σ := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := (seed' x).mp hx
    exact ⟨l a,(fl β _).mpr ⟨a,ha,rfl⟩,(graph a _).mpr rfl⟩
  have uniq : ∀ x y z, W.mem y (l β) → W.mem z (l β) → Rd_entry_d y x σ → Rd_entry_d z x σ → y = z := by
    intro x y z hy hz yx zx
    obtain ⟨a,_,rfl⟩ := (fl β y).mp hy
    obtain ⟨b,_,rfl⟩ := (fl β z).mp hz
    exact congrArg l (e.injective_l m.1 n.1 (ii (((graph a _).mp yx).symm.trans ((graph b _).mp zx))))
  obtain ⟨f,fn,read⟩ := inverse_graph w tot uniq
  refine ⟨(KP.kp_ord_image_l m (ZF.modelsKP w) l il fl).mp ord, f, ⟨fn,?_,?_⟩,?_⟩
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := (fl β y).mp hy
    exact ⟨_,(read _ _).mpr ⟨(seed' _).mpr ⟨a,ha,rfl⟩,hy,(graph a _).mpr rfl⟩⟩
  · intro x y u v xu yv
    obtain ⟨_,hu,ux⟩ := (read _ _).mp xu
    obtain ⟨_,hv,vy⟩ := (read _ _).mp yv
    obtain ⟨a,_,rfl⟩ := (fl β u).mp hu
    obtain ⟨b,_,rfl⟩ := (fl β v).mp hv
    obtain rfl := (graph _ _).mp ux
    obtain rfl := (graph _ _).mp vy
    exact (image_member_l ι ii fi).trans
      ((mem_iff e _ _).symm.trans (image_member_l l il fl).symm)
  · intro x y u xu yu
    obtain ⟨_,hu,ux⟩ := (read _ _).mp xu
    obtain ⟨_,_,uy⟩ := (read _ _).mp yu
    obtain ⟨a,_,rfl⟩ := (fl β u).mp hu
    exact ((graph a _).mp ux).trans ((graph a _).mp uy).symm

section Full
variable
    (C : M.Models ZFC) {ω δ V P R : M.Domain} (hω : M.IsOmega ω) (lim : M.IsLimitOrdinal δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ V)
    (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P R P (Induced M N j P))
include hω lim rank carrier w graph il fl ii fi

/-- Full tower: every ordinal below the original cut is a factor value.
This is the step that fails at the countable tower's smaller cut. -/
theorem graph_ordinal_range (height : l δ = ι (j δ))
    {ξ : N.Domain} (hξ : N.mem ξ (j δ)) :
    ∃ q, factor e n (ZFC.models_zf_l C) order g q = ξ := by
  let Z := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP Z)
  let U := ft_structure_l Z order g
  let k := factor e n Z order g
  obtain ⟨β,hβ,eq⟩ := (fl δ _).mp (height.symm ▸ (image_member_l ι ii fi).mpr hξ)
  obtain ⟨A, power⟩ := ZF.exists_powerSet Z β
  have gen := ft_power_generic_l C hω lim rank carrier order g (ZF.v_ordinal_mem_l I Z rank hβ) power
  obtain ⟨t, ht⟩ := seed e n Z order g gen (ft_power_union_l power)
  obtain ⟨a, ha⟩ := constant e n Z order g β
  have ek : Pe_d (M := U) (N := N) k := elementary e n C hω rank (Ft_carrier_d.refines_l I carrier) order g
  have uz := ZFC.models_zf_l (ft_models_zfc_l C hω rank (Ft_carrier_d.refines_l I carrier) order g)
  have typ := graph_order_type e (ZF.modelsKP Z) n w il fl ii fi graph (lim.1.mem hβ) ht
  change k a = j β at ha
  have ord : N.IsOrdinal (k a) := ha.symm ▸ (ordinal_iff e β).mp (lim.1.mem hβ)
  have sub : N.MemberSubset (k t) (k a) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (ht x).mp hx
    exact ha.symm ▸ (mem_iff e y β).mp hy
  obtain ⟨q,hq⟩ := fo_type_exists_l uz ((ordinal_iff ek a).mpr ord) ((sub_iff ek t a).mpr sub)
  let ρ : Env U 2 := ⟨Fin.cases t (fun _ => q), fun _ => t⟩
  have kq : Fo_type_d (M := N) (k t) (k q) :=
    (fo_type_sat_l n.1 (image_env_l k ρ) .newest (.bound 1)).mp
      ((ek _ (by simp -implicitDefEqProofs) ρ).mp
        ((fo_type_sat_l uz.1 ρ .newest (.bound 1)).mpr hq))
  exact ⟨q,ii (((lift_order_type n w ii fi kq).unique_l w typ).trans eq)⟩

/-- Surjectivity at a single covered element. No enumeration, graph
admissibility or order-type equation occurs among the inputs. -/
theorem graph_full_at (height : l δ = ι (j δ))
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ)
    {x : N.Domain} (cover : ∃ Y, N.mem x (j Y) ∧ Small n (j δ) (j Y)) :
    ∃ q, factor e n (ZFC.models_zf_l C) order g q = x := by
  let Z := ZFC.models_zf_l C
  let refs := Ft_carrier_d.refines_l (kp_pair_l (ZF.modelsKP Z)) carrier
  obtain ⟨Y, hx, size⟩ := cover
  obtain ⟨η, f, hη, fn, onto⟩ := enumerate e Z n card size
  obtain ⟨ξ, hξ, edge⟩ := onto x hx
  have lt := ((ordinal_iff e δ).mp lim.1).transitive _ ((mem_iff e _ _).mp hη) _ hξ
  exact apply_range (elementary e n C hω rank refs order g)
    (ft_extensional_l C hω rank refs order g) n.1 fn edge (constant e n Z order g f)
    (graph_ordinal_range e n w il fl ii fi graph C hω lim rank carrier order g height lt)

/-- Full tower, Claim 2.17.2. The carrier of the restricted ultrapower
is the predecessor set of the appropriate constant in the raw ultrapower.
The matching ambient heights and the small cover are hypotheses; no
external well-foundedness of the target is assumed. -/
theorem graph_full_iso (height : l δ = ι (j δ))
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ)
    {X : M.Domain} {p : (ft_structure_l (ZFC.models_zf_l C) order g).Domain}
    (im : Ft_image_d (ZFC.models_zf_l C) order g X p)
    (cover : ∀ x, N.mem x (j X) → ∃ Y, N.mem x (j Y) ∧ Small n (j δ) (j Y)) :
    IsoBelow (ft_structure_l (ZFC.models_zf_l C) order g) N p (j X)
      (factor e n (ZFC.models_zf_l C) order g) := by
  let refs := Ft_carrier_d.refines_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) carrier
  exact iso_of_range (elementary e n C hω rank refs order g)
    (ft_extensional_l C hω rank refs order g) n.1 (factor_image e n _ order g im)
    (fun x hx => graph_full_at e n w il fl ii fi graph C hω lim rank carrier order g height card (cover x hx))

end Full
end UltimateL.Seed
