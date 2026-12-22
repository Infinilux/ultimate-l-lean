import UltimateL_CountableSealing
import YesMetaZFC.SetTheory.Stationary.FullWoodin
import YesMetaZFC.SetTheory.CumulativeOmega

/-!
# Poveda §3.4 for the full stationary tower

Only j(ω), j(R), j(Γ), and an ordered-pair code need to be collapsed.
The library's native Woodin-height collapse suffices: all parameters
are in j(Vδ), and its range is Vδ in the actual extension. The box is
evaluated in the untruncated tower model. Neither global well-foundedness
of the raw quotient nor an abstract collapse is postulated.

As in CountableSealing, the residual inputs are the FMW conversion, the
specific instance of Theorem 2.1 and Steel's reverse inclusion. These
results apply separately to every given generic and are not an internal
forcing assertion about names.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v

/-- ω, the set of reals and any collection of sets of reals belong
to every limit rank strictly above ω, inside an arbitrary ZF model. -/
theorem parameters_low {M : Structure.{u}} (Z : M.Models ZF)
    {w δ V R Γ : M.Domain} (lim : M.IsLimitOrdinal δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V)
    (above : M.mem w δ) (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (sub : ∀ A, M.mem A Γ → M.MemberSubset A R) :
    M.mem w V ∧ M.mem R V ∧ M.mem Γ V := by
  let I := kp_pair_l (ZF.modelsKP Z)
  have hw := ZF.v_ordinal_mem_l I Z rank above
  obtain ⟨P,hP⟩ := ZF.exists_cartesianProduct Z I w w
  have pv := ZF.v_product_mem_l I Z rank lim hw hw hP
  obtain ⟨Q,hQ⟩ := ZF.exists_powerSet Z P
  have qv := v_power_mem_l I rank lim pv hQ
  have rv : M.mem R V := by
    apply v_subset_mem_l I rank qv
    intro f hf
    have fn := fn0_of_function_l (ZF.modelsKP Z) ((real.2 f).mp hf)
    exact (hQ f).mpr (fun p hp => (hP p).mpr (fn.1 p hp))
  obtain ⟨S,hS⟩ := ZF.exists_powerSet Z R
  exact ⟨hw,rv,v_subset_mem_l I rank (v_power_mem_l I rank lim rv hS)
    (fun A hA => (hS A).mpr (sub A hA))⟩

section RankMap

variable {N : Structure.{u}} (ZN : N.Models ZF) {X : N.Domain}
    (tr : N.TransitiveSet X) (nx : Nonempty {x // N.mem x X})
local_alias "L" => rt_model_l (M := N) X nx
variable (ZL : L.Models ZF) {E : Structure.{v}} (ZE : E.Models ZF)
    (i : FullMap L E)

include tr in
theorem rank_inclusion (p : L.Domain) (y : N.Domain) :
    N.mem y p.val ↔ ∃ b : L.Domain, L.mem b p ∧ b.val = y := by
  exact ⟨fun h => ⟨⟨y,tr _ p.property _ h⟩,h,rfl⟩,
    fun ⟨_,h,e⟩ => e ▸ h⟩

include tr ZN ZL in
/-- A low real space maps onto the entire real space of the extension
if the range is an initial rank. No closure of an unbounded class
ultrapower is assumed. -/
theorem rank_reals {δ U : E.Domain} (lim : E.IsLimitOrdinal δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP ZE)) δ U)
    (onto : ∀ y, E.mem y U ↔ ∃ x, i.map x = y)
    (w R : L.Domain)
    (real : Baire_d (kp_pair_l (ZF.modelsKP ZN)) w.val R.val) :
    Baire_d (kp_pair_l (ZF.modelsKP ZE)) (i.map w) (i.map R) := by
  have ow := rt_omega_l tr nx ZN.1 w real.1
  have ow' := image_omega_kp_l i.map i.inj i.full ZL (ZF.modelsKP ZE) ow
  have ww := (onto _).mpr ⟨w,rfl⟩
  refine ⟨ow',fun f => ?_⟩
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := (i.full R f).mp h
    have b := fn0_of_function_l (ZF.modelsKP ZN) ((real.2 a.val).mp ha)
    have c := (rt_fn_l tr nx ZN.1 w w a).mpr b
    exact fn0_function_l (ZF.modelsKP ZE)
      ((fe_fn_image_l ZL.1 ZE.1 i.map i.inj i.full w w a).mp c)
  · intro hf
    have b := fn0_of_function_l (ZF.modelsKP ZE) hf
    have inU := v_relation_mem_l (kp_pair_l (ZF.modelsKP ZE)) rank lim ww b.1
    obtain ⟨a,rfl⟩ := (onto f).mp inU
    have c := (fe_fn_image_l ZL.1 ZE.1 i.map i.inj i.full w w a).mpr b
    have d := (rt_fn_l tr nx ZN.1 w w a).mp c
    exact (i.full R _).mpr ⟨a,(real.2 a.val).mpr (fn0_function_l (ZF.modelsKP ZN) d),rfl⟩

end RankMap

section FullTower

variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable {w δ V P U : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
local_alias "N" => ft_structure_l Z order g
local_alias "D" => extension_l M Z P U P J

/-- The *actual* collapse of the bounded quotient j(Vδ). All its
predecessors are covered, and the range is precisely Vδ in V[J]. -/
structure FullPresentation (hw : M.IsOmega w) (rank : V_d I δ V)
    (carrier : Ft_carrier_d I w V P) where
  e : FullMap M D
  ground : ∀ x, Gval_d M P U P J x (e.map x)
  j : M.Domain → N.Domain
  image : ∀ x, Ft_image_d Z order g x (j x)
  trans : N.TransitiveSet (j V)
  ne : Nonempty {x // N.mem x (j V)}
  model : (rt_model_l (M := N) (j V) ne).Models ZFC
  W : D.Domain
  lim : D.IsLimitOrdinal (e.map δ)
  height : V_d (kp_pair_l (ZF.modelsKP (preserves_zf_l
    (ft_order_l Z carrier order) Z g))) (e.map δ) W
  A : D.Domain
  q : D.Domain
  C : D.Domain
  L : D.Domain
  f : D.Domain
  quotient : Fe_quotient_d Z (G := J) e.map V A q C L
  iso : Wc_iso_d C L W f
  i : FullMap (rt_model_l (M := N) (j V) ne) D
  copy : ∀ p, Fe_collapse_d Z order g e.map V q f p.val (i.map p)
  onto : ∀ y, D.mem y W ↔ ∃ x, i.map x = y

variable (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ V)
  (carrier : Ft_carrier_d I w V P)
local_alias "O" => ft_order_l Z carrier order
local_alias "CN" => ft_models_zfc_l CM hw rank (Ft_carrier_d.refines_l I carrier) order g
local_alias "ZD" => preserves_zf_l O Z g

include wd in
theorem full_presentation :
    Nonempty (FullPresentation CM order g hw rank carrier) := by
  obtain ⟨e,ei,ef,ev,W,_,_,lim,height,_,_,_,_,_,A,q,C,L,f,quot,iso⟩ :=
    fe_woodin_p_l CM hw wd rank carrier order g
  obtain ⟨ω,_,hω,above,regular,strong,_,_⟩ := wd
  have eq := hω.eq_l Z.1 hw
  subst ω
  let j x := Classical.choose (ft_image_total_l Z order g x)
  have image x : Ft_image_d Z order g x (j x) := Classical.choose_spec (ft_image_total_l Z order g x)
  obtain ⟨_,tr,ne,model⟩ :=
    ft_inacc_rank_model_l CM hw rank carrier order g above regular strong (image δ) (image V)
  let B := rt_model_l (M := N) (j V) ne
  have total (p : B.Domain) := fe_collapse_forward_l CM hw above regular strong
    rank carrier order g quot iso (image V) p.property
  let i (p : B.Domain) := Classical.choose (total p)
  have hi (p : B.Domain) : D.mem (i p) W ∧ Fe_collapse_d Z order g e V q f p.val (i p) :=
    Classical.choose_spec (total p)
  have inj : Function.Injective i := fun a b eq' =>
    Subtype.ext (((hi a).2.equality_l Z order g quot iso (hi b).2).mpr eq')
  have full (a : B.Domain) (y : D.Domain) :
      D.mem y (i a) ↔ ∃ b, B.mem b a ∧ i b = y := by
    rw [(hi a).2.predecessors_l Z order g quot iso carrier (image V)]
    constructor
    · rintro ⟨p,hp,py⟩
      let b : B.Domain := ⟨p,tr _ a.property _ hp⟩
      exact ⟨b,hp,((hi b).2.equality_l Z order g quot iso py).mp rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨b.val,hb,(hi b).2⟩
  refine ⟨⟨⟨e,ei,ef⟩,ev,j,image,tr,ne,model,W,lim,height,A,q,C,L,f,quot,iso,
    ⟨i,inj,full⟩,fun p => (hi p).2,?_⟩⟩
  intro y
  constructor
  · intro h
    obtain ⟨p,hp,py⟩ := fe_collapse_backward_l Z order g quot iso carrier (image V) h
    let b : B.Domain := ⟨p,hp⟩
    exact ⟨b,((hi b).2.equality_l Z order g quot iso py).mp rfl⟩
  · rintro ⟨b,rfl⟩
    exact (hi b).1

variable (a : FullPresentation CM order g hw rank carrier)
local_alias "B" => rt_model_l (M := N) (a.j V) a.ne
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "ZB" => ZFC.models_zf_l a.model
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)

/-- Elementarity is for the entire quotient, not its rank restriction. -/
theorem full_elementary : Elementary a.j := by
  intro n φ closed ρ
  exact (ft_project_elementary_l CM hw rank (Ft_carrier_d.refines_l I carrier)
    order g φ closed ρ (image_env_l a.j ρ) (fun k => a.image (ρ.bound k))).symm

/-- Restrict the constant-class map to the actual bounded quotient. -/
def low (x : M.Domain) (hx : M.mem x V) : B.Domain := by
  have points (p : M.Domain) (gp : J p) : ∃ y, M.mem y p := by
    obtain ⟨_,_,_,_,stat⟩ := (carrier p).mp (g.proper p gp).1
    exact stat.2.2.1
  exact ⟨a.j x,(ft_image_member_l Z order g points (a.image x) (a.image V)).mpr hx⟩

/-- The §2.1 instance asks only for parameters in the bounded quotient.
The box is still evaluated in **all of N**, not in the rank cut. -/
def FullMaximality : Prop :=
  ∀ κ, N.IsCardinalSuccessor IN κ (a.j w) →
    ∀ b : B.Domain, DirectedBox CN κ b.val → Sat D ubMatrix (a.i.map b)

/-- Steel's direction for parameters actually representing j(R), j(Γ).
The membership test is in V[J]. -/
def FullSteel (R Γ : M.Domain) : Prop :=
  ∀ u r x : B.Domain, u.val = a.j w → r.val = a.j R → x.val = a.j Γ →
    ∀ A, D.MemberSubset A (a.i.map r) →
      UniversalBaire (M := D) (a.i.map u) (a.i.map r) A → D.mem A (a.i.map x)

/-- Bounding the parameter b does not require any size estimate on
generic forcing names. Choose the two ordered pairs *inside* the cut. -/
theorem full_forward (ground : FMW Z) (fmw : GenericFMW.{u})
    (max : FullMaximality CM order g hw rank carrier a)
    {R Γ : M.Domain} (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (u r x : B.Domain) (hu : u.val = a.j w) (hr : r.val = a.j R) (hx : x.val = a.j Γ) :
    Baire_d (kp_pair_l (ZF.modelsKP ZD)) (a.i.map u) (a.i.map r) ∧
      TopPhi (M := D) (a.i.map u) (a.i.map r) (a.i.map x) := by
  have el : Elementary a.j := full_elementary CM order g hw rank carrier a
  have gamma := (topGamma_iff_gamma Z real ground).mp good
  obtain ⟨rn,gn⟩ := gamma_elementary Z ZN a.j el real gamma
  rw [← hu,← hr] at rn
  rw [← hu,← hr,← hx] at gn
  have re := rank_reals ZN a.trans a.ne ZB ZD a.i a.lim a.height a.onto u r rn
  obtain ⟨b,p,hp,hb⟩ := args_exists ZB u r x
  let up : B.Domain → N.Domain := fun t => t.val
  have args : Args b.val u.val r.val x.val :=
    ⟨p.val,image_kpair_l up (rank_inclusion a.trans a.ne) hp,
      image_kpair_l up (rank_inclusion a.trans a.ne) hb⟩
  have bx := box_of_phi CN rn (Γ := x.val) (fun A => (gn A).mp)
  have forced := matrix_box CN fmw args rn bx
  obtain ⟨κ,hκ,_⟩ := ZF.cardinalSuccessor_existsUnique ZN IN
    (rn.1.isOrdinal (ZF.modelsKP ZN))
  have dir := directed_box CN rn.1 hκ.2.1 forced
  have sat := max κ (hu ▸ hκ) b dir
  have arg : Args (a.i.map b) (a.i.map u) (a.i.map r) (a.i.map x) :=
    ⟨a.i.map p,image_kpair_l a.i.map a.i.full hp,image_kpair_l a.i.map a.i.full hb⟩
  obtain ⟨v,Y,T,hs,h⟩ := (sat_ubMatrix ZD (a.i.map b)).mp sat
  obtain ⟨rfl,rfl,rfl⟩ := args_unique hs arg
  exact ⟨re,h⟩

include wd in
/-- Theorem 3.4 for the full tower in a fixed generic extension. The
three displayed images are actual Mostowski values. In particular,
the real-space agreement is proved, not part of the Steel input. -/
theorem full_sealing (ground : FMW Z) (fmw : GenericFMW.{u})
    (max : FullMaximality CM order g hw rank carrier a)
    {R Γ : M.Domain} (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (steel : FullSteel CM order g hw rank carrier a R Γ) :
    ∃ u r x : D.Domain,
      Fe_collapse_d Z order g a.e.map V a.q a.f (a.j w) u ∧
      Fe_collapse_d Z order g a.e.map V a.q a.f (a.j R) r ∧
      Fe_collapse_d Z order g a.e.map V a.q a.f (a.j Γ) x ∧
      Baire_d (kp_pair_l (ZF.modelsKP ZD)) u r ∧ TopGamma (M := D) u r x := by
  obtain ⟨ω,_,hω,above,regular,_,_,_⟩ := wd
  have eq := hω.eq_l Z.1 hw
  subst ω
  obtain ⟨wo,ro,go⟩ := parameters_low Z regular.isLimitOrdinal rank above real
    (Γ := Γ) (fun A hA => ((good A).mp hA).1)
  let u := low CM order g hw rank carrier a w wo
  let r := low CM order g hw rank carrier a R ro
  let x := low CM order g hw rank carrier a Γ go
  obtain ⟨re,fw⟩ := full_forward CM order g hw rank carrier a ground fmw max
    real good u r x rfl rfl rfl
  exact ⟨_,_,_,a.copy u,a.copy r,a.copy x,re,
    fun A => ⟨fw A,fun h => steel u r x rfl rfl rfl A h.1 h.2⟩⟩

/-- Choose the actual map from the generic; this does not involve
choosing any of the data of maximality or Steel's theorem. -/
noncomputable def actualFull (hw : M.IsOmega w) (wd : Woodin_d I δ)
    (rank : V_d I δ V) (carrier : Ft_carrier_d I w V P) :
    FullPresentation CM order g hw rank carrier :=
  Classical.choice (full_presentation CM order g hw wd rank carrier)

local_alias "T" => actualFull CM order g hw wd rank carrier

/-- Native full-tower version with the collapse constructed from the
tower and the given generic. -/
theorem actual_full_sealing (ground : FMW Z) (fmw : GenericFMW.{u})
    (max : FullMaximality CM order g hw rank carrier T)
    {R Γ : M.Domain} (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (steel : FullSteel CM order g hw rank carrier T R Γ) :
    ∃ u r x : D.Domain,
      Fe_collapse_d Z order g T.e.map V T.q T.f (T.j w) u ∧
      Fe_collapse_d Z order g T.e.map V T.q T.f (T.j R) r ∧
      Fe_collapse_d Z order g T.e.map V T.q T.f (T.j Γ) x ∧
      Baire_d (kp_pair_l (ZF.modelsKP ZD)) u r ∧ TopGamma (M := D) u r x :=
  full_sealing CM order g hw wd rank carrier T ground fmw max real good steel

end FullTower
end UltimateL.Sealing

