import ColumnCollapseDigitReflect
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 500000

theorem vp_flatten_relative_recover {w S D g r U NP : M.Domain} (hw : M.IsOmega w)
    (seed : Seed (M:=M) S r U) (npU : La_d U NP) (digits : Npair_d I w NP)
    (rf : Fn0_d w w r) (gf : Fn0_d w D g) (onto : M.IsSetSurjectiveOnto I g w D)
    (reals : ∀h,M.mem h D→Fn0_d w w h)
    (flat : ∀i j k v h,M.mem i w→M.mem j w→Np_d I NP i j k→Rd_entry_d i h g→
      (Rd_entry_d k v r↔Rd_entry_d j v h)) : La_d U g∧La_d U D := by
  let L := relativeModel Z U
  let W := la_model_zf_l U Z seed.transitive
  let J := kp_pair_l (ZF.modelsKP W)
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let v : L.Domain := ⟨w,la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive (hw.isOrdinal K)⟩
  let r' : L.Domain := ⟨r,seed.contains_right Z⟩
  let np' : L.Domain := ⟨NP,npU⟩
  have np : Npair_d J v np' := vp_npair_reflect W Z e digits
  obtain ⟨R,real⟩ := baire_exists_l J W (la_omega_l U Z seed.transitive hw)
  have rf' : Fn0_d v v r' := (rq_fn_image_l W Z e.map e.inj e.full v v r').mpr rf
  obtain ⟨g',gf',eq⟩ := vp_flatten_full_recover W Z e np real rf' gf reals flat
  have gu : La_d U g := eq ▸ g'.property
  obtain ⟨D',dr⟩ := ZF.exists_range_of_setFunction W J gf'.1 gf'.2.1
  have D_eq : e.map D'=D := by
    apply Z.1.eq_of_same_members
    intro y
    constructor
    · intro yD
      obtain ⟨a,aD,rfl⟩ := (e.full D' y).mp yD
      obtain ⟨b,ba⟩ := (dr a).mp aD
      have ba' := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 ..).mp ba
      exact (gf.bound_l (eq ▸ ba')).2
    · intro yD
      obtain ⟨i,iw,iy⟩ := onto y yD
      obtain ⟨i₀,iw₀,rfl⟩ := (e.full v i).mp iw
      obtain ⟨y₀,iy₀⟩ := (gf'.2.1 i₀).mp iw₀
      have iy' := eq ▸ (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 ..).mp iy₀
      have same := (fn0_function_l K gf).1.2 (e.map i₀) (e.map y₀) y iy' iy
      exact same ▸ e.mem.mpr ((dr y₀).mpr ⟨i₀,iy₀⟩)
  exact ⟨gu,D_eq ▸ D'.property⟩

/-- A collapse enumeration is interconstructible with one true real
using a constructible pairing chart. Its exact range (the old real
set d) is in the same relative model. -/
theorem vp_flatten_constructible_family {w S D g : M.Domain} (hw : M.IsOmega w)
    (gf : Fn0_d w D g) (onto : M.IsSetSurjectiveOnto I g w D)
    (reals : ∀h,M.mem h D→Fn0_d w w h) :
    ∃r U,Fn0_d w w r∧Seed (M:=M) S r U∧La_d U g∧La_d U D := by
  obtain ⟨o,U₀,NP,oe,s₀,np₀,digits⟩ := vp_constructible_digit_table Z hw
  obtain ⟨r,rf,flat⟩ := vp_flatten_family Z digits gf reals
  obtain ⟨U,seed⟩ := seed_exists Z S r
  let L := relativeModel Z U
  let W := la_model_zf_l U Z seed.transitive
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  have ord a (oa : M.IsOrdinal a) : ∃b,L.IsOrdinal b∧e.map b=a := by
    let b : L.Domain := ⟨a,la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive oa⟩
    exact ⟨b,(image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mpr oa,rfl⟩
  have oo : M.IsOrdinal o := KP.ordinal_of_transitive_l K (fun a ao=>False.elim (oe a ao))
    (fun a ao=>False.elim (oe a ao))
  let o' : L.Domain := ⟨o,la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive oo⟩
  obtain ⟨np',eq⟩ := vp_la_full_capture W Z e s₀ ord (a:=o') (b:=o') rfl rfl np₀
  have npU : La_d U NP := eq ▸ np'.property
  exact ⟨r,U,rf,seed,vp_flatten_relative_recover Z hw seed npU digits rf gf onto reals flat⟩

#print axioms vp_flatten_relative_recover
#print axioms vp_flatten_constructible_family
end UltimateL.RouteCol

