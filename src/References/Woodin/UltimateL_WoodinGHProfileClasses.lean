import UltimateL_WoodinGHProfileRows

/-! Each coordinate has a unique large class of equal profiles. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

set_predicate GhProfileClass / ghProfileClass_m (q Y R κ U l V) in M using Z, Z.1, J :=
  ⟪V ∈ U ∧ ∃ i ∈ κ, ∀ j, j ∈ V ↔ j ∈ κ ∧ GhProfileAgree(q,l,Y,R,i,j)⟫

variable {κ U θ μ : H.Domain} {q l R Y A V V' : M.Domain}
  (ord : H.IsOrdinal κ) (ultra : Maximal_d (ℳ := H) κ U) (cc : Ed_complete_d κ κ U)
  (th : Theta J R θ.val) (tk : H.mem θ κ)
  {b : Basis M} (basis : b.Valid Z R) (od : GhODB b)
  (minimum : GhDegreeMinimum Z R b.T) (yo : Od_d Y) (ay : M.mem A Y)
  (cover : ∀ B C, M.mem B Y → M.mem C Y → GhSignedReducible Z R b.T B C)

include Z ultra in
theorem gh_profile_unique (h : GhProfileClass Z q Y R κ.val U.val l V)
    (k : GhProfileClass Z q Y R κ.val U.val l V') : V = V' := by
  let e := ghHodIncl Z
  obtain ⟨v,vu,rfl⟩ := (e.full U V).mp h.1
  obtain ⟨w,wu,rfl⟩ := (e.full U V').mp k.1
  obtain ⟨S,su,sv,sw⟩ := ultra.1.2.2.2 v w vu wu
  obtain ⟨x,xs⟩ := ultra.2.1 S su
  obtain ⟨i,_,vi⟩ := h.2
  obtain ⟨j,_,wj⟩ := k.2
  have ix := ((vi x.val).mp (sv x xs)).2
  have jx := ((wj x.val).mp (sw x xs)).2
  have eq B (by' : M.mem B Y) r (rr : M.mem r R) :=
    (ix B by' r rr).trans (jx B by' r rr).symm
  apply Z.1.eq_of_same_members
  intro a
  refine (vi a).trans (Iff.trans (and_congr_right fun _ => ?_) (wj a).symm)
  exact ⟨fun d B y r t => (eq B y r t).symm.trans (d B y r t),
    fun d B y r t => (eq B y r t).trans (d B y r t)⟩

include ord ultra cc th tk basis od minimum yo ay cover in
theorem gh_profile_exists (oq : M.IsOrdinal q) (ol : M.IsOrdinal l) :
    ∃ V, GhProfileClass Z q Y R κ.val U.val l V := by
  let e := ghHodIncl Z
  have ok := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full (a := κ)).mp ord
  have ro := gh_baire_od Z basis.reals
  obtain ⟨P,po,read⟩ := gh_profile_rows Z ok yo ro oq ol
  obtain ⟨i,ik,S,su,hom⟩ := gh_hod_concentration Z ord ultra cc th tk basis od minimum yo ay cover po
  obtain ⟨E,er⟩ := gh_same_relation Z ro yo po κ
  have cw : H.Models ZF := W
  obtainₛ V,v := ⟪x ∈ κ | rd_entry0_sat_l(i,x,E)⟫
  have vu := ultra.1.2.2.1 S V su (fun x xs => (v x).mpr
    ⟨ultra.1.1 S su x xs,(er i x).mpr ⟨ik,ultra.1.1 S su x xs,hom x xs⟩⟩)
    (fun x xv => ((v x).mp xv).1)
  refine ⟨V.val,vu,i.val,ik,?_⟩
  intro j
  constructor
  · intro jv
    obtain ⟨x,xv,rfl⟩ := (e.full V j).mp jv
    obtain ⟨xk,ix⟩ := (v x).mp xv
    exact ⟨xk,(read i.val x.val ik xk).mp ((er i x).mp ix).2.2⟩
  · rintro ⟨jk,h⟩
    obtain ⟨x,xk,rfl⟩ := (e.full κ j).mp jk
    exact (v x).mpr ⟨xk,(er i x).mpr ⟨ik,xk,(read i.val x.val ik xk).mpr h⟩⟩

#print axioms gh_profile_unique
#print axioms gh_profile_exists
end UltimateL.Intro.RankMarker
