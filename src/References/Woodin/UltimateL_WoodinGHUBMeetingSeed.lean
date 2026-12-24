import UltimateL_WoodinGHUBOldGeneric
import UltimateL_PrelimRealization

/-! The stationary seed and the actual collapse chart. The pointwise
image of the ground support is the domain of the chart; the range
is precisely its checked image after the tower copy. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

variable {w δ V P U : M.Domain} {G : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (gen : Generic_d M P U P G)
    (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ V) (car : Ct_carrier_d I w V P)
    (a : CountablePresentation C order gen)
local_alias "N" => ft_structure_l Z order gen
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I car) order gen)
local_alias "D" => extension_l M Z P U P G
local_alias "ZD" => preserves_zf_l (ct_order_l Z car order) Z gen
local_alias "e" => a.e.map
local_alias "j" => a.j
local_alias "i" => a.i.map

include hw wd rank car in
theorem gh_ub_meeting_seed {Y B : M.Domain} (yv : M.mem Y V) (ty : M.TransitiveSet Y)
    (un : M.IsUnionOf Y B) (bg : G B) :
    ∃ s F : N.Domain, N.mem s (j B) ∧
      (∀ u, N.mem u s ↔ ∃ p, M.mem p Y ∧ j p=u) ∧
      (∀ p, M.mem p Y → ∃ r, i r=e p) ∧
      ∀ p, M.mem p Y → ∀ r, Rd_entry_d (j p) r F ↔ i r=e p := by
  obtain ⟨s,H,F,_,_,iso,he,_,_,fixed,select⟩ := ct_seed_collapse_l C hw wd rank car order gen
    e a.e.inj a.e.full a.ground i a.i.inj a.i.full a.copy yv ty
  have points p (gp : G p) : ∃ x, M.mem x p := by
    obtain ⟨_,_,_,_,stat⟩ := ((car p).mp (gen.proper p gp).1).1
    exact stat.2.2.1
  have atY p (py : M.mem p Y) : ∃ r, Rd_entry_d (j p) r F ∧ i r=e p := by
    obtain ⟨r,⟨q,pq,qr⟩,re⟩ := fixed p py
    obtain rfl : q = j p := (ft_image_eq_l Z order gen points pq (a.image p)).mpr rfl
    exact ⟨r,qr,re⟩
  refine ⟨s,F,(select B (gen.proper _ bg).1 un _ (a.image B)).mpr bg,?_,fun p h => (atY p h).imp fun _ z => z.2,?_⟩
  · intro u
    constructor
    · intro us
      obtain ⟨r,rh,ur⟩ := iso.function.2.1 u us
      have ry : D.mem (i r) (e Y) := he ▸ a.i.mem.mpr rh
      obtain ⟨p,py,pr⟩ := (a.e.full Y _).mp ry
      obtain ⟨q,pq,qr⟩ := atY p py
      obtain rfl := a.i.inj (qr.trans pr)
      exact ⟨p,py,iso.injective _ _ _ pq ur⟩
    rintro ⟨p,py,rfl⟩
    obtain ⟨r,pr,_⟩ := atY p py
    exact (iso.function.bound_l pr).1
  intro p py r
  obtain ⟨t,pt,te⟩ := atY p py
  exact ⟨fun pr => (fn0_function_l (ZF.modelsKP ZN) iso.function).1.2 _ _ _ pt pr ▸ te,
    fun re => a.i.inj (te.trans re.symm) ▸ pt⟩

include hw rank car in
theorem gh_ub_meeting_realize {Y Q O : M.Domain}
    {s F x : N.Domain} (py : M.MemberSubset Q Y)
    (images : ∀ u, N.mem u s ↔ ∃ p, M.mem p Y ∧ j p=u)
    (fixed : ∀ p, M.mem p Y → ∃ r, i r=e p)
    (chart : ∀ p, M.mem p Y → ∀ r, Rd_entry_d (j p) r F ↔ i r=e p)
    (ord : Cond_order_d M Q O Q)
    (g : Generic_d M Q O Q (fun q => M.mem q Q ∧ N.mem x (j q))) :
    let H q := M.mem q Q ∧ N.mem x (j q)
    ∃ k : FullMap (extension_l M Z Q O Q H) D,
      ∀ v z, Gval_d M Q O Q H v z → k.map z=e v := by
  intro H
  have Z' := ZN
  let p := j Q
  obtainₛ t,tr := ⟪q ∈ s | q ∈ p ∧ x ∈ q⟫
  let E := e Q
  let K' := i F
  let t' := i t
  have Zd := ZD
  obtainₛ L,lr := ⟪r ∈ E | ∃ q ∈ t', rd_entry0_sat_l(q,r,K')⟫
  have entry := image_entry_iff_l i a.i.inj a.i.full (KP.exists_pair (ZF.modelsKP ZN)) ZD.1
  have pts v (vg : G v) : ∃ x, M.mem x v := by
    obtain ⟨_,_,_,_,stat⟩ := ((car v).mp (gen.proper v vg).1).1
    exact stat.2.2.1
  have mem b c : N.mem (j b) (j c) ↔ M.mem b c :=
    ft_image_member_l Z order gen pts (a.image b) (a.image c)
  have hit y : D.mem y L ↔ ∃ b, H b ∧ e b=y := by
    constructor
    · intro yl
      obtain ⟨ye,u,ut,uy⟩ := (lr y).mp yl
      obtain ⟨q,qt,rfl⟩ := (a.i.full t u).mp ut
      obtain ⟨qs,qp,xq⟩ := (tr q).mp qt
      obtain ⟨b,by',rfl⟩ := (images _).mp qs
      obtain ⟨c,cq,rfl⟩ := (a.e.full Q y).mp ye
      obtain ⟨r,rc⟩ := fixed c (py c cq)
      have qr := (entry _ r F).mpr (rc.symm ▸ uy)
      exact ⟨b,⟨(mem b Q).mp qp,xq⟩,((chart b by' _).mp qr).symm.trans rc⟩
    rintro ⟨b,⟨bq,xb⟩,rfl⟩
    have js := (images _).mpr ⟨b,py b bq,rfl⟩
    have jt := (tr _).mpr ⟨js,(mem b Q).mpr bq,xb⟩
    obtain ⟨r,re⟩ := fixed b (py b bq)
    have br := (chart _ (py b bq) _).mpr re
    exact (lr _).mpr ⟨a.e.mem.mpr bq,i (j b),a.i.mem.mpr jt,re ▸ (entry _ _ _).mp br⟩
  obtain ⟨k,ki,kf,comm,_⟩ := Prelim.internal_realize Z ZD ord g e a.e.inj a.e.full hit
  exact ⟨⟨k,ki,kf⟩,comm⟩

#print axioms gh_ub_meeting_seed
#print axioms gh_ub_meeting_realize
end UltimateL.Intro.RankMarker
