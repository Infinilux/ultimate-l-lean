import UBStrongCodeNoBadForce
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP W)
set_option maxHeartbeats 3000000

/- The canonical code made in a local constructibility factor is
sound for genuinely external filters. The proof does not identify
OD across universes. The actual ground is HOD[S] of the factor. -/
include Z in
theorem vp_external_raw_sound {S A w R C L z F T : N.Domain} {H y : M.Domain}
    (allOrd : ∀ α,M.IsOrdinal α → ∃ a,N.IsOrdinal a ∧ e.map a=α)
    (real : Baire_d I w R) (sub : N.MemberSubset A R) (od : Ob_d S A)
    (non : ∃ v,N.mem v A) (ss : ∀ α,N.mem α S → N.IsOrdinal α)
    (raw : VpRawCode W S A w C L z F T)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,N.mem y R → (N.mem y A ↔
      Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env N 2) (vpPay_m φ)))
    (filter : VpFilter (e.map C) (e.map L) (e.map z) H)
    (hits : ∀ D,M.mem D (e.map F) → ∃ q,M.mem q H ∧ M.mem q D)
    (output : ∀ k,M.mem k y ↔ ∃ q,M.mem q H ∧ Rd_entry_d q k (e.map T)) :
    Formula.satisfies (⟨fun i=>[e.map S,y].get i,fun _=>e.map S⟩ : Env M 2) (vpPay_m φ) := by
  let G := hb_model_l W S
  let Wg := hb_model_zf_l W S
  let Ig := kp_pair_l (ZF.modelsKP Wg)
  let f : FullMap G N := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a x=>⟨fun hx=>⟨⟨x,ha_trans_l a.property hx⟩,hx,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  let j : FullMap G M := ⟨fun x=>e.map x.val,fun a b h=>Subtype.ext (e.inj h),fun a y=>by
    constructor
    · intro h
      obtain ⟨x,xa,eq⟩ := (e.full a.val y).mp h
      exact ⟨⟨x,ha_trans_l a.property xa⟩,xa,eq⟩
    · rintro ⟨x,xa,rfl⟩
      exact e.mem.mpr xa⟩
  have ord α (oa : M.IsOrdinal α) : ∃ g,G.IsOrdinal g ∧ j.map g=α := by
    obtain ⟨a,oa',ea⟩ := allOrd α oa
    let g : G.Domain := ⟨a,ha_ordinal_l W false S oa'⟩
    exact ⟨g,(KP.kp_ord_image_l (ZF.modelsKP Wg) (ZF.modelsKP W) f.map f.inj f.full).mpr oa',ea⟩
  obtain ⟨carrier,law,⟨O,empty,bottom⟩,fam,name⟩ := raw
  obtain ⟨u,ua⟩ := non
  obtain ⟨B,R',z',eqB,eqR,eqz,order,_⟩ := vp_actual_hod_generic W od ua carrier law bottom empty
  obtain ⟨F',family⟩ := vp_dense_family_exists W S (C:=B) (L:=R') (z:=z')
  have exactFam := vp_exact_dense_family W S family
  rw [eqB,eqR,eqz] at exactFam
  have eF := vp_exact_dense_unique W S exactFam fam
  let D : G.Domain := ⟨T,vp_name_hod W od real.1 carrier name⟩
  obtain ⟨top₀,top⟩ := vp_code_exists W (S:=S) (A:=A) (B:=A) (fun _ h=>h) od
  let b : G.Domain := ⟨top₀,ha_ordinal_l W false S (vp_code_ordinal W top)⟩
  have eqBg : j.map B=e.map C := congrArg e.map eqB
  have eqRg : j.map R'=e.map L := congrArg e.map eqR
  have eqzg : j.map z'=e.map z := congrArg e.map eqz
  have eqFg : j.map F'=e.map F := congrArg e.map eF
  have filter' : VpFilter (j.map B) (j.map R') (j.map z') H := by
    rw [eqBg,eqRg,eqzg]; exact filter
  have hsub : M.MemberSubset H (j.map B) := filter'.1
  have gen := vp_external_dense_generic Z Wg j order family filter' (fun D' dF=>hits D' (eqFg ▸ dF))
  have hb : M.mem (j.map b) H := by
    obtain ⟨p,pH⟩ := gen.inhabited
    have pc : N.mem p.val C := eqB ▸ (gen.proper p pH).1
    have bc := (carrier top₀).mpr ⟨A,top⟩
    obtain ⟨V,v⟩ := (carrier p.val).mp pc
    have pb : Rd_entry_d p.val b.val L := (law.1 p.val b.val).mpr ⟨pc,bc,V,A,v,top,v.1⟩
    exact gen.upward p b pH (show N.mem b.val B.val from eqB.symm ▸ bc)
      ((image_entry_iff_l f.map f.inj f.full (KP.exists_pair (ZF.modelsKP Wg)) W.1 p b R').mpr (show Rd_entry_d p.val b.val R'.val from eqR.symm ▸ pb))
  have bb := (gen.proper b hb).1
  let w' : G.Domain := ⟨w,ha_ordinal_l W false S (real.1.isOrdinal (ZF.modelsKP W))⟩
  obtain ⟨P,prod⟩ := KP.kprod_exists_l (ZF.modelsKP Wg) w' w'
  have typed p (pd : G.mem p D) : ∃ q k,G.mem q B ∧ G.mem k P ∧ KPair_d G p q k := by
    have pd' : N.mem p.val T := pd
    obtain ⟨q,k,pair⟩ := name.2 p.val pd'
    obtain ⟨n,m,nm,yes⟩ := (name.1 q k).mp ⟨p.val,pair,pd'⟩
    obtain ⟨q',k',pair',eqQ,eqK⟩ := image_kpair_pull_l (ZF.modelsKP Wg) W.1 f.map f.inj f.full pair
    obtain ⟨n',m',nm',eqN,eqM⟩ := image_kpair_pull_l (ZF.modelsKP Wg) W.1 f.map f.inj f.full
      (show KPair_d N (f.map k') n m from eqK.symm ▸ nm)
    change q'.val=q at eqQ
    change n'.val=n at eqN
    change m'.val=m at eqM
    exact ⟨q',k',show N.mem q'.val B.val from eqB.symm ▸ (eqQ.symm ▸ yes.1),
      (prod k').mpr ⟨n',show N.mem n'.val w from eqN.symm ▸ yes.2.1,m',
        show N.mem m'.val w from eqM.symm ▸ yes.2.2.1,nm'⟩,pair'⟩
  obtain ⟨τ,nt,rows⟩ := weighted_relation_name Wg bb typed
  let s : G.Domain := ⟨S,ha_of_members_l W (oa_bracket_l.mpr (ob_parameter_l W S))
    (fun a h=>ha_ordinal_l W false S (ss a h))⟩
  obtain ⟨σ,ck,ns,_⟩ := zf_check_l G Wg bb s
  apply Classical.byContradiction
  intro bad
  obtain ⟨p,pH,force⟩ := (vp_external_forcing_payoff Z Wg j order hsub gen hb ord ck ns nt rows output φ closed false).mpr bad
  exact vp_local_no_bad_force W S real sub od carrier law bottom empty name eqB eqR eqz rfl top rfl order
    ck ns nt rows φ closed pay (gen.proper p pH).1 (gen.proper p pH).2 force

#print axioms vp_external_raw_sound
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
