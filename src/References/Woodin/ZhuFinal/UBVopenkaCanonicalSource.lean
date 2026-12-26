import UBVopenkaCanonicalFamily
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF) (S : M.Domain)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "N" => hb_model_l Z S
local_alias "W" => hb_model_zf_l Z S
set_option maxHeartbeats 2000000

/-- All of the raw data is fixed by local S and A, with no arbitrary
enumerator or constructibility-degree representative. -/
set_predicate VpRawCode / vpRawCode_m (S A w C L z F T) in M using Z,Z.1 :=
  ⟪VpCarrier(S,A,C) ∧ VpOrder(S,A,C,L) ∧
    (∃ O,(∀ x,¬ x ∈ O) ∧ VpCode(S,A,z,O)) ∧
    VpExactDense(S,C,L,z,F) ∧ VpName(S,A,C,w,T)⟫

theorem vp_raw_code_exists {w R A : M.Domain} (real : Baire_d J w R)
    (sub : M.MemberSubset A R) (od : Ob_d S A) (non : ∃ y,M.mem y A)
    (ss : ∀ α,M.mem α S → M.IsOrdinal α)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔
      Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ))) :
    ∃ C L z F T, VpRawCode Z S A w C L z F T ∧ M.mem z C ∧
      (∀ q,M.mem q C → M.IsOrdinal q) ∧
      Hb_d S C ∧ Hb_d S L ∧ Hb_d S z ∧ Hb_d S F ∧ Hb_d S T ∧
      VpCarrier Z S A C ∧ VpOrder Z S A C L ∧ VpName Z S A C w T ∧
      (∀ y,M.mem y A ↔ VpCodeOutput C L z F T y) := by
  obtain ⟨C,carrier⟩ := vp_carrier_exists Z S A
  obtain ⟨L,law⟩ := vp_order_exists Z S A C
  obtain ⟨z,O,empty,bottom⟩ := vp_empty_code Z S A
  obtain ⟨T,name⟩ := vp_name_exists Z S A C w
  obtain ⟨y,ya⟩ := non
  obtain ⟨B,R',z',eqB,eqR,eqz,order,_⟩ := vp_actual_hod_generic Z od ya carrier law bottom empty
  obtain ⟨b,top⟩ := vp_code_exists Z (A:=A) (B:=A) (fun _ h => h) od
  let b' : (N).Domain := ⟨b,ha_ordinal_l Z false S (vp_code_ordinal Z top)⟩
  let D : (N).Domain := ⟨T,vp_name_hod Z od real.1 carrier name⟩
  obtain ⟨F,family⟩ := vp_dense_family_exists Z S (C:=B) (L:=R') (z:=z')
  have fd := vp_exact_dense_family Z S family
  rw [eqB,eqR,eqz] at fd
  refine ⟨C,L,z,F.val,T,⟨carrier,law,⟨O,empty,bottom⟩,fd,name⟩, (carrier z).mpr ⟨O,bottom⟩,fun q qc => ((carrier q).mp qc).elim fun A code =>
    vp_code_ordinal Z code,vp_carrier_hod Z od carrier,vp_order_hod Z od carrier law,
    ha_ordinal_l Z false S (vp_code_ordinal Z bottom),F.property,D.property,carrier,law,name,?_⟩
  intro x
  constructor
  · intro xa
    obtain ⟨H,subH,point,g⟩ := vp_point_actual_filter Z S od xa carrier law bottom empty eqB eqR eqz
    have ff := (vp_family_generic Z S order F family).mp ⟨g,eqB.symm ▸ subH⟩
    refine ⟨H,?_,ff.2,?_⟩
    · have p := ff.1
      rw [eqB,eqR,eqz] at p
      exact p
    · intro k
      constructor
      · intro kx
        obtain ⟨n,m,pair⟩ := ((real.2 x).mp (sub x xa)).1.1 k kx
        obtain ⟨q,u,qp,up,qu⟩ := (vp_point_realizes Z real od sub xa carrier name n m).mp ⟨k,pair,kx⟩
        exact ⟨q,(point q).mpr qp,kpair_unique_l M Z.1 up pair ▸ qu⟩
      · rintro ⟨q,qH,qk⟩
        obtain ⟨n,m,pair,_⟩ := (name.1 q k).mp qk
        obtain ⟨u,up,ux⟩ := (vp_point_realizes Z real od sub xa carrier name n m).mpr
          ⟨q,k,(point q).mp qH,pair,qk⟩
        exact kpair_unique_l M Z.1 up pair ▸ ux
  · rintro ⟨H,filter,hits,output⟩
    have fd : VpFilter B.val R'.val z'.val H := by
      rw [eqB,eqR,eqz]
      exact filter
    obtain ⟨g,hsub⟩ := (vp_family_generic Z S order F family).mpr ⟨fd,hits⟩
    exact vp_generic_output_in Z S real sub od ss carrier law bottom empty name
      (b:=b') (D:=D) eqB eqR eqz rfl top order φ closed pay H x (eqB ▸ hsub) g output

#print axioms vp_raw_code_exists
end UltimateL.HODSeat.RelativeDegree.Vopenka
