import ColumnZhuCanonicalOrdinalSystem
import UltimateL_WoodinGHThetaRegular
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 4000000

set_predicate VpCanonPackedAt / vpCanonPackedAt_m (w R S A t0 t1 t2 t3 t4 t5 p) in M using Z,Z.1,J :=
  ⟪∃ δ t C B L z E T,kpair0_sat_l(p,δ,t) ∧ VpCodeTuple(t,C,B,L,z,E,T) ∧
    VpCanonOrdinalPacket(w,R,S,A,t0,t1,t2,t3,t4,t5,δ,C,B,L,z,E,T)⟫

set_predicate VpCanonFamilyAt / vpCanonFamilyAt_m (w R FS FA t0 t1 t2 t3 t4 t5 i p) in M using Z,Z.1,J :=
  ⟪∃ S A,rd_entry0_sat_l(i,S,FS) ∧ rd_entry0_sat_l(i,A,FA) ∧
    VpCanonPackedAt(w,R,S,A,t0,t1,t2,t3,t4,t5,p)⟫

include Z in
theorem vp_canon_family_exists {w R I FS FA CS CA t0 t1 t2 t3 t4 t5 : M.Domain}
    (sf : M.IsSetFunctionFromTo J FS I CS) (af : M.IsSetFunctionFromTo J FA I CA)
    (source : ∀ i,M.mem i I → ∃ S A δ C B L z E T,
      Rd_entry_d i S FS ∧ Rd_entry_d i A FA ∧
      VpCanonOrdinalPacket Z w R S A t0 t1 t2 t3 t4 t5 δ C B L z E T) :
    ∃ F B,M.IsSetFunctionFromTo J F I B ∧ ∀ i,M.mem i I → ∀ p,
      Rd_entry_d i p F ↔ VpCanonFamilyAt Z w R FS FA t0 t1 t2 t3 t4 t5 i p := by
  have total i (ii : M.mem i I) : ∃ p,VpCanonFamilyAt Z w R FS FA t0 t1 t2 t3 t4 t5 i p := by
    obtain ⟨S,A,δ,C,B,L,z,E,T,is,ia,h⟩ := source i ii
    obtain ⟨t,tt⟩ := vp_tuple_exists Z C B L z E T
    obtain ⟨p,pt⟩ := J.total δ t
    exact ⟨p,S,A,is,ia,δ,t,C,B,L,z,E,T,pt,tt,h⟩
  have uniq i p q (hp : VpCanonFamilyAt Z w R FS FA t0 t1 t2 t3 t4 t5 i p)
      (hq : VpCanonFamilyAt Z w R FS FA t0 t1 t2 t3 t4 t5 i q) : p=q := by
    obtain ⟨S,A,is,ia,δ,t,C,B,L,z,E,T,pt,tt,h⟩ := hp
    obtain ⟨S',A',is',ia',δ',t',C',B',L',z',E',T',pt',tt',h'⟩ := hq
    have es := sf.1.2 i S' S is' is
    have ea := af.1.2 i A' A ia' ia
    subst S'
    subst A'
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_canon_ordinal_packet_unique Z h h'
    have et := vp_tuple_unique Z tt' tt
    subst t'
    exact kpair_unique_l M Z.1 pt pt'
  let ψ : BinarySchema 10 := ⟨closedₛ vpCanonFamilyAt_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 1) .newest⟩
  let ρ : Env M 10 := ⟨fun i=>[w,R,FS,FA,t0,t1,t2,t3,t4,t5].get i,fun _=>w⟩
  have read i p : ψ.denote ρ i p ↔ VpCanonFamilyAt Z w R FS FA t0 t1 t2 t3 t4 t5 i p := by
    simp only [ψ,schema_eval,vpCanonFamilyAt_sat_l Z]; rfl
  obtain ⟨B,cover⟩ := ZF.collection_exists_d Z ψ ρ I (fun i ii=>(total i ii).imp fun p h=>(read i p).mpr h)
  obtain ⟨F,ff,law⟩ := ZF.exists_setFunctionFromTo_of_denote Z J ψ ρ
    (source:=I) (target:=B) (fun i ii=>(total i ii).imp fun p h=>(read i p).mpr h)
    (fun i _ p q hp hq=>uniq i p q ((read i p).mp hp) ((read i q).mp hq))
    (fun i p ii hp=>(cover i ii).elim fun q h=>
      (uniq i p q ((read i p).mp hp) ((read i q).mp h.2)).symm ▸ h.1)
  exact ⟨F,B,ff,fun i ii p=>(law i p).trans ((and_iff_right ii).trans (read i p))⟩

include Z in
theorem vp_canon_family_ordinal_graph {I F B θ : M.Domain}
    (ff : M.IsSetFunctionFromTo J F I B)
    (ord : ∀ i,M.mem i I → ∃ p δ t,Rd_entry_d i p F ∧ KPair_d M p δ t ∧ M.mem δ θ) :
    ∃ H,M.IsSetFunctionFromTo J H I θ ∧ ∀ i δ,Rd_entry_d i δ H ↔
      M.mem i I ∧ ∃ p t,Rd_entry_d i p F ∧ KPair_d M p δ t := by
  obtainₛ (point) H,hf,hr := ⟪i ∈ I ↦ δ ∈ θ | ∃ p t,rd_entry0_sat_l(i,p,F) ∧ kpair0_sat_l(p,δ,t)⟫ using J
  case value =>
    intro i ii
    obtain ⟨p,δ,t,ip,pt,δθ⟩ := ord i ii
    refine ⟨δ,δθ,⟨p,t,ip,pt⟩,?_⟩
    rintro δ' ⟨p',t',ip',pt'⟩
    have eq := ff.1.2 i p p' ip ip'
    subst p'
    exact (J.injective pt pt').1
  exact ⟨H,hf,hr⟩

#print axioms vp_canon_family_exists
#print axioms vp_canon_family_ordinal_graph
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong

