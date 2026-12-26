import ColumnZhuCanonicalOrdinalFields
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

set_predicate VpCanonOrdinalPacket / vpCanonOrdinalPacket_m (w R S A t0 t1 t2 t3 t4 t5 δ C B L z E T) in M using Z,Z.1,J :=
  ⟪∃ D U B0 F V X Q L0 f I cf Kd H G k0,
    VpCanonicalCut(R,S,D,U,B0,F,V,X,Q,L0,δ,f) ∧ VpCanonCF(S,A,w,D,I,cf) ∧
    VpCanonRows(w,cf,D,V,t0,t1,t2,t3,t4,t5,Kd,H,G) ∧ kpair0_sat_l(k0,t0,t0) ∧
    VpCanonOrdinalFields(δ,f,U,G,Q,Kd,t0,t1,t2,t3,t4,t5,k0,C,B,L,z,E,T)⟫

include Z in
theorem vp_canon_ordinal_packet_unique {w R S A t0 t1 t2 t3 t4 t5 δ C B L z E T δ' C' B' L' z' E' T' : M.Domain}
    (h : VpCanonOrdinalPacket Z w R S A t0 t1 t2 t3 t4 t5 δ C B L z E T)
    (h' : VpCanonOrdinalPacket Z w R S A t0 t1 t2 t3 t4 t5 δ' C' B' L' z' E' T') :
    δ=δ' ∧ C=C' ∧ B=B' ∧ L=L' ∧ z=z' ∧ E=E' ∧ T=T' := by
  obtain ⟨D,U,B0,F,V,X,Q,L0,f,I,cf,Kd,H,G,k0,cut,cfs,rows,kp,fields⟩ := h
  obtain ⟨D',U',B0',F',V',X',Q',L0',f',I',cf',Kd',H',G',k0',cut',cfs',rows',kp',fields'⟩ := h'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_canonical_cut_unique Z cut cut'
  obtain ⟨rfl,rfl⟩ := vp_canon_cf_unique Z cfs cfs'
  obtain ⟨rfl,rfl,rfl⟩ := vp_canon_rows_unique Z rows rows'
  have ek := kpair_unique_l M Z.1 kp' kp
  subst k0'
  obtain ⟨cr,br,zd,zr,lr,er,tr⟩ := fields
  obtain ⟨cr',br',zd',zr',lr',er',tr'⟩ := fields'
  exact ⟨rfl,
    Z.1.eq_of_same_members C C' fun x=>(cr x).trans (cr' x).symm,
    Z.1.eq_of_same_members B B' fun x=>(br x).trans (br' x).symm,
    Z.1.eq_of_same_members L L' fun x=>(lr x).trans (lr' x).symm,
    (zr' z zd).mp ((zr z zd).mpr rfl),
    Z.1.eq_of_same_members E E' fun x=>(er x).trans (er' x).symm,
    Z.1.eq_of_same_members T T' fun x=>(tr x).trans (tr' x).symm⟩

#print axioms vp_canon_ordinal_packet_unique
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong

