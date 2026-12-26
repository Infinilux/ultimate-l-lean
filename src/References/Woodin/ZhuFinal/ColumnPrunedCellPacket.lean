import UBBooleanLocalInfinity
import UBStrongLocalCode

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.UBScaleSource
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

/-- Reuse the ordinal rank packet as a single marked first-hit cell:
the distinguished z field is now the literal cell index. -/
set_predicate PackedCellRead / packedCellRead_m (S x) in M using Z, Z.1, K, J :=
  ⟪∃ w μ A E C L h δ z O ce cl ch zs co H n,
    RankPacket(w,μ,A,E,C,L,h,δ,z,O,ce,cl,ch,zs,co,H,n,S) ∧ SmallCell(A,E,C,L,h,x,z)⟫

theorem packed_cell_exact {w μ A E C L h δ z O ce cl ch zs co H n S x:M.Domain}
    (pk:RankPacket Z w μ A E C L h δ z O ce cl ch zs co H n S) :
    PackedCellRead Z S x ↔ SmallCell Z A E C L h x z := by
  constructor
  · rintro ⟨w',μ',A',E',C',L',h',δ',z',O',ce',cl',ch',zs',co',H',n',pk',read⟩
    obtain ⟨rfl,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=rank_packet_unique Z pk pk'
    exact read
  · intro read
    exact ⟨w,μ,A,E,C,L,h,δ,z,O,ce,cl,ch,zs,co,H,n,pk,read⟩

/-- The marked first-hit cell is literally a pointwise L(S,x) reader,
including in a relative model with fewer reals. -/
theorem packed_cell_pointwise {w μ A E C L h δ z O ce cl ch zs co H n S bnd R:M.Domain}
    (on:M.IsOrdinal n) (ob:M.IsOrdinal bnd)
    (bd:∀ i B,Rd_entry_d i B H→M.MemberSubset B bnd)
    (seq:Wt_seq_d J (fun i:Fin 9=>[μ,A,C,ce,cl,ch,δ,zs,co].get i) H)
    (pk:RankPacket Z w μ A E C L h δ z O ce cl ch zs co H n S)
    (wf:Wf_rel_d A E) :
    ∀x,M.mem x R→(SmallCell Z A E C L h x z ↔ Formula.satisfies
      (⟨fun i=>[S,x].get i,fun _=>S⟩ : Env M 2)
      (vpPay_m (packedCellRead_m (.bound 0) (.bound 1)))) := by
  intro x _xr
  obtain ⟨T,seed⟩:=seed_exists Z S x
  let W:=la_model_zf_l T Z seed.transitive
  let inn:=la_inner_l Z seed.transitive
  let N:=relativeModel Z T
  let e:FullMap N M:=⟨Subtype.val,inn.inj,inn.full⟩
  let s:N.Domain:=⟨S,seed.contains_left Z⟩
  let y:N.Domain:=⟨x,seed.contains_right Z⟩
  obtain ⟨w',μ',A',E',C',L',h',δ',z',O',ce',cl',ch',zs',co',H',n',pk',ew,eμ,eA,eE,eC,eL,eh,eδ,ez,eO⟩:=
    rank_packet_decode Z W e inn (S₀:=s) on ob bd seq pk
  have wf':Wf_rel_d (e.map A') (e.map E'):=eA.symm ▸ eE.symm ▸ wf
  have hcell:=small_cell_image Z W e (C:=C') (D:=L') (h:=h') (x:=y) (i:=z') wf'
  have lit : SmallCell W A' E' C' L' h' y z' ↔ SmallCell Z A E C L h x z := by
    simpa only [eA,eE,eC,eL,eh,ez] using hcell
  let φ:Formula 1 2:=packedCellRead_m (.bound 0) (.bound 1)
  have cl:φ.FreeClosed:=packedCellRead_m_freeClosed _ _ rfl rfl
  let ρ:Env M 2:=⟨fun i=>[S,x].get i,fun _=>S⟩
  let η:Env N 2:=⟨fun i=>Fin.cases s (fun _=>y) i,fun _=>s⟩
  have rd:Formula.satisfies η φ↔PackedCellRead W s y:=packedCellRead_sat_l W η (.bound 0) (.bound 1)
  exact lit.symm.trans ((packed_cell_exact W pk').symm.trans (rd.symm.trans (vpPay_read Z φ cl ρ seed).symm))

#print axioms packed_cell_exact
#print axioms packed_cell_pointwise
end UltimateL.RouteCol
