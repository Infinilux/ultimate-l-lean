import ColumnZhuCertTraceFormula
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(e:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 4000000

include Z ZE in
theorem zhu_binary_positive_image {b i:M.Domain}:
    BinaryPositive (M:=M) b i↔BinaryPositive (M:=E) (e.map b) (e.map i):=by
  constructor
  · rintro ⟨y,ys,iy⟩
    exact ⟨e.map y,(image_successor_iff_l K ZE.1 e.map e.inj e.full).mp ys,
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 ..).mp iy⟩
  · rintro ⟨y,ys,iy⟩
    obtain ⟨i',y',iy',ii,rfl⟩:=image_entry_pull_l K ZE.1 e.map e.inj e.full iy
    obtain rfl:=e.inj ii
    exact ⟨y',(image_successor_iff_l K ZE.1 e.map e.inj e.full).mpr ys,iy'⟩

include Z ZE in
theorem zhu_cert_trace_bits_image {w R F b X:M.Domain}
    (old:ZhuCertTraceBits (M:=M) w R F b X):
    ZhuCertTraceBits (M:=E) (e.map w) (e.map R) (e.map F) (e.map b) (e.map X):=by
  intro a
  constructor
  · intro ax
    obtain ⟨r,rx,rfl⟩:=(e.full X a).mp ax
    obtain ⟨rr,i,iw,ir,ip⟩:=(old r).mp rx
    exact ⟨e.mem.mpr rr,e.map i,e.mem.mpr iw,
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 ..).mp ir,
      (zhu_binary_positive_image Z ZE e).mp ip⟩
  · rintro ⟨ar,i,iw,ir,ip⟩
    obtain ⟨r,rr,rfl⟩:=(e.full R a).mp ar
    obtain ⟨n,nw,rfl⟩:=(e.full w i).mp iw
    exact e.mem.mpr ((old r).mpr ⟨rr,n,nw,
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 ..).mpr ir,
      (zhu_binary_positive_image Z ZE e).mpr ip⟩)

theorem zhu_cert_trace_bits_congr {w R F F' b X:M.Domain}
    (eq:∀i x,Rd_entry_d i x F↔Rd_entry_d i x F')
    (old:ZhuCertTraceBits (M:=M) w R F b X):
    ZhuCertTraceBits (M:=M) w R F' b X:=fun x=>(old x).trans
      (and_congr Iff.rfl (exists_congr fun i=>and_congr Iff.rfl (and_congr (eq i x) Iff.rfl)))

#print axioms zhu_binary_positive_image
#print axioms zhu_cert_trace_bits_image
#print axioms zhu_cert_trace_bits_congr
end UltimateL.RouteCol
