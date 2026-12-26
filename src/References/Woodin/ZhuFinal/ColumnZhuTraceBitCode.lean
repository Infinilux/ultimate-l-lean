import ColumnZhuGroundTraceCode
import ColumnCollapseSubsetCode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000
include Z in

/-- Zhu p8. The effective enumeration is an actual set of pairs in
the relative constructible model. Its domain may be partial and may
include outputs that are not old reals. A real code in the SAME relative
model gives the exact A-trace for every old real enumerated. -/
theorem zhu_trace_bit_code {w S r T a E:M.Domain}
    (hw:M.IsOmega w) (seed:Seed (M:=M) S r T)
    (aT:La_d T a) (eT:La_d T E):
    ∃b,La_d T b∧Fn0_d w w b∧
      ∀i,M.mem i w→(BinaryPositive (M:=M) b i ↔ ∃y,Rd_entry_d i y E∧M.mem y a):=by
  let W:=relativeModel Z T
  let ZW:=la_model_zf_l T Z seed.transitive
  let e:FullMap W M:=⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let w0:W.Domain:=⟨w,la_ordinal_l T (ZF.models_kpi_l Z) seed.transitive (hw.isOrdinal K)⟩
  let a0:W.Domain:=⟨a,aT⟩
  let E0:W.Domain:=⟨E,eT⟩
  have hw0:W.IsOmega w0:=la_omega_l T Z seed.transitive hw
  obtain ⟨b,bb,read⟩:=preimage_binary ZW Z e (g:=E0) (a:=a0) hw0
  exact ⟨b.val,b.property,(rq_fn_image_l ZW Z e.map e.inj e.full w0 w0 b).mp bb.1,read⟩

theorem zhu_trace_bit_old_read {w E a b:M.Domain}
    (read:∀i,M.mem i w→(BinaryPositive (M:=M) b i ↔ ∃y,Rd_entry_d i y E∧M.mem y a))
    (uniq:∀i y t,Rd_entry_d i y E→Rd_entry_d i t E→y=t)
    {i y:M.Domain}(iw:M.mem i w)(iy:Rd_entry_d i y E):
    BinaryPositive (M:=M) b i ↔ M.mem y a:=by
  refine (read i iw).trans ⟨?_,fun ya=>⟨y,iy,ya⟩⟩
  rintro ⟨z,iz,za⟩
  exact (uniq i z y iz iy) ▸ za

theorem zhu_trace_bit_unique_old {w E a a' b:M.Domain}
    (read:∀i,M.mem i w→(BinaryPositive (M:=M) b i ↔ ∃y,Rd_entry_d i y E∧M.mem y a))
    (read':∀i,M.mem i w→(BinaryPositive (M:=M) b i ↔ ∃y,Rd_entry_d i y E∧M.mem y a'))
    (uniq:∀i y t,Rd_entry_d i y E→Rd_entry_d i t E→y=t)
    {y:M.Domain} (old:∃i,M.mem i w∧Rd_entry_d i y E):
    M.mem y a ↔ M.mem y a':=by
  obtain ⟨i,iw,iy⟩:=old
  exact (zhu_trace_bit_old_read read uniq iw iy).symm.trans (zhu_trace_bit_old_read read' uniq iw iy)

#print axioms zhu_trace_bit_code
#print axioms zhu_trace_bit_old_read
#print axioms zhu_trace_bit_unique_old
end UltimateL.RouteCol
