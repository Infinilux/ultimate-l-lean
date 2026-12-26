import UBStrongCodeLocalPayload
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
set_option maxHeartbeats 2300000

/-- Entire concrete local-code meaning is preserved by a total
structural factor injection into the genuine quotient. Both output
translations preserve the literal real, even for dummy labels or
malformed digit keys. -/
theorem vp_actual_iso_decode
    {w R A D V cf C₀ d h a b l z E T Q U Kd S G G₀ t0 t1 t2 t3 t4 t5 k0 C B L zq E' T' v P : M.Domain}
    (hw : M.IsOmega w) (tags : VpSixTags w t0 t1 t2 t3 t4 t5)
    (cfF : M.IsSetFunctionFromTo J cf D C₀) (dd : M.mem d D)
    (hv : M.MemberSubset h V) (payload : VpPortableCode w R A cf d h a b l z E T)
    (kp : M.IsCartesianProduct J Kd w w) (k0d : M.mem k0 Kd)
    (cp : M.IsCartesianProduct J S w Kd) (Gf : M.IsSetFunctionFromTo J G S G₀)
    (rows : ∀ key R t k,Rd_entry_d key R G → KPair_d M key t k →
      VpCodeRow cf D V t k t0 t1 t2 t3 t4 t5 R)
    (fields : VpQFields U G Q Kd t0 t1 t3 t4 t5 k0 C B L E' T')
    (bottom : ∀ q,M.mem q Q → (VpQAtom U G t2 k0 q q ↔ q=zq))
    (iso : VpPartialIso U G d h Q v) (inj : M.IsSetInjectionFromTo J v h Q)
    (range : ∀ q,M.mem q P ↔ VpRange v q) :
    ∀ y,VpGameOutput C B L zq E' T' P y ↔ VpIndexOutput a b l z E T y := by
  have atom t k i j q r (tw : M.mem t w) (kk : M.mem k Kd)
      (iq : Rd_entry_d i q v) (jr : Rd_entry_d j r v) :
      VpQAtom U G t k q r ↔ VpCodeAtom cf d i j t k t0 t1 t2 t3 t4 t5 :=
    vp_quotal_atom_at Z Gf cp rows tw kk dd (hv i (inj.1.input_mem_of_pairMember iq))
      (hv j (inj.1.input_mem_of_pairMember jr)) iso iq jr
  have cond i q (iq : Rd_entry_d i q v) : M.mem i a ↔ M.mem q C := by
    have qq := inj.1.output_mem_of_pairMember iq
    have atomEq := atom t0 k0 i i q q tags.w0 k0d iq iq
    have row := (vp_code_atoms_read Z hw tags cfF (i:=i) (j:=i) (k:=k0) payload.tuple).1
    exact ⟨fun ia=>(fields.cond q).mpr ⟨qq,atomEq.mpr (row.mpr ⟨rfl,ia⟩)⟩,
      fun qc=>(row.mp (atomEq.mp ((fields.cond q).mp qc).2)).2⟩
  have dense i q (iq : Rd_entry_d i q v) : M.mem i b ↔ M.mem q B := by
    have qq := inj.1.output_mem_of_pairMember iq
    have atomEq := atom t1 k0 i i q q tags.w1 k0d iq iq
    have row := (vp_code_atoms_read Z hw tags cfF (i:=i) (j:=i) (k:=k0) payload.tuple).2.1
    exact ⟨fun ib=>(fields.dense q).mpr ⟨qq,atomEq.mpr (row.mpr ⟨rfl,ib⟩)⟩,
      fun qb=>(row.mp (atomEq.mp ((fields.dense q).mp qb).2)).2⟩
  have zero : Rd_entry_d z zq v := by
    obtain ⟨q,qq,zq'⟩ := inj.1.2.2 z (payload.sa z payload.za)
    have atomEq := atom t2 k0 z z q q tags.w2 k0d zq' zq'
    have row := (vp_code_atoms_read Z hw tags cfF (i:=z) (j:=z) (k:=k0) payload.tuple).2.2.1
    exact ((bottom q qq).mp (atomEq.mpr (row.mpr ⟨rfl,rfl⟩))) ▸ zq'
  have order i j q r (iq : Rd_entry_d i q v) (jr : Rd_entry_d j r v)
      (ia : M.mem i a) (ja : M.mem j a) : Rd_entry_d i j l ↔ Rd_entry_d q r L := by
    have atomEq := atom t3 k0 i j q r tags.w3 k0d iq jr
    have row := (vp_code_atoms_read Z hw tags cfF (i:=i) (j:=j) (k:=k0) payload.tuple).2.2.2.1
    exact ⟨fun ij=>(fields.order q r).mpr ⟨inj.1.output_mem_of_pairMember iq,inj.1.output_mem_of_pairMember jr,
      atomEq.mpr (row.mpr ⟨ia,ja,ij⟩)⟩,fun qr=>(row.mp (atomEq.mp ((fields.order q r).mp qr).2.2)).2.2⟩
  have inc i j q r (iq : Rd_entry_d i q v) (jr : Rd_entry_d j r v)
      (ib : M.mem i b) (ja : M.mem j a) : Rd_entry_d i j E ↔ Rd_entry_d q r E' := by
    have atomEq := atom t4 k0 i j q r tags.w4 k0d iq jr
    have row := (vp_code_atoms_read Z hw tags cfF (i:=i) (j:=j) (k:=k0) payload.tuple).2.2.2.2.1
    exact ⟨fun ij=>(fields.incidence q r).mpr ⟨inj.1.output_mem_of_pairMember iq,inj.1.output_mem_of_pairMember jr,
      atomEq.mpr (row.mpr ⟨ib,ja,ij⟩)⟩,fun qr=>(row.mp (atomEq.mp ((fields.incidence q r).mp qr).2.2)).2.2⟩
  have digit i q k (iq : Rd_entry_d i q v) (ia : M.mem i a) :
      Rd_entry_d i k T ↔ Rd_entry_d q k T' := by
    have row := (vp_code_atoms_read Z hw tags cfF (i:=i) (j:=i) (k:=k) payload.tuple).2.2.2.2.2
    constructor
    · intro ik
      obtain ⟨n,m,nw,mw,pair⟩ := payload.digits i k ik
      have kk := (kp k).mpr ⟨n,nw,m,mw,pair⟩
      have atomEq := atom t5 k i i q q tags.w5 kk iq iq
      exact (fields.digits q k).mpr ⟨inj.1.output_mem_of_pairMember iq,kk,atomEq.mpr (row.mpr ⟨rfl,ia,ik⟩)⟩
    · intro qk
      obtain ⟨_,kk,h⟩ := (fields.digits q k).mp qk
      exact (row.mp ((atom t5 k i i q q tags.w5 kk iq iq).mp h)).2.2
  intro y
  exact ⟨vp_induced_output_pullback Z inj payload.sa payload.sb (payload.sa z payload.za)
    range cond dense zero order inc digit payload.bottom,
    vp_induced_output_pushforward Z inj payload.sa payload.sb range cond dense zero order inc digit⟩

#print axioms vp_actual_iso_decode
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
