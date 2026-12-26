import UBOrdinalRecordDefs
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate PairRelCode / pairRelCode_m (T C) in M using Z, Z.1, I :=
  ⟪∀ c, c ∈ C ↔ ∃ t ∈ T, PairRecord(t,c)⟫
set_predicate LabelRelCode / labelRelCode_m (w T C) in M using Z, Z.1, I :=
  ⟪∀ c, c ∈ C ↔ ∃ t ∈ T, LabelRecord(w,t,c)⟫
set_predicate ResponseRelCode / responseRelCode_m (w T C) in M using Z, Z.1, I :=
  ⟪∀ c, c ∈ C ↔ ∃ t ∈ T, ResponseRecord(w,t,c)⟫

include Z in
theorem pair_rel_code_exists {T : M.Domain}
    (total : ∀ t, M.mem t T → ∃ c, PairRecord Z t c) :
    ∃ C, (∀ c, M.mem c C → M.IsOrdinal c) ∧ PairRelCode Z T C := by
  obtainₛ C,read,F,fn,rf := ⟪t ∈ T ↦ c | PairRecord(t,c)⟫ using I
  case unique => exact fun t _ c d p q=>pair_record_unique Z p q
  exact ⟨C,fun c cc=>by obtain ⟨t,_,a,b,tb,ab⟩ := (read c).mp cc; exact (oc_pair_types_l I Z ab).2.2,read⟩
include Z in
theorem label_rel_code_exists {w T : M.Domain}
    (total : ∀ t, M.mem t T → ∃ c, LabelRecord Z w t c) :
    ∃ C, (∀ c, M.mem c C → M.IsOrdinal c) ∧ LabelRelCode Z w T C := by
  obtainₛ C,read,F,fn,rf := ⟪t ∈ T ↦ c | LabelRecord(w,t,c)⟫ using I
  case unique => exact fun t _ c d p q=>label_record_unique Z p q
  exact ⟨C,fun c cc=>by obtain ⟨t,_,a,s,j,ts,sj,aj⟩ := (read c).mp cc; exact (oc_pair_types_l I Z aj).2.2,read⟩
include Z in
theorem response_rel_code_exists {w T : M.Domain}
    (total : ∀ t, M.mem t T → ∃ c, ResponseRecord Z w t c) :
    ∃ C, (∀ c, M.mem c C → M.IsOrdinal c) ∧ ResponseRelCode Z w T C := by
  obtainₛ C,read,F,fn,rf := ⟪t ∈ T ↦ c | ResponseRecord(w,t,c)⟫ using I
  case unique => exact fun t _ c d p q=>response_record_unique Z p q
  exact ⟨C,fun c cc=>by obtain ⟨t,_,s,j,a,b,k,l,tj,jab,sk,ab,kl⟩ := (read c).mp cc; exact (oc_pair_types_l I Z kl).2.2,read⟩

variable {N : Structure.{v}} (W : N.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include Z W in
theorem pair_record_image (e : FullMap N M) {t c : N.Domain} (p : PairRecord W t c) :
    PairRecord Z (e.map t) (e.map c) := by
  obtain ⟨a,b,tb,ab⟩ := p
  exact ⟨e.map a,e.map b,image_kpair_l e.map e.full tb,oc_pair_image_l W Z e.map e.inj e.full ab⟩
include Z W in
theorem label_record_image (e : FullMap N M) {w t c : N.Domain} (hw : N.IsOmega w)
    (p : LabelRecord W w t c) : LabelRecord Z (e.map w) (e.map t) (e.map c) := by
  obtain ⟨a,s,j,ts,sj,aj⟩ := p
  exact ⟨e.map a,e.map s,e.map j,image_kpair_l e.map e.full ts,oc_seq_image_l W Z e.map e.inj e.full hw sj,
    oc_pair_image_l W Z e.map e.inj e.full aj⟩
include Z W in
theorem response_record_image (e : FullMap N M) {w t c : N.Domain} (hw : N.IsOmega w)
    (p : ResponseRecord W w t c) : ResponseRecord Z (e.map w) (e.map t) (e.map c) := by
  obtain ⟨s,j,a,b,k,l,tj,jab,sk,ab,kl⟩ := p
  exact ⟨e.map s,e.map j,e.map a,e.map b,e.map k,e.map l,image_kpair_l e.map e.full tj,
    image_kpair_l e.map e.full jab,oc_seq_image_l W Z e.map e.inj e.full hw sk,
    oc_pair_image_l W Z e.map e.inj e.full ab,oc_pair_image_l W Z e.map e.inj e.full kl⟩

include Z W in
/-- General exact inverse for a code set under full membership images.
The three actual record types use this once. -/
theorem actual_record_decode (e : FullMap N M) {A C X : N.Domain} {T : M.Domain}
    {R₀ : N.Domain → N.Domain → Prop} {R : M.Domain → M.Domain → Prop}
    (sub : M.MemberSubset T (e.map X))
    (read : ∀ c, M.mem c (e.map C) ↔ ∃ t, M.mem t T ∧ R t c)
    (cut : ∀ t, N.mem t A ↔ N.mem t X ∧ ∃ c, N.mem c C ∧ R₀ t c)
    (img : ∀ t c, R₀ t c → R (e.map t) (e.map c))
    (total : ∀ t, N.mem t X → ∃ c, R₀ t c)
    (inj : ∀ t s c, R t c → R s c → t=s)
    (uniq : ∀ t c d, R t c → R t d → c=d) : e.map A=T := by
  -- Keep the existing public parameter for compatibility.
  have _ := W
  have _ := uniq
  refine Z.1.eq_of_same_members _ _ fun p=>⟨?_,?_⟩
  · intro pa
    obtain ⟨t,ta,rfl⟩ := (e.full A p).mp pa
    obtain ⟨tx,c,cc,tc⟩ := (cut t).mp ta
    obtain ⟨s,st,sc⟩ := (read _).mp (e.mem.mpr cc)
    exact (inj s _ _ sc (img t c tc)) ▸ st
  · intro pT
    obtain ⟨t,tx,rfl⟩ := (e.full X p).mp (sub p pT)
    obtain ⟨c,tc⟩ := total t tx
    have cc := e.mem.mp ((read (e.map c)).mpr ⟨e.map t,pT,img t c tc⟩)
    exact e.mem.mpr ((cut t).mpr ⟨tx,c,cc,tc⟩)

#print axioms pair_rel_code_exists
#print axioms label_rel_code_exists
#print axioms response_rel_code_exists
#print axioms actual_record_decode
end UltimateL.HODSeat.UBScaleSource
