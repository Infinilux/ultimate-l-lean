import UBScaleComparisonTable
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive Pmax
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
include Z in
theorem scale_encode_exists {w f g x y : M.Domain} (hw : M.IsOmega w)
    (idx : Kc_index_d I w f g) (xf : Fn0_d w w x) (yf : Fn0_d w w y) :
    ∃ r, ScaleDecode w f g r x y := by
  let of := hw.isOrdinal K
  obtainₛ (point) r,rf,read := ⟪i ∈ w ↦ v ∈ w |
    ∃ a ∈ w, ∃ b ∈ w, rd_entry0_sat_l(i,a,x) ∧ rd_entry0_sat_l(i,b,y) ∧
      rd_entry0_sat_l(v,a,f) ∧ rd_entry0_sat_l(v,b,g)⟫ using I
  case value =>
    intro i iw
    obtain ⟨a,aw,ia⟩ := xf.2.1 i iw
    obtain ⟨b,bw,ib⟩ := yf.2.1 i iw
    obtain ⟨v,pair⟩ := oc_pair_exists_l I Z (of.mem aw) (of.mem bw)
    have vw := oc_pair_natural_l I Z hw aw bw pair
    have vf := (idx.read v a b).mpr ⟨aw,bw,pair⟩
    refine ⟨v,vw,⟨a,aw,b,bw,ia,ib,vf.1,vf.2⟩,?_⟩
    rintro z ⟨a',_,b',_,ia',ib',af,bg⟩
    have eqA := (fn0_function_l K xf).1.2 i a a' ia ia'
    have eqB := (fn0_function_l K yf).1.2 i b b' ib ib'
    exact oc_pair_unique_l I Z pair ((idx.read z a b).mp ⟨eqA.symm ▸ af,eqB.symm ▸ bg⟩).2.2
  refine ⟨r,fn0_of_function_l K rf,xf,yf,?_⟩
  intro i iw z zw a aw b bw iz za zb
  obtain ⟨_,a',_,b',_,ia',ib',af,bg⟩ := (read i z).mp iz
  have ae := (fn0_function_l K idx.fst).1.2 z a' a af za
  have be := (fn0_function_l K idx.snd).1.2 z b' b bg zb
  exact ⟨ae ▸ ia',be ▸ ib'⟩

/-- Full native scale certificate. The actual norm-function graph
and the actual comparison-set sequence live in the same object model.
Each comparison set has the ordinary UB tree property. -/
structure ActualUBOrdinalScale (w R B Λ Y F T f g D η G P Cmp : M.Domain) : Prop where
  omega : M.IsOmega w
  ordinalAlphabet : M.IsOrdinal Λ
  alphabet : M.IsCartesianProduct I Y w Λ
  words : Fseq_space_d I w Y F
  sourceTree : Tree_d F T
  realPairing : Kc_index_d I w f g
  projects : ∀ x, Fn0_d w w x → (Tp_projection_d I w w Y F T x ↔ M.mem x B)
  normDomain : M.IsCartesianProduct I D w B
  normBound : M.IsOrdinal η
  normFunction : M.IsSetFunctionFromTo I G D η
  normRead : ∀ u a, Rd_entry_d u a G ↔ M.mem u D ∧ IndexedNorm Z w Λ Y F T u a
  comparisonPower : M.IsPowerSetOf P R
  comparisonTable : M.IsSetFunctionFromTo I Cmp w P
  comparisonsUB : ∀ n A, Rd_entry_d n A Cmp → AllTreeTests Z w A
  comparisonRead : ∀ n A, Rd_entry_d n A Cmp → ∀ r x y, ScaleDecode w f g r x y →
    (M.mem r A ↔ ScaleComparison Z w Λ Y F T n x y)
  rankComparison : ∀ n, M.mem n w → ∀ x y a b, NormValue Z w Λ Y F T n x a →
    NormValue Z w Λ Y F T n y b → (ScaleComparison Z w Λ Y F T n x y ↔ a=b ∨ M.mem a b)
  limit : ∀ A x, Fn0_d w B A → Fn0_d w w x →
    (∀ n, M.mem n w → ∃ m, M.mem m w ∧ ∀ i, M.mem i w → ¬ M.mem i m →
      ∀ y, Rd_entry_d i y A → PrefixAgreement n w x y) →
    (∀ n, M.mem n w → ∃ m, M.mem m w ∧
      ∀ i, M.mem i w → ¬ M.mem i m → ∀ j, M.mem j w → ¬ M.mem j m →
        ∀ y z a b, Rd_entry_d i y A → Rd_entry_d j z A →
          NormValue Z w Λ Y F T n y a → NormValue Z w Λ Y F T n z b → a=b) →
    M.mem x B ∧ ∀ n, M.mem n w → ∃ m, M.mem m w ∧
      ∀ i, M.mem i w → ¬ M.mem i m → ∀ y a b, Rd_entry_d i y A →
        NormValue Z w Λ Y F T n x a → NormValue Z w Λ Y F T n y b →
        (a=b ∨ M.mem a b)

set_option maxHeartbeats 6000000 in
/-- Steel source scale: actual UB set B, proper class Woodins, and
external countability of the object ZFC model yield a full actual
ordinal-valued scale, with all comparison sets universally Baire.
No assumed homogeneity, source-scale, correct-hull or scale-limit
axiom. No assertion of AD+ inside a particular principal L(A,R). -/
theorem ub_source_scale_l (C : M.Models ZFC) {w R B : M.Domain}
    (pc : Wd_proper_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))))
    (real : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) w R)
    (sub : M.MemberSubset B R)
    (count : ∃ host : Nat → M.Domain, Function.Surjective host)
    (tree : AllTreeTests (ZFC.models_zf_l C) w B) :
    ∃ Λ Y F T f g D η G P Cmp, ActualUBOrdinalScale (ZFC.models_zf_l C) w R B Λ Y F T f g D η G P Cmp := by
  let Z := ZFC.models_zf_l C
  let hw := real.1
  obtain ⟨Λ,Y,F,T,f,g,oΛ,pair,fs,tr,idx,proj,source⟩ := ub_source_least_comparisons_l C pc real count tree
  have realB y (yB : M.mem y B) := fn0_of_function_l (ZF.modelsKP Z) ((real.2 y).mp (sub y yB))
  obtain ⟨D,η,G,dProd,oη,gf,gread⟩ := actual_norm_graph Z hw oΛ pair fs
    (fun y yB=>(proj y (realB y yB)).mpr yB)
  obtain ⟨P,Cmp,pow,cmpFn,cmpRead⟩ := actual_ub_comparison_table Z real idx source
  exact ⟨Λ,Y,F,T,f,g,D,η,G,P,Cmp,hw,oΛ,pair,fs,tr,idx,proj,dProd,oη,gf,gread,pow,cmpFn,
    fun n A nA=>(cmpRead n A nA).1,
    fun n A nA=>(cmpRead n A nA).2,
    fun n nw x y a b na nb=>norm_values_read Z hw oΛ nw pair na nb,
    fun A x seq fx conv stable=>actual_ordinary_scale_limit Z hw oΛ pair fs proj realB seq fx conv stable⟩

#print axioms scale_encode_exists
#print axioms ub_source_scale_l
end UltimateL.HODSeat.UBScaleSource
