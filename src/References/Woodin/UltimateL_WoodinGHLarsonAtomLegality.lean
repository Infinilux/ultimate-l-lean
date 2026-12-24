import UltimateL_WoodinGHLarsonAtomLabels
import UltimateL_WoodinGHLarsonAtomicQuotient

/-! The literal play arena is the union of ordinary condition labels
and indexed dense labels. Prove both directions in the native
ultrafilter quotient; an overlarge bound is not substituted. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_larson_local_labels_cover
    {w T F pc bc oc hc V PL QL BL TL L d A P Q B τ : M.Domain}
    (S : GhLarsonAtomLabels Z w T F pc bc oc hc)
    (raw : GhLarsonIndexedReads w F pc bc oc hc V PL QL BL TL L)
    (dA : Rd_entry_d d A V) (dP : Rd_entry_d d P PL) (dQ : Rd_entry_d d Q QL)
    (dB : Rd_entry_d d B BL) (dt : Rd_entry_d d τ TL)
    (cover : ∀ a, M.mem a A → GhLarsonLegalLabel P B a) :
    ∀ a, M.mem a A → GhSliceLocalRel L d pc a a ∨ GhSliceLocalRel L d bc a a := by
  intro a aa
  rcases cover a aa with ha | ha
  · apply Or.inl
    exact (raw d pc A P Q B τ S.pcMem dA dP dQ dB dt a a).mpr
      ⟨aa,aa,(GhLarsonAtomLabels.raw_condition Z S).mpr ⟨rfl,ha⟩⟩
  · apply Or.inr
    exact (raw d bc A P Q B τ S.bcMem dA dP dQ dB dt a a).mpr
      ⟨aa,aa,(GhLarsonAtomLabels.raw_index Z S).mpr ⟨rfl,ha⟩⟩

include Z in
theorem gh_larson_decoded_exact_arena
    {w D U κ V H X q G L Good F pc bc oc hc P I Q B τ W : M.Domain}
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U)
    (qdata : GhVarOrdinalAddress Z D U κ H X q)
    (supported : ∀ f, M.mem f H → GhVarAddressLarge (M:=M) U V f)
    (atom : ∀ k, M.mem k w → ∀ f g a b, Rd_entry_d f a q → Rd_entry_d g b q →
      (GhSliceGlobalRel (M:=M) G k a b ↔ GhVarAtomLarge (M:=M) U L k f g))
    (sym : GhLarsonOrdinalSymbols w pc bc oc hc F)
    (code : GhLarsonDecodedAtoms w X G F pc bc oc hc P I Q B τ W)
    (bu : M.mem Good U)
    (localCover : ∀ d, M.mem d Good → ∀ A p, Rd_entry_d d A V → M.mem p A →
      GhSliceLocalRel L d pc p p ∨ GhSliceLocalRel L d bc p p) :
    ∀ a, M.mem a X ↔ GhLarsonLegalLabel P B a := by
  let base := ultra.1.base_l
  intro a
  constructor
  · intro ax
    obtain ⟨f,fh,fa⟩ := qdata.onto a ax
    obtain ⟨A,au,active⟩ := supported f fh
    obtainₛ Jp,jp := ⟪d ∈ D | GhVarAtomAt(L,pc,f,f,d)⟫
    obtainₛ Jc,jc := ⟪d ∈ D | d ∉ Jp⟫
    obtainₛ Pow,pow := ⟪𝒫(D)⟫
    rcases FilterZF.maximal_decides_d K pow ultra (fun d dp => ((jp d).mp dp).1) jc with pu|cu
    · apply Or.inl
      exact (code.conditions a).mpr ⟨ax,(atom pc sym.p f f a a fa fa).mpr
        ⟨Jp,pu,fun d dp => ((jp d).mp dp).2⟩⟩
    · apply Or.inr
      obtain ⟨T,tu,ta,tb⟩ := base.meet A Good au bu
      obtain ⟨R,ru,rt,rc⟩ := base.meet T Jc tu cu
      apply (code.dense_index ax).mpr
      apply (atom bc sym.b f f a a fa fa).mpr
      refine ⟨R,ru,fun d rd => ?_⟩
      obtain ⟨Y,p,dY,dp,py⟩ := active d (ta d (rt d rd))
      obtain ⟨dd,notp⟩ := (jc d).mp (rc d rd)
      rcases localCover d (tb d (rt d rd)) Y p dY py with lp|lb
      · exact (notp ((jp d).mpr ⟨dd,p,p,dp,dp,lp⟩)).elim
      · exact ⟨p,p,dp,dp,lb⟩
  · rintro (ap | ⟨C,ac⟩)
    · exact ((code.conditions a).mp ap).1
    · exact ((code.indices a).mp ((code.row a C).mp ac).1).1

#print axioms gh_larson_local_labels_cover
#print axioms gh_larson_decoded_exact_arena
end UltimateL.Intro.RankMarker
