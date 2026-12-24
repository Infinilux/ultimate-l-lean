import UltimateL_WoodinGHLarsonDigitOppositionQuotient

/-! Complete the §9.1 statement for the very same numbered and decoded
global triple, without choosing a second atomic chart. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_larson_numbered_digit_separation
    {w T D U W V κ z H X q G L Good F pc bc oc hc P I Q B τ W'
       Index LSpace PSpace QSpace BSpace TSpace PL QL BL TL : M.Domain}
    (hw : M.IsOmega w)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (bounds : GhVarAddressBound (M:=M) D W V κ z)
    (ords : ∀ d Y, Rd_entry_d d Y V → M.IsOrdinal Y)
    (qdata : GhVarOrdinalAddress Z D U κ H X q)
    (fns : ∀ f, M.mem f H → Fn0_d D κ f)
    (admit : ∀ f, Fn0_d D κ f → GhVarAddressEvery (M:=M) D V f → M.mem f H)
    (atom : ∀ k, M.mem k w → ∀ f g a b, Rd_entry_d f a q → Rd_entry_d g b q →
      (GhSliceGlobalRel (M:=M) G k a b ↔ GhVarAtomLarge (M:=M) U L k f g))
    (S : GhLarsonAtomLabels Z w T F pc bc oc hc)
    (code : GhLarsonDecodedAtoms w X G F pc bc oc hc P I Q B τ W')
    (glob : GhLarsonGenericStructure Z w X P Q B τ)
    (good : M.mem Good U)
    (pf : Fn0_d D PSpace PL) (qf : Fn0_d D QSpace QL)
    (bf : Fn0_d D BSpace BL) (tf : Fn0_d D TSpace TL)
    (lf : Fn0_d Index LSpace L)
    (index : ∀ j, M.mem j Index ↔ ∃ d, M.mem d D ∧ ∃ k, M.mem k w ∧ KPair_d M j d k)
    (raw : GhLarsonIndexedReads w F pc bc oc hc V PL QL BL TL L)
    (fromCode : ∀ d, M.mem d Good → ∀ A P' Q' B' τ',
      Rd_entry_d d A V → Rd_entry_d d P' PL → Rd_entry_d d Q' QL →
      Rd_entry_d d B' BL → Rd_entry_d d τ' TL →
      GhLarsonGenericStructure Z w A P' Q' B' τ' ∧ GhLarsonDigitSeparation w P' Q' τ') :
    GhLarsonDigitSeparation w P Q τ := by
  refine gh_larson_quotient_digit_separation Z hw ultra cc bounds ords qdata fns admit atom
    S code glob.shape good ?_
  intro d dg A dA
  have dd := ultra.1.1 Good good d dg
  obtain ⟨P',_,dp⟩ := pf.2.1 d dd
  obtain ⟨Q',_,dq⟩ := qf.2.1 d dd
  obtain ⟨B',_,db⟩ := bf.2.1 d dd
  obtain ⟨τ',_,dt⟩ := tf.2.1 d dd
  obtain ⟨c,sep⟩ := fromCode d dg A P' Q' B' τ' dA dp dq db dt
  have view := gh_larson_local_atomic_view Z S raw dA dp dq db dt c.shape.condition c.indexed
    (fun p n m h => (c.shape.nameBound p n m h).2)
  refine gh_larson_atomic_digit_separation Z S view ?_ sep
  rintro k a b ⟨j,R,jk,jr,ab⟩
  obtain ⟨d',_,k',kw,jk'⟩ := (index j).mp (lf.bound_l jr).1
  obtain ⟨rfl,rfl⟩ := J.injective jk jk'
  obtain ⟨aa,ba,_⟩ := (raw d k A P' Q' B' τ' kw dA dp dq db dt a b).mp ⟨j,R,jk,jr,ab⟩
  exact ⟨aa,ba⟩

#print axioms gh_larson_numbered_digit_separation
end UltimateL.Intro.RankMarker
