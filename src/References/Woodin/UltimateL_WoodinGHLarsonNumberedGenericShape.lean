import UltimateL_WoodinGHLarsonExactDigitRows

/-! A control interface for the §9.1 shape of the very same numbered
code used by the §9.3 game and the point-value equivalence. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure GhLarsonGenericStructure (w X P Q B τ : M.Domain) : Prop where
  shape : GhLarsonForcingShape w X P Q B τ
  indexed : M.IsSetFunction J B
  digitRows : ∀ n, M.mem n w → ∃ i C, GhLarsonExactDigitRow w B τ i C n
  realizes : ∀ G, GhLarsonFilterOn P Q B X G → ∃ x, Fn0_d w w x ∧ GhLarsonValueOn w τ G x

include Z in
theorem gh_larson_numbered_generic_structure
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
    (gBound : ∀ k R, Rd_entry_d k R G → M.IsSetRelationOn J R X)
    (S : GhLarsonAtomLabels Z w T F pc bc oc hc)
    (code : GhLarsonDecodedAtoms w X G F pc bc oc hc P I Q B τ W')
    (good : M.mem Good U)
    (pf : Fn0_d D PSpace PL) (qf : Fn0_d D QSpace QL)
    (bf : Fn0_d D BSpace BL) (tf : Fn0_d D TSpace TL)
    (lf : Fn0_d Index LSpace L)
    (index : ∀ j, M.mem j Index ↔ ∃ d, M.mem d D ∧ ∃ k, M.mem k w ∧ KPair_d M j d k)
    (raw : GhLarsonIndexedReads w F pc bc oc hc V PL QL BL TL L)
    (fromCode : ∀ d, M.mem d Good → ∀ A P' Q' B' τ',
      Rd_entry_d d A V → Rd_entry_d d P' PL → Rd_entry_d d Q' QL →
      Rd_entry_d d B' BL → Rd_entry_d d τ' TL →
      GhLarsonForcingShape w A P' Q' B' τ' ∧ M.IsSetFunction J B' ∧
        ∀ n, M.mem n w → ∃ i C, GhLarsonExactDigitRow w B' τ' i C n) :
    GhLarsonGenericStructure Z w X P Q B τ := by
  let base := ultra.1.base_l
  have glob k a b (h : GhSliceGlobalRel G k a b) : M.mem a X ∧ M.mem b X := by
    obtain ⟨R,kr,ab⟩ := h
    exact (gBound k R kr).2 a b ab
  have fetch d (dg : M.mem d Good) :
      ∃ P' Q' B' τ', Rd_entry_d d P' PL ∧ Rd_entry_d d Q' QL ∧
        Rd_entry_d d B' BL ∧ Rd_entry_d d τ' TL := by
    have dd := base.bounds Good good d dg
    obtain ⟨P',_,dp⟩ := pf.2.1 d dd
    obtain ⟨Q',_,dq⟩ := qf.2.1 d dd
    obtain ⟨B',_,db⟩ := bf.2.1 d dd
    obtain ⟨τ',_,dt⟩ := tf.2.1 d dd
    exact ⟨P',Q',B',τ',dp,dq,db,dt⟩
  have inside d A P' Q' B' τ' (dA : Rd_entry_d d A V) (dp : Rd_entry_d d P' PL)
      (dq : Rd_entry_d d Q' QL) (db : Rd_entry_d d B' BL) (dt : Rd_entry_d d τ' TL) :
      ∀ k a b, GhSliceLocalRel L d k a b → M.mem a A ∧ M.mem b A := by
    rintro k a b ⟨j,R,jk,jr,ab⟩
    obtain ⟨d',_,k',kw,jk'⟩ := (index j).mp (lf.bound_l jr).1
    obtain ⟨rfl,rfl⟩ := J.injective jk jk'
    obtain ⟨aa,ba,_⟩ := (raw d k A P' Q' B' τ' kw dA dp dq db dt a b).mp ⟨j,R,jk,jr,ab⟩
    exact ⟨aa,ba⟩
  have atoms := gh_larson_quotient_forcing_shape Z base ultra.2.1 bounds ords qdata fns admit atom glob S good (by
    intro d dg A dA
    obtain ⟨P',Q',B',τ',dp,dq,db,dt⟩ := fetch d dg
    obtain ⟨shape,bfn,_⟩ := fromCode d dg A P' Q' B' τ' dA dp dq db dt
    exact gh_larson_atomic_of_forcing_shape Z S raw (inside d A P' Q' B' τ' dA dp dq db dt)
      dA dp dq db dt bfn shape)
  have shape := gh_larson_decoded_forcing_shape Z S code atoms
  have rows := gh_larson_quotient_exact_digit_rows Z hw ultra cc bounds ords qdata fns admit atom S code good (by
    intro d dg n nw
    obtain ⟨A,_,dA⟩ := bounds.functions.2.1 d (base.bounds Good good d dg)
    obtain ⟨P',Q',B',τ',dp,dq,db,dt⟩ := fetch d dg
    obtain ⟨shape,bfn,dr⟩ := fromCode d dg A P' Q' B' τ' dA dp dq db dt
    obtain ⟨i,C,dr⟩ := dr n nw
    have view := gh_larson_local_atomic_view Z S raw dA dp dq db dt shape.condition bfn
      (fun p n m h => (shape.nameBound p n m h).2)
    exact ⟨A,i,dA,shape.index i C dr.1,
      gh_larson_local_exact_atom_row Z S view (inside d A P' Q' B' τ' dA dp dq db dt)
        (shape.index i C dr.1) nw dr⟩)
  exact ⟨shape,(fn0_function_l K code.dense).1,rows,fun g hg => gh_larson_generic_reads_real Z shape rows hg⟩

#print axioms gh_larson_numbered_generic_structure
end UltimateL.Intro.RankMarker
