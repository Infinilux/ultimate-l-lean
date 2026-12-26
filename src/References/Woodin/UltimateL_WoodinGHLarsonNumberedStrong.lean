import UltimateL_WoodinGHLarsonAddressAtlas
import UltimateL_WoodinGHLarsonCoordinatePoint
import UltimateL_WoodinGHLarsonAtomLegality
import UltimateL_WoodinGHLarsonAtomLabels

/-! Strong code from actual, uniformly numbered same-model local codes.
The ordinal alphabet is the quotient of the actual local alphabets;
no code numbering or local construction is hidden in a choice oracle. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure GhLarsonNumberedLocal
    (w A P Q B τ E : M.Domain) : Prop where
  conditions : M.MemberSubset P A
  rows : M.IsSetFunction J B
  legal : ∀ a, M.mem a A ↔ GhLarsonLegalLabel P B a
  digits : ∀ p n m, GhLarsonNamePair τ p n m → M.mem n w ∧ M.mem m w
  sound : ∀ F x, Fn0_d w w x → GhLarsonFilterOn P Q B A F →
    GhLarsonValueOn w τ F x → M.mem x E

structure GhLarsonStrongCodeOutput
    (w X Hs O Runs S P Q B τ E : M.Domain) : Prop where
  ordinal : M.IsOrdinal X
  legal : ∀ a, M.mem a X ↔ GhLarsonLegalLabel P B a
  histories : Fseq_space_d J w X Hs
  plays : M.IsFunctionSpace J Runs w X
  turns : M.MemberSubset O w
  parity : Gs_parity_d (M:=M) w O
  denseRows : M.IsSetFunction J B
  digitBound : ∀ p i a, GhLarsonNamePair τ p i a → M.mem a w
  payoff : ∀ y, M.mem y S ↔ M.mem y Runs ∧ GhLarsonSoundRun w P Q B τ E y
  noSecond : ¬ ∃ σ, GhOrdinalWin (M:=M) false w X Hs O Runs S σ
  exact : ∀ y, Fn0_d w w y → (M.mem y E ↔ ∃ F,
    GhLarsonFilterOn P Q B X F ∧ GhLarsonValueOn w τ F y)

include Z in
theorem gh_larson_strong_of_numbered_local_family
    {w D U κ z VSpace PSpace QSpace BSpace TSpace V PL QL BL TL Good E : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (ord : M.IsOrdinal κ) (bounds : GhVarAddressBound (M:=M) D VSpace V κ z)
    (ords : ∀ d A, Rd_entry_d d A V → M.IsOrdinal A)
    (pf : Fn0_d D PSpace PL) (qf : Fn0_d D QSpace QL)
    (bf : Fn0_d D BSpace BL) (tf : Fn0_d D TSpace TL)
    (good : M.mem Good U)
    (countable : ∀ d, M.mem d Good → ∀ A, Rd_entry_d d A V →
      ∃ e, Fn0_d w A e ∧ M.IsSetSurjectiveOnto J e w A)
    (loc : ∀ d, M.mem d Good → ∀ A P Q B τ,
      Rd_entry_d d A V → Rd_entry_d d P PL → Rd_entry_d d Q QL →
      Rd_entry_d d B BL → Rd_entry_d d τ TL → GhLarsonNumberedLocal Z w A P Q B τ E)
    (points : ∀ x, Fn0_d w w x → M.mem x E → ∃ T A, M.mem A U ∧ M.MemberSubset A Good ∧
      ∀ d, M.mem d A → ∀ V' P Q B τ,
      Rd_entry_d d V' V → Rd_entry_d d P PL → Rd_entry_d d Q QL →
      Rd_entry_d d B BL → Rd_entry_d d τ TL → GhLarsonLocalCodePoint (M:=M) V' P Q B τ T x d) :
    ∃ H₀ H X q₀ q Hs O Runs S P Q B τ,
      (∀ f, M.mem f H₀ ↔ Fn0_d D κ f ∧ GhVarAddressEvery (M:=M) D V f) ∧
      GhVarOrdinalAddress Z D U κ H₀ X q₀ ∧ GhVarOrdinalAddress Z D U κ H X q ∧
      GhLarsonStrongCodeOutput Z w X Hs O Runs S P Q B τ E := by
  obtain ⟨H₀,H,X,q₀,q,read0,read,addr0,addr,_⟩ :=
    gh_var_address_quotients Z hw dc cc ultra ord bounds
  obtain ⟨T,F,pc,bc,oc,hc,labels⟩ := gh_larson_atom_labels_exists Z hw
  obtain ⟨_,_,L,lf,index,raw⟩ :=
    gh_larson_encode_indexed_atoms Z w F pc bc oc hc bounds.functions pf qf bf tf bounds.bound
  obtain ⟨_,G,_,_,atom⟩ :=
    gh_var_atomic_chart Z (L:=L) w ultra.1.base_l addr (fun f fh => ((read f).mp fh).1)
  obtain ⟨P,_,Q,B,τ,_,code⟩ := gh_larson_decode_atoms Z w X G F pc bc oc hc
  have symbols := GhLarsonAtomLabels.ordinal_symbols Z labels
  have localView d A P' Q' B' τ' (dg : M.mem d Good)
      (dA : Rd_entry_d d A V) (dp : Rd_entry_d d P' PL) (dq : Rd_entry_d d Q' QL)
      (db : Rd_entry_d d B' BL) (dt : Rd_entry_d d τ' TL) :
      GhLarsonAtomicView (M:=M) w A P' Q' B' τ' pc bc oc hc F (GhSliceLocalRel (M:=M) L d) :=
    let f := loc d dg A P' Q' B' τ' dA dp dq db dt
    gh_larson_local_atomic_view Z labels raw dA dp dq db dt f.conditions f.rows f.digits
  have atlas : GhLarsonForcingAtlas (M:=M) w X V G L Good P Q B τ E pc bc oc hc F := by
    refine ⟨symbols,GhLarsonDecodedAtoms.atomic_view Z code labels.fn,?_⟩
    intro d dg A dA
    have dd := ultra.1.1 Good good d dg
    obtain ⟨P',_,dp⟩ := pf.2.1 d dd
    obtain ⟨Q',_,dq⟩ := qf.2.1 d dd
    obtain ⟨B',_,db⟩ := bf.2.1 d dd
    obtain ⟨τ',_,dt⟩ := tf.2.1 d dd
    exact ⟨P',Q',B',τ',localView d A P' Q' B' τ' dg dA dp dq db dt,
      (loc d dg A P' Q' B' τ' dA dp dq db dt).sound⟩
  obtain ⟨Hs,hs⟩ := ZF.fseq_space_exists_l J Z hw X
  obtain ⟨Runs,runs⟩ := ZF.exists_functionSpace Z J w X
  obtainₛ O,os := ⟪i ∈ w | Gm_even_d(w,i)⟫ using J
  have parity := (gs_parity_iff_l Z hw).mpr
    (fun i iw => (os i).trans (and_iff_right iw))
  have bfn := (fn0_function_l K code.dense).1
  obtain ⟨S,ss,noII,exact'⟩ := gh_larson_strong_from_address_atlas Z hw dc ultra cc
    bounds ords read addr atom (fun i io => ((os i).mp io).1) hs runs parity bfn good countable atlas (by
      intro x xf xe
      obtain ⟨R,C,cu,cg,points'⟩ := points x xf xe
      refine ⟨R,C,cu,fun d dc' => ?_⟩
      have dg := cg d dc'
      have dd := ultra.1.1 Good good d dg
      obtain ⟨A,_,dA⟩ := bounds.functions.2.1 d dd
      obtain ⟨P',_,dp⟩ := pf.2.1 d dd
      obtain ⟨Q',_,dq⟩ := qf.2.1 d dd
      obtain ⟨B',_,db⟩ := bf.2.1 d dd
      obtain ⟨τ',_,dt⟩ := tf.2.1 d dd
      refine gh_larson_atomic_point_of_local_code Z labels xf dA
        (localView d A P' Q' B' τ' dg dA dp dq db dt) ?_
        (points' d dc' A P' Q' B' τ' dA dp dq db dt)
      intro k a b rel
      obtain ⟨j,Row,jk,jr,ab⟩ := rel
      -- Outside the natural index domain there is no row.
      have key := (fn0_function_l K lf).input_mem_of_pairMember jr
      obtain ⟨d',dd',k',kw,jk'⟩ := (index j).mp key
      obtain ⟨rfl,rfl⟩ := J.injective jk jk'
      have read' := (raw d k A P' Q' B' τ' kw dA dp dq db dt a b).mp ⟨j,Row,jk,jr,ab⟩
      exact ⟨read'.1,read'.2.1⟩)
  have arena := gh_larson_decoded_exact_arena Z ultra addr
    (fun f hf => ((read f).mp hf).2) atom symbols code good (by
      intro d dg A p dA pa
      have dd := ultra.1.1 Good good d dg
      obtain ⟨P',_,dp⟩ := pf.2.1 d dd
      obtain ⟨Q',_,dq⟩ := qf.2.1 d dd
      obtain ⟨B',_,db⟩ := bf.2.1 d dd
      obtain ⟨τ',_,dt⟩ := tf.2.1 d dd
      exact gh_larson_local_labels_cover Z labels raw dA dp dq db dt
        (fun a aa => ((loc d dg A P' Q' B' τ' dA dp dq db dt).legal a).mp aa) p pa)
  exact ⟨H₀,H,X,q₀,q,Hs,O,Runs,S,P,Q,B,τ,read0,addr0,addr,
    addr.ordinal,arena,hs,runs,(fun i io => ((os i).mp io).1),parity,bfn,
    (fun p i a da => ((code.digit p i a).mp da).2.2.1),ss,noII,exact'⟩

#print axioms gh_larson_strong_of_numbered_local_family
end UltimateL.Intro.RankMarker
