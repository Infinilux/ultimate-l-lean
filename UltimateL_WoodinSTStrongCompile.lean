import UltimateL_WoodinSTCleanDecode

/-! The actual numbered-family construction, as in GHLarsonNumberedStrong,
now with a single set of atom labels for all rows and a functional
first-order specification of the literal output fields. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


set_option maxHeartbeats 3400000 in
set_predicate GhSTCompiled / ghSTCompiled_m (w D U κ F pc bc oc hc V PL QL BL TL X P Q B τ) in M using Z, Z.1, J :=
  ⟪∃ q G, GhSTAddress(κ,D,U,V,X,q) ∧
      GhSTAtomChart(w,F,pc,bc,oc,hc,V,PL,QL,BL,TL,U,X,q,G) ∧
        GhSTDecode(w,X,G,F,pc,bc,oc,hc,P,Q,B,τ)⟫

theorem gh_st_compiled_unique {w D U κ T F pc bc oc hc V PL QL BL TL X P Q B τ X' P' Q' B' τ' : M.Domain}
    (labels : GhLarsonAtomLabels Z w T F pc bc oc hc)
    (h : GhSTCompiled Z w D U κ F pc bc oc hc V PL QL BL TL X P Q B τ)
    (k : GhSTCompiled Z w D U κ F pc bc oc hc V PL QL BL TL X' P' Q' B' τ') :
    X=X' ∧ P=P' ∧ Q=Q' ∧ B=B' ∧ τ=τ' := by
  obtain ⟨_,_,a,g,d⟩ := h
  obtain ⟨_,_,a',g',d'⟩ := k
  obtain ⟨rfl,rfl⟩ := gh_st_address_unique Z a a'
  exact ⟨rfl,gh_st_decode_unique Z labels.pcMem labels.bcMem labels.ocMem labels.hcMem d d'
    (gh_st_atom_agree g g')⟩

#print axioms gh_st_compiled_unique

set_option maxHeartbeats 3600000 in
theorem gh_st_strong_compile
    {w D U κ z VSpace PSpace QSpace BSpace TSpace V PL QL BL TL Good E T F pc bc oc hc : M.Domain}
    (labels : GhLarsonAtomLabels Z w T F pc bc oc hc)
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
    ∃ H₀ X q₀ Hs O Runs S P Q B τ,
      (∀ f, M.mem f H₀ ↔ Fn0_d D κ f ∧ GhVarAddressEvery (M:=M) D V f) ∧
      GhVarOrdinalAddress Z D U κ H₀ X q₀ ∧
      GhSTCompiled Z w D U κ F pc bc oc hc V PL QL BL TL X P Q B τ ∧
      GhLarsonStrongCodeOutput Z w X Hs O Runs S P Q B τ E := by
  obtain ⟨H₀,H,X,q₀,q,read0,read,addr0,addr,_⟩ :=
    gh_var_address_quotients Z hw dc cc ultra ord bounds
  obtain ⟨_,_,L,lf,index,raw⟩ :=
    gh_larson_encode_indexed_atoms Z w F pc bc oc hc bounds.functions pf qf bf tf bounds.bound
  obtain ⟨_,G,_,_,atom⟩ :=
    gh_var_atomic_chart Z (L:=L) w ultra.1.base_l addr (fun f fh => ((read f).mp fh).1)
  obtain ⟨P,_,Q,B,τ,_,code,clean⟩ := gh_st_clean_decode Z w X G F pc bc oc hc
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
  exact ⟨H₀,X,q₀,Hs,O,Runs,S,P,Q,B,τ,read0,addr0,
    ⟨q,G,gh_st_address_intro Z read addr,
      gh_st_atom_chart Z ultra.1.base_l addr bounds.functions pf qf bf tf raw atom,clean⟩,
    addr.ordinal,arena,hs,runs,(fun i io => ((os i).mp io).1),parity,bfn,
    (fun p i a da => ((code.digit p i a).mp da).2.2.1),ss,noII,exact'⟩

#print axioms gh_st_strong_compile
end UltimateL.Intro.RankMarker
