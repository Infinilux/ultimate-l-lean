import ColumnLCFDSelectorDeckMetadata
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- The three simultaneous parameters are OD from the same good
position. Coding them uses only that position's determinacy, not three
new strategic moves. -/
theorem local_joint_good_codes {S w R x d q p T0:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    (no:Good 1 S w d T0 p) (space:Fseq_space_d I w w T0)
    {v B T κ F G P a b t u U h E1 E2:(hb_model_l Z q).Domain}
    (vw:v.val=w) (dd:B.val=d) (tt:T.val=T0)
    (br:Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (finite:Fseq_space_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v v T)
    (od:Ob_d p κ.val∧Ob_d p F.val∧Ob_d p G.val∧Ob_d p U.val∧Ob_d p a.val∧
      Ob_d p h.val∧Ob_d p E1.val∧Ob_d p E2.val)
    (oκ:(hb_model_l Z q).IsOrdinal κ)
    (hf:(hb_model_l Z q).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) h κ κ)
    (s1:(hb_model_l Z q).MemberSubset E1 κ) (s2:(hb_model_l Z q).MemberSubset E2 κ)
    (ff:(hb_model_l Z q).IsSetFunction (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) F)
    (onto:∀i,(hb_model_l Z q).mem i κ→∃y,(hb_model_l Z q).mem y B∧Rd_entry_d y i F)
    (gc:VpPairNorm (hb_model_zf_l Z q) v B κ F G)
    (resp:GhResponses (M:=hb_model_l Z q) v B P)
    (tags:GhTags (M:=hb_model_l Z q) B a b t u)
    (prog:GhPrograms (hb_model_zf_l Z q) v B κ G P a b t u U):
    let H:=hb_model_l Z q
    let W:=hb_model_zf_l Z q
    let C:=hb_model_zfc_l Z q
    ∃B0 B1 B2 e0 e1 e2:H.Domain,
      H.mem e0 B∧H.mem e1 B∧H.mem e2 B∧
      LCFunctionTest C v B κ F h B0∧VpBitTest W v B κ F a E1 B1∧VpBitTest W v B κ F a E2 B2∧
      GhSafe (M:=H) B U B0 e0∧GhSafe (M:=H) B U B1 e1∧GhSafe (M:=H) B U B2 e2∧
      (∀i,H.mem i κ→GhMeets (M:=H) B G U e0 i)∧
      (∀i,H.mem i κ→GhMeets (M:=H) B G U e1 i)∧
      (∀i,H.mem i κ→GhMeets (M:=H) B G U e2 i):=by
  intro H W C
  obtain ⟨ko,fo,go,uo,ao,ho,eO1,eO2⟩:=od
  obtain ⟨B0,e0,e0r,t0,s0,h0,_⟩:=local_signed_function_code Z real ord xr deg pair so do' no space vw dd tt br finite
    ⟨ko,fo,go,uo,ho⟩ oκ hf ff onto gc resp tags prog
  obtain ⟨B1,e1,e1r,t1,s1',h1,_⟩:=local_signed_subset_code Z real ord xr deg pair so do' no space vw dd tt br finite
    ⟨ko,fo,go,uo,ao,eO1⟩ oκ s1 ff onto gc resp tags prog
  obtain ⟨B2,e2,e2r,t2,s2',h2,_⟩:=local_signed_subset_code Z real ord xr deg pair so do' no space vw dd tt br finite
    ⟨ko,fo,go,uo,ao,eO2⟩ oκ s2 ff onto gc resp tags prog
  exact ⟨B0,B1,B2,e0,e1,e2,e0r,e1r,e2r,t0,t1,t2,s0,s1',s2',h0,h1,h2⟩

#print axioms local_joint_good_codes
end UltimateL.RouteCol.LCFD
