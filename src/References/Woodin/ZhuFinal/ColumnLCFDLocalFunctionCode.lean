import ColumnLCFDFunctionCode
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- The function part of 5.20: one 1-good actual parameter h:κ→κ
has a real code whose accepted rows correctly read both ranks. -/
theorem local_signed_function_code {S w R x d q p T:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    (no:¬(vp_ambient_failure_at 1).denote (⟨fun i=>[S,w,d,T].get i,fun _=>p⟩:Env M 4) p)
    (space:Fseq_space_d I w w T)
    {v B T' κ F G P a b t u U h:(hb_model_l Z q).Domain}
    (vw:v.val=w) (dd:B.val=d) (tt:T'.val=T)
    (br:Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (finite:Fseq_space_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v v T')
    (od:Ob_d p κ.val∧Ob_d p F.val∧Ob_d p G.val∧Ob_d p U.val∧Ob_d p h.val)
    (oκ:(hb_model_l Z q).IsOrdinal κ)
    (hf:(hb_model_l Z q).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) h κ κ)
    (ff:(hb_model_l Z q).IsSetFunction (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) F)
    (onto:∀i,(hb_model_l Z q).mem i κ→∃y,(hb_model_l Z q).mem y B∧Rd_entry_d y i F)
    (gc:VpPairNorm (hb_model_zf_l Z q) v B κ F G)
    (resp:GhResponses (M:=hb_model_l Z q) v B P)
    (tags:GhTags (M:=hb_model_l Z q) B a b t u)
    (prog:GhPrograms (hb_model_zf_l Z q) v B κ G P a b t u U):
    ∃A e:(hb_model_l Z q).Domain,(hb_model_l Z q).mem e B∧
      LCFunctionTest (hb_model_zfc_l Z q) v B κ F h A∧
      GhSafe (M:=hb_model_l Z q) B U A e∧
      (∀i,(hb_model_l Z q).mem i κ→GhMeets (M:=hb_model_l Z q) B G U e i)∧
      LCDecodedFunction (hb_model_zfc_l Z q) v B κ F U e h:=by
  let N:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  let J:=kp_pair_l (ZF.modelsKP W)
  obtain ⟨ko,fo,go,uo,ho⟩:=od
  obtain ⟨A,ct⟩:=function_test_exists C v B κ F h
  have vo:Ob_d p v.val:=vw.symm ▸ ob_ordinal_l Z p (real.1.isOrdinal K)
  let ψ:UnarySchema 5:=⟨closedₛ lcFunctionTest_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest⟩
  let ρ:Env N 5:=⟨fun i=>[v,B,κ,F,h].get i,fun _=>v⟩
  have Aod:Ob_d p A.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' ψ ρ
      (Fin.cases vo (Fin.cases (dd.symm ▸ do') (Fin.cases ko (Fin.cases fo (Fin.cases ho (fun i=>i.elim0)))))) A
    intro A'
    have sat:ψ.denote ρ A'↔LCFunctionTest C v B κ F h A':=by
      simp only [ψ,schema_eval,lcFunctionTest_sat_l C];rfl
    exact sat.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun r=>(h r).trans (ct r).symm,fun eq=>eq.symm ▸ ct⟩
  have gf r i j (ri:Rd_entry_d r i G) (rj:Rd_entry_d r j G):i=j:=by
    obtain ⟨_,_,y,_,z,_,tr,yi⟩:=(gc.2 r i).mp ri
    obtain ⟨_,_,y',_,z',_,tr',yj⟩:=(gc.2 r j).mp rj
    obtain ⟨rfl,rfl⟩:=gh_split_eq W br.1 tr tr'
    exact ff.2 y i j yi yj
  have gs i (ik:N.mem i κ):∃r,N.mem r B∧Rd_entry_d r i G:=by
    obtain ⟨y,yr,yi⟩:=onto i ik
    obtain ⟨r,rr,tr⟩:=gh_split_pair W br yr yr
    exact ⟨r,rr,(gc.2 r i).mpr ⟨rr,ik,y,yr,y,yr,tr,yi⟩⟩
  obtain ⟨e,er,safe,hits⟩:=local_partial_cover Z real ord xr deg pair so do' no space vw dd tt br finite
    ko go uo Aod oκ gf gs resp tags prog (function_test_hit C br onto hf gc ct)
  exact ⟨A,e,er,ct,safe,hits,function_code_original_decode C br ff hf gc ct safe hits⟩

#print axioms local_signed_function_code
end UltimateL.RouteCol.LCFD
