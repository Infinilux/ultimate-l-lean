import ColumnLCFDBitRestriction
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- One strategically good ordinal subset has a genuine real code in
the literal partial norm interpreter. Both signs are safe and every
fiber is covered. No default-zero completion is introduced. -/
theorem local_signed_subset_code {S w R x d q p T:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    (no:¬(vp_ambient_failure_at 1).denote (⟨fun i=>[S,w,d,T].get i,fun _=>p⟩:Env M 4) p)
    (space:Fseq_space_d I w w T)
    {v B T' κ F G P a b t u U E:(hb_model_l Z q).Domain}
    (vw:v.val=w) (dd:B.val=d) (tt:T'.val=T)
    (br:Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (finite:Fseq_space_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v v T')
    (od:Ob_d p κ.val∧Ob_d p F.val∧Ob_d p G.val∧Ob_d p U.val∧Ob_d p a.val∧Ob_d p E.val)
    (oκ:(hb_model_l Z q).IsOrdinal κ)
    (sub:(hb_model_l Z q).MemberSubset E κ)
    (ff:(hb_model_l Z q).IsSetFunction (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) F)
    (onto:∀i,(hb_model_l Z q).mem i κ→∃y,(hb_model_l Z q).mem y B∧Rd_entry_d y i F)
    (gc:VpPairNorm (hb_model_zf_l Z q) v B κ F G)
    (resp:GhResponses (M:=hb_model_l Z q) v B P)
    (tags:GhTags (M:=hb_model_l Z q) B a b t u)
    (prog:GhPrograms (hb_model_zf_l Z q) v B κ G P a b t u U):
    ∃A e:(hb_model_l Z q).Domain,(hb_model_l Z q).mem e B∧
      VpBitTest (hb_model_zf_l Z q) v B κ F a E A∧
      GhSafe (M:=hb_model_l Z q) B U A e∧
      (∀i,(hb_model_l Z q).mem i κ→GhMeets (M:=hb_model_l Z q) B G U e i)∧
      LCDecodedSubset (hb_model_zfc_l Z q) v B κ F G U a e E:=by
  let N:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  let J:=kp_pair_l (ZF.modelsKP W)
  obtain ⟨ko,fo,go,uo,ao,eo⟩:=od
  obtain ⟨A,ct⟩:=vp_bit_test_exists W v B κ F a E
  have vo:Ob_d p v.val:=vw.symm ▸ ob_ordinal_l Z p (real.1.isOrdinal K)
  let ψ:UnarySchema 6:=⟨closedₛ vpBitTest_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest⟩
  let ρ:Env N 6:=⟨fun i=>[v,B,κ,F,a,E].get i,fun _=>v⟩
  have Aod:Ob_d p A.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' ψ ρ
      (Fin.cases vo (Fin.cases (dd.symm ▸ do') (Fin.cases ko (Fin.cases fo (Fin.cases ao (Fin.cases eo (fun i=>i.elim0))))))) A
    intro A'
    have sat:ψ.denote ρ A'↔VpBitTest W v B κ F a E A':=by
      simp only [ψ,ρ,schema_eval,vpBitTest_sat_l W];rfl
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
  have hit i (ik:N.mem i κ):∃r,N.mem r B∧N.mem r A∧Rd_entry_d r i G:=by
    obtain ⟨y,yr,yi⟩:=onto i ik
    by_cases is:N.mem i E
    · obtain ⟨r,rr,tr⟩:=gh_split_pair W br yr tags.ar
      exact ⟨r,rr,(ct r).mpr ⟨rr,y,yr,a,tags.ar,tr,i,ik,yi,iff_of_true is (fun _=>Iff.rfl)⟩,
        (gc.2 r i).mpr ⟨rr,ik,y,yr,a,tags.ar,tr,yi⟩⟩
    · obtain ⟨r,rr,tr⟩:=gh_split_pair W br yr tags.br
      have neq:¬N.SameMembers b a:=fun h=>tags.ab (W.1.eq_of_same_members _ _ h).symm
      exact ⟨r,rr,(ct r).mpr ⟨rr,y,yr,b,tags.br,tr,i,ik,yi,iff_of_false is neq⟩,
        (gc.2 r i).mpr ⟨rr,ik,y,yr,b,tags.br,tr,yi⟩⟩
  obtain ⟨e,er,safe,hits⟩:=local_partial_cover Z real ord xr deg pair so do' no space vw dd tt br finite
    ko go uo Aod oκ gf gs resp tags prog hit
  exact ⟨A,e,er,ct,safe,hits,bit_code_original_decode C br ff sub gc ct safe hits⟩

#print axioms local_signed_subset_code
end UltimateL.RouteCol.LCFD
