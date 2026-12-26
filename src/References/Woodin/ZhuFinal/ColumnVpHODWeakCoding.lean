import ColumnVpHODCover
import UltimateL_WoodinGHMoschovakis
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge
open UltimateL.Intro.RankMarker UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate VpPairNorm / vpPairNorm_m (w R θ F G) in M using Z,Z.1,I :=
  ⟪(∀s∈G,∃r i,kpair0_sat_l(s,r,i))∧∀r i,rd_entry0_sat_l(r,i,G)↔r∈R∧i∈θ∧
    ∃x∈R,∃y∈R,GhSplit(w,r,x,y)∧rd_entry0_sat_l(x,i,F)⟫
set_predicate VpBitTest / vpBitTest_m (w R θ F a S A) in M using Z,Z.1,I :=
  ⟪∀r,r∈A↔r∈R∧∃x∈R,∃y∈R,GhSplit(w,r,x,y)∧
    ∃i∈θ,rd_entry0_sat_l(x,i,F)∧(i∈S↔y=a)⟫

theorem vp_pair_norm_exists (w R θ F : M.Domain) : ∃G,VpPairNorm Z w R θ F G := by
  obtainₛ V,vr := ⟪R ∪ θ⟫
  obtainₛ G,gf,gr := ⟪r,i∈V | r∈R∧i∈θ∧∃x∈R,∃y∈R,GhSplit(w,r,x,y)∧rd_entry0_sat_l(x,i,F)⟫ using I
  refine ⟨G,gf.1,?_⟩
  intro r i
  exact (gr r i).trans ⟨fun h=>h.2.2,fun h=>⟨(vr r).mpr (.inl h.1),(vr i).mpr (.inr h.2.1),h⟩⟩

theorem vp_bit_test_exists (w R θ F a S : M.Domain) : ∃A,VpBitTest Z w R θ F a S A := by
  obtainₛ A,ar := ⟪r∈R | ∃x∈R,∃y∈R,GhSplit(w,r,x,y)∧∃i∈θ,rd_entry0_sat_l(x,i,F)∧(i∈S↔y=a)⟫
  refine ⟨A,fun r=>(ar r).trans ?_⟩
  exact and_congr_right fun _=>exists_congr fun x=>and_congr_right fun _=>exists_congr fun y=>and_congr_right fun _=>
    and_congr_right fun _=>exists_congr fun i=>and_congr_right fun _=>and_congr_right fun _=>
    iff_congr Iff.rfl ⟨fun eq=>eq ▸ fun _=>Iff.rfl,fun h=>Z.1.eq_of_same_members _ _ h⟩

theorem vp_hod_weak_coding_od {S w R x d q p T : M.Domain}
    (real : Baire_d I w R) (ord : ∀a,M.mem a S→M.IsOrdinal a)
    (xr : M.mem x R) (deg : RelDegree R S x d) (pair : KPair_d M q S x)
    (so : Ob_d p S) (do' : Ob_d p d)
    (no : ¬(vp_ambient_failure_at 1).denote (⟨fun i=>[S,w,d,T].get i,fun _=>p⟩ : Env M 4) p)
    (space : Fseq_space_d I w w T)
    (v B T' θ F : (hb_model_l Z q).Domain)
    (vw : v.val=w) (dd : B.val=d) (tt : T'.val=T)
    (br : Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v v T')
    (to' : Ob_d p θ.val) (fo : Ob_d p F.val)
    (ords : (hb_model_l Z q).IsOrdinal θ)
    (ff : (hb_model_l Z q).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) F B θ)
    (fs : (hb_model_l Z q).IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) F B θ) :
    let H := hb_model_l Z q
    let W := hb_model_zf_l Z q
    ∃U a : H.Domain,∀A : H.Domain,H.MemberSubset A θ→Ob_d p A.val→
      ∃c,H.mem c B∧∀i,H.mem i θ→
      (H.mem i A↔∃r,H.mem r B∧Rd_entry_d c r U∧∃y,H.mem y B∧GhSplit W v r y a∧Rd_entry_d y i F) := by
  intro H W
  let J := kp_pair_l (ZF.modelsKP W)
  have vo : Ob_d p v.val := vw.symm ▸ ob_ordinal_l Z p (real.1.isOrdinal K)
  have bo : Ob_d p B.val := dd.symm ▸ do'
  obtain ⟨G,gc⟩ := vp_pair_norm_exists W v B θ F
  let φG : UnarySchema 4 := ⟨closedₛ vpPairNorm_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ηG : Env H 4 := ⟨fun i=>[v,B,θ,F].get i,fun _=>G⟩
  have go : Ob_d p G.val := by
    refine vp_hod_unique_od Z real ord xr deg pair so do' φG ηG ?_ G ?_
    · exact Fin.cases vo (Fin.cases bo (Fin.cases to' (Fin.cases fo (fun i=>i.elim0))))
    · intro G'
      have read : φG.denote ηG G'↔VpPairNorm W v B θ F G' := by
        simp only [φG,schema_eval,vpPairNorm_sat_l W]; rfl
      exact read.trans ⟨fun h=>vp_graph_eq_of_read W h.1 gc.1 (fun r i=>(h.2 r i).trans (gc.2 r i).symm),fun eq=>eq.symm ▸ gc⟩
  have gfn r i j (ri : Rd_entry_d r i G) (rj : Rd_entry_d r j G) : i=j := by
    obtain ⟨_,_,y,_,z,_,tr,yi⟩ := (gc.2 r i).mp ri
    obtain ⟨_,_,y',_,z',_,tr',yj⟩ := (gc.2 r j).mp rj
    obtain ⟨rfl,rfl⟩ := gh_split_eq W br.1 tr tr'
    exact ff.1.2 y i j yi yj
  have gsurj i (it : H.mem i θ) : ∃r,H.mem r B∧Rd_entry_d r i G := by
    obtain ⟨x',xb,xi⟩ := fs i it
    obtain ⟨r,rb,tr⟩ := gh_split_pair W br xb xb
    exact ⟨r,rb,(gc.2 r i).mpr ⟨rb,it,x',xb,x',xb,tr,xi⟩⟩
  obtain ⟨P,a,b,t,u,U,resp,tags,prog,ao,baod,Uo⟩ := vp_hod_coding_chart_od Z real ord xr deg pair so do' v B θ G dd br to' go
  have ops := gh_program_ops W br tags resp prog ords gfn gsurj
  refine ⟨U,a,?_⟩
  intro A _asub Ao
  obtain ⟨C,ct⟩ := vp_bit_test_exists W v B θ F a A
  let φC : UnarySchema 6 := ⟨closedₛ vpBitTest_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) .newest⟩
  let ηC : Env H 6 := ⟨fun i=>[v,B,θ,F,a,A].get i,fun _=>C⟩
  have co : Ob_d p C.val := by
    refine vp_hod_unique_od Z real ord xr deg pair so do' φC ηC ?_ C ?_
    · exact Fin.cases vo (Fin.cases bo (Fin.cases to' (Fin.cases fo (Fin.cases ao (Fin.cases Ao (fun i=>i.elim0))))))
    · intro C'
      have read : φC.denote ηC C'↔VpBitTest W v B θ F a A C' := by
        simp only [φC,schema_eval,vpBitTest_sat_l W]; rfl
      exact read.trans ⟨fun h=>W.1.eq_of_same_members C' C (fun q=>(h q).trans (ct q).symm),fun eq=>eq.symm ▸ ct⟩
  have hit i (it : H.mem i θ) : ∃r,H.mem r B∧H.mem r C∧Rd_entry_d r i G := by
    obtain ⟨y,yB,yi⟩ := fs i it
    by_cases yes : H.mem i A
    · obtain ⟨r,rb,tr⟩ := gh_split_pair W br yB tags.ar
      exact ⟨r,rb,(ct r).mpr ⟨rb,y,yB,a,tags.ar,tr,i,it,yi,iff_of_true yes (fun _=>Iff.rfl)⟩,
        (gc.2 r i).mpr ⟨rb,it,y,yB,a,tags.ar,tr,yi⟩⟩
    · obtain ⟨r,rb,tr⟩ := gh_split_pair W br yB tags.br
      have no : ¬ (∀z,H.mem z b↔H.mem z a) := fun eq=>tags.ab (W.1.eq_of_same_members _ _ eq).symm
      exact ⟨r,rb,(ct r).mpr ⟨rb,y,yB,b,tags.br,tr,i,it,yi,iff_of_false yes no⟩,
        (gc.2 r i).mpr ⟨rb,it,y,yB,b,tags.br,tr,yi⟩⟩
  obtain ⟨c,cb,safe,meets⟩ := vp_hod_cover_od Z real ord xr deg pair so do' no space v B T' θ G U C
    vw dd tt br finite to' go Uo co ords ops hit
  refine ⟨c,cb,?_⟩
  intro i it
  constructor
  · intro ia
    obtain ⟨r,rb,rc,ri⟩ := meets i it
    obtain ⟨_,y,yB,z,zB,tr,j,jθ,yj,mark⟩ := (ct r).mp (safe r rb rc)
    obtain ⟨_,_,y',y'B,z',z'B,tr',yi⟩ := (gc.2 r i).mp ri
    obtain ⟨rfl,rfl⟩ := gh_split_eq W br.1 tr tr'
    obtain rfl := ff.1.2 y j i yj yi
    have za := W.1.eq_of_same_members _ _ (mark.mp ia)
    exact ⟨r,rb,rc,y,yB,za ▸ tr,yi⟩
  · rintro ⟨r,rb,rc,y,yB,tr,yi⟩
    obtain ⟨_,y',y'B,z,zB,tr',j,jθ,yj,mark⟩ := (ct r).mp (safe r rb rc)
    obtain ⟨rfl,rfl⟩ := gh_split_eq W br.1 tr tr'
    obtain rfl := ff.1.2 y i j yi yj
    exact mark.mpr (fun _=>Iff.rfl)

#print axioms vp_hod_weak_coding_od
end UltimateL.RouteCol

