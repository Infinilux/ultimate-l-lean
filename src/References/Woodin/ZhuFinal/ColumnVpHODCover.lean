import ColumnVpHODCodingChart
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge
open UltimateL.Intro.RankMarker UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate VpCoverPayoff / vpCoverPayoff_m (w R θ F U A P) in M using Z,Z.1,I :=
  ⟪∀r,r∈P↔r∈R∧∃x∈R,∃y∈R,GhSplit(w,r,x,y)∧¬GhImproves(R,θ,F,U,A,x,y)⟫

theorem vp_cover_payoff_exists (w R θ F U A : M.Domain) : ∃P,VpCoverPayoff Z w R θ F U A P := by
  obtainₛ P,pr := ⟪r∈R | ∃x∈R,∃y∈R,GhSplit(w,r,x,y)∧¬GhImproves(R,θ,F,U,A,x,y)⟫
  exact ⟨P,pr⟩

theorem vp_cover_game_of_det {ω R θ F U A P T : M.Domain}
    (real : Baire_d I ω R) (finite : Fseq_space_d I ω ω T)
    (pc : VpCoverPayoff Z ω R θ F U A P) (det : Det_d I ω R T P) :
    (∃ f, Map (M := M) ω R f ∧ ∀ p, M.mem p R → ∀ q, M.mem q R → Rd_entry_d q p f →
      ¬ GhImproves (M := M) R θ F U A p q) ∨
    (∃ f, Map (M := M) ω R f ∧ ∀ p, M.mem p R → ∀ q, M.mem q R → Rd_entry_d p q f →
      GhImproves (M := M) R θ F U A p q) := by
  obtain ⟨L,H,clock⟩ := gh_clock_exists Z real.1
  let t := clock.turns
  have pay r : M.mem r P↔M.mem r R∧∃x,M.mem x R∧∃y,M.mem y R∧
      Re_d I L r x∧Re_d I H r y∧¬GhImproves (M:=M) R θ F U A x y := by
    refine (pc r).trans (and_congr_right fun _=>?_ )
    constructor
    · rintro ⟨x,xr,y,yr,split,h⟩
      obtain ⟨L',H',digits,rx,ry⟩ := split
      obtain ⟨rfl,rfl⟩ := gh_digits_eq Z real.1 digits ⟨t.left.1,t.right.1,clock.left_read,clock.right_read⟩
      exact ⟨x,xr,y,yr,rx,ry,h⟩
    · rintro ⟨x,xr,y,yr,rx,ry,h⟩
      exact ⟨x,xr,y,yr,⟨L,H,⟨t.left.1,t.right.1,clock.left_read,clock.right_read⟩,rx,ry⟩,h⟩
  rcases det with ⟨σ,fn,win⟩|⟨σ,fn,win⟩
  · obtain ⟨f,map,_,read⟩ := gh_first_response_one_delay Z real finite clock fn
    refine .inl ⟨f,map,fun x _ y _ yx=>?_⟩
    obtain ⟨r,hr,ry,rx,follow⟩ := read y x yx
    obtain ⟨_,x',_,y',_,rx',ry',law⟩ := (pay r).mp (win r hr follow)
    obtain rfl := re_unique_l I Z.1 rx' rx
    obtain rfl := re_unique_l I Z.1 ry' ry
    exact law
  · have cover (j : M.Domain) (jw : M.mem j ω) (turn : Gm_turn_d I true ω j) :
        ∃ i, Rd_entry_d (M:=M) i j L := by
      obtain ⟨i,_,ij|ij⟩ := t.cover j jw
      · exact ⟨i,ij⟩
      · exact (t.odd i j ij turn).elim
    have start (x : M.Domain) (xr : M.mem x R) : ∃ r, M.IsSetFunctionFromTo I r ω ω ∧ Re_d I L r x := by
      obtain ⟨r,fr,rx,_⟩ := t.join ((real.2 x).mp xr) ((real.2 x).mp xr)
      exact ⟨r,fr,rx⟩
    obtain ⟨f,map,read⟩ := winning_response_map Z false real finite t.left.1 t.right.1 t.lowL t.even cover fn start
    refine .inr ⟨f,map,fun x xr y yr xy=>?_⟩
    obtain ⟨r,hr,rx,ry,follow⟩ := ((read x y).mp xy).2.2
    exact Classical.byContradiction fun h=>win r hr follow ((pay r).mpr ⟨hr,x,xr,y,yr,rx,ry,h⟩)

theorem vp_hod_cover_od {S w R x d q p T : M.Domain}
    (real : Baire_d I w R) (ord : ∀a,M.mem a S→M.IsOrdinal a)
    (xr : M.mem x R) (deg : RelDegree R S x d) (pair : KPair_d M q S x)
    (so : Ob_d p S) (do' : Ob_d p d)
    (no : ¬(vp_ambient_failure_at 1).denote (⟨fun i=>[S,w,d,T].get i,fun _=>p⟩ : Env M 4) p)
    (space : Fseq_space_d I w w T)
    (v B T' θ F U A : (hb_model_l Z q).Domain)
    (vw : v.val=w) (dd : B.val=d) (tt : T'.val=T)
    (br : Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v v T')
    (to' : Ob_d p θ.val) (fo : Ob_d p F.val) (uo : Ob_d p U.val) (ao : Ob_d p A.val)
    (ords : (hb_model_l Z q).IsOrdinal θ) (ops : GhCoverOps (M:=hb_model_l Z q) v B θ F U)
    (hit : ∀i,(hb_model_l Z q).mem i θ→∃y,(hb_model_l Z q).mem y B∧(hb_model_l Z q).mem y A∧Rd_entry_d y i F) :
    GhCoverGoal (M:=hb_model_l Z q) B θ F U A := by
  let H := hb_model_l Z q
  let W := hb_model_zf_l Z q
  obtain ⟨P,pc⟩ := vp_cover_payoff_exists W v B θ F U A
  have vo : Ob_d p v.val := vw.symm ▸ ob_ordinal_l Z p (real.1.isOrdinal K)
  let φ : UnarySchema 6 := ⟨closedₛ vpCoverPayoff_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest⟩
  let η : Env H 6 := ⟨fun i=>[v,B,θ,F,U,A].get i,fun _=>P⟩
  have po : Ob_d p P.val := by
    refine vp_hod_unique_od Z real ord xr deg pair so do' φ η ?_ P ?_
    · exact Fin.cases vo (Fin.cases (dd.symm ▸ do') (Fin.cases to' (Fin.cases fo (Fin.cases uo (Fin.cases ao (fun i=>i.elim0))))))
    · intro Y
      have read : φ.denote η Y↔VpCoverPayoff W v B θ F U A Y := by
        simp only [φ,schema_eval,vpCoverPayoff_sat_l W]; rfl
      exact read.trans ⟨fun h=>W.1.eq_of_same_members Y P fun r=>(h r).trans (pc r).symm,fun eq=>eq.symm ▸ pc⟩
  have det := vp_hod_od_game Z real ord xr deg pair no space v B T' P vw dd tt br
    (fun r rp=>((pc r).mp rp).1) po
  rcases vp_cover_game_of_det W br finite pc det with ⟨f,map,win⟩|⟨f,map,win⟩
  · exact gh_collect_cover W ords ops hit map win
  · exact gh_diagonal_cover W ords ops map win

#print axioms vp_hod_cover_od
end UltimateL.RouteCol

