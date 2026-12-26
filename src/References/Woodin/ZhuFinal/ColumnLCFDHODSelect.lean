import ColumnLCFDTopSelector
import ColumnVpHODRankInputs

namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open UltimateL.RouteOrdGame YesMetaZFC.Model.Forcing.Internal
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

/-- A single winning strategy at a maximal-degree seed pulls back to
the local real domain. No assumption of a winner at nonmaximal seeds. -/
theorem local_win_at (e : FullMap N M) (b : Bool) {S : M.Domain}
    {w R T A F y σ : N.Domain} (real : Baire_d J w R)
    (winner : VpStrategicWinner Z b S (e.map w) (e.map R) (e.map T) (e.map A) (e.map F))
    (ys : Rd_entry_d y σ F)
    (basis : ∀ x,M.mem x (e.map R)→RelLe S x (e.map y)) :
    Gm_win_d J b w R T A σ := by
  have down := vp_prestrategy_full_down Z W e real winner.1
  obtain ⟨⟨V,ff,rows⟩,_⟩ := down
  have Mentry := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 ..).mp ys
  have win := winner.2 (e.map y) (e.map σ) Mentry basis
  refine ⟨rows σ (ff.output_mem_of_pairMember ys),?_⟩
  intro r rr follow
  have fol := follows_image Z W e real.1 ((real.2 r).mp rr) follow
  have hit := win.2 (e.map r) (e.mem.mpr rr) fol
  cases b with
  | true => exact e.mem.mp hit
  | false => exact fun ra=>hit (e.mem.mpr ra)

variable {M : Structure.{0}} (Z : M.Models ZF)

/-- Actual LCFD 5.22 code selector, with the response and the new position
preserved. Q is a genuine local norm-fibre (or joint-code fibre), not a
surrogate arbitrary chosen representative. -/
theorem hod_selector_step {S w R x d q p : M.Domain} (n : Nat)
    (real : Baire_d I w R) (ord : ∀a,M.mem a S→M.IsOrdinal a)
    (xr : M.mem x R) (deg : RelDegree R S x d) (pair : KPair_d M q S x)
    (so : Ob_d p S) (do' : Ob_d p d)
    (v B T Q : (hb_model_l Z q).Domain)
    (vw : v.val=w) (dd : B.val=d)
    (br : Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v v T)
    (to' : Ob_d p T.val) (qo : Ob_d p Q.val)
    (sub : (hb_model_l Z q).MemberSubset Q B) (ne : ∃y,(hb_model_l Z q).mem y Q)
    (good : ¬ (vp_ambient_failure_at (n+1)).denote
      (⟨fun i=>[S,w,d,T.val].get i,fun _=>p⟩ : Env M 4) p) :
    ∃ (A F G : (hb_model_l Z q).Domain) (p' : M.Domain),
      EvenTarget (hb_model_zf_l Z q) v B Q A ∧
      VpStrategicWinner Z true S w d T.val A.val F.val ∧ RelLe S F.val d ∧ KPair_d M p' p F.val ∧
      ¬ (vp_ambient_failure_at n).denote
        (⟨fun i=>[S,w,d,T.val].get i,fun _=>p'⟩ : Env M 4) p' ∧
      (hb_model_l Z q).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) G B B ∧
      (∀y z,Rd_entry_d y z G→(∀b,M.mem b d→RelLe S b y.val)→(hb_model_l Z q).mem z Q) ∧
      CanonSelector (hb_model_zf_l Z q) v B T F G ∧ Ob_d p' G.val := by
  let H := hb_model_l Z q
  let ZH := hb_model_zf_l Z q
  let JH := kp_pair_l (ZF.modelsKP ZH)
  let e : FullMap H M := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  have wv : e.map v=w := vw
  have bd : e.map B=d := dd
  have bo : Ob_d p B.val := dd.symm ▸ do'
  have vo : Ob_d p v.val := vw.symm ▸ ob_ordinal_l Z p (real.1.isOrdinal K)
  obtain ⟨A,a⟩ := even_target_exists ZH v B Q
  let φ : UnarySchema 3 := ⟨closedₛ evenTarget_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let η : Env H 3 := ⟨fun i=>[v,B,Q].get i,fun _=>v⟩
  have ao : Ob_d p A.val := vp_hod_unique_od Z real ord xr deg pair so do' φ η
    (Fin.cases vo (Fin.cases bo (Fin.cases qo (fun i=>i.elim0)))) A (by
      intro A'
      have read : φ.denote η A'↔EvenTarget ZH v B Q A' := by
        simp only [φ,schema_eval,evenTarget_sat_l ZH]; rfl
      exact read.trans ⟨fun h=>even_target_unique ZH h a,fun eq=>eq.symm ▸ a⟩)
  have realImg y (yr : H.mem y B) : M.mem (e.map y) R :=
    ((deg y.val).mp (dd ▸ e.mem.mpr yr)).1
  have upper : Baire_d I (e.map v) R := wv.symm ▸ real
  have readA := even_target_image Z ZH e br upper realImg sub a
  have subA : M.MemberSubset A.val d := fun y ya=>dd ▸ ((readA y).mp ya).1
  obtain ⟨F,p',resp,loc,pp,next⟩ := strategic_step Z n good subA ao
  obtain ⟨U,seed⟩ := seed_exists Z S x
  obtain ⟨V,factor⟩ := seed_exists Z S d
  have same := relative_degree_factor Z real xr seed deg factor
  have fu := (same F).mpr ((rel_le_seed Z factor).mp loc)
  let F' : H.Domain := ⟨F,relative_factor_all_hb Z real.1 ord (fn0_of_function_l K ((real.2 x).mp xr)) seed pair F fu⟩
  have xd : M.mem x d := (deg x).mpr ⟨xr,rel_le_refl Z S x⟩
  have xB : M.mem x (e.map B) := bd.symm ▸ xd
  obtain ⟨y0,y0b,ey0⟩ := (e.full B x).mp xB
  have y0basis b (bb : M.mem b (e.map B)) : RelLe S b (e.map y0) := by
    rw [ey0]
    exact ((deg b).mp (bd ▸ bb)).2
  have winner : VpStrategicWinner Z true S w d T.val A.val F := by
    rcases resp with yes|no
    · exact yes
    · exfalso
      have wrong : VpStrategicWinner Z false S (e.map v) (e.map B) (e.map T) (e.map A) (e.map F') := by
        rw [wv,bd]; exact no
      obtain ⟨⟨U',ff,_⟩,_⟩ := vp_prestrategy_full_down Z ZH e br wrong.1
      obtain ⟨τ,_,yt⟩ := ff.2.2 y0 y0b
      obtain ⟨σ,sw⟩ := even_target_win ZH br space sub ne a
      exact game_exclusive ZH br space sw (local_win_at Z ZH e false br wrong yt y0basis)
  have goodWinner : VpStrategicWinner Z true S (e.map v) (e.map B) (e.map T) (e.map A) (e.map F') := by
    rw [wv,bd]; exact winner
  obtain ⟨⟨C,ff,rows⟩,_⟩ := vp_prestrategy_full_down Z ZH e br goodWinner.1
  obtain ⟨G,gf,gc⟩ := canon_selector_total ZH br space ff rows
  have topHit y z (yz : Rd_entry_d y z G)
      (top : ∀b,M.mem b d→RelLe S b y.val) : H.mem z Q := by
    apply canon_selector_hit ZH br ff gc a yz
    intro σ ys
    exact local_win_at Z ZH e true br goodWinner ys (fun b bb=>top b (bd ▸ bb))
  have pold := (ordered_pair_ob Z pp).1
  have fnew := (ordered_pair_ob Z pp).2
  let ψ : UnarySchema 4 := ⟨closedₛ canonSelector_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ : Env H 4 := ⟨fun i=>[v,B,T,F'].get i,fun _=>v⟩
  have go : Ob_d p' G.val := vp_hod_unique_od Z real ord xr deg pair (ob_trans_l Z pold so)
    (ob_trans_l Z pold do') ψ ρ
    (Fin.cases (ob_trans_l Z pold vo) (Fin.cases (ob_trans_l Z pold bo)
      (Fin.cases (ob_trans_l Z pold to') (Fin.cases fnew (fun i=>i.elim0))))) G (by
      intro G'
      have read : ψ.denote ρ G'↔CanonSelector ZH v B T F' G' := by
        simp only [ψ,schema_eval,canonSelector_sat_l ZH]; rfl
      exact read.trans ⟨fun h=>canon_selector_unique ZH br.1 h gc,fun eq=>eq.symm ▸ gc⟩)
  exact ⟨A,F',G,p',a,winner,loc,pp,next,gf,topHit,gc,go⟩

#print axioms local_win_at
#print axioms hod_selector_step
end UltimateL.RouteCol.LCFD
