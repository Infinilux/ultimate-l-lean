import ColumnVpHODUniqueOD
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem vp_ambient_one_move {S w d T p A : M.Domain}
    (no : ¬(vp_ambient_failure_at 1).denote (⟨fun i=>[S,w,d,T].get i,fun _=>p⟩ : Env M 4) p)
    (as' : M.MemberSubset A d) (ao : Ob_d p A) :
    ∃F,VpStrategicResponse Z S w d T A F∧RelLe S F d := by
  apply Classical.byContradiction
  intro bad
  apply no
  apply (vp_ambient_failure_step_read Z (vp_ambient_failure_at 0) S w d T p (fun _=>p)).mpr
  exact ⟨A,as',ao,fun F q resp local' pair free=>(bad ⟨F,resp,local'⟩).elim⟩

/-- One-move ambient strategic determinacy implies genuine determinacy
of every p-OD payoff in the entire invariant local HOD. -/
theorem vp_hod_od_game {S w R x d q p T : M.Domain}
    (real : Baire_d I w R) (ord : ∀a,M.mem a S→M.IsOrdinal a)
    (xr : M.mem x R) (deg : RelDegree R S x d) (pair : KPair_d M q S x)
    (no : ¬(vp_ambient_failure_at 1).denote (⟨fun i=>[S,w,d,T].get i,fun _=>p⟩ : Env M 4) p)
    (_space : Fseq_space_d I w w T)
    (v B T' A : (hb_model_l Z q).Domain)
    (vw : v.val=w) (dd : B.val=d) (tt : T'.val=T)
    (br : Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (as' : (hb_model_l Z q).MemberSubset A B) (ao : Ob_d p A.val) :
    Det_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B T' A := by
  let H := hb_model_l Z q
  let W := hb_model_zf_l Z q
  let J := kp_pair_l (ZF.modelsKP W)
  let e : FullMap H M := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  have asM := (image_subset_iff_l e.map e.inj e.full).mpr as'
  obtain ⟨F,response,local'⟩ := vp_ambient_one_move Z no ((show e.map B=d from dd) ▸ asM) ao
  obtain ⟨U,seed⟩ := seed_exists Z S x
  obtain ⟨V,factor⟩ := seed_exists Z S d
  have same := relative_degree_factor Z real xr seed deg factor
  have fu := (same F).mpr ((rel_le_seed Z factor).mp local')
  have Fh := relative_factor_all_hb Z real.1 ord (fn0_of_function_l K ((real.2 x).mp xr)) seed pair F fu
  have xd := (deg x).mpr ⟨xr,rel_le_refl Z S x⟩
  have basis y (yd : M.mem y d) : RelLe S y x := ((deg y).mp yd).2
  have endpoint (b : Bool) (wins : VpStrategicWinner Z b S w d T A.val F) :
      ∃ν,Gm_win_d J b v B T' A ν := by
    obtain ⟨⟨V0,ff,fs⟩,cont⟩ := wins.1
    obtain ⟨ν,νV,xν⟩ := ff.2.2 x xd
    have winner := wins.2 x ν xν basis
    obtain ⟨r,rpair,rF⟩ := xν
    let F' : H.Domain := ⟨F,Fh⟩
    obtain ⟨r',rF',eq⟩ := (e.full F' r).mp rF
    have pr : KPair_d M (e.map r') x ν := eq.symm ▸ rpair
    obtain ⟨x',ν',pair',xx,νν⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full pr
    have nf := function_down Z W e (show M.IsSetFunctionFromTo I (e.map ν') (e.map T') (e.map v) from by
      rw [show e.map T'=T from tt,show e.map v=w from vw,νν]
      exact fs ν νV)
    refine ⟨ν',nf,?_⟩
    intro y yd follow
    have yM := e.mem.mpr yd
    rw [show e.map B=d from dd] at yM
    have fol := follows_image Z W e br.1 ((br.2 y).mp yd) follow
    rw [show e.map v=w from vw,νν] at fol
    have yes := winner.2 (e.map y) yM fol
    cases b with
    | true => exact e.mem.mp yes
    | false => exact fun ya=>yes (e.mem.mpr ya)
  exact response.elim (fun h=>.inl (endpoint true h)) (fun h=>.inr (endpoint false h))


include Z in
theorem vp_ambient_failure_monotone (n : Nat) :
    ∀S w d T p : M.Domain,
      (vp_ambient_failure_at n).denote (⟨fun i=>[S,w,d,T].get i,fun _=>p⟩ : Env M 4) p→
      (vp_ambient_failure_at (n+1)).denote (⟨fun i=>[S,w,d,T].get i,fun _=>p⟩ : Env M 4) p := by
  induction n with
  | zero =>
    intro S w d T p h
    exact (vp_ambient_failure_zero_false S w d T p (fun _=>p) h).elim
  | succ n ih =>
    intro S w d T p h
    obtain ⟨A,as',ao,bad⟩ := (vp_ambient_failure_step_read Z (vp_ambient_failure_at n) S w d T p (fun _=>p)).mp h
    apply (vp_ambient_failure_step_read Z (vp_ambient_failure_at (n+1)) S w d T p (fun _=>p)).mpr
    refine ⟨A,as',ao,?_⟩
    intro F q resp loc pair free
    have fail := ih S w d T q (bad F q resp loc pair (fun _=>q))
    rw [UnarySchema.denote_iff] at fail ⊢
    let ρ : Env M 4 := ⟨fun i=>[S,w,d,T].get i,fun _=>q⟩
    let σ : Env M 4 := ⟨fun i=>[S,w,d,T].get i,free⟩
    have eq : (ρ.push q).bound=(σ.push q).bound := rfl
    exact (Formula.closed_env_l (vp_ambient_failure_at (n+1)).code.erase (vp_ambient_failure_at (n+1)).code.closed eq).mp fail

#print axioms vp_ambient_failure_monotone
#print axioms vp_hod_od_game
end UltimateL.RouteCol

