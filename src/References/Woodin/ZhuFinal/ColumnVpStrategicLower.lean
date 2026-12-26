import ColumnVpStrategicPayoff
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- The bad positions are model-internal sets one per degree.
The host formula is used only as fixed finite syntax. -/
noncomputable def VpFactorFailure (ψ : UnarySchema 4) (S w d T p : M.Domain) : Prop :=
  ∀U (seed : Seed (M:=M) S d U),
    let N := relativeModel Z U
    ∃v d' T' p' : N.Domain,v.val=w∧d'.val=d∧T'.val=T∧p'.val=p∧
      ψ.denote (⟨fun i=>[⟨S,seed.contains_left Z⟩,v,d',T'].get i,fun _=>p'⟩ : Env N 4) p'

noncomputable def VpConeFailure (ψ : UnarySchema 4) (S w R T D : M.Domain) : Prop :=
  ∃c P V,M.mem c R∧M.IsSetFunctionFromTo I P D V∧
    ∀z,M.mem z R→RelLe S c z→∀d,RelDegree R S z d→
    ∀p,Rd_entry_d d p P→VpFactorFailure Z ψ S w d T p

theorem vp_relative_cone_join {S w R c c' : M.Domain}
    (real : Baire_d I w R) (cr : M.mem c R) (c'r : M.mem c' R) :
    ∃r,M.mem r R∧RelLe S c r∧RelLe S c' r := by
  obtain ⟨Q,B,L,H,base⟩ := steering_base_exists Z (S:=S) real.1
  obtain ⟨r,rf,tr⟩ := two_tracks_join Z base.code ((real.2 c).mp cr) ((real.2 c').mp c'r)
  exact ⟨r,(real.2 r).mpr rf,relative_track_split Z base rf ((real.2 c).mp cr) ((real.2 c').mp c'r) tr⟩

theorem vp_advance_position_table {D P V G W : M.Domain}
    (pf : M.IsSetFunctionFromTo I P D V) (gf : M.IsSetFunctionFromTo I G D W) :
    ∃H Q,M.IsSetFunctionFromTo I H D Q∧
      ∀d q,Rd_entry_d d q H→∃p f,Rd_entry_d d p P∧Rd_entry_d d f G∧KPair_d M q p f := by
  obtainₛ Q,qr := ⟪V × W⟫ using I
  obtainₛ (point) H,hf,hr := ⟪d∈D ↦ q∈Q | ∃p f,rd_entry0_sat_l(d,p,P)∧rd_entry0_sat_l(d,f,G)∧kpair0_sat_l(q,p,f)⟫ using I
  case value =>
    intro d dd
    obtain ⟨p,pV,dp⟩ := pf.2.2 d dd
    obtain ⟨f,fW,df⟩ := gf.2.2 d dd
    obtain ⟨q,pair⟩ := I.total p f
    refine ⟨q,(qr q).mpr ⟨p,pV,f,fW,pair⟩,⟨p,f,dp,df,pair⟩,?_⟩
    rintro q' ⟨p',f',dp',df',pair'⟩
    obtain rfl := pf.1.2 d p p' dp dp'
    obtain rfl := gf.1.2 d f f' df df'
    exact kpair_unique_l M Z.1 pair pair'
  exact ⟨H,Q,hf,fun d q ent=>((hr d q).mp ent).2⟩

theorem vp_failure_lowers (ψ : UnarySchema 4) {S w R T D : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (space : Fseq_space_d I w w T)
    (ds : RelDegreeSpace R S D) (bad : VpConeFailure Z (vp_failure_step ψ) S w R T D) :
    VpConeFailure Z ψ S w R T D := by
  obtain ⟨c,P,V,cr,pf,fail⟩ := bad
  obtain ⟨L,lr⟩ := vp_strategic_payoff_table Z ψ (S:=S) (w:=w) (R:=R) (T:=T) (D:=D) (P:=P)
  obtain ⟨b,c',G,W,c'r,gf,steer⟩ := relative_canonical_challenge_prestra Z real ad ds (P:=L)
  obtain ⟨C,Cr,cC,c'C⟩ := vp_relative_cone_join Z (S:=S) real cr c'r
  obtain ⟨H,Q,hf,hr⟩ := vp_advance_position_table Z pf gf
  refine ⟨C,H,Q,Cr,hf,?_⟩
  intro z zr Cz d deg q dq U seed
  let N := relativeModel Z U
  let W₀ := la_model_zf_l U Z seed.transitive
  obtain ⟨p,F,dp,dF,pair⟩ := hr d q dq
  have cz := rel_le_trans Z cC Cz
  have c'z := rel_le_trans Z c'C Cz
  obtain ⟨v,d',T',p',vw,dd,tt,pp,localfail⟩ := fail z zr cz d deg p dp U seed
  let S' : N.Domain := ⟨S,seed.contains_left Z⟩
  obtain ⟨A',abad⟩ := (vp_failure_step_read W₀ ψ S' v d' T' p' (fun _=>p')).mp localfail
  obtain ⟨A,amin⟩ := vp_minbad_exists W₀ ⟨A',abad⟩
  have aLaw := vp_minbad_bad W₀ amin
  have dD := (ds d).mpr ⟨z,zr,deg⟩
  obtain ⟨U0,V0,T0,old,fu,vu,space0,ff,fs,cont,win⟩ := steer z zr c'z d deg F dF
  have same := relative_degree_factor Z real zr old deg seed
  have T0eq : T0=T := Z.1.eq_of_same_members _ _ fun h=>(space0 h).trans (space h).symm
  subst T0
  have win' y ν (yν : Rd_entry_d y ν F) (zy : RelLe S z y) x (xd : M.mem x d)
      (fol : Gm_follows_d I b w ν x) : if b then M.mem x A.val else ¬M.mem x A.val := by
    have xR := ((deg x).mp xd).1
    have eq := lr d p A.val U seed v d' T' p' A vw dd tt pp rfl dD dp pf.1 amin x xR
    have yes := win y ν yν zy x xd fol
    cases b with
    | true => exact eq.mp yes
    | false => exact fun ha=>yes (eq.mpr ha)
  obtain ⟨v1,d1,T1,vw1,dd1,tt1,_,_,response⟩ := strategic_response_down_factor Z real zr deg seed
    ((same F).mp fu) ((same V0).mp vu) A.property space ff fs cont b win'
  have ev : v1=v := Subtype.ext (vw1.trans vw.symm)
  have ed : d1=d' := Subtype.ext (dd1.trans dd.symm)
  have et : T1=T' := Subtype.ext (tt1.trans tt.symm)
  subst v1; subst d1; subst T1
  let F' : N.Domain := ⟨F,(same F).mp fu⟩
  obtain ⟨q',qp⟩ := (kp_pair_l (ZF.modelsKP W₀)).total p' F'
  have qM : KPair_d M q'.val p F := by
    let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
    have h := image_kpair_l e.map e.full qp
    simpa only [e,F',pp] using h
  have eq : q'.val=q := kpair_unique_l M Z.1 qM pair
  exact ⟨v,d',T',q',vw,dd,tt,eq,aLaw.2.2 F' q' response qp (fun _=>q')⟩

#print axioms vp_failure_lowers
end UltimateL.RouteCol

