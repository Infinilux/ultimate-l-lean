import ColumnVpAmbientMinbad
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem vp_ambient_payoff_table (ψ : UnarySchema 4) {S w R T D P : M.Domain} :
    ∃H,∀d x,Rd_entry_d d x H↔M.mem d D∧M.mem x R∧
      ∃p A,Rd_entry_d d p P∧VpAmbientMinBad Z ψ S w d T p A∧M.mem x A := by
  obtainₛ X,xr := ⟪D × R⟫ using I
  let φ : UnarySchema 4 := ⟨closedₛ[⟨kpair0_m_freeClosed _ _ _ rfl rfl rfl,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,
      vp_ambient_minbad_closed ψ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,rfl,rfl⟩]
    .existsE (.existsE (.existsE (.existsE (.conj
      (kpair0_m (.bound 4) (.bound 3) (.bound 2))
      (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 8))
        (.conj (vp_ambient_minbad_m ψ (.bound 5) (.bound 6) (.bound 3) (.bound 7) (.bound 1) .newest)
          (.mem (.bound 2) .newest)))))))⟩
  let ρ : Env M 4 := ⟨fun i=>[S,w,T,P].get i,fun _=>P⟩
  obtain ⟨H,hr⟩ := ZF.separation_exists_d Z φ ρ X
  have read q : φ.denote ρ q ↔ ∃d x p A,KPair_d M q d x∧Rd_entry_d d p P∧
      VpAmbientMinBad Z ψ S w d T p A∧M.mem x A := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,kpair0_sat_l Z.1,
      rd_entry0_sat_l Z.1,vp_ambient_minbad_sat Z,Formula.satisfies_mem_iff]
    rfl
  refine ⟨H,?_⟩
  intro d x
  constructor
  · rintro ⟨q,qp,qH⟩
    obtain ⟨qx,sat⟩ := (hr q).mp qH
    obtain ⟨d',dD,x',xR,pair⟩ := (xr q).mp qx
    obtain ⟨rfl,rfl⟩ := I.injective qp pair
    obtain ⟨d₁,x₁,p,A,pa,dp,a,xA⟩ := (read q).mp sat
    obtain ⟨rfl,rfl⟩ := I.injective qp pa
    exact ⟨dD,xR,p,A,dp,a,xA⟩
  · rintro ⟨dD,xR,p,A,dp,a,xA⟩
    obtain ⟨q,qp⟩ := I.total d x
    exact ⟨q,qp,(hr q).mpr ⟨(xr q).mpr ⟨d,dD,x,xR,qp⟩,(read q).mpr ⟨d,x,p,A,qp,dp,a,xA⟩⟩⟩

noncomputable def VpAmbientConeFailure (ψ : UnarySchema 4) (S w R T D : M.Domain) : Prop :=
  ∃c P V,M.mem c R∧M.IsSetFunctionFromTo I P D V∧
  ∀z,M.mem z R→RelLe S c z→∀d,RelDegree R S z d→∀p,Rd_entry_d d p P→
    ψ.denote (⟨fun i=>[S,w,d,T].get i,fun _=>p⟩ : Env M 4) p

theorem vp_ambient_failure_lowers (ψ : UnarySchema 4) {S w R T D : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (space : Fseq_space_d I w w T)
    (ds : RelDegreeSpace R S D) (bad : VpAmbientConeFailure Z (vp_ambient_failure_step ψ) S w R T D) :
    VpAmbientConeFailure Z ψ S w R T D := by
  obtain ⟨c,P,V,cr,pf,fail⟩ := bad
  obtain ⟨L,lr⟩ := vp_ambient_payoff_table Z ψ (S:=S) (w:=w) (R:=R) (T:=T) (D:=D) (P:=P)
  obtain ⟨b,c',G,W,c'r,gf,steer⟩ := relative_canonical_challenge_prestra Z real ad ds (P:=L)
  obtain ⟨C,Cr,cC,c'C⟩ := vp_relative_cone_join Z (S:=S) real cr c'r
  obtain ⟨H,Q,hf,hr⟩ := vp_advance_position_table Z pf gf
  refine ⟨C,H,Q,Cr,hf,?_⟩
  intro z zr Cz d deg q dq
  obtain ⟨p,F,dp,dF,pair⟩ := hr d q dq
  have cz := rel_le_trans Z cC Cz
  have c'z := rel_le_trans Z c'C Cz
  obtain ⟨A',abad⟩ := (vp_ambient_failure_step_read Z ψ S w d T p (fun _=>p)).mp (fail z zr cz d deg p dp)
  obtain ⟨A,amin⟩ := vp_ambient_minbad_exists Z ⟨A',abad⟩
  have aLaw := vp_ambient_minbad_bad Z amin
  obtain ⟨U0,V0,T0,old,fu,vu,space0,ff,fs,cont,win⟩ := steer z zr c'z d deg F dF
  have T0eq : T0=T := Z.1.eq_of_same_members _ _ fun h=>(space0 h).trans (space h).symm
  subst T0
  have dD := (ds d).mpr ⟨z,zr,deg⟩
  have response : VpStrategicWinner Z b S w d T A F := by
    refine ⟨⟨⟨V0,ff,fs⟩,fun y y' ν ν' h n m m' a a' nw hf ag hm hm'=>cont y y' ν ν' h n m m' a a' nw hf ag hm hm' ▸ fun _=>Iff.rfl⟩,?_⟩
    intro y ν yν basis
    refine ⟨fs ν (ff.output_mem_of_pairMember yν),?_⟩
    have zd := (deg z).mpr ⟨zr,rel_le_refl Z S z⟩
    intro x xd fol
    have yes := win y ν yν (basis z zd) x xd fol
    have law : Rd_entry_d d x L ↔ M.mem x A := by
      constructor
      · intro hit
        obtain ⟨_,_,p',B,dp',bm,xb⟩ := (lr d x).mp hit
        obtain rfl := pf.1.2 d p p' dp dp'
        exact vp_ambient_minbad_unique Z bm amin ▸ xb
      · intro xa
        exact (lr d x).mpr ⟨dD,((deg x).mp xd).1,p,A,dp,amin,xa⟩
    cases b with
    | true => exact law.mp yes
    | false => exact fun xa=>yes (law.mpr xa)
  obtain ⟨U,seed⟩ := seed_exists Z S d
  have same := relative_degree_factor Z real zr old deg seed
  have local' : RelLe S F d := (rel_le_seed Z seed).mpr ((same F).mp fu)
  have response' : VpStrategicResponse Z S w d T A F := by cases b with
    | true => exact .inl response
    | false => exact .inr response
  exact aLaw.2.2 F q response' local' pair (fun _=>q)

theorem vp_ambient_no_finite_cone_failure {S w R T D : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (space : Fseq_space_d I w w T)
    (ds : RelDegreeSpace R S D) (n : Nat) :
    ¬VpAmbientConeFailure Z (vp_ambient_failure_at n) S w R T D := by
  induction n with
  | zero =>
    rintro ⟨c,P,V,cr,pf,fail⟩
    obtain ⟨d,deg⟩ := relative_degree Z R S c
    have dD := (ds d).mpr ⟨c,cr,deg⟩
    obtain ⟨p,_,dp⟩ := pf.2.2 d dD
    exact vp_ambient_failure_zero_false S w d T p (fun _=>p)
      (fail c cr (rel_le_refl Z S c) d deg p dp)
  | succ n ih =>
    intro bad
    exact ih (vp_ambient_failure_lowers Z (vp_ambient_failure_at n) real ad space ds bad)

#print axioms vp_ambient_failure_lowers
#print axioms vp_ambient_no_finite_cone_failure
end UltimateL.RouteCol

