import ColumnVpStrategicLower
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem vp_no_finite_cone_failure {S w R T D : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (space : Fseq_space_d I w w T)
    (ds : RelDegreeSpace R S D) (n : Nat) : ¬VpConeFailure Z (vp_failure_at n) S w R T D := by
  induction n with
  | zero =>
    rintro ⟨c,P,V,cr,pf,fail⟩
    obtain ⟨d,deg⟩ := relative_degree Z R S c
    have dD := (ds d).mpr ⟨c,cr,deg⟩
    obtain ⟨p,_,dp⟩ := pf.2.2 d dD
    obtain ⟨U,seed⟩ := seed_exists Z S d
    obtain ⟨v,d',T',p',_,_,_,_,false'⟩ := fail c cr (rel_le_refl Z S c) d deg p dp U seed
    exact vp_failure_zero_false (M:=relativeModel Z U) ⟨S,seed.contains_left Z⟩ v d' T' p' (fun _=>p') false'
  | succ n ih =>
    intro bad
    exact ih (vp_failure_lowers Z (vp_failure_at n) real ad space ds bad)

theorem vp_factor_failure_minbad_iff (ψ : UnarySchema 4) {S w R T z d p : M.Domain}
    (real : Baire_d I w R) (space : Fseq_space_d I w w T)
    (zr : M.mem z R) (deg : RelDegree R S z d)
    (pu : ∀U (_seed : Seed (M:=M) S d U),La_d U p) :
    VpFactorFailure Z (vp_failure_step ψ) S w d T p ↔ ∃A,VpLocalMinbad ψ S w d T p A := by
  constructor
  · intro bad
    obtain ⟨U,seed⟩ := seed_exists Z S d
    let W := la_model_zf_l U Z seed.transitive
    obtain ⟨v,d',T',p',vw,dd,tt,pp,fail⟩ := bad U seed
    obtain ⟨B,Bbad⟩ := (vp_failure_step_read W ψ ⟨S,seed.contains_left Z⟩ v d' T' p' (fun _=>p')).mp fail
    obtain ⟨A,amin⟩ := vp_minbad_exists W ⟨B,Bbad⟩
    exact ⟨A.val,(vp_local_minbad_read' Z ψ seed v d' T' p' vw dd tt pp).mpr ⟨A,rfl,amin⟩⟩
  · rintro ⟨A,yes⟩ U seed
    let W := la_model_zf_l U Z seed.transitive
    obtain ⟨v,d',T',vw,dd,tt,_,_⟩ := relative_factor_real_chart Z real zr deg seed space
    let p' : (relativeModel Z U).Domain := ⟨p,pu U seed⟩
    obtain ⟨a',_,amin⟩ := (vp_local_minbad_read' Z ψ seed v d' T' p' vw dd tt rfl).mp yes
    exact ⟨v,d',T',p',vw,dd,tt,rfl,(vp_failure_step_read W ψ ⟨S,seed.contains_left Z⟩ v d' T' p' (fun _=>p')).mpr
      ⟨a',vp_minbad_bad W amin⟩⟩

#print axioms vp_no_finite_cone_failure
#print axioms vp_factor_failure_minbad_iff
end UltimateL.RouteCol

