import ColumnVpStrategicFinite
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem vp_bad_cone_set (ψ : UnarySchema 4) {S w R T D p c : M.Domain}
    (real : Baire_d I w R) (space : Fseq_space_d I w w T)
    (pu : ∀z,M.mem z R→RelLe S c z→∀d,RelDegree R S z d→∀U (_seed : Seed (M:=M) S d U),La_d U p) :
    ∃A,∀z,M.mem z A↔M.mem z R∧RelLe S c z∧∃d,M.mem d D∧RelDegree R S z d∧
      VpFactorFailure Z (vp_failure_step ψ) S w d T p := by
  let φ : UnarySchema 7 := ⟨closedₛ[⟨relLe_m_freeClosed _ _ _ rfl rfl rfl,⟨rfl,rfl⟩,
    relDegree_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
    vp_local_minbad_closed ψ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩]
    .conj (relLe_m (.bound 1) (.bound 7) .newest)
      (.existsE (.conj (.mem .newest (.bound 6))
        (.conj (relDegree_m (.bound 4) (.bound 2) (.bound 1) .newest)
          (.existsE (vp_local_minbad_m ψ (.bound 3) (.bound 4) (.bound 1) (.bound 6) (.bound 8) .newest)))))⟩
  let ρ : Env M 7 := ⟨fun i=>[S,w,R,T,D,p,c].get i,fun _=>p⟩
  obtain ⟨A,ar⟩ := ZF.separation_exists_d Z φ ρ R
  let sat (z d B : M.Domain) : Prop :=
    Formula.satisfies (((ρ.push z).push d).push B)
      (vp_local_minbad_m ψ (.bound 3) (.bound 4) (.bound 1) (.bound 6) (.bound 8) .newest)
  have read z : φ.denote ρ z↔RelLe S c z∧∃d,M.mem d D∧RelDegree R S z d∧∃B,sat z d B := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,relDegree_sat_l Z,relLe_sat_l Z]
    rfl
  refine ⟨A,?_⟩
  intro z
  rw [ar,read]
  apply and_congr_right
  intro zr
  apply and_congr_right
  intro cz
  apply exists_congr
  intro d
  apply and_congr_right
  intro _
  apply and_congr_right
  intro deg
  obtain ⟨U,seed⟩ := seed_exists Z S d
  let W := la_model_zf_l U Z seed.transitive
  obtain ⟨v,d',T',vw,dd,tt,_,_⟩ := relative_factor_real_chart Z real zr deg seed space
  let p' : (relativeModel Z U).Domain := ⟨p,pu z zr cz d deg U seed⟩
  have localRead B : sat z d B ↔ ∃b' : (relativeModel Z U).Domain,b'.val=B∧
      VpMinBad W ψ ⟨S,seed.contains_left Z⟩ v d' T' p' b' :=
    vp_local_minbad_read Z ψ (((ρ.push z).push d).push B)
      (.bound 3) (.bound 4) (.bound 1) (.bound 6) (.bound 8) .newest seed v d' T' p' vw dd tt rfl
  have equivalence : (∃B,sat z d B) ↔ ∃B,VpLocalMinbad ψ S w d T p B := by
    apply exists_congr
    intro B
    exact (localRead B).trans (vp_local_minbad_read' Z ψ seed v d' T' p' vw dd tt rfl).symm
  exact equivalence.trans (vp_factor_failure_minbad_iff Z ψ real space zr deg (pu z zr cz d deg)).symm

theorem vp_finite_strategic_cone {S w R T D p c : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (space : Fseq_space_d I w w T)
    (ds : RelDegreeSpace R S D) (cr : M.mem c R)
    (pu : ∀z,M.mem z R→RelLe S c z→∀d,RelDegree R S z d→∀U (_seed : Seed (M:=M) S d U),La_d U p)
    (n : Nat) :
    ∃C,M.mem C R∧RelLe S c C∧∀z,M.mem z R→RelLe S C z→∀d,RelDegree R S z d→
      ¬VpFactorFailure Z (vp_failure_at n) S w d T p := by
  cases n with
  | zero =>
    refine ⟨c,cr,rel_le_refl Z S c,?_⟩
    intro z zr cz d deg no
    obtain ⟨U,seed⟩ := seed_exists Z S d
    obtain ⟨v,d',T',p',_,_,_,_,false'⟩ := no U seed
    exact vp_failure_zero_false (M:=relativeModel Z U) ⟨S,seed.contains_left Z⟩ v d' T' p' (fun _=>p') false'
  | succ n =>
    obtain ⟨A,ar⟩ := vp_bad_cone_set Z (vp_failure_at n) real space (D:=D) pu
    have inv x y (xr : M.mem x R) (yr : M.mem y R) (xy : RelLe S x y) (yx : RelLe S y x) :
        M.mem x A↔M.mem y A := by
      have one (a b : M.Domain) (br : M.mem b R) (ab : RelLe S a b) (ba : RelLe S b a) :
        M.mem a A→M.mem b A := by
        intro aa
        obtain ⟨ar0,ca,d,dD,deg,fail⟩ := (ar a).mp aa
        obtain ⟨d',dg'⟩ := relative_degree Z R S b
        have eq := (relative_degree_eq Z ar0 br deg dg').mpr ⟨ab,ba⟩
        exact (ar b).mpr ⟨br,rel_le_trans Z ca ab,d,dD,eq.symm ▸ dg',fail⟩
      exact ⟨one x y yr xy yx,one y x xr yx xy⟩
    obtain ⟨c',c'r,case'⟩ := relative_cone_dichotomy Z real ad (fun x h=>((ar x).mp h).1) inv
    obtain ⟨C,Cr,cC,c'C⟩ := vp_relative_cone_join Z (S:=S) real cr c'r
    rcases case' with positive|negative
    · exfalso
      obtainₛ V,vr := ⟪{p,p}⟫
      obtain ⟨P,pf,pr⟩ := ZF.exists_constantFunction Z I (source:=D) ((vr p).mpr (.inl rfl))
      apply vp_no_finite_cone_failure Z real ad space ds (n+1)
      refine ⟨C,P,V,Cr,pf,?_⟩
      intro z zr Cz d deg p' dp
      have eqp := ((pr d p').mp dp).2
      subst p'
      obtain ⟨_,_,d',_,deg',fail⟩ := (ar z).mp (positive z zr (rel_le_trans Z c'C Cz))
      have eq := (relative_degree_eq Z zr zr deg deg').mpr ⟨rel_le_refl Z S z,rel_le_refl Z S z⟩
      exact eq.symm ▸ fail
    · refine ⟨C,Cr,cC,?_⟩
      intro z zr Cz d deg fail
      exact negative z zr (rel_le_trans Z c'C Cz) ((ar z).mpr
        ⟨zr,rel_le_trans Z cC Cz,d,(ds d).mpr ⟨z,zr,deg⟩,deg,fail⟩)


/-- Full finite strategic determinacy, in the literal local factor.
No external strategy assignment or model representation hypothesis.
At n=4 this is the strategic premise needed by the Generation Theorem
at the local L(S,d) step (other Generation hypotheses are separate). -/
theorem vp_local_finite_strategic_determinacy {S w R T D p c : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (space : Fseq_space_d I w w T)
    (ds : RelDegreeSpace R S D) (cr : M.mem c R)
    (pu : ∀z,M.mem z R→RelLe S c z→∀d,RelDegree R S z d→∀U (_seed : Seed (M:=M) S d U),La_d U p)
    (n : Nat) :
    ∃C,M.mem C R∧RelLe S c C∧∀z,M.mem z R→RelLe S C z→∀d,RelDegree R S z d→
      ∀U (seed : Seed (M:=M) S d U) (v d' T' p' : (relativeModel Z U).Domain),
      v.val=w→d'.val=d→T'.val=T→p'.val=p→
      ¬ (vp_failure_at n).denote (⟨fun i=>[⟨S,seed.contains_left Z⟩,v,d',T'].get i,fun _=>p'⟩ :
          Env (relativeModel Z U) 4) p' := by
  obtain ⟨C,Cr,cC,no⟩ := vp_finite_strategic_cone Z real ad space ds cr pu n
  refine ⟨C,Cr,cC,?_⟩
  intro z zr Cz d deg U seed v d' T' p' vw dd tt pp hit
  apply no z zr Cz d deg
  intro U' seed'
  obtain rfl := seed'.unique Z seed
  exact ⟨v,d',T',p',vw,dd,tt,pp,hit⟩

#print axioms vp_local_finite_strategic_determinacy
#print axioms vp_finite_strategic_cone
end UltimateL.RouteCol

