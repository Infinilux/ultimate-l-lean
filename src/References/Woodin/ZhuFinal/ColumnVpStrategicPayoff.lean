import ColumnVpStrategicDownFactor
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
noncomputable def VpLocalMinbad (ψ : UnarySchema 4) (S w d T p A : M.Domain) : Prop :=
  Formula.satisfies (⟨fun i=>[S,w,d,T,p,A].get i,fun _=>A⟩ : Env M 6)
    (vp_local_minbad_m ψ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5))

theorem vp_local_minbad_read' (ψ : UnarySchema 4) {S w d T p A U : M.Domain}
    (seed : Seed (M:=M) S d U)
    (v d' T' p' : (relativeModel Z U).Domain)
    (vM : v.val=w) (dM : d'.val=d) (tM : T'.val=T) (pM : p'.val=p) :
    VpLocalMinbad ψ S w d T p A ↔
    ∃a' : (relativeModel Z U).Domain,a'.val=A∧
      VpMinBad (la_model_zf_l U Z seed.transitive) ψ ⟨S,seed.contains_left Z⟩ v d' T' p' a' :=
  vp_local_minbad_read Z ψ (⟨fun i=>[S,w,d,T,p,A].get i,fun _=>A⟩ : Env M 6)
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) seed v d' T' p' vM dM tM pM

include Z in
theorem vp_strategic_payoff_table (ψ : UnarySchema 4) {S w R T D P : M.Domain} :
    ∃H,∀d p A U (seed : Seed (M:=M) S d U)
      (v d' T' p' a' : (relativeModel Z U).Domain),
      v.val=w→d'.val=d→T'.val=T→p'.val=p→a'.val=A→
      M.mem d D→Rd_entry_d d p P→M.IsSetFunction I P→
      VpMinBad (la_model_zf_l U Z seed.transitive) ψ ⟨S,seed.contains_left Z⟩ v d' T' p' a' →
      ∀x,M.mem x R→(Rd_entry_d d x H↔M.mem x A) := by
  obtainₛ X,xr := ⟪D × R⟫ using I
  let φ : UnarySchema 4 := ⟨closedₛ[⟨kpair0_m_freeClosed _ _ _ rfl rfl rfl,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,vp_local_minbad_closed ψ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,rfl,rfl⟩]
    .existsE (.existsE (.existsE (.existsE (.conj
      (kpair0_m (.bound 4) (.bound 3) (.bound 2))
      (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 8))
        (.conj (vp_local_minbad_m ψ (.bound 5) (.bound 6) (.bound 3) (.bound 7) (.bound 1) .newest)
          (.mem (.bound 2) .newest)))))))⟩
  let ρ : Env M 4 := ⟨fun i=>[S,w,T,P].get i,fun _=>P⟩
  obtain ⟨H,hr⟩ := ZF.separation_exists_d Z φ ρ X
  -- Interpret exactly the local predicate at the actual values, instead of claiming
  -- that arbitrary outer truth is absolute.
  let sat (q d x p A : M.Domain) : Prop :=
    Formula.satisfies (((((ρ.push q).push d).push x).push p).push A)
      (vp_local_minbad_m ψ (.bound 5) (.bound 6) (.bound 3) (.bound 7) (.bound 1) .newest)
  have read q : φ.denote ρ q ↔ ∃d x p A,KPair_d M q d x∧Rd_entry_d d p P∧sat q d x p A∧M.mem x A := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,rd_entry0_sat_l Z.1,Formula.satisfies_mem_iff]
    rfl
  refine ⟨H,?_⟩
  intro d p A U seed v d' T' p' a' vw dd tt pp aa dD dp fn amin x xR
  have localRead q A' : sat q d x p A' ↔
      ∃b' : (relativeModel Z U).Domain,b'.val=A'∧
        VpMinBad (la_model_zf_l U Z seed.transitive) ψ ⟨S,seed.contains_left Z⟩ v d' T' p' b' :=
    vp_local_minbad_read Z ψ (((((ρ.push q).push d).push x).push p).push A')
      (.bound 5) (.bound 6) (.bound 3) (.bound 7) (.bound 1) .newest seed v d' T' p' vw dd tt pp
  constructor
  · rintro ⟨q,qp,qH⟩
    obtain ⟨_,sat'⟩ := (hr q).mp qH
    obtain ⟨d₁,x₁,p₁,A₁,pa,dp₁,a₁,xA⟩ := (read q).mp sat'
    obtain ⟨rfl,rfl⟩ := I.injective qp pa
    obtain rfl := fn.2 d p p₁ dp dp₁
    obtain ⟨b',bb,bmin⟩ := (localRead q A₁).mp a₁
    have eq := vp_minbad_unique (la_model_zf_l U Z seed.transitive) amin bmin
    have eqA : A=A₁ := aa.symm.trans ((congrArg Subtype.val eq).trans bb)
    exact eqA.symm ▸ xA
  · intro xA
    obtain ⟨q,qp⟩ := I.total d x
    exact ⟨q,qp,(hr q).mpr ⟨(xr q).mpr ⟨d,dD,x,xR,qp⟩,(read q).mpr
      ⟨d,x,p,A,qp,dp,(localRead q A).mpr ⟨a',aa,amin⟩,xA⟩⟩⟩
#print axioms vp_strategic_payoff_table
end UltimateL.RouteCol

