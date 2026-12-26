import ColumnFixedHCReadyHull
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Finite membership descent from a pair of real sets. Naturals
reachable as digits of the constant real ensure no unbounded
transitive-closure oracle is required for the seed certificate. -/
set_predicate VpSeedReach / vpSeedReach_m (p z) in M using Z.1 :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(z,p)∨z∈p∨(∃a∈p,z∈a)∨(∃a∈p,∃r∈a,z∈r)∨
    (∃a∈p,∃r∈a,∃t∈r,z∈t)∨(∃a∈p,∃r∈a,∃t∈r,∃s∈t,z∈s)⟫
set_predicate VpFiniteSeed / vpFiniteSeed_m (A R S p) in M using Z.1 :=
  ⟪p∈S∧(∀z∈p,Formula.satisfies_extensionalEq_iff_eq(z,A)∨Formula.satisfies_extensionalEq_iff_eq(z,R))∧A∈p∧R∈p∧(∀a∈A,a∈R)∧
    (∀a∈S,∀b∈a,b∈S)∧(∀z∈S,VpSeedReach(p,z))⟫

theorem vpSeedReach_delta {n} (p z : Term n) : (vpSeedReach_m p z).IsDelta0 := by
  dsimp [vpSeedReach_m]
  repeat first | constructor | apply Formula.IsDelta0.atom

theorem vpFiniteSeed_delta {n} (A R S p : Term n) : (vpFiniteSeed_m A R S p).IsDelta0 := by
  dsimp [vpFiniteSeed_m]
  repeat first | apply vpSeedReach_delta | constructor | apply Formula.IsDelta0.atom

theorem vp_finite_seed_sound {A R S p : M.Domain}
    (data : VpFiniteSeed (M:=M) A R S p) : Seed (M:=M) A R S ∧ M.MemberSubset A R := by
  obtain ⟨ps,pair,aP,rP,ar,st,reach⟩ := data
  refine ⟨⟨p,fun z=>⟨pair z,fun q=>q.elim (fun eq=>eq.symm ▸ aP) (fun eq=>eq.symm ▸ rP)⟩,
    st,ps,?_⟩,ar⟩
  intro U ut pu z zs
  rcases reach z zs with eq|zp|⟨a,ap,za⟩|⟨a,ap,r,ra,zr⟩|⟨a,ap,r,ra,t,tr,zt⟩|⟨a,ap,r,ra,t,tr,s,st',zs'⟩
  · exact eq.symm ▸ pu
  · exact ut p pu z zp
  · exact ut a (ut p pu a ap) z za
  · exact ut r (ut a (ut p pu a ap) r ra) z zr
  · exact ut t (ut r (ut a (ut p pu a ap) r ra) t tr) z zt
  · exact ut s (ut t (ut r (ut a (ut p pu a ap) r ra) t tr) s st') z zs'

theorem vp_finite_seed_exists {w R A S : M.Domain} (real : Baire_d I w R)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S) :
    ∃p,VpFiniteSeed (M:=M) A R S p := by
  obtain ⟨p,pr,tc⟩ := seed
  obtain ⟨o,oe,ow⟩ := real.1.1.1
  obtain ⟨r,rf,rd⟩ := ZF.exists_constantFunction Z I (source:=w) ow
  have rR := (real.2 r).mpr rf
  have natReach n (nw : M.mem n w) : VpSeedReach (M:=M) p n := by
    obtain ⟨t,pt,rt⟩ := (rd n o).mpr ⟨nw,rfl⟩
    obtain ⟨s,v,sn,vno,read⟩ := pt
    exact .inr (.inr (.inr (.inr (.inr ⟨R,(pr R).mpr (.inr rfl),r,rR,t,rt,s,(read s).mpr (.inl rfl),(sn n).mpr rfl⟩))))
  let ρ : Env M 1 := ⟨fun _=>p,fun _=>p⟩
  let φ : UnarySchema 1 := ⟨closedₛ vpSeedReach_m (.bound 1) .newest⟩
  obtain ⟨D,dr⟩ := ZF.separation_exists_d Z φ ρ S
  have read z : M.mem z D↔M.mem z S∧VpSeedReach (M:=M) p z := by
    simp only [dr,ρ,φ,schema_eval,vpSeedReach_sat_l Z]; rfl
  have dt : M.TransitiveSet D := by
    intro z zd b bz
    obtain ⟨zs,reach⟩ := (read z).mp zd
    apply (read b).mpr
    refine ⟨tc.1 z zs b bz,?_⟩
    rcases reach with eq|zp|⟨a,ap,za⟩|⟨a,ap,r,ra,zr⟩|⟨a,ap,r,ra,t,tr,zt⟩|⟨a,ap,r,ra,t,tr,s,st',zs'⟩
    · exact .inr (.inl (eq ▸ bz))
    · exact .inr (.inr (.inl ⟨z,zp,bz⟩))
    · exact .inr (.inr (.inr (.inl ⟨a,ap,z,za,bz⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨a,ap,r,ra,z,zr,bz⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨a,ap,r,ra,t,tr,z,zt,bz⟩))))
    · have rR' : M.mem r R := ((pr a).mp ap).elim (fun eq=>ar r (eq ▸ ra)) (fun eq=>eq ▸ ra)
      obtain ⟨i,iw,j,jw,pt⟩ := (fn0_of_function_l K ((real.2 r).mp rR')).1 t tr
      have zw : M.mem z w := by
        obtain ⟨v,v',vi,vij,tread⟩ := pt
        exact ((tread s).mp st').elim (fun eq=>(vi z).mp (eq ▸ zs') ▸ iw)
          (fun eq=>((vij z).mp (eq ▸ zs')).elim (fun e=>e.symm ▸ iw) (fun e=>e.symm ▸ jw))
      exact natReach b ((real.1.isOrdinal K).transitive z zw b bz)
  have pd := (read p).mpr ⟨tc.2.1,.inl rfl⟩
  exact ⟨p,tc.2.1,fun z zp=>(pr z).mp zp,(pr A).mpr (.inl rfl),(pr R).mpr (.inr rfl),
    ar,tc.1,fun z zs=>((read z).mp (tc.2.2 D dt pd z zs)).2⟩

#print axioms vp_finite_seed_exists
#print axioms vp_finite_seed_sound
end UltimateL.RouteCol
