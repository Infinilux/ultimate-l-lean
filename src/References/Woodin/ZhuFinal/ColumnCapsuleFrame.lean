import ColumnCapsuleRankCollapse
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem vp_finite_seed_from_local_reals {w R A S : M.Domain} (hw : M.IsOmega w) (real : ∀r,M.mem r R→Fn0_d w w r)
    (ne : ∃r,M.mem r R)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S) :
    ∃p,VpFiniteSeed (M:=M) A R S p := by
  obtain ⟨p,pr,tc⟩ := seed
  obtain ⟨r,rR⟩ := ne
  have rf := real r rR
  have natReach n (nw : M.mem n w) : VpSeedReach (M:=M) p n := by
    obtain ⟨o,ow,t,pt,rt⟩ := rf.2.1 n nw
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
      obtain ⟨i,iw,j,jw,pt⟩ := (real r rR').1 t tr
      have zw : M.mem z w := by
        obtain ⟨v,v',vi,vij,tread⟩ := pt
        exact ((tread s).mp st').elim (fun eq=>(vi z).mp (eq ▸ zs') ▸ iw)
          (fun eq=>((vij z).mp (eq ▸ zs')).elim (fun e=>e.symm ▸ iw) (fun e=>e.symm ▸ jw))
      exact natReach b ((hw.isOrdinal K).transitive z zw b bz)
  have pd := (read p).mpr ⟨tc.2.1,.inl rfl⟩
  exact ⟨p,tc.2.1,fun z zp=>(pr z).mp zp,(pr A).mpr (.inl rfl),(pr R).mpr (.inr rfl),
    ar,tc.1,fun z zs=>((read z).mp (tc.2.2 D dt pd z zs)).2⟩


noncomputable def vp_capsule_frame_m : Formula 1 1 :=
  .existsE (.existsE (.existsE (.existsE (
    .conj (vpFiniteSeed_m (.bound 2) (.bound 3) (.bound 1) (.bound 0))
      (.conj (ghReady_m (.bound 1))
        (.forallE (.iff (.mem .newest (.bound 4)) (fn0_m (.bound 5) (.bound 5) .newest))))))))
theorem vp_capsule_frame_closed : vp_capsule_frame_m.FreeClosed := by
  unfold vp_capsule_frame_m
  exact ⟨vpFiniteSeed_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
    ghReady_m_freeClosed _ rfl,⟨rfl,rfl⟩,fn0_m_freeClosed _ _ _ rfl rfl rfl⟩

#print axioms vp_finite_seed_from_local_reals
end UltimateL.RouteCol

