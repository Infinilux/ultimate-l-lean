import UBBooleanTraceInfinity
import UltimateL_Intro_PreorderTransfer
namespace UltimateL.RouteOrdGame
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal LargeCardinal Descriptive Pmax
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
open UltimateL.HODSeat.UBScaleSource
variable {M N : Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF)

set_predicate OrdPacketSeed / ordPacketSeed_m (c x U) in M using Z.1 := ⟪∃ p, pair_sat_l(p,c,x) ∧ tc_sat_l(p,U)⟫
private def pslots : Fin 2 → Term 3 := fun i=>[.bound 2,.bound 1].get i
private noncomputable def localBody (p : Formula 1 2) : Formula 1 2 :=
  .existsE (.conj (ordPacketSeed_m (.bound 2) (.bound 1) .newest)
    (rel jensenClass p .newest pslots))
private theorem bodyClosed {p : Formula 1 2} (hc:p.FreeClosed) : (localBody p).FreeClosed :=
  ⟨ordPacketSeed_m_freeClosed _ _ _ rfl rfl rfl,rel_closed jensenClass p hc _ _ rfl
    (Fin.cases rfl (Fin.cases rfl fun i=>i.elim0))⟩
private noncomputable def readSch (p : Formula 1 2) (hc:p.FreeClosed) : UnarySchema 1 :=
 ⟨closedₛ[bodyClosed hc] localBody p⟩
def pcEnv {c x U:M.Domain} (s:Seed (M:=M) c x U) : Env (relativeModel Z U) 2 :=
  ⟨fun i=>[⟨c,s.contains_left Z⟩,⟨x,s.contains_right Z⟩].get i,fun _=>⟨x,s.contains_right Z⟩⟩

include W in
/-- A family read by one actual first-order test in L(c,x) is a set in every
same-real inner model containing c. The witness is constructed there by separation. -/
theorem real_family_down_from_local_packet (e:FullMap N M) (inner:Im_d e.map)
    {R c:N.Domain} {B:M.Domain} (sub:M.MemberSubset B (e.map R))
    (p:Formula 1 2) (hc:p.FreeClosed)
    (read:∀ x,M.mem x (e.map R) → ∀ U (s:Seed (M:=M) (e.map c) x U),
      M.mem x B ↔ Formula.satisfies (pcEnv Z s) p) :
    ∃ A:N.Domain,e.map A=B := by
  let ρ : Env N 1 := ⟨fun _=>c,fun _=>c⟩
  obtain ⟨A,cut⟩ := ZF.separates_l W (readSch p hc) ρ R
  have cell (x:N.Domain) (xr:N.mem x R) (U:N.Domain) (s:Seed (M:=N) c x U) :
      Formula.satisfies ((ρ.push x).push U) (rel jensenClass p .newest pslots) ↔ M.mem (e.map x) B := by
    let s' := s.image Z W inner
    have ⟨j,cls,jj⟩ := nested_jensen Z W inner s'.transitive U (fun _=>Iff.rfl)
    refine (cls.rel_sat p hc _ _ _ (pcEnv Z s') rfl ?_).trans (read _ (e.mem.mpr xr) _ s').symm
    refine Fin.cases ?_ (Fin.cases ?_ (fun i=>i.elim0))
    · apply e.inj
      exact (jj ((pcEnv Z s').bound 0)).symm
    · apply e.inj
      exact (jj ((pcEnv Z s').bound 1)).symm
  have iff (x:N.Domain) (xr:N.mem x R) : N.mem x A ↔ M.mem (e.map x) B := by
    have sep := cut x
    simp only [readSch,schema_eval,localBody,Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      ordPacketSeed_sat_l W] at sep
    constructor
    · intro xa
      obtain ⟨_,U,s,pr⟩ := sep.mp xa
      exact (cell x xr U s).mp pr
    · intro xb
      obtain ⟨U,s⟩ := seed_exists W c x
      exact sep.mpr ⟨xr,U,s,(cell x xr U s).mpr xb⟩
  refine ⟨A,Z.1.eq_of_same_members _ _ (fun y=>?_)⟩
  constructor
  · intro ya
    obtain ⟨x,xa,rfl⟩ := (e.full A y).mp ya
    exact (iff x ((cut x).mp xa).1).mp xa
  · intro yb
    obtain ⟨x,xr,rfl⟩ := (e.full R y).mp (sub y yb)
    exact e.mem.mpr ((iff x xr).mpr yb)

#print axioms real_family_down_from_local_packet
end UltimateL.RouteOrdGame
