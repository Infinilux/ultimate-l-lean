import UBEffectiveRankedHullFinal
import UBEffectiveGenericBranch
import ColumnHcGeneralDownN
import YesMetaZFC.SetTheory.Pmax.Parameter.HCAnalytic
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

set_predicate EffSeedExact / effSeedExact_m (H y S p) in M using Z.1 :=
  ⟪p∈S∧H∈p∧y∈p∧(∀a∈p,Formula.satisfies_extensionalEq_iff_eq(a,H)∨Formula.satisfies_extensionalEq_iff_eq(a,y))∧
  Formula.satisfies_isTransitive_iff(S)∧(∀a∈S,a∈H∨Formula.satisfies_extensionalEq_iff_eq(a,H)∨Formula.satisfies_extensionalEq_iff_eq(a,y)∨Formula.satisfies_extensionalEq_iff_eq(a,p))⟫

theorem effSeedExact_delta {n}(H y S p:Term n):(effSeedExact_m H y S p).IsDelta0:=by
  dsimp [effSeedExact_m]
  repeat first | constructor | apply Formula.IsDelta0.atom

theorem eff_seed_exact_sound {H y S p:M.Domain}(h:EffSeedExact (M:=M) H y S p):Seed (M:=M) H y S:=by
  obtain ⟨ps,hp,yp,pair,tr,inside⟩:=h
  have pu:Pair_d M p H y:=fun a=>⟨pair a,fun h=>h.elim (fun e=>e.symm ▸ hp) (fun e=>e.symm ▸ yp)⟩
  refine ⟨p,pu,tr,ps,?_⟩
  intro U ut pp a aS
  have hu:=ut p pp H hp
  have yu:=ut p pp y yp
  rcases inside a aS with h|rfl|rfl|rfl
  · exact ut H hu a h
  · exact hu
  · exact yu
  · exact pp

include Z in
theorem eff_seed_exact_complete {H y S:M.Domain}(tr:M.TransitiveSet H)(sub:M.MemberSubset y H)
    (s:Seed (M:=M) H y S):
    ∃p,M.mem p S∧EffSeedExact (M:=M) H y S p:=by
  obtain ⟨p,pr,tc⟩:=s
  obtain ⟨U,ur⟩:=KP.exists_insert K H H
  obtain ⟨V,vr⟩:=KP.exists_insert K U y
  obtain ⟨A,ar⟩:=KP.exists_insert K V p
  have read a:M.mem a A↔M.mem a H∨a=H∨a=y∨a=p:=(ar a).trans ((or_congr ((vr a).trans (or_congr (ur a) Iff.rfl)) Iff.rfl).trans (by simp [or_assoc]))
  have at':M.TransitiveSet A:=by
    intro a aa v va
    rcases (read a).mp aa with ah|rfl|rfl|rfl
    · exact (read v).mpr (.inl (tr a ah v va))
    · exact (read v).mpr (.inl va)
    · exact (read v).mpr (.inl (sub v va))
    · exact (read v).mpr (.inr (((pr v).mp va).elim .inl (fun h=>.inr (.inl h))))
  have pa:M.mem p A:=(read p).mpr (.inr (.inr (.inr rfl)))
  exact ⟨p,tc.2.1,tc.2.1,(pr H).mpr (.inl rfl),(pr y).mpr (.inr rfl),
    fun a=>(pr a).mp,tc.1,fun a aS=>(read a).mp (tc.2.2 A at' pa a aS)⟩

set_predicate EffBadFields / effBadFields_m (w H F N L T c y x t S p C A G) in M using Z.1 :=
  ⟪Kq_pair_word_d(w,L,N,w,y,x,t)∧branch_sat_l(F,T,t)∧
    EffSeedExact(H,y,S,p)∧w∈A∧rd_entry0_sat_l(w,C,G)∧c∉C⟫

noncomputable def effBadInside:Formula 1 17:=.conj
  (effBadFields_m (.bound 16) (.bound 15) (.bound 14) (.bound 13) (.bound 12) (.bound 11) (.bound 10)
    (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1))
  (rc_cert_m rd_iter_op_s (fun _=>.bound 5) (.bound 2) (.bound 1) .newest)

noncomputable def effBadCore:Formula 1 8:=rt_bexists_m 9 (.bound 0) effBadInside
noncomputable def effBadQuery:Formula 1 7:=.existsE effBadCore

theorem effBadInside_closed:effBadInside.FreeClosed:=by
  constructor
  · apply effBadFields_m_freeClosed <;> rfl
  · exact rc_cert_closed_l _ _ _ _ _ (fun _=>rfl) rfl rfl rfl
theorem effBadCore_closed:effBadCore.FreeClosed:=rt_bexists_closed_l _ _ rfl effBadInside_closed
theorem effBadQuery_closed:effBadQuery.FreeClosed:=effBadCore_closed
theorem effBadInside_delta:effBadInside.IsDelta0:=by
  dsimp [effBadInside,effBadFields_m]
  repeat first | apply kq_pair_word_delta_l | apply rc_cert_delta_l | apply effSeedExact_delta | apply rd_entry0_delta_l | constructor | apply Formula.IsDelta0.atom

theorem effBadCore_delta:effBadCore.IsDelta0:=rt_bexists_delta_l _ effBadInside_delta

#print axioms eff_seed_exact_complete
#print axioms effBadCore_delta
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
