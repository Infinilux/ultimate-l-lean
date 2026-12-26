import UBFixedRawValidPointclass
import ColumnPresentedOrdinalSeedRead
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.HODSeat.RelativeDegree UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2700000
attribute [local irreducible] vpConstructibleGraph

/-- An actual raw diagram pinned to its numerical code has a
countable carrier, not merely a carrier of size η. -/
theorem vp_pinned_raw_diagram_counted {w R η f g c F L P X p d D E B C h:M.Domain}
    (fn:M.IsSetFunctionFromTo I F R η) (fo:M.IsSetSurjectiveOnto I F R η)
    (lf:M.IsSetFunctionFromTo I L R X) (dp:Rd_entry_d d D L)
    (prod:M.IsCartesianProduct I P η η) (pow:M.IsPowerSetOf X P)
    (deck:∀n,M.mem n w→(∃p,M.mem p R∧GhPackedRow w f g c n p)∧∀p,GhPackedRow w f g c n p→Rd_entry_d p n F)
    (diag:VpRawGraphPin w R f g c F L p d false) (mod:VpDiagram η D E B E C h) :
    M.CardinalLessOrEqual I C w := by
  have sub:M.MemberSubset B w := by
    intro i ib
    obtain ⟨iη,ii⟩:=(mod.1 i).mp ib
    exact (((vp_raw_graph_pin_read Z fn fo lf dp prod pow deck false).mp diag i iη i iη).mp ii).2.1
  have ff:=fn0_function_l K mod.2.2.function
  have bij:M.IsSetBijectionFromTo I h B C:=⟨⟨ff,fun i j x ix jx=>mod.2.2.injective _ (ff.input_mem_of_pairMember ix) _ (ff.input_mem_of_pairMember jx)
    _ (ff.output_mem_of_pairMember ix) ix jx⟩,mod.2.2.onto⟩
  obtain ⟨H,hi,_⟩:=ZF.exists_inverseBijection Z I bij
  obtain ⟨G,gi⟩:=ZF.exists_inclusionInjection Z I sub
  exact ZF.exists_compositionInjection Z I hi gi

/-- Exact semantics of the two-raw-chart formula in the ordinal
seed model. The witness is an actual constructible set in L(P0,y),
not merely satisfaction in a locally chosen diagram. -/
theorem vp_constructible_two_raw_read {w R η κ z f g c F L P X p y a py pa s d e zero D E B C h G i:M.Domain}
    (real:Baire_d I w R) (idx:Kc_index_d I w f g)
    (kc:M.IsInfiniteCardinal I w κ) (card:M.IsCardinal I η) (ke:M.mem κ η) (we:M.mem w η)
    (ps:M.MemberSubset p κ) (ze:∀u,¬M.mem u z)
    (prod:M.IsCartesianProduct I P η η) (pow:M.IsPowerSetOf X P)
    (fn:M.IsSetFunctionFromTo I F R η) (fo:M.IsSetSurjectiveOnto I F R η)
    (lf:M.IsSetFunctionFromTo I L R X) (lo:M.IsSetSurjectiveOnto I L R X)
    (deck:∀n,M.mem n w→(∃p,M.mem p R∧GhPackedRow w f g c n p)∧∀p,GhPackedRow w f g c n p→Rd_entry_d p n F)
    (mod₀:VpDiagram η D E B G C h) (ip:Rd_entry_d i p h)
    (si:Rd_entry_d s i F) (de:Rd_entry_d d D L) (ee:Rd_entry_d e E L) (zz:Rd_entry_d zero z F)
    (yr:M.mem y R) (pyr:M.mem py R) (par:M.mem pa R) (yn:Kh_name_d w z f g py y) (an:Kh_name_d w z f g pa a) :
    VpRawTwoChart w R f g c F L vpConstructibleGraph s d e zero py pa↔
      ∃S,Seed (M:=M) p y S∧La_d S a := by
  have sub:M.MemberSubset w η := card.1.transitive.memberSubset we
  have yf:=fn0_of_function_l K ((real.2 y).mp yr)
  unfold VpRawTwoChart
  constructor
  · rintro ⟨d₁,d₁r,e₁,e₁r,d₂,d₂r,e₂,e₂r,dy,ey,da,ea,truth⟩
    obtain ⟨D₁,_,dp₁⟩:=lf.2.2 d₁ d₁r
    obtain ⟨E₁,_,ep₁⟩:=lf.2.2 e₁ e₁r
    obtain ⟨D₂,_,dp₂⟩:=lf.2.2 d₂ d₂r
    obtain ⟨E₂,_,ep₂⟩:=lf.2.2 e₂ e₂r
    obtain ⟨B₁,C₁,h₁,m₁,zy⟩:=vp_raw_named_diagram Z real idx pyr sub prod pow fn fo lf dp₁ ep₁ deck yn dy ey
    obtain ⟨B₂,C₂,h₂,m₂,za⟩:=vp_raw_named_diagram Z real idx par sub prod pow fn fo lf dp₂ ep₂ deck an da ea
    obtain ⟨hsmall,hsi⟩:=vp_pinned_raw_diagram_counted Z fn fo lf dp₂ prod pow deck da m₂
    obtain ⟨hk,hki⟩:=kc.2
    have size:=ZF.exists_compositionInjection Z I hsi hki
    have nat:=vp_small_formula_read Z fn fo lf lo vpConstructibleGraph (fun i=>[s,zero,zero].get i) (fun t=>[i,z,z].get t)
      (fun i=>[d,e,d₁,e₁,d₂,e₂].get i) (fun i=>[D,E,D₁,E₁,D₂,E₂].get i)
      (Fin.cases si (Fin.cases zz (Fin.cases zz (fun i=>i.elim0))))
      (Fin.cases de (Fin.cases ee (Fin.cases dp₁ (Fin.cases ep₁ (Fin.cases dp₂ (Fin.cases ep₂ (fun i=>i.elim0)))))))
    exact (vp_constructible_ordinal_seed_exact Z prod pow mod₀ m₁ m₂ ip zy za ze real.1 kc card ke we ps yf size).mp (nat.mp truth)
  · intro hit
    obtain ⟨d₁,e₁,D₁,E₁,B₁,C₁,h₁,d₁r,e₁r,dp₁,ep₁,dy,ey,m₁,zy⟩:=
      vp_raw_named_diagram_exists Z real idx pyr sub prod pow fn fo lf lo deck yn
    obtain ⟨d₂,e₂,D₂,E₂,B₂,C₂,h₂,d₂r,e₂r,dp₂,ep₂,da,ea,m₂,za⟩:=
      vp_raw_named_diagram_exists Z real idx par sub prod pow fn fo lf lo deck an
    obtain ⟨hsmall,hsi⟩:=vp_pinned_raw_diagram_counted Z fn fo lf dp₂ prod pow deck da m₂
    obtain ⟨hk,hki⟩:=kc.2
    have size:=ZF.exists_compositionInjection Z I hsi hki
    have nat:=vp_small_formula_read Z fn fo lf lo vpConstructibleGraph (fun i=>[s,zero,zero].get i) (fun t=>[i,z,z].get t)
      (fun i=>[d,e,d₁,e₁,d₂,e₂].get i) (fun i=>[D,E,D₁,E₁,D₂,E₂].get i)
      (Fin.cases si (Fin.cases zz (Fin.cases zz (fun i=>i.elim0))))
      (Fin.cases de (Fin.cases ee (Fin.cases dp₁ (Fin.cases ep₁ (Fin.cases dp₂ (Fin.cases ep₂ (fun i=>i.elim0)))))))
    exact ⟨d₁,d₁r,e₁,e₁r,d₂,d₂r,e₂,e₂r,dy,ey,da,ea,nat.mpr
      ((vp_constructible_ordinal_seed_exact Z prod pow mod₀ m₁ m₂ ip zy za ze real.1 kc card ke we ps yf size).mpr hit)⟩

#print axioms vp_pinned_raw_diagram_counted
#print axioms vp_constructible_two_raw_read
end UltimateL.RouteCol
