import ColumnVpRankFromBase
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem vp_tc_finite_base_minimal {w κ : M.Domain} (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w κ)
    (items : List M.Domain)
    (small : ∀x,x∈items→∃D,Tc_d (M:=M) x D∧M.CardinalLessOrEqual I D κ) :
    ∃B,M.TransitiveSet B∧M.CardinalLessOrEqual I B κ∧(∀x,x∈items→M.mem x B)∧
      ∀V,M.TransitiveSet V→(∀x,x∈items→M.mem x V)→M.MemberSubset B V := by
  induction items with
  | nil =>
    obtain ⟨e,emp⟩ := KP.exists_empty K
    exact ⟨e,fun a ha=> (emp a ha).elim,ZF.exists_inclusionInjection Z I (fun a ha=>(emp a ha).elim),by simp,fun V _ _ x hx=>(emp x hx).elim⟩
  | cons a l ih =>
    obtain ⟨U,ut,uc⟩ := small a (by simp)
    obtain ⟨V,vt,vc,read,min⟩ := ih (fun x hx=>small x (by simp [hx]))
    obtain ⟨B,br,bt,bc⟩ := vp_transitive_union C ut.1 vt w κ hw inf uc vc
    refine ⟨B,bt,bc,(fun x hx=>by
      rcases List.mem_cons.mp hx with eq|old
      · exact (br x).mpr (.inl (eq.symm ▸ ut.2.1))
      · exact (br x).mpr (.inr (read x old))),?_⟩
    intro W wt cover x xb
    exact ((br x).mp xb).elim (fun xu=>ut.2.2 W wt (cover a (by simp)) x xu) (fun xv=>min W wt (fun y hy=>cover y (by simp [hy])) x xv)


#print axioms vp_tc_finite_base_minimal
end UltimateL.RouteCol
