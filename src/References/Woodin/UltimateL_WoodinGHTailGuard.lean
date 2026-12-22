import UltimateL_WoodinGHSwitchOperator

/-! Dropping the first digit is closed in both directions.
The two closed guards are OD and share one finite-word relation. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w I x y d h J₀ : M.Domain}
    (hw : M.IsOmega w) (idx : Fseq_space_d J w w I)

set_predicate GhTailPair / ghTailPair_m (x y) in M :=
  ⟪∀ i j a b, Formula.satisfies_isSuccessor_iff(j,i) → rd_entry0_sat_l(i,a,x) →
    rd_entry0_sat_l(j,b,y) → GhEqual(a,b)⟫

set_predicate GhTailGraphs / ghTailGraphs_m (I B C) in M using J :=
  ⟪Formula.satisfies_isRelation_iff(B) ∧ Formula.satisfies_isRelation_iff(C) ∧
    (∀ s t, rd_entry0_sat_l(s,t,B) ↔ s ∈ I ∧ t ∈ I ∧ GhTailPair(s,t)) ∧
    ∀ s t, rd_entry0_sat_l(s,t,C) ↔ s ∈ I ∧ t ∈ I ∧ GhTailPair(t,s)⟫

include hw idx in
theorem gh_tail_graphs : ∃ B C, Od_d B ∧ Od_d C ∧ GhTailGraphs Z I B C := by
  obtainₛ B,br,lb := ⟪s,t ∈ I | GhTailPair(s,t)⟫ using J
  obtainₛ C,cr,lc := ⟪s,t ∈ I | GhTailPair(t,s)⟫ using J
  have g : GhTailGraphs Z I B C := ⟨br.1,cr.1,lb,lc⟩
  have uniq {B' C'} (g' : GhTailGraphs Z I B' C') : B' = B ∧ C' = C :=
    ⟨g'.1.eq_of_pairMember_iff Z.1 g.1 (fun s t => (g'.2.2.1 s t).trans (lb s t).symm),
      g'.2.1.eq_of_pairMember_iff Z.1 g.2.1 (fun s t => (g'.2.2.2 s t).trans (lc s t).symm)⟩
  have oi := gh_words_od Z hw (od_ordinal_l Z (hw.isOrdinal K)) idx
  let ρ : Env M 1 := ⟨fun _ => I,fun _ => w⟩
  let ψ : UnarySchema 1 := ⟨closedₛ (.existsE (ghTailGraphs_m (.bound 2) (.bound 1) .newest))⟩
  let χ : UnarySchema 2 := ⟨closedₛ ghTailGraphs_m (.bound 2) (.bound 1) .newest⟩
  let η : Env M 2 := ρ.push B
  have ob : Od_d B := by
    apply gh_od_from_parameters Z hw ψ ρ (fun _ => oi)
    intro B'
    have sat : ψ.denote ρ B' ↔ ∃ C', GhTailGraphs Z I B' C' := by
      simp only [ψ,schema_read,Formula.satisfies_exists_iff,ghTailGraphs_sat_l Z Z.1]
      rfl
    exact sat.trans ⟨fun ⟨_,a⟩ => (uniq a).1,fun e => e.symm ▸ ⟨C,g⟩⟩
  refine ⟨B,C,ob,?_,g⟩
  apply gh_od_from_parameters Z hw χ η (Fin.cases ob (fun _ => oi))
  intro C'
  have sat : χ.denote η C' ↔ GhTailGraphs Z I B C' := by
    simp only [χ,schema_read,ghTailGraphs_sat_l Z Z.1]
    rfl
  exact sat.trans ⟨fun a => (uniq a).2,fun e => e.symm ▸ g⟩

include Z hw in
theorem gh_tail_local (xf : Fn0_d w w x) (yf : Fn0_d w w y) :
    GhTailPair (M := M) x y ↔
      ∀ n s t, M.mem n w → Fn0_d n w s → M.MemberSubset s x →
        Fn0_d n w t → M.MemberSubset t y → GhTailPair (M := M) s t := by
  constructor
  · rintro h n s t _ _ sx _ ty i j a b suc ⟨p,pa,ps⟩ ⟨q,qb,qt⟩
    exact h i j a b suc ⟨p,pa,sx p ps⟩ ⟨q,qb,ty q qt⟩
  · intro h i j a b suc ia jb
    obtain ⟨n,sn,nw⟩ := hw.1.2 j (yf.bound_l jb).1
    obtain ⟨s,sf,sc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) nw
    obtain ⟨t,tf,tc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K yf) nw
    have jn := sn.predecessor_mem
    have il := ((hw.isOrdinal K).mem nw).transitive j jn i suc.predecessor_mem
    exact h n s t nw (fn0_of_function_l K sf)
      ((ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sc)
      (fn0_of_function_l K tf) ((ds_restrict_iff_l J tf (fn0_function_l K yf).1).mp tc)
      i j a b suc ((sc.2 i a).mpr ⟨il,ia⟩) ((tc.2 j b).mpr ⟨jn,jb⟩)

#print axioms gh_tail_graphs
#print axioms gh_tail_local
end UltimateL.Intro.RankMarker
