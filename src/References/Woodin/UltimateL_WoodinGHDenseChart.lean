import UltimateL_WoodinGHImageRelation

/-! Enumerate zero-padded finite words, including all internal lengths. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open Pmax
variable {ω R f g : M.Domain} (real : Baire_d J ω R)

set_predicate GhChartPad / ghChartPad_m (I E z i j v) in M :=
  ⟪(∃ s ∈ I, rd_entry0_sat_l(s,i,E) ∧ rd_entry0_sat_l(j,v,s)) ∨
    (v = z ∧ ¬ ∃ s ∈ I, rd_entry0_sat_l(s,i,E) ∧ ∃ t, rd_entry0_sat_l(j,t,s))⟫

include real in
theorem gh_dense_chart :
    ∃ D, M.IsSetFunctionFromTo J D ω R ∧ ∀ x, M.mem x R → ∀ n, M.mem n ω →
      ∃ i, M.mem i ω ∧ ∃ u, M.mem u R ∧ Rd_entry_d i u D ∧ Initial (M := M) n x u := by
  obtain ⟨I,words⟩ := ZF.fseq_space_exists_l J Z real.1 ω
  obtainₛ J₀,id' := ⟪idₛ(ω)⟫ using J
  obtain ⟨E,inj⟩ := ZF.countable_fseq_l J Z real.1 ⟨J₀,id'.1⟩ words
  obtain ⟨z,_,zw⟩ := real.1.1.1
  have val (i j : M.Domain) :
      ∃ v, M.mem v ω ∧ GhChartPad I E z i j v ∧ ∀ b, GhChartPad I E z i j b → v = b := by
    by_cases h : ∃ s, M.mem s I ∧ Rd_entry_d s i E ∧ ∃ t, Rd_entry_d j t s
    · obtain ⟨s,si,se,t,jt⟩ := h
      obtain ⟨_,_,sf⟩ := (words s).mp si
      refine ⟨t,sf.output_mem_of_pairMember jt,.inl ⟨s,si,se,jt⟩,?_⟩
      rintro b (⟨r,_,re,jb⟩|⟨_,no⟩)
      · obtain rfl := inj.2 _ _ _ se re
        exact sf.1.2 _ _ _ jt jb
      · exact (no ⟨s,si,se,t,jt⟩).elim
    · refine ⟨z,zw,.inr ⟨fun _ => Iff.rfl,h⟩,?_⟩
      rintro b (⟨s,si,se,jb⟩|⟨eq,_⟩)
      · exact (h ⟨s,si,se,b,jb⟩).elim
      · exact (Z.1.eq_of_same_members _ _ eq).symm
  obtainₛ (point) D,df,read := ⟪i ∈ ω ↦ u ∈ R | u ∈ R ∧ ∀ j ∈ ω, ∀ v,
    rd_entry0_sat_l(j,v,u) ↔ GhChartPad(I,E,z,i,j,v)⟫ using J
  case total =>
    intro i _
    obtainₛ (point) u,uf,law := ⟪j ∈ ω ↦ v ∈ ω | GhChartPad(I,E,z,i,j,v)⟫ using J
    case value => exact fun j _ => val i j
    exact ⟨u,(real.2 u).mpr uf,fun j jw v => (law j v).trans (and_iff_right jw)⟩
  case unique =>
    rintro i _ u v ⟨ur,a⟩ ⟨vr,b⟩
    apply (fn0_of_function_l K ((real.2 u).mp ur)).ext_l Z.1
      (fn0_of_function_l K ((real.2 v).mp vr))
    intro j jw
    obtain ⟨c,_,p,_⟩ := val i j
    exact ⟨c,(a j jw c).mpr p,(b j jw c).mpr p⟩
  refine ⟨D,df,fun x xr n nw => ?_⟩
  obtainₛ s,sc := ⟪x ↾ n⟫ using J
  have sf := sc.isSetFunctionFromTo ((real.2 x).mp xr) (real.1.transitive K n nw)
  have si := (words s).mpr ⟨n,nw,sf⟩
  obtain ⟨i,iw,se⟩ := inj.1.2.2 s si
  obtain ⟨u,ur,iu⟩ := df.2.2 i iw
  refine ⟨i,iw,u,ur,iu,fun j jn v jv => ?_⟩
  exact (((read i u).mp iu).2.2 j (real.1.transitive K n nw j jn) v).mpr
    (.inl ⟨s,si,se,(sc.2 j v).mpr ⟨jn,jv⟩⟩)

#print axioms gh_dense_chart
end UltimateL.Intro.RankMarker
