import UltimateL_WoodinHCJensenDescent

/-! Countable calibration for literal HC values in the decoded
transitive model. The calibration graph is constructed by saturation
from two countable enumeration functions. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Sealing LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate GhPredEq / ghPredEq_m (D P a b) in M :=
  ⟪∀ t ∈ D, rd_entry0_sat_l(t,a,P) ↔ rd_entry0_sat_l(t,b,P)⟫

private theorem ghPredEq_refl (D P a : M.Domain) : GhPredEq D P a a :=
  fun _ _ => Iff.rfl

/-- H enumerates the actual transitive HC cover, while C lists a
matching sequence of raw names. Exhaustion is only modulo
predecessor equality; unique raw names are not required. -/
structure GhCountedChart (ω D P T H C : M.Domain) : Prop where
  ground : M.IsSetFunctionFromTo I H ω T
  onto : M.IsSetSurjectiveOnto I H ω T
  names : M.IsSetFunctionFromTo I C ω D
  atoms : ∀ i j a b s t, Rd_entry_d i s H → Rd_entry_d j t H →
    Rd_entry_d i a C → Rd_entry_d j b C → (Rd_entry_d a b P ↔ M.mem s t)
  exhaust : ∀ i a b, Rd_entry_d i a C → M.mem b D → Rd_entry_d b a P →
    ∃ j c, Rd_entry_d j c C ∧ GhPredEq D P c b

include Z in
/-- Lift a chart of representatives to a full anchor relation by
collecting all names equivalent to one of the chart names. This is
an actual separated set, including when the ambient model lacks AC. -/
theorem gh_saturate_counted_chart {ω D P T H C : M.Domain}
    (tr : M.TransitiveSet T)
    (m : GhCountedChart Z ω D P T H C)
    (congr : ∀ a b, M.mem a D → M.mem b D → GhPredEq D P a b →
      ∀ p, M.mem p D → Rd_entry_d a p P → Rd_entry_d b p P) :
    ∃ A, (∀ s a, Rd_entry_d s a A → M.mem a D) ∧
      (∀ s a, Rd_entry_d s a A → ∀ b, M.mem b D →
        (Rd_entry_d b a P ↔ ∃ t, M.mem t s ∧ Rd_entry_d t b A)) ∧
      (∀ s a t, Rd_entry_d s a A → M.mem t s → ∃ b, Rd_entry_d t b A) ∧
      ∀ i s a, Rd_entry_d i s H → Rd_entry_d i a C → Rd_entry_d s a A := by
  obtainₛ V,hV := ⟪T ∪ D⟫
  obtainₛ A, _rel, rl := ⟪s, a ∈ V | s ∈ T ∧ a ∈ D ∧
    ∃ i ∈ ω, ∃ c ∈ D, rd_entry0_sat_l(i,s,H) ∧ rd_entry0_sat_l(i,c,C) ∧ GhPredEq(D,P,c,a)⟫ using I
  have read s a : Rd_entry_d s a A ↔ M.mem s T ∧ M.mem a D ∧
      ∃ i, M.mem i ω ∧ ∃ c, M.mem c D ∧
        Rd_entry_d i s H ∧ Rd_entry_d i c C ∧ GhPredEq D P c a := by
    refine (rl s a).trans ⟨fun h => h.2.2,fun h => ?_⟩
    exact ⟨(hV s).mpr (.inl h.1),(hV a).mpr (.inr h.2.1),h⟩
  have row i s a (is : Rd_entry_d i s H) (ia : Rd_entry_d i a C) : Rd_entry_d s a A := by
    exact (read s a).mpr ⟨m.ground.output_mem_of_pairMember is,m.names.output_mem_of_pairMember ia,
      i,m.ground.input_mem_of_pairMember is,a,m.names.output_mem_of_pairMember ia,is,ia,
        ghPredEq_refl D P a⟩
  refine ⟨A,fun s a sa => ((read s a).mp sa).2.1,?_,?_,row⟩
  · intro s a sa b bD
    obtain ⟨sT,aD,i,iw,aa,aaD,is,ia,ka⟩ := (read s a).mp sa
    constructor
    · intro ba
      have baa := (ka b bD).mpr ba
      obtain ⟨j,bb,jb,kb⟩ := m.exhaust i aa b ia bD baa
      have bbD := m.names.output_mem_of_pairMember jb
      have jw := m.names.input_mem_of_pairMember jb
      obtain ⟨t,tT,jt⟩ := m.ground.2.2 j jw
      have bba := congr b bb bD bbD (fun z hz => (kb z hz).symm) aa aaD baa
      have ts := (m.atoms j i bb aa t s jt is jb ia).mp bba
      exact ⟨t,ts,(read t b).mpr ⟨tT,bD,j,jw,bb,bbD,jt,jb,kb⟩⟩
    · rintro ⟨t,ts,tb⟩
      obtain ⟨tT,_,j,jw,bb,bbD,jt,jb,kb⟩ := (read t b).mp tb
      have bba := (m.atoms j i bb aa t s jt is jb ia).mpr ts
      exact (ka b bD).mp (congr bb b bbD bD kb aa aaD bba)
  · intro s a t sa ts
    have tT := tr s ((read s a).mp sa).1 t ts
    obtain ⟨j,jw,jt⟩ := m.onto t tT
    obtain ⟨b,bD,jb⟩ := m.names.2.2 j jw
    exact ⟨b,row j t b jt jb⟩

include Z in
/-- An HC calibration chart recovers a literal actual object from
the raw collapse. In particular this proves x is literally itself
when T is a transitive countable cover of the real x. -/
theorem gh_counted_chart_fixed {ω D P T H C Y F i s a y : M.Domain}
    (tr : M.TransitiveSet T) (m : GhCountedChart Z ω D P T H C)
    (wf : Wc_map_d D P Y F)
    (congr : ∀ a b, M.mem a D → M.mem b D → GhPredEq D P a b →
      ∀ p, M.mem p D → Rd_entry_d a p P → Rd_entry_d b p P)
    (is : Rd_entry_d i s H) (ia : Rd_entry_d i a C) (ay : Rd_entry_d a y F) :
    y = s := by
  obtain ⟨A,chart,pred,full,row⟩ := gh_saturate_counted_chart Z tr m congr
  exact collapsed_anchor Z (T := T) wf chart pred full (row i s a is ia) ay

set_predicate GhChartSelect / ghChartSelect_m (H F i a) in M :=
  ⟪∃ x, rd_entry0_sat_l(i,x,H) ∧ rd_entry0_sat_l(a,x,F)⟫

include Z in
/-- For an actual well-presented source level, only countable real
choice is used to construct the matching source chart. The arbitrary
choice of source names is kept inside a countable sequence that will
be existentially selected again on the smaller HC side. -/
theorem gh_counted_chart_in_source {ω D P T H Y F : M.Domain}
    (choice : Rcc_d I ω D) (tr : M.TransitiveSet T) (sub : M.MemberSubset T Y)
    (hF : M.IsSetFunctionFromTo I H ω T) (hO : M.IsSetSurjectiveOnto I H ω T)
    (wf : Wc_map_d D P Y F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F →
      (Rd_entry_d a b P ↔ M.mem x y)) :
    ∃ C, GhCountedChart Z ω D P T H C ∧
      ∀ i t a, Rd_entry_d i t H → Rd_entry_d i a C → Rd_entry_d a t F := by
  let k := ZF.modelsKP Z
  have cc : Cc_d I ω D := fun R tot => choice ω R (fun _ => id) tot
  let ρ : Env M 2 := ⟨fun i => [H,F].get i,fun _ => H⟩
  let φ : BinarySchema 2 :=
    ⟨closedₛ ghChartSelect_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  have sat i a : φ.denote ρ i a ↔ ∃ t, Rd_entry_d i t H ∧ Rd_entry_d a t F :=
    ghChartSelect_sat_l Z.1 ((ρ.push i).push a) (.bound 2) (.bound 3) (.bound 1) .newest
  obtain ⟨C,cF,choose⟩ := cc_schema_l I Z cc φ ρ (by
    intro i iw
    obtain ⟨t,tT,it⟩ := hF.2.2 i iw
    obtain ⟨a,aD,at'⟩ := wf.onto t (sub t tT)
    exact ⟨a,aD,(sat i a).mpr ⟨t,it,at'⟩⟩)
  have join (i t a : M.Domain) (it : Rd_entry_d i t H) (ia : Rd_entry_d i a C) :
      Rd_entry_d a t F := by
    obtain ⟨u,iu,au⟩ := (sat i a).mp (choose i a ia)
    exact hF.1.2 i u t iu it ▸ au
  refine ⟨C,⟨hF,hO,cF,fun i j a b s t is jt ia jb => edge a b s t (join i s a is ia)
    (join j t b jt jb),?_⟩,join⟩
  intro i a b ia bD ba
  obtain ⟨s,sT,is⟩ := hF.2.2 i (cF.input_mem_of_pairMember ia)
  obtain ⟨t,tY,bt⟩ := wf.function.2.1 b bD
  have ts := (edge b a t s bt (join i s a is ia)).mp ba
  have tT := tr s sT t ts
  obtain ⟨j,jω,jt⟩ := hO t tT
  obtain ⟨c,cD,jc⟩ := cF.2.2 j jω
  refine ⟨j,c,jc,?_⟩
  intro v vD
  obtain ⟨u,uY,vu⟩ := wf.function.2.1 v vD
  exact (edge v c u t vu (join j t c jt jc)).trans (edge v b u t vu bt).symm

#print axioms gh_counted_chart_in_source
#print axioms gh_saturate_counted_chart
#print axioms gh_counted_chart_fixed
end UltimateL.Intro.RankMarker
