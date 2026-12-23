import UltimateL_WoodinGHCodedTransfer

/-! A uniform ambient decoder for the *second* GH code's actual row tests.
The first Jensen model which names the OD real is not used. Neither a
pre-existing bound on the alphabet by the ambient Θ nor an internal
enumeration of the ambient ultrafilter is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- A single real-to-subset graph, using the genuinely bounded decoder from
the coded KP model and the actual carrier injection. The output graph is
total on exactly the coded reals and covers every ambient subset. -/
theorem gh_true_row_tests_from_second_decoder {N : Structure.{0}}
    (k : N.Models KP) (e : FullMap N M) {D η h R V f : N.Domain}
    (inj : N.IsSetInjectionFromTo (kp_pair_l k) h D η)
    (codes : GHBoundedCoding e R η V f) :
    ∃ G P, M.IsPowerSetOf P (e.map D) ∧ M.IsSetFunctionFromTo J G (e.map R) P ∧
      M.IsSetSurjectiveOnto J G (e.map R) P := by
  obtain ⟨W,chart⟩ := gh_decoder_chart_from_coded_norm k Z e (R := R) (η := η) (U := V) (f := f)
  let X := e.map D
  let B := e.map η
  let S := e.map R
  let H := e.map h
  let L := e.map W
  have hf : M.IsSetInjectionFromTo J H X B := image_injection_l e.map e.inj e.full inj
  obtainₛ P,pow := ⟪𝒫(X)⟫
  obtainₛ (point) G,gf,read := ⟪r ∈ S ↦ A ∈ P |
    ∀ t, t ∈ A ↔ t ∈ X ∧ ∃ i, rd_entry0_sat_l(t,i,H) ∧ rd_entry0_sat_l(r,i,L)⟫ using J
  case value =>
    intro r _
    obtainₛ A,law := ⟪t ∈ X | ∃ i, rd_entry0_sat_l(t,i,H) ∧ rd_entry0_sat_l(r,i,L)⟫
    exact ⟨A,(pow A).mpr (fun t ta => ((law t).mp ta).1),law,fun C cmp =>
      Z.1.eq_of_same_members A C fun t => (law t).trans (cmp t).symm⟩
  refine ⟨G,P,pow,gf,?_⟩
  intro A ap
  have ax := (pow A).mp ap
  obtainₛ T,it := ⟪i ∈ B | ∃ t ∈ A, rd_entry0_sat_l(t,i,H)⟫
  obtain ⟨r,rr,name⟩ := codes T (fun i ti => ((it i).mp ti).1)
  refine ⟨r,rr,(read r A).mpr ⟨rr,?_⟩⟩
  intro t
  constructor
  · intro ta
    obtain ⟨i,ib,ti⟩ := hf.1.2.2 t (ax t ta)
    exact ⟨ax t ta,i,ti,(chart r i rr ib).mpr
      ((name i ib).mp ((it i).mpr ⟨ib,t,ta,ti⟩))⟩
  · rintro ⟨_,i,ti,ri⟩
    have ib := hf.1.output_mem_of_pairMember ti
    obtain ⟨_,u,ua,ui⟩ := (it i).mp ((name i ib).mpr ((chart r i rr ib).mp ri))
    exact hf.2 u t i ui ti ▸ ua

/-- Every member of the actual ambient measure is in the range of one
internal function on the reals, for precisely the coded row and its bound
in the second model. This does not assert the existence of that model. -/
theorem gh_true_measure_tests_from_second_row {N : Structure.{0}}
    (k : N.Models KP) (e : FullMap N M) {η R V f : N.Domain} {p n U κ : M.Domain}
    (row : GHCodedMeasureRow k e p n U κ η) (codes : GHBoundedCoding e R η V f) :
    ∃ G, M.IsSetFunction J G ∧ ∀ A, M.mem A U →
      ∃ r, M.mem r (e.map R) ∧ Rd_entry_d r A G := by
  obtain ⟨G,P,pow,gf,onto⟩ := gh_true_row_tests_from_second_decoder Z k e row.bounded codes
  obtain ⟨X,words,u,_⟩ := row.ambient Z k e codes
  have eq : X = e.map row.D :=
    Z.1.eq_of_same_members X _ fun t => (words t).trans (row.words t).symm
  refine ⟨G,gf.1,fun A au => onto A ((pow A).mpr ?_)⟩
  exact eq ▸ u.1.1 A au

#print axioms gh_true_row_tests_from_second_decoder
#print axioms gh_true_measure_tests_from_second_row
end UltimateL.Intro.RankMarker
