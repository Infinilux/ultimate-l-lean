import UltimateL_WoodinGHCodingChart
import UltimateL_WoodinHODLocalTreeCertificate
import UltimateL_WoodinTaggedCode

/-! Connect the actual GH 9.2 coded model to the HOD forcing certificate.
The models supplying scales/basis and the weak-partition homogeneity
construction are not assumed equal. The latter consumes the genuine
positive presentation proved here from the supplied coded system. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

variable {K : Structure.{u}} (k : K.Models KP) (e : FullMap K M)
local_alias "IK" => kp_pair_l k

/-- The actual bounded Moschovakis input. The universal relation and
norm graph belong to the one coded model; coverage quantifies all
ambient subsets of the one ordinal bound. -/
def GHBoundedCoding (R η U f : K.Domain) : Prop :=
  ∀ S, M.MemberSubset S (e.map η) →
    ∃ r, M.mem r (e.map R) ∧ ∀ i, M.mem i (e.map η) →
      (M.mem i S ↔ ∃ y, M.mem y (e.map R) ∧
        Rd_entry_d r y (e.map U) ∧ Rd_entry_d y i (e.map f))

/-- A coded measure row with true finite-word carrier identification.
All other measure axioms are initially only those of the coded
model. The short-test incidence carriers use the same ordinal bound
as the carrier itself, not a bigger collection of all ultrafilters. -/
structure GHCodedMeasureRow (p n U κ : M.Domain) (η : K.Domain) where
  D : K.Domain
  V : K.Domain
  κ₀ : K.Domain
  h : K.Domain
  same : e.map V = U
  scale : e.map κ₀ = κ
  words : Rq_words_d n p (e.map D)
  bounded : K.IsSetInjectionFromTo IK h D η
  testBound : ∀ a, K.mem a κ₀ → ∀ B, K.IsCartesianProduct IK B a D →
    ∃ g, K.IsSetInjectionFromTo IK g B η
  ultra : Maximal_d (ℳ := K) D V
  complete : Ed_complete_d κ₀ D V

include Z in
/-- Pull each ambient short sequence through the *same* decoding
relation and test it against the old measure. No ambient measure axiom
is an input even though the carrier has its actual ambient meaning. -/
theorem GHCodedMeasureRow.ambient {p n U κ : M.Domain} {R η U₀ f : K.Domain}
    (row : GHCodedMeasureRow k e p n U κ η) (codes : GHBoundedCoding e R η U₀ f) :
    ∃ D, Rq_words_d n p D ∧ Maximal_d (ℳ := M) D U ∧ Ed_complete_d κ D U := by
  obtain ⟨P,hP,qP⟩ := gh_actual_coded_carrier_powerset_of_norm k Z e row.bounded codes
  have liftUltra := gh_ambient_ultrafilter_of_coded_subsets k Z e hP row.ultra
    (fun A sub => ((e.full P A).mp ((qP A).mpr sub)).imp (fun a h => h.2))
  have liftComplete := gh_ambient_completeness_of_coded_incidence k Z e
    (fun a av => row.ultra.1.1 _ av) row.complete (fun a aκ B prod T sub => by
      obtain ⟨g,gF⟩ := row.testBound a aκ B prod
      obtain ⟨Q,_,qQ⟩ := gh_actual_coded_carrier_powerset_of_norm k Z e gF codes
      exact ((e.full Q T).mp ((qQ T).mpr sub)).imp (fun b h => h.2))
  exact ⟨e.map row.D,row.words,by simpa only [row.same] using liftUltra,
    by simpa only [row.same,row.scale] using liftComplete⟩

/-- The exact prefix tower of a real comes from a single coded table.
An incidence bound is supplied for *all* short tree tests at once. -/
structure GHCodedPrefixThread (w p N : M.Domain) (η : K.Domain) where
  w₀ : K.Domain
  p₀ : K.Domain
  N₀ : K.Domain
  L : K.Domain
  B : K.Domain
  hL : K.Domain
  hB : K.Domain
  w_eq : e.map w₀ = w
  p_eq : e.map p₀ = p
  N_eq : e.map N₀ = N
  boundL : K.IsSetInjectionFromTo IK hL L η
  boundB : K.IsSetInjectionFromTo IK hB B η
  prod : K.IsCartesianProduct IK B w₀ L
  bounds : ∀ n U A, Rd_entry_d n U N₀ → K.mem A U → K.MemberSubset A L
  complete : Rq_thread_complete_d w₀ p₀ N₀

include Z in
theorem GHCodedPrefixThread.ambient {w p N : M.Domain} {R η U f : K.Domain}
    (thread : GHCodedPrefixThread k e w p N η) (codes : GHBoundedCoding e R η U f) :
    Rq_thread_complete_d w p N := by
  have result := gh_ambient_joint_completeness_of_coded_norm k Z e thread.boundL
    thread.boundB thread.prod thread.bounds codes thread.complete
  simpa only [thread.w_eq,thread.p_eq,thread.N_eq] using result

/-- The positive Martin system selected by the GH basis argument.
The supplied sign/tree, OD table, and elementary structural section
and coherence clauses are kept separate from the later Jackson
negative highly complete system. -/
structure GHCodedPositivePresentation (w A κ : H.Domain) where
  p : H.Domain
  indices : H.Domain
  Q : H.Domain
  S : H.Domain
  T : H.Domain
  C : M.Domain
  table : M.Domain
  realCodes : K.Domain
  bound : K.Domain
  universal : K.Domain
  norm : K.Domain
  indexWords : Fseq_space_d I w w indices
  pair : H.IsCartesianProduct I Q w p
  space : Fseq_space_d I w Q S
  tree : Tree_d S T
  defn : Od_d table
  fn : Fn0_d indices.val C table
  codes : GHBoundedCoding e realCodes bound universal norm
  rows : ∀ s n U, M.mem n w.val → Fn0_d n w.val s → Rd_entry_d s U table →
    Nonempty (GHCodedMeasureRow k e p.val n U κ.val bound)
  towers : ∀ x, Fn0_d w.val w.val x → Tp_projection_d J w.val w.val Q.val S.val T.val x →
    ∀ N, (∀ n U, Rd_entry_d n U N ↔ M.mem n w.val ∧ PrefixMeasureRow_d w.val x table n U) →
    Td_coherent_tower_d p.val N ∧
    (∀ n, M.mem n w.val → ∃ E, Td_section_test_d w.val p.val Q.val T.val x N n E) ∧
    Nonempty (GHCodedPrefixThread k e w.val p.val N bound)
  sign : ∀ x, Fn0_d w w x → (Tp_projection_d I w w Q S T x ↔ H.mem x A)

noncomputable def GHCodedPositivePresentation.ambient {w A κ : H.Domain}
    (data : GHCodedPositivePresentation Z k e w A κ) : HODStrongPresentation Z w A κ where
  p := data.p
  indices := data.indices
  Q := data.Q
  S := data.S
  T := data.T
  C := data.C
  table := data.table
  indexWords := data.indexWords
  pair := data.pair
  space := data.space
  tree := data.tree
  defn := data.defn
  fn := data.fn
  completeRows := by
    intro s n U nw fs row
    obtain ⟨d⟩ := data.rows s n U nw fs row
    exact d.ambient Z k e data.codes
  hom := by
    intro x fx xp N read
    obtain ⟨coh,sec,⟨d⟩⟩ := data.towers x fx xp N read
    exact ⟨coh,sec,d.ambient Z k e data.codes⟩
  sign := data.sign

/-- Feed the checked *positive* GH system into the explicitly cited
cofinal negative-tree step, and then into the actual HOD forcing
construction. This does not code the negative system into the
original Martin model, or assert the weak-partition step as Lean
axiom or already verified proof. -/
theorem gh_local_negative_tree_baire_of_coded_positive
    (d : RankCut W) (C : (d.model W).Models ZFC)
    {w R A B κ₀ : H.Domain} (wD : H.mem w d.X) (real : Baire_d I w R)
    (count : ∃ f : Nat → H.Domain, Function.Surjective f)
    (positive : GHCodedPositivePresentation Z k e w A κ₀)
    (negative : HODStrongPresentation Z w A κ₀ →
      ∀ τ μ, H.IsOrdinal τ → H.IsOrdinal μ → H.mem τ d.α → H.mem μ d.α →
       ∃ κ, H.IsOrdinal κ ∧ H.mem w κ ∧ H.mem τ κ ∧ H.mem μ κ ∧
        Nonempty (HODStrongPresentation Z w B κ)) :
    LocalTreeBaire W d w R B :=
  hod_local_tree_baire_of_strong_presentations Z d C wD real count
    (negative (positive.ambient Z k e))

/-- The GH 9.3 tagged code and each of its decoded columns receive the
local UB test in the actual HOD rank cut. Only the source negative
Martin–Solovay homogeneity step remains abstract, not the HOD forcing
complements, complement closure, or prefix reductions. -/
theorem gh_local_tagged_ub_of_coded_positive
    (d : RankCut W) (C : (d.model W).Models ZFC)
    {w R A B X Y z a κ₀ : H.Domain} (wD : H.mem w d.X) (real : Baire_d I w R)
    (count : ∃ f : Nat → H.Domain, Function.Surjective f)
    (zero : ∀ i, ¬ H.mem i z) (hz : H.mem z w) (ha : H.mem a w) (ne : z ≠ a)
    (tag : UltimateL.Intro.Wadge.Tagged (M := H) w z a R X Y A)
    (signs : ∀ x, H.mem x R → (H.mem x A ↔ ¬ H.mem x B))
    (positive : GHCodedPositivePresentation Z k e w A κ₀)
    (negative : HODStrongPresentation Z w A κ₀ →
      ∀ τ μ, H.IsOrdinal τ → H.IsOrdinal μ → H.mem τ d.α → H.mem μ d.α →
       ∃ κ, H.IsOrdinal κ ∧ H.mem w κ ∧ H.mem τ κ ∧ H.mem μ κ ∧
        Nonempty (HODStrongPresentation Z w B κ)) :
    LocalUBAt W d w R A ∧ LocalUBAt W d w R X ∧ LocalUBAt W d w R Y := by
  have trees := gh_local_negative_tree_baire_of_coded_positive Z k e d C wD real count positive negative
  have ubB := localUBAt_of_local_complement W d (hod_zfc Z) (ZFC.models_zf_l C) count real trees
  have ubA := localUBAt_compl W d ⟨z,hz⟩ signs ubB
  exact ⟨ubA,localUBAt_components W d real zero hz ha ne tag ubA⟩

#print axioms GHCodedMeasureRow.ambient
#print axioms GHCodedPrefixThread.ambient
#print axioms GHCodedPositivePresentation.ambient
#print axioms gh_local_negative_tree_baire_of_coded_positive
#print axioms gh_local_tagged_ub_of_coded_positive
end UltimateL.Intro.RankMarker
