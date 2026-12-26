import UBOrdUnrestrictedHomTables
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.RankMarker UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w k : M.Domain} {P Q I G T C F : M.Domain}
  (hw : M.IsOmega w) (dc : Dc_d J w)
  (ord : M.IsOrdinal P) (index : Fseq_space_d J w w I)
  (pair : M.IsCartesianProduct J Q w P) (space : Fseq_space_d J w Q G)
  (tree : Tree_d G T) (tab : Fn0_d I C F)
  (rows : ∀ s n U, M.mem n w → Fn0_d n w s → Rd_entry_d s U F →
    ∃ X, Rq_words_d n P X ∧ Maximal_d (ℳ := M) X U ∧ Cc_d w X U)
  (hom : StrongPrefixHomogeneity Z w P Q G T F)
  {test : M.Domain → Prop}
  (positive : ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q G T x ↔ test x))

include hw dc ord index pair space tree  tab rows hom positive

set_option maxHeartbeats 950000 in
theorem gh_unrestricted_homogeneous_witness
    (wk : M.mem w k) (pk : M.mem P k)
    (reg : M.IsRegularCardinal J k) (weak : GhWeakPartition Z w k) :
    ∃ p D B S V E, M.IsOrdinal p ∧ M.IsCartesianProduct J D w p ∧
      Fseq_space_d J w D B ∧ Tree_d B S ∧ Fn0_d I V E ∧
      (∀ s n U, M.mem n w → Fn0_d n w s → Rd_entry_d s U E →
        ∃ X, Rq_words_d n p X ∧ Maximal_d (ℳ := M) X U ∧ Ed_complete_d k X U) ∧
      StrongPrefixHomogeneity Z w p D B S E ∧
      (∀ x, Fn0_d w w x → (Tp_projection_d J w w D B S x ↔ ¬ test x)) ∧
      ((∃ x, Fn0_d w w x ∧ test x) → ∀ s n U, Fn0_d n w s → (∃ i, M.mem i n) →
        Rd_entry_d s U E → Ed_nonprincipal_d (M := M) U) := by
  have ok := reg.isCardinal.1
  obtain ⟨p,op,alpha⟩ := gh_alphabet Z hw wk index tab dc ok rows
  obtainₛ D,prod := ⟪w × p⟫ using J
  obtain ⟨B,bs⟩ := ZF.fseq_space_exists_l J Z hw D
  obtain ⟨S,st,label⟩ := gh_label_tree Z w P k Q T F p D B
  obtain ⟨_,L,lf,src⟩ := gh_unrestricted_sources Z (Q:=Q) (T:=T) hw ok index
  obtain ⟨_,E,ef,maps⟩ := gh_unrestricted_maps Z (Q:=Q) (T:=T) hw wk ok index tab alpha
  have assign := gh_stage_assignments Z hw wk reg weak ord pk index tab alpha src maps lf ef
  have sound : ∀ x, Fn0_d w w x → Tp_projection_d J w w D B S x → ¬ test x := by
    intro x xf neg hit
    refine gh_label_tree_sound Z hw dc index tab ?_ hom prod bs label xf neg ((positive x xf).mpr hit)
    intro s n U nw sf su
    obtain ⟨X,xs,ultra,_⟩ := rows s n U nw sf su
    exact ⟨X,xs,ultra.1⟩
  have lift : ∀ x, Fn0_d w w x → ¬ test x →
      Nonempty (GhBranchAssignments (M := M) w k p L E D B S x) := by
    intro x xf no
    exact gh_label_lift Z hw wk reg weak ord pk index tab alpha src maps pair space tree prod bs label
      xf (fun pos => no ((positive x xf).mp pos))
  obtain ⟨V,A,af,graph,read⟩ := gh_club_table Z hw wk reg assign
  refine ⟨p,D,B,S,V,A,op,prod,bs,st,af,?_,?_,?_,?_⟩
  · exact fun s _ U _ sn su => gh_club_row_measure Z hw wk reg assign sn (((read s U).mp su).2)
  · exact gh_club_strong Z hw wk reg assign bs (fun x xf xp => lift x xf (sound x xf xp)) af read
  · intro x xf
    refine ⟨sound x xf,fun no => ?_⟩
    obtain ⟨d⟩ := lift x xf no
    exact GhBranchAssignments.projects Z reg d xf
  · rintro ⟨x,xf,hit⟩ s n U sf ne su
    obtain ⟨q,_,br,_⟩ := (positive x xf).mpr hit
    obtain ⟨e,empty,ew⟩ := hw.1.1
    have et := br e ((space e).mpr ⟨e,ew,fn0_function_l K (gh_empty_word empty Q)⟩)
      (fun i hi => (empty i hi).elim)
    exact gh_diffuse_row Z hw wk reg index tab rows space tree ⟨e,et⟩ src maps assign sf ne
      (((read s U).mp su).2)


#print axioms gh_unrestricted_homogeneous_witness
end UltimateL.HODSeat.UBScaleSource
