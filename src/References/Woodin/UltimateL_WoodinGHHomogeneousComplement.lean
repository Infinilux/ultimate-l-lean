import UltimateL_WoodinGHRootDiffuse

/-! # A homogeneous complement from a weak partition cardinal

A single OD countably complete homogeneous system on the positive tree
suffices. The new tree, finite measures, projection equivalence and
simultaneous thread completeness are constructed here. The positive
system and the weak partition cardinal remain inputs. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)

include Z in
theorem gh_words_od {ω Y B : M.Domain} (hw : M.IsOmega ω) (oy : Od_d Y)
    (words : Fseq_space_d J ω Y B) : Od_d B := by
  let φ : UnarySchema 2 := ⟨closedₛ fseq_space_m (𝒞 := kpair_convention_l) (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [ω,Y].get i,fun _ => ω⟩
  apply (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
  refine ob_closed_l Z ω φ ρ (Fin.cases (ob_parameter_l Z ω)
    (Fin.cases (ob_of_od_l Z ω oy) (fun i => i.elim0))) ?_
  intro A
  have law : φ.denote ρ A ↔ Fseq_space_d J ω Y A := by
    simp only [φ,schema_eval,fseq_space_sat_l J Z.1]
    rfl
  exact law.trans ⟨fun h => Z.1.eq_of_same_members A B fun x => (h x).trans (words x).symm,
    fun eq => eq.symm ▸ words⟩

variable {w k : H.Domain} {P Q I G T C F : M.Domain}
  (hw : M.IsOmega w.val) (dc : Dc_d J w.val)
  (ord : M.IsOrdinal P) (index : Fseq_space_d J w.val w.val I)
  (pair : M.IsCartesianProduct J Q w.val P) (space : Fseq_space_d J w.val Q G)
  (tree : Tree_d G T) (ot : Od_d T) (of' : Od_d F) (tab : Fn0_d I C F)
  (rows : ∀ s n U, M.mem n w.val → Fn0_d n w.val s → Rd_entry_d s U F →
    ∃ X, Rq_words_d n P X ∧ Maximal_d (ℳ := M) X U ∧ Cc_d w.val X U)
  (hom : StrongPrefixHomogeneity Z w.val P Q G T F)
  {test : M.Domain → Prop}
  (positive : ∀ x, Fn0_d w.val w.val x → (Tp_projection_d J w.val w.val Q G T x ↔ test x))

include hw dc ord index pair space tree ot of' tab rows hom positive

set_option maxHeartbeats 950000 in
theorem gh_homogeneous_witness
    (wk : M.mem w.val k.val) (pk : M.mem P k.val)
    (reg : M.IsRegularCardinal J k.val) (weak : GhWeakPartition Z w.val k.val) :
    ∃ p D B S V E, M.IsOrdinal p ∧ M.IsCartesianProduct J D w.val p ∧
      Fseq_space_d J w.val D B ∧ Tree_d B S ∧ Od_d S ∧ Od_d E ∧ Fn0_d I V E ∧
      (∀ s n U, M.mem n w.val → Fn0_d n w.val s → Rd_entry_d s U E →
        ∃ X, Rq_words_d n p X ∧ Maximal_d (ℳ := M) X U ∧ Ed_complete_d k.val X U) ∧
      StrongPrefixHomogeneity Z w.val p D B S E ∧
      (∀ x, Fn0_d w.val w.val x → (Tp_projection_d J w.val w.val D B S x ↔ ¬ test x)) ∧
      ((∃ x, Fn0_d w.val w.val x ∧ test x) → ∀ s n U, Fn0_d n w.val s → (∃ i, M.mem i n) →
        Rd_entry_d s U E → Ed_nonprincipal_d (M := M) U) := by
  have ow := od_ordinal_l Z (hw.isOrdinal K)
  have ok := reg.isCardinal.1
  have oi := gh_words_od Z hw ow index
  have oP := od_ordinal_l Z ord
  have oQ := (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_product_l Z w.val (ob_parameter_l Z w.val) (ob_ordinal_l Z w.val ord) pair)
  obtain ⟨p,op,alpha⟩ := gh_alphabet Z hw wk index tab dc ok rows
  obtainₛ D,prod := ⟪w.val × p⟫ using J
  obtain ⟨B,bs⟩ := ZF.fseq_space_exists_l J Z hw D
  have od := (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_product_l Z w.val (ob_parameter_l Z w.val) (ob_ordinal_l Z w.val op) prod)
  obtain ⟨S,st,label⟩ := gh_label_tree Z w.val P k.val Q T F p D B
  have os := gh_label_tree_od Z ow oP (od_ordinal_l Z ok) oQ ot of' (od_ordinal_l Z op) od
    (gh_words_od Z hw od bs) hw label
  obtain ⟨_,L,lf,ol,src⟩ := gh_sources Z hw ok index oi oP oQ ot
  obtain ⟨_,E,ef,oe,maps⟩ := gh_maps Z hw wk ok index tab alpha oi oP oQ ot of' op
  have assign := gh_stage_assignments Z hw wk reg weak ord pk index tab alpha src maps lf ef
  have sound : ∀ x, Fn0_d w.val w.val x → Tp_projection_d J w.val w.val D B S x → ¬ test x := by
    intro x xf neg hit
    refine gh_label_tree_sound Z hw dc index tab ?_ hom prod bs label xf neg ((positive x xf).mpr hit)
    intro s n U nw sf su
    obtain ⟨X,xs,ultra,_⟩ := rows s n U nw sf su
    exact ⟨X,xs,ultra.1⟩
  have lift : ∀ x, Fn0_d w.val w.val x → ¬ test x →
      Nonempty (GhBranchAssignments (M := M) w.val k.val p L E D B S x) := by
    intro x xf no
    exact gh_label_lift Z hw wk reg weak ord pk index tab alpha src maps pair space tree prod bs label
      xf (fun pos => no ((positive x xf).mp pos))
  obtain ⟨V,A,af,graph,read⟩ := gh_club_table Z hw wk reg assign
  have oa := gh_club_table_od Z hw ok op oi ol oe graph
  refine ⟨p,D,B,S,V,A,op,prod,bs,st,os,oa,af,?_,?_,?_,?_⟩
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

set_option maxHeartbeats 950000 in
theorem gh_homogeneous_complement
    (wk : M.mem w.val k.val) (pk : M.mem P k.val)
    (reg : M.IsRegularCardinal J k.val) (weak : GhWeakPartition Z w.val k.val) :
    GhNegativeAt Z w k test := by
  obtain ⟨p,D,B,S,V,A,op,prod,bs,st,os,oa,af,meas,strong,proj,_⟩ :=
    gh_homogeneous_witness Z hw dc ord index pair space tree ot of' tab rows hom positive wk pk reg weak
  exact ⟨p,I,D,B,S,V,A,op,index,prod,bs,st,os,oa,af,meas,strong,proj⟩

theorem gh_homogeneous_systems (d : RankCut W)
    (supply : ∀ τ μ, H.IsOrdinal τ → H.IsOrdinal μ → H.mem τ d.α → H.mem μ d.α →
      ∃ k : H.Domain, H.IsOrdinal k ∧ H.mem w k ∧ H.mem τ k ∧ H.mem μ k ∧ M.mem P k.val ∧
        M.IsRegularCardinal J k.val ∧ GhWeakPartition Z w.val k.val) :
    GhNegativeSystems Z d w test := by
  intro τ μ ht hm ta ma
  obtain ⟨k,hk,wk,tk,mk,pk,reg,weak⟩ := supply τ μ ht hm ta ma
  exact ⟨k,hk,wk,tk,mk,gh_homogeneous_complement Z hw dc ord index pair space tree ot of'
    tab rows hom positive wk pk reg weak⟩

#print axioms gh_words_od
#print axioms gh_homogeneous_complement
#print axioms gh_homogeneous_systems
#print axioms gh_homogeneous_witness
end UltimateL.Intro.RankMarker
