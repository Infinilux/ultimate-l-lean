import UltimateL_WoodinGHBoundedAssembly
import YesMetaZFC.SetTheory.KP.Ordinal
import YesMetaZFC.SetTheory.CountableChoice

/-! Choose and normalize local interpolants inside the model. The Xᵢ are
specified by the relation X. No tree, ordinal sequence or common bound is
assumed for the family of domains. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhBoundedInterpolation / ghBoundedInterpolation_m (w X E i η) in M using Z, Z.1, K, J :=
  ⟪Formula.satisfies_isOrdinal_iff(η) ∧ ∃ Q F S, Formula.satisfies_isCartesianProduct_iff(Q,w,η) ∧
    fseq_space_sat_l(w,Q,F) ∧ Tree_d(F,S) ∧ ∀ c, Fn0_d(w,w,c) → rd_entry0_sat_l(i,c,X) →
      (tp_projection_sat_l(w,w,Q,F,S,c) ↔ c ∈ E)⟫

theorem gh_bounded_interpolation_common {w X E : M.Domain}
    (hw : M.IsOmega w)
    (loc : ∀ i, M.mem i w → ∃ κ, GhBoundedInterpolation Z w X E i κ) :
    ∃ η Q F, M.IsInfiniteCardinal J w η ∧
      M.IsCartesianProduct J Q w η ∧ Fseq_space_d J w Q F ∧
      ∀ i, M.mem i w → ∃ S, Tree_d (M:=M) F S ∧ ∀ c, Fn0_d w w c → Rd_entry_d i c X →
        (Tp_projection_d J w w Q F S c ↔ M.mem c E) := by
  let φ : BinarySchema 3 := ⟨closedₛ ghBoundedInterpolation_m
    (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨fun j => [w,X,E].get j,fun _ => w⟩
  have sat i κ : φ.denote ρ i κ ↔ GhBoundedInterpolation Z w X E i κ := by
    simp only [φ,schema_read,ghBoundedInterpolation_sat_l Z]
    rfl
  obtain ⟨B,collect⟩ := ZF.collection_exists_d Z φ ρ w (by
    intro i iw
    obtain ⟨κ,ok⟩ := loc i iw
    exact ⟨κ,(sat i κ).mpr ok⟩)
  obtain ⟨p,_,bound⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) B
  obtainₛ U,uni := ⟪p ∪ w⟫
  obtain ⟨η,hart⟩ := ZF.exists_hartogsNumber Z J U
  have wy := (hart.2 w (hw.isOrdinal K)).mpr
    (ZF.exists_inclusionInjection Z J (fun x xw => (uni x).mpr (.inr xw)))
  have inf : M.IsInfiniteCardinal J w η :=
    ⟨hart.isCardinal Z J,ZF.exists_inclusionInjection Z J (hart.1.transitive w wy)⟩
  obtain ⟨Q,pQ⟩ := ZF.exists_cartesianProduct Z J w η
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l J Z hw Q
  refine ⟨η,Q,F,inf,pQ,fs,?_⟩
  intro i iw
  obtain ⟨κ,kb,ok⟩ := collect i iw
  obtain ⟨ord,A,G,T,prod,gs,tree,law⟩ := (sat i κ).mp ok
  have ky := (hart.2 κ ord).mpr (ZF.exists_inclusionInjection Z J
    (fun x xk => (uni x).mpr (.inl (bound κ kb x xk (ord.mem xk)))))
  obtain ⟨_,ji⟩ := ZF.exists_inclusionInjection Z J (hart.1.transitive κ ky)
  obtain ⟨_,chart⟩ := exists_coord_inj Z prod pQ ji
  obtain ⟨S,st,_,same⟩ := recode_tree_of_inj Z hw chart gs fs tree
  exact ⟨S,st,fun x xf ix => (same x).trans (law x xf ix)⟩

set_option maxHeartbeats 1600000 in
theorem gh_bounded_interpolation {w X E f g : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (cover : ∀ c, Fn0_d w w c → ∃ k, M.mem k w ∧
      ∀ i, M.mem i w → M.mem k i → Rd_entry_d i c X)
    (loc : ∀ i, M.mem i w → ∃ κ, GhBoundedInterpolation Z w X E i κ) :
    ∃ η Q F T, M.IsOrdinal η ∧ M.IsCartesianProduct J Q w η ∧
      Fseq_space_d J w Q F ∧ Tree_d (M:=M) F T ∧ ∀ c, Fn0_d w w c →
        (Tp_projection_d J w w Q F T c ↔ M.mem c E) := by
  obtain ⟨η,Q,F,inf,pQ,fs,all⟩ := gh_bounded_interpolation_common Z hw loc
  obtainₛ P,pow := ⟪𝒫(F)⟫
  obtainₛ U,un := ⟪w ∪ P⟫
  obtainₛ V,_rel,rd := ⟪i,S ∈ U | ∀ c, Fn0_d(w,w,c) → rd_entry0_sat_l(i,c,X) →
    (tp_projection_sat_l(w,w,Q,F,S,c) ↔ c ∈ E)⟫ using J
  obtain ⟨D,fn,pick⟩ := dc_uniformize_l Z hw dc (X:=P) (R:=V) (by
    intro i iw
    obtain ⟨S,st,law⟩ := all i iw
    have sp := (pow S).mpr st.1
    exact ⟨S,sp,(rd i S).mpr ⟨(un i).mpr (.inl iw),(un S).mpr (.inr sp),law⟩⟩)
  have df := fn0_function_l K fn
  suffices ∃ T, Tree_d (M:=M) F T ∧ ∀ c, Fn0_d w w c →
      (Tp_projection_d J w w Q F T c ↔ M.mem c E) by
    obtain ⟨T,st,law⟩ := this
    exact ⟨η,Q,F,T,inf.1.1,pQ,fs,st,law⟩
  apply gh_ordinal_projection_eventual Z hw inf idx pQ fs df
  intro c cf
  obtain ⟨k,kw,later⟩ := cover c cf
  obtain ⟨n,succ,nw⟩ := hw.1.2 k kw
  refine ⟨n,nw,?_⟩
  intro i y iy ni
  have iw := df.input_mem_of_pairMember iy
  have ow := hw.isOrdinal K
  have ki : M.mem k i := by
    rcases KP.ordinal_trichotomy_l K (ow.mem kw) (ow.mem iw) with rfl|ki|ik
    · exact (ni succ.predecessor_mem).elim
    · exact ki
    · exact (ni ((succ i).mpr (.inl ik))).elim
  exact ((rd i y).mp (pick i y iy)).2.2 c cf (later i iw ki)

#print axioms gh_bounded_interpolation_common
#print axioms gh_bounded_interpolation
end UltimateL.Intro.RankMarker
