import UltimateL_WoodinOrdinaryDensity

/-!
# Realization of the bounded-stage comparison without a given dense graph

Given only an internal strictly increasing cofinal sequence of uncountable
cardinals, build a simultaneous system of ordinary interval charts, the
actual whole dense graph, and the compatible bounded comparisons. This
also yields one ground-model name representing standard ℝ*.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ A K P R Q S L F : M.Domain} {α : M.Domain → M.Domain}
    {G : M.Domain → Prop}

/-- All six requirements of a native dense map, not just density
or a comparison of Boolean cardinalities. -/
theorem fold_dmap (d : OrdinaryTable Z w δ A L α)
    (prod : Fp_product_d Z w A P R) (hi : Levy Z w δ K Q S)
    (graph : FoldGraph M P Q L F) : Dmap_d P R P Q S Q F := by
  refine ⟨fun _ pp _ => fold_total C d hi graph prod pp,?_,?_,?_,
    fun _ _ _ _ px qy => fold_compat C d hi graph prod px qy,
    fun _ hq _ => fold_dense C d hi graph prod hq⟩
  · intro p y py
    obtain ⟨pp,yq,_⟩ := (graph p y).mp py
    exact ⟨⟨pp,pos_ne C pp⟩,yq,pos_ne C yq⟩
  · intro p x y px py
    have fx := ((graph p x).mp px).2.2
    have fy := ((graph p y).mp py).2.2
    exact Z.1.eq_of_same_members x y (fun v => (fx v).trans (fy v).symm)
  · intro p q x y px qy pq
    exact (hi.order x y).mpr ⟨((graph p x).mp px).2.1,((graph q y).mp qy).2.1,
      fold_mono C d graph prod px qy pq⟩

/-- There is a *single* charted map witnessing all bounded cuts,
constructed from the sequence and the two actual posets. -/
theorem ordinary_dense_system (a : Ladder Z w δ A)
    (prod : Fp_product_d Z w A P R) (hi : Levy Z w δ K Q S) :
    ∃ L α F, OrdinaryTable Z w δ A L α ∧ FoldGraph M P Q L F ∧
      Dmap_d P R P Q S Q F ∧ ReadsCuts Z w A δ F ∧ Sliced Z w A δ F := by
  obtain ⟨L,α,d⟩ := ordinary_table_exists C a
  obtain ⟨F,graph⟩ := fold_graph_exists C P Q L
  have dense := fold_dmap C d prod hi graph
  have cuts : ReadsCuts Z w A δ F := readsCuts_of_blocks C a.omega (fold_blocks C d graph)
  exact ⟨L,α,F,d,graph,dense,cuts,sliced_of_cells C a.omega a.height a.seq prod hi dense cuts⟩

/-- No input map F, truncation/cofinality lemma, ordinal regularity,
endpoint real capture, or second generic. In particular this applies
at the supremum of an internal ω-sequence of Woodin cardinals. -/
theorem ordinary_rstar_of_ladder (a : Ladder Z w δ A)
    (prod : Fp_product_d Z w A P R) (hi : Levy Z w δ K Q S)
    (gg : Generic_d M P R P G) :
    ∃ F, Dmap_d P R P Q S Q F ∧ Sliced Z w A δ F ∧
      let H := Push_generic_d Q S F G
      let E := extension_l M Z Q S Q H
      Generic_d M Q S Q H ∧ Pull_generic_d M F H = G ∧
        ∃ f, Relabel Z P R Q S F G H f ∧
          (∀ x, Rp_value_d Z w A P R G x ↔ StandardRStar Z w δ Q S H (f x)) ∧
          ∃ r t X, Rp_name_d Z w A P r ∧ Nmap_d M F r t ∧
            Qval_d M P R P G r X ∧ Qval_d M Q S Q H t (f X) ∧
            ∀ y, E.mem y (f X) ↔ StandardRStar Z w δ Q S H y := by
  obtain ⟨_,_,F,_,_,dense,_,sliced⟩ := ordinary_dense_system C a prod hi
  exact ⟨F,dense,sliced,product_levy_rstar C a.omega a.height a.seq prod hi dense sliced gg⟩

#print axioms fold_dmap
#print axioms ordinary_dense_system
#print axioms ordinary_rstar_of_ladder

end UltimateL.Intro.WeakCollapse.ProductLevy
