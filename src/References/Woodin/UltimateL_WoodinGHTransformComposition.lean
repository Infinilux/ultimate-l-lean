import UltimateL_WoodinGHProjectionOperator

/-! Compose OD transformations in the model. The second graph can
be defined on the entire family for the first output pool. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse
variable {w R θ P I D X F p T A E : M.Domain}
  (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
  (pt : M.mem P θ) (index : Fseq_space_d J w w I)

set_predicate GhViaTable / ghViaTable_m (T U F W) in M :=
  ⟪∃ A, rd_entry0_sat_l(F,A,T) ∧ rd_entry0_sat_l(A,W,U)⟫

include real ad dc th index in
theorem gh_compose {X' p' U E' : M.Domain}
    (ox : Od_d X) (cover : GhPoolCover Z R X)
    (left : GhTransform Z w θ I X p T E)
    (fam : GhFamily (M := M) w p I E X')
    (right : GhTransform Z w θ I X' p' U E') :
    ∃ B V, GhTransform Z w θ I X p' V B ∧
      ∀ F W, Rd_entry_d F W V ↔ GhViaTable (M := M) T U F W := by
  obtain ⟨_,ft⟩ := left.2.2.1
  obtain ⟨_,fu⟩ := right.2.2.1
  let φ : BinarySchema 2 := ⟨closedₛ ghViaTable_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [T,U].get i,fun _ => w⟩
  have sat F W : φ.denote ρ F W ↔ GhViaTable T U F W := by
    simp only [φ,schema_read,ghViaTable_sat_l Z.1]
    rfl
  have total F (fx : M.mem F X) : ∃ W, GhViaTable (M := M) T U F W := by
    obtain ⟨A,_,fa⟩ := ft.2.1 F fx
    obtain ⟨W,_,aw⟩ := fu.2.1 A ((fam A).mpr (left.2.2.2.2.2 F A fa))
    exact ⟨W,A,fa,aw⟩
  have unique F (_ : M.mem F X) W W' (a : GhViaTable (M := M) T U F W)
      (b : GhViaTable (M := M) T U F W') : W = W' := by
    obtain ⟨A,fa,aw⟩ := a
    obtain ⟨A',fa',aw'⟩ := b
    obtain rfl := (fn0_function_l K ft).1.2 _ _ _ fa fa'
    exact (fn0_function_l K fu).1.2 _ _ _ aw aw'
  obtain ⟨_,V,fv,ov,read⟩ := gh_table Z φ real.1 ρ _ sat ox
    (Fin.cases left.2.1 (Fin.cases right.2.1 (fun i => i.elim0))) total unique
  have out F W (fw : Rd_entry_d F W V) : GhPresentation (M := M) w p' I W := by
    obtain ⟨_,A,_,aw⟩ := (read F W).mp fw
    exact (right.2.2.2.2.2 A W aw).2
  obtain ⟨B,tr⟩ := gh_transform Z real ad dc th index right.1 fv ov cover out
  refine ⟨B,V,tr,fun F W => (read F W).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨_,fa,_⟩ := h
  exact (ft.bound_l fa).1

set_predicate GhEnumeration / ghEnumeration_m (w N) in M :=
  ⟪(∀ i ∈ w, ∃ t, rd_entry0_sat_l(i,t,N)) ∧
    (∀ i t u, rd_entry0_sat_l(i,t,N) → rd_entry0_sat_l(i,u,N) → GhEqual(t,u)) ∧
    (∀ i t, rd_entry0_sat_l(i,t,N) → ∃ k ∈ w, k ⊆ i ∧ Fn0_d(k,w,t)) ∧
    ∀ k t, k ∈ w → Fn0_d(k,w,t) → ∃ i ∈ w, rd_entry0_sat_l(i,t,N)⟫

set_predicate GhPrefixSlots / ghPrefixSlots_m (N n F G) in M :=
  ⟪∀ i ∈ n, ∀ t, rd_entry0_sat_l(i,t,N) → GhAgrees(t,F,G)⟫

set_predicate GhFiniteRead / ghFiniteRead_m (w N V) in M :=
  ⟪∀ F W G A n s μ η, rd_entry0_sat_l(F,W,V) → rd_entry0_sat_l(G,A,V) →
    Fn0_d(n,w,s) → GhPrefixSlots(N,n,F,G) →
    rd_entry0_sat_l(s,μ,W) → rd_entry0_sat_l(s,η,A) → GhEqual(μ,η)⟫

theorem gh_compose_slots {U N V : M.Domain}
    (first : ∀ F A G B s, Rd_entry_d F A T → Rd_entry_d G B T →
      GhAgrees (M := M) s F G → GhAgrees (M := M) s A B)
    (second : GhScheduledMap (M := M) w N U)
    (read : ∀ F W, Rd_entry_d F W V ↔ GhViaTable (M := M) T U F W) :
    GhFiniteRead (M := M) w N V := by
  intro F W G A n s μ η fw ga sf eq sm se
  obtain ⟨L,fl,lw⟩ := (read F W).mp fw
  obtain ⟨B,gb,ba⟩ := (read G A).mp ga
  refine second L W B A n s μ η lw ba sf ?_ sm se
  intro i hi t it u
  exact first F L G B t fl gb (eq i hi t it) t u (fun _ h => h)

#print axioms gh_compose
#print axioms gh_compose_slots
end UltimateL.Intro.RankMarker
