import UltimateL_WoodinGHNormRudWadge

/-! Actual continuous reducibility tested by a bounded predicate on one
fixed real dense chart. The totality, uniqueness and local modulus of a
proposed graph code are checked, so accidental outputs of bad strings
cannot witness a reduction. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

set_predicate GhNormRealPrefix / ghNormRealPrefix_m (w n x y) in M :=
  ⟪∀ i ∈ n, ∀ a ∈ w, rd_entry0_sat_l(i,a,x) → rd_entry0_sat_l(i,a,y)⟫

theorem gh_norm_real_prefix_delta {n} (w i x y : Term n) :
    (ghNormRealPrefix_m w i x y).IsDelta0 := .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))

set_predicate GhNormDenseGood / ghNormDenseGood_m (w R f g d c) in M using Z.1 :=
  ⟪(∀ x ∈ R, ∃ y ∈ R, GhDenseEval(w,R,f,g,d,c,x,y)) ∧
    (∀ x ∈ R, ∀ y ∈ R, ∀ v ∈ R, GhDenseEval(w,R,f,g,d,c,x,y) → GhDenseEval(w,R,f,g,d,c,x,v) → Formula.satisfies_extensionalEq_iff_eq(y,v)) ∧
    ∀ x ∈ R, ∀ y ∈ R, GhDenseEval(w,R,f,g,d,c,x,y) → ∀ i ∈ w, ∃ n ∈ w, ∀ u ∈ R, ∀ v ∈ R,
      GhDenseEval(w,R,f,g,d,c,u,v) → GhNormRealPrefix(w,n,x,u) → ∀ a ∈ w, rd_entry0_sat_l(i,a,y) → rd_entry0_sat_l(i,a,v)⟫

theorem gh_norm_dense_good_delta {n} (w R f g d c : Term n) : (ghNormDenseGood_m w R f g d c).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (ghDenseEval_delta ..))) (.conj
    (.forallMem _ (.forallMem _ (.forallMem _ (.imp (ghDenseEval_delta ..) (.imp (ghDenseEval_delta ..) (.atom ..))))))
    (.forallMem _ (.forallMem _ (.imp (ghDenseEval_delta ..) (.forallMem _ (.existsMem _ (.forallMem _ (.forallMem _
      (.imp (ghDenseEval_delta ..) (.imp (gh_norm_real_prefix_delta ..) (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))))))

set_predicate GhNormDenseRed / ghNormDenseRed_m (w R f g d A B) in M :=
  ⟪∃ c ∈ R, GhNormDenseGood(w,R,f,g,d,c) ∧ ∀ x ∈ R, ∀ y ∈ R,
      GhDenseEval(w,R,f,g,d,c,x,y) → (x ∈ A ↔ y ∈ B)⟫

theorem gh_norm_dense_red_delta {n} (w R f g d A B : Term n) : (ghNormDenseRed_m w R f g d A B).IsDelta0 :=
  .existsMem _ (.conj (gh_norm_dense_good_delta ..) (.forallMem _ (.forallMem _ (.imp (ghDenseEval_delta ..) (.iff (.mem ..) (.mem ..))))))

private theorem prefix_iff {w R n x y : M.Domain} (real : Baire_d J w R) (xr : M.mem x R) :
    GhNormRealPrefix (M:=M) w n x y ↔ Initial (M:=M) n x y :=
  ⟨fun h i ni a ia=>h i ni a (((real.2 x).mp xr).output_mem_of_pairMember ia) ia,
    fun h i ni a _ ia=>h i ni a ia⟩

private theorem good_of_graph {w R f g d c F : M.Domain} (real : Baire_d J w R) (mf : Map (M:=M) w R F)
    (read : ∀ x y, M.mem x R → M.mem y R → (GhDenseEval (M:=M) w R f g d c x y ↔ Rd_entry_d x y F)) :
    GhNormDenseGood (M:=M) w R f g d c := by
  refine ⟨?_,?_,?_⟩
  · intro x xr
    obtain ⟨y,yr,xy⟩ := mf.1.2.1 x xr
    exact ⟨y,yr,(read x y xr yr).mpr xy⟩
  · intro x xr y yr v vr h h'
    exact (fn0_function_l K mf.1).1.2 _ _ _ ((read x y xr yr).mp h) ((read x v xr vr).mp h')
  · intro x xr y yr xy i iw
    obtain ⟨n,nw,cont⟩ := mf.2 x xr y yr ((read x y xr yr).mp xy) i iw
    exact ⟨n,nw,fun u ur v vr uv p a _ ia=>cont u ur v vr ((read u v ur vr).mp uv) ((prefix_iff Z real xr).mp p) a ia⟩

private theorem graph_of_good {w R f g d c : M.Domain} (real : Baire_d J w R) (good : GhNormDenseGood (M:=M) w R f g d c) :
    ∃ F, Map (M:=M) w R F ∧ ∀ x y, M.mem x R → M.mem y R → (GhDenseEval (M:=M) w R f g d c x y ↔ Rd_entry_d x y F) := by
  obtainₛ (point) F,ff,how := ⟪x ∈ R ↦ y ∈ R | y ∈ R ∧ GhDenseEval(w,R,f,g,d,c,x,y)⟫ using J
  case total => exact good.1
  case unique => exact fun x xr y v ⟨yr,xy⟩ ⟨vr,xv⟩=>good.2.1 x xr y yr v vr xy xv
  have read x y (xr : M.mem x R) (yr : M.mem y R) : GhDenseEval w R f g d c x y ↔ Rd_entry_d x y F :=
    ⟨fun h=>(how x y).mpr ⟨xr,yr,h⟩,fun h=>((how x y).mp h).2.2⟩
  refine ⟨F,⟨fn0_of_function_l K ff,?_⟩,fun x y xr yr=>read x y xr yr⟩
  intro x xr y yr xy i iw
  obtain ⟨n,nw,cont⟩ := good.2.2 x xr y yr ((read x y xr yr).mpr xy) i iw
  exact ⟨n,nw,fun u ur v vr uv p a ia=>cont u ur v vr ((read u v ur vr).mpr uv) ((prefix_iff Z real xr).mpr p)
    a (((real.2 y).mp yr).output_mem_of_pairMember ia) ia⟩

theorem gh_norm_bounded_wadge_compare {w R f g : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g) :
    ∃ d, M.mem d R ∧ ∀ A B, GhNormDenseRed (M:=M) w R f g d A B ↔ WadgeRed (D:=M) w R A B := by
  obtain ⟨d,dr,codes⟩ := gh_dense_codes Z real idx
  refine ⟨d,dr,fun A B=>⟨?_,?_⟩⟩
  · rintro ⟨c,_,good,hit⟩
    obtain ⟨F,mf,read⟩ := graph_of_good Z real good
    exact ⟨F,mf,fun x xr y yr xy=>hit x xr y yr ((read x y xr yr).mpr xy)⟩
  · rintro ⟨F,mf,hit⟩
    obtain ⟨c,cr,read⟩ := codes F mf
    exact ⟨c,cr,good_of_graph Z real mf read,fun x xr y yr ev=>hit x xr y yr ((read x y xr yr).mp ev)⟩

#print axioms gh_norm_bounded_wadge_compare
end UltimateL.Intro.RankMarker
