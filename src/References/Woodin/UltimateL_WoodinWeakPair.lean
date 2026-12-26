import UltimateL_WoodinStationaryPool
import YesMetaZFC.Model.SetTheory.ProjectReflection

/-! # Weak representation of either sign of a tower-complementing δ-tree pair

The height here is already ω×δ. A single genuine countable-stationary-tower
forcing cover suffices. We build the measured representations inside the
ultrapower from the *two* sandwiches, then reflect their first-order
existence back to the original ground model, with countability there.
-/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Maximality
universe u v
variable {M : Structure.{u}}

section Syntax
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Separated / separated_m (w Q H T S) in M using Z, Z.1, I satisfies separated_sat_l :=
  ⟪∀ x, Fn0_d(w,w,x) → tp_projection_sat_l(w,w,Q,H,T,x) → ¬ tp_projection_sat_l(w,w,Q,H,S,x)⟫

set_predicate AlphabetCut / alphabetCut_m (w κ Q₀ F₀ T T₀) in M using Z, Z.1, I satisfies alphabetCut_sat_l :=
  ⟪Formula.satisfies_isCartesianProduct_iff(Q₀,w,κ) ∧ fseq_space_sat_l(w,Q₀,F₀) ∧
    ∀ b, b ∈ T₀ ↔ b ∈ F₀ ∧ b ∈ T⟫

set_predicate WeakData / weakData_m (w η δ Q H T) in M using Z, Z.1, I satisfies weakData_sat_l :=
  ⟪∃ κ Q₀ F₀ T₀ σ, η ∈ κ ∧ κ ∈ δ ∧ alphabetCut_sat_l(w,κ,Q₀,F₀,T,T₀) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(σ,w) ∧
    (∀ U ∈ σ, ∃ n X, n ∈ w ∧ Rq_words_d(n,κ,X) ∧ FilterZF.maximal_sat_d(X,U) ∧ Ed_complete_d(κ,X,U)) ∧
    ∀ x, Fn0_d(w,w,x) → (tp_projection_sat_l(w,w,Q,H,T,x) ↔ ∃ N, Fn0_d(w,σ,N) ∧
      (∀ n ∈ w, ∃ E, Td_section_test_d(w,κ,Q₀,T₀,x,N,n,E)) ∧ Coherent(κ,N) ∧ Threaded(w,κ,N))⟫

set_predicate PairTest / pairTest_m (a:9) bound in M using Z, Z.1, I satisfies pairTest_sat_l :=
  ⟪woodin_sat_l(a[2]) ∧ Formula.satisfies_isOmega_iff(a[0]) ∧ a[1] ∈ a[2] ∧
    Formula.satisfies_isCartesianProduct_iff(a[3] ,a[0] ,a[2]) ∧ fseq_space_sat_l(a[0] ,a[3] ,a[4]) ∧
    separated_sat_l(a[0] ,a[3] ,a[4] ,a[5] ,a[6]) ∧
    (∃ V, v_sat_l(a[2] ,V) ∧ (∀ q, q ∈ a[7] ↔ ct_cond_sat_l(a[0] ,V,q))) ∧
    (∀ b c, rd_entry0_sat_l(b,c,a[8]) ↔ b ∈ a[7] ∧ c ∈ a[7] ∧ ft_le_sat_l(b,c)) ∧
    cr_force_cover_sat_l(a[7] ,a[8] ,a[0] ,a[3] ,a[4] ,a[5] ,a[6])⟫

end Syntax

private theorem cut_image {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
    {j : M.Domain → N.Domain} (el : Elementary j) {w κ Q₀ F₀ T T₀ : M.Domain}
    (cut : AlphabetCut Z w κ Q₀ F₀ T T₀) :
    AlphabetCut W (j w) (j κ) (j Q₀) (j F₀) (j T) (j T₀) := by
  let r : Env M 6 := ⟨fun n => [w,κ,Q₀,F₀,T,T₀].get n,fun _ => w⟩
  exact (alphabetCut_sat_l W (image_env_l j r) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5)).mp ((el _ (alphabetCut_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) r).mp
      ((alphabetCut_sat_l Z r (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr cut))

private theorem separated_image {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
    {j : M.Domain → N.Domain} (el : Elementary j) {w Q H T S : M.Domain}
    (cut : Separated Z w Q H T S) : Separated W (j w) (j Q) (j H) (j T) (j S) := by
  let r : Env M 5 := ⟨fun n => [w,Q,H,T,S].get n,fun _ => w⟩
  exact (separated_sat_l W (image_env_l j r) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
    ((el _ (separated_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) r).mp
      ((separated_sat_l Z r (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr cut))

private theorem weakData_reflect {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
    {j : M.Domain → N.Domain} (el : Elementary j) {w η δ Q H T : M.Domain}
    (data : WeakData W (j w) (j η) (j δ) (j Q) (j H) (j T)) : WeakData Z w η δ Q H T := by
  let r : Env M 6 := ⟨fun n => [w,η,δ,Q,H,T].get n,fun _ => w⟩
  exact (weakData_sat_l Z r (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mp
    ((el _ (weakData_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) r).mpr
      ((weakData_sat_l W (image_env_l j r) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
        (.bound 5)).mpr data))

section Tower
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ V P U : M.Domain} {G : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P G) (hw : M.IsOmega w) (rank : V_d I δ V) (car : Ct_carrier_d I w V P)
local_alias "N" => ft_structure_l Z order g
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I car) order g)
local_alias "D" => extension_l M Z P U P G
local_alias "ZD" => preserves_zf_l (ct_order_l Z car order) Z g
local_alias "ID" => kp_pair_l (ZF.modelsKP ZD)
include hw rank car order g

private theorem weak_both_of_generic (wd : Woodin_d I δ) {η Q H T S : M.Domain}
    (ηδ : M.mem η δ) (q : M.IsCartesianProduct I Q w δ) (words : Fseq_space_d I w Q H)
    (sep : Separated Z w Q H T S) (cover : Cr_force_cover_d (M := M) P U w Q H T S) :
    WeakData Z w η δ Q H T ∧ WeakData Z w η δ Q H S := by
  let a := actualTower C order g hw wd rank car
  have el : Elementary a.j := countable_elementary C order g hw rank car a
  have two := Cr_force_cover_d.truth_l C cover (ct_order_l Z car order) g a.e.map a.ground
  have pair := separated_image Z ZN el sep
  have pts (p : M.Domain) (hp : G p) : ∃ x, M.mem x p := by
    obtain ⟨_,_,_,_,stat⟩ := ((car p).mp (g.proper p hp).1).1
    exact stat.2.2.1
  have mem {b c : M.Domain} := ft_image_member_l Z order g pts (a.image b) (a.image c)
  obtain ⟨κ,pool,B,F,R,σ,big,small,pb,wf,cut,_,size,_,good,lT,rT⟩ :=
    woodin_stationary_pool_sandwich C order g hw rank car a wd ηδ q words (T := T)
  obtain ⟨k,dis,C₀,J,W,τ,big',small',pc,wj,cut',_,size',_,good',lS,rS⟩ :=
    woodin_stationary_pool_sandwich C order g hw rank car a wd ηδ q words (T := S)
  have wfix := (Measure.copy_omega C order g hw wd rank car a).1
  have test (y : N.Domain) (fy : Fn0_d (a.j w) (a.j w) y) :
      Td_measured_projection_d (a.j w) (a.j κ) (a.j B) (a.j R) σ y ∨
      Td_measured_projection_d (a.j w) (a.j k) (a.j C₀) (a.j W) τ y := by
    have real := (fe_fn_image_l ZN.1 ZD.1 a.i.map a.i.inj a.i.full _ _ _).mp fy
    rw [wfix] at real
    rcases two (a.i.map y) real with yes | no
    · obtain ⟨z,eq,_,h⟩ := lT _ yes
      exact .inl (a.i.inj eq ▸ h)
    · obtain ⟨z,eq,_,h⟩ := lS _ no
      exact .inr (a.i.inj eq ▸ h)
  constructor
  · refine weakData_reflect Z ZN el ⟨a.j κ,a.j B,a.j F,a.j R,σ,mem.mpr big,mem.mpr small,
      cut_image Z ZN el ⟨pb,wf,cut⟩,size,good,fun y fy => ⟨fun pos => ?_,rT y fy⟩⟩
    exact (test y fy).resolve_right (fun neg => pair y fy pos (rS y fy neg))
  · refine weakData_reflect Z ZN el ⟨a.j k,a.j C₀,a.j J,a.j W,τ,mem.mpr big',mem.mpr small',
      cut_image Z ZN el ⟨pc,wj,cut'⟩,size',good',fun y fy => ⟨fun neg => ?_,rS y fy⟩⟩
    exact (test y fy).resolve_left (fun pos => pair y fy (rT y fy pos) neg)
end Tower

section Consequence
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Both signs admit countable pools of arbitrarily high completeness
already in the original model. Assumptions: one Woodin cardinal, actual
trees with height δ in the stated alphabet, ground disjointness, and a
single true forcing cover for the δ-height countable stationary tower.
No generic, countability or well-foundedness of the ground in the ambient
Lean universe is assumed. -/
theorem woodin_weak_pair_of_tower_cover {w η δ Q H T S V P U : M.Domain}
    (wd : Woodin_d I δ) (hw : M.IsOmega w) (ηδ : M.mem η δ)
    (q : M.IsCartesianProduct I Q w δ) (words : Fseq_space_d I w Q H)
    (sep : ∀ x, Fn0_d w w x → Tp_projection_d I w w Q H T x → ¬ Tp_projection_d I w w Q H S x)
    (rank : V_d I δ V) (car : Ct_carrier_d I w V P)
    (order : ∀ b c, Entry_d M b c U ↔ M.mem b P ∧ M.mem c P ∧ Ft_le_d (M := M) b c)
    (cover : Cr_force_cover_d (M := M) P U w Q H T S) :
    WeakData Z w η δ Q H T ∧ WeakData Z w η δ Q H S := by
  let ρ : Env M 9 := ⟨fun n => [w,η,δ,Q,H,T,S,P,U].get n,fun _ => w⟩
  let φ : Formula 1 9 :=
    .conj (weakData_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5))
      (weakData_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 6))
  have cφ : φ.FreeClosed := ⟨weakData_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,
    weakData_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩
  have read {A : Structure.{u}} (z : A.Models ZF) (r : Env A 9) :
      Formula.satisfies r φ ↔ WeakData z (r.bound 0) (r.bound 1) (r.bound 2) (r.bound 3)
        (r.bound 4) (r.bound 5) ∧ WeakData z (r.bound 0) (r.bound 1) (r.bound 2) (r.bound 3)
        (r.bound 4) (r.bound 6) := by
    exact (Formula.satisfies_conj_iff ..).trans (and_congr
      (weakData_sat_l z r (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5))
      (weakData_sat_l z r (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 6)))
  apply (read Z ρ).mp
  apply FirstOrderSemantics.countable_consequence_l (Γ := ZFC) pairTest_m φ
    pairTest_m_freeClosed cφ _ C ρ ((pairTest_sat_l Z ρ).mpr ⟨wd,hw,ηδ,q,words,sep,⟨V,rank,car⟩,order,cover⟩)
  intro A CA enum onto r h
  let z := ZFC.models_zf_l CA
  let J := kp_pair_l (ZF.modelsKP z)
  obtain ⟨wd',hw',ηδ',q',words',sep',⟨V',rV,car'⟩,ord,cov⟩ := (pairTest_sat_l z r).mp h
  have copy := wd'
  obtain ⟨w',_,om,_,reg,_,_,_⟩ := copy
  obtain ⟨b,inP,_⟩ := ct_top_l CA hw' reg.isLimitOrdinal rV car' ord
  obtain ⟨G,gen,_⟩ := internal_generic_l (ct_order_l z car' ord) enum onto inP
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP z) _ (eq ▸ inP))
  exact (read z r).mpr (weak_both_of_generic CA ord gen hw' rV car' wd' ηδ' q' words' sep' cov)

end Consequence
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
