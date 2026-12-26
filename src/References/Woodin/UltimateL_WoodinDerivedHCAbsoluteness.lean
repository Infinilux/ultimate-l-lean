import UltimateL_CommonOuter
import YesMetaZFC.SetTheory.Pmax.Parameter.HCExternalImage
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer
import YesMetaZFC.SetTheory.DependentChoice

/-! # The HC formula step of Steel's derived-model construction

Steel, *The Derived Model Theorem*, Theorem 2.6 and Lemma 6.3:
https://math.berkeley.edu/~steel/papers/dm.pdf

A shared tree computation for a real formula transfers its truth on
checked real parameters by ill-foundedness of the very same section.
The existing HC syntax compiler then gives elementary comparison with
a predicate for arbitrary hereditarily countable parameters. This
separates that step from the construction of the projective tree library.
-/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax Relative
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u v
variable {M : Structure.{u}} {E : Structure.{v}}
variable (ZM : M.Models ZF) (ZE : E.Models ZF) (e : FullMap M E)
local_alias "I" => kp_pair_l (ZF.modelsKP ZM)
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)

/-- One lower tree for each real formula, uniform in all its real
parameters. The upper interpretation uses its checked image, not
a newly chosen tree. The auxiliary real codes the finite parameter row. -/
structure HcSharedFormulaTrees (ω A R : M.Domain) (B S : E.Domain) : Prop where
  read : ∀ {n : Nat} (φ : Rt_form_m n),
    ∃ Γ Y F T : M.Domain, M.IsCartesianProduct I Y ω Γ ∧ Fseq_space_d I ω Y F ∧
      Tree_d F T ∧
      ∀ v : Fin n → M.Domain, (∀ j, M.mem (v j) R) →
        ∃ r : M.Domain, Fn0_d ω ω r ∧
          (Rt_truth_d A R φ v ↔ Tp_projection_d I ω ω Y F T r) ∧
          (Rt_truth_d B S φ (e.map ∘ v) ↔
            Tp_projection_d J (e.map ω) (e.map ω) (e.map Y) (e.map F) (e.map T) (e.map r))

/-- A shared projective tree reflects truth at every old real-parameter
row. No elementary comparison of the predicates is needed as input. -/
theorem HcSharedFormulaTrees.real_truth {ω A R : M.Domain} {B S : E.Domain}
    (catalog : HcSharedFormulaTrees ZM ZE e ω A R B S)
    (hw : M.IsOmega ω) (hω : E.IsOmega (e.map ω)) (dc : Dc_d I ω)
    {n : Nat} (φ : Rt_form_m n) (v : Fin n → M.Domain) (vr : ∀ j, M.mem (v j) R) :
    Rt_truth_d A R φ v ↔ Rt_truth_d B S φ (e.map ∘ v) := by
  obtain ⟨Γ,Y,F,T,pair,words,tree,read⟩ := catalog.read φ
  obtain ⟨r,real,lo,hi⟩ := read v vr
  exact lo.trans ((Iff.intro
    (Tp_projection_d.image_l ZM ZE e.map e.inj e.full pair)
    (tp_projection_reflect_l ZM ZE e.map e.inj e.full hw hω dc pair words tree
      (fn0_function_l (ZF.modelsKP ZM) real))).trans hi.symm)

/-- Upgrade the actual checked-map comparison to elementary HC truth
with its real predicate. Codes for finite HC parameter rows are
constructed in the lower model; the same codes and collapses are
transported up. The only tree input is the shared real-formula
representation, not any closure or elementary-trace assertion. -/
theorem hc_truth_of_shared_formula_trees {ω A R : M.Domain} {B S : E.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (dcE : Dc_d J (e.map ω))
    (ba : Baire_d I ω R) (baE : Baire_d J (e.map ω) S)
    (sub : M.MemberSubset A R) (subE : E.MemberSubset B S)
    (catalog : HcSharedFormulaTrees ZM ZE e ω A R B S)
    {n : Nat} (φ : Kh_form_m n) (x : Fin n → M.Domain)
    (hc : ∀ j, Kh_counted_d ω (x j)) :
    Kh_truth_d A (Kh_counted_d ω) φ x ↔
      Kh_truth_d B (Kh_counted_d (e.map ω)) φ (e.map ∘ x) := by
  classical
  obtain ⟨z,hz,zw⟩ := hw.1.1
  obtain ⟨f,g,idx⟩ := kc_index_exists_l ZM hw
  have lower j : ∃ b, Fn0_d ω ω b ∧ Kh_name_d ω z f g b (x j) := by
    obtain ⟨T,h,cover⟩ := hc j
    obtain ⟨b,D,F,real,iso⟩ := kc_object_encode_l ZM hw zw idx cover
    exact ⟨b,real.1,D,T,F,iso⟩
  let b j := Classical.choose (lower j)
  have reads j := Classical.choose_spec (lower j)
  let v : Fin (n+2) → M.Domain := Fin.cases f (Fin.cases g b)
  let idx₀ : Fin (n+2) := 0
  let idx₁ : Fin (n+2) := 1
  let t (i : Fin n) := i.succ.succ
  let ψ := kc_hc_compile_m φ idx₀ idx₁ t
  have breal x : M.mem x R ↔ Fn0_d ω ω x :=
    (ba.2 x).trans ⟨fn0_of_function_l (ZF.modelsKP ZM),fn0_function_l (ZF.modelsKP ZM)⟩
  have brealE x : E.mem x S ↔ Fn0_d (e.map ω) (e.map ω) x :=
    (baE.2 x).trans ⟨fn0_of_function_l (ZF.modelsKP ZE),fn0_function_l (ZF.modelsKP ZE)⟩
  have vR : ∀ i, M.mem (v i) R :=
    Fin.cases ((breal _).mpr idx.fst) (Fin.cases ((breal _).mpr idx.snd) fun i => (breal _).mpr (reads i).1)
  have names i : Kh_name_d ω z (v idx₀) (v idx₁) (v (t i)) (x i) := (reads i).2
  have upNames i : Kh_name_d (e.map ω) (e.map z) ((e.map ∘ v) idx₀) ((e.map ∘ v) idx₁)
      ((e.map ∘ v) (t i)) ((e.map ∘ x) i) := by
    obtain ⟨D,T,F,iso⟩ := names i
    exact ⟨e.map D,e.map T,e.map F,iso.image_l ZM ZE e.map e.inj e.full⟩
  have emptyE y : ¬ E.mem y (e.map z) := fun hy => by
    obtain ⟨q,hq,_⟩ := (e.full z y).mp hy
    exact hz q hq
  have idxE := idx.image_l ZM ZE e.map e.inj e.full hw
  have lo : Rt_truth_d A R ψ v ↔ Kh_truth_d A (Kh_counted_d ω) φ x :=
    kc_hc_compile_truth_l ZM hw dc hz zw breal sub φ idx₀ idx₁ t v x idx names
  have hi : Rt_truth_d B S ψ (e.map ∘ v) ↔
      Kh_truth_d B (Kh_counted_d (e.map ω)) φ (e.map ∘ x) :=
    kc_hc_compile_truth_l ZE baE.1 dcE emptyE (e.mem.mpr zw) brealE subE φ idx₀ idx₁ t
      (e.map ∘ v) (e.map ∘ x) idxE upNames
  exact lo.symm.trans ((catalog.real_truth ZM ZE e hw baE.1 dc ψ v vR).trans hi)

#print axioms hc_truth_of_shared_formula_trees
end UltimateL.Intro.WeakCollapse
