import ColumnSolovaySelectedSource
import UltimateL_WoodinGHSCSCarrierSeparation
import YesMetaZFC.Model.SetTheory.ProjectReflection
namespace UltimateL.Intro.RankMarker.EmptyBasis
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate NativeIndex / nativeIndex_m (w f g) in M using Z.1,J :=
  ⟪fn0_sat_l(w,w,f)∧fn0_sat_l(w,w,g)∧
    ∀ k i j,(rd_entry0_sat_l(k,i,f)∧rd_entry0_sat_l(k,j,g)↔i∈w∧j∈w∧oc_pair_sat_l(i,j,k))⟫

theorem native_index_exact {w f g : M.Domain} : NativeIndex Z w f g↔Kc_index_d J w f g :=
  ⟨fun ⟨a,b,c⟩=>⟨a,b,c⟩,fun h=>⟨h.fst,h.snd,h.read⟩⟩

set_predicate NativeEmptyInput / nativeEmptyInput_m (w R θ e S x f g E) in M using Z,Z.1,K,J :=
  ⟪baire_sat_l(w,R)∧dc_sat_l(w)∧theta_sat_l(R,θ)∧NativeIndex(w,f,g)∧
    (∀ a,a∉e)∧(∃ p,pair_sat_l(p,e,R)∧tc_sat_l(p,S))∧(∀ y,la_sat_l(S,y))∧
    od_sat_l(x)∧x∈R∧E⊆R⟫

set_predicate NativeOrdinaryProjection / nativeOrdinaryProjection_m (w P Y) in M using Z.1,J :=
  ⟪∃ Q H T,Formula.satisfies_isCartesianProduct_iff(Q,w,P)∧fseq_space_sat_l(w,Q,H)∧tree_sat_l(H,T)∧
    (∀ x,fn0_sat_l(w,w,x)→(tp_projection_sat_l(w,w,Q,H,T,x)↔x∈Y))⟫

theorem native_projection_exact {w P Y : M.Domain} :
    NativeOrdinaryProjection Z w P Y↔GhOrdinaryProjection Z w P Y :=
  Iff.rfl

set_predicate NativeLowTwo / nativeLowTwo_m (w R θ B) in M using Z,Z.1,J :=
  ⟪B⊆R∧∃ N α β,(∀ y,y∈N↔y∈R∧y∉B)∧α∈θ∧NativeOrdinaryProjection(w,α,B)∧β∈θ∧NativeOrdinaryProjection(w,β,N)⟫

noncomputable def inputFormula (ψ : Rt_form_m 3) : Formula 1 9 :=
  .conj (nativeEmptyInput_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8))
    (rt_lower_m ψ (.bound 8) (.bound 1) (fun i=>.bound ⟨i.val+5,by omega⟩))
noncomputable def outputFormula (ψ : Rt_form_m 3) : Formula 1 9 :=
  .existsE (.conj (nativeLowTwo_m (.bound 1) (.bound 2) (.bound 3) .newest)
    (rt_lower_m ψ .newest (.bound 2) (fun i=>.bound ⟨i.val+6,by omega⟩)))

theorem input_closed (ψ : Rt_form_m 3) : (inputFormula ψ).FreeClosed :=
  ⟨nativeEmptyInput_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    rt_lower_closed_l ψ _ _ _ rfl rfl (fun _=>rfl)⟩
theorem output_closed (ψ : Rt_form_m 3) : (outputFormula ψ).FreeClosed :=
  ⟨nativeLowTwo_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
    rt_lower_closed_l ψ _ _ _ rfl rfl (fun _=>rfl)⟩

theorem input_read (ρ : Env M 9) (ψ : Rt_form_m 3) :
    Formula.satisfies ρ (inputFormula ψ)↔
      NativeEmptyInput Z (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) (ρ.bound 8)∧
      Rt_truth_d (ρ.bound 8) (ρ.bound 1) ψ (fun i=>ρ.bound ⟨i.val+5,by omega⟩) := by
  simp only [inputFormula,Formula.satisfies_conj_iff,nativeEmptyInput_sat_l Z,rt_lower_sat_l Z.1]
  rfl

theorem output_read (ρ : Env M 9) (ψ : Rt_form_m 3) :
    Formula.satisfies ρ (outputFormula ψ)↔∃ Y,NativeLowTwo Z (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) Y∧
      Rt_truth_d Y (ρ.bound 1) ψ (fun i=>ρ.bound ⟨i.val+5,by omega⟩) := by
  simp only [outputFormula,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,nativeLowTwo_sat_l Z,rt_lower_sat_l Z.1,
    Definitional.Term.eval_newest]
  apply exists_congr
  intro Y
  rfl

#print axioms native_projection_exact
#print axioms input_read
#print axioms output_read
end UltimateL.Intro.RankMarker.EmptyBasis
