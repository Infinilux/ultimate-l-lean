import UltimateL_WoodinGHProtectedRootRequirements

/-! The least genuine Jensen level satisfying the original root query
and the exact readiness test is chosen inside the model. This theorem
does not assert that the selected level has a presented real graph. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhActualRootHeader / ghActualRootHeader_m (S x β T) in M :=
  ⟪S ∈ T ∧ x ∈ T ∧ (∀ a ∈ T, a ⊆ T) ∧
    Formula.satisfies_isOrdinal_iff(β) ∧ Relative.ja_value_sat_l(S,β,T)⟫

noncomputable def ghActualRootFormula : Formula 1 3 :=
  .existsE (.conj (ghActualRootHeader_m (.bound 3) (.bound 2) (.bound 1) .newest)
    (.conj (lr_rel_m (ghReady_m .newest) .newest (fun _ : Fin 1 => .bound 3))
      (lr_rel_m (gh_raw_od_m decode) .newest (fun _ : Fin 1 => .bound 2))))

theorem ghActualRootFormula_closed : ghActualRootFormula.FreeClosed :=
  ⟨ghActualRootHeader_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
    lr_rel_closed_l _ (ghReady_m_freeClosed _ rfl) _ _ rfl (fun _ => rfl),
    lr_rel_closed_l _ (gh_raw_od_closed decode decode_closed) _ _ rfl (fun _ => rfl)⟩

noncomputable def ghActualRootSchema : UnarySchema 2 :=
  ⟨closedₛ[ghActualRootFormula_closed] ghActualRootFormula⟩

include Z in
theorem gh_actual_root_schema_read (S x β : M.Domain) :
    ghActualRootSchema.denote (⟨fun i => [x,S].get i,fun _ => x⟩ : Env M 2) β ↔
    ∃ T, Ja_d (M := M) S β T ∧ M.TransitiveSet T ∧
      (∃ st : M.mem S T, GhReadyAt (M := M) S T st) ∧ GhNativeRootDecoder (M := M) T x decode := by
  let ρ : Env M 2 := ⟨fun i => [x,S].get i,fun _ => x⟩
  have ready T (tr : M.TransitiveSet T) (st : M.mem S T) :
      Formula.satisfies ((ρ.push β).push T)
        (lr_rel_m (ghReady_m .newest) .newest (fun _ : Fin 1 => .bound 3)) ↔
          GhReadyAt (M := M) S T st := by
    let N := rt_model_l T ⟨⟨S,st⟩⟩
    let η : Env N 1 := ⟨fun _ => ⟨S,st⟩,fun _ => ⟨S,st⟩⟩
    exact (sc_relative_sat_l tr _ (ghReady_m .newest) (ghReady_m_freeClosed _ rfl)
      η ((ρ.push β).push T) .newest (fun _ : Fin 1 => .bound 3) rfl (fun _ => rfl)).trans
      (ghReady_sat_l (rt_model_ext_l Z.1 tr _) η .newest)
  have root T (tr : M.TransitiveSet T) (xt : M.mem x T) :
      Formula.satisfies ((ρ.push β).push T)
        (lr_rel_m (gh_raw_od_m decode) .newest (fun _ : Fin 1 => .bound 2)) ↔
          GhNativeRootDecoder (M := M) T x decode := by
    let N := rt_model_l T ⟨⟨x,xt⟩⟩
    let η : Env N 1 := ⟨fun _ => ⟨x,xt⟩,fun _ => ⟨x,xt⟩⟩
    exact (sc_relative_sat_l tr _ _ (gh_raw_od_closed decode decode_closed)
      η ((ρ.push β).push T) .newest (fun _ : Fin 1 => .bound 2) rfl (fun _ => rfl)).trans
      ⟨fun h => ⟨xt,h⟩, fun ⟨_,h⟩ => h⟩
  change ghActualRootSchema.denote ρ β ↔ _
  simp only [schema_read,ghActualRootSchema,ghActualRootFormula,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,ghActualRootHeader_sat_l]
  constructor
  · rintro ⟨T,⟨st,xt,tr,ord,ja⟩,ri,ro⟩
    exact ⟨T,⟨ord,ja⟩,tr,⟨st,(ready T tr st).mp ri⟩,(root T tr xt).mp ro⟩
  · rintro ⟨T,⟨ord,ja⟩,tr,⟨st,ri⟩,ro⟩
    have xt : M.mem x T := ro.1
    exact ⟨T,⟨st,xt,tr,ord,ja⟩,(ready T tr st).mpr ri,(root T tr xt).mpr ro⟩

set_option maxHeartbeats 1900000 in
theorem gh_least_original_root_layer {w R θ f g A S x : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (th : Theta J R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ y, La_d S y) (xr : M.mem x R) (od : Od_d x) :
    ∃ β T, M.mem β θ ∧ Ja_d (M := M) S β T ∧ M.TransitiveSet T ∧
      (∃ st : M.mem S T, GhReadyAt (M := M) S T st) ∧
      GhNativeRootDecoder (M := M) T x decode ∧
      GhOriginalDecodeCertificate (M := M) T x ∧
      ∀ γ Q, M.mem γ β → Ja_d (M := M) S γ Q → M.TransitiveSet Q →
        (∃ sq : M.mem S Q, GhReadyAt (M := M) S Q sq) → ¬ GhNativeRootDecoder (M := M) Q x decode := by
  obtain ⟨β,γ,T,V,_,_,bg,gθ,_,lo,_,tr,_,_,ready,point,_⟩ :=
    gh_actual_clopen_jensen_names Z real idx th ar seed all xr od
  let ρ : Env M 2 := ⟨fun i => [x,S].get i,fun _ => x⟩
  obtain ⟨C,c⟩ := ZF.separates_l Z ghActualRootSchema ρ θ
  have atC b := (c b).trans (and_congr_right (fun _ => gh_actual_root_schema_read Z S x b))
  have bC := (atC β).mpr ⟨th.1.transitive γ gθ β bg,T,lo,tr,ready,point⟩
  obtain ⟨b,bc,min⟩ := KP.mem_minimal_exists_d K ⟨β,bC⟩
  obtain ⟨bθ,Q,lev,tq,ok,root⟩ := (atC b).mp bc
  refine ⟨b,Q,bθ,lev,tq,ok,root,(gh_original_root_certificate_iff Z tq).mp root,?_⟩
  intro g L gb gl tl good answer
  exact min g ((atC g).mpr ⟨th.1.transitive b bθ g gb,L,gl,tl,good,answer⟩) gb

#print axioms gh_actual_root_schema_read
#print axioms gh_least_original_root_layer
end UltimateL.Intro.RankMarker
