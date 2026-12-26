import UBScaleOrdinalPair
import YesMetaZFC.SetTheory.Stationary.CountableSharpTreeCoverageSyntax
import YesMetaZFC.Model.Forcing.Reflection.Criterion
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 1500000 in
theorem force_cover_from_actual_generics_l {Q Qr w A F T S : M.Domain}
    (O : Cond_order_d M Q Qr Q)
    (host : Nat → M.Domain) (onto : Function.Surjective host)
    (cover : ∀ {G : M.Domain → Prop} (g : Generic_d M Q Qr Q G) {b : M.Domain} (_gb : G b),
      let E := extension_l M Z Q Qr Q G
      let ZE := ZFC.models_zf_l (preserves_zfc_l O C g)
      ∀ (e : CheckedMap M E), (∀ a t, Check_d M b a t → Qval_d M Q Qr Q G t (e.map a)) →
        ∀ x, Fn0_d (e.map w) (e.map w) x →
          Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map w) (e.map A) (e.map F) (e.map T) x ∨
          Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map w) (e.map A) (e.map F) (e.map S) x) :
    Cr_force_cover_d (M:=M) Q Qr w A F T S := by
  intro b hb hne
  let fields : Fin 5 → M.Domain := fun i=>[w,A,F,T,S].get i
  obtain ⟨τ,chk⟩ := Classical.axiomOfChoice (fun i => (zf_check_l M Z hb (fields i)).imp fun _ h=>h.1)
  have names i : Name_d M Q (τ i) := check_name_l M (check_range_l M Z) hb (chk i)
  refine ⟨τ,chk,forces_countable_l O Z host onto cr_tree_total_m cr_tree_total_m_freeClosed
    ⟨τ,fun _=>b⟩ names hb hne ?_⟩
  intro G g gb η val
  let E := extension_l M Z Q Qr Q G
  let ZE := ZFC.models_zf_l (preserves_zfc_l O C g)
  obtain ⟨k,kc,kf,ki⟩ := check_map_l O Z g gb
  let e : CheckedMap M E := ⟨k,ki,kf⟩
  have same i : η.bound i = e.map (fields i) := qval_unique_l (val i) (kc _ _ (chk i))
  have eq : η.bound = fun i=>[e.map w,e.map A,e.map F,e.map T,e.map S].get i :=
    funext (Fin.cases (same 0) (Fin.cases (same 1) (Fin.cases (same 2) (Fin.cases (same 3) (Fin.cases (same 4) (fun i=>i.elim0))))))
  have row : Cr_tree_total_d ZE (fun i=>[e.map w,e.map A,e.map F,e.map T,e.map S].get i) :=
    cover g gb e kc
  exact (cr_tree_total_sat_l ZE η).mpr (eq.symm ▸ row)

set_option maxHeartbeats 2800000 in
theorem signed_native_pair_probe_with_images_l {Q Qr w H₀ H₁ Y₀ Y₁ F₀ F₁ T₀ T₁ : M.Domain}
    (O : Cond_order_d M Q Qr Q) (hw : M.IsOmega w)
    (host : Nat → M.Domain) (onto : Function.Surjective host)
    (positive : ∃ b, M.mem b Q ∧ b≠Q)
    (ne₀ : ∃ h, M.mem h H₀) (ne₁ : ∃ h, M.mem h H₁)
    (p₀ : M.IsCartesianProduct I Y₀ w H₀) (p₁ : M.IsCartesianProduct I Y₁ w H₁)
    (sp₀ : Fseq_space_d I w Y₀ F₀) (sp₁ : Fseq_space_d I w Y₁ F₁)
    (tr₀ : Tree_d F₀ T₀) (tr₁ : Tree_d F₁ T₁)
    {A₀ : M.Domain}
    (ground₀ : ∀ x, Tp_projection_d I w w Y₀ F₀ T₀ x → M.mem x A₀)
    (ground₁ : ∀ x, Tp_projection_d I w w Y₁ F₁ T₁ x → ¬ M.mem x A₀)
    (cover : ∀ {G : M.Domain → Prop} (g : Generic_d M Q Qr Q G) {b : M.Domain} (_gb : G b),
      let E := extension_l M Z Q Qr Q G
      let ZE := ZFC.models_zf_l (preserves_zfc_l O C g)
      ∀ (e : CheckedMap M E), (∀ a t, Check_d M b a t → Qval_d M Q Qr Q G t (e.map a)) →
        ∀ x, Fn0_d (e.map w) (e.map w) x →
          Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map w) (e.map Y₀) (e.map F₀) (e.map T₀) x ∨
          Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map w) (e.map Y₁) (e.map F₁) (e.map T₁) x) :
    ∃ Λ A F S₀ S₁, M.IsOrdinal Λ ∧ M.IsCartesianProduct I A w Λ ∧ Fseq_space_d I w A F ∧
      Tree_d F S₀ ∧ Tree_d F S₁ ∧
      (∀ x, Fn0_d w w x → (Tp_projection_d I w w A F S₀ x ↔ M.mem x A₀) ∧
        (Tp_projection_d I w w A F S₁ x ↔ ¬ M.mem x A₀)) ∧
      Cr_force_cover_d (M:=M) Q Qr w A F S₀ S₁ ∧
      ∀ (N : Structure.{u}) (W : N.Models ZF) (e : CheckedMap M N) (_hw' : N.IsOmega (e.map w)),
        ∀ x, (Tp_projection_d (kp_pair_l (ZF.modelsKP W)) (e.map w) (e.map w) (e.map A) (e.map F) (e.map S₀) x ↔
          Tp_projection_d (kp_pair_l (ZF.modelsKP W)) (e.map w) (e.map w) (e.map Y₀) (e.map F₀) (e.map T₀) x) ∧
        (Tp_projection_d (kp_pair_l (ZF.modelsKP W)) (e.map w) (e.map w) (e.map A) (e.map F) (e.map S₁) x ↔
          Tp_projection_d (kp_pair_l (ZF.modelsKP W)) (e.map w) (e.map w) (e.map Y₁) (e.map F₁) (e.map T₁) x) := by
  obtain ⟨Λ,A,F,S₀,S₁,oΛ,pair,fs,pos,neg,ground,image⟩ :=
    common_ordinal_tree_pair_l C hw ne₀ ne₁ p₀ p₁ sp₀ sp₁ tr₀ tr₁
  have positiveSound x (hit : Tp_projection_d I w w A F S₀ x) := ground₀ x ((ground x).1.mp hit)
  have negativeSound x (hit : Tp_projection_d I w w A F S₁ x) := ground₁ x ((ground x).2.mp hit)
  have newCover : ∀ {G : M.Domain → Prop} (g : Generic_d M Q Qr Q G) {b : M.Domain} (gb : G b),
      let E := extension_l M Z Q Qr Q G
      let ZE := ZFC.models_zf_l (preserves_zfc_l O C g)
      ∀ (e : CheckedMap M E), (∀ a t, Check_d M b a t → Qval_d M Q Qr Q G t (e.map a)) →
        ∀ x, Fn0_d (e.map w) (e.map w) x →
          Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map w) (e.map A) (e.map F) (e.map S₀) x ∨
          Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map w) (e.map A) (e.map F) (e.map S₁) x := by
    intro G g b gb
    dsimp only
    intro e ec x real
    let ZE := ZFC.models_zf_l (preserves_zfc_l O C g)
    have hw' := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
    exact (cover g gb e ec x real).elim (fun h=>.inl ((image _ ZE e hw' x).1.mpr h))
      (fun h=>.inr ((image _ ZE e hw' x).2.mpr h))
  have groundCover x (fx : Fn0_d w w x) : Tp_projection_d I w w A F S₀ x ∨ Tp_projection_d I w w A F S₁ x := by
    obtain ⟨b,bQ,hne⟩ := positive
    obtain ⟨G,g,gb⟩ := internal_generic_l O host onto bQ hne
    obtain ⟨k,kc,kf,ki⟩ := check_map_l O Z g gb
    let E := extension_l M Z Q Qr Q G
    let ZE := ZFC.models_zf_l (preserves_zfc_l O C g)
    let e : CheckedMap M E := ⟨k,ki,kf⟩
    have hw' := image_omega_kp_l k ki kf Z (ZF.modelsKP ZE) hw
    have fx' := fn0_of_function_l (ZF.modelsKP ZE) (checked_function Z ZE e (fn0_function_l (ZF.modelsKP Z) fx))
    rcases newCover g gb e kc (e.map x) fx' with hp | hn
    · exact .inl (tp_projection_reflect_l Z ZE k ki kf hw hw' (ZFC.dc_l I C hw) pair fs pos (fn0_function_l (ZF.modelsKP Z) fx) hp)
    · exact .inr (tp_projection_reflect_l Z ZE k ki kf hw hw' (ZFC.dc_l I C hw) pair fs neg (fn0_function_l (ZF.modelsKP Z) fx) hn)
  refine ⟨Λ,A,F,S₀,S₁,oΛ,pair,fs,pos,neg,fun x fx=>?_,
    force_cover_from_actual_generics_l C O host onto newCover,image⟩
  exact ⟨⟨positiveSound x,fun yes=>(groundCover x fx).resolve_right (fun no=>negativeSound x no yes)⟩,
    ⟨negativeSound x,fun no=>(groundCover x fx).resolve_left (fun yes=>no (positiveSound x yes))⟩⟩

theorem signed_native_pair_probe_l {Q Qr w H₀ H₁ Y₀ Y₁ F₀ F₁ T₀ T₁ : M.Domain}
    (O : Cond_order_d M Q Qr Q) (hw : M.IsOmega w)
    (host : Nat → M.Domain) (onto : Function.Surjective host)
    (positive : ∃ b, M.mem b Q ∧ b≠Q)
    (ne₀ : ∃ h, M.mem h H₀) (ne₁ : ∃ h, M.mem h H₁)
    (p₀ : M.IsCartesianProduct I Y₀ w H₀) (p₁ : M.IsCartesianProduct I Y₁ w H₁)
    (sp₀ : Fseq_space_d I w Y₀ F₀) (sp₁ : Fseq_space_d I w Y₁ F₁)
    (tr₀ : Tree_d F₀ T₀) (tr₁ : Tree_d F₁ T₁)
    {A₀ : M.Domain}
    (ground₀ : ∀ x, Tp_projection_d I w w Y₀ F₀ T₀ x → M.mem x A₀)
    (ground₁ : ∀ x, Tp_projection_d I w w Y₁ F₁ T₁ x → ¬ M.mem x A₀)
    (cover : ∀ {G : M.Domain → Prop} (g : Generic_d M Q Qr Q G) {b : M.Domain} (_gb : G b),
      let E := extension_l M Z Q Qr Q G
      let ZE := ZFC.models_zf_l (preserves_zfc_l O C g)
      ∀ (e : CheckedMap M E), (∀ a t, Check_d M b a t → Qval_d M Q Qr Q G t (e.map a)) →
        ∀ x, Fn0_d (e.map w) (e.map w) x →
          Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map w) (e.map Y₀) (e.map F₀) (e.map T₀) x ∨
          Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map w) (e.map Y₁) (e.map F₁) (e.map T₁) x) :
    ∃ Λ A F S₀ S₁, M.IsOrdinal Λ ∧ M.IsCartesianProduct I A w Λ ∧ Fseq_space_d I w A F ∧
      Tree_d F S₀ ∧ Tree_d F S₁ ∧
      (∀ x, Fn0_d w w x → (Tp_projection_d I w w A F S₀ x ↔ M.mem x A₀) ∧
        (Tp_projection_d I w w A F S₁ x ↔ ¬ M.mem x A₀)) ∧
      Cr_force_cover_d (M:=M) Q Qr w A F S₀ S₁ := by
  obtain ⟨Λ,A,F,S₀,S₁,o,pair,fs,pos,neg,rd,cov,_⟩ :=
    signed_native_pair_probe_with_images_l C O hw host onto positive ne₀ ne₁ p₀ p₁ sp₀ sp₁ tr₀ tr₁
      ground₀ ground₁ cover
  exact ⟨Λ,A,F,S₀,S₁,o,pair,fs,pos,neg,rd,cov⟩

#print axioms force_cover_from_actual_generics_l
#print axioms signed_native_pair_probe_with_images_l
#print axioms signed_native_pair_probe_l
end UltimateL.HODSeat.UBScaleSource
