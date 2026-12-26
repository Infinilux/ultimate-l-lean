import ColumnZhuQueryCover
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Internal SetTheory.Descriptive SetTheory.Stationary SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6000000
theorem vp_query_signed_extension_bit_l {φ : Formula 1 4} (hc : φ.FreeClosed)
    {κ H₀ c X R u S L T E K Ws D J Ys ds hs Fs As Zg Yg dg hg lg rg Fg Ag C Z₀ W Y a b c' d' l r F A
      de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An positive negative : M.Domain}
    (source : Smem_d I c X R) (trans : M.TransitiveSet X)
    (ω P V σ a₀ : (smdl_structure_l I (R := R) source.1.2.1).Domain)
    (hw : M.IsOmega ω.val) (certificate : Zc_model_d I ω.val c X R)
    (reg : M.IsRegularCardinal I κ) (above : M.mem ω.val κ) (hered : H_d I κ H₀)
    (contains : M.MemberSubset H₀ X) (pH : M.mem P.val H₀)
    (O : Cond_order_d (smdl_structure_l I (R := R) source.1.2.1) P V P)
    (name : Name_d (smdl_structure_l I (R := R) source.1.2.1) P σ)
    (sh : Sh_tree_d Z ω.val c X R u S L T E K Ws D J Ys ds hs Fs As)
    (gn : Gn_tree_d Z ω.val X P.val V.val Zg Yg dg hg lg rg Fg Ag)
    (joint : Jt_tree_d Z ω.val X P.val C Ys Yg Zg Fs As Fg Ag ds dg hg lg Z₀ W Y a b c' d' l r F A)
    (link : Nr_link_d Z joint V.val de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An)
    (params : Jt_params_d ω.val X P.val V.val C)
    (pos : Qs_tree_d Z φ link.tree σ.val a₀.val positive)
    (neg : Qs_tree_d Z (.neg φ) link.tree σ.val a₀.val negative)
    {G : M.Domain → Prop} (gen : Generic_d M P.val V.val P.val G)
    (j : M.Domain → (extension_l M Z P.val V.val P.val G).Domain)
    (ground : ∀ a, Gval_d M P.val V.val P.val G a (j a)) :
    let W := extension_l M Z P.val V.val P.val G
    let native := ZFC.models_zf_l (certificate.native_l I Z hw)
    let O' := image_cond_order_l (ZF.modelsKP native) Z.1 Subtype.val (fun _ _ eq => Subtype.ext eq)
      (smem_full_l I source trans) O
    let ZW := preserves_zf_l O' Z gen
    let U := extension_l (smdl_structure_l I (R := R) source.1.2.1) native P V P (G ∘ Subtype.val)
    ∀ x : W.Domain, Fn0_d (j ω.val) (j ω.val) x →
      ∃ τ : (smdl_structure_l I (R := R) source.1.2.1).Domain,
      ∃ k : (smdl_structure_l I (R := R) source.1.2.1).Domain → U.Domain,
      ∃ y z : U.Domain,
        (∀ v, Gval_d _ P V P (G ∘ Subtype.val) v (k v)) ∧
        Fn_value_d native (j ∘ Subtype.val) P V P ω τ (G ∘ Subtype.val) x ∧
        Qval_d _ P V P (G ∘ Subtype.val) σ z ∧
        Qval_d _ P V P (G ∘ Subtype.val) τ y ∧
        (let ρ : Env U 4 := ⟨fun i => [z,k ω,k a₀,y].get i,fun _ => z⟩;
          (Formula.satisfies ρ φ → Tp_projection_d (kp_pair_l (ZF.modelsKP ZW)) (j ω.val) (j ω.val) (j Yn) (j Fn) (j positive) x) ∧
          (¬ Formula.satisfies ρ φ → Tp_projection_d (kp_pair_l (ZF.modelsKP ZW)) (j ω.val) (j ω.val) (j Yn) (j Fn) (j negative) x)) := by
  let N := smdl_structure_l I (R := R) source.1.2.1
  let native := ZFC.models_zf_l (certificate.native_l I Z hw)
  have full := smem_full_l I source trans
  let O' := image_cond_order_l (ZF.modelsKP native) Z.1 Subtype.val (fun _ _ eq => Subtype.ext eq) full O
  let ZW := preserves_zf_l O' Z gen
  let W := extension_l M Z P.val V.val P.val G
  let G₀ : N.Domain → Prop := G ∘ Subtype.val
  let U := extension_l N native P V P G₀
  obtain_dep ⟨g,names⟩ := Smem_d.hereditary_real_names_l zC hw reg above hered source trans contains native pH
    ω.property O gen j ground
  obtain_dep ⟨b,hb⟩ := g.inhabited
  obtain_dep ⟨j₀,checks,jf,ji⟩ := check_map_l O' Z gen hb
  have eq : j₀ = j := funext fun a => (gval_check_map_l O' Z gen hb j₀ checks a (j a)).mp (ground a)
  subst j₀
  dsimp only
  intro x real
  obtain ⟨τ,named⟩ := names x real
  obtain_dep ⟨k,y,value,check,typed,graph⟩ := named
  obtain_dep ⟨z,zv⟩ := name_value_l (R := V) (z := P) (U := G₀) name
  let ρ : Env U 4 := ⟨fun i => [z,k ω,k a₀,y].get i,fun _ => z⟩
  have branch (s : Bool) (B : M.Domain) (tree : Qs_tree_d Z (vpQuerySign φ s) link.tree σ.val a₀.val B)
      (sat : Formula.satisfies ρ (vpQuerySign φ s)) :
      Tp_projection_d (kp_pair_l (ZF.modelsKP ZW)) (j ω.val) (j ω.val) (j Yn) (j Fn) (j B) x := by
    obtain_dep ⟨p,hp,force⟩ := (qs_truth_l native O g (vpQuerySign_closed φ hc s) (ω := ω) (a := a₀)
      hb k check zv value).mpr sat
    obtain_dep ⟨q,fq,br,read⟩ := tree.extension_complete_l zC (vpQuerySign_closed φ hc s) source trans ω P V σ a₀ p b τ
      hw certificate O gen j ji jf ground sh gn joint link params hp hb real ⟨k,y,value,check,typed,graph⟩ name force
    exact ⟨q,fn0_function_l (ZF.modelsKP ZW) fq,br,⟨fn0_function_l (ZF.modelsKP ZW) real,read⟩⟩
  refine ⟨τ,k,y,z,check,⟨k,y,value,check,typed,graph⟩,zv,value,?_⟩
  exact ⟨fun hx=>branch true positive pos hx,fun hx=>branch false negative neg ((Formula.satisfies_neg_iff ..).mpr hx)⟩
#print axioms vp_query_signed_extension_bit_l
end YesMetaZFC.Model.Forcing.Internal
