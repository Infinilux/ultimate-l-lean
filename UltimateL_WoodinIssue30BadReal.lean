import UltimateL_WoodinIssue30ShellLift

/-!
# Issue 30: an apparent failure is an actual small-generic real

Recover from a mismatch at the seed a genuinely ground-generic
collapse filter and a real in its extension contradicting the
original formula. Every comparison map over the ground sends this
very real to the tower point. The existence and size of the
remaining quotient are separate from this identification.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

universe v r
variable {N : Structure.{v}} {E : Structure.{r}}

set_option maxHeartbeats 2200000 in
theorem issue30_bad_real (CN : N.Models ZFC) (ZE : E.Models ZF)
    {n : Nat} {φ : UnarySchema n} {a ρ : Env M n}
    {w κ θ X c R P V b D σ : M.Domain} (h : Issue30Probe C φ a w κ θ X c R P V b D σ ρ)
    (i : M.Domain → E.Domain) (ii : Function.Injective i)
    (ifull : ∀ d y, E.mem y (i d) ↔ ∃ x, M.mem x d ∧ i x = y)
    (π : N.Domain → E.Domain) (pi : Function.Injective π)
    (pf : ∀ d y, E.mem y (π d) ↔ ∃ x, N.mem x d ∧ π x = y)
    {B p t s A : N.Domain}
    (bt : N.TransitiveSet B) (pb : N.mem p B) (tb : N.mem t B) (sb : N.mem s B)
    (be : π B = i X) (pe : π p = i P) (te : π t = i V) (se : π s = i σ)
    (bad : Issue30Mismatch B p t s A) :
    ∃ Y : E.Domain, E.MemberSubset Y (i P) ∧
      let H := fun d : M.Domain => E.mem (i d) Y
      let W := extension_l M Z P V P H
      Generic_d M P V P H ∧ ∃ x : N.Domain, Fn0_d (i w) (i w) (π x) ∧
      ∀ j : M.Domain → W.Domain, Function.Injective j →
        (∀ d y, W.mem y (j d) ↔ ∃ u, M.mem u d ∧ j u = y) →
        (∀ d, Gval_d M P V P H d (j d)) →
        ∃ y : W.Domain, Fn0_d (j w) (j w) y ∧
          (∀ l : W.Domain → E.Domain, Function.Injective l →
            (∀ d z, E.mem z (l d) ↔ ∃ u, W.mem u d ∧ l u = z) →
            (∀ d, l (j d) = i d) → l y = π x) ∧
          ¬ (φ.denote ⟨j ∘ a.bound,j ∘ a.free⟩ y ↔ N.mem x A) := by
  let ZN := ZFC.models_zf_l CN
  let J := kp_pair_l (ZF.modelsKP ZN)
  let K := smdl_structure_l I (R:=R) h.source.1.2.1
  let ZK := ZFC.models_zf_l (h.cert.native_l I Z h.omega)
  have tr := v_transitive_l I h.rank
  obtain ⟨u,G,x,hu,ub,filter,fx,code,no⟩ := bad
  have ue := (image_omega_kp_l π pi pf ZN (ZF.modelsKP ZE) hu).eq_l ZE.1
    (image_omega_kp_l i ii ifull Z (ZF.modelsKP ZE) h.omega)
  have fx' := fn0_of_function_l (ZF.modelsKP ZE)
    (image_function_l π pi pf (fn0_function_l (ZF.modelsKP ZN) fx))
  have fxE : Fn0_d (i w) (i w) (π x) := by simpa only [ue] using fx'
  have lifted : Gset_d (i P) (i V) (i P) (i X) (π G) := by
    simpa only [pe,te,be] using filter.image_l ZN ZE.1 π pi pf
  let H := fun d : M.Domain => E.mem (i d) (π G)
  let W := extension_l M Z P V P H
  have g : Generic_d M P V P H := lifted.ground_global_l Z ZE.1 i ii ifull h.order
    (fun d hd => v_subset_mem_l I h.rank h.px (fun q hq => (hd.1 q hq).1))
  refine ⟨π G,fun _ hg => (lifted.proper _ hg).1,g,x,fxE,?_⟩
  intro j ji jf ground
  obtain ⟨d,S,src,ZL,e,ei,onto,el,same⟩ := issue30_match_source C ZN h.source tr ZK
    bt ⟨p,pb⟩ i ii ifull π pi pf be
  let L := smdl_structure_l J (R:=S) src.1.2.1
  let p₀ : L.Domain := ⟨p,pb⟩
  let t₀ : L.Domain := ⟨t,tb⟩
  let u₀ : L.Domain := ⟨u,ub⟩
  let s₀ : L.Domain := ⟨s,sb⟩
  let P₀ : K.Domain := ⟨P,h.px⟩
  let V₀ : K.Domain := ⟨V,h.vx⟩
  let σ₀ : K.Domain := ⟨σ,h.sx⟩
  have ep : e p₀ = P₀ := Subtype.ext (ii ((same p₀).symm.trans pe))
  have et : e t₀ = V₀ := Subtype.ext (ii ((same t₀).symm.trans te))
  have es : e s₀ = σ₀ := Subtype.ext (ii ((same s₀).symm.trans se))
  have ew : (e u₀).val = w := ii ((same u₀).symm.trans ue)
  have ef a y : K.mem y (e a) ↔ ∃ x, L.mem x a ∧ e x = y := by
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨fun hx => ⟨x,(em_member_l e el x a).mpr hx,rfl⟩,
      fun ⟨z,hz,eq⟩ => eq ▸ (em_member_l e el z a).mp hz⟩
  have ki : Function.Injective (Subtype.val : K.Domain → M.Domain) := fun _ _ h => Subtype.ext h
  have o : Cond_order_d L p₀ t₀ p₀ := by
    apply image_cond_order_reflect_l (ZF.modelsKP ZL) Z.1 (Subtype.val ∘ e)
      (ki.comp ei) (image_full_comp_l e Subtype.val ef (smem_full_l I h.source tr))
    change Cond_order_d M (e p₀).val (e t₀).val (e p₀).val
    rw [ep,et]
    exact h.order
  have localG := ((src.generic_code_l J ZN.1 bt (ZF.modelsKP ZL) p₀ t₀ p₀ G).mp filter).2
  have accepted z (hz : N.mem z.val G) : H (e z).val := by
    change E.mem (i (e z).val) (π G)
    rw [← same]
    exact (image_member_l π pi pf).mpr hz
  obtain ⟨m,mi,mf,mv,mg⟩ := issue30_shell_lift C h.source tr ZK P₀ V₀ h.order
    g j ji jf ground ZL e onto el p₀ t₀ ep et o localG accepted
  have named := (fn_bg_read_l J ZN.1 src bt ZL.1 p₀ t₀ p₀ u₀ u₀ G x).mp code
  obtain ⟨k,_,kg,y,fy,read⟩ := named.value_l ZL o localG Subtype.val
  let g₀ := fun z : L.Domain => N.mem z.val G
  let F := extension_l L ZL p₀ t₀ p₀ g₀
  have ZF₀ := preserves_zf_l o ZL localG
  have ZW := preserves_zf_l h.order Z g
  have hered := ZFC.inaccessible_hereditary_l I C h.omega h.above h.regular h.strong h.rank
  have name : Name_d K P₀ σ₀ := (smem_name_l C h.omega h.regular.isLimitOrdinal h.above
    hered h.source.1 h.source.2 P₀ σ₀).mpr h.code.2.2.1
  have ns : Name_d L p₀ s₀ := (em_name_l ZL.1 ZK.1 e el).mpr (by rwa [ep,es])
  obtain ⟨v,sv⟩ := name_value_l (R:=t₀) (z:=p₀) (U:=g₀) ns
  have hit := issue30_hit_truth CN src bt ZL p₀ t₀ u₀ s₀ G x o localG k y v kg sv fy read
  have rv : Qval_d M P V P H σ (m v) := by simpa only [es] using mv _ _ sv
  have ry := fn0_of_function_l (ZF.modelsKP ZW)
    (image_function_l m mi mf (fn0_function_l (ZF.modelsKP ZF₀) fy))
  have fy' : Fn0_d (j w) (j w) (m y) := by simpa only [mg _ _ (kg u₀),ew] using ry
  refine ⟨m y,fy',?_,?_⟩
  · intro l li lf base
    have map := read.background_image_l π pf (fn0_function_l (ZF.modelsKP ZN) fx).1.1
    have bf := smem_full_l J src bt
    have comm (a : L.Domain) : (l ∘ m) (k a) = π a.val := by
      rw [Function.comp_apply,mg _ _ (kg a),base,same]
    exact Fn_read_d.image_eq_l (ZF.modelsKP ZE) (ZF.modelsKP ZF₀) (l ∘ m)
      (li.comp mi) (image_full_comp_l m l mf lf) (@image_full_comp_l L N E Subtype.val π bf pf)
      comm fy (fn0_function_l (ZF.modelsKP ZE) fxE).1.1 map
  · intro eq
    have mem : F.mem y v ↔ W.mem (m y) (m v) := (image_member_l m mi mf).symm
    exact no (hit.trans (mem.trans ((h.truth g j ground rv fy').trans eq)))

#print axioms issue30_bad_real
end UltimateL.Intro.WeakCollapse
