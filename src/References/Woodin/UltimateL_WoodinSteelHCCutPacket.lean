import UltimateL_WoodinDerivedHCPointWitness
import YesMetaZFC.SetTheory.Pmax.Parameter.HCCover

/-! # Real codes for every HC witness inside a common bounded part

One actual hereditary set in the range of the cut suffices to localize
not only the real code but its collapse graph, its transitive target and
the object itself. The bounded part may lack ZF. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax Relative
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u v
variable {K : Structure.{u}} {M : Structure.{v}}

private theorem extOfFull (l : FullMap K M) (ext : Extensional M) : Extensional K := by
  refine ⟨fun x y agree => l.inj (ext.eq_of_same_members _ _ ?_)⟩
  intro z
  rw [l.full,l.full]
  exact exists_congr (fun a => and_congr (agree a) Iff.rfl)

/-- The actual transitive collapse certificate is absolute along a
member-full copy even when the domain has only extensionality. -/
theorem hc_rooted_code_in_full_cut (l : FullMap K M) (ext : Extensional M)
    {w z f g b D T F x : K.Domain} :
    Kc_iso_d w z f g b D T F x ↔
      Kc_iso_d (l.map w) (l.map z) (l.map f) (l.map g) (l.map b) (l.map D) (l.map T) (l.map F) (l.map x) := by
  let ρ : Env K 9 := ⟨fun i => [w,z,f,g,b,D,T,F,x].get i,fun _ => w⟩
  let v : Fin 9 → Term 9 := .bound
  exact (kc_iso_sat_l (extOfFull l ext) ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)).symm.trans
    ((delta0_image_l l.map l.inj l.full (kc_iso_delta_l ..) ρ).trans
      (kc_iso_sat_l ext (image_env_l l.map ρ) ..))

/-- From ambient hereditary countability, produce the whole rooted
code *inside* a bounded member-full chart, not just an external omega
sequence of objects. The hereditary set can be any Hχ for limit χ>ω. -/
theorem hc_bounded_collapse_packet (l : FullMap K M) (Z : M.Models ZF)
    {w z f g H : K.Domain} {χ : M.Domain} (hw : M.IsOmega (l.map w))
    (zw : M.mem (l.map z) (l.map w))
    (index : Kc_index_d (kp_pair_l (ZF.modelsKP Z)) (l.map w) (l.map f) (l.map g))
    (lim : M.IsLimitOrdinal χ) (wχ : M.mem (l.map w) χ)
    (hH : H_d (kp_pair_l (ZF.modelsKP Z)) χ (l.map H)) {x : M.Domain}
    (hc : Kh_counted_d (l.map w) x) :
    ∃ a b D T F : K.Domain, l.map a = x ∧ Fn0_d w w b ∧ Kc_iso_d w z f g b D T F a := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨T,h,cover⟩ := hc
  obtain ⟨b,D,F,bin,obj⟩ := kc_object_encode_l Z hw zw index cover
  have wH := ZF.h_ordinal_l I Z lim hH wχ
  have bH := kq_function_hmem_l Z hw lim wχ hH wH wH (fn0_function_l (ZF.modelsKP Z) bin.1)
  have dH := ZF.h_subsets_l I Z lim hH wH D obj.1
  have tH := (kh_cover_members_l Z hw lim wχ hH cover).1
  have fH := kq_function_hmem_l Z hw lim wχ hH dH tH (fn0_function_l (ZF.modelsKP Z) obj.fn_l)
  have xH := ZF.h_transitive_l I Z hH T tH x cover.2.1
  obtain ⟨a,_,rfl⟩ := (l.full H x).mp xH
  obtain ⟨b,_,rfl⟩ := (l.full H b).mp bH
  obtain ⟨D,_,rfl⟩ := (l.full H D).mp dH
  obtain ⟨T,_,rfl⟩ := (l.full H T).mp tH
  obtain ⟨F,_,rfl⟩ := (l.full H F).mp fH
  have fn : Fn0_d w w b := by
    let ρ : Env K 3 := ⟨fun i => [w,w,b].get i,fun _ => w⟩
    let v : Fin 3 → Term 3 := .bound
    exact (fn0_sat_l (extOfFull l Z.1) ρ (v 0) (v 1) (v 2)).mp
      ((delta0_image_l l.map l.inj l.full (fn0_delta_l ..) ρ).mpr
        ((fn0_sat_l Z.1 (image_env_l l.map ρ) (v 0) (v 1) (v 2)).mpr bin.1))
  exact ⟨a,b,D,T,F,rfl,fn,(hc_rooted_code_in_full_cut l Z.1).mpr obj⟩

#print axioms hc_bounded_collapse_packet
#print axioms hc_rooted_code_in_full_cut
end UltimateL.Intro.WeakCollapse
