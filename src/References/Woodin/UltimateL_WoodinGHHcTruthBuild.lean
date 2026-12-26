import UltimateL_WoodinGHHcTruthRead

/-! Completeness of the bounded certificate. One HC set encloses
both names and the natural-square certificate, independently of the
complexity of the source formula. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
open Pmax
variable {T F a b w D H R P q f g h i x z A F₁ F₂ D₁ D₂ T₁ T₂ : M.Domain}
variable (dc : Dc_d J w) (real : Baire_d J w R)
variable (φ : Kh_form_m 2)
local_alias "Test" => ghHcCompiled φ

include real in
theorem gh_hc_one_name (idx : Kc_index_d J w f g) (zw : M.mem z w)
    (xh : Kh_counted_d w x) :
    ∃ a D T F, M.mem a R ∧ Kc_iso_d w z f g a D T F x ∧
      Kh_counted_d w D ∧ Kh_counted_d w T ∧ Kh_counted_d w F := by
  obtain ⟨T,h,cover⟩ := xh
  obtain ⟨a,D,F,bin,iso⟩ := kc_object_encode_l Z real.1 zw idx cover
  obtain ⟨dh,th,fh,_⟩ := gh_iso_support Z real.1 iso
  exact ⟨a,D,T,F,(real.2 _).mpr (fn0_function_l K bin.1),iso,dh,th,fh⟩

include real dc in
set_option maxHeartbeats 2400000 in
theorem gh_hc_cert_build (ar : M.MemberSubset A R) (xr : M.mem x R)
    (qh : Kh_counted_d w q)
    (truth : Kh_truth_d A (Kh_counted_d w) φ (fun i => [x,q].get i)) :
    ∃ D, Kh_counted_d w D ∧ GhHcCert (M:=M) Test w R A D x q := by
  obtain ⟨z,zero,zw⟩ := real.1.1.1
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  obtain ⟨P,H,sq,ph,hh⟩ := gh_hc_square Z real.1
  have xh := (gh_counted_omega_reals Z real.1).2 x (fn0_of_function_l K ((real.2 x).mp xr))
  obtain ⟨a,D₁,T₁,F₁,ra,ix,d₁,t₁,f₁⟩ := gh_hc_one_name Z real idx zw xh
  obtain ⟨b,D₂,T₂,F₂,rb,iq,d₂,t₂,f₂⟩ := gh_hc_one_name Z real idx zw qh
  obtain ⟨D,dh,inD⟩ := gh_hc_family Z real.1
    (fun i : Fin 8 => [P,H,D₁,T₁,F₁,D₂,T₂,F₂].get i)
    (Fin.cases ph (Fin.cases hh (Fin.cases d₁ (Fin.cases t₁ (Fin.cases f₁ (Fin.cases d₂
      (Fin.cases t₂ (Fin.cases f₂ (fun i => i.elim0)))))))))
  have code := gh_hc_index_make Z idx sq (inD 0) (inD 1)
  have out := (gh_hc_compiled Z dc real φ ar zero zw idx
    ⟨D₁,T₁,F₁,ix⟩ ⟨D₂,T₂,F₂,iq⟩).mpr truth
  exact ⟨D,dh,xr,z,zw,fun i h => (zero i h).elim,
    f,(real.2 _).mpr (fn0_function_l K idx.fst),g,(real.2 _).mpr (fn0_function_l K idx.snd),
    a,ra,b,rb,code,⟨D₁,inD 2,T₁,inD 3,F₁,inD 4,ix⟩,⟨D₂,inD 5,T₂,inD 6,F₂,inD 7,iq⟩,out⟩

#print axioms gh_hc_one_name
#print axioms gh_hc_cert_build
end UltimateL.Intro.RankMarker
