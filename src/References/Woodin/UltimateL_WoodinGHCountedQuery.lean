import UltimateL_WoodinGHQueryComparison
import YesMetaZFC.SetTheory.CountableChoice

/-! The actual HC universe and the real naming convention. Countability
here uses internal injections, including when omega is nonstandard. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem gh_counted_omega_reals {ω : M.Domain} (hw : M.IsOmega ω) :
    Kh_counted_d ω ω ∧ ∀ a, Fn0_d ω ω a → Kh_counted_d ω a := by
  obtain ⟨id,fn,_⟩ := ZF.exists_identityBijection Z J ω
  obtain ⟨C,tr,small,sub,pairs⟩ := countable_pair_enclosure Z hw
    (hw.transitive (ZF.modelsKP Z)) ⟨id,fn⟩
  have counted (a) (ac : M.MemberSubset a C) : Kh_counted_d ω a := by
    obtain ⟨U,tu,⟨h,hf,hi⟩,_,au⟩ := countable_transitive_insert Z hw tr small ac
    exact ⟨U,h,tu,au,fn0_of_function_l (ZF.modelsKP Z) hf,fun x _ y _ i _ => hi x y i⟩
  refine ⟨counted _ sub,fun a f => counted a ?_⟩
  intro p pa
  have g := fn0_function_l (ZF.modelsKP Z) f
  obtain ⟨i,j,pair⟩ := g.1.1 p pa
  have ij : M.PairMember J i j a := ⟨p,pair,pa⟩
  exact pairs p i j (g.input_mem_of_pairMember ij) (g.output_mem_of_pairMember ij) pair

noncomputable def ghCountedQuery {ω R f g E P : M.Domain}
    (real : Baire_d J ω R) (idx : Kc_index_d J ω f g)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair ω f g a b c ∧ M.mem c E) : GhNameQueryData Z where
  ω := ω
  R := R
  f := f
  g := g
  E := E
  P := P
  HC := Kh_counted_d ω
  real := real
  hne := ⟨f,(real.2 f).mpr (fn0_function_l (ZF.modelsKP Z) idx.fst)⟩
  trans := by
    rintro x ⟨T,h,tr,xt,rest⟩ y yx
    exact ⟨T,h,tr,tr x xt y yx,rest⟩
  cover := fun a ar => (gh_counted_omega_reals Z real.1).2 a
    (fn0_of_function_l (ZF.modelsKP Z) ((real.2 a).mp ar))
  wH := (gh_counted_omega_reals Z real.1).1
  fH := (gh_counted_omega_reals Z real.1).2 f idx.fst
  gH := (gh_counted_omega_reals Z real.1).2 g idx.snd
  read := read

include Z in
theorem gh_restrict_real_choice {ω R : M.Domain}
    (ne : ∃ a, M.mem a R) (cc : Descriptive.Cc_d J ω R) : Rcc_d J ω R := by
  intro D P sub tot
  obtain ⟨a,ar⟩ := ne
  obtainₛ U,hU := ⟪ω ∪ R⟫
  obtainₛ Q,hQ,read := ⟪i,x ∈ U | ¬ i ∈ D ∨ rd_entry0_sat_l(i,x,P)⟫ using J
  have total (i) (iw : M.mem i ω) : ∃ x, M.mem x R ∧ Rd_entry_d i x Q := by
    by_cases hi : M.mem i D
    · obtain ⟨x,xr,ix⟩ := tot i hi
      exact ⟨x,xr,(read i x).mpr ⟨(hU i).mpr (.inl iw),(hU x).mpr (.inr xr),.inr ix⟩⟩
    · exact ⟨a,ar,(read i a).mpr ⟨(hU i).mpr (.inl iw),(hU a).mpr (.inr ar),.inl hi⟩⟩
  obtain ⟨F,fn,pass⟩ := cc Q total
  have ff := fn0_of_function_l (ZF.modelsKP Z) fn
  obtainₛ (point) G,gf,gr := ⟪i ∈ D ↦ x ∈ R | rd_entry0_sat_l(i,x,F)⟫ using J
  case value =>
    intro i hi
    obtain ⟨x,xr,ix⟩ := ff.2.1 i (sub i hi)
    exact ⟨x,xr,ix,fun y iy => fn.1.2 i x y ix iy⟩
  refine ⟨G,gf,fun i x ix => ?_⟩
  obtain ⟨hi,h⟩ := (gr i x).mp ix
  exact ((read i x).mp (pass i x h)).2.2.resolve_left (fun neg => neg hi)

include Z in
theorem gh_choice_of_dc {ω R : M.Domain} (hw : M.IsOmega ω)
    (ne : ∃ a, M.mem a R) (dc : Dc_d J ω) : Rcc_d J ω R := by
  apply gh_restrict_real_choice Z ne
  intro P total
  obtain ⟨F,ff,pass⟩ := dc_uniformize_l Z hw dc total
  exact ⟨F,fn0_function_l (ZF.modelsKP Z) ff,pass⟩

#print axioms ghCountedQuery
#print axioms gh_choice_of_dc
end UltimateL.Intro.RankMarker
