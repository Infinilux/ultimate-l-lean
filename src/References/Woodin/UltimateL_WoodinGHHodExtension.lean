import UltimateL_WoodinGHHodRows

/-! Extend an above-Θ HOD measure to the full powerset by upward
closure. All coordinate decisions use the same original measure set,
so completeness in the larger model requires no choice of witnesses. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

open InnerModel.Relative

set_predicate GhUpward / ghUpward_m (κ U V) in M :=
  ⟪∀ X, X ∈ V ↔ X ⊆ κ ∧ ∃ D ∈ U, D ⊆ X⟫

variable {κ U θ : H.Domain} {V ω R A S : M.Domain}
    (ultra : Maximal_d (ℳ := H) κ U) (decision : GhRowDecision Z κ.val U.val)
    (lift : GhUpward (M := M) κ.val U.val V)

include ultra lift in
theorem gh_upward_filter : IsFilter_d (ℳ := M) κ.val V ∧ Proper_d (ℳ := M) V := by
  let e := ghHodIncl Z
  refine ⟨⟨fun A h => ((lift A).mp h).1,
    (lift _).mpr ⟨fun _ h => h,κ.val,ultra.1.2.1,fun _ h => h⟩,?_,?_⟩,?_⟩
  · intro X Y xv xy yk
    obtain ⟨_,D,du,dx⟩ := (lift X).mp xv
    exact (lift Y).mpr ⟨yk,D,du,fun x xd => xy x (dx x xd)⟩
  · intro X Y xv yv
    obtain ⟨_,D,du,dx⟩ := (lift X).mp xv
    obtain ⟨_,E,eu,ey⟩ := (lift Y).mp yv
    obtain ⟨d,hd,rfl⟩ := (e.full U D).mp du
    obtain ⟨u,hu,rfl⟩ := (e.full U E).mp eu
    obtain ⟨L,lu,ld,le⟩ := ultra.1.2.2.2 d u hd hu
    have lk : M.MemberSubset L.val κ.val :=
      (image_subset_iff_l e.map e.inj e.full).mpr (ultra.1.1 L lu)
    exact ⟨L.val,(lift _).mpr ⟨lk,L.val,lu,fun _ h => h⟩,
      fun x xl => dx x ((image_subset_iff_l e.map e.inj e.full).mpr ld x xl),
      fun x xl => ey x ((image_subset_iff_l e.map e.inj e.full).mpr le x xl)⟩
  · intro X xv
    obtain ⟨_,D,du,dx⟩ := (lift X).mp xv
    obtain ⟨d,hd,rfl⟩ := (e.full U D).mp du
    obtain ⟨x,xd⟩ := ultra.2.1 d hd
    exact ⟨x.val,dx x.val xd⟩

include ultra lift decision in
theorem gh_upward_maximal (tk : H.mem θ κ) (ne : ∃ l, M.mem l θ.val) :
    Maximal_d (ℳ := M) κ.val V := by
  let e := ghHodIncl Z
  obtain ⟨filter,proper⟩ := gh_upward_filter Z ultra lift
  apply maximal_of_decides_d K filter proper
  intro X Y xk comp
  obtain ⟨l,lt⟩ := ne
  obtainₛ C,c := ⟪{X,X}⟫
  obtain ⟨f,fn,read⟩ := fn0_constant_l K (A := θ.val) ((c X).mpr (.inl rfl))
  obtain ⟨D,du,h⟩ := decision θ.val tk f (fn0_function_l K fn).1
  obtain ⟨d,hd,rfl⟩ := (e.full U D).mp du
  obtain ⟨a,ad⟩ := ultra.2.1 d hd
  have law x (xd : M.mem x d.val) := h a.val x ad xd l lt X ((read l X).mpr ⟨lt,rfl⟩)
  by_cases ax : M.mem a.val X
  · exact .inl ((lift X).mpr ⟨xk,d.val,hd,fun x xd => (law x xd).mp ax⟩)
  have dk : M.MemberSubset d.val κ.val :=
    (image_subset_iff_l e.map e.inj e.full).mpr (ultra.1.1 d hd)
  exact .inr ((lift Y).mpr ⟨fun y hy => ((comp y).mp hy).1,d.val,hd,fun x xd =>
    (comp x).mpr ⟨dk x xd,fun xx => ax ((law x xd).mpr xx)⟩⟩)

include ultra lift decision in
theorem gh_upward_complete : Ed_complete_d κ.val κ.val V := by
  let e := ghHodIncl Z
  obtain ⟨filter,proper⟩ := gh_upward_filter Z ultra lift
  intro μ mk f fn
  obtain ⟨D,du,h⟩ := decision μ mk f (fn0_function_l K fn).1
  obtain ⟨d,hd,rfl⟩ := (e.full U D).mp du
  have dk : M.MemberSubset d.val κ.val :=
    (image_subset_iff_l e.map e.inj e.full).mpr (ultra.1.1 d hd)
  have dv := (lift d.val).mpr ⟨dk,d.val,hd,fun _ a => a⟩
  let k := κ.val
  obtainₛ B,law := ⟪x ∈ k | Ed_all_d(μ,V,f,x)⟫
  refine ⟨B,(lift B).mpr ⟨fun x xb => ((law x).mp xb).1,d.val,hd,?_⟩,law⟩
  intro x xd
  refine (law x).mpr ⟨dk x xd,?_⟩
  intro l lm X xv lx
  obtain ⟨Y,yv,yd,yx⟩ := filter.2.2.2 d.val X dv xv
  obtain ⟨y,yy⟩ := proper Y yv
  exact (h y x (yd y yy) xd l lm X lx).mp (yx y yy)

include ultra lift in
theorem gh_upward_nonprincipal (np : Ed_nonprincipal_d (M := H) U) :
    Ed_nonprincipal_d (M := M) V := by
  let e := ghHodIncl Z
  intro x X sing xv
  obtain ⟨_,D,du,dx⟩ := (lift X).mp xv
  obtain ⟨d,hd,rfl⟩ := (e.full U D).mp du
  obtain ⟨a,ad⟩ := ultra.2.1 d hd
  have ax := (sing a.val).mp (dx a.val ad)
  exact np a d (fun y => ⟨fun yd => e.inj (((sing y.val).mp (dx y.val yd)).trans ax.symm),
    fun eq => eq.symm ▸ ad⟩) hd

include ultra in
theorem gh_hod_extension (ord : H.IsOrdinal κ) (cc : Ed_complete_d κ κ U)
    (np : Ed_nonprincipal_d (M := H) U) (th : Theta J R θ.val) (tk : H.mem θ κ)
    (real : Baire_d J ω R) (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (all : ∀ x, La_d (M := M) S x)
    (minimum : ∀ T, Fseq_space_d J ω ω T → GhDegreeMinimum Z R T) :
    ∃ V, GhUpward (M := M) κ.val U.val V ∧ Maximal_d (ℳ := M) κ.val V ∧
      Ed_complete_d κ.val κ.val V ∧ Ed_nonprincipal_d (M := M) V := by
  have decide := gh_hod_row_decision Z ord ultra cc th tk real sub seed all minimum
  let G := U.val
  obtainₛ P,pow := ⟪𝒫(κ.val)⟫
  obtainₛ V,v := ⟪X ∈ P | ∃ D ∈ G, D ⊆ X⟫
  have h : GhUpward (M := M) κ.val U.val V := fun X => (v X).trans (and_congr (pow X) Iff.rfl)
  exact ⟨V,h,gh_upward_maximal Z ultra decide h tk th.2.1.1,
    gh_upward_complete Z ultra decide h,gh_upward_nonprincipal Z ultra h np⟩

#print axioms gh_upward_filter
#print axioms gh_upward_maximal
#print axioms gh_upward_complete
#print axioms gh_upward_nonprincipal
#print axioms gh_hod_extension
end UltimateL.Intro.RankMarker
