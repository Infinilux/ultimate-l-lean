import UltimateL_WoodinGHClubProductIndex

/-! The finite word space, its two products, and the index graph all belong
to every limit level above ω containing the reals. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {R U V D E P G H f g : M.Domain}

open Pmax
include Z in
set_option maxHeartbeats 900000 in
theorem gh_club_basis_data (real : Baire_d J w R) (lim : M.IsLimitOrdinal b)
    (tr : M.TransitiveSet S) (lev : Ja_d (M:=M) S b C)
    (wb : M.mem w b) (rc : M.mem R C) :
    ∃ T U V E d, M.mem T C ∧ M.mem U C ∧ M.mem V C ∧ M.mem E C ∧ M.mem d C ∧
      GhBasis0_d w R T U V E d := by
  have hw := real.1
  have tc := ja_transitive_l S P₀ tr lev.2
  have rd := plain_jensen_limit_rud Z lim lev
  have wc := ja_ordinal_subset_l P₀ tr lim.1 lev.2 w wb
  obtain ⟨B,jb⟩ := ja_value_exists_l S P₀ w
  have bc := ja_mem_l S P₀ wb jb lev.2
  have tb := ja_transitive_l S P₀ tr jb
  have rb := plain_jensen_limit_rud Z (hw.isLimitOrdinal K) ⟨hw.isOrdinal K,jb⟩
  have sub := ja_ordinal_subset_l P₀ tr (hw.isOrdinal K) jb
  obtain ⟨T,tC,space⟩ := gh_club_words Z hw lim tr lev wc bc rb sub
  obtain ⟨D,dc,idx⟩ := gh_club_word_index Z hw lim tr lev wc bc tb rb sub tC space
  obtain ⟨f,g,pair⟩ := kc_index_exists_l Z hw
  have fc := tc R rc f ((real.2 f).mpr (fn0_function_l K pair.fst))
  have gc := tc R rc g ((real.2 g).mpr (fn0_function_l K pair.snd))
  obtain ⟨U,uc,two⟩ := gh_club_product Z rd tC tC
  obtain ⟨H,hc,idx2⟩ := gh_club_product_index Z hw lim tr lev wc pair fc gc
    tC tC dc idx dc idx uc two
  obtain ⟨V,vc,three⟩ := gh_club_product Z rd tC uc
  obtain ⟨E,ec,idx3⟩ := gh_club_product_index Z hw lim tr lev wc pair fc gc
    tC uc dc idx hc idx2 vc three
  obtain ⟨d,dw⟩ := (hw.isLimitOrdinal K).2.1
  exact ⟨T,U,V,E,d,tC,uc,vc,ec,tc w wc d dw,(gs_space_iff_l Z real).mpr space,
    (gh_prod0_iff Z).mpr two,(gh_prod0_iff Z).mpr three,idx3,dw⟩

include Z in
theorem gh_club_basis_ready (real : Baire_d J w R) (lim : M.IsLimitOrdinal b)
    (tr : M.TransitiveSet S) (lev : Ja_d (M:=M) S b C)
    (wb : M.mem w b) (rs : M.mem R S) (sc : M.mem S C) :
    GhHasBasis_d (M := rt_model_l C ⟨⟨S,sc⟩⟩) ⟨S,sc⟩ := by
  have tc := ja_transitive_l S P₀ tr lev.2
  have wc := ja_ordinal_subset_l P₀ tr lim.1 lev.2 w wb
  have rc := tc S sc R rs
  obtain ⟨T,U,V,E,d,tC,uC,vC,eC,dC,basis⟩ := gh_club_basis_data Z real lim tr lev wb rc
  let ne : Nonempty {x : M.Domain // M.mem x C} := ⟨⟨S,sc⟩⟩
  let N := rt_model_l C ne
  let a : N.Domain := ⟨w,wc⟩
  let r : N.Domain := ⟨R,rc⟩
  have ext := rt_model_ext_l Z.1 tc ne
  intro i A _ oi read
  have eq : i = a := oi.eq_l ext (rt_omega_l tc ne Z.1 a real.1)
  subst i
  have er : A = r := by
    apply ext.eq_of_same_members
    intro u
    exact (read u).trans ((rt_fn_l tc ne Z.1 a a u).trans
      ((⟨fn0_function_l K,fn0_of_function_l K⟩ : Fn0_d w w u.val ↔ _).trans (real.2 u.val).symm))
  subst A
  let t : N.Domain := ⟨T,tC⟩
  let u : N.Domain := ⟨U,uC⟩
  let v : N.Domain := ⟨V,vC⟩
  let e : N.Domain := ⟨E,eC⟩
  let k : N.Domain := ⟨d,dC⟩
  let ρ : Env N 7 := ⟨fun i => [a,r,t,u,v,e,k].get i,fun _ => k⟩
  refine ⟨t,u,v,e,k,?_⟩
  apply (ghBasis0_sat_l ext ρ (.bound 0) (.bound 1) (.bound 2)
    (.bound 3) (.bound 4) (.bound 5) (.bound 6)).mp
  apply (rt_model_delta_l tc ne (ghBasis0_delta ..) ρ).mpr
  exact (ghBasis0_sat_l Z.1 (image_env_l (M:=N) (N:=M) Subtype.val ρ) (.bound 0) (.bound 1) (.bound 2)
    (.bound 3) (.bound 4) (.bound 5) (.bound 6)).mpr basis

#print axioms gh_club_basis_data
#print axioms gh_club_basis_ready
end UltimateL.Intro.RankMarker
