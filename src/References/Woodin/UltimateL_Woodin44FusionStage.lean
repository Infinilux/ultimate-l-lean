import UltimateL_Woodin44FusionFinite

/-! One native binary fusion level: use P(n) as the finite binary
prefix space, refine all distinct pairs against every dense set
whose actual natural code is already below the new level. This
avoids both external finite lists and any requirement that the
forcing be atomless. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhCjLayer / ghCjLayer_m (n B) in M :=
  ⟪∀ s, s ∈ B ↔ s ⊆ n⟫

set_predicate GhCjCut / ghCjCut_m (n x s) in M :=
  ⟪∀ v, v ∈ s ↔ v ∈ n ∧ v ∈ x⟫

set_predicate GhCjStage / ghCjStage_m (n P f) in M :=
  ⟪∃ B, GhCjLayer(n,B) ∧ Fn0_d(B,P,f)⟫

set_predicate GhCjStageStep / ghCjStageStep_m (n m Q D E f g) in M :=
  ⟪(∀ s a t b, GhCjCut(n,s,t) → rd_entry0_sat_l(s,a,g) → rd_entry0_sat_l(t,b,f) →
      rd_entry0_sat_l(a,b,Q)) ∧
    (∀ A ∈ D, ∀ i ∈ m, rd_entry0_sat_l(A,i,E) →
      ∀ s t, s ⊆ m → t ⊆ m → ¬ GhEqual(s,t) →
        ∃ k v, kpair0_sat_l(k,v,A) ∧ kpair0_sat_l(v,s,t) ∧ GhCjHit(Q,g,k))⟫

include Z in
theorem gh_cj_layer_unique {n B C : M.Domain} (b : GhCjLayer n B) (c : GhCjLayer n C) :
    B=C := Z.1.eq_of_same_members B C (fun s => (b s).trans (c s).symm)

include Z in
theorem gh_cj_cut_exists (n x : M.Domain) : ∃ s, GhCjCut n x s := by
  obtainₛ s,read := ⟪v ∈ n | v ∈ x⟫
  exact ⟨s,read⟩

include Z in
theorem gh_cj_cut_unique {n x s t : M.Domain} (h : GhCjCut n x s) (g : GhCjCut n x t) :
    s=t := Z.1.eq_of_same_members s t (fun v => (h v).trans (g v).symm)

include Z in
theorem gh_cj_stage_fn {n P f B : M.Domain} (h : GhCjStage n P f) (b : GhCjLayer n B) :
    Fn0_d B P f := by
  -- use the actual canonical powerset object, not any external set
  obtain ⟨B',b',fn⟩ := h
  exact gh_cj_layer_unique Z b' b ▸ fn

/-- Stage extension, including all earlier dense sets. -/
theorem gh_cj_stage_extension {w n m P Q D E U f : M.Domain}
    (hw : M.IsOmega w) (mw : M.mem m w)
    (ord : Cond_order_d M P Q P) (prod : M.IsCartesianProduct J U P P)
    (sub : ∀ A, M.mem A D → M.MemberSubset A U)
    (dense : ∀ A, M.mem A D → GhCjPairDense (M:=M) P Q A)
    (inj : M.IsSetInjectionFromTo J E D w)
    (stage : GhCjStage n P f) :
    ∃ g, GhCjStage m P g ∧ GhCjStageStep n m Q D E f g := by
  obtain ⟨B,b,ff⟩ := stage
  obtainₛ C,c := ⟪𝒫(m)⟫
  let finC := ZF.finite_power_l Z J hw
    (show Finite_d J w m from ⟨m,mw,ZF.exists_inclusionInjection Z J (fun _ h => h)⟩) c
  obtainₛ (point) f',fp,read := ⟪s ∈ C ↦ a ∈ P |
    ∃ t ∈ B, GhCjCut(n,s,t) ∧ rd_entry0_sat_l(t,a,f)⟫ using J
  case value =>
    intro s sC
    obtain ⟨t,ct⟩ := gh_cj_cut_exists Z n s
    have tb := (b t).mpr (fun v vt => ((ct v).mp vt).1)
    obtain ⟨a,ap,ta⟩ := ff.2.1 t tb
    refine ⟨a,ap,⟨t,tb,ct,ta⟩,?_⟩
    rintro a' ⟨t',_,ct',ta'⟩
    obtain rfl := gh_cj_cut_unique Z ct ct'
    exact (fn0_function_l K ff).1.2 t a a' ta ta'
  obtainₛ D',d' := ⟪A ∈ D | ∃ i ∈ m, rd_entry0_sat_l(A,i,E)⟫ using J
  obtainₛ (point) E',fe,re := ⟪A ∈ D' ↦ i ∈ m | rd_entry0_sat_l(A,i,E)⟫ using J
  case value =>
    intro A ad
    obtain ⟨_,i,im,ai⟩ := (d' A).mp ad
    exact ⟨i,im,ai,fun j aj => inj.1.1.2 A i j ai aj⟩
  have smallD : Finite_d J w D' := ⟨m,mw,E',fe,fun A A' i ai ai' =>
    inj.2 A A' i ((re A i).mp ai).2 ((re A' i).mp ai').2⟩
  obtainₛ Y,y := ⟪C × C⟫ using J
  obtainₛ V,v := ⟪Y × D'⟫ using J
  have vf := ZF.finite_product_l J Z hw (ZF.finite_product_l J Z hw finC finC y) smallD v
  obtainₛ W,readW := ⟪k ∈ V | GhCjDemand(C,D,k)⟫
  have wf := ZF.finite_subset_l J Z vf (fun k kw => ((readW k).mp kw).1)
  obtain ⟨g,gf,refine,hit⟩ := gh_cj_refine_finite Z hw ord prod sub dense wf
    (fun k kw => ((readW k).mp kw).2) f' (fn0_of_function_l K fp)
  refine ⟨g,⟨C,c,gf⟩,⟨?_,?_⟩⟩
  · intro s a t b' ct sa tb'
    have sc := (gf.bound_l sa).1
    obtain ⟨a',ap,sa'⟩ := fp.2.2 s sc
    obtain ⟨_,t',_,ct',t'a'⟩ := (read s a').mp sa'
    obtain rfl := gh_cj_cut_unique Z ct ct'
    have eq := (fn0_function_l K ff).1.2 t a' b' t'a' tb'
    exact eq ▸ refine s sc a a' sa sa'
  · intro A AD i im ai s t sm tm ne
    have sc := (c s).mpr sm
    have tc := (c t).mpr tm
    have Ad := (d' A).mpr ⟨AD,i,im,ai⟩
    obtain ⟨z,zst⟩ := J.total s t
    have zY := (y z).mpr ⟨s,sc,t,tc,zst⟩
    obtain ⟨k,kzA⟩ := J.total z A
    have kV := (v k).mpr ⟨z,zY,A,Ad,kzA⟩
    have kd : GhCjDemand C D k := ⟨s,sc,t,tc,A,AD,z,kzA,zst,ne⟩
    exact ⟨k,z,kzA,zst,hit k ((readW k).mpr ⟨kV,kd⟩)⟩

#print axioms gh_cj_stage_extension
end UltimateL.Intro.RankMarker
