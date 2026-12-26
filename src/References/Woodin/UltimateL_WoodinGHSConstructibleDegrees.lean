import UltimateL_Intro_Ultimate

/-! The actual constructible degrees over a fixed set parameter: the set
representing a degree is the trace of a relative Jensen class on the
ambient real space. No real-closed hull or ambient choice is involved. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
/-- Pairing and transitive closure occur in the actual relative model,
which then contains the entire Jensen class over its internal seed. -/
private theorem s_seed_inclusion {A B T U : M.Domain} (t : Seed (M:=M) A B T)
    (tr : M.TransitiveSet U) (au : La_d U A) (bu : La_d U B) :
    ∀ x, La_d T x → La_d U x := by
  obtain ⟨p,hp,ht⟩ := t
  have pp : La_d U p := la_closed_l U (ZF.models_kpi_l Z) .pair au bu au
    (show Rd_fun_d .pair A B A p from hp)
  exact fun x hx => la_seed_mono_l Z tr (la_tc_l Z tr pp ht) hx

include Z in
theorem gh_s_seed_names {S x T : M.Domain} (t : Seed (M:=M) S x T) :
    La_d T S ∧ La_d T x := by
  obtain ⟨p,hp,tc⟩ := t
  have h (a : M.Domain) (ap : M.mem a p) : La_d T a :=
    la_transitive_l T (ZF.models_kpi_l Z) tc.1 (la_seed_l T (ZF.models_kpi_l Z))
      (tc.1 _ tc.2.1 _ ap)
  exact ⟨h S ((hp S).mpr (.inl rfl)),h x ((hp x).mpr (.inr rfl))⟩

set_predicate GhSIn / ghSIn_m (S y x) in M using Z.1, K :=
  ⟪∃ p T, pair_sat_l(p,S,y) ∧ tc_sat_l(p,T) ∧ la_sat_l(T,x)⟫

include Z in
theorem gh_s_in_iff {S y x T : M.Domain} (t : Seed (M:=M) S y T) :
    GhSIn S y x ↔ La_d T x := by
  constructor
  · rintro ⟨p,U,hp,tc,hit⟩
    have e := Seed.unique Z (show Seed (M:=M) S y U from ⟨p,hp,tc⟩) t
    exact e ▸ hit
  · intro hit
    obtain ⟨p,hp,tc⟩ := t
    exact ⟨p,T,hp,tc,hit⟩

include Z in
theorem gh_s_in_refl (S x : M.Domain) : GhSIn S x x := by
  obtain ⟨T,t⟩ := seed_exists Z S x
  exact (gh_s_in_iff Z t).mpr (gh_s_seed_names Z t).2

include Z in
theorem gh_s_in_trans {S x y z : M.Domain} (xy : GhSIn S y x)
    (yz : GhSIn S z y) : GhSIn S z x := by
  obtain ⟨T,t⟩ := seed_exists Z S y
  obtain ⟨U,u⟩ := seed_exists Z S z
  exact (gh_s_in_iff Z u).mpr (s_seed_inclusion Z t u.transitive
    (gh_s_seed_names Z u).1 ((gh_s_in_iff Z u).mp yz) x ((gh_s_in_iff Z t).mp xy))

include Z in
theorem gh_s_common_mem {S x T U a : M.Domain}
    (t : Seed (M:=M) S S T) (u : Seed (M:=M) S x U) (aT : La_d T a) : La_d U a :=
  s_seed_inclusion Z t u.transitive (gh_s_seed_names Z u).1 (gh_s_seed_names Z u).1 a aT

include Z in
theorem gh_s_same_model_iff {S x y T U : M.Domain}
    (t : Seed (M:=M) S x T) (u : Seed (M:=M) S y U) :
    (∀ a, La_d T a ↔ La_d U a) ↔ (GhSIn S x y ∧ GhSIn S y x) := by
  constructor
  · intro e
    exact ⟨(gh_s_in_iff Z t).mpr ((e y).mpr (gh_s_seed_names Z u).2),
      (gh_s_in_iff Z u).mpr ((e x).mp (gh_s_seed_names Z t).2)⟩
  · rintro ⟨hy,hx⟩ a
    exact ⟨s_seed_inclusion Z t u.transitive (gh_s_seed_names Z u).1 ((gh_s_in_iff Z u).mp hx) a,
      s_seed_inclusion Z u t.transitive (gh_s_seed_names Z t).1 ((gh_s_in_iff Z t).mp hy) a⟩

set_predicate GhSDegree / ghSDegree_m (S R x X) in M using Z.1, K :=
  ⟪∀ a, a ∈ X ↔ a ∈ R ∧ GhSIn(S,x,a)⟫

include Z in
theorem gh_s_degree_exists (S R x : M.Domain) : ∃ X, GhSDegree S R x X := by
  obtainₛ X,law := ⟪a ∈ R | GhSIn(S,x,a)⟫
  exact ⟨X,law⟩

include Z in
theorem gh_s_degree_same_iff {S R x y X Y : M.Domain}
    (xr : M.mem x R) (yr : M.mem y R) (hx : GhSDegree S R x X)
    (hy : GhSDegree S R y Y) :
    X = Y ↔ GhSIn S x y ∧ GhSIn S y x := by
  constructor
  · rintro rfl
    exact ⟨((hx y).mp ((hy y).mpr ⟨yr,gh_s_in_refl Z S y⟩)).2,
      ((hy x).mp ((hx x).mpr ⟨xr,gh_s_in_refl Z S x⟩)).2⟩
  · rintro ⟨yx,xy⟩
    exact Z.1.eq_of_same_members X Y fun a => (hx a).trans ((and_congr_right fun _ =>
      ⟨fun h => gh_s_in_trans Z h xy,fun h => gh_s_in_trans Z h yx⟩).trans (hy a).symm)

include Z in
theorem gh_s_degree_is_same_model {S R x y X Y T U : M.Domain}
    (xr : M.mem x R) (yr : M.mem y R) (hx : GhSDegree S R x X) (hy : GhSDegree S R y Y)
    (t : Seed (M:=M) S x T) (u : Seed (M:=M) S y U) :
    X = Y ↔ ∀ a, La_d T a ↔ La_d U a :=
  (gh_s_degree_same_iff Z xr yr hx hy).trans (gh_s_same_model_iff Z t u).symm

set_predicate GhSDegrees / ghSDegrees_m (S R D) in M using Z.1, K :=
  ⟪∀ X, X ∈ D ↔ ∃ x ∈ R, GhSDegree(S,R,x,X)⟫

include Z in
theorem gh_s_degrees_exists (S R : M.Domain) : ∃ D, GhSDegrees S R D := by
  obtainₛ P,pow := ⟪𝒫(R)⟫
  obtainₛ D,read := ⟪X ∈ P | ∃ x ∈ R, GhSDegree(S,R,x,X)⟫
  refine ⟨D,fun X => (read X).trans ⟨And.right,?_⟩⟩
  rintro ⟨x,xr,hx⟩
  exact ⟨(pow X).mpr (fun a ax => ((hx a).mp ax).1),x,xr,hx⟩

set_predicate GhSBase / ghSBase_m (D c B) in M :=
  ⟪∀ X ∈ D, c ∈ X → X ∈ B⟫

set_predicate GhSCone / ghSCone_m (R D U) in M :=
  ⟪∀ B, B ∈ U ↔ B ⊆ D ∧ ∃ c ∈ R, GhSBase(D,c,B)⟫

include Z in
theorem gh_s_cone_exists (R D : M.Domain) : ∃ U, GhSCone (M:=M) R D U := by
  obtainₛ U,read := ⟪B ∈ 𝒫(D) | ∃ c ∈ R, GhSBase(D,c,B)⟫
  exact ⟨U,read⟩

include Z in
theorem gh_s_cone_basic {R D U c : M.Domain} (mu : GhSCone (M:=M) R D U)
    (cr : M.mem c R) :
    ∃ B, M.mem B U ∧ ∀ X, M.mem X B ↔ M.mem X D ∧ M.mem c X := by
  obtainₛ B,read := ⟪X ∈ D | c ∈ X⟫
  exact ⟨B,(mu B).mpr ⟨fun X xb => ((read X).mp xb).1,c,cr,
    fun X xd cx => (read X).mpr ⟨xd,cx⟩⟩,read⟩

#print axioms gh_s_seed_names
#print axioms gh_s_in_iff
#print axioms gh_s_in_trans
#print axioms gh_s_same_model_iff
#print axioms gh_s_degree_same_iff
#print axioms gh_s_degree_is_same_model
#print axioms gh_s_degrees_exists
#print axioms gh_s_cone_exists
#print axioms gh_s_cone_basic
end UltimateL.Intro.RankMarker
