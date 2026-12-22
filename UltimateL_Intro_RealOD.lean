import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax
import UltimateL_Intro_RankSimultaneous

/-!
# For reals, ordinal-definability is hereditary

A real is internally a function from ω to ω, hence its members are
Kuratowski pairs of ordinals. No external finiteness or standardness
of ω is used in the proof.
-/

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}


variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z

theorem hod_kpair {x y p : M.Domain} (hx : Hod_d (M := M) x) (hy : Hod_d (M := M) y)
    (hp : KPair_d M p x y) : Hod_d (M := M) p := by
  let L := hod_model_l Z
  let W := ZFC.models_zf_l (hod_zfc Z)
  obtain ⟨q,hq⟩ := (kp_pair_l (ZF.modelsKP W)).total
    (⟨x,hx⟩ : L.Domain) (⟨y,hy⟩ : L.Domain)
  have k := image_kpair_l (M := L) (N := M) Subtype.val (hod_class Z x).full hq
  exact (kpair_unique_l M Z.1 k hp) ▸ q.property

theorem hod_of_od_members {x : M.Domain} (od : Od_d (M := M) x)
    (all : ∀ p, M.mem p x → Hod_d (M := M) p) : Hod_d (M := M) x := by
  obtain ⟨T,tc⟩ := ZF.tc_exists_l I Z x
  obtainₛ A,hA := ⟪p ∈ T | hod_sat_l(p)⟫
  refine hod_bounded_l (ZF.modelsKP Z) (T := A) ?_ (fun y hy =>
    hod_od_l ((hA y).mp hy).2) od (fun p hp =>
      (hA p).mpr ⟨tc.1 _ tc.2.1 p hp,all p hp⟩)
  intro y hy z hz
  obtain ⟨yt,yh⟩ := (hA y).mp hy
  exact (hA z).mpr ⟨tc.1 y yt z hz,hod_transitive_l yh hz⟩

theorem hod_iff_od_real {w x : M.Domain} (hw : M.IsOmega w)
    (real : Fn0_d (M := M) w w x) : Hod_d (M := M) x ↔ Od_d (M := M) x := by
  refine ⟨hod_od_l, fun od => hod_of_od_members Z od ?_⟩
  intro p hp
  obtain ⟨a,ha,b,hb,hp⟩ := real.1 p hp
  have ord := hw.isOrdinal (ZF.modelsKP Z)
  exact hod_kpair Z (hod_ordinal_l Z (ord.mem ha)) (hod_ordinal_l Z (ord.mem hb)) hp

theorem real_image {i : N.Domain → M.Domain} (inj : Function.Injective i)
    (full : ∀ a y, M.mem y (i a) ↔ ∃ c, N.mem c a ∧ i c = y)
    (W : N.Models ZF) {v r : N.Domain} {w R : M.Domain}
    (inside : Baire_d (kp_pair_l (ZF.modelsKP W)) v r) (outside : Baire_d I w R)
    {x : N.Domain} (hx : N.mem x r) : M.mem (i x) R := by
  obtain rfl := outside.1.eq_l Z.1 (image_omega_kp_l i inj full W (ZF.modelsKP Z) inside.1)
  let ρ : Env N 2 := ⟨Fin.cases v (fun _ => x),fun _ => x⟩
  have input := (fn0_sat_l W.1 ρ (.bound 0) (.bound 0) (.bound 1)).mpr
    (fn0_of_function_l (ZF.modelsKP W) ((inside.2 x).mp hx))
  have output := (delta0_image_l i inj full (fn0_delta_l ..) ρ).mp input
  apply (outside.2 _).mpr
  exact fn0_function_l (ZF.modelsKP Z)
    ((fn0_sat_l Z.1 (image_env_l i ρ) (.bound 0) (.bound 0) (.bound 1)).mp output)

/-- The conclusion of Goldberg–Hathaway Lemma 9.4, evaluated inside
the same class as the HOD conclusion. A is not an OD parameter. -/
def ODCapture (R Γ x : M.Domain) : Prop :=
  ∃ A S, M.mem A Γ ∧ ∃ _s : Seed (M := M) A R S,
    ∃ y : (relativeModel Z S).Domain, y.val = x ∧ Od_d (M := relativeModel Z S) y

theorem capture_iff_od {w R Γ x : M.Domain} (outside : Baire_d I w R)
    (hx : M.mem x R) : RealCapture Z R Γ x ↔ ODCapture Z R Γ x := by
  constructor
  · rintro ⟨A,S,ha,s,y,e⟩
    exact ⟨A,S,ha,s,y.val,e,hod_od_l y.property⟩
  · rintro ⟨A,S,ha,s,y,rfl,od⟩
    let W := la_model_zf_l S Z s.transitive
    have j := la_inner_l Z s.transitive
    obtain ⟨v,inside⟩ := Wadge.reflect_reals Z W j (r := s.real Z) outside
    have innerX : Fn0_d (M := relativeModel Z S) v v y :=
      fn0_of_function_l (ZF.modelsKP W) ((inside.2 y).mp hx)
    exact ⟨A,S,ha,s,⟨y,(hod_iff_od_real W inside.1 innerX).mpr od⟩,rfl⟩

theorem pointwise_iff_od {w R Γ : M.Domain} (outside : Baire_d I w R)
    (good : TopGamma (M := M) w R Γ) :
    M.SatisfiesSentence pointwiseSentence ↔
      ∀ x, M.mem x R → ODCapture Z R Γ x :=
  (sat_pointwise Z outside good).trans ⟨fun h x hx => (capture_iff_od Z outside hx).mp (h x hx),
    fun h x hx => (capture_iff_od Z outside hx).mpr (h x hx)⟩

end UltimateL.Intro
