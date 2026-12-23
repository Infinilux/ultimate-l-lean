import UltimateL_WoodinGHUnionPrincipalGap

/-! Compare the nested principal model with the single Jensen model of the image seed in the original universe. The comparison is onto, including in ill-founded structures. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

variable (seed : Seed (M:=M) A R S) (ar : M.MemberSubset A R)

include seed in
theorem gh_union_nested_iso {B T : (relativeModel Z S).Domain}
    (u : Seed (M:=relativeModel Z S) B (seed.real Z) T) :
    let W := la_model_zf_l S Z seed.transitive
    let L := relativeModel W T
    ∃ e : FullMap (relativeModel Z T.val) L, Function.Surjective e.map ∧
      (∀ a, (e.map a).val.val = a.val) ∧
      e.map ((u.image Z W (la_inner_l Z seed.transitive)).real Z) = u.real W := by
  let W := la_model_zf_l S Z seed.transitive
  let L := relativeModel W T
  let N := relativeModel Z T.val
  let h := la_inner_l Z seed.transitive
  have up : Seed (M:=M) B.val R T.val := u.image Z W h
  obtain ⟨f,cls,comm⟩ := nested_jensen Z W h up.transitive T (fun _ => Iff.rfl)
  let inc := jensen_class W u.transitive
  have range y : La_d T y ↔ ∃ a, f a = y := by
    refine Iff.trans ?_ (cls.range y)
    exact Iff.trans (show La_d T y ↔ ∃ x : L.Domain, x.val=y from
      ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,by rintro ⟨x,rfl⟩;exact x.property⟩) (inc.range y).symm
  let j : N.Domain → L.Domain := fun a => ⟨f a,(range _).mpr ⟨a,rfl⟩⟩
  have onto : Function.Surjective j := by
    intro z
    obtain ⟨x,hx⟩ := (range z.val).mp z.property
    exact ⟨x,Subtype.ext hx⟩
  have full : ∀ a b, L.mem b (j a) ↔ ∃ c, N.mem c a ∧ j c=b := by
    intro a b
    exact (cls.full a b.val).trans (exists_congr fun c =>
      and_congr_right fun _ => ⟨fun eq => Subtype.ext eq,fun eq => congrArg Subtype.val eq⟩)
  have inj : Function.Injective j := fun _ _ eq => cls.inj (congrArg (fun a : L.Domain => a.val) eq)
  refine ⟨⟨j,inj,full⟩,onto,comm,?_⟩
  exact Subtype.ext (Subtype.ext (comm (up.real Z)))

include seed ar in
theorem gh_union_trace_closed (tr : M.SatisfiesSentence traceSentence)
    (real : Baire_d J w R) (ub : UniversalBaire (M:=M) w R A)
    (br : M.MemberSubset B R) (bs : La_d S B) :
    UniversalBaire (M:=M) w R B := by
  obtain ⟨v,U,Γ,rv,good,p,T,pair,tc,law⟩ := (satisfies_trace Z).mp tr
  have eq := rv.1.eq_l Z.1 real.1
  subst v
  have er := baire_unique_l J Z.1 rv real
  subst U
  have t : Seed (M:=M) Γ R T := ⟨p,fun x => (pair x).trans or_comm,tc⟩
  have at' := la_transitive_l T (ZF.models_kpi_l Z) t.transitive (t.contains_left Z)
    ((good A).mpr ⟨ar,ub⟩)
  exact ((good B).mp ((law B).mpr ⟨br,Wadge.subsets Z seed t at' B bs⟩)).2

#print axioms gh_union_nested_iso
#print axioms gh_union_trace_closed
end UltimateL.Intro.RankMarker
