import UltimateL_WoodinGHUnionProjectionUp
import UltimateL_WoodinGHUnionPrincipalRank

/-! Read membership in the same Jensen class along an inner map. In particular the relative universe is generated internally by the original real predicate. -/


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

variable {L₀ : Structure.{0}} (Z₀ : L₀.Models ZF) (e₀ : FullMap L₀ M)
    {v₀ r₀ a₀ b₀ p₀ s₀ y₀ i₀ j₀ g₀ : L₀.Domain}
local_alias "J₀" => kp_pair_l (ZF.modelsKP Z₀)
variable (lo : Baire_d J₀ v₀ r₀) (hi : Baire_d J (e₀.map v₀) (e₀.map r₀))

include Z Z₀ e₀ in
theorem gh_union_inner_la (inner : Im_d e₀.map) (B x : L₀.Domain) :
    La_d B x ↔ La_d (e₀.map B) (e₀.map x) := by
  let u := ZF.models_kpi_l Z₀
  let v := ZF.models_kpi_l Z
  have ord := @KP.kp_ord_image_l _ _ (ZF.modelsKP Z₀) K e₀.map e₀.inj e₀.full
  constructor
  · intro h
    obtain ⟨z,hz,eq⟩ := relative_member u v v e₀ (FullMap.identity M)
      (fun a ha => ⟨e₀.map a,ord.mp ha,rfl⟩) (T:=e₀.map B) rfl h
    have val : e₀.map x = z := eq
    exact val.symm ▸ hz
  intro h
  obtain ⟨z,hz,eq⟩ := relative_member v u v (FullMap.identity M) e₀
    (fun a ha => by
      obtain ⟨b,hb⟩ := inner.ord _ ha
      exact ⟨b,ord.mpr (hb.symm ▸ ha),hb.symm⟩) (S:=e₀.map B) (T:=B) rfl h
  have val : x = z := e₀.inj eq
  exact val.symm ▸ hz

theorem gh_union_seed_self (seed : Seed (M:=M) A R S) (ar : M.MemberSubset A R) :
    let L := relativeModel Z S
    ∃ B T, L.MemberSubset B (seed.real Z) ∧ Seed (M:=L) B (seed.real Z) T ∧
      ∀ y, La_d T y := by
  let W := la_model_zf_l S Z seed.transitive
  let a : (relativeModel Z S).Domain := ⟨A,seed.contains_left Z⟩
  obtain ⟨t,u⟩ := seed_exists W a (seed.real Z)
  refine ⟨a,t,fun y h => ar y.val h,u,?_⟩
  have eq : t.val = S := (u.image Z W (la_inner_l Z seed.transitive)).unique Z seed
  have same : t = (⟨S,la_seed_l S (ZF.models_kpi_l Z)⟩ : (relativeModel Z S).Domain) := Subtype.ext eq
  rw [same]
  exact la_model_all_l Z seed.transitive

include Z Z₀ e₀ lo hi in
theorem gh_union_miss_down (det : AD_d J) (dep : Dc_d J (e₀.map v₀))
    (upper : Theta J (e₀.map r₀) θ) (det' : AD_d J₀) (dep' : Dc_d J₀ v₀)
    (lower : Theta J₀ r₀ b₀)
    (miss : ¬ GhDecoderWitness Z (e₀.map v₀) (e₀.map r₀) θ
      (fun i => [e₀.map y₀,e₀.map i₀,e₀.map j₀].get i)) :
    ¬ GhDecoderWitness Z₀ v₀ r₀ b₀ (fun i => [y₀,i₀,j₀].get i) := by
  rintro ⟨φ,cl,E,pass,pres⟩
  have two := gh_two_suslin_of_presented Z₀ lo det' dep' lower pres
  have up := gh_union_two_suslin_up Z Z₀ e₀ lo hi two
  exact miss ⟨φ,cl,e₀.map E,(gh_union_decoder_iff e₀ φ cl E r₀ y₀ i₀ j₀).mp pass,
    (gh_martin_two_suslin Z hi det dep upper up).1⟩

#print axioms gh_union_inner_la
#print axioms gh_union_seed_self
#print axioms gh_union_miss_down
end UltimateL.Intro.RankMarker
