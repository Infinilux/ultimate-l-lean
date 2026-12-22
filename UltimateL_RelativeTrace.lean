import UltimateL_TowerSealing
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax

/-!
# Poveda §3.7: transporting the relative constructibility trace

Here L(R,Γ) is represented by the Jensen hierarchy over the least transitive
seed containing {R,Γ} as an element. The transport argument compares individual
internal Jensen levels. It never assumes agreement on the powerset of R or
on all classes of the two models.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.InnerModel.Relative
open UltimateL.Maximality
universe u v t
variable {M : Structure.{u}}

section Syntax
variable (Z : M.Models ZF)

set_predicate Trace / trace_m (R Γ) in M using Z.1, (ZF.modelsKP Z) satisfies trace_sat_l :=
  ⟪∃ p S, pair_sat_l(p,R,Γ) ∧ tc_sat_l(p,S) ∧
    ∀ A, A ∈ Γ ↔ A ⊆ R ∧ la_sat_l(S,A)⟫

end Syntax

/-- A full map identifies each individual set with its image, member by
member. This is the assumption on inclusions into a common universe, NOT
on the tower elementary embedding. -/
structure FullMap (A : Structure.{u}) (B : Structure.{v}) where
  map : A.Domain → B.Domain
  inj : Function.Injective map
  full : ∀ a y, B.mem y (map a) ↔ ∃ x, A.mem x a ∧ map x = y

variable {N : Structure.{v}} {D : Structure.{t}}

theorem FullMap.mem (e : FullMap M D) {x a : M.Domain} :
    D.mem (e.map x) (e.map a) ↔ M.mem x a := by
  constructor
  · intro h
    obtain ⟨y,hy,hxy⟩ := (e.full a _).mp h
    exact (e.inj hxy) ▸ hy
  · intro h
    exact (e.full a _).mpr ⟨x,h,rfl⟩

def FullMap.identity (A : Structure.{u}) : FullMap A A where
  map := id
  inj := fun _ _ h => h
  full _ y := ⟨fun h => ⟨y,h,rfl⟩,by rintro ⟨x,hx,rfl⟩; exact hx⟩

/-- If the seeds match and the two models have matching indices, an
element at a level of one hierarchy occurs at the same level of the other. -/
theorem relative_member
    (K : M.Models KPi) (L : N.Models KPi) (W : D.Models KPi)
    (e : FullMap M D) (f : FullMap N D)
    (ord : ∀ α, M.IsOrdinal α → ∃ β, N.IsOrdinal β ∧ e.map α = f.map β)
    {S : M.Domain} {T : N.Domain} (seed : e.map S = f.map T)
    {A : M.Domain} (la : La_d S A) :
    ∃ B, La_d T B ∧ e.map A = f.map B := by
  obtain ⟨α,X,hX,ha⟩ := la
  obtain ⟨β,oβ,eq⟩ := ord α hX.1
  obtain ⟨U,V,hU,hV,uv⟩ := ja_common_layer_l K L W e.map e.inj e.full
    f.map f.inj f.full seed eq hX.1 oβ
  have ax : D.mem (e.map A) (f.map V) := by
    rw [← uv,ja_value_unique_l S K hU.2 hX.2]
    exact e.mem.mpr ha
  obtain ⟨B,hb,hb'⟩ := (f.full V _).mp ax
  exact ⟨B,⟨β,V,hV,hb⟩,hb'.symm⟩

/-- Transport the trace statement using inclusion on ordinals in only
one direction, for example from a common outer model to an inner model. -/
theorem trace_transfer
    (Z : M.Models ZF) (ZN : N.Models ZF) (ZD : D.Models ZF)
    (e : FullMap M D) (f : FullMap N D)
    (ord : ∀ α, M.IsOrdinal α → ∃ β, N.IsOrdinal β ∧ e.map α = f.map β)
    {R Γ : M.Domain} {R' Γ' : N.Domain} (eqR : e.map R = f.map R')
    (eqΓ : e.map Γ = f.map Γ') (trace : Trace R' Γ') :
    Trace R Γ := by
  let K := ZF.models_kpi_l Z
  let L := ZF.models_kpi_l ZN
  let W := ZF.models_kpi_l ZD
  obtain ⟨q,T,hq,ht,agreement⟩ := trace
  obtain ⟨p,hp⟩ := KP.exists_pair (ZF.modelsKP Z) R Γ
  obtain ⟨S,hs⟩ := ZF.tc_exists_l (kp_pair_l (ZF.modelsKP Z)) Z p
  have ep := image_pair_l e.map e.full (show Pair_d M p R Γ from hp)
  have fq := image_pair_l f.map f.full hq
  rw [eqR,eqΓ] at ep
  have peq := ZD.1.eq_of_same_members _ _ fun x => (ep x).trans (fq x).symm
  have tc := Tc_d.image_l K W e.map e.inj e.full hs
  rw [peq] at tc
  have seed := tc_unique_l ZD.1 tc (Tc_d.image_l L W f.map f.inj f.full ht)
  refine ⟨p,S,hp,hs,?_⟩
  intro A
  constructor
  · intro hA
    have ea := e.mem.mpr hA
    rw [eqΓ] at ea
    obtain ⟨B,hB,eq⟩ := (f.full _ _).mp ea
    have sub := ((agreement B).mp hB).1
    constructor
    · intro x hx
      have ex := e.mem.mpr hx
      rw [← eq] at ex
      obtain ⟨y,hy,ey⟩ := (f.full _ _).mp ex
      apply e.mem.mp
      rw [eqR,← ey]
      exact f.mem.mpr (sub y hy)
    · have G : M.mem Γ S := hs.1 _ hs.2.1 _ ((hp Γ).mpr (Or.inr rfl))
      exact la_transitive_l S K hs.1 (la_transitive_l S K hs.1 (la_seed_l S K) G) hA
  · rintro ⟨sub,la⟩
    obtain ⟨B,lb,eq⟩ := relative_member K L W e f ord seed la
    have sub' : N.MemberSubset B R' := by
      intro y hy
      have fy := f.mem.mpr hy
      rw [← eq] at fy
      obtain ⟨x,hx,fx⟩ := (e.full _ _).mp fy
      apply f.mem.mp
      rw [← eqR,← fx]
      exact e.mem.mpr (sub x hx)
    apply e.mem.mp
    rw [eqΓ,eq]
    exact f.mem.mpr ((agreement B).mpr ⟨sub',lb⟩)

/-- Γ is an actual set, obtained by separation from the internal powerset. -/
theorem gamma_exists (Z : M.Models ZF) (w R : M.Domain) : ∃ Γ, Gamma Z w R Γ := by
  obtain ⟨P,p⟩ := ZF.exists_powerSet Z R
  let φ : UnarySchema 1 := { code := closedₛ[treeUB_m_freeClosed _ _ rfl rfl] treeUB_m (.bound 1) .newest }
  let ρ : Env M 1 := ⟨fun _ => w,fun _ => w⟩
  obtain ⟨Γ,g⟩ := ZF.separation_exists_d Z φ ρ P
  refine ⟨Γ,?_⟩
  intro A
  rw [g A,p A]
  simp only [φ,schema_read,treeUB_sat_l Z]
  rfl

/-- No externally supplied interpretation of the ground parameters is needed. -/
theorem ground_exists (Z : M.Models ZF) :
    ∃ w R Γ, Baire_d (kp_pair_l (ZF.modelsKP Z)) w R ∧ Gamma Z w R Γ := by
  obtain ⟨w,hw,_⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  obtain ⟨R,hr⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw
  obtain ⟨Γ,hg⟩ := gamma_exists Z w R
  exact ⟨w,R,Γ,hr,hg⟩

/-- The two transfer steps used in Theorem 3.7. D stands for V[J],
W for V[H], and O for a common outer model. The hypotheses allow W and
D to have distinct powersets, even of the identified set of reals. -/
theorem pull_weak_sealing {W O : Structure.{t}}
    (Z : M.Models ZF) (ZN : N.Models ZF) (ZD : D.Models ZF)
    (ZW : W.Models ZF) (ZO : O.Models ZF)
    (j : M.Domain → N.Domain) (el : Elementary j) (i : FullMap N D)
    (e : FullMap D O) (f : FullMap W O)
    (ord : ∀ α, D.IsOrdinal α → ∃ β, W.IsOrdinal β ∧ e.map α = f.map β)
    {R Γ : M.Domain} {Γ' : D.Domain} {r g : W.Domain}
    (sealedΓ : i.map (j Γ) = Γ')
    (eqR : e.map (i.map (j R)) = f.map r) (eqΓ : e.map Γ' = f.map g)
    (weak : Trace r g) : Trace R Γ := by
  have traceJ := trace_transfer ZD ZW ZO e f ord eqR eqΓ weak
  rw [← sealedΓ] at traceJ
  have traceM := trace_transfer ZN ZD ZD i (FullMap.identity D)
    (fun α ha => ⟨i.map α,(KP.kp_ord_image_l (ZF.modelsKP ZN) (ZF.modelsKP ZD)
      i.map i.inj i.full).mp ha,rfl⟩)
    (R := j R) (Γ := j Γ) (R' := i.map (j R)) (Γ' := i.map (j Γ)) rfl rfl traceJ
  let ρ : Env M 2 := ⟨fun i => [R,Γ].get i,fun _ => R⟩
  have sat := (trace_sat_l ZN (image_env_l j ρ) (.bound 0) (.bound 1)).mpr traceM
  exact (trace_sat_l Z ρ (.bound 0) (.bound 1)).mp ((el _ (trace_m_freeClosed _ _ rfl rfl) ρ).mpr sat)

/-- Data still needed for the §3.7 argument. The matching Levy collapse
and weak sealing theorem are inputs, as are the generic ultrapower data,
the maximality instance and the Steel inclusion. Neither the sealing
equality nor a comparison of relative constructible hierarchies is assumed. -/
structure Comparison (V : Structure.{u}) (w R Γ : V.Domain) where
  N : Structure.{u}
  D : Structure.{u}
  W : Structure.{u}
  O : Structure.{u}
  CN : N.Models ZFC
  ZD : D.Models ZF
  ZW : W.Models ZF
  ZO : O.Models ZF
  j : V.Domain → N.Domain
  elementary : Elementary j
  i : FullMap N D
  ΓJ : D.Domain
  realJ : Baire_d (kp_pair_l (ZF.modelsKP ZD)) (i.map (j w)) (i.map (j R))
  gammaJ : Gamma ZD (i.map (j w)) (i.map (j R)) ΓJ
  maximality : PhiMaximality CN ZD i.map
  steel : D.MemberSubset ΓJ (i.map (j Γ))
  e : FullMap D O
  f : FullMap W O
  ord : ∀ α, D.IsOrdinal α → ∃ β, W.IsOrdinal β ∧ e.map α = f.map β
  wH : W.Domain
  RH : W.Domain
  ΓH : W.Domain
  realH : Baire_d (kp_pair_l (ZF.modelsKP ZW)) wH RH
  gammaH : Gamma ZW wH RH ΓH
  reals_eq : e.map (i.map (j R)) = f.map RH
  gamma_eq : e.map ΓJ = f.map ΓH
  weak_sealing : Trace RH ΓH

/-- Theorem 3.7, conditional on the individual external inputs above. -/
theorem theorem37 (Z : M.Models ZF) {w R Γ : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (good : Gamma Z w R Γ) (c : Comparison M w R Γ) : Trace R Γ := by
  have sealedΓ := theorem34 Z c.CN c.ZD c.j c.elementary c.i.map c.i.full
    c.maximality real good c.realJ c.gammaJ c.steel
  exact pull_weak_sealing Z (ZFC.models_zf_l c.CN) c.ZD c.ZW c.ZO c.j c.elementary c.i
    c.e c.f c.ord sealedΓ c.reals_eq c.gamma_eq c.weak_sealing

end UltimateL.Sealing

