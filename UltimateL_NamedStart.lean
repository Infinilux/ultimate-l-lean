import UltimateL_SectionStart
import UltimateL_ProjectedOn

/-!
# Witnesses for arbitrary presentations of the ground model

The low generic uses the actual internal carrier Q. The upper order
is the internally coded poset; no converse from external to internal
elementarity is part of the data.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CaptureModel UltimateL.CollapseTrace

universe u
variable {D : Structure.{u}}
local notation "pairing(" c ")" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c))
local notation "outer(" C "," P "," R "," K ")" => extension_l _ (ZFC.models_zf_l C) P R P K
local notation "src(" B "," nb ")" => rt_model_l B nb
local notation "tgt(" a "," na ")" => rt_model_l (Parameters.thetaRank a) na
local notation "filter₀(" B "," nb "," a "," na "," j "," p ")" =>
  Induced (rt_model_l B nb) (rt_model_l (Parameters.thetaRank a) na) j p
local notation "inside(" B "," nb "," a "," na "," j "," c "," p "," r ")" =>
  extension_l (rt_model_l B nb) (ZFC.models_zf_l c) p r p
    (Induced (rt_model_l B nb) (rt_model_l (Parameters.thetaRank a) na) j p)

structure NamedAlignment (C : D.Models ZFC) (a : Parameters D)
    (P R : D.Domain) (K : D.Domain → Prop) where
  e : D.Domain → outer(C,P,R,K).Domain
  U : outer(C,P,R,K).Domain
  Y : outer(C,P,R,K).Domain
  B : outer(C,P,R,K).Domain
  π : outer(C,P,R,K).Domain
  σ : outer(C,P,R,K).Domain
  d : outer(C,P,R,K).Domain
  ω₁ : D.Domain
  ground : ∀ x, Gval_d D P R P K x (e x)
  h : CollapsedSide (N := outer(C,P,R,K)) a K e U Y B π σ d
  successor : D.IsCardinalSuccessor pairing(C) ω₁ a.omega
  count : a.kind = .countable → d = e ω₁
  full : a.kind = .full → d = e a.delta
  rank : ∃ L b, outer(C,P,R,K).mem L B ∧ Rd_entry_d (e a.low) L π ∧
    Rd_entry_d (e a.lowHeight) b π ∧ Vr_d B b L
  nb : Nonempty {x // outer(C,P,R,K).mem x B}
  na : Nonempty {x // D.mem x a.thetaRank}
  j : src(B,nb).Domain → tgt(a,na).Domain
  pe : Pe_d (M := src(B,nb)) (N := tgt(a,na)) j
  graph : ∀ b, Rd_entry_d b.val (e (j b).val) σ
  coords : ∀ b x, j b = x ↔ Rd_entry_d (e x.val) b.val π
  range : ∀ x, (∃ b, j b = x) ↔ unionK D K x.val
  c : src(B,nb).Models ZFC
  p : src(B,nb).Domain
  r : src(B,nb).Domain
  v : src(B,nb).Domain
  ω : src(B,nb).Domain
  δ : src(B,nb).Domain
  jp : (j p).val = a.tower
  cut : (j δ).val = a.delta
  δval : δ.val = d
  jw : (j ω).val = a.omega
  jv : (j v).val = a.towerRank
  tower : Tower pairing(c) a.kind ω δ v p r
  g : Generic_d src(B,nb) p r p filter₀(B,nb,a,na,j,p)
  initial : ∀ X, K X → Captures D X a.p → ∃ b, (j b).val = a.p ∧ filter₀(B,nb,a,na,j,p) b
  T : D.Domain
  Q : D.Domain
  S : D.Domain
  H : D.Domain → Prop
  lower : a.Lower pairing(C) T Q S
  projected : ProjectedOn a pairing(C) K H Q
  hg : Generic_d D Q S Q H
  κ : src(B,nb).Domain
  m : inside(B,nb,a,na,j,c,p,r).Domain → outer(C,P,R,K).Domain
  f : outer(C,Q,S,H).Domain → outer(C,P,R,K).Domain
  κval : (j κ).val = a.lamPlusPlus
  collapseκ : Rd_entry_d (e a.lamPlusPlus) κ.val π
  injM : Function.Injective m
  fullM : ∀ x y, outer(C,P,R,K).mem y (m x) ↔
    ∃ b, inside(B,nb,a,na,j,c,p,r).mem b x ∧ m b = y
  fixesM : ∀ x y, Gval_d src(B,nb) p r p filter₀(B,nb,a,na,j,p) x y → m y = x.val
  injF : Function.Injective f
  fullF : ∀ x y, outer(C,P,R,K).mem y (f x) ↔ ∃ b, outer(C,Q,S,H).mem b x ∧ f b = y
  fixesF : ∀ x y, Gval_d D Q S Q H x y → f y = e x
  aligned : Seed.Aligned (preserves_zf_l tower.order (ZFC.models_zf_l c) g)
    (preserves_zf_l lower.order (ZFC.models_zf_l C) hg) m f κ.val

section
local notation "src(" z ")" => rt_model_l (NamedAlignment.B z) (NamedAlignment.nb z)
local notation "tgt(" a "," z ")" => rt_model_l (Parameters.thetaRank a) (NamedAlignment.na z)

structure NamedStart (C : D.Models ZFC) (a : Parameters D)
    (P R : D.Domain) (K : D.Domain → Prop) where
  z : NamedAlignment C a P R K
  W : D.Domain
  side : a.Upper pairing(C) W P R
  gen : Generic_d D P R P K
  captured : ∃ X, K X ∧ Captures D X a.p
  b : src(z).Domain
  hb : (z.j b).val = a.p
  gb : Induced src(z) tgt(a,z) z.j z.p b
  f : src(z).Domain
  jf : (z.j f).val = a.f
  κ : src(z).Domain
  jκ : (z.j κ).val = a.kappa
  lam : src(z).Domain
  jlam : (z.j lam).val = a.lam

end
end UltimateL.CoveringInternal
