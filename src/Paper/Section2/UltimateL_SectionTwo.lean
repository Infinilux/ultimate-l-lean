import UltimateL_ActualGeneric
import UltimateL_NativeProjection
import UltimateL_GroundDecode

/-!
# The simultaneous output of Lemmas 2.12–2.17

The two quotient embeddings and the elementary uncollapse are supplied
together. In particular the p and δ in the induced extension are *the
same* preimages as in the uncollapse, and κ is the collapse of λ⁺⁺.

This statement uses externally well-founded ground presentations and an
inaccessible choice of Θ. Its two remaining construction inputs are
separated: capture of one predense set in a side condition (2.8) and,
only in the countable case, a system of ground labels (2.17.2).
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

structure Alignment (C : D.Models ZFC) (a : Parameters D)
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
  projected : ProjectedLow a pairing(C) K H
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

variable {a : Parameters D} (C : D.Models ZFC) {P R : D.Domain} {K : D.Domain → Prop}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "W" => extension_l D (ZFC.models_zf_l C) P R P K

theorem section_two (wf : WellFounded D.mem) (A : a.Data I)
    (strong : D.IsStrongLimitCardinal I a.delta)
    (strongTheta : D.IsRegularCardinal I a.theta ∧ D.IsStrongLimitCardinal I a.theta)
    (side : Side a I P R) (gen : Generic_d D P R P K)
    (lift : CaptureLift a I) (labels : a.kind = .countable → Seed.CanLabel a I) :
    Nonempty (Alignment C a P R K) := by
  have std := (std_omega_acc_iff_l (ZF.modelsKP Z) A.towerData.omega).mp (wf.apply _)
  obtain ⟨e,U,Y,B,π,σ,d,ω₁,old,h,card,_,htc,htf,rank⟩ :=
    lemma_2_14_native C std A strong side gen
  let nb : Nonempty {x // (W).mem x B} := ⟨⟨d,h.named_delta.1⟩⟩
  let na : Nonempty {x // D.mem x a.thetaRank} := ⟨⟨a.delta,h.named_delta.2⟩⟩
  obtain ⟨j,pe,graph,coords,range⟩ := h.inverse_embedding nb na
  let δ : (rt_model_l B nb).Domain := ⟨d,h.named_delta.1⟩
  have cut : (j δ).val = a.delta := h.inverse_cut nb na graph
  have c := h.local_zfc C nb na pe A.toRankData side gen strongTheta
  have n := ZFC.models_zf_l (middle_zfc C na A.toRankData strongTheta)
  obtain ⟨p,jp⟩ := named_preimage C nb na A.toRankData side gen range a.tower
    (by simp [Parameters.lowNames])
  obtain ⟨ω,v,r,jw,jv,tower,g⟩ :=
    lemma_2_15_native C na pe c n std A.toRankData side gen lift range jp cut
  obtain ⟨T,Q,S,H,lower,proj,hg⟩ := projected_exists C std A side gen
  obtain ⟨κ,m,f,κval,collapseκ,im,fm,gm,if',ff,gf,aligned⟩ :=
    h.upsilon_native C nb na pe graph range c wf A strong side gen old lower proj hg jp cut
      tower g htf (fun eq => Seed.coded_of_label C na pe (ZF.modelsKP n) range side gen cut
        std A strong (labels eq))
  exact ⟨⟨e,U,Y,B,π,σ,d,ω₁,old,h,card,htc,htf,rank,nb,na,j,pe,graph,coords,range,c,
    p,r,v,ω,δ,jp,cut,rfl,jw,jv,tower,g,fun _ kx cap =>
      initial_in_induced C na pe c A side gen range jp kx cap,
    T,Q,S,H,lower,proj,hg,κ,m,f,κval,collapseκ,im,fm,gm,if',ff,gf,aligned⟩⟩

theorem section_two_full (wf : WellFounded D.mem) (A : a.Data I)
    (strong : D.IsStrongLimitCardinal I a.delta)
    (strongTheta : D.IsRegularCardinal I a.theta ∧ D.IsStrongLimitCardinal I a.theta)
    (side : Side a I P R) (gen : Generic_d D P R P K)
    (lift : CaptureLift a I) (kind : a.kind = .full) :
    Nonempty (Alignment C a P R K) := by
  apply section_two C wf A strong strongTheta side gen lift
  intro bad
  cases kind.symm.trans bad

end UltimateL.CoveringInternal
