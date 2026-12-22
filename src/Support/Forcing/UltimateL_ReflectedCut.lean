import UltimateL_ProjectedBox
import UltimateL_PrelimNamesFailure

/-!
# Transferring the lower reflection cut into the collapse

Only bounds on the cardinals of the ranks below λ are needed. They are
transported through the *ground* copy of VΘ, not a presumed elementary
embedding of the ground into V[K]. Regularity of λ plays no role.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CaptureModel UltimateL.CollapseTrace
open UltimateL.Maximality UltimateL.Sealing UltimateL.Intro

universe u v
variable {D : Structure.{u}} {M : Structure.{v}} {A θ : D.Domain}
  (C : D.Models ZFC) (na : Nonempty {x // D.mem x A})
local notation "N" => rt_model_l A na
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
variable (n : (rt_model_l A na).Models ZFC)
  {j : M.Domain → (rt_model_l A na).Domain}
  (pe : Pe_d (M := M) («N» := rt_model_l A na) j)
  (m : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l n))
local notation "Ic" => kp_pair_l (ZF.modelsKP m)

include pe n in
theorem collapse_cut (rank : V_d I θ A) (limit : D.IsLimitOrdinal θ)
    (μ V : M.Domain) (base : V_d I (j μ).val (j V).val)
    (small : CutSmall I (j μ).val (j V).val) : CutSmall Ic μ V := by
  have tr := v_transitive_l I rank
  have full (x : (N).Domain) y : D.mem y x.val ↔ ∃ t : (N).Domain, (N).mem t x ∧ t.val = y :=
    ⟨fun a => ⟨⟨y,tr _ x.property _ a⟩,a,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩
  intro x hx
  have xv : D.mem (j x).val (j V).val := (mem_iff pe x V).mp hx
  obtain ⟨γ,lt,g,inj⟩ := small xv
  have gv := ZF.v_ordinal_mem_l I Z base lt
  have ga : D.mem g A := by
    apply v_relation_mem_l I rank limit (j V).property
    intro p hp
    obtain ⟨a,ha,b,hb,pair⟩ := (fn0_of_function_l (ZF.modelsKP Z) inj.1).1 p hp
    have tv := v_transitive_l I base
    exact ⟨a,tv _ xv _ ha,b,tv _ gv _ hb,pair⟩
  let r : (N).Domain := ⟨γ,tr _ (j μ).property _ lt⟩
  have ng : (N).CardinalLessOrEqual J (j x) r :=
    ⟨⟨g,ga⟩,(image_injection_iff n Z Subtype.val
      (fun _ _ eq => Subtype.ext eq) full).mpr inj⟩
  let ρ : Env M 2 := ⟨Fin.cases x (fun _ => μ),fun _ => μ⟩
  let φ : Formula 1 2 := .existsE (.conj (.mem .newest (.bound 2))
    (Formula.cardinalLessOrEqual kpair_convention_l (.bound 1) .newest))
  have truth : Formula.satisfies (image_env_l j ρ) φ := by
    unfold φ; rw [Formula.satisfies_exists_iff]
    exact ⟨r,(Formula.satisfies_conj_iff _ _ _).mpr ⟨lt,
      (Formula.satisfies_cardinalLessOrEqual_iff J n.1 _ (.bound 1) .newest).mpr ng⟩⟩
  have witness := (pe φ (by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed]) ρ).mpr truth
  change Formula.satisfies ρ (.existsE _) at witness
  rw [Formula.satisfies_exists_iff] at witness
  obtain ⟨u,h⟩ := witness
  obtain ⟨um,le⟩ := (Formula.satisfies_conj_iff _ _ _).mp h
  exact ⟨u,um,(Formula.satisfies_cardinalLessOrEqual_iff Ic m.1 _ (.bound 1) .newest).mp le⟩

namespace Start
variable {C : D.Models ZFC} {a : Parameters D} {P R κ b : D.Domain} {K : D.Domain → Prop}
  (s : Start C a P R K)
local notation "Zg" => ZFC.models_zf_l C
local notation "Ig" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "Mc" => rt_model_l s.z.B s.z.nb
local notation "Vθ" => rt_model_l a.thetaRank s.z.na
local notation "Zc" => ZFC.models_zf_l s.z.c
local notation "Jc" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.z.c))

theorem cut_model (data : a.RankData Ig) {V : D.Domain}
    (base : V_d Ig a.lam V) (small : CutSmall Ig a.lam V) :
    ∃ L, (s.z.j L).val = V ∧ V_d Jc s.lam L ∧ CutSmall Jc s.lam L := by
  have tr := v_transitive_l Ig data.middleRank
  have n : (Vθ).Models ZFC :=
    models_of_elementary s.z.pe (rt_model_ext_l Zg.1 tr s.z.na) s.z.c
  have wz := preserves_zf_l (s.side.cond_order C) Zg s.gen
  obtain ⟨L,eq,vl⟩ := collapse_rank_of_height Zg s.z.nb s.z.na s.z.pe wz
    s.z.h.collapse.transitive data.thetaRegular.isLimitOrdinal data.middleRank s.lam
    (s.jlam.symm ▸ base)
  refine ⟨L,eq,(hierarchy_as_rank wz s.z.h.collapse.transitive s.z.nb (ZF.modelsKP Zc)
    s.lam L).mp vl,?_⟩
  apply collapse_cut C s.z.na n s.z.pe Zc data.middleRank data.thetaRegular.isLimitOrdinal
  · rw [eq,s.jlam]; exact base
  · rw [eq,s.jlam]; exact small

theorem cut_ordinals (data : a.RankData Ig) (limit : D.IsLimitOrdinal a.lam) :
    (Mc).mem s.z.ω s.lam ∧ (Mc).mem s.z.δ s.lam ∧
      (Mc).IsLimitOrdinal s.lam ∧ (Mc).mem s.lam s.z.κ ∧ (Mc).IsLimitOrdinal s.z.κ := by
  have ld : (Mc).mem s.z.δ s.lam := (mem_iff s.z.pe _ _).mpr
    (show D.mem (s.z.j s.z.δ).val (s.z.j s.lam).val from by
      rw [s.z.cut,s.jlam];exact data.deltaLam)
  have base := (limit_transfer s.z.pe s.lam).mpr
    ((rt_limit_l (v_transitive_l Ig data.middleRank) s.z.na (ZF.modelsKP Zg) _).mpr
      (s.jlam.symm ▸ limit))
  have above : (Mc).mem s.z.ω s.lam := base.1.transitive _ ld _
    ((mem_iff s.z.pe _ _).mpr (show D.mem (s.z.j s.z.ω).val (s.z.j s.z.δ).val from by
      rw [s.z.jw,s.z.cut];exact data.above))
  obtain ⟨ν,_,s₁,s₂⟩ := s.successors data
  have lt := s₂.1.1.transitive _ s₂.2.1 _ s₁.2.1
  have high := s₂.1.1.transitive _ lt _ above
  exact ⟨above,ld,base,lt,ZF.infiniteCardinal_isLimitOrdinal Zc Jc s.z.tower.omega
    (ZF.omega_cardinal_l Jc Zc s.z.tower.omega)
    ⟨s₂.1,ZF.exists_inclusionInjection Zc Jc (s₂.1.1.transitive _ high)⟩⟩

end Start
end UltimateL.CoveringInternal
