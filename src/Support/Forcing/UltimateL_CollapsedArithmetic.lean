import UltimateL_SectionStart
import UltimateL_PrelimDefinable

/-!
# Reading the height of the collapsed lower algebra

In a well-founded ground, identify the cut π(λ⁺⁺+ω) with the actual
ordinal sum (πλ)⁺⁺ + ω *computed in the transitive collapse*. The
cardinal successors here are not asserted to stay cardinals in V[K].
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CaptureModel UltimateL.CollapseTrace

universe u v
variable {D : Structure.{u}} {M : Structure.{v}} {A θ : D.Domain}
  (Z : D.Models ZF) (na : Nonempty {x // D.mem x A})
local notation "N" => rt_model_l A na
local notation "I" => kp_pair_l (ZF.modelsKP Z)
variable (n : (rt_model_l A na).Models ZF)
  {j : M.Domain → (rt_model_l A na).Domain}
  (pe : Pe_d (M := M) («N» := rt_model_l A na) j)
  (m : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP n)
local notation "Ic" => kp_pair_l (ZF.modelsKP m)

include pe in
theorem collapse_cardinal_successor (rank : V_d I θ A) (lim : D.IsLimitOrdinal θ)
    {x y : M.Domain} (cs : D.IsCardinalSuccessor I (j y).val (j x).val) :
    M.IsCardinalSuccessor Ic y x := by
  let ρ : Env M 2 := ⟨Fin.cases y (fun _ => x),fun _ => x⟩
  let k := rt_pair_l (v_transitive_l I rank) na Z.1 (rank_pairs Z rank lim)
  have h := rank_cardinal_successor Z rank lim na (j x).property (j y).property cs
  exact (Formula.satisfies_isCardinalSuccessor_iff Ic m.1 ρ .newest (.bound 1)).mp
    ((pe _ (by simp -implicitDefEqProofs) ρ).mpr
      ((Formula.satisfies_isCardinalSuccessor_iff k
        (rt_model_ext_l Z.1 (v_transitive_l I rank) na) (image_env_l j ρ) .newest (.bound 1)).mpr h))

/-- Absoluteness of the ordinal addition graph for a transitive
submodel. The induction is external on the second summand, not on
any asserted well-foundedness of the forcing extension. -/
theorem sum_upward (wf : WellFounded D.mem) (tr : D.TransitiveSet A)
    (x w y : (N).Domain) (ow : (N).IsOrdinal w)
    (sum : (N).IsOrdinalAddition J y x w) :
    D.IsOrdinalAddition I y.val x.val w.val := by
  have wfn : WellFounded (N).mem := InvImage.wf (fun t : (N).Domain => t.val) wf
  induction w using wfn.induction generalizing y with
  | h w ih =>
    have ow' := (rt_ordinal_iff_l tr na (ZF.modelsKP Z) w).mp ow
    obtain ⟨s,hs,_⟩ := ZF.ordinalAddition_existsUnique Z I x.val ow'
    have eq : y.val = s := by
      apply Z.1.eq_of_same_members
      intro z
      rw [ZF.ordinalAddition_mem_iff Z I ow' hs]
      constructor
      · intro zy
        let t : (N).Domain := ⟨z,tr _ y.property _ zy⟩
        rcases (ZF.ordinalAddition_mem_iff n J (value := t) ow sum).mp zy with hz|⟨i,iw,hi⟩
        · exact .inl hz
        · exact .inr ⟨i.val,iw,ih i iw t (ow.mem iw) hi⟩
      · rintro (zx|⟨i,iw,hi⟩)
        · let t : (N).Domain := ⟨z,tr _ x.property _ zx⟩
          exact (ZF.ordinalAddition_mem_iff n J (value := t) ow sum).mpr (.inl zx)
        · let a : (N).Domain := ⟨i,tr _ w.property _ iw⟩
          have aw : (N).mem a w := iw
          obtain ⟨t,ht,_⟩ := ZF.ordinalAddition_existsUnique n J x (ow.mem aw)
          obtain ⟨_,_,un⟩ := ZF.ordinalAddition_existsUnique Z I x.val (ow'.mem iw)
          have same := (un _ hi).trans (un _ (ih a aw t (ow.mem aw) ht)).symm
          rw [same]
          exact (ZF.ordinalAddition_mem_iff n J (value := t) ow sum).mpr (.inr ⟨a,aw,ht⟩)
    exact eq.symm ▸ hs

include pe n in
theorem collapse_sum (wf : WellFounded D.mem) (tr : D.TransitiveSet A)
    {x w y : M.Domain} (ow : D.IsOrdinal (j w).val)
    (sum : D.IsOrdinalAddition I (j y).val (j x).val (j w).val) :
    M.IsOrdinalAddition Ic y x w := by
  let ρ : Env M 3 := ⟨Fin.cases y (Fin.cases x (fun _ => w)),fun _ => x⟩
  have ord := (rt_ordinal_iff_l tr na (ZF.modelsKP Z) (j w)).mpr ow
  obtain ⟨t,ht,_⟩ := ZF.ordinalAddition_existsUnique n J (j x) ord
  obtain ⟨_,_,un⟩ := ZF.ordinalAddition_existsUnique Z I (j x).val ow
  have eq : j y = t := Subtype.ext
    ((un _ sum).trans (un _ (sum_upward Z na n wf tr _ _ _ ord ht)).symm)
  have good : (N).IsOrdinalAddition J (j y) (j x) (j w) := eq.symm ▸ ht
  exact (Formula.satisfies_isOrdinalAddition_iff Ic m.1 ρ .newest (.bound 1) (.bound 2)).mp
    ((pe _ (by simp -implicitDefEqProofs) ρ).mpr
      ((Formula.satisfies_isOrdinalAddition_iff J n.1 (image_env_l j ρ)
        .newest (.bound 1) (.bound 2)).mpr good))


namespace Start
variable {C : D.Models ZFC} {a : Parameters D} {P R : D.Domain} {K : D.Domain → Prop}
  (s : Start C a P R K)
local notation "Zg" => ZFC.models_zf_l C
local notation "Ig" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "Mc" => rt_model_l s.z.B s.z.nb
local notation "Vθ" => rt_model_l a.thetaRank s.z.na
local notation "Zc" => ZFC.models_zf_l s.z.c
local notation "Jc" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.z.c))

/-- The common cutoff in Υ is the *internal* second successor. -/
theorem successors (A : a.RankData Ig) :
    ∃ ν, (s.z.j ν).val = a.lamPlus ∧
      (Mc).IsCardinalSuccessor Jc ν s.lam ∧ (Mc).IsCardinalSuccessor Jc s.z.κ ν := by
  obtain ⟨X,kx⟩ := s.gen.inhabited
  have hx := (s.side.carrier X).mp (s.gen.proper X kx).1
  have lt : D.mem a.lamPlus a.thetaRank := v_transitive_l Ig A.middleRank _
    (s.z.κval ▸ (s.z.j s.z.κ).property) _ A.lamSuccSucc.2.1
  obtain ⟨ν,eq⟩ := (s.z.range ⟨a.lamPlus,lt⟩).mpr ⟨X,kx,(hx.successors Zg A).1⟩
  have jν : (s.z.j ν).val = a.lamPlus := congrArg Subtype.val eq
  refine ⟨ν,jν,?_,?_⟩
  · apply collapse_cardinal_successor Zg s.z.na s.z.pe Zc A.middleRank
      A.thetaRegular.isLimitOrdinal
    rw [jν,s.jlam]; exact A.lamSucc
  · apply collapse_cardinal_successor Zg s.z.na s.z.pe Zc A.middleRank
      A.thetaRegular.isLimitOrdinal
    rw [s.z.κval,jν]; exact A.lamSuccSucc

/-- Both the ordinal arithmetic and the hierarchy live in the very
same collapsed model, on the very same π provided by §2. -/
theorem exact_low_rank (wf : WellFounded D.mem) (A : a.RankData Ig) :
    ∃ ν b L, (s.z.j ν).val = a.lamPlus ∧
      (Mc).IsCardinalSuccessor Jc ν s.lam ∧ (Mc).IsCardinalSuccessor Jc s.z.κ ν ∧
      (s.z.j b).val = a.lowHeight ∧ (s.z.j L).val = a.low ∧
      (Mc).IsOrdinalAddition Jc b s.z.κ s.z.ω ∧ V_d Jc b L ∧
      Rd_entry_d (s.z.e a.low) L.val s.z.π := by
  obtain ⟨ν,jν,s₁,s₂⟩ := s.successors A
  obtain ⟨L,b,hL,pL,pb,vr⟩ := s.z.rank
  let u : (Mc).Domain := ⟨L,hL⟩
  let t : (Mc).Domain := ⟨b,(s.z.h.collapse.iso.function.bound_l pb).2⟩
  have jt : (s.z.j t).val = a.lowHeight :=
    s.z.h.inj (s.z.h.collapse.inverse_eq (s.z.graph t)
      ((s.z.h.collapse.converse _ _).mpr pb))
  have ju : (s.z.j u).val = a.low :=
    s.z.h.inj (s.z.h.collapse.inverse_eq (s.z.graph u)
      ((s.z.h.collapse.converse _ _).mpr pL))
  have tr := v_transitive_l Ig A.middleRank
  have n : (Vθ).Models ZF := models_of_elementary s.z.pe (rt_model_ext_l Zg.1 tr s.z.na) Zc
  have wz := preserves_zf_l (s.side.cond_order C) Zg s.gen
  refine ⟨ν,t,u,jν,s₁,s₂,jt,ju,?_,(hierarchy_as_rank wz s.z.h.collapse.transitive s.z.nb
    (ZF.modelsKP Zc) t u).mp vr,pL⟩
  apply collapse_sum Zg s.z.na n s.z.pe Zc wf tr
  · rw [s.z.jw]; exact A.towerData.omega.isOrdinal (ZF.modelsKP Zg)
  · rw [jt,s.z.κval,s.z.jw]; exact A.lowSum

end Start
end UltimateL.CoveringInternal
