import UltimateL_WoodinSteelWFCollection
import UltimateL_WoodinDerivedHCPointWitness

/-! # Choice-free Jensen recursion in the externally wellfounded part

Steel 6.6(b) does not give global wellfoundedness of a tower model.
When its native ω is accessible, the external wellfounded part of any
native ZF model nevertheless satisfies KPi. Thus for accessible seed
and index, the genuine relative stage and its actual recursion
certificate can be read in a common wellfounded universe. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Relative
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.Model.SmallGraph
open UltimateL.Sealing
universe u
variable {M : Structure.{u}}

def steelWFPart {w : M.Domain} (h : Acc M.mem w) : Structure.{u} :=
  ⟨{x // Acc M.mem x},⟨⟨w,h⟩⟩,fun x y => M.mem x.val y.val⟩

def steelWFInclusion {w : M.Domain} (h : Acc M.mem w) : FullMap (steelWFPart h) M :=
  ⟨Subtype.val,fun _ _ q => Subtype.ext q,fun a y =>
    ⟨fun hy => ⟨⟨y,a.property.inv hy⟩,hy,rfl⟩,fun ⟨_,hx,e⟩ => e ▸ hx⟩⟩

theorem steel_wf_part_wellfounded {w : M.Domain} (h : Acc M.mem w) : WellFounded (steelWFPart h).mem :=
  ⟨fun a => (image_acc_iff_l (steelWFInclusion h).map (steelWFInclusion h).full).mp a.property⟩

private theorem coreExt (Z : M.Models ZF) {w : M.Domain} (h : Acc M.mem w) :
    Extensional (steelWFPart h) := by
  let i := steelWFInclusion h
  refine ⟨fun x y same => i.inj (Z.1.eq_of_same_members _ _ ?_)⟩
  intro z
  rw [i.full,i.full]
  exact exists_congr (fun u => and_congr (same u) Iff.rfl)

/-- Full KP and external membership induction on the accessible part;
no native AC, true powerset, or inaccessible heights are required. -/
theorem steel_wf_part_admissible (Z : M.Models ZF) {w : M.Domain} (hw : M.IsOmega w)
    (aw : Acc M.mem w) : (steelWFPart aw).Models KPi := by
  let N := steelWFPart aw
  let i := steelWFInclusion aw
  let e : N.Domain → M.Domain := Subtype.val
  have ext := coreExt Z aw
  have em (x y : N.Domain) : (∀ z, N.mem z x ↔ N.mem z y) ↔ x.val = y.val :=
    ⟨fun h => congrArg e (ext.eq_of_same_members _ _ h),fun h => (show x=y from Subtype.ext h) ▸ fun _ => Iff.rfl⟩
  have δ {n} {φ : Formula 1 n} (hφ : φ.IsDelta0) (ρ : Env N n) :=
    delta0_image_l (M:=N) (N:=M) e i.inj i.full hφ ρ
  apply KPi.models_iff_l.mpr
  refine ⟨⟨ext,?_⟩,fun _ _ h x => (steel_wf_part_wellfounded aw).induction x h⟩
  intro s hs
  rw [Structure.satisfiesSentence_iff]
  intro f
  cases hs with
  | extensionality =>
    simp only [Axioms.extensionality,Sentence.ofFormula,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,Formula.satisfies_extensionalEq_iff_eq ext]
    exact ext.eq_of_same_members
  | emptySet =>
    obtain ⟨o,empty,ow⟩ := hw.1.1
    exact (Axioms.satisfies_emptySet_iff f).mpr ⟨⟨o,aw.inv ow⟩,fun x => empty x.val⟩
  | pairing =>
    apply (Axioms.satisfies_pairing_iff f).mpr
    intro x y
    obtain ⟨p,pr⟩ := KP.exists_pair (ZF.modelsKP Z) x.val y.val
    have ap : Acc M.mem p := .intro p (fun z hz => ((pr z).mp hz).elim
      (fun eq => eq.symm ▸ x.property) (fun eq => eq.symm ▸ y.property))
    exact ⟨⟨p,ap⟩,fun z => (pr z.val).trans (or_congr (em z x).symm (em z y).symm)⟩
  | union =>
    apply (Axioms.satisfies_union_iff f).mpr
    intro x
    obtain ⟨v,un⟩ := KP.exists_union (ZF.modelsKP Z) x.val
    have av : Acc M.mem v := .intro v (fun y hy => ((un y).mp hy).elim fun t ht => (x.property.inv ht.1).inv ht.2)
    refine ⟨⟨v,av⟩,fun y => (un y.val).trans ?_⟩
    exact ⟨fun ⟨z,hz,hy⟩ => ⟨⟨z,x.property.inv hz⟩,hz,hy⟩,fun ⟨z,hz,hy⟩ => ⟨z.val,hz,hy⟩⟩
  | foundation =>
    apply (Axioms.foundation_sat_iff_d f).mpr
    rintro x ⟨z,zx⟩
    obtain ⟨y,yx,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) (set:=x.val) ⟨z.val,zx⟩
    exact ⟨⟨y,x.property.inv yx⟩,yx,fun t => least t.val⟩
  | infinity =>
    apply (Axioms.satisfies_infinity_iff f).mpr
    refine ⟨⟨w,aw⟩,?_,fun x hx => ?_⟩
    · obtain ⟨z,empty,zw⟩ := hw.1.1
      exact ⟨⟨z,aw.inv zw⟩,fun y => empty y.val,zw⟩
    · obtain ⟨s,succ,sw⟩ := hw.1.2 x.val hx
      refine ⟨⟨s,aw.inv sw⟩,fun y => (succ y.val).trans (or_congr_right ?_),sw⟩
      exact ⟨fun q z => q z.val,fun q => (em y x).mp q ▸ fun _ => Iff.rfl⟩
  | separation φ =>
    apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.separationCore φ.toUnarySchema)).mpr
    intro b
    let ρ : Env N _ := ⟨b,f⟩
    let η := image_env_l e ρ
    apply (Axioms.Schema.separation_sat_iff_d ρ φ.toUnarySchema).mpr
    intro x
    obtain ⟨Y,cut⟩ := ZF.separation_exists_d Z φ.toUnarySchema η x.val
    have aY : Acc M.mem Y := .intro Y (fun z hz => x.property.inv ((cut z).mp hz).1)
    refine ⟨⟨Y,aY⟩,fun z => (cut z.val).trans (and_congr_right fun _ => ?_)⟩
    have abs := δ φ.delta0 (ρ.push z)
    rw [image_env_push_l (M:=N) (N:=M) e ρ z] at abs
    simpa only [UnarySchema.denote_iff] using abs.symm
  | collection φ =>
    apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.collectionCore φ.toBinarySchema)).mpr
    intro b
    let ρ : Env N _ := ⟨b,f⟩
    let η := image_env_l e ρ
    apply (Axioms.Schema.collection_sat_iff_d ρ φ.toBinarySchema).mpr
    intro x total
    have eq (y z : N.Domain) : φ.toBinarySchema.denote ρ y z ↔ φ.toBinarySchema.denote η y.val z.val := by
      have ab := δ φ.delta0 ((ρ.push y).push z)
      rw [image_env_push_l (M:=N) (N:=M) e (ρ.push y) z,image_env_push_l (M:=N) (N:=M) e ρ y] at ab
      simpa only [BinarySchema.denote_iff] using ab
    obtain ⟨β,U,_,aβ,rU,cov⟩ := steel_collect_accessible_outputs Z φ.toBinarySchema η x.val (by
      intro y hy
      let t : N.Domain := ⟨y,x.property.inv hy⟩
      obtain ⟨z,hz⟩ := total t hy
      exact ⟨z.val,z.property,(eq t z).mp hz⟩)
    have same (a y : M.Domain) : M.mem y (id a) ↔ ∃ t, M.mem t a ∧ id t = y :=
      ⟨fun h => ⟨y,h,rfl⟩,fun ⟨_,h,q⟩ => q ▸ h⟩
    have aU : Acc M.mem U := image_rank_acc_l Z id same aβ rU
    refine ⟨⟨U,aU⟩,fun y hy => ?_⟩
    obtain ⟨z,zu,hz⟩ := cov y.val hy
    exact ⟨⟨z,aU.inv zu⟩,zu,(eq y ⟨z,aU.inv zu⟩).mpr hz⟩

/-- The native stage is accessible, *and* there is a genuine
certificate in the wellfounded part, so it can be mapped elsewhere.
An accessible ordinal need not be an inaccessible cardinal. -/
theorem steel_wf_part_jensen (Z : M.Models ZF) {w S α : M.Domain}
    (hw : M.IsOmega w) (aw : Acc M.mem w) (seed : Acc M.mem S) (idx : Acc M.mem α) :
    ∃ Y : (steelWFPart aw).Domain,
      Relative.Ja_value_d (M:=steelWFPart aw) ⟨S,seed⟩ ⟨α,idx⟩ Y ∧
      Relative.Ja_value_d (M:=M) S α Y.val := by
  let i := steelWFInclusion aw
  obtain ⟨Y,cert⟩ := Relative.ja_value_exists_l (M:=steelWFPart aw) ⟨S,seed⟩ (steel_wf_part_admissible Z hw aw) ⟨α,idx⟩
  exact ⟨Y,cert,Relative.ja_value_image_l (M:=steelWFPart aw) (N:=M) i.map i.inj i.full (S:=⟨S,seed⟩) (α:=⟨α,idx⟩) (Y:=Y) cert⟩

#print axioms steel_wf_part_admissible
#print axioms steel_wf_part_jensen
end UltimateL.Intro.WeakCollapse
