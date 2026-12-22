import UltimateL_WoodinPositiveQueryTrace

/-! # Positive formula comparison from every actual later proper prefix
The pointset is separated inside each stage using the literal image of
the birth tree. Its trace in the full collapse is proved, not assumed.
The same checked name transition reads both signs. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary Pmax Relative
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem query_positive_set {D : Structure.{u}} (W : D.Models ZF) {w R : D.Domain}
    (ba : Baire_d (kp_pair_l (ZF.modelsKP W)) w R) (Q F T : D.Domain) :
    ∃ B, D.MemberSubset B R ∧ ∀ x, D.mem x B ↔ Tp_projection_d (kp_pair_l (ZF.modelsKP W)) w w Q F T x := by
  let J := kp_pair_l (ZF.modelsKP W)
  obtainₛ B, sep := ⟪x ∈ R | Tp_projection_d(w,w,Q,F,T,x)⟫ using J
  exact ⟨B,fun x hx => ((sep x).mp hx).1,fun x => (sep x).trans
    ⟨And.right,fun p => ⟨(ba.2 x).mpr (p.elim fun _ h => h.2.2.1),p⟩⟩⟩

variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
local_alias "E" => extension_l M Z P U P G
variable (lev : Levy Z w δ K P U) (gen : Generic_d M P U P G)
local_alias "ZE" => preserves_zf_l (Levy.poset Z lev) Z gen
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) (ec : ∀ z, Gval_d M P U P G z (e.map z))
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e

include ec in
theorem hom_star_positive_catalog_at_later_stages (hw : M.IsOmega w) (wd : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ) {A : E.Domain}
    (hom : HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) A) :
    ∃ S : E.Domain, Baire_d J (e.map w) S ∧
      ∃ s : Stage, ∀ t : Stage, M.MemberSubset s.α t.α →
        ∃ f : FullMap s.model t.model, SameStageNames s t f ∧
        ∃ R X N : t.model.Domain, let Iₜ := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc))
          Baire_d Iₜ (t.j.map w) R ∧ t.model.MemberSubset X R ∧ Npair_d Iₜ (t.j.map w) N ∧
          (∀ y, Fn0_d (t.j.map w) (t.j.map w) y → (t.model.mem y X ↔ E.mem (t.i.map y) A)) ∧
          ∀ {n : Nat} {φ : Rt_form_m n}, HcPositiveMatrix φ →
            HcRawSharedTree t.zfc ZE t.i (t.j.map w) N X R A S φ ∧
            ∀ v : Fin n → t.model.Domain, (∀ i, t.model.mem (v i) R) →
              (Rt_truth_d X R φ v ↔ Rt_truth_d A S φ (t.i.map ∘ v)) := by
  obtain ⟨H,Q,F,_,p,words,s,T,S₀,R₀,X₀,_,pair,_,signs⟩ :=
    old_alphabet_of_hom_star C lev gen e ec hw wd reg sl hom
  have hwE := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
  obtain ⟨S,ba⟩ := baire_exists_l J ZE hwE
  refine ⟨S,ba,s,?_⟩
  intro t le
  obtain ⟨f,names⟩ := same_names_between s t sl.1.1 hw le
  let W := ZFC.models_zf_l t.zfc
  let Iₜ := kp_pair_l (ZF.modelsKP W)
  have hwₜ := image_omega_kp_l t.j.map t.j.inj t.j.full Z (ZF.modelsKP W) hw
  obtain ⟨R,br⟩ := baire_exists_l Iₜ W hwₜ
  obtain ⟨N,dg⟩ := npair_exists_l Iₜ W hwₜ
  obtain ⟨X,sub,read⟩ := query_positive_set W br (t.j.map Q) (t.j.map F) (f.map T)
  have pos y (fy : Fn0_d (t.j.map w) (t.j.map w) y) :=
    projection_at_stage lev gen s t f names hw p words pair.2.2.2.1 fy
  have neg y (fy : Fn0_d (t.j.map w) (t.j.map w) y) :=
    projection_at_stage lev gen s t f names hw p words pair.2.2.2.2.1 fy
  have realUp y (fy : Fn0_d (t.j.map w) (t.j.map w) y) : Fn0_d (e.map w) (e.map w) (t.i.map y) := by
    simpa only [t.square] using (rq_fn_image_l W ZE t.i.map t.i.inj t.i.full _ _ y).mp fy
  have trace y (fy : Fn0_d (t.j.map w) (t.j.map w) y) : t.model.mem y X ↔ E.mem (t.i.map y) A :=
    (read y).trans ((by simpa only [names.1] using pos y fy : _ ↔ _).trans (signs _ (realUp y fy)).1)
  have localSigns y (fy : Fn0_d (t.j.map w) (t.j.map w) y) :
      (Tp_projection_d Iₜ (t.j.map w) (t.j.map w) (t.j.map Q) (t.j.map F) (f.map T) y ↔ t.model.mem y X) ∧
      (Tp_projection_d Iₜ (t.j.map w) (t.j.map w) (t.j.map Q) (t.j.map F) (f.map S₀) y ↔ ¬ t.model.mem y X) := by
    refine ⟨(read y).symm,?_⟩
    simpa only [names.1] using (neg y fy).trans (((signs _ (realUp y fy)).2).trans (not_congr (trace y fy).symm))
  have eqT := maps_on_checked_subsets s t ZE f names.1 pair.2.2.2.1.1
  have eqS := maps_on_checked_subsets s t ZE f names.1 pair.2.2.2.2.1.1
  have pₜ := image_product_l (hEN := W.1) (hPN := KP.exists_pair (ZF.modelsKP W)) t.j.map t.j.inj t.j.full p
  have wordsₜ := image_fseq_l Z W t.j.map t.j.inj t.j.full hw hwₜ words
  have ht := names.1 F ▸ image_tree_l f.map f.inj f.full pair.2.2.2.1
  have hs := names.1 F ▸ image_tree_l f.map f.inj f.full pair.2.2.2.2.1
  refine ⟨f,names,R,X,N,br,sub,dg,trace,?_⟩
  intro n φ positive
  have trees := hc_raw_shared_positive t.zfc ZE t.i dg br (by simpa only [t.square] using ba)
    pₜ wordsₜ ht hs localSigns (B := A) (by simpa only [t.square,eqT,eqS] using signs) positive
  exact ⟨trees,trees.checked_truth t.zfc ZE t.i dg br⟩

#print axioms hom_star_positive_catalog_at_later_stages
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
