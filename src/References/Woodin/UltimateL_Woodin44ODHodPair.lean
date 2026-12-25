import UltimateL_Woodin44ODPairGeneric

/-! The two-coordinate product is generic in the intended relative
HOD ground. Neither of the coordinate predicates is declared generic
over its own generic extension. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z

include Z
theorem gh_cj_hod_pair_is_generic {p I₀ : M.Domain} (hi : Hb_d p I₀)
    {A B : M.Domain → Prop} (ag : GhCjFilt p I₀ Z A) (bg : GhCjFilt p I₀ Z B)
    (hits : ∀ D, Hb_d p D →
      (∀ i j, M.mem i I₀ → M.mem j I₀ → ∃ k l,
        M.mem k I₀ ∧ M.mem l I₀ ∧ GhCjStronger Z p k i ∧ GhCjStronger Z p l j ∧ Rd_entry_d k l D) →
      ∃ a b, A a ∧ B b ∧ Rd_entry_d a b D) :
    let V := hb_model_l Z p
    let W := ZFC.models_zf_l (hb_model_zfc_l Z p)
    let I : V.Domain := ⟨I₀,hi⟩
    ∀ S C U : V.Domain,
      (∀ i j, Entry_d M i j S.val ↔ M.mem i I₀ ∧ M.mem j I₀ ∧ GhCjStronger Z p i j) →
      Prod_d W I S I S C U → Cond_order_d V C U C →
      Generic_d V C U C (GhCjPairFilter (fun i => A i.val) (fun j => B j.val)) := by
  let V := hb_model_l Z p
  let W := ZFC.models_zf_l (hb_model_zfc_l Z p)
  let I : V.Domain := ⟨I₀,hi⟩
  let J := kp_pair_l (ZF.modelsKP W)
  let e : FullMap V M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun b y =>
    ⟨fun h => ⟨⟨y,ha_trans_l b.property h⟩,h,rfl⟩,fun ⟨_,m,eq⟩ => eq ▸ m⟩⟩
  have abs (s i j : V.Domain) : Entry_d V i j s ↔ Entry_d M i.val j.val s.val :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 i j s
  let lift (i) (ii : M.mem i I₀) : V.Domain := ⟨i,ha_trans_l hi ii⟩
  dsimp only
  intro S C U edge pr o
  have down {i j : V.Domain} (h : Entry_d V i j S) :=
    ((edge _ _).mp ((abs S i j).mp h)).2.2
  have back' {k : M.Domain} {i : V.Domain} (ki : M.mem k I₀) (ii : V.mem i I)
      (h : GhCjStronger Z p k i.val) : Entry_d V (lift k ki) i S :=
    (abs S (lift k ki) i).mpr ((edge _ _).mpr ⟨ki,ii,h⟩)
  have inh (F : M.Domain → Prop) (f : GhCjFilt p I₀ Z F) : ∃ i : V.Domain, F i.val := by
    obtain ⟨k,kf⟩ := f.inhabited
    exact ⟨lift k (f.proper k kf),kf⟩
  have dir (F : M.Domain → Prop) (f : GhCjFilt p I₀ Z F) (a b : V.Domain) (ha : F a.val) (hb : F b.val) :
      ∃ u : V.Domain, F u.val ∧ Entry_d V u a S ∧ Entry_d V u b S := by
    obtain ⟨k,kf,ka,kb⟩ := f.directed _ _ ha hb
    have ki := f.proper k kf
    exact ⟨lift k ki,kf,back' ki (f.proper _ ha) ka,back' ki (f.proper _ hb) kb⟩
  refine gh_cj_pair_generic W pr o (fun i h => h.elim (ag.proper i.val) (bg.proper i.val))
    ⟨inh A ag,inh B bg⟩
    (fun i j h ji ij => ag.up _ _ h ji (down ij))
    (fun i j h ji ij => bg.up _ _ h ji (down ij))
    (dir A ag) (dir B bg) ?_
  intro D dense
  obtain ⟨a,b,af,bh,ab⟩ := hits D.val D.property (by
    intro i j ii ji
    let a := lift i ii
    let b := lift j ji
    obtain ⟨c,cp⟩ := J.total a b
    have cc := (pr.pair c).mpr ⟨a,ii,b,ji,cp⟩
    obtain ⟨d,dc,dD⟩ := dense.2 c cc (fun eq => KP.mem_irrefl_d (ZF.modelsKP W) C (eq ▸ cc))
    obtain ⟨k,ki,l,li,dp⟩ := (pr.pair d).mp dc.1
    obtain ⟨ka,lb⟩ := (pr.pair_order_l W dc.1 cc dp cp).mp dc.2.2
    exact ⟨k.val,l.val,ki,li,down ka,down lb,(abs D k l).mp ⟨d,dp,dD⟩⟩)
  let a' := lift a (ag.proper _ af)
  let b' := lift b (bg.proper _ bh)
  obtain ⟨k,kp,kD⟩ := (abs D a' b').mpr ab
  exact ⟨k,⟨a',b',kp,af,bh⟩,kD⟩

#print axioms gh_cj_hod_pair_is_generic
end UltimateL.Intro.RankMarker

