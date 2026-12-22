import UltimateL_Intro_RealOD

/-!
Woodin 2019, 2.7(1). Locate the obstruction in a single HOD rank.
The ambient real and the internal counterexample below are literally
the same set under the two inclusions. No external well-foundedness
is used. This isolates the descent step of Goldberg–Hathaway §9.
-/
namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal

namespace RankMarker

variable {V : Structure.{0}} (C : V.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
variable {w R A S : V.Domain} (s : Seed (M := V) A R S)
local_alias "Y" => ZFC.models_zf_l (relativeHOD_zfc Z s.transitive)
variable (d : RankCut Y)
local_alias "K" => d.model Y

/-- An omission inside the cut, with the actual external OD witness. -/
def Gap (C' : K.Models ZFC) : Prop :=
  ∃ v r g, Baire_d (pairs C') v r ∧ TopGamma (M := K) v r g ∧
    ∃ x, K.mem x r ∧ V.mem x.val.val.val R ∧
      Od_d (M := relativeModel Z S) x.val.val ∧
      ¬ ODCapture (ZFC.models_zf_l C') r g x

theorem gap_of_failure (real : Baire_d (pairs C) w R) (C' : K.Models ZFC)
    (bad : ¬ K.SatisfiesSentence pointwiseSentence) : Gap C s d C' := by
  obtain ⟨v,r,g,hr,hg⟩ := topGround (ZFC.models_zf_l C')
  have miss := mt (pointwise_iff_od (ZFC.models_zf_l C') hr hg).mpr bad
  obtain ⟨x,hx,no⟩ : ∃ x, K.mem x r ∧ ¬ ODCapture (ZFC.models_zf_l C') r g x := by
    apply Classical.byContradiction
    exact fun h => miss (fun x hx => Classical.byContradiction (fun n => h ⟨x,hx,n⟩))
  let i : K.Domain → V.Domain := fun b => b.val.val.val
  have inner := relativeHOD_inner Z s.transitive
  have inj : Function.Injective i := fun _ _ e => Subtype.ext (inner.inj e)
  have full : ∀ b y, V.mem y (i b) ↔ ∃ t, K.mem t b ∧ i t = y := by
    intro b y
    constructor
    · intro h
      obtain ⟨t,ht,et⟩ := (inner.full b.val y).mp h
      exact ⟨⟨t,v_transitive_l _ d.rank _ b.property _ ht⟩,ht,et⟩
    · rintro ⟨t,ht,rfl⟩
      exact (inner.full b.val _).mpr ⟨t.val,ht,rfl⟩
  exact ⟨v,r,g,hr,hg,x,hx,real_image Z inj full (ZFC.models_zf_l C') hr real hx,
    hod_od_l x.val.property,no⟩

/-- Both models satisfy the Ultimate-L scheme. The outer seed is UB
in the ambient model. It is not assumed to be in the cut. -/
def Obstruction : Prop :=
  ∃ (M : Structure.{0}) (c : M.Models ZFC),
    (∃ f : Nat → M.Domain, Function.Surjective f) ∧ Ultimate (ZFC.models_zf_l c) ∧
    ∃ w R A S, Baire_d (pairs c) w R ∧ M.MemberSubset A R ∧
      UniversalBaire (M := M) w R A ∧ ∃ t : Seed (M := M) A R S,
        let H := ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l c) t.transitive)
        ∃ e : RankCut H, ∃ k : (e.model H).Models ZFC,
          Ultimate (ZFC.models_zf_l k) ∧ Gap c t e k

theorem woodin_iff_no_obstruction : WoodinPointwise ↔ ¬ Obstruction := by
  constructor
  · rintro pw ⟨M,c,_,_,w,R,A,S,_,_,_,t,e,k,u,v,r,g,hr,hg,x,hx,_,_,bad⟩
    exact bad ((capture_iff_od _ hr hx).mp (pw.all_models k u hr hg x hx))
  · intro no
    apply pointwise_iff_derives.mpr
    apply FirstOrderSemantics.complete_l (complete_ext (.inl (.zf .extensionality)))
    intro M cm
    apply Classical.byContradiction
    intro bad
    obtain ⟨V,c,cnt,u,w,R,A,S,hr,sub,ub,t,e,ck,miss⟩ := failure_cut M cm bad
    obtain ⟨k,hk⟩ := models_ultimateZFC.mp ck
    exact no ⟨V,c,cnt,u,w,R,A,S,hr,sub,ub,t,e,k,hk,gap_of_failure c t e hr k miss⟩

#print axioms woodin_iff_no_obstruction
end RankMarker
end UltimateL.Intro
