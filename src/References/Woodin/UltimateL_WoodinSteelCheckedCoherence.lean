import UltimateL_WoodinSteelCheckedPush

/-! Finite prefix projection coherence for the literal checked measures.
The test quantifies over the larger powerset. No new-subsets ultrafilter
property is required, and the prefix coordinate is proved surjective. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
private theorem bounded_project {n m P X Y U V t : M.Domain}
    (xx : Rq_words_d n P X) (yy : Rq_words_d m P Y)
    (bound : ∀ D, M.mem D U → M.MemberSubset D X)
    (law : ∀ a b, Rd_entry_d a b t ↔ M.mem a Y ∧ M.mem b X ∧ M.MemberSubset b a) :
    Rq_project_at_d P n m U V ↔ Ed_push_d Y X V t U := by
  have pre {D E : M.Domain} (sub : M.MemberSubset D X) :
      (∀ a, M.mem a E ↔ M.mem a Y ∧ ∃ b, M.mem b D ∧ M.MemberSubset b a) ↔ FilterZF.Pull_d Y t D E := by
    have step (a : M.Domain) : (M.mem a Y ∧ ∃ b, M.mem b D ∧ M.MemberSubset b a) ↔
        M.mem a Y ∧ ∃ b, M.mem b D ∧ Rd_entry_d a b t := and_congr_right fun ay =>
      exists_congr fun b => and_congr_right fun bd => ⟨fun ba => (law a b).mpr ⟨ay,sub b bd,ba⟩,
        fun ab => ((law a b).mp ab).2.2⟩
    exact ⟨fun h a => (h a).trans (step a),fun h a => (h a).trans (step a).symm⟩
  constructor
  · rintro ⟨X',Y',oldX,oldY,h⟩ D
    obtain rfl := Z.1.eq_of_same_members X' X (fun x => (oldX x).trans (xx x).symm)
    obtain rfl := Z.1.eq_of_same_members Y' Y (fun y => (oldY y).trans (yy y).symm)
    constructor
    · intro du
      obtain ⟨E,hE,test⟩ := h D (bound D du)
      exact ⟨bound D du,E,test.mp du,(pre (bound D du)).mp hE⟩
    · rintro ⟨sub,E,ev,hE⟩
      obtain ⟨E',hE',test⟩ := h D sub
      have eq := Z.1.eq_of_same_members E E' fun y => (hE y).trans (((pre sub).mp hE') y).symm
      exact test.mpr (eq ▸ ev)
  · intro h
    refine ⟨X,Y,xx,yy,?_⟩
    intro D sub
    obtain ⟨E,pull⟩ := ed_pull_l Z Y t D
    exact ⟨E,(pre sub).mpr pull,h.member_l Z.1 sub pull⟩

variable {N : Structure.{v}} (W : N.Models ZF) (e : M.Domain → N.Domain)
    (inj : Function.Injective e) (full : ∀ a x, N.mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x)

include Z W inj full in
theorem steel_checked_prefix_coherence {w P n m U V : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w) (mw : M.mem m w) (nm : M.MemberSubset n m)
    (inh : ∃ a, M.mem a P) (bound : ∀ A, M.mem A U → ∀ z, M.mem z A → Fn0_d n P z) :
    Rq_project_at_d P n m U V ↔ Rq_project_at_d (e P) (e n) (e m) (e U) (e V) := by
  obtain ⟨X,sx⟩ := ZF.exists_functionSpace Z I n P
  obtain ⟨Y,sy⟩ := ZF.exists_functionSpace Z I m P
  have xx := (rq_words_l Z).mpr sx
  have yy := (rq_words_l Z).mpr sy
  obtain ⟨t,ft,law⟩ := rq_prefix_map_l Z nm sx sy
  have into (A : M.Domain) (au : M.mem A U) : M.MemberSubset A X :=
    fun z za => (xx z).mpr (bound A au z za)
  have onto : ∀ x, M.mem x X → ∃ y, M.mem y Y ∧ Rd_entry_d y x t := by
    intro x xX
    obtain ⟨v,vP⟩ := inh
    have fx := (sx x).mp xX
    obtain ⟨f,ff,cut,_⟩ := ds_extend_l I Z hw nw fx vP
    obtain ⟨y,cy⟩ := ZF.exists_restriction Z I f m
    have fy := cy.isSetFunctionFromTo ff ((hw.isOrdinal (ZF.modelsKP Z)).transitive.memberSubset mw)
    have yY := (sy y).mpr fy
    exact ⟨y,yY,(law y x).mpr ⟨yY,xX,ds_prefix_mono_l I fx fy.1 cut cy nm⟩⟩
  have ow := image_omega_kp_l e inj full Z (ZF.modelsKP W) hw
  have xN := rq_words_image_l Z W e inj full hw ow nw xx
  have yN := rq_words_image_l Z W e inj full hw ow mw yy
  have into' (A : N.Domain) (au : N.mem A (e U)) : N.MemberSubset A (e X) := by
    obtain ⟨a,ha,rfl⟩ := (full U A).mp au
    exact (image_subset_iff_l e inj full).mpr (into a ha)
  exact (bounded_project Z xx yy into law).trans
    ((steel_checked_surjective_push Z W e inj full ft onto).trans
      (bounded_project W xN yN into' (rq_prefix_law_image_l Z W e inj full ft law)).symm)

#print axioms steel_checked_prefix_coherence
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
