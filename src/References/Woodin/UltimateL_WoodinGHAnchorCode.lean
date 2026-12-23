import UltimateL_WoodinGHAnchorSpec
/-! The actual code of the common real-name backbone is homogeneously
presented. All four tag combinations use the very same numeral lookup. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g C E o : M.Domain} (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g)

def ghAnchorTag (f g : M.Domain) : Bool → M.Domain
  | false => f
  | true => g

def ghAnchorVal (t : M.Domain → M.Domain) : Bool → M.Domain → M.Domain
  | false => id
  | true => t

def GhTaggedAtom (w R f g : M.Domain) (t : M.Domain → M.Domain) (a b : M.Domain) : Prop :=
  ∃ i j : Bool, ∃ p, M.mem p R ∧ ∃ q, M.mem q R ∧
    GhCodePair w f g p (ghAnchorTag (M := M) f g i) a ∧
    GhCodePair w f g q (ghAnchorTag (M := M) f g j) b ∧
    M.mem (ghAnchorVal (M := M) t i p) (ghAnchorVal (M := M) t j q)

include real ad dc th in
private theorem pc_bool {h : Bool → M.Domain → Prop}
    (pc : ∀ i, GhPointclass Z w R θ (h i)) :
    GhPointclass Z w R θ (fun x => ∃ i, h i x) := by
  apply gh_pc_congr Z (gh_pc_or Z real ad dc th (pc false) (pc true))
  intro x _
  constructor
  · rintro (u|v)
    · exact ⟨false,u⟩
    · exact ⟨true,v⟩
  · rintro ⟨i,hi⟩
    cases i with
    | false => exact Or.inl hi
    | true => exact Or.inr hi

include real ad dc th idx in
theorem gh_anchor_code_presented {t : M.Domain → M.Domain}
    (range : GhDigitRange (M := M) w C) (lab : GhLabels (M := M) w C t) :
    ∃ B, GhPresented Z w R θ B ∧ M.MemberSubset B R ∧
      (∀ c, M.mem c B → ∃ a, M.mem a R ∧ ∃ b, M.mem b R ∧ GhCodePair w f g a b c) ∧ ∀ a b c, M.mem a R → M.mem b R →
      GhCodePair w f g a b c → (M.mem c B ↔ GhTaggedAtom (M := M) w R f g t a b) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  have name {h} (nh : GhRealName (M := M) w h) (i) :
      GhName (M := M) w C ((ghAnchorVal (M := M) t i) ∘ h) := by
    cases i with
    | false => exact gh_name_real range nh
    | true => exact gh_name_comp Z real lab.1 nh
  have tag (i) : M.mem (ghAnchorTag (M := M) f g i) R := by
    cases i with
    | false => exact (real.2 f).mpr (fn0_function_l K idx.fst)
    | true => exact (real.2 g).mpr (fn0_function_l K idx.snd)
  have binary : GhBinaryTest Z w R θ (GhTaggedAtom (M := M) w R f g t) := by
    intro α β na nb
    apply pc_bool Z real ad dc th
    intro i
    apply pc_bool Z real ad dc th
    intro j
    refine gh_pc_tagged_relation Z real ad dc th co top (Q := fun a b => M.mem (ghAnchorVal (M := M) t i a) (ghAnchorVal (M := M) t j b)) ?_ f g (tag i) (tag j) na nb
    intro u v nu nv
    exact gh_pc_named_membership Z real ad dc th top lab (name nu i) (name nv j)
  obtain ⟨B,pres,read⟩ := gh_pc_paired_image Z real ad dc th co top binary f g
  have sub : M.MemberSubset B R := by
    obtain ⟨_,_,_,_,_,_,law⟩ := pres
    exact fun x hx => ((law x).mp hx).1
  refine ⟨B,pres,sub,?_,?_⟩
  · intro c hc
    obtain ⟨a,ar,b,br,p,_⟩ := (read c (fn0_of_function_l K ((real.2 c).mp (sub c hc)))).mp hc
    exact ⟨a,ar,b,br,p⟩
  intro a b c ar br p
  refine (read c p.1).trans ⟨?_,fun atom => ⟨a,ar,b,br,p,atom⟩⟩
  rintro ⟨u,ur,v,vr,q,h⟩
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (fn0_of_function_l K ((real.2 a).mp ar))
    (fn0_of_function_l K ((real.2 b).mp br)) (fn0_of_function_l K ((real.2 _).mp ur))
    (fn0_of_function_l K ((real.2 _).mp vr)) p q
  exact h

#print axioms gh_anchor_code_presented
end UltimateL.Intro.RankMarker
