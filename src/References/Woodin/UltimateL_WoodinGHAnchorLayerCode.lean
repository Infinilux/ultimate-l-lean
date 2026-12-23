import UltimateL_WoodinGHAnchorExact
/-! Restrict the presented common code to an arbitrary internal collection
Y that contains the reals. Y need not be ordinal definable. On the only
nontrivial tag, membership in Y is a discrete test. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g C E Y : M.Domain} (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g)

def GhAnchorInside (w R f g : M.Domain) (t : M.Domain → M.Domain) (Y a : M.Domain) : Prop :=
  ∃ i : Bool, ∃ u, M.mem u R ∧ GhCodePair w f g u (ghAnchorTag (M := M) f g i) a ∧
      M.mem (ghAnchorVal (M := M) t i u) Y

include real ad dc th idx in
theorem gh_anchor_inside_pc {t α : M.Domain → M.Domain} (lab : GhLabels (M := M) w C t)
    (all : M.MemberSubset R Y) (na : GhRealName (M := M) w α) :
    GhPointclass Z w R θ (fun x => GhAnchorInside (M := M) w R f g t Y (α x)) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  have any {g' : M.Domain → M.Domain} (nm : GhRealName (M := M) w g') (i : Bool) :
      GhPointclass Z w R θ (fun x => M.mem (ghAnchorVal (M := M) t i (g' x)) Y) := by
    cases i with
    | false =>
      exact gh_pc_congr Z top (fun x xf => ⟨fun _ => all _ ((real.2 _).mpr
        (fn0_function_l K (nm.2.2 x xf))),fun _ => trivial⟩)
    | true =>
      obtain ⟨G,_,rad⟩ := (gh_name_comp Z real lab.1 nm).1
      obtainₛ A,test := ⟪x ∈ R | ∃ v ∈ Y, rd_entry0_sat_l(x,v,G)⟫
      refine gh_pc_closed Z real ad dc th top (A := A) ?_ ?_
      · intro x xf
        refine (test x).trans ⟨?_,fun hit => ⟨(real.2 _).mpr (fn0_function_l K xf),
          t (g' x),hit,(rad x xf _).mpr rfl⟩⟩
        rintro ⟨_,a,ay,read⟩
        change M.mem ((t ∘ g') x) Y
        exact (rad x xf a).mp read ▸ ay
      · intro x xf lim
        obtain ⟨m,mw,fix⟩ := lab.2.1 (g' x) (nm.2.2 x xf)
        obtain ⟨n,nw,cont⟩ := gh_name_continuous Z real nm xf m mw
        obtain ⟨y,yf,near,hit⟩ := lim n nw
        change M.mem (t (g' x)) Y
        exact (fix _ (nm.2.2 y yf) (cont y yf near)).symm ▸ hit
  have tag (i : Bool) : M.mem (ghAnchorTag (M := M) f g i) R := by
    cases i with
    | false => exact (real.2 f).mpr (fn0_function_l K idx.fst)
    | true => exact (real.2 g).mpr (fn0_function_l K idx.snd)
  let step (i : Bool) x := ∃ u, M.mem u R ∧ GhCodePair w f g u (ghAnchorTag (M := M) f g i) (α x) ∧
      M.mem (ghAnchorVal (M := M) t i u) Y
  have pass (i : Bool) : GhPointclass Z w R θ (step i) := by
    refine gh_pc_ex Z real ad dc th co (body := fun x u => GhCodePair w f g u (ghAnchorTag (M := M) f g i) (α x) ∧
      M.mem (ghAnchorVal (M := M) t i u) Y) ?_
    exact gh_pc_and Z real ad dc th
      (gh_pc_name_tag Z real ad dc th co top co.2.1 (gh_real_comp Z real na co.1) f g _ (tag i)) (any co.2.1 i)
  apply gh_pc_congr Z (gh_pc_or Z real ad dc th (pass false) (pass true))
  intro x _
  constructor
  · rintro (h|h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rintro ⟨i,h⟩
    cases i with
    | false => exact Or.inl h
    | true => exact Or.inr h

include real ad dc th idx in
theorem gh_restrict_presented_anchor {t : M.Domain → M.Domain} {B : M.Domain}
    (lab : GhLabels (M := M) w C t) (all : M.MemberSubset R Y) (pr : GhPresented Z w R θ B) :
    ∃ A, GhPresented Z w R θ A ∧ M.MemberSubset A B ∧ (∀ c, M.mem c A → ∃ a, M.mem a R ∧
      ∃ b, M.mem b R ∧ GhCodePair w f g a b c) ∧ ∀ a b c, M.mem a R → M.mem b R →
      GhCodePair w f g a b c →
      (M.mem c A ↔ M.mem c B ∧ GhAnchorInside (M := M) w R f g t Y b) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  have pred : GhBinaryTest Z w R θ (fun _ b => GhAnchorInside (M := M) w R f g t Y b) := by
    intro _ _ _ nb
    exact gh_anchor_inside_pc Z real ad dc th idx lab all nb
  obtain ⟨A,hp,law⟩ := gh_pc_and Z real ad dc th (h := fun c => M.mem c B)
    ⟨B,pr,fun _ _ => Iff.rfl⟩ (gh_pc_paired_image Z real ad dc th co top (Q := fun _ b => GhAnchorInside (M := M) w R f g t Y b) pred f g)
  have sub : M.MemberSubset A R := by
    obtain ⟨_,_,_,_,_,_,read⟩ := hp
    exact fun c ca => ((read c).mp ca).1
  have rf x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  refine ⟨A,hp,fun c ca => ((law c (rf c (sub c ca))).mp ca).1,?_,?_⟩
  · intro c ca
    obtain ⟨_,a,ar,b,br,p,_⟩ := (law c (rf c (sub c ca))).mp ca
    exact ⟨a,ar,b,br,p⟩
  · intro a b c ar br p
    refine (law c p.1).trans (and_congr_right fun _ => ⟨?_,fun ab => ⟨a,ar,b,br,p,ab⟩⟩)
    rintro ⟨m,mr,n,nr,code,yes⟩
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf a ar) (rf b br) (rf m mr) (rf n nr) p code
    exact yes

#print axioms gh_anchor_inside_pc
#print axioms gh_restrict_presented_anchor
end UltimateL.Intro.RankMarker
