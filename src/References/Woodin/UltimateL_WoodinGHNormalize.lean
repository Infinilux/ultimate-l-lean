import UltimateL_WoodinGHPlainProjection

/-! From ordinary branchwise homogeneity to an everywhere coherent
table. Neither normalization nor projection uses ordinal parameters
for the input. Both outputs remain below the same Θ. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.WeakCollapse
variable {ω R θ A E J₀ : M.Domain} (real : Baire_d J ω R) (ad : AD_d J) (dc : Dc_d J ω)
    (th : Theta J R θ)

include real ad dc th in
set_option maxHeartbeats 1500000 in
theorem gh_plain_flip {P I F : M.Domain} (pt : M.mem P θ) (index : Fseq_space_d J ω ω I)
    (pres : GhPresentation (M := M) ω P I F) (sub : M.MemberSubset A R)
    (read : ∀ x, Fn0_d ω ω x → (M.mem x A ↔ ¬ GhAccept (M := M) ω P F x)) :
    GhPresented Z ω R θ A ∧ GhRawHom Z ω θ A := by
  obtain ⟨C,tab⟩ := pres.1
  have hw := real.1
  obtain ⟨ν,_,pv,wv,vt,_⟩ := gh_reflecting_ranks Z real th pt P
  obtain ⟨κ,vk,kt,reg,weak⟩ := gh_cofinal_weak Z real ad th ν vt
  have ok := reg.isCardinal.1
  have wk := ok.transitive ν vk ω wv
  have pk := ok.transitive ν vk P pv
  obtainₛ Q,pair := ⟪ω × P⟫ using J
  obtain ⟨H,space⟩ := ZF.fseq_space_exists_l J Z hw Q
  obtain ⟨_,_,big⟩ := gh_alphabet Z hw wk index tab dc ok pres.2.1
  obtain ⟨p,small,alpha⟩ := gh_small_alphabet Z real th pt wk kt index tab ad big
  obtain ⟨W,h,_,flip,D,B,S,prod,bs,tree,_,hom,proj⟩ :=
    gh_local_flip Z hw dc wk reg weak (th.1.mem pt) pk index pair space pres alpha
  obtain ⟨V,wf⟩ := h.1
  have yes x (xf : Fn0_d ω ω x) := (read x xf).trans (flip x xf).symm
  refine ⟨⟨p,small,I,W,index,h,fun x => ⟨fun a =>
    ⟨sub x a,(yes x (fn0_of_function_l K ((real.2 x).mp (sub x a)))).mp a⟩,
    fun ⟨xr,b⟩ => (yes x (fn0_of_function_l K ((real.2 x).mp xr))).mpr b⟩⟩,
    p,D,I,B,S,V,W,small,index,prod,bs,tree,wf,h.2.1,hom,?_⟩
  exact fun x xf => (proj x xf).trans (yes x xf).symm

include real ad dc th in
theorem gh_plain_project (pos : GhRawHom Z ω θ E) (sub : M.MemberSubset A R)
    (read : ∀ x, Fn0_d ω ω x → (M.mem x A ↔
      ∃ y, Fn0_d ω ω y ∧ GhClosedPair (M := M) ω J₀ x y ∧ M.mem y E)) :
    GhPresented Z ω R θ A ∧ GhRawHom Z ω θ A := by
  obtain ⟨p,pt,I,W,index,pres,neg⟩ := gh_raw_negative Z real ad dc th pos J₀
  exact gh_plain_flip Z real ad dc th pt index pres sub fun x xf =>
    (read x xf).trans (Classical.not_not.symm.trans (not_congr (neg x xf).symm))

include real ad dc th in
theorem gh_normalize (sub : M.MemberSubset E R) (pos : GhRawHom Z ω θ E) :
    GhPresented Z ω R θ E := by
  obtain ⟨I,index⟩ := ZF.fseq_space_exists_l J Z real.1 ω
  obtain ⟨B,_,guard⟩ := gh_inverse_guard Z real index (gh_real_id Z real)
  refine (gh_plain_project Z real ad dc th pos sub (J₀ := B) ?_).1
  intro x xf
  refine ⟨fun xe => ⟨x,xf,(guard x x xf xf).mpr rfl,xe⟩,?_⟩
  rintro ⟨y,yf,h,ye⟩
  exact ((guard x y xf yf).mp h : x = y).symm ▸ ye

include real ad dc th in
theorem gh_plain_complement (pos : GhPresented Z ω R θ E)
    (read : ∀ x, M.mem x A ↔ M.mem x R ∧ ¬ M.mem x E) :
    GhPresented Z ω R θ A ∧ GhRawHom Z ω θ A := by
  obtain ⟨P,pt,I,F,index,tab,law⟩ := pos
  refine gh_plain_flip Z real ad dc th pt index tab (fun x a => ((read x).mp a).1) ?_
  intro x xf
  have xr := (real.2 x).mpr (fn0_function_l K xf)
  exact (read x).trans ((and_iff_right xr).trans (not_congr ((law x).trans (and_iff_right xr))))

include real ad dc th in
theorem gh_denormalize (pos : GhPresented Z ω R θ E) :
    GhRawHom Z ω θ E := by
  obtainₛ A,read := ⟪x ∈ R | x ∉ E⟫
  refine (gh_plain_complement Z real ad dc th
    (gh_plain_complement Z real ad dc th pos read).1 (A := E) ?_).2
  obtain ⟨_,_,_,_,_,_,law⟩ := pos
  intro x
  refine ⟨fun xe => ⟨((law x).mp xe).1,fun xa => ((read x).mp xa).2 xe⟩,?_⟩
  exact fun ⟨xr,neg⟩ => Classical.byContradiction fun ne => neg ((read x).mpr ⟨xr,ne⟩)

#print axioms gh_plain_flip
#print axioms gh_plain_project
#print axioms gh_normalize
#print axioms gh_plain_complement
#print axioms gh_denormalize
end UltimateL.Intro.RankMarker
