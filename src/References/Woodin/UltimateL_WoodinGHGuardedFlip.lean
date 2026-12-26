import UltimateL_WoodinGHNormalize
import UltimateL_WoodinGHPrincipalRows

/-! Replace an arbitrary table by a homogeneous test on all coherent
inputs, without testing coherence by a quantifier over subsets of the
alphabet in the real language. -/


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
theorem gh_guarded_flip {P I C F : M.Domain} (pt : M.mem P θ)
    (index : Fseq_space_d J ω ω I) (tab : Fn0_d I C F) (rows : GhRowLaw (M := M) ω P F) :
    ∃ Y, GhRawHom Z ω θ Y ∧ ∀ y, Fn0_d ω ω y →
      (∀ N, GhAt (M := M) ω y F N → GhCoherentLaw (M := M) P N) →
        (M.mem y Y ↔ GhAccept (M := M) ω P F y) := by
  have hw := real.1
  obtain ⟨ν,_,pv,wv,vt,_⟩ := gh_reflecting_ranks Z real th pt P
  obtain ⟨κ,vk,kt,reg,weak⟩ := gh_cofinal_weak Z real ad th ν vt
  have ok := reg.isCardinal.1
  have wk := ok.transitive ν vk ω wv
  have pk := ok.transitive ν vk P pv
  obtainₛ Q,pair := ⟪ω × P⟫ using J
  obtain ⟨H,space⟩ := ZF.fseq_space_exists_l J Z hw Q
  obtain ⟨_,_,big⟩ := gh_alphabet Z hw wk index tab dc ok rows
  obtain ⟨p,small,alpha⟩ := gh_small_alphabet Z real th pt wk kt index tab ad big
  obtain ⟨W,h,flip,_⟩ :=
    gh_partial_flip Z hw dc wk reg weak (th.1.mem pt) pk index pair space tab rows alpha
  obtainₛ Y,read := ⟪y ∈ R | ¬ GhAccept(ω,p,W,y)⟫
  have test y (yf : Fn0_d ω ω y) := (read y).trans
    (and_iff_right ((real.2 y).mpr (fn0_function_l K yf)))
  exact ⟨Y,(gh_plain_flip Z real ad dc th small index h (fun y m => ((read y).mp m).1) test).2,
    fun y yf k => (test y yf).trans ((not_congr (flip y yf k)).trans Classical.not_not)⟩

include real ad dc th in
theorem gh_presented_empty (empty : ∀ a, ¬ M.mem a A) : GhPresented Z ω R θ A := by
  have hw := real.1
  obtain ⟨d,_,dw⟩ := hw.1.1
  obtain ⟨l,lt⟩ := th.2.1.1
  obtain ⟨ν,_,_,wv,vt,_⟩ := gh_reflecting_ranks Z real th lt ω
  obtain ⟨b,bf,_⟩ := ZF.exists_constantFunction Z J (source := ω) dw
  obtain ⟨I,idx⟩ := ZF.fseq_space_exists_l J Z hw ω
  obtainₛ Q,pair := ⟪ω × ω⟫ using J
  obtain ⟨H,space⟩ := ZF.fseq_space_exists_l J Z hw Q
  obtain ⟨C,F,tab,_,read⟩ := gh_principal_actual_table Z hw (fn0_of_function_l K bf) idx
  have no x (proj : Tp_projection_d J ω ω Q H A x) : False := by
    obtain ⟨q,qf,h,_⟩ := proj
    obtain ⟨r,ra,_⟩ := (tree_branch_l J Z hw space qf).mp h d dw
    exact empty r ra
  refine gh_normalize Z real ad dc th (fun x a => (empty x a).elim) ⟨ω,Q,I,H,A,C,F,
    th.1.transitive ν vt ω wv,idx,pair,space,⟨fun _ a => (empty _ a).elim,
      fun _ a _ _ _ => (empty _ a).elim⟩,tab,?_,fun x _ p => (no x p).elim,
      fun x _ => ⟨fun p => (no x p).elim,fun a => (empty x a).elim⟩⟩
  intro s n U _ sf su
  obtain ⟨_,m,_,X,r,sm,xs,rf,_,u⟩ := (read s U).mp su
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K sm).2.1
  obtain ⟨ultra,cc⟩ := gh_principal_complete Z ((xs r).mpr rf) u
  exact ⟨X,xs,ultra,gh_row_cc wv ultra (cc ν)⟩

#print axioms gh_guarded_flip
#print axioms gh_presented_empty
end UltimateL.Intro.RankMarker
