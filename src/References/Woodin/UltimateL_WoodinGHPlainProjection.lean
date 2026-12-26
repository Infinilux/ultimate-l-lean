import UltimateL_WoodinGHSelectionDerivation
import UltimateL_WoodinGHProjectionTable

/-! Normalizing a projected homogeneous tree without any definability
assumption on the tree, the measures or the closed relation. Coherence
on branches of the original tree suffices. -/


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

set_option maxHeartbeats 1500000 in
set_predicate GhRawHom / ghRawHom_m (w θ E) in M using Z, J, Z.1 :=
  ⟪∃ P Q I G T C F, P ∈ θ ∧ fseq_space_sat_l(w,w,I) ∧
    Formula.satisfies_isCartesianProduct_iff(Q,w,P) ∧ fseq_space_sat_l(w,Q,G) ∧
    Tree_d(G,T) ∧ Fn0_d(I,C,F) ∧ GhRowLaw(w,P,F) ∧
    GhHomLaw(w,P,Q,G,T,F) ∧ ∀ x, Fn0_d(w,w,x) → (tp_projection_sat_l(w,w,Q,G,T,x) ↔ x ∈ E)⟫

include real ad dc th in
set_option maxHeartbeats 1900000 in
theorem gh_raw_negative (pos : GhRawHom Z ω θ E) (J₀ : M.Domain) :
    ∃ p, M.mem p θ ∧ ∃ I W, Fseq_space_d J ω ω I ∧ GhPresentation (M := M) ω p I W ∧
      ∀ x, Fn0_d ω ω x → (GhAccept (M := M) ω p W x ↔
        ¬ ∃ y, Fn0_d ω ω y ∧ GhClosedPair (M := M) ω J₀ x y ∧ M.mem y E) := by
  obtain ⟨P,Q,I,H,T,C,F,pt,index,pair,space,tree,tab,rows,hom,test⟩ := pos
  have hw := real.1
  obtain ⟨B,e,bt,oe,inj⟩ := gh_packed_letters Z pair real th pt
  obtain ⟨ν,_,bv,wv,vt,_⟩ := gh_reflecting_ranks Z real th bt B
  obtain ⟨κ,vk,kt,reg,weak⟩ := gh_cofinal_weak Z real ad th ν vt
  have ok := reg.isCardinal.1
  have wk := ok.transitive ν vk ω wv
  have bk := ok.transitive ν vk B bv
  have ord := th.1.mem bt
  obtainₛ D,prod := ⟪ω × B⟫ using J
  obtain ⟨G,words⟩ := ZF.fseq_space_exists_l J Z hw D
  obtain ⟨U,ut,join⟩ := gh_plain_join Z (ω := ω) (P := P) (Q := Q) (T := T)
    (J₀ := J₀) (B := B) (e := e) (D := D) (G := G)
  obtain ⟨_,_,big⟩ := gh_alphabet Z hw wk index tab dc ok rows
  obtain ⟨p,small,alpha⟩ := gh_small_alphabet Z real th pt wk kt index tab ad big
  obtain ⟨N,_,schedule⟩ := gh_schedule Z hw
  obtain ⟨_,L,lf,src⟩ := gh_plain_sources Z index hw (P := B) (Q := D) (T := U) (κ := κ)
  obtain ⟨_,E₀,ef,maps⟩ := gh_plain_batch_maps Z wk pair inj schedule index tab alpha hw
    (D := D) (U := U)
  have assign := gh_batch_assignments Z wk pair inj schedule index tab alpha hw reg weak ord bk
    src maps lf ef
  obtain ⟨V,W,wf,_,read⟩ := gh_club_table Z hw wk reg assign
  refine ⟨p,small,I,W,index,⟨⟨V,wf⟩,?_,fun x xf _ r =>
    gh_batch_coherent Z wk pair inj schedule index tab alpha hw reg src maps assign xf read r⟩,?_⟩
  · intro s n U _ sf su
    obtain ⟨X,xs,u,c⟩ := gh_club_row_measure Z hw wk reg assign sf ((read s U).mp su).2
    exact ⟨X,xs,u,gh_row_cc wk u c⟩
  intro x xf
  obtain ⟨M₀,_,r⟩ := gh_normalized_prefix_tower Z hw index wf xf
  refine (gh_accept_iff r).trans ⟨?_,?_⟩
  · rintro joint ⟨y,yf,guard,ye⟩
    obtain ⟨z,zf,ap⟩ := gh_approx_thread Z hw reg maps assign dc read r wf xf joint
    exact gh_batch_obstruction Z inj schedule index tab hw ok space tree prod words join yf guard
      zf ap dc rows hom ((test y yf).mpr ye)
  · intro neg
    refine gh_batch_joint Z wk pair inj schedule index tab alpha hw reg weak ord bk src maps
      assign xf read r prod words ut ?_
    intro hit
    obtain ⟨y,yf,guard,yp⟩ := gh_join_projects Z hw pair space inj prod words join xf hit
    exact neg ⟨y,yf,guard,(test y yf).mp yp⟩


#print axioms gh_raw_negative
end UltimateL.Intro.RankMarker
