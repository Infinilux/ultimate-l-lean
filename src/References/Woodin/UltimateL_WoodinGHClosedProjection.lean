import UltimateL_WoodinGHBatchDrop

/-! Strong homogeneous representations below Θ are closed under
projection along OD closed relations. The intermediate table tests
nonexistence of a witness. All families are internal sets. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {ω R θ E J₀ A : M.Domain}
  (real : Baire_d J ω R) (ad : AD_d J) (dc : Dc_d J ω)
  (th : Theta J R θ) (pos : GhPositiveBelow Z ω θ E) (oj : Od_d J₀)

include real ad dc th pos oj in
set_option maxHeartbeats 1600000 in
theorem gh_no_witness_tower :
    GhBare Z ω θ (fun x => ¬ ∃ y, Fn0_d ω ω y ∧ GhGuard (M := M) ω J₀ x y ∧ M.mem y E) := by
  obtain ⟨P,Q,I,H,T,C,F,pt,index,pair,space,tree,ot,of',tab,rows,hom,test⟩ := pos
  have hw := real.1
  obtain ⟨B,e,bt,oe,inj⟩ := gh_packed_letters Z pair real th pt
  obtain ⟨ν,_,bv,wv,vt,_⟩ := gh_reflecting_ranks Z real th bt B
  obtain ⟨κ,vk,kt,reg,weak⟩ := gh_cofinal_weak Z real ad th ν vt
  have ok := reg.isCardinal.1
  have wk := ok.transitive ν vk ω wv
  have bk := ok.transitive ν vk B bv
  have ord := th.1.mem bt
  have ow := od_ordinal_l Z (hw.isOrdinal K)
  have oi := gh_words_od Z hw ow index
  have oP := od_ordinal_l Z (th.1.mem pt)
  have ob := od_ordinal_l Z ord
  obtainₛ D,prod := ⟪ω × B⟫ using J
  obtain ⟨G,words⟩ := ZF.fseq_space_exists_l J Z hw D
  have oQ := (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_product_l Z ω (ob_parameter_l Z ω) (ob_ordinal_l Z ω (th.1.mem pt)) pair)
  have od := (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_product_l Z ω (ob_parameter_l Z ω) (ob_ordinal_l Z ω ord) prod)
  obtain ⟨U,ut,ou,join⟩ := gh_join_tree Z hw oP oQ ot oj ob oe od (gh_words_od Z hw od words)
  obtain ⟨_,_,big⟩ := gh_alphabet Z hw wk index tab dc ok rows
  obtain ⟨p,small,alpha⟩ := gh_small_alphabet Z real th pt wk kt index tab ad big
  have op := th.1.mem small
  obtain ⟨N,on',schedule⟩ := gh_schedule Z hw
  obtain ⟨_,L,lf,ol,src⟩ := gh_sources Z hw ok index oi ob od ou
  obtain ⟨_,E₀,ef,oE,maps⟩ := gh_batch_maps Z wk pair inj schedule index tab alpha hw reg ord
    oi oP oQ oe on' od ou of' op
  have assign := gh_batch_assignments Z wk pair inj schedule index tab alpha hw reg weak ord bk
    src maps lf ef
  obtain ⟨V,W,wf,graph,read⟩ := gh_club_table Z hw wk reg assign
  have oW := gh_club_table_od Z hw ok op oi ol oE graph
  refine ⟨p,I,V,W,small,index,oW,wf,?_,?_⟩
  · intro s n U _ sf su
    obtain ⟨X,xs,u,c⟩ := gh_club_row_measure Z hw wk reg assign sf ((read s U).mp su).2
    exact ⟨X,xs,u,gh_row_cc wk u c⟩
  intro x xf M₀ r
  refine ⟨gh_batch_coherent Z wk pair inj schedule index tab alpha hw reg src maps assign xf read r,?_,?_⟩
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

include real ad dc th pos oj in
theorem gh_closed_projection
    (read : ∀ x, Fn0_d ω ω x → (M.mem x A ↔
      ∃ y, Fn0_d ω ω y ∧ GhGuard (M := M) ω J₀ x y ∧ M.mem y E)) :
    GhPositiveBelow Z ω θ A := by
  apply gh_flip Z real ad dc th (gh_no_witness_tower Z real ad dc th pos oj)
  exact fun x xf => (read x xf).trans Classical.not_not.symm

#print axioms gh_no_witness_tower
#print axioms gh_closed_projection
end UltimateL.Intro.RankMarker
