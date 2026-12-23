import UltimateL_WoodinGHVoteTreeTable
import UltimateL_WoodinGHComputedHits

/-! The local complement construction preserves definability from
an arbitrary parameter. Its prescribed label tree is definable even
if other trees supporting the same presentation are unavailable. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

variable {I p κ : M.Domain}

include Z in
theorem gh_ob_output (hw : M.IsOmega w) (op : M.IsOrdinal P) (ok : M.IsOrdinal κ)
    (small : M.IsOrdinal p) (index : Fseq_space_d J w w I) (pair : M.IsCartesianProduct J Q w P)
    (space : Fseq_space_d J w Q H) (of' : Ob_d a F) (out : GhLocalOutput Z w P I Q H κ F p A) :
    Ob_d a A := by
  have ow := od_ordinal_l Z (hw.isOrdinal K)
  have oi := gh_words_od Z hw ow index
  have oq := (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_product_l Z w (ob_parameter_l Z w) (ob_ordinal_l Z w op) pair)
  have oh := gh_words_od Z hw oq space
  let φ : UnarySchema 8 := ⟨closedₛ ghLocalOutput_m (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest⟩
  let ρ : Env M 8 := ⟨fun i => [w,P,I,Q,H,κ,F,p].get i,fun _ => w⟩
  apply ob_closed_l Z a φ ρ (Fin.cases (ob_of_od_l Z a ow) (Fin.cases (ob_ordinal_l Z a op)
    (Fin.cases (ob_of_od_l Z a oi) (Fin.cases (ob_of_od_l Z a oq)
    (Fin.cases (ob_of_od_l Z a oh) (Fin.cases (ob_ordinal_l Z a ok)
    (Fin.cases of' (Fin.cases (ob_ordinal_l Z a small) (fun i => i.elim0)))))))))
  intro B
  have eq : φ.denote ρ B ↔ GhLocalOutput Z w P I Q H κ F p B := by
    simp only [φ,schema_read,ghLocalOutput_sat_l Z]
    rfl
  exact eq.trans ⟨fun h => gh_flip_unique Z h out,fun e => e.symm ▸ out⟩

include Z in
theorem gh_ob_label (hw : M.IsOmega w) (op : M.IsOrdinal P) (ok : M.IsOrdinal κ)
    (small : M.IsOrdinal p) (pair : M.IsCartesianProduct J Q w P)
    (space : Fseq_space_d J w Q H) (prod : M.IsCartesianProduct J D w p)
    (words : Fseq_space_d J w D B) (of' : Ob_d a F)
    (tree : GhLabelTree (M := M) w P κ Q H F p D B S) : Ob_d a S := by
  have ow := od_ordinal_l Z (hw.isOrdinal K)
  have oq := (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_product_l Z w (ob_parameter_l Z w) (ob_ordinal_l Z w op) pair)
  have od := (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_product_l Z w (ob_parameter_l Z w) (ob_ordinal_l Z w small) prod)
  let φ : UnarySchema 9 := ⟨closedₛ ghLabelTree_m (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) .newest⟩
  let ρ : Env M 9 := ⟨fun i => [w,P,κ,Q,H,F,p,D,B].get i,fun _ => w⟩
  apply ob_closed_l Z a φ ρ (Fin.cases (ob_of_od_l Z a ow) (Fin.cases (ob_ordinal_l Z a op)
    (Fin.cases (ob_ordinal_l Z a ok) (Fin.cases (ob_of_od_l Z a oq)
    (Fin.cases (ob_of_od_l Z a (gh_words_od Z hw oq space)) (Fin.cases of'
    (Fin.cases (ob_ordinal_l Z a small) (Fin.cases (ob_of_od_l Z a od)
    (Fin.cases (ob_of_od_l Z a (gh_words_od Z hw od words)) (fun i => i.elim0))))))))))
  intro T
  have eq : φ.denote ρ T ↔ GhLabelTree w P κ Q H F p D B T := by
    simp only [φ,schema_read,ghLabelTree_sat_l Z]
    rfl
  exact eq.trans ⟨fun h => Z.1.eq_of_same_members T S (fun q => (h q).trans (tree q).symm),
    fun e => e.symm ▸ tree⟩

include real ad dc in
set_option maxHeartbeats 1600000 in
theorem gh_ob_flip (th : Theta J R θ) (pt : M.mem P θ)
    (index : Fseq_space_d J w w I) (pres : GhPresentation (M := M) w P I F) (of' : Ob_d a F) :
    ∃ p A D B S, M.mem p θ ∧ GhPresentation (M := M) w p I A ∧ Ob_d a A ∧
      M.IsCartesianProduct J D w p ∧ Fseq_space_d J w D B ∧ Tree_d B S ∧ Ob_d a S ∧ GhSupported Z w p A ∧
      ∀ x, Fn0_d w w x →
        (GhAccept (M := M) w p A x ↔ ¬ GhAccept (M := M) w P F x) ∧
        (Tp_projection_d J w w D B S x ↔ GhAccept (M := M) w p A x) := by
  obtain ⟨C,tab⟩ := pres.1
  have hw := real.1
  obtain ⟨ν,_,pv,wv,vt,_⟩ := gh_reflecting_ranks Z real th pt P
  obtain ⟨κ,vk,kt,reg,weak⟩ := gh_cofinal_weak Z real ad th ν vt
  have ok := reg.isCardinal.1
  have wk := ok.transitive ν vk w wv
  have pk := ok.transitive ν vk P pv
  obtainₛ Q,pair := ⟪w × P⟫ using J
  obtain ⟨H,space⟩ := ZF.fseq_space_exists_l J Z hw Q
  obtain ⟨_,_,big⟩ := gh_alphabet Z hw wk index tab dc ok pres.2.1
  obtain ⟨p,small,alpha⟩ := gh_small_alphabet Z real th pt wk kt index tab ad big
  obtain ⟨A,out⟩ := gh_local_flip Z hw dc wk reg weak (th.1.mem pt) pk index pair space pres alpha
  have oa := gh_ob_output Z hw (th.1.mem pt) ok (th.1.mem small) index pair space of' out
  have sup := gh_supported_flip Z hw ok pres space out
  obtain ⟨pr,_,flip,D,B,S,prod,bs,tree,label,_,proj⟩ := out
  exact ⟨p,A,D,B,S,small,pr,oa,prod,bs,tree,
    gh_ob_label Z hw (th.1.mem pt) ok (th.1.mem small) pair space prod bs of' label,sup,
    fun x xf => ⟨flip x xf,proj x xf⟩⟩

include real ad dc in
theorem gh_ob_tree_of_presentation (th : Theta J R θ) (pt : M.mem P θ)
    (index : Fseq_space_d J w w I) (pres : GhPresentation (M := M) w P I F) (of' : Ob_d a F) :
    ∃ p D B S, M.mem p θ ∧ M.IsCartesianProduct J D w p ∧
      Fseq_space_d J w D B ∧ Tree_d B S ∧ Ob_d a S ∧
      ∀ x, Fn0_d w w x → (Tp_projection_d J w w D B S x ↔ GhAccept (M := M) w P F x) := by
  obtain ⟨_,_,_,_,_,small,pr,oa,_,_,_,_,_,neg⟩ := gh_ob_flip Z real ad dc th pt index pres of'
  obtain ⟨p,_,D,B,S,lt,_,_,prod,bs,tree,os,_,pos⟩ := gh_ob_flip Z real ad dc th small index pr oa
  exact ⟨p,D,B,S,lt,prod,bs,tree,os,fun x xf => (pos x xf).2.trans
    ((pos x xf).1.trans ((not_congr (neg x xf).1).trans Classical.not_not))⟩

#print axioms gh_ob_flip
#print axioms gh_ob_tree_of_presentation
#print axioms gh_ob_output
#print axioms gh_ob_label
end UltimateL.Intro.RankMarker
