import UltimateL_WoodinGHVoteObQuery
import UltimateL_WoodinGHProjectionOperator

/-! Projection through a closed relation preserves definability of
the presentation relative to a parameter. The auxiliary alphabet
and regular cardinal are ordinal parameters. -/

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

variable {I J₀ e p κ : M.Domain}

include Z in
theorem gh_join_ob (ow : Od_d w) (oP : Od_d P) (oQ : Od_d Q) (ot : Od_d H)
    (oj : Ob_d a J₀) (ob : Od_d B) (oe : Od_d e) (od : Od_d D) (og : Od_d G)
    (join : GhJoinTree Z w P Q H J₀ B e D G U) : Ob_d a U := by
  let φ : UnarySchema 9 := ⟨closedₛ ghJoinTree_m
    (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
    (.bound 8) (.bound 9) .newest⟩
  let ρ : Env M 9 := ⟨fun i => [w,P,Q,H,J₀,B,e,D,G].get i,fun _ => w⟩
  apply ob_closed_l Z a φ ρ (Fin.cases (ob_of_od_l Z a ow)
    (Fin.cases (ob_of_od_l Z a oP)
    (Fin.cases (ob_of_od_l Z a oQ)
    (Fin.cases (ob_of_od_l Z a ot)
    (Fin.cases (oj)
    (Fin.cases (ob_of_od_l Z a ob)
    (Fin.cases (ob_of_od_l Z a oe)
    (Fin.cases (ob_of_od_l Z a od)
    (Fin.cases (ob_of_od_l Z a og) (fun i => i.elim0))))))))))
  intro Y
  have law : φ.denote ρ Y ↔ GhJoinTree Z w P Q H J₀ B e D G Y := by
    simp only [φ,schema_eval,ghJoinTree_sat_l Z Z.1]
    rfl
  exact law.trans ⟨fun r => Z.1.eq_of_same_members _ _ fun b => (r b).trans (join b).symm,
    fun eq => eq.symm ▸ join⟩

include Z in
set_option maxHeartbeats 1800000 in
theorem gh_project_output_ob (index : Fseq_space_d J w w I)
    (ow : Od_d w) (oP : Od_d P) (oQ : Od_d Q) (oe : Od_d e) (on' : Od_d N)
    (ob : Od_d B) (od : Od_d D) (ou : Ob_d a U) (ok : Od_d κ) (oi : Od_d I)
    (of' : Ob_d a F) (op : Od_d p) (out : GhProjectOutput Z w P Q e N B D U κ I F p W) :
    Ob_d a W := by
  let φ : UnarySchema 12 := ⟨closedₛ ghProjectOutput_m (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)
    (.bound 12) .newest⟩
  let ρ : Env M 12 := ⟨fun i => [w,P,Q,e,N,B,D,U,κ,I,F,p].get i,fun _ => w⟩
  apply ob_closed_l Z a φ ρ (Fin.cases (ob_of_od_l Z a ow)
    (Fin.cases (ob_of_od_l Z a oP)
    (Fin.cases (ob_of_od_l Z a oQ)
    (Fin.cases (ob_of_od_l Z a oe)
    (Fin.cases (ob_of_od_l Z a on')
    (Fin.cases (ob_of_od_l Z a ob)
    (Fin.cases (ob_of_od_l Z a od)
    (Fin.cases (ou)
    (Fin.cases (ob_of_od_l Z a ok)
    (Fin.cases (ob_of_od_l Z a oi)
    (Fin.cases (of')
    (Fin.cases (ob_of_od_l Z a op) (fun i => i.elim0)))))))))))))
  intro Y
  have law : φ.denote ρ Y ↔ GhProjectOutput Z w P Q e N B D U κ I F p Y := by
    simp only [φ,schema_read,ghProjectOutput_sat_l Z]
    rfl
  exact law.trans ⟨fun h => gh_project_output_unique Z index h out,fun eq => eq.symm ▸ out⟩

include real ad dc in
set_option maxHeartbeats 2200000 in
theorem gh_ob_negative (th : Theta J R θ) (pt : M.mem P θ)
    (index : Fseq_space_d J w w I) (pres : GhPresentation (M := M) w P I F)
    (sup : GhSupported Z w P F) (of' : Ob_d a F) (oj : Ob_d a J₀) :
    ∃ p W, M.mem p θ ∧ GhPresentation (M := M) w p I W ∧ Ob_d a W ∧
      GhNoWitness (M := M) w P J₀ F p W := by
  obtain ⟨_,tab⟩ := pres.1
  have hw := real.1
  obtainₛ Q,pair := ⟪w × P⟫ using J
  obtain ⟨H,space⟩ := ZF.fseq_space_exists_l J Z hw Q
  obtain ⟨B,e,bt,oe,inj⟩ := gh_packed_letters Z pair real th pt
  obtain ⟨ν,_,bv,wv,vt,_⟩ := gh_reflecting_ranks Z real th bt B
  obtain ⟨κ,vk,kt,reg,weak⟩ := gh_cofinal_weak Z real ad th ν vt
  have ok := reg.isCardinal.1
  have wk := ok.transitive ν vk w wv
  have bk := ok.transitive ν vk B bv
  have ord := th.1.mem bt
  have ow := od_ordinal_l Z (hw.isOrdinal K)
  have oi := gh_words_od Z hw ow index
  have oP := od_ordinal_l Z (th.1.mem pt)
  have ob := od_ordinal_l Z ord
  obtainₛ D,prod := ⟪w × B⟫ using J
  obtain ⟨G,words⟩ := ZF.fseq_space_exists_l J Z hw D
  have oQ := (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_product_l Z w (ob_parameter_l Z w) (ob_ordinal_l Z w (th.1.mem pt)) pair)
  have od := (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_product_l Z w (ob_parameter_l Z w) (ob_ordinal_l Z w ord) prod)
  obtain ⟨U,_,join⟩ := gh_plain_join Z (ω := w) (P := P) (Q := Q) (T := H)
    (J₀ := J₀) (B := B) (e := e) (D := D) (G := G)
  have ou := gh_join_ob Z ow oP oQ (gh_words_od Z hw oQ space) oj ob oe od
    (gh_words_od Z hw od words) join
  obtain ⟨_,_,big⟩ := gh_alphabet Z hw wk index tab dc ok pres.2.1
  obtain ⟨p,small,alpha⟩ := gh_small_alphabet Z real th pt wk kt index tab ad big
  obtain ⟨N,on',schedule⟩ := gh_schedule Z hw
  obtain ⟨W,out,law⟩ := gh_projection_table Z wk pair inj schedule index tab alpha hw reg weak
    ord bk space prod words join dc pres.2.1
  exact ⟨p,W,small,out.1,gh_project_output_ob Z index ow oP oQ oe on' ob od ou
    (od_ordinal_l Z ok) oi of' (od_ordinal_l Z (th.1.mem small)) out,law sup⟩

#print axioms gh_join_ob
#print axioms gh_project_output_ob
#print axioms gh_ob_negative
end UltimateL.Intro.RankMarker
