import UltimateL_WoodinGHPlayChoice

/-! Push the fine measure along a chosen family of words. Almost
everywhere extension suffices both for projection and for descent. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R D U V W P Q T X Y S L G A B C I F E N n m i x y a b α β κ δ q u v f g h k r s d c : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ultra : Maximal_d (ℳ := M) D U) (cc : FilterZF.Cc_d w D U)
    (chart : Rq_ordinal_quotient_d Z D κ U G δ q)
    (xs : Rq_words_d n P X) (af : Fn0_d D X α) (left : Ed_push_d (M := M) D X U α V)
    (ys : Rq_words_d m P Y) (bf : Fn0_d D Y β) (right : Ed_push_d (M := M) D Y U β W)
variable {θ H t l z j o J₀ p K₀ : M.Domain}
    (nw : M.mem n w) (mw : M.mem m w) (suc : M.SuccessorOf m n)
    (idx : Fseq_space_d J w w I)
variable {M₀ J₁ J₂ T₀ U₀ σ η : M.Domain}

include Z ultra xs af left ys bf right in
theorem gh_play_projects (nm : M.MemberSubset n m) (along : GhExtending (M := M) U α β) :
    Rq_project_at_d P n m V W := by
  have s := (rq_words_l Z).mp xs
  have t := (rq_words_l Z).mp ys
  obtain ⟨π,fn,read⟩ := rq_prefix_map_l Z nm s t
  obtain ⟨V',pv,v⟩ := ed_push_measure_l Z ultra af
  obtain rfl := Z.1.eq_of_same_members V V' fun B => (left B).trans (pv B).symm
  obtain ⟨W',pw,w⟩ := ed_push_measure_l Z ultra bf
  obtain rfl := Z.1.eq_of_same_members W W' fun B => (right B).trans (pw B).symm
  obtain ⟨V',push,p⟩ := ed_push_measure_l Z w fn
  obtain ⟨A,au,ext⟩ := along
  have sub : M.MemberSubset V V' := by
    intro B bv
    obtain ⟨bx,C,cu,pull⟩ := (left B).mp bv
    obtain ⟨E,eu,ea,ec⟩ := ultra.1.2.2.2 A C au cu
    obtain ⟨R,pre⟩ := ed_pull_l Z Y π B
    obtain ⟨L,law⟩ := ed_pull_l Z D β R
    refine (push B).mpr ⟨bx,R,(right R).mpr ⟨fun y yr => ((pre y).mp yr).1,L,
      ultra.1.2.2.1 E L eu ?_ (fun x xl => ((law x).mp xl).1),law⟩,pre⟩
    intro S se
    obtain ⟨sd,u,ub,su⟩ := (pull S).mp (ec S se)
    obtain ⟨r,ry,sr⟩ := bf.2.1 S sd
    exact (law S).mpr ⟨sd,r,(pre r).mpr ⟨ry,u,ub,(read r u).mpr
      ⟨ry,bx u ub,ext S (ea S se) u r su sr⟩⟩,sr⟩
  have rev := v.2.2 V' p.1 p.2.1 sub
  obtain rfl := Z.1.eq_of_same_members V V' fun B => ⟨sub B,rev B⟩
  exact (rq_project_iff_push_l Z s t v.1 read).mpr push

include Z ultra xs af left in
theorem gh_play_active (au : M.mem A U) (hit : ∀ S, M.mem S A → ∀ v, Rd_entry_d S v α →
    ∃ r, M.mem r T ∧ Fn0_d n Q r ∧ Td_zip_d s v r) :
    GhActive (M := M) n P Q T s V := by
  obtain ⟨B,h⟩ := rq_tag_section_l Z n Q X T s
  obtain ⟨E,pull⟩ := ed_pull_l Z D α B
  refine ⟨B,(left B).mpr ⟨fun v vb => ((h v).mp vb).1,E,ultra.1.2.2.1 A E au ?_
    (fun S se => ((pull S).mp se).1),pull⟩,?_⟩
  · intro S sa
    have sd := ultra.1.1 A au S sa
    obtain ⟨v,vx,sv⟩ := af.2.1 S sd
    exact (pull S).mpr ⟨sd,v,(h v).mpr ⟨vx,hit S sa v sv⟩,sv⟩
  · intro v vb
    exact ⟨(xs v).mp ((h v).mp vb).1,((h v).mp vb).2⟩

#print axioms gh_play_projects
#print axioms gh_play_active
end UltimateL.Intro.RankMarker
