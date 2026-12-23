import UltimateL_WoodinGHReadySyntaxTape

/-! A single supporting stage for all certificates in a decoded parameter
list and formula. The internal table lemma, not external finite induction,
handles the lengths that belong to the model's own omega. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {T U S κ : M.Domain}


def GhCarries (S κ : M.Domain) (P : M.Domain → Prop) : Prop :=
  GhSupportAt (M:=M) S κ (fun L => ∀ T, M.MemberSubset L T → P T)

variable {P Q : M.Domain → Prop}

include Z in
theorem gh_carry_and (ok : M.IsOrdinal κ)
    (p : GhCarries (M:=M) S κ P) (q : GhCarries (M:=M) S κ Q) :
    GhCarries (M:=M) S κ (fun T => P T ∧ Q T) := by
  obtain ⟨b,bk,L,lev,⟨A,al,pa⟩,B,bl,qb⟩ := gh_support_merge Z ok p q
  exact ⟨b,bk,L,lev,fun T lt =>
    ⟨pa T (fun x xa => lt x (al x xa)),qb T (fun x xb => lt x (bl x xb))⟩⟩

include Z in
theorem gh_carry_finite (lim : M.IsLimitOrdinal κ) (ju : Ja_d (M:=M) S κ U)
    (l : List M.Domain) (all : ∀ x ∈ l, M.mem x U) :
    GhCarries (M:=M) S κ (fun T => ∀ x ∈ l, M.mem x T) := by
  obtain ⟨b,bk,L,lev,h⟩ := gh_support_finite Z lim ju l all
  exact ⟨b,bk,L,lev,fun _ lt x hx => lt x (h x hx)⟩

theorem gh_carry_pair {a b c : M.Domain} (lim : M.IsLimitOrdinal κ)
    (ju : Ja_d (M:=M) S κ U) (h : GhPairCert J U a b c) :
    GhCarries (M:=M) S κ (fun T => GhPairCert J T a b c) := by
  obtain ⟨i,ik,L,lev,q⟩ := gh_pair_capture Z lim ju h
  exact ⟨i,ik,L,lev,fun _ lt => gh_pair_cert_up Z lt q⟩

theorem gh_carry_rows {w n H : M.Domain} (lim : M.IsLimitOrdinal κ)
    (ju : Ja_d (M:=M) S κ U) (ow : M.IsOmega w) (nw : M.mem n w)
    (fn : M.IsSetFunction J H) :
    GhCarries (M:=M) S κ (fun T => ∀ i, M.mem i n → ∀ c, Rd_entry_d i c H → GhPairBelow J U T c) := by
  obtain ⟨b,bk,L,lev,save⟩ := gh_pair_table_capture Z lim ju ow nw fn
  exact ⟨b,bk,L,lev,fun _ lt i hi c ic => gh_pair_below_up Z lt (save i hi c ic)⟩

theorem gh_carry_sequence {w F c : M.Domain} (lim : M.IsLimitOrdinal κ)
    (ju : Ja_d (M:=M) S κ U) (ow : M.IsOmega w) (h : GhSeqTape Z U w F c) :
    GhCarries (M:=M) S κ (fun T => GhSeqTape Z T w F c) := by
  obtain ⟨n,b,H,hu,nw,hf,hh,rows,final,hc⟩ := h
  have last : GhCarries (M:=M) S κ (fun T => GhPairBelow J U T b) := by
    obtain ⟨i,ik,L,lev,q⟩ := gh_both_pairs_capture Z lim ju b
    exact ⟨i,ik,L,lev,fun _ lt => gh_pair_below_up Z lt q⟩
  obtain ⟨i,ik,L,lev,keep⟩ := gh_carry_and Z lim.1
    (gh_carry_finite Z lim ju [H] (by simp [hu])) (gh_carry_and Z lim.1
      (gh_carry_rows Z lim ju ow nw hh.2.1) (gh_carry_and Z lim.1 last (gh_carry_pair Z lim ju hc)))
  refine ⟨i,ik,L,lev,fun T lt => ?_⟩
  obtain ⟨ht,save,bt,ct⟩ := keep T lt
  refine ⟨n,b,H,ht H (by simp),nw,hf,hh,?_,gh_step_tape_down Z final bt,ct⟩
  intro j jn y jy
  obtain ⟨G,cut,step⟩ := rows j jn y jy
  exact ⟨G,cut,gh_step_tape_down Z step (save j jn y jy)⟩

theorem gh_carry_syntax {w a z : M.Domain} (lim : M.IsLimitOrdinal κ)
    (ju : Ja_d (M:=M) S κ U) (ow : M.IsOmega w) (h : GhSyntaxTape Z U w a z) :
    GhCarries (M:=M) S κ (fun T => GhSyntaxTape Z T w a z) := by
  obtain ⟨n,F,k,G,c,nu,fu,gu,hf,hg,rows,hc,hz⟩ := h
  obtain ⟨i,ik,L,lev,keep⟩ := gh_carry_and Z lim.1
    (gh_carry_finite Z lim ju [n,F,G] (by simp [nu,fu,gu])) (gh_carry_and Z lim.1
      (gh_carry_rows Z lim ju ow hf.2.1.1 hg.1.1) (gh_carry_and Z lim.1
        (gh_carry_sequence Z lim ju ow hc) (gh_carry_pair Z lim ju hz)))
  refine ⟨i,ik,L,lev,fun T lt => ?_⟩
  obtain ⟨objs,save,ct,zt⟩ := keep T lt
  simp only [List.forall_mem_cons] at objs
  refine ⟨n,F,k,G,c,objs.1,objs.2.1,objs.2.2.1,hf,hg,?_,ct,zt⟩
  intro r y ry
  obtain ⟨d,rd,node⟩ := rows r y ry
  exact ⟨d,rd,gh_node_tape_down Z node (save r (hg.1.input_mem_of_pairMember ry) y ry)⟩

#print axioms gh_carry_sequence
#print axioms gh_carry_syntax
end UltimateL.Intro.RankMarker
