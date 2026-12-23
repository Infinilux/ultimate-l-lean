import UltimateL_WoodinGHRichDecoder

/-! Formula-level tests for the original and collapsed structures.
All quantifiers over models and over challenges are internal. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {T q x : M.Domain} (φ : Formula 1 2) (cl : φ.FreeClosed)
variable (pat : BinarySchema 1)

noncomputable def ghRichAt : BinarySchema 1 :=
  ⟨closedₛ[lr_rel_closed_l _ cl _ _ rfl (fun _ => rfl)]
    lr_rel_m φ .newest (fun i => .bound i.succ)⟩

set_predicate GhRichPoint / ghRichPoint_m (T q x) in M using pat :=
  ⟪q ∈ T ∧ x ∈ T ∧ binary_pred_anchor_l (constₛ(1,q), x, T, q)⟫

set_option maxHeartbeats 1500000 in
theorem gh_rich_point (tr : M.TransitiveSet T) :
    GhRichPoint (M:=M) (ghRichAt φ cl) T q x ↔ GhMovePoint (M:=M) φ T q x := by
  have read (qt : M.mem q T) (xt : M.mem x T) :=
    let n : Nonempty {y // M.mem y T} := ⟨⟨x,xt⟩⟩
    let η : Env (rt_model_l T n) 2 := ⟨Fin.cases ⟨x,xt⟩ (fun _ => ⟨q,qt⟩),fun _ => ⟨q,qt⟩⟩
    let ρ : Env M 1 := ⟨fun _ => q,fun _ => q⟩
    sc_relative_sat_l tr n φ cl η ((ρ.push x).push T)
      .newest (fun i => .bound i.succ) rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  simp only [GhRichPoint,ghRichAt,schema_eval]
  constructor
  · rintro ⟨qt,xt,hit⟩
    exact ⟨qt,xt,(read qt xt).mp hit⟩
  rintro ⟨qt,xt,hit⟩
  exact ⟨qt,xt,(read qt xt).mpr hit⟩

set_option maxHeartbeats 2800000 in
set_predicate GhRichReplies / ghRichReplies_m (H w q y) in M using pat, Z.1 :=
  ⟪∀ a ∈ H, ∃ B ∈ H, ∃ r, Formula.satisfies_isTransitive_iff(B) ∧
    a ∈ B ∧ w ∈ B ∧ Formula.satisfies_isOrdinal_iff(r) ∧ r ⊆ q ∧
    (q ∈ H → r = q) ∧ (∀ z ∈ a, z ∈ r ↔ z ∈ q) ∧ GhRichPoint (B,r,y)⟫

include Z in
theorem gh_rich_replies {H w : M.Domain} (space : ∀ z, M.mem z H ↔ Kh_counted_d w z) :
    GhRichReplies (M:=M) (ghRichAt φ cl) H w q x ↔ GhRichProfile (M:=M) φ w q x := by
  constructor
  · intro h a ah
    obtain ⟨B,bh,r,tb,ab,wb,ord,le,eq,read,ok⟩ := h a ((space a).mpr ah)
    exact ⟨B,r,(space B).mp bh,tb,ab,wb,ord,le,fun qh =>
      Z.1.eq_of_same_members _ _ (eq ((space q).mpr qh)),read,(gh_rich_point φ cl tb).mp ok⟩
  intro h a ah
  obtain ⟨B,r,bh,tb,ab,wb,ord,le,eq,read,ok⟩ := h a ((space a).mp ah)
  exact ⟨B,(space B).mpr bh,r,tb,ab,wb,ord,le,
    fun qh => by rw [eq ((space q).mp qh)]; exact fun _ => Iff.rfl,
    read,(gh_rich_point φ cl tb).mpr ok⟩

#print axioms gh_rich_point
#print axioms gh_rich_replies
end UltimateL.Intro.RankMarker
