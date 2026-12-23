import UltimateL_WoodinGHRichBounds

/-! The universal and existential quantifiers of the test range over HC.
The remainder is bounded. The ordinal in the small model can depend
on the challenge only in the uncountable case. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable (φ : Formula 1 2) (cl : φ.FreeClosed) (fixed : Bool)

noncomputable def ghRichSlots : Fin 2 → Term 5 :=
  Fin.cases (.bound 3) (fun _ => .newest)

noncomputable def ghRichBody : Formula 1 4 :=
  .conj (ghRichFrame_m .newest (.bound 1) (.bound 2))
    (Formula.existsMem .newest (.conj (KP.ord0_m .newest) (.conj (ghRichMark_m fixed (.bound 4) (.bound 2) .newest)
      (lr_rel_m φ (.bound 1) ghRichSlots))))

noncomputable def ghRichTest : Formula 1 2 :=
  .forallE (.existsE (ghRichBody φ fixed))

include cl in
theorem gh_rich_test_closed : (ghRichTest φ fixed).FreeClosed := by
  have h := lr_rel_closed_l φ cl (.bound (1 : Fin 5)) ghRichSlots rfl
    (Fin.cases rfl (fun _ => rfl))
  exact ⟨ghRichFrame_m_freeClosed _ _ _ rfl rfl rfl,
    (Formula.existsMem_freeClosed _ _).mpr ⟨rfl,KP.ord0_m_freeClosed _ rfl,gh_rich_mark_closed fixed _ _ _ rfl rfl rfl,h⟩⟩

theorem gh_rich_body_delta : (ghRichBody φ fixed).IsDelta0 :=
  .conj (gh_rich_frame_delta ..)
    (.existsMem _ (.conj (KP.ord0_delta_l _) (.conj (gh_rich_mark_delta ..) (lr_rel_delta_l ..))))

def GhRichReply (w y c a B : M.Domain) : Prop :=
  M.TransitiveSet B ∧ M.mem a B ∧ M.mem w B ∧
    ∃ r, M.IsOrdinal r ∧ GhRichMark (M:=M) fixed c a r ∧ GhMovePoint (M:=M) φ B r y

def GhRich (w y c : M.Domain) : Prop :=
  ∀ a, Kh_counted_d w a → ∃ B, Kh_counted_d w B ∧ GhRichReply (M:=M) φ fixed w y c a B

variable {w : M.Domain} (hw : M.IsOmega w)

include Z hw cl in
set_option maxHeartbeats 1600000 in
theorem gh_rich_body_read (ρ : Env M 4) :
    Formula.satisfies ρ (ghRichBody φ fixed) ↔
    GhRichReply (M:=M) φ fixed w (ρ.bound 2) (ρ.bound 3) (ρ.bound 1) (ρ.bound 0) := by
  let B := ρ.bound 0
  let y := ρ.bound 2
  have rel (tb : M.TransitiveSet B) (yb : M.mem y B) (r) (rb : M.mem r B) :=
    sc_relative_sat_l tb ⟨⟨y,yb⟩⟩ φ cl
      (⟨Fin.cases ⟨y,yb⟩ (fun _ => ⟨r,rb⟩),fun _ => ⟨r,rb⟩⟩ : Env (rt_model_l B ⟨⟨y,yb⟩⟩) 2)
      (ρ.push r) (.bound 1) ghRichSlots rfl (Fin.cases rfl (fun _ => rfl))
  simp only [ghRichBody,Formula.satisfies_conj_iff,ghRichFrame_sat_l Z.1,
    Formula.satisfies_existsMem_iff,KP.ord0_sat_l K,gh_rich_mark_read Z]
  constructor
  · rintro ⟨⟨tb,ab,yb,v,vb,nat⟩,r,rb,ord,mark,ok⟩
    obtain rfl := (omega0_iff_l (ZF.models_kpi_l Z) hw).mp nat
    exact ⟨tb,ab,vb,r,ord,mark,rb,yb,(rel tb yb r rb).mp ok⟩
  rintro ⟨tb,ab,wb,r,ord,mark,rb,yb,ok⟩
  exact ⟨⟨tb,ab,yb,w,wb,(omega0_iff_l (ZF.models_kpi_l Z) hw).mpr rfl⟩,
    r,rb,ord,mark,(rel tb yb r rb).mpr ok⟩

#print axioms gh_rich_test_closed
#print axioms gh_rich_body_delta
#print axioms gh_rich_body_read
end UltimateL.Intro.RankMarker
