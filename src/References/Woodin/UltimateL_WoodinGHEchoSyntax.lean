import UltimateL_WoodinGHEchoTrial
import UltimateL_WoodinGHEchoShape

/-! A six-variable first reply and a four-variable continuation,
using the same first reply for all later challenges. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable (φ : Formula 1 2) (cl : φ.FreeClosed) (fixed : Bool)

/-- Coordinates r, B, a, ω, x, c. -/
noncomputable def ghEchoFront : Formula 1 6 :=
  .conj (ghRichFrame_m (.bound 1) (.bound 2) (.bound 4))
    (.conj (.mem .newest (.bound 1)) (.conj (KP.ord0_m .newest)
      (.conj (ghRichMark_m fixed (.bound 5) (.bound 2) .newest)
        (lr_rel_m φ (.bound 1) (Fin.cases (.bound 4) (fun _ => .newest))))))

/-- Coordinates f, s, C, b, r, B, a, ω, x, c. -/
noncomputable def ghEchoStep : Formula 1 10 :=
  .conj (ghEchoShape_m (.bound 7) (.bound 8) (.bound 6) (.bound 5) (.bound 4)
    (.bound 3) (.bound 2) (.bound 1) .newest)
    (.conj (ghEchoShift_m fixed (.bound 3) (.bound 4) (.bound 1))
      (ghEchoCheck_m (𝒞:=kpair_convention_l) (.bound 7) (.bound 5) (.bound 2) .newest))

noncomputable def ghEchoTail : Formula 1 6 :=
  .forallE (.existsE (.existsE (.existsE (ghEchoStep fixed))))

noncomputable def ghEchoTest : Formula 1 2 :=
  .existsE (.conj (omega0_m .newest) (.forallE (.existsE (.existsE
    (.conj (ghEchoFront φ fixed) (ghEchoTail fixed))))))

include cl in
theorem gh_echo_front_closed : (ghEchoFront φ fixed).FreeClosed :=
  ⟨ghRichFrame_m_freeClosed _ _ _ rfl rfl rfl,⟨rfl,rfl⟩,KP.ord0_m_freeClosed _ rfl,
    gh_rich_mark_closed fixed _ _ _ rfl rfl rfl,
    lr_rel_closed_l φ cl _ _ rfl (Fin.cases rfl (fun _ => rfl))⟩

theorem gh_echo_front_delta : (ghEchoFront φ fixed).IsDelta0 :=
  .conj (gh_rich_frame_delta ..) (.conj (.mem ..) (.conj (KP.ord0_delta_l _)
    (.conj (gh_rich_mark_delta ..) (lr_rel_delta_l ..))))

include cl in
theorem gh_echo_test_closed : (ghEchoTest φ fixed).FreeClosed :=
  ⟨omega0_m_freeClosed _ rfl,gh_echo_front_closed φ cl fixed,
    ghEchoShape_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    gh_echo_shift_closed fixed _ _ _ rfl rfl rfl,ghEchoCheck_m_freeClosed _ _ _ _ rfl rfl rfl rfl⟩

include Z hw cl in
set_option maxHeartbeats 1600000 in
theorem gh_echo_front_read (ρ : Env M 6) :
    Formula.satisfies ρ (ghEchoFront φ fixed) ↔
    GhEchoRoot (M:=M) φ fixed w (ρ.bound 4) (ρ.bound 5) (ρ.bound 2) (ρ.bound 1) (ρ.bound 0) := by
  let B := ρ.bound 1
  let y := ρ.bound 4
  let r := ρ.bound 0
  have rel (tb : M.TransitiveSet B) (yb : M.mem y B) (rb : M.mem r B) :=
    sc_relative_sat_l tb ⟨⟨y,yb⟩⟩ φ cl
      (⟨Fin.cases ⟨y,yb⟩ (fun _ => ⟨r,rb⟩),fun _ => ⟨r,rb⟩⟩ : Env (rt_model_l B ⟨⟨y,yb⟩⟩) 2)
      ρ (.bound 1) (Fin.cases (.bound 4) (fun _ => .newest)) rfl (Fin.cases rfl (fun _ => rfl))
  simp only [ghEchoFront,Formula.satisfies_conj_iff,ghRichFrame_sat_l Z.1,
    Formula.satisfies_mem_iff,KP.ord0_sat_l K,gh_rich_mark_read Z]
  constructor
  · rintro ⟨⟨tb,ab,yb,v,vb,nat⟩,rb,ord,mark,ok⟩
    obtain rfl := (omega0_iff_l (ZF.models_kpi_l Z) hw).mp nat
    exact ⟨tb,ab,vb,ord,mark,rb,yb,(rel tb yb rb).mp ok⟩
  rintro ⟨tb,ab,wb,ord,mark,rb,yb,ok⟩
  exact ⟨⟨tb,ab,yb,w,wb,(omega0_iff_l (ZF.models_kpi_l Z) hw).mpr rfl⟩,
    rb,ord,mark,(rel tb yb rb).mpr ok⟩

#print axioms gh_echo_front_closed
#print axioms gh_echo_front_delta
#print axioms gh_echo_test_closed
#print axioms gh_echo_front_read
end UltimateL.Intro.RankMarker
