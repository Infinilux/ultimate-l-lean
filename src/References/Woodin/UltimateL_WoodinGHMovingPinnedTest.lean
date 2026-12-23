import UltimateL_WoodinGHMovingSourceDigit

/-! HC sees the chosen arrow with its predecessor, challenge, and image
ordinal prescribed simultaneously. Its later responses are from that very
target; the HC source witnessing general recurrence is not chosen again. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private def pinBase (i : Fin 6) : Fin 7 := [2,1,2,2,2,2].get i
private def pinFront (i : Fin 6) : Fin 7 := [4,0,1,2,3,4].get i
private def pinArrow (i : Fin 10) : Fin 9 := [0,8,1,7,6,2,3,4,5,6].get i
private def pinMore (i : Fin 6) : Fin 9 := [8,1,7,4,5,6].get i

/-- Coordinates are x, r, the challenge, and the desired image s. -/
noncomputable def ghMovingPinnedTest (φ : Formula 1 2) : Formula 1 4 :=
  .existsE (.conj (omega0_m .newest) (.existsE (.existsE
    (.conj ((ghEchoFront ghMoveRud true).rename pinBase)
      (.conj ((ghEchoFront φ false).rename pinFront)
        (.conj (ghMovingTail.rename pinFront)
          (.existsE (.existsE (.conj ((ghEchoStep false).rename pinArrow)
            ((ghEchoTail false).rename pinMore))))))))))

theorem gh_moving_pinned_closed (φ : Formula 1 2) (cl : φ.FreeClosed) :
    (ghMovingPinnedTest φ).FreeClosed := by
  have step : (ghEchoStep false).FreeClosed :=
    ⟨ghEchoShape_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      gh_echo_shift_closed false _ _ _ rfl rfl rfl,ghEchoCheck_m_freeClosed _ _ _ _ rfl rfl rfl rfl⟩
  have tail : ghMovingTail.FreeClosed :=
    ⟨step,(Definitional.Formula.freeClosed_rename ..).mpr step⟩
  exact ⟨omega0_m_freeClosed _ rfl,
    (Definitional.Formula.freeClosed_rename ..).mpr (gh_echo_front_closed _ gh_move_rud_closed true),
    (Definitional.Formula.freeClosed_rename ..).mpr (gh_echo_front_closed φ cl false),
    (Definitional.Formula.freeClosed_rename ..).mpr tail,
    (Definitional.Formula.freeClosed_rename ..).mpr step,
    (Definitional.Formula.freeClosed_rename ..).mpr step⟩

def GhMovingPinned (φ : Formula 1 2) (w x r d s : M.Domain) : Prop :=
  ∃ a B C f, GhMovingAt Z φ w x r a B ∧ Kh_counted_d w C ∧ Kh_counted_d w f ∧
    GhEchoArrow Z false w x a B r d C s f ∧ GhEchoMore Z false w x d C s

variable {w H R : M.Domain}
variable (dc : Dc_d J w) (real : Baire_d J w R) (space : ∀ z, M.mem z H ↔ Kh_counted_d w z)
variable (ne : Nonempty {z // M.mem z H})
local_alias "N" => rt_model_l H ne

include dc real space in
set_option maxHeartbeats 6200000 in
theorem gh_moving_pinned_read (φ : Formula 1 2) (cl : φ.FreeClosed) (η : Env N 4) :
    Formula.satisfies η (ghMovingPinnedTest φ) ↔
      GhMovingPinned Z φ w (η.bound 0).val (η.bound 1).val (η.bound 2).val (η.bound 3).val := by
  have tr := gh_hc_space_transitive space
  let u : N.Domain := ⟨w,(space w).mpr (gh_counted_omega_reals Z real.1).1⟩
  have om (v : N.Domain) : Formula.satisfies (η.push v) (omega0_m .newest) ↔ v.val = w :=
    (rt_model_delta_l tr ne (omega0_delta_l .newest) (η.push v)).trans
      ((omega0_sat_l Z.1 _ _).trans (omega0_iff_l (ZF.models_kpi_l Z) real.1))
  have base (a B : N.Domain) :=
    (rt_model_delta_l tr ne (gh_echo_front_delta ghMoveRud true)
      (Env.reindex (((η.push u).push a).push B) pinBase)).trans
        (gh_echo_front_read Z real.1 _ gh_move_rud_closed true _)
  have front (a B : N.Domain) :=
    (rt_model_delta_l tr ne (gh_echo_front_delta φ false)
      (Env.reindex (((η.push u).push a).push B) pinFront)).trans
        (gh_echo_front_read Z real.1 φ cl false _)
  have recur (a B : N.Domain) (wb : M.mem w B.val) :=
    gh_moving_tail_read Z dc real space ne
      (Env.reindex (((η.push u).push a).push B) pinFront) rfl wb
  have arrow (a B C f : N.Domain) (wb : M.mem w B.val) :=
    gh_echo_step_read Z dc false real space ne
      (Env.reindex (((((η.push u).push a).push B).push C).push f) pinArrow) rfl wb
  have tail (a B C f : N.Domain) (wc : M.mem w C.val) :=
    gh_echo_tail_read Z dc false real space ne
      (Env.reindex (((((η.push u).push a).push B).push C).push f) pinMore) rfl wc
  simp only [ghMovingPinnedTest,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_rename]
  constructor
  · rintro ⟨v,ow,a,B,ba,fr,ext,C,f,ar,mo⟩
    obtain rfl : v = u := Subtype.ext ((om v).mp ow)
    have root := (front a B).mp fr
    have e := (arrow a B C f root.2.2.1).mp ar
    exact ⟨a.val,B.val,C.val,f.val,⟨(space _).mp B.property,(base a B).mp ba,root,
      (recur a B root.2.2.1).mp ext⟩,(space _).mp C.property,(space _).mp f.property,e,
      (tail a B C f (e.1 _ e.2.1 _ root.2.2.1)).mp mo⟩
  rintro ⟨a,B,C,f,⟨bh,ba,root,ext⟩,ch,fh,e,mo⟩
  let B' : N.Domain := ⟨B,(space _).mpr bh⟩
  let a' : N.Domain := ⟨a,tr B B'.property a root.2.1⟩
  let C' : N.Domain := ⟨C,(space _).mpr ch⟩
  let f' : N.Domain := ⟨f,(space _).mpr fh⟩
  exact ⟨u,(om u).mpr rfl,a',B',(base a' B').mpr ba,(front a' B').mpr root,
    (recur a' B' root.2.2.1).mpr ext,C',f',(arrow a' B' C' f' root.2.2.1).mpr e,
    (tail a' B' C' f' (e.1 _ e.2.1 _ root.2.2.1)).mpr mo⟩

#print axioms gh_moving_pinned_read
end UltimateL.Intro.RankMarker
