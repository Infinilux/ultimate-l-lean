import UltimateL_WoodinGHMovingRead
import UltimateL_WoodinGHMovingSource

/-! Synchronize before choosing a rival. Only the countable collapse r
is used as a parameter in the HC section. Neither uncollapse of the
rival to T nor an elementary map between rival answers is required. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

include hw cl in
theorem gh_moving_trial (start : GhMovingSource Z φ w x r) :
    GhEchoTrial Z φ false w x w := by
  obtain ⟨a,B,bh,_,⟨tb,ab,wb,_,_,hit⟩,more⟩ := start
  intro b small
  obtain ⟨C,s,f,ch,_,step,ext⟩ := more b small
  have up := gh_echo_image Z hw φ cl false bh tb ab step hit
  have shift : M.mem r s ∧ ∀ z, M.mem z b → M.IsOrdinal z → M.mem z s := step.2.2.2.2.1
  exact ⟨C,s,ch,⟨step.1,step.2.2.1,step.1 B step.2.1 w wb,step.2.2.2.1,shift.2,up⟩,ext⟩

/-- Both first replies can be used at challenge ω. The larger support
is retained separately for the fixed parameters of row transport. -/
theorem gh_moving_common (start : GhMovingAt Z φ w x r a B) :
    GhEchoRoot (M:=M) φ false w x w w B r ∧ GhMovingMore Z w x w B r := by
  obtain ⟨_,⟨ta,wa,_⟩,⟨tb,_,wb,ord,mark,hit⟩,more⟩ := start
  change ∀ z, M.mem z a → M.IsOrdinal z → M.mem z r at mark
  refine ⟨⟨tb,wb,wb,ord,fun z zw => mark z (ta w wa z zw),hit⟩,?_⟩
  intro b small
  obtain ⟨C,s,f,ch,fh,⟨tc,bc,sc,os,shift,elem,rs,xx,ww,_,keep⟩,ext⟩ := more b small
  exact ⟨C,s,f,ch,fh,⟨tc,bc,sc,os,shift,elem,rs,xx,ww,ww,fun z zw => keep z (ta w wa z zw)⟩,ext⟩

variable {I θ : M.Domain} (gap : GhIndexedGap Z w R θ I x f g) (wide : GhThinWide Z w R x)

include gap wide cl in
set_option maxHeartbeats 3800000 in
theorem gh_moving_competition (big : ¬ Kh_counted_d w q)
    (tt : M.TransitiveSet T) (rd : Rd_closed_d T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x)
    (dh : Kh_counted_d w d) :
    ∃ a B j r, M.mem d a ∧ GhHullMap Z w T a B j ∧ Rd_entry_d r q j ∧ Rd_entry_d x x j ∧
      M.IsOrdinal r ∧ Kh_counted_d w r ∧ M.mem r q ∧
      GhMovingAt Z (ghRichOriginal φ) w x r a B ∧ GhEchoAnswers Z φ false w q x ∧
      ∀ L, M.CardinalLessOrEqual J L w →
        ∃ y u C, M.mem y R ∧ ¬ M.mem y L ∧ ¬ Od_d y ∧ y ≠ x ∧
          GhMovingAt Z (ghRichOriginal φ) w y r u C ∧ GhEchoAnswers Z φ false w q y := by
  have hw := gap.real.1
  have oq : M.IsOrdinal q := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,k,_⟩ :=
      (gh_cut_frames Z tt rd hw (inside _ (gh_counted_omega_reals Z hw).1)).mp root
    exact (oc_pair_types_l J Z (gh_pair_cert_ambient Z k)).2.2
  have below (z) (zh : Kh_counted_d w z) (oz : M.IsOrdinal z) : M.mem z q := by
    rcases KP.ordinal_trichotomy_l K oz oq with eq|zq|qz
    · exact (big (eq ▸ zh)).elim
    · exact zq
    exact (big (gh_hc_trans z zh _ qz)).elim
  have param : GhRichParam (M:=M) false w q w := below
  have closed : (ghRichOriginal φ).FreeClosed := ⟨gh_move_rud_closed,decode_closed,cl⟩
  have both : GhMovePoint (M:=M) (ghRichOriginal φ) T q x :=
    (gh_move_with_rud Z (.conj decode φ) tt).mpr ⟨rd,(gh_move_pair_read φ).mpr ⟨root,test⟩⟩
  obtain ⟨H,hc⟩ := gh_hc_exists Z gap.dc gap.real
  have xh := (hc x).mp (gh_hc_space_reals Z gap.real hc x gap.xr)
  obtain ⟨a,B,j,r,da,map,rq,xx,first⟩ :=
    gh_moving_source Z hw gap.dc φ cl oq param tt inside xh both dh
  have start : GhMovingSource Z (ghRichOriginal φ) w x r := ⟨a,B,first⟩
  have ord := first.2.2.1.2.2.2.1
  have rh := gh_hc_trans B first.1 r first.2.2.1.2.2.2.2.2.choose
  have answers z (src : GhMovingSource Z (ghRichOriginal φ) w z r) :=
    gh_echo_answers Z hw φ cl false oq param (gh_moving_trial Z hw _ closed src)
  refine ⟨a,B,j,r,da,map,rq,xx,ord,rh,below r rh ord,first,answers x start,?_⟩
  intro L small
  obtain ⟨e,zero⟩ := KP.exists_empty K
  let ψ := Kh_form_m.of_formula_l (ghMovingTest (ghRichOriginal φ)) (gh_moving_test_closed _ closed)
  have read z (zr : M.mem z R) := gh_moving_read_hc Z gap.dc _ closed gap.real hc e zr rh
  obtain ⟨y,yr,out,non,hit⟩ := gh_path_wide Z gap.real gap.ad gap.dc zero ψ wide gap.xr ord rh
    ((read x gap.xr).mpr start) small
  have rival := (read y yr).mp hit
  have ans := answers y rival
  obtain ⟨u,C,second⟩ := rival
  exact ⟨y,u,C,yr,out,non,fun eq => non (eq.symm ▸ gap.od),second,ans⟩

#print axioms gh_moving_trial
#print axioms gh_moving_common
#print axioms gh_moving_competition
end UltimateL.Intro.RankMarker
