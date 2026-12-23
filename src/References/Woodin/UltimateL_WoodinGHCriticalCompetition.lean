import UltimateL_WoodinGHCriticalRun

/-! The original real and arbitrarily many rivals share the collapsed code, the first uncountable ordinal and a single challenge. -/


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

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

variable {κ κ' τ γ σ : M.Domain}

variable (real : Baire_d J w R) (hc : ∀ z, M.mem z H ↔ Kh_counted_d w z)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

def GhCriticalReplies (w x r a B κ e : M.Domain) : Prop :=
  ∀ b N s h, GhEchoArrow Z false w x a B r b N s h → M.mem e N →
    ∃ H, GhCriticalMeasure Z w B h κ H

include hw in
theorem gh_critical_replies (start : GhMovingAt Z (ghRichOriginal φ) w x r a B)
    (first : GhCriticalFirst Z B w κ) (inj : M.IsSetInjectionFromTo J e κ w) :
    GhCriticalReplies Z w x r a B κ e := by
  obtain ⟨ta,_,wa,tb,rb,ab,_⟩ := gh_moving_frame Z hw φ start
  rintro b N s h ⟨tn,_,_,_,_,el,_,_,_,_,fix⟩ en
  have lift : GhHullMap Z w N a B h := ⟨tb,gh_thin_small Z hw start.1,tb a ab,fix,el⟩
  exact gh_critical_measure Z hw lift rb tn ta wa
    (gh_critical_stable Z hw lift tn ta wa first en inj)

variable {I θ : M.Domain} (gap : GhIndexedGap Z w R θ I x f g) (wide : GhThinWide Z w R x)

include gap wide cl in
set_option maxHeartbeats 5400000 in
theorem gh_critical_competition (big : ¬ Kh_counted_d w q)
    (target : M.TransitiveSet T) (rd : Rd_closed_d T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x)
    (dh : Kh_counted_d w d) :
    ∃ a B j r κ e H, M.mem d a ∧ GhHullMap Z w T a B j ∧ Rd_entry_d r q j ∧ Rd_entry_d x x j ∧
      M.IsOrdinal r ∧ Kh_counted_d w r ∧ M.mem r q ∧
      GhMovingAt Z (ghRichOriginal φ) w x r a B ∧ GhEchoAnswers Z φ false w q x ∧
      (κ = r ∨ M.mem κ r) ∧ GhCriticalFirst Z B w κ ∧ Kh_counted_d w e ∧
      M.IsSetInjectionFromTo J e κ w ∧ GhCriticalMeasure Z w B j κ H ∧
      GhCriticalReplies Z w x r a B κ e ∧ GhCriticalRun Z φ w x r a B κ ∧
      (∃ γ, M.IsHartogsNumber J γ w ∧ Rd_entry_d κ γ j) ∧
      ∀ L, M.CardinalLessOrEqual J L w →
        ∃ y u C, M.mem y R ∧ ¬ M.mem y L ∧ ¬ Od_d y ∧ y ≠ x ∧
          GhMovingAt Z (ghRichOriginal φ) w y r u C ∧ GhEchoAnswers Z φ false w q y ∧
          GhCriticalFirst Z C w κ ∧ GhCriticalReplies Z w y r u C κ e ∧
          GhCriticalRun Z φ w y r u C κ := by
  have hw := gap.real.1
  obtain ⟨a,B,j,r,da,emb,rq,xx,ord,rh,lt,start,ans,_⟩ :=
    gh_moving_competition Z φ cl gap wide big target rd inside root test dh
  obtain ⟨ta,_,wa,tb,rb,ab,_⟩ := gh_moving_frame Z hw φ start
  obtain ⟨κ,low,first⟩ := gh_critical_first Z hw emb target ta wa ord rq lt
  obtain ⟨e,eh,inj⟩ := gh_critical_challenge Z hw first tb emb.2.1 (tb a ab w wa)
  obtain ⟨H,measure⟩ := gh_critical_measure Z hw emb rb target ta wa
    (gh_critical_stable Z hw emb target ta wa first (inside e eh) inj)
  obtain ⟨γ,hart⟩ := ZF.exists_hartogsNumber Z J w
  obtain ⟨τ,kt,_⟩ := measure.1.2.1
  have actual := gh_critical_transport Z hw emb target (emb.2.2.2.1 w wa) kt first
  have eq := gh_critical_hartogs Z hw inside actual hart
  refine ⟨a,B,j,r,κ,e,H,da,emb,rq,xx,ord,rh,lt,start,ans,low,first,eh,inj,measure,
    gh_critical_replies Z hw φ start first inj,gh_critical_run Z hw φ cl start first,⟨γ,hart,eq ▸ kt⟩,?_⟩
  obtain ⟨D,hc⟩ := gh_hc_exists Z gap.dc gap.real
  obtain ⟨c,oc,ch,pair⟩ := gh_critical_pair Z gap.dc gap.real hc ord first.2.1 ((hc r).mpr rh)
    ((hc κ).mpr (gh_hc_trans B start.1 κ first.1))
  have closed : (ghRichOriginal φ).FreeClosed := ⟨gh_move_rud_closed,decode_closed,cl⟩
  obtain ⟨o,zero⟩ := KP.exists_empty K
  let ψ := Kh_form_m.of_formula_l (ghCriticalTest (ghRichOriginal φ)) (gh_critical_test_closed _ closed)
  have read y (yr : M.mem y R) := gh_critical_read_hc Z gap.dc gap.real hc _ closed o yr pair
  intro L small
  obtain ⟨y,yr,out,non,hit⟩ := gh_path_wide Z gap.real gap.ad gap.dc zero ψ wide gap.xr oc
    ((hc c).mp ch) ((read x gap.xr).mpr ⟨a,B,start,first⟩) small
  obtain ⟨u,C,other,first'⟩ := (read y yr).mp hit
  refine ⟨y,u,C,yr,out,non,fun eq => non (eq.symm ▸ gap.od),other,?_,first',
    gh_critical_replies Z hw φ other first' inj,gh_critical_run Z hw φ cl other first'⟩
  have oq : M.IsOrdinal q := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,k,_⟩ :=
      (gh_cut_frames Z target rd hw (inside _ (gh_counted_omega_reals Z hw).1)).mp root
    exact (oc_pair_types_l J Z (gh_pair_cert_ambient Z k)).2.2
  have param : GhRichParam (M:=M) false w q w := by
    intro z zh oz
    rcases KP.ordinal_trichotomy_l K oz oq with eq|zq|qz
    · exact (big (eq ▸ zh)).elim
    · exact zq
    exact (big (gh_hc_trans z zh _ qz)).elim
  exact gh_echo_answers Z hw φ cl false oq param
    (gh_moving_trial Z hw _ closed ⟨u,C,other⟩)

#print axioms gh_critical_replies
#print axioms gh_critical_competition
end UltimateL.Intro.RankMarker
