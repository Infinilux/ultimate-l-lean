import UltimateL_WoodinGHSwitchRows
import UltimateL_WoodinGHFiniteModulus

/-! Along each real, the entire selected tower agrees with the
chosen input. This handles nonstandard internal word lengths. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w I p d A B W s U V X Y : M.Domain} (hw : M.IsOmega w)
    (zero : ∀ i, ¬ M.mem i d) (dw : M.mem d w)
    (index : Fseq_space_d J w w I)
    (left : GhPresentation (M := M) w p I A) (right : GhPresentation (M := M) w p I B)

variable (sw : GhSwitchTable (M := M) I d A B W)

theorem gh_at_congr {x N : M.Domain}
    (agree : ∀ n, M.mem n w → ∀ s, Fn0_d n w s → M.MemberSubset s x →
      ∀ μ, Rd_entry_d s μ W ↔ Rd_entry_d s μ A) :
    GhAt (M := M) w x W N ↔ GhAt (M := M) w x A N := by
  unfold GhAt
  refine forall_congr' fun n => forall_congr' fun μ => iff_congr Iff.rfl
    (and_congr_right fun nw => ?_)
  unfold PrefixMeasureRow_d
  exact exists_congr fun s => and_congr_right fun sf =>
    and_congr_right fun sx => agree n nw s sf sx μ

include hw zero dw index left right sw in
theorem gh_switch_path {x N : M.Domain} (xf : Fn0_d w w x) :
    (Rd_entry_d d d x → (GhAt (M := M) w x W N ↔ GhAt (M := M) w x A N)) ∧
    (¬ Rd_entry_d d d x → (GhAt (M := M) w x W N ↔ GhAt (M := M) w x B N)) := by
  exact ⟨fun hit => gh_at_congr fun _ nw _ sf sx _ =>
    (gh_switch_prefix Z hw zero dw index left right sw xf nw sf sx).1 hit,
    fun miss => gh_at_congr fun _ nw _ sf sx _ =>
    (gh_switch_prefix Z hw zero dw index left right sw xf nw sf sx).2 miss⟩

include hw zero dw index left right sw in
theorem gh_switch_tower : GhPresentation (M := M) w p I W := by
  refine ⟨sw.1,?_,?_⟩
  · intro t n μ nw tf tm
    rcases ((sw.2 t μ).mp tm).2 with ⟨_,h⟩|⟨_,h⟩
    · exact left.2.1 t n μ nw tf h
    · exact right.2.1 t n μ nw tf h
  · intro x xf N h
    have cut := gh_switch_path Z hw zero dw index left right sw (N := N) xf
    by_cases hit : Rd_entry_d d d x
    · exact left.2.2 x xf N ((cut.1 hit).mp h)
    · exact right.2.2 x xf N ((cut.2 hit).mp h)

include hw zero dw index left right sw in
theorem gh_switch_accept {x : M.Domain} (xf : Fn0_d w w x) :
    (Rd_entry_d d d x → (GhAccept (M := M) w p W x ↔ GhAccept (M := M) w p A x)) ∧
    (¬ Rd_entry_d d d x → (GhAccept (M := M) w p W x ↔ GhAccept (M := M) w p B x)) := by
  unfold GhAccept
  exact ⟨fun hit => exists_congr fun N => and_congr
    ((gh_switch_path Z hw zero dw index left right sw (N := N) xf).1 hit) Iff.rfl,
    fun miss => exists_congr fun N => and_congr
    ((gh_switch_path Z hw zero dw index left right sw (N := N) xf).2 miss) Iff.rfl⟩

include sw in
theorem gh_switch_agree {A' B' W' : M.Domain}
    (sw' : GhSwitchTable (M := M) I d A' B' W')
    (a : GhAgrees (M := M) s A A') (b : GhAgrees (M := M) s B B') :
    GhAgrees (M := M) s W W' := by
  intro t μ ts
  refine (sw.2 t μ).trans (Iff.trans (and_congr Iff.rfl ?_) (sw'.2 t μ).symm)
  exact or_congr (and_congr Iff.rfl (a t μ ts)) (and_congr Iff.rfl (b t μ ts))

set_predicate GhSwitchPair / ghSwitchPair_m (I d T U F W) in M :=
  ⟪∃ A B, rd_entry0_sat_l(F,A,T) ∧ rd_entry0_sat_l(F,B,U) ∧ GhSwitchTable(I,d,A,B,W)⟫

include Z hw in
theorem gh_switch_uniform {T H N : M.Domain}
    (a : GhUniformRead (M := M) w T) (b : GhUniformRead (M := M) w H)
    (read : ∀ F W, Rd_entry_d F W N → GhSwitchPair (M := M) I d T H F W) :
    GhUniformRead (M := M) w N := by
  intro L sch n nw
  obtain ⟨i,iw,ab⟩ := a L sch n nw
  obtain ⟨j,jw,bb⟩ := b L sch n nw
  obtain ⟨m,mw,im,jm⟩ := gh_max_nat Z (hw.isOrdinal K) iw jw
  refine ⟨m,mw,?_⟩
  intro F X G Y fx gy eq k kn t kt
  obtain ⟨A,B,fa,fb,h⟩ := read F X fx
  obtain ⟨C,D,gc,gd,h'⟩ := read G Y gy
  exact gh_switch_agree h h' (ab F A G C fa gc (fun u ui => eq u (im u ui)) k kn t kt)
    (bb F B G D fb gd (fun u uj => eq u (jm u uj)) k kn t kt)

#print axioms gh_at_congr
#print axioms gh_switch_path
#print axioms gh_switch_tower
#print axioms gh_switch_accept
#print axioms gh_switch_agree
#print axioms gh_switch_uniform
end UltimateL.Intro.RankMarker
