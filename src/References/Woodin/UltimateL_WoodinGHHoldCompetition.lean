import UltimateL_WoodinGHHoldReturn

/-! Above a single fixed base and a single first model, any countable
list misses a competitor with the full interleaved pattern. -/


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

variable (φ : Formula 1 2) (cl : φ.FreeClosed)
variable {θ I : M.Domain} (gap : GhIndexedGap Z w R θ I x f g) (wide : GhThinWide Z w R x)

include gap wide cl tt rt in
set_option maxHeartbeats 4000000 in
theorem gh_hold_competition (oq : M.IsOrdinal q) (qh : Kh_counted_d w q)
    (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x)
    (bh : Kh_counted_d w B) (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (base : GhCutFrame Z B w q x α X A) :
    ∃ C V E, Kh_counted_d w C ∧ M.TransitiveSet C ∧ Rd_closed_d C ∧ M.mem B C ∧
      GhCutFrame Z C w q x α V E ∧ GhMovePoint (M:=M) φ C q x ∧
      ∀ L, M.CardinalLessOrEqual J L w → ∃ y r u, M.mem y R ∧ ¬ M.mem y L ∧ ¬ Od_d y ∧
        M.mem r w ∧ M.mem u E ∧ GhHoldReturn Z φ B C w q x y α V E r u := by
  obtain ⟨fixed,law,xs,rivals⟩ := gh_echo_competition Z φ cl gap wide oq tt rt inside root test
  have fix : fixed = true := law.mpr qh
  subst fixed
  obtain ⟨C,q',ch,tc,bc,wc,_,_,eq,_,rc,hit,pass,more⟩ := xs B bh
  have same : q' = q := eq qh
  subst q'
  obtain ⟨δ,V,E,first⟩ := (gh_cut_frames Z tc rc gap.real.1 wc).mp hit
  have ht : α = δ := gh_move_height Z base first
  subst δ
  refine ⟨C,V,E,ch,tc,rc,bc,first,pass,?_⟩
  intro L small
  obtain ⟨y,yr,out,non,ys⟩ := rivals L small
  have ne : y ≠ x := fun h => non (h.symm ▸ gap.od)
  obtain ⟨r,u,rw,ue,again⟩ := gh_hold_repeat Z gap.real.1 φ qh ch tc rc first ne ys
  exact ⟨y,r,u,yr,out,non,rw,ue,
    gh_hold_return Z gap.real.1 rc φ tb rb base ch tc bc first more again⟩

#print axioms gh_hold_competition
end UltimateL.Intro.RankMarker
