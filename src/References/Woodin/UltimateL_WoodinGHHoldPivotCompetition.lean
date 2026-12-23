import UltimateL_WoodinGHHoldPivotCopies

/-! Keep the first uncollapse into the original full-HC x-model.
The upper-model movement alternative, if needed, is witnessed at one
fixed ambient rank and recurs under coherent hull factors over every challenge.
The rival only has its actual same-rival echo, never an elementary map to x. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R θ I x f g T B q α X A : M.Domain}
variable (φ : Formula 1 2) (cl : φ.FreeClosed)
variable (gap : GhIndexedGap Z w R θ I x f g) (wide : GhThinWide Z w R x)

include cl gap wide in
set_option maxHeartbeats 5800000 in
theorem gh_hold_pivot_competition (oq : M.IsOrdinal q) (qh : Kh_counted_d w q)
    (tt : M.TransitiveSet T) (rt : Rd_closed_d T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x)
    (bh : Kh_counted_d w B) (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (base : GhCutFrame Z B w q x α X A) :
    ∃ C e V E W₀ P₀, Kh_counted_d w C ∧ M.mem B C ∧ Rd_closed_d C ∧
      GhHullMap Z w T B C e ∧ GhCutFrame Z C w q x α V E ∧
      GhMovePoint (M:=M) φ C q x ∧ GhCutFrame Z T w q x α W₀ P₀ ∧
      ∀ L, M.CardinalLessOrEqual J L w →
        ∃ y r u Y U D v b, M.mem y R ∧ ¬ M.mem y L ∧ ¬ Od_d y ∧
          M.mem r w ∧ M.mem u E ∧ Kh_counted_d w Y ∧ M.TransitiveSet Y ∧
          Rd_closed_d Y ∧ M.mem C Y ∧ GhCutFrame Z Y w q y α U D ∧
          GhMovePoint (M:=M) φ Y q y ∧ ¬ M.mem v C ∧ GhHoldAt Z w q x α V U E D r u v b ∧
          (GhHoldDrop Z w q x α V U W₀ E D P₀ r u ∨
            (GhHoldLive Z e w q x α V U W₀ E D P₀ r u v b ∧
             GhHoldPivotCopies Z φ w B C T Y q x α V E U D r u v b e)) ∧
          ∀ a, Kh_counted_d w a → ∃ N W P h v' b',
            Kh_counted_d w N ∧ Kh_counted_d w h ∧ GhEchoArrow Z true w y C Y q a N q h ∧
            Rd_closed_d N ∧ GhCutFrame Z N w q y α W P ∧ GhMovePoint (M:=M) φ N q y ∧
            Rd_entry_d U W h ∧ Rd_entry_d v v' h ∧ Rd_entry_d b b' h ∧ ¬ M.mem v' C ∧
            GhHoldAt Z w q x α V W E P r u v' b' := by
  have hw := gap.real.1
  have xh := (gh_counted_omega_reals Z hw).2 x (fn0_of_function_l K ((gap.real.2 x).mp gap.xr))
  have trueTest : GhMovePoint (M:=M) (ghRichOriginal φ) T q x :=
    (gh_move_with_rud Z (.conj decode φ) tt).mpr ⟨rt,(gh_move_pair_read φ).mpr ⟨root,test⟩⟩
  obtain ⟨S,C,e,s,old,bs,qs,ws,xs,ts,sc,sq,_,_,_,yes⟩ :=
    gh_rich_hull Z hw gap.dc (ghRichOriginal φ) ⟨gh_move_rud_closed,decode_closed,cl⟩
      tt inside xh qh bh oq trueTest
  have same := (gh_echo_elem_inj Z (show GhEchoElem Z w C T e from old.2.2.2.2)).2
    s q q sq (old.2.2.2.1 q qs)
  subst s
  have orig : GhHullMap Z w T B C e :=
    ⟨old.1,old.2.1,fun z zb => old.2.2.1 z (ts B bs z zb),
      fun z zb => old.2.2.2.1 z (ts B bs z zb),old.2.2.2.2⟩
  have ch := gh_counted_subset Z hw old.1 old.2.1 (fun _ => id)
  have bc := old.2.2.1 B bs
  obtain ⟨rc,both⟩ := (gh_move_with_rud Z (.conj decode φ) old.1).mp yes
  obtain ⟨cr,ct⟩ := (gh_move_pair_read φ).mp both
  obtain ⟨δ,V,E,first⟩ := (gh_cut_frames Z old.1 rc hw (old.2.2.1 w ws)).mp cr
  obtain rfl := gh_move_height Z base first
  obtain ⟨β,W₀,P₀,pivot⟩ := (gh_cut_frames Z tt rt hw (inside w (gh_counted_omega_reals Z hw).1)).mp root
  obtain rfl := gh_move_height Z base pivot
  obtain ⟨_,rivals⟩ := gh_echo_rivals Z φ cl true gap wide oq qh oq
    (show GhRichParam (M:=M) true w q q from rfl) tt rt inside root test
  refine ⟨C,e,V,E,W₀,P₀,ch,bc,rc,orig,first,ct,pivot,?_⟩
  intro L small
  obtain ⟨y,yr,out,non,ans⟩ := rivals L small
  have ne : y ≠ x := fun eq => non (eq.symm ▸ gap.od)
  obtain ⟨r,u,rw,ue,Y,U,D,v,b,yh,ty,ry,cy,second,vy,vc,hit,last⟩ :=
    gh_hold_repeat Z hw φ qh ch old.1 rc first ne ans
  refine ⟨y,r,u,Y,U,D,v,b,yr,out,non,rw,ue,yh,ty,ry,cy,second,vy,vc,hit,?_,last⟩
  have uw := (gh_hold_nested Z ty ry tt (tt Y (inside Y yh)) second pivot).1
  exact (gh_hold_live_child Z hw orig rc tt rt tb rb base first pivot uw hit).imp_right
    (fun live => ⟨live,gh_hold_pivot_copies Z φ hw gap.dc cl tt rt inside root test
      orig bc rc tb rb base first pivot yh ty ry cy second live⟩)

#print axioms gh_hold_pivot_competition
end UltimateL.Intro.RankMarker
