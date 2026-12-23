import UltimateL_WoodinGHThinSyntax
import UltimateL_WoodinGHHcTruthLanguage

/-! Pull back the entire extension of an HC formula whenever it is
countable. The formula is interpreted in the upper HC, even for
arguments outside the range of the map. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {N : Structure.{0}} (Y : N.Models ZF) (j : FullMap M N)
variable {w c e : M.Domain} {R D x : N.Domain}
variable (hw : M.IsOmega w) (upper : Baire_d (kp_pair_l (ZF.modelsKP Y)) (j.map w) R)
variable (h : GhThinMap j w) (empty : ∀ a, ¬ M.mem a e) (ch : Kh_counted_d w c)
variable (ψ : Kh_form_m 2)

include Z hw upper h empty ch in
set_option maxHeartbeats 1800000 in
theorem gh_thin_pull (dh : Kh_counted_d (j.map w) D)
    (read : ∀ y, N.mem y D ↔ GhThinRead (M:=N) ψ (j.map w) R (j.map e) (j.map c) y) :
    ∃ d, Kh_counted_d w d ∧ j.map d = D := by
  let v : Fin 2 → M.Domain := fun i => [c,w].get i
  have hv : ∀ i, Kh_counted_d w (v i) :=
    Fin.cases ch (Fin.cases (gh_counted_omega_reals Z hw).1 (fun i => i.elim0))
  have ech := gh_thin_counted Z Y j ch
  have ok := (gh_thin_read Y upper ψ (e:=j.map e) dh ech).mpr (fun y _ => read y)
  have row : Fin.cases D (j.map ∘ v) = fun i => [D,j.map c,j.map w].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  obtain ⟨d,small,yes⟩ := (h e empty (.existsE (ghThinSet ψ)) v hv).mpr
    ⟨D,dh,row.symm ▸ ok⟩
  have lift := (h e empty (ghThinSet ψ) (Fin.cases d v) (Fin.cases small hv)).mp yes
  have row' : j.map ∘ Fin.cases d v = fun i => [j.map d,j.map c,j.map w].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  have top := gh_thin_counted Z Y j small
  have read' := (gh_thin_read Y upper ψ (e:=j.map e) top ech).mp (row' ▸ lift)
  refine ⟨d,small,Y.1.eq_of_same_members _ _ fun y => ?_⟩
  exact ⟨fun a => (read y).mpr ((read' y (gh_hc_trans _ top _ a)).mp a),
    fun b => (read' y (gh_hc_trans _ dh _ b)).mpr ((read y).mp b)⟩

attribute [local simp] ghHcLiteral_m_freeClosed

include Z in
theorem gh_thin_set {r : M.Domain} :
    ∃ d, ∀ y, M.mem y d ↔ GhThinRead (M:=M) ψ w r e c y := by
  obtainₛ d,read := ⟪y ∈ r | ghHcLiteral_sat_l[ψ] (w,e,y,c)⟫
  exact ⟨d,read⟩

include Z hw upper h empty ch in
theorem gh_thin_captured (hit : GhThinRead (M:=N) ψ (j.map w) R (j.map e) (j.map c) x)
    (small : N.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Y)) D (j.map w))
    (cover : ∀ y, GhThinRead (M:=N) ψ (j.map w) R (j.map e) (j.map c) y → N.mem y D) :
    ∃ z, Kh_counted_d w z ∧ j.map z = x := by
  obtain ⟨A,read⟩ := gh_thin_set Y ψ (w:=j.map w) (r:=R) (e:=j.map e) (c:=j.map c)
  have ad : N.MemberSubset A D := fun y a => cover y ((read y).mp a)
  obtain ⟨_,inj⟩ := ZF.exists_inclusionInjection Y _ ad
  obtain ⟨_,cnt⟩ := small
  have ah := gh_thin_count Y upper (D:=A) (fun y a => ((read y).mp a).1)
    (ZF.exists_compositionInjection Y _ inj cnt)
  obtain ⟨d,dh,rfl⟩ := gh_thin_pull Z Y j hw upper h empty ch ψ ah read
  obtain ⟨z,zd,eq⟩ := (j.full d x).mp ((read x).mpr hit)
  exact ⟨z,gh_hc_trans _ dh _ zd,eq⟩

include Z hw upper h empty ch in
theorem gh_thin_escape (hit : GhThinRead (M:=N) ψ (j.map w) R (j.map e) (j.map c) x)
    (out : ∀ z, Kh_counted_d w z → j.map z ≠ x)
    (small : N.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Y)) D (j.map w)) :
    ∃ y, GhThinRead (M:=N) ψ (j.map w) R (j.map e) (j.map c) y ∧ ¬ N.mem y D := by
  apply Classical.byContradiction
  intro no
  obtain ⟨z,zh,zx⟩ := gh_thin_captured Z Y j hw upper h empty ch ψ hit small
    (fun y hy => Classical.byContradiction fun bad => no ⟨y,hy,bad⟩)
  exact out z zh zx

#print axioms gh_thin_pull
#print axioms gh_thin_set
#print axioms gh_thin_captured
#print axioms gh_thin_escape
end UltimateL.Intro.RankMarker
