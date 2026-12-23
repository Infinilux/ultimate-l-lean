import UltimateL_WoodinGHMovingAnchor
import UltimateL_WoodinGHMovingSynchronizedDigit
import UltimateL_WoodinGHTruthPivotDeparture

/-! At a common decoder code and a shared actual input, both native
initializations agree literally. Minimize among reachable disagreements
whose two endpoint assignments coincide. Neither evaluation domain is
assumed to be included in the other one. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w C N U R D W S P F m k g r a v l b c G H : M.Domain}

def GhNativeLostWrite (U R D C F m a i l : M.Domain) : Prop :=
  (∃ z b, M.mem z U ∧ Senv_update_d J a i z b ∧ Ssat_d J U R D F m l b) ∧
  ∀ z b, M.mem z U → Senv_update_d J a i z b → Ssat_d J U R D F m l b → ¬M.mem z C

set_option maxHeartbeats 5900000 in
theorem gh_moving_minimal_common_row {c₀ c₁ : M.Domain}
    (sr : Smem_d J c₀ U R) (ss : Smem_d J c₁ W S)
    (pr : Sfm_d J w m F) (er : Seval_d J U R D F m G) (es : Seval_d J W S P F m H)
    (old : GhStableSpace Z w U D) (new : GhStableSpace Z w W P)
    (cross : ∀ t, M.mem t U → M.mem t N → M.mem t W)
    (back : ∀ t, M.mem t W → M.mem t C → M.mem t U)
    (km : M.mem k m) (gd : M.mem g D) (gp : M.mem g P)
    (root : GhMovingSplit Z U R D W S P F m k g g) :
    ∃ r a inst i l, GhMovingPath Z w U R D W S P F m k g g r a a ∧
      (∀ j, M.mem j r → ∀ z, ¬ GhMovingPath Z w U R D W S P F m k g g j z z) ∧
      Rd_entry_d r inst F ∧ Sop_d J 3 inst i l ∧ M.mem i w ∧ M.mem l r ∧
      ((GhMovingSplit Z U R D W S P F m r a a ∧ GhNativeLostWrite Z U R D N F m a i l) ∨
       (GhMovingSplit Z W S P U R D F m r a a ∧ GhNativeLostWrite Z W S P C F m a i l)) := by
  classical
  obtainₛ Q,read := ⟪r ∈ m | ∃ a, GhMovingPath(w,U,R,D,W,S,P,F,m,k,g,g,r,a,a)⟫ using J
  obtain ⟨r,hit,bot⟩ := KP.mem_minimal_exists_d K
    ⟨k,(read k).mpr ⟨km,g,gh_moving_start Z km gd gp root⟩⟩
  obtain ⟨rm,a,path⟩ := (read r).mp hit
  have low j (jr : M.mem j r) z (later : GhMovingPath Z w U R D W S P F m k g g j z z) :=
    bot j ((read j).mpr ⟨pr.2.1.1.transitive r rm j jr,z,later⟩) jr
  have block j z (e : GhMovingEdge Z w U R D W S P F m r a a j z z) :=
    low j (gh_moving_follow Z path e).1 z (gh_moving_follow Z path e).2
  have ad := path.2.2.2.2.2.1
  have ap := path.2.2.2.2.2.2.1
  have signs := path.2.2.2.2.2.2.2.1
  have sub j (jr : M.mem j r) := pr.2.1.1.transitive r rm j jr
  have clash (eq : Ssat_d J U R D F m r a ↔ Ssat_d J W S P F m r a) : False :=
    signs.elim (fun h => h.2 (eq.mp h.1)) (fun h => h.2 (eq.mpr h.1))
  obtain ⟨inst,rd⟩ := (pr.2.1.2.2 r).mp rm
  rcases pr.2.2 r inst rd with ⟨i,l,op,_,_⟩|⟨i,l,op,_,_⟩|⟨i,j,op,ir,jr⟩|⟨i,l,op,iw,lr⟩
  · exfalso
    apply clash
    rw [ssat_op_l J Z pr er rd 0 op a,ssat_op_l J Z pr es rd 0 op a,and_iff_right ad,and_iff_right ap]
    constructor
    · rintro ⟨z,v,iz,lv,mem⟩
      exact ⟨z,v,iz,lv,(ss.2 z v).mpr ⟨(new a ap).1.output_mem_of_pairMember iz,
        (new a ap).1.output_mem_of_pairMember lv,((sr.2 z v).mp mem).2.2⟩⟩
    rintro ⟨z,v,iz,lv,mem⟩
    exact ⟨z,v,iz,lv,(sr.2 z v).mpr ⟨(old a ad).1.output_mem_of_pairMember iz,
      (old a ad).1.output_mem_of_pairMember lv,((ss.2 z v).mp mem).2.2⟩⟩
  · exfalso
    apply clash
    rw [ssat_op_l J Z pr er rd 1 op a,ssat_op_l J Z pr es rd 1 op a,and_iff_right ad,and_iff_right ap]
    rfl
  · exfalso
    have src := ssat_nor_l J Z pr er rd op ad
    have dst := ssat_nor_l J Z pr es rd op ap
    let lhs j := Ssat_d J U R D F m j a
    let rhs j := Ssat_d J W S P F m j a
    rcases signs with pos|neg
    · have neither := src.mp pos.1
      have edge l (lr : M.mem l r) (side : l = i ∨ l = j) (yes : rhs l) (no : ¬lhs l) :=
        block l a ⟨rm,ad,ap,sub l lr,lr,ad,ap,inst,i,j,rd,.inl ⟨op,ir,jr,side,rfl,rfl,.inl ⟨pos,yes,no⟩⟩⟩
      rcases Classical.byContradiction (fun none => pos.2 (dst.mpr none)) with y|y
      · exact edge i ir (.inl rfl) y (fun z => neither (.inl z))
      exact edge j jr (.inr rfl) y (fun z => neither (.inr z))
    have neither := dst.mp neg.1
    have edge l (lr : M.mem l r) (side : l = i ∨ l = j) (yes : lhs l) (no : ¬rhs l) :=
      block l a ⟨rm,ad,ap,sub l lr,lr,ad,ap,inst,i,j,rd,.inl ⟨op,ir,jr,side,rfl,rfl,.inr ⟨neg,yes,no⟩⟩⟩
    rcases Classical.byContradiction (fun none => neg.2 (src.mpr none)) with y|y
    · exact edge i ir (.inl rfl) y (fun z => neither (.inl z))
    exact edge j jr (.inr rfl) y (fun z => neither (.inr z))
  have left := ssat_exists_l J Z pr er rd op ad
  have right := ssat_exists_l J Z pr es rd op ap
  refine ⟨r,a,inst,i,l,path,low,rd,op,iw,lr,?_⟩
  rcases signs with pos|neg
  · refine .inl ⟨pos,left.mp pos.1,?_⟩
    intro z b zu put yes zn
    have zw := cross z zu zn
    have no : ¬ Ssat_d J W S P F m l b := fun win => pos.2 (right.mpr ⟨z,b,zw,put,win⟩)
    exact block l b ⟨rm,ad,ap,sub l lr,lr,(old a ad).2 i iw z zu b put,(new a ap).2 i iw z zw b put,
      inst,i,l,rd,.inr ⟨op,iw,rfl,⟨z,zu,put⟩,⟨z,zw,put⟩,.inl ⟨pos,yes,no⟩⟩⟩
  refine .inr ⟨neg,right.mp neg.1,?_⟩
  intro z b zw put yes zc
  have zu := back z zw zc
  have no : ¬ Ssat_d J U R D F m l b := fun win => neg.2 (left.mpr ⟨z,b,zu,put,win⟩)
  exact block l b ⟨rm,ad,ap,sub l lr,lr,(old a ad).2 i iw z zu b put,(new a ap).2 i iw z zw b put,
    inst,i,l,rd,.inr ⟨op,iw,rfl,⟨z,zu,put⟩,⟨z,zw,put⟩,.inr ⟨neg,yes,no⟩⟩⟩

#print axioms gh_moving_minimal_common_row
end UltimateL.Intro.RankMarker
